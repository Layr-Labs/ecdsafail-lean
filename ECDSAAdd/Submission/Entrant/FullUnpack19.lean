import ECDSAAdd.Submission.Entrant.MainBase

/-! === SECTION FROM FullUnpack19.lean === -/
section
/-!
# `FullUnpack19`: Verified `-1 T, -1 M, -3 S` per Early Native Packet (`-74 T = -112,258` at `Q = 1,517`)

Retains `anc_03 = packed[0] & packed[3]` on the idle clean archive-tag wire `archTag132 = 1563`
across all `74` early native `rawGroup132` packets (`37` in `divide` + `37` in `multiply`),
eliminating `CCX 0 3 5` in `ep` and `measureX 5 [] [CZ 0 3]` in `dp` (`20 → 19 CCX`,
`6 → 5 MX`, `-3` gate slots per packet) while preserving exact `codeEncode true ↔ codeEncode false`
semantics on all `248/1024` `PhaseConst`-admissible inputs (since `p[0] & p[3]` is identically
`((t0,t1) == (1,1)) ∨ ((t3,t4) == (1,1))`, invariant under `permA ↔ permB`).

Zero base-module rebuilds (imports only `MainBase`); works drop-in on both Wave-2 and Wave-3 (`ShadowE6`).
-/

namespace ECDSAAdd.Entrant.FullUnpack19

open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open Baselines ControlledPointLayout CompressedPointDialog
open StairPhysicalLayout StairSiteAvoidance Stair44PointMap Stair44Outer StairConcreteAssembly StairPacket
open W4_Q1518_Walk380 W4_Q1518_Assembly
open ECDSAAdd.Entrant.UnifiedEraseChain

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000

/-! ## Section 1: Core Semantic Primitives (`basisCleared`, `stepSafe`, `updateBit` commutation) -/

def basisCleared (P : Program) (w : Wire) : Prop :=
  ∀ m s, (run P m s).basis w = false

def targetOf : Instr → Wire
  | .X t => t
  | .CX _ t => t
  | .CCX _ _ t => t
  | .measureX t _ _ => t

def writesNot (w : Wire) (P : Program) : Bool :=
  P.all (fun i => targetOf i != w)

def clearsByMeas (w : Wire) (P : Program) : Bool :=
  let rec go (cleared : Bool) : Program → Bool
    | [] => cleared
    | .measureX t _ _ :: rest =>
      if t == w then go true rest else go cleared rest
    | i :: rest =>
      if targetOf i == w then go false rest else go cleared rest
  go false P

/-- Tracks `mid` unconditionally cleared via `measureX mid`, preserved until `[.CX w mid, .CX mid w]`,
    which sets `w := false`, after which `w` is never written. -/
def clearsBySwap (w mid : Wire) (P : Program) : Bool :=
  let rec go (st : Nat) : Program → Bool
    | [] => st == 2
    | .measureX t _ _ :: rest =>
      if st == 2 then (if t == w then go 2 rest else go 2 rest)
      else if t == mid then go 1 rest
      else if t == w then go 2 rest
      else go st rest
    | .CX a b :: .CX c d :: rest =>
      if st == 1 && a == w && b == mid && c == mid && d == w then go 2 rest
      else
        let st1 := if st == 2 then (if b == w then 0 else 2)
                   else if st == 1 then (if b == mid then 0 else 1) else 0
        go st1 (.CX c d :: rest)
    | i :: rest =>
      let t := targetOf i
      let st1 := if st == 2 then (if t == w then 0 else 2)
                 else if st == 1 then (if t == mid then 0 else 1) else 0
      go st1 rest
  go 0 P

theorem basis_preserved_of_writesNot {w : Wire} {P : Program} (h : writesNot w P = true)
    (m : List Bool) (s : State) : (run P m s).basis w = s.basis w := by
  induction P generalizing m s with
  | nil => rfl
  | cons i rest ih =>
    simp only [writesNot, List.all_cons, Bool.and_eq_true, bne_iff_ne] at h
    cases i with
    | X t =>
      have hne : w ≠ t := Ne.symm h.1
      exact (ih h.2 m _).trans (by simp [writeBit, Function.update_of_ne hne])
    | CX a t =>
      have hne : w ≠ t := Ne.symm h.1
      exact (ih h.2 m _).trans (by simp [writeBit, Function.update_of_ne hne])
    | CCX a b t =>
      have hne : w ≠ t := Ne.symm h.1
      exact (ih h.2 m _).trans (by simp [writeBit, Function.update_of_ne hne])
    | measureX t c0 c1 =>
      have hne : w ≠ t := Ne.symm h.1
      exact (ih h.2 m.tail _).trans (by simp [measureAndCorrect, correct_basis, writeBit, Function.update_of_ne hne])

theorem basisCleared_of_clearsByMeas {w : Wire} {P : Program} (h : clearsByMeas w P = true) :
    basisCleared P w := by
  suffices ∀ (P : Program) (c : Bool) (m : List Bool) (s : State),
      (c = true → s.basis w = false) → clearsByMeas.go w c P = true → (run P m s).basis w = false from
    fun m s => this P false m s (fun h' => Bool.noConfusion h') h
  intro P
  induction P with
  | nil => intro c m s hc hg; exact hc hg
  | cons i rest ih =>
    intro c m s hc hg
    cases i with
    | measureX t c0 c1 =>
      simp only [clearsByMeas.go] at hg
      by_cases htw : t = w
      · subst htw; simp only [beq_self_eq_true, ↓reduceIte] at hg
        exact ih true m.tail _ (fun _ => by simp [measureAndCorrect, correct_basis, writeBit]) hg
      · simp only [beq_false_of_ne htw, Bool.false_eq_true, ↓reduceIte] at hg
        exact ih c m.tail _ (fun hc' => by
          simp [measureAndCorrect, correct_basis, writeBit, Function.update_of_ne (Ne.symm htw), hc hc']) hg
    | X t =>
      simp only [clearsByMeas.go, targetOf] at hg
      by_cases htw : t = w
      · subst htw; simp only [beq_self_eq_true, ↓reduceIte] at hg
        exact ih false m _ (fun h' => Bool.noConfusion h') hg
      · simp only [beq_false_of_ne htw, Bool.false_eq_true, ↓reduceIte] at hg
        exact ih c m _ (fun hc' => by simp [writeBit, Function.update_of_ne (Ne.symm htw), hc hc']) hg
    | CX a t =>
      simp only [clearsByMeas.go, targetOf] at hg
      by_cases htw : t = w
      · subst htw; simp only [beq_self_eq_true, ↓reduceIte] at hg
        exact ih false m _ (fun h' => Bool.noConfusion h') hg
      · simp only [beq_false_of_ne htw, Bool.false_eq_true, ↓reduceIte] at hg
        exact ih c m _ (fun hc' => by simp [writeBit, Function.update_of_ne (Ne.symm htw), hc hc']) hg
    | CCX a b t =>
      simp only [clearsByMeas.go, targetOf] at hg
      by_cases htw : t = w
      · subst htw; simp only [beq_self_eq_true, ↓reduceIte] at hg
        exact ih false m _ (fun h' => Bool.noConfusion h') hg
      · simp only [beq_false_of_ne htw, Bool.false_eq_true, ↓reduceIte] at hg
        exact ih c m _ (fun hc' => by simp [writeBit, Function.update_of_ne (Ne.symm htw), hc hc']) hg

theorem basisCleared_of_clearsBySwap {w mid : Wire} (hne : w ≠ mid) {P : Program}
    (h : clearsBySwap w mid P = true) : basisCleared P w := by
  suffices ∀ (n : Nat) (P : Program), P.length ≤ n → ∀ (st : Nat) (m : List Bool) (s : State),
      (st = 2 → s.basis w = false) →
      (st = 1 → s.basis mid = false) →
      clearsBySwap.go w mid st P = true → (run P m s).basis w = false from
    fun m s => this P.length P (Nat.le_refl _) 0 m s (by omega) (by omega) h
  intro n
  induction n with
  | zero =>
    intro P hlen st m s h2 _ hg
    cases P with
    | nil => simp only [clearsBySwap.go, beq_iff_eq] at hg; exact h2 hg
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro P hlen st m s h2 h1 hg
    cases P with
    | nil => simp only [clearsBySwap.go, beq_iff_eq] at hg; exact h2 hg
    | cons i rest =>
      have hrl : rest.length ≤ n := by simp at hlen; omega
      cases i with
      | measureX t c0 c1 =>
        simp only [clearsBySwap.go] at hg
        by_cases hs2 : st = 2
        · subst hs2; simp only [beq_self_eq_true, ↓reduceIte] at hg
          by_cases htw : t = w
          · subst htw; simp only [beq_self_eq_true, ↓reduceIte] at hg
            exact ih rest hrl 2 m.tail _ (fun _ => by simp [measureAndCorrect, correct_basis, writeBit]) (by omega) hg
          · simp only [beq_false_of_ne htw, Bool.false_eq_true, ↓reduceIte] at hg
            exact ih rest hrl 2 m.tail _ (fun _ => by
              simp [measureAndCorrect, correct_basis, writeBit, Function.update_of_ne (Ne.symm htw), h2 rfl]) (by omega) hg
        · simp only [beq_false_of_ne hs2, Bool.false_eq_true, ↓reduceIte] at hg
          by_cases htm : t = mid
          · subst htm; simp only [beq_self_eq_true, ↓reduceIte] at hg
            exact ih rest hrl 1 m.tail _ (by omega) (fun _ => by simp [measureAndCorrect, correct_basis, writeBit]) hg
          · simp only [beq_false_of_ne htm, Bool.false_eq_true, ↓reduceIte] at hg
            by_cases htw : t = w
            · subst htw; simp only [beq_self_eq_true, ↓reduceIte] at hg
              exact ih rest hrl 2 m.tail _ (fun _ => by simp [measureAndCorrect, correct_basis, writeBit]) (by omega) hg
            · simp only [beq_false_of_ne htw, Bool.false_eq_true, ↓reduceIte] at hg
              exact ih rest hrl st m.tail _ (fun hs2' => absurd hs2' hs2) (fun hs1' => by
                simp [measureAndCorrect, correct_basis, writeBit, Function.update_of_ne (Ne.symm htm), h1 hs1']) hg
      | CX a b =>
        cases rest with
        | nil =>
          simp only [clearsBySwap.go, targetOf] at hg
          by_cases hst2 : st = 2
          · subst hst2; by_cases hbw : b = w
            · simp [hbw] at hg
            · simp [run, writeBit, Function.update_of_ne (Ne.symm hbw), h2 rfl]
          · by_cases hst1 : st = 1
            · subst hst1; by_cases hbm : b = mid <;> simp [hbm] at hg
            · simp [hst2, hst1] at hg
        | cons j rest2 =>
          cases j with
          | CX c d =>
            simp only [clearsBySwap.go] at hg
            by_cases hsw : (st == 1 && a == w && b == mid && c == mid && d == w) = true
            · rw [if_pos hsw] at hg
              simp only [Bool.and_eq_true, beq_iff_eq] at hsw
              rcases hsw with ⟨⟨⟨⟨hst1, ha⟩, hb⟩, hc⟩, hd⟩
              have hrl2 : rest2.length ≤ n := by simp at hlen; omega
              have hw0 : (run [.CX a b, .CX c d] [] s).basis w = false := by
                rw [ha, hb, hc, hd]
                simp only [run, writeBit, Function.update_self, Function.update_of_ne hne,
                  Function.update_of_ne hne.symm, h1 hst1, Bool.false_xor, Bool.xor_self]
              exact ih rest2 hrl2 2 m _ (fun _ => hw0) (by omega) hg
            · rw [if_neg hsw] at hg
              refine ih (.CX c d :: rest2) hrl _ m _ ?_ ?_ hg
              · intro heq
                by_cases hst2 : st = 2
                · subst hst2; by_cases hbw : b = w
                  · simp [hbw] at heq
                  · simp [writeBit, Function.update_of_ne (Ne.symm hbw), h2 rfl]
                · by_cases hst1 : st = 1
                  · subst hst1; by_cases hbm : b = mid <;> simp [hbm] at heq
                  · simp [hst2, hst1] at heq
              · intro heq
                by_cases hst2 : st = 2
                · subst hst2; by_cases hbw : b = w <;> simp [hbw] at heq
                · by_cases hst1 : st = 1
                  · subst hst1; by_cases hbm : b = mid
                    · simp [hbm] at heq
                    · simp [writeBit, Function.update_of_ne (Ne.symm hbm), h1 rfl]
                  · simp [hst2, hst1] at heq
          | X _ | CCX _ _ _ | measureX _ _ _ =>
            simp only [clearsBySwap.go, targetOf] at hg
            refine ih (_ :: rest2) hrl _ m _ ?_ ?_ hg
            · intro heq
              by_cases hst2 : st = 2
              · subst hst2; by_cases hbw : b = w
                · simp [hbw] at heq
                · simp [writeBit, Function.update_of_ne (Ne.symm hbw), h2 rfl]
              · by_cases hst1 : st = 1
                · subst hst1; by_cases hbm : b = mid <;> simp [hbm] at heq
                · simp [hst2, hst1] at heq
            · intro heq
              by_cases hst2 : st = 2
              · subst hst2; by_cases hbw : b = w <;> simp [hbw] at heq
              · by_cases hst1 : st = 1
                · subst hst1; by_cases hbm : b = mid
                  · simp [hbm] at heq
                  · simp [writeBit, Function.update_of_ne (Ne.symm hbm), h1 rfl]
                · simp [hst2, hst1] at heq
      | X t =>
        simp only [clearsBySwap.go, targetOf] at hg
        refine ih rest hrl _ m _ ?_ ?_ hg
        · intro heq
          by_cases hst2 : st = 2
          · subst hst2; by_cases htw : t = w
            · simp [htw] at heq
            · simp [writeBit, Function.update_of_ne (Ne.symm htw), h2 rfl]
          · by_cases hst1 : st = 1
            · subst hst1; by_cases htm : t = mid <;> simp [htm] at heq
            · simp [hst2, hst1] at heq
        · intro heq
          by_cases hst2 : st = 2
          · subst hst2; by_cases htw : t = w <;> simp [htw] at heq
          · by_cases hst1 : st = 1
            · subst hst1; by_cases htm : t = mid
              · simp [htm] at heq
              · simp [writeBit, Function.update_of_ne (Ne.symm htm), h1 rfl]
            · simp [hst2, hst1] at heq
      | CCX a b t =>
        simp only [clearsBySwap.go, targetOf] at hg
        refine ih rest hrl _ m _ ?_ ?_ hg
        · intro heq
          by_cases hst2 : st = 2
          · subst hst2; by_cases htw : t = w
            · simp [htw] at heq
            · simp [writeBit, Function.update_of_ne (Ne.symm htw), h2 rfl]
          · by_cases hst1 : st = 1
            · subst hst1; by_cases htm : t = mid <;> simp [htm] at heq
            · simp [hst2, hst1] at heq
        · intro heq
          by_cases hst2 : st = 2
          · subst hst2; by_cases htw : t = w <;> simp [htw] at heq
          · by_cases hst1 : st = 1
            · subst hst1; by_cases htm : t = mid
              · simp [htm] at heq
              · simp [writeBit, Function.update_of_ne (Ne.symm htm), h1 rfl]
            · simp [hst2, hst1] at heq

theorem basisCleared_append_right {A B : Program} {w : Wire} (h : basisCleared B w) :
    basisCleared (A ++ B) w := fun m s => by
  rw [run_append]; exact h _ _

theorem basisCleared_append_preserve {A B : Program} {w : Wire}
    (hA : basisCleared A w) (hB : writesNot w B = true) :
    basisCleared (A ++ B) w := fun m s => by
  rw [run_append, basis_preserved_of_writesNot hB]; exact hA _ _

theorem basisCleared_append_not_mem {A B : Program} {w : Wire}
    (hA : basisCleared A w) (hB : w ∉ wires B) :
    basisCleared (A ++ B) w := fun m s => by
  rw [run_append, run_preserves_outside B _ _ w hB]; exact hA _ _

theorem basisCleared_rename_inj (f : Wire → Wire) (hf : Function.Injective f) {P : Program} {u w : Wire}
    (hfw : f u = w) (h : basisCleared P u) : basisCleared (renameProgram f P) w := fun m s => by
  have hr := congrFun (congrArg State.basis (run_rename f hf P m s)) u
  change (run (renameProgram f P) m s).basis (f u) = _ at hr
  rw [hfw] at hr
  exact hr.trans (h m (pullState f s))

theorem basisCleared_rename_perm (f : Equiv.Perm Wire) {P : Program} {w : Wire}
    (h : basisCleared P (f.symm w)) : basisCleared (renameProgram f P) w :=
  basisCleared_rename_inj f f.injective (f.apply_symm_apply w) h

theorem correct_flip_phase (cs : List Correction) (ph : Bool) (b : BasisState) :
    correct cs ⟨!ph, b⟩ = ⟨!(correct cs ⟨ph, b⟩).phase, (correct cs ⟨ph, b⟩).basis⟩ := by
  induction cs generalizing ph with
  | nil => rfl
  | cons c cs ih =>
    cases c with
    | Z t =>
      simp only [correct]
      have h : (!ph ^^ b t) = !(ph ^^ b t) := by cases ph <;> cases b t <;> rfl
      rw [h]; exact ih (ph ^^ b t)
    | CZ a t =>
      simp only [correct]
      have h : (!ph ^^ (b a && b t)) = !(ph ^^ (b a && b t)) := by cases ph <;> cases b a <;> cases b t <;> rfl
      rw [h]; exact ih (ph ^^ (b a && b t))

theorem run_flip_phase (P : Program) (m : List Bool) (ph : Bool) (b : BasisState) :
    run P m ⟨!ph, b⟩ = ⟨!(run P m ⟨ph, b⟩).phase, (run P m ⟨ph, b⟩).basis⟩ := by
  induction P generalizing m ph b with
  | nil => rfl
  | cons i rest ih =>
    cases i with
    | X t => exact ih m ph _
    | CX a t => exact ih m ph _
    | CCX a c t => exact ih m ph _
    | measureX t c0 c1 =>
      simp only [run, measureAndCorrect]
      have h1 : (!ph ^^ (m.headD false && b t)) = !(ph ^^ (m.headD false && b t)) := by
        cases ph <;> cases m.headD false <;> cases b t <;> rfl
      rw [h1, correct_flip_phase]
      exact ih m.tail _ _

def corrBit (cs : List Correction) (b : BasisState) : Bool :=
  match cs with
  | [] => false
  | .Z t :: rest => b t ^^ corrBit rest b
  | .CZ x y :: rest => (b x && b y) ^^ corrBit rest b

theorem correct_eq (cs : List Correction) (s : State) :
    correct cs s = ⟨s.phase ^^ corrBit cs s.basis, s.basis⟩ := by
  induction cs generalizing s with
  | nil => simp [correct, corrBit]
  | cons c rest ih =>
    cases c with
    | Z t =>
      simp only [correct, corrBit, ih]
      exact congrArg (fun p => State.mk p s.basis)
        (by cases s.phase <;> cases s.basis t <;> cases corrBit rest s.basis <;> rfl)
    | CZ x y =>
      simp only [correct, corrBit, ih]
      exact congrArg (fun p => State.mk p s.basis)
        (by cases s.phase <;> cases s.basis x <;> cases s.basis y <;> cases corrBit rest s.basis <;> rfl)

theorem run_basis_indep_m (P : Program) (m1 m2 : List Bool) (ph1 ph2 : Bool) (b : BasisState) :
    (run P m1 ⟨ph1, b⟩).basis = (run P m2 ⟨ph2, b⟩).basis := by
  induction P generalizing m1 m2 ph1 ph2 b with
  | nil => rfl
  | cons i rest ih =>
    cases i with
    | X t => exact ih m1 m2 ph1 ph2 _
    | CX a t => exact ih m1 m2 ph1 ph2 _
    | CCX a c t => exact ih m1 m2 ph1 ph2 _
    | measureX t c0 c1 =>
      simp only [run, measureAndCorrect, correct_eq]
      exact ih m1.tail m2.tail _ _ _

theorem run_phase_xor (P : Program) (m : List Bool) (ph1 ph2 : Bool) (b : BasisState) :
    ((run P m ⟨ph1, b⟩).phase ^^ ph1) = ((run P m ⟨ph2, b⟩).phase ^^ ph2) := by
  cases ph1 <;> cases ph2
  · rfl
  · have h : (run P m ⟨true, b⟩).phase = !(run P m ⟨false, b⟩).phase := by
      simpa only [Bool.not_false] using congrArg State.phase (run_flip_phase P m false b)
    rw [h]; cases (run P m ⟨false, b⟩).phase <;> rfl
  · have h : (run P m ⟨true, b⟩).phase = !(run P m ⟨false, b⟩).phase := by
      simpa only [Bool.not_false] using congrArg State.phase (run_flip_phase P m false b)
    rw [h]; cases (run P m ⟨false, b⟩).phase <;> rfl
  · rfl

private theorem corrBit_update_outside (cs : List Correction) {w : Wire} (hw : w ∉ correctionWires cs)
    (b : BasisState) (v : Bool) : corrBit cs (writeBit b w v) = corrBit cs b := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    cases c with
    | Z x =>
      simp only [correctionWires, Finset.mem_union, Finset.mem_singleton, not_or] at hw
      rw [corrBit, corrBit, ih hw.2]
      simp only [writeBit, Function.update_of_ne (Ne.symm hw.1)]
    | CZ x y =>
      simp only [correctionWires, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hw
      rw [corrBit, corrBit, ih hw.2]
      simp only [writeBit, Function.update_of_ne (Ne.symm hw.1.1), Function.update_of_ne (Ne.symm hw.1.2)]

theorem run_update_of_not_mem_wires (P : Program) {w : Wire} (hw : w ∉ wires P)
    (m : List Bool) (ph : Bool) (b : BasisState) (v : Bool) :
    run P m ⟨ph, writeBit b w v⟩ =
      ⟨(run P m ⟨ph, b⟩).phase, writeBit (run P m ⟨ph, b⟩).basis w v⟩ := by
  induction P generalizing m ph b with
  | nil => rfl
  | cons i rest ih =>
    rw [wires, Finset.mem_union, not_or] at hw
    have hi := hw.1; have hrest := hw.2
    cases i with
    | X t =>
      have htw : t ≠ w := fun e => hi (by simp [Instr.wires, e])
      simp only [run, writeBit, Function.update_of_ne htw]
      rw [Function.update_comm htw.symm]
      exact ih hrest m ph _
    | CX a t =>
      have haw : a ≠ w := fun e => hi (by simp [Instr.wires, e])
      have htw : t ≠ w := fun e => hi (by simp [Instr.wires, e])
      simp only [run, writeBit, Function.update_of_ne haw, Function.update_of_ne htw]
      rw [Function.update_comm htw.symm]
      exact ih hrest m ph _
    | CCX a c t =>
      have haw : a ≠ w := fun e => hi (by simp [Instr.wires, e])
      have hcw : c ≠ w := fun e => hi (by simp [Instr.wires, e])
      have htw : t ≠ w := fun e => hi (by simp [Instr.wires, e])
      simp only [run, writeBit, Function.update_of_ne haw, Function.update_of_ne hcw, Function.update_of_ne htw]
      rw [Function.update_comm htw.symm]
      exact ih hrest m ph _
    | measureX t c0 c1 =>
      simp only [Instr.wires, Finset.mem_union, Finset.mem_singleton, not_or] at hi
      have htw : t ≠ w := Ne.symm hi.1.1
      have h0 : w ∉ correctionWires c0 := hi.1.2
      have h1 : w ∉ correctionWires c1 := hi.2
      simp only [run, measureAndCorrect, correct_eq, writeBit, Function.update_of_ne htw]
      rw [Function.update_comm htw.symm]
      have hcb : corrBit (if m.headD false then c1 else c0) (writeBit (Function.update b t false) w v) =
          corrBit (if m.headD false then c1 else c0) (Function.update b t false) := by
        cases m.headD false
        · exact corrBit_update_outside c0 h0 _ v
        · exact corrBit_update_outside c1 h1 _ v
      change run rest m.tail ⟨ph ^^ (m.headD false && b t) ^^
          corrBit (if m.headD false then c1 else c0) (writeBit (Function.update b t false) w v),
          writeBit (Function.update b t false) w v⟩ = _
      rw [hcb]
      exact ih hrest m.tail _ _

def stepSafe : Program → BasisState → Bool
  | [], _ => true
  | .X t :: rest, b => stepSafe rest (writeBit b t (!b t))
  | .CX a t :: rest, b => stepSafe rest (writeBit b t (b t ^^ b a))
  | .CCX a c t :: rest, b => stepSafe rest (writeBit b t (b t ^^ (b a && b c)))
  | .measureX t c0 c1 :: rest, b =>
    let b' := writeBit b t false
    (b t == (corrBit c1 b' ^^ corrBit c0 b')) && stepSafe rest b'

theorem stepSafe_of_phaseConst {P : Program} {s : State} (hpc : PhaseConst P s) :
    stepSafe P s.basis = true := by
  induction P generalizing s with
  | nil => rfl
  | cons i rest ih =>
    cases i with
    | X t => exact ih (phaseConst_append_right (A := [.X t]) hpc [])
    | CX a t => exact ih (phaseConst_append_right (A := [.CX a t]) hpc [])
    | CCX a c t => exact ih (phaseConst_append_right (A := [.CCX a c t]) hpc [])
    | measureX t c0 c1 =>
      simp only [stepSafe, Bool.and_eq_true, beq_iff_eq]
      have h01 := hpc [false] [true]
      simp only [run, List.headD_cons, List.tail_cons, measureAndCorrect, correct_eq,
        Bool.false_and, Bool.xor_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte] at h01
      have hpx := run_phase_xor rest [] (s.phase ^^ corrBit c0 (writeBit s.basis t false))
        (s.phase ^^ s.basis t ^^ corrBit c1 (writeBit s.basis t false)) (writeBit s.basis t false)
      have hbit : s.basis t = (corrBit c1 (writeBit s.basis t false) ^^ corrBit c0 (writeBit s.basis t false)) := by
        rw [h01] at hpx
        generalize s.phase = p0 at hpx ⊢
        generalize s.basis t = bt at hpx ⊢
        generalize corrBit c0 (writeBit s.basis t false) = v0 at hpx ⊢
        generalize corrBit c1 (writeBit s.basis t false) = v1 at hpx ⊢
        generalize (run rest [] ⟨p0 ^^ bt ^^ v1, writeBit s.basis t false⟩).phase = r at hpx
        cases p0 <;> cases bt <;> cases v0 <;> cases v1 <;> cases r <;> simp_all
      refine ⟨hbit, ?_⟩
      have hrest : PhaseConst rest (run [.measureX t c0 c1] [false] s) :=
        phaseConst_append_right (A := [.measureX t c0 c1]) hpc [false]
      simpa only [run, List.headD_cons, List.tail_cons, measureAndCorrect, correct_eq] using ih hrest

private theorem phaseConst_pullState (f : Wire → Wire) (hf : Function.Injective f)
    (P : Program) (s : State) (hpc : PhaseConst (renameProgram f P) s) :
    PhaseConst P (pullState f s) := fun m1 m2 => by
  have h1 := congrArg State.phase (run_rename f hf P m1 s)
  have h2 := congrArg State.phase (run_rename f hf P m2 s)
  exact h1.symm.trans ((hpc m1 m2).trans h2)

theorem stepSafe_append {A B : Program} {b : BasisState} :
    stepSafe (A ++ B) b = (stepSafe A b && stepSafe B (run A [] ⟨false, b⟩).basis) := by
  induction A generalizing b with
  | nil => simp [stepSafe, run]
  | cons i rest ih =>
    cases i with
    | X t => exact ih
    | CX a t => exact ih
    | CCX a c t => exact ih
    | measureX t c0 c1 =>
      simp only [List.cons_append, stepSafe, run, List.headD_nil, List.tail_nil,
        measureAndCorrect, correct_eq, Bool.and_assoc]
      rw [ih, run_basis_indep_m rest [] [] false _ _]

private theorem corrBit_congr (cs : List Correction) (W : Finset Wire) (hW : correctionWires cs ⊆ W)
    {x y : BasisState} (hxy : ∀ w ∈ W, x w = y w) : corrBit cs x = corrBit cs y := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    cases c with
    | Z a =>
      rw [correctionWires, Finset.union_subset_iff] at hW
      simp only [corrBit, hxy a (hW.1 (Finset.mem_singleton_self a)), ih hW.2]
    | CZ a b =>
      rw [correctionWires, Finset.union_subset_iff] at hW
      simp only [corrBit, hxy a (hW.1 (by simp)), hxy b (hW.1 (by simp)), ih hW.2]

theorem stepSafe_congr (P : Program) (W : Finset Wire) (hW : wires P ⊆ W)
    {b1 b2 : BasisState} (h : ∀ w ∈ W, b1 w = b2 w) :
    stepSafe P b1 = stepSafe P b2 := by
  induction P generalizing b1 b2 with
  | nil => rfl
  | cons i rest ih =>
    rw [wires, Finset.union_subset_iff] at hW
    have hi := hW.1; have hr := hW.2
    cases i with
    | X t =>
      have ht : t ∈ W := hi (by simp [Instr.wires])
      exact ih hr (fun w hw => by
        by_cases e : w = t
        · subst e; simp [writeBit, h w ht]
        · simp [writeBit, Function.update_of_ne e, h w hw])
    | CX a t =>
      have ha : a ∈ W := hi (by simp [Instr.wires])
      have ht : t ∈ W := hi (by simp [Instr.wires])
      exact ih hr (fun w hw => by
        by_cases e : w = t
        · subst e; simp [writeBit, h w ht, h a ha]
        · simp [writeBit, Function.update_of_ne e, h w hw])
    | CCX a c t =>
      have ha : a ∈ W := hi (by simp [Instr.wires])
      have hc : c ∈ W := hi (by simp [Instr.wires])
      have ht : t ∈ W := hi (by simp [Instr.wires])
      exact ih hr (fun w hw => by
        by_cases e : w = t
        · subst e; simp [writeBit, h w ht, h a ha, h c hc]
        · simp [writeBit, Function.update_of_ne e, h w hw])
    | measureX t c0 c1 =>
      rw [Instr.wires, Finset.union_subset_iff, Finset.union_subset_iff] at hi
      have ht : t ∈ W := hi.1.1 (Finset.mem_singleton_self t)
      have hup : ∀ w ∈ W, writeBit b1 t false w = writeBit b2 t false w := fun w hw => by
        by_cases e : w = t
        · subst e; simp [writeBit]
        · simp [writeBit, Function.update_of_ne e, h w hw]
      simp only [stepSafe, h t ht, corrBit_congr c0 W hi.1.2 hup, corrBit_congr c1 W hi.2 hup, ih hr hup]

theorem stepSafe_rename (f : Wire → Wire) (hf : Function.Injective f) (P : Program) (b : BasisState) :
    stepSafe (renameProgram f P) b = stepSafe P (fun w => b (f w)) := by
  induction P generalizing b with
  | nil => rfl
  | cons i rest ih =>
    have hcb : ∀ cs : List Correction, ∀ b' : BasisState,
        corrBit (cs.map (renameCorrection f)) b' = corrBit cs (fun w => b' (f w)) := by
      intro cs b'
      induction cs with
      | nil => rfl
      | cons c rs ihr => cases c <;> simp [renameCorrection, corrBit, ihr]
    have hupd : ∀ (t : Wire) (v : Bool) (b' : BasisState),
        (fun w => writeBit b' (f t) v (f w)) = writeBit (fun w => b' (f w)) t v := by
      intro t v b'; funext w
      by_cases e : w = t
      · subst e; simp [writeBit]
      · simp [writeBit, Function.update_of_ne e, Function.update_of_ne (fun h => e (hf h))]
    cases i with
    | X t =>
      change stepSafe (renameProgram f rest) (writeBit b (f t) (!b (f t))) = _
      rw [ih, hupd]; rfl
    | CX a t =>
      change stepSafe (renameProgram f rest) (writeBit b (f t) (b (f t) ^^ b (f a))) = _
      rw [ih, hupd]; rfl
    | CCX a c t =>
      change stepSafe (renameProgram f rest) (writeBit b (f t) (b (f t) ^^ (b (f a) && b (f c)))) = _
      rw [ih, hupd]; rfl
    | measureX t c0 c1 =>
      change (b (f t) == (corrBit (c1.map (renameCorrection f)) (writeBit b (f t) false) ^^
        corrBit (c0.map (renameCorrection f)) (writeBit b (f t) false)) &&
        stepSafe (renameProgram f rest) (writeBit b (f t) false)) = _
      rw [hcb, hcb, ih, hupd]; rfl

/-! ## Section 2: Local 10-Wire `dp19`/`ep19` Invariance (`decide +kernel`) -/

def dpOldHead : Program := Rolling1588.dp.take 6
def dpRest : Program := Rolling1588.dp.drop 6
def epPrefix : Program := Rolling1588.ep.take 20
def epOldTail : Program := Rolling1588.ep.drop 20

def dp19Head : Program :=
  [.CX 6 9, .CX 9 6, .CX 6 9, .CCX 0 3 10, .CCX 10 4 6]

def ep19Tail : Program :=
  [.measureX 6 [] [.CZ 10 4], .measureX 10 [] [.CZ 0 3], .CX 6 9, .CX 9 6, .CX 6 9]

def localMid (d : Bool) : Program :=
  dpRest ++ ParityCodec5New.untwist ++ Rolling1588.d3 ++
    Rolling1588.rawTransition d 0 ++ Rolling1588.rawTransition d 1 ++
    Rolling1588.e3 ++ ParityCodec5New.twist ++ epPrefix

def localFull (d : Bool) : Program :=
  dpOldHead ++ localMid d ++ epOldTail

structure Bits10 where
  b0 : Bool
  b1 : Bool
  b2 : Bool
  b3 : Bool
  b4 : Bool
  b5 : Bool
  b6 : Bool
  b7 : Bool
  b8 : Bool
  b9 : Bool
  deriving DecidableEq

def Bits10.get (s : Bits10) : Nat → Bool
  | 0 => s.b0 | 1 => s.b1 | 2 => s.b2 | 3 => s.b3 | 4 => s.b4
  | 5 => s.b5 | 6 => s.b6 | 7 => s.b7 | 8 => s.b8 | 9 => s.b9 | _ => false

def Bits10.set (s : Bits10) (t : Nat) (v : Bool) : Bits10 :=
  match t with
  | 0 => { s with b0 := v } | 1 => { s with b1 := v } | 2 => { s with b2 := v }
  | 3 => { s with b3 := v } | 4 => { s with b4 := v } | 5 => { s with b5 := v }
  | 6 => { s with b6 := v } | 7 => { s with b7 := v } | 8 => { s with b8 := v }
  | 9 => { s with b9 := v } | _ => s

def Bits10.lo6 (s : Bits10) : Nat :=
  (if s.b0 then 1 else 0) + (if s.b1 then 2 else 0) + (if s.b2 then 4 else 0) +
  (if s.b3 then 8 else 0) + (if s.b4 then 16 else 0) + (if s.b5 then 32 else 0)

def Bits10.setLo6 (s : Bits10) (v : Nat) : Bits10 :=
  { s with b0 := v % 2 == 1, b1 := (v / 2) % 2 == 1, b2 := (v / 4) % 2 == 1,
           b3 := (v / 8) % 2 == 1, b4 := (v / 16) % 2 == 1, b5 := (v / 32) % 2 == 1 }

def corr10 : List Correction → Bits10 → Bool
  | [], _ => false
  | .Z t :: r, s => s.get t ^^ corr10 r s
  | .CZ a b :: r, s => (s.get a && s.get b) ^^ corr10 r s

def runSafe10 : Program → Bits10 → Option Bits10
  | [], s => some s
  | .X t :: r, s => runSafe10 r (s.set t (!s.get t))
  | .CX a t :: r, s => runSafe10 r (s.set t (s.get t ^^ s.get a))
  | .CCX a c t :: r, s => runSafe10 r (s.set t (s.get t ^^ (s.get a && s.get c)))
  | .measureX t c0 c1 :: r, s =>
    let s2 := s.set t false
    if s.get t == (corr10 c1 s2 ^^ corr10 c0 s2) then runSafe10 r s2 else none

private theorem Bits10.get_set (s : Bits10) (t w : Nat) (v : Bool) (ht : t < 10) (hw : w < 10) :
    (s.set t v).get w = if w = t then v else s.get w := by
  interval_cases t <;> interval_cases w <;> rfl

private theorem corr10_eq (cs : List Correction) (s : Bits10) :
    corr10 cs s = corrBit cs s.get := by
  induction cs with
  | nil => rfl
  | cons c rest ih => cases c <;> simp [corr10, corrBit, ih]

private theorem runSafe10_eq (P : Program) (hP : wires P ⊆ Finset.range 10) (s : Bits10) :
    (stepSafe P s.get = true →
      ∃ s', runSafe10 P s = some s' ∧ ∀ q < 10, s'.get q = (run P [] ⟨false, s.get⟩).basis q) := by
  induction P generalizing s with
  | nil => intro _; exact ⟨s, rfl, fun _ _ => rfl⟩
  | cons i rest ih =>
    rw [wires, Finset.union_subset_iff] at hP
    have hi := hP.1; have hr := hP.2
    have hupd : ∀ (t : Nat) (ht : t < 10) (v : Bool),
        ∀ w ∈ Finset.range 10, (s.set t v).get w = writeBit s.get t v w := by
      intro t ht v w hw
      rw [Bits10.get_set s t w v ht (Finset.mem_range.mp hw)]
      by_cases e : w = t
      · subst e; simp [writeBit]
      · simp [writeBit, e]
    intro hs
    cases i with
    | X t =>
      have ht : t < 10 := Finset.mem_range.mp (hi (by simp [Instr.wires]))
      have hs' : stepSafe rest (s.set t (!s.get t)).get = true :=
        (stepSafe_congr rest (Finset.range 10) hr (hupd t ht (!s.get t))).trans hs
      obtain ⟨s', hrun, hget⟩ := ih hr (s.set t (!s.get t)) hs'
      refine ⟨s', hrun, fun q hq => ?_⟩
      have hpa := pool_run_agrees rest (Finset.range 10) hr [] ⟨false, (s.set t (!s.get t)).get⟩
        ⟨false, writeBit s.get t (!s.get t)⟩ rfl (hupd t ht (!s.get t))
      exact (hget q hq).trans (hpa.2 q (Finset.mem_range.mpr hq))
    | CX a t =>
      have ht : t < 10 := Finset.mem_range.mp (hi (by simp [Instr.wires]))
      have hs' : stepSafe rest (s.set t (s.get t ^^ s.get a)).get = true :=
        (stepSafe_congr rest (Finset.range 10) hr (hupd t ht _)).trans hs
      obtain ⟨s', hrun, hget⟩ := ih hr (s.set t (s.get t ^^ s.get a)) hs'
      refine ⟨s', hrun, fun q hq => ?_⟩
      have hpa := pool_run_agrees rest (Finset.range 10) hr [] ⟨false, (s.set t (s.get t ^^ s.get a)).get⟩
        ⟨false, writeBit s.get t (s.get t ^^ s.get a)⟩ rfl (hupd t ht _)
      exact (hget q hq).trans (hpa.2 q (Finset.mem_range.mpr hq))
    | CCX a c t =>
      have ht : t < 10 := Finset.mem_range.mp (hi (by simp [Instr.wires]))
      have hs' : stepSafe rest (s.set t (s.get t ^^ (s.get a && s.get c))).get = true :=
        (stepSafe_congr rest (Finset.range 10) hr (hupd t ht _)).trans hs
      obtain ⟨s', hrun, hget⟩ := ih hr (s.set t (s.get t ^^ (s.get a && s.get c))) hs'
      refine ⟨s', hrun, fun q hq => ?_⟩
      have hpa := pool_run_agrees rest (Finset.range 10) hr [] ⟨false, (s.set t (s.get t ^^ (s.get a && s.get c))).get⟩
        ⟨false, writeBit s.get t (s.get t ^^ (s.get a && s.get c))⟩ rfl (hupd t ht _)
      exact (hget q hq).trans (hpa.2 q (Finset.mem_range.mpr hq))
    | measureX t c0 c1 =>
      rw [Instr.wires, Finset.union_subset_iff, Finset.union_subset_iff] at hi
      have ht : t < 10 := Finset.mem_range.mp (hi.1.1 (Finset.mem_singleton_self t))
      simp only [stepSafe, Bool.and_eq_true] at hs
      have hc0 : corr10 c0 (s.set t false) = corrBit c0 (writeBit s.get t false) :=
        (corr10_eq c0 _).trans (corrBit_congr c0 (Finset.range 10) hi.1.2 (hupd t ht false))
      have hc1 : corr10 c1 (s.set t false) = corrBit c1 (writeBit s.get t false) :=
        (corr10_eq c1 _).trans (corrBit_congr c1 (Finset.range 10) hi.2 (hupd t ht false))
      have hchk : (s.get t == (corr10 c1 (s.set t false) ^^ corr10 c0 (s.set t false))) = true := by
        rw [hc0, hc1]; exact hs.1
      have hs' : stepSafe rest (s.set t false).get = true :=
        (stepSafe_congr rest (Finset.range 10) hr (hupd t ht false)).trans hs.2
      obtain ⟨s', hrun, hget⟩ := ih hr (s.set t false) hs'
      refine ⟨s', by simp only [runSafe10, hchk, ↓reduceIte]; exact hrun, fun q hq => ?_⟩
      simp only [run, List.headD_nil, List.tail_nil, measureAndCorrect, correct_eq]
      rw [congrFun (run_basis_indep_m rest [] [] _ false _) q]
      have hpa := pool_run_agrees rest (Finset.range 10) hr [] ⟨false, (s.set t false).get⟩
        ⟨false, writeBit s.get t false⟩ rfl (hupd t ht false)
      exact (hget q hq).trans (hpa.2 q (Finset.mem_range.mpr hq))

private def d3Nat (i : Nat) : Nat :=
  (#[36, 0, 38, 33, 10, 32, 37, 34, 17, 22, 9, 20, 18, 21, 16, 3,
    4, 8, 6, 41, 2, 40, 5, 42, 25, 54, 1, 52, 26, 53, 24, 11,
    47, 35, 50, 29, 39, 13, 63, 56, 60, 59, 19, 14, 49, 30, 44, 23,
    15, 43, 58, 61, 7, 45, 31, 48, 28, 51, 27, 46, 57, 62, 12, 55]).getD i 0

private def e3SafeNat (i : Nat) : Bool :=
  (#[true, true, true, true, true, true, true, false,
    true, true, true, true, false, false, false, false,
    true, true, true, false, true, true, true, false,
    true, true, true, false, false, false, false, false,
    true, true, true, false, true, true, true, false,
    true, true, true, false, false, false, false, false,
    false, false, false, false, true, true, true, false,
    false, false, false, false, false, false, false, false]).getD i false

private def e3Nat (i : Nat) : Nat :=
  (#[1, 26, 20, 15, 16, 22, 18, 20, 17, 10, 4, 31, 30, 5, 11, 16,
    14, 8, 12, 10, 11, 13, 9, 15, 30, 24, 28, 26, 24, 3, 13, 22,
    5, 3, 7, 1, 0, 6, 2, 4, 21, 19, 23, 17, 14, 21, 27, 0,
    23, 12, 2, 25, 27, 29, 25, 31, 7, 28, 18, 9, 8, 19, 29, 6]).getD i 0

private def fastPre : Program := Rolling1588.dp ++ ParityCodec5New.untwist
private def fastTr (d : Bool) : Program := Rolling1588.rawTransition d 0 ++ Rolling1588.rawTransition d 1
private def fastPost : Program := ParityCodec5New.twist ++ epPrefix

private def trSwap10 (s : Bits10) : Bits10 :=
  ⟨s.b0, s.b1, s.b6, s.b7, s.b8, s.b9, s.b2, s.b3, s.b4, s.b5⟩

private theorem d3_64_ok : ∀ b0 b1 b2 b3 b4 b5 : Bool,
    let s : Bits10 := ⟨b0, b1, b2, b3, b4, b5, false, false, false, false⟩
    runSafe10 Rolling1588.d3 s = some (s.setLo6 (d3Nat s.lo6)) := by decide +kernel

private theorem e3_64_ok : ∀ b0 b1 b2 b3 b4 b5 : Bool,
    let s : Bits10 := ⟨b0, b1, b2, b3, b4, b5, false, false, false, false⟩
    runSafe10 Rolling1588.e3 s = (if e3SafeNat s.lo6 then some (s.setLo6 (e3Nat s.lo6)) else none) := by
  decide +kernel

private theorem trF_eq (s : Bits10) : runSafe10 (fastTr false) s = some (trSwap10 s) := by
  have hl : fastTr false = [.CX 0 8, .CX 8 0, .CX 0 8, .CX 1 9, .CX 9 1, .CX 1 9, .CX 4 8, .CX 8 4, .CX 4 8,
      .CX 5 9, .CX 9 5, .CX 5 9, .CX 2 6, .CX 6 2, .CX 2 6, .CX 3 7, .CX 7 3, .CX 3 7,
      .CX 0 4, .CX 4 0, .CX 0 4, .CX 1 5, .CX 5 1, .CX 1 5] := by decide +kernel
  rw [hl]; cases s with
  | mk b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 =>
    simp only [runSafe10, Bits10.get, Bits10.set, trSwap10]
    congr 1; congr 1 <;> (first | (cases b0 <;> cases b4 <;> cases b8 <;> rfl) | (cases b1 <;> cases b5 <;> cases b9 <;> rfl) | (cases b2 <;> cases b6 <;> rfl) | (cases b3 <;> cases b7 <;> rfl))

private theorem trT_eq (s : Bits10) : runSafe10 (fastTr true) s = some (trSwap10 s) := by
  have hl : fastTr true = [.CX 0 4, .CX 4 0, .CX 0 4, .CX 1 5, .CX 5 1, .CX 1 5, .CX 2 6, .CX 6 2, .CX 2 6,
      .CX 3 7, .CX 7 3, .CX 3 7, .CX 4 8, .CX 8 4, .CX 4 8, .CX 5 9, .CX 9 5, .CX 5 9,
      .CX 0 8, .CX 8 0, .CX 0 8, .CX 1 9, .CX 9 1, .CX 1 9] := by decide +kernel
  rw [hl]; cases s with
  | mk b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 =>
    simp only [runSafe10, Bits10.get, Bits10.set, trSwap10]
    congr 1; congr 1 <;> (first | (cases b0 <;> cases b4 <;> cases b8 <;> rfl) | (cases b1 <;> cases b5 <;> cases b9 <;> rfl) | (cases b2 <;> cases b6 <;> rfl) | (cases b3 <;> cases b7 <;> rfl))

private def fastPreLit : Program :=
  [.CX 6 9, .CX 9 6, .CX 6 9, .CCX 0 3 5, .CCX 5 4 6, .measureX 5 [] [.CZ 0 3],
   .CX 6 0, .CX 6 3, .CX 6 4, .CX 0 7, .CCX 6 7 0, .CX 0 7,
   .CX 3 8, .CCX 6 8 3, .CX 3 8, .CX 4 9, .CCX 6 9 4, .CX 4 9,
   .CCX 8 9 5, .CX 5 6, .CX 5 9, .CX 7 9, .CCX 5 9 7, .CX 7 9,
   .measureX 5 [] [.CZ 6 8], .CX 6 8, .CX 8 9, .X 9]

private def fastPostLit : Program :=
  [.X 9, .CX 8 9, .CX 6 8, .CCX 6 8 5, .CX 7 9, .CCX 5 9 7, .CX 7 9,
   .CX 5 9, .CX 5 6, .measureX 5 [] [.CZ 8 9],
   .CX 0 7, .CCX 6 7 0, .CX 0 7, .CX 3 8, .CCX 6 8 3, .CX 3 8,
   .CX 4 9, .CCX 6 9 4, .CX 4 9, .CX 6 0, .CX 6 3, .CX 6 4]

private def epOldTailLit : Program :=
  [.CCX 0 3 5, .measureX 6 [] [.CZ 5 4], .measureX 5 [] [.CZ 0 3], .CX 6 9, .CX 9 6, .CX 6 9]

private theorem fastPre_eq_lit : fastPre = fastPreLit := by decide +kernel
private theorem fastPost_eq_lit : fastPost = fastPostLit := by decide +kernel

private theorem runSafe10_append (A B : Program) (s : Bits10) :
    runSafe10 (A ++ B) s = (runSafe10 A s).bind (runSafe10 B) := by
  induction A generalizing s with
  | nil => rfl
  | cons g r ih =>
    cases g with
    | X t => exact ih _
    | CX a t => exact ih _
    | CCX a c t => exact ih _
    | measureX t c0 c1 =>
      simp only [List.cons_append, runSafe10]
      split_ifs
      · exact ih _
      · rfl

private def preC1 : Program := [.CX 6 9, .CX 9 6, .CX 6 9, .CCX 0 3 5, .CCX 5 4 6, .measureX 5 [] [.CZ 0 3]]
private def preC2 : Program := [.CX 6 0, .CX 6 3, .CX 6 4, .CX 0 7, .CCX 6 7 0, .CX 0 7,
  .CX 3 8, .CCX 6 8 3, .CX 3 8, .CX 4 9, .CCX 6 9 4, .CX 4 9]
private def preC3 : Program := [.CCX 8 9 5, .CX 5 6, .CX 5 9, .CX 7 9, .CCX 5 9 7, .CX 7 9,
  .measureX 5 [] [.CZ 6 8], .CX 6 8, .CX 8 9, .X 9]

private def postC1 : Program := [.X 9, .CX 8 9, .CX 6 8, .CCX 6 8 5, .CX 7 9, .CCX 5 9 7, .CX 7 9,
  .CX 5 9, .CX 5 6, .measureX 5 [] [.CZ 8 9]]
private def postC2 : Program := [.CX 0 7, .CCX 6 7 0, .CX 0 7, .CX 3 8, .CCX 6 8 3, .CX 3 8,
  .CX 4 9, .CCX 6 9 4, .CX 4 9, .CX 6 0, .CX 6 3, .CX 6 4]

private def stepPre1 (s : Bits10) : Option Bits10 :=
  let b9 := s.b9 ^^ s.b6
  let b6 := s.b6 ^^ b9
  let b9 := b9 ^^ b6
  let b5 := s.b5 ^^ (s.b0 && s.b3)
  let b6 := b6 ^^ (b5 && s.b4)
  if b5 == (s.b0 && s.b3) then
    some ⟨s.b0, s.b1, s.b2, s.b3, s.b4, false, b6, s.b7, s.b8, b9⟩
  else none

private def stepPre2 (s : Bits10) : Bits10 :=
  let b0 := s.b0 ^^ s.b6
  let b3 := s.b3 ^^ s.b6
  let b4 := s.b4 ^^ s.b6
  let b7 := s.b7 ^^ b0
  let b0 := b0 ^^ (s.b6 && b7)
  let b7 := b7 ^^ b0
  let b8 := s.b8 ^^ b3
  let b3 := b3 ^^ (s.b6 && b8)
  let b8 := b8 ^^ b3
  let b9 := s.b9 ^^ b4
  let b4 := b4 ^^ (s.b6 && b9)
  let b9 := b9 ^^ b4
  ⟨b0, s.b1, s.b2, b3, b4, s.b5, s.b6, b7, b8, b9⟩

private def stepPre3 (s : Bits10) : Option Bits10 :=
  let b5 := s.b5 ^^ (s.b8 && s.b9)
  let b6 := s.b6 ^^ b5
  let b9 := s.b9 ^^ b5
  let b9 := b9 ^^ s.b7
  let b7 := s.b7 ^^ (b5 && b9)
  let b9 := b9 ^^ b7
  if b5 == (b6 && s.b8) then
    let b8 := s.b8 ^^ b6
    let b9 := !(b9 ^^ b8)
    some ⟨s.b0, s.b1, s.b2, s.b3, s.b4, false, b6, b7, b8, b9⟩
  else none

private def stepPost1 (s : Bits10) : Option Bits10 :=
  let b9 := !s.b9
  let b9 := b9 ^^ s.b8
  let b8 := s.b8 ^^ s.b6
  let b5 := s.b5 ^^ (s.b6 && b8)
  let b9 := b9 ^^ s.b7
  let b7 := s.b7 ^^ (b5 && b9)
  let b9 := b9 ^^ b7
  let b9 := b9 ^^ b5
  let b6 := s.b6 ^^ b5
  if b5 == (b8 && b9) then
    some ⟨s.b0, s.b1, s.b2, s.b3, s.b4, false, b6, b7, b8, b9⟩
  else none

private def stepPost2 (s : Bits10) : Bits10 :=
  let b7 := s.b7 ^^ s.b0
  let b0 := s.b0 ^^ (s.b6 && b7)
  let b7 := b7 ^^ b0
  let b8 := s.b8 ^^ s.b3
  let b3 := s.b3 ^^ (s.b6 && b8)
  let b8 := b8 ^^ b3
  let b9 := s.b9 ^^ s.b4
  let b4 := s.b4 ^^ (s.b6 && b9)
  let b9 := b9 ^^ b4
  let b0 := b0 ^^ s.b6
  let b3 := b3 ^^ s.b6
  let b4 := b4 ^^ s.b6
  ⟨b0, s.b1, s.b2, b3, b4, s.b5, s.b6, b7, b8, b9⟩

private def stepFastPre (s : Bits10) : Option Bits10 :=
  match stepPre1 s with
  | none => none
  | some s1 => stepPre3 (stepPre2 s1)

private def stepFastPost (s : Bits10) : Option Bits10 :=
  match stepPost1 s with
  | none => none
  | some s1 => some (stepPost2 s1)

private def stepEpOldTailOk (s : Bits10) : Bool :=
  !s.b5 && (s.b6 == ((s.b0 && s.b3) && s.b4))

private theorem stepPre1_eq (s : Bits10) : runSafe10 preC1 s = stepPre1 s := by
  rcases s with ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9⟩
  simp only [preC1, runSafe10, stepPre1, Bits10.get, Bits10.set, corr10, Bool.xor_false]

private theorem stepPre2_eq (s : Bits10) : runSafe10 preC2 s = some (stepPre2 s) := by
  rcases s with ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9⟩
  rfl

private theorem stepPre3_eq (s : Bits10) : runSafe10 preC3 s = stepPre3 s := by
  rcases s with ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9⟩
  simp only [preC3, runSafe10, stepPre3, Bits10.get, Bits10.set, corr10, Bool.xor_false]

private theorem stepPost1_eq (s : Bits10) : runSafe10 postC1 s = stepPost1 s := by
  rcases s with ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9⟩
  simp only [postC1, runSafe10, stepPost1, Bits10.get, Bits10.set, corr10, Bool.xor_false]

private theorem stepPost2_eq (s : Bits10) : runSafe10 postC2 s = some (stepPost2 s) := by
  rcases s with ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9⟩
  rfl

private theorem stepFastPre_eq (s : Bits10) : runSafe10 fastPreLit s = stepFastPre s := by
  have h : fastPreLit = preC1 ++ (preC2 ++ preC3) := rfl
  rw [h, runSafe10_append, stepPre1_eq, stepFastPre]
  cases stepPre1 s with
  | none => rfl
  | some s1 => simp only [Option.bind_some, runSafe10_append, stepPre2_eq, stepPre3_eq]

private theorem stepFastPost_eq (s : Bits10) : runSafe10 fastPostLit s = stepFastPost s := by
  have h : fastPostLit = postC1 ++ postC2 := rfl
  rw [h, runSafe10_append, stepPost1_eq, stepFastPost]
  cases stepPost1 s with
  | none => rfl
  | some s1 => simp only [Option.bind_some, stepPost2_eq]

private theorem stepEpOldTail_eq (s : Bits10) : (runSafe10 epOldTailLit s).isSome = stepEpOldTailOk s := by
  rcases s with ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9⟩
  simp only [epOldTailLit, runSafe10, stepEpOldTailOk, Bits10.get, Bits10.set, corr10, Bool.xor_false]
  cases b5 <;> cases b6 <;> cases b0 <;> cases b3 <;> cases b4 <;> rfl

private structure B6 where
  a0 : Bool
  a1 : Bool
  a2 : Bool
  a3 : Bool
  a4 : Bool
  a5 : Bool
  deriving DecidableEq

private def d3B : Bool → Bool → Bool → Bool → Bool → Bool → B6
  | false, false, false, false, false, false => ⟨false, false, true, false, false, true⟩
  | true, false, false, false, false, false => ⟨false, false, false, false, false, false⟩
  | false, true, false, false, false, false => ⟨false, true, true, false, false, true⟩
  | true, true, false, false, false, false => ⟨true, false, false, false, false, true⟩
  | false, false, true, false, false, false => ⟨false, true, false, true, false, false⟩
  | true, false, true, false, false, false => ⟨false, false, false, false, false, true⟩
  | false, true, true, false, false, false => ⟨true, false, true, false, false, true⟩
  | true, true, true, false, false, false => ⟨false, true, false, false, false, true⟩
  | false, false, false, true, false, false => ⟨true, false, false, false, true, false⟩
  | true, false, false, true, false, false => ⟨false, true, true, false, true, false⟩
  | false, true, false, true, false, false => ⟨true, false, false, true, false, false⟩
  | true, true, false, true, false, false => ⟨false, false, true, false, true, false⟩
  | false, false, true, true, false, false => ⟨false, true, false, false, true, false⟩
  | true, false, true, true, false, false => ⟨true, false, true, false, true, false⟩
  | false, true, true, true, false, false => ⟨false, false, false, false, true, false⟩
  | true, true, true, true, false, false => ⟨true, true, false, false, false, false⟩
  | false, false, false, false, true, false => ⟨false, false, true, false, false, false⟩
  | true, false, false, false, true, false => ⟨false, false, false, true, false, false⟩
  | false, true, false, false, true, false => ⟨false, true, true, false, false, false⟩
  | true, true, false, false, true, false => ⟨true, false, false, true, false, true⟩
  | false, false, true, false, true, false => ⟨false, true, false, false, false, false⟩
  | true, false, true, false, true, false => ⟨false, false, false, true, false, true⟩
  | false, true, true, false, true, false => ⟨true, false, true, false, false, false⟩
  | true, true, true, false, true, false => ⟨false, true, false, true, false, true⟩
  | false, false, false, true, true, false => ⟨true, false, false, true, true, false⟩
  | true, false, false, true, true, false => ⟨false, true, true, false, true, true⟩
  | false, true, false, true, true, false => ⟨true, false, false, false, false, false⟩
  | true, true, false, true, true, false => ⟨false, false, true, false, true, true⟩
  | false, false, true, true, true, false => ⟨false, true, false, true, true, false⟩
  | true, false, true, true, true, false => ⟨true, false, true, false, true, true⟩
  | false, true, true, true, true, false => ⟨false, false, false, true, true, false⟩
  | true, true, true, true, true, false => ⟨true, true, false, true, false, false⟩
  | false, false, false, false, false, true => ⟨true, true, true, true, false, true⟩
  | true, false, false, false, false, true => ⟨true, true, false, false, false, true⟩
  | false, true, false, false, false, true => ⟨false, true, false, false, true, true⟩
  | true, true, false, false, false, true => ⟨true, false, true, true, true, false⟩
  | false, false, true, false, false, true => ⟨true, true, true, false, false, true⟩
  | true, false, true, false, false, true => ⟨true, false, true, true, false, false⟩
  | false, true, true, false, false, true => ⟨true, true, true, true, true, true⟩
  | true, true, true, false, false, true => ⟨false, false, false, true, true, true⟩
  | false, false, false, true, false, true => ⟨false, false, true, true, true, true⟩
  | true, false, false, true, false, true => ⟨true, true, false, true, true, true⟩
  | false, true, false, true, false, true => ⟨true, true, false, false, true, false⟩
  | true, true, false, true, false, true => ⟨false, true, true, true, false, false⟩
  | false, false, true, true, false, true => ⟨true, false, false, false, true, true⟩
  | true, false, true, true, false, true => ⟨false, true, true, true, true, false⟩
  | false, true, true, true, false, true => ⟨false, false, true, true, false, true⟩
  | true, true, true, true, false, true => ⟨true, true, true, false, true, false⟩
  | false, false, false, false, true, true => ⟨true, true, true, true, false, false⟩
  | true, false, false, false, true, true => ⟨true, true, false, true, false, true⟩
  | false, true, false, false, true, true => ⟨false, true, false, true, true, true⟩
  | true, true, false, false, true, true => ⟨true, false, true, true, true, true⟩
  | false, false, true, false, true, true => ⟨true, true, true, false, false, false⟩
  | true, false, true, false, true, true => ⟨true, false, true, true, false, true⟩
  | false, true, true, false, true, true => ⟨true, true, true, true, true, false⟩
  | true, true, true, false, true, true => ⟨false, false, false, false, true, true⟩
  | false, false, false, true, true, true => ⟨false, false, true, true, true, false⟩
  | true, false, false, true, true, true => ⟨true, true, false, false, true, true⟩
  | false, true, false, true, true, true => ⟨true, true, false, true, true, false⟩
  | true, true, false, true, true, true => ⟨false, true, true, true, false, true⟩
  | false, false, true, true, true, true => ⟨true, false, false, true, true, true⟩
  | true, false, true, true, true, true => ⟨false, true, true, true, true, true⟩
  | false, true, true, true, true, true => ⟨false, false, true, true, false, false⟩
  | true, true, true, true, true, true => ⟨true, true, true, false, true, true⟩

private def e3B : Bool → Bool → Bool → Bool → Bool → Bool → Option B6
  | false, false, false, false, false, false => some ⟨true, false, false, false, false, false⟩
  | true, false, false, false, false, false => some ⟨false, true, false, true, true, false⟩
  | false, true, false, false, false, false => some ⟨false, false, true, false, true, false⟩
  | true, true, false, false, false, false => some ⟨true, true, true, true, false, false⟩
  | false, false, true, false, false, false => some ⟨false, false, false, false, true, false⟩
  | true, false, true, false, false, false => some ⟨false, true, true, false, true, false⟩
  | false, true, true, false, false, false => some ⟨false, true, false, false, true, false⟩
  | true, true, true, false, false, false => none
  | false, false, false, true, false, false => some ⟨true, false, false, false, true, false⟩
  | true, false, false, true, false, false => some ⟨false, true, false, true, false, false⟩
  | false, true, false, true, false, false => some ⟨false, false, true, false, false, false⟩
  | true, true, false, true, false, false => some ⟨true, true, true, true, true, false⟩
  | false, false, true, true, false, false => none
  | true, false, true, true, false, false => none
  | false, true, true, true, false, false => none
  | true, true, true, true, false, false => none
  | false, false, false, false, true, false => some ⟨false, true, true, true, false, false⟩
  | true, false, false, false, true, false => some ⟨false, false, false, true, false, false⟩
  | false, true, false, false, true, false => some ⟨false, false, true, true, false, false⟩
  | true, true, false, false, true, false => none
  | false, false, true, false, true, false => some ⟨true, true, false, true, false, false⟩
  | true, false, true, false, true, false => some ⟨true, false, true, true, false, false⟩
  | false, true, true, false, true, false => some ⟨true, false, false, true, false, false⟩
  | true, true, true, false, true, false => none
  | false, false, false, true, true, false => some ⟨false, true, true, true, true, false⟩
  | true, false, false, true, true, false => some ⟨false, false, false, true, true, false⟩
  | false, true, false, true, true, false => some ⟨false, false, true, true, true, false⟩
  | true, true, false, true, true, false => none
  | false, false, true, true, true, false => none
  | true, false, true, true, true, false => none
  | false, true, true, true, true, false => none
  | true, true, true, true, true, false => none
  | false, false, false, false, false, true => some ⟨true, false, true, false, false, false⟩
  | true, false, false, false, false, true => some ⟨true, true, false, false, false, false⟩
  | false, true, false, false, false, true => some ⟨true, true, true, false, false, false⟩
  | true, true, false, false, false, true => none
  | false, false, true, false, false, true => some ⟨false, false, false, false, false, false⟩
  | true, false, true, false, false, true => some ⟨false, true, true, false, false, false⟩
  | false, true, true, false, false, true => some ⟨false, true, false, false, false, false⟩
  | true, true, true, false, false, true => none
  | false, false, false, true, false, true => some ⟨true, false, true, false, true, false⟩
  | true, false, false, true, false, true => some ⟨true, true, false, false, true, false⟩
  | false, true, false, true, false, true => some ⟨true, true, true, false, true, false⟩
  | true, true, false, true, false, true => none
  | false, false, true, true, false, true => none
  | true, false, true, true, false, true => none
  | false, true, true, true, false, true => none
  | true, true, true, true, false, true => none
  | false, false, false, false, true, true => none
  | true, false, false, false, true, true => none
  | false, true, false, false, true, true => none
  | true, true, false, false, true, true => none
  | false, false, true, false, true, true => some ⟨true, true, false, true, true, false⟩
  | true, false, true, false, true, true => some ⟨true, false, true, true, true, false⟩
  | false, true, true, false, true, true => some ⟨true, false, false, true, true, false⟩
  | true, true, true, false, true, true => none
  | false, false, false, true, true, true => none
  | true, false, false, true, true, true => none
  | false, true, false, true, true, true => none
  | true, true, false, true, true, true => none
  | false, false, true, true, true, true => none
  | true, false, true, true, true, true => none
  | false, true, true, true, true, true => none
  | true, true, true, true, true, true => none

private theorem d3B_eq (b0 b1 b2 b3 b4 b5 : Bool) :
    let s : Bits10 := ⟨b0, b1, b2, b3, b4, b5, false, false, false, false⟩
    let r := s.setLo6 (d3Nat s.lo6)
    d3B b0 b1 b2 b3 b4 b5 = ⟨r.b0, r.b1, r.b2, r.b3, r.b4, r.b5⟩ := by
  revert b0 b1 b2 b3 b4 b5; decide +kernel

private theorem e3B_eq (b0 b1 b2 b3 b4 b5 : Bool) :
    let s : Bits10 := ⟨b0, b1, b2, b3, b4, b5, false, false, false, false⟩
    let r := s.setLo6 (e3Nat s.lo6)
    e3B b0 b1 b2 b3 b4 b5 = (if e3SafeNat s.lo6 then some ⟨r.b0, r.b1, r.b2, r.b3, r.b4, r.b5⟩ else none) := by
  revert b0 b1 b2 b3 b4 b5; decide +kernel

private def checkFast10 (s : Bits10) : Bool :=
  match stepFastPre s with
  | none => true
  | some s1 =>
    let d := d3B s1.b0 s1.b1 s1.b2 s1.b3 s1.b4 s1.b5
    match e3B d.a0 d.a1 s1.b6 s1.b7 s1.b8 s1.b9 with
    | none => true
    | some e =>
      let s4 : Bits10 := ⟨e.a0, e.a1, e.a2, e.a3, e.a4, e.a5, d.a2, d.a3, d.a4, d.a5⟩
      match stepFastPost s4 with
      | none => true
      | some s5 =>
        if stepEpOldTailOk s5 then (s.b0 && s.b3) == (s5.b0 && s5.b3) else true

private theorem local_anc03_fast_check_b5 : ∀ b0 b1 b2 b3 b4 b6 b7 b8 b9 : Bool,
    checkFast10 ⟨b0, b1, b2, b3, b4, false, b6, b7, b8, b9⟩ = true := by decide +kernel

private theorem local_anc03_fast_check : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool,
    checkFast10 ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ = true := by
  intro b0 b1 b2 b3 b4 b5 b6 b7 b8 b9
  cases b5
  · exact local_anc03_fast_check_b5 b0 b1 b2 b3 b4 b6 b7 b8 b9
  · have hnone : stepFastPre ⟨b0, b1, b2, b3, b4, true, b6, b7, b8, b9⟩ = none := by
      unfold stepFastPre stepPre1
      have hf : ((true ^^ (b0 && b3)) == (b0 && b3)) = false := by cases b0 <;> cases b3 <;> rfl
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
    simp only [checkFast10, hnone]

private theorem dp_split_eq : Rolling1588.dp = dpOldHead ++ dpRest := by decide +kernel
private theorem ep_split_eq : Rolling1588.ep = epPrefix ++ epOldTail := by decide +kernel
private theorem dpOldHead_eq : dpOldHead = [.CX 6 9, .CX 9 6, .CX 6 9, .CCX 0 3 5, .CCX 5 4 6, .measureX 5 [] [.CZ 0 3]] := by decide +kernel
private theorem epOldTail_eq : epOldTail = epOldTailLit := by decide +kernel

private theorem mem_instrWiresList_iff (i : Instr) (q : Wire) :
    q ∈ OddFullPass.instrWiresList i ↔ q ∈ i.wires := by
  have h1 := OddFullPass.mem_wires_iff_flatMap [i] q
  simp only [wires, Finset.union_empty, List.flatMap_cons, List.flatMap_nil, List.append_nil] at h1
  exact h1.symm

private theorem wires_sub_range_of_all (P : Program) (n : Nat)
    (h : P.all (fun i => (OddFullPass.instrWiresList i).all (fun q => Nat.blt q n)) = true) :
    wires P ⊆ Finset.range n := by
  intro q hq
  obtain ⟨i, hi, hqi⟩ := mem_wires_iff.mp hq
  have h1 := List.all_eq_true.mp h i hi
  have h2 := List.all_eq_true.mp h1 q ((mem_instrWiresList_iff i q).mpr hqi)
  exact Finset.mem_range.mpr (Nat.blt_eq.mp h2)

private theorem local_support :
    wires dpOldHead ⊆ Finset.range 10 ∧
    wires epOldTail ⊆ Finset.range 10 ∧
    wires (localMid true) ⊆ Finset.range 10 ∧
    wires (localMid false) ⊆ Finset.range 10 ∧
    wires (dpRest ++ ParityCodec5New.untwist ++ Rolling1588.d3) ⊆ Finset.range 10 ∧
    wires (Rolling1588.e3 ++ ParityCodec5New.twist ++ epPrefix) ⊆ Finset.range 10 := by
  refine ⟨wires_sub_range_of_all _ 10 (by decide +kernel),
          wires_sub_range_of_all _ 10 (by decide +kernel),
          wires_sub_range_of_all _ 10 (by decide +kernel),
          wires_sub_range_of_all _ 10 (by decide +kernel),
          wires_sub_range_of_all _ 10 (by decide +kernel),
          wires_sub_range_of_all _ 10 (by decide +kernel)⟩

private theorem d3_e3_range6 :
    wires Rolling1588.d3 ⊆ Finset.range 6 ∧
    wires Rolling1588.e3 ⊆ Finset.range 6 ∧
    wires fastPre ⊆ Finset.range 10 ∧
    wires (fastTr true) ⊆ Finset.range 10 ∧
    wires (fastTr false) ⊆ Finset.range 10 ∧
    wires fastPost ⊆ Finset.range 10 := by
  refine ⟨wires_sub_range_of_all _ 6 (by decide +kernel),
          wires_sub_range_of_all _ 6 (by decide +kernel),
          wires_sub_range_of_all _ 10 (by decide +kernel),
          wires_sub_range_of_all _ 10 (by decide +kernel),
          wires_sub_range_of_all _ 10 (by decide +kernel),
          wires_sub_range_of_all _ 10 (by decide +kernel)⟩

private theorem checkFast10_sound (s0 s1 s5 s6 : Bits10)
    (h1 : runSafe10 fastPre s0 = some s1)
    (h2 : e3SafeNat (trSwap10 (s1.setLo6 (d3Nat s1.lo6))).lo6 = true)
    (h3 : runSafe10 fastPost ((trSwap10 (s1.setLo6 (d3Nat s1.lo6))).setLo6 (e3Nat (trSwap10 (s1.setLo6 (d3Nat s1.lo6))).lo6)) = some s5)
    (h4 : runSafe10 epOldTail s5 = some s6)
    (hc : checkFast10 s0 = true) :
    (s0.b0 && s0.b3) = (s5.b0 && s5.b3) := by
  unfold checkFast10 at hc
  rw [fastPre_eq_lit, stepFastPre_eq] at h1
  rw [fastPost_eq_lit, stepFastPost_eq] at h3
  rw [epOldTail_eq] at h4
  have h4b : stepEpOldTailOk s5 = true := by rw [← stepEpOldTail_eq, h4]; rfl
  rw [h1] at hc
  dsimp only at hc
  have hd_eq : d3B s1.b0 s1.b1 s1.b2 s1.b3 s1.b4 s1.b5 =
      ⟨(s1.setLo6 (d3Nat s1.lo6)).b0, (s1.setLo6 (d3Nat s1.lo6)).b1,
       (s1.setLo6 (d3Nat s1.lo6)).b2, (s1.setLo6 (d3Nat s1.lo6)).b3,
       (s1.setLo6 (d3Nat s1.lo6)).b4, (s1.setLo6 (d3Nat s1.lo6)).b5⟩ :=
    d3B_eq s1.b0 s1.b1 s1.b2 s1.b3 s1.b4 s1.b5
  rw [hd_eq] at hc
  dsimp only at hc
  let s3 := trSwap10 (s1.setLo6 (d3Nat s1.lo6))
  have he_eq : e3B (s1.setLo6 (d3Nat s1.lo6)).b0 (s1.setLo6 (d3Nat s1.lo6)).b1 s1.b6 s1.b7 s1.b8 s1.b9 =
      some ⟨(s3.setLo6 (e3Nat s3.lo6)).b0, (s3.setLo6 (e3Nat s3.lo6)).b1,
            (s3.setLo6 (e3Nat s3.lo6)).b2, (s3.setLo6 (e3Nat s3.lo6)).b3,
            (s3.setLo6 (e3Nat s3.lo6)).b4, (s3.setLo6 (e3Nat s3.lo6)).b5⟩ := by
    have h := e3B_eq (s1.setLo6 (d3Nat s1.lo6)).b0 (s1.setLo6 (d3Nat s1.lo6)).b1 s1.b6 s1.b7 s1.b8 s1.b9
    have hs3 : (⟨(s1.setLo6 (d3Nat s1.lo6)).b0, (s1.setLo6 (d3Nat s1.lo6)).b1, s1.b6, s1.b7, s1.b8, s1.b9, false, false, false, false⟩ : Bits10).lo6 = s3.lo6 := rfl
    dsimp only at h
    rw [hs3, if_pos h2] at h
    exact h
  rw [he_eq] at hc
  dsimp only at hc
  have hs4_eq : (⟨(s3.setLo6 (e3Nat s3.lo6)).b0, (s3.setLo6 (e3Nat s3.lo6)).b1,
      (s3.setLo6 (e3Nat s3.lo6)).b2, (s3.setLo6 (e3Nat s3.lo6)).b3,
      (s3.setLo6 (e3Nat s3.lo6)).b4, (s3.setLo6 (e3Nat s3.lo6)).b5,
      (s1.setLo6 (d3Nat s1.lo6)).b2, (s1.setLo6 (d3Nat s1.lo6)).b3,
      (s1.setLo6 (d3Nat s1.lo6)).b4, (s1.setLo6 (d3Nat s1.lo6)).b5⟩ : Bits10) = s3.setLo6 (e3Nat s3.lo6) := rfl
  rw [hs4_eq, h3] at hc
  simp only [h4b, ↓reduceIte] at hc
  exact beq_iff_eq.mp hc

theorem local_anc03_invariant (d : Bool) (b : BasisState)
    (hs : stepSafe (localFull d) b = true) :
    (b 0 && b 3) =
      ((run (dpOldHead ++ localMid d) [] ⟨false, b⟩).basis 0 &&
       (run (dpOldHead ++ localMid d) [] ⟨false, b⟩).basis 3) := by
  let s0 : Bits10 := ⟨b 0, b 1, b 2, b 3, b 4, b 5, b 6, b 7, b 8, b 9⟩
  have hs0_get : ∀ q < 10, s0.get q = b q := by intro q hq; interval_cases q <;> rfl
  have htr_sub : wires (fastTr d) ⊆ Finset.range 10 := by
    cases d; exact d3_e3_range6.2.2.2.2.1; exact d3_e3_range6.2.2.2.1
  have hpre_sub : wires fastPre ⊆ Finset.range 10 := d3_e3_range6.2.2.1
  have hpost_sub : wires fastPost ⊆ Finset.range 10 := d3_e3_range6.2.2.2.2.2
  have hlf_split : localFull d = fastPre ++ Rolling1588.d3 ++ fastTr d ++ Rolling1588.e3 ++ fastPost ++ epOldTail := by
    simp only [localFull, localMid, fastPre, fastTr, fastPost, dp_split_eq, List.append_assoc]
  have hdm_split : dpOldHead ++ localMid d = fastPre ++ Rolling1588.d3 ++ fastTr d ++ Rolling1588.e3 ++ fastPost := by
    simp only [localMid, fastPre, fastTr, fastPost, dp_split_eq, List.append_assoc]
  have hsubFull : wires (localFull d) ⊆ Finset.range 10 := by
    unfold localFull
    rw [wires_append, wires_append]
    have hm : wires (localMid d) ⊆ Finset.range 10 := by cases d <;> [exact local_support.2.2.2.1; exact local_support.2.2.1]
    exact Finset.union_subset (Finset.union_subset local_support.1 hm) local_support.2.1
  have hsx : stepSafe (localFull d) s0.get = true :=
    (stepSafe_congr (localFull d) (Finset.range 10) hsubFull (fun w hw => hs0_get w (Finset.mem_range.mp hw))).trans hs
  rw [hlf_split, stepSafe_append, stepSafe_append, stepSafe_append, stepSafe_append, stepSafe_append] at hsx
  simp only [Bool.and_eq_true] at hsx
  rcases hsx with ⟨⟨⟨⟨⟨hsPre, hsD3⟩, hsTr⟩, hsE3⟩, hsPost⟩, hsTail⟩
  obtain ⟨s1, hs1_run, hs1_get⟩ := runSafe10_eq fastPre hpre_sub s0 hsPre
  let s1z : Bits10 := ⟨s1.b0, s1.b1, s1.b2, s1.b3, s1.b4, s1.b5, false, false, false, false⟩
  have hs1z_agree : ∀ w ∈ Finset.range 6, s1z.get w = s1.get w := by
    intro w hw; have := Finset.mem_range.mp hw; interval_cases w <;> rfl
  have hsD3_z : stepSafe Rolling1588.d3 s1z.get = true :=
    (stepSafe_congr Rolling1588.d3 (Finset.range 6) d3_e3_range6.1 (fun w hw =>
      (hs1z_agree w hw).trans (hs1_get w (Nat.lt_trans (Finset.mem_range.mp hw) (by decide))))).trans hsD3
  obtain ⟨s2z, hs2z_run, hs2z_get⟩ := runSafe10_eq Rolling1588.d3
    (d3_e3_range6.1.trans (Finset.range_mono (by decide))) s1z hsD3_z
  have hs2z_eq : s2z = s1z.setLo6 (d3Nat s1.lo6) := by
    have h := d3_64_ok s1.b0 s1.b1 s1.b2 s1.b3 s1.b4 s1.b5
    change runSafe10 Rolling1588.d3 s1z = some (s1z.setLo6 (d3Nat s1.lo6)) at h
    exact Option.some.inj (hs2z_run.symm.trans h)
  let s2 : Bits10 := s1.setLo6 (d3Nat s1.lo6)
  have hs2_get : ∀ q < 10, s2.get q = (run (fastPre ++ Rolling1588.d3) [] ⟨false, s0.get⟩).basis q := by
    intro q hq
    rw [run_append, List.take_nil, List.drop_nil,
        congrFun (run_basis_indep_m Rolling1588.d3 [] [] (run fastPre [] ⟨false, s0.get⟩).phase false _) q]
    by_cases hq6 : q < 6
    · have h1 : s2.get q = s2z.get q := by rw [hs2z_eq]; interval_cases q <;> rfl
      have hpa := pool_run_agrees Rolling1588.d3 (Finset.range 6) d3_e3_range6.1 [] ⟨false, s1z.get⟩
        ⟨false, (run fastPre [] ⟨false, s0.get⟩).basis⟩ rfl
        (fun w hw => (hs1z_agree w hw).trans (hs1_get w (Nat.lt_trans (Finset.mem_range.mp hw) (by decide))))
      exact h1.trans ((hs2z_get q hq).trans (hpa.2 q (Finset.mem_range.mpr hq6)))
    · have h1 : s2.get q = s1.get q := by interval_cases q <;> rfl
      have hnot : q ∉ wires Rolling1588.d3 := fun hm => hq6 (Finset.mem_range.mp (d3_e3_range6.1 hm))
      rw [run_preserves_outside _ _ _ q hnot]; exact h1.trans (hs1_get q hq)
  have hsTr_2 : stepSafe (fastTr d) s2.get = true :=
    (stepSafe_congr (fastTr d) (Finset.range 10) htr_sub (fun w hw => hs2_get w (Finset.mem_range.mp hw))).trans hsTr
  obtain ⟨s3, hs3_run, hs3_get⟩ := runSafe10_eq (fastTr d) htr_sub s2 hsTr_2
  have hs3_eq : s3 = trSwap10 s2 := by
    have h : runSafe10 (fastTr d) s2 = some (trSwap10 s2) := by cases d; exact trF_eq s2; exact trT_eq s2
    exact Option.some.inj (hs3_run.symm.trans h)
  have hs3_b : ∀ q < 10, (trSwap10 s2).get q = (run (fastPre ++ Rolling1588.d3 ++ fastTr d) [] ⟨false, s0.get⟩).basis q := by
    intro q hq
    rw [← hs3_eq, run_append, List.take_nil, List.drop_nil,
        congrFun (run_basis_indep_m (fastTr d) [] [] (run (fastPre ++ Rolling1588.d3) [] ⟨false, s0.get⟩).phase false _) q]
    have hpa := pool_run_agrees (fastTr d) (Finset.range 10) htr_sub [] ⟨false, s2.get⟩
      ⟨false, (run (fastPre ++ Rolling1588.d3) [] ⟨false, s0.get⟩).basis⟩ rfl
      (fun w hw => hs2_get w (Finset.mem_range.mp hw))
    exact (hs3_get q hq).trans (hpa.2 q (Finset.mem_range.mpr hq))
  let s3v : Bits10 := trSwap10 s2
  let s3z : Bits10 := ⟨s3v.b0, s3v.b1, s3v.b2, s3v.b3, s3v.b4, s3v.b5, false, false, false, false⟩
  have hs3z_agree : ∀ w ∈ Finset.range 6, s3z.get w = s3v.get w := by
    intro w hw; have := Finset.mem_range.mp hw; interval_cases w <;> rfl
  have hsE3_z : stepSafe Rolling1588.e3 s3z.get = true :=
    (stepSafe_congr Rolling1588.e3 (Finset.range 6) d3_e3_range6.2.1 (fun w hw =>
      (hs3z_agree w hw).trans (hs3_b w (Nat.lt_trans (Finset.mem_range.mp hw) (by decide))))).trans hsE3
  obtain ⟨s4z, hs4z_run, hs4z_get⟩ := runSafe10_eq Rolling1588.e3
    (d3_e3_range6.2.1.trans (Finset.range_mono (by decide))) s3z hsE3_z
  have he3_h := e3_64_ok s3v.b0 s3v.b1 s3v.b2 s3v.b3 s3v.b4 s3v.b5
  change runSafe10 Rolling1588.e3 s3z =
    (if e3SafeNat s3v.lo6 then some (s3z.setLo6 (e3Nat s3v.lo6)) else none) at he3_h
  have he3_safe : e3SafeNat s3v.lo6 = true := by
    cases hsf : e3SafeNat s3v.lo6
    · simp only [hsf, Bool.false_eq_true, ↓reduceIte] at he3_h
      have hc := hs4z_run.symm.trans he3_h
      cases hc
    · rfl
  have hs4z_eq : s4z = s3z.setLo6 (e3Nat s3v.lo6) := by
    simp only [he3_safe, ↓reduceIte] at he3_h
    exact Option.some.inj (hs4z_run.symm.trans he3_h)
  let s4 : Bits10 := s3v.setLo6 (e3Nat s3v.lo6)
  have hs4_get : ∀ q < 10, s4.get q =
      (run (fastPre ++ Rolling1588.d3 ++ fastTr d ++ Rolling1588.e3) [] ⟨false, s0.get⟩).basis q := by
    intro q hq
    rw [run_append, List.take_nil, List.drop_nil,
        congrFun (run_basis_indep_m Rolling1588.e3 [] [] (run (fastPre ++ Rolling1588.d3 ++ fastTr d) [] ⟨false, s0.get⟩).phase false _) q]
    by_cases hq6 : q < 6
    · have h1 : s4.get q = s4z.get q := by rw [hs4z_eq]; interval_cases q <;> rfl
      have hpa := pool_run_agrees Rolling1588.e3 (Finset.range 6) d3_e3_range6.2.1 [] ⟨false, s3z.get⟩
        ⟨false, (run (fastPre ++ Rolling1588.d3 ++ fastTr d) [] ⟨false, s0.get⟩).basis⟩ rfl
        (fun w hw => (hs3z_agree w hw).trans (hs3_b w (Nat.lt_trans (Finset.mem_range.mp hw) (by decide))))
      exact h1.trans ((hs4z_get q hq).trans (hpa.2 q (Finset.mem_range.mpr hq6)))
    · have h1 : s4.get q = s3v.get q := by interval_cases q <;> rfl
      have hnot : q ∉ wires Rolling1588.e3 := fun hm => hq6 (Finset.mem_range.mp (d3_e3_range6.2.1 hm))
      rw [run_preserves_outside _ _ _ q hnot]; exact h1.trans (hs3_b q hq)
  have hsPost_4 : stepSafe fastPost s4.get = true :=
    (stepSafe_congr fastPost (Finset.range 10) hpost_sub (fun w hw => hs4_get w (Finset.mem_range.mp hw))).trans hsPost
  obtain ⟨s5, hs5_run, hs5_get⟩ := runSafe10_eq fastPost hpost_sub s4 hsPost_4
  have hs5_b : ∀ q < 10, s5.get q = (run (dpOldHead ++ localMid d) [] ⟨false, s0.get⟩).basis q := by
    intro q hq
    rw [hdm_split, run_append, List.take_nil, List.drop_nil,
        congrFun (run_basis_indep_m fastPost [] [] (run (fastPre ++ Rolling1588.d3 ++ fastTr d ++ Rolling1588.e3) [] ⟨false, s0.get⟩).phase false _) q]
    have hpa := pool_run_agrees fastPost (Finset.range 10) hpost_sub [] ⟨false, s4.get⟩
      ⟨false, (run (fastPre ++ Rolling1588.d3 ++ fastTr d ++ Rolling1588.e3) [] ⟨false, s0.get⟩).basis⟩ rfl
      (fun w hw => hs4_get w (Finset.mem_range.mp hw))
    exact (hs5_get q hq).trans (hpa.2 q (Finset.mem_range.mpr hq))
  have hsTail_5 : stepSafe epOldTail s5.get = true :=
    (stepSafe_congr epOldTail (Finset.range 10) local_support.2.1
      (fun w hw => by simpa only [hdm_split] using hs5_b w (Finset.mem_range.mp hw))).trans hsTail
  obtain ⟨s6, hs6_run, _⟩ := runSafe10_eq epOldTail local_support.2.1 s5 hsTail_5
  have hchk : (s0.b0 && s0.b3) = (s5.b0 && s5.b3) :=
    checkFast10_sound s0 s1 s5 s6 hs1_run he3_safe hs5_run hs6_run
      (local_anc03_fast_check (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) (b 7) (b 8) (b 9))
  have hsubPre : wires (dpOldHead ++ localMid d) ⊆ Finset.range 10 := by
    rw [wires_append]
    have hm : wires (localMid d) ⊆ Finset.range 10 := by cases d <;> [exact local_support.2.2.2.1; exact local_support.2.2.1]
    exact Finset.union_subset local_support.1 hm
  have hrun := pool_run_agrees (dpOldHead ++ localMid d) (Finset.range 10) hsubPre []
    ⟨false, s0.get⟩ ⟨false, b⟩ rfl (fun q hq => hs0_get q (Finset.mem_range.mp hq))
  have h0_eq : s5.b0 = (run (dpOldHead ++ localMid d) [] ⟨false, b⟩).basis 0 :=
    (hs5_b 0 (by decide)).trans (hrun.2 0 (by decide))
  have h3_eq : s5.b3 = (run (dpOldHead ++ localMid d) [] ⟨false, b⟩).basis 3 :=
    (hs5_b 3 (by decide)).trans (hrun.2 3 (by decide))
  rw [← h0_eq, ← h3_eq]
  exact hchk

/-! ## Section 3: `rawCell` Packet-Wire Preservation & `rawBasePacket19` Equivalence -/

private def withSign (L : BalancedCircuit.Layout) (sg : Wire) : BalancedCircuit.Layout :=
  { L with toLayout := { L.toLayout with sign := sg } }

private theorem fold_withSign (ret : Wire) (L : BalancedCircuit.Layout) (sg : Wire) :
    P1Life.fold ret (withSign L sg) = P1Life.fold ret L := rfl
private theorem unfoldStep_withSign (ret : Wire) (L : BalancedCircuit.Layout) (sg : Wire) :
    P1Life.unfoldStep ret (withSign L sg) = P1Life.unfoldStep ret L := rfl
private theorem compare_withSign (ret : Wire) (b : Bool) (L : BalancedCircuit.Layout) (sg : Wire) :
    P1Life.compare ret b (withSign L sg) = P1Life.compare ret b L := rfl
private theorem shortConstAdd_withSign (L : BalancedCircuit.Layout) (sg : Wire) (k : Nat) :
    P1Life.shortConstAdd (withSign L sg) k = P1Life.shortConstAdd L k := rfl
private theorem prepareSign_withSign (L : BalancedCircuit.Layout) (sg : Wire) :
    BalancedCleanup.prepareSign (withSign L sg).toLayout = BalancedCleanup.prepareSign L.toLayout := rfl
private theorem flipBias_withSign (L : BalancedCircuit.Layout) (sg : Wire) :
    BiasedCircuit.flipBias (withSign L sg) = BiasedCircuit.flipBias L := rfl
private theorem unbiasView_withSign (L : BalancedCircuit.Layout) (sg : Wire) :
    BiasedInverse.unbiasView (withSign L sg) = BiasedInverse.unbiasView L := rfl
private theorem rawTarget_withSign (L : BalancedCircuit.Layout) (sg : Wire) :
    BalancedCircuit.rawTarget (withSign L sg) = BalancedCircuit.rawTarget L := rfl
private theorem q6Carry_withSign (L : BalancedCircuit.Layout) (sg : Wire) :
    Q6Structural.q6Carry (withSign L sg) = Q6Structural.q6Carry L := rfl
private theorem source_withSign (L : BalancedCircuit.Layout) (sg : Wire) :
    GuardCompression.source (withSign L sg) = GuardCompression.source L := rfl

private theorem mem_wires_rawAdd_mid (ret : Wire) (L : BalancedCircuit.Layout) (w : Wire)
    (h : w ∈ wires (Q6LifetimeResearch.move ret (L.low.getD 0 0)
      (CoherentTail.addPrefix (L.ylow.drop 1) (L.low.drop 1) (((Q6Structural.q6Carry L).take 255).drop 1)
        L.ymsb L.rmsb L.one (((Q6Structural.q6Carry L).take 255).getD 0 0)))) :
    w ∈ wires (P1Life.rawAdd ret L) := by
  unfold P1Life.rawAdd; dsimp only; simp only [wires_append, Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))

private theorem mem_wires_rawSub_mid (ret : Wire) (L : BalancedCircuit.Layout) (w : Wire)
    (h : w ∈ wires (Q6LifetimeResearch.move ret ((BalancedCircuit.rawTarget L).getD 0 0)
      (Q6LifetimeResearch.addTop ((GuardCompression.source L).drop 1) ((BalancedCircuit.rawTarget L).drop 1)
        (((Q6Structural.q6Carry L).take 255).drop 1) (((Q6Structural.q6Carry L).take 255).getD 0 0)))) :
    w ∈ wires (P1Life.rawSub ret L) := by
  unfold P1Life.rawSub; dsimp only; simp only [wires_append, Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))

private theorem rawAdd_mid_withSign (ret : Wire) (L : BalancedCircuit.Layout) (sg : Wire) :
    Q6LifetimeResearch.move ret ((withSign L sg).low.getD 0 0)
      (CoherentTail.addPrefix ((withSign L sg).ylow.drop 1) ((withSign L sg).low.drop 1)
        (((Q6Structural.q6Carry (withSign L sg)).take 255).drop 1)
        (withSign L sg).ymsb (withSign L sg).rmsb (withSign L sg).one
        (((Q6Structural.q6Carry (withSign L sg)).take 255).getD 0 0)) =
    Q6LifetimeResearch.move ret (L.low.getD 0 0)
      (CoherentTail.addPrefix (L.ylow.drop 1) (L.low.drop 1)
        (((Q6Structural.q6Carry L).take 255).drop 1)
        L.ymsb L.rmsb L.one (((Q6Structural.q6Carry L).take 255).getD 0 0)) := by
  rw [q6Carry_withSign]; rfl

private theorem rawSub_mid_withSign (ret : Wire) (L : BalancedCircuit.Layout) (sg : Wire) :
    Q6LifetimeResearch.move ret ((BalancedCircuit.rawTarget (withSign L sg)).getD 0 0)
      (Q6LifetimeResearch.addTop ((GuardCompression.source (withSign L sg)).drop 1)
        ((BalancedCircuit.rawTarget (withSign L sg)).drop 1)
        (((Q6Structural.q6Carry (withSign L sg)).take 255).drop 1)
        (((Q6Structural.q6Carry (withSign L sg)).take 255).getD 0 0)) =
    Q6LifetimeResearch.move ret ((BalancedCircuit.rawTarget L).getD 0 0)
      (Q6LifetimeResearch.addTop ((GuardCompression.source L).drop 1)
        ((BalancedCircuit.rawTarget L).drop 1)
        (((Q6Structural.q6Carry L).take 255).drop 1)
        (((Q6Structural.q6Carry L).take 255).getD 0 0)) := by
  rw [rawTarget_withSign, source_withSign, q6Carry_withSign]

private theorem rawAdd_preserves_of_pieces (ret w : Wire) (L : BalancedCircuit.Layout)
    (h1 : writesNot w (signComplement L.sign L.y) = true)
    (h2 : writesNot w (P1Life.orMajor (L.ylow.getD 0 0) (L.low.getD 0 0) (((Q6Structural.q6Carry L).take 255).getD 0 0)) = true)
    (h3 : writesNot w ([.CX L.parity (L.low.getD 0 0), .CX (L.ylow.getD 0 0) (L.low.getD 0 0), .X (L.low.getD 0 0)] : Program) = true)
    (h4 : w ∉ wires (Q6LifetimeResearch.move ret (L.low.getD 0 0)
      (CoherentTail.addPrefix (L.ylow.drop 1) (L.low.drop 1) (((Q6Structural.q6Carry L).take 255).drop 1)
        L.ymsb L.rmsb L.one (((Q6Structural.q6Carry L).take 255).getD 0 0))))
    (h5 : writesNot w (P1Life.orErase (L.ylow.getD 0 0) (L.low.getD 0 0) (((Q6Structural.q6Carry L).take 255).getD 0 0)) = true)
    (h6 : writesNot w ([.CX (L.ylow.getD 0 0) (L.low.getD 0 0), .X (L.low.getD 0 0)] : Program) = true)
    (m0 : List Bool) (s0 : State) :
    (run (P1Life.rawAdd ret L) m0 s0).basis w = s0.basis w := by
  unfold P1Life.rawAdd; dsimp only; simp only [run_append]
  have h3r : writesNot w ([.CX L.parity (L.low.getD 0 0), .CX (L.ylow.getD 0 0) (L.low.getD 0 0), .X (L.low.getD 0 0)] : Program).reverse = true := by
    simp only [writesNot, List.all_eq_true] at h3 ⊢; intro i hi; exact h3 i (List.mem_reverse.mp hi)
  rw [basis_preserved_of_writesNot h1, basis_preserved_of_writesNot h6, basis_preserved_of_writesNot h5,
      basis_preserved_of_writesNot h3r, run_preserves_outside _ _ _ _ h4,
      basis_preserved_of_writesNot h3, basis_preserved_of_writesNot h2, basis_preserved_of_writesNot h1]

private theorem rawSub_preserves_of_pieces (ret w : Wire) (L : BalancedCircuit.Layout)
    (h1 : writesNot w (signComplement L.sign L.y) = true)
    (h2 : writesNot w (notRegister (BalancedCircuit.rawTarget L)) = true)
    (h3 : writesNot w (P1Life.orMajor ((GuardCompression.source L).getD 0 0) ((BalancedCircuit.rawTarget L).getD 0 0) (((Q6Structural.q6Carry L).take 255).getD 0 0)) = true)
    (h4 : writesNot w ([.X ((BalancedCircuit.rawTarget L).getD 0 0), .CX L.parity ((BalancedCircuit.rawTarget L).getD 0 0)] : Program) = true)
    (h5 : w ∉ wires (Q6LifetimeResearch.move ret ((BalancedCircuit.rawTarget L).getD 0 0)
      (Q6LifetimeResearch.addTop ((GuardCompression.source L).drop 1) ((BalancedCircuit.rawTarget L).drop 1)
        (((Q6Structural.q6Carry L).take 255).drop 1) (((Q6Structural.q6Carry L).take 255).getD 0 0))))
    (h6 : writesNot w ([.CX L.parity ((BalancedCircuit.rawTarget L).getD 0 0), .X ((BalancedCircuit.rawTarget L).getD 0 0)] : Program) = true)
    (h7 : writesNot w (P1Life.orErase ((GuardCompression.source L).getD 0 0) ((BalancedCircuit.rawTarget L).getD 0 0) (((Q6Structural.q6Carry L).take 255).getD 0 0)) = true)
    (h8 : writesNot w ([.CX ((GuardCompression.source L).getD 0 0) ((BalancedCircuit.rawTarget L).getD 0 0), .X ((BalancedCircuit.rawTarget L).getD 0 0)] : Program) = true)
    (h9 : writesNot w ([.CX ((BalancedCircuit.rawTarget L).getD 0 0) L.parity, .CX (L.ylow.getD 0 0) L.parity,
      .CX L.sign L.parity, .X L.parity, .CX L.rmsb L.one] : Program) = true)
    (m0 : List Bool) (s0 : State) :
    (run (P1Life.rawSub ret L) m0 s0).basis w = s0.basis w := by
  unfold P1Life.rawSub; dsimp only; simp only [run_append]
  rw [basis_preserved_of_writesNot h9, basis_preserved_of_writesNot h1, basis_preserved_of_writesNot h2,
      basis_preserved_of_writesNot h8, basis_preserved_of_writesNot h7, basis_preserved_of_writesNot h6,
      run_preserves_outside _ _ _ _ h5,
      basis_preserved_of_writesNot h4, basis_preserved_of_writesNot h3, basis_preserved_of_writesNot h2,
      basis_preserved_of_writesNot h1]

private theorem rawAdd_mid_not_mem (ret sg : Wire) (L : BalancedCircuit.Layout) (hw : L.Widths)
    (hn : L.wires.Nodup) (hm : ret ∈ (L.carry.take 254).drop 1)
    (hnot : sg ∉ P1Life.junctionFootprint L) :
    sg ∉ wires (Q6LifetimeResearch.move ret (L.low.getD 0 0)
      (CoherentTail.addPrefix (L.ylow.drop 1) (L.low.drop 1) (((Q6Structural.q6Carry L).take 255).drop 1)
        L.ymsb L.rmsb L.one (((Q6Structural.q6Carry L).take 255).getD 0 0))) := by
  have hs := P1Life.junction_raw_add_resources true ret L hw hn hm
  simp only [↓reduceIte] at hs
  exact fun h => hnot (Finset.mem_of_mem_erase (hs.2 (mem_wires_rawAdd_mid ret L sg h)))

private theorem rawSub_mid_not_mem (ret sg : Wire) (L : BalancedCircuit.Layout) (hw : L.Widths)
    (hn : L.wires.Nodup) (hm : ret ∈ (L.carry.take 254).drop 1)
    (hnot : sg ∉ P1Life.junctionFootprint L) :
    sg ∉ wires (Q6LifetimeResearch.move ret ((BalancedCircuit.rawTarget L).getD 0 0)
      (Q6LifetimeResearch.addTop ((GuardCompression.source L).drop 1) ((BalancedCircuit.rawTarget L).drop 1)
        (((Q6Structural.q6Carry L).take 255).drop 1) (((Q6Structural.q6Carry L).take 255).getD 0 0))) := by
  have hs := P1Life.junction_raw_sub_resources true ret L hw hn hm
  simp only [↓reduceIte] at hs
  exact fun h => hnot (Finset.mem_of_mem_erase (hs.2 (mem_wires_rawSub_mid ret L sg h)))

private theorem writesNot_append {w : Wire} {A B : Program}
    (hA : writesNot w A = true) (hB : writesNot w B = true) :
    writesNot w (A ++ B) = true := by
  simp only [writesNot, List.all_append, Bool.and_eq_true]; exact ⟨hA, hB⟩

private theorem writesNot_reverse {w : Wire} {P : Program} (hP : writesNot w P = true) :
    writesNot w P.reverse = true := by
  simp only [writesNot, List.all_eq_true] at hP ⊢; intro i hi; exact hP i (List.mem_reverse.mp hi)

private theorem writesNot_signComplement (w c : Wire) (xs : List Wire) (hxs : xs.contains w = false) :
    writesNot w (signComplement c xs) = true := by
  induction xs with
  | nil => rfl
  | cons x rs ih =>
    simp only [List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hxs
    simp only [signComplement, List.map_cons, writesNot, List.all_cons, targetOf,
      Bool.and_eq_true, bne_iff_ne]
    exact ⟨hxs.1.symm, ih hxs.2⟩

private theorem writesNot_notRegister (w : Wire) (xs : List Wire) (hxs : xs.contains w = false) :
    writesNot w (notRegister xs) = true := by
  induction xs with
  | nil => rfl
  | cons x rs ih =>
    simp only [List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hxs
    simp only [notRegister, List.map_cons, writesNot, List.all_cons, targetOf,
      Bool.and_eq_true, bne_iff_ne]
    exact ⟨hxs.1.symm, ih hxs.2⟩

private theorem writesNot_rotateLeft (w : Wire) (xs : List Wire) (hxs : xs.contains w = false) :
    writesNot w (rotateLeft xs) = true := by
  induction xs with
  | nil => rfl
  | cons a rs ih =>
    cases rs with
    | nil => rfl
    | cons b rest =>
      simp only [List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hxs
      simp only [rotateLeft, swapBits, writesNot, List.all_append, List.all_cons, List.all_nil,
        targetOf, Bool.and_true, Bool.and_eq_true, bne_iff_ne]
      exact ⟨ih (by simp only [List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne]; exact ⟨hxs.2.1, hxs.2.2⟩), hxs.1.symm, hxs.2.1.symm, hxs.1.symm⟩

private theorem forward_inverse_preserves_sign (d : Bool) (ret sg : Wire) (L1 : BalancedCircuit.Layout)
    (hw1 : L1.Widths) (hnd1 : L1.wires.Nodup) (hmem1 : ret ∈ (L1.carry.take 254).drop 1)
    (hnot_fp1 : sg ∉ P1Life.junctionFootprint L1)
    (hnot_r : L1.r.contains sg = false) (hnot_y : L1.y.contains sg = false)
    (hnot_rawT : (BalancedCircuit.rawTarget L1).contains sg = false)
    (hwn_pc1 : writesNot sg ([.X L1.r0, .CX L1.lower L1.r0] : Program) = true)
    (hwn_pc2 : writesNot sg ([.X L1.rmsb, .X L1.ymsb] : Program) = true)
    (hwn_orMajA : writesNot sg (P1Life.orMajor (L1.ylow.getD 0 0) (L1.low.getD 0 0) (((Q6Structural.q6Carry L1).take 255).getD 0 0)) = true)
    (hwn_clrA : writesNot sg ([.CX L1.parity (L1.low.getD 0 0), .CX (L1.ylow.getD 0 0) (L1.low.getD 0 0), .X (L1.low.getD 0 0)] : Program) = true)
    (hwn_orErA : writesNot sg (P1Life.orErase (L1.ylow.getD 0 0) (L1.low.getD 0 0) (((Q6Structural.q6Carry L1).take 255).getD 0 0)) = true)
    (hwn_tailA : writesNot sg ([.CX (L1.ylow.getD 0 0) (L1.low.getD 0 0), .X (L1.low.getD 0 0)] : Program) = true)
    (hwn_orMajS : writesNot sg (P1Life.orMajor ((GuardCompression.source L1).getD 0 0) ((BalancedCircuit.rawTarget L1).getD 0 0) (((Q6Structural.q6Carry L1).take 255).getD 0 0)) = true)
    (hwn_s1 : writesNot sg ([.X ((BalancedCircuit.rawTarget L1).getD 0 0), .CX L1.parity ((BalancedCircuit.rawTarget L1).getD 0 0)] : Program) = true)
    (hwn_s2 : writesNot sg ([.CX L1.parity ((BalancedCircuit.rawTarget L1).getD 0 0), .X ((BalancedCircuit.rawTarget L1).getD 0 0)] : Program) = true)
    (hwn_orErS : writesNot sg (P1Life.orErase ((GuardCompression.source L1).getD 0 0) ((BalancedCircuit.rawTarget L1).getD 0 0) (((Q6Structural.q6Carry L1).take 255).getD 0 0)) = true)
    (hwn_s3 : writesNot sg ([.CX ((GuardCompression.source L1).getD 0 0) ((BalancedCircuit.rawTarget L1).getD 0 0), .X ((BalancedCircuit.rawTarget L1).getD 0 0)] : Program) = true)
    (hwn_sTail : writesNot sg ([.CX ((BalancedCircuit.rawTarget L1).getD 0 0) L1.parity, .CX (L1.ylow.getD 0 0) L1.parity, .CX sg L1.parity, .X L1.parity, .CX L1.rmsb L1.one] : Program) = true)
    (hwn_exp : writesNot sg (P1Life.exposure (withSign L1 sg)) = true)
    (hwn_seed : writesNot sg (P1Life.p1Seed (withSign L1 sg)) = true)
    (hwn_newP : writesNot sg (OneReuse.newPrepare (withSign L1 sg)) = true)
    (hwn_pr0 : writesNot sg ([.CX (withSign L1 sg).parity (withSign L1 sg).r0] : Program) = true)
    (m0 : List Bool) (s0 : State) :
    (run (if d then P1Life.forward ret (withSign L1 sg) else P1Life.inverse ret (withSign L1 sg)) m0 s0).basis sg =
      s0.basis sg := by
  let L0 := withSign L1 sg
  have hmt1 : ret ∈ L1.carry.take 254 := List.mem_of_mem_drop hmem1
  have hof_safe : ∀ {P : Program}, P1Life.JunctionSafe ((P1Life.junctionFootprint L1).erase ret) P →
      ∀ m s, (run P m s).basis sg = s.basis sg := fun hs m s =>
    run_preserves_outside _ m s sg (fun hm => hnot_fp1 (Finset.mem_of_mem_erase (hs.2 hm)))
  have hwn_sc_y : writesNot sg (signComplement L0.sign L0.y) = true := writesNot_signComplement sg _ _ hnot_y
  have hwn_pc : writesNot sg (P1Life.prepareCompare L0) = true := by
    unfold P1Life.prepareCompare
    exact writesNot_append (writesNot_append (writesNot_append (writesNot_append
      (writesNot_rotateLeft sg _ hnot_r) hwn_pc1) hwn_sc_y) (writesNot_signComplement sg _ _ hnot_y)) hwn_pc2
  have hpc_pres : ∀ m s, (run (P1Life.prepareCompare L0) m s).basis sg = s.basis sg :=
    basis_preserved_of_writesNot hwn_pc
  have hpc_rev_pres : ∀ m s, (run (P1Life.prepareCompare L0).reverse m s).basis sg = s.basis sg :=
    basis_preserved_of_writesNot (writesNot_reverse hwn_pc)
  have hadd_mid := rawAdd_mid_not_mem ret sg L1 hw1 hnd1 hmem1 hnot_fp1
  have hsub_mid := rawSub_mid_not_mem ret sg L1 hw1 hnd1 hmem1 hnot_fp1
  have hrawAdd_pres : ∀ m s, (run (P1Life.rawAdd ret L0) m s).basis sg = s.basis sg :=
    rawAdd_preserves_of_pieces ret sg L0 hwn_sc_y hwn_orMajA hwn_clrA
      (by rw [rawAdd_mid_withSign]; exact hadd_mid) hwn_orErA hwn_tailA
  have hrawSub_pres : ∀ m s, (run (P1Life.rawSub ret L0) m s).basis sg = s.basis sg :=
    rawSub_preserves_of_pieces ret sg L0 hwn_sc_y (writesNot_notRegister sg _ hnot_rawT) hwn_orMajS hwn_s1
      (by rw [rawSub_mid_withSign]; exact hsub_mid) hwn_s2 hwn_orErS hwn_s3 hwn_sTail
  have hfold_p := hof_safe (by simpa using P1Life.junction_fold_resources true false ret L1 hnd1 hmt1)
  have hunfold_p := hof_safe (by simpa using P1Life.junction_fold_resources true true ret L1 hnd1 hmt1)
  have hcmpT_p := hof_safe (by simpa using P1Life.junction_compare_resources true true ret L1 hw1 hnd1 hmem1)
  have hcmpF_p := hof_safe (by simpa using P1Life.junction_compare_resources true false ret L1 hw1 hnd1 hmem1)
  have hlitT_p := hof_safe (P1Life.junction_short_resources ret L1 hw1 hnd1 h.toNat)
  have hlitF_p := hof_safe (P1Life.junction_short_resources ret L1 hw1 hnd1 (encodeWord 255 (-h)))
  have hps_p := hof_safe (P1Life.junction_prepare_sign_resources ret L1 hw1 hnd1 hmt1)
  have hps_r := hof_safe (P1Life.junction_safe_reverse _ _ (P1Life.junction_prepare_sign_resources ret L1 hw1 hnd1 hmt1))
  have hfb_p := hof_safe (P1Life.junction_flip_bias_resources ret L1 hw1 hnd1 hmt1)
  have hub_p := hof_safe (P1Life.junction_unbias_resources ret L1 hw1 hnd1 hmt1)
  have hrotR_p := hof_safe (by simpa using P1Life.junction_raw_rotate_resources true ret L1 hnd1 hmt1)
  have hrotL_p := hof_safe (by simpa using P1Life.junction_raw_rotate_resources false ret L1 hnd1 hmt1)
  cases d
  · simp only [Bool.false_eq_true, ↓reduceIte]
    unfold P1Life.inverse
    simp only [run_append]
    rw [hrawSub_pres, basis_preserved_of_writesNot hwn_pr0,
        rawTarget_withSign, hrotL_p, unfoldStep_withSign, hunfold_p, unbiasView_withSign, hub_p,
        hpc_rev_pres, basis_preserved_of_writesNot (writesNot_reverse hwn_exp),
        compare_withSign, hcmpF_p, basis_preserved_of_writesNot hwn_exp,
        hpc_pres, shortConstAdd_withSign, show L0.rmsb = L1.rmsb from rfl, hlitF_p,
        prepareSign_withSign, hps_p]
  · simp only [↓reduceIte]
    unfold P1Life.forward
    simp only [run_append]
    rw [prepareSign_withSign, hps_r, shortConstAdd_withSign, show L0.rmsb = L1.rmsb from rfl, hlitT_p,
        hpc_rev_pres, basis_preserved_of_writesNot (writesNot_reverse hwn_exp),
        compare_withSign, hcmpT_p, basis_preserved_of_writesNot hwn_exp,
        hpc_pres, flipBias_withSign, hfb_p, hps_p,
        fold_withSign, hfold_p, rawTarget_withSign, hrotR_p,
        basis_preserved_of_writesNot hwn_newP,
        hrawAdd_pres, basis_preserved_of_writesNot hwn_seed]

/-- Structural `0.2s` proof that `P1Life.half (base 760) d base (base 2409)` preserves `base 2409`,
    instantiating `forward_inverse_preserves_sign` on `L1 := Q6EndpointCell.ports base (base 2410)`. -/
private theorem half_preserves_2409 (d : Bool) (m : List Bool) (s : State) :
    (run (renameProgram (Equiv.swap (base 719) (base 760))
      (P1Life.half (base 760) d base (base 2409))) m s).basis (base 2409) = s.basis (base 2409) := by
  have hsw2409 : Equiv.swap (base 719) (base 760) (base 2409) = base 2409 :=
    Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  have hr := congrFun (congrArg State.basis
    (run_rename (Equiv.swap (base 719) (base 760)) (Equiv.swap (base 719) (base 760)).injective
      (P1Life.half (base 760) d base (base 2409)) m s)) (base 2409)
  change (run _ m s).basis (Equiv.swap (base 719) (base 760) (base 2409)) = _ at hr
  rw [hsw2409] at hr
  rw [hr]
  let L1 := Q6EndpointCell.ports base (base 2410)
  have hnot_fp1 : base 2409 ∉ P1Life.junctionFootprint L1 := by
    intro hm
    have hchk : (L1.sign :: L1.parity :: L1.lower :: L1.one :: (L1.r ++ L1.y ++ L1.carry.take 254)).contains (base 2409) = false := by decide +kernel
    unfold P1Life.junctionFootprint at hm
    rw [List.mem_toFinset] at hm
    exact Bool.false_ne_true (hchk.symm.trans (List.contains_iff_mem.mpr hm))
  have hnd1 : L1.wires.Nodup :=
    Q6EndpointCell.ports_nodup_injective base (base 2410) base_injective (by
      intro member
      obtain ⟨i, hi, eq⟩ := List.mem_map.mp member
      have same := base_injective eq
      have bound := Q6EndpointCell.ids_bound i hi
      omega)
  have hports_eq : Q6EndpointCell.ports base (base 2409) = withSign L1 (base 2409) := rfl
  have hbody : ∀ m0 s0,
      (run (if d then P1Life.forward (base 760) (withSign L1 (base 2409))
            else P1Life.inverse (base 760) (withSign L1 (base 2409))) m0 s0).basis (base 2409) =
        s0.basis (base 2409) :=
    forward_inverse_preserves_sign d (base 760) (base 2409) L1
      (Q6EndpointCell.ports_widths base (base 2410)) hnd1 (by decide +kernel) hnot_fp1
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hshape : P1Life.half (base 760) d base (base 2409) =
      [.X (base 2409)] ++
      (if d then P1Life.forward (base 760) (Q6EndpointCell.ports base (base 2409))
       else P1Life.inverse (base 760) (Q6EndpointCell.ports base (base 2409))) ++
      [.X (base 2409)] := rfl
  rw [hshape, hports_eq, run_append, run_append]
  simp only [run, writeBit, Function.update_self]
  rw [hbody]
  simp only [run, writeBit, Function.update_self, Bool.not_not]
  change s.basis (Equiv.swap (base 719) (base 760) (base 2409)) = s.basis (base 2409)
  rw [hsw2409]

private theorem swapBody_history_free (i : Nat) (hi : i < 510 ∨ (1028 ≤ i ∧ i < 1538)) :
    base i ∉ wires FrontierSW1591.swapBody := by
  have hchk : FrontierSW1591.swapBody.all (fun g =>
      (OddFullPass.instrWiresList g).all (fun w =>
        decide (w < 16 ∨ (526 ≤ w ∧ w < 1044) ∨ 1554 ≤ w))) = true := by
    decide +kernel
  intro hm
  obtain ⟨g, hg, hgm⟩ := mem_wires_iff.mp hm
  have h1 := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hchk g hg) (base i)
    ((mem_instrWiresList_iff g _).mpr hgm))
  simp only [base, Wire] at h1
  omega

private theorem selW_clears_gen (sw flag : Wire) (B : Program) :
    basisCleared (SW.selW sw flag B) flag := fun m s => by
  unfold SW.selW
  rw [run_append]
  simp only [run, measureAndCorrect, correct_basis, writeBit, Function.update_self]

private theorem selW_preserves_gen (sw flag w : Wire) (B : Program) (hne : w ≠ flag) (hfree : w ∉ wires B)
    (m : List Bool) (s : State) :
    (run (SW.selW sw flag B) m s).basis w = s.basis w := by
  unfold SW.selW
  rw [run_append, run_append]
  simp only [run, measureAndCorrect, correct_basis, writeBit, Function.update_of_ne hne]
  rw [run_preserves_outside B _ _ w hfree]
  simp only [Function.update_of_ne hne]

private theorem loanWindow_clears_gen (g flag c : Wire) (B : Program) :
    basisCleared (ControlLoan1589.loanWindow g flag c B) flag := fun m s => by
  unfold ControlLoan1589.loanWindow
  rw [run_append]
  simp only [run, measureAndCorrect, correct_basis, writeBit, Function.update_self]

private theorem loanWindow_preserves_ne_gen (g flag c w : Wire) (B : Program)
    (hwf : w ≠ flag) (hwg : w ≠ g) (hfree : w ∉ wires (renameProgram (Equiv.swap c g) B))
    (m : List Bool) (s : State) :
    (run (ControlLoan1589.loanWindow g flag c B) m s).basis w = s.basis w := by
  unfold ControlLoan1589.loanWindow
  rw [run_append, run_append]
  simp only [run, measureAndCorrect, correct_basis, writeBit, Function.update_of_ne hwf, Function.update_of_ne hwg]
  rw [run_preserves_outside _ _ _ w hfree]
  simp only [Function.update_of_ne hwf, Function.update_of_ne hwg]

private theorem loanWindow_preserves_g_gen (g flag c : Wire) (B : Program)
    (hgf : g ≠ flag) (hcf : c ≠ flag)
    (hpres : ∀ m s, (run B m s).basis flag = s.basis flag)
    (m : List Bool) (s : State) (hflag : s.basis flag = false)
    (hpc : PhaseConst (ControlLoan1589.loanWindow g flag c B) s) :
    (run (ControlLoan1589.loanWindow g flag c B) m s).basis g = s.basis g := by
  unfold ControlLoan1589.loanWindow at hpc ⊢
  set pre := ([.CX g flag, .CX flag g] : Program)
  set mid := renameProgram (Equiv.swap c g) B
  set post := ([.CX flag g, .measureX flag [] [.Z g]] : Program)
  have hpc_post := phaseConst_append_right (A := pre ++ mid) hpc (m.take (measurementCount (pre ++ mid)))
  have hss := stepSafe_of_phaseConst hpc_post
  simp only [post, stepSafe, corrBit, Bool.xor_false, Bool.and_true, beq_iff_eq, writeBit,
    Function.update_of_ne hgf.symm, Function.update_self, Function.update_of_ne hgf] at hss
  set midOut := run (pre ++ mid) (m.take (measurementCount (pre ++ mid))) s
  have hmg : midOut.basis g = false := by
    cases h1 : midOut.basis flag <;> cases h2 : midOut.basis g <;> simp_all
  have hmid_flag : midOut.basis flag = s.basis g := by
    have hpre_flag : (run pre (m.take (measurementCount pre)) s).basis flag = s.basis g := by
      simp only [pre, run, writeBit, Function.update_of_ne hgf.symm, Function.update_self, hflag, Bool.false_xor]
    have hrun_mid : midOut.basis flag = (run B (m.drop (measurementCount pre))
        (pullState (Equiv.swap c g) (run pre (m.take (measurementCount pre)) s))).basis flag := by
      have h1 : midOut = run mid ((m.take (measurementCount (pre ++ mid))).drop (measurementCount pre))
          (run pre (m.take (measurementCount pre)) s) := by
        simp only [midOut, run_append, List.take_take, measurementCount_append, Nat.min_eq_left (Nat.le_add_right _ _)]
      rw [h1]
      have hr := congrFun (congrArg State.basis (run_rename (Equiv.swap c g) (Equiv.swap c g).injective B
        ((m.take (measurementCount (pre ++ mid))).drop (measurementCount pre))
        (run pre (m.take (measurementCount pre)) s))) flag
      change (run mid _ _).basis (Equiv.swap c g flag) = _ at hr
      rw [Equiv.swap_apply_of_ne_of_ne hcf.symm hgf.symm] at hr
      exact hr.trans (congrFun (run_basis_indep_m B _ _ _ _ _) flag)
    rw [hrun_mid, hpres]
    change (run pre (m.take (measurementCount pre)) s).basis (Equiv.swap c g flag) = s.basis g
    rw [Equiv.swap_apply_of_ne_of_ne hcf.symm hgf.symm]; exact hpre_flag
  have hpost_g : ∀ (st : State) (m' : List Bool), (run post m' st).basis g = (st.basis g ^^ st.basis flag) := fun st m' => by
    simp only [post, run, measureAndCorrect]
    by_cases hm : m'.headD false = true <;> simp only [hm, ite_false, ite_true, run, correct_basis, writeBit,
      Function.update_of_ne hgf, Function.update_self]
  rw [run_append, hpost_g, hmg, hmid_flag, Bool.false_xor]

private theorem clearsByMeas_rename (f : Wire → Wire) (P : Program) (u w : Wire) (W : Finset Wire)
    (hW : wires P ⊆ W) (hfu : f u = w) (huniq : ∀ x ∈ W, f x = w → x = u)
    (h : clearsByMeas u P = true) : clearsByMeas w (renameProgram f P) = true := by
  suffices ∀ (P : Program) (c : Bool), wires P ⊆ W → clearsByMeas.go u c P = true →
      clearsByMeas.go w c (renameProgram f P) = true from this P false hW h
  intro P
  induction P with
  | nil => intro c _ hc; exact hc
  | cons i rest ih =>
    intro c hP hc
    rw [wires, Finset.union_subset_iff] at hP
    have hi := hP.1; have hr := hP.2
    cases i with
    | measureX t c0 c1 =>
      simp only [renameProgram, List.map_cons, renameInstr, clearsByMeas.go] at hc ⊢
      by_cases htu : t = u
      · subst htu; simp only [hfu, beq_self_eq_true, ↓reduceIte] at hc ⊢; exact ih _ hr hc
      · have hne : f t ≠ w := fun e => htu (huniq t (hi (by simp [Instr.wires])) e)
        simp only [beq_iff_eq, htu, hne, ↓reduceIte] at hc ⊢; exact ih _ hr hc
    | X t =>
      simp only [renameProgram, List.map_cons, renameInstr, clearsByMeas.go, targetOf] at hc ⊢
      by_cases htu : t = u
      · subst htu; simp only [hfu, beq_self_eq_true, ↓reduceIte] at hc ⊢; exact ih _ hr hc
      · have hne : f t ≠ w := fun e => htu (huniq t (hi (by simp [Instr.wires])) e)
        simp only [beq_iff_eq, htu, hne, ↓reduceIte] at hc ⊢; exact ih _ hr hc
    | CX a t =>
      simp only [renameProgram, List.map_cons, renameInstr, clearsByMeas.go, targetOf] at hc ⊢
      by_cases htu : t = u
      · subst htu; simp only [hfu, beq_self_eq_true, ↓reduceIte] at hc ⊢; exact ih _ hr hc
      · have hne : f t ≠ w := fun e => htu (huniq t (hi (by simp [Instr.wires])) e)
        simp only [beq_iff_eq, htu, hne, ↓reduceIte] at hc ⊢; exact ih _ hr hc
    | CCX a b t =>
      simp only [renameProgram, List.map_cons, renameInstr, clearsByMeas.go, targetOf] at hc ⊢
      by_cases htu : t = u
      · subst htu; simp only [hfu, beq_self_eq_true, ↓reduceIte] at hc ⊢; exact ih _ hr hc
      · have hne : f t ≠ w := fun e => htu (huniq t (hi (by simp [Instr.wires])) e)
        simp only [beq_iff_eq, htu, hne, ↓reduceIte] at hc ⊢; exact ih _ hr hc

private theorem not_mem_wires_of_any_false (P : Program) (w : Wire)
    (hc : P.any (fun i => (OddFullPass.instrWiresList i).contains w) = false) :
    w ∉ wires P := by
  intro h
  obtain ⟨g, hg, hgm⟩ := mem_wires_iff.mp h
  exact Bool.false_ne_true (hc.symm.trans (List.any_eq_true.mpr ⟨g, hg, List.contains_iff_mem.mpr ((mem_instrWiresList_iff g w).mpr hgm)⟩))

attribute [local irreducible] wires

private theorem historyMap_idx_bound (k : Nat) (hk : k ≤ 75) (i : Fin 10) :
    ∃ u : Nat, History5.historyMap base (5 * k) i = base u ∧ (u < 510 ∨ (1028 ≤ u ∧ u < 1538)) := by
  unfold History5.historyMap History5.historyId
  split_ifs
  · exact ⟨5 * k + i.val / 2, rfl, Or.inl (by omega)⟩
  · exact ⟨1028 + 5 * k + i.val / 2, rfl, Or.inr ⟨by omega, by omega⟩⟩

private theorem selW_preserves_pkt (sw : Wire) (k : Nat) (hk : k ≤ 75)
    (m : List Bool) (s : State) :
    (run (SW.selW sw (base 2409) FrontierSW1591.swapBody) m s).basis (base 2409) = false ∧
    ∀ i : Fin 10,
      (run (SW.selW sw (base 2409) FrontierSW1591.swapBody) m s).basis (History5.historyMap base (5 * k) i) =
        s.basis (History5.historyMap base (5 * k) i) := by
  refine ⟨selW_clears_gen sw (base 2409) FrontierSW1591.swapBody m s, fun i => ?_⟩
  obtain ⟨u, hu, hub⟩ := historyMap_idx_bound k hk i
  rw [hu]
  exact selW_preserves_gen sw (base 2409) (base u) FrontierSW1591.swapBody
    (fun e => by have := base_injective e; omega) (swapBody_history_free u hub) m s

private theorem rawHalfWindow_preserves_pkt (d : Bool) (k active : Nat)
    (hk : 1 ≤ k) (hk75 : k ≤ 75) (ha : active < 5)
    (m : List Bool) (s : State)
    (hflag : s.basis (base 2409) = false)
    (hpc : PhaseConst (RouteA.Rolling1588.rawHalfWindow (P1Life.half (base 760) d base (base 2409)) k active) s) :
    (run (RouteA.Rolling1588.rawHalfWindow (P1Life.half (base 760) d base (base 2409)) k active) m s).basis (base 2409) = false ∧
    ∀ i : Fin 10,
      (run (RouteA.Rolling1588.rawHalfWindow (P1Life.half (base 760) d base (base 2409)) k active) m s).basis
        (History5.historyMap base (5 * k) i) = s.basis (History5.historyMap base (5 * k) i) := by
  let g := Rolling1588.g k active
  let flag := base 2409
  let c := Rolling1588.packetCarry k
  let h := renameProgram (Equiv.swap (base 719) (base 760)) (P1Life.half (base 760) d base (base 2409))
  have hgf : g ≠ flag := fun e => by have := base_injective e; omega
  have hcf : c ≠ flag := fun e => by have := base_injective e; omega
  have hgc : g ≠ c := fun e => by have := base_injective e; omega
  have hP_free : ∀ u : Nat, (u < 510 ∨ (1028 ≤ u ∧ u < 1538)) → base u ∉ wires h := by
    intro u hub hm
    rw [renameProgram_support, Finset.mem_image] at hm
    obtain ⟨x, hx, he⟩ := hm
    have h719 : base u ≠ base 719 := fun e => by have := base_injective e; omega
    have h760 : base u ≠ base 760 := fun e => by have := base_injective e; omega
    have hx_eq : x = base u := (Equiv.swap (base 719) (base 760)).injective (he.trans (Equiv.swap_apply_of_ne_of_ne h719 h760).symm)
    rw [hx_eq] at hx
    exact RouteA.Rolling1588.body_history_gap_free _ (RouteA.Rolling1588.half_support d) u (by omega) hx
  have hclr : (run (ControlLoan1589.loanWindow g flag c h) m s).basis flag = false :=
    loanWindow_clears_gen g flag c h m s
  refine ⟨hclr, fun i => ?_⟩
  obtain ⟨u, hu, hub⟩ := historyMap_idx_bound k hk75 i
  rw [hu]
  have huf : base u ≠ flag := fun e => by have := base_injective e; omega
  by_cases hug : base u = g
  · rw [hug]
    exact loanWindow_preserves_g_gen g flag c h hgf hcf (half_preserves_2409 d) m s hflag hpc
  · have hfree_mid : base u ∉ wires (renameProgram (Equiv.swap c g) h) := by
      intro hm
      rw [renameProgram_support, Finset.mem_image] at hm
      obtain ⟨x, hx, he⟩ := hm
      have huc : base u ≠ c := fun e => by have := base_injective e; omega
      have hx_eq : x = base u := (Equiv.swap c g).injective (he.trans (Equiv.swap_apply_of_ne_of_ne huc hug).symm)
      rw [hx_eq] at hx
      exact hP_free u hub hx
    exact loanWindow_preserves_ne_gen g flag c (base u) h huf hug hfree_mid m s

private theorem append_preserves_pkt (A B : Program) (flag : Wire) (f : Fin 10 → Wire) (m : List Bool) (s : State)
    (h1 : (run A (m.take (measurementCount A)) s).basis flag = false ∧
      ∀ i, (run A (m.take (measurementCount A)) s).basis (f i) = s.basis (f i))
    (h2 : (run B (m.drop (measurementCount A)) (run A (m.take (measurementCount A)) s)).basis flag = false ∧
      ∀ i, (run B (m.drop (measurementCount A)) (run A (m.take (measurementCount A)) s)).basis (f i) =
        (run A (m.take (measurementCount A)) s).basis (f i)) :
    (run (A ++ B) m s).basis flag = false ∧ ∀ i, (run (A ++ B) m s).basis (f i) = s.basis (f i) := by
  rw [run_append]
  exact ⟨h2.1, fun i => (h2.2 i).trans (h1.2 i)⟩

private theorem rawCell_preserves_pkt (d : Bool) (k active : Nat)
    (hk : 1 ≤ k) (hk75 : k ≤ 75) (ha : active < 5)
    (m : List Bool) (s : State)
    (hflag : d = true → s.basis (base 2409) = false)
    (hpc : PhaseConst (RouteA.Rolling1588.rawCell d k active) s) :
    (run (RouteA.Rolling1588.rawCell d k active) m s).basis (base 2409) = false ∧
    ∀ i : Fin 10,
      (run (RouteA.Rolling1588.rawCell d k active) m s).basis (History5.historyMap base (5 * k) i) =
        s.basis (History5.historyMap base (5 * k) i) := by
  unfold RouteA.Rolling1588.rawCell RouteA.Rolling1588.rawCellWith at hpc ⊢
  cases d
  · simp only [Bool.false_eq_true, ↓reduceIte] at hpc ⊢
    have h1 := selW_preserves_pkt (Rolling1588.s k active) k hk75
      (m.take (measurementCount (SW.selW (Rolling1588.s k active) (base 2409) FrontierSW1591.swapBody))) s
    have hpc2 := phaseConst_append_right hpc
      (m.take (measurementCount (SW.selW (Rolling1588.s k active) (base 2409) FrontierSW1591.swapBody)))
    exact append_preserves_pkt _ _ (base 2409) (History5.historyMap base (5 * k)) m s h1
      (rawHalfWindow_preserves_pkt false k active hk hk75 ha _ _ h1.1 hpc2)
  · simp only [↓reduceIte] at hpc ⊢
    have hpc1 := phaseConst_append_left hpc
    have h1 := rawHalfWindow_preserves_pkt true k active hk hk75 ha
      (m.take (measurementCount (RouteA.Rolling1588.rawHalfWindow (P1Life.half (base 760) true base (base 2409)) k active)))
      s (hflag rfl) hpc1
    exact append_preserves_pkt _ _ (base 2409) (History5.historyMap base (5 * k)) m s h1
      (selW_preserves_pkt (Rolling1588.s k active) k hk75 _ _)

private theorem rawCell_clears_2409 (d : Bool) (k active : Nat) :
    basisCleared (RouteA.Rolling1588.rawCell d k active) (base 2409) := by
  unfold RouteA.Rolling1588.rawCell RouteA.Rolling1588.rawCellWith
  cases d
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact basisCleared_append_right (loanWindow_clears_gen _ _ _ _)
  · simp only [↓reduceIte]
    exact basisCleared_append_right (selW_clears_gen _ _ _)

private theorem mid7_false_gen (c3 c4 tr0 tr1 l0 l1 : Program) (pkt : Nat → Wire) (s0 : State)
    (hc3 : ∀ st, PhaseConst c3 st → ∀ q < 10, (run c3 [] st).basis (pkt q) = st.basis (pkt q))
    (hc4 : ∀ st, PhaseConst c4 st → ∀ q < 10, (run c4 [] st).basis (pkt q) = st.basis (pkt q))
    (ht0 : ∀ st b0, (∀ q < 10, st.basis (pkt q) = b0 q) →
      ∀ q < 10, (run tr0 [] st).basis (pkt q) = (run l0 [] ⟨false, b0⟩).basis q)
    (ht1 : ∀ st b0, (∀ q < 10, st.basis (pkt q) = b0 q) →
      ∀ q < 10, (run tr1 [] st).basis (pkt q) = (run l1 [] ⟨false, b0⟩).basis q)
    (hpcM : PhaseConst (c4 ++ tr0 ++ c3 ++ c4 ++ tr1 ++ c4 ++ c3) s0) :
    ∀ q < 10, (run (c4 ++ tr0 ++ c3 ++ c4 ++ tr1 ++ c4 ++ c3) [] s0).basis (pkt q) =
      (run (l0 ++ l1) [] ⟨false, fun w => s0.basis (pkt w)⟩).basis q := by
  have hc1 := hc4 s0 (phaseConst_append_left (phaseConst_append_left (phaseConst_append_left (phaseConst_append_left (phaseConst_append_left (phaseConst_append_left hpcM))))))
  set t1 := run c4 [] s0
  have htr0 := ht0 t1 (fun w => s0.basis (pkt w)) hc1
  set t2 := run tr0 [] t1
  have hpc_r2 : PhaseConst (c3 ++ c4 ++ tr1 ++ c4 ++ c3) t2 := by
    have h := phaseConst_append_right (A := c4 ++ tr0) (by simpa only [List.append_assoc] using hpcM) []
    simpa only [t2, t1, run_append, List.take_nil, List.drop_nil, List.append_assoc] using h
  have hc2 := hc3 t2 (phaseConst_append_left (phaseConst_append_left (phaseConst_append_left (phaseConst_append_left hpc_r2))))
  set t3 := run c3 [] t2
  have hpc_r3 : PhaseConst (c4 ++ tr1 ++ c4 ++ c3) t3 := by
    simpa only [t3, List.append_assoc] using phaseConst_append_right (A := c3) (by simpa only [List.append_assoc] using hpc_r2) []
  have hc3' := hc4 t3 (phaseConst_append_left (phaseConst_append_left (phaseConst_append_left hpc_r3)))
  set t4 := run c4 [] t3
  have htr1 := ht1 t4 (run l0 [] ⟨false, fun w => s0.basis (pkt w)⟩).basis
    (fun q hq => (hc3' q hq).trans ((hc2 q hq).trans (htr0 q hq)))
  set t5 := run tr1 [] t4
  have hpc_r5 : PhaseConst (c4 ++ c3) t5 := by
    have h := phaseConst_append_right (A := c4 ++ tr1) (by simpa only [List.append_assoc] using hpc_r3) []
    simpa only [t5, t4, run_append, List.take_nil, List.drop_nil, List.append_assoc] using h
  have hc4' := hc4 t5 (phaseConst_append_left hpc_r5)
  set t6 := run c4 [] t5
  have hc5 := hc3 t6 (phaseConst_append_right hpc_r5 [])
  intro q hq
  have hsm : run (c4 ++ tr0 ++ c3 ++ c4 ++ tr1 ++ c4 ++ c3) [] s0 = run c3 [] t6 := by
    simp only [t6, t5, t4, t3, t2, t1, run_append, List.take_nil, List.drop_nil]
  rw [hsm, hc5 q hq, hc4' q hq, htr1 q hq, run_append, List.take_nil, List.drop_nil]
  exact congrFun (run_basis_indep_m l1 [] [] _ _ _) q

private theorem mid7_true_gen (c3 c4 tr0 tr1 l0 l1 : Program) (pkt : Nat → Wire) (flag : Wire) (s0 : State)
    (hfl0 : s0.basis flag = false)
    (hc3 : ∀ st, st.basis flag = false → PhaseConst c3 st →
      (run c3 [] st).basis flag = false ∧ ∀ q < 10, (run c3 [] st).basis (pkt q) = st.basis (pkt q))
    (hc4 : ∀ st, st.basis flag = false → PhaseConst c4 st →
      (run c4 [] st).basis flag = false ∧ ∀ q < 10, (run c4 [] st).basis (pkt q) = st.basis (pkt q))
    (ht0 : ∀ st b0, (∀ q < 10, st.basis (pkt q) = b0 q) →
      (st.basis flag = false → (run tr0 [] st).basis flag = false) ∧
      ∀ q < 10, (run tr0 [] st).basis (pkt q) = (run l0 [] ⟨false, b0⟩).basis q)
    (ht1 : ∀ st b0, (∀ q < 10, st.basis (pkt q) = b0 q) →
      (st.basis flag = false → (run tr1 [] st).basis flag = false) ∧
      ∀ q < 10, (run tr1 [] st).basis (pkt q) = (run l1 [] ⟨false, b0⟩).basis q)
    (hpcM : PhaseConst (c3 ++ c4 ++ tr0 ++ c4 ++ c3 ++ tr1 ++ c4) s0) :
    ∀ q < 10, (run (c3 ++ c4 ++ tr0 ++ c4 ++ c3 ++ tr1 ++ c4) [] s0).basis (pkt q) =
      (run (l0 ++ l1) [] ⟨false, fun w => s0.basis (pkt w)⟩).basis q := by
  have hc1 := hc3 s0 hfl0 (phaseConst_append_left (phaseConst_append_left (phaseConst_append_left (phaseConst_append_left (phaseConst_append_left (phaseConst_append_left hpcM))))))
  set t1 := run c3 [] s0
  have hpc_r1 : PhaseConst (c4 ++ tr0 ++ c4 ++ c3 ++ tr1 ++ c4) t1 := by
    simpa only [t1, List.append_assoc] using phaseConst_append_right (A := c3) (by simpa only [List.append_assoc] using hpcM) []
  have hc2 := hc4 t1 hc1.1 (phaseConst_append_left (phaseConst_append_left (phaseConst_append_left (phaseConst_append_left (phaseConst_append_left hpc_r1)))))
  set t2 := run c4 [] t1
  have htr0 := ht0 t2 (fun w => s0.basis (pkt w)) (fun q hq => (hc2.2 q hq).trans (hc1.2 q hq))
  set t3 := run tr0 [] t2
  have hpc_r3 : PhaseConst (c4 ++ c3 ++ tr1 ++ c4) t3 := by
    have h := phaseConst_append_right (A := c4 ++ tr0) (by simpa only [List.append_assoc] using hpc_r1) []
    simpa only [t3, t2, run_append, List.take_nil, List.drop_nil, List.append_assoc] using h
  have hc3' := hc4 t3 (htr0.1 hc2.1) (phaseConst_append_left (phaseConst_append_left (phaseConst_append_left hpc_r3)))
  set t4 := run c4 [] t3
  have hpc_r4 : PhaseConst (c3 ++ tr1 ++ c4) t4 := by
    simpa only [t4, List.append_assoc] using phaseConst_append_right (A := c4) (by simpa only [List.append_assoc] using hpc_r3) []
  have hc4' := hc3 t4 hc3'.1 (phaseConst_append_left (phaseConst_append_left hpc_r4))
  set t5 := run c3 [] t4
  have htr1 := ht1 t5 (run l0 [] ⟨false, fun w => s0.basis (pkt w)⟩).basis
    (fun q hq => (hc4'.2 q hq).trans ((hc3'.2 q hq).trans (htr0.2 q hq)))
  set t6 := run tr1 [] t5
  have hpc_r6 : PhaseConst c4 t6 := by
    have h := phaseConst_append_right (A := c3 ++ tr1) (by simpa only [List.append_assoc] using hpc_r4) []
    simpa only [t6, t5, run_append, List.take_nil, List.drop_nil, List.append_assoc] using h
  have hc5 := hc4 t6 (htr1.1 hc4'.1) hpc_r6
  intro q hq
  have hsm : run (c3 ++ c4 ++ tr0 ++ c4 ++ c3 ++ tr1 ++ c4) [] s0 = run c4 [] t6 := by
    simp only [t6, t5, t4, t3, t2, t1, run_append, List.take_nil, List.drop_nil]
  rw [hsm, hc5.2 q hq, htr1.2 q hq, run_append, List.take_nil, List.drop_nil]
  exact congrFun (run_basis_indep_m l1 [] [] _ _ _) q

private theorem rawBasePacket_eq_mid (d : Bool) (k : Nat) :
    RouteA.Rolling1588.rawBasePacket d k =
      Rolling1588.onPacket k Rolling1588.rawOpen ++ AHF.midRaw132Raw d k ++
        Rolling1588.onPacket k Rolling1588.rawClose := by
  unfold RouteA.Rolling1588.rawBasePacket AHF.midRaw132Raw
  rfl

private theorem rawOpen_split :
    Rolling1588.rawOpen = dpOldHead ++ (dpRest ++ ParityCodec5New.untwist ++ Rolling1588.d3) := by
  decide +kernel

private theorem rawClose_split :
    Rolling1588.rawClose = (Rolling1588.e3 ++ ParityCodec5New.twist ++ epPrefix) ++ epOldTail := by
  decide +kernel

private theorem rawMid_phase_and_pkt (d : Bool) (k : Nat) (hk : 1 ≤ k) (hk75 : k ≤ 75)
    (s : State) (hflag : d = true → s.basis (base 2409) = false)
    (hpc : PhaseConst (RouteA.Rolling1588.rawBasePacket d k) s) :
    let pkt (q : Nat) := MeasuredCodec5.label (History5.historyMap base (5 * k)) q
    let midRaw := Rolling1588.onPacket k (dpRest ++ ParityCodec5New.untwist ++ Rolling1588.d3) ++
      AHF.midRaw132Raw d k ++
      Rolling1588.onPacket k (Rolling1588.e3 ++ ParityCodec5New.twist ++ epPrefix)
    (s.basis (pkt 0) && s.basis (pkt 3)) =
      ((run (Rolling1588.onPacket k dpOldHead ++ midRaw) [] s).basis (pkt 0) &&
       (run (Rolling1588.onPacket k dpOldHead ++ midRaw) [] s).basis (pkt 3)) := by
  intro pkt midRaw
  let pktGlobal (q : Nat) : Wire :=
    if h : q < 10 then History5.historyMap base (5 * k) ⟨q, h⟩ else base (3000 + q)
  have hlabel_inj : Function.Injective pktGlobal := by
    intro a b hab
    by_cases ha : a < 10 <;> by_cases hb : b < 10
    · simp only [pktGlobal, ha, hb, ↓reduceDIte] at hab
      change base (if a % 2 = 0 then 5 * k + a / 2 else 1028 + 5 * k + a / 2) =
        base (if b % 2 = 0 then 5 * k + b / 2 else 1028 + 5 * k + b / 2) at hab
      have h := base_injective hab
      split_ifs at h <;> omega
    · simp only [pktGlobal, ha, hb, ↓reduceDIte] at hab
      obtain ⟨u, hu, hub⟩ := historyMap_idx_bound k hk75 ⟨a, ha⟩
      rw [hu] at hab; have := base_injective hab; omega
    · simp only [pktGlobal, ha, hb, ↓reduceDIte] at hab
      obtain ⟨u, hu, hub⟩ := historyMap_idx_bound k hk75 ⟨b, hb⟩
      rw [hu] at hab; have := base_injective hab; omega
    · simp only [pktGlobal, ha, hb, ↓reduceDIte] at hab
      have := base_injective hab; omega
  have hon_eq_glob : ∀ (P : Program), wires P ⊆ Finset.range 10 →
      Rolling1588.onPacket k P = renameProgram pktGlobal P := fun P hP => by
    apply renameProgram_congr_support
    intro q hq
    have hq10 : q < 10 := Finset.mem_range.mp (hP hq)
    simp [MeasuredCodec5.label, pktGlobal, hq10]
  have hpkt_eq_glob : ∀ q < 10, pkt q = pktGlobal q := fun q hq => by
    simp [pkt, MeasuredCodec5.label, pktGlobal, hq]
  have hsplit : RouteA.Rolling1588.rawBasePacket d k =
      Rolling1588.onPacket k dpOldHead ++ midRaw ++ Rolling1588.onPacket k epOldTail := by
    have hop : ∀ A B, Rolling1588.onPacket k (A ++ B) = Rolling1588.onPacket k A ++ Rolling1588.onPacket k B := by
      intro A B; simp only [Rolling1588.onPacket, renameProgram, List.map_append]
    rw [rawBasePacket_eq_mid, rawOpen_split, rawClose_split, hop dpOldHead, hop _ epOldTail]
    simp only [midRaw, List.append_assoc]
  rw [hsplit] at hpc
  have h2409_not_onPkt : ∀ P : Program, wires P ⊆ Finset.range 10 → base 2409 ∉ wires (Rolling1588.onPacket k P) := by
    intro P hP hm
    rw [Rolling1588.onPacket, renameProgram_support, Finset.mem_image] at hm
    obtain ⟨u, hu, he⟩ := hm
    have hu10 : u < 10 := Finset.mem_range.mp (hP hu)
    simp only [MeasuredCodec5.label, hu10, ↓reduceDIte] at he
    obtain ⟨v, hv, hvb⟩ := historyMap_idx_bound k hk75 ⟨u, hu10⟩
    rw [hv] at he; have := base_injective he; omega
  have hon_basis : ∀ (P : Program) (hP : wires P ⊆ Finset.range 10) (st : State) (q : Nat) (hq : q < 10),
      (run (Rolling1588.onPacket k P) [] st).basis (pkt q) =
        (run P [] ⟨false, fun w => st.basis (pkt w)⟩).basis q := by
    intro P hP st q hq
    rw [hon_eq_glob P hP, hpkt_eq_glob q hq]
    have hr := congrFun (congrArg State.basis (run_rename pktGlobal hlabel_inj P [] st)) q
    have h1 := hr.trans (congrFun (run_basis_indep_m P [] [] st.phase false _) q)
    exact h1.trans ((pool_run_agrees P (Finset.range 10) hP [] ⟨false, fun w => st.basis (pktGlobal w)⟩
      ⟨false, fun w => st.basis (pkt w)⟩ rfl (fun w hw => by dsimp only; rw [hpkt_eq_glob w (Finset.mem_range.mp hw)])).2 q
      (Finset.mem_range.mpr hq))
  have hon_stepSafe : ∀ (P : Program) (hP : wires P ⊆ Finset.range 10) (st : State),
      PhaseConst (Rolling1588.onPacket k P) st → stepSafe P (fun w => st.basis (pkt w)) = true := by
    intro P hP st hp
    rw [hon_eq_glob P hP] at hp
    have hss := stepSafe_of_phaseConst hp
    rw [stepSafe_rename pktGlobal hlabel_inj] at hss
    exact (stepSafe_congr P (Finset.range 10) hP (fun w hw => by rw [hpkt_eq_glob w (Finset.mem_range.mp hw)])).trans hss
  let pOpen := dpRest ++ ParityCodec5New.untwist ++ Rolling1588.d3
  let pClose := Rolling1588.e3 ++ ParityCodec5New.twist ++ epPrefix
  have h0_sub : wires dpOldHead ⊆ Finset.range 10 := local_support.1
  have h1_sub : wires pOpen ⊆ Finset.range 10 := local_support.2.2.2.2.1
  have h2_sub : wires pClose ⊆ Finset.range 10 := local_support.2.2.2.2.2
  have h3_sub : wires epOldTail ⊆ Finset.range 10 := local_support.2.1
  have ht0_sub : wires (Rolling1588.rawTransition d 0) ⊆ Finset.range 10 := Rolling1588.rawTransition_support d 0 (by decide)
  have ht1_sub : wires (Rolling1588.rawTransition d 1) ⊆ Finset.range 10 := Rolling1588.rawTransition_support d 1 (by decide)
  have hhead_pc : PhaseConst (Rolling1588.onPacket k (dpOldHead ++ pOpen)) s := by
    have h3 : Rolling1588.onPacket k dpOldHead ++ Rolling1588.onPacket k pOpen =
        Rolling1588.onPacket k (dpOldHead ++ pOpen) := by
      simp only [Rolling1588.onPacket, renameProgram, List.map_append]
    rw [← h3]
    exact phaseConst_append_left (B := AHF.midRaw132Raw d k ++ Rolling1588.onPacket k pClose ++ Rolling1588.onPacket k epOldTail)
      (by simpa only [midRaw, pOpen, pClose, List.append_assoc] using hpc)
  have hss_open : stepSafe (dpOldHead ++ pOpen) (fun w => s.basis (pkt w)) = true :=
    hon_stepSafe _ (by rw [wires_append]; exact Finset.union_subset h0_sub h1_sub) s hhead_pc
  set sOpen := run (Rolling1588.onPacket k dpOldHead ++ Rolling1588.onPacket k pOpen) [] s
  have hsOpen_flag : d = true → sOpen.basis (base 2409) = false := fun hd => by
    have hnot : base 2409 ∉ wires (Rolling1588.onPacket k (dpOldHead ++ pOpen)) :=
      h2409_not_onPkt _ (by rw [wires_append]; exact Finset.union_subset h0_sub h1_sub)
    have heq : Rolling1588.onPacket k dpOldHead ++ Rolling1588.onPacket k pOpen =
        Rolling1588.onPacket k (dpOldHead ++ pOpen) := by simp [Rolling1588.onPacket, renameProgram]
    rw [show sOpen = run (Rolling1588.onPacket k (dpOldHead ++ pOpen)) [] s by simp [sOpen, heq]]
    rw [run_preserves_outside _ _ _ _ hnot]; exact hflag hd
  have hsOpen_pkt : ∀ q < 10, sOpen.basis (pkt q) = (run (dpOldHead ++ pOpen) [] ⟨false, fun w => s.basis (pkt w)⟩).basis q := by
    intro q hq
    have heq : Rolling1588.onPacket k dpOldHead ++ Rolling1588.onPacket k pOpen =
        Rolling1588.onPacket k (dpOldHead ++ pOpen) := by simp [Rolling1588.onPacket, renameProgram]
    rw [show sOpen = run (Rolling1588.onPacket k (dpOldHead ++ pOpen)) [] s by simp [sOpen, heq]]
    exact hon_basis _ (by rw [wires_append]; exact Finset.union_subset h0_sub h1_sub) s q hq
  have hpc_after_open : PhaseConst (AHF.midRaw132Raw d k ++ Rolling1588.onPacket k pClose ++ Rolling1588.onPacket k epOldTail) sOpen := by
    have hpc' : PhaseConst ((Rolling1588.onPacket k dpOldHead ++ Rolling1588.onPacket k pOpen) ++
        (AHF.midRaw132Raw d k ++ Rolling1588.onPacket k pClose ++ Rolling1588.onPacket k epOldTail)) s := by
      simpa only [midRaw, pOpen, pClose, List.append_assoc] using hpc
    exact phaseConst_append_right hpc' []
  set sMid := run (AHF.midRaw132Raw d k) [] sOpen
  have hsMid_pkt : ∀ q < 10, sMid.basis (pkt q) =
      (run (Rolling1588.rawTransition d 0 ++ Rolling1588.rawTransition d 1) [] ⟨false, fun w => sOpen.basis (pkt w)⟩).basis q := by
    have hcell_step : ∀ (act : Nat) (ha : act < 5) (st : State),
        (d = true → st.basis (base 2409) = false) →
        PhaseConst (RouteA.Rolling1588.rawCell d k act) st →
        (run (RouteA.Rolling1588.rawCell d k act) [] st).basis (base 2409) = false ∧
        ∀ q < 10, (run (RouteA.Rolling1588.rawCell d k act) [] st).basis (pkt q) = st.basis (pkt q) := by
      intro act ha st hfl hpcC
      have h := rawCell_preserves_pkt d k act hk hk75 ha [] st hfl hpcC
      refine ⟨h.1, fun q hq => ?_⟩
      simpa only [pkt, MeasuredCodec5.label, hq, ↓reduceDIte] using h.2 ⟨q, hq⟩
    have htr_step : ∀ (idx : Nat) (hi : idx < 2) (st : State) (b0 : BasisState),
        (∀ q < 10, st.basis (pkt q) = b0 q) →
        (st.basis (base 2409) = false → (run (Rolling1588.onPacket k (Rolling1588.rawTransition d idx)) [] st).basis (base 2409) = false) ∧
        ∀ q < 10, (run (Rolling1588.onPacket k (Rolling1588.rawTransition d idx)) [] st).basis (pkt q) =
          (run (Rolling1588.rawTransition d idx) [] ⟨false, b0⟩).basis q := by
      intro idx hi st b0 hagree
      have hsub := Rolling1588.rawTransition_support d idx hi
      refine ⟨fun hfl => by rw [run_preserves_outside _ _ _ _ (h2409_not_onPkt _ hsub)]; exact hfl, fun q hq => ?_⟩
      rw [hon_basis _ hsub st q hq]
      exact (pool_run_agrees _ (Finset.range 10) hsub [] ⟨false, fun w => st.basis (pkt w)⟩ ⟨false, b0⟩ rfl
        (fun w hw => hagree w (Finset.mem_range.mp hw))).2 q (Finset.mem_range.mpr hq)
    have hpcM := phaseConst_append_left (phaseConst_append_left hpc_after_open)
    change ∀ q < 10, (run (AHF.midRaw132Raw d k) [] sOpen).basis (pkt q) =
      (run (Rolling1588.rawTransition d 0 ++ Rolling1588.rawTransition d 1) [] ⟨false, fun w => sOpen.basis (pkt w)⟩).basis q
    cases d
    · unfold AHF.midRaw132Raw at hpcM ⊢
      simp only [Bool.false_eq_true, ↓reduceIte] at hpcM ⊢
      exact mid7_false_gen (RouteA.Rolling1588.rawCell false k 3) (RouteA.Rolling1588.rawCell false k 4)
        (Rolling1588.onPacket k (Rolling1588.rawTransition false 0))
        (Rolling1588.onPacket k (Rolling1588.rawTransition false 1))
        (Rolling1588.rawTransition false 0) (Rolling1588.rawTransition false 1) pkt sOpen
        (fun st hp => (hcell_step 3 (by decide) st (fun h => Bool.noConfusion h) hp).2)
        (fun st hp => (hcell_step 4 (by decide) st (fun h => Bool.noConfusion h) hp).2)
        (fun st b0 ha => (htr_step 0 (by decide) st b0 ha).2)
        (fun st b0 ha => (htr_step 1 (by decide) st b0 ha).2)
        hpcM
    · unfold AHF.midRaw132Raw at hpcM ⊢
      simp only [↓reduceIte] at hpcM ⊢
      exact mid7_true_gen (RouteA.Rolling1588.rawCell true k 3) (RouteA.Rolling1588.rawCell true k 4)
        (Rolling1588.onPacket k (Rolling1588.rawTransition true 0))
        (Rolling1588.onPacket k (Rolling1588.rawTransition true 1))
        (Rolling1588.rawTransition true 0) (Rolling1588.rawTransition true 1) pkt (base 2409) sOpen
        (hsOpen_flag rfl)
        (fun st hf hp => hcell_step 3 (by decide) st (fun _ => hf) hp)
        (fun st hf hp => hcell_step 4 (by decide) st (fun _ => hf) hp)
        (fun st b0 ha => htr_step 0 (by decide) st b0 ha)
        (fun st b0 ha => htr_step 1 (by decide) st b0 ha)
        hpcM
  have hpc_close : PhaseConst (Rolling1588.onPacket k (pClose ++ epOldTail)) sMid := by
    have h := phaseConst_append_right (A := AHF.midRaw132Raw d k) (by simpa only [List.append_assoc] using hpc_after_open) []
    have heq : Rolling1588.onPacket k pClose ++ Rolling1588.onPacket k epOldTail =
        Rolling1588.onPacket k (pClose ++ epOldTail) := by simp [Rolling1588.onPacket, renameProgram]
    rwa [heq] at h
  have hss_close : stepSafe (pClose ++ epOldTail) (fun w => sMid.basis (pkt w)) = true :=
    hon_stepSafe _ (by rw [wires_append]; exact Finset.union_subset h2_sub h3_sub) sMid hpc_close
  have htr_safe : ∀ b0, stepSafe (Rolling1588.rawTransition d 0 ++ Rolling1588.rawTransition d 1) b0 = true := by
    have hstep0 : ∀ P : Program, measurementCount P = 0 → ∀ b0, stepSafe P b0 = true := by
      intro P hmc
      induction P with
      | nil => intro _; rfl
      | cons i rest ih =>
        cases i with
        | X _ => exact fun b0 => ih hmc _
        | CX _ _ => exact fun b0 => ih hmc _
        | CCX _ _ _ => exact fun b0 => ih hmc _
        | measureX _ _ _ => simp [measurementCount] at hmc
    exact hstep0 _ (by rw [measurementCount_append, Rolling1588.rawTransition_pure d 0 (by decide),
      Rolling1588.rawTransition_pure d 1 (by decide)])
  have hb_mid_eq : ∀ q < 10, sMid.basis (pkt q) =
      (run ((dpOldHead ++ pOpen) ++ (Rolling1588.rawTransition d 0 ++ Rolling1588.rawTransition d 1)) []
        ⟨false, fun w => s.basis (pkt w)⟩).basis q := by
    intro q hq
    rw [hsMid_pkt q hq]
    have hph := congrFun (run_basis_indep_m (Rolling1588.rawTransition d 0 ++ Rolling1588.rawTransition d 1) [] []
      false (run (dpOldHead ++ pOpen) [] ⟨false, fun w => s.basis (pkt w)⟩).phase (fun w => sOpen.basis (pkt w))) q
    rw [hph, run_append (dpOldHead ++ pOpen), List.take_nil, List.drop_nil]
    exact (pool_run_agrees _ (Finset.range 10) (by rw [wires_append]; exact Finset.union_subset ht0_sub ht1_sub) []
      ⟨(run (dpOldHead ++ pOpen) [] ⟨false, fun w => s.basis (pkt w)⟩).phase, fun w => sOpen.basis (pkt w)⟩
      (run (dpOldHead ++ pOpen) [] ⟨false, fun w => s.basis (pkt w)⟩) rfl
      (fun w hw => hsOpen_pkt w (Finset.mem_range.mp hw))).2 q (Finset.mem_range.mpr hq)
  have hss_full : stepSafe (localFull d) (fun w => s.basis (pkt w)) = true := by
    have hlf : localFull d = (dpOldHead ++ pOpen) ++ (Rolling1588.rawTransition d 0 ++ Rolling1588.rawTransition d 1) ++ (pClose ++ epOldTail) := by
      simp only [localFull, localMid, pOpen, pClose, List.append_assoc]
    rw [hlf, stepSafe_append, stepSafe_append, hss_open, htr_safe, Bool.true_and, Bool.true_and]
    exact (stepSafe_congr _ (Finset.range 10) (by rw [wires_append]; exact Finset.union_subset h2_sub h3_sub)
      (fun w hw => (hb_mid_eq w (Finset.mem_range.mp hw)).symm)).trans hss_close
  have hinv := local_anc03_invariant d (fun w => s.basis (pkt w)) hss_full
  have hfinal_pkt : ∀ q < 10, (run (Rolling1588.onPacket k dpOldHead ++ midRaw) [] s).basis (pkt q) =
      (run (dpOldHead ++ localMid d) [] ⟨false, fun w => s.basis (pkt w)⟩).basis q := by
    intro q hq
    have hmid_eq : Rolling1588.onPacket k dpOldHead ++ midRaw =
        ((Rolling1588.onPacket k dpOldHead ++ Rolling1588.onPacket k pOpen) ++ AHF.midRaw132Raw d k) ++
          Rolling1588.onPacket k pClose := by
      simp only [midRaw, pOpen, pClose, List.append_assoc]
    rw [hmid_eq, run_append, run_append, List.take_nil, List.drop_nil]
    change (run (Rolling1588.onPacket k pClose) [] sMid).basis (pkt q) = _
    rw [hon_basis pClose h2_sub sMid q hq]
    have hdm : dpOldHead ++ localMid d =
        ((dpOldHead ++ pOpen) ++ (Rolling1588.rawTransition d 0 ++ Rolling1588.rawTransition d 1)) ++ pClose := by
      simp only [localMid, pOpen, pClose, List.append_assoc]
    have hph := congrFun (run_basis_indep_m pClose [] []
      false (run ((dpOldHead ++ pOpen) ++ (Rolling1588.rawTransition d 0 ++ Rolling1588.rawTransition d 1)) []
        ⟨false, fun w => s.basis (pkt w)⟩).phase (fun w => sMid.basis (pkt w))) q
    rw [hph, hdm, run_append ((dpOldHead ++ pOpen) ++ (Rolling1588.rawTransition d 0 ++ Rolling1588.rawTransition d 1)),
      List.take_nil, List.drop_nil]
    exact (pool_run_agrees pClose (Finset.range 10) h2_sub []
      ⟨(run ((dpOldHead ++ pOpen) ++ (Rolling1588.rawTransition d 0 ++ Rolling1588.rawTransition d 1)) []
        ⟨false, fun w => s.basis (pkt w)⟩).phase, fun w => sMid.basis (pkt w)⟩
      (run ((dpOldHead ++ pOpen) ++ (Rolling1588.rawTransition d 0 ++ Rolling1588.rawTransition d 1)) []
        ⟨false, fun w => s.basis (pkt w)⟩) rfl
      (fun w hw => hb_mid_eq w (Finset.mem_range.mp hw))).2 q (Finset.mem_range.mpr hq)
  rw [hfinal_pkt 0 (by decide), hfinal_pkt 3 (by decide)]
  exact hinv

/-! ## Section 4: `rawPk132_19`, `group75SignExt24_19`, and `RefPS` Proofs (`-74 T`) -/

def rebindPermLocal : List Wire → List Wire → Equiv.Perm Wire
  | [], _ => Equiv.refl Wire
  | _, [] => Equiv.refl Wire
  | r :: rs, h :: hs => (rebindPermLocal rs hs).trans (Equiv.swap r h)

private theorem renameInstr_id_local (i : Instr) : renameInstr id i = i := by
  cases i with
  | X _ => rfl
  | CX _ _ => rfl
  | CCX _ _ _ => rfl
  | measureX t c0 c1 =>
    simp only [renameInstr, id_eq, Instr.measureX.injEq, true_and]
    exact ⟨List.map_id'' (fun c => by cases c <;> rfl) c0, List.map_id'' (fun c => by cases c <;> rfl) c1⟩

private theorem renameProgram_comp_local (f g : Wire → Wire) (P : Program) :
    renameProgram f (renameProgram g P) = renameProgram (fun w => f (g w)) P := by
  unfold renameProgram
  rw [List.map_map]
  apply List.map_congr_left
  intro i _
  cases i with
  | X _ => rfl
  | CX _ _ => rfl
  | CCX _ _ _ => rfl
  | measureX t c0 c1 =>
    simp only [Function.comp_apply, renameInstr, List.map_map, Instr.measureX.injEq, true_and]
    exact ⟨List.map_congr_left (fun c _ => by cases c <;> rfl), List.map_congr_left (fun c _ => by cases c <;> rfl)⟩

private theorem rebindMany_eq_rebindPermLocal (rs hs : List Wire) (P : Program) :
    StairLoan.rebindMany rs hs P = renameProgram (rebindPermLocal rs hs) P := by
  induction rs generalizing hs with
  | nil =>
    simp only [StairLoan.rebindMany, rebindPermLocal, Equiv.coe_refl, renameProgram]
    exact (List.map_id'' renameInstr_id_local P).symm
  | cons r rs ih =>
    cases hs with
    | nil =>
      simp only [StairLoan.rebindMany, rebindPermLocal, Equiv.coe_refl, renameProgram]
      exact (List.map_id'' renameInstr_id_local P).symm
    | cons h hs =>
      simp only [StairLoan.rebindMany, rebindPermLocal, ih hs]
      exact renameProgram_comp_local _ _ P

def phi132Fn (k : Nat) (q : Wire) : Wire :=
  Equiv.swap (base 760) WindowFieldCosts.signHost
    (rebindPermLocal exclusiveRoles68 (hosts1518 132 false)
      (OB5.sig 511 (shifted (rawPiExt24 k) q)))

private theorem phi132Fn_inj (k : Nat) : Function.Injective (phi132Fn k) := by
  intro a b h
  unfold phi132Fn at h
  exact (shifted (rawPiExt24 k)).injective
    (OB5.sig_injective 511 (by decide)
      ((rebindPermLocal exclusiveRoles68 (hosts1518 132 false)).injective
        ((Equiv.swap (base 760) WindowFieldCosts.signHost).injective h)))

private theorem rawPk132_eq_rename (d : Bool) (k : Nat) :
    rawPk132 d k = renameProgram (phi132Fn k) (RouteA.Rolling1588.rawBasePacket d k) := by
  unfold rawPk132 rawPacketExt24
  rw [rebindMany_eq_rebindPermLocal, renameProgram_comp_local, renameProgram_comp_local, renameProgram_comp_local]
  rfl

def pktLabel132 (k : Nat) (q : Nat) : Wire :=
  if h : q < 10 then phi132Fn k (History5.historyMap base (5 * k) ⟨q, h⟩)
  else archTag132

def rawMid132 (d : Bool) (k : Nat) : Program :=
  Rolling1588.onPacket k (dpRest ++ ParityCodec5New.untwist ++ Rolling1588.d3) ++
    AHF.midRaw132Raw d k ++
    Rolling1588.onPacket k (Rolling1588.e3 ++ ParityCodec5New.twist ++ epPrefix)

def rawPk132_19 (d : Bool) (k : Nat) : Program :=
  renameProgram (pktLabel132 k) dp19Head ++
    AHF.pkPiece132 k (rawMid132 d k) ++
    renameProgram (pktLabel132 k) ep19Tail

private theorem pkPiece132_eq_rename (k : Nat) (P : Program) :
    AHF.pkPiece132 k P = renameProgram (phi132Fn k) P := by
  unfold AHF.pkPiece132 AHF.pkI132
  rw [rebindMany_eq_rebindPermLocal, renameProgram_comp_local, renameProgram_comp_local, renameProgram_comp_local]
  rfl

private theorem rawPk132_split3 (d : Bool) (k : Nat) :
    rawPk132 d k =
      renameProgram (pktLabel132 k) dpOldHead ++
        AHF.pkPiece132 k (rawMid132 d k) ++
        renameProgram (pktLabel132 k) epOldTail := by
  have hbase : RouteA.Rolling1588.rawBasePacket d k =
      Rolling1588.onPacket k dpOldHead ++ rawMid132 d k ++ Rolling1588.onPacket k epOldTail := by
    have hop : ∀ A B, Rolling1588.onPacket k (A ++ B) = Rolling1588.onPacket k A ++ Rolling1588.onPacket k B := by
      intro A B; simp only [Rolling1588.onPacket, renameProgram, List.map_append]
    rw [rawBasePacket_eq_mid, rawOpen_split, rawClose_split, hop dpOldHead, hop _ epOldTail]
    simp only [rawMid132, List.append_assoc]
  rw [rawPk132_eq_rename, hbase, pkPiece132_eq_rename]
  simp only [renameProgram, List.map_append]
  have hcongr : ∀ (P : Program), wires P ⊆ Finset.range 10 →
      (Rolling1588.onPacket k P).map (renameInstr (phi132Fn k)) = P.map (renameInstr (pktLabel132 k)) := by
    intro P hP
    change renameProgram (phi132Fn k) (Rolling1588.onPacket k P) = renameProgram (pktLabel132 k) P
    rw [Rolling1588.onPacket, renameProgram_comp_local]
    apply renameProgram_congr_support
    intro q hq
    have hq10 : q < 10 := Finset.mem_range.mp (hP hq)
    simp [MeasuredCodec5.label, pktLabel132, hq10]
  rw [hcongr dpOldHead local_support.1, hcongr epOldTail local_support.2.1]

private theorem rebindPermLocal_of_not_mem (rs hs : List Wire) (q : Wire)
    (hr : rs.contains q = false) (hh : hs.contains q = false) :
    rebindPermLocal rs hs q = q := by
  induction rs generalizing hs with
  | nil => rfl
  | cons r rs ih =>
    cases hs with
    | nil => rfl
    | cons h hs =>
      simp only [List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hr hh
      simp only [rebindPermLocal, Equiv.trans_apply, ih hs hr.2 hh.2,
        Equiv.swap_apply_of_ne_of_ne hr.1 hh.1]

private theorem pktLabel132_inj11 (d : Bool) (k : Nat) (hk1 : 1 ≤ k) (hk75 : k ≤ 75) :
    ∀ a b : Fin 11, pktLabel132 k a.val = pktLabel132 k b.val → a = b := by
  have havoid : archTag132 ∉ wires (rawPk132 d k) := W4_Q1518_SemKernel.rawPk132_avoids_archTag d k hk1 hk75
  have hmem_raw : ∀ q : Fin 10, pktLabel132 k q.val ∈ wires (rawPk132 d k) := by
    intro q
    have h10 : q.val ∈ wires Rolling1588.rawOpen := by
      have hchk : (List.range 10).all (fun u => Rolling1588.rawOpen.any (fun i => (OddFullPass.instrWiresList i).contains u)) = true := by decide +kernel
      have hq := List.all_eq_true.mp hchk q.val (List.mem_range.mpr q.isLt)
      obtain ⟨i, hi, hiu⟩ := List.any_eq_true.mp hq
      exact mem_wires_iff.mpr ⟨i, hi, (mem_instrWiresList_iff i q.val).mp (List.contains_iff_mem.mp hiu)⟩
    rw [rawPk132_eq_rename, renameProgram_support, Finset.mem_image]
    refine ⟨History5.historyMap base (5 * k) q, ?_, by simp [pktLabel132, q.isLt]⟩
    unfold RouteA.Rolling1588.rawBasePacket
    rw [wires_append, wires_append]
    apply Finset.mem_union_left; apply Finset.mem_union_left
    rw [Rolling1588.onPacket, renameProgram_support, Finset.mem_image]
    exact ⟨q.val, h10, by simp [MeasuredCodec5.label, q.isLt]⟩
  intro a b hab
  by_cases ha : a.val < 10 <;> by_cases hb : b.val < 10
  · simp only [pktLabel132, ha, hb, ↓reduceDIte] at hab
    have h1 := phi132Fn_inj k hab
    have h2 : (⟨a.val, ha⟩ : Fin 10) = ⟨b.val, hb⟩ := by
      unfold History5.historyMap History5.historyId at h1
      split_ifs at h1 with hia hib hib
      · have := base_injective h1; exact Fin.ext (by omega)
      · have := base_injective h1; omega
      · have := base_injective h1; omega
      · have := base_injective h1; exact Fin.ext (by omega)
    exact Fin.ext (by simpa using congrArg Fin.val h2)
  · simp only [pktLabel132, ha, hb, ↓reduceDIte] at hab
    have hm := hmem_raw ⟨a.val, ha⟩
    simp only [pktLabel132, ha, ↓reduceDIte] at hm
    rw [hab] at hm
    exact False.elim (havoid hm)
  · simp only [pktLabel132, ha, hb, ↓reduceDIte] at hab
    have hm := hmem_raw ⟨b.val, hb⟩
    simp only [pktLabel132, hb, ↓reduceDIte] at hm
    rw [← hab] at hm
    exact False.elim (havoid hm)
  · exact Fin.ext (by omega)

theorem rawPk132_19_counts (d : Bool) (k : Nat) :
    toffoliCount (rawPk132_19 d k) + 1 = toffoliCount (rawPk132 d k) ∧
    measurementCount (rawPk132_19 d k) + 1 = measurementCount (rawPk132 d k) ∧
    gateSlots (rawPk132_19 d k) ≤ gateSlots (rawPk132 d k) := by
  rw [rawPk132_split3 d k]
  unfold rawPk132_19
  have hd : toffoliCount dp19Head = toffoliCount dpOldHead ∧
      measurementCount dp19Head + 1 = measurementCount dpOldHead ∧
      gateSlots dp19Head ≤ gateSlots dpOldHead := by decide +kernel
  have he : toffoliCount ep19Tail + 1 = toffoliCount epOldTail ∧
      measurementCount ep19Tail = measurementCount epOldTail ∧
      gateSlots ep19Tail ≤ gateSlots epOldTail := by decide +kernel
  simp only [toffoliCount_append, measurementCount_append, gateSlots_append,
    (renameProgram_counts _ _).1, (renameProgram_counts _ _).2, Baselines.rename_gateSlots]
  omega

private theorem wires_sub_insert10 (A B : Program)
    (h : A.all (fun i => (OddFullPass.instrWiresList i).all (fun u =>
      (u == 10) || B.any (fun j => (OddFullPass.instrWiresList j).contains u))) = true) :
    wires A ⊆ insert 10 (wires B) := by
  intro u hu
  obtain ⟨i, hi, hui⟩ := mem_wires_iff.mp hu
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp h i hi) u ((mem_instrWiresList_iff i u).mpr hui)
  rcases Bool.or_eq_true_iff.mp h1 with h10 | hB
  · exact (beq_iff_eq.mp h10) ▸ Finset.mem_insert_self _ _
  · obtain ⟨j, hj, hju⟩ := List.any_eq_true.mp hB
    exact Finset.mem_insert_of_mem (mem_wires_iff.mpr ⟨j, hj, (mem_instrWiresList_iff j u).mp (List.contains_iff_mem.mp hju)⟩)

theorem rawPk132_19_wires_sub (d : Bool) (k : Nat) :
    wires (rawPk132_19 d k) ⊆ insert archTag132 (wires (rawPk132 d k)) := by
  rw [rawPk132_split3 d k]
  unfold rawPk132_19
  have hd : wires dp19Head ⊆ insert 10 (wires dpOldHead) := wires_sub_insert10 _ _ (by decide +kernel)
  have he : wires ep19Tail ⊆ insert 10 (wires epOldTail) := wires_sub_insert10 _ _ (by decide +kernel)
  intro w hw
  simp only [wires_append, Finset.mem_insert, Finset.mem_union] at hw ⊢
  rcases hw with (h1 | h2) | h3
  · rw [renameProgram_support, Finset.mem_image] at h1
    obtain ⟨u, hu, rfl⟩ := h1
    rcases Finset.mem_insert.mp (hd hu) with rfl | hu'
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (Or.inl (by rw [renameProgram_support, Finset.mem_image]; exact ⟨u, hu', rfl⟩)))
  · exact Or.inr (Or.inl (Or.inr h2))
  · rw [renameProgram_support, Finset.mem_image] at h3
    obtain ⟨u, hu, rfl⟩ := h3
    rcases Finset.mem_insert.mp (he hu) with rfl | hu'
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (by rw [renameProgram_support, Finset.mem_image]; exact ⟨u, hu', rfl⟩))

private def phys11Instr : Instr → Bool
  | .X _ => true
  | .CX a b => Nat.blt a 11 && Nat.blt b 11 && (a != b)
  | .CCX a b c => Nat.blt a 11 && Nat.blt b 11 && Nat.blt c 11 && (a != c) && (b != c)
  | .measureX _ _ _ => true

theorem rawPk132_19_physical (d : Bool) (k : Nat) (hk1 : 1 ≤ k) (hk75 : k ≤ 75)
    (hq : GatePhysical (rawPk132 d k)) : GatePhysical (rawPk132_19 d k) := by
  rw [rawPk132_split3 d k, gatePhysical_append, gatePhysical_append] at hq
  unfold rawPk132_19
  rw [gatePhysical_append, gatePhysical_append]
  have hinj := pktLabel132_inj11 d k hk1 hk75
  have hphys_of : ∀ P : Program, P.all phys11Instr = true → GatePhysical (renameProgram (pktLabel132 k) P) := by
    intro P hP g hg
    rw [renameProgram, List.mem_map] at hg
    obtain ⟨i, hi, rfl⟩ := hg
    have hgi := List.all_eq_true.mp hP i hi
    cases i with
    | X _ => trivial
    | CX a b =>
      simp only [phys11Instr, Bool.and_eq_true, Nat.blt_eq, bne_iff_ne] at hgi
      simp only [renameInstr, RecordedQuantum.PhysicalInstr, ProperGate]
      intro e; exact hgi.2 (congrArg Fin.val (hinj ⟨a, hgi.1.1⟩ ⟨b, hgi.1.2⟩ e))
    | CCX a b c =>
      simp only [phys11Instr, Bool.and_eq_true, Nat.blt_eq, bne_iff_ne] at hgi
      simp only [renameInstr, RecordedQuantum.PhysicalInstr, ProperGate]
      exact ⟨fun e => hgi.1.2 (congrArg Fin.val (hinj ⟨a, hgi.1.1.1.1⟩ ⟨c, hgi.1.1.2⟩ e)),
             fun e => hgi.2 (congrArg Fin.val (hinj ⟨b, hgi.1.1.1.2⟩ ⟨c, hgi.1.1.2⟩ e))⟩
    | measureX _ _ _ => trivial
  exact ⟨⟨hphys_of dp19Head (by decide), hq.1.2⟩, hphys_of ep19Tail (by decide)⟩

theorem rawPk132_19_clears_archTag (d : Bool) (k : Nat) (hk1 : 1 ≤ k) (hk75 : k ≤ 75) :
    basisCleared (rawPk132_19 d k) archTag132 := by
  unfold rawPk132_19
  apply basisCleared_append_right
  have hinj := pktLabel132_inj11 d k hk1 hk75
  intro m s
  have hne6 : pktLabel132 k 6 ≠ archTag132 := fun e => by
    have h := congrArg Fin.val (hinj ⟨6, by decide⟩ ⟨10, by decide⟩ e); simp at h
  have hne9 : pktLabel132 k 9 ≠ archTag132 := fun e => by
    have h := congrArg Fin.val (hinj ⟨9, by decide⟩ ⟨10, by decide⟩ e); simp at h
  have h10 : pktLabel132 k 10 = archTag132 := rfl
  simp only [ep19Tail, renameProgram, List.map_cons, List.map_nil, renameInstr, h10,
    run, measureAndCorrect, correct_basis, writeBit,
    Function.update_of_ne hne6.symm, Function.update_of_ne hne9.symm, Function.update_self]

private theorem phi132Fn_2409 (k : Nat) (hk75 : k ≤ 75) : phi132Fn k (base 2409) = base 2409 := by
  unfold phi132Fn
  have hpi : shifted (rawPiExt24 k) (base 2409) = base 2409 := by
    have h1 : rawPiExt24 k 2409 = 2409 := by
      unfold rawPiExt24
      have hw1 : w1Ext24 k < 2000 := by
        unfold w1Ext24; split_ifs
        · decide +kernel
        · have hbd : ∀ i : Fin 204, W4_Q1518_Walk380.piExt24_0InvB (Placement5.H i.val) < 2000 := by decide +kernel
          exact hbd ⟨2 * k + 1, by omega⟩
      have hW : Placement5.W (2 * k + 1) < 2000 := by unfold Placement5.W; omega
      simp only [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne (by omega : 2409 ≠ Placement5.W (2 * k + 1)) (by omega : 2409 ≠ w1Ext24 k)]
      exact W4_Q1518_LoanDefs.piExt24_outside k 2409 (by omega)
        (by unfold Placement5.zeroRegion Placement5.workRegion Placement5.holeRegion; omega)
    change shiftedFn (rawPiExt24 k) (base 2409) = base 2409
    simp only [shiftedFn, base, Wire, show ¬ (2409 + 16 < 16) by decide, ↓reduceIte, Nat.add_sub_cancel, h1]
  rw [hpi, show OB5.sig 511 (base 2409) = base 2409 by decide +kernel,
      rebindPermLocal_of_not_mem exclusiveRoles68 (hosts1518 132 false) (base 2409) (by decide +kernel) (by decide +kernel)]
  exact Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)

theorem rawPk132_19_clears_2409 (d : Bool) (k : Nat) (hk1 : 1 ≤ k) (hk75 : k ≤ 75) :
    basisCleared (rawPk132_19 d k) (base 2409) := by
  have hphi2409 := phi132Fn_2409 k hk75
  have h2409_not_ep : base 2409 ∉ wires (renameProgram (pktLabel132 k) ep19Tail) := by
    intro hm
    rw [renameProgram_support, Finset.mem_image] at hm
    obtain ⟨u, hu, he⟩ := hm
    have hu11 : u < 11 := by
      have hsup : wires ep19Tail ⊆ Finset.range 11 := wires_sub_range_of_all _ 11 (by decide +kernel)
      exact Finset.mem_range.mp (hsup hu)
    by_cases hu10 : u < 10
    · simp only [pktLabel132, hu10, ↓reduceDIte] at he
      rw [← hphi2409] at he
      have h1 := phi132Fn_inj k he
      obtain ⟨v, hv, hvb⟩ := historyMap_idx_bound k hk75 ⟨u, hu10⟩
      rw [hv] at h1; have := base_injective h1; omega
    · simp only [pktLabel132, hu10, ↓reduceDIte] at he
      have : archTag132 ≠ base 2409 := by decide +kernel
      exact this he
  have h2409_not_onClose : base 2409 ∉ wires (Rolling1588.onPacket k (Rolling1588.e3 ++ ParityCodec5New.twist ++ epPrefix)) := by
    intro hm
    rw [Rolling1588.onPacket, renameProgram_support, Finset.mem_image] at hm
    obtain ⟨u, hu, he⟩ := hm
    have hu10 : u < 10 := Finset.mem_range.mp (local_support.2.2.2.2.2 hu)
    simp only [MeasuredCodec5.label, hu10, ↓reduceDIte] at he
    obtain ⟨v, hv, hvb⟩ := historyMap_idx_bound k hk75 ⟨u, hu10⟩
    rw [hv] at he; have := base_injective he; omega
  have hmid_clr : basisCleared (rawMid132 d k) (base 2409) := by
    unfold rawMid132
    apply basisCleared_append_not_mem _ h2409_not_onClose
    apply basisCleared_append_right
    unfold AHF.midRaw132Raw
    cases d
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact basisCleared_append_right (rawCell_clears_2409 false k 3)
    · simp only [↓reduceIte]; exact basisCleared_append_right (rawCell_clears_2409 true k 4)
  unfold rawPk132_19
  apply basisCleared_append_not_mem _ h2409_not_ep
  apply basisCleared_append_right
  rw [pkPiece132_eq_rename]
  exact basisCleared_rename_inj (phi132Fn k) (phi132Fn_inj k) hphi2409 hmid_clr

private theorem dpOldHead_stepSafe_gen (f : Nat → Wire)
    (hinj : ∀ a b : Fin 11, f a.val = f b.val → a = b) (b : BasisState)
    (hss : stepSafe (renameProgram f dpOldHead) b = true) : b (f 5) = false := by
  have hne : ∀ (a b : Nat) (ha : a < 11) (hb : b < 11), a ≠ b → f a ≠ f b :=
    fun a b ha hb hab e => hab (congrArg Fin.val (hinj ⟨a, ha⟩ ⟨b, hb⟩ e))
  have h05 := hne 0 5 (by decide) (by decide) (by decide)
  have h35 := hne 3 5 (by decide) (by decide) (by decide)
  have h45 := hne 4 5 (by decide) (by decide) (by decide)
  have h56 := hne 5 6 (by decide) (by decide) (by decide)
  have h59 := hne 5 9 (by decide) (by decide) (by decide)
  have h06 := hne 0 6 (by decide) (by decide) (by decide)
  have h09 := hne 0 9 (by decide) (by decide) (by decide)
  have h36 := hne 3 6 (by decide) (by decide) (by decide)
  have h39 := hne 3 9 (by decide) (by decide) (by decide)
  have h46 := hne 4 6 (by decide) (by decide) (by decide)
  have h49 := hne 4 9 (by decide) (by decide) (by decide)
  have h69 := hne 6 9 (by decide) (by decide) (by decide)
  rw [dpOldHead_eq] at hss
  simp only [renameProgram, List.map_cons, List.map_nil, renameInstr, renameCorrection,
    stepSafe, corrBit, Bool.xor_false, Bool.and_true, beq_iff_eq, writeBit,
    Function.update_self, Function.update_of_ne h56, Function.update_of_ne h59,
    Function.update_of_ne h56.symm, Function.update_of_ne h59.symm,
    Function.update_of_ne h05, Function.update_of_ne h06, Function.update_of_ne h09,
    Function.update_of_ne h35, Function.update_of_ne h36, Function.update_of_ne h39,
    Function.update_of_ne h45, Function.update_of_ne h46, Function.update_of_ne h49,
    Function.update_of_ne h69] at hss
  cases h1 : b (f 5) <;> cases h2 : b (f 0) <;> cases h3 : b (f 3) <;> simp_all

private theorem dp19Head_rel_gen (f : Nat → Wire)
    (hinj : ∀ a b : Fin 11, f a.val = f b.val → a = b) (s : State)
    (htag : s.basis (f 10) = false) (hp5 : s.basis (f 5) = false) :
    run (renameProgram f dp19Head) [] s =
      ⟨(run (renameProgram f dpOldHead) [false] s).phase,
       writeBit (run (renameProgram f dpOldHead) [false] s).basis (f 10) (s.basis (f 0) && s.basis (f 3))⟩ := by
  have hne : ∀ (a b : Nat) (ha : a < 11) (hb : b < 11), a ≠ b → f a ≠ f b :=
    fun a b ha hb hab e => hab (congrArg Fin.val (hinj ⟨a, ha⟩ ⟨b, hb⟩ e))
  have h05 := hne 0 5 (by decide) (by decide) (by decide)
  have h35 := hne 3 5 (by decide) (by decide) (by decide)
  have h45 := hne 4 5 (by decide) (by decide) (by decide)
  have h56 := hne 5 6 (by decide) (by decide) (by decide)
  have h59 := hne 5 9 (by decide) (by decide) (by decide)
  have h06 := hne 0 6 (by decide) (by decide) (by decide)
  have h09 := hne 0 9 (by decide) (by decide) (by decide)
  have h36 := hne 3 6 (by decide) (by decide) (by decide)
  have h39 := hne 3 9 (by decide) (by decide) (by decide)
  have h46 := hne 4 6 (by decide) (by decide) (by decide)
  have h49 := hne 4 9 (by decide) (by decide) (by decide)
  have h69 := hne 6 9 (by decide) (by decide) (by decide)
  have h0t := hne 0 10 (by decide) (by decide) (by decide)
  have h3t := hne 3 10 (by decide) (by decide) (by decide)
  have h4t := hne 4 10 (by decide) (by decide) (by decide)
  have h5t := hne 5 10 (by decide) (by decide) (by decide)
  have h6t := hne 6 10 (by decide) (by decide) (by decide)
  have h9t := hne 9 10 (by decide) (by decide) (by decide)
  simp only [dp19Head, dpOldHead_eq, renameProgram, List.map_cons, List.map_nil,
    renameInstr, renameCorrection, run, List.headD_cons, List.tail_cons, measureAndCorrect,
    Bool.false_eq_true, if_false, correct_eq, correct_basis, corrBit,
    Bool.false_and, Bool.xor_false]
  apply State.extensionality
  · rfl
  · funext w
    simp only [writeBit]
    by_cases hwt : w = f 10
    · rw [hwt]
      simp only [Function.update_self, Function.update_of_ne h6t.symm, Function.update_of_ne h9t.symm,
        Function.update_of_ne h06, Function.update_of_ne h09, Function.update_of_ne h36, Function.update_of_ne h39,
        htag, Bool.false_xor]
    · simp only [Function.update_of_ne hwt]
      by_cases hw5 : w = f 5
      · rw [hw5]
        simp only [Function.update_self, Function.update_of_ne h56, Function.update_of_ne h59,
          Function.update_of_ne h5t, hp5]
      · simp only [Function.update_of_ne hw5]
        by_cases hw6 : w = f 6
        · rw [hw6]
          simp only [Function.update_self,
            Function.update_of_ne h6t, Function.update_of_ne h6t.symm,
            Function.update_of_ne h56, Function.update_of_ne h56.symm,
            Function.update_of_ne h06, Function.update_of_ne h06.symm,
            Function.update_of_ne h36, Function.update_of_ne h36.symm,
            Function.update_of_ne h46, Function.update_of_ne h46.symm,
            Function.update_of_ne h69, Function.update_of_ne h69.symm,
            Function.update_of_ne h09, Function.update_of_ne h39, Function.update_of_ne h49,
            Function.update_of_ne h59, Function.update_of_ne h9t, Function.update_of_ne h9t.symm,
            Function.update_of_ne h05, Function.update_of_ne h35, Function.update_of_ne h45,
            Function.update_of_ne h0t, Function.update_of_ne h3t, Function.update_of_ne h4t, Function.update_of_ne h5t,
            htag, hp5, Bool.false_xor]
        · simp only [Function.update_of_ne hw6, Function.update_of_ne hwt, Function.update_of_ne hw5]

private theorem epOldTail_stepSafe_gen (f : Nat → Wire)
    (hinj : ∀ a b : Fin 11, f a.val = f b.val → a = b) (b : BasisState)
    (hss : stepSafe (renameProgram f epOldTail) b = true) :
    b (f 5) = false ∧ b (f 6) = (b (f 0) && b (f 3) && b (f 4)) := by
  have hne : ∀ (a b : Nat) (ha : a < 11) (hb : b < 11), a ≠ b → f a ≠ f b :=
    fun a b ha hb hab e => hab (congrArg Fin.val (hinj ⟨a, ha⟩ ⟨b, hb⟩ e))
  have h05 := hne 0 5 (by decide) (by decide) (by decide)
  have h35 := hne 3 5 (by decide) (by decide) (by decide)
  have h45 := hne 4 5 (by decide) (by decide) (by decide)
  have h56 := hne 5 6 (by decide) (by decide) (by decide)
  have h06 := hne 0 6 (by decide) (by decide) (by decide)
  have h36 := hne 3 6 (by decide) (by decide) (by decide)
  have h46 := hne 4 6 (by decide) (by decide) (by decide)
  rw [epOldTail_eq, epOldTailLit] at hss
  simp only [renameProgram, List.map_cons, List.map_nil, renameInstr, renameCorrection,
    stepSafe, corrBit, Bool.xor_false, Bool.and_true, Bool.and_eq_true, beq_iff_eq, writeBit,
    Function.update_self, Function.update_of_ne h56, Function.update_of_ne h56.symm,
    Function.update_of_ne h46, Function.update_of_ne h45,
    Function.update_of_ne h06, Function.update_of_ne h05,
    Function.update_of_ne h36, Function.update_of_ne h35] at hss
  rcases hss with ⟨h6, h5⟩
  have hp5 : b (f 5) = false := by
    cases a : b (f 5) <;> cases b0 : b (f 0) <;> cases b3 : b (f 3) <;> simp_all
  refine ⟨hp5, ?_⟩
  rw [hp5, Bool.false_xor] at h6
  exact h6

private theorem ep19Tail_rel_gen (f : Nat → Wire)
    (hinj : ∀ a b : Fin 11, f a.val = f b.val → a = b) (t : State) (mT : List Bool)
    (ht5 : t.basis (f 5) = false) (ht6 : t.basis (f 6) = (t.basis (f 0) && t.basis (f 3) && t.basis (f 4)))
    (httag : t.basis (f 10) = false) :
    run (renameProgram f ep19Tail) mT ⟨t.phase, writeBit t.basis (f 10) (t.basis (f 0) && t.basis (f 3))⟩ =
      run (renameProgram f epOldTail) mT t := by
  have hne : ∀ (a b : Nat) (ha : a < 11) (hb : b < 11), a ≠ b → f a ≠ f b :=
    fun a b ha hb hab e => hab (congrArg Fin.val (hinj ⟨a, ha⟩ ⟨b, hb⟩ e))
  have h05 := hne 0 5 (by decide) (by decide) (by decide)
  have h35 := hne 3 5 (by decide) (by decide) (by decide)
  have h45 := hne 4 5 (by decide) (by decide) (by decide)
  have h56 := hne 5 6 (by decide) (by decide) (by decide)
  have h06 := hne 0 6 (by decide) (by decide) (by decide)
  have h36 := hne 3 6 (by decide) (by decide) (by decide)
  have h46 := hne 4 6 (by decide) (by decide) (by decide)
  have h0t := hne 0 10 (by decide) (by decide) (by decide)
  have h3t := hne 3 10 (by decide) (by decide) (by decide)
  have h4t := hne 4 10 (by decide) (by decide) (by decide)
  have h5t := hne 5 10 (by decide) (by decide) (by decide)
  have h6t := hne 6 10 (by decide) (by decide) (by decide)
  simp only [ep19Tail, epOldTail_eq, epOldTailLit, renameProgram, List.map_cons, List.map_nil,
    renameInstr, renameCorrection, run, measureAndCorrect, correct_eq, correct_basis, corrBit]
  apply State.extensionality
  · cases hm0 : mT.headD false <;> cases hm1 : mT.tail.headD false <;>
      simp only [Bool.false_eq_true, if_false, if_true, correct_eq, correct_basis, corrBit,
        Bool.false_and, Bool.true_and, Bool.and_false, Bool.and_true,
        Bool.xor_false, Bool.false_xor, Bool.xor_true, Bool.true_xor, writeBit,
        Function.update_self, Function.update_of_ne h6t, Function.update_of_ne h6t.symm,
        Function.update_of_ne h5t, Function.update_of_ne h5t.symm,
        Function.update_of_ne h4t, Function.update_of_ne h46, Function.update_of_ne h45,
        Function.update_of_ne h56, Function.update_of_ne h56.symm,
        Function.update_of_ne h0t, Function.update_of_ne h06, Function.update_of_ne h05,
        Function.update_of_ne h3t, Function.update_of_ne h36, Function.update_of_ne h35,
        ht5, ht6]
  · funext w
    simp only [correct_basis, writeBit]
    have hpre_swap : Function.update (Function.update (Function.update t.basis (f 10) (t.basis (f 0) && t.basis (f 3))) (f 6) false) (f 10) false =
        Function.update (Function.update (Function.update t.basis (f 5) (t.basis (f 5) ^^ (t.basis (f 0) && t.basis (f 3)))) (f 6) false) (f 5) false := by
      funext u
      by_cases hu6 : u = f 6
      · rw [hu6]; simp [Function.update_of_ne h6t, Function.update_of_ne h56.symm]
      by_cases hut : u = f 10
      · rw [hut]; simp [Function.update_of_ne h5t.symm, Function.update_of_ne h6t.symm, httag]
      by_cases hu5 : u = f 5
      · rw [hu5]; simp [Function.update_of_ne h5t, Function.update_of_ne h56, ht5]
      simp [Function.update_of_ne hu6, Function.update_of_ne hut, Function.update_of_ne hu5]
    rw [hpre_swap]

attribute [local irreducible] run

/-- Core single-packet semantic equivalence: `rawPk132_19 d k` simulates `rawPk132 d k` whenever
    `archTag132` (and `base 2409` for `d = true`) is clean at entry and `PhaseConst (rawPk132 d k) s`. -/
theorem rawPk132_19_sim (d : Bool) (k : Nat) (hk1 : 1 ≤ k) (hk75 : k ≤ 75)
    (s : State) (htag : s.basis archTag132 = false) (hflag : d = true → s.basis (base 2409) = false)
    (hpc : PhaseConst (rawPk132 d k) s) (m : List Bool) :
    ∃ m', run (rawPk132_19 d k) m s = run (rawPk132 d k) m' s := by
  have hinj := pktLabel132_inj11 d k hk1 hk75
  set p0 := pktLabel132 k 0; set p3 := pktLabel132 k 3; set p4 := pktLabel132 k 4
  set p5 := pktLabel132 k 5; set p6 := pktLabel132 k 6
  have hpc_base : PhaseConst (RouteA.Rolling1588.rawBasePacket d k) (pullState (phi132Fn k) s) :=
    phaseConst_pullState (phi132Fn k) (phi132Fn_inj k) (RouteA.Rolling1588.rawBasePacket d k) s
      (by rwa [← rawPk132_eq_rename])
  have hphi2409 := phi132Fn_2409 k hk75
  have hflag_pull : d = true → (pullState (phi132Fn k) s).basis (base 2409) = false := fun hd => by
    change s.basis (phi132Fn k (base 2409)) = false; rw [hphi2409]; exact hflag hd
  have hanc03_base := rawMid_phase_and_pkt d k hk1 hk75 (pullState (phi132Fn k) s) hflag_pull hpc_base
  set HeadOld := renameProgram (pktLabel132 k) dpOldHead
  set HeadNew := renameProgram (pktLabel132 k) dp19Head
  set Mid := AHF.pkPiece132 k (rawMid132 d k)
  set TailOld := renameProgram (pktLabel132 k) epOldTail
  set TailNew := renameProgram (pktLabel132 k) ep19Tail
  have hsplit_old : rawPk132 d k = HeadOld ++ Mid ++ TailOld := rawPk132_split3 d k
  have hsplit_new : rawPk132_19 d k = HeadNew ++ Mid ++ TailNew := rfl
  have htag_not_Mid : archTag132 ∉ wires Mid := by
    have hav := W4_Q1518_SemKernel.rawPk132_avoids_archTag d k hk1 hk75
    rw [hsplit_old, wires_append, wires_append] at hav
    intro hm; exact hav (Finset.mem_union_left (wires TailOld) (Finset.mem_union_right (wires HeadOld) hm))
  rw [hsplit_old] at hpc
  have hpc_head := phaseConst_append_left (phaseConst_append_left hpc)
  have hp5_zero : s.basis p5 = false :=
    dpOldHead_stepSafe_gen (pktLabel132 k) hinj s.basis (stepSafe_of_phaseConst hpc_head)
  have hhead_rel : run HeadNew [] s = ⟨(run HeadOld [false] s).phase,
      writeBit (run HeadOld [false] s).basis archTag132 (s.basis p0 && s.basis p3)⟩ :=
    dp19Head_rel_gen (pktLabel132 k) hinj s htag hp5_zero
  have hmHeadNew : measurementCount HeadNew = 0 := by
    simp [HeadNew, (renameProgram_counts _ _).2]; decide
  have hmHeadOld : measurementCount HeadOld = 1 := by
    simp [HeadOld, (renameProgram_counts _ _).2]; decide
  refine ⟨false :: m, ?_⟩
  rw [hsplit_new, hsplit_old, run_append (HeadNew ++ Mid) TailNew, run_append (HeadOld ++ Mid) TailOld]
  have htakeMid : (false :: m).take (measurementCount (HeadOld ++ Mid)) = false :: m.take (measurementCount Mid) := by
    rw [measurementCount_append, hmHeadOld, Nat.add_comm, List.take_succ_cons]
  have hdropMid : (false :: m).drop (measurementCount (HeadOld ++ Mid)) = m.drop (measurementCount Mid) := by
    rw [measurementCount_append, hmHeadOld, Nat.add_comm, List.drop_succ_cons]
  have htakeMidNew : m.take (measurementCount (HeadNew ++ Mid)) = m.take (measurementCount Mid) := by
    rw [measurementCount_append, hmHeadNew, Nat.zero_add]
  have hdropMidNew : m.drop (measurementCount (HeadNew ++ Mid)) = m.drop (measurementCount Mid) := by
    rw [measurementCount_append, hmHeadNew, Nat.zero_add]
  rw [htakeMidNew, hdropMidNew, htakeMid, hdropMid]
  have hmid_old_eq : run (HeadOld ++ Mid) (false :: m.take (measurementCount Mid)) s =
      run Mid (m.take (measurementCount Mid)) (run HeadOld [false] s) := by
    rw [run_append]; simp only [hmHeadOld, List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero]
  have hmid_new_eq : run (HeadNew ++ Mid) (m.take (measurementCount Mid)) s =
      run Mid (m.take (measurementCount Mid)) (run HeadNew [] s) := by
    rw [run_append]; simp only [hmHeadNew, List.take_zero, List.drop_zero]
  rw [hmid_old_eq, hmid_new_eq, hhead_rel]
  set t := run Mid (m.take (measurementCount Mid)) (run HeadOld [false] s)
  have hmid_comm : run Mid (m.take (measurementCount Mid))
      ⟨(run HeadOld [false] s).phase, writeBit (run HeadOld [false] s).basis archTag132 (s.basis p0 && s.basis p3)⟩ =
      ⟨t.phase, writeBit t.basis archTag132 (s.basis p0 && s.basis p3)⟩ :=
    run_update_of_not_mem_wires Mid htag_not_Mid _ _ _ _
  rw [hmid_comm]
  have hpc_tail : PhaseConst TailOld t := by
    have h := phaseConst_append_right (A := HeadOld ++ Mid) hpc (false :: m.take (measurementCount Mid))
    rwa [hmid_old_eq] at h
  have ht_p5_p6 : t.basis p5 = false ∧ t.basis p6 = (t.basis p0 && t.basis p3 && t.basis p4) :=
    epOldTail_stepSafe_gen (pktLabel132 k) hinj t.basis (stepSafe_of_phaseConst hpc_tail)
  have ht_tag : t.basis archTag132 = false := by
    have h1 : archTag132 ∉ wires (HeadOld ++ Mid) := by
      have hav := W4_Q1518_SemKernel.rawPk132_avoids_archTag d k hk1 hk75
      rw [hsplit_old, wires_append] at hav
      intro hm; exact hav (Finset.mem_union_left (wires TailOld) hm)
    rw [← hmid_old_eq, run_preserves_outside _ _ _ _ h1]; exact htag
  have ht_anc03 : (s.basis p0 && s.basis p3) = (t.basis p0 && t.basis p3) := by
    have hpre_eq : run (HeadOld ++ Mid) [] s = run (renameProgram (phi132Fn k)
        (Rolling1588.onPacket k dpOldHead ++ rawMid132 d k)) [] s := by
      have hhe : HeadOld = renameProgram (phi132Fn k) (Rolling1588.onPacket k dpOldHead) := by
        rw [Rolling1588.onPacket, renameProgram_comp_local]
        exact (renameProgram_congr_support _ _ dpOldHead (fun q hq => by
          have hq10 : q < 10 := Finset.mem_range.mp (local_support.1 hq)
          simp [MeasuredCodec5.label, pktLabel132, hq10])).symm
      rw [hhe, show Mid = renameProgram (phi132Fn k) (rawMid132 d k) from pkPiece132_eq_rename k _,
          ← Six505.rename_append]
    have ht_indep : t.basis = (run (HeadOld ++ Mid) [] s).basis := by
      rw [← hmid_old_eq]; exact run_basis_indep_m _ _ _ _ _ _
    have hp0_eq : phi132Fn k (MeasuredCodec5.label (History5.historyMap base (5 * k)) 0) = p0 := by
      simp only [p0, pktLabel132, MeasuredCodec5.label, show (0 : Nat) < 10 by decide, ↓reduceDIte]
    have hp3_eq : phi132Fn k (MeasuredCodec5.label (History5.historyMap base (5 * k)) 3) = p3 := by
      simp only [p3, pktLabel132, MeasuredCodec5.label, show (3 : Nat) < 10 by decide, ↓reduceDIte]
    have hren0 := congrFun (congrArg State.basis (run_rename (phi132Fn k) (phi132Fn_inj k)
      (Rolling1588.onPacket k dpOldHead ++ rawMid132 d k) [] s)) (MeasuredCodec5.label (History5.historyMap base (5 * k)) 0)
    have hren3 := congrFun (congrArg State.basis (run_rename (phi132Fn k) (phi132Fn_inj k)
      (Rolling1588.onPacket k dpOldHead ++ rawMid132 d k) [] s)) (MeasuredCodec5.label (History5.historyMap base (5 * k)) 3)
    dsimp only [pullState] at hren0 hren3 hanc03_base
    rw [hp0_eq] at hren0 hanc03_base
    rw [hp3_eq] at hren3 hanc03_base
    rw [ht_indep, hpre_eq, hren0, hren3]
    exact hanc03_base
  rw [ht_anc03]
  exact ep19Tail_rel_gen (pktLabel132 k) hinj t (m.drop (measurementCount Mid)) ht_p5_p6.1 ht_p5_p6.2 ht_tag

/-! ## Section 5: `rawGroup132_19`, `group75SignExt24_19`, and Full `-74 T` `RefPS` Lifting -/

def rawGroup132_19 (d : Bool) (j n : Nat) : Program :=
  PacketSequence.program d (rawPk132_19 d) j n

def group75Body24_19 (d : Bool) : Program :=
  WindowFieldCosts.ordered d (sten132 10 (!d))
  (WindowFieldCosts.ordered d (rawGroup132_19 d 12 1)
  (WindowFieldCosts.ordered d (sten132 13 (!d))
  (WindowFieldCosts.ordered d (rawGroup132_19 d 15 1)
  (WindowFieldCosts.ordered d (sten132 16 (!d))
  (WindowFieldCosts.ordered d (rawGroup132_19 d 18 1)
  (WindowFieldCosts.ordered d (sten132 19 (!d))
  (WindowFieldCosts.ordered d (rawGroup132_19 d 21 1)
  (WindowFieldCosts.ordered d (sten132 22 (!d))
  (WindowFieldCosts.ordered d (rawGroup132_19 d 24 1)
  (WindowFieldCosts.ordered d (sten132 25 (!d))
  (WindowFieldCosts.ordered d (rawGroup132_19 d 27 1)
  (WindowFieldCosts.ordered d (sten132 28 (!d))
  (WindowFieldCosts.ordered d (rawGroup132_19 d 30 1)
  (WindowFieldCosts.ordered d (sten132 31 (!d))
  (WindowFieldCosts.ordered d (rawGroup132_19 d 33 2)
  (WindowFieldCosts.ordered d (sten132 35 (!d))
  (WindowFieldCosts.ordered d (rawGroup132_19 d 37 2)
  (WindowFieldCosts.ordered d (sten132 39 (!d))
  (WindowFieldCosts.ordered d (rawGroup132_19 d 41 2)
  (WindowFieldCosts.ordered d (sten132 43 (!d))
  (WindowFieldCosts.ordered d (rawGroup132_19 d 45 2)
  (WindowFieldCosts.ordered d (sten132 47 (!d))
  (WindowFieldCosts.ordered d (rawGroup132_19 d 49 2)
  (WindowFieldCosts.ordered d (sten132 51 (!d))
  (WindowFieldCosts.ordered d (rawGroup132_19 d 53 2)
  (WindowFieldCosts.ordered d (sten132 55 (!d))
  (WindowFieldCosts.ordered d (rawGroup132_19 d 57 2)
  (WindowFieldCosts.ordered d (sten132 59 (!d))
  (WindowFieldCosts.ordered d (rawGroup132_19 d 61 2)
  (WindowFieldCosts.ordered d (sten132 63 (!d))
  (WindowFieldCosts.ordered d (rawGroup132_19 d 65 2)
  (WindowFieldCosts.ordered d (sten132 67 (!d))
  (WindowFieldCosts.ordered d (rawGroup132_19 d 69 2)
  (WindowFieldCosts.ordered d (sten132 71 (!d))
  (WindowFieldCosts.ordered d (rawGroup132_19 d 73 1)
  (sten132 74 (!d)))))))))))))))))))))))))))))))))))))

def group75SignExt24_19 (d : Bool) : Program :=
  signErasePay (signPayUpTo 75) ++
    WindowFieldCosts.ordered d (rawGroup132_19 d 1 9) (group75Body24_19 d) ++
    signBracketPay (signPayUpTo 75)

/-- Conditional `RefPS`: `P` simulates `Q` whenever `s` satisfies precondition `Pre`,
    and its wires are contained in `insert archTag132 (wires Q)`. -/
structure RefPSCond (Pre : State → Prop) (P Q : Program) (dT : Nat) : Prop where
  sim   : ∀ s, Pre s → PhaseConst Q s → ∀ m, ∃ m', run P m s = run Q m' s
  phys  : GatePhysical Q → GatePhysical P
  wsub  : wires P ⊆ insert archTag132 (wires Q)
  tof   : toffoliCount P + dT = toffoliCount Q
  mle   : measurementCount P ≤ measurementCount Q
  slots : gateSlots P ≤ gateSlots Q

private theorem rawGroup132_19_refCond (d : Bool) (j n : Nat) (hj1 : 1 ≤ j) (hjn : j + n ≤ 76) :
    RefPSCond (fun s => s.basis archTag132 = false ∧ (d = true → s.basis (base 2409) = false))
      (rawGroup132_19 d j n) (rawGroup132 d j n) n ∧
    (0 < n → basisCleared (rawGroup132_19 d j n) archTag132 ∧ basisCleared (rawGroup132_19 d j n) (base 2409)) := by
  induction n generalizing j with
  | zero =>
    simp only [rawGroup132_19, rawGroup132, PacketSequence.program]
    refine ⟨{ sim := fun _ _ _ m => ⟨m, rfl⟩, phys := id, wsub := Finset.subset_insert _ _,
              tof := rfl, mle := Nat.le_refl _, slots := Nat.le_refl _ }, fun h => by omega⟩
  | succ m ih =>
    have hstep : ∀ (A A' B B' : Program) (nA nB : Nat),
        RefPSCond (fun s => s.basis archTag132 = false ∧ (d = true → s.basis (base 2409) = false)) A A' nA →
        RefPSCond (fun s => s.basis archTag132 = false ∧ (d = true → s.basis (base 2409) = false)) B B' nB →
        basisCleared A archTag132 → basisCleared A (base 2409) →
        RefPSCond (fun s => s.basis archTag132 = false ∧ (d = true → s.basis (base 2409) = false))
          (A ++ B) (A' ++ B') (nA + nB) := by
      intro A A' B B' nA nB hA hB hcl1 hcl2
      refine {
        sim := fun s hpre hpc ms => by
          have hpcA := phaseConst_append_left hpc
          obtain ⟨mA', eA⟩ := hA.sim s hpre hpcA (ms.take (measurementCount A))
          have hpcB := phaseConst_append_right hpc mA'
          have hpreB : (run A' mA' s).basis archTag132 = false ∧ (d = true → (run A' mA' s).basis (base 2409) = false) := by
            rw [← eA]; exact ⟨hcl1 _ _, fun _ => hcl2 _ _⟩
          obtain ⟨mB', eB⟩ := hB.sim (run A' mA' s) hpreB hpcB (ms.drop (measurementCount A))
          let X := mA'.take (measurementCount A') ++ List.replicate (measurementCount A' - mA'.length) false
          have hlen : X.length = measurementCount A' := by simp [X]; omega
          refine ⟨X ++ mB', ?_⟩
          rw [run_append, run_append, List.take_left' hlen, List.drop_left' hlen]
          have hX : run A' X s = run A' mA' s := by simp [X, run_pad_false, run_take]
          rw [hX, eA, eB]
        phys := fun hq => by rw [gatePhysical_append] at hq ⊢; exact ⟨hA.phys hq.1, hB.phys hq.2⟩
        wsub := by
          rw [wires_append, wires_append]
          intro w hw
          rcases Finset.mem_union.mp hw with ha | hb
          · rcases Finset.mem_insert.mp (hA.wsub ha) with rfl | ha'
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ ha')
          · rcases Finset.mem_insert.mp (hB.wsub hb) with rfl | hb'
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hb')
        tof := by have := hA.tof; have := hB.tof; simp only [toffoliCount_append]; omega
        mle := by have := hA.mle; have := hB.mle; simp only [measurementCount_append]; omega
        slots := by have := hA.slots; have := hB.slots; simp only [gateSlots_append]; omega
      }
    have hpk : ∀ k, 1 ≤ k → k ≤ 75 →
        RefPSCond (fun s => s.basis archTag132 = false ∧ (d = true → s.basis (base 2409) = false))
          (rawPk132_19 d k) (rawPk132 d k) 1 := fun k hk1 hk75 => {
      sim := fun s hpre hpc ms => rawPk132_19_sim d k hk1 hk75 s hpre.1 hpre.2 hpc ms
      phys := rawPk132_19_physical d k hk1 hk75
      wsub := rawPk132_19_wires_sub d k
      tof := (rawPk132_19_counts d k).1
      mle := by have := (rawPk132_19_counts d k).2.1; omega
      slots := (rawPk132_19_counts d k).2.2
    }
    cases d
    · have heq1 : rawGroup132_19 false j (m + 1) = rawGroup132_19 false (j + 1) m ++ rawPk132_19 false j := by
        simp [rawGroup132_19, PacketSequence.program]
      have heq2 : rawGroup132 false j (m + 1) = rawGroup132 false (j + 1) m ++ rawPk132 false j := by
        simp [rawGroup132, PacketSequence.program]
      rw [heq1, heq2]
      have hih := ih (j + 1) (by omega) (by omega)
      have h1 := hpk j hj1 (by omega)
      refine ⟨?_, fun _ => ⟨basisCleared_append_right (rawPk132_19_clears_archTag false j hj1 (by omega)),
                           basisCleared_append_right (rawPk132_19_clears_2409 false j hj1 (by omega))⟩⟩
      cases m with
      | zero =>
        simp only [rawGroup132_19, rawGroup132, PacketSequence.program, List.nil_append]
        exact h1
      | succ m' =>
        have hcl := hih.2 (by omega)
        have hcomb := hstep _ _ _ _ (m' + 1) 1 hih.1 h1 hcl.1 hcl.2
        simpa only [Nat.add_comm] using hcomb
    · have heq1 : rawGroup132_19 true j (m + 1) = rawPk132_19 true j ++ rawGroup132_19 true (j + 1) m := by
        simp [rawGroup132_19, PacketSequence.program]
      have heq2 : rawGroup132 true j (m + 1) = rawPk132 true j ++ rawGroup132 true (j + 1) m := by
        simp [rawGroup132, PacketSequence.program]
      rw [heq1, heq2]
      have hih := ih (j + 1) (by omega) (by omega)
      have h1 := hpk j hj1 (by omega)
      have hcomb := hstep _ _ _ _ 1 m h1 hih.1 (rawPk132_19_clears_archTag true j hj1 (by omega))
        (rawPk132_19_clears_2409 true j hj1 (by omega))
      refine ⟨by simpa only [Nat.add_comm] using hcomb, fun _ => ?_⟩
      cases m with
      | zero =>
        simp only [rawGroup132_19, PacketSequence.program, List.append_nil]
        exact ⟨rawPk132_19_clears_archTag true j hj1 (by omega), rawPk132_19_clears_2409 true j hj1 (by omega)⟩
      | succ m' =>
        have hcl := hih.2 (by omega)
        exact ⟨basisCleared_append_right hcl.1, basisCleared_append_right hcl.2⟩

/-! ### `sten132` clears BOTH `archTag132 = 1563` and `base 2409 = 2425`, and contains `archTag132` in its wires -/

private theorem leave_clears_16 :
    clearsByMeas 16 FS2gFrameRaw.leave0F = true ∧
    clearsByMeas 16 FS2gFrameRaw.leave0FB = true ∧
    clearsByMeas 16 FS2gFrameRaw.leave1F = true :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem extSite24_ahf_eqB (tag : Wire) (j c : Nat) :
    AHF.extSite24 tag j c = FS2gZero8.extSite24B tag j c := by
  have h1 : AHF.extSite24 tag j c = FS2gZero8.extSite24 tag j c := by
    unfold AHF.extSite24 FS2gZero8.extSite24; rfl
  rw [h1, FS2gZero8.extSite24_eqB]

private theorem zw_mem_wires (P : Program) (idx : Nat) (hlen : idx < P.length) :
    AHF.zw P idx ∈ wires P := by
  have hget : P[idx]? = some (P[idx]'hlen) := List.getElem?_eq_getElem hlen
  unfold AHF.zw; rw [hget]
  have hmemP := List.getElem_mem hlen
  cases hg : P[idx]'hlen with
  | X t => exact mem_wires_iff.mpr ⟨_, hg ▸ hmemP, by simp [Instr.wires]⟩
  | CX a t => exact mem_wires_iff.mpr ⟨_, hg ▸ hmemP, by simp [Instr.wires]⟩
  | CCX a b t => exact mem_wires_iff.mpr ⟨_, hg ▸ hmemP, by simp [Instr.wires]⟩
  | measureX t c0 c1 => exact mem_wires_iff.mpr ⟨_, hg ▸ hmemP, by simp [Instr.wires]⟩

private theorem swapPerm_of_not_mem (ps : List (Wire × Wire)) (w : Wire)
    (h : ps.all (fun p => w != p.1 && w != p.2) = true) : swapPerm ps w = w := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨a, b⟩
    simp only [List.all_cons, Bool.and_eq_true, bne_iff_ne] at h
    simp only [swapPerm, Equiv.trans_apply, ih h.2, Equiv.swap_apply_of_ne_of_ne h.1.1 h.1.2]

private theorem archiveScratchPerm24_720 : archiveScratchPerm24 (base 720) = base 720 :=
  swapPerm_of_not_mem archiveScratchSwapPairs24 (base 720) (by decide +kernel)

private theorem archiveScratchPerm24_2409 : archiveScratchPerm24 (base 2409) = base 2409 :=
  swapPerm_of_not_mem archiveScratchSwapPairs24 (base 2409) (by decide +kernel)

private theorem packetSites_length (j : Nat) : (ArchiveFieldScratch.packetSites j).length = 16 := by
  simp [ArchiveFieldScratch.packetSites, show List.range 10 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] by decide]

private theorem fieldPort_eq_fast (j c : Nat) :
    StairArchiveRelease.fieldPort j c =
      if c < 16 then (ArchiveFieldScratch.packetSites j).getD c c
      else if c = 16 then base 720
      else (List.map ArchiveFieldScratch.hole ArchiveFieldScratch.indices).getD (c - 17) c := by
  have hlen : (ArchiveFieldScratch.packetSites j).length = 16 := packetSites_length j
  unfold StairArchiveRelease.fieldPort StairArchiveRelease.fieldSites
  simp only [List.getD_eq_getElem?_getD]
  by_cases h16 : c < 16
  · rw [if_pos h16, List.getElem?_append_left (by omega)]
  · rw [if_neg h16, List.getElem?_append_right (by omega), hlen]
    by_cases he16 : c = 16
    · subst he16; simp
    · rw [if_neg he16]
      have hpos : c - 16 = (c - 17) + 1 := by omega
      rw [hpos]; rfl

private theorem portF_16_eq_archTag (j : Nat) (hj : j ∈ tenBlocks132) (z1 z2 y1 y2 : Wire) :
    AHF.portF archTag132 j z1 z2 y1 y2 16 = archTag132 := by
  unfold AHF.portF
  rw [if_pos (by decide : (16 : Nat) < 121)]
  unfold AHF.extSite24
  rw [fieldPort_eq_fast]
  simp only [show ¬ (16 < 16) by decide, ↓reduceIte, archiveScratchPerm24_720, Equiv.swap_apply_left]

private theorem portF_inj_on_125 (j : Nat) (hj : j ∈ tenBlocks132) (rev : Bool) :
    let H1 := AHF.pkHRaw132 (if rev then j + 1 else j)
    let H2 := AHF.pkHRaw132 (if rev then j else j + 1)
    let f := AHF.portF archTag132 j (AHF.zw (if rev then H2 else H1) 0) (AHF.zw (if rev then H1 else H2) 0)
               (AHF.zw (if rev then H2 else H1) 3) (AHF.zw (if rev then H1 else H2) 3)
    (∀ c < 125, f c = archTag132 → c = 16) ∧
    (∀ c < 125, f c ≠ base 2409) := by
  intro H1 H2 f
  have hfp_ne : ∀ c < 121, c ≠ 16 →
      StairArchiveRelease.fieldPort j c ≠ base 720 ∧ StairArchiveRelease.fieldPort j c ≠ base 2409 := by
    have hpk : tenBlocks132.all (fun b =>
        (ArchiveFieldScratch.packetSites b).all (fun w => w != base 720 && w != base 2409)) = true := by
      decide +kernel
    have htail : (List.map ArchiveFieldScratch.hole ArchiveFieldScratch.indices).all
        (fun w => w != base 720 && w != base 2409) = true := by
      decide +kernel
    intro c hc hne16
    rw [fieldPort_eq_fast]
    by_cases h16 : c < 16
    · rw [if_pos h16]
      have hlen : c < (ArchiveFieldScratch.packetSites j).length := by rw [packetSites_length]; omega
      rw [List.getD_eq_getElem _ _ hlen]
      have hall := List.all_eq_true.mp (List.all_eq_true.mp hpk j hj) _ (List.getElem_mem hlen)
      simp only [Bool.and_eq_true, bne_iff_ne] at hall
      exact hall
    · rw [if_neg h16, if_neg hne16]
      have hlen : c - 17 < (List.map ArchiveFieldScratch.hole ArchiveFieldScratch.indices).length := by
        have : (List.map ArchiveFieldScratch.hole ArchiveFieldScratch.indices).length = 104 := by decide +kernel
        omega
      rw [List.getD_eq_getElem _ _ hlen]
      have hall := List.all_eq_true.mp htail _ (List.getElem_mem hlen)
      simp only [Bool.and_eq_true, bne_iff_ne] at hall
      exact hall
  have h121 : ∀ c < 121, AHF.extSite24 archTag132 j c = archTag132 → c = 16 := by
    intro c hc he
    by_contra hne16
    unfold AHF.extSite24 at he
    have h1 : archiveScratchPerm24 (StairArchiveRelease.fieldPort j c) = base 720 :=
      (Equiv.swap (base 720) archTag132).injective (he.trans (Equiv.swap_apply_left (base 720) archTag132).symm)
    have h2 : StairArchiveRelease.fieldPort j c = base 720 :=
      archiveScratchPerm24.injective (h1.trans archiveScratchPerm24_720.symm)
    exact (hfp_ne c hc hne16).1 h2
  have h121_2409 : ∀ c < 121, AHF.extSite24 archTag132 j c ≠ base 2409 := by
    intro c hc he
    unfold AHF.extSite24 at he
    have hsw : Equiv.swap (base 720) archTag132 (base 2409) = base 2409 :=
      Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
    have h1 : archiveScratchPerm24 (StairArchiveRelease.fieldPort j c) = base 2409 :=
      (Equiv.swap (base 720) archTag132).injective (he.trans hsw.symm)
    have h2 : StairArchiveRelease.fieldPort j c = base 2409 :=
      archiveScratchPerm24.injective (h1.trans archiveScratchPerm24_2409.symm)
    by_cases h16 : c = 16
    · subst h16
      rw [fieldPort_eq_fast] at h2
      simp only [show ¬ (16 < 16) by decide, ↓reduceIte] at h2
      exact absurd h2 (by decide)
    · exact (hfp_ne c hc h16).2 h2
  have hzw_ne : ∀ k, 1 ≤ k → k ≤ 75 →
      AHF.zw (AHF.pkHRaw132 k) 0 ≠ archTag132 ∧ AHF.zw (AHF.pkHRaw132 k) 3 ≠ archTag132 ∧
      AHF.zw (AHF.pkHRaw132 k) 0 ≠ base 2409 ∧ AHF.zw (AHF.pkHRaw132 k) 3 ≠ base 2409 := by
    intro k hk1 hk75
    have hmemH : ∀ idx ∈ [0, 3], AHF.zw (AHF.pkHRaw132 k) idx ∈ wires (AHF.pkHRaw132 k) := by
      intro idx hidx
      have hlen : idx < (AHF.pkHRaw132 k).length := by
        unfold AHF.pkHRaw132 AHF.pkPiece132 AHF.pkI132
        rw [rebindMany_eq_rebindPermLocal]
        simp only [renameProgram, List.length_map, Rolling1588.onPacket]
        have : 3 < FS2gFrameRaw.headLRaw.length := by decide +kernel
        rcases List.mem_cons.mp hidx with rfl | h'
        · omega
        · rcases List.mem_cons.mp h' with rfl | h''
          · omega
          · cases h''
      exact zw_mem_wires (AHF.pkHRaw132 k) idx hlen
    have hmem_raw : ∀ idx ∈ [0, 3], AHF.zw (AHF.pkHRaw132 k) idx ∈ wires (rawPk132 true k) := fun idx hidx => by
      rw [AHF.rawPk132_split_raw true k, wires_append, wires_append]
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (hmemH idx hidx))
    have hav := W4_Q1518_SemKernel.rawPk132_avoids_archTag true k hk1 hk75
    have hnot2409 : ∀ idx ∈ [0, 3], AHF.zw (AHF.pkHRaw132 k) idx ≠ base 2409 := by
      intro idx hidx he
      have hmem := he ▸ hmemH idx hidx
      unfold AHF.pkHRaw132 at hmem
      rw [pkPiece132_eq_rename, renameProgram_support, Finset.mem_image] at hmem
      obtain ⟨x, hx, hxe⟩ := hmem
      rw [← phi132Fn_2409 k hk75] at hxe
      have hx2409 := phi132Fn_inj k hxe
      rw [hx2409, Rolling1588.onPacket, renameProgram_support, Finset.mem_image] at hx
      obtain ⟨u, hu, hue⟩ := hx
      have hsup : wires FS2gFrameRaw.headLRaw ⊆ Finset.range 10 := wires_sub_range_of_all _ 10 (by decide +kernel)
      have hu10 : u < 10 := Finset.mem_range.mp (hsup hu)
      simp only [MeasuredCodec5.label, hu10, ↓reduceDIte] at hue
      obtain ⟨v, hv, hvb⟩ := historyMap_idx_bound k hk75 ⟨u, hu10⟩
      rw [hv] at hue; have := base_injective hue; omega
    exact ⟨fun e => hav (e ▸ hmem_raw 0 (by simp)), fun e => hav (e ▸ hmem_raw 3 (by simp)),
           hnot2409 0 (by simp), hnot2409 3 (by simp)⟩
  have hjb : 1 ≤ j ∧ j + 1 ≤ 75 := by
    have hchk : tenBlocks132.all (fun b => decide (1 ≤ b ∧ b + 1 ≤ 75)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp hchk j hj)
  have hzJ := hzw_ne j hjb.1 (by omega)
  have hzJ1 := hzw_ne (j + 1) (by omega) hjb.2
  have hH_eq : (if rev then H2 else H1) = AHF.pkHRaw132 j ∧ (if rev then H1 else H2) = AHF.pkHRaw132 (j + 1) := by
    cases rev <;> simp only [H1, H2, Bool.false_eq_true, ↓reduceIte, and_self]
  have hf_eq : f = AHF.portF archTag132 j (AHF.zw (AHF.pkHRaw132 j) 0) (AHF.zw (AHF.pkHRaw132 (j + 1)) 0)
      (AHF.zw (AHF.pkHRaw132 j) 3) (AHF.zw (AHF.pkHRaw132 (j + 1)) 3) := by
    dsimp only [f]; rw [hH_eq.1, hH_eq.2]
  constructor
  · intro c hc hfc
    rw [hf_eq] at hfc; unfold AHF.portF at hfc
    by_cases h1 : c < 121
    · rw [if_pos h1] at hfc; exact h121 c h1 hfc
    · have hcase : c = 121 ∨ c = 122 ∨ c = 123 ∨ c = 124 := by omega
      rcases hcase with rfl | rfl | rfl | rfl
      · simp only [show ¬ ((121:Nat) < 121) by decide, ↓reduceIte] at hfc; exact False.elim (hzJ.1 hfc)
      · simp only [show ¬ ((122:Nat) < 121) by decide, show (122:Nat) ≠ 121 by decide, ↓reduceIte] at hfc; exact False.elim (hzJ1.1 hfc)
      · simp only [show ¬ ((123:Nat) < 121) by decide, show (123:Nat) ≠ 121 by decide, show (123:Nat) ≠ 122 by decide, ↓reduceIte] at hfc; exact False.elim (hzJ.2.1 hfc)
      · simp only [show ¬ ((124:Nat) < 121) by decide, show (124:Nat) ≠ 121 by decide, show (124:Nat) ≠ 122 by decide, show (124:Nat) ≠ 123 by decide, ↓reduceIte] at hfc; exact False.elim (hzJ1.2.1 hfc)
  · intro c hc hfc
    rw [hf_eq] at hfc; unfold AHF.portF at hfc
    by_cases h1 : c < 121
    · rw [if_pos h1] at hfc; exact h121_2409 c h1 hfc
    · have hcase : c = 121 ∨ c = 122 ∨ c = 123 ∨ c = 124 := by omega
      rcases hcase with rfl | rfl | rfl | rfl
      · simp only [show ¬ ((121:Nat) < 121) by decide, ↓reduceIte] at hfc; exact hzJ.2.2.1 hfc
      · simp only [show ¬ ((122:Nat) < 121) by decide, show (122:Nat) ≠ 121 by decide, ↓reduceIte] at hfc; exact hzJ1.2.2.1 hfc
      · simp only [show ¬ ((123:Nat) < 121) by decide, show (123:Nat) ≠ 121 by decide, show (123:Nat) ≠ 122 by decide, ↓reduceIte] at hfc; exact hzJ.2.2.2 hfc
      · simp only [show ¬ ((124:Nat) < 121) by decide, show (124:Nat) ≠ 121 by decide, show (124:Nat) ≠ 122 by decide, show (124:Nat) ≠ 123 by decide, ↓reduceIte] at hfc; exact hzJ1.2.2.2 hfc

theorem sten132_clears_archTag (j : Nat) (hj : j ∈ tenBlocks132) (rev : Bool) :
    basisCleared (sten132 j rev) archTag132 := by
  have hp := portF_inj_on_125 j hj rev
  have h16 := portF_16_eq_archTag j hj
  unfold sten132 AHF.otenFRaw
  cases rev
  · simp only [Bool.false_eq_true, ↓reduceIte]
    apply basisCleared_append_right; apply basisCleared_append_right
    apply basisCleared_append_right; apply basisCleared_append_right
    split_ifs
    · exact basisCleared_of_clearsByMeas (clearsByMeas_rename _ _ 16 archTag132 (Finset.range 125)
        (fun x hx => Finset.mem_range.mpr (FS2gFrameRaw.leave0FB_scope x hx)) (h16 _ _ _ _)
        (fun x hx => hp.1 x (Finset.mem_range.mp hx)) leave_clears_16.2.1)
    · exact basisCleared_of_clearsByMeas (clearsByMeas_rename _ _ 16 archTag132 (Finset.range 125)
        (fun x hx => Finset.mem_range.mpr (FS2gFrameRaw.leave0F_scope x hx)) (h16 _ _ _ _)
        (fun x hx => hp.1 x (Finset.mem_range.mp hx)) leave_clears_16.1)
  · simp only [↓reduceIte]
    apply basisCleared_append_right; apply basisCleared_append_right
    apply basisCleared_append_right; apply basisCleared_append_right
    exact basisCleared_of_clearsByMeas (clearsByMeas_rename _ _ 16 archTag132 (Finset.range 125)
      (fun x hx => Finset.mem_range.mpr (FS2gFrameRaw.leave1F_scope x hx)) (h16 _ _ _ _)
      (fun x hx => hp.1 x (Finset.mem_range.mp hx)) leave_clears_16.2.2)

theorem sten132_clears_2409 (j : Nat) (hj : j ∈ tenBlocks132) (rev : Bool) :
    basisCleared (sten132 j rev) (base 2409) := by
  have hp := portF_inj_on_125 j hj rev
  have hjb : 1 ≤ j ∧ j + 1 ≤ 75 := by
    have hchk : tenBlocks132.all (fun b => decide (1 ≤ b ∧ b + 1 ≤ 75)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp hchk j hj)
  have hnot_leave : ∀ P : Program, (∀ x ∈ wires P, x < 125) →
      let H1 := AHF.pkHRaw132 (if rev then j + 1 else j)
      let H2 := AHF.pkHRaw132 (if rev then j else j + 1)
      let f := AHF.portF archTag132 j (AHF.zw (if rev then H2 else H1) 0) (AHF.zw (if rev then H1 else H2) 0)
                 (AHF.zw (if rev then H2 else H1) 3) (AHF.zw (if rev then H1 else H2) 3)
      base 2409 ∉ wires (renameProgram f P) := by
    intro P hP H1 H2 f hm
    rw [renameProgram_support, Finset.mem_image] at hm
    obtain ⟨x, hx, hxe⟩ := hm
    exact hp.2 x (hP x hx) hxe
  have hc2_clr : ∀ (d : Bool) (k : Nat), 1 ≤ k → k ≤ 75 → basisCleared (AHF.pkCRaw132 d k) (base 2409) := by
    intro d k hk1 hk75
    unfold AHF.pkCRaw132
    rw [pkPiece132_eq_rename]
    apply basisCleared_rename_inj (phi132Fn k) (phi132Fn_inj k) (phi132Fn_2409 k hk75)
    unfold AHF.midRaw132Raw
    cases d
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact basisCleared_append_right (rawCell_clears_2409 false k 3)
    · simp only [↓reduceIte]; exact basisCleared_append_right (rawCell_clears_2409 true k 4)
  unfold sten132 AHF.otenFRaw
  cases rev
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
    apply basisCleared_append_right; apply basisCleared_append_right; apply basisCleared_append_right
    apply basisCleared_append_not_mem (hc2_clr true (j + 1) (by omega) hjb.2)
    split_ifs
    · exact hnot_leave _ FS2gFrameRaw.leave0FB_scope
    · exact hnot_leave _ FS2gFrameRaw.leave0F_scope
  · simp only [↓reduceIte, Bool.not_true]
    apply basisCleared_append_right; apply basisCleared_append_right; apply basisCleared_append_right
    apply basisCleared_append_not_mem (hc2_clr false j hjb.1 (by omega))
    exact hnot_leave _ FS2gFrameRaw.leave1F_scope

theorem archTag132_mem_sten132 (j : Nat) (hj : j ∈ tenBlocks132) (rev : Bool) :
    archTag132 ∈ wires (sten132 j rev) := by
  have h16 := portF_16_eq_archTag j hj
  have hmem16 : 16 ∈ wires FS2gFrameRaw.leave0F ∧ 16 ∈ wires FS2gFrameRaw.leave0FB ∧ 16 ∈ wires FS2gFrameRaw.leave1F := by
    refine ⟨?_, ?_, ?_⟩
    · exact mem_wires_iff.mpr (by
        have h : FS2gFrameRaw.leave0F.any (fun i => (OddFullPass.instrWiresList i).contains 16) = true := by decide +kernel
        obtain ⟨i, hi, h16⟩ := List.any_eq_true.mp h
        exact ⟨i, hi, (mem_instrWiresList_iff i 16).mp (List.contains_iff_mem.mp h16)⟩)
    · exact mem_wires_iff.mpr (by
        have h : FS2gFrameRaw.leave0FB.any (fun i => (OddFullPass.instrWiresList i).contains 16) = true := by decide +kernel
        obtain ⟨i, hi, h16⟩ := List.any_eq_true.mp h
        exact ⟨i, hi, (mem_instrWiresList_iff i 16).mp (List.contains_iff_mem.mp h16)⟩)
    · exact mem_wires_iff.mpr (by
        have h : FS2gFrameRaw.leave1F.any (fun i => (OddFullPass.instrWiresList i).contains 16) = true := by decide +kernel
        obtain ⟨i, hi, h16⟩ := List.any_eq_true.mp h
        exact ⟨i, hi, (mem_instrWiresList_iff i 16).mp (List.contains_iff_mem.mp h16)⟩)
  unfold sten132 AHF.otenFRaw
  cases rev
  · simp only [Bool.false_eq_true, ↓reduceIte, wires_append]
    apply Finset.mem_union_right; apply Finset.mem_union_right; apply Finset.mem_union_right; apply Finset.mem_union_right
    split_ifs
    · rw [renameProgram_support, Finset.mem_image]; exact ⟨16, hmem16.2.1, h16 _ _ _ _⟩
    · rw [renameProgram_support, Finset.mem_image]; exact ⟨16, hmem16.1, h16 _ _ _ _⟩
  · simp only [↓reduceIte, wires_append]
    apply Finset.mem_union_right; apply Finset.mem_union_right; apply Finset.mem_union_right; apply Finset.mem_union_right
    rw [renameProgram_support, Finset.mem_image]; exact ⟨16, hmem16.2.2, h16 _ _ _ _⟩

/-! ### Composing `group75Body24_19` (`-28 T`) and `group75SignExt24_19` (`-37 T` each pass) -/

private theorem refPS_of_clears_pair {S P Q : Program} {dT : Nat} {d : Bool}
    (hcl1 : basisCleared S archTag132) (hcl2 : basisCleared S (base 2409))
    (hmem : archTag132 ∈ wires S)
    (hPQ : RefPSCond (fun s => s.basis archTag132 = false ∧ (d = true → s.basis (base 2409) = false)) P Q dT) :
    RefPS (S ++ P) (S ++ Q) dT 0 where
  sim s hpc ms := by
    have hpcP := phaseConst_append_right hpc (ms.take (measurementCount S))
    have hpre : (run S (ms.take (measurementCount S)) s).basis archTag132 = false ∧
        (d = true → (run S (ms.take (measurementCount S)) s).basis (base 2409) = false) :=
      ⟨hcl1 _ _, fun _ => hcl2 _ _⟩
    obtain ⟨mQ', eQ⟩ := hPQ.sim _ hpre hpcP (ms.drop (measurementCount S))
    let X := ms.take (measurementCount S) ++ List.replicate (measurementCount S - ms.length) false
    have hlen : X.length = measurementCount S := by simp [X]; omega
    refine ⟨X ++ mQ', ?_⟩
    rw [run_append, run_append, List.take_left' hlen, List.drop_left' hlen]
    have hX : run S X s = run S (ms.take (measurementCount S)) s := by simp [X, run_pad_false, run_take]
    rw [hX, eQ]
  phys hq := by rw [gatePhysical_append] at hq ⊢; exact ⟨hq.1, hPQ.phys hq.2⟩
  wsub := by
    rw [wires_append, wires_append]
    refine Finset.union_subset Finset.subset_union_left ?_
    intro w hw
    rcases Finset.mem_insert.mp (hPQ.wsub hw) with rfl | hw'
    · exact Finset.mem_union_left _ hmem
    · exact Finset.mem_union_right _ hw'
  tof := by have := hPQ.tof; simp only [toffoliCount_append]; omega
  mle := by have := hPQ.mle; simp only [measurementCount_append]; omega
  slots := by have := hPQ.slots; simp only [gateSlots_append]; omega

private theorem ordered_true (A B : Program) : WindowFieldCosts.ordered true A B = A ++ B := rfl
private theorem ordered_false (A B : Program) : WindowFieldCosts.ordered false A B = B ++ A := rfl

private theorem sten_step (d : Bool) (j k n : Nat) (hj : j ∈ tenBlocks132) (hk1 : 1 ≤ k) (hkn : k + n ≤ 76) :
    RefPS (sten132 j (!d) ++ rawGroup132_19 d k n) (sten132 j (!d) ++ rawGroup132 d k n) n 0 :=
  refPS_of_clears_pair (sten132_clears_archTag j hj (!d)) (sten132_clears_2409 j hj (!d))
    (archTag132_mem_sten132 j hj (!d)) (rawGroup132_19_refCond d k n hk1 hkn).1

/-- Unconditional `RefPS` for `group75Body24_19 d` (`-28 T` on packets `12..73`) for BOTH `d = true` and `d = false`! -/
theorem group75Body24_19_ref (d : Bool) :
    RefPS (group75Body24_19 d) (group75Body24 d) 28 0 := by
  have hs := fun j hj k n hk1 hkn => sten_step d j k n hj hk1 hkn
  cases d
  · unfold group75Body24_19 group75Body24
    simp only [ordered_false, Bool.not_false]
    have hassoc : ∀ (s10 r12 s13 r15 s16 r18 s19 r21 s22 r24 s25 r27 s28 r30 s31 r33 s35 r37 s39 r41
        s43 r45 s47 r49 s51 r53 s55 r57 s59 r61 s63 r65 s67 r69 s71 r73 s74 : Program),
        ((((((((((((((((((((((((((((((((((((s74 ++ r73) ++ s71) ++ r69) ++ s67) ++ r65) ++ s63) ++ r61) ++ s59) ++ r57) ++ s55) ++ r53) ++ s51) ++ r49) ++ s47) ++ r45) ++ s43) ++ r41) ++ s39) ++ r37) ++ s35) ++ r33) ++ s31) ++ r30) ++ s28) ++ r27) ++ s25) ++ r24) ++ s22) ++ r21) ++ s19) ++ r18) ++ s16) ++ r15) ++ s13) ++ r12) ++ s10) =
        (s74 ++ r73) ++ (s71 ++ r69) ++ (s67 ++ r65) ++ (s63 ++ r61) ++ (s59 ++ r57) ++ (s55 ++ r53) ++
        (s51 ++ r49) ++ (s47 ++ r45) ++ (s43 ++ r41) ++ (s39 ++ r37) ++ (s35 ++ r33) ++ (s31 ++ r30) ++
        (s28 ++ r27) ++ (s25 ++ r24) ++ (s22 ++ r21) ++ (s19 ++ r18) ++ (s16 ++ r15) ++ (s13 ++ r12) ++ s10 := by
      intros; simp only [List.append_assoc]
    rw [hassoc, hassoc]
    exact ((((((((((((((((((
      (hs 74 (by decide) 73 1 (by decide) (by decide)).app
      (hs 71 (by decide) 69 2 (by decide) (by decide))).app
      (hs 67 (by decide) 65 2 (by decide) (by decide))).app
      (hs 63 (by decide) 61 2 (by decide) (by decide))).app
      (hs 59 (by decide) 57 2 (by decide) (by decide))).app
      (hs 55 (by decide) 53 2 (by decide) (by decide))).app
      (hs 51 (by decide) 49 2 (by decide) (by decide))).app
      (hs 47 (by decide) 45 2 (by decide) (by decide))).app
      (hs 43 (by decide) 41 2 (by decide) (by decide))).app
      (hs 39 (by decide) 37 2 (by decide) (by decide))).app
      (hs 35 (by decide) 33 2 (by decide) (by decide))).app
      (hs 31 (by decide) 30 1 (by decide) (by decide))).app
      (hs 28 (by decide) 27 1 (by decide) (by decide))).app
      (hs 25 (by decide) 24 1 (by decide) (by decide))).app
      (hs 22 (by decide) 21 1 (by decide) (by decide))).app
      (hs 19 (by decide) 18 1 (by decide) (by decide))).app
      (hs 16 (by decide) 15 1 (by decide) (by decide))).app
      (hs 13 (by decide) 12 1 (by decide) (by decide))).app
      (RefPS.refl _)).cast (by decide) (by decide)
  · unfold group75Body24_19 group75Body24
    simp only [ordered_true, Bool.not_true]
    have hassoc : ∀ (s10 r12 s13 r15 s16 r18 s19 r21 s22 r24 s25 r27 s28 r30 s31 r33 s35 r37 s39 r41
        s43 r45 s47 r49 s51 r53 s55 r57 s59 r61 s63 r65 s67 r69 s71 r73 s74 : Program),
        (s10 ++ (r12 ++ (s13 ++ (r15 ++ (s16 ++ (r18 ++ (s19 ++ (r21 ++ (s22 ++ (r24 ++ (s25 ++ (r27 ++ (s28 ++ (r30 ++ (s31 ++ (r33 ++ (s35 ++ (r37 ++ (s39 ++ (r41 ++ (s43 ++ (r45 ++ (s47 ++ (r49 ++ (s51 ++ (r53 ++ (s55 ++ (r57 ++ (s59 ++ (r61 ++ (s63 ++ (r65 ++ (s67 ++ (r69 ++ (s71 ++ (r73 ++ s74)))))))))))))))))))))))))))))))))))) =
        (s10 ++ r12) ++ (s13 ++ r15) ++ (s16 ++ r18) ++ (s19 ++ r21) ++ (s22 ++ r24) ++ (s25 ++ r27) ++
        (s28 ++ r30) ++ (s31 ++ r33) ++ (s35 ++ r37) ++ (s39 ++ r41) ++ (s43 ++ r45) ++ (s47 ++ r49) ++
        (s51 ++ r53) ++ (s55 ++ r57) ++ (s59 ++ r61) ++ (s63 ++ r65) ++ (s67 ++ r69) ++ (s71 ++ r73) ++ s74 := by
      intros; simp only [List.append_assoc]
    rw [hassoc, hassoc]
    exact ((((((((((((((((((
      (hs 10 (by decide) 12 1 (by decide) (by decide)).app
      (hs 13 (by decide) 15 1 (by decide) (by decide))).app
      (hs 16 (by decide) 18 1 (by decide) (by decide))).app
      (hs 19 (by decide) 21 1 (by decide) (by decide))).app
      (hs 22 (by decide) 24 1 (by decide) (by decide))).app
      (hs 25 (by decide) 27 1 (by decide) (by decide))).app
      (hs 28 (by decide) 30 1 (by decide) (by decide))).app
      (hs 31 (by decide) 33 2 (by decide) (by decide))).app
      (hs 35 (by decide) 37 2 (by decide) (by decide))).app
      (hs 39 (by decide) 41 2 (by decide) (by decide))).app
      (hs 43 (by decide) 45 2 (by decide) (by decide))).app
      (hs 47 (by decide) 49 2 (by decide) (by decide))).app
      (hs 51 (by decide) 53 2 (by decide) (by decide))).app
      (hs 55 (by decide) 57 2 (by decide) (by decide))).app
      (hs 59 (by decide) 61 2 (by decide) (by decide))).app
      (hs 63 (by decide) 65 2 (by decide) (by decide))).app
      (hs 67 (by decide) 69 2 (by decide) (by decide))).app
      (hs 71 (by decide) 73 1 (by decide) (by decide))).app
      (RefPS.refl _)).cast (by decide) (by decide)

/-- 100% UNCONDITIONAL `RefPS` for `group75SignExt24_19 false` (`multiply`, ALL `37` packets = `-37 T, -37 M, -111 S`)! -/
theorem group75SignExt24_19_false_ref :
    RefPS (group75SignExt24_19 false) (group75SignExt24 false) 37 0 := by
  have h10_clr1 := sten132_clears_archTag 10 (by decide) true
  have h10_mem := archTag132_mem_sten132 10 (by decide) true
  have hbody_clr1 : basisCleared (group75Body24_19 false) archTag132 := by
    unfold group75Body24_19; simp only [ordered_false, Bool.not_false]
    exact basisCleared_append_right h10_clr1
  have hbody_mem : archTag132 ∈ wires (group75Body24 false) := by
    unfold group75Body24; simp only [ordered_false, Bool.not_false, wires_append]
    exact Finset.mem_union_right _ h10_mem
  have hbody := group75Body24_19_ref false
  have h19 := (rawGroup132_19_refCond false 1 9 (by decide) (by decide)).1
  have hcomb : RefPS (group75Body24_19 false ++ rawGroup132_19 false 1 9)
      (group75Body24 false ++ rawGroup132 false 1 9) 37 0 := by
    refine {
      sim := fun s hpc ms => by
        have hpc1 := phaseConst_append_left hpc
        obtain ⟨m1', e1⟩ := hbody.sim s hpc1 (ms.take (measurementCount (group75Body24_19 false)))
        have hpc2 := phaseConst_append_right hpc m1'
        have hpre2 : (run (group75Body24 false) m1' s).basis archTag132 = false ∧
            (false = true → (run (group75Body24 false) m1' s).basis (base 2409) = false) := by
          rw [← e1]; exact ⟨hbody_clr1 _ _, fun h => Bool.noConfusion h⟩
        obtain ⟨m2', e2⟩ := h19.sim _ hpre2 hpc2 (ms.drop (measurementCount (group75Body24_19 false)))
        let X := m1'.take (measurementCount (group75Body24 false)) ++
          List.replicate (measurementCount (group75Body24 false) - m1'.length) false
        have hlen : X.length = measurementCount (group75Body24 false) := by simp [X]; omega
        refine ⟨X ++ m2', ?_⟩
        rw [run_append, run_append, List.take_left' hlen, List.drop_left' hlen]
        have hX : run (group75Body24 false) X s = run (group75Body24 false) m1' s := by simp [X, run_pad_false, run_take]
        rw [hX, e1, e2]
      phys := fun hq => by rw [gatePhysical_append] at hq ⊢; exact ⟨hbody.phys hq.1, h19.phys hq.2⟩
      wsub := by
        rw [wires_append, wires_append]
        refine Finset.union_subset (hbody.wsub.trans Finset.subset_union_left) ?_
        intro w hw
        rcases Finset.mem_insert.mp (h19.wsub hw) with rfl | hw'
        · exact Finset.mem_union_left _ hbody_mem
        · exact Finset.mem_union_right _ hw'
      tof := by have := hbody.tof; have := h19.tof; simp only [toffoliCount_append]; omega
      mle := by have := hbody.mle; have := h19.mle; simp only [measurementCount_append]; omega
      slots := by have := hbody.slots; have := h19.slots; simp only [gateSlots_append]; omega
    }
  unfold group75SignExt24_19 group75SignExt24
  simp only [ordered_false]
  exact (RefPS.appL _ hcomb).appR _

/-- For `d = true` (`divide`), `group75SignExt24_19 true` refines `group75SignExt24 true` by `-37 T, -37 M, -111 S`
    whenever `archTag132 = 1563` and `base 2409 = 2425` are `false` at entry. -/
theorem group75SignExt24_19_true_refCond :
    RefPSCond (fun s => s.basis archTag132 = false ∧ s.basis (base 2409) = false)
      (group75SignExt24_19 true) (group75SignExt24 true) 37 ∧
    wires (group75SignExt24_19 true) ⊆ wires (group75SignExt24 true) := by
  have h19 := (rawGroup132_19_refCond true 1 9 (by decide) (by decide)).1
  have hbody := group75Body24_19_ref true
  have hsign_w1 : writesNot archTag132 (signErasePay (signPayUpTo 75)) = true := by decide +kernel
  have hsign_w2 : writesNot (base 2409) (signErasePay (signPayUpTo 75)) = true := by decide +kernel
  have h10_mem : archTag132 ∈ wires (group75Body24 true) := by
    unfold group75Body24; simp only [ordered_true, Bool.not_true, wires_append]
    exact Finset.mem_union_left _ (archTag132_mem_sten132 10 (by decide) false)
  have hmid_wsub : wires (rawGroup132_19 true 1 9 ++ group75Body24_19 true) ⊆
      wires (rawGroup132 true 1 9 ++ group75Body24 true) := by
    rw [wires_append, wires_append]
    refine Finset.union_subset ?_ (hbody.wsub.trans Finset.subset_union_right)
    intro w hw
    rcases Finset.mem_insert.mp (h19.wsub hw) with rfl | hw'
    · exact Finset.mem_union_right _ h10_mem
    · exact Finset.mem_union_left _ hw'
  have hfull_wsub : wires (group75SignExt24_19 true) ⊆ wires (group75SignExt24 true) := by
    rw [wires_append, wires_append] at hmid_wsub
    unfold group75SignExt24_19 group75SignExt24; simp only [ordered_true, wires_append]
    exact Finset.union_subset_union (Finset.union_subset_union (Finset.Subset.refl _) hmid_wsub) (Finset.Subset.refl _)
  refine ⟨{
    sim := fun s hpre hpc ms => by
      unfold group75SignExt24 at hpc
      unfold group75SignExt24_19 group75SignExt24
      simp only [ordered_true] at hpc ⊢
      set E := signErasePay (signPayUpTo 75)
      set B := signBracketPay (signPayUpTo 75)
      set s1 := run E (ms.take (measurementCount E)) s
      have hpre1 : s1.basis archTag132 = false ∧ (true = true → s1.basis (base 2409) = false) :=
        ⟨(basis_preserved_of_writesNot hsign_w1 _ s).trans hpre.1,
         fun _ => (basis_preserved_of_writesNot hsign_w2 _ s).trans hpre.2⟩
      have hpc_afterE := phaseConst_append_right (A := E) (by simpa only [List.append_assoc] using hpc) (ms.take (measurementCount E))
      have hpc19 := phaseConst_append_left hpc_afterE
      set mRest := ms.drop (measurementCount E)
      obtain ⟨m19', e19⟩ := h19.sim s1 hpre1 hpc19 (mRest.take (measurementCount (rawGroup132_19 true 1 9)))
      have hpc_after19 := phaseConst_append_right (A := rawGroup132 true 1 9) (by simpa only [List.append_assoc] using hpc_afterE) m19'
      have hpcBody := phaseConst_append_left hpc_after19
      set mRest2 := mRest.drop (measurementCount (rawGroup132_19 true 1 9))
      obtain ⟨mBody', eBody⟩ := hbody.sim (run (rawGroup132 true 1 9) m19' s1) hpcBody (mRest2.take (measurementCount (group75Body24_19 true)))
      let XE := ms.take (measurementCount E) ++ List.replicate (measurementCount E - ms.length) false
      have hlenE : XE.length = measurementCount E := by simp [XE]; omega
      let X19 := m19'.take (measurementCount (rawGroup132 true 1 9)) ++
        List.replicate (measurementCount (rawGroup132 true 1 9) - m19'.length) false
      have hlen19 : X19.length = measurementCount (rawGroup132 true 1 9) := by simp [X19]; omega
      let XBody := mBody'.take (measurementCount (group75Body24 true)) ++
        List.replicate (measurementCount (group75Body24 true) - mBody'.length) false
      have hlenBody : XBody.length = measurementCount (group75Body24 true) := by simp [XBody]; omega
      refine ⟨XE ++ X19 ++ XBody ++ mRest2.drop (measurementCount (group75Body24_19 true)), ?_⟩
      have hL : run (E ++ (rawGroup132_19 true 1 9 ++ group75Body24_19 true) ++ B) ms s =
          run B (mRest2.drop (measurementCount (group75Body24_19 true)))
            (run (group75Body24_19 true) (mRest2.take (measurementCount (group75Body24_19 true)))
              (run (rawGroup132_19 true 1 9) (mRest.take (measurementCount (rawGroup132_19 true 1 9))) s1)) := by
        simp only [List.append_assoc, run_append, s1, mRest, mRest2]
      have hR : run (E ++ (rawGroup132 true 1 9 ++ group75Body24 true) ++ B)
          (XE ++ X19 ++ XBody ++ mRest2.drop (measurementCount (group75Body24_19 true))) s =
          run B (mRest2.drop (measurementCount (group75Body24_19 true)))
            (run (group75Body24 true) XBody (run (rawGroup132 true 1 9) X19 (run E XE s))) := by
        simp only [List.append_assoc, run_append, List.take_left' hlenE, List.drop_left' hlenE,
          List.take_left' hlen19, List.drop_left' hlen19, List.take_left' hlenBody, List.drop_left' hlenBody]
      rw [hL, hR]
      have hXE : run E XE s = s1 := by simp [XE, s1, run_pad_false, run_take]
      have hX19 : run (rawGroup132 true 1 9) X19 s1 = run (rawGroup132 true 1 9) m19' s1 := by
        simp [X19, run_pad_false, run_take]
      have hXBody : run (group75Body24 true) XBody (run (rawGroup132 true 1 9) m19' s1) =
          run (group75Body24 true) mBody' (run (rawGroup132 true 1 9) m19' s1) := by
        simp [XBody, run_pad_false, run_take]
      rw [hXE, hX19, hXBody, e19, eBody]
    phys := fun hq => by
      unfold group75SignExt24 at hq
      unfold group75SignExt24_19
      simp only [ordered_true, gatePhysical_append] at hq ⊢
      exact ⟨⟨hq.1.1, h19.phys hq.1.2.1, hbody.phys hq.1.2.2⟩, hq.2⟩
    wsub := hfull_wsub.trans (Finset.subset_insert _ _)
    tof := by
      unfold group75SignExt24_19 group75SignExt24
      simp only [ordered_true, toffoliCount_append]
      have := h19.tof; have := hbody.tof; omega
    mle := by
      unfold group75SignExt24_19 group75SignExt24
      simp only [ordered_true, measurementCount_append]
      have := h19.mle; have := hbody.mle; omega
    slots := by
      unfold group75SignExt24_19 group75SignExt24
      simp only [ordered_true, gateSlots_append]
      have := h19.slots; have := hbody.slots; omega
  }, hfull_wsub⟩

/-! ### Prefix Cleanliness for `divide` (`firstPacketQ1518 true` clears `base 2409`, avoids `archTag132`) -/

theorem firstPacketQ1518_true_clears_2409 :
    basisCleared (firstPacketQ1518 true) (base 2409) := by
  have hpi0 : shifted (piExt24 0) (base 2409) = base 2409 := by
    have h1 : piExt24 0 2409 = 2409 := W4_Q1518_LoanDefs.piExt24_outside 0 2409 (by decide)
      (by unfold Placement5.zeroRegion Placement5.workRegion Placement5.holeRegion; omega)
    change shiftedFn (piExt24 0) (base 2409) = base 2409
    simp only [shiftedFn, base, Wire, show ¬ (2409 + 16 < 16) by decide, ↓reduceIte, Nat.add_sub_cancel, h1]
  have hsig0 : OB5.sig 511 (base 2409) = base 2409 := by decide +kernel
  have hrb0 : rebindPermLocal exclusiveRoles68 (hosts1518 132 false) (base 2409) = base 2409 :=
    rebindPermLocal_of_not_mem exclusiveRoles68 (hosts1518 132 false) (base 2409) (by decide +kernel) (by decide +kernel)
  have hnot_enc : writesNot (base 2409) Rolling1588.firstEncodeShort = true := by decide +kernel
  have hnot_d3s : writesNot (base 2409) (Rolling1588.triple 3 1 2 Rolling1588.d3short) = true := by decide +kernel
  have hcore : basisCleared (JointOdd1588.firstCoreOdd WindowCallerCosts.oddFirstHalf true) (base 2409) := by
    unfold JointOdd1588.firstCoreOdd
    simp only [↓reduceIte]
    apply basisCleared_append_preserve _ hnot_enc
    apply basisCleared_append_right
    unfold G0CarryLoan5.program
    have hnot_post : writesNot (base 2409) (G0CarryLoan5.restore (base 1028) (base 0)) = true := by decide
    apply basisCleared_append_preserve _ hnot_post
    apply basisCleared_append_right
    apply basisCleared_rename_perm (Equiv.swap (base 768) (base 0))
    have hs768 : (Equiv.swap (base 768) (base 0)).symm (base 2409) = base 2409 := by
      simp [Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne (by decide : base 2409 ≠ base 768) (by decide : base 2409 ≠ base 0)]
    rw [hs768]
    unfold JointOdd1588.firstBodyShortOdd
    simp only [↓reduceIte]
    apply basisCleared_append_preserve _ hnot_d3s
    unfold JointOdd1588.firstCellsJFrontOdd JointOdd1588.firstRestZFrontOdd
    apply basisCleared_append_right; apply basisCleared_append_right; apply basisCleared_append_right
    apply basisCleared_append_right
    unfold JointOdd1588.cellOdd
    simp only [↓reduceIte]
    apply basisCleared_append_right
    exact selW_clears_gen _ _ _
  unfold firstPacketQ1518 placedFirstPacketQ1518
  rw [rebindMany_eq_rebindPermLocal]
  exact basisCleared_rename_inj _ (rebindPermLocal _ _).injective hrb0
    (basisCleared_rename_inj _ (OB5.sig_injective 511 (by decide)) hsig0
      (basisCleared_rename_inj _ (shifted (piExt24 0)).injective hpi0 hcore))

theorem firstPacketQ1518_true_avoids_archTag :
    archTag132 ∉ wires (firstPacketQ1518 true) := by
  intro hm
  unfold firstPacketQ1518 placedFirstPacketQ1518 at hm
  have hsub := OddFullPass.rebindMany_wires_sub exclusiveRoles68 (hosts1518 132 false) _ hm
  rcases Finset.mem_union.mp hsub with hinner | hh
  · rcases Finset.mem_union.mp hinner with hp | hr
    · rw [renameProgram_support, Finset.mem_image] at hp
      obtain ⟨x, hx, hxe⟩ := hp
      have hsig_inv : OB5.sig 511 (base 1534) = archTag132 := by decide +kernel
      have hx_eq : x = base 1534 := OB5.sig_injective 511 (by decide) (hxe.trans hsig_inv.symm)
      rw [hx_eq, renameProgram_support, Finset.mem_image] at hx
      obtain ⟨y, hy, hye⟩ := hx
      have hpi0_1534 : shifted (piExt24 0) (base 1534) = base 1534 := by
        have h1 : piExt24 0 1534 = 1534 := W4_Q1518_LoanDefs.piExt24_outside 0 1534 (by decide)
          (by unfold Placement5.zeroRegion Placement5.workRegion Placement5.holeRegion; omega)
        change shiftedFn (piExt24 0) (base 1534) = base 1534
        simp only [shiftedFn, base, Wire, show ¬ (1534 + 16 < 16) by decide, ↓reduceIte, Nat.add_sub_cancel, h1]
      have hy_eq : y = base 1534 := (shifted (piExt24 0)).injective (hye.trans hpi0_1534.symm)
      rw [hy_eq] at hy
      have hnot_core : base 1534 ∉ wires (JointOdd1588.firstCoreOdd WindowCallerCosts.oddFirstHalf true) := by
        unfold JointOdd1588.firstCoreOdd
        simp only [↓reduceIte, wires_append, Finset.mem_union, not_or]
        have h1 : base 1534 ∉ wires Prefix1590.firstDecode :=
          not_mem_wires_of_any_false _ _ (by decide +kernel)
        have h3 : base 1534 ∉ wires Rolling1588.firstEncodeShort :=
          not_mem_wires_of_any_false _ _ (by decide +kernel)
        have h2 : base 1534 ∉ wires (G0CarryLoan5.program (base 1028) (base 0) (base 768)
            (JointOdd1588.firstBodyShortOdd WindowCallerCosts.oddFirstHalf true)) := by
          unfold G0CarryLoan5.program
          simp only [wires_append, Finset.mem_union, not_or]
          have hexp : base 1534 ∉ wires (G0CarryLoan5.expose (base 1028) (base 0)) :=
            not_mem_wires_of_any_false _ _ (by decide)
          have hres : base 1534 ∉ wires (G0CarryLoan5.restore (base 1028) (base 0)) :=
            not_mem_wires_of_any_false _ _ (by decide)
          refine ⟨⟨hexp, ?_⟩, hres⟩
          intro hr
          rw [renameProgram_support, Finset.mem_image] at hr
          obtain ⟨z, hz, hze⟩ := hr
          have hz_eq : z = base 1534 := (Equiv.swap (base 768) (base 0)).injective
            (hze.trans (Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)).symm)
          rw [hz_eq] at hz
          have hhalf_free : base 1534 ∉ wires (WindowCallerCosts.oddFirstHalf true) := fun hq => by
            have hsub := (P1Life.half_resources (base 760) true base (base 2409)
              Rolling1588Lifetime.half_ports_nodup RouteA.Rolling1588.route_retired_member).2 hq
            have hmem := Finset.mem_of_mem_erase hsub
            rw [P1Life.junction_footprint_ports, List.mem_toFinset] at hmem
            have hindices : base 1534 ∈ (2409 :: 768 :: 1797 :: 1027 ::
                (List.range' 2056 256 ++ List.range' 770 256 ++ (List.range' 512 253 ++ [1540]))).map base := by
              simpa only [List.map_cons, List.map_append, List.map_nil, wireBlock] using hmem
            obtain ⟨i, hi, he⟩ := List.mem_map.mp hindices
            have hi_eq : i = 1534 := base_injective he
            subst hi_eq
            simp only [List.mem_cons, List.mem_append, List.mem_range', List.not_mem_nil, or_false] at hi
            omega
          have hcell_free : ∀ act hole, act < 5 → hole < 5 →
              base 1534 ∉ wires (JointOdd1588.cellOdd true (WindowCallerCosts.oddFirstHalf true) act hole) := by
            intro act hole hact hhole hmC
            unfold JointOdd1588.cellOdd at hmC
            simp only [↓reduceIte, wires_append, Finset.mem_union] at hmC
            rcases hmC with hH | hS
            · unfold JointOdd1588.halfWindowOdd ControlLoan1589.loanWindow at hH
              simp only [wires_append, Finset.mem_union] at hH
              rcases hH with (ha | hb) | hc
              · obtain ⟨g, hg, hgm⟩ := mem_wires_iff.mp ha
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                rcases hg with rfl | rfl <;> simp only [Instr.wires, Finset.mem_insert, Finset.mem_singleton] at hgm <;>
                  rcases hgm with e | e <;> (have := base_injective e; omega)
              · rw [renameProgram_support, Finset.mem_image] at hb
                obtain ⟨q1, hq1, hq1e⟩ := hb
                rw [renameProgram_support, Finset.mem_image] at hq1
                obtain ⟨q2, hq2, hq2e⟩ := hq1
                have hq1_eq : q1 = base 1534 := (Equiv.swap (Rolling1588.packetCarry 0) (Rolling1588.g 0 act)).injective
                  (hq1e.trans (Equiv.swap_apply_of_ne_of_ne (fun e => by have := base_injective e; omega) (fun e => by have := base_injective e; omega)).symm)
                rw [hq1_eq] at hq2e
                have hq2_eq : q2 = base 1534 := (Equiv.swap (base 719) (Rolling1588.s 0 hole)).injective
                  (hq2e.trans (Equiv.swap_apply_of_ne_of_ne (by decide) (fun e => by have := base_injective e; omega)).symm)
                exact hhalf_free (hq2_eq ▸ hq2)
              · obtain ⟨g, hg, hgm⟩ := mem_wires_iff.mp hc
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                rcases hg with rfl | rfl
                · simp only [Instr.wires, Finset.mem_insert, Finset.mem_singleton] at hgm
                  rcases hgm with e | e <;> (have := base_injective e; omega)
                · simp only [Instr.wires, correctionWires, Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty, or_false] at hgm
                  rcases hgm with e | e <;> (have := base_injective e; omega)
            · unfold SW.selW at hS
              simp only [wires_append, Finset.mem_union] at hS
              rcases hS with (ha | hb) | hc
              · obtain ⟨g, hg, hgm⟩ := mem_wires_iff.mp ha
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hg; subst hg
                simp only [Instr.wires, Finset.mem_insert, Finset.mem_singleton] at hgm
                rcases hgm with e | e <;> (have := base_injective e; omega)
              · exact swapBody_history_free 1534 (by omega) hb
              · obtain ⟨g, hg, hgm⟩ := mem_wires_iff.mp hc
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hg; subst hg
                simp only [Instr.wires, correctionWires, Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty, or_false] at hgm
                rcases hgm with e | e <;> (have := base_injective e; omega)
          have htr_free : ∀ a b c P, a < 5 → b < 5 → c < 5 → wires P ⊆ Finset.range 6 →
              base 1534 ∉ wires (Rolling1588.triple a b c P) := by
            intro a b c P ha hb hc hP hmT
            unfold Rolling1588.triple at hmT
            rw [renameProgram_support, Finset.mem_image] at hmT
            obtain ⟨u, hu, hue⟩ := hmT
            have hu6 : u < 6 := Finset.mem_range.mp (hP hu)
            unfold Rolling1588.tripleMap at hue
            split_ifs at hue <;> (have := base_injective hue; omega)
          have hpad_free : base 1534 ∉ wires JointOdd1588.paddedGD_odd := fun hq => by
            have hm := List.mem_toFinset.mp (JointOdd1588.paddedGD_odd_support hq)
            have hc : (JointInverse1588.portsJ.r ++ JointInverse1588.portsJ.y ++ JointInverse1588.portsJ.carry.take 254 ++
                [JointInverse1588.portsJ.parity, JointInverse1588.portsJ.lower, JointInverse1588.portsJ.one,
                 JointInverse1588.portsJ.sign, base 1028, base 1, base 1032]).contains (base 1534) = false := by
              decide +kernel
            exact Bool.false_ne_true (hc.symm.trans (List.contains_iff_mem.mpr hm))
          have he3s : wires Rolling1588.e3 ⊆ Finset.range 6 := wires_sub_range_of_all _ 6 (by decide +kernel)
          have hd3s : wires Rolling1588.d3 ⊆ Finset.range 6 := wires_sub_range_of_all _ 6 (by decide +kernel)
          have he3sh : wires Rolling1588.e3short ⊆ Finset.range 6 := wires_sub_range_of_all _ 6 (by decide +kernel)
          have hd3sh : wires Rolling1588.d3short ⊆ Finset.range 6 := wires_sub_range_of_all _ 6 (by decide +kernel)
          unfold JointOdd1588.firstBodyShortOdd JointOdd1588.firstCellsJFrontOdd JointOdd1588.firstRestZFrontOdd at hz
          simp only [↓reduceIte, wires_append, Finset.mem_union] at hz
          rcases hz with (hA | (hB | (hC | hD))) | hE
          · exact htr_free 2 3 4 _ (by decide) (by decide) (by decide) he3s hA
          · exact hpad_free hB
          · unfold SW.selW at hC
            simp only [wires_append, Finset.mem_union] at hC
            rcases hC with (ha | hb) | hc
            · obtain ⟨g, hg, hgm⟩ := mem_wires_iff.mp ha
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hg; subst hg
              simp only [Instr.wires, Finset.mem_insert, Finset.mem_singleton] at hgm
              rcases hgm with e | e <;> (have := base_injective e; omega)
            · exact swapBody_history_free 1534 (by omega) hb
            · obtain ⟨g, hg, hgm⟩ := mem_wires_iff.mp hc
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hg; subst hg
              simp only [Instr.wires, correctionWires, Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty, or_false] at hgm
              rcases hgm with e | e <;> (have := base_injective e; omega)
          · rcases hD with (((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | h8) | h9
            · exact htr_free 2 3 4 _ (by decide) (by decide) (by decide) hd3sh h1
            · exact htr_free 1 3 4 _ (by decide) (by decide) (by decide) he3sh h2
            · exact hcell_free 2 4 (by decide) (by decide) h3
            · exact htr_free 1 3 4 _ (by decide) (by decide) (by decide) hd3s h4
            · exact htr_free 4 1 2 _ (by decide) (by decide) (by decide) he3s h5
            · exact hcell_free 3 2 (by decide) (by decide) h6
            · exact htr_free 4 1 2 _ (by decide) (by decide) (by decide) hd3sh h7
            · exact htr_free 3 1 2 _ (by decide) (by decide) (by decide) he3sh h8
            · exact hcell_free 4 2 (by decide) (by decide) h9
          · exact htr_free 3 1 2 _ (by decide) (by decide) (by decide) hd3sh hE
        exact ⟨⟨h1, h2⟩, h3⟩
      exact hnot_core hy
    · have hc : exclusiveRoles68.contains archTag132 = false := by decide +kernel
      exact Bool.false_ne_true (hc.symm.trans (List.contains_iff_mem.mpr (List.mem_toFinset.mp hr)))
  · have hc : (hosts1518 132 false).contains archTag132 = false := by decide +kernel
    exact Bool.false_ne_true (hc.symm.trans (List.contains_iff_mem.mpr (List.mem_toFinset.mp hh)))

private def hostSwapPerm : Equiv.Perm Wire :=
  ⟨HostOB5.hostSwap, HostOB5.hostSwap, HostOB5.hostSwap_invol, HostOB5.hostSwap_invol⟩

private def fieldRenamePerm : Equiv.Perm Wire :=
  hostSwapPerm.trans (Equiv.swap FrontierEntry1591Field.work FrontierEntry1591Field.host)

private theorem fieldRename_eq_perm (P : Program) :
    StairSchedule.fieldRename P = renameProgram fieldRenamePerm P := by
  unfold StairSchedule.fieldRename StairSchedule.parityRename fieldRenamePerm hostSwapPerm
  rw [renameProgram_comp_local]; rfl

private theorem run_rename_perm_eq (f : Equiv.Perm Wire) {A B : Program} {mA mB : List Bool} {s : State}
    (h : run A mA (pullState f s) = run B mB (pullState f s)) :
    run (renameProgram f A) mA s = run (renameProgram f B) mB s := by
  apply State.extensionality
  · have h1 := congrArg State.phase (run_rename f f.injective A mA s)
    have h2 := congrArg State.phase (run_rename f f.injective B mB s)
    exact h1.trans ((congrArg State.phase h).trans h2.symm)
  · funext w
    have h1 := congrFun (congrArg State.basis (run_rename f f.injective A mA s)) (f.symm w)
    have h2 := congrFun (congrArg State.basis (run_rename f f.injective B mB s)) (f.symm w)
    dsimp only [pullState] at h1 h2
    rw [f.apply_symm_apply] at h1 h2
    exact h1.trans ((congrFun (congrArg State.basis h) (f.symm w)).trans h2.symm)

private theorem run_pad_take_eq_take (P : Program) (m : List Bool) (s : State) :
    (m.take (measurementCount P) ++ List.replicate (measurementCount P - m.length) false).length =
      measurementCount P ∧
    run P (m.take (measurementCount P) ++ List.replicate (measurementCount P - m.length) false) s =
      run P (m.take (measurementCount P)) s := by
  refine ⟨?_, ?_⟩
  · simp only [List.length_append, List.length_take, List.length_replicate]; omega
  · rw [run_pad_false]

private theorem run_pad_take_eq (P : Program) (m : List Bool) (s : State) :
    (m.take (measurementCount P) ++ List.replicate (measurementCount P - m.length) false).length =
      measurementCount P ∧
    run P (m.take (measurementCount P) ++ List.replicate (measurementCount P - m.length) false) s =
      run P m s := by
  refine ⟨(run_pad_take_eq_take P m s).1, (run_pad_take_eq_take P m s).2.trans (run_take P m s)⟩

attribute [local irreducible] measurementCount toffoliCount gateSlots

/-! ### `Q = 1,516` (`group75Mid`) helpers: exact inner-body `RefPS` / `RefPSCond` (`-37 T` each!) -/

def group75Mid_19 (d : Bool) : Program :=
  WindowFieldCosts.ordered d (rawGroup132_19 d 1 9) (group75Body24_19 d)

theorem group75Mid_19_false_ref :
    RefPS (group75Mid_19 false)
      (WindowFieldCosts.ordered false (rawGroup132 false 1 9) (group75Body24 false)) 37 0 := by
  have h10_clr1 := sten132_clears_archTag 10 (by decide) true
  have h10_mem := archTag132_mem_sten132 10 (by decide) true
  have hbody_clr1 : basisCleared (group75Body24_19 false) archTag132 := by
    unfold group75Body24_19; simp only [ordered_false, Bool.not_false]
    exact basisCleared_append_right h10_clr1
  have hbody_mem : archTag132 ∈ wires (group75Body24 false) := by
    unfold group75Body24; simp only [ordered_false, Bool.not_false, wires_append]
    exact Finset.mem_union_right _ h10_mem
  have hbody := group75Body24_19_ref false
  have h19 := (rawGroup132_19_refCond false 1 9 (by decide) (by decide)).1
  unfold group75Mid_19; simp only [ordered_false]
  refine {
    sim := fun s hpc ms => by
      have hpc1 := phaseConst_append_left hpc
      obtain ⟨m1', e1⟩ := hbody.sim s hpc1 (ms.take (measurementCount (group75Body24_19 false)))
      have hpc2 := phaseConst_append_right hpc m1'
      have hpre2 : (run (group75Body24 false) m1' s).basis archTag132 = false ∧
          (false = true → (run (group75Body24 false) m1' s).basis (base 2409) = false) := by
        rw [← e1]; exact ⟨hbody_clr1 _ _, fun h => Bool.noConfusion h⟩
      obtain ⟨m2', e2⟩ := h19.sim _ hpre2 hpc2 (ms.drop (measurementCount (group75Body24_19 false)))
      let X := m1'.take (measurementCount (group75Body24 false)) ++
        List.replicate (measurementCount (group75Body24 false) - m1'.length) false
      have hlen : X.length = measurementCount (group75Body24 false) := by simp [X]; omega
      refine ⟨X ++ m2', ?_⟩
      rw [run_append, run_append, List.take_left' hlen, List.drop_left' hlen]
      have hX : run (group75Body24 false) X s = run (group75Body24 false) m1' s := by simp [X, run_pad_false, run_take]
      rw [hX, e1, e2]
    phys := fun hq => by rw [gatePhysical_append] at hq ⊢; exact ⟨hbody.phys hq.1, h19.phys hq.2⟩
    wsub := by
      rw [wires_append, wires_append]
      refine Finset.union_subset (hbody.wsub.trans Finset.subset_union_left) ?_
      intro w hw
      rcases Finset.mem_insert.mp (h19.wsub hw) with rfl | hw'
      · exact Finset.mem_union_left _ hbody_mem
      · exact Finset.mem_union_right _ hw'
    tof := by have := hbody.tof; have := h19.tof; simp only [toffoliCount_append]; omega
    mle := by have := hbody.mle; have := h19.mle; simp only [measurementCount_append]; omega
    slots := by have := hbody.slots; have := h19.slots; simp only [gateSlots_append]; omega
  }

theorem group75Mid_19_true_refCond :
    RefPSCond (fun s => s.basis archTag132 = false ∧ s.basis (base 2409) = false)
      (group75Mid_19 true)
      (WindowFieldCosts.ordered true (rawGroup132 true 1 9) (group75Body24 true)) 37 ∧
    wires (group75Mid_19 true) ⊆
      wires (WindowFieldCosts.ordered true (rawGroup132 true 1 9) (group75Body24 true)) := by
  have h19 := (rawGroup132_19_refCond true 1 9 (by decide) (by decide)).1
  have hbody := group75Body24_19_ref true
  have h10_mem : archTag132 ∈ wires (group75Body24 true) := by
    unfold group75Body24; simp only [ordered_true, Bool.not_true, wires_append]
    exact Finset.mem_union_left _ (archTag132_mem_sten132 10 (by decide) false)
  have hmid_wsub : wires (rawGroup132_19 true 1 9 ++ group75Body24_19 true) ⊆
      wires (rawGroup132 true 1 9 ++ group75Body24 true) := by
    rw [wires_append, wires_append]
    refine Finset.union_subset ?_ (hbody.wsub.trans Finset.subset_union_right)
    intro w hw
    rcases Finset.mem_insert.mp (h19.wsub hw) with rfl | hw'
    · exact Finset.mem_union_right _ h10_mem
    · exact Finset.mem_union_left _ hw'
  unfold group75Mid_19; simp only [ordered_true]
  refine ⟨{
    sim := fun s hpre hpc ms => by
      have hpc19 := phaseConst_append_left hpc
      obtain ⟨m19', e19⟩ := h19.sim s ⟨hpre.1, fun _ => hpre.2⟩ hpc19 (ms.take (measurementCount (rawGroup132_19 true 1 9)))
      have hpcBody := phaseConst_append_right hpc m19'
      obtain ⟨mBody', eBody⟩ := hbody.sim (run (rawGroup132 true 1 9) m19' s) hpcBody (ms.drop (measurementCount (rawGroup132_19 true 1 9)))
      let X19 := m19'.take (measurementCount (rawGroup132 true 1 9)) ++
        List.replicate (measurementCount (rawGroup132 true 1 9) - m19'.length) false
      have hlen19 : X19.length = measurementCount (rawGroup132 true 1 9) := by simp [X19]; omega
      refine ⟨X19 ++ mBody', ?_⟩
      rw [run_append, run_append, List.take_left' hlen19, List.drop_left' hlen19]
      have hX19 : run (rawGroup132 true 1 9) X19 s = run (rawGroup132 true 1 9) m19' s := by
        simp [X19, run_pad_false, run_take]
      rw [hX19, e19, eBody]
    phys := fun hq => by rw [gatePhysical_append] at hq ⊢; exact ⟨h19.phys hq.1, hbody.phys hq.2⟩
    wsub := hmid_wsub.trans (Finset.subset_insert _ _)
    tof := by have := h19.tof; have := hbody.tof; simp only [toffoliCount_append]; omega
    mle := by have := h19.mle; have := hbody.mle; simp only [measurementCount_append]; omega
    slots := by have := h19.slots; have := hbody.slots; simp only [gateSlots_append]; omega
  }, hmid_wsub⟩

theorem refPSCond_rename_perm_fix2 (f : Equiv.Perm Wire) {P Q : Program} {dT : Nat}
    (hf1 : f archTag132 = archTag132) (hf2 : f (base 2409) = base 2409)
    (h : RefPSCond (fun s => s.basis archTag132 = false ∧ s.basis (base 2409) = false) P Q dT)
    (hw : wires P ⊆ wires Q) :
    RefPSCond (fun s => s.basis archTag132 = false ∧ s.basis (base 2409) = false)
      (renameProgram f P) (renameProgram f Q) dT ∧
    wires (renameProgram f P) ⊆ wires (renameProgram f Q) := by
  have hw' : wires (renameProgram f P) ⊆ wires (renameProgram f Q) := by
    rw [renameProgram_support, renameProgram_support]; exact Finset.image_subset_image hw
  refine ⟨{
    sim := fun s hpre hpc m => by
      have hpcQ : PhaseConst Q (pullState f s) := fun m1 m2 => by
        have h1 := congrArg State.phase (run_rename f f.injective Q m1 s)
        have h2 := congrArg State.phase (run_rename f f.injective Q m2 s)
        exact h1.symm.trans ((hpc m1 m2).trans h2)
      have hpreQ : (pullState f s).basis archTag132 = false ∧ (pullState f s).basis (base 2409) = false := by
        change s.basis (f archTag132) = false ∧ s.basis (f (base 2409)) = false
        rw [hf1, hf2]; exact hpre
      obtain ⟨m', e⟩ := h.sim (pullState f s) hpreQ hpcQ m
      exact ⟨m', run_rename_perm_eq f e⟩
    phys := fun hq => by
      refine gatePhysical_rename f f.injective P (h.phys ?_)
      intro g hg
      have hp := hq _ (List.mem_map_of_mem hg)
      cases g with
      | X _ => trivial
      | CX a b => exact fun e => hp (congrArg f e)
      | CCX a b c => exact ⟨fun e => hp.1 (congrArg f e), fun e => hp.2 (congrArg f e)⟩
      | measureX _ _ _ => trivial
    wsub := hw'.trans (Finset.subset_insert _ _)
    tof := by rw [(renameProgram_counts f P).1, (renameProgram_counts f Q).1]; exact h.tof
    mle := by rw [(renameProgram_counts f P).2, (renameProgram_counts f Q).2]; exact h.mle
    slots := by rw [Baselines.rename_gateSlots, Baselines.rename_gateSlots]; exact h.slots
  }, hw'⟩

theorem refPSCond_replace_mid {Pre : State → Prop} {A M_new M_old B : Program} {dT : Nat}
    (hM : RefPSCond Pre M_new M_old dT)
    {s : State} (hPre : ∀ mA, Pre (run A mA s))
    (hpc : PhaseConst (A ++ M_old ++ B) s) (ms : List Bool) :
    ∃ m', run (A ++ M_new ++ B) ms s = run (A ++ M_old ++ B) m' s := by
  have hpcAB : PhaseConst (A ++ (M_old ++ B)) s := by simpa only [List.append_assoc] using hpc
  let mA := ms.take (measurementCount A)
  let mRest := ms.drop (measurementCount A)
  let mM := mRest.take (measurementCount M_new)
  let mB := mRest.drop (measurementCount M_new)
  have hpcMB := phaseConst_append_right hpcAB mA
  have hpcM := phaseConst_append_left hpcMB
  obtain ⟨mM', eM⟩ := hM.sim (run A mA s) (hPre mA) hpcM mM
  obtain ⟨hlenA, hXA⟩ := run_pad_take_eq_take A ms s
  let XA := ms.take (measurementCount A) ++ List.replicate (measurementCount A - ms.length) false
  have hlenA' : XA.length = measurementCount A := hlenA
  let XM := mM'.take (measurementCount M_old) ++ List.replicate (measurementCount M_old - mM'.length) false
  have hlenM : XM.length = measurementCount M_old := by simp [XM]; omega
  refine ⟨XA ++ XM ++ mB, ?_⟩
  have hL : run (A ++ M_new ++ B) ms s = run B mB (run M_new mM (run A mA s)) := by
    simp only [List.append_assoc, run_append, mA, mRest, mM, mB]
  have hR : run (A ++ M_old ++ B) (XA ++ XM ++ mB) s = run B mB (run M_old XM (run A XA s)) := by
    simp only [List.append_assoc, run_append, List.take_left' hlenA', List.drop_left' hlenA',
      List.take_left' hlenM, List.drop_left' hlenM]
  have hXA' : run A XA s = run A mA s := hXA
  rw [hL, hR, hXA']
  have hXM : run M_old XM (run A mA s) = run M_old mM' (run A mA s) := by simp [XM, run_pad_false, run_take]
  rw [hXM, eM]

end ECDSAAdd.Entrant.FullUnpack19
end

/-! === SECTION FROM FullUnpack19SpliceGlue.lean === -/
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.FullUnpack19SpliceGlue

open ECDSAAdd Arithmetic MappedCompressed StairPacket
open StairField2V3Seg StairField2V3Entry StairField13V3 StairField13V3Clean OddStockLockstep
open W3_ContractsB3 W4_Q1518_Walk380 W4_Q1518_Assembly W4_Q1518_SemKernel
open UnifiedEraseChain ECDSAAdd.Entrant.FullUnpack19

attribute [local irreducible] run wires renameProgram measurementCount

private theorem archTag_mem_hosts87 : archTag132 ∈ StairPhysicalLayout.hosts 87 :=
  List.contains_iff_mem.mp (by decide +kernel : (StairPhysicalLayout.hosts 87).contains archTag132 = true)

private theorem archTag_not_banks75 : archTag132 ∉ W4_Q1518_SemKernel.banks75Wires := by
  intro hm
  exact W4_Q1518_SemKernel.archTag132_outside.2.1 (N1DivCuts.banks75_sub hm)

private theorem archTag_not_diff380 : archTag132 ∉ W4_Q1518_SemKernel.diff380 := by
  have hchk : W4_Q1518_SemKernel.diff380L.contains archTag132 = false := by decide +kernel
  intro hm
  unfold W4_Q1518_SemKernel.diff380 at hm
  rw [List.mem_toFinset] at hm
  exact Bool.false_ne_true (hchk.symm.trans (List.contains_iff_mem.mpr hm))

private theorem fieldPlace_archTag132 : StairOuterPlacement.fieldPlace archTag132 = archTag132 := by
  rw [StairPlaceFast.fieldPlace_eqB]; decide +kernel

private theorem archTag_ne_f3 : archTag132 ≠ f3Host132 := by decide +kernel

/-- Cleanliness of `archTag132 = 1563` at the exact output of `N1D1.opening380`,
    discharging the single precondition of `divide_entry_FU19_cond_ref` for BOTH
    Wave-3 (`cand2`) and `wave4_a3` (`stack2`)! -/
theorem opening380_archTag132_clean {o s : State}
    (F : StairConcreteAssembly.EntryFrame s)
    (ag : OddStockLockstep.AgreeOutsideR o s)
    (hR : regValue OddStockLockstep.fieldR o.basis = P1Life.oddWord (F.Y / 2))
    (hO : N1D1.Opening380SpecV3D1)
    (m0 : List Bool) :
    (run N1D1.opening380 m0 o).basis archTag132 = false := by
  let a1 := run N1D1.opening380 m0 o
  let rows := ExteriorPorts.fieldRows (StockRowVector.rows F.x ECDSAAdd.p)
  obtain ⟨n, rb, hist, hinit425⟩ := W3_ContractsB3.divisionRecordedOpening F ag m0
  obtain ⟨ph, sign1, hosts, roles, ext⟩ := hO F ag m0
  have fit1 := N1D1.initialFits75V3_from425 rows _ _ _ _ hinit425 ph ext hosts roles
  let w1 := run (cut eps 1) n o
  let v := (pullIn w1).basis f3Host132
  let a1' := N1D1.setF3 a1 v
  let a2 := run (StairSchedule.fieldRename (firstPacketQ1518 true)) [] a1'
  let w2 := run (StairSchedule.fieldRename (JointOdd1588.hostedFirstPacketOdd WindowCallerCosts.oddFirstHalf true)) [] w1
  let a3 := run (StairSchedule.fieldRename FourScratchWindow.clearProgram) [] a2
  let w3 := run (StairSchedule.fieldRename FourScratchWindow.clearProgram) [] w2
  have fit2 := W4_Q1518_SemKernel.divisionFirstRecordedFits75 F a1' w1 n [] rows (WindowFieldJourney.initialCode true)
    (N1D1.fitsV2_of_V3 fit1) (W3_ContractsB3.firstPhaseOdd F ag hR n)
  have fit3 := W4_Q1518_SemKernel.firstFieldBoundaryFits75 true rows (WindowFieldJourney.initialCode true) a2 w2 [] fit2
  obtain ⟨n3, _, _, _, _, _, rel3, _, _, _, _, _, _, _, _⟩ :=
    N1D1V4.divisionThroughGroup75PV4 F a1 rows rb hist n [] [] [] ag hR fit1 sign1
  obtain ⟨⟨rec, fr, ag3, cv, win⟩, loan⟩ := OddStockLockstep.entryCut3_pin_loan_full F n3
  obtain ⟨origin, _, _, _, cut1, _⟩ := W3_ContractsB3.odd_cut_ocutExt 1 (by decide) (by decide) F.x w3 _ rec rel3 fr ag3 loan
  have ha3_tag : (pullIn a3).basis archTag132 = false :=
    (fit3.outside archTag132 archTag_not_banks75 archTag_not_diff380).trans
      (cut1.hosts87 archTag132 archTag_mem_hosts87)
  have hpull_eq : ∀ st : State, (pullIn st).basis archTag132 = st.basis archTag132 := fun st => by
    change st.basis (StairOuterPlacement.fieldPlace archTag132) = st.basis archTag132
    rw [fieldPlace_archTag132]
  have ha1'_eq : (pullIn a1').basis archTag132 = (pullIn a1).basis archTag132 :=
    N1D1.setF3_off a1 v archTag_ne_f3
  rw [hpull_eq, hpull_eq] at ha1'_eq
  rw [hpull_eq] at ha3_tag
  have hfr_tag : ∀ (P : Program), archTag132 ∉ wires P → archTag132 ∉ wires (StairSchedule.fieldRename P) := by
    intro P hP hm
    unfold StairSchedule.fieldRename StairSchedule.parityRename at hm
    rw [renameProgram_support, Finset.mem_image] at hm
    obtain ⟨x, hx, hxe⟩ := hm
    have hx_eq : x = archTag132 := (Equiv.swap FrontierEntry1591Field.work FrontierEntry1591Field.host).injective
      (hxe.trans (Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)).symm)
    rw [hx_eq, renameProgram_support, Finset.mem_image] at hx
    obtain ⟨y, hy, hye⟩ := hx
    have hhs : HostOB5.hostSwap archTag132 = archTag132 := by decide +kernel
    have hy_eq : y = archTag132 := by
      have := congrArg HostOB5.hostSwap (hye.trans hhs.symm)
      rwa [HostOB5.hostSwap_invol, HostOB5.hostSwap_invol] at this
    exact hP (hy_eq ▸ hy)
  have hclr_not : archTag132 ∉ wires FourScratchWindow.clearProgram := by
    have h : FourScratchWindow.clearProgram.any (fun i => (OddFullPass.instrWiresList i).contains archTag132) = false := by
      decide +kernel
    intro hm
    obtain ⟨i, hi, hmi⟩ := mem_wires_iff.mp hm
    have h1 := OddFullPass.mem_wires_iff_flatMap [i] archTag132
    simp only [wires, Finset.union_empty, List.flatMap_cons, List.flatMap_nil, List.append_nil] at h1
    have hc : (OddFullPass.instrWiresList i).contains archTag132 = true :=
      List.contains_iff_mem.mpr (h1.mp hmi)
    have ha : FourScratchWindow.clearProgram.any (fun i => (OddFullPass.instrWiresList i).contains archTag132) = true :=
      List.any_eq_true.mpr ⟨i, hi, hc⟩
    exact Bool.false_ne_true (h.symm.trans ha)
  have h1 : a3.basis archTag132 = a2.basis archTag132 :=
    run_preserves_outside _ [] a2 archTag132 (hfr_tag _ hclr_not)
  have h2 : a2.basis archTag132 = a1'.basis archTag132 :=
    run_preserves_outside _ [] a1' archTag132 (hfr_tag _ firstPacketQ1518_true_avoids_archTag)
  rw [← ha1'_eq, ← h2, ← h1]
  exact ha3_tag

end ECDSAAdd.Entrant.FullUnpack19SpliceGlue
end

/-! === SECTION Q1516_WRAPPERS === -/

section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.FullUnpack19

open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open Baselines ControlledPointLayout CompressedPointDialog
open StairPhysicalLayout StairSiteAvoidance Stair44PointMap Stair44Outer StairConcreteAssembly StairPacket
open W4_Q1518_Walk380 W4_Q1518_Assembly W4_Q1518_LoanDefs W4_Q1518_Late450 W4_Q1518_Late450_Stack
open W4_Q1516_FoldF3 W4_Q1516_FoldA7 W4_Q1516_Outer W4_Q1516_Roles26
open ECDSAAdd.Entrant.UnifiedEraseChain

def fieldMapPermFU19 : Equiv.Perm Wire :=
  { toFun := fun q => Equiv.swap (base 1797) (base 1543) (HostOB5.hostSwap q)
    invFun := fun q => HostOB5.hostSwap (Equiv.swap (base 1797) (base 1543) q)
    left_inv := fun q => by simp only [Equiv.swap_apply_self, HostOB5.hostSwap_invol]
    right_inv := fun q => by simp only [HostOB5.hostSwap_invol, Equiv.swap_apply_self] }

theorem fieldRename_eq_permFU19 (P : Program) :
    StairSchedule.fieldRename P = renameProgram fieldMapPermFU19 P := by
  unfold StairSchedule.fieldRename StairSchedule.parityRename fieldMapPermFU19
  rw [renameProgram_comp]; rfl

def band1516Pre : Program :=
  foldF3_380 ++
    renameProgram cutRowSwap1561_1563 (firstPacketQ1518 true ++ FourScratchWindow.clearProgram) ++
    renameProgram Prefix1590.borrow (signErasePay (signPayUpTo 75)) ++
    foldA7IntoP0_380

def band1516Post : Program :=
  unfoldA7FromP0_380 ++
    renameProgram Prefix1590.borrow (signBracketPay (signPayUpTo 75)) ++
    unfoldF3_380

private theorem not_mem_wires_of_any_false_1516 (P : Program) (w : Wire)
    (h : P.any (fun i => (OddFullPass.instrWiresList i).contains w) = false) :
    w ∉ wires P := by
  intro hm
  obtain ⟨i, hi, hmi⟩ := mem_wires_iff.mp hm
  have h1 := OddFullPass.mem_wires_iff_flatMap [i] w
  simp only [wires, Finset.union_empty, List.flatMap_cons, List.flatMap_nil, List.append_nil] at h1
  have hc : (OddFullPass.instrWiresList i).contains w = true := List.contains_iff_mem.mpr (h1.mp hmi)
  have ha : P.any (fun i => (OddFullPass.instrWiresList i).contains w) = true := List.any_eq_true.mpr ⟨i, hi, hc⟩
  exact Bool.false_ne_true (h.symm.trans ha)

private theorem not_mem_wires_rename_perm {f : Equiv.Perm Wire} {P : Program} {w : Wire}
    (hf : f w = w) (h : w ∉ wires P) : w ∉ wires (renameProgram f P) := by
  intro hm
  rw [renameProgram_support, Finset.mem_image] at hm
  obtain ⟨u, hu, he⟩ := hm
  exact h ((f.injective (he.trans hf.symm)) ▸ hu)

private theorem basis_preserved_rename_perm_writesNot (f : Equiv.Perm Wire) (P : Program) (w : Wire)
    (hf : f w = w) (h : writesNot w P = true) (m : List Bool) (s : State) :
    (run (renameProgram f P) m s).basis w = s.basis w := by
  have hr := congrFun (congrArg State.basis (run_rename f f.injective P m s)) w
  change (run (renameProgram f P) m s).basis (f w) = _ at hr
  rw [hf] at hr
  rw [hr, basis_preserved_of_writesNot h]
  change s.basis (f w) = s.basis w
  rw [hf]

private theorem foldA7IntoP0_avoids_wire (w : Wire)
    (h : (List.range 29).all (fun i => foldA7Label i != w) = true) :
    w ∉ wires foldA7IntoP0_380 := by
  intro hm
  unfold foldA7IntoP0_380 at hm
  rw [renameProgram_support, Finset.mem_image] at hm
  obtain ⟨u, hu, heu⟩ := hm
  have hlt : u < 29 := by
    have hchk : foldA7Local.all (fun i => (OddFullPass.instrWiresList i).all (fun q => q < 29)) = true := by decide +kernel
    obtain ⟨g, hg, hmg⟩ := mem_wires_iff.mp hu
    have h1 := OddFullPass.mem_wires_iff_flatMap [g] u
    simp only [wires, Finset.union_empty, List.flatMap_cons, List.flatMap_nil, List.append_nil] at h1
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hchk g hg) u (h1.mp hmg))
  have hne := List.all_eq_true.mp h u (List.mem_range.mpr hlt)
  simp only [bne_iff_ne] at hne
  exact hne heu

private theorem clearProgram_no_2409 : base 2409 ∉ wires FourScratchWindow.clearProgram :=
  not_mem_wires_of_any_false_1516 _ _ (by decide +kernel)

private theorem signErase75_wn_2409 : writesNot (base 2409) (signErasePay (signPayUpTo 75)) = true := by
  decide +kernel

private theorem signErase75_wn_archTag : writesNot archTag132 (signErasePay (signPayUpTo 75)) = true := by
  decide +kernel

private theorem foldA7_no_2409 : base 2409 ∉ wires foldA7IntoP0_380 :=
  foldA7IntoP0_avoids_wire (base 2409) (by decide +kernel)

private theorem foldA7_no_archTag : archTag132 ∉ wires foldA7IntoP0_380 :=
  foldA7IntoP0_avoids_wire archTag132 (by decide +kernel)

private theorem gatePhysical_rename_perm_iff (f : Equiv.Perm Wire) (P : Program) :
    GatePhysical (renameProgram f P) ↔ GatePhysical P := by
  constructor
  · intro h g hg
    have hp := h _ (List.mem_map_of_mem hg)
    cases g with
    | X _ => trivial
    | CX a b => exact fun e => hp (congrArg f e)
    | CCX a b c => exact ⟨fun e => hp.1 (congrArg f e), fun e => hp.2 (congrArg f e)⟩
    | measureX _ _ _ => trivial
  · exact gatePhysical_rename f f.injective P

private theorem phaseConst_pullState_fu19 (f : Equiv.Perm Wire) (P : Program) (s : State)
    (hpc : PhaseConst (renameProgram f P) s) : PhaseConst P (pullState f s) := fun m1 m2 => by
  have h1 := congrArg State.phase (run_rename f f.injective P m1 s)
  have h2 := congrArg State.phase (run_rename f f.injective P m2 s)
  exact h1.symm.trans ((hpc m1 m2).trans h2)

private theorem run_rename_perm_eq_fu19 (f : Equiv.Perm Wire) {P Q : Program} {m m' : List Bool} {s : State}
    (h : run P m (pullState f s) = run Q m' (pullState f s)) :
    run (renameProgram f P) m s = run (renameProgram f Q) m' s := by
  apply MappedCompressed.pullState_perm_injective f
  rw [run_rename f f.injective, run_rename f f.injective]
  exact h

attribute [local irreducible]
  ECDSAAdd.run ECDSAAdd.wires ECDSAAdd.toffoliCount ECDSAAdd.measurementCount Challenge.gateSlots
  foldF3_380 unfoldF3_380 foldA7IntoP0_380 unfoldA7FromP0_380
  firstPacketQ1518 FourScratchWindow.clearProgram FourScratchWindow.unprefix
  signErasePay signBracketPay signPayUpTo
  group75Mid_19 group75Body24 rawGroup132 WindowFieldCosts.ordered
  setupOpen100 StairSchedule.hostedX WindowParityCaller.signWin WindowFieldParity.setup
  StairSchedule.fieldRename band1516Pre band1516Post

theorem band1516Pre_clears_2409 : basisCleared band1516Pre (base 2409) := by
  have hsw : cutRowSwap1561_1563 (base 2409) = base 2409 := by decide
  have hbor : Prefix1590.borrow (base 2409) = base 2409 := by decide
  have hfp1 : basisCleared (renameProgram cutRowSwap1561_1563 (firstPacketQ1518 true)) (base 2409) :=
    basisCleared_rename_inj cutRowSwap1561_1563 cutRowSwap1561_1563.injective hsw firstPacketQ1518_true_clears_2409
  have hfp : basisCleared (renameProgram cutRowSwap1561_1563 (firstPacketQ1518 true ++ FourScratchWindow.clearProgram)) (base 2409) := by
    rw [Six505.rename_append]
    exact basisCleared_append_not_mem hfp1 (not_mem_wires_rename_perm hsw clearProgram_no_2409)
  intro m s
  rw [show band1516Pre = (foldF3_380 ++
        renameProgram cutRowSwap1561_1563 (firstPacketQ1518 true ++ FourScratchWindow.clearProgram)) ++
        renameProgram Prefix1590.borrow (signErasePay (signPayUpTo 75)) ++ foldA7IntoP0_380 by
      unfold band1516Pre; rfl]
  rw [run_append, run_preserves_outside foldA7IntoP0_380 _ _ (base 2409) foldA7_no_2409]
  rw [run_append, basis_preserved_rename_perm_writesNot Prefix1590.borrow _ _ hbor signErase75_wn_2409]
  rw [run_append]
  exact hfp _ _

theorem band1516Pre_archTag132_of_fp (s : State) (mPre : List Bool)
    (hfp : ∀ mF mFP,
      (run (renameProgram cutRowSwap1561_1563 (firstPacketQ1518 true ++ FourScratchWindow.clearProgram)) mFP
        (run foldF3_380 mF s)).basis archTag132 = false) :
    (run band1516Pre mPre s).basis archTag132 = false := by
  have hbor : Prefix1590.borrow archTag132 = archTag132 := by decide
  rw [show band1516Pre = (foldF3_380 ++
        renameProgram cutRowSwap1561_1563 (firstPacketQ1518 true ++ FourScratchWindow.clearProgram)) ++
        renameProgram Prefix1590.borrow (signErasePay (signPayUpTo 75)) ++ foldA7IntoP0_380 by
      unfold band1516Pre; rfl]
  rw [run_append, run_preserves_outside foldA7IntoP0_380 _ _ archTag132 foldA7_no_archTag]
  rw [run_append, basis_preserved_rename_perm_writesNot Prefix1590.borrow _ _ hbor signErase75_wn_archTag]
  rw [run_append]
  exact hfp _ _

theorem divide_entry1516_FU19_cond_ref (entryTail entryLowSuffix : Program) :
    let E_old :=
      StairSchedule.fieldRename
        (foldF3_380 ++
          renameProgram cutRowSwap1561_1563 (firstPacketQ1518 true ++ FourScratchWindow.clearProgram) ++
          renameProgram Prefix1590.borrow (signErasePay (signPayUpTo 75)) ++
          foldA7IntoP0_380 ++
          renameProgram cutRowSwap1561_1678
            (renameProgram Prefix1590.borrow (WindowFieldCosts.ordered true (rawGroup132 true 1 9) (group75Body24 true))) ++
          unfoldA7FromP0_380 ++
          renameProgram Prefix1590.borrow (signBracketPay (signPayUpTo 75)) ++
          unfoldF3_380 ++
          renameProgram Prefix1590.borrow entryTail) ++
        setupOpen100 ++ StairSchedule.hostedX ++ WindowParityCaller.signWin ++
        StairSchedule.fieldRename entryLowSuffix ++
        StairSchedule.hostedX ++ WindowFieldParity.setup
    let E_new :=
      StairSchedule.fieldRename
        (foldF3_380 ++
          renameProgram cutRowSwap1561_1563 (firstPacketQ1518 true ++ FourScratchWindow.clearProgram) ++
          renameProgram Prefix1590.borrow (signErasePay (signPayUpTo 75)) ++
          foldA7IntoP0_380 ++
          renameProgram cutRowSwap1561_1678
            (renameProgram Prefix1590.borrow (group75Mid_19 true)) ++
          unfoldA7FromP0_380 ++
          renameProgram Prefix1590.borrow (signBracketPay (signPayUpTo 75)) ++
          unfoldF3_380 ++
          renameProgram Prefix1590.borrow entryTail) ++
        setupOpen100 ++ StairSchedule.hostedX ++ WindowParityCaller.signWin ++
        StairSchedule.fieldRename entryLowSuffix ++
        StairSchedule.hostedX ++ WindowFieldParity.setup
    (∀ (s : State),
        (∀ mF mFP,
          (run (renameProgram cutRowSwap1561_1563 (firstPacketQ1518 true ++ FourScratchWindow.clearProgram)) mFP
            (run foldF3_380 mF (pullState fieldMapPermFU19 s))).basis archTag132 = false) →
        PhaseConst E_old s → ∀ m, ∃ m', run E_new m s = run E_old m' s) ∧
    (GatePhysical E_old → GatePhysical E_new) ∧
    wires E_new ⊆ wires E_old ∧
    toffoliCount E_new + 37 = toffoliCount E_old ∧
    measurementCount E_new ≤ measurementCount E_old ∧
    Challenge.gateSlots E_new ≤ Challenge.gateSlots E_old := by
  intro E_old E_new
  have h1 := refPSCond_rename_perm_fix2 Prefix1590.borrow (by decide) (by decide)
    group75Mid_19_true_refCond.1 group75Mid_19_true_refCond.2
  have hM := refPSCond_rename_perm_fix2 cutRowSwap1561_1678 (by decide) (by decide) h1.1 h1.2
  let M_old := renameProgram cutRowSwap1561_1678
    (renameProgram Prefix1590.borrow (WindowFieldCosts.ordered true (rawGroup132 true 1 9) (group75Body24 true)))
  let M_new := renameProgram cutRowSwap1561_1678
    (renameProgram Prefix1590.borrow (group75Mid_19 true))
  let postIn := band1516Post ++ renameProgram Prefix1590.borrow entryTail
  let tailOut := setupOpen100 ++ StairSchedule.hostedX ++ WindowParityCaller.signWin ++
    StairSchedule.fieldRename entryLowSuffix ++ StairSchedule.hostedX ++ WindowFieldParity.setup
  let P_old := renameProgram fieldMapPermFU19 (band1516Pre ++ M_old ++ postIn)
  let P_new := renameProgram fieldMapPermFU19 (band1516Pre ++ M_new ++ postIn)
  have hEo : E_old = P_old ++ tailOut := by
    dsimp only [E_old, P_old, M_old, postIn, tailOut]
    rw [fieldRename_eq_permFU19]; unfold band1516Pre band1516Post; simp only [List.append_assoc]
  have hEn : E_new = P_new ++ tailOut := by
    dsimp only [E_new, P_new, M_new, postIn, tailOut]
    rw [fieldRename_eq_permFU19]; unfold band1516Pre band1516Post; simp only [List.append_assoc]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hfp hpc m
    rw [hEo] at hpc
    have hpcIn : PhaseConst (band1516Pre ++ M_old ++ postIn) (pullState fieldMapPermFU19 s) :=
      phaseConst_pullState_fu19 fieldMapPermFU19 _ s (phaseConst_append_left hpc)
    have hPre : ∀ mA, (run band1516Pre mA (pullState fieldMapPermFU19 s)).basis archTag132 = false ∧
        (run band1516Pre mA (pullState fieldMapPermFU19 s)).basis (base 2409) = false := fun mA =>
      ⟨band1516Pre_archTag132_of_fp _ mA hfp, band1516Pre_clears_2409 mA _⟩
    let mHead := m.take (measurementCount P_new)
    let mTail := m.drop (measurementCount P_new)
    obtain ⟨mIn', eIn⟩ := refPSCond_replace_mid hM.1 hPre hpcIn mHead
    have eRen : run P_new mHead s = run P_old mIn' s := run_rename_perm_eq_fu19 fieldMapPermFU19 eIn
    let X := mIn'.take (measurementCount P_old) ++ List.replicate (measurementCount P_old - mIn'.length) false
    have hlen : X.length = measurementCount P_old := by simp [X]; omega
    refine ⟨X ++ mTail, ?_⟩
    rw [hEn, hEo, run_append P_new tailOut, run_append P_old tailOut, List.take_left' hlen, List.drop_left' hlen]
    have hX : run P_old X s = run P_old mIn' s := by simp [X, run_pad_false, run_take]
    change run tailOut mTail (run P_new mHead s) = run tailOut mTail (run P_old X s)
    rw [hX, eRen]
  · intro hgp
    rw [hEo] at hgp; rw [hEn]
    simp only [P_old, P_new, gatePhysical_append, gatePhysical_rename_perm_iff] at hgp ⊢
    exact ⟨⟨⟨hgp.1.1.1, hM.1.phys hgp.1.1.2⟩, hgp.1.2⟩, hgp.2⟩
  · rw [hEn, hEo]
    simp only [P_old, P_new, wires_append, renameProgram_support]
    have hwM : wires M_new ⊆ wires M_old := hM.2
    exact Finset.union_subset_union_left
      (Finset.image_subset_image
        (Finset.union_subset_union_left (Finset.union_subset_union_right hwM)))
  · rw [hEn, hEo]
    simp only [P_old, P_new, toffoliCount_append, (renameProgram_counts fieldMapPermFU19 _).1]
    have hT : toffoliCount M_new + 37 = toffoliCount M_old := hM.1.tof
    omega
  · rw [hEn, hEo]
    simp only [P_old, P_new, measurementCount_append, (renameProgram_counts fieldMapPermFU19 _).2]
    have hMl : measurementCount M_new ≤ measurementCount M_old := hM.1.mle
    omega
  · rw [hEn, hEo]
    simp only [P_old, P_new, Challenge.gateSlots_append, Baselines.rename_gateSlots]
    have hSl : Challenge.gateSlots M_new ≤ Challenge.gateSlots M_old := hM.1.slots
    omega

theorem exit1516_FU19_ref (exitHead exitLowPrefix : Program) :
    RefPS
      (WindowFieldParity.setup ++ StairSchedule.hostedX ++
        StairSchedule.fieldRename exitLowPrefix ++
        setupOpen100 ++ StairSchedule.hostedX ++ WindowParityCaller.signWin ++
        StairSchedule.fieldRename
          (renameProgram Prefix1590.borrow exitHead ++
            foldF3_380 ++
            renameProgram Prefix1590.borrow (signErasePay (signPayUpTo 75)) ++
            foldA7IntoP0_380 ++
            renameProgram cutRowSwap1561_1678
              (renameProgram Prefix1590.borrow (group75Mid_19 false)) ++
            unfoldA7FromP0_380 ++
            renameProgram Prefix1590.borrow (signBracketPay (signPayUpTo 75)) ++
            renameProgram cutRowSwap1561_1563
              (FourScratchWindow.unprefix ++ firstPacketQ1518 false) ++
            unfoldF3_380))
      (WindowFieldParity.setup ++ StairSchedule.hostedX ++
        StairSchedule.fieldRename exitLowPrefix ++
        setupOpen100 ++ StairSchedule.hostedX ++ WindowParityCaller.signWin ++
        StairSchedule.fieldRename
          (renameProgram Prefix1590.borrow exitHead ++
            foldF3_380 ++
            renameProgram Prefix1590.borrow (signErasePay (signPayUpTo 75)) ++
            foldA7IntoP0_380 ++
            renameProgram cutRowSwap1561_1678
              (renameProgram Prefix1590.borrow (WindowFieldCosts.ordered false (rawGroup132 false 1 9) (group75Body24 false))) ++
            unfoldA7FromP0_380 ++
            renameProgram Prefix1590.borrow (signBracketPay (signPayUpTo 75)) ++
            renameProgram cutRowSwap1561_1563
              (FourScratchWindow.unprefix ++ firstPacketQ1518 false) ++
            unfoldF3_380)) 37 0 := by
  have h1 : RefPS
      (renameProgram cutRowSwap1561_1678 (renameProgram Prefix1590.borrow (group75Mid_19 false)))
      (renameProgram cutRowSwap1561_1678 (renameProgram Prefix1590.borrow (WindowFieldCosts.ordered false (rawGroup132 false 1 9) (group75Body24 false)))) 37 0 :=
    (group75Mid_19_false_ref.rename_inj Prefix1590.borrow Prefix1590.borrow.injective).rename_inj
      cutRowSwap1561_1678 cutRowSwap1561_1678.injective
  refine RefPS.appL _ ?_
  rw [fieldRename_eq_permFU19, fieldRename_eq_permFU19]
  exact (((((RefPS.appL _ h1).appR _).appR _).appR _).appR _).rename_inj fieldMapPermFU19 fieldMapPermFU19.injective

end ECDSAAdd.Entrant.FullUnpack19
end
