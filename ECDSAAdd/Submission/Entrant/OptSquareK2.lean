import ECDSAAdd.Submission.Entrant.OptSquareRows

/-!
# OptSquareK2: Zero-Offset Full-Held Streamed Karatsuba Squarer (`k2HeldV3Make`/`Clear`)

For any even width `m = 2 * h` (`h ≥ 3`), computes `dst = xs^2` (zero constant offset!)
using Step-3-First (`copyReg`) + Delayed-FanOut Sign Extension in Step 2 +
full-held `prawNoTopFullHeld` / `ptriNoTopFullHeld` (with `0-T` Row 1 `sqRow1Inv0T`).

Implements even-width held-carry Karatsuba squaring (`k2HeldV3Make` / `k2HeldV3Clear`)
with formal semantic, static wire/physicality, and exact gate-count proofs.
Standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace ECDSAAdd.Entrant.OptSquareK2

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option maxRecDepth 2000
set_option maxHeartbeats 2000000

open ECDSAAdd ECDSAAdd.Entrant.OptSquareCore ECDSAAdd.Entrant.OptSquareRows

/-! ## Section 1: Generic Bit-Uniqueness, `OnlyTarget` Flip-Commutation, and `add`/`sub` Cancellation -/

theorem regValue_inj (r : List Wire) (b1 b2 : BasisState)
    (h : regValue r b1 = regValue r b2) :
    ∀ w ∈ r, b1 w = b2 w := by
  induction r with
  | nil => intro _ hw; exact nomatch hw
  | cons x xs ih =>
    simp only [regValue_cons] at h
    have hx : b1 x = b2 x := by
      cases h1 : b1 x <;> cases h2 : b2 x <;> simp [b2n, h1, h2] at h ⊢ <;> omega
    have hxs : regValue xs b1 = regValue xs b2 := by rw [hx] at h; omega
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hmem
    · exact hx
    · exact ih hxs w hmem

def flipState (u : Wire) (s : State) : State :=
  ⟨s.phase, writeBit s.basis u (!s.basis u)⟩

theorem flipState_inv (u : Wire) (s : State) : flipState u (flipState u s) = s := by
  apply state_ext
  · rfl
  · intro w
    by_cases hw : w = u
    · subst hw; simp [flipState, writeBit_self]
    · simp [flipState, writeBit_ne _ hw]

def instrOnlyTarget (u : Wire) : Instr → Prop
  | .X _ => True
  | .CX c _ => c ≠ u
  | .CCX a b _ => a ≠ u ∧ b ≠ u
  | .measureX t c0 c1 => t ≠ u ∧ u ∉ correctionWires c0 ∧ u ∉ correctionWires c1

def OnlyTarget (u : Wire) (P : Program) : Prop :=
  ∀ i ∈ P, instrOnlyTarget u i

theorem onlyTarget_append {u : Wire} {P Q : Program}
    (hp : OnlyTarget u P) (hq : OnlyTarget u Q) : OnlyTarget u (P ++ Q) := by
  intro i hi
  rcases List.mem_append.mp hi with h | h
  · exact hp i h
  · exact hq i h

private theorem correct_flipState (u : Wire) (cs : List Correction) (s : State)
    (hu : u ∉ correctionWires cs) :
    correct cs (flipState u s) = flipState u (correct cs s) := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih =>
    cases c with
    | Z a =>
      simp only [correctionWires, Finset.mem_union, Finset.mem_singleton, not_or] at hu
      have hne : a ≠ u := Ne.symm hu.1
      simp only [correct]
      have hst : { phase := (flipState u s).phase ^^ (flipState u s).basis a, basis := (flipState u s).basis } =
          flipState u { phase := s.phase ^^ s.basis a, basis := s.basis } := by
        simp [flipState, writeBit_ne _ hne]
      rw [hst]; exact ih _ hu.2
    | CZ a b =>
      simp only [correctionWires, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hu
      have hna : a ≠ u := Ne.symm hu.1.1
      have hnb : b ≠ u := Ne.symm hu.1.2
      simp only [correct]
      have hst : { phase := (flipState u s).phase ^^ ((flipState u s).basis a && (flipState u s).basis b),
                   basis := (flipState u s).basis } =
          flipState u { phase := s.phase ^^ (s.basis a && s.basis b), basis := s.basis } := by
        simp [flipState, writeBit_ne _ hna, writeBit_ne _ hnb]
      rw [hst]; exact ih _ hu.2

theorem run_flip_onlyTarget (u : Wire) (P : Program) (h : OnlyTarget u P)
    (m : List Bool) (s : State) :
    run P m (flipState u s) = flipState u (run P m s) := by
  induction P generalizing m s with
  | nil => rfl
  | cons i rest ih =>
    have hi := h i List.mem_cons_self
    have hrest : OnlyTarget u rest := fun x hx => h x (List.mem_cons_of_mem _ hx)
    cases i with
    | X t =>
      simp only [run]
      have hst : { phase := (flipState u s).phase,
                   basis := writeBit (flipState u s).basis t (!(flipState u s).basis t) } =
          flipState u { phase := s.phase, basis := writeBit s.basis t (!s.basis t) } := by
        apply state_ext; · rfl
        intro w
        by_cases hwt : w = t
        · subst hwt
          by_cases hwu : w = u
          · subst hwu; simp [flipState, writeBit_self]
          · simp [flipState, writeBit_self, writeBit_ne _ hwu]
        · by_cases hwu : w = u
          · subst hwu; simp [flipState, writeBit_ne _ hwt, writeBit_self]
          · simp [flipState, writeBit_ne _ hwt, writeBit_ne _ hwu]
      rw [hst]; exact ih hrest m _
    | CX c t =>
      have hcu : c ≠ u := hi
      simp only [run]
      have hst : { phase := (flipState u s).phase,
                   basis := writeBit (flipState u s).basis t ((flipState u s).basis t ^^ (flipState u s).basis c) } =
          flipState u { phase := s.phase, basis := writeBit s.basis t (s.basis t ^^ s.basis c) } := by
        apply state_ext; · rfl
        intro w
        by_cases hwt : w = t
        · subst w
          by_cases hwu : t = u
          · subst t; simp only [flipState, writeBit_self, writeBit_ne _ hcu]
            cases s.basis u <;> cases s.basis c <;> rfl
          · simp [flipState, writeBit_self, writeBit_ne _ hwu, writeBit_ne _ hcu]
        · by_cases hwu : w = u
          · subst hwu; simp [flipState, writeBit_ne _ hwt, writeBit_self]
          · simp [flipState, writeBit_ne _ hwt, writeBit_ne _ hwu]
      rw [hst]; exact ih hrest m _
    | CCX a b t =>
      obtain ⟨hau, hbu⟩ := hi
      simp only [run]
      have hst : { phase := (flipState u s).phase,
                   basis := writeBit (flipState u s).basis t
                     ((flipState u s).basis t ^^ ((flipState u s).basis a && (flipState u s).basis b)) } =
          flipState u { phase := s.phase,
                        basis := writeBit s.basis t (s.basis t ^^ (s.basis a && s.basis b)) } := by
        apply state_ext; · rfl
        intro w
        by_cases hwt : w = t
        · subst w
          by_cases hwu : t = u
          · subst t; simp only [flipState, writeBit_self, writeBit_ne _ hau, writeBit_ne _ hbu]
            cases s.basis u <;> cases s.basis a <;> cases s.basis b <;> rfl
          · simp [flipState, writeBit_self, writeBit_ne _ hwu, writeBit_ne _ hau, writeBit_ne _ hbu]
        · by_cases hwu : w = u
          · subst hwu; simp [flipState, writeBit_ne _ hwt, writeBit_self]
          · simp [flipState, writeBit_ne _ hwt, writeBit_ne _ hwu]
      rw [hst]; exact ih hrest m _
    | measureX t c0 c1 =>
      obtain ⟨htu, hc0, hc1⟩ := hi
      simp only [run, measureAndCorrect]
      have hst : { phase := (flipState u s).phase ^^ (m.headD false && (flipState u s).basis t),
                   basis := writeBit (flipState u s).basis t false } =
          flipState u { phase := s.phase ^^ (m.headD false && s.basis t),
                        basis := writeBit s.basis t false } := by
        apply state_ext
        · simp [flipState, writeBit_ne _ htu]
        · intro w
          by_cases hwt : w = t
          · subst hwt; simp [flipState, writeBit_self, writeBit_ne _ htu]
          · by_cases hwu : w = u
            · subst hwu; simp [flipState, writeBit_ne _ hwt, writeBit_self]
            · simp [flipState, writeBit_ne _ hwt, writeBit_ne _ hwu]
      rw [hst]
      have hcorr : correct (if m.headD false = true then c1 else c0)
          (flipState u { phase := s.phase ^^ (m.headD false && s.basis t), basis := writeBit s.basis t false }) =
          flipState u (correct (if m.headD false = true then c1 else c0)
            { phase := s.phase ^^ (m.headD false && s.basis t), basis := writeBit s.basis t false }) := by
        cases m.headD false
        · exact correct_flipState u c0 _ hc0
        · exact correct_flipState u c1 _ hc1
      rw [hcorr]; exact ih hrest m.tail _

theorem addGidney_onlyTarget_cout (A B cs : List Wire) (cin : Option Wire) (co : Wire)
    (hnd : (A ++ B ++ cs ++ cin.toList ++ [co]).Nodup) :
    OnlyTarget co (addGidney A B cs cin (some co)) := by
  have hco_not : ∀ w ∈ A ++ B ++ cs ++ cin.toList, w ≠ co := by
    intro w hw he; subst he
    exact (List.nodup_append.mp hnd).2.2 w hw w (List.mem_singleton_self _) rfl
  induction B generalizing A cs cin with
  | nil => intro i hi; exact nomatch hi
  | cons b bs ih =>
    cases bs with
    | nil =>
      cases A with
      | nil =>
        cases cin with
        | none => intro i hi; exact nomatch hi
        | some ci =>
          intro i hi
          simp only [addGidney, List.head?_nil, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl
          · exact ⟨hco_not ci (by simp), hco_not b (by simp)⟩
          · exact hco_not ci (by simp)
      | cons a as =>
        cases cin with
        | none =>
          intro i hi
          simp only [addGidney, List.head?_cons, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl
          · exact ⟨hco_not a (by simp), hco_not b (by simp)⟩
          · exact hco_not a (by simp)
        | some ci =>
          intro i hi
          simp only [addGidney, List.head?_cons, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
          · exact hco_not ci (by simp)
          · exact hco_not ci (by simp)
          · exact ⟨hco_not a (by simp), hco_not b (by simp)⟩
          · exact hco_not ci (by simp)
          · exact hco_not ci (by simp)
          · exact hco_not a (by simp)
    | cons b' bs' =>
      cases cs with
      | nil => intro i hi; exact nomatch hi
      | cons c cs' =>
        have hnd_next : (A.tail ++ (b' :: bs') ++ cs' ++ (some c).toList ++ [co]).Nodup := by
          have hperm : List.Perm (A.tail ++ (b' :: bs') ++ cs' ++ [c] ++ [co])
              (A.tail ++ (b' :: bs') ++ (c :: cs') ++ [co]) := by
            simp only [List.append_assoc]
            exact List.Perm.append_left A.tail (List.Perm.append_left (b' :: bs')
              (by simpa only [List.append_assoc] using (List.perm_append_singleton c cs').append_right [co]))
          apply hperm.nodup_iff.mpr
          have hsub : (A.tail ++ (b' :: bs') ++ (c :: cs') ++ [co]).Sublist
              (A ++ (b :: b' :: bs') ++ (c :: cs') ++ cin.toList ++ [co]) := by
            have hA : A.tail.Sublist A := by cases A <;> simp
            exact (((hA.append (List.sublist_cons_self b _)).append (List.Sublist.refl _)).trans
              (List.sublist_append_left _ _)).append (List.Sublist.refl [co])
          exact hsub.nodup hnd
        have hco_next : ∀ w ∈ A.tail ++ (b' :: bs') ++ cs' ++ (some c).toList, w ≠ co := by
          intro w hw he; subst he
          exact (List.nodup_append.mp hnd_next).2.2 w hw w (List.mem_singleton_self _) rfl
        have hih := ih A.tail cs' (some c) hnd_next hco_next
        have hfwd : OnlyTarget co (addGidneyStepFwd A.head? cin b c) := by
          cases A with
          | nil =>
            cases cin with
            | none => intro i hi; exact nomatch hi
            | some ci =>
              intro i hi; simp only [addGidneyStepFwd, List.head?_nil, List.mem_singleton] at hi; subst hi
              exact ⟨hco_not ci (by simp), hco_not b (by simp)⟩
          | cons a as =>
            cases cin with
            | none =>
              intro i hi; simp only [addGidneyStepFwd, List.head?_cons, List.mem_singleton] at hi; subst hi
              exact ⟨hco_not a (by simp), hco_not b (by simp)⟩
            | some ci =>
              intro i hi
              simp only [addGidneyStepFwd, List.head?_cons, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
              rcases hi with rfl | rfl | rfl | rfl | rfl
              · exact hco_not ci (by simp)
              · exact hco_not ci (by simp)
              · exact ⟨hco_not a (by simp), hco_not b (by simp)⟩
              · exact hco_not ci (by simp)
              · exact hco_not ci (by simp)
        have hbwd : OnlyTarget co (addGidneyStepBwd A.head? cin b c) := by
          cases A with
          | nil =>
            cases cin with
            | none => intro i hi; exact nomatch hi
            | some ci =>
              intro i hi
              simp only [addGidneyStepBwd, List.head?_nil, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
              rcases hi with rfl | rfl
              · refine ⟨hco_not c (by simp), by simp [correctionWires], ?_⟩
                simp only [correctionWires, Finset.union_empty, Finset.mem_insert, Finset.mem_singleton, not_or]
                exact ⟨(hco_not ci (by simp)).symm, (hco_not b (by simp)).symm⟩
              · exact hco_not ci (by simp)
          | cons a as =>
            cases cin with
            | none =>
              intro i hi
              simp only [addGidneyStepBwd, List.head?_cons, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
              rcases hi with rfl | rfl
              · refine ⟨hco_not c (by simp), by simp [correctionWires], ?_⟩
                simp only [correctionWires, Finset.union_empty, Finset.mem_insert, Finset.mem_singleton, not_or]
                exact ⟨(hco_not a (by simp)).symm, (hco_not b (by simp)).symm⟩
              · exact hco_not a (by simp)
            | some ci =>
              intro i hi
              simp only [addGidneyStepBwd, List.head?_cons, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
              rcases hi with rfl | rfl | rfl
              · exact hco_not ci (by simp)
              · refine ⟨hco_not c (by simp), by simp [correctionWires], ?_⟩
                simp only [correctionWires, Finset.union_empty, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]
                exact ⟨⟨(hco_not a (by simp)).symm, (hco_not b (by simp)).symm⟩,
                  ⟨(hco_not ci (by simp)).symm, (hco_not b (by simp)).symm⟩⟩
              · exact hco_not a (by simp)
        exact onlyTarget_append (onlyTarget_append hfwd hih) hbwd

theorem addGidney_subGidney_cancel (A B cs : List Wire) (cin : Option Wire)
    (hnd : (A ++ B ++ cs ++ cin.toList).Nodup)
    (hBne : B ≠ []) (hAB : A.length ≤ B.length) (hcs : B.length - 1 ≤ cs.length)
    (s : State) (m1 m2 : List Bool) (hcs0 : AllZero cs s.basis) :
    run (subGidney A B cs cin none) m2 (run (addGidney A B cs cin none) m1 s) = s := by
  have hnd' : (A ++ B ++ cs ++ cin.toList ++ (none : Option Wire).toList).Nodup := by simpa using hnd
  have hdisj_B : ∀ w ∈ A ++ cs ++ cin.toList, w ∉ B := by
    intro w hw hB
    have hperm : List.Perm ((A ++ cs ++ cin.toList) ++ B) (A ++ B ++ cs ++ cin.toList) := by
      simp only [List.append_assoc]
      have hc : List.Perm ((cs ++ cin.toList) ++ B) (B ++ (cs ++ cin.toList)) := List.perm_append_comm
      exact List.Perm.append_left A (by simpa only [List.append_assoc] using hc)
    exact (List.nodup_append.mp (hperm.nodup_iff.mpr hnd)).2.2 w hw w hB rfl
  set s1 := run (addGidney A B cs cin none) m1 s
  obtain ⟨hp1, hval1, hout1⟩ := addGidney_spec A B cs cin none hnd' hBne hAB hcs s m1 hcs0 (fun _ h => nomatch h)
  dsimp only at hval1
  have hs1_cs0 : AllZero cs s1.basis := fun w hw =>
    (hout1 w (by simp [hdisj_B w (by simp [hw])])).trans (hcs0 w hw)
  have hs1_A : regValue A s1.basis = regValue A s.basis :=
    regValue_congr A _ _ (fun w hw => hout1 w (by simp [hdisj_B w (by simp [hw])]))
  have hs1_cin : (match cin with | some ci => b2n (s1.basis ci) | none => 0) =
      (match cin with | some ci => b2n (s.basis ci) | none => 0) := by
    cases cin with
    | none => rfl
    | some ci => exact congrArg b2n (hout1 ci (by simp [hdisj_B ci (by simp)]))
  set s2 := run (subGidney A B cs cin none) m2 s1
  obtain ⟨hp2, hval2, hout2⟩ := subGidney_spec A B cs cin none hnd' hBne hAB hcs s1 m2 hs1_cs0 (fun _ h => nomatch h)
  dsimp only at hval2
  have hval2_eq : regValue B s2.basis = regValue B s.basis := by
    have hltA : regValue A s.basis < 2 ^ B.length :=
      lt_of_lt_of_le (regValue_lt A s.basis) (Nat.pow_le_pow_right (by decide) hAB)
    have hltB : regValue B s.basis < 2 ^ B.length := regValue_lt B s.basis
    have hpos : 1 ≤ 2 ^ B.length := Nat.one_le_pow _ _ (by decide)
    have hcin_le : (match cin with | some ci => b2n (s.basis ci) | none => 0) ≤ 1 := by
      cases cin with | none => simp | some ci => cases h : s.basis ci <;> simp [b2n, h]
    set N := 2 ^ B.length
    set aV := regValue A s.basis
    set bV := regValue B s.basis
    set cV := match cin with | some ci => b2n (s.basis ci) | none => 0
    have h1 : regValue B s1.basis = (bV + aV + cV) % N := by
      cases cin <;> exact hval1
    have h2 : regValue B s2.basis = (N + N + regValue B s1.basis - aV - cV) % N := by
      rw [hs1_A] at hval2
      cases cin with
      | none => exact hval2
      | some ci =>
        dsimp only at hval2
        dsimp only [cV]
        rw [hout1 ci (by simp [hdisj_B ci (by simp)])] at hval2
        exact hval2
    rw [h2, h1]
    have hdiv : (bV + aV + cV) / N ≤ 2 := Nat.div_le_of_le_mul (by omega)
    have hdm := Nat.div_add_mod (bV + aV + cV) N
    have hmod_lt : (bV + aV + cV) % N < N := Nat.mod_lt _ (by omega)
    have hq : N + N + (bV + aV + cV) % N - aV - cV = bV + N * (2 - (bV + aV + cV) / N) := by
      generalize (bV + aV + cV) / N = q at hdiv hdm ⊢
      rcases (show q = 0 ∨ q = 1 ∨ q = 2 by omega) with hq0 | hq1 | hq2
      · rw [hq0] at hdm ⊢; omega
      · rw [hq1] at hdm ⊢; omega
      · rw [hq2] at hdm ⊢; omega
    rw [hq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hltB]
  apply state_ext
  · exact hp2.trans hp1
  · intro w
    by_cases hw : w ∈ B
    · exact regValue_inj B s2.basis s.basis hval2_eq w hw
    · rw [hout2 w (by simp [hw]), hout1 w (by simp [hw])]

theorem subGidney_addGidney_cancel (A B cs : List Wire) (cin : Option Wire)
    (hnd : (A ++ B ++ cs ++ cin.toList).Nodup)
    (hBne : B ≠ []) (hAB : A.length ≤ B.length) (hcs : B.length - 1 ≤ cs.length)
    (s : State) (m1 m2 : List Bool) (hcs0 : AllZero cs s.basis) :
    run (addGidney A B cs cin none) m2 (run (subGidney A B cs cin none) m1 s) = s := by
  have hnd' : (A ++ B ++ cs ++ cin.toList ++ (none : Option Wire).toList).Nodup := by simpa using hnd
  have hdisj_B : ∀ w ∈ A ++ cs ++ cin.toList, w ∉ B := by
    intro w hw hB
    have hperm : List.Perm ((A ++ cs ++ cin.toList) ++ B) (A ++ B ++ cs ++ cin.toList) := by
      simp only [List.append_assoc]
      have hc : List.Perm ((cs ++ cin.toList) ++ B) (B ++ (cs ++ cin.toList)) := List.perm_append_comm
      exact List.Perm.append_left A (by simpa only [List.append_assoc] using hc)
    exact (List.nodup_append.mp (hperm.nodup_iff.mpr hnd)).2.2 w hw w hB rfl
  set s1 := run (subGidney A B cs cin none) m1 s
  obtain ⟨hp1, hval1, hout1⟩ := subGidney_spec A B cs cin none hnd' hBne hAB hcs s m1 hcs0 (fun _ h => nomatch h)
  dsimp only at hval1
  have hs1_cs0 : AllZero cs s1.basis := fun w hw =>
    (hout1 w (by simp [hdisj_B w (by simp [hw])])).trans (hcs0 w hw)
  have hs1_A : regValue A s1.basis = regValue A s.basis :=
    regValue_congr A _ _ (fun w hw => hout1 w (by simp [hdisj_B w (by simp [hw])]))
  have hs1_cin : (match cin with | some ci => b2n (s1.basis ci) | none => 0) =
      (match cin with | some ci => b2n (s.basis ci) | none => 0) := by
    cases cin with
    | none => rfl
    | some ci => exact congrArg b2n (hout1 ci (by simp [hdisj_B ci (by simp)]))
  set s2 := run (addGidney A B cs cin none) m2 s1
  obtain ⟨hp2, hval2, hout2⟩ := addGidney_spec A B cs cin none hnd' hBne hAB hcs s1 m2 hs1_cs0 (fun _ h => nomatch h)
  dsimp only at hval2
  have hval2_eq : regValue B s2.basis = regValue B s.basis := by
    have hltA : regValue A s.basis < 2 ^ B.length :=
      lt_of_lt_of_le (regValue_lt A s.basis) (Nat.pow_le_pow_right (by decide) hAB)
    have hltB : regValue B s.basis < 2 ^ B.length := regValue_lt B s.basis
    have hpos : 1 ≤ 2 ^ B.length := Nat.one_le_pow _ _ (by decide)
    have hcin_le : (match cin with | some ci => b2n (s.basis ci) | none => 0) ≤ 1 := by
      cases cin with | none => simp | some ci => cases h : s.basis ci <;> simp [b2n, h]
    set N := 2 ^ B.length
    set aV := regValue A s.basis
    set bV := regValue B s.basis
    set cV := match cin with | some ci => b2n (s.basis ci) | none => 0
    have h1 : regValue B s1.basis = (N + N + bV - aV - cV) % N := by
      cases cin <;> exact hval1
    have h2 : regValue B s2.basis = (regValue B s1.basis + aV + cV) % N := by
      rw [hs1_A] at hval2
      cases cin with
      | none => exact hval2
      | some ci =>
        dsimp only at hval2
        dsimp only [cV]
        rw [hout1 ci (by simp [hdisj_B ci (by simp)])] at hval2
        exact hval2
    rw [h2, h1, Nat.add_assoc, Nat.mod_add_mod]
    have hsum : N + N + bV - aV - cV + (aV + cV) = bV + N * 2 := by omega
    rw [hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hltB]
  apply state_ext
  · exact hp2.trans hp1
  · intro w
    by_cases hw : w ∈ B
    · exact regValue_inj B s2.basis s.basis hval2_eq w hw
    · rw [hout2 w (by simp [hw]), hout1 w (by simp [hw])]

theorem subGidney_addGidney_cout_cancel (A B cs : List Wire) (co : Wire)
    (hnd : (A ++ B ++ cs ++ [co]).Nodup)
    (hBne : B ≠ []) (hAB : A.length ≤ B.length) (hcs : B.length - 1 ≤ cs.length)
    (s : State) (m1 m2 : List Bool) (hcs0 : AllZero cs s.basis) (hco0 : s.basis co = false) :
    run (addGidney A B cs none (some co)) m2 (run (subGidney A B cs none (some co)) m1 s) = s := by
  have hnd' : (A ++ B ++ cs ++ (none : Option Wire).toList ++ (some co).toList).Nodup := by simpa using hnd
  have hdisj_Bco : ∀ w ∈ A ++ cs, w ∉ B ++ [co] := by
    intro w hw hB
    have hperm : List.Perm ((A ++ cs) ++ (B ++ [co])) (A ++ B ++ cs ++ [co]) := by
      simp only [List.append_assoc]
      exact List.Perm.append_left A (by simpa only [List.append_assoc] using
        (List.perm_append_comm (l₁ := cs) (l₂ := B)).append_right [co])
    exact (List.nodup_append.mp (hperm.nodup_iff.mpr hnd)).2.2 w hw w hB rfl
  set s1 := run (subGidney A B cs none (some co)) m1 s
  obtain ⟨hp1, hval1, hout1⟩ := subGidney_spec A B cs none (some co) hnd' hBne hAB hcs s m1 hcs0
    (fun c hc => by injection hc with hc; subst hc; exact hco0)
  dsimp only at hval1
  change regValue B s1.basis + regValue A s.basis + 0 = regValue B s.basis + 2 ^ B.length * b2n (s1.basis co) at hval1
  have hs1_cs0 : AllZero cs s1.basis := fun w hw =>
    (hout1 w (by simpa using hdisj_Bco w (by simp [hw]))).trans (hcs0 w hw)
  have hs1_A : regValue A s1.basis = regValue A s.basis :=
    regValue_congr A _ _ (fun w hw => hout1 w (by simpa using hdisj_Bco w (by simp [hw])))
  have hot : OnlyTarget co (addGidney A B cs none (some co)) := addGidney_onlyTarget_cout A B cs none co hnd'
  have hltA : regValue A s.basis < 2 ^ B.length :=
    lt_of_lt_of_le (regValue_lt A s.basis) (Nat.pow_le_pow_right (by decide) hAB)
  have hltB : regValue B s.basis < 2 ^ B.length := regValue_lt B s.basis
  have hltB1 : regValue B s1.basis < 2 ^ B.length := regValue_lt B s1.basis
  cases hco1 : s1.basis co with
  | false =>
    obtain ⟨hp2, hval2, hout2⟩ := addGidney_spec A B cs none (some co) hnd' hBne hAB hcs s1 m2 hs1_cs0
      (fun c hc => by injection hc with hc; subst hc; exact hco1)
    dsimp only at hval2
    rw [hs1_A] at hval2
    simp only [hco1, b2n, Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, Nat.add_zero] at hval1
    have hco2 : (run (addGidney A B cs none (some co)) m2 s1).basis co = false := by
      cases h : (run (addGidney A B cs none (some co)) m2 s1).basis co
      · rfl
      · simp [h, b2n] at hval2; omega
    have hB2 : regValue B (run (addGidney A B cs none (some co)) m2 s1).basis = regValue B s.basis := by
      simp [hco2, b2n] at hval2; omega
    apply state_ext
    · exact hp2.trans hp1
    · intro w
      by_cases hw : w ∈ B
      · exact regValue_inj B _ _ hB2 w hw
      · by_cases hwc : w = co
        · subst hwc; exact hco2.trans hco0.symm
        · rw [hout2 w (by simp [hw, hwc]), hout1 w (by simp [hw, hwc])]
  | true =>
    set t1 := flipState co s1
    have ht1_co : t1.basis co = false := by simp [t1, flipState, writeBit_self, hco1]
    have hco_not_ABcs : co ∉ A ++ B ++ cs := by
      intro hm; exact (List.nodup_append.mp hnd).2.2 co hm co (List.mem_singleton_self _) rfl
    have ht1_out : ∀ w, w ≠ co → t1.basis w = s1.basis w := fun w hw => by
      simp [t1, flipState, writeBit_ne _ hw]
    have ht1_cs0 : AllZero cs t1.basis := fun w hw =>
      (ht1_out w (fun he => hco_not_ABcs (by rw [← he]; simp [hw]))).trans (hs1_cs0 w hw)
    have ht1_A : regValue A t1.basis = regValue A s.basis :=
      (regValue_congr A _ _ (fun w hw => ht1_out w (fun he => hco_not_ABcs (by rw [← he]; simp [hw])))).trans hs1_A
    have ht1_B : regValue B t1.basis = regValue B s1.basis :=
      regValue_congr B _ _ (fun w hw => ht1_out w (fun he => hco_not_ABcs (by rw [← he]; simp [hw])))
    have hrun_eq : run (addGidney A B cs none (some co)) m2 s1 =
        flipState co (run (addGidney A B cs none (some co)) m2 t1) := by
      have := run_flip_onlyTarget co (addGidney A B cs none (some co)) hot m2 t1
      rwa [flipState_inv co s1] at this
    rw [hrun_eq]
    obtain ⟨hp2, hval2, hout2⟩ := addGidney_spec A B cs none (some co) hnd' hBne hAB hcs t1 m2 ht1_cs0
      (fun c hc => by injection hc with hc; subst hc; exact ht1_co)
    dsimp only at hval2
    rw [ht1_A, ht1_B] at hval2
    simp only [hco1, b2n, ↓reduceIte, Nat.mul_one, Nat.add_zero] at hval1
    have hco2 : (run (addGidney A B cs none (some co)) m2 t1).basis co = true := by
      cases h : (run (addGidney A B cs none (some co)) m2 t1).basis co
      · simp [h, b2n] at hval2; have := regValue_lt B (run (addGidney A B cs none (some co)) m2 t1).basis; omega
      · rfl
    have hB2 : regValue B (run (addGidney A B cs none (some co)) m2 t1).basis = regValue B s.basis := by
      simp [hco2, b2n] at hval2; omega
    apply state_ext
    · exact hp2.trans hp1
    · intro w
      by_cases hwc : w = co
      · subst hwc; simp [flipState, writeBit_self, hco2, hco0]
      · simp only [flipState, writeBit_ne _ hwc]
        by_cases hw : w ∈ B
        · exact regValue_inj B _ _ hB2 w hw
        · rw [hout2 w (by simp [hw, hwc]), ht1_out w hwc, hout1 w (by simp [hw, hwc])]

/-! ## Section 2: `k2HeldV3Make` / `k2HeldV3Clear` Construction and Counts -/

def k2PoolNeed (h : Nat) : Nat :=
  max (max ((3 * h + 1) + max (h - 2) (triCarryNeed (h - 1)))
           ((4 * h - 1) + max (h - 3) (triCarryNeed (h - 2))))
      (6 * h - 2)

def k2Step3Make (h : Nat) (a b dst pool : List Wire) : Program :=
  let t := pool.take (h + 1)
  let p3 := pool.drop (h + 1)
  let tmp3 := p3.take (2 * h)
  let p3a := p3.drop (2 * h)
  addOutOfPlace a b t ++
  ptriNoTopFullHeldMake t tmp3 p3a ++
  copyReg tmp3 ((dst.drop (h + 1)).take (2 * h)) ++
  ptriNoTopFullHeldClear t tmp3 p3a ++
  uncomputeAddOop0T a b t

def k2Step1BodyMake (h : Nat) (tmp1 dst p1Body : List Wire) : Program :=
  let one1 := p1Body.headD 0
  let one2 := (p1Body.drop 1).headD 0
  let cs1 := (p1Body.drop 2).take (2 * h - 1)
  let dMid := (dst.drop (h + 1)).take (2 * h)
  let d3h1 := (dst.drop (3 * h + 1)).headD 0
  let d3h2 := (dst.drop (3 * h + 2)).headD 0
  copyReg (tmp1.take h) ((dst.drop 1).take h) ++
  [.X one1, .X one2] ++
  addGidney (tmp1.drop h ++ [one1, one2]) dMid cs1 none none ++
  [.X one1, .X one2] ++
  subGidney tmp1 dMid cs1 none (some d3h1) ++
  [.CX d3h1 d3h2]

def k2Step1BodyClear (h : Nat) (tmp1 dst p1Body : List Wire) : Program :=
  let one1 := p1Body.headD 0
  let one2 := (p1Body.drop 1).headD 0
  let cs1 := (p1Body.drop 2).take (2 * h - 1)
  let dMid := (dst.drop (h + 1)).take (2 * h)
  let d3h1 := (dst.drop (3 * h + 1)).headD 0
  let d3h2 := (dst.drop (3 * h + 2)).headD 0
  [.CX d3h1 d3h2] ++
  addGidney tmp1 dMid cs1 none (some d3h1) ++
  [.X one1, .X one2] ++
  subGidney (tmp1.drop h ++ [one1, one2]) dMid cs1 none none ++
  [.X one1, .X one2] ++
  copyReg (tmp1.take h) ((dst.drop 1).take h)

def k2Step1Make (h : Nat) (a dst pool : List Wire) : Program :=
  let tmp1 := pool.take (2 * h - 2)
  let p1 := pool.drop (2 * h - 2)
  let nH1 := max (h - 3) (triCarryNeed (h - 1))
  let p1Held := p1.take nH1
  let p1Body := p1.drop nH1 ++ (dst.headD 0 :: dst.drop (3 * h + 3))
  prawNoTopFullHeldMake a tmp1 p1Held ++
  k2Step1BodyMake h tmp1 dst p1Body ++
  prawNoTopFullHeldClear a tmp1 p1Held

def k2Step1Clear (h : Nat) (a dst pool : List Wire) : Program :=
  let tmp1 := pool.take (2 * h - 2)
  let p1 := pool.drop (2 * h - 2)
  let nH1 := max (h - 3) (triCarryNeed (h - 1))
  let p1Held := p1.take nH1
  let p1Body := p1.drop nH1 ++ (dst.headD 0 :: dst.drop (3 * h + 3))
  prawNoTopFullHeldMake a tmp1 p1Held ++
  k2Step1BodyClear h tmp1 dst p1Body ++
  prawNoTopFullHeldClear a tmp1 p1Held

def k2Step2BodyMake (h : Nat) (tmp2 dst p2Body : List Wire) : Program :=
  let cs2a := p2Body.take (2 * h + 1)
  let cs2b := p2Body.take (2 * h - 2)
  let d3h2 := (dst.drop (3 * h + 2)).headD 0
  subGidney tmp2 ((dst.drop (h + 1)).take (2 * h + 2)) cs2a none none ++
  fanOut d3h2 (dst.drop (3 * h + 3)) ++
  addGidney tmp2 (dst.drop (2 * h + 1)) cs2b none none

def k2Step2BodyClear (h : Nat) (tmp2 dst p2Body : List Wire) : Program :=
  let cs2a := p2Body.take (2 * h + 1)
  let cs2b := p2Body.take (2 * h - 2)
  let d3h2 := (dst.drop (3 * h + 2)).headD 0
  subGidney tmp2 (dst.drop (2 * h + 1)) cs2b none none ++
  fanOut d3h2 (dst.drop (3 * h + 3)) ++
  addGidney tmp2 ((dst.drop (h + 1)).take (2 * h + 2)) cs2a none none

def k2Step2Make (h : Nat) (b dst pool : List Wire) : Program :=
  let tmp2 := pool.take (2 * h - 2)
  let p2 := pool.drop (2 * h - 2)
  let nH2 := max (h - 3) (triCarryNeed (h - 2))
  let p2Held := p2.take nH2
  let p2Body := p2.drop nH2
  ptriNoTopFullHeldMake b tmp2 p2Held ++
  k2Step2BodyMake h tmp2 dst p2Body ++
  ptriNoTopFullHeldClear b tmp2 p2Held

def k2Step2Clear (h : Nat) (b dst pool : List Wire) : Program :=
  let tmp2 := pool.take (2 * h - 2)
  let p2 := pool.drop (2 * h - 2)
  let nH2 := max (h - 3) (triCarryNeed (h - 2))
  let p2Held := p2.take nH2
  let p2Body := p2.drop nH2
  ptriNoTopFullHeldMake b tmp2 p2Held ++
  k2Step2BodyClear h tmp2 dst p2Body ++
  ptriNoTopFullHeldClear b tmp2 p2Held

def k2Step4Make (h : Nat) (a b dst pool : List Wire) : Program :=
  let a1 := pool.take h
  let a2 := (pool.drop h).take h
  let cs4 := (pool.drop (2 * h)).take (4 * h - 2)
  let src := a.tail ++ a1 ++ a2 ++ b
  [.CX (a.headD 0) (dst.headD 0)] ++
  copyReg a a1 ++ copyReg a a2 ++
  notReg a ++
  addGidney src dst.tail cs4 (some (a.headD 0)) none ++
  notReg a ++
  copyReg a a2 ++ copyReg a a1 ++
  [.X ((dst.drop (4 * h - 1)).headD 0)]

def k2Step4Clear (h : Nat) (a b dst pool : List Wire) : Program :=
  let a1 := pool.take h
  let a2 := (pool.drop h).take h
  let cs4 := (pool.drop (2 * h)).take (4 * h - 2)
  let src := a.tail ++ a1 ++ a2 ++ b
  [.X ((dst.drop (4 * h - 1)).headD 0)] ++
  copyReg a a1 ++ copyReg a a2 ++
  notReg a ++
  subGidney src dst.tail cs4 (some (a.headD 0)) none ++
  notReg a ++
  copyReg a a2 ++ copyReg a a1 ++
  [.CX (a.headD 0) (dst.headD 0)]

def k2HeldV3Make (xs dst pool : List Wire) : Program :=
  let h := xs.length / 2
  let a := xs.take h
  let b := xs.drop h
  k2Step3Make h a b dst pool ++
  k2Step1Make h a dst pool ++
  k2Step2Make h b dst pool ++
  k2Step4Make h a b dst pool

def k2HeldV3Clear (xs dst pool : List Wire) : Program :=
  let h := xs.length / 2
  let a := xs.take h
  let b := xs.drop h
  k2Step4Clear h a b dst pool ++
  k2Step2Clear h b dst pool ++
  k2Step1Clear h a dst pool ++
  k2Step3Make h a b dst pool

/-! ### Exact Closed-Form Counts for `k2HeldV3Make` and `k2HeldV3Clear` -/

def ptriMakeCnt (k : Nat) : Counts :=
  Counts.add
    (Counts.add ⟨0, 0, 3 * (k - 1)⟩
      (Counts.add (Counts.add ⟨0, 0, 2 * (k - 2)⟩ (addGidneyCnt (k - 2) (k - 2) true true))
        ⟨0, 0, 2 * (k - 1)⟩))
    ⟨triTofNeed (k - 2), 0, 10 * triTofNeed (k - 2) + 2 * (k - 3)⟩

def ptriClearCnt (k : Nat) : Counts :=
  Counts.add
    (Counts.add ⟨0, triTofNeed (k - 2), 10 * triTofNeed (k - 2) + 2 * (k - 3)⟩
      (if k - 2 = 1 then ⟨0, 1, 10⟩ else ⟨0, k - 2, 17 * (k - 2) - 5⟩))
    ⟨0, 0, 3 * (k - 1)⟩

def prawMakeCnt (k : Nat) : Counts :=
  Counts.add ⟨k - 2, k - 3, 7 * (k - 1) - 5⟩
    ⟨triTofNeed (k - 1), 0, 10 * triTofNeed (k - 1) + 2 * (k - 2)⟩

def prawClearCnt (k : Nat) : Counts :=
  Counts.add ⟨0, triTofNeed (k - 1), 10 * triTofNeed (k - 1) + 2 * (k - 2)⟩
    ⟨0, k - 2, 7 * (k - 1)⟩

def subGidneyCnt (aLen bLen : Nat) (hasCin hasCout : Bool) : Counts :=
  Counts.add ⟨0, 0, 2 * bLen⟩ (addGidneyCnt aLen bLen hasCin hasCout)

def k2Step3Cnt (h : Nat) : Counts :=
  Counts.add (Counts.add (Counts.add (Counts.add
    ⟨h, 0, 8 * h - 5⟩ (ptriMakeCnt (h + 1))) ⟨0, 0, 2 * h⟩) (ptriClearCnt (h + 1))) ⟨0, h, 6 * h - 2⟩

def k2Step1MakeCnt (h : Nat) : Counts :=
  let body := Counts.add (Counts.add (Counts.add (Counts.add (Counts.add
    ⟨0, 0, h⟩ ⟨0, 0, 2⟩) (addGidneyCnt h (2 * h) false false)) ⟨0, 0, 2⟩)
    (subGidneyCnt (2 * h - 2) (2 * h) false true)) ⟨0, 0, 1⟩
  Counts.add (Counts.add (prawMakeCnt h) body) (prawClearCnt h)

def k2Step1ClearCnt (h : Nat) : Counts :=
  let body := Counts.add (Counts.add (Counts.add (Counts.add (Counts.add
    ⟨0, 0, 1⟩ (addGidneyCnt (2 * h - 2) (2 * h) false true)) ⟨0, 0, 2⟩)
    (subGidneyCnt h (2 * h) false false)) ⟨0, 0, 2⟩) ⟨0, 0, h⟩
  Counts.add (Counts.add (prawMakeCnt h) body) (prawClearCnt h)

def k2Step2MakeCnt (h : Nat) : Counts :=
  let body := Counts.add (Counts.add
    (subGidneyCnt (2 * h - 2) (2 * h + 2) false false) ⟨0, 0, h - 3⟩)
    (addGidneyCnt (2 * h - 2) (2 * h - 1) false false)
  Counts.add (Counts.add (ptriMakeCnt h) body) (ptriClearCnt h)

def k2Step2ClearCnt (h : Nat) : Counts :=
  let body := Counts.add (Counts.add
    (subGidneyCnt (2 * h - 2) (2 * h - 1) false false) ⟨0, 0, h - 3⟩)
    (addGidneyCnt (2 * h - 2) (2 * h + 2) false false)
  Counts.add (Counts.add (ptriMakeCnt h) body) (ptriClearCnt h)

def k2Step4MakeCnt (h : Nat) : Counts :=
  Counts.add (Counts.add (Counts.add (Counts.add (Counts.add (Counts.add (Counts.add (Counts.add
    ⟨0, 0, 1⟩ ⟨0, 0, h⟩) ⟨0, 0, h⟩) ⟨0, 0, h⟩)
    (addGidneyCnt (4 * h - 1) (4 * h - 1) true false)) ⟨0, 0, h⟩) ⟨0, 0, h⟩) ⟨0, 0, h⟩) ⟨0, 0, 1⟩

def k2Step4ClearCnt (h : Nat) : Counts :=
  Counts.add (Counts.add (Counts.add (Counts.add (Counts.add (Counts.add (Counts.add (Counts.add
    ⟨0, 0, 1⟩ ⟨0, 0, h⟩) ⟨0, 0, h⟩) ⟨0, 0, h⟩)
    (subGidneyCnt (4 * h - 1) (4 * h - 1) true false)) ⟨0, 0, h⟩) ⟨0, 0, h⟩) ⟨0, 0, h⟩) ⟨0, 0, 1⟩

def k2HeldV3MakeCnt (h : Nat) : Counts :=
  Counts.add (Counts.add (Counts.add (k2Step3Cnt h) (k2Step1MakeCnt h)) (k2Step2MakeCnt h)) (k2Step4MakeCnt h)

def k2HeldV3ClearCnt (h : Nat) : Counts :=
  Counts.add (Counts.add (Counts.add (k2Step4ClearCnt h) (k2Step2ClearCnt h)) (k2Step1ClearCnt h)) (k2Step3Cnt h)

theorem k2HeldV3Make_counts (h : Nat) (xs dst pool : List Wire)
    (hh : 3 ≤ h) (hxs : xs.length = 2 * h) (hdst : dst.length = 4 * h)
    (hpool : k2PoolNeed h ≤ pool.length) :
    progCounts (k2HeldV3Make xs dst pool) = k2HeldV3MakeCnt h := by
  have hh_eq : xs.length / 2 = h := by omega
  have ha_len : (xs.take h).length = h := by simp [hxs]; omega
  have hb_len : (xs.drop h).length = h := by simp [hxs]; omega
  have hp_s3 : (3 * h + 1) + max (h - 2) (triCarryNeed (h - 1)) ≤ pool.length := by
    unfold k2PoolNeed at hpool; omega
  have hp_s2 : (4 * h - 1) + max (h - 3) (triCarryNeed (h - 2)) ≤ pool.length := by
    unfold k2PoolNeed at hpool; omega
  have hp_s4 : 6 * h - 2 ≤ pool.length := by unfold k2PoolNeed at hpool; omega
  have htri_le : triCarryNeed (h - 2) ≤ triCarryNeed (h - 1) := by
    unfold triCarryNeed
    exact Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
  rw [k2HeldV3Make, hh_eq]
  simp only [progCounts_append]
  have hs3 : progCounts (k2Step3Make h (xs.take h) (xs.drop h) dst pool) = k2Step3Cnt h := by
    rw [k2Step3Make]
    simp only [progCounts_append]
    have ht3_len : (pool.take (h + 1)).length = h + 1 := by simp; omega
    have hdst3_len : ((pool.drop (h + 1)).take (2 * h)).length = 2 * h := by simp; omega
    have hp3_len : max (h - 2) (triCarryNeed (h - 1)) ≤ ((pool.drop (h + 1)).drop (2 * h)).length := by simp; omega
    rw [addOutOfPlace_counts _ _ _ (by rw [ha_len, hb_len]) (by rw [ha_len, ht3_len]) (by intro e; rw [e] at ha_len; simp at ha_len; omega),
        ptriNoTopFullHeldMake_counts _ _ _ (by rw [ht3_len]; omega) (by rw [ht3_len, hdst3_len]; omega)
          (by rw [ht3_len]; simpa only [Nat.add_sub_cancel] using hp3_len),
        copyReg_counts _ _ (by rw [hdst3_len]; simp [hdst]; omega),
        ptriNoTopFullHeldClear_counts _ _ _ (by rw [ht3_len]; omega) (by rw [ht3_len, hdst3_len]; omega)
          (by rw [ht3_len, show h + 1 - 2 = h - 1 by omega]; exact le_trans (le_max_right _ _) hp3_len),
        uncomputeAddOop0T_counts _ _ _ (by rw [ha_len, hb_len]) (by rw [ha_len, ht3_len]) (by intro e; rw [e] at ha_len; simp at ha_len; omega)]
    simp only [ha_len, ht3_len, hdst3_len, Nat.add_sub_cancel, k2Step3Cnt, ptriMakeCnt, ptriClearCnt]
  have hs1 : progCounts (k2Step1Make h (xs.take h) dst pool) = k2Step1MakeCnt h := by
    rw [k2Step1Make, k2Step1BodyMake]
    simp only [progCounts_append]
    have htmp1_len : (pool.take (2 * h - 2)).length = 2 * h - 2 := by simp; omega
    have hph1_len : ((pool.drop (2 * h - 2)).take (max (h - 3) (triCarryNeed (h - 1)))).length =
        max (h - 3) (triCarryNeed (h - 1)) := by simp; omega
    have hdMid_len : ((dst.drop (h + 1)).take (2 * h)).length = 2 * h := by simp [hdst]; omega
    have hcs1_len : ((((pool.drop (2 * h - 2)).drop (max (h - 3) (triCarryNeed (h - 1))) ++
        (dst.headD 0 :: dst.drop (3 * h + 3))).drop 2).take (2 * h - 1)).length =
        2 * h - 1 := by simp [hdst]; omega
    rw [prawNoTopFullHeldMake_counts _ _ _ (by rw [ha_len]; omega) (by rw [ha_len, htmp1_len]) (by rw [ha_len, hph1_len]),
        copyReg_counts _ _ (by simp [htmp1_len, hdst]; omega),
        addGidney_counts _ _ _ none none (by rw [hdMid_len, hcs1_len]),
        subGidney_counts _ _ _ none (some _) (by rw [hdMid_len, hcs1_len]),
        prawNoTopFullHeldClear_counts _ _ _ (by rw [ha_len]; omega) (by rw [ha_len, htmp1_len])
          (by rw [ha_len, hph1_len]; omega)]
    have hx2 : progCounts [.X (((pool.drop (2 * h - 2)).drop (max (h - 3) (triCarryNeed (h - 1))) ++
          (dst.headD 0 :: dst.drop (3 * h + 3))).headD 0),
        .X ((((pool.drop (2 * h - 2)).drop (max (h - 3) (triCarryNeed (h - 1))) ++
          (dst.headD 0 :: dst.drop (3 * h + 3))).drop 1).headD 0)] = ⟨0, 0, 2⟩ := rfl
    have hcx1 : progCounts [.CX ((dst.drop (3 * h + 1)).headD 0) ((dst.drop (3 * h + 2)).headD 0)] = ⟨0, 0, 1⟩ := rfl
    rw [hx2, hcx1]
    simp only [ha_len, htmp1_len, hdMid_len, List.length_append, List.length_drop, List.length_take,
      List.length_cons, List.length_nil, Option.isSome_none, Option.isSome_some,
      Nat.min_eq_left (show h ≤ 2 * h - 2 by omega),
      show 2 * h - 2 - h + (0 + 1 + 1) = h by omega,
      k2Step1MakeCnt, prawMakeCnt, prawClearCnt, subGidneyCnt]
  have hs2 : progCounts (k2Step2Make h (xs.drop h) dst pool) = k2Step2MakeCnt h := by
    rw [k2Step2Make, k2Step2BodyMake]
    simp only [progCounts_append]
    have htmp2_len : (pool.take (2 * h - 2)).length = 2 * h - 2 := by simp; omega
    have hph2_len : ((pool.drop (2 * h - 2)).take (max (h - 3) (triCarryNeed (h - 2)))).length =
        max (h - 3) (triCarryNeed (h - 2)) := by simp; omega
    have hd2a_len : ((dst.drop (h + 1)).take (2 * h + 2)).length = 2 * h + 2 := by simp [hdst]; omega
    have hd2b_len : (dst.drop (2 * h + 1)).length = 2 * h - 1 := by simp [hdst]; omega
    have hcs2a_len : (((pool.drop (2 * h - 2)).drop (max (h - 3) (triCarryNeed (h - 2)))).take (2 * h + 1)).length =
        2 * h + 1 := by simp; omega
    have hcs2b_len : (((pool.drop (2 * h - 2)).drop (max (h - 3) (triCarryNeed (h - 2)))).take (2 * h - 2)).length =
        2 * h - 2 := by simp; omega
    rw [ptriNoTopFullHeldMake_counts _ _ _ (by rw [hb_len]; omega) (by rw [hb_len, htmp2_len]) (by rw [hb_len, hph2_len]),
        subGidney_counts _ _ _ none none (by rw [hd2a_len, hcs2a_len]; omega),
        fanOut_counts,
        addGidney_counts _ _ _ none none (by rw [hd2b_len, hcs2b_len]; omega),
        ptriNoTopFullHeldClear_counts _ _ _ (by rw [hb_len]; omega) (by rw [hb_len, htmp2_len])
          (by rw [hb_len, hph2_len]; omega)]
    simp only [hb_len, htmp2_len, hd2a_len, hd2b_len, List.length_drop, hdst,
      show 4 * h - (3 * h + 3) = h - 3 by omega,
      Option.isSome_none, k2Step2MakeCnt, ptriMakeCnt, ptriClearCnt, subGidneyCnt]
  have hs4 : progCounts (k2Step4Make h (xs.take h) (xs.drop h) dst pool) = k2Step4MakeCnt h := by
    rw [k2Step4Make]
    simp only [progCounts_append]
    have ha1_len : (pool.take h).length = h := by simp; omega
    have ha2_len : ((pool.drop h).take h).length = h := by simp; omega
    have hcs4_len : ((pool.drop (2 * h)).take (4 * h - 2)).length = 4 * h - 2 := by simp; omega
    have hsrc_len : ((xs.take h).tail ++ pool.take h ++ (pool.drop h).take h ++ xs.drop h).length = 4 * h - 1 := by
      simp [ha_len, hb_len, ha1_len, ha2_len]; omega
    have hdt_len : dst.tail.length = 4 * h - 1 := by simp [hdst]
    have hcx0 : progCounts [.CX ((xs.take h).headD 0) (dst.headD 0)] = ⟨0, 0, 1⟩ := rfl
    have hxtop : progCounts [.X ((dst.drop (4 * h - 1)).headD 0)] = ⟨0, 0, 1⟩ := rfl
    rw [hcx0, copyReg_counts _ _ (by rw [ha_len, ha1_len]), copyReg_counts _ _ (by rw [ha_len, ha2_len]),
        notReg_counts, addGidney_counts _ _ _ (some _) none (by rw [hdt_len, hcs4_len]; omega),
        hxtop]
    simp only [ha_len, hsrc_len, hdt_len, Option.isSome_some, Option.isSome_none, k2Step4MakeCnt]
  rw [hs3, hs1, hs2, hs4, k2HeldV3MakeCnt]

theorem k2HeldV3Clear_counts (h : Nat) (xs dst pool : List Wire)
    (hh : 3 ≤ h) (hxs : xs.length = 2 * h) (hdst : dst.length = 4 * h)
    (hpool : k2PoolNeed h ≤ pool.length) :
    progCounts (k2HeldV3Clear xs dst pool) = k2HeldV3ClearCnt h := by
  have hh_eq : xs.length / 2 = h := by omega
  have ha_len : (xs.take h).length = h := by simp [hxs]; omega
  have hb_len : (xs.drop h).length = h := by simp [hxs]; omega
  have hp_s3 : (3 * h + 1) + max (h - 2) (triCarryNeed (h - 1)) ≤ pool.length := by
    unfold k2PoolNeed at hpool; omega
  have hp_s2 : (4 * h - 1) + max (h - 3) (triCarryNeed (h - 2)) ≤ pool.length := by
    unfold k2PoolNeed at hpool; omega
  have hp_s4 : 6 * h - 2 ≤ pool.length := by unfold k2PoolNeed at hpool; omega
  have htri_le : triCarryNeed (h - 2) ≤ triCarryNeed (h - 1) := by
    unfold triCarryNeed
    exact Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
  rw [k2HeldV3Clear, hh_eq]
  simp only [progCounts_append]
  have hs3 : progCounts (k2Step3Make h (xs.take h) (xs.drop h) dst pool) = k2Step3Cnt h := by
    rw [k2Step3Make]; simp only [progCounts_append]
    have ht3_len : (pool.take (h + 1)).length = h + 1 := by simp; omega
    have hdst3_len : ((pool.drop (h + 1)).take (2 * h)).length = 2 * h := by simp; omega
    have hp3_len : max (h - 2) (triCarryNeed (h - 1)) ≤ ((pool.drop (h + 1)).drop (2 * h)).length := by simp; omega
    rw [addOutOfPlace_counts _ _ _ (by rw [ha_len, hb_len]) (by rw [ha_len, ht3_len]) (by intro e; rw [e] at ha_len; simp at ha_len; omega),
        ptriNoTopFullHeldMake_counts _ _ _ (by rw [ht3_len]; omega) (by rw [ht3_len, hdst3_len]; omega)
          (by rw [ht3_len]; simpa only [Nat.add_sub_cancel] using hp3_len),
        copyReg_counts _ _ (by rw [hdst3_len]; simp [hdst]; omega),
        ptriNoTopFullHeldClear_counts _ _ _ (by rw [ht3_len]; omega) (by rw [ht3_len, hdst3_len]; omega)
          (by rw [ht3_len, show h + 1 - 2 = h - 1 by omega]; exact le_trans (le_max_right _ _) hp3_len),
        uncomputeAddOop0T_counts _ _ _ (by rw [ha_len, hb_len]) (by rw [ha_len, ht3_len]) (by intro e; rw [e] at ha_len; simp at ha_len; omega)]
    simp only [ha_len, ht3_len, hdst3_len, Nat.add_sub_cancel, k2Step3Cnt, ptriMakeCnt, ptriClearCnt]
  have hs1 : progCounts (k2Step1Clear h (xs.take h) dst pool) = k2Step1ClearCnt h := by
    rw [k2Step1Clear, k2Step1BodyClear]; simp only [progCounts_append]
    have htmp1_len : (pool.take (2 * h - 2)).length = 2 * h - 2 := by simp; omega
    have hph1_len : ((pool.drop (2 * h - 2)).take (max (h - 3) (triCarryNeed (h - 1)))).length =
        max (h - 3) (triCarryNeed (h - 1)) := by simp; omega
    have hdMid_len : ((dst.drop (h + 1)).take (2 * h)).length = 2 * h := by simp [hdst]; omega
    have hcs1_len : ((((pool.drop (2 * h - 2)).drop (max (h - 3) (triCarryNeed (h - 1))) ++
        (dst.headD 0 :: dst.drop (3 * h + 3))).drop 2).take (2 * h - 1)).length =
        2 * h - 1 := by simp [hdst]; omega
    rw [prawNoTopFullHeldMake_counts _ _ _ (by rw [ha_len]; omega) (by rw [ha_len, htmp1_len]) (by rw [ha_len, hph1_len]),
        addGidney_counts _ _ _ none (some _) (by rw [hdMid_len, hcs1_len]),
        subGidney_counts _ _ _ none none (by rw [hdMid_len, hcs1_len]),
        copyReg_counts _ _ (by simp [htmp1_len, hdst]; omega),
        prawNoTopFullHeldClear_counts _ _ _ (by rw [ha_len]; omega) (by rw [ha_len, htmp1_len])
          (by rw [ha_len, hph1_len]; omega)]
    have hx2 : progCounts [.X (((pool.drop (2 * h - 2)).drop (max (h - 3) (triCarryNeed (h - 1))) ++
          (dst.headD 0 :: dst.drop (3 * h + 3))).headD 0),
        .X ((((pool.drop (2 * h - 2)).drop (max (h - 3) (triCarryNeed (h - 1))) ++
          (dst.headD 0 :: dst.drop (3 * h + 3))).drop 1).headD 0)] = ⟨0, 0, 2⟩ := rfl
    have hcx1 : progCounts [.CX ((dst.drop (3 * h + 1)).headD 0) ((dst.drop (3 * h + 2)).headD 0)] = ⟨0, 0, 1⟩ := rfl
    rw [hx2, hcx1]
    simp only [ha_len, htmp1_len, hdMid_len, List.length_append, List.length_drop, List.length_take,
      List.length_cons, List.length_nil, Option.isSome_none, Option.isSome_some,
      Nat.min_eq_left (show h ≤ 2 * h - 2 by omega),
      show 2 * h - 2 - h + (0 + 1 + 1) = h by omega,
      k2Step1ClearCnt, prawMakeCnt, prawClearCnt, subGidneyCnt]
  have hs2 : progCounts (k2Step2Clear h (xs.drop h) dst pool) = k2Step2ClearCnt h := by
    rw [k2Step2Clear, k2Step2BodyClear]; simp only [progCounts_append]
    have htmp2_len : (pool.take (2 * h - 2)).length = 2 * h - 2 := by simp; omega
    have hph2_len : ((pool.drop (2 * h - 2)).take (max (h - 3) (triCarryNeed (h - 2)))).length =
        max (h - 3) (triCarryNeed (h - 2)) := by simp; omega
    have hd2a_len : ((dst.drop (h + 1)).take (2 * h + 2)).length = 2 * h + 2 := by simp [hdst]; omega
    have hd2b_len : (dst.drop (2 * h + 1)).length = 2 * h - 1 := by simp [hdst]; omega
    have hcs2a_len : (((pool.drop (2 * h - 2)).drop (max (h - 3) (triCarryNeed (h - 2)))).take (2 * h + 1)).length =
        2 * h + 1 := by simp; omega
    have hcs2b_len : (((pool.drop (2 * h - 2)).drop (max (h - 3) (triCarryNeed (h - 2)))).take (2 * h - 2)).length =
        2 * h - 2 := by simp; omega
    rw [ptriNoTopFullHeldMake_counts _ _ _ (by rw [hb_len]; omega) (by rw [hb_len, htmp2_len]) (by rw [hb_len, hph2_len]),
        subGidney_counts _ _ _ none none (by rw [hd2b_len, hcs2b_len]; omega),
        fanOut_counts,
        addGidney_counts _ _ _ none none (by rw [hd2a_len, hcs2a_len]; omega),
        ptriNoTopFullHeldClear_counts _ _ _ (by rw [hb_len]; omega) (by rw [hb_len, htmp2_len])
          (by rw [hb_len, hph2_len]; omega)]
    simp only [hb_len, htmp2_len, hd2a_len, hd2b_len, List.length_drop, hdst,
      show 4 * h - (3 * h + 3) = h - 3 by omega,
      Option.isSome_none, k2Step2ClearCnt, ptriMakeCnt, ptriClearCnt, subGidneyCnt]
  have hs4 : progCounts (k2Step4Clear h (xs.take h) (xs.drop h) dst pool) = k2Step4ClearCnt h := by
    rw [k2Step4Clear]; simp only [progCounts_append]
    have ha1_len : (pool.take h).length = h := by simp; omega
    have ha2_len : ((pool.drop h).take h).length = h := by simp; omega
    have hcs4_len : ((pool.drop (2 * h)).take (4 * h - 2)).length = 4 * h - 2 := by simp; omega
    have hsrc_len : ((xs.take h).tail ++ pool.take h ++ (pool.drop h).take h ++ xs.drop h).length = 4 * h - 1 := by
      simp [ha_len, hb_len, ha1_len, ha2_len]; omega
    have hdt_len : dst.tail.length = 4 * h - 1 := by simp [hdst]
    have hcx0 : progCounts [.CX ((xs.take h).headD 0) (dst.headD 0)] = ⟨0, 0, 1⟩ := rfl
    have hxtop : progCounts [.X ((dst.drop (4 * h - 1)).headD 0)] = ⟨0, 0, 1⟩ := rfl
    rw [hxtop, copyReg_counts _ _ (by rw [ha_len, ha1_len]), copyReg_counts _ _ (by rw [ha_len, ha2_len]),
        notReg_counts, subGidney_counts _ _ _ (some _) none (by rw [hdt_len, hcs4_len]; omega),
        hcx0]
    simp only [ha_len, hsrc_len, hdt_len, Option.isSome_some, Option.isSome_none, k2Step4ClearCnt, subGidneyCnt]
  rw [hs4, hs2, hs1, hs3, k2HeldV3ClearCnt]

/-! ### Exact Concrete Count Checks (`h = 34, 33, 32`) -/

theorem k2_R5_make_cnt : k2HeldV3MakeCnt 34 = ⟨2087, 2180, 39160⟩ := by decide
theorem k2_R5_clear_cnt : k2HeldV3ClearCnt 34 = ⟨2087, 2180, 39424⟩ := by decide
theorem k2_R1_make_cnt : k2HeldV3MakeCnt 33 = ⟨1976, 2066, 37014⟩ := by decide
theorem k2_R1_clear_cnt : k2HeldV3ClearCnt 33 = ⟨1976, 2066, 37270⟩ := by decide
theorem k2_R6_make_cnt : k2HeldV3MakeCnt 32 = ⟨1868, 1955, 34928⟩ := by decide
theorem k2_R6_clear_cnt : k2HeldV3ClearCnt 32 = ⟨1868, 1955, 35176⟩ := by decide

/-! ## Section 3: Wires and GatePhysicality of `k2HeldV3Make` / `k2HeldV3Clear` -/

private theorem headD_drop_mem (l : List Wire) (n : Nat) (h : n < l.length) :
    (l.drop n).headD 0 ∈ l := by
  have hne : l.drop n ≠ [] := by intro e; have := congrArg List.length e; simp at this; omega
  cases hd : l.drop n with
  | nil => exact absurd hd hne
  | cons x xs' => simp only [List.headD_cons]; exact List.mem_of_mem_drop (hd ▸ List.mem_cons_self)

private theorem sublist_drop_take_pair {α : Type*} (l : List α) (n : Nat) :
    (l.take n ++ l.drop n).Sublist l := by
  rw [List.take_append_drop]

theorem k2HeldV3Make_wires (h : Nat) (xs dst pool : List Wire)
    (hh : 3 ≤ h) (hxs : xs.length = 2 * h) (hdst : dst.length = 4 * h)
    (hpool : k2PoolNeed h ≤ pool.length) :
    wires (k2HeldV3Make xs dst pool) ⊆ (xs ++ dst ++ pool).toFinset := by
  have hh_eq : xs.length / 2 = h := by omega
  have hp_s3 : (3 * h + 1) + max (h - 2) (triCarryNeed (h - 1)) ≤ pool.length := by
    unfold k2PoolNeed at hpool; omega
  have hp_s2 : (4 * h - 1) + max (h - 3) (triCarryNeed (h - 2)) ≤ pool.length := by
    unfold k2PoolNeed at hpool; omega
  have hp_s4 : 6 * h - 2 ≤ pool.length := by unfold k2PoolNeed at hpool; omega
  have htri_le : triCarryNeed (h - 2) ≤ triCarryNeed (h - 1) := by
    unfold triCarryNeed; exact Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
  have ha_sub : ∀ u ∈ xs.take h, u ∈ xs := fun _ hu => List.mem_of_mem_take hu
  have hb_sub : ∀ u ∈ xs.drop h, u ∈ xs := fun _ hu => List.mem_of_mem_drop hu
  rw [k2HeldV3Make, hh_eq]
  intro u hu
  simp only [wires_append, Finset.mem_union] at hu
  simp only [List.mem_toFinset, List.mem_append]
  rcases hu with ((h3 | h1) | h2) | h4
  · simp only [k2Step3Make, wires_append, Finset.mem_union] at h3
    rcases h3 with (((h3a | h3b) | h3c) | h3d) | h3e
    · have hm := addOutOfPlace_wires _ _ _ h3a
      simp only [List.mem_toFinset, List.mem_append] at hm
      rcases hm with (hx | hx) | hp
      · left; left; exact ha_sub _ hx
      · left; left; exact hb_sub _ hx
      · right; exact List.mem_of_mem_take hp
    · have hm := ptriNoTopFullHeldMake_wires _ _ _ (by simp; omega) (by simp; omega) h3b
      simp only [List.mem_toFinset, List.mem_append] at hm
      rcases hm with (ht | ht2) | hp
      · right; exact List.mem_of_mem_take ht
      · right; exact List.mem_of_mem_drop (List.mem_of_mem_take ht2)
      · right; exact List.mem_of_mem_drop (List.mem_of_mem_drop hp)
    · have hm := copyReg_wires _ _ (by simp [hdst]; omega) h3c
      simp only [List.mem_toFinset, List.mem_append] at hm
      rcases hm with ht | hd
      · right; exact List.mem_of_mem_drop (List.mem_of_mem_take ht)
      · left; right; exact List.mem_of_mem_drop (List.mem_of_mem_take hd)
    · have hm := ptriNoTopFullHeldClear_wires _ _ _ (by simp; omega) (by simp; omega) h3d
      simp only [List.mem_toFinset, List.mem_append] at hm
      rcases hm with (ht | ht2) | hp
      · right; exact List.mem_of_mem_take ht
      · right; exact List.mem_of_mem_drop (List.mem_of_mem_take ht2)
      · right; exact List.mem_of_mem_drop (List.mem_of_mem_drop hp)
    · have hm := uncomputeAddOop0T_wires _ _ _ h3e
      simp only [List.mem_toFinset, List.mem_append] at hm
      rcases hm with (hx | hx) | hp
      · left; left; exact ha_sub _ hx
      · left; left; exact hb_sub _ hx
      · right; exact List.mem_of_mem_take hp
  · simp only [k2Step1Make, k2Step1BodyMake, wires_append, Finset.mem_union] at h1
    set nH1 := max (h - 3) (triCarryNeed (h - 1))
    set p1B := (pool.drop (2 * h - 2)).drop nH1 ++ (dst.headD 0 :: dst.drop (3 * h + 3))
    have hp1B_len : 2 * h + 1 ≤ p1B.length := by simp [p1B, nH1, hdst]; omega
    have hp1B_mem : ∀ w ∈ p1B, (w ∈ xs ∨ w ∈ dst) ∨ w ∈ pool := fun w hw => by
      rcases List.mem_append.mp hw with hp | hd
      · right; exact List.mem_of_mem_drop (List.mem_of_mem_drop hp)
      · left; right
        rcases List.mem_cons.mp hd with rfl | hd'
        · exact headD_drop_mem dst 0 (by omega)
        · exact List.mem_of_mem_drop hd'
    rcases h1 with (h1m | (((((hb1 | hb2) | hb3) | hb4) | hb5) | hb6)) | h1c
    · have hm := prawNoTopFullHeldMake_wires _ _ _ (by simp [hxs]; omega) (by simp [hxs]; omega) h1m
      simp only [List.mem_toFinset, List.mem_append] at hm
      rcases hm with (hx | ht) | hp
      · left; left; exact ha_sub _ hx
      · right; exact List.mem_of_mem_take ht
      · right; exact List.mem_of_mem_drop (List.mem_of_mem_take hp)
    · have hm := copyReg_wires _ _ (by simp [hdst]; omega) hb1
      simp only [List.mem_toFinset, List.mem_append] at hm
      rcases hm with ht | hd
      · right; exact List.mem_of_mem_take (List.mem_of_mem_take ht)
      · left; right; exact List.mem_of_mem_drop (List.mem_of_mem_take hd)
    · simp only [wires, Instr.wires, Finset.union_empty, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hb2
      rcases hb2 with rfl | rfl
      · exact hp1B_mem _ (headD_drop_mem p1B 0 (by omega))
      · exact hp1B_mem _ (headD_drop_mem p1B 1 (by omega))
    · have hm := addGidney_wires _ _ _ none none hb3
      simp only [List.mem_toFinset, List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
        Option.toList_none, List.append_nil] at hm
      rcases hm with ((ht | (rfl | rfl)) | hd) | hcs
      · right; exact List.mem_of_mem_take (List.mem_of_mem_drop ht)
      · exact hp1B_mem _ (headD_drop_mem p1B 0 (by omega))
      · exact hp1B_mem _ (headD_drop_mem p1B 1 (by omega))
      · left; right; exact List.mem_of_mem_drop (List.mem_of_mem_take hd)
      · exact hp1B_mem _ (List.mem_of_mem_drop (List.mem_of_mem_take hcs))
    · simp only [wires, Instr.wires, Finset.union_empty, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hb4
      rcases hb4 with rfl | rfl
      · exact hp1B_mem _ (headD_drop_mem p1B 0 (by omega))
      · exact hp1B_mem _ (headD_drop_mem p1B 1 (by omega))
    · have hm := subGidney_wires _ _ _ none (some _) hb5
      simp only [List.mem_toFinset, List.mem_append, Option.toList_none, Option.toList_some,
        List.append_nil, List.mem_singleton] at hm
      rcases hm with ((ht | hd) | hcs) | rfl
      · right; exact List.mem_of_mem_take ht
      · left; right; exact List.mem_of_mem_drop (List.mem_of_mem_take hd)
      · exact hp1B_mem _ (List.mem_of_mem_drop (List.mem_of_mem_take hcs))
      · left; right; exact headD_drop_mem dst (3 * h + 1) (by omega)
    · simp only [wires, Instr.wires, Finset.union_empty, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hb6
      rcases hb6 with rfl | rfl
      · left; right; exact headD_drop_mem dst (3 * h + 1) (by omega)
      · left; right; exact headD_drop_mem dst (3 * h + 2) (by omega)
    · have hm := prawNoTopFullHeldClear_wires _ _ _ (by simp [hxs]; omega) (by simp [hxs]; omega) h1c
      simp only [List.mem_toFinset, List.mem_append] at hm
      rcases hm with (hx | ht) | hp
      · left; left; exact ha_sub _ hx
      · right; exact List.mem_of_mem_take ht
      · right; exact List.mem_of_mem_drop (List.mem_of_mem_take hp)
  · simp only [k2Step2Make, k2Step2BodyMake, wires_append, Finset.mem_union] at h2
    rcases h2 with (h2m | ((hb1 | hb2) | hb3)) | h2c
    · have hm := ptriNoTopFullHeldMake_wires _ _ _ (by simp [hxs]; omega) (by simp [hxs]; omega) h2m
      simp only [List.mem_toFinset, List.mem_append] at hm
      rcases hm with (hx | ht) | hp
      · left; left; exact hb_sub _ hx
      · right; exact List.mem_of_mem_take ht
      · right; exact List.mem_of_mem_drop (List.mem_of_mem_take hp)
    · have hm := subGidney_wires _ _ _ none none hb1
      simp only [List.mem_toFinset, List.mem_append, Option.toList_none, List.append_nil] at hm
      rcases hm with (ht | hd) | hcs
      · right; exact List.mem_of_mem_take ht
      · left; right; exact List.mem_of_mem_drop (List.mem_of_mem_take hd)
      · right; exact List.mem_of_mem_drop (List.mem_of_mem_drop (List.mem_of_mem_take hcs))
    · have hm := fanOut_wires _ _ hb2
      simp only [List.mem_toFinset, List.mem_cons] at hm
      rcases hm with rfl | hd
      · left; right; exact headD_drop_mem dst (3 * h + 2) (by omega)
      · left; right; exact List.mem_of_mem_drop hd
    · have hm := addGidney_wires _ _ _ none none hb3
      simp only [List.mem_toFinset, List.mem_append, Option.toList_none, List.append_nil] at hm
      rcases hm with (ht | hd) | hcs
      · right; exact List.mem_of_mem_take ht
      · left; right; exact List.mem_of_mem_drop hd
      · right; exact List.mem_of_mem_drop (List.mem_of_mem_drop (List.mem_of_mem_take hcs))
    · have hm := ptriNoTopFullHeldClear_wires _ _ _ (by simp [hxs]; omega) (by simp [hxs]; omega) h2c
      simp only [List.mem_toFinset, List.mem_append] at hm
      rcases hm with (hx | ht) | hp
      · left; left; exact hb_sub _ hx
      · right; exact List.mem_of_mem_take ht
      · right; exact List.mem_of_mem_drop (List.mem_of_mem_take hp)
  · simp only [k2Step4Make, wires_append, Finset.mem_union] at h4
    have ha0_mem : (xs.take h).headD 0 ∈ xs := ha_sub _ (headD_drop_mem (xs.take h) 0 (by simp [hxs]; omega))
    have hd0_mem : dst.headD 0 ∈ dst := headD_drop_mem dst 0 (by omega)
    rcases h4 with (((((((h4a | h4b) | h4c) | h4d) | h4e) | h4f) | h4g) | h4h) | h4i
    · simp only [wires, Instr.wires, Finset.union_empty, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h4a
      rcases h4a with rfl | rfl
      · left; left; exact ha0_mem
      · left; right; exact hd0_mem
    · have hm := copyReg_wires _ _ (by simp [hxs]; omega) h4b
      simp only [List.mem_toFinset, List.mem_append] at hm
      rcases hm with hx | hp
      · left; left; exact ha_sub _ hx
      · right; exact List.mem_of_mem_take hp
    · have hm := copyReg_wires _ _ (by simp [hxs]; omega) h4c
      simp only [List.mem_toFinset, List.mem_append] at hm
      rcases hm with hx | hp
      · left; left; exact ha_sub _ hx
      · right; exact List.mem_of_mem_drop (List.mem_of_mem_take hp)
    · rw [notReg_wires] at h4d; left; left; exact ha_sub _ (List.mem_toFinset.mp h4d)
    · have hm := addGidney_wires _ _ _ (some _) none h4e
      simp only [List.mem_toFinset, List.mem_append, Option.toList_some, Option.toList_none,
        List.append_nil, List.mem_singleton] at hm
      rcases hm with (((((hat | ha1) | ha2) | hb) | hd) | hcs) | rfl
      · left; left; exact ha_sub _ (List.mem_of_mem_tail hat)
      · right; exact List.mem_of_mem_take ha1
      · right; exact List.mem_of_mem_drop (List.mem_of_mem_take ha2)
      · left; left; exact hb_sub _ hb
      · left; right; exact List.mem_of_mem_tail hd
      · right; exact List.mem_of_mem_drop (List.mem_of_mem_take hcs)
      · left; left; exact ha0_mem
    · rw [notReg_wires] at h4f; left; left; exact ha_sub _ (List.mem_toFinset.mp h4f)
    · have hm := copyReg_wires _ _ (by simp [hxs]; omega) h4g
      simp only [List.mem_toFinset, List.mem_append] at hm
      rcases hm with hx | hp
      · left; left; exact ha_sub _ hx
      · right; exact List.mem_of_mem_drop (List.mem_of_mem_take hp)
    · have hm := copyReg_wires _ _ (by simp [hxs]; omega) h4h
      simp only [List.mem_toFinset, List.mem_append] at hm
      rcases hm with hx | hp
      · left; left; exact ha_sub _ hx
      · right; exact List.mem_of_mem_take hp
    · simp only [wires, Instr.wires, Finset.union_empty, Finset.mem_singleton] at h4i; subst h4i
      left; right; exact headD_drop_mem dst (4 * h - 1) (by omega)

theorem k2HeldV3Clear_wires (h : Nat) (xs dst pool : List Wire)
    (hh : 3 ≤ h) (hxs : xs.length = 2 * h) (hdst : dst.length = 4 * h)
    (hpool : k2PoolNeed h ≤ pool.length) :
    wires (k2HeldV3Clear xs dst pool) ⊆ (xs ++ dst ++ pool).toFinset := by
  have hh_eq : xs.length / 2 = h := by omega
  have hp_s3 : (3 * h + 1) + max (h - 2) (triCarryNeed (h - 1)) ≤ pool.length := by
    unfold k2PoolNeed at hpool; omega
  have hp_s2 : (4 * h - 1) + max (h - 3) (triCarryNeed (h - 2)) ≤ pool.length := by
    unfold k2PoolNeed at hpool; omega
  have hp_s4 : 6 * h - 2 ≤ pool.length := by unfold k2PoolNeed at hpool; omega
  have htri_le : triCarryNeed (h - 2) ≤ triCarryNeed (h - 1) := by
    unfold triCarryNeed; exact Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
  have ha_sub : ∀ u ∈ xs.take h, u ∈ xs := fun _ hu => List.mem_of_mem_take hu
  have hb_sub : ∀ u ∈ xs.drop h, u ∈ xs := fun _ hu => List.mem_of_mem_drop hu
  rw [k2HeldV3Clear, hh_eq]
  intro u hu
  simp only [wires_append, Finset.mem_union] at hu
  simp only [List.mem_toFinset, List.mem_append]
  rcases hu with ((h4 | h2) | h1) | h3
  · simp only [k2Step4Clear, wires_append, Finset.mem_union] at h4
    have ha0_mem : (xs.take h).headD 0 ∈ xs := ha_sub _ (headD_drop_mem (xs.take h) 0 (by simp [hxs]; omega))
    have hd0_mem : dst.headD 0 ∈ dst := headD_drop_mem dst 0 (by omega)
    rcases h4 with (((((((h4i | h4b) | h4c) | h4d) | h4e) | h4f) | h4g) | h4h) | h4a
    · simp only [wires, Instr.wires, Finset.union_empty, Finset.mem_singleton] at h4i; subst h4i; left; right; exact headD_drop_mem dst (4 * h - 1) (by omega)
    · have hm := copyReg_wires _ _ (by simp [hxs]; omega) h4b
      simp only [List.mem_toFinset, List.mem_append] at hm
      rcases hm with hx | hp
      · left; left; exact ha_sub _ hx
      · right; exact List.mem_of_mem_take hp
    · have hm := copyReg_wires _ _ (by simp [hxs]; omega) h4c
      simp only [List.mem_toFinset, List.mem_append] at hm
      rcases hm with hx | hp
      · left; left; exact ha_sub _ hx
      · right; exact List.mem_of_mem_drop (List.mem_of_mem_take hp)
    · rw [notReg_wires] at h4d; left; left; exact ha_sub _ (List.mem_toFinset.mp h4d)
    · have hm := subGidney_wires _ _ _ (some _) none h4e
      simp only [List.mem_toFinset, List.mem_append, Option.toList_some, Option.toList_none,
        List.append_nil, List.mem_singleton] at hm
      rcases hm with (((((hat | ha1) | ha2) | hb) | hd) | hcs) | rfl
      · left; left; exact ha_sub _ (List.mem_of_mem_tail hat)
      · right; exact List.mem_of_mem_take ha1
      · right; exact List.mem_of_mem_drop (List.mem_of_mem_take ha2)
      · left; left; exact hb_sub _ hb
      · left; right; exact List.mem_of_mem_tail hd
      · right; exact List.mem_of_mem_drop (List.mem_of_mem_take hcs)
      · left; left; exact ha0_mem
    · rw [notReg_wires] at h4f; left; left; exact ha_sub _ (List.mem_toFinset.mp h4f)
    · have hm := copyReg_wires _ _ (by simp [hxs]; omega) h4g
      simp only [List.mem_toFinset, List.mem_append] at hm
      rcases hm with hx | hp
      · left; left; exact ha_sub _ hx
      · right; exact List.mem_of_mem_drop (List.mem_of_mem_take hp)
    · have hm := copyReg_wires _ _ (by simp [hxs]; omega) h4h
      simp only [List.mem_toFinset, List.mem_append] at hm
      rcases hm with hx | hp
      · left; left; exact ha_sub _ hx
      · right; exact List.mem_of_mem_take hp
    · simp only [wires, Instr.wires, Finset.union_empty, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h4a
      rcases h4a with rfl | rfl
      · left; left; exact ha0_mem
      · left; right; exact hd0_mem
  · simp only [k2Step2Clear, k2Step2BodyClear, wires_append, Finset.mem_union] at h2
    rcases h2 with (h2m | ((hb1 | hb2) | hb3)) | h2c
    · have hm := ptriNoTopFullHeldMake_wires _ _ _ (by simp [hxs]; omega) (by simp [hxs]; omega) h2m
      simp only [List.mem_toFinset, List.mem_append] at hm
      rcases hm with (hx | ht) | hp
      · left; left; exact hb_sub _ hx
      · right; exact List.mem_of_mem_take ht
      · right; exact List.mem_of_mem_drop (List.mem_of_mem_take hp)
    · have hm := subGidney_wires _ _ _ none none hb1
      simp only [List.mem_toFinset, List.mem_append, Option.toList_none, List.append_nil] at hm
      rcases hm with (ht | hd) | hcs
      · right; exact List.mem_of_mem_take ht
      · left; right; exact List.mem_of_mem_drop hd
      · right; exact List.mem_of_mem_drop (List.mem_of_mem_drop (List.mem_of_mem_take hcs))
    · have hm := fanOut_wires _ _ hb2
      simp only [List.mem_toFinset, List.mem_cons] at hm
      rcases hm with rfl | hd
      · left; right; exact headD_drop_mem dst (3 * h + 2) (by omega)
      · left; right; exact List.mem_of_mem_drop hd
    · have hm := addGidney_wires _ _ _ none none hb3
      simp only [List.mem_toFinset, List.mem_append, Option.toList_none, List.append_nil] at hm
      rcases hm with (ht | hd) | hcs
      · right; exact List.mem_of_mem_take ht
      · left; right; exact List.mem_of_mem_drop (List.mem_of_mem_take hd)
      · right; exact List.mem_of_mem_drop (List.mem_of_mem_drop (List.mem_of_mem_take hcs))
    · have hm := ptriNoTopFullHeldClear_wires _ _ _ (by simp [hxs]; omega) (by simp [hxs]; omega) h2c
      simp only [List.mem_toFinset, List.mem_append] at hm
      rcases hm with (hx | ht) | hp
      · left; left; exact hb_sub _ hx
      · right; exact List.mem_of_mem_take ht
      · right; exact List.mem_of_mem_drop (List.mem_of_mem_take hp)
  · simp only [k2Step1Clear, k2Step1BodyClear, wires_append, Finset.mem_union] at h1
    set nH1 := max (h - 3) (triCarryNeed (h - 1))
    set p1B := (pool.drop (2 * h - 2)).drop nH1 ++ (dst.headD 0 :: dst.drop (3 * h + 3))
    have hp1B_len : 2 * h + 1 ≤ p1B.length := by simp [p1B, nH1, hdst]; omega
    have hp1B_mem : ∀ w ∈ p1B, (w ∈ xs ∨ w ∈ dst) ∨ w ∈ pool := fun w hw => by
      rcases List.mem_append.mp hw with hp | hd
      · right; exact List.mem_of_mem_drop (List.mem_of_mem_drop hp)
      · left; right
        rcases List.mem_cons.mp hd with rfl | hd'
        · exact headD_drop_mem dst 0 (by omega)
        · exact List.mem_of_mem_drop hd'
    rcases h1 with (h1m | (((((hb6 | hb5) | hb4) | hb3) | hb2) | hb1)) | h1c
    · have hm := prawNoTopFullHeldMake_wires _ _ _ (by simp [hxs]; omega) (by simp [hxs]; omega) h1m
      simp only [List.mem_toFinset, List.mem_append] at hm
      rcases hm with (hx | ht) | hp
      · left; left; exact ha_sub _ hx
      · right; exact List.mem_of_mem_take ht
      · right; exact List.mem_of_mem_drop (List.mem_of_mem_take hp)
    · simp only [wires, Instr.wires, Finset.union_empty, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hb6
      rcases hb6 with rfl | rfl
      · left; right; exact headD_drop_mem dst (3 * h + 1) (by omega)
      · left; right; exact headD_drop_mem dst (3 * h + 2) (by omega)
    · have hm := addGidney_wires _ _ _ none (some _) hb5
      simp only [List.mem_toFinset, List.mem_append, Option.toList_none, Option.toList_some,
        List.append_nil, List.mem_singleton] at hm
      rcases hm with ((ht | hd) | hcs) | rfl
      · right; exact List.mem_of_mem_take ht
      · left; right; exact List.mem_of_mem_drop (List.mem_of_mem_take hd)
      · exact hp1B_mem _ (List.mem_of_mem_drop (List.mem_of_mem_take hcs))
      · left; right; exact headD_drop_mem dst (3 * h + 1) (by omega)
    · simp only [wires, Instr.wires, Finset.union_empty, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hb4
      rcases hb4 with rfl | rfl
      · exact hp1B_mem _ (headD_drop_mem p1B 0 (by omega))
      · exact hp1B_mem _ (headD_drop_mem p1B 1 (by omega))
    · have hm := subGidney_wires _ _ _ none none hb3
      simp only [List.mem_toFinset, List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
        Option.toList_none, List.append_nil] at hm
      rcases hm with ((ht | (rfl | rfl)) | hd) | hcs
      · right; exact List.mem_of_mem_take (List.mem_of_mem_drop ht)
      · exact hp1B_mem _ (headD_drop_mem p1B 0 (by omega))
      · exact hp1B_mem _ (headD_drop_mem p1B 1 (by omega))
      · left; right; exact List.mem_of_mem_drop (List.mem_of_mem_take hd)
      · exact hp1B_mem _ (List.mem_of_mem_drop (List.mem_of_mem_take hcs))
    · simp only [wires, Instr.wires, Finset.union_empty, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hb2
      rcases hb2 with rfl | rfl
      · exact hp1B_mem _ (headD_drop_mem p1B 0 (by omega))
      · exact hp1B_mem _ (headD_drop_mem p1B 1 (by omega))
    · have hm := copyReg_wires _ _ (by simp [hdst]; omega) hb1
      simp only [List.mem_toFinset, List.mem_append] at hm
      rcases hm with ht | hd
      · right; exact List.mem_of_mem_take (List.mem_of_mem_take ht)
      · left; right; exact List.mem_of_mem_drop (List.mem_of_mem_take hd)
    · have hm := prawNoTopFullHeldClear_wires _ _ _ (by simp [hxs]; omega) (by simp [hxs]; omega) h1c
      simp only [List.mem_toFinset, List.mem_append] at hm
      rcases hm with (hx | ht) | hp
      · left; left; exact ha_sub _ hx
      · right; exact List.mem_of_mem_take ht
      · right; exact List.mem_of_mem_drop (List.mem_of_mem_take hp)
  · simp only [k2Step3Make, wires_append, Finset.mem_union] at h3
    rcases h3 with (((h3a | h3b) | h3c) | h3d) | h3e
    · have hm := addOutOfPlace_wires _ _ _ h3a
      simp only [List.mem_toFinset, List.mem_append] at hm
      rcases hm with (hx | hx) | hp
      · left; left; exact ha_sub _ hx
      · left; left; exact hb_sub _ hx
      · right; exact List.mem_of_mem_take hp
    · have hm := ptriNoTopFullHeldMake_wires _ _ _ (by simp; omega) (by simp; omega) h3b
      simp only [List.mem_toFinset, List.mem_append] at hm
      rcases hm with (ht | ht2) | hp
      · right; exact List.mem_of_mem_take ht
      · right; exact List.mem_of_mem_drop (List.mem_of_mem_take ht2)
      · right; exact List.mem_of_mem_drop (List.mem_of_mem_drop hp)
    · have hm := copyReg_wires _ _ (by simp [hdst]; omega) h3c
      simp only [List.mem_toFinset, List.mem_append] at hm
      rcases hm with ht | hd
      · right; exact List.mem_of_mem_drop (List.mem_of_mem_take ht)
      · left; right; exact List.mem_of_mem_drop (List.mem_of_mem_take hd)
    · have hm := ptriNoTopFullHeldClear_wires _ _ _ (by simp; omega) (by simp; omega) h3d
      simp only [List.mem_toFinset, List.mem_append] at hm
      rcases hm with (ht | ht2) | hp
      · right; exact List.mem_of_mem_take ht
      · right; exact List.mem_of_mem_drop (List.mem_of_mem_take ht2)
      · right; exact List.mem_of_mem_drop (List.mem_of_mem_drop hp)
    · have hm := uncomputeAddOop0T_wires _ _ _ h3e
      simp only [List.mem_toFinset, List.mem_append] at hm
      rcases hm with (hx | hx) | hp
      · left; left; exact ha_sub _ hx
      · left; left; exact hb_sub _ hx
      · right; exact List.mem_of_mem_take hp

/-! ### Nodup Slice Helpers (cleanly proving all `GatePhysical` and step preconditions) -/

private theorem nodup_of_perm_sublist {α : Type*} {l1 l2 l3 : List α}
    (hperm : l1.Perm l2) (hsub : l2.Sublist l3) (hnd : l3.Nodup) : l1.Nodup :=
  hperm.nodup_iff.mpr (hsub.nodup hnd)

private theorem nodup_split3 {α : Type*} (l : List α) (k1 k2 : Nat) (hnd : l.Nodup) :
    (l.take k1 ++ (l.drop k1).take k2 ++ (l.drop k1).drop k2).Nodup := by
  rw [List.append_assoc, List.take_append_drop, List.take_append_drop]; exact hnd

private theorem headD_pair_sublist (l : List Wire) (h : 2 ≤ l.length) :
    ([l.headD 0, (l.drop 1).headD 0] ++ l.drop 2).Sublist l := by
  rcases l with _ | ⟨x, _ | ⟨y, rest⟩⟩ <;> simp at h ⊢

private theorem headD_sublist (l : List Wire) (h : 1 ≤ l.length) :
    ([l.headD 0] ++ l.drop 1).Sublist l := by
  rcases l with _ | ⟨x, rest⟩ <;> simp at h ⊢

theorem k2Step3Make_physical (h : Nat) (xs dst pool : List Wire)
    (hh : 3 ≤ h) (hxs : xs.length = 2 * h) (hdst : dst.length = 4 * h)
    (hpool : k2PoolNeed h ≤ pool.length) (hnd : (xs ++ dst ++ pool).Nodup) :
    GatePhysical (k2Step3Make h (xs.take h) (xs.drop h) dst pool) := by
  have hp_s3 : (3 * h + 1) + max (h - 2) (triCarryNeed (h - 1)) ≤ pool.length := by
    unfold k2PoolNeed at hpool; omega
  have hnd_ab_t : (xs.take h ++ xs.drop h ++ pool.take (h + 1)).Nodup := by
    rw [List.take_append_drop]
    have hsub : (xs ++ pool.take (h + 1)).Sublist (xs ++ dst ++ pool) := by
      simp only [List.append_assoc]
      exact List.Sublist.append (List.Sublist.refl xs)
        (List.sublist_append_of_sublist_right (List.take_sublist _ _))
    exact hsub.nodup hnd
  have hnd_pool : pool.Nodup :=
    (List.sublist_append_of_sublist_right (List.Sublist.refl pool)).nodup hnd
  have hnd_p3 : (pool.take (h + 1) ++ (pool.drop (h + 1)).take (2 * h) ++
      (pool.drop (h + 1)).drop (2 * h)).Nodup := nodup_split3 pool (h + 1) (2 * h) hnd_pool
  have hnd_cp : ((pool.drop (h + 1)).take (2 * h) ++ (dst.drop (h + 1)).take (2 * h)).Nodup := by
    have hnd_dp : (dst ++ pool).Nodup := by
      simp only [List.append_assoc] at hnd
      exact (List.sublist_append_of_sublist_right (List.Sublist.refl _)).nodup hnd
    have hsub : ((dst.drop (h + 1)).take (2 * h) ++ (pool.drop (h + 1)).take (2 * h)).Sublist (dst ++ pool) :=
      ((List.take_sublist _ _).trans (List.drop_sublist _ _)).append
        ((List.take_sublist _ _).trans (List.drop_sublist _ _))
    exact (List.perm_append_comm.nodup_iff.mpr (hsub.nodup hnd_dp))
  rw [k2Step3Make]
  exact gatePhysical_append
    (gatePhysical_append
      (gatePhysical_append
        (gatePhysical_append (addOutOfPlace_physical _ _ _ hnd_ab_t)
          (ptriNoTopFullHeldMake_physical _ _ _ (by simp; omega) (by simp; omega) hnd_p3))
        (copyReg_physical _ _ hnd_cp))
      (ptriNoTopFullHeldClear_physical _ _ _ (by simp; omega) (by simp; omega) hnd_p3))
    (uncomputeAddOop0T_physical _ _ _ hnd_ab_t)

private theorem dst_active_bor_perm (h : Nat) (dst : List Wire) (hh : 3 ≤ h) (hdst : dst.length = 4 * h) :
    List.Perm
      (((dst.drop 1).take h ++ (dst.drop (h + 1)).take (2 * h) ++
        [(dst.drop (3 * h + 1)).headD 0, (dst.drop (3 * h + 2)).headD 0]) ++
        (dst.headD 0 :: dst.drop (3 * h + 3))) dst := by
  have h1 : dst = dst.headD 0 :: dst.drop 1 := by
    cases dst with | nil => simp at hdst; omega | cons _ _ => rfl
  have h2 : dst.drop 1 = (dst.drop 1).take h ++ dst.drop (h + 1) := by
    rw [show h + 1 = 1 + h by omega, ← List.drop_drop, List.take_append_drop]
  have h3 : dst.drop (h + 1) = (dst.drop (h + 1)).take (2 * h) ++ dst.drop (3 * h + 1) := by
    have := (List.take_append_drop (2 * h) (dst.drop (h + 1))).symm
    rw [List.drop_drop] at this
    rwa [show h + 1 + 2 * h = 3 * h + 1 by omega] at this
  have h4 : dst.drop (3 * h + 1) =
      [(dst.drop (3 * h + 1)).headD 0, (dst.drop (3 * h + 2)).headD 0] ++ dst.drop (3 * h + 3) := by
    have hl : 2 ≤ (dst.drop (3 * h + 1)).length := by simp [hdst]; omega
    cases ha : dst.drop (3 * h + 1) with
    | nil => rw [ha] at hl; simp at hl
    | cons x rest =>
      cases hb : rest with
      | nil => rw [ha, hb] at hl; simp at hl
      | cons y tail =>
        have h32 : dst.drop (3 * h + 2) = y :: tail := by
          rw [show 3 * h + 2 = 3 * h + 1 + 1 by omega, ← List.drop_drop, ha, hb]; rfl
        have h33 : dst.drop (3 * h + 3) = tail := by
          rw [show 3 * h + 3 = 3 * h + 1 + 2 by omega, ← List.drop_drop, ha, hb]; rfl
        simp [h32, h33]
  have hdst_eq : dst = dst.headD 0 :: (((dst.drop 1).take h ++ (dst.drop (h + 1)).take (2 * h) ++
      [(dst.drop (3 * h + 1)).headD 0, (dst.drop (3 * h + 2)).headD 0]) ++ dst.drop (3 * h + 3)) := by
    conv_lhs => rw [h1, h2, h3, h4]
    simp only [List.append_assoc]
  conv_rhs => rw [hdst_eq]
  exact List.perm_middle

private theorem dst_bor_mem (h : Nat) (dst : List Wire) (hh : 3 ≤ h) (hdst : dst.length = 4 * h)
    {w : Wire} (hw : w ∈ dst.headD 0 :: dst.drop (3 * h + 3)) : w ∈ dst := by
  rcases List.mem_cons.mp hw with rfl | hd
  · exact headD_drop_mem dst 0 (by omega)
  · exact List.mem_of_mem_drop hd

private theorem k2Step1_nodups (h : Nat) (xs dst pool : List Wire)
    (hh : 3 ≤ h) (hxs : xs.length = 2 * h) (hdst : dst.length = 4 * h)
    (hpool : k2PoolNeed h ≤ pool.length) (hnd : (xs ++ dst ++ pool).Nodup) :
    let a := xs.take h
    let tmp1 := pool.take (2 * h - 2)
    let nH1 := max (h - 3) (triCarryNeed (h - 1))
    let p1 := pool.drop (2 * h - 2)
    let p1Held := p1.take nH1
    let p1Body := p1.drop nH1 ++ (dst.headD 0 :: dst.drop (3 * h + 3))
    let one1 := p1Body.headD 0
    let one2 := (p1Body.drop 1).headD 0
    let cs1 := (p1Body.drop 2).take (2 * h - 1)
    let dMid := (dst.drop (h + 1)).take (2 * h)
    let d3h1 := (dst.drop (3 * h + 1)).headD 0
    let d3h2 := (dst.drop (3 * h + 2)).headD 0
    (a ++ tmp1 ++ p1Held).Nodup ∧
    (tmp1.take h ++ (dst.drop 1).take h).Nodup ∧
    ((tmp1.drop h ++ [one1, one2]) ++ dMid ++ cs1).Nodup ∧
    (tmp1 ++ dMid ++ cs1 ++ [d3h1]).Nodup ∧
    d3h1 ≠ d3h2 := by
  intro a tmp1 nH1 p1 p1Held p1Body one1 one2 cs1 dMid d3h1 d3h2
  have hp_s3 : (3 * h + 1) + max (h - 2) (triCarryNeed (h - 1)) ≤ pool.length := by
    unfold k2PoolNeed at hpool; omega
  have hp1B_len : 2 * h + 1 ≤ p1Body.length := by simp [p1Body, p1, nH1, hdst]; omega
  have hnd_a_p : (a ++ pool).Nodup := by
    have hsub : (a ++ pool).Sublist (xs ++ dst ++ pool) := by
      simp only [List.append_assoc]
      exact (List.take_sublist _ _).append (List.sublist_append_of_sublist_right (List.Sublist.refl _))
    exact hsub.nodup hnd
  have hnd_d_p : (dst ++ pool).Nodup := by
    simp only [List.append_assoc] at hnd
    exact (List.sublist_append_of_sublist_right (List.Sublist.refl _)).nodup hnd
  have hnd_dst : dst.Nodup :=
    ((List.sublist_append_of_sublist_right (List.Sublist.refl dst)).trans (List.sublist_append_left _ _)).nodup hnd
  have hnd_dst_sp : (((dst.drop 1).take h ++ dMid ++ [d3h1, d3h2]) ++ (dst.headD 0 :: dst.drop (3 * h + 3))).Nodup :=
    (dst_active_bor_perm h dst hh hdst).nodup_iff.mpr hnd_dst
  have hnd_all : ((((dst.drop 1).take h ++ dMid ++ [d3h1, d3h2]) ++ (tmp1 ++ p1Held)) ++ p1Body).Nodup := by
    have hp_sp : tmp1 ++ p1Held ++ p1.drop nH1 = pool := by
      simp only [List.append_assoc, p1Held, p1, tmp1, List.take_append_drop]
    have hperm_dp : List.Perm
        ((((dst.drop 1).take h ++ dMid ++ [d3h1, d3h2]) ++ (tmp1 ++ p1Held)) ++ p1Body)
        (dst ++ pool) := by
      dsimp only [p1Body]
      have h1 : List.Perm
          ((((dst.drop 1).take h ++ dMid ++ [d3h1, d3h2]) ++ (tmp1 ++ p1Held)) ++ (p1.drop nH1 ++ (dst.headD 0 :: dst.drop (3 * h + 3))))
          ((((dst.drop 1).take h ++ dMid ++ [d3h1, d3h2]) ++ (dst.headD 0 :: dst.drop (3 * h + 3))) ++ ((tmp1 ++ p1Held) ++ p1.drop nH1)) := by
        simp only [List.append_assoc]
        apply List.Perm.append_left
        apply List.Perm.append_left
        apply List.Perm.append_left
        have ha : List.Perm (tmp1 ++ (p1Held ++ (p1.drop nH1 ++ (dst.headD 0 :: dst.drop (3 * h + 3)))))
            ((tmp1 ++ p1Held ++ p1.drop nH1) ++ (dst.headD 0 :: dst.drop (3 * h + 3))) := by
          simp only [List.append_assoc]; exact List.Perm.refl _
        exact ha.trans (List.perm_append_comm.trans (by simp only [List.append_assoc]; exact List.Perm.refl _))
      exact h1.trans ((dst_active_bor_perm h dst hh hdst).append (by rw [hp_sp]))
    exact hperm_dp.nodup_iff.mpr hnd_d_p
  have hnd_act_tmp_pB : (((dst.drop 1).take h ++ dMid ++ [d3h1, d3h2]) ++ tmp1 ++ ([one1, one2] ++ cs1)).Nodup := by
    have hsub1 : ([one1, one2] ++ cs1).Sublist p1Body :=
      ((List.Sublist.refl [one1, one2]).append (List.take_sublist _ _)).trans (headD_pair_sublist p1Body (by omega))
    have hsub : ((((dst.drop 1).take h ++ dMid ++ [d3h1, d3h2]) ++ tmp1) ++ ([one1, one2] ++ cs1)).Sublist
        ((((dst.drop 1).take h ++ dMid ++ [d3h1, d3h2]) ++ (tmp1 ++ p1Held)) ++ p1Body) :=
      ((List.Sublist.refl _).append (List.sublist_append_left tmp1 p1Held)).append hsub1
    exact hsub.nodup hnd_all
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hsub : (a ++ (tmp1 ++ p1Held)).Sublist (a ++ pool) :=
      (List.Sublist.refl a).append (by
        have h1 : (tmp1 ++ p1Held).Sublist (tmp1 ++ p1) := (List.Sublist.refl _).append (List.take_sublist _ _)
        rwa [List.take_append_drop] at h1)
    simpa only [List.append_assoc] using hsub.nodup hnd_a_p
  · have hsub : ((dst.drop 1).take h ++ tmp1.take h).Sublist (dst ++ pool) :=
      ((List.take_sublist _ _).trans (List.drop_sublist _ _)).append
        ((List.take_sublist _ _).trans (List.take_sublist _ _))
    exact List.perm_append_comm.nodup_iff.mpr (hsub.nodup hnd_d_p)
  · have hsub : (dMid ++ tmp1.drop h ++ ([one1, one2] ++ cs1)).Sublist
        (((dst.drop 1).take h ++ dMid ++ [d3h1, d3h2]) ++ tmp1 ++ ([one1, one2] ++ cs1)) :=
      (((List.sublist_append_of_sublist_right (List.Sublist.refl dMid)).trans (List.sublist_append_left _ _)).append
        (List.drop_sublist h tmp1)).append (List.Sublist.refl _)
    have hperm : List.Perm ((tmp1.drop h ++ [one1, one2]) ++ dMid ++ cs1)
        (dMid ++ tmp1.drop h ++ ([one1, one2] ++ cs1)) := by
      simp only [List.append_assoc]
      have h1 := List.perm_append_comm (l₁ := tmp1.drop h ++ [one1, one2]) (l₂ := dMid)
      simpa only [List.append_assoc] using h1.append_right cs1
    exact hperm.nodup_iff.mpr (hsub.nodup hnd_act_tmp_pB)
  · have hsub : ((dMid ++ [d3h1]) ++ tmp1 ++ cs1).Sublist
        (((dst.drop 1).take h ++ dMid ++ [d3h1, d3h2]) ++ tmp1 ++ ([one1, one2] ++ cs1)) := by
      have hs_d : (dMid ++ [d3h1]).Sublist ((dst.drop 1).take h ++ dMid ++ [d3h1, d3h2]) :=
        (List.sublist_append_of_sublist_right (List.Sublist.refl dMid)).append
          (List.Sublist.cons₂ d3h1 (List.nil_sublist [d3h2]))
      exact (hs_d.append (List.Sublist.refl tmp1)).append (List.sublist_append_of_sublist_right (List.Sublist.refl cs1))
    have hperm : List.Perm (tmp1 ++ dMid ++ cs1 ++ [d3h1]) ((dMid ++ [d3h1]) ++ tmp1 ++ cs1) := by
      have h1 : List.Perm (tmp1 ++ dMid ++ cs1 ++ [d3h1]) (tmp1 ++ (dMid ++ [d3h1]) ++ cs1) := by
        simp only [List.append_assoc]
        exact List.Perm.append_left tmp1 (List.Perm.append_left dMid List.perm_append_comm)
      have h2 : List.Perm (tmp1 ++ (dMid ++ [d3h1]) ++ cs1) ((dMid ++ [d3h1]) ++ tmp1 ++ cs1) :=
        List.perm_append_comm.append_right cs1
      exact h1.trans h2
    exact hperm.nodup_iff.mpr (hsub.nodup hnd_act_tmp_pB)
  · have hsub : [d3h1, d3h2].Sublist (((dst.drop 1).take h ++ dMid ++ [d3h1, d3h2]) ++ (dst.headD 0 :: dst.drop (3 * h + 3))) :=
      (List.sublist_append_of_sublist_right (List.Sublist.refl _)).trans (List.sublist_append_left _ _)
    exact nodup2 (hsub.nodup hnd_dst_sp)

private theorem k2Step2_nodups (h : Nat) (xs dst pool : List Wire)
    (hh : 3 ≤ h) (hxs : xs.length = 2 * h) (hdst : dst.length = 4 * h)
    (hpool : k2PoolNeed h ≤ pool.length) (hnd : (xs ++ dst ++ pool).Nodup) :
    let b := xs.drop h
    let tmp2 := pool.take (2 * h - 2)
    let nH2 := max (h - 3) (triCarryNeed (h - 2))
    let p2 := pool.drop (2 * h - 2)
    let p2Held := p2.take nH2
    let p2Body := p2.drop nH2
    let cs2a := p2Body.take (2 * h + 1)
    let cs2b := p2Body.take (2 * h - 2)
    let d3h2 := (dst.drop (3 * h + 2)).headD 0
    (b ++ tmp2 ++ p2Held).Nodup ∧
    (tmp2 ++ (dst.drop (h + 1)).take (2 * h + 2) ++ cs2a).Nodup ∧
    (d3h2 :: dst.drop (3 * h + 3)).Nodup ∧
    (tmp2 ++ dst.drop (2 * h + 1) ++ cs2b).Nodup := by
  intro b tmp2 nH2 p2 p2Held p2Body cs2a cs2b d3h2
  have hnd_b_p : (b ++ pool).Nodup := by
    have hsub : (b ++ pool).Sublist (xs ++ dst ++ pool) := by
      simp only [List.append_assoc]
      exact (List.drop_sublist h xs).append (List.sublist_append_of_sublist_right (List.Sublist.refl _))
    exact hsub.nodup hnd
  have hnd_d_p : (dst ++ pool).Nodup := by
    simp only [List.append_assoc] at hnd
    exact (List.sublist_append_of_sublist_right (List.Sublist.refl _)).nodup hnd
  have hnd_dst : dst.Nodup :=
    ((List.sublist_append_of_sublist_right (List.Sublist.refl dst)).trans (List.sublist_append_left _ _)).nodup hnd
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hsub : (b ++ (tmp2 ++ p2Held)).Sublist (b ++ pool) :=
      (List.Sublist.refl b).append (by
        have h1 : (tmp2 ++ p2Held).Sublist (tmp2 ++ p2) := (List.Sublist.refl _).append (List.take_sublist _ _)
        rwa [List.take_append_drop] at h1)
    simpa only [List.append_assoc] using hsub.nodup hnd_b_p
  · have hsub : ((dst.drop (h + 1)).take (2 * h + 2) ++ (tmp2 ++ cs2a)).Sublist (dst ++ pool) := by
      refine ((List.take_sublist _ _).trans (List.drop_sublist _ _)).append ?_
      have h1 : (tmp2 ++ p2Body).Sublist pool := by
        have := (List.Sublist.refl tmp2).append (List.drop_sublist nH2 p2)
        rwa [List.take_append_drop] at this
      exact ((List.Sublist.refl _).append (List.take_sublist _ _)).trans h1
    have hperm : List.Perm (tmp2 ++ (dst.drop (h + 1)).take (2 * h + 2) ++ cs2a)
        ((dst.drop (h + 1)).take (2 * h + 2) ++ (tmp2 ++ cs2a)) := by
      simpa only [List.append_assoc] using
        (List.perm_append_comm (l₁ := tmp2) (l₂ := (dst.drop (h + 1)).take (2 * h + 2))).append_right cs2a
    exact hperm.nodup_iff.mpr (hsub.nodup hnd_d_p)
  · have hsub : (d3h2 :: dst.drop (3 * h + 3)).Sublist (dst.drop (3 * h + 2)) := by
      have hp := headD_sublist (dst.drop (3 * h + 2)) (by simp [hdst]; omega)
      rw [List.drop_drop, show 3 * h + 2 + 1 = 3 * h + 3 by omega] at hp
      exact hp
    exact (hsub.trans (List.drop_sublist _ _)).nodup hnd_dst
  · have hsub : (dst.drop (2 * h + 1) ++ (tmp2 ++ cs2b)).Sublist (dst ++ pool) := by
      refine (List.drop_sublist _ _).append ?_
      have h1 : (tmp2 ++ p2Body).Sublist pool := by
        have := (List.Sublist.refl tmp2).append (List.drop_sublist nH2 p2)
        rwa [List.take_append_drop] at this
      exact ((List.Sublist.refl _).append (List.take_sublist _ _)).trans h1
    have hperm : List.Perm (tmp2 ++ dst.drop (2 * h + 1) ++ cs2b)
        (dst.drop (2 * h + 1) ++ (tmp2 ++ cs2b)) := by
      simpa only [List.append_assoc] using
        (List.perm_append_comm (l₁ := tmp2) (l₂ := dst.drop (2 * h + 1))).append_right cs2b
    exact hperm.nodup_iff.mpr (hsub.nodup hnd_d_p)

private theorem k2Step4_nodups (h : Nat) (xs dst pool : List Wire)
    (hh : 3 ≤ h) (hxs : xs.length = 2 * h) (hdst : dst.length = 4 * h)
    (hpool : k2PoolNeed h ≤ pool.length) (hnd : (xs ++ dst ++ pool).Nodup) :
    let a := xs.take h
    let b := xs.drop h
    let a1 := pool.take h
    let a2 := (pool.drop h).take h
    let cs4 := (pool.drop (2 * h)).take (4 * h - 2)
    let src := a.tail ++ a1 ++ a2 ++ b
    a.headD 0 ≠ dst.headD 0 ∧
    (a ++ a1).Nodup ∧
    (a ++ a2).Nodup ∧
    a.Nodup ∧
    (src ++ dst.tail ++ cs4 ++ [a.headD 0]).Nodup := by
  intro a b a1 a2 cs4 src
  have hp_s4 : 6 * h - 2 ≤ pool.length := by unfold k2PoolNeed at hpool; omega
  have ha_ne : a ≠ [] := by intro e; have := congrArg List.length e; simp [a, hxs] at this; omega
  have ha_eq : a = a.headD 0 :: a.tail := by cases ha : a with | nil => exact absurd ha ha_ne | cons _ _ => rfl
  have hd_ne : dst ≠ [] := by intro e; subst e; simp at hdst; omega
  have hnd_xd : (xs ++ dst).Nodup := (List.sublist_append_left _ _).nodup hnd
  have ha0_mem : a.headD 0 ∈ xs := List.mem_of_mem_take (headD_drop_mem (xs.take h) 0 (by simp [hxs]; omega))
  have hd0_mem : dst.headD 0 ∈ dst := headD_drop_mem dst 0 (by omega)
  have hnd_a1a2c : (a1 ++ a2 ++ cs4).Nodup := by
    have hnd_p : pool.Nodup := (List.sublist_append_of_sublist_right (List.Sublist.refl pool)).nodup hnd
    have hsp := nodup_split3 pool h h hnd_p
    have hsub : (a1 ++ a2 ++ cs4).Sublist (a1 ++ a2 ++ (pool.drop h).drop h) := by
      refine (List.Sublist.refl (a1 ++ a2)).append ?_
      rw [List.drop_drop, show h + h = 2 * h by omega]; exact List.take_sublist _ _
    exact hsub.nodup hsp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (List.nodup_append.mp hnd_xd).2.2 _ ha0_mem _ hd0_mem
  · have hsub : (a ++ a1).Sublist (xs ++ dst ++ pool) := by
      simp only [List.append_assoc]
      exact (List.take_sublist _ _).append (List.sublist_append_of_sublist_right (List.take_sublist _ _))
    exact hsub.nodup hnd
  · have hsub : (a ++ a2).Sublist (xs ++ dst ++ pool) := by
      simp only [List.append_assoc]
      exact (List.take_sublist _ _).append
        (List.sublist_append_of_sublist_right ((List.take_sublist _ _).trans (List.drop_sublist _ _)))
    exact hsub.nodup hnd
  · exact ((List.take_sublist h xs).trans ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))).nodup hnd
  · have hsub : ((a.headD 0 :: a.tail ++ b) ++ dst.tail ++ (a1 ++ a2 ++ cs4)).Sublist (xs ++ dst ++ pool) := by
      have hxs_eq : a.headD 0 :: a.tail ++ b = xs := by rw [← ha_eq, List.take_append_drop]
      rw [hxs_eq]
      refine ((List.Sublist.refl xs).append (by cases dst <;> simp)).append ?_
      have hsp : (a1 ++ a2 ++ (pool.drop h).drop h) = pool := by
        rw [List.append_assoc, List.take_append_drop, List.take_append_drop]
      have h1 : (a1 ++ a2 ++ cs4).Sublist (a1 ++ a2 ++ (pool.drop h).drop h) := by
        refine (List.Sublist.refl _).append ?_; rw [List.drop_drop, show h + h = 2 * h by omega]
        exact List.take_sublist _ _
      rwa [hsp] at h1
    have hperm : List.Perm (src ++ dst.tail ++ cs4 ++ [a.headD 0])
        ((a.headD 0 :: a.tail ++ b) ++ dst.tail ++ (a1 ++ a2 ++ cs4)) := by
      dsimp only [src]
      have h1 : List.Perm ((a.tail ++ a1 ++ a2 ++ b) ++ dst.tail ++ cs4 ++ [a.headD 0])
          (a.headD 0 :: ((a.tail ++ a1 ++ a2 ++ b) ++ dst.tail ++ cs4)) := List.perm_append_singleton _ _
      refine h1.trans ?_
      simp only [List.cons_append, List.append_assoc]
      apply List.Perm.cons (a.headD 0)
      apply List.Perm.append_left a.tail
      have hp1 : List.Perm (a1 ++ (a2 ++ (b ++ (dst.tail ++ cs4))))
          ((b ++ dst.tail) ++ (a1 ++ (a2 ++ cs4))) := by
        have hba : List.Perm ((a1 ++ a2) ++ (b ++ dst.tail)) ((b ++ dst.tail) ++ (a1 ++ a2)) :=
          List.perm_append_comm
        simpa only [List.append_assoc] using hba.append_right cs4
      simpa only [List.append_assoc] using hp1
    exact hperm.nodup_iff.mpr (hsub.nodup hnd)

theorem k2HeldV3Make_physical (h : Nat) (xs dst pool : List Wire)
    (hh : 3 ≤ h) (hxs : xs.length = 2 * h) (hdst : dst.length = 4 * h)
    (hpool : k2PoolNeed h ≤ pool.length) (hnd : (xs ++ dst ++ pool).Nodup) :
    GatePhysical (k2HeldV3Make xs dst pool) := by
  have hh_eq : xs.length / 2 = h := by omega
  have hp_ge : 2 * h - 2 ≤ pool.length := by unfold k2PoolNeed at hpool; omega
  obtain ⟨h1a, h1b, h1c, h1d, h1e⟩ := k2Step1_nodups h xs dst pool hh hxs hdst hpool hnd
  obtain ⟨h2a, h2b, h2c, h2d⟩ := k2Step2_nodups h xs dst pool hh hxs hdst hpool hnd
  obtain ⟨h4a, h4b, h4c, _, h4e⟩ := k2Step4_nodups h xs dst pool hh hxs hdst hpool hnd
  rw [k2HeldV3Make, hh_eq]
  refine gatePhysical_append (gatePhysical_append (gatePhysical_append ?_ ?_) ?_) ?_
  · exact k2Step3Make_physical h xs dst pool hh hxs hdst hpool hnd
  · rw [k2Step1Make, k2Step1BodyMake]
    exact gatePhysical_append
      (gatePhysical_append
        (prawNoTopFullHeldMake_physical _ _ _ (by simp [hxs]; omega) (by simp [hxs]; omega) h1a)
        (gatePhysical_append
          (gatePhysical_append
            (gatePhysical_append
              (gatePhysical_append
                (gatePhysical_append (copyReg_physical _ _ h1b)
                  (gatePhysical_cons trivial (gatePhysical_cons trivial gatePhysical_nil)))
                (addGidney_physical _ _ _ none none (by simpa using h1c)))
              (gatePhysical_cons trivial (gatePhysical_cons trivial gatePhysical_nil)))
            (subGidney_physical _ _ _ none (some _) (by simpa using h1d)))
          (gatePhysical_cons h1e gatePhysical_nil)))
      (prawNoTopFullHeldClear_physical _ _ _ (by simp [hxs]; omega) (by simp [hxs]; omega) h1a)
  · rw [k2Step2Make, k2Step2BodyMake]
    exact gatePhysical_append
      (gatePhysical_append
        (ptriNoTopFullHeldMake_physical _ _ _ (by simp [hxs]; omega) (by simp [hxs]; omega) h2a)
        (gatePhysical_append
          (gatePhysical_append (subGidney_physical _ _ _ none none (by simpa using h2b))
            (fanOut_physical _ _ (List.nodup_cons.mp h2c).1))
          (addGidney_physical _ _ _ none none (by simpa using h2d))))
      (ptriNoTopFullHeldClear_physical _ _ _ (by simp [hxs]; omega) (by simp [hxs]; omega) h2a)
  · rw [k2Step4Make]
    exact gatePhysical_append
      (gatePhysical_append
        (gatePhysical_append
          (gatePhysical_append
            (gatePhysical_append
              (gatePhysical_append
                (gatePhysical_append
                  (gatePhysical_append (gatePhysical_cons h4a gatePhysical_nil) (copyReg_physical _ _ h4b))
                  (copyReg_physical _ _ h4c))
                (notReg_physical _))
              (addGidney_physical _ _ _ (some _) none (by simpa using h4e)))
            (notReg_physical _))
          (copyReg_physical _ _ h4c))
        (copyReg_physical _ _ h4b))
      (gatePhysical_cons trivial gatePhysical_nil)

theorem k2HeldV3Clear_physical (h : Nat) (xs dst pool : List Wire)
    (hh : 3 ≤ h) (hxs : xs.length = 2 * h) (hdst : dst.length = 4 * h)
    (hpool : k2PoolNeed h ≤ pool.length) (hnd : (xs ++ dst ++ pool).Nodup) :
    GatePhysical (k2HeldV3Clear xs dst pool) := by
  have hh_eq : xs.length / 2 = h := by omega
  have hp_ge : 2 * h - 2 ≤ pool.length := by unfold k2PoolNeed at hpool; omega
  obtain ⟨h1a, h1b, h1c, h1d, h1e⟩ := k2Step1_nodups h xs dst pool hh hxs hdst hpool hnd
  obtain ⟨h2a, h2b, h2c, h2d⟩ := k2Step2_nodups h xs dst pool hh hxs hdst hpool hnd
  obtain ⟨h4a, h4b, h4c, _, h4e⟩ := k2Step4_nodups h xs dst pool hh hxs hdst hpool hnd
  rw [k2HeldV3Clear, hh_eq]
  refine gatePhysical_append (gatePhysical_append (gatePhysical_append ?_ ?_) ?_) ?_
  · rw [k2Step4Clear]
    exact gatePhysical_append
      (gatePhysical_append
        (gatePhysical_append
          (gatePhysical_append
            (gatePhysical_append
              (gatePhysical_append
                (gatePhysical_append
                  (gatePhysical_append (gatePhysical_cons trivial gatePhysical_nil) (copyReg_physical _ _ h4b))
                  (copyReg_physical _ _ h4c))
                (notReg_physical _))
              (subGidney_physical _ _ _ (some _) none (by simpa using h4e)))
            (notReg_physical _))
          (copyReg_physical _ _ h4c))
        (copyReg_physical _ _ h4b))
      (gatePhysical_cons h4a gatePhysical_nil)
  · rw [k2Step2Clear, k2Step2BodyClear]
    exact gatePhysical_append
      (gatePhysical_append
        (ptriNoTopFullHeldMake_physical _ _ _ (by simp [hxs]; omega) (by simp [hxs]; omega) h2a)
        (gatePhysical_append
          (gatePhysical_append (subGidney_physical _ _ _ none none (by simpa using h2d))
            (fanOut_physical _ _ (List.nodup_cons.mp h2c).1))
          (addGidney_physical _ _ _ none none (by simpa using h2b))))
      (ptriNoTopFullHeldClear_physical _ _ _ (by simp [hxs]; omega) (by simp [hxs]; omega) h2a)
  · rw [k2Step1Clear, k2Step1BodyClear]
    exact gatePhysical_append
      (gatePhysical_append
        (prawNoTopFullHeldMake_physical _ _ _ (by simp [hxs]; omega) (by simp [hxs]; omega) h1a)
        (gatePhysical_append
          (gatePhysical_append
            (gatePhysical_append
              (gatePhysical_append
                (gatePhysical_append (gatePhysical_cons h1e gatePhysical_nil)
                  (addGidney_physical _ _ _ none (some _) (by simpa using h1d)))
                (gatePhysical_cons trivial (gatePhysical_cons trivial gatePhysical_nil)))
              (subGidney_physical _ _ _ none none (by simpa using h1c)))
            (gatePhysical_cons trivial (gatePhysical_cons trivial gatePhysical_nil)))
          (copyReg_physical _ _ h1b)))
      (prawNoTopFullHeldClear_physical _ _ _ (by simp [hxs]; omega) (by simp [hxs]; omega) h1a)
  · exact k2Step3Make_physical h xs dst pool hh hxs hdst hpool hnd

/-! ## Section 4: Pure Karatsuba `noTop` Integer Identity & End-to-End Correctness / Cancellation -/

/-- Pure integer Karatsuba `noTop` identity: combines `P1 = praw_noTop(a)`, `P2 = ptri_noTop(b)`,
    `P3 = ptri_noTop(a + b)`, linear fix `src + ~a0`, and MSB flip `2^(4h-2)` to yield `(a + 2^h b)^2`
    with ZERO constant offset! -/
theorem k2_v3_ident (h : Nat) (hh : 3 ≤ h)
    (aV bV a0 aHi P1 P2 P3 D1 W3 V4 : Nat) (s1b : Nat)
    (ha_lt : aV < 2 ^ h) (hb_lt : bV < 2 ^ h)
    (ha_split : aV = a0 + 2 * aHi) (ha0 : a0 ≤ 1)
    (hP1 : 2 * P1 + 2 ^ h * aV = aV * aV + aV + 2 ^ h * (2 ^ (h - 1) - 1))
    (hP2 : 2 * P2 + 2 + 2 ^ h * bV = bV * bV + bV + 2 ^ h * (2 ^ (h - 1) - 1))
    (hP3 : 2 * P3 + 2 + 2 ^ (h + 1) * (aV + bV) =
      (aV + bV) * (aV + bV) + (aV + bV) + 2 ^ (h + 1) * (2 ^ h - 1))
    (hD1 : D1 + P1 = P3 + P1 / 2 ^ h + 3 * 2 ^ (h - 2) + 2 ^ (2 * h) * s1b)
    (hW3 : (W3 + P2 + 2 ^ (2 * h) * s1b) % 2 ^ (3 * h - 1) = (D1 + 2 ^ h * P2) % 2 ^ (3 * h - 1))
    (hV4 : V4 = ((P1 % 2 ^ h + 2 ^ h * W3 +
      ((2 ^ (h - 1) - 1 - aHi) + 2 ^ (h - 1) * aV + 2 ^ (2 * h - 1) * aV + 2 ^ (3 * h - 1) * bV) +
      (1 - a0)) % 2 ^ (4 * h - 1) + 2 ^ (4 * h - 2)) % 2 ^ (4 * h - 1)) :
    a0 + 2 * V4 = (aV + 2 ^ h * bV) * (aV + 2 ^ h * bV) := by
  have hV4_lt : V4 < 2 ^ (4 * h - 1) := by rw [hV4]; exact Nat.mod_lt _ (Nat.pos_of_ne_zero (by positivity))
  have hx_lt : (aV + 2 ^ h * bV) * (aV + 2 ^ h * bV) < 2 ^ (4 * h) := by
    have h1 : aV + 2 ^ h * bV < 2 ^ (2 * h) := by
      have : 2 ^ (2 * h) = 2 ^ h * 2 ^ h := by rw [← pow_add, two_mul]
      nlinarith
    have h2 : 2 ^ (4 * h) = 2 ^ (2 * h) * 2 ^ (2 * h) := by rw [← pow_add]; congr 1; omega
    rw [h2]; exact Nat.mul_lt_mul'' h1 h1
  have hlhs_lt : a0 + 2 * V4 < 2 ^ (4 * h) := by
    have : 2 ^ (4 * h) = 2 * 2 ^ (4 * h - 1) := by
      conv_lhs => rw [show 4 * h = (4 * h - 1) + 1 by omega, pow_succ, Nat.mul_comm]
    omega
  -- Prove congruence mod 2^(4h) in ℤ!
  set M : Int := (2 : Int) ^ (4 * h)
  set H : Int := (2 : Int) ^ h
  set H1 : Int := (2 : Int) ^ (h - 1)
  set H2 : Int := (2 : Int) ^ (h - 2)
  have hH1 : H = 2 * H1 := by
    dsimp [H, H1]; conv_lhs => rw [show h = (h - 1) + 1 by omega, pow_succ]
    ring
  have hH2 : H1 = 2 * H2 := by
    dsimp [H1, H2]; conv_lhs => rw [show h - 1 = (h - 2) + 1 by omega, pow_succ]
    ring
  have hM : M = H * H * H * H := by
    dsimp [M, H]; rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
  have hM_half : (2 : Int) ^ (4 * h - 1) * 2 = M := by
    dsimp [M]; conv_rhs => rw [show 4 * h = (4 * h - 1) + 1 by omega, pow_succ]
  have hM_qtr : (2 : Int) ^ (4 * h - 2) * 4 = M := by
    dsimp [M]; conv_rhs => rw [show 4 * h = (4 * h - 2) + 2 by omega, pow_add]
    ring
  have h3h1 : (2 : Int) ^ (3 * h - 1) * H * 2 = M := by
    dsimp [M, H]; rw [← pow_add, ← pow_succ]; congr 1; omega
  -- Lift `hW3` to ∃ q1 : Int
  obtain ⟨q1, hq1⟩ : ∃ q1 : Int,
      ((W3 : Int) + P2 + (2 : Int) ^ (2 * h) * s1b) - (D1 + H * P2) = q1 * (2 : Int) ^ (3 * h - 1) := by
    set A1 := W3 + P2 + 2 ^ (2 * h) * s1b
    set B1 := D1 + 2 ^ h * P2
    have hdm1 : (2 : Int) ^ (3 * h - 1) * (A1 / 2 ^ (3 * h - 1) : Nat) + (A1 % 2 ^ (3 * h - 1) : Nat) = (A1 : Int) := by
      exact_mod_cast Nat.div_add_mod A1 (2 ^ (3 * h - 1))
    have hdm2 : (2 : Int) ^ (3 * h - 1) * (B1 / 2 ^ (3 * h - 1) : Nat) + (B1 % 2 ^ (3 * h - 1) : Nat) = (B1 : Int) := by
      exact_mod_cast Nat.div_add_mod B1 (2 ^ (3 * h - 1))
    have hmod_eq : ((A1 % 2 ^ (3 * h - 1) : Nat) : Int) = ((B1 % 2 ^ (3 * h - 1) : Nat) : Int) :=
      congrArg Nat.cast hW3
    have hA1 : (A1 : Int) = (W3 : Int) + P2 + (2 : Int) ^ (2 * h) * s1b := by
      simp only [A1, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hB1 : (B1 : Int) = (D1 : Int) + H * P2 := by
      simp only [B1, H, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    refine ⟨(A1 / 2 ^ (3 * h - 1) : Nat) - (B1 / 2 ^ (3 * h - 1) : Nat), ?_⟩
    rw [hA1] at hdm1; rw [hB1] at hdm2; rw [hmod_eq] at hdm1
    linarith
  -- Lift `hV4` to ∃ q2 : Int
  have hhi_le : aHi ≤ 2 ^ (h - 1) - 1 := by
    have : 2 ^ h = 2 * 2 ^ (h - 1) := by conv_lhs => rw [show h = (h - 1) + 1 by omega, pow_succ, Nat.mul_comm]
    omega
  obtain ⟨q2, hq2⟩ : ∃ q2 : Int,
      (V4 : Int) - ((P1 % 2 ^ h : Nat) + H * W3 +
        ((H1 - 1 - aHi) + H1 * aV + H1 * H * aV + H1 * H * H * bV) + (1 - a0) +
        (2 : Int) ^ (4 * h - 2)) = q2 * (2 : Int) ^ (4 * h - 1) := by
    have hV4' : V4 = (P1 % 2 ^ h + 2 ^ h * W3 +
        ((2 ^ (h - 1) - 1 - aHi) + 2 ^ (h - 1) * aV + 2 ^ (2 * h - 1) * aV + 2 ^ (3 * h - 1) * bV) +
        (1 - a0) + 2 ^ (4 * h - 2)) % 2 ^ (4 * h - 1) := by
      rw [hV4, Nat.mod_add_mod]
    set S := P1 % 2 ^ h + 2 ^ h * W3 +
        ((2 ^ (h - 1) - 1 - aHi) + 2 ^ (h - 1) * aV + 2 ^ (2 * h - 1) * aV + 2 ^ (3 * h - 1) * bV) +
        (1 - a0) + 2 ^ (4 * h - 2)
    have hdm := Nat.div_add_mod S (2 ^ (4 * h - 1))
    rw [← hV4'] at hdm
    refine ⟨-(S / 2 ^ (4 * h - 1) : Int), ?_⟩
    have h2h1 : (2 : Int) ^ (2 * h - 1) = H1 * H := by
      dsimp [H1, H]; rw [← pow_add]; congr 1; omega
    have h3h1' : (2 : Int) ^ (3 * h - 1) = H1 * H * H := by
      dsimp [H1, H]; rw [← pow_add, ← pow_add]; congr 1; omega
    have hcast : (S : Int) = (P1 % 2 ^ h : Nat) + H * W3 +
        ((H1 - 1 - aHi) + H1 * aV + H1 * H * aV + H1 * H * H * bV) + (1 - a0) +
        (2 : Int) ^ (4 * h - 2) := by
      dsimp only [S]
      have h1pow : 1 ≤ 2 ^ (h - 1) := Nat.one_le_pow _ _ (by decide)
      zify [ha0, h1pow, hhi_le]
      rw [h2h1, h3h1']
    have hdmZ : (2 : Int) ^ (4 * h - 1) * (S / 2 ^ (4 * h - 1) : Nat) + V4 = (S : Int) := by
      exact_mod_cast hdm
    rw [hcast] at hdmZ
    linarith
  -- Combine `P1 % 2^h + 2^h * (P1 / 2^h) = P1` and all equations in ℤ!
  have hP1_div : ((P1 % 2 ^ h : Nat) : Int) + H * (P1 / 2 ^ h : Nat) = P1 := by
    have := Nat.div_add_mod P1 (2 ^ h)
    have hZ : (2 : Int) ^ h * (P1 / 2 ^ h : Nat) + (P1 % 2 ^ h : Nat) = P1 := by exact_mod_cast this
    dsimp [H]; linarith
  have hD1Z : (D1 : Int) + P1 = P3 + (P1 / 2 ^ h : Nat) + 3 * H2 + H * H * s1b := by
    have h2h : (2 : Int) ^ (2 * h) = H * H := by dsimp [H]; rw [← pow_add, two_mul]
    have hZ : (D1 : Int) + P1 = P3 + (P1 / 2 ^ h : Nat) + 3 * (2 : Int) ^ (h - 2) + (2 : Int) ^ (2 * h) * s1b := by
      exact_mod_cast hD1
    rw [h2h] at hZ; exact hZ
  have hP1Z : 2 * (P1 : Int) + H * aV = aV * aV + aV + H * (H1 - 1) := by
    have h1pow : 1 ≤ 2 ^ (h - 1) := Nat.one_le_pow _ _ (by decide)
    zify [h1pow] at hP1; exact hP1
  have hP2Z : 2 * (P2 : Int) + 2 + H * bV = bV * bV + bV + H * (H1 - 1) := by
    have h1pow : 1 ≤ 2 ^ (h - 1) := Nat.one_le_pow _ _ (by decide)
    zify [h1pow] at hP2; exact hP2
  have hP3Z : 2 * (P3 : Int) + 2 + 2 * H * (aV + bV) =
      (aV + bV) * (aV + bV) + (aV + bV) + 2 * H * (H - 1) := by
    have h1pow : 1 ≤ 2 ^ h := Nat.one_le_pow _ _ (by decide)
    have hsh : (2 : Int) ^ (h + 1) = 2 * H := by dsimp [H]; rw [pow_succ]; ring
    zify [h1pow] at hP3; rw [hsh] at hP3; exact hP3
  have haZ : (aV : Int) = a0 + 2 * aHi := by exact_mod_cast ha_split
  have h2h_eq : (2 : Int) ^ (2 * h) = H * H := by dsimp [H]; rw [← pow_add, two_mul]
  rw [h2h_eq] at hq1
  -- Show `(a0 + 2 * V4 : Int) - (aV + H * bV)^2` is a multiple of `M = 2^(4h)`!
  have hdiff : ((a0 : Int) + 2 * V4) - ((aV : Int) + H * bV) * ((aV : Int) + H * bV) =
      (q2 + q1 + 1) * M := by
    -- Multiply `hq2` by 2, `hq1` by `2 * H`, `hD1Z` by `2 * H`, substitute `hP1Z, hP2Z, hP3Z`!
    have he1 : 2 * (V4 : Int) = 2 * ((P1 % 2 ^ h : Nat) : Int) + 2 * H * W3 +
        2 * ((H1 - 1 - aHi) + H1 * aV + H1 * H * aV + H1 * H * H * bV) + 2 * (1 - a0) +
        2 * (2 : Int) ^ (4 * h - 2) + q2 * M := by
      have := congrArg (· * 2) hq2
      dsimp only at this
      rw [mul_assoc q2, hM_half] at this
      linarith
    have he2 : 2 * H * (W3 : Int) = 2 * H * D1 + 2 * H * H * P2 - 2 * H * P2 - 2 * H * H * H * s1b + q1 * M := by
      have := congrArg (· * (H * 2)) hq1
      dsimp only at this
      rw [mul_assoc q1, ← mul_assoc ((2 : Int) ^ (3 * h - 1)), h3h1] at this
      linarith
    have he3 : 2 * H * (D1 : Int) = 2 * H * P3 + 2 * H * (P1 / 2 ^ h : Nat) + 6 * H * H2 +
        2 * H * H * H * s1b - 2 * H * P1 := by
      have := congrArg (2 * H * ·) hD1Z
      dsimp only at this
      linarith
    have he4 : 2 * ((P1 % 2 ^ h : Nat) : Int) + 2 * H * (P1 / 2 ^ h : Nat) = 2 * (P1 : Int) := by
      linarith [hP1_div]
    have h4h : 4 * H2 = H := by linarith [hH1, hH2]
    have hqtr : 2 * (2 : Int) ^ (4 * h - 2) = 2 * H2 * H * H * H := by
      have h1 : 2 * (2 : Int) ^ (4 * h - 2) * 2 = M := by linarith [hM_qtr]
      have h2 : 2 * H2 * H * H * H * 2 = M := by
        rw [hM]; linear_combination H * H * H * h4h
      linarith
    have hM_alt : M = 4 * H2 * H * H * H := by
      rw [hM]; linear_combination -(H * H * H) * h4h
    -- Now pure polynomial identity in `(a0, aHi, aV, bV, P1, P2, P3, H, H1, H2, M, q1, q2)`!
    have hP1_sol : 2 * (P1 : Int) = aV * aV + aV - H * aV + H * (H1 - 1) := by linarith
    have hP2_sol : 2 * (P2 : Int) = bV * bV + bV - H * bV + H * (H1 - 1) - 2 := by linarith
    have hP3_sol : 2 * (P3 : Int) = (aV + bV) * (aV + bV) + (aV + bV) - 2 * H * (aV + bV) + 2 * H * (H - 1) - 2 := by linarith
    -- Express `a0 + 2 * V4` solely in terms of `2*P1, 2*P2, 2*P3` and linear terms:
    have hcomb : (a0 : Int) + 2 * V4 =
        (1 - H) * (2 * P1) + (H * H - H) * (2 * P2) + H * (2 * P3) +
        6 * H * H2 + (a0 + 2 * (1 - a0) + 2 * (H1 - 1 - aHi)) +
        2 * H1 * aV + 2 * H1 * H * aV + 2 * H1 * H * H * bV +
        2 * H2 * H * H * H + (q2 + q1) * M := by
      linear_combination he1 + he2 + he3 + he4 + hqtr
    rw [hcomb, hP1_sol, hP2_sol, hP3_sol, haZ, hM_alt, hH1, hH2]
    ring
  -- Since `0 ≤ lhs < M` and `0 ≤ rhs < M` and `lhs - rhs = k * M`, we must have `k = 0`!
  have hM_pos : (0 : Int) < M := by positivity
  have hlhsZ : (0 : Int) ≤ (a0 : Int) + 2 * V4 ∧ (a0 : Int) + 2 * V4 < M :=
    ⟨by positivity, by dsimp only [M]; exact_mod_cast hlhs_lt⟩
  have hrhsZ : (0 : Int) ≤ ((aV : Int) + H * bV) * ((aV : Int) + H * bV) ∧
      ((aV : Int) + H * bV) * ((aV : Int) + H * bV) < M :=
    ⟨by positivity, by dsimp only [M, H]; exact_mod_cast hx_lt⟩
  have hk0 : q2 + q1 + 1 = 0 := by nlinarith
  have heqZ : ((a0 : Int) + 2 * V4) = ((aV : Int) + H * bV) * ((aV : Int) + H * bV) := by
    rw [hk0, zero_mul] at hdiff; linarith
  dsimp only [H] at heqZ
  exact_mod_cast heqZ

/-! ### Step-by-Step Semantics & Cancellation for `k2HeldV3Make` / `k2HeldV3Clear` -/

theorem k2Step3Make_spec (h : Nat) (xs dst pool : List Wire)
    (hh : 3 ≤ h) (hxs : xs.length = 2 * h) (hdst : dst.length = 4 * h)
    (hpool : k2PoolNeed h ≤ pool.length) (hnd : (xs ++ dst ++ pool).Nodup)
    (s : State) (m : List Bool) (hpool0 : AllZero pool s.basis) :
    let a := xs.take h
    let b := xs.drop h
    let dMid := (dst.drop (h + 1)).take (2 * h)
    let out := run (k2Step3Make h a b dst pool) m s
    out.phase = s.phase ∧
    (∀ w, w ∉ dMid → out.basis w = s.basis w) ∧
    (AllZero dMid s.basis →
      2 * regValue dMid out.basis + 2 + 2 ^ (h + 1) * (regValue a s.basis + regValue b s.basis) =
        (regValue a s.basis + regValue b s.basis) * (regValue a s.basis + regValue b s.basis) +
        (regValue a s.basis + regValue b s.basis) + 2 ^ (h + 1) * (2 ^ h - 1)) ∧
    (∀ m2, run (k2Step3Make h a b dst pool) m2 out = s) := by
  intro a b dMid out
  have hp_s3 : (3 * h + 1) + max (h - 2) (triCarryNeed (h - 1)) ≤ pool.length := by
    unfold k2PoolNeed at hpool; omega
  set t := pool.take (h + 1)
  set p3 := pool.drop (h + 1)
  set tmp3 := p3.take (2 * h)
  set p3a := p3.drop (2 * h)
  have ha_len : a.length = h := by simp [a, hxs]; omega
  have hb_len : b.length = h := by simp [b, hxs]; omega
  have ht_len : t.length = h + 1 := by simp [t]; omega
  have htmp3_len : tmp3.length = 2 * h := by simp [tmp3, p3]; omega
  have hdMid_len : dMid.length = 2 * h := by simp [dMid, hdst]; omega
  have hnd_pool : pool.Nodup := (List.sublist_append_of_sublist_right (List.Sublist.refl pool)).nodup hnd
  have hnd_ab_t : (a ++ b ++ t).Nodup := by
    rw [show a ++ b = xs from List.take_append_drop h xs]
    have hsub : (xs ++ t).Sublist (xs ++ dst ++ pool) := by
      simp only [List.append_assoc]
      exact (List.Sublist.refl xs).append (List.sublist_append_of_sublist_right (List.take_sublist _ _))
    exact hsub.nodup hnd
  have hnd_p3 : (t ++ tmp3 ++ p3a).Nodup := nodup_split3 pool (h + 1) (2 * h) hnd_pool
  have hnd_cp : (tmp3 ++ dMid).Nodup := by
    have hnd_dp : (dst ++ pool).Nodup := by
      simp only [List.append_assoc] at hnd
      exact (List.sublist_append_of_sublist_right (List.Sublist.refl _)).nodup hnd
    have hsub : (dMid ++ tmp3).Sublist (dst ++ pool) :=
      ((List.take_sublist _ _).trans (List.drop_sublist _ _)).append
        ((List.take_sublist _ _).trans (List.drop_sublist _ _))
    exact List.perm_append_comm.nodup_iff.mpr (hsub.nodup hnd_dp)
  have hdisj_d_p : ∀ w ∈ dMid, w ∉ xs ++ pool := by
    intro w hw hm
    have hperm : List.Perm ((xs ++ pool) ++ dst) (xs ++ dst ++ pool) := by
      simp only [List.append_assoc]
      exact List.Perm.append_left xs List.perm_append_comm
    exact (List.nodup_append.mp (hperm.nodup_iff.mpr hnd)).2.2 w hm w
      (List.mem_of_mem_drop (List.mem_of_mem_take hw)) rfl
  -- Group `k2Step3Make = mk ++ body ++ cl` where `mk = addOutOfPlace ++ ptriMake`, `body = copyReg`, `cl = ptriClear ++ uncomputeAddOop0T`!
  set mk := addOutOfPlace a b t ++ ptriNoTopFullHeldMake t tmp3 p3a
  set body := copyReg tmp3 dMid
  set cl := ptriNoTopFullHeldClear t tmp3 p3a ++ uncomputeAddOop0T a b t
  have hprog_eq : k2Step3Make h a b dst pool = mk ++ body ++ cl := by
    simp only [k2Step3Make, mk, body, cl, t, p3, tmp3, p3a, dMid, List.append_assoc]
  have hcancel_mk : ∀ (s' : State) (m1 m2 : List Bool), AllZero pool s'.basis →
      run cl m2 (run mk m1 s') = s' := by
    intro s' m1 m2 hp0'
    dsimp only [mk, cl]
    have hma : measurementCount (addOutOfPlace a b t) = 0 := by
      have hc := addOutOfPlace_counts a b t (by rw [ha_len, hb_len]) (by omega)
        (by intro e; rw [e] at ha_len; simp at ha_len; omega)
      simp [progCounts] at hc; exact hc.2.1
    rw [run_append (ptriNoTopFullHeldClear t tmp3 p3a), run_append (addOutOfPlace a b t), hma, List.take_zero, List.drop_zero]
    set s1' := run (addOutOfPlace a b t) [] s'
    obtain ⟨_, _, hout1'⟩ := addOutOfPlace_spec a b t (by rw [ha_len, hb_len]) (by omega)
      (by intro e; rw [e] at ha_len; simp at ha_len; omega) hnd_ab_t s' [] (fun w hw => hp0' w (List.mem_of_mem_take hw))
    have ht_disj : ∀ w ∈ tmp3 ++ p3a, w ∉ t := fun w hw hm =>
      (List.nodup_append.mp (by simpa only [List.append_assoc] using hnd_p3)).2.2 w hm w hw rfl
    rw [ptriNoTopFullHeld_cancel t tmp3 p3a (by omega) (by omega)
      (by rw [ht_len, show h + 1 - 3 = h - 2 by omega, show h + 1 - 2 = h - 1 by omega]; simp [p3a, p3]; omega) hnd_p3 s1' _ _
      (fun w hw => (hout1' w (ht_disj w (by simp [hw]))).trans (hp0' w (List.mem_of_mem_drop (List.mem_of_mem_take hw))))
      (fun w hw => (hout1' w (ht_disj w (by simp [hw]))).trans (hp0' w (List.mem_of_mem_drop (List.mem_of_mem_drop hw))))]
    exact addOutOfPlace_cancel a b t (by rw [ha_len, hb_len]) (by omega)
      (by intro e; rw [e] at ha_len; simp at ha_len; omega) hnd_ab_t s' [] _ (fun w hw => hp0' w (List.mem_of_mem_take hw))
  have hcl_wires : wires cl ⊆ (xs ++ pool).toFinset := by
    intro w hw
    simp only [cl, wires_append, Finset.mem_union] at hw
    simp only [List.mem_toFinset, List.mem_append]
    rcases hw with h1 | h2
    · have hm := ptriNoTopFullHeldClear_wires t tmp3 p3a (by omega) (by omega) h1
      simp only [List.mem_toFinset, List.mem_append] at hm
      rcases hm with (ht | ht2) | hp
      · right; exact List.mem_of_mem_take ht
      · right; exact List.mem_of_mem_drop (List.mem_of_mem_take ht2)
      · right; exact List.mem_of_mem_drop (List.mem_of_mem_drop hp)
    · have hm := uncomputeAddOop0T_wires a b t h2
      simp only [List.mem_toFinset, List.mem_append] at hm
      rcases hm with (hx | hx) | hp
      · left; exact List.mem_of_mem_take hx
      · left; exact List.mem_of_mem_drop hx
      · right; exact List.mem_of_mem_take hp
  -- Apply `run_conjugate_cancel`!
  have hconj := run_conjugate_cancel mk body cl s m (fun x y => hcancel_mk s x y hpool0)
    (by exact (copyReg_spec tmp3 dMid (by omega) hnd_cp _ _).1)
    (fun w hw => (copyReg_spec tmp3 dMid (by omega) hnd_cp _ _).2.2 w
      (fun hm => hdisj_d_p w hm (List.mem_toFinset.mp (hcl_wires hw))))
  dsimp only at hconj
  rw [← hprog_eq] at hconj
  set m1 := m.take (measurementCount mk)
  set s1 := run mk m1 s
  set s2 := run body ((m.drop (measurementCount mk)).take (measurementCount body)) s1
  have hmk_out : ∀ w, w ∉ pool → s1.basis w = s.basis w := by
    intro w hw
    dsimp only [s1, mk]
    have hma : measurementCount (addOutOfPlace a b t) = 0 := by
      have hc := addOutOfPlace_counts a b t (by rw [ha_len, hb_len]) (by omega)
        (by intro e; rw [e] at ha_len; simp at ha_len; omega)
      simp [progCounts] at hc; exact hc.2.1
    rw [run_append, hma, List.take_zero, List.drop_zero]
    obtain ⟨_, _, hout_a⟩ := addOutOfPlace_spec a b t (by rw [ha_len, hb_len]) (by omega)
      (by intro e; rw [e] at ha_len; simp at ha_len; omega) hnd_ab_t s [] (fun u hu => hpool0 u (List.mem_of_mem_take hu))
    have ht_disj : ∀ u ∈ tmp3 ++ p3a, u ∉ t := fun u hu hm =>
      (List.nodup_append.mp (by simpa only [List.append_assoc] using hnd_p3)).2.2 u hm u hu rfl
    obtain ⟨_, _, hout_p⟩ := ptriNoTopFullHeld_spec t tmp3 p3a (by omega) (by omega)
      (by rw [ht_len, show h + 1 - 3 = h - 2 by omega, show h + 1 - 2 = h - 1 by omega]; simp [p3a, p3]; omega)
      hnd_p3 _ m1
      (fun u hu => (hout_a u (ht_disj u (by simp [hu]))).trans (hpool0 u (List.mem_of_mem_drop (List.mem_of_mem_take hu))))
      (fun u hu => (hout_a u (ht_disj u (by simp [hu]))).trans (hpool0 u (List.mem_of_mem_drop (List.mem_of_mem_drop hu))))
    rw [hout_p w (fun hm => hw (by
      simp only [List.mem_append] at hm
      rcases hm with h | h
      · exact List.mem_of_mem_drop (List.mem_of_mem_take h)
      · exact List.mem_of_mem_drop (List.mem_of_mem_drop h)))]
    exact hout_a w (fun hm => hw (List.mem_of_mem_take hm))
  have hout_outside : ∀ w, w ∉ dMid → out.basis w = s.basis w := by
    intro w hw
    by_cases hclw : w ∈ wires cl
    · exact hconj.2.1 w hclw
    · rw [hconj.2.2 w hclw, (copyReg_spec tmp3 dMid (by omega) hnd_cp s1 _).2.2 w hw]
      by_cases hp : w ∈ pool
      · -- Wait: `w ∉ wires cl` and `w ∈ pool`: check if `w ∈ wires mk`!
        have hmk_w : wires mk ⊆ (xs ++ pool).toFinset := by
          intro u hu; simp only [mk, wires_append, Finset.mem_union] at hu
          simp only [List.mem_toFinset, List.mem_append]
          rcases hu with h1 | h2
          · have hm := addOutOfPlace_wires a b t h1; simp only [List.mem_toFinset, List.mem_append] at hm
            rcases hm with (hx | hx) | ht
            · left; exact List.mem_of_mem_take hx
            · left; exact List.mem_of_mem_drop hx
            · right; exact List.mem_of_mem_take ht
          · have hm := ptriNoTopFullHeldMake_wires t tmp3 p3a (by omega) (by omega) h2
            simp only [List.mem_toFinset, List.mem_append] at hm
            rcases hm with (ht | ht2) | hp'
            · right; exact List.mem_of_mem_take ht
            · right; exact List.mem_of_mem_drop (List.mem_of_mem_take ht2)
            · right; exact List.mem_of_mem_drop (List.mem_of_mem_drop hp')
        -- Even simpler: `run cl [] s1 = s`! Since `w ∉ wires cl`, `s.basis w = (run cl [] s1).basis w = s1.basis w`!
        have hcan := hcancel_mk s m1 [] hpool0
        have := congrArg (fun st => st.basis w) hcan
        dsimp only at this
        rw [run_preserves_outside cl [] s1 w hclw] at this
        exact this
      · exact hmk_out w hp
  refine ⟨hconj.1, hout_outside, ?_, ?_⟩
  · intro hd0
    have hdMid_not_cl : ∀ w ∈ dMid, w ∉ wires cl := fun w hw hcw =>
      hdisj_d_p w hw (List.mem_toFinset.mp (hcl_wires hcw))
    have hreg_out : regValue dMid out.basis = regValue tmp3 s1.basis := by
      rw [regValue_congr dMid out.basis s2.basis (fun w hw => hconj.2.2 w (hdMid_not_cl w hw))]
      exact copyReg_allZero_regValue tmp3 dMid (by omega) hnd_cp s1 _
        (fun w hw => (hmk_out w (fun hp => hdisj_d_p w hw (by simp [hp]))).trans (hd0 w hw))
    rw [hreg_out]
    dsimp only [s1, mk]
    have hma : measurementCount (addOutOfPlace a b t) = 0 := by
      have hc := addOutOfPlace_counts a b t (by rw [ha_len, hb_len]) (by omega)
        (by intro e; rw [e] at ha_len; simp at ha_len; omega)
      simp [progCounts] at hc; exact hc.2.1
    rw [run_append, hma, List.take_zero, List.drop_zero]
    obtain ⟨_, ht_val, hout_a⟩ := addOutOfPlace_spec a b t (by rw [ha_len, hb_len]) (by omega)
      (by intro e; rw [e] at ha_len; simp at ha_len; omega) hnd_ab_t s [] (fun u hu => hpool0 u (List.mem_of_mem_take hu))
    have ht_disj : ∀ u ∈ tmp3 ++ p3a, u ∉ t := fun u hu hm =>
      (List.nodup_append.mp (by simpa only [List.append_assoc] using hnd_p3)).2.2 u hm u hu rfl
    obtain ⟨_, hp3_val, _⟩ := ptriNoTopFullHeld_spec t tmp3 p3a (by omega) (by omega)
      (by rw [ht_len, show h + 1 - 3 = h - 2 by omega, show h + 1 - 2 = h - 1 by omega]; simp [p3a, p3]; omega)
      hnd_p3 _ m1
      (fun u hu => (hout_a u (ht_disj u (by simp [hu]))).trans (hpool0 u (List.mem_of_mem_drop (List.mem_of_mem_take hu))))
      (fun u hu => (hout_a u (ht_disj u (by simp [hu]))).trans (hpool0 u (List.mem_of_mem_drop (List.mem_of_mem_drop hu))))
    rw [ht_val, ht_len, Nat.add_sub_cancel] at hp3_val
    exact hp3_val
  · intro m2
    have hout_pool0 : AllZero pool out.basis := fun w hw =>
      (hout_outside w (fun hm => hdisj_d_p w hm (by simp [hw]))).trans (hpool0 w hw)
    have hconj2 := run_conjugate_cancel mk body cl out m2 (fun x y => hcancel_mk out x y hout_pool0)
      (by exact (copyReg_spec tmp3 dMid (by omega) hnd_cp _ _).1)
      (fun w hw => (copyReg_spec tmp3 dMid (by omega) hnd_cp _ _).2.2 w
        (fun hm => hdisj_d_p w hm (List.mem_toFinset.mp (hcl_wires hw))))
    dsimp only at hconj2
    rw [← hprog_eq] at hconj2
    -- Cleanly prove `regValue tmp3 (run mk m2' out).basis = regValue tmp3 s1.basis` directly!
    have htmp3_eq : ∀ w ∈ tmp3, (run mk (m2.take (measurementCount mk)) out).basis w = s1.basis w := by
      have hma : measurementCount (addOutOfPlace a b t) = 0 := by
        have hc := addOutOfPlace_counts a b t (by rw [ha_len, hb_len]) (by omega)
          (by intro e; rw [e] at ha_len; simp at ha_len; omega)
        simp [progCounts] at hc; exact hc.2.1
      have ha_out : regValue a out.basis = regValue a s.basis :=
        regValue_congr a _ _ (fun w hw => hout_outside w (fun hm => hdisj_d_p w hm (by simp [List.mem_of_mem_take hw])))
      have hb_out : regValue b out.basis = regValue b s.basis :=
        regValue_congr b _ _ (fun w hw => hout_outside w (fun hm => hdisj_d_p w hm (by simp [List.mem_of_mem_drop hw])))
      have hval_mk : ∀ (st : State) (mb : List Bool), AllZero pool st.basis →
          2 * regValue tmp3 (run mk mb st).basis + 2 + 2 ^ (h + 1) * (regValue a st.basis + regValue b st.basis) =
            (regValue a st.basis + regValue b st.basis) * (regValue a st.basis + regValue b st.basis) +
            (regValue a st.basis + regValue b st.basis) + 2 ^ (h + 1) * (2 ^ h - 1) := by
        intro st mb hp0
        dsimp only [mk]
        rw [run_append, hma, List.take_zero, List.drop_zero]
        obtain ⟨_, ht_v, hout_a⟩ := addOutOfPlace_spec a b t (by rw [ha_len, hb_len]) (by omega)
          (by intro e; rw [e] at ha_len; simp at ha_len; omega) hnd_ab_t st [] (fun u hu => hp0 u (List.mem_of_mem_take hu))
        have ht_disj : ∀ u ∈ tmp3 ++ p3a, u ∉ t := fun u hu hm =>
          (List.nodup_append.mp (by simpa only [List.append_assoc] using hnd_p3)).2.2 u hm u hu rfl
        obtain ⟨_, hp3_v, _⟩ := ptriNoTopFullHeld_spec t tmp3 p3a (by omega) (by omega)
          (by rw [ht_len, show h + 1 - 3 = h - 2 by omega, show h + 1 - 2 = h - 1 by omega]; simp [p3a, p3]; omega)
          hnd_p3 _ mb
          (fun u hu => (hout_a u (ht_disj u (by simp [hu]))).trans (hp0 u (List.mem_of_mem_drop (List.mem_of_mem_take hu))))
          (fun u hu => (hout_a u (ht_disj u (by simp [hu]))).trans (hp0 u (List.mem_of_mem_drop (List.mem_of_mem_drop hu))))
        rw [ht_v, ht_len, Nat.add_sub_cancel] at hp3_v
        exact hp3_v
      have hv1 := hval_mk s m1 hpool0
      have hv2 := hval_mk out (m2.take (measurementCount mk)) hout_pool0
      rw [ha_out, hb_out] at hv2
      dsimp only [s1]
      exact regValue_inj tmp3 _ _ (by omega)
    apply state_ext
    · exact hconj2.1.trans hconj.1
    · intro w
      by_cases hw : w ∈ dMid
      · have hw_ncl : w ∉ wires cl := fun hcw => hdisj_d_p w hw (List.mem_toFinset.mp (hcl_wires hcw))
        rw [hconj2.2.2 w hw_ncl]
        -- `body = copyReg tmp3 dMid` XORs `tmp3[i]` into `dMid[i]` twice!
        have hidx : ∃ i, ∃ hi : i < dMid.length, dMid[i]'hi = w := List.mem_iff_getElem.mp hw
        obtain ⟨i, hi, rfl⟩ := hidx
        have hcp2 := (copyReg_spec tmp3 dMid (by omega) hnd_cp (run mk (m2.take (measurementCount mk)) out)
          ((m2.drop (measurementCount mk)).take (measurementCount body))).2.1 i (by omega)
        have hcp1 := (copyReg_spec tmp3 dMid (by omega) hnd_cp s1
          ((m.drop (measurementCount mk)).take (measurementCount body))).2.1 i (by omega)
        have hd_s1 : (run mk (m2.take (measurementCount mk)) out).basis (dMid[i]'hi) = out.basis (dMid[i]'hi) := by
          have hmk_w : dMid[i]'hi ∉ wires mk := by
            intro hm; apply hdisj_d_p (dMid[i]'hi) (List.getElem_mem hi)
            simp only [mk, wires_append, Finset.mem_union] at hm
            rcases hm with h1 | h2
            · have h' := addOutOfPlace_wires a b t h1; simp only [List.mem_toFinset, List.mem_append] at h'
              rcases h' with (hx | hx) | ht
              · exact List.mem_append_left _ (List.mem_of_mem_take hx)
              · exact List.mem_append_left _ (List.mem_of_mem_drop hx)
              · exact List.mem_append_right _ (List.mem_of_mem_take ht)
            · have h' := ptriNoTopFullHeldMake_wires t tmp3 p3a (by omega) (by omega) h2
              simp only [List.mem_toFinset, List.mem_append] at h'
              rcases h' with (ht | ht2) | hp'
              · exact List.mem_append_right _ (List.mem_of_mem_take ht)
              · exact List.mem_append_right _ (List.mem_of_mem_drop (List.mem_of_mem_take ht2))
              · exact List.mem_append_right _ (List.mem_of_mem_drop (List.mem_of_mem_drop hp'))
          exact run_preserves_outside mk _ out _ hmk_w
        have hd_s1' : s1.basis (dMid[i]'hi) = s.basis (dMid[i]'hi) :=
          hmk_out _ (fun hp => hdisj_d_p _ (List.getElem_mem hi) (by simp [hp]))
        rw [hcp2, hd_s1, hconj.2.2 _ hw_ncl, hcp1, hd_s1', htmp3_eq _ (List.getElem_mem _)]
        cases s.basis (dMid[i]'hi) <;> cases s1.basis (tmp3[i]'(by omega)) <;> rfl
      · exact (by
          have hcan_out : ∀ w, w ∉ dMid → (run (k2Step3Make h a b dst pool) m2 out).basis w = out.basis w := by
            intro u hu
            by_cases hclw : u ∈ wires cl
            · exact hconj2.2.1 u hclw
            · rw [hconj2.2.2 u hclw, (copyReg_spec tmp3 dMid (by omega) hnd_cp _ _).2.2 u hu]
              have hcan := hcancel_mk out (m2.take (measurementCount mk)) [] hout_pool0
              have := congrArg (fun st => st.basis u) hcan
              dsimp only at this
              rwa [run_preserves_outside cl [] _ u hclw] at this
          rw [hcan_out w hw, hout_outside w hw])

theorem k2HeldV3Make_spec (h : Nat) (xs dst pool : List Wire)
    (hh : 3 ≤ h) (hxs : xs.length = 2 * h) (hdst : dst.length = 4 * h)
    (hpool : k2PoolNeed h ≤ pool.length) (hnd : (xs ++ dst ++ pool).Nodup)
    (s : State) (m : List Bool)
    (hdst0 : AllZero dst s.basis) (hpool0 : AllZero pool s.basis) :
    let out := run (k2HeldV3Make xs dst pool) m s
    out.phase = s.phase ∧
    regValue dst out.basis = regValue xs s.basis * regValue xs s.basis ∧
    AllZero pool out.basis ∧
    (∀ w, w ∉ dst → out.basis w = s.basis w) := by
  have hh_eq : xs.length / 2 = h := by omega
  set a := xs.take h
  set b := xs.drop h
  have ha_len : a.length = h := by simp [a, hxs]; omega
  have hb_len : b.length = h := by simp [b, hxs]; omega
  have hp_s3 : (3 * h + 1) + max (h - 2) (triCarryNeed (h - 1)) ≤ pool.length := by
    unfold k2PoolNeed at hpool; omega
  have hp_s2 : (4 * h - 1) + max (h - 3) (triCarryNeed (h - 2)) ≤ pool.length := by
    unfold k2PoolNeed at hpool; omega
  have hp_s4 : 6 * h - 2 ≤ pool.length := by unfold k2PoolNeed at hpool; omega
  have htri_le : triCarryNeed (h - 2) ≤ triCarryNeed (h - 1) := by
    unfold triCarryNeed; exact Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
  obtain ⟨h1a, h1b, h1c, h1d, h1e⟩ := k2Step1_nodups h xs dst pool hh hxs hdst hpool hnd
  obtain ⟨h2a, h2b, h2c, h2d⟩ := k2Step2_nodups h xs dst pool hh hxs hdst hpool hnd
  obtain ⟨h4a, h4b, h4c, h4d, h4e⟩ := k2Step4_nodups h xs dst pool hh hxs hdst hpool hnd
  have hdisj_dst_xp : ∀ w ∈ dst, w ∉ xs ++ pool := fun w hw hm => by
    have hperm : List.Perm ((xs ++ pool) ++ dst) (xs ++ dst ++ pool) := by
      simp only [List.append_assoc]; exact List.Perm.append_left xs List.perm_append_comm
    exact (List.nodup_append.mp (hperm.nodup_iff.mpr hnd)).2.2 w hm w hw rfl
  have hdisj_pool_xd : ∀ w ∈ pool, w ∉ xs ++ dst := fun w hw hm =>
    (List.nodup_append.mp hnd).2.2 w hm w hw rfl
  have hnd_dst : dst.Nodup :=
    ((List.sublist_append_of_sublist_right (List.Sublist.refl dst)).trans (List.sublist_append_left _ _)).nodup hnd
  -- Split execution into the 4 steps!
  rw [k2HeldV3Make, hh_eq]
  rw [run_append, run_append, run_append]
  set pS3 := k2Step3Make h a b dst pool
  set pS1 := k2Step1Make h a dst pool
  set pS2 := k2Step2Make h b dst pool
  set pS4 := k2Step4Make h a b dst pool
  set m3 := ((m.take (measurementCount (pS3 ++ pS1 ++ pS2))).take (measurementCount (pS3 ++ pS1))).take (measurementCount pS3)
  set m1 := ((m.take (measurementCount (pS3 ++ pS1 ++ pS2))).take (measurementCount (pS3 ++ pS1))).drop (measurementCount pS3)
  set m2 := (m.take (measurementCount (pS3 ++ pS1 ++ pS2))).drop (measurementCount (pS3 ++ pS1))
  set m4 := m.drop (measurementCount (pS3 ++ pS1 ++ pS2))
  set s3 := run pS3 m3 s
  set s1 := run pS1 m1 s3
  set s2 := run pS2 m2 s1
  set s4 := run pS4 m4 s2
  -- STEP 3 (`s → s3`):
  obtain ⟨hp3, hout3, hP3_eq, _⟩ := k2Step3Make_spec h xs dst pool hh hxs hdst hpool hnd s m3 hpool0
  set dMid := (dst.drop (h + 1)).take (2 * h)
  have hP3 := hP3_eq (fun w hw => hdst0 w (List.mem_of_mem_drop (List.mem_of_mem_take hw)))
  set P3 := regValue dMid s3.basis
  have hs3_pool0 : AllZero pool s3.basis := fun w hw =>
    (hout3 w (fun hm => hdisj_dst_xp w (List.mem_of_mem_drop (List.mem_of_mem_take hm)) (by simp [hw]))).trans (hpool0 w hw)
  have hs3_xs : ∀ w ∈ xs, s3.basis w = s.basis w := fun w hw =>
    hout3 w (fun hm => hdisj_dst_xp w (List.mem_of_mem_drop (List.mem_of_mem_take hm)) (by simp [hw]))
  have hs3_dst_out : ∀ w ∈ dst, w ∉ dMid → s3.basis w = false := fun w hw hm =>
    (hout3 w hm).trans (hdst0 w hw)
  -- STEP 1 (`s3 → s1`): use `run_conjugate_cancel` on `prawMake ++ body1 ++ prawClear`!
  set tmp1 := pool.take (2 * h - 2)
  set nH1 := max (h - 3) (triCarryNeed (h - 1))
  set p1Held := (pool.drop (2 * h - 2)).take nH1
  set p1Tail := (pool.drop (2 * h - 2)).drop nH1
  set dstBor := dst.headD 0 :: dst.drop (3 * h + 3)
  set p1Body := p1Tail ++ dstBor
  set one1 := p1Body.headD 0
  set one2 := (p1Body.drop 1).headD 0
  set cs1 := (p1Body.drop 2).take (2 * h - 1)
  set dLo := (dst.drop 1).take h
  set d3h1 := (dst.drop (3 * h + 1)).headD 0
  set d3h2 := (dst.drop (3 * h + 2)).headD 0
  set mk1 := prawNoTopFullHeldMake a tmp1 p1Held
  set b1 := k2Step1BodyMake h tmp1 dst p1Body
  set cl1 := prawNoTopFullHeldClear a tmp1 p1Held
  have hnd_dst_sp : ((dLo ++ dMid ++ [d3h1, d3h2]) ++ dstBor).Nodup :=
    (dst_active_bor_perm h dst hh hdst).nodup_iff.mpr hnd_dst
  have hp1Tail_len : h + 3 ≤ p1Tail.length := by simp [p1Tail, nH1]; omega
  have hp1B_len : 2 * h + 1 ≤ p1Body.length := by simp [p1Body, p1Tail, dstBor, nH1, hdst]; omega
  have hnd_p_sp : (tmp1 ++ p1Held ++ p1Tail).Nodup :=
    nodup_split3 pool (2 * h - 2) nH1 ((List.sublist_append_of_sublist_right (List.Sublist.refl _)).nodup hnd)
  have hnd_p1B : p1Body.Nodup := by
    have hnd_dp : (dst ++ pool).Nodup := by
      simp only [List.append_assoc] at hnd
      exact (List.sublist_append_of_sublist_right (List.Sublist.refl _)).nodup hnd
    have hsub : (dstBor ++ p1Tail).Sublist (dst ++ pool) := by
      have hbd : dstBor.Sublist dst := by
        have h1 : dst = dst.headD 0 :: dst.drop 1 := by
          cases dst with | nil => simp at hdst; omega | cons _ _ => rfl
        rw [h1]
        exact List.Sublist.cons₂ _ (by
          rw [show 3 * h + 3 = 1 + (3 * h + 2) by omega, ← List.drop_drop]; exact List.drop_sublist _ _)
      exact hbd.append ((List.drop_sublist _ _).trans (List.drop_sublist _ _))
    exact List.perm_append_comm.nodup_iff.mpr (hsub.nodup hnd_dp)
  have hp1B_disj_act : ∀ w ∈ p1Body, w ∉ dLo ++ dMid ++ [d3h1, d3h2] := fun w hw hm => by
    rcases List.mem_append.mp hw with hp | hd
    · exact hdisj_pool_xd w (List.mem_of_mem_drop (List.mem_of_mem_drop hp)) (List.mem_append_right xs (by
        simp only [List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hm
        rcases hm with (h | h) | rfl | rfl
        · exact List.mem_of_mem_drop (List.mem_of_mem_take h)
        · exact List.mem_of_mem_drop (List.mem_of_mem_take h)
        · exact headD_drop_mem dst (3 * h + 1) (by omega)
        · exact headD_drop_mem dst (3 * h + 2) (by omega)))
    · exact (List.nodup_append.mp hnd_dst_sp).2.2 w hm w hd rfl
  have hp1B_disj_tmpH : ∀ w ∈ p1Body, w ∉ a ++ tmp1 ++ p1Held := fun w hw hm => by
    rcases List.mem_append.mp hw with hp | hd
    · simp only [List.mem_append] at hm
      rcases hm with (hx | ht) | hph
      · exact hdisj_pool_xd w (List.mem_of_mem_drop (List.mem_of_mem_drop hp)) (by simp [List.mem_of_mem_take hx])
      · exact (List.nodup_append.mp hnd_p_sp).2.2 w (by simp [ht]) w hp rfl
      · exact (List.nodup_append.mp hnd_p_sp).2.2 w (by simp [hph]) w hp rfl
    · exact hdisj_dst_xp w (dst_bor_mem h dst hh hdst hd) (by
        simp only [List.mem_append] at hm ⊢
        rcases hm with (hx | ht) | hph
        · left; exact List.mem_of_mem_take hx
        · right; exact List.mem_of_mem_take ht
        · right; exact List.mem_of_mem_drop (List.mem_of_mem_take hph))
  have hcl1_w : wires cl1 ⊆ (a ++ tmp1 ++ p1Held).toFinset :=
    prawNoTopFullHeldClear_wires a tmp1 p1Held (by omega) (by simp [tmp1]; omega)
  have hp1B_disj_cl1 : ∀ w ∈ dLo ++ dMid ++ [d3h1, d3h2] ++ [one1, one2] ++ cs1, w ∉ a ++ tmp1 ++ p1Held := by
    intro w hw hm
    simp only [List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hw
    rcases hw with (((hwd | hwd) | (rfl | rfl)) | (rfl | rfl)) | hwcs
    · exact hdisj_dst_xp w (List.mem_of_mem_drop (List.mem_of_mem_take hwd)) (by
        simp only [List.mem_append] at hm ⊢
        rcases hm with (hx | ht) | hp
        · left; exact List.mem_of_mem_take hx
        · right; exact List.mem_of_mem_take ht
        · right; exact List.mem_of_mem_drop (List.mem_of_mem_take hp))
    · exact hdisj_dst_xp w (List.mem_of_mem_drop (List.mem_of_mem_take hwd)) (by
        simp only [List.mem_append] at hm ⊢
        rcases hm with (hx | ht) | hp
        · left; exact List.mem_of_mem_take hx
        · right; exact List.mem_of_mem_take ht
        · right; exact List.mem_of_mem_drop (List.mem_of_mem_take hp))
    · exact hdisj_dst_xp d3h1 (headD_drop_mem dst (3 * h + 1) (by omega)) (by
        simp only [List.mem_append] at hm ⊢
        rcases hm with (hx | ht) | hp
        · left; exact List.mem_of_mem_take hx
        · right; exact List.mem_of_mem_take ht
        · right; exact List.mem_of_mem_drop (List.mem_of_mem_take hp))
    · exact hdisj_dst_xp d3h2 (headD_drop_mem dst (3 * h + 2) (by omega)) (by
        simp only [List.mem_append] at hm ⊢
        rcases hm with (hx | ht) | hp
        · left; exact List.mem_of_mem_take hx
        · right; exact List.mem_of_mem_take ht
        · right; exact List.mem_of_mem_drop (List.mem_of_mem_take hp))
    · exact hp1B_disj_tmpH one1 (headD_drop_mem p1Body 0 (by omega)) hm
    · exact hp1B_disj_tmpH one2 (headD_drop_mem p1Body 1 (by omega)) hm
    · exact hp1B_disj_tmpH w (List.mem_of_mem_drop (List.mem_of_mem_take hwcs)) hm
  -- Trace `b1` on ANY state `st1` where `p1Body` is zero, `dLo`, `d3h1`, `d3h2` are zero, and `tmp1` holds `P1`!
  have hb1_spec : ∀ (st1 : State) (mb : List Bool),
      AllZero p1Body st1.basis → AllZero dLo st1.basis →
      st1.basis d3h1 = false → st1.basis d3h2 = false →
      regValue dMid st1.basis + regValue (tmp1.drop h) st1.basis + 3 * 2 ^ (h - 2) < 2 ^ (2 * h) →
      let out1 := run b1 mb st1
      out1.phase = st1.phase ∧
      (∀ w, w ∉ dLo ++ dMid ++ [d3h1, d3h2] → out1.basis w = st1.basis w) ∧
      regValue dLo out1.basis = regValue tmp1 st1.basis % 2 ^ h ∧
      regValue dMid out1.basis + regValue tmp1 st1.basis =
        regValue dMid st1.basis + regValue tmp1 st1.basis / 2 ^ h + 3 * 2 ^ (h - 2) +
          2 ^ (2 * h) * b2n (out1.basis d3h1) ∧
      out1.basis d3h2 = out1.basis d3h1 := by
    intro st1 mb hp1B0 hdLo0 hd310 hd320 hnoovf
    have htmp1_len : tmp1.length = 2 * h - 2 := by simp [tmp1]; omega
    have hdMid_len : dMid.length = 2 * h := by simp [dMid, hdst]; omega
    have hdLo_len : dLo.length = h := by simp [dLo, hdst]; omega
    have hcs1_len : cs1.length = 2 * h - 1 := by simp [cs1, p1Body, p1Tail, dstBor, nH1, hdst]; omega
    have ho1o2_cs1 : ([one1, one2] ++ cs1).Nodup :=
      (((List.Sublist.refl _).append (List.take_sublist _ _)).trans (headD_pair_sublist p1Body (by omega))).nodup hnd_p1B
    have ho1o2 : one1 ≠ one2 := by
      have hsub : [one1, one2].Sublist ([one1, one2] ++ cs1) := List.sublist_append_left _ _
      exact nodup2 (hsub.nodup ho1o2_cs1)
    have ho1_not_d : one1 ∉ dLo ++ dMid ++ [d3h1, d3h2] := hp1B_disj_act one1 (headD_drop_mem p1Body 0 (by omega))
    have ho2_not_d : one2 ∉ dLo ++ dMid ++ [d3h1, d3h2] := hp1B_disj_act one2 (headD_drop_mem p1Body 1 (by omega))
    have hdLo_disj_mid : ∀ w ∈ dMid ++ [d3h1, d3h2], w ∉ dLo := by
      intro w hw hm
      have hsub : (dLo ++ dMid ++ [d3h1, d3h2]).Sublist dst := by
        have h1 : (dLo ++ (dst.drop (h + 1))).Sublist (dst.drop 1) := by
          have := (List.take_append_drop h (dst.drop 1)).symm
          rw [List.drop_drop, show 1 + h = h + 1 by omega] at this
          rw [this]
        have h2 : (dMid ++ [d3h1, d3h2]).Sublist (dst.drop (h + 1)) := by
          have hsp := (List.take_append_drop (2 * h) (dst.drop (h + 1))).symm
          rw [List.drop_drop, show h + 1 + 2 * h = 3 * h + 1 by omega] at hsp
          have hp := headD_pair_sublist (dst.drop (3 * h + 1)) (by simp [hdst]; omega)
          rw [show ((dst.drop (3 * h + 1)).drop 1).headD 0 = d3h2 by dsimp [d3h2]; rw [List.drop_drop]] at hp
          exact (((List.Sublist.refl _).append ((List.sublist_append_left _ _).trans hp)).trans
            (by rw [← hsp]))
        simpa only [List.append_assoc] using (((List.Sublist.refl dLo).append h2).trans h1).trans (List.drop_sublist 1 dst)
      exact (List.nodup_append.mp (by simpa only [List.append_assoc] using hsub.nodup hnd_dst)).2.2 w hm w hw rfl
    -- Step through the 6 subprograms of `b1`!
    dsimp only [b1, k2Step1BodyMake]
    have hm_cp : measurementCount (copyReg (tmp1.take h) dLo) = 0 := by
      have hc := copyReg_counts (tmp1.take h) dLo (by simp [htmp1_len, hdLo_len]; omega)
      simp [progCounts] at hc; exact hc.2.1
    have hm_x2 : measurementCount [.X one1, .X one2] = 0 := rfl
    rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc,
        run_append, hm_cp, List.take_zero, List.drop_zero,
        run_append, hm_x2, List.take_zero, List.drop_zero,
        run_append, run_append, hm_x2, List.take_zero, List.drop_zero, run_append]
    set u1 := run (copyReg (tmp1.take h) dLo) [] st1
    obtain ⟨hpu1, _, hou1⟩ := copyReg_spec (tmp1.take h) dLo (by simp [htmp1_len, hdLo_len]; omega) h1b st1 []
    have hu1_dLo : regValue dLo u1.basis = regValue (tmp1.take h) st1.basis :=
      copyReg_allZero_regValue (tmp1.take h) dLo (by simp [htmp1_len, hdLo_len]; omega) h1b st1 [] hdLo0
    set u2 := run [.X one1, .X one2] [] u1
    have hu2_o1 : u2.basis one1 = true := by
      have hu1_o1 : u1.basis one1 = false :=
        (hou1 one1 (fun hm => ho1_not_d (by simp [hm]))).trans (hp1B0 one1 (headD_drop_mem p1Body 0 (by omega)))
      simp [u2, run, writeBit_ne _ ho1o2, writeBit_self, hu1_o1]
    have hu2_o2 : u2.basis one2 = true := by
      have hu1_o2 : u1.basis one2 = false :=
        (hou1 one2 (fun hm => ho2_not_d (by simp [hm]))).trans (hp1B0 one2 (headD_drop_mem p1Body 1 (by omega)))
      simp [u2, run, writeBit_self, writeBit_ne _ ho1o2.symm, hu1_o2]
    have hu2_out : ∀ w, w ≠ one1 → w ≠ one2 → u2.basis w = u1.basis w := fun w h1 h2 => by
      simp [u2, run, writeBit_ne _ h1, writeBit_ne _ h2]
    have hu2_cs10 : AllZero cs1 u2.basis := fun w hw => by
      have h1 : w ≠ one1 := fun he => (List.nodup_cons.mp ho1o2_cs1).1 (by rw [← he]; simp [hw])
      have h2 : w ≠ one2 := fun he => (List.nodup_cons.mp (List.nodup_cons.mp ho1o2_cs1).2).1 (by rw [← he]; simp [hw])
      have hwp : w ∈ p1Body := List.mem_of_mem_drop (List.mem_of_mem_take hw)
      rw [hu2_out w h1 h2, hou1 w (fun hm => hp1B_disj_act w hwp (by simp [hm]))]
      exact hp1B0 w hwp
    set pAdd := addGidney (tmp1.drop h ++ [one1, one2]) dMid cs1 none none
    set u3 := run pAdd (mb.take (measurementCount pAdd)) u2
    obtain ⟨hpu3, hvu3, hou3⟩ := addGidney_spec (tmp1.drop h ++ [one1, one2]) dMid cs1 none none
      (by simpa using h1c) (by intro e; rw [e] at hdMid_len; simp at hdMid_len; omega) (by simp [htmp1_len, hdMid_len]; omega)
      (by omega) u2 _ hu2_cs10 (fun _ h => nomatch h)
    dsimp only at hvu3
    have hu2_dMid : regValue dMid u2.basis = regValue dMid st1.basis :=
      regValue_congr dMid _ _ (fun w hw =>
        (hu2_out w (fun he => ho1_not_d (by rw [← he]; simp [hw])) (fun he => ho2_not_d (by rw [← he]; simp [hw]))).trans
        (hou1 w (hdLo_disj_mid w (by simp [hw]))))
    have hu2_src : regValue (tmp1.drop h ++ [one1, one2]) u2.basis =
        regValue (tmp1.drop h) st1.basis + 3 * 2 ^ (h - 2) := by
      rw [regValue_append, regValue_cons, regValue_cons, regValue_nil, hu2_o1, hu2_o2]
      have hlen_dh : (tmp1.drop h).length = h - 2 := by simp [htmp1_len]; omega
      rw [hlen_dh, regValue_congr (tmp1.drop h) u2.basis st1.basis (fun w hw => by
        have hnw1 : w ≠ one1 := fun he => hp1B_disj_tmpH one1 (headD_drop_mem p1Body 0 (by omega)) (by rw [← he]; simp [List.mem_of_mem_drop hw])
        have hnw2 : w ≠ one2 := fun he => hp1B_disj_tmpH one2 (headD_drop_mem p1Body 1 (by omega)) (by rw [← he]; simp [List.mem_of_mem_drop hw])
        rw [hu2_out w hnw1 hnw2, hou1 w (fun hm => hdisj_dst_xp w (List.mem_of_mem_drop (List.mem_of_mem_take hm))
          (by simp [List.mem_of_mem_take (List.mem_of_mem_drop hw)]))] )]
      simp [b2n]; ring
    rw [hu2_dMid, hu2_src, hdMid_len, Nat.add_zero, ← Nat.add_assoc, Nat.mod_eq_of_lt hnoovf] at hvu3
    set u4 := run [.X one1, .X one2] [] u3
    have hu4_out : ∀ w, w ≠ one1 → w ≠ one2 → u4.basis w = u3.basis w := fun w h1 h2 => by
      simp [u4, run, writeBit_ne _ h1, writeBit_ne _ h2]
    have hu4_o1 : u4.basis one1 = st1.basis one1 := by
      have ho3_1 : u3.basis one1 = u2.basis one1 :=
        hou3 one1 (by simp only [Option.toList_none, List.append_nil]; exact fun hm => ho1_not_d (by simp [hm]))
      simp only [u4, run, writeBit_ne _ ho1o2, writeBit_self, ho3_1, hu2_o1, Bool.not_true,
        hp1B0 one1 (headD_drop_mem p1Body 0 (by omega))]
    have hu4_o2 : u4.basis one2 = st1.basis one2 := by
      have ho3_2 : u3.basis one2 = u2.basis one2 :=
        hou3 one2 (by simp only [Option.toList_none, List.append_nil]; exact fun hm => ho2_not_d (by simp [hm]))
      simp only [u4, run, writeBit_self, writeBit_ne _ ho1o2.symm, ho3_2, hu2_o2, Bool.not_true,
        hp1B0 one2 (headD_drop_mem p1Body 1 (by omega))]
    have hu4_cs10 : AllZero cs1 u4.basis := fun w hw => by
      have h1 : w ≠ one1 := fun he => (List.nodup_cons.mp ho1o2_cs1).1 (by rw [← he]; simp [hw])
      have h2 : w ≠ one2 := fun he => (List.nodup_cons.mp (List.nodup_cons.mp ho1o2_cs1).2).1 (by rw [← he]; simp [hw])
      have hwp : w ∈ p1Body := List.mem_of_mem_drop (List.mem_of_mem_take hw)
      rw [hu4_out w h1 h2, hou3 w (by
        simp only [Option.toList_none, List.append_nil]
        exact fun hm => hp1B_disj_act w hwp (by simp [hm]))]
      exact hu2_cs10 w hw
    have hu4_d310 : u4.basis d3h1 = false := by
      have hnd_dm31 : (dMid ++ [d3h1]).Nodup := by
        have hsub : (dMid ++ [d3h1]).Sublist (tmp1 ++ dMid ++ cs1 ++ [d3h1]) := by
          simp only [List.append_assoc]
          exact List.sublist_append_of_sublist_right ((List.Sublist.refl dMid).append
            (List.sublist_append_of_sublist_right (List.Sublist.refl [d3h1])))
        exact hsub.nodup h1d
      have h31_not_m : d3h1 ∉ dMid := fun hm => (List.nodup_append.mp hnd_dm31).2.2 d3h1 hm d3h1 (List.mem_singleton_self _) rfl
      rw [hu4_out d3h1 (fun he => ho1_not_d (by rw [← he]; simp)) (fun he => ho2_not_d (by rw [← he]; simp)),
          hou3 d3h1 (by simp [h31_not_m]),
          hu2_out d3h1 (fun he => ho1_not_d (by rw [← he]; simp)) (fun he => ho2_not_d (by rw [← he]; simp)),
          hou1 d3h1 (hdLo_disj_mid d3h1 (by simp)), hd310]
    set pSub := subGidney tmp1 dMid cs1 none (some d3h1)
    set u5 := run pSub ((mb.drop (measurementCount pAdd)).take (measurementCount pSub)) u4
    obtain ⟨hpu5, hvu5, hou5⟩ := subGidney_spec tmp1 dMid cs1 none (some d3h1) (by simpa using h1d)
      (by intro e; rw [e] at hdMid_len; simp at hdMid_len; omega) (by omega) (by omega) u4 _ hu4_cs10
      (fun c hc => by injection hc with hc; subst hc; exact hu4_d310)
    dsimp only at hvu5
    -- Note `u4` agrees with `st1` on `tmp1` and with `u3` on `dMid`!
    have hu4_tmp1 : regValue tmp1 u4.basis = regValue tmp1 st1.basis :=
      regValue_congr tmp1 _ _ (fun w hw => by
        have hw_n1 : w ≠ one1 := fun he => hp1B_disj_cl1 one1 (by simp) (by rw [← he]; simp [hw])
        have hw_n2 : w ≠ one2 := fun he => hp1B_disj_cl1 one2 (by simp) (by rw [← he]; simp [hw])
        have hw_nm : w ∉ dMid := fun hm => hdisj_dst_xp w (List.mem_of_mem_drop (List.mem_of_mem_take hm))
          (by simp [List.mem_of_mem_take hw])
        have hw_nl : w ∉ dLo := fun hm => hdisj_dst_xp w (List.mem_of_mem_drop (List.mem_of_mem_take hm))
          (by simp [List.mem_of_mem_take hw])
        rw [hu4_out w hw_n1 hw_n2, hou3 w (by simp [hw_nm]), hu2_out w hw_n1 hw_n2, hou1 w hw_nl])
    have hu4_dMid : regValue dMid u4.basis = regValue dMid u3.basis :=
      regValue_congr dMid _ _ (fun w hw => hu4_out w
        (fun he => ho1_not_d (by rw [← he]; simp [hw])) (fun he => ho2_not_d (by rw [← he]; simp [hw])))
    -- Final gate: `.CX d3h1 d3h2`!
    have h32_not_dm : d3h2 ∉ dMid := by
      have hsp := (List.take_append_drop (2 * h) (dst.drop (h + 1))).symm
      rw [List.drop_drop, show h + 1 + 2 * h = 3 * h + 1 by omega] at hsp
      have hnd_d : (dMid ++ dst.drop (3 * h + 1)).Nodup := hsp ▸ (List.drop_sublist _ _).nodup hnd_dst
      have hm32 : d3h2 ∈ dst.drop (3 * h + 1) := by
        have := headD_drop_mem (dst.drop (3 * h + 1)) 1 (by simp [hdst]; omega)
        rwa [List.drop_drop, show 3 * h + 1 + 1 = 3 * h + 2 by omega] at this
      exact fun hm => (List.nodup_append.mp hnd_d).2.2 d3h2 hm d3h2 hm32 rfl
    have hu5_d320 : u5.basis d3h2 = false := by
      rw [hou5 d3h2 (by simp [h32_not_dm, h1e.symm]),
          hu4_out d3h2 (fun he => ho1_not_d (by rw [← he]; simp)) (fun he => ho2_not_d (by rw [← he]; simp)),
          hou3 d3h2 (by simp [h32_not_dm]),
          hu2_out d3h2 (fun he => ho1_not_d (by rw [← he]; simp)) (fun he => ho2_not_d (by rw [← he]; simp)),
          hou1 d3h2 (hdLo_disj_mid d3h2 (by simp)), hd320]
    have htmp1_split : regValue tmp1 st1.basis =
        regValue (tmp1.take h) st1.basis + 2 ^ h * regValue (tmp1.drop h) st1.basis := by
      conv_lhs => rw [← List.take_append_drop h tmp1, regValue_append]
      rw [show (tmp1.take h).length = h by simp [htmp1_len]; omega]
    have htmp1_mod : regValue (tmp1.take h) st1.basis = regValue tmp1 st1.basis % 2 ^ h := by
      rw [htmp1_split, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt
        (show regValue (tmp1.take h) st1.basis < 2 ^ h by
          have := regValue_lt (tmp1.take h) st1.basis
          rwa [show (tmp1.take h).length = h by simp [htmp1_len]; omega] at this)]
    have htmp1_div : regValue (tmp1.drop h) st1.basis = regValue tmp1 st1.basis / 2 ^ h := by
      have hpos : 0 < 2 ^ h := by positivity
      have hdm := Nat.div_add_mod (regValue tmp1 st1.basis) (2 ^ h)
      have hsp := htmp1_split
      rw [htmp1_mod] at hsp
      exact Nat.mul_left_cancel hpos (by omega)
    refine ⟨by change u5.phase = st1.phase; exact hpu5.trans (hpu3.trans hpu1), ?_, ?_, ?_, ?_⟩
    · intro w hw
      have hnl : w ∉ dLo := fun h => hw (by simp only [List.mem_append, List.mem_cons, List.mem_singleton, h, true_or, or_true])
      have hnm : w ∉ dMid := fun h => hw (by simp only [List.mem_append, List.mem_cons, List.mem_singleton, h, true_or, or_true])
      have h31 : w ≠ d3h1 := fun h => hw (by simp only [List.mem_append, List.mem_cons, List.mem_singleton, h, true_or, or_true])
      have h32 : w ≠ d3h2 := fun h => hw (by simp only [List.mem_append, List.mem_cons, List.mem_singleton, h, true_or, or_true])
      change (run [.CX d3h1 d3h2] _ u5).basis w = st1.basis w
      simp only [run, writeBit_ne _ h32]
      rw [hou5 w (by simp [hnm, h31])]
      by_cases ho1 : w = one1
      · subst ho1; exact hu4_o1
      · by_cases ho2 : w = one2
        · subst ho2; exact hu4_o2
        · rw [hu4_out w ho1 ho2, hou3 w (by simp [hnm]), hu2_out w ho1 ho2, hou1 w hnl]
    · have hdLo_eq : regValue dLo (run [.CX d3h1 d3h2] ((mb.drop (measurementCount pAdd)).drop (measurementCount pSub)) u5).basis = regValue dLo u1.basis :=
        regValue_congr dLo _ _ (fun w hw => by
          have h32 : w ≠ d3h2 := fun he => hdLo_disj_mid d3h2 (by simp) (he ▸ hw)
          have h31 : w ≠ d3h1 := fun he => hdLo_disj_mid d3h1 (by simp) (he ▸ hw)
          have hnm : w ∉ dMid := fun hm => hdLo_disj_mid w (by simp [hm]) hw
          have ho1 : w ≠ one1 := fun he => ho1_not_d (by rw [← he]; simp [hw])
          have ho2 : w ≠ one2 := fun he => ho2_not_d (by rw [← he]; simp [hw])
          simp only [run, writeBit_ne _ h32]
          rw [hou5 w (by simp [hnm, h31]), hu4_out w ho1 ho2, hou3 w (by simp [hnm]), hu2_out w ho1 ho2])
      rw [hdLo_eq, hu1_dLo, htmp1_mod]
    · have hdMid_eq : regValue dMid (run [.CX d3h1 d3h2] ((mb.drop (measurementCount pAdd)).drop (measurementCount pSub)) u5).basis = regValue dMid u5.basis :=
        regValue_congr dMid _ _ (fun w hw => by
          have h32 : w ≠ d3h2 := fun he => h32_not_dm (he ▸ hw)
          simp only [run, writeBit_ne _ h32])
      have hd31_eq : (run [.CX d3h1 d3h2] ((mb.drop (measurementCount pAdd)).drop (measurementCount pSub)) u5).basis d3h1 =
          u5.basis d3h1 := by simp [run, writeBit_ne _ h1e]
      rw [hdMid_eq, hd31_eq]
      rw [hu4_tmp1, hu4_dMid, hvu3, hdMid_len, Nat.add_zero] at hvu5
      rw [htmp1_div] at hvu5; exact hvu5
    · change (run [.CX d3h1 d3h2] _ u5).basis d3h2 = (run [.CX d3h1 d3h2] _ u5).basis d3h1
      simp only [run, writeBit_self, writeBit_ne _ h1e, hu5_d320, Bool.false_xor]
  -- Apply `run_conjugate_cancel` to Step 1 (`pS1 = mk1 ++ b1 ++ cl1`)!
  have hS1_eq : pS1 = mk1 ++ b1 ++ cl1 := by
    simp only [pS1, k2Step1Make, mk1, b1, cl1, tmp1, nH1, p1Held, p1Body, p1Tail, dstBor]
  have hS1_cancel : ∀ m1a m1b, run cl1 m1b (run mk1 m1a s3) = s3 := fun m1a m1b =>
    prawNoTopFullHeld_cancel a tmp1 p1Held (by omega) (by simp [tmp1]; omega) (by rw [ha_len]; simp [p1Held, nH1]; omega)
      h1a s3 m1a m1b
      (fun w hw => hs3_pool0 w (List.mem_of_mem_take hw))
      (fun w hw => hs3_pool0 w (List.mem_of_mem_drop (List.mem_of_mem_take hw)))
  set s3a := run mk1 (m1.take (measurementCount mk1)) s3
  obtain ⟨hp3a, hP1_raw, hout3a⟩ := prawNoTopFullHeld_spec a tmp1 p1Held (by omega) (by simp [tmp1]; omega)
    (by rw [ha_len]; simp [p1Held, nH1]; omega) h1a s3 (m1.take (measurementCount mk1))
    (fun w hw => hs3_pool0 w (List.mem_of_mem_take hw))
    (fun w hw => hs3_pool0 w (List.mem_of_mem_drop (List.mem_of_mem_take hw)))
  have hs3a_p1B0 : AllZero p1Body s3a.basis := fun w hw => by
    have hnw : w ∉ tmp1 ++ p1Held := fun hm => hp1B_disj_tmpH w hw (by simp [hm])
    rw [hout3a w hnw]
    rcases List.mem_append.mp hw with hp | hd
    · exact hs3_pool0 w (List.mem_of_mem_drop (List.mem_of_mem_drop hp))
    · exact hs3_dst_out w (dst_bor_mem h dst hh hdst hd) (fun hm => hp1B_disj_act w hw (by simp [hm]))
  have hs3a_dst : ∀ w ∈ dst, s3a.basis w = s3.basis w := fun w hw =>
    hout3a w (fun hm => hdisj_dst_xp w hw (by
      simp only [List.mem_append] at hm ⊢
      rcases hm with ht | hp
      · right; exact List.mem_of_mem_take ht
      · right; exact List.mem_of_mem_drop (List.mem_of_mem_take hp)))
  have hs3a_dLo0 : AllZero dLo s3a.basis := fun w hw => by
    rw [hs3a_dst w (List.mem_of_mem_drop (List.mem_of_mem_take hw))]
    have hnm : w ∉ dMid := by
      have h1 : (dLo ++ dst.drop (h + 1)).Sublist dst := by
        have := (List.take_append_drop h (dst.drop 1)).symm
        rw [List.drop_drop, show 1 + h = h + 1 by omega] at this
        have h1a : (dLo ++ dst.drop (h + 1)).Sublist (dst.drop 1) := by rw [this]
        exact h1a.trans (List.drop_sublist 1 dst)
      exact fun hm => (List.nodup_append.mp (h1.nodup hnd_dst)).2.2 w hw w (List.mem_of_mem_take hm) rfl
    exact hs3_dst_out w (List.mem_of_mem_drop (List.mem_of_mem_take hw)) hnm
  have hs3a_d310 : s3a.basis d3h1 = false := by
    rw [hs3a_dst d3h1 (headD_drop_mem dst (3 * h + 1) (by omega))]
    have hnm : d3h1 ∉ dMid := by
      have hsp := (List.take_append_drop (2 * h) (dst.drop (h + 1))).symm
      rw [List.drop_drop, show h + 1 + 2 * h = 3 * h + 1 by omega] at hsp
      have hnd_d : (dMid ++ dst.drop (3 * h + 1)).Nodup := hsp ▸ (List.drop_sublist _ _).nodup hnd_dst
      exact fun hm => (List.nodup_append.mp hnd_d).2.2 d3h1 hm d3h1 (headD_drop_mem (dst.drop (3 * h + 1)) 0 (by simp [hdst]; omega)) rfl
    exact hs3_dst_out d3h1 (headD_drop_mem dst (3 * h + 1) (by omega)) hnm
  have hs3a_d320 : s3a.basis d3h2 = false := by
    rw [hs3a_dst d3h2 (headD_drop_mem dst (3 * h + 2) (by omega))]
    have hnm : d3h2 ∉ dMid := by
      have hsp := (List.take_append_drop (2 * h) (dst.drop (h + 1))).symm
      rw [List.drop_drop, show h + 1 + 2 * h = 3 * h + 1 by omega] at hsp
      have hnd_d : (dMid ++ dst.drop (3 * h + 1)).Nodup := hsp ▸ (List.drop_sublist _ _).nodup hnd_dst
      have hm32 : d3h2 ∈ dst.drop (3 * h + 1) := by
        have := headD_drop_mem (dst.drop (3 * h + 1)) 1 (by simp [hdst]; omega)
        rwa [List.drop_drop, show 3 * h + 1 + 1 = 3 * h + 2 by omega] at this
      exact fun hm => (List.nodup_append.mp hnd_d).2.2 d3h2 hm d3h2 hm32 rfl
    exact hs3_dst_out d3h2 (headD_drop_mem dst (3 * h + 2) (by omega)) hnm
  have hP3_ub : regValue dMid s3a.basis + regValue (tmp1.drop h) s3a.basis + 3 * 2 ^ (h - 2) < 2 ^ (2 * h) := by
    rw [regValue_congr dMid s3a.basis s3.basis (fun w hw => hs3a_dst w (List.mem_of_mem_drop (List.mem_of_mem_take hw)))]
    have hdh : regValue (tmp1.drop h) s3a.basis < 2 ^ (h - 2) := by
      have := regValue_lt (tmp1.drop h) s3a.basis
      rwa [show (tmp1.drop h).length = h - 2 by simp [tmp1]; omega] at this
    have ht_lt : regValue a s.basis + regValue b s.basis < 2 ^ (h + 1) := by
      have ha1 := regValue_lt a s.basis; rw [ha_len] at ha1
      have hb1 := regValue_lt b s.basis; rw [hb_len] at hb1
      rw [pow_succ]; omega
    have hP3_bound : P3 ≤ 2 ^ (2 * h) - 2 ^ h - 1 := by
      set tV := regValue a s.basis + regValue b s.basis
      have hq : tV * tV + tV ≤ 2 ^ (h + 1) * tV := by
        have h1 : tV + 1 ≤ 2 ^ (h + 1) := ht_lt
        nlinarith
      have hpow1 : 2 ^ (h + 1) * (2 ^ h - 1) = 2 * 2 ^ (2 * h) - 2 * 2 ^ h := by
        have h1 : 1 ≤ 2 ^ h := Nat.one_le_pow _ _ (by decide)
        have h2 : 2 ^ (h + 1) = 2 * 2 ^ h := by rw [pow_succ, Nat.mul_comm]
        have h3 : 2 ^ (2 * h) = 2 ^ h * 2 ^ h := by rw [← pow_add, two_mul]
        zify [h1, show 2 * 2 ^ h ≤ 2 * 2 ^ (2 * h) by rw [h3]; nlinarith] at h2 h3 ⊢
        nlinarith
      omega
    have h4 : 4 * 2 ^ (h - 2) = 2 ^ h := by
      conv_rhs => rw [show h = (h - 2) + 2 by omega, pow_add]
      ring
    have : 2 ^ h ≤ 2 ^ (2 * h) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hb1_run := hb1_spec s3a (m1.drop (measurementCount mk1)) hs3a_p1B0 hs3a_dLo0 hs3a_d310 hs3a_d320 hP3_ub
  have hconj1 := run_conjugate_cancel mk1 b1 cl1 s3 m1 hS1_cancel hb1_run.1
    (fun w hw => hb1_run.2.1 w (fun hm => hp1B_disj_cl1 w (by simp only [List.mem_append] at hm ⊢; tauto)
      (List.mem_toFinset.mp (hcl1_w hw))))
  dsimp only at hconj1
  rw [← hS1_eq] at hconj1
  set s3b := run b1 ((m1.drop (measurementCount mk1)).take (measurementCount b1)) s3a
  have hs3b_eq : s3b = run b1 (m1.drop (measurementCount mk1)) s3a := run_take b1 _ s3a
  have hdst_ncl1 : ∀ w ∈ dst, w ∉ wires cl1 := fun w hw hcw =>
    hdisj_dst_xp w hw (by
      have hm := List.mem_toFinset.mp (hcl1_w hcw)
      simp only [List.mem_append] at hm ⊢
      rcases hm with (hx | ht) | hp
      · left; exact List.mem_of_mem_take hx
      · right; exact List.mem_of_mem_take ht
      · right; exact List.mem_of_mem_drop (List.mem_of_mem_take hp))
  have hs1_dst_eq : ∀ w ∈ dst, s1.basis w = s3b.basis w := fun w hw => hconj1.2.2 w (hdst_ncl1 w hw)
  have hs1_out_dst : ∀ w, w ∉ dst → s1.basis w = s3.basis w := by
    intro w hw
    by_cases hcw : w ∈ wires cl1
    · exact hconj1.2.1 w hcw
    · rw [hconj1.2.2 w hcw, hs3b_eq, hb1_run.2.1 w (fun hm => hw (by
        simp only [List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hm
        rcases hm with (h | h) | (rfl | rfl)
        · exact List.mem_of_mem_drop (List.mem_of_mem_take h)
        · exact List.mem_of_mem_drop (List.mem_of_mem_take h)
        · exact headD_drop_mem dst (3 * h + 1) (by omega)
        · exact headD_drop_mem dst (3 * h + 2) (by omega)))]
      have hcan := hS1_cancel (m1.take (measurementCount mk1)) []
      have := congrArg (fun st => st.basis w) hcan
      dsimp only at this
      rwa [run_preserves_outside cl1 [] s3a w hcw] at this
  set P1 := regValue tmp1 s3a.basis
  have hP1 : 2 * P1 + 2 ^ h * regValue a s.basis =
      regValue a s.basis * regValue a s.basis + regValue a s.basis + 2 ^ h * (2 ^ (h - 1) - 1) := by
    have ha_s3 : regValue a s3.basis = regValue a s.basis :=
      regValue_congr a _ _ (fun w hw => hs3_xs w (List.mem_of_mem_take hw))
    rw [ha_s3, ha_len] at hP1_raw; exact hP1_raw
  have hs1_dLo : regValue dLo s1.basis = P1 % 2 ^ h := by
    rw [regValue_congr dLo s1.basis s3b.basis (fun w hw => hs1_dst_eq w (List.mem_of_mem_drop (List.mem_of_mem_take hw))),
        hs3b_eq]; exact hb1_run.2.2.1
  have hs1_D1 : regValue dMid s1.basis + P1 =
      P3 + P1 / 2 ^ h + 3 * 2 ^ (h - 2) + 2 ^ (2 * h) * b2n (s1.basis d3h1) := by
    rw [regValue_congr dMid s1.basis s3b.basis (fun w hw => hs1_dst_eq w (List.mem_of_mem_drop (List.mem_of_mem_take hw))),
        hs1_dst_eq d3h1 (headD_drop_mem dst (3 * h + 1) (by omega)), hs3b_eq]
    have h := hb1_run.2.2.2.1
    rwa [regValue_congr dMid s3a.basis s3.basis (fun w hw => hs3a_dst w (List.mem_of_mem_drop (List.mem_of_mem_take hw)))] at h
  have hs1_d32 : s1.basis d3h2 = s1.basis d3h1 := by
    rw [hs1_dst_eq d3h2 (headD_drop_mem dst (3 * h + 2) (by omega)),
        hs1_dst_eq d3h1 (headD_drop_mem dst (3 * h + 1) (by omega)), hs3b_eq]
    exact hb1_run.2.2.2.2
  have hd0_mem : dst.headD 0 ∈ dst := by simpa using headD_drop_mem dst 0 (by omega)
  have hs1_d0 : s1.basis (dst.headD 0) = false := by
    rw [hs1_dst_eq _ hd0_mem, hs3b_eq]
    have hnot : dst.headD 0 ∉ dLo ++ dMid ++ [d3h1, d3h2] := by
      have hd_ne : dst ≠ [] := by intro e; subst e; simp at hdst; omega
      cases hde : dst with
      | nil => exact absurd hde hd_ne
      | cons d0 ds =>
        simp only [List.headD_cons]
        have hd0_n : d0 ∉ ds := (List.nodup_cons.mp (hde ▸ hnd_dst)).1
        intro hm; apply hd0_n
        simp only [List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hm
        rcases hm with (hm | hm) | he | he
        · exact List.mem_of_mem_take (by simpa [dLo, hde] using hm)
        · exact List.mem_of_mem_drop (List.mem_of_mem_take (by simpa [dMid, hde] using hm))
        · have hd31 : d3h1 = (ds.drop (3 * h)).headD 0 := by dsimp only [d3h1]; rw [hde]; rfl
          rw [he, hd31]
          exact headD_drop_mem ds (3 * h) (by rw [hde] at hdst; simp at hdst; omega)
        · have hd32 : d3h2 = (ds.drop (3 * h + 1)).headD 0 := by dsimp only [d3h2]; rw [hde]; rfl
          rw [he, hd32]
          exact headD_drop_mem ds (3 * h + 1) (by rw [hde] at hdst; simp at hdst; omega)
    rw [hb1_run.2.1 _ hnot, hs3a_dst _ hd0_mem,
        hs3_dst_out _ hd0_mem (fun hm => hnot (by simp only [List.mem_append, hm, true_or, or_true]))]
  have hs1_dtop0 : AllZero (dst.drop (3 * h + 3)) s1.basis := fun w hw => by
    have hnot : w ∉ dLo ++ dMid ++ [d3h1, d3h2] := by
      have h1 : (dst.take (3 * h + 3) ++ dst.drop (3 * h + 3)).Nodup := by
        rw [List.take_append_drop]; exact hnd_dst
      intro hm; apply (List.nodup_append.mp h1).2.2 w _ w hw rfl
      -- every element of dLo ++ dMid ++ [d3h1, d3h2] has index < 3h + 3!
      have hsub : (dLo ++ dMid ++ [d3h1, d3h2]).Sublist (dst.take (3 * h + 3)) := by
        have hdrop33 : dst.take (3 * h + 3) = dst.take 1 ++ (dst.drop 1).take (3 * h + 2) := by
          have hsp := (List.take_append_drop 1 dst).symm
          have ht1 : (dst.take 1).length = 1 := by simp [hdst]; omega
          conv_lhs => rw [hsp, List.take_append]
          rw [ht1, List.take_of_length_le (by omega), show 3 * h + 3 - 1 = 3 * h + 2 by omega]
        have hsub1 : (dLo ++ dMid ++ [d3h1, d3h2]).Sublist ((dst.drop 1).take (3 * h + 2)) := by
          have hsp := (List.take_append_drop h ((dst.drop 1).take (3 * h + 2))).symm
          rw [List.take_take, Nat.min_eq_left (by omega), List.drop_take, List.drop_drop,
              show 1 + h = h + 1 by omega, show 3 * h + 2 - h = 2 * h + 2 by omega] at hsp
          rw [hsp]
          simp only [List.append_assoc]
          refine (List.Sublist.refl dLo).append ?_
          have hsp2 := (List.take_append_drop (2 * h) ((dst.drop (h + 1)).take (2 * h + 2))).symm
          rw [List.take_take, Nat.min_eq_left (by omega), List.drop_take, List.drop_drop,
              show h + 1 + 2 * h = 3 * h + 1 by omega, show 2 * h + 2 - 2 * h = 2 by omega] at hsp2
          rw [hsp2]
          refine (List.Sublist.refl dMid).append ?_
          have hp := headD_pair_sublist ((dst.drop (3 * h + 1)).take 2) (by simp [hdst]; omega)
          have h1' : ((dst.drop (3 * h + 1)).take 2).headD 0 = d3h1 := by
            cases h' : dst.drop (3 * h + 1) with
            | nil => have := congrArg List.length h'; simp [hdst] at this; omega
            | cons _ _ => simp [d3h1, h']
          have h2' : (((dst.drop (3 * h + 1)).take 2).drop 1).headD 0 = d3h2 := by
            cases h' : dst.drop (3 * h + 1) with
            | nil => have := congrArg List.length h'; simp [hdst] at this; omega
            | cons x xs' =>
              cases xs' with
              | nil => have := congrArg List.length h'; simp [hdst] at this; omega
              | cons y ys =>
                have : dst.drop (3 * h + 2) = y :: ys := by
                  rw [show 3 * h + 2 = (3 * h + 1) + 1 by omega, ← List.drop_drop, h']; rfl
                simp [d3h2, this]
          rw [h1', h2'] at hp
          exact (List.sublist_append_left _ _).trans hp
        rw [hdrop33]
        simpa only [List.append_assoc] using List.sublist_append_of_sublist_right hsub1
      exact hsub.subset hm
    rw [hs1_dst_eq w (List.mem_of_mem_drop hw), hs3b_eq, hb1_run.2.1 w hnot,
        hs3a_dst w (List.mem_of_mem_drop hw),
        hs3_dst_out w (List.mem_of_mem_drop hw) (fun hm => hnot (by simp [hm]))]
  -- STEP 2 (`s1 → s2`): use `run_conjugate_cancel` on `ptriMake ++ body2 ++ ptriClear`!
  set tmp2 := pool.take (2 * h - 2)
  set nH2 := max (h - 3) (triCarryNeed (h - 2))
  set p2Held := (pool.drop (2 * h - 2)).take nH2
  set p2Body := (pool.drop (2 * h - 2)).drop nH2
  set cs2a := p2Body.take (2 * h + 1)
  set cs2b := p2Body.take (2 * h - 2)
  set mk2 := ptriNoTopFullHeldMake b tmp2 p2Held
  set b2 := k2Step2BodyMake h tmp2 dst p2Body
  set cl2 := ptriNoTopFullHeldClear b tmp2 p2Held
  have hS2_eq : pS2 = mk2 ++ b2 ++ cl2 := by
    simp only [pS2, k2Step2Make, mk2, b2, cl2, tmp2, nH2, p2Held, p2Body]
  have hs1_pool0 : AllZero pool s1.basis := fun w hw =>
    (hs1_out_dst w (fun hm => hdisj_dst_xp w hm (by simp [hw]))).trans (hs3_pool0 w hw)
  have hS2_cancel : ∀ m2a m2b, run cl2 m2b (run mk2 m2a s1) = s1 := fun m2a m2b =>
    ptriNoTopFullHeld_cancel b tmp2 p2Held (by omega) (by simp [tmp2]; omega) (by rw [hb_len]; simp [p2Held, nH2]; omega)
      h2a s1 m2a m2b
      (fun w hw => hs1_pool0 w (List.mem_of_mem_take hw))
      (fun w hw => hs1_pool0 w (List.mem_of_mem_drop (List.mem_of_mem_take hw)))
  set s1a := run mk2 (m2.take (measurementCount mk2)) s1
  obtain ⟨hp1a, hP2_raw, hout1a⟩ := ptriNoTopFullHeld_spec b tmp2 p2Held (by omega) (by simp [tmp2]; omega)
    (by rw [hb_len]; simp [p2Held, nH2]; omega) h2a s1 (m2.take (measurementCount mk2))
    (fun w hw => hs1_pool0 w (List.mem_of_mem_take hw))
    (fun w hw => hs1_pool0 w (List.mem_of_mem_drop (List.mem_of_mem_take hw)))
  have hcl2_w : wires cl2 ⊆ (b ++ tmp2 ++ p2Held).toFinset :=
    ptriNoTopFullHeldClear_wires b tmp2 p2Held (by omega) (by simp [tmp2]; omega)
  have hs1a_dst : ∀ w ∈ dst, s1a.basis w = s1.basis w := fun w hw =>
    hout1a w (fun hm => hdisj_dst_xp w hw (by
      simp only [List.mem_append] at hm ⊢
      rcases hm with ht | hp
      · right; exact List.mem_of_mem_take ht
      · right; exact List.mem_of_mem_drop (List.mem_of_mem_take hp)))
  have hs1a_p2B0 : AllZero p2Body s1a.basis := fun w hw => by
    have hnd_p_sp : (tmp2 ++ p2Held ++ p2Body).Nodup :=
      nodup_split3 pool (2 * h - 2) nH2 ((List.sublist_append_of_sublist_right (List.Sublist.refl _)).nodup hnd)
    rw [hout1a w (fun hm => (List.nodup_append.mp hnd_p_sp).2.2 w hm w hw rfl)]
    exact hs1_pool0 w (List.mem_of_mem_drop (List.mem_of_mem_drop hw))
  -- Evaluate `b2` on `s1a`!
  set d2a := (dst.drop (h + 1)).take (2 * h + 2)
  set d2b := dst.drop (2 * h + 1)
  set dHi := dst.drop (h + 1)
  have hb2_spec :
      let out2 := run b2 (m2.drop (measurementCount mk2)) s1a
      out2.phase = s1a.phase ∧
      (∀ w, w ∉ dHi → out2.basis w = s1a.basis w) ∧
      (regValue dHi out2.basis + regValue tmp2 s1a.basis + 2 ^ (2 * h) * b2n (s1.basis d3h1)) % 2 ^ (3 * h - 1) =
        (regValue dMid s1.basis + 2 ^ h * regValue tmp2 s1a.basis) % 2 ^ (3 * h - 1) := by
    dsimp only [b2, k2Step2BodyMake]
    rw [List.append_assoc, run_append, run_append]
    set m2_1 := (m2.drop (measurementCount mk2)).take (measurementCount (subGidney tmp2 d2a cs2a none none))
    set m2_rest := (m2.drop (measurementCount mk2)).drop (measurementCount (subGidney tmp2 d2a cs2a none none))
    set v1 := run (subGidney tmp2 d2a cs2a none none) m2_1 s1a
    have hd2a_len : d2a.length = 2 * h + 2 := by simp [d2a, hdst]; omega
    have hd2b_len : d2b.length = 2 * h - 1 := by simp [d2b, hdst]; omega
    have hdHi_len : dHi.length = 3 * h - 1 := by simp [dHi, hdst]; omega
    have htmp2_len : tmp2.length = 2 * h - 2 := by simp [tmp2]; omega
    have hcs2a_len : cs2a.length = 2 * h + 1 := by simp [cs2a, p2Body, nH2]; omega
    have hcs2b_len : cs2b.length = 2 * h - 2 := by simp [cs2b, p2Body, nH2]; omega
    obtain ⟨hpv1, hvv1, hov1⟩ := subGidney_spec tmp2 d2a cs2a none none (by simpa using h2b)
      (by intro e; rw [e] at hd2a_len; simp at hd2a_len) (by omega) (by omega) s1a m2_1
      (fun w hw => hs1a_p2B0 w (List.mem_of_mem_take hw)) (fun _ h => nomatch h)
    dsimp only at hvv1
    have hmfan : measurementCount (fanOut d3h2 (dst.drop (3 * h + 3))) = 0 := by
      have hc := fanOut_counts d3h2 (dst.drop (3 * h + 3)); simp [progCounts] at hc; exact hc.2.1
    rw [hmfan, List.take_zero, List.drop_zero]
    set v2 := run (fanOut d3h2 (dst.drop (3 * h + 3))) [] v1
    obtain ⟨hpv2, hmv2, hov2⟩ := fanOut_spec d3h2 (dst.drop (3 * h + 3)) h2c v1 []
    have hv2_cs2b0 : AllZero cs2b v2.basis := fun w hw => by
      have hw_ndst : w ∉ dst := fun hm => hdisj_dst_xp w hm
        (by simp [List.mem_of_mem_drop (List.mem_of_mem_drop (List.mem_of_mem_take hw))])
      rw [hov2 w (fun hm => hw_ndst (List.mem_of_mem_drop hm)),
          hov1 w (by simp only [Option.toList_none, List.append_nil]; exact fun hm => hw_ndst (List.mem_of_mem_drop (List.mem_of_mem_take hm)))]
      exact hs1a_p2B0 w (List.mem_of_mem_take hw)
    set v3 := run (addGidney tmp2 d2b cs2b none none) m2_rest v2
    obtain ⟨hpv3, hvv3, hov3⟩ := addGidney_spec tmp2 d2b cs2b none none (by simpa using h2d)
      (by intro e; rw [e] at hd2b_len; simp at hd2b_len; omega) (by omega) (by omega) v2 m2_rest hv2_cs2b0 (fun _ h => nomatch h)
    dsimp only at hvv3
    -- Relate `d2a` to `dMid ++ [d3h1, d3h2]` and `dHi` to `d2a ++ dst.drop (3*h+3)`!
    have hd2a_sp : d2a = dMid ++ [d3h1, d3h2] := by
      dsimp only [d2a, dMid]
      have hsp := (List.take_append_drop (2 * h) ((dst.drop (h + 1)).take (2 * h + 2))).symm
      rw [List.take_take, Nat.min_eq_left (by omega), List.drop_take, List.drop_drop,
          show h + 1 + 2 * h = 3 * h + 1 by omega, show 2 * h + 2 - 2 * h = 2 by omega] at hsp
      have hpair : (dst.drop (3 * h + 1)).take 2 = [d3h1, d3h2] := by
        cases h' : dst.drop (3 * h + 1) with
        | nil => have := congrArg List.length h'; simp [hdst] at this; omega
        | cons x xs' =>
          cases xs' with
          | nil => have := congrArg List.length h'; simp [hdst] at this; omega
          | cons y ys =>
            have h32 : dst.drop (3 * h + 2) = y :: ys := by
              rw [show 3 * h + 2 = (3 * h + 1) + 1 by omega, ← List.drop_drop, h']; rfl
            simp [d3h1, d3h2, h', h32]
      rwa [hpair] at hsp
    have hdHi_sp1 : dHi = d2a ++ dst.drop (3 * h + 3) := by
      dsimp only [dHi, d2a]
      have := (List.take_append_drop (2 * h + 2) (dst.drop (h + 1))).symm
      rwa [List.drop_drop, show h + 1 + (2 * h + 2) = 3 * h + 3 by omega] at this
    have hdHi_sp2 : dHi = dHi.take h ++ d2b := by
      dsimp only [dHi, d2b]
      have := (List.take_append_drop h (dst.drop (h + 1))).symm
      rwa [List.drop_drop, show h + 1 + h = 2 * h + 1 by omega] at this
    -- Compute `regValue dHi v2.basis`!
    set P2 := regValue tmp2 s1a.basis
    set D1 := regValue dMid s1.basis
    set s1b := b2n (s1.basis d3h1)
    have hP2_lt : P2 < 2 ^ (2 * h) := by
      have := regValue_lt tmp2 s1a.basis; rw [htmp2_len] at this
      exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) (by omega))
    have hD1_lt : D1 < 2 ^ (2 * h) := by
      have := regValue_lt dMid s1.basis; rwa [show dMid.length = 2 * h by simp [dMid, hdst]; omega] at this
    have hd2a_init : regValue d2a s1a.basis = D1 + 3 * 2 ^ (2 * h) * s1b := by
      rw [hd2a_sp, regValue_append, regValue_cons, regValue_cons, regValue_nil,
          show dMid.length = 2 * h by simp [dMid, hdst]; omega,
          regValue_congr dMid s1a.basis s1.basis (fun w hw => hs1a_dst w (List.mem_of_mem_drop (List.mem_of_mem_take hw))),
          hs1a_dst d3h1 (headD_drop_mem dst (3 * h + 1) (by omega)),
          hs1a_dst d3h2 (headD_drop_mem dst (3 * h + 2) (by omega)), hs1_d32]
      dsimp [D1, s1b]; ring
    rw [hd2a_init, hd2a_len, Nat.sub_zero] at hvv1
    set D2 := regValue d2a v1.basis
    have hD2_lt : D2 < 2 ^ (2 * h + 2) := by have := regValue_lt d2a v1.basis; rwa [hd2a_len] at this
    have hD2_top : D2 / 2 ^ (2 * h + 1) = b2n (v1.basis d3h2) := by
      dsimp only [D2]
      rw [hd2a_sp, regValue_append, regValue_cons, regValue_cons, regValue_nil,
          show dMid.length = 2 * h by simp [dMid, hdst]; omega]
      have h1 : regValue dMid v1.basis + 2 ^ (2 * h) * b2n (v1.basis d3h1) < 2 ^ (2 * h + 1) := by
        have hlt := regValue_lt dMid v1.basis
        rw [show dMid.length = 2 * h by simp [dMid, hdst]; omega] at hlt
        rw [pow_succ]; cases v1.basis d3h1 <;> simp [b2n] <;> omega
      have h2 : regValue dMid v1.basis + 2 ^ (2 * h) * (b2n (v1.basis d3h1) + 2 * (b2n (v1.basis d3h2) + 2 * 0)) =
          (regValue dMid v1.basis + 2 ^ (2 * h) * b2n (v1.basis d3h1)) + 2 ^ (2 * h + 1) * b2n (v1.basis d3h2) := by
        rw [pow_succ]; ring
      rw [h2, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt h1, Nat.zero_add]
    have hv2_d2a : regValue d2a v2.basis = D2 :=
      regValue_congr d2a v2.basis v1.basis (fun w hw => hov2 w (by
        have hnd_hi : (d2a ++ dst.drop (3 * h + 3)).Nodup := hdHi_sp1 ▸ (List.drop_sublist _ _).nodup hnd_dst
        exact fun hm => (List.nodup_append.mp hnd_hi).2.2 w hw w hm rfl))
    have hv1_top0 : AllZero (dst.drop (3 * h + 3)) v1.basis := fun w hw => by
      have hnd_hi : (d2a ++ dst.drop (3 * h + 3)).Nodup := hdHi_sp1 ▸ (List.drop_sublist _ _).nodup hnd_dst
      rw [hov1 w (by simp only [Option.toList_none, List.append_nil]; exact fun hm => (List.nodup_append.mp hnd_hi).2.2 w hm w hw rfl),
          hs1a_dst w (List.mem_of_mem_drop hw), hs1_dtop0 w hw]
    have hv2_top_val : regValue (dst.drop (3 * h + 3)) v2.basis =
        (2 ^ (h - 3) - 1) * b2n (v1.basis d3h2) := by
      cases hs2b : v1.basis d3h2 with
      | false =>
        simp only [b2n, Bool.false_eq_true, ↓reduceIte, Nat.mul_zero]
        exact regValue_zero_of_allZero (fun w hw => by rw [hmv2 w hw, hv1_top0 w hw, hs2b]; rfl)
      | true =>
        simp only [b2n, ↓reduceIte, Nat.mul_one]
        have hall : ∀ w ∈ dst.drop (3 * h + 3), v2.basis w = true := fun w hw => by
          rw [hmv2 w hw, hv1_top0 w hw, hs2b]; rfl
        rw [regValue_allTrue _ _ hall, List.length_drop, hdst]
        have : 4 * h - (3 * h + 3) = h - 3 := by omega
        rw [this]
    have hv2_dHi : regValue dHi v2.basis = D2 + (2 ^ (3 * h - 1) - 2 ^ (2 * h + 2)) * b2n (v1.basis d3h2) := by
      rw [hdHi_sp1, regValue_append, hd2a_len, hv2_d2a, hv2_top_val]
      have h1 : 1 ≤ 2 ^ (h - 3) := Nat.one_le_pow _ _ (by decide)
      have hpow : 2 ^ (2 * h + 2) * 2 ^ (h - 3) = 2 ^ (3 * h - 1) := by
        rw [← pow_add]; congr 1; omega
      cases v1.basis d3h2 with
      | false => simp [b2n]
      | true =>
        simp only [b2n, ↓reduceIte, Nat.mul_one]
        zify [h1, show 2 ^ (2 * h + 2) ≤ 2 ^ (3 * h - 1) by exact Nat.pow_le_pow_right (by decide) (by omega)] at hpow ⊢
        linarith
    -- Now prove the unified sign-extension congruence for `v2`!
    have hv2_mod : (regValue dHi v2.basis + P2 + 2 ^ (2 * h) * s1b) % 2 ^ (3 * h - 1) =
        D1 % 2 ^ (3 * h - 1) := by
      have h22 : 2 ^ (2 * h + 2) = 4 * 2 ^ (2 * h) := by rw [pow_add]; ring
      have h21 : 2 ^ (2 * h + 1) = 2 * 2 ^ (2 * h) := by rw [pow_succ, Nat.mul_comm]
      have hle_M : 2 ^ (2 * h + 2) ≤ 2 ^ (3 * h - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      cases hs1v : s1.basis d3h1 with
      | false =>
        have hs1b0 : s1b = 0 := by simp [s1b, hs1v, b2n]
        rw [hs1b0] at hvv1 ⊢
        by_cases hle : P2 ≤ D1
        · have hD2_eq : D2 = D1 - P2 := by
            rw [hvv1]; have : 2 ^ (2 * h + 2) + 2 ^ (2 * h + 2) + (D1 + 3 * 2 ^ (2 * h) * 0) - P2 =
                (D1 - P2) + 2 ^ (2 * h + 2) * 2 := by omega
            rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
          have hs2_0 : b2n (v1.basis d3h2) = 0 := by rw [← hD2_top, hD2_eq]; exact Nat.div_eq_of_lt (by omega)
          rw [hv2_dHi, hs2_0, hD2_eq]; simp; congr 1; omega
        · have hD2_eq : D2 = 2 ^ (2 * h + 2) + D1 - P2 := by
            rw [hvv1]; have : 2 ^ (2 * h + 2) + 2 ^ (2 * h + 2) + (D1 + 3 * 2 ^ (2 * h) * 0) - P2 =
                (2 ^ (2 * h + 2) + D1 - P2) + 2 ^ (2 * h + 2) * 1 := by omega
            rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
          have hs2_1 : b2n (v1.basis d3h2) = 1 := by
            rw [← hD2_top, hD2_eq]
            have hq : 2 ^ (2 * h + 2) + D1 - P2 = (2 ^ (2 * h + 1) + D1 - P2) + 2 ^ (2 * h + 1) * 1 := by omega
            rw [hq, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (by omega)]
          rw [hv2_dHi, hs2_1, hD2_eq]
          have hsum : 2 ^ (2 * h + 2) + D1 - P2 + (2 ^ (3 * h - 1) - 2 ^ (2 * h + 2)) * 1 + P2 +
              2 ^ (2 * h) * 0 = D1 + 2 ^ (3 * h - 1) * 1 := by omega
          rw [hsum, Nat.add_mul_mod_self_left]
      | true =>
        have hs1b1 : s1b = 1 := by simp [s1b, hs1v, b2n]
        rw [hs1b1] at hvv1 ⊢
        have hD2_eq : D2 = D1 + 3 * 2 ^ (2 * h) - P2 := by
          rw [hvv1]; have : 2 ^ (2 * h + 2) + 2 ^ (2 * h + 2) + (D1 + 3 * 2 ^ (2 * h) * 1) - P2 =
              (D1 + 3 * 2 ^ (2 * h) - P2) + 2 ^ (2 * h + 2) * 2 := by omega
          rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        have hs2_1 : b2n (v1.basis d3h2) = 1 := by
          rw [← hD2_top, hD2_eq]
          have hq : D1 + 3 * 2 ^ (2 * h) - P2 = (D1 + 2 ^ (2 * h) - P2) + 2 ^ (2 * h + 1) * 1 := by omega
          rw [hq, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (by omega)]
        rw [hv2_dHi, hs2_1, hD2_eq]
        have hsum : D1 + 3 * 2 ^ (2 * h) - P2 + (2 ^ (3 * h - 1) - 2 ^ (2 * h + 2)) * 1 + P2 +
            2 ^ (2 * h) * 1 = D1 + 2 ^ (3 * h - 1) * 1 := by omega
        rw [hsum, Nat.add_mul_mod_self_left]
    -- Now add `2^h * P2` via `v3 = run (addGidney tmp2 d2b cs2b none none) m2_rest v2`!
    have hv2_tmp2 : regValue tmp2 v2.basis = P2 :=
      regValue_congr tmp2 _ _ (fun w hw => by
        have hw_ndst : w ∉ dst := fun hm => hdisj_dst_xp w hm (by simp [List.mem_of_mem_take hw])
        rw [hov2 w (fun hm => hw_ndst (List.mem_of_mem_drop hm)),
            hov1 w (by simp only [Option.toList_none, List.append_nil]; exact fun hm => hw_ndst (List.mem_of_mem_drop (List.mem_of_mem_take hm)))])
    have hv3_dHi_lo : regValue (dHi.take h) v3.basis = regValue (dHi.take h) v2.basis :=
      regValue_congr (dHi.take h) _ _ (fun w hw => hov3 w (by
        have hnd_hi : (dHi.take h ++ d2b).Nodup := hdHi_sp2 ▸ (List.drop_sublist _ _).nodup hnd_dst
        simp only [Option.toList_none, List.append_nil]
        exact fun hm => (List.nodup_append.mp hnd_hi).2.2 w hw w hm rfl))
    have hreg_v3_dHi : regValue dHi v3.basis =
        (regValue dHi v2.basis + 2 ^ h * P2) % 2 ^ (3 * h - 1) := by
      have hth_len : (dHi.take h).length = h := by simp [dHi, hdst]; omega
      conv_lhs => rw [hdHi_sp2, regValue_append, hth_len, hv3_dHi_lo, hvv3, hv2_tmp2, hd2b_len, Nat.add_zero]
      have hsp_v2 : regValue dHi v2.basis = regValue (dHi.take h) v2.basis + 2 ^ h * regValue d2b v2.basis := by
        conv_lhs => rw [hdHi_sp2, regValue_append, hth_len]
      rw [hsp_v2]
      have hpow : 2 ^ (3 * h - 1) = 2 ^ h * 2 ^ (2 * h - 1) := by rw [← pow_add]; congr 1; omega
      rw [hpow]
      set X := regValue (dHi.take h) v2.basis
      set Y := regValue d2b v2.basis + P2
      have hX_lt : X < 2 ^ h := by have := regValue_lt (dHi.take h) v2.basis; rwa [hth_len] at this
      have hdm := Nat.div_add_mod Y (2 ^ (2 * h - 1))
      have hmod_lt : Y % 2 ^ (2 * h - 1) < 2 ^ (2 * h - 1) := Nat.mod_lt _ (by positivity)
      have hmul_eq : X + 2 ^ h * regValue d2b v2.basis + 2 ^ h * P2 =
          (X + 2 ^ h * (Y % 2 ^ (2 * h - 1))) + (2 ^ h * 2 ^ (2 * h - 1)) * (Y / 2 ^ (2 * h - 1)) := by
        have hY : 2 ^ h * Y = 2 ^ h * (2 ^ (2 * h - 1) * (Y / 2 ^ (2 * h - 1)) + Y % 2 ^ (2 * h - 1)) :=
          congrArg (2 ^ h * ·) hdm.symm
        calc X + 2 ^ h * regValue d2b v2.basis + 2 ^ h * P2
            = X + 2 ^ h * Y := by dsimp [Y]; ring
          _ = X + 2 ^ h * (2 ^ (2 * h - 1) * (Y / 2 ^ (2 * h - 1)) + Y % 2 ^ (2 * h - 1)) := congrArg (X + ·) hY
          _ = (X + 2 ^ h * (Y % 2 ^ (2 * h - 1))) + (2 ^ h * 2 ^ (2 * h - 1)) * (Y / 2 ^ (2 * h - 1)) := by ring
      have hlt_prod : X + 2 ^ h * (Y % 2 ^ (2 * h - 1)) < 2 ^ h * 2 ^ (2 * h - 1) := by
        have h1 : 2 ^ h * (Y % 2 ^ (2 * h - 1) + 1) ≤ 2 ^ h * 2 ^ (2 * h - 1) :=
          Nat.mul_le_mul_left (2 ^ h) hmod_lt
        rw [Nat.mul_add, Nat.mul_one] at h1
        omega
      rw [hmul_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt_prod]
    refine ⟨hpv3.trans (hpv2.trans hpv1), ?_, ?_⟩
    · intro w hw
      have hnot_2b : w ∉ d2b := fun hm => hw (by rw [hdHi_sp2]; simp [hm])
      have hnot_top : w ∉ dst.drop (3 * h + 3) := fun hm => hw (by rw [hdHi_sp1]; simp [hm])
      have hnot_2a : w ∉ d2a := fun hm => hw (by rw [hdHi_sp1]; simp [hm])
      rw [hov3 w (by simp [hnot_2b]), hov2 w hnot_top, hov1 w (by simp [hnot_2a])]
    · rw [hreg_v3_dHi]
      -- `((W2 + 2^h * P2) % M + P2 + 2^(2h) * s1b) % M = ((W2 + P2 + 2^(2h) * s1b) + 2^h * P2) % M = (D1 + 2^h * P2) % M`!
      rw [Nat.add_assoc, Nat.mod_add_mod]
      have hrearr : regValue dHi v2.basis + 2 ^ h * P2 + (P2 + 2 ^ (2 * h) * s1b) =
          (regValue dHi v2.basis + P2 + 2 ^ (2 * h) * s1b) + 2 ^ h * P2 := by ring
      rw [hrearr, Nat.add_mod, hv2_mod, ← Nat.add_mod]
  -- Apply `run_conjugate_cancel` to Step 2 (`pS2 = mk2 ++ b2 ++ cl2`)!
  have hconj2 := run_conjugate_cancel mk2 b2 cl2 s1 m2 hS2_cancel hb2_spec.1
    (fun w hw => hb2_spec.2.1 w (fun hm => hdisj_dst_xp w (List.mem_of_mem_drop hm) (by
      have hmem := List.mem_toFinset.mp (hcl2_w hw)
      simp only [List.mem_append] at hmem ⊢
      rcases hmem with (hx | ht) | hp
      · left; exact List.mem_of_mem_drop hx
      · right; exact List.mem_of_mem_take ht
      · right; exact List.mem_of_mem_drop (List.mem_of_mem_take hp))))
  dsimp only at hconj2
  rw [← hS2_eq] at hconj2
  set s1b := run b2 ((m2.drop (measurementCount mk2)).take (measurementCount b2)) s1a
  have hs1b_eq : s1b = run b2 (m2.drop (measurementCount mk2)) s1a := run_take b2 _ s1a
  have hdst_ncl2 : ∀ w ∈ dst, w ∉ wires cl2 := fun w hw hcw =>
    hdisj_dst_xp w hw (by
      have hm := List.mem_toFinset.mp (hcl2_w hcw)
      simp only [List.mem_append] at hm ⊢
      rcases hm with (hx | ht) | hp
      · left; exact List.mem_of_mem_drop hx
      · right; exact List.mem_of_mem_take ht
      · right; exact List.mem_of_mem_drop (List.mem_of_mem_take hp))
  have hs2_dst_eq : ∀ w ∈ dst, s2.basis w = s1b.basis w := fun w hw => hconj2.2.2 w (hdst_ncl2 w hw)
  have hs2_out_dst : ∀ w, w ∉ dst → s2.basis w = s1.basis w := by
    intro w hw
    by_cases hcw : w ∈ wires cl2
    · exact hconj2.2.1 w hcw
    · rw [hconj2.2.2 w hcw, hs1b_eq, hb2_spec.2.1 w (fun hm => hw (List.mem_of_mem_drop hm))]
      have hcan := hS2_cancel (m2.take (measurementCount mk2)) []
      have := congrArg (fun st => st.basis w) hcan
      dsimp only at this
      rwa [run_preserves_outside cl2 [] s1a w hcw] at this
  set P2 := regValue tmp2 s1a.basis
  have hP2 : 2 * P2 + 2 + 2 ^ h * regValue b s.basis =
      regValue b s.basis * regValue b s.basis + regValue b s.basis + 2 ^ h * (2 ^ (h - 1) - 1) := by
    have hb_s1 : regValue b s1.basis = regValue b s.basis :=
      regValue_congr b _ _ (fun w hw =>
        (hs1_out_dst w (fun hm => hdisj_dst_xp w hm (by simp [List.mem_of_mem_drop hw]))).trans
        (hs3_xs w (List.mem_of_mem_drop hw)))
    rw [hb_s1, hb_len] at hP2_raw; exact hP2_raw
  have hs2_d0 : s2.basis (dst.headD 0) = false := by
    rw [hs2_dst_eq _ hd0_mem, hs1b_eq]
    have hnot : dst.headD 0 ∉ dHi := by
      have hd_ne : dst ≠ [] := by intro e; subst e; simp at hdst; omega
      cases hde : dst with
      | nil => exact absurd hde hd_ne
      | cons d0 ds =>
        simp only [List.headD_cons]
        have hd0_n : d0 ∉ ds := (List.nodup_cons.mp (hde ▸ hnd_dst)).1
        intro hm; apply hd0_n
        have : dHi = ds.drop h := by simp [dHi, hde]
        rw [this] at hm; exact List.mem_of_mem_drop hm
    rw [hb2_spec.2.1 _ hnot, hs1a_dst _ hd0_mem, hs1_d0]
  have hs2_dLo : regValue dLo s2.basis = P1 % 2 ^ h := by
    have hnot : ∀ w ∈ dLo, w ∉ dHi := fun w hw hm => by
      have hsp := (List.take_append_drop h (dst.drop 1)).symm
      rw [List.drop_drop, show 1 + h = h + 1 by omega] at hsp
      have hnd_d1 : (dLo ++ dHi).Nodup := hsp ▸ (List.drop_sublist 1 dst).nodup hnd_dst
      exact (List.nodup_append.mp hnd_d1).2.2 w hw w hm rfl
    rw [regValue_congr dLo s2.basis s1.basis (fun w hw => by
      rw [hs2_dst_eq w (List.mem_of_mem_drop (List.mem_of_mem_take hw)), hs1b_eq,
          hb2_spec.2.1 w (hnot w hw), hs1a_dst w (List.mem_of_mem_drop (List.mem_of_mem_take hw))])]
    exact hs1_dLo
  have hs2_W3 : (regValue dHi s2.basis + P2 + 2 ^ (2 * h) * b2n (s1.basis d3h1)) % 2 ^ (3 * h - 1) =
      (regValue dMid s1.basis + 2 ^ h * P2) % 2 ^ (3 * h - 1) := by
    rw [regValue_congr dHi s2.basis s1b.basis (fun w hw => hs2_dst_eq w (List.mem_of_mem_drop hw)), hs1b_eq]
    exact hb2_spec.2.2
  -- STEP 4 (`s2 → s4`): linear fix + MSB flip!
  have hs2_pool0 : AllZero pool s2.basis := fun w hw =>
    (hs2_out_dst w (fun hm => hdisj_dst_xp w hm (by simp [hw]))).trans (hs1_pool0 w hw)
  have hs2_xs : ∀ w ∈ xs, s2.basis w = s.basis w := fun w hw =>
    (hs2_out_dst w (fun hm => hdisj_dst_xp w hm (by simp [hw]))).trans
      ((hs1_out_dst w (fun hm => hdisj_dst_xp w hm (by simp [hw]))).trans (hs3_xs w hw))
  set a1 := pool.take h
  set a2 := (pool.drop h).take h
  set cs4 := (pool.drop (2 * h)).take (4 * h - 2)
  set src := a.tail ++ a1 ++ a2 ++ b
  set a0w := a.headD 0
  set d0w := dst.headD 0
  set dTopw := (dst.drop (4 * h - 1)).headD 0
  have ha_eq : a = a0w :: a.tail := by
    cases ha : a with | nil => rw [ha] at ha_len; simp at ha_len; omega | cons _ _ => simp [a0w, ha]
  have hd_eq : dst = d0w :: dst.tail := by
    cases hd : dst with | nil => rw [hd] at hdst; simp at hdst; omega | cons _ _ => simp [d0w, hd]
  have hdt_sp : dst.tail = dLo ++ dHi := by
    have : dst.tail = dst.drop 1 := by cases dst <;> rfl
    rw [this]; dsimp only [dLo, dHi]
    have := (List.take_append_drop h (dst.drop 1)).symm
    rwa [List.drop_drop, show 1 + h = h + 1 by omega] at this
  have hs2_dt : regValue dst.tail s2.basis = P1 % 2 ^ h + 2 ^ h * regValue dHi s2.basis := by
    rw [hdt_sp, regValue_append, show dLo.length = h by simp [dLo, hdst]; omega, hs2_dLo]
  -- Split `pS4` into `pre4 ++ addGidney ++ post4 ++ [.X dTopw]`!
  have hm_cx : measurementCount [.CX a0w d0w] = 0 := rfl
  have hm_c1 : measurementCount (copyReg a a1) = 0 := by
    have hc := copyReg_counts a a1 (by simp [ha_len, a1]; omega); simp [progCounts] at hc; exact hc.2.1
  have hm_c2 : measurementCount (copyReg a a2) = 0 := by
    have hc := copyReg_counts a a2 (by simp [ha_len, a2]; omega); simp [progCounts] at hc; exact hc.2.1
  have hm_nt : measurementCount (notReg a) = 0 := by
    have hc := notReg_counts a; simp [progCounts] at hc; exact hc.2.1
  have hs4_split : s4 =
      run [.X dTopw] []
        (run (copyReg a a1) []
          (run (copyReg a a2) []
            (run (notReg a) []
              (run (addGidney src dst.tail cs4 (some a0w) none) m4
                (run (notReg a) []
                  (run (copyReg a a2) []
                    (run (copyReg a a1) []
                      (run [.CX a0w d0w] [] s2)))))))) := by
    have hp4 : pS4 = [.CX a0w d0w] ++ (copyReg a a1 ++ (copyReg a a2 ++ (notReg a ++
        (addGidney src dst.tail cs4 (some a0w) none ++ (notReg a ++ (copyReg a a2 ++ (copyReg a a1 ++ [.X dTopw]))))))) := by
      dsimp only [pS4, k2Step4Make, a1, a2, cs4, src, a0w, d0w, dTopw]
      simp only [List.append_assoc]
    dsimp only [s4]
    rw [hp4, run_append, hm_cx, List.take_zero, List.drop_zero,
        run_append, hm_c1, List.take_zero, List.drop_zero,
        run_append, hm_c2, List.take_zero, List.drop_zero,
        run_append, hm_nt, List.take_zero, List.drop_zero,
        run_append, run_take (addGidney src dst.tail cs4 (some a0w) none) m4,
        run_append, hm_nt, List.take_zero, List.drop_zero,
        run_append, hm_c2, List.take_zero, List.drop_zero,
        run_append, hm_c1, List.take_zero, List.drop_zero]
    rfl
  set w1 := run [.CX a0w d0w] [] s2
  set w2 := run (copyReg a a1) [] w1
  set w3 := run (copyReg a a2) [] w2
  set w4 := run (notReg a) [] w3
  set w5 := run (addGidney src dst.tail cs4 (some a0w) none) m4 w4
  set w6 := run (notReg a) [] w5
  set w7 := run (copyReg a a2) [] w6
  set w8 := run (copyReg a a1) [] w7
  -- Trace `w1..w4`!
  have hw1_out : ∀ w, w ≠ d0w → w1.basis w = s2.basis w := fun w hw => by simp [w1, run, writeBit_ne _ hw]
  have hw1_d0 : w1.basis d0w = s.basis a0w := by
    simp only [w1, run, writeBit_self, hs2_d0, Bool.false_xor]
    exact hs2_xs a0w (List.mem_of_mem_take (show a0w ∈ a by rw [ha_eq]; simp))
  have ha_len1 : a.length = a1.length := by simp [ha_len, a1]; omega
  have ha_len2 : a.length = a2.length := by simp [ha_len, a2]; omega
  obtain ⟨hpw2, _, how2⟩ := copyReg_spec a a1 ha_len1 h4b w1 []
  have hw2_a1 : regValue a1 w2.basis = regValue a s.basis := by
    have h1 := copyReg_allZero_regValue a a1 ha_len1 h4b w1 []
      (fun w hw => (hw1_out w (fun he => hdisj_pool_xd w (List.mem_of_mem_take hw) (by rw [he]; exact List.mem_append_right xs hd0_mem))).trans
        (hs2_pool0 w (List.mem_of_mem_take hw)))
    rw [h1]
    exact regValue_congr a _ _ (fun w hw =>
      (hw1_out w (fun he => hdisj_dst_xp d0w hd0_mem (by rw [← he]; simp [List.mem_of_mem_take hw]))).trans
      (hs2_xs w (List.mem_of_mem_take hw)))
  obtain ⟨hpw3, _, how3⟩ := copyReg_spec a a2 ha_len2 h4c w2 []
  have ha1_disj_a2 : ∀ w ∈ a2, w ∉ a1 := fun w hw hm => by
    have hnd_p : (a1 ++ a2 ++ (pool.drop h).drop h).Nodup :=
      nodup_split3 pool h h ((List.sublist_append_of_sublist_right (List.Sublist.refl _)).nodup hnd)
    exact (List.nodup_append.mp (List.sublist_append_left _ _ |>.nodup hnd_p)).2.2 w hm w hw rfl
  have ha_not_pool : ∀ w ∈ a, w ∉ pool := fun w hw hm =>
    hdisj_pool_xd w hm (by simp [List.mem_of_mem_take hw])
  have hw3_a2 : regValue a2 w3.basis = regValue a s.basis := by
    have h1 := copyReg_allZero_regValue a a2 ha_len2 h4c w2 []
      (fun w hw => (how2 w (ha1_disj_a2 w hw)).trans
        ((hw1_out w (fun he => hdisj_pool_xd w (List.mem_of_mem_drop (List.mem_of_mem_take hw))
          (by rw [he]; exact List.mem_append_right xs hd0_mem))).trans
        (hs2_pool0 w (List.mem_of_mem_drop (List.mem_of_mem_take hw)))))
    rw [h1]
    exact regValue_congr a _ _ (fun w hw =>
      (how2 w (fun hm => ha_not_pool w hw (List.mem_of_mem_take hm))).trans
      ((hw1_out w (fun he => hdisj_dst_xp d0w hd0_mem (by rw [← he]; simp [List.mem_of_mem_take hw]))).trans
      (hs2_xs w (List.mem_of_mem_take hw))))
  obtain ⟨hpw4, hmw4, how4⟩ := notReg_spec a h4d w3 []
  have hw4_cs40 : AllZero cs4 w4.basis := fun w hw => by
    have hnd_p : (a1 ++ a2 ++ (pool.drop h).drop h).Nodup :=
      nodup_split3 pool h h ((List.sublist_append_of_sublist_right (List.Sublist.refl _)).nodup hnd)
    have hwc : w ∈ (pool.drop h).drop h := by
      rw [List.drop_drop, show h + h = 2 * h by omega]; exact List.mem_of_mem_take hw
    have hw_na : w ∉ a := fun hm => ha_not_pool w hm (List.mem_of_mem_drop (List.mem_of_mem_take hw))
    have hw_na12 : w ∉ a1 ++ a2 := fun hm => (List.nodup_append.mp hnd_p).2.2 w hm w hwc rfl
    rw [how4 w hw_na, how3 w (fun hm => hw_na12 (by simp [hm])), how2 w (fun hm => hw_na12 (by simp [hm])),
        hw1_out w (fun he => hdisj_pool_xd w (List.mem_of_mem_drop (List.mem_of_mem_take hw))
          (by rw [he]; exact List.mem_append_right xs hd0_mem)),
        hs2_pool0 w (List.mem_of_mem_drop (List.mem_of_mem_take hw))]
  have hdt_len : dst.tail.length = 4 * h - 1 := by simp [hdst]
  have hsrc_len : src.length = 4 * h - 1 := by
    simp [src, ha_len, hb_len, a1, a2]; omega
  obtain ⟨hpw5, hvw5, how5⟩ := addGidney_spec src dst.tail cs4 (some a0w) none (by simpa using h4e)
    (by intro e; rw [e] at hdt_len; simp at hdt_len; omega) (by omega) (by simp [cs4, hdt_len]; omega) w4 m4 hw4_cs40 (fun _ h => nomatch h)
  dsimp only at hvw5
  -- Show `w4` values for `dst.tail`, `src`, `a0w`!
  have hw4_dt : regValue dst.tail w4.basis = P1 % 2 ^ h + 2 ^ h * regValue dHi s2.basis := by
    rw [← hs2_dt]
    exact regValue_congr dst.tail _ _ (fun w hw => by
      have hwd : w ∈ dst := List.mem_of_mem_tail hw
      have hna : w ∉ a := fun hm => hdisj_dst_xp w hwd (by simp [List.mem_of_mem_take hm])
      have hna2 : w ∉ a2 := fun hm => hdisj_dst_xp w hwd (by simp [List.mem_of_mem_drop (List.mem_of_mem_take hm)])
      have hna1 : w ∉ a1 := fun hm => hdisj_dst_xp w hwd (by simp [List.mem_of_mem_take hm])
      have hnd0 : w ≠ d0w := fun he => (List.nodup_cons.mp (hd_eq ▸ hnd_dst)).1 (he ▸ hw)
      rw [how4 w hna, how3 w hna2, how2 w hna1, hw1_out w hnd0])
  have hw4_a0 : w4.basis a0w = !s.basis a0w := by
    have ha0_in : a0w ∈ a := by rw [ha_eq]; simp
    rw [hmw4 a0w ha0_in,
        how3 a0w (fun hm => ha_not_pool a0w ha0_in (List.mem_of_mem_drop (List.mem_of_mem_take hm))),
        how2 a0w (fun hm => ha_not_pool a0w ha0_in (List.mem_of_mem_take hm)),
        hw1_out a0w h4a, hs2_xs a0w (List.mem_of_mem_take ha0_in)]
  have hw4_src : regValue src w4.basis =
      (2 ^ (h - 1) - 1 - regValue a.tail s.basis) +
      2 ^ (h - 1) * regValue a s.basis +
      2 ^ (2 * h - 1) * regValue a s.basis +
      2 ^ (3 * h - 1) * regValue b s.basis := by
    dsimp only [src]
    rw [regValue_append, regValue_append, regValue_append]
    have h1 : a.tail.length = h - 1 := by simp [ha_len]
    have h2 : a1.length = h := by simp [a1]; omega
    have h3 : a2.length = h := by simp [a2]; omega
    simp only [List.length_append, h1, h2, h3]
    have hat_v : regValue a.tail w4.basis = 2 ^ (h - 1) - 1 - regValue a.tail s.basis := by
      have hnot_eq : ∀ w ∈ a.tail, w4.basis w = !s.basis w := fun w hw => by
        have hwa : w ∈ a := List.mem_of_mem_tail hw
        rw [hmw4 w hwa,
            how3 w (fun hm => ha_not_pool w hwa (List.mem_of_mem_drop (List.mem_of_mem_take hm))),
            how2 w (fun hm => ha_not_pool w hwa (List.mem_of_mem_take hm)),
            hw1_out w (fun he => hdisj_dst_xp d0w hd0_mem (by rw [← he]; simp [List.mem_of_mem_take hwa])),
            hs2_xs w (List.mem_of_mem_take hwa)]
      have hnot := regValue_not a.tail s.basis
      rw [h1] at hnot
      rw [regValue_congr a.tail w4.basis (fun w => !s.basis w) hnot_eq]
      omega
    have ha1_v : regValue a1 w4.basis = regValue a s.basis := by
      rw [← hw2_a1]
      exact regValue_congr a1 _ _ (fun w hw =>
        (how4 w (fun hm => ha_not_pool w hm (List.mem_of_mem_take hw))).trans
        (how3 w (fun hm => ha1_disj_a2 w hm hw)))
    have ha2_v : regValue a2 w4.basis = regValue a s.basis := by
      rw [← hw3_a2]
      exact regValue_congr a2 _ _ (fun w hw =>
        how4 w (fun hm => ha_not_pool w hm (List.mem_of_mem_drop (List.mem_of_mem_take hw))))
    have hb_v : regValue b w4.basis = regValue b s.basis :=
      regValue_congr b _ _ (fun w hw => by
        have hnb_a : w ∉ a := fun hm => (List.nodup_append.mp (by
          rw [show a ++ b = xs from List.take_append_drop h xs]
          exact ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _)).nodup hnd)).2.2 w hm w hw rfl
        have hnb_p : w ∉ pool := fun hm => hdisj_pool_xd w hm (by simp [List.mem_of_mem_drop hw])
        rw [how4 w hnb_a, how3 w (fun hm => hnb_p (List.mem_of_mem_drop (List.mem_of_mem_take hm))),
            how2 w (fun hm => hnb_p (List.mem_of_mem_take hm)),
            hw1_out w (fun he => hdisj_dst_xp d0w hd0_mem (by rw [← he]; simp [List.mem_of_mem_drop hw])),
            hs2_xs w (List.mem_of_mem_drop hw)])
    rw [hat_v, ha1_v, ha2_v, hb_v, show h - 1 + h = 2 * h - 1 by omega, show 2 * h - 1 + h = 3 * h - 1 by omega]
  -- Show `w5 → w8` restores `a`, `a1`, `a2`, leaves `dst` untouched!
  obtain ⟨hpw6, hmw6, how6⟩ := notReg_spec a h4d w5 []
  obtain ⟨hpw7, _, how7⟩ := copyReg_spec a a2 ha_len2 h4c w6 []
  obtain ⟨hpw8, _, how8⟩ := copyReg_spec a a1 ha_len1 h4b w7 []
  have hw5_a_eq : ∀ w ∈ a, w5.basis w = w4.basis w := fun w hw =>
    how5 w (by simp only [Option.toList_none, List.append_nil]; exact fun hm => hdisj_dst_xp w (List.mem_of_mem_tail hm) (by simp [List.mem_of_mem_take hw]))
  have hw6_a_eq : ∀ w ∈ a, w6.basis w = w3.basis w := fun w hw => by
    rw [hmw6 w hw, hw5_a_eq w hw, hmw4 w hw, Bool.not_not]
  have hw6_a2_eq : ∀ w ∈ a2, w6.basis w = w3.basis w := fun w hw => by
    have hna : w ∉ a := fun hm => ha_not_pool w hm (List.mem_of_mem_drop (List.mem_of_mem_take hw))
    have hnd : w ∉ dst.tail := fun hm => hdisj_dst_xp w (List.mem_of_mem_tail hm) (by simp [List.mem_of_mem_drop (List.mem_of_mem_take hw)])
    rw [how6 w hna, how5 w (by simp [hnd]), how4 w hna]
  have hw7_a2_zero : AllZero a2 w7.basis := fun w hw => by
    have hidx : ∃ i, ∃ hi : i < a2.length, a2[i]'hi = w := List.mem_iff_getElem.mp hw
    obtain ⟨i, hi, rfl⟩ := hidx
    have hcp7 := (copyReg_spec a a2 ha_len2 h4c w6 []).2.1 i (by omega)
    have hcp3 := (copyReg_spec a a2 ha_len2 h4c w2 []).2.1 i (by omega)
    have hw2_z : w2.basis (a2[i]'hi) = false := by
      rw [how2 _ (ha1_disj_a2 _ (List.getElem_mem hi)),
          hw1_out _ (fun he => hdisj_pool_xd _ (List.mem_of_mem_drop (List.mem_of_mem_take (List.getElem_mem hi)))
            (by rw [he]; exact List.mem_append_right xs hd0_mem)),
          hs2_pool0 _ (List.mem_of_mem_drop (List.mem_of_mem_take (List.getElem_mem hi)))]
    have hw3_a : w3.basis (a[i]'(by omega)) = w2.basis (a[i]'(by omega)) :=
      how3 _ (fun hm => ha_not_pool _ (List.getElem_mem _) (List.mem_of_mem_drop (List.mem_of_mem_take hm)))
    rw [hcp7, hw6_a2_eq _ (List.getElem_mem hi), hw6_a_eq _ (List.getElem_mem _), hcp3, hw2_z, hw3_a]
    simp
  have hw8_a1_zero : AllZero a1 w8.basis := fun w hw => by
    have hidx : ∃ i, ∃ hi : i < a1.length, a1[i]'hi = w := List.mem_iff_getElem.mp hw
    obtain ⟨i, hi, rfl⟩ := hidx
    have hcp8 := (copyReg_spec a a1 ha_len1 h4b w7 []).2.1 i (by omega)
    have hcp2 := (copyReg_spec a a1 ha_len1 h4b w1 []).2.1 i (by omega)
    have hna2 : a1[i]'hi ∉ a2 := fun hm => ha1_disj_a2 _ hm (List.getElem_mem hi)
    have hna : a1[i]'hi ∉ a := fun hm => ha_not_pool _ hm (List.mem_of_mem_take (List.getElem_mem hi))
    have hnd : a1[i]'hi ∉ dst.tail := fun hm => hdisj_dst_xp _ (List.mem_of_mem_tail hm) (by simp [List.mem_of_mem_take (List.getElem_mem hi)])
    have hw1_z : w1.basis (a1[i]'hi) = false := by
      rw [hw1_out _ (fun he => hdisj_pool_xd _ (List.mem_of_mem_take (List.getElem_mem hi))
            (by rw [he]; exact List.mem_append_right xs hd0_mem)),
          hs2_pool0 _ (List.mem_of_mem_take (List.getElem_mem hi))]
    have hw7_a : w7.basis (a[i]'(by omega)) = w1.basis (a[i]'(by omega)) := by
      rw [how7 _ (fun hm => ha_not_pool _ (List.getElem_mem _) (List.mem_of_mem_drop (List.mem_of_mem_take hm))),
          hw6_a_eq _ (List.getElem_mem _),
          how3 _ (fun hm => ha_not_pool _ (List.getElem_mem _) (List.mem_of_mem_drop (List.mem_of_mem_take hm))),
          how2 _ (fun hm => ha_not_pool _ (List.getElem_mem _) (List.mem_of_mem_take hm))]
    rw [hcp8, how7 _ hna2, how6 _ hna, how5 _ (by simp [hnd]), how4 _ hna, how3 _ hna2, hcp2, hw1_z, hw7_a]
    simp
  have hw8_dst : ∀ w ∈ dst, w8.basis w = w5.basis w := fun w hw => by
    rw [how8 w (fun hm => hdisj_dst_xp w hw (by simp [List.mem_of_mem_take hm])),
        how7 w (fun hm => hdisj_dst_xp w hw (by simp [List.mem_of_mem_drop (List.mem_of_mem_take hm)])),
        how6 w (fun hm => hdisj_dst_xp w hw (by simp [List.mem_of_mem_take hm]))]
  have hs4_out_dst : ∀ w, w ∉ dst → s4.basis w = s.basis w := by
    intro w hw
    rw [hs4_split]
    have hntop : w ≠ dTopw := fun he => hw (he ▸ headD_drop_mem dst (4 * h - 1) (by omega))
    simp only [run, writeBit_ne _ hntop]
    by_cases h1 : w ∈ a1
    · rw [hw8_a1_zero w h1]; exact (hpool0 w (List.mem_of_mem_take h1)).symm
    · rw [how8 w h1]
      by_cases h2 : w ∈ a2
      · rw [hw7_a2_zero w h2]; exact (hpool0 w (List.mem_of_mem_drop (List.mem_of_mem_take h2))).symm
      · rw [how7 w h2]
        by_cases ha_m : w ∈ a
        · rw [hw6_a_eq w ha_m, how3 w h2, how2 w h1,
              hw1_out w (fun he => hw (he ▸ hd0_mem)),
              hs2_xs w (List.mem_of_mem_take ha_m)]
        · rw [how6 w ha_m, how5 w (by simp only [Option.toList_none, List.append_nil]; exact fun hm => hw (List.mem_of_mem_tail hm)),
              how4 w ha_m, how3 w h2, how2 w h1,
              hw1_out w (fun he => hw (he ▸ hd0_mem)),
              hs2_out_dst w hw, hs1_out_dst w hw,
              hout3 w (fun hm => hw (List.mem_of_mem_drop (List.mem_of_mem_take hm)))]
  -- Compute final `regValue dst s4.basis`!
  have hs4_val : regValue dst s4.basis = regValue xs s.basis * regValue xs s.basis := by
    have hdTop_eq : dst.tail = dst.tail.dropLast ++ [dTopw] := by
      have hsp := (List.take_append_drop (4 * h - 2) dst.tail).symm
      have hd_drop : dst.tail.drop (4 * h - 2) = [dTopw] := by
        have hlen1 : (dst.drop (4 * h - 1)).length = 1 := by simp [hdst]; omega
        have heq : dst.tail.drop (4 * h - 2) = dst.drop (4 * h - 1) := by
          rw [show dst.tail = dst.drop 1 by cases dst <;> rfl, List.drop_drop, show 1 + (4 * h - 2) = 4 * h - 1 by omega]
        rw [heq]
        cases h' : dst.drop (4 * h - 1) with
        | nil => rw [h'] at hlen1; simp at hlen1
        | cons x xs' =>
          cases xs' with
          | cons _ _ => rw [h'] at hlen1; simp at hlen1
          | nil => simp [dTopw, h']
      have hdl : dst.tail.dropLast = dst.tail.take (4 * h - 2) := by
        rw [List.dropLast_eq_take, hdt_len]; rfl
      rw [hdl, ← hd_drop]; exact hsp
    have hs4_d0 : s4.basis d0w = s.basis a0w := by
      have h0_ne_top : d0w ≠ dTopw := by
        have hmem : dTopw ∈ dst.tail := by rw [hdTop_eq]; simp
        exact fun he => (List.nodup_cons.mp (hd_eq ▸ hnd_dst)).1 (he ▸ hmem)
      rw [hs4_split]; simp only [run, writeBit_ne _ h0_ne_top]
      rw [hw8_dst d0w hd0_mem,
          how5 d0w (by simp only [Option.toList_none, List.append_nil]; exact (List.nodup_cons.mp (hd_eq ▸ hnd_dst)).1),
          how4 d0w (fun hm => hdisj_dst_xp d0w hd0_mem (by simp [List.mem_of_mem_take hm])),
          how3 d0w (fun hm => hdisj_dst_xp d0w hd0_mem (by simp [List.mem_of_mem_drop (List.mem_of_mem_take hm)])),
          how2 d0w (fun hm => hdisj_dst_xp d0w hd0_mem (by simp [List.mem_of_mem_take hm])),
          hw1_d0]
    have hs4_dt : regValue dst.tail s4.basis =
        (regValue dst.tail w5.basis + 2 ^ (4 * h - 2)) % 2 ^ (4 * h - 1) := by
      have hdl_len : dst.tail.dropLast.length = 4 * h - 2 := by rw [List.length_dropLast, hdt_len]; omega
      have htop_not_dl : dTopw ∉ dst.tail.dropLast := by
        have hnd_dt : (dst.tail.dropLast ++ [dTopw]).Nodup := hdTop_eq ▸ (List.nodup_cons.mp (hd_eq ▸ hnd_dst)).2
        exact fun hm => (List.nodup_append.mp hnd_dt).2.2 dTopw hm dTopw (List.mem_singleton_self _) rfl
      have hlo_eq : regValue dst.tail.dropLast s4.basis = regValue dst.tail.dropLast w5.basis :=
        regValue_congr dst.tail.dropLast _ _ (fun w hw => by
          have hne : w ≠ dTopw := fun he => htop_not_dl (he ▸ hw)
          rw [hs4_split]; simp only [run, writeBit_ne _ hne]
          exact hw8_dst w (List.mem_of_mem_tail (List.dropLast_subset _ hw)))
      have htop_eq : s4.basis dTopw = !w5.basis dTopw := by
        rw [hs4_split]; simp only [run, writeBit_self, hw8_dst dTopw (headD_drop_mem dst (4 * h - 1) (by omega))]
      conv_lhs => rw [hdTop_eq, regValue_append, regValue_cons, regValue_nil, hdl_len, hlo_eq, htop_eq]
      conv_rhs => rw [hdTop_eq, regValue_append, regValue_cons, regValue_nil, hdl_len]
      have hlt : regValue dst.tail.dropLast w5.basis < 2 ^ (4 * h - 2) := by
        have := regValue_lt dst.tail.dropLast w5.basis; rwa [hdl_len] at this
      have hpow : 2 ^ (4 * h - 1) = 2 * 2 ^ (4 * h - 2) := by
        rw [show 4 * h - 1 = (4 * h - 2) + 1 by omega, pow_succ, Nat.mul_comm]
      cases w5.basis dTopw with
      | false =>
        simp only [Bool.not_false, b2n, ↓reduceIte, Bool.false_eq_true, Nat.mul_zero, Nat.add_zero, Nat.mul_one]
        exact (Nat.mod_eq_of_lt (by omega)).symm
      | true =>
        simp only [Bool.not_true, b2n, Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, Nat.add_zero, Nat.mul_one]
        have hsum : regValue dst.tail.dropLast w5.basis + 2 ^ (4 * h - 2) + 2 ^ (4 * h - 2) =
            regValue dst.tail.dropLast w5.basis + 2 ^ (4 * h - 1) * 1 := by omega
        rw [hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    rw [hd_eq, regValue_cons, hs4_d0]
    have hxs_val : regValue xs s.basis = regValue a s.basis + 2 ^ h * regValue b s.basis := by
      conv_lhs => rw [← List.take_append_drop h xs, regValue_append, ha_len]
    rw [hxs_val]
    have ha_sp : regValue a s.basis = b2n (s.basis a0w) + 2 * regValue a.tail s.basis := by
      conv_lhs => rw [ha_eq, regValue_cons]
    have hb2n_not : b2n (!s.basis a0w) = 1 - b2n (s.basis a0w) := by cases s.basis a0w <;> decide
    rw [hw4_dt, hw4_src, hw4_a0, hb2n_not, hdt_len] at hvw5
    rw [hvw5] at hs4_dt
    exact k2_v3_ident h hh (regValue a s.basis) (regValue b s.basis) (b2n (s.basis a0w))
      (regValue a.tail s.basis) P1 P2 P3 (regValue dMid s1.basis) (regValue dHi s2.basis)
      (regValue dst.tail s4.basis) (b2n (s1.basis d3h1))
      (by have := regValue_lt a s.basis; rwa [ha_len] at this)
      (by have := regValue_lt b s.basis; rwa [hb_len] at this) ha_sp
      (by cases s.basis a0w <;> simp [b2n]) hP1 hP2 hP3 hs1_D1 hs2_W3 hs4_dt
  refine ⟨?_, hs4_val, fun w hw => (hs4_out_dst w (fun hm => hdisj_dst_xp w hm (by simp [hw]))).trans (hpool0 w hw),
    hs4_out_dst⟩
  rw [hs4_split]
  change w8.phase = s.phase
  exact hpw8.trans (hpw7.trans (hpw6.trans (hpw5.trans (hpw4.trans (hpw3.trans (hpw2.trans
    (hconj2.1.trans (hconj1.1.trans hp3))))))))

/-- Exact cancellation: `k2HeldV3Clear` restores the exact pre-state of `k2HeldV3Make`. -/
theorem k2HeldV3_cancel (h : Nat) (xs dst pool : List Wire)
    (hh : 3 ≤ h) (hxs : xs.length = 2 * h) (hdst : dst.length = 4 * h)
    (hpool : k2PoolNeed h ≤ pool.length) (hnd : (xs ++ dst ++ pool).Nodup)
    (s : State) (m1 m2 : List Bool)
    (hdst0 : AllZero dst s.basis) (hpool0 : AllZero pool s.basis) :
    run (k2HeldV3Clear xs dst pool) m2 (run (k2HeldV3Make xs dst pool) m1 s) = s := by
  have hh_eq : xs.length / 2 = h := by omega
  set a := xs.take h
  set b := xs.drop h
  have ha_len : a.length = h := by simp [a, hxs]; omega
  have hb_len : b.length = h := by simp [b, hxs]; omega
  have hp_s3 : (3 * h + 1) + max (h - 2) (triCarryNeed (h - 1)) ≤ pool.length := by
    unfold k2PoolNeed at hpool; omega
  have hp_s2 : (4 * h - 1) + max (h - 3) (triCarryNeed (h - 2)) ≤ pool.length := by
    unfold k2PoolNeed at hpool; omega
  have hp_s4 : 6 * h - 2 ≤ pool.length := by unfold k2PoolNeed at hpool; omega
  have htri_le : triCarryNeed (h - 2) ≤ triCarryNeed (h - 1) := by
    unfold triCarryNeed; exact Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
  obtain ⟨h1a, h1b, h1c, h1d, h1e⟩ := k2Step1_nodups h xs dst pool hh hxs hdst hpool hnd
  obtain ⟨h2a, h2b, h2c, h2d⟩ := k2Step2_nodups h xs dst pool hh hxs hdst hpool hnd
  obtain ⟨h4a, h4b, h4c, h4d, h4e⟩ := k2Step4_nodups h xs dst pool hh hxs hdst hpool hnd
  have hdisj_dst_xp : ∀ w ∈ dst, w ∉ xs ++ pool := fun w hw hm => by
    have hperm : List.Perm ((xs ++ pool) ++ dst) (xs ++ dst ++ pool) := by
      simp only [List.append_assoc]; exact List.Perm.append_left xs List.perm_append_comm
    exact (List.nodup_append.mp (hperm.nodup_iff.mpr hnd)).2.2 w hm w hw rfl
  have hdisj_pool_xd : ∀ w ∈ pool, w ∉ xs ++ dst := fun w hw hm =>
    (List.nodup_append.mp hnd).2.2 w hm w hw rfl
  have hnd_dst : dst.Nodup :=
    ((List.sublist_append_of_sublist_right (List.Sublist.refl dst)).trans (List.sublist_append_left _ _)).nodup hnd
  -- Unfold into 4 make steps and 4 clear steps!
  rw [k2HeldV3Make, k2HeldV3Clear, hh_eq]
  set pS3 := k2Step3Make h a b dst pool
  set pS1 := k2Step1Make h a dst pool
  set pS2 := k2Step2Make h b dst pool
  set pS4 := k2Step4Make h a b dst pool
  set cS4 := k2Step4Clear h a b dst pool
  set cS2 := k2Step2Clear h b dst pool
  set cS1 := k2Step1Clear h a dst pool
  -- Telescope: `cS4 ∘ pS4 = id`, `cS2 ∘ pS2 = id`, `cS1 ∘ pS1 = id`, `pS3 ∘ pS3 = id`!
  rw [run_append (pS3 ++ pS1 ++ pS2) pS4, run_append (pS3 ++ pS1) pS2, run_append pS3 pS1]
  set m3 := ((m1.take (measurementCount (pS3 ++ pS1 ++ pS2))).take (measurementCount (pS3 ++ pS1))).take (measurementCount pS3)
  set m1' := ((m1.take (measurementCount (pS3 ++ pS1 ++ pS2))).take (measurementCount (pS3 ++ pS1))).drop (measurementCount pS3)
  set m2' := (m1.take (measurementCount (pS3 ++ pS1 ++ pS2))).drop (measurementCount (pS3 ++ pS1))
  set m4 := m1.drop (measurementCount (pS3 ++ pS1 ++ pS2))
  set s3 := run pS3 m3 s
  set s1 := run pS1 m1' s3
  set s2 := run pS2 m2' s1
  -- We track `AllZero pool` at `s3`, `s1`, `s2` (and `d3h1 = false`, `d3h2 = false` at `s3`)!
  obtain ⟨_, hout3, _, hcan3⟩ := k2Step3Make_spec h xs dst pool hh hxs hdst hpool hnd s m3 hpool0
  have hs3_pool0 : AllZero pool s3.basis := fun w hw =>
    (hout3 w (fun hm => hdisj_dst_xp w (List.mem_of_mem_drop (List.mem_of_mem_take hm)) (by simp [hw]))).trans (hpool0 w hw)
  have hs3_d310 : s3.basis ((dst.drop (3 * h + 1)).headD 0) = false := by
    have hnm : (dst.drop (3 * h + 1)).headD 0 ∉ (dst.drop (h + 1)).take (2 * h) := by
      have hsp := (List.take_append_drop (2 * h) (dst.drop (h + 1))).symm
      rw [List.drop_drop, show h + 1 + 2 * h = 3 * h + 1 by omega] at hsp
      have hnd_d : ((dst.drop (h + 1)).take (2 * h) ++ dst.drop (3 * h + 1)).Nodup :=
        hsp ▸ (List.drop_sublist _ _).nodup hnd_dst
      exact fun hm => (List.nodup_append.mp hnd_d).2.2 _ hm _ (headD_drop_mem (dst.drop (3 * h + 1)) 0 (by simp [hdst]; omega)) rfl
    exact (hout3 _ hnm).trans (hdst0 _ (headD_drop_mem dst (3 * h + 1) (by omega)))
  have hs3_bor0 : AllZero (dst.headD 0 :: dst.drop (3 * h + 3)) s3.basis := fun w hw => by
    have hnd_dst_sp := (dst_active_bor_perm h dst hh hdst).nodup_iff.mpr hnd_dst
    have hnm : w ∉ (dst.drop (h + 1)).take (2 * h) := fun hm =>
      (List.nodup_append.mp hnd_dst_sp).2.2 w (by simp [hm]) w hw rfl
    exact (hout3 w hnm).trans (hdst0 w (dst_bor_mem h dst hh hdst hw))
  -- Cancel Step 4!
  have hcan4 : ∀ (st : State) (ma mb : List Bool), AllZero pool st.basis →
      run cS4 mb (run pS4 ma st) = st := by
    intro st ma mb hp0
    set a1 := pool.take h; set a2 := (pool.drop h).take h
    set cs4 := (pool.drop (2 * h)).take (4 * h - 2)
    set src := a.tail ++ a1 ++ a2 ++ b
    set a0w := a.headD 0; set d0w := dst.headD 0; set dTopw := (dst.drop (4 * h - 1)).headD 0
    have hm_cx : measurementCount [.CX a0w d0w] = 0 := rfl
    have hm_x : measurementCount [.X dTopw] = 0 := rfl
    have ha_len1 : a.length = a1.length := by simp [ha_len, a1]; omega
    have ha_len2 : a.length = a2.length := by simp [ha_len, a2]; omega
    have hm_c1 : measurementCount (copyReg a a1) = 0 := by
      have hc := copyReg_counts a a1 ha_len1; simp [progCounts] at hc; exact hc.2.1
    have hm_c2 : measurementCount (copyReg a a2) = 0 := by
      have hc := copyReg_counts a a2 ha_len2; simp [progCounts] at hc; exact hc.2.1
    have hm_nt : measurementCount (notReg a) = 0 := by
      have hc := notReg_counts a; simp [progCounts] at hc; exact hc.2.1
    have hp4 : pS4 = [.CX a0w d0w] ++ (copyReg a a1 ++ (copyReg a a2 ++ (notReg a ++
        (addGidney src dst.tail cs4 (some a0w) none ++ (notReg a ++ (copyReg a a2 ++ (copyReg a a1 ++ [.X dTopw]))))))) := by
      dsimp only [pS4, k2Step4Make, a1, a2, cs4, src, a0w, d0w, dTopw]
      simp only [List.append_assoc]
    have hc4 : cS4 = [.X dTopw] ++ (copyReg a a1 ++ (copyReg a a2 ++ (notReg a ++
        (subGidney src dst.tail cs4 (some a0w) none ++ (notReg a ++ (copyReg a a2 ++ (copyReg a a1 ++ [.CX a0w d0w]))))))) := by
      dsimp only [cS4, k2Step4Clear, a1, a2, cs4, src, a0w, d0w, dTopw]
      simp only [List.append_assoc]
    rw [hp4, hc4]
    rw [run_append, hm_x, List.take_zero, List.drop_zero,
        run_append, hm_c1, List.take_zero, List.drop_zero,
        run_append, hm_c2, List.take_zero, List.drop_zero,
        run_append, hm_nt, List.take_zero, List.drop_zero, run_append,
        run_append, hm_nt, List.take_zero, List.drop_zero,
        run_append, hm_c2, List.take_zero, List.drop_zero,
        run_append, hm_c1, List.take_zero, List.drop_zero]
    rw [run_append, hm_cx, List.take_zero, List.drop_zero,
        run_append, hm_c1, List.take_zero, List.drop_zero,
        run_append, hm_c2, List.take_zero, List.drop_zero,
        run_append, hm_nt, List.take_zero, List.drop_zero, run_append,
        run_append, hm_nt, List.take_zero, List.drop_zero,
        run_append, hm_c2, List.take_zero, List.drop_zero,
        run_append, hm_c1, List.take_zero, List.drop_zero]
    have hx_inv : ∀ (m : List Bool) (t : State), run [.X dTopw] [] (run [.X dTopw] m t) = t := fun _ t => by
      apply state_ext
      · rfl
      · intro w
        by_cases hw : w = dTopw
        · subst hw; simp [run, writeBit_self]
        · simp [run, writeBit_ne _ hw]
    have hcx_inv : ∀ (m : List Bool) (t : State), run [.CX a0w d0w] m (run [.CX a0w d0w] [] t) = t := fun m t => by
      apply state_ext
      · rfl
      · intro w; by_cases hw : w = d0w
        · subst w; simp [run, writeBit_self, writeBit_ne _ h4a]
        · simp [run, writeBit_ne _ hw]
    rw [hx_inv, copyReg_inv a a1 ha_len1 h4b _ [] [], copyReg_inv a a2 ha_len2 h4c _ [] [],
        notReg_inv a h4d _ [] []]
    -- Show `cs4` is zero right before `addGidney`!
    have hcs4_0 : AllZero cs4 (run (notReg a) [] (run (copyReg a a2) [] (run (copyReg a a1) [] (run [.CX a0w d0w] [] st)))).basis := by
      intro w hw
      have hnd_p : (a1 ++ a2 ++ (pool.drop h).drop h).Nodup :=
        nodup_split3 pool h h ((List.sublist_append_of_sublist_right (List.Sublist.refl _)).nodup hnd)
      have hwc : w ∈ (pool.drop h).drop h := by
        rw [List.drop_drop, show h + h = 2 * h by omega]; exact List.mem_of_mem_take hw
      have hw_na : w ∉ a := fun hm => hdisj_pool_xd w (List.mem_of_mem_drop (List.mem_of_mem_take hw)) (by simp [List.mem_of_mem_take hm])
      have hw_na12 : w ∉ a1 ++ a2 := fun hm => (List.nodup_append.mp hnd_p).2.2 w hm w hwc rfl
      obtain ⟨_, _, ho4⟩ := notReg_spec a h4d _ []
      obtain ⟨_, _, ho3⟩ := copyReg_spec a a2 ha_len2 h4c _ []
      obtain ⟨_, _, ho2⟩ := copyReg_spec a a1 ha_len1 h4b _ []
      rw [ho4 w hw_na, ho3 w (fun hm => hw_na12 (by simp [hm])), ho2 w (fun hm => hw_na12 (by simp [hm]))]
      have hd0_mem : d0w ∈ dst := headD_drop_mem dst 0 (by omega)
      have hnd0 : w ≠ d0w := fun he => hdisj_pool_xd w (List.mem_of_mem_drop (List.mem_of_mem_take hw))
        (by rw [he]; exact List.mem_append_right xs hd0_mem)
      simp only [run, writeBit_ne _ hnd0]
      exact hp0 w (List.mem_of_mem_drop (List.mem_of_mem_take hw))
    have hdt_len : dst.tail.length = 4 * h - 1 := by simp [hdst]
    have hsrc_len : src.length = 4 * h - 1 := by simp [src, ha_len, hb_len, a1, a2]; omega
    rw [addGidney_subGidney_cancel src dst.tail cs4 (some a0w) h4e (by intro e; rw [e] at hdt_len; simp at hdt_len; omega)
          (by omega) (by simp [cs4, hdt_len]; omega) _ _ _ hcs4_0,
        notReg_inv a h4d _ [] [], copyReg_inv a a2 ha_len2 h4c _ [] [], copyReg_inv a a1 ha_len1 h4b _ [] []]
    exact hcx_inv _ st
  -- Cancel Step 2 (`cS2 ∘ pS2 = id`, also tracking `AllZero pool` after `pS2`)!
  have hcan2 : ∀ (st : State) (ma mb : List Bool), AllZero pool st.basis →
      AllZero pool (run pS2 ma st).basis ∧ run cS2 mb (run pS2 ma st) = st := by
    intro st ma mb hp0
    set tmp2 := pool.take (2 * h - 2)
    set nH2 := max (h - 3) (triCarryNeed (h - 2))
    set p2Held := (pool.drop (2 * h - 2)).take nH2
    set p2Body := (pool.drop (2 * h - 2)).drop nH2
    set cs2a := p2Body.take (2 * h + 1); set cs2b := p2Body.take (2 * h - 2)
    set d2a := (dst.drop (h + 1)).take (2 * h + 2); set d2b := dst.drop (2 * h + 1)
    set d3h2 := (dst.drop (3 * h + 2)).headD 0
    set mk2 := ptriNoTopFullHeldMake b tmp2 p2Held
    set cl2 := ptriNoTopFullHeldClear b tmp2 p2Held
    set b2 := k2Step2BodyMake h tmp2 dst p2Body
    set b2c := k2Step2BodyClear h tmp2 dst p2Body
    have hS2_eq : pS2 = mk2 ++ b2 ++ cl2 := by
      simp only [pS2, k2Step2Make, mk2, b2, cl2, tmp2, nH2, p2Held, p2Body]
    have hC2_eq : cS2 = mk2 ++ b2c ++ cl2 := by
      simp only [cS2, k2Step2Clear, mk2, b2c, cl2, tmp2, nH2, p2Held, p2Body]
    have hcl2_w : wires cl2 ⊆ (b ++ tmp2 ++ p2Held).toFinset :=
      ptriNoTopFullHeldClear_wires b tmp2 p2Held (by omega) (by simp [tmp2]; omega)
    have hmk2_cancel : ∀ (t : State) (x y : List Bool), AllZero pool t.basis → run cl2 y (run mk2 x t) = t :=
      fun t x y hp => ptriNoTopFullHeld_cancel b tmp2 p2Held (by omega) (by simp [tmp2]; omega)
        (by rw [hb_len]; simp [p2Held, nH2]; omega) h2a t x y (fun w hw => hp w (List.mem_of_mem_take hw))
        (fun w hw => hp w (List.mem_of_mem_drop (List.mem_of_mem_take hw)))
    have hb2_out : ∀ (t : State) (x : List Bool), AllZero p2Body t.basis →
        (run b2 x t).phase = t.phase ∧ (∀ w, w ∉ dst → (run b2 x t).basis w = t.basis w) := by
      intro t x hpB
      dsimp only [b2, k2Step2BodyMake]
      rw [List.append_assoc, run_append, run_append]
      obtain ⟨hp1, _, ho1⟩ := subGidney_spec tmp2 d2a cs2a none none (by simpa using h2b)
        (by intro e; have := congrArg List.length e; simp [d2a, hdst] at this; omega)
        (by simp [tmp2, d2a, hdst]; omega) (by simp [d2a, cs2a, p2Body, nH2, hdst]; omega) t _
        (fun w hw => hpB w (List.mem_of_mem_take hw)) (fun _ h => nomatch h)
      have hmfan : measurementCount (fanOut d3h2 (dst.drop (3 * h + 3))) = 0 := by
        have hc := fanOut_counts d3h2 (dst.drop (3 * h + 3)); simp [progCounts] at hc; exact hc.2.1
      rw [hmfan, List.take_zero, List.drop_zero]
      obtain ⟨hp2, _, ho2⟩ := fanOut_spec d3h2 (dst.drop (3 * h + 3)) h2c _ []
      obtain ⟨hp3, _, ho3⟩ := addGidney_spec tmp2 d2b cs2b none none (by simpa using h2d)
        (by intro e; have := congrArg List.length e; simp [d2b, hdst] at this; omega)
        (by simp [tmp2, d2b, hdst]; omega) (by simp [d2b, cs2b, p2Body, nH2, hdst]; omega) _ _
        (fun w hw => by
          have hndst : w ∉ dst := fun hm => hdisj_dst_xp w hm (by simp [List.mem_of_mem_drop (List.mem_of_mem_drop (List.mem_of_mem_take hw))])
          rw [ho2 w (fun hm => hndst (List.mem_of_mem_drop hm)),
              ho1 w (by simp only [Option.toList_none, List.append_nil]; exact fun hm => hndst (List.mem_of_mem_drop (List.mem_of_mem_take hm)))]
          exact hpB w (List.mem_of_mem_take hw)) (fun _ h => nomatch h)
      refine ⟨hp3.trans (hp2.trans hp1), fun w hw => ?_⟩
      rw [ho3 w (by simp only [Option.toList_none, List.append_nil]; exact fun hm => hw (List.mem_of_mem_drop hm)),
          ho2 w (fun hm => hw (List.mem_of_mem_drop hm)),
          ho1 w (by simp only [Option.toList_none, List.append_nil]; exact fun hm => hw (List.mem_of_mem_drop (List.mem_of_mem_take hm)))]
    have hb2c_out : ∀ (t : State) (x : List Bool), AllZero p2Body t.basis →
        (run b2c x t).phase = t.phase ∧ (∀ w, w ∉ dst → (run b2c x t).basis w = t.basis w) := by
      intro t x hpB
      dsimp only [b2c, k2Step2BodyClear]
      rw [List.append_assoc, run_append, run_append]
      obtain ⟨hp1, _, ho1⟩ := subGidney_spec tmp2 d2b cs2b none none (by simpa using h2d)
        (by intro e; have := congrArg List.length e; simp [d2b, hdst] at this; omega)
        (by simp [tmp2, d2b, hdst]; omega) (by simp [d2b, cs2b, p2Body, nH2, hdst]; omega) t _
        (fun w hw => hpB w (List.mem_of_mem_take hw)) (fun _ h => nomatch h)
      have hmfan : measurementCount (fanOut d3h2 (dst.drop (3 * h + 3))) = 0 := by
        have hc := fanOut_counts d3h2 (dst.drop (3 * h + 3)); simp [progCounts] at hc; exact hc.2.1
      rw [hmfan, List.take_zero, List.drop_zero]
      obtain ⟨hp2, _, ho2⟩ := fanOut_spec d3h2 (dst.drop (3 * h + 3)) h2c _ []
      obtain ⟨hp3, _, ho3⟩ := addGidney_spec tmp2 d2a cs2a none none (by simpa using h2b)
        (by intro e; have := congrArg List.length e; simp [d2a, hdst] at this; omega)
        (by simp [tmp2, d2a, hdst]; omega) (by simp [d2a, cs2a, p2Body, nH2, hdst]; omega) _ _
        (fun w hw => by
          have hndst : w ∉ dst := fun hm => hdisj_dst_xp w hm (by simp [List.mem_of_mem_drop (List.mem_of_mem_drop (List.mem_of_mem_take hw))])
          rw [ho2 w (fun hm => hndst (List.mem_of_mem_drop hm)),
              ho1 w (by simp only [Option.toList_none, List.append_nil]; exact fun hm => hndst (List.mem_of_mem_drop hm))]
          exact hpB w (List.mem_of_mem_take hw)) (fun _ h => nomatch h)
      refine ⟨hp3.trans (hp2.trans hp1), fun w hw => ?_⟩
      rw [ho3 w (by simp only [Option.toList_none, List.append_nil]; exact fun hm => hw (List.mem_of_mem_drop (List.mem_of_mem_take hm))),
          ho2 w (fun hm => hw (List.mem_of_mem_drop hm)),
          ho1 w (by simp only [Option.toList_none, List.append_nil]; exact fun hm => hw (List.mem_of_mem_drop hm))]
    have hcl2_ndst : ∀ w ∈ wires cl2, w ∉ dst := fun w hw hm =>
      hdisj_dst_xp w hm (by
        have h := List.mem_toFinset.mp (hcl2_w hw)
        simp only [List.mem_append] at h ⊢
        rcases h with (hx | ht) | hp
        · left; exact List.mem_of_mem_drop hx
        · right; exact List.mem_of_mem_take ht
        · right; exact List.mem_of_mem_drop (List.mem_of_mem_take hp))
    have hnd_p_sp : (tmp2 ++ p2Held ++ p2Body).Nodup :=
      nodup_split3 pool (2 * h - 2) nH2 ((List.sublist_append_of_sublist_right (List.Sublist.refl _)).nodup hnd)
    have hmk2_p2B : ∀ (t : State) (x : List Bool), AllZero pool t.basis → AllZero p2Body (run mk2 x t).basis := by
      intro t x hp w hw
      obtain ⟨_, _, ho⟩ := ptriNoTopFullHeld_spec b tmp2 p2Held (by omega) (by simp [tmp2]; omega)
        (by rw [hb_len]; simp [p2Held, nH2]; omega) h2a t x (fun u hu => hp u (List.mem_of_mem_take hu))
        (fun u hu => hp u (List.mem_of_mem_drop (List.mem_of_mem_take hu)))
      rw [ho w (fun hm => (List.nodup_append.mp hnd_p_sp).2.2 w hm w hw rfl)]
      exact hp w (List.mem_of_mem_drop (List.mem_of_mem_drop hw))
    set st1 := run pS2 ma st
    have hconjA := run_conjugate_cancel mk2 b2 cl2 st ma (fun x y => hmk2_cancel st x y hp0)
      (hb2_out _ _ (hmk2_p2B st _ hp0)).1
      (fun w hw => (hb2_out _ _ (hmk2_p2B st _ hp0)).2 w (hcl2_ndst w hw))
    dsimp only at hconjA
    rw [← hS2_eq] at hconjA
    have hst1_pool0 : AllZero pool st1.basis := fun w hw => by
      have hndst : w ∉ dst := fun hm => hdisj_dst_xp w hm (by simp [hw])
      by_cases hcw : w ∈ wires cl2
      · exact (hconjA.2.1 w hcw).trans (hp0 w hw)
      · rw [hconjA.2.2 w hcw, run_take b2 _ _, (hb2_out _ _ (hmk2_p2B st _ hp0)).2 w hndst]
        have hc := congrArg (fun z => z.basis w) (hmk2_cancel st (ma.take (measurementCount mk2)) [] hp0)
        dsimp only at hc
        rw [run_preserves_outside cl2 [] _ w hcw] at hc
        exact hc.trans (hp0 w hw)
    have hconjB := run_conjugate_cancel mk2 b2c cl2 st1 mb (fun x y => hmk2_cancel st1 x y hst1_pool0)
      (hb2c_out _ _ (hmk2_p2B st1 _ hst1_pool0)).1
      (fun w hw => (hb2c_out _ _ (hmk2_p2B st1 _ hst1_pool0)).2 w (hcl2_ndst w hw))
    dsimp only at hconjB
    rw [← hC2_eq] at hconjB
    -- On `dst`, `run b2c` cancels `run b2` because `tmp2` has the exact same value in `run mk2 _ st1` and `run mk2 _ st`!
    have htmp2_eq : ∀ w ∈ tmp2, (run mk2 (mb.take (measurementCount mk2)) st1).basis w =
        (run mk2 (ma.take (measurementCount mk2)) st).basis w := by
      have hb_eq : regValue b st1.basis = regValue b st.basis :=
        regValue_congr b _ _ (fun w hw => by
          have hndst : w ∉ dst := fun hm => hdisj_dst_xp w hm (by simp [List.mem_of_mem_drop hw])
          by_cases hcw : w ∈ wires cl2
          · exact hconjA.2.1 w hcw
          · rw [hconjA.2.2 w hcw, run_take b2 _ _, (hb2_out _ _ (hmk2_p2B st _ hp0)).2 w hndst]
            have hc := congrArg (fun z => z.basis w) (hmk2_cancel st (ma.take (measurementCount mk2)) [] hp0)
            dsimp only at hc
            rwa [run_preserves_outside cl2 [] _ w hcw] at hc)
      obtain ⟨_, hv1, _⟩ := ptriNoTopFullHeld_spec b tmp2 p2Held (by omega) (by simp [tmp2]; omega)
        (by rw [hb_len]; simp [p2Held, nH2]; omega) h2a st (ma.take (measurementCount mk2))
        (fun u hu => hp0 u (List.mem_of_mem_take hu))
        (fun u hu => hp0 u (List.mem_of_mem_drop (List.mem_of_mem_take hu)))
      obtain ⟨_, hv2, _⟩ := ptriNoTopFullHeld_spec b tmp2 p2Held (by omega) (by simp [tmp2]; omega)
        (by rw [hb_len]; simp [p2Held, nH2]; omega) h2a st1 (mb.take (measurementCount mk2))
        (fun u hu => hst1_pool0 u (List.mem_of_mem_take hu))
        (fun u hu => hst1_pool0 u (List.mem_of_mem_drop (List.mem_of_mem_take hu)))
      rw [hb_eq] at hv2
      dsimp only [mk2] at hv1 hv2 ⊢
      exact regValue_inj tmp2 _ _ (by omega)
    -- Show `b2c` on `run mk2 _ st1` agrees on `dst` with `b2c` on `run b2 _ (run mk2 _ st)`!
    set z0 := run mk2 (ma.take (measurementCount mk2)) st
    set z1 := run b2 ((ma.drop (measurementCount mk2)).take (measurementCount b2)) z0
    set z2 := run mk2 (mb.take (measurementCount mk2)) st1
    have hz2_ag : ∀ w ∈ wires b2c, z2.basis w = z1.basis w := by
      intro w hw
      have hb2c_w : wires b2c ⊆ (tmp2 ++ dst ++ p2Body).toFinset := by
        intro u hu; simp only [b2c, k2Step2BodyClear, wires_append, Finset.mem_union] at hu
        simp only [List.mem_toFinset, List.mem_append]
        rcases hu with (h1 | h2) | h3
        · have hm := subGidney_wires tmp2 d2b cs2b none none h1
          simp only [List.mem_toFinset, List.mem_append, Option.toList_none, List.append_nil] at hm
          rcases hm with (ht | hd) | hc
          · left; left; exact ht
          · left; right; exact List.mem_of_mem_drop hd
          · right; exact List.mem_of_mem_take hc
        · have hm := fanOut_wires d3h2 (dst.drop (3 * h + 3)) h2
          simp only [List.mem_toFinset, List.mem_cons] at hm
          rcases hm with rfl | hd
          · left; right; exact headD_drop_mem dst (3 * h + 2) (by omega)
          · left; right; exact List.mem_of_mem_drop hd
        · have hm := addGidney_wires tmp2 d2a cs2a none none h3
          simp only [List.mem_toFinset, List.mem_append, Option.toList_none, List.append_nil] at hm
          rcases hm with (ht | hd) | hc
          · left; left; exact ht
          · left; right; exact List.mem_of_mem_drop (List.mem_of_mem_take hd)
          · right; exact List.mem_of_mem_take hc
      have hm := List.mem_toFinset.mp (hb2c_w hw)
      simp only [List.mem_append] at hm
      rcases hm with (ht | hd) | hpB
      · dsimp only [z2, z1, z0]
        rw [htmp2_eq w ht, run_take b2 _ _]
        exact ((hb2_out _ _ (hmk2_p2B st _ hp0)).2 w (fun hd => hdisj_dst_xp w hd (by simp [List.mem_of_mem_take ht]))).symm
      · dsimp only [z2, z1, z0]
        obtain ⟨_, _, ho⟩ := ptriNoTopFullHeld_spec b tmp2 p2Held (by omega) (by simp [tmp2]; omega)
          (by rw [hb_len]; simp [p2Held, nH2]; omega) h2a st1 (mb.take (measurementCount mk2))
          (fun u hu => hst1_pool0 u (List.mem_of_mem_take hu))
          (fun u hu => hst1_pool0 u (List.mem_of_mem_drop (List.mem_of_mem_take hu)))
        rw [ho w (fun hm => hdisj_dst_xp w hd (by
          simp only [List.mem_append] at hm ⊢
          rcases hm with h | h
          · right; exact List.mem_of_mem_take h
          · right; exact List.mem_of_mem_drop (List.mem_of_mem_take h)))]
        exact hconjA.2.2 w (fun hcw => hcl2_ndst w hcw hd)
      · dsimp only [z2, z1, z0]
        rw [hmk2_p2B st1 _ hst1_pool0 w hpB, run_take b2 _ _,
            (hb2_out _ _ (hmk2_p2B st _ hp0)).2 w (fun hd => hdisj_dst_xp w hd
              (by simp [List.mem_of_mem_drop (List.mem_of_mem_drop hpB)])),
            hmk2_p2B st _ hp0 w hpB]
    have hb2_cancel : ∀ x y, run b2c y (run b2 x z0) = z0 := by
      intro x y
      dsimp only [b2, b2c, k2Step2BodyMake, k2Step2BodyClear]
      have hmfan : measurementCount (fanOut d3h2 (dst.drop (3 * h + 3))) = 0 := by
        have hc := fanOut_counts d3h2 (dst.drop (3 * h + 3)); simp [progCounts] at hc; exact hc.2.1
      rw [List.append_assoc, List.append_assoc, run_append, run_append, hmfan, List.take_zero, List.drop_zero,
          run_append, run_append, hmfan, List.take_zero, List.drop_zero]
      have hcs2b0 : AllZero cs2b (run (fanOut d3h2 (dst.drop (3 * h + 3))) []
          (run (subGidney tmp2 d2a cs2a none none) (x.take (measurementCount (subGidney tmp2 d2a cs2a none none))) z0)).basis := by
        intro w hw
        have hndst : w ∉ dst := fun hm => hdisj_dst_xp w hm (by simp [List.mem_of_mem_drop (List.mem_of_mem_drop (List.mem_of_mem_take hw))])
        obtain ⟨_, _, ho2⟩ := fanOut_spec d3h2 (dst.drop (3 * h + 3)) h2c _ []
        obtain ⟨_, _, ho1⟩ := subGidney_spec tmp2 d2a cs2a none none (by simpa using h2b)
          (by intro e; have := congrArg List.length e; simp [d2a, hdst] at this; omega)
          (by simp [tmp2, d2a, hdst]; omega) (by simp [d2a, cs2a, p2Body, nH2, hdst]; omega) z0 _
          (fun u hu => hmk2_p2B st _ hp0 u (List.mem_of_mem_take hu)) (fun _ h => nomatch h)
        rw [ho2 w (fun hm => hndst (List.mem_of_mem_drop hm)),
            ho1 w (by simp only [Option.toList_none, List.append_nil]; exact fun hm => hndst (List.mem_of_mem_drop (List.mem_of_mem_take hm)))]
        exact hmk2_p2B st _ hp0 w (List.mem_of_mem_take hw)
      rw [addGidney_subGidney_cancel tmp2 d2b cs2b none (by simpa using h2d)
            (by intro e; have := congrArg List.length e; simp [d2b, hdst] at this; omega)
            (by simp [tmp2, d2b, hdst]; omega) (by simp [d2b, cs2b, p2Body, nH2, hdst]; omega) _ _ _ hcs2b0,
          fanOut_inv d3h2 (dst.drop (3 * h + 3)) h2c _ [] []]
      exact subGidney_addGidney_cancel tmp2 d2a cs2a none (by simpa using h2b)
        (by intro e; have := congrArg List.length e; simp [d2a, hdst] at this; omega)
        (by simp [tmp2, d2a, hdst]; omega) (by simp [d2a, cs2a, p2Body, nH2, hdst]; omega) z0 _ _
        (fun u hu => hmk2_p2B st _ hp0 u (List.mem_of_mem_take hu))
    refine ⟨hst1_pool0, ?_⟩
    apply state_ext
    · exact hconjB.1.trans hconjA.1
    · intro w
      by_cases hw : w ∈ dst
      · rw [hconjB.2.2 w (fun hcw => hcl2_ndst w hcw hw)]
        change (run b2c ((mb.drop (measurementCount mk2)).take (measurementCount b2c)) z2).basis w = st.basis w
        have hag := run_agrees_on_wires b2c ((mb.drop (measurementCount mk2)).take (measurementCount b2c)) z2 z1
          (z2.phase ^^ z1.phase) (by cases z2.phase <;> cases z1.phase <;> rfl) hz2_ag
        by_cases hwb : w ∈ wires b2c
        · rw [hag.2 w hwb]; dsimp only [z1]; rw [hb2_cancel]; dsimp only [z0]
          obtain ⟨_, _, ho⟩ := ptriNoTopFullHeld_spec b tmp2 p2Held (by omega) (by simp [tmp2]; omega)
            (by rw [hb_len]; simp [p2Held, nH2]; omega) h2a st (ma.take (measurementCount mk2))
            (fun u hu => hp0 u (List.mem_of_mem_take hu))
            (fun u hu => hp0 u (List.mem_of_mem_drop (List.mem_of_mem_take hu)))
          exact ho w (fun hm => hdisj_dst_xp w hw (by
            simp only [List.mem_append] at hm ⊢
            rcases hm with h | h
            · right; exact List.mem_of_mem_take h
            · right; exact List.mem_of_mem_drop (List.mem_of_mem_take h)))
        · rw [run_preserves_outside b2c _ z2 w hwb]; dsimp only [z2]
          obtain ⟨_, _, ho⟩ := ptriNoTopFullHeld_spec b tmp2 p2Held (by omega) (by simp [tmp2]; omega)
            (by rw [hb_len]; simp [p2Held, nH2]; omega) h2a st1 (mb.take (measurementCount mk2))
            (fun u hu => hst1_pool0 u (List.mem_of_mem_take hu))
            (fun u hu => hst1_pool0 u (List.mem_of_mem_drop (List.mem_of_mem_take hu)))
          rw [ho w (fun hm => hdisj_dst_xp w hw (by
            simp only [List.mem_append] at hm ⊢
            rcases hm with h | h
            · right; exact List.mem_of_mem_take h
            · right; exact List.mem_of_mem_drop (List.mem_of_mem_take h))),
            hconjA.2.2 w (fun hcw => hcl2_ndst w hcw hw)]
          have h1 := congrArg (fun z => z.basis w) (hb2_cancel ((ma.drop (measurementCount mk2)).take (measurementCount b2)) [])
          dsimp only at h1
          rw [run_preserves_outside b2c [] z1 w hwb] at h1
          dsimp only [z1, z0] at h1
          rw [h1]
          obtain ⟨_, _, ho0⟩ := ptriNoTopFullHeld_spec b tmp2 p2Held (by omega) (by simp [tmp2]; omega)
            (by rw [hb_len]; simp [p2Held, nH2]; omega) h2a st (ma.take (measurementCount mk2))
            (fun u hu => hp0 u (List.mem_of_mem_take hu))
            (fun u hu => hp0 u (List.mem_of_mem_drop (List.mem_of_mem_take hu)))
          exact ho0 w (fun hm => hdisj_dst_xp w hw (by
            simp only [List.mem_append] at hm ⊢
            rcases hm with h | h
            · right; exact List.mem_of_mem_take h
            · right; exact List.mem_of_mem_drop (List.mem_of_mem_take h)))
      · have hstep_out : ∀ (t : State) (x : List Bool) (hp : AllZero pool t.basis),
            (run cS2 x t).basis w = t.basis w := by
          intro t x hp
          have hcb := run_conjugate_cancel mk2 b2c cl2 t x (fun u v => hmk2_cancel t u v hp)
            (hb2c_out _ _ (hmk2_p2B t _ hp)).1 (fun u hu => (hb2c_out _ _ (hmk2_p2B t _ hp)).2 u (hcl2_ndst u hu))
          dsimp only at hcb
          rw [← hC2_eq] at hcb
          by_cases hcw : w ∈ wires cl2
          · exact hcb.2.1 w hcw
          · rw [hcb.2.2 w hcw, run_take b2c _ _, (hb2c_out _ _ (hmk2_p2B t _ hp)).2 w hw]
            have hc := congrArg (fun z => z.basis w) (hmk2_cancel t (x.take (measurementCount mk2)) [] hp)
            dsimp only at hc
            rwa [run_preserves_outside cl2 [] _ w hcw] at hc
        rw [hstep_out st1 mb hst1_pool0]
        by_cases hcw : w ∈ wires cl2
        · exact hconjA.2.1 w hcw
        · rw [hconjA.2.2 w hcw]; dsimp only [z1]; rw [run_take b2 _ _, (hb2_out _ _ (hmk2_p2B st _ hp0)).2 w hw]
          have hc := congrArg (fun z => z.basis w) (hmk2_cancel st (ma.take (measurementCount mk2)) [] hp0)
          dsimp only at hc
          rwa [run_preserves_outside cl2 [] _ w hcw] at hc
  -- Cancel Step 1 (`cS1 ∘ pS1 = id`, also tracking `AllZero pool` after `pS1`)!
  have hcan1 : ∀ (st : State) (ma mb : List Bool),
      AllZero pool st.basis → st.basis ((dst.drop (3 * h + 1)).headD 0) = false →
      AllZero (dst.headD 0 :: dst.drop (3 * h + 3)) st.basis →
      AllZero pool (run pS1 ma st).basis ∧ run cS1 mb (run pS1 ma st) = st := by
    intro st ma mb hp0 hd310 hbor0
    set tmp1 := pool.take (2 * h - 2)
    set nH1 := max (h - 3) (triCarryNeed (h - 1))
    set p1Held := (pool.drop (2 * h - 2)).take nH1
    set p1Tail := (pool.drop (2 * h - 2)).drop nH1
    set dstBor := dst.headD 0 :: dst.drop (3 * h + 3)
    set p1Body := p1Tail ++ dstBor
    set one1 := p1Body.headD 0; set one2 := (p1Body.drop 1).headD 0
    set cs1 := (p1Body.drop 2).take (2 * h - 1)
    set dLo := (dst.drop 1).take h; set dMid := (dst.drop (h + 1)).take (2 * h)
    set d3h1 := (dst.drop (3 * h + 1)).headD 0; set d3h2 := (dst.drop (3 * h + 2)).headD 0
    set mk1 := prawNoTopFullHeldMake a tmp1 p1Held
    set cl1 := prawNoTopFullHeldClear a tmp1 p1Held
    set b1 := k2Step1BodyMake h tmp1 dst p1Body
    set b1c := k2Step1BodyClear h tmp1 dst p1Body
    have hnd_dst_sp : ((dLo ++ dMid ++ [d3h1, d3h2]) ++ dstBor).Nodup :=
      (dst_active_bor_perm h dst hh hdst).nodup_iff.mpr hnd_dst
    have hp1B_len : 2 * h + 1 ≤ p1Body.length := by simp [p1Body, p1Tail, dstBor, nH1, hdst]; omega
    have hnd_p_sp : (tmp1 ++ p1Held ++ p1Tail).Nodup :=
      nodup_split3 pool (2 * h - 2) nH1 ((List.sublist_append_of_sublist_right (List.Sublist.refl _)).nodup hnd)
    have hnd_p1B : p1Body.Nodup := by
      have hnd_dp : (dst ++ pool).Nodup := by
        simp only [List.append_assoc] at hnd
        exact (List.sublist_append_of_sublist_right (List.Sublist.refl _)).nodup hnd
      have hsub : (dstBor ++ p1Tail).Sublist (dst ++ pool) := by
        have hbd : dstBor.Sublist dst := by
          have h1 : dst = dst.headD 0 :: dst.drop 1 := by
            cases dst with | nil => simp at hdst; omega | cons _ _ => rfl
          rw [h1]
          exact List.Sublist.cons₂ _ (by
            rw [show 3 * h + 3 = 1 + (3 * h + 2) by omega, ← List.drop_drop]; exact List.drop_sublist _ _)
        exact hbd.append ((List.drop_sublist _ _).trans (List.drop_sublist _ _))
      exact List.perm_append_comm.nodup_iff.mpr (hsub.nodup hnd_dp)
    have hp1B_disj_act : ∀ w ∈ p1Body, w ∉ dLo ++ dMid ++ [d3h1, d3h2] := fun w hw hm => by
      rcases List.mem_append.mp hw with hp | hd
      · exact hdisj_pool_xd w (List.mem_of_mem_drop (List.mem_of_mem_drop hp)) (List.mem_append_right xs (by
          simp only [List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hm
          rcases hm with (h | h) | rfl | rfl
          · exact List.mem_of_mem_drop (List.mem_of_mem_take h)
          · exact List.mem_of_mem_drop (List.mem_of_mem_take h)
          · exact headD_drop_mem dst (3 * h + 1) (by omega)
          · exact headD_drop_mem dst (3 * h + 2) (by omega)))
      · exact (List.nodup_append.mp hnd_dst_sp).2.2 w hm w hd rfl
    have ho1o2_cs1 : ([one1, one2] ++ cs1).Nodup :=
      (((List.Sublist.refl _).append (List.take_sublist _ _)).trans (headD_pair_sublist p1Body (by omega))).nodup hnd_p1B
    have ho1o2 : one1 ≠ one2 := nodup2 ((List.sublist_append_left _ _).nodup ho1o2_cs1)
    have ho1_nact : one1 ∉ dLo ++ dMid ++ [d3h1, d3h2] := hp1B_disj_act one1 (headD_drop_mem p1Body 0 (by omega))
    have ho2_nact : one2 ∉ dLo ++ dMid ++ [d3h1, d3h2] := hp1B_disj_act one2 (headD_drop_mem p1Body 1 (by omega))
    have hcl1_w : wires cl1 ⊆ (a ++ tmp1 ++ p1Held).toFinset :=
      prawNoTopFullHeldClear_wires a tmp1 p1Held (by omega) (by simp [tmp1]; omega)
    have hcl1_ndst : ∀ w ∈ wires cl1, w ∉ dst := fun w hw hm =>
      hdisj_dst_xp w hm (by
        have h := List.mem_toFinset.mp (hcl1_w hw)
        simp only [List.mem_append] at h ⊢
        rcases h with (hx | ht) | hp
        · left; exact List.mem_of_mem_take hx
        · right; exact List.mem_of_mem_take ht
        · right; exact List.mem_of_mem_drop (List.mem_of_mem_take hp))
    have hact_sub_dst : ∀ w ∈ dLo ++ dMid ++ [d3h1, d3h2], w ∈ dst := fun w hm => by
      simp only [List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hm
      rcases hm with (h | h) | rfl | rfl
      · exact List.mem_of_mem_drop (List.mem_of_mem_take h)
      · exact List.mem_of_mem_drop (List.mem_of_mem_take h)
      · exact headD_drop_mem dst (3 * h + 1) (by omega)
      · exact headD_drop_mem dst (3 * h + 2) (by omega)
    have hS1_eq : pS1 = mk1 ++ b1 ++ cl1 := by
      simp only [pS1, k2Step1Make, mk1, b1, cl1, tmp1, nH1, p1Held, p1Body, p1Tail, dstBor]
    have hC1_eq : cS1 = mk1 ++ b1c ++ cl1 := by
      simp only [cS1, k2Step1Clear, mk1, b1c, cl1, tmp1, nH1, p1Held, p1Body, p1Tail, dstBor]
    have hmk1_cancel : ∀ (t : State) (x y : List Bool), AllZero pool t.basis → run cl1 y (run mk1 x t) = t :=
      fun t x y hp => prawNoTopFullHeld_cancel a tmp1 p1Held (by omega) (by simp [tmp1]; omega)
        (by rw [ha_len]; simp [p1Held, nH1]; omega) h1a t x y (fun w hw => hp w (List.mem_of_mem_take hw))
        (fun w hw => hp w (List.mem_of_mem_drop (List.mem_of_mem_take hw)))
    have hmk1_p1B : ∀ (t : State) (x : List Bool), AllZero pool t.basis → AllZero dstBor t.basis →
        AllZero p1Body (run mk1 x t).basis := by
      intro t x hp hdb w hw
      obtain ⟨_, _, ho⟩ := prawNoTopFullHeld_spec a tmp1 p1Held (by omega) (by simp [tmp1]; omega)
        (by rw [ha_len]; simp [p1Held, nH1]; omega) h1a t x (fun u hu => hp u (List.mem_of_mem_take hu))
        (fun u hu => hp u (List.mem_of_mem_drop (List.mem_of_mem_take hu)))
      rcases List.mem_append.mp hw with hpt | hbd
      · rw [ho w (fun hm => (List.nodup_append.mp hnd_p_sp).2.2 w hm w hpt rfl)]
        exact hp w (List.mem_of_mem_drop (List.mem_of_mem_drop hpt))
      · rw [ho w (fun hm => hdisj_dst_xp w (dst_bor_mem h dst hh hdst hbd) (by
          simp only [List.mem_append] at hm ⊢
          rcases hm with ht | hph
          · right; exact List.mem_of_mem_take ht
          · right; exact List.mem_of_mem_drop (List.mem_of_mem_take hph)))]
        exact hdb w hbd
    have hb1_out : ∀ (t : State) (x : List Bool), AllZero p1Body t.basis → t.basis d3h1 = false →
        (run b1 x t).phase = t.phase ∧ (∀ w, w ∉ dLo ++ dMid ++ [d3h1, d3h2] → (run b1 x t).basis w = t.basis w) := by
      intro t x hpB hd31
      dsimp only [b1, k2Step1BodyMake]
      change (run (copyReg (tmp1.take h) dLo ++ [.X one1, .X one2] ++
        addGidney (tmp1.drop h ++ [one1, one2]) dMid cs1 none none ++ [.X one1, .X one2] ++
        subGidney tmp1 dMid cs1 none (some d3h1) ++ [.CX d3h1 d3h2]) x t).phase = t.phase ∧
        (∀ w, w ∉ dLo ++ dMid ++ [d3h1, d3h2] → (run (copyReg (tmp1.take h) dLo ++ [.X one1, .X one2] ++
          addGidney (tmp1.drop h ++ [one1, one2]) dMid cs1 none none ++ [.X one1, .X one2] ++
          subGidney tmp1 dMid cs1 none (some d3h1) ++ [.CX d3h1 d3h2]) x t).basis w = t.basis w)
      have hmc : measurementCount (copyReg (tmp1.take h) dLo) = 0 := by
        have hc := copyReg_counts (tmp1.take h) dLo (by simp [tmp1, dLo, hdst]; omega); simp [progCounts] at hc; exact hc.2.1
      have hmx : measurementCount [.X one1, .X one2] = 0 := rfl
      simp only [List.append_assoc]
      rw [run_append, hmc, List.take_zero, List.drop_zero,
          run_append, hmx, List.take_zero, List.drop_zero,
          run_append, run_append, hmx, List.take_zero, List.drop_zero, run_append]
      obtain ⟨hp1, _, ho1⟩ := copyReg_spec (tmp1.take h) dLo (by simp [tmp1, dLo, hdst]; omega) h1b t []
      have ho_x2 : ∀ (q : State) (w : Wire), w ≠ one1 → w ≠ one2 → (run [.X one1, .X one2] [] q).basis w = q.basis w :=
        fun q w h1 h2 => by simp [run, writeBit_ne _ h1, writeBit_ne _ h2]
      have hx2_o1 : ∀ q : State, (run [.X one1, .X one2] [] q).basis one1 = !q.basis one1 := fun q => by
        simp [run, writeBit_ne _ ho1o2, writeBit_self]
      have hx2_o2 : ∀ q : State, (run [.X one1, .X one2] [] q).basis one2 = !q.basis one2 := fun q => by
        simp [run, writeBit_self, writeBit_ne _ ho1o2.symm]
      have hcs1_0 : AllZero cs1 (run [.X one1, .X one2] [] (run (copyReg (tmp1.take h) dLo) [] t)).basis := fun w hw => by
        have h1 : w ≠ one1 := fun he => (List.nodup_cons.mp ho1o2_cs1).1 (by rw [← he]; simp [hw])
        have h2 : w ≠ one2 := fun he => (List.nodup_cons.mp (List.nodup_cons.mp ho1o2_cs1).2).1 (by rw [← he]; simp [hw])
        have hwp : w ∈ p1Body := List.mem_of_mem_drop (List.mem_of_mem_take hw)
        rw [ho_x2 _ w h1 h2, ho1 w (fun hm => hp1B_disj_act w hwp (by simp [hm]))]
        exact hpB w hwp
      obtain ⟨hp3, _, ho3⟩ := addGidney_spec (tmp1.drop h ++ [one1, one2]) dMid cs1 none none (by simpa using h1c)
        (by intro e; have := congrArg List.length e; simp [dMid, hdst] at this; omega)
        (by simp [tmp1, dMid, hdst]; omega) (by simp [dMid, cs1, p1Body, p1Tail, dstBor, nH1, hdst]; omega) _ _ hcs1_0 (fun _ h => nomatch h)
      have hcs1_0b : AllZero cs1 (run [.X one1, .X one2] [] (run (addGidney (tmp1.drop h ++ [one1, one2]) dMid cs1 none none) _ _)).basis := fun w hw => by
        have h1 : w ≠ one1 := fun he => (List.nodup_cons.mp ho1o2_cs1).1 (by rw [← he]; simp [hw])
        have h2 : w ≠ one2 := fun he => (List.nodup_cons.mp (List.nodup_cons.mp ho1o2_cs1).2).1 (by rw [← he]; simp [hw])
        have hwp : w ∈ p1Body := List.mem_of_mem_drop (List.mem_of_mem_take hw)
        rw [ho_x2 _ w h1 h2, ho3 w (by
          simp only [Option.toList_none, List.append_nil]
          exact fun hm => hp1B_disj_act w hwp (by simp [hm]))]
        exact hcs1_0 w hw
      have hd31_nm : d3h1 ∉ dMid := by
        have hsub : (dMid ++ [d3h1]).Sublist (tmp1 ++ dMid ++ cs1 ++ [d3h1]) := by
          simp only [List.append_assoc]
          exact List.sublist_append_of_sublist_right ((List.Sublist.refl dMid).append
            (List.sublist_append_of_sublist_right (List.Sublist.refl [d3h1])))
        exact fun hm => (List.nodup_append.mp (hsub.nodup h1d)).2.2 d3h1 hm d3h1 (List.mem_singleton_self _) rfl
      have hd31_nl : d3h1 ∉ dLo := by
        have h1 : (dLo ++ dst.drop (h + 1)).Sublist dst := by
          have := (List.take_append_drop h (dst.drop 1)).symm
          rw [List.drop_drop, show 1 + h = h + 1 by omega] at this
          have h1a : (dLo ++ dst.drop (h + 1)).Sublist (dst.drop 1) := by rw [this]
          exact h1a.trans (List.drop_sublist 1 dst)
        have hmem : d3h1 ∈ dst.drop (h + 1) := by
          have := headD_drop_mem (dst.drop (h + 1)) (2 * h) (by simp [hdst]; omega)
          rwa [List.drop_drop, show h + 1 + 2 * h = 3 * h + 1 by omega] at this
        exact fun hm => (List.nodup_append.mp (h1.nodup hnd_dst)).2.2 d3h1 hm d3h1 hmem rfl
      obtain ⟨hp5, _, ho5⟩ := subGidney_spec tmp1 dMid cs1 none (some d3h1) (by simpa using h1d)
        (by intro e; have := congrArg List.length e; simp [dMid, hdst] at this; omega)
        (by simp [tmp1, dMid, hdst]; omega) (by simp [dMid, cs1, p1Body, p1Tail, dstBor, nH1, hdst]; omega) _ _ hcs1_0b
        (fun c hc => by
          injection hc with hc; subst hc
          rw [ho_x2 _ d3h1 (fun he => ho1_nact (by rw [← he]; simp)) (fun he => ho2_nact (by rw [← he]; simp)),
              ho3 d3h1 (by simp [hd31_nm]),
              ho_x2 _ d3h1 (fun he => ho1_nact (by rw [← he]; simp)) (fun he => ho2_nact (by rw [← he]; simp)),
              ho1 d3h1 hd31_nl, hd31])
      refine ⟨hp5.trans (hp3.trans hp1), fun w hw => ?_⟩
      have hnl : w ∉ dLo := fun hm => hw (by simp [hm])
      have hnm : w ∉ dMid := fun hm => hw (by simp [hm])
      have hn31 : w ≠ d3h1 := fun he => hw (by simp [he])
      have hn32 : w ≠ d3h2 := fun he => hw (by simp [he])
      have hcx_ne : ∀ (m : List Bool) (q : State), (run [.CX d3h1 d3h2] m q).basis w = q.basis w :=
        fun _ q => by simp [run, writeBit_ne _ hn32]
      rw [hcx_ne]
      rw [ho5 w (by simp only [Option.toList_some, List.mem_append, List.mem_singleton, not_or]; exact ⟨hnm, hn31⟩)]
      by_cases h1 : w = one1
      · subst h1
        rw [hx2_o1, ho3 one1 (by simp only [Option.toList_none, List.append_nil]; exact hnm),
            hx2_o1, ho1 one1 hnl, Bool.not_not]
      · by_cases h2 : w = one2
        · subst h2
          rw [hx2_o2, ho3 one2 (by simp only [Option.toList_none, List.append_nil]; exact hnm),
              hx2_o2, ho1 one2 hnl, Bool.not_not]
        · rw [ho_x2 _ w h1 h2, ho3 w (by simp only [Option.toList_none, List.append_nil]; exact hnm),
              ho_x2 _ w h1 h2, ho1 w hnl]
    have hb1c_out : ∀ (t : State) (x : List Bool), AllZero p1Body t.basis →
        (run b1c x t).phase = t.phase ∧ (∀ w, w ∉ dLo ++ dMid ++ [d3h1, d3h2] → (run b1c x t).basis w = t.basis w) := by
      intro t x hpB
      dsimp only [b1c, k2Step1BodyClear]
      change (run ([.CX d3h1 d3h2] ++ addGidney tmp1 dMid cs1 none (some d3h1) ++ [.X one1, .X one2] ++
        subGidney (tmp1.drop h ++ [one1, one2]) dMid cs1 none none ++ [.X one1, .X one2] ++
        copyReg (tmp1.take h) dLo) x t).phase = t.phase ∧
        (∀ w, w ∉ dLo ++ dMid ++ [d3h1, d3h2] → (run ([.CX d3h1 d3h2] ++ addGidney tmp1 dMid cs1 none (some d3h1) ++ [.X one1, .X one2] ++
          subGidney (tmp1.drop h ++ [one1, one2]) dMid cs1 none none ++ [.X one1, .X one2] ++
          copyReg (tmp1.take h) dLo) x t).basis w = t.basis w)
      have hmcx : measurementCount [.CX d3h1 d3h2] = 0 := rfl
      have hmx : measurementCount [.X one1, .X one2] = 0 := rfl
      simp only [List.append_assoc]
      rw [run_append, hmcx, List.take_zero, List.drop_zero,
          run_append, run_append, hmx, List.take_zero, List.drop_zero,
          run_append, run_append, hmx, List.take_zero, List.drop_zero]
      have ho_x2 : ∀ (q : State) (w : Wire), w ≠ one1 → w ≠ one2 → (run [.X one1, .X one2] [] q).basis w = q.basis w :=
        fun q w h1 h2 => by simp [run, writeBit_ne _ h1, writeBit_ne _ h2]
      have hx2_o1 : ∀ q : State, (run [.X one1, .X one2] [] q).basis one1 = !q.basis one1 := fun q => by
        simp [run, writeBit_ne _ ho1o2, writeBit_self]
      have hx2_o2 : ∀ q : State, (run [.X one1, .X one2] [] q).basis one2 = !q.basis one2 := fun q => by
        simp [run, writeBit_self, writeBit_ne _ ho1o2.symm]
      set q0 := run [.CX d3h1 d3h2] [] t
      have hq0_out : ∀ w, w ∉ dLo ++ dMid ++ [d3h1, d3h2] → q0.basis w = t.basis w := fun w hw => by
        have hne : w ≠ d3h2 := fun he => hw (by simp [he])
        simp only [q0, run, writeBit_ne _ hne]
      have hadd_gen : ∀ (q : State) (mx : List Bool), AllZero cs1 q.basis →
          (run (addGidney tmp1 dMid cs1 none (some d3h1)) mx q).phase = q.phase ∧
          (∀ w, w ∉ dLo ++ dMid ++ [d3h1, d3h2] → (run (addGidney tmp1 dMid cs1 none (some d3h1)) mx q).basis w = q.basis w) := by
        intro q mx hcs0
        have hot := addGidney_onlyTarget_cout tmp1 dMid cs1 none d3h1 (by simpa using h1d)
        cases hq31 : q.basis d3h1 with
        | false =>
          obtain ⟨hp, _, ho⟩ := addGidney_spec tmp1 dMid cs1 none (some d3h1) (by simpa using h1d)
            (by intro e; have := congrArg List.length e; simp [dMid, hdst] at this; omega)
            (by simp [tmp1, dMid, hdst]; omega) (by simp [dMid, cs1, p1Body, p1Tail, dstBor, nH1, hdst]; omega) q mx hcs0
            (fun c hc => by injection hc with hc; subst hc; exact hq31)
          exact ⟨hp, fun w hw => ho w (by
            simp only [Option.toList_some, List.mem_append, List.mem_singleton, not_or]
            exact ⟨fun hm => hw (by simp [hm]), fun he => hw (by simp [he])⟩)⟩
        | true =>
          set q' := flipState d3h1 q
          have hrun : run (addGidney tmp1 dMid cs1 none (some d3h1)) mx q =
              flipState d3h1 (run (addGidney tmp1 dMid cs1 none (some d3h1)) mx q') := by
            have := run_flip_onlyTarget d3h1 (addGidney tmp1 dMid cs1 none (some d3h1)) hot mx q'
            rwa [flipState_inv d3h1 q] at this
          rw [hrun]
          have hq'_cs0 : AllZero cs1 q'.basis := fun w hw => by
            have hne : w ≠ d3h1 := fun he => (List.nodup_append.mp h1d).2.2 w (by simp [hw]) d3h1 (List.mem_singleton_self _) he
            simp [q', flipState, writeBit_ne _ hne, hcs0 w hw]
          obtain ⟨hp, _, ho⟩ := addGidney_spec tmp1 dMid cs1 none (some d3h1) (by simpa using h1d)
            (by intro e; have := congrArg List.length e; simp [dMid, hdst] at this; omega)
            (by simp [tmp1, dMid, hdst]; omega) (by simp [dMid, cs1, p1Body, p1Tail, dstBor, nH1, hdst]; omega) q' mx hq'_cs0
            (fun c hc => by injection hc with hc; subst hc; simp [q', flipState, writeBit_self, hq31])
          refine ⟨hp, fun w hw => ?_⟩
          have hn31 : w ≠ d3h1 := fun he => hw (by simp [he])
          simp only [flipState, writeBit_ne _ hn31]
          rw [ho w (by simp only [Option.toList_some, List.mem_append, List.mem_singleton, not_or]; exact ⟨fun hm => hw (by simp [hm]), hn31⟩)]
          simp [q', flipState, writeBit_ne _ hn31]
      obtain ⟨hp1, ho1⟩ := hadd_gen q0 _ (fun w hw =>
        (hq0_out w (hp1B_disj_act w (List.mem_of_mem_drop (List.mem_of_mem_take hw)))).trans
        (hpB w (List.mem_of_mem_drop (List.mem_of_mem_take hw))))
      have hcs1_0b : AllZero cs1 (run [.X one1, .X one2] [] _).basis := fun w hw => by
        have h1 : w ≠ one1 := fun he => (List.nodup_cons.mp ho1o2_cs1).1 (by rw [← he]; simp [hw])
        have h2 : w ≠ one2 := fun he => (List.nodup_cons.mp (List.nodup_cons.mp ho1o2_cs1).2).1 (by rw [← he]; simp [hw])
        have hwp : w ∈ p1Body := List.mem_of_mem_drop (List.mem_of_mem_take hw)
        have hnact : w ∉ dLo ++ dMid ++ [d3h1, d3h2] := hp1B_disj_act w hwp
        rw [ho_x2 _ w h1 h2, ho1 w hnact, hq0_out w hnact]
        exact hpB w hwp
      obtain ⟨hp3, _, ho3⟩ := subGidney_spec (tmp1.drop h ++ [one1, one2]) dMid cs1 none none (by simpa using h1c)
        (by intro e; have := congrArg List.length e; simp [dMid, hdst] at this; omega)
        (by simp [tmp1, dMid, hdst]; omega) (by simp [dMid, cs1, p1Body, p1Tail, dstBor, nH1, hdst]; omega) _ _ hcs1_0b (fun _ h => nomatch h)
      obtain ⟨hp5, _, ho5⟩ := copyReg_spec (tmp1.take h) dLo (by simp [tmp1, dLo, hdst]; omega) h1b _ _
      refine ⟨hp5.trans (hp3.trans hp1), fun w hw => ?_⟩
      have hnl : w ∉ dLo := fun hm => hw (by simp [hm])
      have hnm : w ∉ dMid := fun hm => hw (by simp [hm])
      rw [ho5 w hnl]
      by_cases h1 : w = one1
      · subst h1
        rw [hx2_o1, ho3 one1 (by simp only [Option.toList_none, List.append_nil]; exact hnm),
            hx2_o1, ho1 one1 ho1_nact, hq0_out one1 ho1_nact, Bool.not_not]
      · by_cases h2 : w = one2
        · subst h2
          rw [hx2_o2, ho3 one2 (by simp only [Option.toList_none, List.append_nil]; exact hnm),
              hx2_o2, ho1 one2 ho2_nact, hq0_out one2 ho2_nact, Bool.not_not]
        · have hw' : w ∉ dLo ++ dMid ++ [d3h1, d3h2] := by simpa only [List.append_assoc] using hw
          rw [ho_x2 _ w h1 h2, ho3 w (by simp only [Option.toList_none, List.append_nil]; exact hnm),
              ho_x2 _ w h1 h2, ho1 w hw', hq0_out w hw']
    -- Show `b1c ∘ b1 = id` on `z0 = run mk1 _ st`!
    set z0 := run mk1 (ma.take (measurementCount mk1)) st
    have hz0_d310 : z0.basis d3h1 = false := by
      obtain ⟨_, _, ho⟩ := prawNoTopFullHeld_spec a tmp1 p1Held (by omega) (by simp [tmp1]; omega)
        (by rw [ha_len]; simp [p1Held, nH1]; omega) h1a st (ma.take (measurementCount mk1))
        (fun u hu => hp0 u (List.mem_of_mem_take hu))
        (fun u hu => hp0 u (List.mem_of_mem_drop (List.mem_of_mem_take hu)))
      rw [ho d3h1 (fun hm => hdisj_dst_xp d3h1 (headD_drop_mem dst (3 * h + 1) (by omega)) (by
        simp only [List.mem_append] at hm ⊢
        rcases hm with h | h
        · right; exact List.mem_of_mem_take h
        · right; exact List.mem_of_mem_drop (List.mem_of_mem_take h))), hd310]
    have hb1_cancel : ∀ x y, run b1c y (run b1 x z0) = z0 := by
      intro x y
      dsimp only [b1, b1c, k2Step1BodyMake, k2Step1BodyClear]
      change run ([.CX d3h1 d3h2] ++ addGidney tmp1 dMid cs1 none (some d3h1) ++ [.X one1, .X one2] ++
        subGidney (tmp1.drop h ++ [one1, one2]) dMid cs1 none none ++ [.X one1, .X one2] ++
        copyReg (tmp1.take h) dLo) y
        (run (copyReg (tmp1.take h) dLo ++ [.X one1, .X one2] ++
          addGidney (tmp1.drop h ++ [one1, one2]) dMid cs1 none none ++ [.X one1, .X one2] ++
          subGidney tmp1 dMid cs1 none (some d3h1) ++ [.CX d3h1 d3h2]) x z0) = z0
      have hmc : measurementCount (copyReg (tmp1.take h) dLo) = 0 := by
        have hc := copyReg_counts (tmp1.take h) dLo (by simp [tmp1, dLo, hdst]; omega); simp [progCounts] at hc; exact hc.2.1
      have hmx : measurementCount [.X one1, .X one2] = 0 := rfl
      have hmcx : measurementCount [.CX d3h1 d3h2] = 0 := rfl
      simp only [List.append_assoc]
      rw [run_append, hmcx, List.take_zero, List.drop_zero,
          run_append, run_append, hmx, List.take_zero, List.drop_zero,
          run_append, run_append, hmx, List.take_zero, List.drop_zero]
      rw [run_append, hmc, List.take_zero, List.drop_zero,
          run_append, hmx, List.take_zero, List.drop_zero,
          run_append, run_append, hmx, List.take_zero, List.drop_zero, run_append]
      have hcx_inv : ∀ (m : List Bool) (q : State), run [.CX d3h1 d3h2] [] (run [.CX d3h1 d3h2] m q) = q := fun _ q => by
        apply state_ext
        · rfl
        · intro w; by_cases hw : w = d3h2
          · subst w; simp [run, writeBit_self, writeBit_ne _ h1e]
          · simp [run, writeBit_ne _ hw]
      have hx2_inv : ∀ q : State, run [.X one1, .X one2] [] (run [.X one1, .X one2] [] q) = q := fun q => by
        apply state_ext
        · rfl
        · intro w; by_cases h1 : w = one1
          · subst h1; simp [run, writeBit_ne _ ho1o2, writeBit_self]
          · by_cases h2 : w = one2
            · subst h2; simp [run, writeBit_self, writeBit_ne _ h1]
            · simp [run, writeBit_ne _ h1, writeBit_ne _ h2]
      rw [hcx_inv]
      have ho_x2 : ∀ (q : State) (w : Wire), w ≠ one1 → w ≠ one2 → (run [.X one1, .X one2] [] q).basis w = q.basis w :=
        fun q w h1 h2 => by simp [run, writeBit_ne _ h1, writeBit_ne _ h2]
      obtain ⟨_, _, ho1⟩ := copyReg_spec (tmp1.take h) dLo (by simp [tmp1, dLo, hdst]; omega) h1b z0 []
      have hcs1_0a : AllZero cs1 (run [.X one1, .X one2] [] (run (copyReg (tmp1.take h) dLo) [] z0)).basis := fun w hw => by
        have h1 : w ≠ one1 := fun he => (List.nodup_cons.mp ho1o2_cs1).1 (by rw [← he]; simp [hw])
        have h2 : w ≠ one2 := fun he => (List.nodup_cons.mp (List.nodup_cons.mp ho1o2_cs1).2).1 (by rw [← he]; simp [hw])
        have hwp : w ∈ p1Body := List.mem_of_mem_drop (List.mem_of_mem_take hw)
        rw [ho_x2 _ w h1 h2, ho1 w (fun hm => hp1B_disj_act w hwp (by simp [hm]))]
        exact hmk1_p1B st _ hp0 hbor0 w hwp
      let mAdd := x.take (measurementCount (addGidney (tmp1.drop h ++ [one1, one2]) dMid cs1 none none))
      let qAdd := run (addGidney (tmp1.drop h ++ [one1, one2]) dMid cs1 none none) mAdd
        (run [.X one1, .X one2] [] (run (copyReg (tmp1.take h) dLo) [] z0))
      obtain ⟨_, _, ho3⟩ := addGidney_spec (tmp1.drop h ++ [one1, one2]) dMid cs1 none none (by simpa using h1c)
        (by intro e; have := congrArg List.length e; simp [dMid, hdst] at this; omega)
        (by simp [tmp1, dMid, hdst]; omega) (by simp [dMid, cs1, p1Body, p1Tail, dstBor, nH1, hdst]; omega)
        (run [.X one1, .X one2] [] (run (copyReg (tmp1.take h) dLo) [] z0)) mAdd hcs1_0a (fun _ h => nomatch h)
      have hcs1_0b : AllZero cs1 (run [.X one1, .X one2] [] qAdd).basis := fun w hw => by
        have h1 : w ≠ one1 := fun he => (List.nodup_cons.mp ho1o2_cs1).1 (by rw [← he]; simp [hw])
        have h2 : w ≠ one2 := fun he => (List.nodup_cons.mp (List.nodup_cons.mp ho1o2_cs1).2).1 (by rw [← he]; simp [hw])
        have hwp : w ∈ p1Body := List.mem_of_mem_drop (List.mem_of_mem_take hw)
        rw [ho_x2 _ w h1 h2]
        dsimp only [qAdd]
        rw [ho3 w (by
          simp only [Option.toList_none, List.append_nil]
          exact fun hm => hp1B_disj_act w hwp (by simp [hm]))]
        exact hcs1_0a w hw
      have hd31_nm : d3h1 ∉ dMid := by
        have hsub : (dMid ++ [d3h1]).Sublist (tmp1 ++ dMid ++ cs1 ++ [d3h1]) := by
          simp only [List.append_assoc]
          exact List.sublist_append_of_sublist_right ((List.Sublist.refl dMid).append
            (List.sublist_append_of_sublist_right (List.Sublist.refl [d3h1])))
        exact fun hm => (List.nodup_append.mp (hsub.nodup h1d)).2.2 d3h1 hm d3h1 (List.mem_singleton_self _) rfl
      have hd31_nl : d3h1 ∉ dLo := by
        have h1 : (dLo ++ dst.drop (h + 1)).Sublist dst := by
          have := (List.take_append_drop h (dst.drop 1)).symm
          rw [List.drop_drop, show 1 + h = h + 1 by omega] at this
          have h1a : (dLo ++ dst.drop (h + 1)).Sublist (dst.drop 1) := by rw [this]
          exact h1a.trans (List.drop_sublist 1 dst)
        have hmem : d3h1 ∈ dst.drop (h + 1) := by
          have := headD_drop_mem (dst.drop (h + 1)) (2 * h) (by simp [hdst]; omega)
          rwa [List.drop_drop, show h + 1 + 2 * h = 3 * h + 1 by omega] at this
        exact fun hm => (List.nodup_append.mp (h1.nodup hnd_dst)).2.2 d3h1 hm d3h1 hmem rfl
      have hd31_b : (run [.X one1, .X one2] [] qAdd).basis d3h1 = false := by
        rw [ho_x2 _ d3h1 (fun he => ho1_nact (by rw [← he]; simp)) (fun he => ho2_nact (by rw [← he]; simp))]
        dsimp only [qAdd]
        rw [ho3 d3h1 (by simp [hd31_nm]),
            ho_x2 _ d3h1 (fun he => ho1_nact (by rw [← he]; simp)) (fun he => ho2_nact (by rw [← he]; simp)),
            ho1 d3h1 hd31_nl, hz0_d310]
      dsimp only [qAdd, mAdd] at hcs1_0b hd31_b
      rw [subGidney_addGidney_cout_cancel tmp1 dMid cs1 d3h1 h1d
            (by intro e; have := congrArg List.length e; simp [dMid, hdst] at this; omega)
            (by simp [tmp1, dMid, hdst]; omega) (by simp [dMid, cs1, p1Body, p1Tail, dstBor, nH1, hdst]; omega) _ _ _ hcs1_0b hd31_b,
          hx2_inv,
          addGidney_subGidney_cancel (tmp1.drop h ++ [one1, one2]) dMid cs1 none (by simpa using h1c)
            (by intro e; have := congrArg List.length e; simp [dMid, hdst] at this; omega)
            (by simp [tmp1, dMid, hdst]; omega) (by simp [dMid, cs1, p1Body, p1Tail, dstBor, nH1, hdst]; omega) _ _ _ hcs1_0a,
          hx2_inv]
      exact copyReg_inv (tmp1.take h) dLo (by simp [tmp1, dLo, hdst]; omega) h1b z0 [] _
    -- Transfer `hb1_cancel` across `mk1` / `cl1` via `run_conjugate_cancel`!
    set st1 := run pS1 ma st
    have hconjA := run_conjugate_cancel mk1 b1 cl1 st ma (fun x y => hmk1_cancel st x y hp0)
      (hb1_out z0 _ (hmk1_p1B st _ hp0 hbor0) hz0_d310).1
      (fun w hw => (hb1_out z0 _ (hmk1_p1B st _ hp0 hbor0) hz0_d310).2 w (fun hm => hcl1_ndst w hw (hact_sub_dst w hm)))
    dsimp only at hconjA
    rw [← hS1_eq] at hconjA
    have hst1_pool0 : AllZero pool st1.basis := fun w hw => by
      have hndst : w ∉ dst := fun hm => hdisj_dst_xp w hm (by simp [hw])
      by_cases hcw : w ∈ wires cl1
      · exact (hconjA.2.1 w hcw).trans (hp0 w hw)
      · rw [hconjA.2.2 w hcw, run_take b1 _ _,
            (hb1_out z0 _ (hmk1_p1B st _ hp0 hbor0) hz0_d310).2 w (fun hm => hndst (hact_sub_dst w hm))]
        have hc := congrArg (fun z => z.basis w) (hmk1_cancel st (ma.take (measurementCount mk1)) [] hp0)
        dsimp only at hc
        rw [run_preserves_outside cl1 [] z0 w hcw] at hc
        exact hc.trans (hp0 w hw)
    have hst1_bor0 : AllZero dstBor st1.basis := fun w hw => by
      have hcw : w ∉ wires cl1 := fun hc => hcl1_ndst w hc (dst_bor_mem h dst hh hdst hw)
      have hnact : w ∉ dLo ++ dMid ++ [d3h1, d3h2] := fun hm => (List.nodup_append.mp hnd_dst_sp).2.2 w hm w hw rfl
      rw [hconjA.2.2 w hcw, run_take b1 _ _, (hb1_out z0 _ (hmk1_p1B st _ hp0 hbor0) hz0_d310).2 w hnact]
      exact hmk1_p1B st _ hp0 hbor0 w (List.mem_append_right p1Tail hw)
    have hconjB := run_conjugate_cancel mk1 b1c cl1 st1 mb (fun x y => hmk1_cancel st1 x y hst1_pool0)
      (hb1c_out _ _ (hmk1_p1B st1 _ hst1_pool0 hst1_bor0)).1
      (fun w hw => (hb1c_out _ _ (hmk1_p1B st1 _ hst1_pool0 hst1_bor0)).2 w (fun hm => hcl1_ndst w hw (hact_sub_dst w hm)))
    dsimp only at hconjB
    rw [← hC1_eq] at hconjB
    have htmp1_eq : ∀ w ∈ tmp1, (run mk1 (mb.take (measurementCount mk1)) st1).basis w = z0.basis w := by
      have ha_eq : regValue a st1.basis = regValue a st.basis :=
        regValue_congr a _ _ (fun w hw => by
          have hndst : w ∉ dst := fun hm => hdisj_dst_xp w hm (by simp [List.mem_of_mem_take hw])
          by_cases hcw : w ∈ wires cl1
          · exact hconjA.2.1 w hcw
          · rw [hconjA.2.2 w hcw, run_take b1 _ _,
                (hb1_out z0 _ (hmk1_p1B st _ hp0 hbor0) hz0_d310).2 w (fun hm => hndst (hact_sub_dst w hm))]
            have hc := congrArg (fun z => z.basis w) (hmk1_cancel st (ma.take (measurementCount mk1)) [] hp0)
            dsimp only at hc
            rwa [run_preserves_outside cl1 [] z0 w hcw] at hc)
      obtain ⟨_, hv1, _⟩ := prawNoTopFullHeld_spec a tmp1 p1Held (by omega) (by simp [tmp1]; omega)
        (by rw [ha_len]; simp [p1Held, nH1]; omega) h1a st (ma.take (measurementCount mk1))
        (fun u hu => hp0 u (List.mem_of_mem_take hu))
        (fun u hu => hp0 u (List.mem_of_mem_drop (List.mem_of_mem_take hu)))
      obtain ⟨_, hv2, _⟩ := prawNoTopFullHeld_spec a tmp1 p1Held (by omega) (by simp [tmp1]; omega)
        (by rw [ha_len]; simp [p1Held, nH1]; omega) h1a st1 (mb.take (measurementCount mk1))
        (fun u hu => hst1_pool0 u (List.mem_of_mem_take hu))
        (fun u hu => hst1_pool0 u (List.mem_of_mem_drop (List.mem_of_mem_take hu)))
      rw [ha_eq] at hv2
      dsimp only [z0, mk1] at hv1 hv2 ⊢
      exact regValue_inj tmp1 _ _ (by omega)
    set z1 := run b1 ((ma.drop (measurementCount mk1)).take (measurementCount b1)) z0
    set z2 := run mk1 (mb.take (measurementCount mk1)) st1
    have hz2_ag : ∀ w ∈ wires b1c, z2.basis w = z1.basis w := by
      intro w hw
      have hb1c_w : wires b1c ⊆ (tmp1 ++ dst ++ p1Body).toFinset := by
        intro u hu; simp only [b1c, k2Step1BodyClear, wires_append, Finset.mem_union] at hu
        simp only [List.mem_toFinset, List.mem_append]
        rcases hu with (((((h1 | h2) | h3) | h4) | h5) | h6)
        · simp only [wires, Instr.wires, Finset.union_empty, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h1
          rcases h1 with rfl | rfl
          · left; right; exact headD_drop_mem dst (3 * h + 1) (by omega)
          · left; right; exact headD_drop_mem dst (3 * h + 2) (by omega)
        · have hm := addGidney_wires tmp1 dMid cs1 none (some d3h1) h2
          simp only [List.mem_toFinset, List.mem_append, Option.toList_none, Option.toList_some,
            List.append_nil, List.mem_singleton] at hm
          rcases hm with ((ht | hd) | hc) | rfl
          · left; left; exact ht
          · left; right; exact List.mem_of_mem_drop (List.mem_of_mem_take hd)
          · right; exact List.mem_of_mem_drop (List.mem_of_mem_take hc)
          · left; right; exact headD_drop_mem dst (3 * h + 1) (by omega)
        · simp only [wires, Instr.wires, Finset.union_empty, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h3
          rcases h3 with rfl | rfl
          · right; exact headD_drop_mem p1Body 0 (by omega)
          · right; exact headD_drop_mem p1Body 1 (by omega)
        · have hm := subGidney_wires (tmp1.drop h ++ [one1, one2]) dMid cs1 none none h4
          simp only [List.mem_toFinset, List.mem_append, List.mem_cons, List.mem_singleton,
            List.not_mem_nil, or_false, Option.toList_none, List.append_nil] at hm
          rcases hm with ((ht | (rfl | rfl)) | hd) | hc
          · left; left; exact List.mem_of_mem_drop ht
          · right; exact headD_drop_mem p1Body 0 (by omega)
          · right; exact headD_drop_mem p1Body 1 (by omega)
          · left; right; exact List.mem_of_mem_drop (List.mem_of_mem_take hd)
          · right; exact List.mem_of_mem_drop (List.mem_of_mem_take hc)
        · simp only [wires, Instr.wires, Finset.union_empty, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h5
          rcases h5 with rfl | rfl
          · right; exact headD_drop_mem p1Body 0 (by omega)
          · right; exact headD_drop_mem p1Body 1 (by omega)
        · have hm := copyReg_wires (tmp1.take h) dLo (by simp [tmp1, dLo, hdst]; omega) h6
          simp only [List.mem_toFinset, List.mem_append] at hm
          rcases hm with ht | hd
          · left; left; exact List.mem_of_mem_take ht
          · left; right; exact List.mem_of_mem_drop (List.mem_of_mem_take hd)
      have hm := List.mem_toFinset.mp (hb1c_w hw)
      simp only [List.mem_append] at hm
      rcases hm with (ht | hd) | hpB
      · dsimp only [z2, z1]
        rw [htmp1_eq w ht, run_take b1 _ _]
        exact ((hb1_out z0 _ (hmk1_p1B st _ hp0 hbor0) hz0_d310).2 w
          (fun hact => hdisj_dst_xp w (hact_sub_dst w hact) (by simp [List.mem_of_mem_take ht]))).symm
      · dsimp only [z2, z1, z0]
        obtain ⟨_, _, ho⟩ := prawNoTopFullHeld_spec a tmp1 p1Held (by omega) (by simp [tmp1]; omega)
          (by rw [ha_len]; simp [p1Held, nH1]; omega) h1a st1 (mb.take (measurementCount mk1))
          (fun u hu => hst1_pool0 u (List.mem_of_mem_take hu))
          (fun u hu => hst1_pool0 u (List.mem_of_mem_drop (List.mem_of_mem_take hu)))
        rw [ho w (fun hm => hdisj_dst_xp w hd (by
          simp only [List.mem_append] at hm ⊢
          rcases hm with h | h
          · right; exact List.mem_of_mem_take h
          · right; exact List.mem_of_mem_drop (List.mem_of_mem_take h)))]
        exact hconjA.2.2 w (fun hcw => hcl1_ndst w hcw hd)
      · dsimp only [z2, z1]
        rw [hmk1_p1B st1 _ hst1_pool0 hst1_bor0 w hpB, run_take b1 _ _,
            (hb1_out z0 _ (hmk1_p1B st _ hp0 hbor0) hz0_d310).2 w (hp1B_disj_act w hpB),
            hmk1_p1B st _ hp0 hbor0 w hpB]
    refine ⟨hst1_pool0, ?_⟩
    apply state_ext
    · exact hconjB.1.trans hconjA.1
    · intro w
      by_cases hw : w ∈ dst
      · rw [hconjB.2.2 w (fun hcw => hcl1_ndst w hcw hw)]
        change (run b1c ((mb.drop (measurementCount mk1)).take (measurementCount b1c)) z2).basis w = st.basis w
        have hag := run_agrees_on_wires b1c ((mb.drop (measurementCount mk1)).take (measurementCount b1c)) z2 z1
          (z2.phase ^^ z1.phase) (by cases z2.phase <;> cases z1.phase <;> rfl) hz2_ag
        by_cases hwb : w ∈ wires b1c
        · rw [hag.2 w hwb]; dsimp only [z1]; rw [hb1_cancel]; dsimp only [z0]
          obtain ⟨_, _, ho⟩ := prawNoTopFullHeld_spec a tmp1 p1Held (by omega) (by simp [tmp1]; omega)
            (by rw [ha_len]; simp [p1Held, nH1]; omega) h1a st (ma.take (measurementCount mk1))
            (fun u hu => hp0 u (List.mem_of_mem_take hu))
            (fun u hu => hp0 u (List.mem_of_mem_drop (List.mem_of_mem_take hu)))
          exact ho w (fun hm => hdisj_dst_xp w hw (by
            simp only [List.mem_append] at hm ⊢
            rcases hm with h | h
            · right; exact List.mem_of_mem_take h
            · right; exact List.mem_of_mem_drop (List.mem_of_mem_take h)))
        · rw [run_preserves_outside b1c _ z2 w hwb]; dsimp only [z2]
          obtain ⟨_, _, ho⟩ := prawNoTopFullHeld_spec a tmp1 p1Held (by omega) (by simp [tmp1]; omega)
            (by rw [ha_len]; simp [p1Held, nH1]; omega) h1a st1 (mb.take (measurementCount mk1))
            (fun u hu => hst1_pool0 u (List.mem_of_mem_take hu))
            (fun u hu => hst1_pool0 u (List.mem_of_mem_drop (List.mem_of_mem_take hu)))
          rw [ho w (fun hm => hdisj_dst_xp w hw (by
            simp only [List.mem_append] at hm ⊢
            rcases hm with h | h
            · right; exact List.mem_of_mem_take h
            · right; exact List.mem_of_mem_drop (List.mem_of_mem_take h))),
            hconjA.2.2 w (fun hcw => hcl1_ndst w hcw hw)]
          have h1 := congrArg (fun z => z.basis w) (hb1_cancel ((ma.drop (measurementCount mk1)).take (measurementCount b1)) [])
          dsimp only at h1
          rw [run_preserves_outside b1c [] z1 w hwb] at h1
          dsimp only [z1, z0] at h1
          rw [h1]
          obtain ⟨_, _, ho0⟩ := prawNoTopFullHeld_spec a tmp1 p1Held (by omega) (by simp [tmp1]; omega)
            (by rw [ha_len]; simp [p1Held, nH1]; omega) h1a st (ma.take (measurementCount mk1))
            (fun u hu => hp0 u (List.mem_of_mem_take hu))
            (fun u hu => hp0 u (List.mem_of_mem_drop (List.mem_of_mem_take hu)))
          exact ho0 w (fun hm => hdisj_dst_xp w hw (by
            simp only [List.mem_append] at hm ⊢
            rcases hm with h | h
            · right; exact List.mem_of_mem_take h
            · right; exact List.mem_of_mem_drop (List.mem_of_mem_take h)))
      · by_cases hcw : w ∈ wires cl1
        · rw [hconjB.2.1 w hcw, hconjA.2.1 w hcw]
        · rw [hconjB.2.2 w hcw, run_take b1c _ _,
              (hb1c_out _ _ (hmk1_p1B st1 _ hst1_pool0 hst1_bor0)).2 w (fun hm => hw (hact_sub_dst w hm))]
          have hc1 := congrArg (fun z => z.basis w) (hmk1_cancel st1 (mb.take (measurementCount mk1)) [] hst1_pool0)
          dsimp only at hc1
          rw [run_preserves_outside cl1 [] _ w hcw] at hc1
          rw [hc1, hconjA.2.2 w hcw]; dsimp only [z1]
          rw [run_take b1 _ _, (hb1_out z0 _ (hmk1_p1B st _ hp0 hbor0) hz0_d310).2 w (fun hm => hw (hact_sub_dst w hm))]
          have hc0 := congrArg (fun z => z.basis w) (hmk1_cancel st (ma.take (measurementCount mk1)) [] hp0)
          dsimp only at hc0
          rwa [run_preserves_outside cl1 [] z0 w hcw] at hc0
  -- Extract `AllZero pool` at `s1` and `s2` and telescope all 4 steps!
  have hs1_pool0 : AllZero pool s1.basis := (hcan1 s3 m1' [] hs3_pool0 hs3_d310 hs3_bor0).1
  have hs2_pool0 : AllZero pool s2.basis := (hcan2 s1 m2' [] hs1_pool0).1
  rw [List.append_assoc, List.append_assoc, run_append]
  rw [hcan4 s2 m4 _ hs2_pool0, run_append]
  dsimp only [s2]
  rw [(hcan2 s1 m2' _ hs1_pool0).2, run_append]
  dsimp only [s1]
  rw [(hcan1 s3 m1' _ hs3_pool0 hs3_d310 hs3_bor0).2]
  exact hcan3 _

/-- Exact `k2HeldV3Clear_spec` derived in 15 lines from `k2HeldV3Make_spec` + `k2HeldV3_cancel`! -/
theorem k2HeldV3Clear_spec (h : Nat) (xs dst pool : List Wire)
    (hh : 3 ≤ h) (hxs : xs.length = 2 * h) (hdst : dst.length = 4 * h)
    (hpool : k2PoolNeed h ≤ pool.length) (hnd : (xs ++ dst ++ pool).Nodup)
    (s : State) (m : List Bool)
    (hval : regValue dst s.basis = regValue xs s.basis * regValue xs s.basis)
    (hpool0 : AllZero pool s.basis) :
    let out := run (k2HeldV3Clear xs dst pool) m s
    out.phase = s.phase ∧
    AllZero dst out.basis ∧
    AllZero pool out.basis ∧
    (∀ w, w ∉ dst → out.basis w = s.basis w) := by
  have hdisj_dst_xp : ∀ w ∈ dst, w ∉ xs ++ pool := fun w hw hm => by
    have hperm : List.Perm ((xs ++ pool) ++ dst) (xs ++ dst ++ pool) := by
      simp only [List.append_assoc]; exact List.Perm.append_left xs List.perm_append_comm
    exact (List.nodup_append.mp (hperm.nodup_iff.mpr hnd)).2.2 w hm w hw rfl
  set s0 : State := ⟨s.phase, fun w => if w ∈ dst then false else s.basis w⟩
  have hs0_dst0 : AllZero dst s0.basis := fun w hw => by simp [s0, hw]
  have hs0_pool0 : AllZero pool s0.basis := fun w hw => by
    have hndst : w ∉ dst := fun hm => hdisj_dst_xp w hm (by simp [hw])
    simp [s0, hndst, hpool0 w hw]
  have hs0_xs : regValue xs s0.basis = regValue xs s.basis :=
    regValue_congr xs _ _ (fun w hw => by
      have hndst : w ∉ dst := fun hm => hdisj_dst_xp w hm (by simp [hw])
      simp [s0, hndst])
  obtain ⟨hp, hmv, _, hout⟩ := k2HeldV3Make_spec h xs dst pool hh hxs hdst hpool hnd s0 [] hs0_dst0 hs0_pool0
  have hmk_eq_s : run (k2HeldV3Make xs dst pool) [] s0 = s := by
    apply state_ext
    · exact hp
    · intro w
      by_cases hw : w ∈ dst
      · rw [hs0_xs] at hmv
        exact regValue_inj dst _ _ (hmv.trans hval.symm) w hw
      · rw [hout w hw]; simp [s0, hw]
  have hclr := k2HeldV3_cancel h xs dst pool hh hxs hdst hpool hnd s0 [] m hs0_dst0 hs0_pool0
  rw [hmk_eq_s] at hclr
  rw [hclr]
  exact ⟨rfl, hs0_dst0, hs0_pool0, fun w hw => by simp [s0, hw]⟩

end ECDSAAdd.Entrant.OptSquareK2
