import ECDSAAdd.Submission.Entrant.OptSquareCore

/-!
# OptSquareRows: Row 0, Zero-Toffoli Row 1 (`sqRow1Inv0T`), and Full-Held Triangular/Raw Squarers

Provides formally verified full-held `prawNoTopFullHeldMake`/`Clear` and
`ptriNoTopFullHeldMake`/`Clear` with exact integer identities, exact
cancellation (`run cl m2 (run mk m1 s) = s`), wire containment, physicality,
and exact resource counts. Standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace ECDSAAdd.Entrant.OptSquareRows

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

open ECDSAAdd ECDSAAdd.Entrant.OptSquareCore

/-! ## Section 1: Row 0 (`row0InitLoop`, `row0AndChain`, `row0ClearMeasAcc`, `prawRow0`) -/

def Row0Bits (c0 : Wire) : List Wire → List Wire → BasisState → BasisState → Prop
  | r :: rs, w :: ws, b0, b1 =>
      b1 w = (b0 r ^^ true ^^ b0 c0) ∧ Row0Bits c0 rs ws b0 b1
  | [], [], _, _ => True
  | _, _, _, _ => False

theorem row0InitLoop_counts (c0 : Wire) (rs ws : List Wire) (hlen : rs.length = ws.length) :
    progCounts (row0InitLoop c0 rs ws) = ⟨0, 0, 3 * rs.length⟩ := by
  induction rs generalizing ws with
  | nil =>
    cases ws with
    | cons _ _ => simp at hlen
    | nil => rfl
  | cons r rs ih =>
    cases ws with
    | nil => simp at hlen
    | cons w ws =>
      have h := ih ws (by simpa using hlen)
      have hstep : progCounts [.CX r w, .X w, .CX c0 w] = ⟨0, 0, 3⟩ := rfl
      have hcons : row0InitLoop c0 (r :: rs) (w :: ws) =
          [.CX r w, .X w, .CX c0 w] ++ row0InitLoop c0 rs ws := rfl
      rw [hcons, progCounts_append, h, hstep]
      simp only [Counts.add, List.length_cons]
      congr 1; omega

theorem row0InitLoop_meas (c0 : Wire) (rs ws : List Wire) (hlen : rs.length = ws.length) :
    measurementCount (row0InitLoop c0 rs ws) = 0 := by
  have h := row0InitLoop_counts c0 rs ws hlen
  simp only [progCounts, Counts.mk.injEq] at h
  exact h.2.1

theorem row0InitLoop_wires (c0 : Wire) (rs ws : List Wire) :
    wires (row0InitLoop c0 rs ws) ⊆ (c0 :: (rs ++ ws)).toFinset := by
  induction rs generalizing ws with
  | nil => simp [row0InitLoop, wires]
  | cons r rs ih =>
    cases ws with
    | nil => simp [row0InitLoop, wires]
    | cons w ws =>
      intro u hu
      have hcons : row0InitLoop c0 (r :: rs) (w :: ws) =
          [.CX r w, .X w, .CX c0 w] ++ row0InitLoop c0 rs ws := rfl
      rw [hcons, wires_append, Finset.mem_union] at hu
      rcases hu with h1 | h2
      · simp [wires, Instr.wires] at h1
        simp only [List.mem_toFinset, List.mem_cons, List.mem_append]
        rcases h1 with rfl | rfl | rfl <;> tauto
      · have hm := ih ws h2
        simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢
        tauto

theorem row0InitLoop_physical (c0 : Wire) (rs ws : List Wire)
    (hnd : (c0 :: (rs ++ ws)).Nodup) :
    GatePhysical (row0InitLoop c0 rs ws) := by
  induction rs generalizing ws with
  | nil => exact gatePhysical_nil
  | cons r rs ih =>
    cases ws with
    | nil => exact gatePhysical_nil
    | cons w ws =>
      have hsub3 : [c0, r, w].Sublist (c0 :: ((r :: rs) ++ (w :: ws))) := by
        simp only [List.cons_append]
        exact List.Sublist.cons₂ _ (List.Sublist.cons₂ _
          (List.sublist_append_of_sublist_right (List.Sublist.cons₂ _ (List.nil_sublist _))))
      obtain ⟨_, hc0w, hrw⟩ := nodup3 (hsub3.nodup hnd)
      have hnd_next : (c0 :: (rs ++ ws)).Nodup := by
        have hsub : (c0 :: (rs ++ ws)).Sublist (c0 :: ((r :: rs) ++ (w :: ws))) :=
          List.Sublist.cons₂ _ ((List.sublist_cons_self r rs).append (List.sublist_cons_self w ws))
        exact hsub.nodup hnd
      exact gatePhysical_cons hrw (gatePhysical_cons trivial
        (gatePhysical_cons hc0w (ih ws hnd_next)))

theorem row0InitLoop_spec (c0 : Wire) (rs ws : List Wire)
    (hlen : rs.length = ws.length) (hnd : (c0 :: (rs ++ ws)).Nodup)
    (s : State) (m : List Bool) (hws0 : AllZero ws s.basis) :
    let out := run (row0InitLoop c0 rs ws) m s
    out.phase = s.phase ∧
    (∀ u, u ∉ ws → out.basis u = s.basis u) ∧
    Row0Bits c0 rs ws s.basis out.basis ∧
    regValue ws out.basis =
      if s.basis c0 then regValue rs s.basis else 2 ^ rs.length - 1 - regValue rs s.basis := by
  induction rs generalizing ws s m with
  | nil =>
    cases ws with
    | cons _ _ => simp at hlen
    | nil =>
      simp only [row0InitLoop, run, Row0Bits, regValue_nil, List.length_nil, pow_zero]
      exact ⟨trivial, fun _ _ => trivial, trivial, by cases s.basis c0 <;> rfl⟩
  | cons r rs ih =>
    cases ws with
    | nil => simp at hlen
    | cons w ws =>
      have hsub3 : [c0, r, w].Sublist (c0 :: ((r :: rs) ++ (w :: ws))) := by
        simp only [List.cons_append]
        exact List.Sublist.cons₂ _ (List.Sublist.cons₂ _
          (List.sublist_append_of_sublist_right (List.Sublist.cons₂ _ (List.nil_sublist _))))
      obtain ⟨hc0r, hc0w, hrw⟩ := nodup3 (hsub3.nodup hnd)
      have hnd_next : (c0 :: (rs ++ ws)).Nodup :=
        (List.Sublist.cons₂ _ ((List.sublist_cons_self r rs).append (List.sublist_cons_self w ws))).nodup hnd
      have hw_not_next : w ∉ c0 :: (rs ++ ws) := by
        have hperm : List.Perm (w :: (c0 :: (rs ++ ws))) (c0 :: (rs ++ (w :: ws))) := by
          have hp1 : List.Perm (w :: (rs ++ ws)) (rs ++ (w :: ws)) := List.perm_middle.symm
          exact (List.Perm.swap c0 w (rs ++ ws)).trans (List.Perm.cons c0 hp1)
        have hsub : (c0 :: (rs ++ (w :: ws))).Sublist (c0 :: ((r :: rs) ++ (w :: ws))) :=
          List.Sublist.cons₂ _ ((List.sublist_cons_self r rs).append (List.Sublist.refl _))
        exact (List.nodup_cons.mp (hperm.nodup_iff.mpr (hsub.nodup hnd))).1
      have hw0 : s.basis w = false := hws0 w List.mem_cons_self
      set step : Program := [.CX r w, .X w, .CX c0 w]
      set s1 := run step [] s
      have hs1_ph : s1.phase = s.phase := rfl
      have hs1_w : s1.basis w = (s.basis r ^^ true ^^ s.basis c0) := by
        simp only [s1, step, run, writeBit_self, writeBit_ne _ hc0w, writeBit_ne _ hrw, hw0]
        cases s.basis r <;> cases s.basis c0 <;> rfl
      have hs1_out : ∀ u, u ≠ w → s1.basis u = s.basis u := by
        intro u hu; simp [s1, step, run, writeBit_ne _ hu]
      have hs1_ws0 : AllZero ws s1.basis := fun u hu => by
        rw [hs1_out u (fun he => hw_not_next (by rw [← he]; simp [hu]))]
        exact hws0 u (List.mem_cons_of_mem _ hu)
      have hrun_eq : run (row0InitLoop c0 (r :: rs) (w :: ws)) m s =
          run (row0InitLoop c0 rs ws) m s1 := by
        change run (step ++ row0InitLoop c0 rs ws) m s = _
        rw [run_append]; rfl
      rw [hrun_eq]
      obtain ⟨hph, hout, hbits, hval⟩ := ih ws (by simpa using hlen) hnd_next s1 m hs1_ws0
      have hw_final : (run (row0InitLoop c0 rs ws) m s1).basis w = (s.basis r ^^ true ^^ s.basis c0) := by
        rw [hout w (fun hm => hw_not_next (by simp [hm])), hs1_w]
      have hc0_s1 : s1.basis c0 = s.basis c0 := hs1_out c0 hc0w
      have hrs_s1 : regValue rs s1.basis = regValue rs s.basis :=
        regValue_congr rs _ _ (fun u hu => hs1_out u (fun he => hw_not_next (by rw [← he]; simp [hu])))
      have hbits' : Row0Bits c0 rs ws s.basis (run (row0InitLoop c0 rs ws) m s1).basis := by
        have htr : ∀ (rs' ws' : List Wire), (∀ u ∈ rs', s1.basis u = s.basis u) →
            Row0Bits c0 rs' ws' s1.basis (run (row0InitLoop c0 rs ws) m s1).basis →
            Row0Bits c0 rs' ws' s.basis (run (row0InitLoop c0 rs ws) m s1).basis := by
          intro rs'
          induction rs' with
          | nil => intro ws' _ hb; cases ws' <;> exact hb
          | cons r' rs'' ihr =>
            intro ws' hag hb
            cases ws' with
            | nil => exact hb
            | cons w' ws'' =>
              exact ⟨by rw [hb.1, hag r' List.mem_cons_self, hc0_s1],
                ihr ws'' (fun u hu => hag u (List.mem_cons_of_mem _ hu)) hb.2⟩
        exact htr rs ws (fun u hu => hs1_out u (fun he => hw_not_next (by rw [← he]; simp [hu]))) hbits
      refine ⟨hph.trans hs1_ph, ?_, ⟨hw_final, hbits'⟩, ?_⟩
      · intro u hu
        simp only [List.mem_cons, not_or] at hu
        rw [hout u hu.2, hs1_out u hu.1]
      · rw [hc0_s1, hrs_s1] at hval
        simp only [regValue_cons, List.length_cons, pow_succ]
        rw [hw_final, hval]
        have hlt : regValue rs s.basis < 2 ^ rs.length := regValue_lt rs s.basis
        cases hc0v : s.basis c0 <;> cases hrv : s.basis r <;> simp [b2n, hc0v, hrv] <;> omega

theorem row0InitLoop_self_inv (c0 : Wire) (rs ws : List Wire)
    (hlen : rs.length = ws.length) (hnd : (c0 :: (rs ++ ws)).Nodup)
    (s : State) (m1 m2 : List Bool) :
    run (row0InitLoop c0 rs ws) m2 (run (row0InitLoop c0 rs ws) m1 s) = s := by
  induction rs generalizing ws s m1 m2 with
  | nil =>
    cases ws with
    | cons _ _ => simp at hlen
    | nil => rfl
  | cons r rs ih =>
    cases ws with
    | nil => simp at hlen
    | cons w ws =>
      have hsub3 : [c0, r, w].Sublist (c0 :: ((r :: rs) ++ (w :: ws))) := by
        simp only [List.cons_append]
        exact List.Sublist.cons₂ _ (List.Sublist.cons₂ _
          (List.sublist_append_of_sublist_right (List.Sublist.cons₂ _ (List.nil_sublist _))))
      obtain ⟨_, hc0w, hrw⟩ := nodup3 (hsub3.nodup hnd)
      have hnd_next : (c0 :: (rs ++ ws)).Nodup :=
        (List.Sublist.cons₂ _ ((List.sublist_cons_self r rs).append (List.sublist_cons_self w ws))).nodup hnd
      have hw_not_next : w ∉ c0 :: (rs ++ ws) := by
        have hperm : List.Perm (w :: (c0 :: (rs ++ ws))) (c0 :: (rs ++ (w :: ws))) :=
          (List.Perm.swap c0 w (rs ++ ws)).trans (List.Perm.cons c0 List.perm_middle.symm)
        have hsub : (c0 :: (rs ++ (w :: ws))).Sublist (c0 :: ((r :: rs) ++ (w :: ws))) :=
          List.Sublist.cons₂ _ ((List.sublist_cons_self r rs).append (List.Sublist.refl _))
        exact (List.nodup_cons.mp (hperm.nodup_iff.mpr (hsub.nodup hnd))).1
      set step : Program := [.CX r w, .X w, .CX c0 w]
      set restP := row0InitLoop c0 rs ws
      have hstep_comm : ∀ (t : State) (m : List Bool),
          run (step ++ restP) m t = run (restP ++ step) m t := by
        intro t m
        have hmt : measurementCount step = 0 := rfl
        have hmr : measurementCount restP = 0 := row0InitLoop_meas c0 rs ws (by simpa using hlen)
        rw [run_append, run_append, hmt, hmr, List.take_zero, List.drop_zero]
        rw [← run_take restP m, hmr, List.take_zero]
        have hstep_m : ∀ q : State, run step m q = run step [] q := fun _ => rfl
        rw [hstep_m]
        have hws_rest := row0InitLoop_wires c0 rs ws
        have hr_not_rest : ∀ u, u ∈ [w] → u ∉ wires restP := by
          intro u hu hm
          simp only [List.mem_singleton] at hu; subst hu
          exact hw_not_next (List.mem_toFinset.mp (hws_rest hm))
        have hst : ∀ u ∈ wires restP, (run step [] t).basis u = t.basis u := by
          intro u hu
          have huw : u ≠ w := fun he => hr_not_rest w (by simp) (he ▸ hu)
          simp [step, run, writeBit_ne _ huw]
        have hag := run_agrees_on_wires restP [] (run step [] t) t false (by simp [step, run]) hst
        apply state_ext
        · show (run restP [] (run step [] t)).phase = (run restP [] t).phase
          exact hag.1.trans (Bool.xor_false _)
        · intro u
          by_cases hu : u = w
          · subst u
            rw [run_preserves_outside restP [] _ w (hr_not_rest w (by simp))]
            have hc0_eq : (run restP [] t).basis c0 = t.basis c0 := by
              by_cases hc : c0 ∈ wires restP
              · have := hag.2 c0 hc
                exact (by
                  have hrec : ∀ (rs' ws' : List Wire) (st : State) (mb : List Bool),
                      c0 ∉ ws' → (run (row0InitLoop c0 rs' ws') mb st).basis c0 = st.basis c0 := by
                    intro rs' ws'
                    induction rs' generalizing ws' with
                    | nil => intro st mb _; rfl
                    | cons r' rs'' ih' =>
                      intro st mb hnc
                      cases ws' with
                      | nil => rfl
                      | cons w' ws'' =>
                        simp only [List.mem_cons, not_or] at hnc
                        change (run ([.CX r' w', .X w', .CX c0 w'] ++ row0InitLoop c0 rs'' ws'') mb st).basis c0 = _
                        rw [run_append, ih' ws'' _ _ hnc.2]
                        simp [run, writeBit_ne _ hnc.1]
                  exact hrec rs ws t [] (fun hm => (List.nodup_cons.mp hnd_next).1 (by simp [hm])))
              · exact run_preserves_outside restP [] t c0 hc
            have hr_eq : (run restP [] t).basis r = t.basis r := by
              have hrec : ∀ (rs' ws' : List Wire) (st : State) (mb : List Bool),
                  r ∉ ws' → (run (row0InitLoop c0 rs' ws') mb st).basis r = st.basis r := by
                intro rs' ws'
                induction rs' generalizing ws' with
                | nil => intro st mb _; rfl
                | cons r' rs'' ih' =>
                  intro st mb hnr
                  cases ws' with
                  | nil => rfl
                  | cons w' ws'' =>
                    simp only [List.mem_cons, not_or] at hnr
                    change (run ([.CX r' w', .X w', .CX c0 w'] ++ row0InitLoop c0 rs'' ws'') mb st).basis r = _
                    rw [run_append, ih' ws'' _ _ hnr.2]
                    simp [run, writeBit_ne _ hnr.1]
              have hr_nws : r ∉ ws := by
                have hnd2 : (r :: ws).Nodup :=
                  (List.Sublist.cons _ ((List.Sublist.cons₂ _ (List.nil_sublist _)).append
                    (List.sublist_cons_self w ws))).nodup hnd
                exact (List.nodup_cons.mp hnd2).1
              exact hrec rs ws t [] hr_nws
            have hw_eq : (run restP [] t).basis w = t.basis w :=
              run_preserves_outside restP [] t w (hr_not_rest w (by simp))
            simp only [step, run, writeBit_self, writeBit_ne _ hc0w, writeBit_ne _ hrw, hc0_eq, hr_eq, hw_eq]
          · have hstep_out : ∀ q : State, (run step [] q).basis u = q.basis u := fun q => by
              simp [step, run, writeBit_ne _ hu]
            change (run restP [] (run step [] t)).basis u = (run step [] (run restP [] t)).basis u
            rw [hstep_out]
            by_cases hmem : u ∈ wires restP
            · exact hag.2 u hmem
            · rw [run_preserves_outside restP [] _ u hmem, run_preserves_outside restP [] t u hmem, hstep_out]
      have hcons : row0InitLoop c0 (r :: rs) (w :: ws) = step ++ restP := rfl
      rw [hcons, hstep_comm (run (step ++ restP) m1 s) m2]
      rw [run_append, run_append]
      have hmt : measurementCount step = 0 := rfl
      rw [hmt, List.take_zero, List.drop_zero]
      have hcancel_rest := ih ws (by simpa using hlen) hnd_next (run step [] s) m1 (m2.take (measurementCount restP))
      change run step (m2.drop (measurementCount restP))
        (run restP (m2.take (measurementCount restP)) (run restP m1 (run step [] s))) = s
      rw [hcancel_rest]
      apply state_ext
      · rfl
      · intro u
        by_cases hu : u = w
        · subst hu
          simp only [step, run, writeBit_self, writeBit_ne _ hc0w, writeBit_ne _ hrw]
          cases s.basis r <;> cases s.basis c0 <;> cases s.basis u <;> rfl
        · simp [step, run, writeBit_ne _ hu]

/-! ### `row0AndChain` and `row0ClearMeasAcc` -/

def AndCarryState (k : Bool) : List Wire → Wire → BasisState → BasisState → Prop
  | [rj], rLast, b0, b1 =>
      b1 rj = (b0 rj ^^ k) ∧ b1 rLast = (k && b0 rj)
  | rj :: r' :: rs, rLast, b0, b1 =>
      b1 rj = (b0 rj ^^ k) ∧ AndCarryState (k && b0 rj) (r' :: rs) rLast b0 b1
  | [], _, _, _ => True

theorem row0AndChain_counts (kin : Wire) (rowMid : List Wire) (rLast : Wire) (cs : List Wire)
    (hne : rowMid ≠ []) (hcs : rowMid.length - 1 ≤ cs.length) :
    progCounts (row0AndChain kin rowMid rLast cs) =
      ⟨rowMid.length, rowMid.length - 1, 4 * rowMid.length - 2⟩ := by
  induction rowMid generalizing kin cs with
  | nil => exact absurd rfl hne
  | cons rj rs ih =>
    cases rs with
    | nil => rfl
    | cons r' rs' =>
      cases cs with
      | nil => simp at hcs
      | cons co cs' =>
        have h := ih co cs' (List.cons_ne_nil _ _) (by simp at hcs ⊢; omega)
        have h1 : progCounts [.CCX kin rj co] = ⟨1, 0, 1⟩ := rfl
        have h2 : progCounts [.measureX co [] [.CZ kin rj], .CX kin rj] = ⟨0, 1, 3⟩ := rfl
        simp only [row0AndChain, progCounts_append, h, h1, h2]
        simp only [Counts.add, List.length_cons]
        congr 1 <;> omega

theorem row0AndChain_wires (kin : Wire) (rowMid : List Wire) (rLast : Wire) (cs : List Wire) :
    wires (row0AndChain kin rowMid rLast cs) ⊆ (kin :: (rowMid ++ [rLast] ++ cs)).toFinset := by
  induction rowMid generalizing kin cs with
  | nil => simp [row0AndChain, wires]
  | cons rj rs ih =>
    cases rs with
    | nil =>
      intro w hw
      simp [row0AndChain, wires, Instr.wires] at hw
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append, List.mem_singleton]
      rcases hw with rfl | rfl | rfl <;> tauto
    | cons r' rs' =>
      cases cs with
      | nil => simp [row0AndChain, wires]
      | cons co cs' =>
        intro w hw
        simp only [row0AndChain, wires_append, Finset.mem_union] at hw
        rcases hw with (h1 | h2) | h3
        · simp [wires, Instr.wires] at h1
          simp only [List.mem_toFinset, List.mem_cons, List.mem_append, List.mem_singleton]
          rcases h1 with rfl | rfl | rfl <;> tauto
        · have hm := ih co cs' h2
          simp only [List.mem_toFinset, List.mem_cons, List.mem_append, List.mem_singleton] at hm ⊢
          tauto
        · simp [wires, Instr.wires, correctionWires] at h3
          simp only [List.mem_toFinset, List.mem_cons, List.mem_append, List.mem_singleton]
          rcases h3 with rfl | rfl | rfl <;> tauto

theorem row0AndChain_physical (kin : Wire) (rowMid : List Wire) (rLast : Wire) (cs : List Wire)
    (hnd : (kin :: (rowMid ++ [rLast] ++ cs)).Nodup) :
    GatePhysical (row0AndChain kin rowMid rLast cs) := by
  induction rowMid generalizing kin cs with
  | nil => exact gatePhysical_nil
  | cons rj rs ih =>
    cases rs with
    | nil =>
      have hsub3 : [kin, rj, rLast].Sublist (kin :: ([rj] ++ [rLast] ++ cs)) := by
        simp only [List.cons_append, List.nil_append, List.append_assoc]
        exact List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.nil_sublist _)))
      obtain ⟨hkr, hkl, hrl⟩ := nodup3 (hsub3.nodup hnd)
      exact gatePhysical_cons ⟨hkr, hkl, hrl⟩ (gatePhysical_cons hkr gatePhysical_nil)
    | cons r' rs' =>
      cases cs with
      | nil => exact gatePhysical_nil
      | cons co cs' =>
        have hsub3 : [kin, rj, co].Sublist (kin :: ((rj :: r' :: rs') ++ [rLast] ++ (co :: cs'))) := by
          simp only [List.cons_append, List.append_assoc]
          exact List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.cons _
            (List.sublist_append_of_sublist_right (List.Sublist.cons _
              (List.Sublist.cons₂ _ (List.nil_sublist _))))))
        obtain ⟨hkr, hkco, hrco⟩ := nodup3 (hsub3.nodup hnd)
        have hnd_next : (co :: ((r' :: rs') ++ [rLast] ++ cs')).Nodup := by
          have hperm : List.Perm (co :: ((r' :: rs') ++ [rLast] ++ cs'))
              ((r' :: rs') ++ [rLast] ++ (co :: cs')) := List.perm_middle.symm
          have hsub : ((r' :: rs') ++ [rLast] ++ (co :: cs')).Sublist
              (kin :: ((rj :: r' :: rs') ++ [rLast] ++ (co :: cs'))) :=
            List.Sublist.cons _ (((List.sublist_cons_self rj _).append (List.Sublist.refl _)).append
              (List.Sublist.refl _))
          exact hperm.nodup_iff.mpr (hsub.nodup hnd)
        exact gatePhysical_append
          (gatePhysical_append (gatePhysical_cons ⟨hkr, hkco, hrco⟩ gatePhysical_nil)
            (ih co cs' hnd_next))
          (gatePhysical_cons ⟨(fun _ h => nomatch h), (fun c hc => by
            simp only [List.mem_singleton] at hc; subst hc; exact hkr)⟩
            (gatePhysical_cons hkr gatePhysical_nil))

theorem row0AndChain_spec (kin : Wire) (rowMid : List Wire) (rLast : Wire) (cs : List Wire)
    (hne : rowMid ≠ []) (hcs : rowMid.length - 1 ≤ cs.length)
    (hnd : (kin :: (rowMid ++ [rLast] ++ cs)).Nodup)
    (s : State) (m : List Bool) (hcs0 : AllZero cs s.basis) (hlast0 : s.basis rLast = false) :
    let out := run (row0AndChain kin rowMid rLast cs) m s
    out.phase = s.phase ∧
    regValue rowMid out.basis + 2 ^ rowMid.length * b2n (out.basis rLast) =
      regValue rowMid s.basis + b2n (s.basis kin) ∧
    AndCarryState (s.basis kin) rowMid rLast s.basis out.basis ∧
    (∀ w, w ∉ rowMid ++ [rLast] → out.basis w = s.basis w) := by
  induction rowMid generalizing kin cs s m with
  | nil => exact absurd rfl hne
  | cons rj rs ih =>
    cases rs with
    | nil =>
      have hsub3 : [kin, rj, rLast].Sublist (kin :: ([rj] ++ [rLast] ++ cs)) := by
        simp only [List.cons_append, List.nil_append, List.append_assoc]
        exact List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.nil_sublist _)))
      obtain ⟨hkr, hkl, hrl⟩ := nodup3 (hsub3.nodup hnd)
      simp only [row0AndChain, run, regValue_cons, regValue_nil, List.length_singleton, pow_one,
        Nat.mul_zero, Nat.add_zero, AndCarryState]
      refine ⟨trivial, ?_, ⟨?_, ?_⟩, ?_⟩
      · simp only [writeBit_self, writeBit_ne _ hrl, writeBit_ne _ hrl.symm,
          writeBit_ne _ hkl, writeBit_ne _ hkr, hlast0]
        cases s.basis kin <;> cases s.basis rj <;> decide
      · simp only [writeBit_self, writeBit_ne _ hrl, writeBit_ne _ hkl]
      · simp only [writeBit_ne _ hrl.symm, writeBit_self, hlast0, Bool.false_xor]
      · intro w hw
        simp only [List.mem_append, List.mem_singleton, not_or] at hw
        rw [writeBit_ne _ hw.1, writeBit_ne _ hw.2]
    | cons r' rs' =>
      cases cs with
      | nil => simp at hcs
      | cons co cs' =>
        have hsub3 : [kin, rj, co].Sublist (kin :: ((rj :: r' :: rs') ++ [rLast] ++ (co :: cs'))) := by
          simp only [List.cons_append, List.append_assoc]
          exact List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.cons _
            (List.sublist_append_of_sublist_right (List.Sublist.cons _
              (List.Sublist.cons₂ _ (List.nil_sublist _))))))
        obtain ⟨hkr, hkco, hrco⟩ := nodup3 (hsub3.nodup hnd)
        have hnd_next : (co :: ((r' :: rs') ++ [rLast] ++ cs')).Nodup := by
          have hperm : List.Perm (co :: ((r' :: rs') ++ [rLast] ++ cs'))
              ((r' :: rs') ++ [rLast] ++ (co :: cs')) := List.perm_middle.symm
          have hsub : ((r' :: rs') ++ [rLast] ++ (co :: cs')).Sublist
              (kin :: ((rj :: r' :: rs') ++ [rLast] ++ (co :: cs'))) :=
            List.Sublist.cons _ (((List.sublist_cons_self rj _).append (List.Sublist.refl _)).append
              (List.Sublist.refl _))
          exact hperm.nodup_iff.mpr (hsub.nodup hnd)
        have hco_not_rest : co ∉ (r' :: rs') ++ [rLast] ++ cs' := (List.nodup_cons.mp hnd_next).1
        have hkin_not_rest : kin ∉ (r' :: rs') ++ [rLast] := by
          have h := (List.nodup_cons.mp hnd).1
          intro hm; apply h; simp only [List.mem_append, List.mem_cons] at hm ⊢; tauto
        have hrj_not_rest : rj ∉ (r' :: rs') ++ [rLast] := by
          have h := (List.nodup_cons.mp (List.nodup_cons.mp (by simpa only [List.cons_append, List.append_assoc] using hnd)).2).1
          intro hm; apply h; simp only [List.mem_append, List.mem_cons] at hm ⊢; tauto
        have hco0 : s.basis co = false := hcs0 co List.mem_cons_self
        set s1 := run [.CCX kin rj co] [] s
        have hs1_co : s1.basis co = (s.basis kin && s.basis rj) := by
          simp [s1, run, writeBit_self, hco0]
        have hs1_out : ∀ w, w ≠ co → s1.basis w = s.basis w := by
          intro w hw; simp [s1, run, writeBit_ne _ hw]
        have hs1_cs'0 : AllZero cs' s1.basis := fun w hw => by
          rw [hs1_out w (fun he => hco_not_rest (by rw [← he]; simp [hw]))]
          exact hcs0 w (List.mem_cons_of_mem _ hw)
        have hs1_last0 : s1.basis rLast = false := by
          rw [hs1_out rLast (fun he => hco_not_rest (by rw [← he]; simp))]; exact hlast0
        set mid := row0AndChain co (r' :: rs') rLast cs'
        set bwd : Program := [.measureX co [] [.CZ kin rj], .CX kin rj]
        have hsplit : run (row0AndChain kin (rj :: r' :: rs') rLast (co :: cs')) m s =
            run bwd (m.drop (measurementCount mid)) (run mid (m.take (measurementCount mid)) s1) := by
          simp only [row0AndChain, List.append_assoc, run_append]
          have hm0 : measurementCount [.CCX kin rj co] = 0 := rfl
          rw [hm0, List.take_zero, List.drop_zero]
        rw [hsplit]
        set m1 := m.take (measurementCount mid)
        set m2 := m.drop (measurementCount mid)
        set s2 := run mid m1 s1
        obtain ⟨hp2, hval2, hbits2, hout2⟩ :=
          ih co cs' (List.cons_ne_nil _ _) (by simp at hcs ⊢; omega) hnd_next s1 m1 hs1_cs'0 hs1_last0
        have hp2' : s2.phase = s.phase := hp2
        have hs2_co : s2.basis co = (s.basis kin && s.basis rj) := by
          rw [hout2 co (fun hm => hco_not_rest (List.mem_append_left cs' hm)), hs1_co]
        have hs2_kin : s2.basis kin = s.basis kin := by
          rw [hout2 kin hkin_not_rest, hs1_out kin hkco]
        have hs2_rj : s2.basis rj = s.basis rj := by
          rw [hout2 rj hrj_not_rest, hs1_out rj hrco]
        have hs3_ph : (run bwd m2 s2).phase = s.phase := by
          simp only [bwd, run, measureAndCorrect, correct]
          cases hm : m2.headD false
          · simp only [Bool.false_eq_true, ↓reduceIte, correct, Bool.false_and, Bool.xor_false, hp2']
          · simp only [↓reduceIte, correct, writeBit_ne _ hkco, writeBit_ne _ hrco,
              hs2_co, hs2_kin, hs2_rj, hp2']
            cases s.phase <;> cases s.basis kin <;> cases s.basis rj <;> rfl
        have hs3_rj : (run bwd m2 s2).basis rj = (s.basis rj ^^ s.basis kin) := by
          simp only [bwd, run, measureAndCorrect, correct_basis, writeBit_self,
            writeBit_ne _ hkco, writeBit_ne _ hrco, hs2_kin, hs2_rj]
        have hs3_co : (run bwd m2 s2).basis co = false := by
          simp only [bwd, run, measureAndCorrect, correct_basis, writeBit_ne _ hrco.symm, writeBit_self]
        have hs3_out : ∀ w, w ≠ rj → w ≠ co → (run bwd m2 s2).basis w = s2.basis w := by
          intro w h1 h2
          simp only [bwd, run, measureAndCorrect, correct_basis, writeBit_ne _ h1, writeBit_ne _ h2]
        have hreg_s1 : regValue (r' :: rs') s1.basis = regValue (r' :: rs') s.basis :=
          regValue_congr (r' :: rs') _ _ (fun w hw => hs1_out w (fun he => hco_not_rest (by rw [← he]; simp only [List.mem_append]; tauto)))
        have hreg_s3 : regValue (r' :: rs') (run bwd m2 s2).basis = regValue (r' :: rs') s2.basis :=
          regValue_congr (r' :: rs') _ _ (fun w hw => hs3_out w
            (fun he => hrj_not_rest (by rw [← he]; simp only [List.mem_append]; left; exact hw))
            (fun he => hco_not_rest (by rw [← he]; simp only [List.mem_append]; tauto)))
        have hlast_s3 : (run bwd m2 s2).basis rLast = s2.basis rLast :=
          hs3_out rLast (fun he => hrj_not_rest (by rw [← he]; simp))
            (fun he => hco_not_rest (by rw [← he]; simp))
        refine ⟨hs3_ph, ?_, ?_, ?_⟩
        · rw [hreg_s1, hs1_co] at hval2
          have hval2' : regValue (r' :: rs') s2.basis + 2 ^ (r' :: rs').length * b2n (s2.basis rLast) =
              regValue (r' :: rs') s.basis + b2n (s.basis kin && s.basis rj) := hval2
          change b2n ((run bwd m2 s2).basis rj) + 2 * regValue (r' :: rs') (run bwd m2 s2).basis +
              2 ^ (rj :: r' :: rs').length * b2n ((run bwd m2 s2).basis rLast) =
            (b2n (s.basis rj) + 2 * regValue (r' :: rs') s.basis) + b2n (s.basis kin)
          rw [hs3_rj, hreg_s3, hlast_s3]
          have hpow : 2 ^ (rj :: r' :: rs').length * b2n (s2.basis rLast) =
              2 * (2 ^ (r' :: rs').length * b2n (s2.basis rLast)) := by
            simp only [List.length_cons, pow_succ]; ring
          rw [hpow]
          have hbit : b2n (s.basis rj ^^ s.basis kin) + 2 * b2n (s.basis kin && s.basis rj) =
              b2n (s.basis rj) + b2n (s.basis kin) := by
            cases s.basis rj <;> cases s.basis kin <;> decide
          omega
        · refine ⟨hs3_rj, ?_⟩
          rw [hs1_co] at hbits2
          have htransfer : ∀ (l : List Wire) (k : Bool),
              (∀ w ∈ l, w ≠ rj ∧ w ≠ co) →
              AndCarryState k l rLast s1.basis s2.basis →
              AndCarryState k l rLast s.basis (run bwd m2 s2).basis := by
            intro l
            induction l with
            | nil => intro _ _ _; trivial
            | cons x xs' ihl =>
              intro k hne' hst
              cases xs' with
              | nil =>
                simp only [AndCarryState] at hst ⊢
                have hx := hne' x List.mem_cons_self
                exact ⟨by rw [hs3_out x hx.1 hx.2, hst.1, hs1_out x hx.2],
                       by rw [hlast_s3, hst.2, hs1_out x hx.2]⟩
              | cons x' xs'' =>
                simp only [AndCarryState] at hst ⊢
                have hx := hne' x List.mem_cons_self
                refine ⟨by rw [hs3_out x hx.1 hx.2, hst.1, hs1_out x hx.2], ?_⟩
                rw [← hs1_out x hx.2]
                exact ihl (k && s1.basis x) (fun w hw => hne' w (List.mem_cons_of_mem _ hw)) hst.2
          exact htransfer (r' :: rs') (s.basis kin && s.basis rj) (fun w hw =>
            ⟨fun he => hrj_not_rest (by rw [← he]; simp only [List.mem_append]; left; exact hw),
             fun he => hco_not_rest (by rw [← he]; simp only [List.mem_append]; tauto)⟩) hbits2
        · intro w hw
          simp only [List.mem_append, List.mem_cons, List.mem_singleton, not_or] at hw
          rcases hw with ⟨⟨hwrj, hwrs⟩, hwlast⟩
          by_cases hwco : w = co
          · subst hwco; exact hs3_co.trans hco0.symm
          · rw [hs3_out w hwrj hwco, hout2 w (by simp [hwrs, hwlast]), hs1_out w hwco]

theorem row0ClearMeasAcc_eq_append (c0 : Wire) (rs ws wns : List Wire) (acc : Program) :
    row0ClearMeasAcc c0 rs ws wns acc = row0ClearMeasAcc c0 rs ws wns [] ++ acc := by
  induction rs generalizing ws wns acc with
  | nil => simp [row0ClearMeasAcc]
  | cons r rs ih =>
    cases ws with
    | nil => simp [row0ClearMeasAcc]
    | cons w ws =>
      cases wns with
      | nil => simp [row0ClearMeasAcc]
      | cons wn wns =>
        simp only [row0ClearMeasAcc]
        rw [ih ws wns (_ :: acc), ih ws wns [_]]
        simp only [List.append_assoc, List.cons_append, List.nil_append]

theorem row0ClearMeasAcc_counts (c0 : Wire) (rs ws wns : List Wire)
    (h1 : rs.length = ws.length) (h2 : ws.length = wns.length) :
    progCounts (row0ClearMeasAcc c0 rs ws wns []) = ⟨0, rs.length, 4 * rs.length⟩ := by
  induction rs generalizing ws wns with
  | nil =>
    cases ws <;> cases wns <;> simp at h1 h2 ⊢; rfl
  | cons r rs ih =>
    cases ws with
    | nil => simp at h1
    | cons w ws =>
      cases wns with
      | nil => simp at h2
      | cons wn wns =>
        rw [row0ClearMeasAcc, row0ClearMeasAcc_eq_append, progCounts_append,
          ih ws wns (by simpa using h1) (by simpa using h2)]
        have hstep : progCounts [.measureX wn [] [.Z w, .CZ w r, .CZ w c0]] = ⟨0, 1, 4⟩ := rfl
        rw [hstep]
        simp only [Counts.add, List.length_cons]
        congr 1

theorem row0ClearMeasAcc_wires (c0 : Wire) (rs ws wns : List Wire) :
    wires (row0ClearMeasAcc c0 rs ws wns []) ⊆ (c0 :: (rs ++ ws ++ wns)).toFinset := by
  induction rs generalizing ws wns with
  | nil => simp [row0ClearMeasAcc, wires]
  | cons r rs ih =>
    cases ws with
    | nil => simp [row0ClearMeasAcc, wires]
    | cons w ws =>
      cases wns with
      | nil => simp [row0ClearMeasAcc, wires]
      | cons wn wns =>
        intro u hu
        rw [row0ClearMeasAcc, row0ClearMeasAcc_eq_append, wires_append, Finset.mem_union] at hu
        rcases hu with h1 | h2
        · have hm := ih ws wns h1
          simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢
          tauto
        · simp [wires, Instr.wires, correctionWires] at h2
          simp only [List.mem_toFinset, List.mem_cons, List.mem_append]
          rcases h2 with rfl | rfl | rfl | rfl <;> tauto

theorem row0ClearMeasAcc_physical (c0 : Wire) (rs : List Wire) (wFirst : Wire)
    (wsMid : List Wire) (rLast : Wire)
    (hnd : (c0 :: (rs ++ (wFirst :: wsMid) ++ [rLast])).Nodup) :
    GatePhysical (row0ClearMeasAcc c0 rs (wFirst :: wsMid) (wsMid ++ [rLast]) []) := by
  induction rs generalizing wFirst wsMid with
  | nil => exact gatePhysical_nil
  | cons r rs ih =>
    cases wsMid with
    | nil =>
      have hsub3 : [c0, r, wFirst].Sublist (c0 :: ((r :: rs) ++ [wFirst] ++ [rLast])) := by
        simp only [List.cons_append, List.append_assoc]
        exact List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.sublist_append_of_sublist_right
          (List.Sublist.cons₂ _ (List.nil_sublist _))))
      obtain ⟨_, hc0w, hrw⟩ := nodup3 (hsub3.nodup hnd)
      simp only [row0ClearMeasAcc, List.nil_append]
      exact gatePhysical_cons ⟨(fun _ h => nomatch h), (fun c hc => by
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl
        · exact trivial
        · exact hrw.symm
        · exact hc0w.symm)⟩ gatePhysical_nil
    | cons w2 wsMid' =>
      have hsub3 : [c0, r, wFirst].Sublist (c0 :: ((r :: rs) ++ (wFirst :: w2 :: wsMid') ++ [rLast])) := by
        simp only [List.cons_append, List.append_assoc]
        exact List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.sublist_append_of_sublist_right
          (List.Sublist.cons₂ _ (List.nil_sublist _))))
      obtain ⟨_, hc0w, hrw⟩ := nodup3 (hsub3.nodup hnd)
      have hnd_next : (c0 :: (rs ++ (w2 :: wsMid') ++ [rLast])).Nodup :=
        (List.Sublist.cons₂ _ (((List.sublist_cons_self r rs).append
          (List.sublist_cons_self wFirst (w2 :: wsMid'))).append (List.Sublist.refl [rLast]))).nodup hnd
      simp only [List.cons_append, row0ClearMeasAcc]
      rw [row0ClearMeasAcc_eq_append]
      exact gatePhysical_append (ih w2 wsMid' hnd_next)
        (gatePhysical_cons ⟨(fun _ h => nomatch h), (fun c hc => by
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl | rfl
          · exact trivial
          · exact hrw.symm
          · exact hc0w.symm)⟩ gatePhysical_nil)

def CarryLink (c0 : Wire) : List Wire → List Wire → List Wire → BasisState → Prop
  | r :: rs, w :: ws, wn :: wns, b =>
      b wn = (b w && (b r ^^ true ^^ b c0)) ∧ CarryLink c0 rs ws wns b
  | [], [], [], _ => True
  | _, _, _, _ => False

theorem row0ClearMeasAcc_spec (c0 : Wire) (rs : List Wire) (wFirst : Wire)
    (wsMid : List Wire) (rLast : Wire)
    (hlen : rs.length = wsMid.length + 1)
    (hnd : (c0 :: (rs ++ (wFirst :: wsMid) ++ [rLast])).Nodup)
    (s : State) (m : List Bool)
    (hlink : CarryLink c0 rs (wFirst :: wsMid) (wsMid ++ [rLast]) s.basis) :
    let out := run (row0ClearMeasAcc c0 rs (wFirst :: wsMid) (wsMid ++ [rLast]) []) m s
    out.phase = s.phase ∧
    AllZero (wsMid ++ [rLast]) out.basis ∧
    (∀ u, u ∉ wsMid ++ [rLast] → out.basis u = s.basis u) := by
  induction rs generalizing wFirst wsMid s m with
  | nil => simp at hlen
  | cons r rs ih =>
    cases wsMid with
    | nil =>
      cases rs with
      | cons _ _ => simp at hlen
      | nil =>
        have hsub4 : [c0, r, wFirst, rLast].Sublist (c0 :: ([r] ++ [wFirst] ++ [rLast])) := by
          simp only [List.cons_append, List.nil_append]; exact List.Sublist.refl _
        obtain ⟨⟨_, _, hc0l⟩, ⟨_, hrl⟩, hwl⟩ := nodup4 (hsub4.nodup hnd)
        simp only [List.nil_append, CarryLink] at hlink
        simp only [List.nil_append, row0ClearMeasAcc]
        refine ⟨?_, ?_, ?_⟩
        · simp only [run, measureAndCorrect, correct]
          cases hm : m.headD false
          · simp only [Bool.false_eq_true, ↓reduceIte, correct, Bool.false_and, Bool.xor_false]
          · simp only [↓reduceIte, correct, writeBit_ne _ hwl, writeBit_ne _ hrl, writeBit_ne _ hc0l, hlink.1]
            cases s.phase <;> cases s.basis wFirst <;> cases s.basis r <;> cases s.basis c0 <;> rfl
        · intro u hu
          simp only [List.mem_singleton] at hu; subst hu
          simp [run, measureAndCorrect, correct_basis, writeBit_self]
        · intro u hu
          simp only [List.mem_singleton] at hu
          simp [run, measureAndCorrect, correct_basis, writeBit_ne _ hu]
    | cons w2 wsMid' =>
      have hsub4 : [c0, r, wFirst, w2].Sublist (c0 :: ((r :: rs) ++ (wFirst :: w2 :: wsMid') ++ [rLast])) := by
        simp only [List.cons_append, List.append_assoc]
        exact List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.sublist_append_of_sublist_right
          (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.nil_sublist _)))))
      obtain ⟨⟨_, _, hc0w2⟩, ⟨_, hrw2⟩, hw1w2⟩ := nodup4 (hsub4.nodup hnd)
      have hnd_next : (c0 :: (rs ++ (w2 :: wsMid') ++ [rLast])).Nodup :=
        (List.Sublist.cons₂ _ (((List.sublist_cons_self r rs).append
          (List.sublist_cons_self wFirst (w2 :: wsMid'))).append (List.Sublist.refl [rLast]))).nodup hnd
      have hw1_not : wFirst ∉ wsMid' ++ [rLast] := by
        have hsub : (wFirst :: wsMid' ++ [rLast]).Sublist (c0 :: ((r :: rs) ++ (wFirst :: w2 :: wsMid') ++ [rLast])) := by
          simp only [List.cons_append, List.append_assoc]
          exact List.Sublist.cons _ (List.Sublist.cons _ (List.sublist_append_of_sublist_right
            (List.Sublist.cons₂ _ (List.Sublist.cons _ (List.Sublist.refl _)))))
        exact (List.nodup_cons.mp (hsub.nodup hnd)).1
      have hr_not : r ∉ wsMid' ++ [rLast] := by
        have hsub : (r :: (wsMid' ++ [rLast])).Sublist (c0 :: ((r :: rs) ++ (wFirst :: w2 :: wsMid') ++ [rLast])) := by
          simp only [List.cons_append, List.append_assoc]
          exact List.Sublist.cons _ (List.Sublist.cons₂ _ (List.sublist_append_of_sublist_right
            (List.Sublist.cons _ (List.Sublist.cons _ (List.Sublist.refl _)))))
        exact (List.nodup_cons.mp (hsub.nodup hnd)).1
      have hc0_not : c0 ∉ wsMid' ++ [rLast] := by
        have h := (List.nodup_cons.mp hnd).1
        intro hm; apply h; simp only [List.mem_append, List.mem_cons] at hm ⊢; tauto
      have hw2_not : w2 ∉ wsMid' ++ [rLast] := by
        have hsub : (w2 :: (wsMid' ++ [rLast])).Sublist (c0 :: ((r :: rs) ++ (wFirst :: w2 :: wsMid') ++ [rLast])) := by
          simp only [List.cons_append, List.append_assoc]
          exact List.Sublist.cons _ (List.Sublist.cons _ (List.sublist_append_of_sublist_right
            (List.Sublist.cons _ (List.Sublist.cons₂ _ (List.Sublist.refl _)))))
        exact (List.nodup_cons.mp (hsub.nodup hnd)).1
      simp only [List.cons_append, CarryLink] at hlink
      simp only [List.cons_append, row0ClearMeasAcc]
      rw [row0ClearMeasAcc_eq_append, run_append]
      set pRec := row0ClearMeasAcc c0 rs (w2 :: wsMid') (wsMid' ++ [rLast]) []
      set s1 := run pRec (m.take (measurementCount pRec)) s
      obtain ⟨hp1, hz1, hout1⟩ := ih w2 wsMid' (by simp at hlen ⊢; omega) hnd_next s _ hlink.2
      have hp1' : s1.phase = s.phase := hp1
      have hs1_w2 : s1.basis w2 = (s.basis wFirst && (s.basis r ^^ true ^^ s.basis c0)) :=
        (hout1 w2 hw2_not).trans hlink.1
      have hs1_w1 : s1.basis wFirst = s.basis wFirst := hout1 wFirst hw1_not
      have hs1_r : s1.basis r = s.basis r := hout1 r hr_not
      have hs1_c0 : s1.basis c0 = s.basis c0 := hout1 c0 hc0_not
      refine ⟨?_, ?_, ?_⟩
      · simp only [run, measureAndCorrect, correct]
        cases hm : (m.drop (measurementCount pRec)).headD false
        · simp only [Bool.false_eq_true, ↓reduceIte, correct, Bool.false_and, Bool.xor_false, hp1']
        · simp only [↓reduceIte, correct, writeBit_ne _ hw1w2, writeBit_ne _ hrw2,
            writeBit_ne _ hc0w2, hs1_w2, hs1_w1, hs1_r, hs1_c0, hp1']
          cases s.phase <;> cases s.basis wFirst <;> cases s.basis r <;> cases s.basis c0 <;> rfl
      · intro u hu
        simp only [List.mem_cons] at hu
        rcases hu with rfl | hrest
        · simp [run, measureAndCorrect, correct_basis, writeBit_self]
        · have huw2 : u ≠ w2 := fun he => hw2_not (he ▸ hrest)
          simp only [run, measureAndCorrect, correct_basis, writeBit_ne _ huw2]
          exact hz1 u hrest
      · intro u hu
        simp only [List.mem_cons, not_or] at hu
        simp only [run, measureAndCorrect, correct_basis, writeBit_ne _ hu.1]
        exact hout1 u hu.2

def prawRow0Make (c0 : Wire) (rest0 row0Lo : List Wire) (rLast : Wire) (cs0 : List Wire) : Program :=
  row0InitLoop c0 rest0 row0Lo ++
  row0AndChain (row0Lo.headD 0) row0Lo.tail rLast cs0 ++
  [.X (row0Lo.headD 0)]

def prawRow0Clear (c0 : Wire) (rest0 row0Lo : List Wire) (rLast : Wire) : Program :=
  [.X (row0Lo.headD 0)] ++
  row0InitLoop c0 rest0 row0Lo ++
  row0ClearMeasAcc c0 rest0.tail row0Lo.tail (row0Lo.tail.tail ++ [rLast]) [] ++
  [.CX (rest0.headD 0) (row0Lo.tail.headD 0), .X (row0Lo.tail.headD 0), .CX c0 (row0Lo.tail.headD 0)]

theorem prawRow0Make_counts (c0 : Wire) (rest0 row0Lo : List Wire) (rLast : Wire) (cs0 : List Wire)
    (hlen : rest0.length = row0Lo.length) (hge : 2 ≤ rest0.length)
    (hcs : rest0.length - 2 ≤ cs0.length) :
    progCounts (prawRow0Make c0 rest0 row0Lo rLast cs0) =
      ⟨rest0.length - 1, rest0.length - 2, 7 * rest0.length - 5⟩ := by
  cases row0Lo with
  | nil => simp only [List.length_nil] at hlen; omega
  | cons w0 rowMid =>
    have hne : rowMid ≠ [] := by intro h; subst h; simp only [List.length_singleton] at hlen; omega
    have h1 := row0InitLoop_counts c0 rest0 (w0 :: rowMid) hlen
    have h2 := row0AndChain_counts w0 rowMid rLast cs0 hne (by simp at hlen; omega)
    have h3 : progCounts [.X w0] = ⟨0, 0, 1⟩ := rfl
    rw [prawRow0Make, progCounts_append, progCounts_append, h1]
    simp only [List.headD_cons, List.tail_cons, h2, h3, Counts.add, List.length_cons] at hlen ⊢
    congr 1 <;> omega

theorem prawRow0Clear_counts (c0 : Wire) (rest0 row0Lo : List Wire) (rLast : Wire)
    (hlen : rest0.length = row0Lo.length) (hge : 2 ≤ rest0.length) :
    progCounts (prawRow0Clear c0 rest0 row0Lo rLast) =
      ⟨0, rest0.length - 1, 7 * rest0.length⟩ := by
  cases rest0 with
  | nil => simp at hge
  | cons r0 rs =>
    cases row0Lo with
    | nil => simp at hlen
    | cons w0 rowMid =>
      cases rowMid with
      | nil => simp only [List.length_cons, List.length_nil] at hlen hge; omega
      | cons w1 wsMid =>
        have h1 := row0InitLoop_counts c0 (r0 :: rs) (w0 :: w1 :: wsMid) hlen
        have h2 := row0ClearMeasAcc_counts c0 rs (w1 :: wsMid) (wsMid ++ [rLast])
          (by simp at hlen ⊢; omega) (by simp)
        have h0 : progCounts [.X w0] = ⟨0, 0, 1⟩ := rfl
        have h3 : progCounts [.CX r0 w1, .X w1, .CX c0 w1] = ⟨0, 0, 3⟩ := rfl
        rw [prawRow0Clear, progCounts_append, progCounts_append, progCounts_append]
        simp only [List.headD_cons, List.tail_cons, h0, h1, h2, h3, Counts.add, List.length_cons] at hlen ⊢
        congr 1 <;> omega

theorem prawRow0Make_wires (c0 : Wire) (rest0 row0Lo : List Wire) (rLast : Wire) (cs0 : List Wire)
    (hge : 2 ≤ row0Lo.length) :
    wires (prawRow0Make c0 rest0 row0Lo rLast cs0) ⊆
      (c0 :: (rest0 ++ row0Lo ++ [rLast] ++ cs0)).toFinset := by
  cases row0Lo with
  | nil => simp at hge
  | cons w0 rowMid =>
    intro u hu
    simp only [prawRow0Make, List.headD_cons, List.tail_cons, wires_append, Finset.mem_union] at hu
    rcases hu with (h1 | h2) | h3
    · have hm := row0InitLoop_wires c0 rest0 (w0 :: rowMid) h1
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢; tauto
    · have hm := row0AndChain_wires w0 rowMid rLast cs0 h2
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append, List.mem_singleton] at hm ⊢; tauto
    · simp [wires, Instr.wires] at h3; subst h3
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append]; tauto

theorem prawRow0Clear_wires (c0 : Wire) (rest0 row0Lo : List Wire) (rLast : Wire)
    (hge1 : 2 ≤ rest0.length) (hge2 : 2 ≤ row0Lo.length) :
    wires (prawRow0Clear c0 rest0 row0Lo rLast) ⊆
      (c0 :: (rest0 ++ row0Lo ++ [rLast])).toFinset := by
  cases rest0 with
  | nil => simp at hge1
  | cons r0 rs =>
    cases row0Lo with
    | nil => simp at hge2
    | cons w0 rowMid =>
      cases rowMid with
      | nil => simp at hge2
      | cons w1 wsMid =>
        intro u hu
        simp only [prawRow0Clear, List.headD_cons, List.tail_cons, wires_append, Finset.mem_union] at hu
        rcases hu with ((h0 | h1) | h2) | h3
        · simp [wires, Instr.wires] at h0; subst h0
          simp only [List.mem_toFinset, List.mem_cons, List.mem_append]; tauto
        · have hm := row0InitLoop_wires c0 (r0 :: rs) (w0 :: w1 :: wsMid) h1
          simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢; tauto
        · have hm := row0ClearMeasAcc_wires c0 rs (w1 :: wsMid) (wsMid ++ [rLast]) h2
          simp only [List.mem_toFinset, List.mem_cons, List.mem_append, List.mem_singleton] at hm ⊢; tauto
        · simp [wires, Instr.wires] at h3
          simp only [List.mem_toFinset, List.mem_cons, List.mem_append]
          rcases h3 with rfl | rfl | rfl <;> tauto

theorem prawRow0Make_physical (c0 : Wire) (rest0 row0Lo : List Wire) (rLast : Wire) (cs0 : List Wire)
    (hge : 2 ≤ row0Lo.length)
    (hnd : (c0 :: (rest0 ++ row0Lo ++ [rLast] ++ cs0)).Nodup) :
    GatePhysical (prawRow0Make c0 rest0 row0Lo rLast cs0) := by
  cases row0Lo with
  | nil => simp at hge
  | cons w0 rowMid =>
    have hnd1 : (c0 :: (rest0 ++ (w0 :: rowMid))).Nodup := by
      have hsub : (c0 :: (rest0 ++ (w0 :: rowMid))).Sublist
          (c0 :: (rest0 ++ (w0 :: rowMid) ++ [rLast] ++ cs0)) :=
        List.Sublist.cons₂ _ ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))
      exact hsub.nodup hnd
    have hnd2 : (w0 :: (rowMid ++ [rLast] ++ cs0)).Nodup := by
      have hsub : (w0 :: (rowMid ++ [rLast] ++ cs0)).Sublist
          (c0 :: (rest0 ++ (w0 :: rowMid) ++ [rLast] ++ cs0)) := by
        simp only [List.cons_append, List.append_assoc]
        exact List.Sublist.cons _ (List.sublist_append_of_sublist_right (List.Sublist.refl _))
      exact hsub.nodup hnd
    simp only [prawRow0Make, List.headD_cons, List.tail_cons]
    exact gatePhysical_append
      (gatePhysical_append (row0InitLoop_physical c0 rest0 (w0 :: rowMid) hnd1)
        (row0AndChain_physical w0 rowMid rLast cs0 hnd2))
      (gatePhysical_cons trivial gatePhysical_nil)

theorem prawRow0Clear_physical (c0 : Wire) (rest0 row0Lo : List Wire) (rLast : Wire)
    (hge1 : 2 ≤ rest0.length) (hge2 : 2 ≤ row0Lo.length)
    (hnd : (c0 :: (rest0 ++ row0Lo ++ [rLast])).Nodup) :
    GatePhysical (prawRow0Clear c0 rest0 row0Lo rLast) := by
  cases rest0 with
  | nil => simp at hge1
  | cons r0 rs =>
    cases row0Lo with
    | nil => simp at hge2
    | cons w0 rowMid =>
      cases rowMid with
      | nil => simp at hge2
      | cons w1 wsMid =>
        have hnd1 : (c0 :: ((r0 :: rs) ++ (w0 :: w1 :: wsMid))).Nodup :=
          (List.Sublist.cons₂ _ (List.sublist_append_left _ _)).nodup hnd
        have hnd2 : (c0 :: (rs ++ (w1 :: wsMid) ++ [rLast])).Nodup :=
          (List.Sublist.cons₂ _ (((List.sublist_cons_self r0 rs).append
            (List.sublist_cons_self w0 (w1 :: wsMid))).append (List.Sublist.refl [rLast]))).nodup hnd
        have hsub3 : [c0, r0, w1].Sublist (c0 :: ((r0 :: rs) ++ (w0 :: w1 :: wsMid) ++ [rLast])) := by
          simp only [List.cons_append, List.append_assoc]
          exact List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.sublist_append_of_sublist_right
            (List.Sublist.cons _ (List.Sublist.cons₂ _ (List.nil_sublist _)))))
        obtain ⟨_, hc0w1, hr0w1⟩ := nodup3 (hsub3.nodup hnd)
        simp only [prawRow0Clear, List.headD_cons, List.tail_cons]
        exact gatePhysical_append
          (gatePhysical_append
            (gatePhysical_append (gatePhysical_cons trivial gatePhysical_nil)
              (row0InitLoop_physical c0 (r0 :: rs) (w0 :: w1 :: wsMid) hnd1))
            (row0ClearMeasAcc_physical c0 rs w1 wsMid rLast hnd2))
          (gatePhysical_cons hr0w1 (gatePhysical_cons trivial (gatePhysical_cons hc0w1 gatePhysical_nil)))

theorem prawRow0_spec (c0 : Wire) (rest0 row0Lo : List Wire) (rLast : Wire) (cs0 : List Wire)
    (hlen : rest0.length = row0Lo.length) (hge : 2 ≤ rest0.length)
    (hcs : rest0.length - 2 ≤ cs0.length)
    (hnd : (c0 :: (rest0 ++ row0Lo ++ [rLast] ++ cs0)).Nodup)
    (s : State) (m : List Bool)
    (hrow0 : AllZero (row0Lo ++ [rLast]) s.basis) (hcs0 : AllZero cs0 s.basis) :
    let out := run (prawRow0Make c0 rest0 row0Lo rLast cs0) m s
    out.phase = s.phase ∧
    regValue (row0Lo ++ [rLast]) out.basis =
      (if s.basis c0 then regValue rest0 s.basis + 1 else 2 ^ rest0.length - regValue rest0 s.basis) ∧
    (∀ u, u ∉ row0Lo ++ [rLast] → out.basis u = s.basis u) := by
  cases row0Lo with
  | nil => simp only [List.length_nil] at hlen; omega
  | cons w0 rowMid =>
    have hne : rowMid ≠ [] := by intro h; subst h; simp only [List.length_singleton] at hlen; omega
    have hnd1 : (c0 :: (rest0 ++ (w0 :: rowMid))).Nodup :=
      (List.Sublist.cons₂ _ ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))).nodup hnd
    have hnd2 : (w0 :: (rowMid ++ [rLast] ++ cs0)).Nodup := by
      have hsub : (w0 :: (rowMid ++ [rLast] ++ cs0)).Sublist
          (c0 :: (rest0 ++ (w0 :: rowMid) ++ [rLast] ++ cs0)) := by
        simp only [List.cons_append, List.append_assoc]
        exact List.Sublist.cons _ (List.sublist_append_of_sublist_right (List.Sublist.refl _))
      exact hsub.nodup hnd
    have hdisj : ∀ u ∈ [rLast] ++ cs0, u ∉ w0 :: rowMid := by
      intro u hu hmem
      have hnd_r : ((w0 :: rowMid) ++ ([rLast] ++ cs0)).Nodup := by
        simpa only [List.cons_append, List.append_assoc] using hnd2
      exact (List.nodup_append.mp hnd_r).2.2 u hmem u hu rfl
    have hm1 : measurementCount (row0InitLoop c0 rest0 (w0 :: rowMid)) = 0 :=
      row0InitLoop_meas c0 rest0 (w0 :: rowMid) hlen
    rw [prawRow0Make, List.headD_cons, List.tail_cons, List.append_assoc, run_append, hm1,
      List.take_zero, List.drop_zero, run_append]
    set s1 := run (row0InitLoop c0 rest0 (w0 :: rowMid)) [] s
    obtain ⟨hp1, hout1, _, hval1⟩ :=
      row0InitLoop_spec c0 rest0 (w0 :: rowMid) hlen hnd1 s []
        (fun u hu => hrow0 u (List.mem_append_left _ hu))
    have hs1_cs0 : AllZero cs0 s1.basis := fun u hu =>
      (hout1 u (hdisj u (by simp [hu]))).trans (hcs0 u hu)
    have hs1_last0 : s1.basis rLast = false :=
      (hout1 rLast (hdisj rLast (by simp))).trans (hrow0 rLast (by simp))
    set mid := row0AndChain w0 rowMid rLast cs0
    set s2 := run mid (m.take (measurementCount mid)) s1
    obtain ⟨hp2, hval2, _, hout2⟩ :=
      row0AndChain_spec w0 rowMid rLast cs0 hne (by simp at hlen; omega) hnd2 s1 _ hs1_cs0 hs1_last0
    have hw0_not : w0 ∉ rowMid ++ [rLast] := by
      have h := (List.nodup_cons.mp hnd2).1
      intro hm; apply h; simp only [List.mem_append] at hm ⊢; tauto
    have hs2_w0 : s2.basis w0 = s1.basis w0 := hout2 w0 hw0_not
    have hreg_s3 : regValue (rowMid ++ [rLast]) (run [.X w0] (m.drop (measurementCount mid)) s2).basis =
        regValue (rowMid ++ [rLast]) s2.basis :=
      regValue_congr (rowMid ++ [rLast]) _ _ (fun u hu => by
        have hne : u ≠ w0 := fun he => hw0_not (he ▸ hu)
        simp [run, writeBit_ne _ hne])
    refine ⟨by change s2.phase = s.phase; exact hp2.trans hp1, ?_, ?_⟩
    · change regValue (w0 :: (rowMid ++ [rLast])) (run [.X w0] _ s2).basis = _
      rw [regValue_cons, hreg_s3, regValue_append, regValue_cons, regValue_nil]
      simp only [Nat.mul_zero, Nat.add_zero]
      have hw0_x : (run [.X w0] (m.drop (measurementCount mid)) s2).basis w0 = !s1.basis w0 := by
        simp [run, writeBit_self, hs2_w0]
      have hval2' : regValue rowMid s2.basis + 2 ^ rowMid.length * b2n (s2.basis rLast) =
          regValue rowMid s1.basis + b2n (s1.basis w0) := hval2
      have hval1' : regValue (w0 :: rowMid) s1.basis =
          if s.basis c0 then regValue rest0 s.basis else 2 ^ rest0.length - 1 - regValue rest0 s.basis := hval1
      rw [hw0_x, hval2']
      rw [regValue_cons] at hval1'
      have hpow : 2 ^ rest0.length = 2 * 2 ^ rowMid.length := by
        rw [hlen, List.length_cons, pow_succ]; ring
      have hlt : regValue rest0 s.basis < 2 ^ rest0.length := regValue_lt rest0 s.basis
      have hpos : 1 ≤ 2 ^ rest0.length := Nat.one_le_pow _ _ (by decide)
      cases hbw : s1.basis w0 <;> cases hc0 : s.basis c0 <;> simp [b2n, hbw, hc0] at hval1' ⊢ <;> omega
    · intro u hu
      simp only [List.mem_append, List.mem_cons, List.mem_singleton, not_or] at hu
      rcases hu with ⟨⟨huw0, hurm⟩, hulast⟩
      simp only [run, writeBit_ne _ huw0]
      rw [hout2 u (by simp [hurm, hulast]), hout1 u (by simp [huw0, hurm])]

theorem prawRow0_cancel (c0 : Wire) (rest0 row0Lo : List Wire) (rLast : Wire) (cs0 : List Wire)
    (hlen : rest0.length = row0Lo.length) (hge : 2 ≤ rest0.length)
    (hcs : rest0.length - 2 ≤ cs0.length)
    (hnd : (c0 :: (rest0 ++ row0Lo ++ [rLast] ++ cs0)).Nodup)
    (s : State) (m1 m2 : List Bool)
    (hrow0 : AllZero (row0Lo ++ [rLast]) s.basis) (hcs0 : AllZero cs0 s.basis) :
    run (prawRow0Clear c0 rest0 row0Lo rLast) m2
      (run (prawRow0Make c0 rest0 row0Lo rLast cs0) m1 s) = s := by
  cases rest0 with
  | nil => simp at hge
  | cons r0 rs =>
    cases row0Lo with
    | nil => simp at hlen
    | cons w0 rowMid =>
      cases rowMid with
      | nil => simp only [List.length_cons, List.length_nil] at hlen hge; omega
      | cons w1 wsMid =>
        have hnd1 : (c0 :: ((r0 :: rs) ++ (w0 :: w1 :: wsMid))).Nodup :=
          (List.Sublist.cons₂ _ ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))).nodup hnd
        have hnd2 : (w0 :: ((w1 :: wsMid) ++ [rLast] ++ cs0)).Nodup := by
          have hsub : (w0 :: ((w1 :: wsMid) ++ [rLast] ++ cs0)).Sublist
              (c0 :: ((r0 :: rs) ++ (w0 :: w1 :: wsMid) ++ [rLast] ++ cs0)) := by
            simp only [List.cons_append, List.append_assoc]
            exact List.Sublist.cons _ (List.Sublist.cons _ (List.sublist_append_of_sublist_right (List.Sublist.refl _)))
          exact hsub.nodup hnd
        have hnd_clr : (c0 :: (rs ++ (w1 :: wsMid) ++ [rLast])).Nodup := by
          have hsub : (c0 :: (rs ++ (w1 :: wsMid) ++ [rLast])).Sublist
              (c0 :: ((r0 :: rs) ++ (w0 :: w1 :: wsMid) ++ [rLast] ++ cs0)) :=
            List.Sublist.cons₂ _ ((((List.sublist_cons_self r0 rs).append
              (List.sublist_cons_self w0 (w1 :: wsMid))).append (List.Sublist.refl [rLast])).trans
              (List.sublist_append_left _ _))
          exact hsub.nodup hnd
        have hsub_crw : [c0, r0, w0, w1].Sublist
            (c0 :: ((r0 :: rs) ++ (w0 :: w1 :: wsMid) ++ [rLast] ++ cs0)) := by
          simp only [List.cons_append, List.append_assoc]
          exact List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.sublist_append_of_sublist_right
            (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.nil_sublist _)))))
        obtain ⟨⟨hc0r0, hc0w0, hc0w1⟩, ⟨hr0w0, hr0w1⟩, hw0w1⟩ := nodup4 (hsub_crw.nodup hnd)
        have hdisj_rc : ∀ u ∈ [rLast] ++ cs0, u ∉ w0 :: w1 :: wsMid := by
          intro u hu hmem
          have hnd_r : ((w0 :: w1 :: wsMid) ++ ([rLast] ++ cs0)).Nodup := by
            simpa only [List.cons_append, List.append_assoc] using hnd2
          exact (List.nodup_append.mp hnd_r).2.2 u hmem u hu rfl
        have hdisj_cr : ∀ u ∈ c0 :: r0 :: rs, u ∉ w0 :: w1 :: wsMid ++ [rLast] := by
          intro u hu hmem
          have hnd_r : ((c0 :: r0 :: rs) ++ (w0 :: w1 :: wsMid ++ [rLast])).Nodup := by
            have hsub : ((c0 :: r0 :: rs) ++ (w0 :: w1 :: wsMid ++ [rLast])).Sublist
                (c0 :: ((r0 :: rs) ++ (w0 :: w1 :: wsMid) ++ [rLast] ++ cs0)) := by
              have h1 : (c0 :: r0 :: rs) ++ (w0 :: w1 :: wsMid ++ [rLast]) =
                  c0 :: (((r0 :: rs) ++ (w0 :: w1 :: wsMid) ++ [rLast])) := by
                simp only [List.cons_append, List.append_assoc]
              rw [h1]
              exact List.Sublist.cons₂ c0 (List.sublist_append_left _ cs0)
            exact hsub.nodup hnd
          exact (List.nodup_append.mp hnd_r).2.2 u hu u hmem rfl
        -- Split make execution
        have hm1 : measurementCount (row0InitLoop c0 (r0 :: rs) (w0 :: w1 :: wsMid)) = 0 :=
          row0InitLoop_meas c0 (r0 :: rs) (w0 :: w1 :: wsMid) hlen
        have hmake : run (prawRow0Make c0 (r0 :: rs) (w0 :: w1 :: wsMid) rLast cs0) m1 s =
            run [.X w0] [] (run (row0AndChain w0 (w1 :: wsMid) rLast cs0) m1
              (run (row0InitLoop c0 (r0 :: rs) (w0 :: w1 :: wsMid)) [] s)) := by
          rw [prawRow0Make, List.headD_cons, List.tail_cons, List.append_assoc, run_append, hm1,
            List.take_zero, List.drop_zero, run_append]
          have htake := run_take (row0AndChain w0 (w1 :: wsMid) rLast cs0) m1
            (run (row0InitLoop c0 (r0 :: rs) (w0 :: w1 :: wsMid)) [] s)
          rw [htake]; rfl
        rw [hmake]
        set s1 := run (row0InitLoop c0 (r0 :: rs) (w0 :: w1 :: wsMid)) [] s
        obtain ⟨hp1, hout1, hbits1, _⟩ :=
          row0InitLoop_spec c0 (r0 :: rs) (w0 :: w1 :: wsMid) hlen hnd1 s []
            (fun u hu => hrow0 u (List.mem_append_left _ hu))
        have hs1_cs0 : AllZero cs0 s1.basis := fun u hu =>
          (hout1 u (hdisj_rc u (by simp [hu]))).trans (hcs0 u hu)
        have hs1_last0 : s1.basis rLast = false :=
          (hout1 rLast (hdisj_rc rLast (by simp))).trans (hrow0 rLast (by simp))
        set s2 := run (row0AndChain w0 (w1 :: wsMid) rLast cs0) m1 s1
        obtain ⟨hp2, _, hcarry2, hout2⟩ :=
          row0AndChain_spec w0 (w1 :: wsMid) rLast cs0 (List.cons_ne_nil _ _)
            (by simp only [List.length_cons] at hlen hcs ⊢; omega) hnd2 s1 m1 hs1_cs0 hs1_last0
        -- Cancel `.X w0` immediately!
        have hx_cancel : run [.X w0] [] (run [.X w0] [] s2) = s2 := by
          apply state_ext
          · rfl
          · intro u
            by_cases hu : u = w0
            · subst hu; simp [run, writeBit_self]
            · simp [run, writeBit_ne _ hu]
        rw [prawRow0Clear, List.headD_cons, List.tail_cons, List.append_assoc, List.append_assoc]
        rw [run_append]
        have hmx : measurementCount [.X w0] = 0 := rfl
        rw [hmx, List.take_zero, List.drop_zero, hx_cancel]
        rw [run_append, hm1, List.take_zero, List.drop_zero, run_append]
        set s3 := run (row0InitLoop c0 (r0 :: rs) (w0 :: w1 :: wsMid)) [] s2
        -- Compute exact basis of s3!
        have hrow0_xor : ∀ (rs' ws' : List Wire) (t : State),
            (hl : rs'.length = ws'.length) → (c0 :: (rs' ++ ws')).Nodup →
            let out := run (row0InitLoop c0 rs' ws') [] t
            out.phase = t.phase ∧
            (∀ u, u ∉ ws' → out.basis u = t.basis u) ∧
            (∀ i (h : i < ws'.length),
              out.basis (ws'[i]'h) = (t.basis (ws'[i]'h) ^^ t.basis (rs'[i]'(by omega)) ^^ true ^^ t.basis c0)) := by
          intro rs'
          induction rs' with
          | nil =>
            intro ws' t hl _
            cases ws' with
            | cons _ _ => simp at hl
            | nil => exact ⟨rfl, fun _ _ => rfl, fun _ h => nomatch h⟩
          | cons r' rs'' ihr =>
            intro ws' t hl hnd'
            cases ws' with
            | nil => simp at hl
            | cons w' ws'' =>
              have hsub3 : [c0, r', w'].Sublist (c0 :: ((r' :: rs'') ++ (w' :: ws''))) := by
                simp only [List.cons_append]
                exact List.Sublist.cons₂ _ (List.Sublist.cons₂ _
                  (List.sublist_append_of_sublist_right (List.Sublist.cons₂ _ (List.nil_sublist _))))
              obtain ⟨_, hc0w', hr'w'⟩ := nodup3 (hsub3.nodup hnd')
              have hnd_n : (c0 :: (rs'' ++ ws'')).Nodup :=
                (List.Sublist.cons₂ _ ((List.sublist_cons_self r' rs'').append
                  (List.sublist_cons_self w' ws''))).nodup hnd'
              have hw'_n : w' ∉ c0 :: (rs'' ++ ws'') := by
                have hperm : List.Perm (w' :: (c0 :: (rs'' ++ ws''))) (c0 :: (rs'' ++ (w' :: ws''))) :=
                  (List.Perm.swap c0 w' (rs'' ++ ws'')).trans (List.Perm.cons c0 List.perm_middle.symm)
                have hsub : (c0 :: (rs'' ++ (w' :: ws''))).Sublist (c0 :: ((r' :: rs'') ++ (w' :: ws''))) :=
                  List.Sublist.cons₂ _ ((List.sublist_cons_self r' rs'').append (List.Sublist.refl _))
                exact (List.nodup_cons.mp (hperm.nodup_iff.mpr (hsub.nodup hnd'))).1
              set t1 := run [.CX r' w', .X w', .CX c0 w'] [] t
              have ht1_out : ∀ u, u ≠ w' → t1.basis u = t.basis u := fun u hu => by
                simp [t1, run, writeBit_ne _ hu]
              have ht1_w' : t1.basis w' = (t.basis w' ^^ t.basis r' ^^ true ^^ t.basis c0) := by
                simp only [t1, run, writeBit_self, writeBit_ne _ hc0w', writeBit_ne _ hr'w']
                cases t.basis w' <;> cases t.basis r' <;> cases t.basis c0 <;> rfl
              have hrun' : run (row0InitLoop c0 (r' :: rs'') (w' :: ws'')) [] t =
                  run (row0InitLoop c0 rs'' ws'') [] t1 := by
                change run ([.CX r' w', .X w', .CX c0 w'] ++ row0InitLoop c0 rs'' ws'') [] t = _
                rw [run_append]; rfl
              rw [hrun']
              obtain ⟨hp', ho', hi'⟩ := ihr ws'' t1 (by simpa using hl) hnd_n
              refine ⟨hp', ?_, ?_⟩
              · intro u hu
                simp only [List.mem_cons, not_or] at hu
                rw [ho' u hu.2, ht1_out u hu.1]
              · intro i hi
                cases i with
                | zero =>
                  simp only [List.getElem_cons_zero]
                  rw [ho' w' (fun hm => hw'_n (by simp [hm])), ht1_w']
                | succ j =>
                  simp only [List.getElem_cons_succ]
                  have hj := hi' j (by simp at hi; omega)
                  have hwj_ne : ws''[j]'(by simp at hi; omega) ≠ w' :=
                    fun he => hw'_n (by rw [← he]; simp [List.getElem_mem])
                  have hrj_ne : rs''[j]'(by simp at hi hl; omega) ≠ w' :=
                    fun he => hw'_n (by rw [← he]; simp [List.getElem_mem])
                  rw [hj, ht1_out _ hwj_ne, ht1_out _ hrj_ne, ht1_out c0 hc0w']
        obtain ⟨hp3, hout3, hidx3⟩ := hrow0_xor (r0 :: rs) (w0 :: w1 :: wsMid) s2 hlen hnd1
        -- Show s3 agrees with s on c0 :: r0 :: rs, is 0 on w0, and satisfies CarryLink on wsMid ++ [rLast]
        have hs2_cr : ∀ u ∈ c0 :: r0 :: rs, s2.basis u = s.basis u := fun u hu => by
          rw [hout2 u (fun hm => hdisj_cr u hu (by simp only [List.mem_append, List.mem_cons] at hm ⊢; tauto)),
              hout1 u (fun hm => hdisj_cr u hu (by simp only [List.mem_append, List.mem_cons] at hm ⊢; tauto))]
        have hs3_cr : ∀ u ∈ c0 :: r0 :: rs, s3.basis u = s.basis u := fun u hu => by
          rw [hout3 u (fun hm => hdisj_cr u hu (by simp only [List.mem_append, List.mem_cons] at hm ⊢; tauto)),
              hs2_cr u hu]
        have hs2_w0 : s2.basis w0 = (s.basis r0 ^^ true ^^ s.basis c0) := by
          have hw0_n : w0 ∉ (w1 :: wsMid) ++ [rLast] := by
            have h := (List.nodup_cons.mp hnd2).1
            intro hm; apply h; simp only [List.mem_append] at hm ⊢; tauto
          rw [hout2 w0 hw0_n, hbits1.1]
        have hs3_w0 : s3.basis w0 = false := by
          have h0 := hidx3 0 (by simp)
          simp only [List.getElem_cons_zero] at h0
          rw [h0, hs2_w0, hs2_cr r0 (by simp), hs2_cr c0 (by simp)]
          cases s.basis r0 <;> cases s.basis c0 <;> rfl
        have hs3_w1 : s3.basis w1 = (s.basis r0 ^^ true ^^ s.basis c0) := by
          have h1 := hidx3 1 (by simp)
          simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h1
          have hcar_w1 : s2.basis w1 = (s1.basis w1 ^^ s1.basis w0) := by
            cases wsMid <;> exact hcarry2.1
          have hr1_s2 : s2.basis (rs[0]'(by simp at hlen; omega)) = s.basis (rs[0]'(by simp at hlen; omega)) :=
            hs2_cr _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.getElem_mem _)))
          have hb_w1 : s1.basis w1 = (s.basis (rs[0]'(by simp at hlen; omega)) ^^ true ^^ s.basis c0) := by
            cases rs with
            | nil => simp at hlen
            | cons r1 rs' => exact hbits1.2.1
          rw [h1, hcar_w1, hb_w1, hbits1.1, hr1_s2, hs2_cr c0 (by simp)]
          cases s.basis r0 <;> cases s.basis (rs[0]'(by simp at hlen; omega)) <;> cases s.basis c0 <;> rfl
        -- Prove CarryLink c0 rs (w1 :: wsMid) (wsMid ++ [rLast]) s3.basis!
        have hlink3 : CarryLink c0 rs (w1 :: wsMid) (wsMid ++ [rLast]) s3.basis := by
          have hgen : ∀ (k : Bool) (rs' : List Wire) (wf : Wire) (wm : List Wire),
              (hl : rs'.length = wm.length + 1) →
              Row0Bits c0 rs' (wf :: wm) s.basis s1.basis →
              AndCarryState k (wf :: wm) rLast s1.basis s2.basis →
              (∀ j (hj : j < (wf :: wm).length),
                s3.basis ((wf :: wm)[j]'hj) =
                  (s2.basis ((wf :: wm)[j]'hj) ^^ s.basis (rs'[j]'(by simp at hj; omega)) ^^ true ^^ s.basis c0)) →
              s3.basis rLast = s2.basis rLast →
              (∀ u ∈ rs', s3.basis u = s.basis u) →
              s3.basis c0 = s.basis c0 →
              CarryLink c0 rs' (wf :: wm) (wm ++ [rLast]) s3.basis := by
            intro k rs'
            induction rs' generalizing k with
            | nil => intro _ _ hl; simp at hl
            | cons r' rs'' ihg =>
              intro wf wm hl hr0 hac hi3 hrl3 hrs3 hc03
              cases wm with
              | nil =>
                cases rs'' with
                | cons _ _ => simp at hl
                | nil =>
                  simp only [List.nil_append, CarryLink, AndCarryState, Row0Bits] at hr0 hac ⊢
                  refine ⟨?_, trivial⟩
                  have hwf3 := hi3 0 (by simp)
                  simp only [List.getElem_cons_zero] at hwf3
                  have hwf_val : s3.basis wf = k := by
                    rw [hwf3, hac.1, hr0.1]
                    cases s.basis r' <;> cases s.basis c0 <;> cases k <;> rfl
                  rw [hrl3, hac.2, hr0.1, hwf_val, hrs3 r' List.mem_cons_self, hc03]
              | cons w2 wm' =>
                simp only [List.cons_append, CarryLink, AndCarryState, Row0Bits] at hr0 hac ⊢
                have hwf3 := hi3 0 (by simp)
                simp only [List.getElem_cons_zero] at hwf3
                have hwf_val : s3.basis wf = k := by
                  rw [hwf3, hac.1, hr0.1]
                  cases s.basis r' <;> cases s.basis c0 <;> cases k <;> rfl
                have hw23 := hi3 1 (by simp)
                simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hw23
                have hw2_car : s2.basis w2 = (s1.basis w2 ^^ (k && s1.basis wf)) := by
                  cases wm' <;> exact hac.2.1
                have hr2_val : s1.basis w2 = (s.basis (rs''[0]'(by simp at hl; omega)) ^^ true ^^ s.basis c0) := by
                  cases rs'' with
                  | nil => simp at hl
                  | cons r2 _ => exact hr0.2.1
                have hw2_val : s3.basis w2 = (k && s1.basis wf) := by
                  rw [hw23, hw2_car, hr2_val]
                  cases s.basis (rs''[0]'(by simp at hl; omega)) <;> cases s.basis c0 <;>
                    cases (k && s1.basis wf) <;> rfl
                refine ⟨?_, ?_⟩
                · rw [hw2_val, hwf_val, hr0.1, hrs3 r' List.mem_cons_self, hc03]
                · exact ihg (k && s1.basis wf) w2 wm' (by simp at hl ⊢; omega) hr0.2 hac.2
                    (fun j hj => by simpa using hi3 (j + 1) (by simp at hj ⊢; omega))
                    hrl3 (fun u hu => hrs3 u (List.mem_cons_of_mem _ hu)) hc03
          exact hgen (s1.basis w0) rs w1 wsMid (by simp at hlen ⊢; omega) hbits1.2 hcarry2
            (fun j hj => by
              have h := hidx3 (j + 1) (by simp at hj ⊢; omega)
              simp only [List.getElem_cons_succ] at h
              rw [h, hs2_cr (rs[j]'(by simp at hj hlen; omega))
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.getElem_mem _))),
                hs2_cr c0 (by simp)])
            (hout3 rLast (hdisj_rc rLast (by simp)))
            (fun u hu => hs3_cr u (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu)))
            (hs3_cr c0 (by simp))
        set pAcc := row0ClearMeasAcc c0 rs (w1 :: wsMid) (wsMid ++ [rLast]) []
        set s4 := run pAcc (m2.take (measurementCount pAcc)) s3
        obtain ⟨hp4, hz4, hout4⟩ :=
          row0ClearMeasAcc_spec c0 rs w1 wsMid rLast (by simp at hlen ⊢; omega) hnd_clr s3 _ hlink3
        have hz4' : AllZero (wsMid ++ [rLast]) s4.basis := hz4
        have hout4' : ∀ u ∉ wsMid ++ [rLast], s4.basis u = s3.basis u := hout4
        have hw1_not_tail : w1 ∉ wsMid ++ [rLast] := by
          have hsub : (w1 :: (wsMid ++ [rLast])).Sublist (c0 :: (rs ++ (w1 :: wsMid) ++ [rLast])) := by
            simp only [List.cons_append, List.append_assoc]
            exact List.Sublist.cons _ (List.sublist_append_of_sublist_right (List.Sublist.refl _))
          exact (List.nodup_cons.mp (hsub.nodup hnd_clr)).1
        have hr0_not_tail : r0 ∉ wsMid ++ [rLast] := fun hm =>
          hdisj_cr r0 (by simp) (by simp only [List.mem_append, List.mem_cons] at hm ⊢; tauto)
        have hc0_not_tail : c0 ∉ wsMid ++ [rLast] := fun hm =>
          hdisj_cr c0 (by simp) (by simp only [List.mem_append, List.mem_cons] at hm ⊢; tauto)
        have hw0_not_tail : w0 ∉ wsMid ++ [rLast] := by
          have h := (List.nodup_cons.mp hnd2).1
          intro hm; apply h; simp only [List.mem_append, List.mem_cons] at hm ⊢; tauto
        apply state_ext
        · change s4.phase = s.phase; exact hp4.trans (hp3.trans (hp2.trans hp1))
        · intro u
          change (run [.CX r0 w1, .X w1, .CX c0 w1] (m2.drop (measurementCount pAcc)) s4).basis u = s.basis u
          by_cases hu : u = w1
          · subst u
            simp only [run, writeBit_self, writeBit_ne _ hc0w1, writeBit_ne _ hr0w1]
            rw [hout4' w1 hw1_not_tail, hout4' r0 hr0_not_tail, hout4' c0 hc0_not_tail,
                hs3_w1, hs3_cr r0 (by simp), hs3_cr c0 (by simp)]
            have hw10 : s.basis w1 = false := hrow0 w1 (by simp)
            rw [hw10]; cases s.basis r0 <;> cases s.basis c0 <;> rfl
          · have hrun3 : ∀ q : State,
                (run [.CX r0 w1, .X w1, .CX c0 w1] (m2.drop (measurementCount pAcc)) q).basis u = q.basis u :=
              fun q => by simp [run, writeBit_ne _ hu]
            rw [hrun3]
            by_cases htail : u ∈ wsMid ++ [rLast]
            · rw [hz4' u htail]
              exact (hrow0 u (by simp only [List.mem_append, List.mem_cons] at htail ⊢; tauto)).symm
            · rw [hout4' u htail]
              by_cases huw0 : u = w0
              · rw [huw0, hs3_w0]; exact (hrow0 w0 (by simp)).symm
              · have hu_not_row : u ∉ w0 :: w1 :: wsMid ++ [rLast] := by
                  simp only [List.mem_cons, List.mem_append, not_or] at htail ⊢
                  tauto
                rw [hout3 u (fun hm => hu_not_row (by simp only [List.mem_cons, List.mem_append] at hm ⊢; tauto)),
                    hout2 u (fun hm => hu_not_row (by simp only [List.mem_cons, List.mem_append] at hm ⊢; tauto)),
                    hout1 u (fun hm => hu_not_row (by simp only [List.mem_cons, List.mem_append] at hm ⊢; tauto))]

/-! ## Section 2: Zero-Toffoli Row 1 Inverter (`sqRow1Inv0T`) -/

private theorem getLastD_mem {α : Type*} [Inhabited α] (l : List α) (h : l ≠ []) :
    l.getLastD default ∈ l := by
  induction l with
  | nil => exact absurd rfl h
  | cons a as ih =>
    cases as with
    | nil => simp
    | cons b bs =>
      have : (a :: b :: bs).getLastD default = (b :: bs).getLastD default := rfl
      rw [this]; exact List.mem_cons_of_mem a (ih (List.cons_ne_nil _ _))

private theorem dropLast_append_getLastD {α : Type*} [Inhabited α] (l : List α) (h : l ≠ []) :
    l.dropLast ++ [l.getLastD default] = l := by
  induction l with
  | nil => exact absurd rfl h
  | cons a as ih =>
    cases as with
    | nil => rfl
    | cons b bs =>
      have h1 : (a :: b :: bs).dropLast = a :: (b :: bs).dropLast := rfl
      have h2 : (a :: b :: bs).getLastD default = (b :: bs).getLastD default := rfl
      rw [h1, h2, List.cons_append, ih (List.cons_ne_nil _ _)]

private theorem getLastD_append_singleton {α : Type*} [Inhabited α] (l : List α) (x : α) :
    (l ++ [x]).getLastD default = x := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    cases as with
    | nil => rfl
    | cons b bs =>
      have : ((a :: b :: bs) ++ [x]).getLastD default = ((b :: bs) ++ [x]).getLastD default := rfl
      rw [this, ih]

def AddGidneyChain : List Wire → List Wire → BasisState → Bool → BasisState → Wire → Prop
  | [a], [b], b0, cin, b1, co =>
      b1 b = (b0 a ^^ b0 b ^^ cin) ∧ b1 co = maj (b0 a) (b0 b) cin
  | a :: a' :: as, b :: b' :: bs, b0, cin, b1, co =>
      b1 b = (b0 a ^^ b0 b ^^ cin) ∧
      AddGidneyChain (a' :: as) (b' :: bs) b0 (maj (b0 a) (b0 b) cin) b1 co
  | _, _, _, _, _, _ => False

theorem addGidneyChain_of_regValue (A B : List Wire) (b0 b1 : BasisState) (cin : Bool) (co : Wire)
    (hAB : A.length = B.length) (hAne : A ≠ [])
    (hval : regValue B b1 + 2 ^ B.length * b2n (b1 co) = regValue B b0 + regValue A b0 + b2n cin) :
    AddGidneyChain A B b0 cin b1 co := by
  induction A generalizing B cin with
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
          simp only [AddGidneyChain]
          simp only [regValue_cons, regValue_nil, List.length_singleton, pow_one,
            Nat.mul_zero, Nat.add_zero] at hval
          cases ha : b0 a <;> cases hb : b0 b <;> cases hc : cin <;>
            cases h1 : b1 b <;> cases h2 : b1 co <;>
            simp [b2n, maj, ha, hb, hc, h1, h2] at hval ⊢
    | cons a' as' =>
      cases B with
      | nil => simp at hAB
      | cons b bs =>
        cases bs with
        | nil => simp at hAB
        | cons b' bs' =>
          simp only [AddGidneyChain]
          have hbit := b2n_xor_maj (b0 a) (b0 b) cin
          have hpow : 2 ^ (b :: b' :: bs').length * b2n (b1 co) =
              2 * (2 ^ (b' :: bs').length * b2n (b1 co)) := by
            simp only [List.length_cons, pow_succ]; ring
          change b2n (b1 b) + 2 * regValue (b' :: bs') b1 +
              2 ^ (b :: b' :: bs').length * b2n (b1 co) =
            (b2n (b0 b) + 2 * regValue (b' :: bs') b0) +
              (b2n (b0 a) + 2 * regValue (a' :: as') b0) + b2n cin at hval
          rw [hpow] at hval
          have hb_eq : b1 b = (b0 a ^^ b0 b ^^ cin) := by
            cases h1 : b1 b <;> cases h2 : (b0 a ^^ b0 b ^^ cin)
            · rfl
            · rw [h1] at hval; rw [h2] at hbit; simp only [b2n, Bool.false_eq_true, ↓reduceIte] at hval hbit; omega
            · rw [h1] at hval; rw [h2] at hbit; simp only [b2n, Bool.false_eq_true, ↓reduceIte] at hval hbit; omega
            · rfl
          refine ⟨hb_eq, ih (b' :: bs') (maj (b0 a) (b0 b) cin) (by simp at hAB ⊢; omega)
            (List.cons_ne_nil _ _) ?_⟩
          rw [hb_eq] at hval
          omega

def Row1Pre (c0 : Wire) : List Wire → List Wire → BasisState → Prop
  | [_], [w, wTop], b => b w = false ∧ b wTop = false
  | _ :: r' :: rs, w :: w' :: ws, b =>
      b w = (b r' ^^ true ^^ b c0) ∧ Row1Pre c0 (r' :: rs) (w' :: ws) b
  | _, _, _ => False

def Row1U (c0 c1 : Wire) : List Wire → List Wire → BasisState → Prop
  | [_], [w], b => b w = !b c1
  | _ :: r' :: rs, w :: ws, b =>
      b w = (b r' ^^ b c0 ^^ b c1) ∧ Row1U c0 c1 (r' :: rs) ws b
  | _, _, _ => False

theorem sqRow1InvAux_spec (c0 c1 : Wire) (rest row : List Wire) (isFirst : Bool)
    (hnd : (c0 :: c1 :: (rest ++ row)).Nodup)
    (b0 : BasisState) (s : State) (m : List Bool) (cin : Bool)
    (hrest_eq : ∀ w ∈ c0 :: c1 :: rest, s.basis w = b0 w)
    (hU : Row1U c0 c1 rest row.dropLast b0)
    (hchain : AddGidneyChain rest row.dropLast b0 cin s.basis (row.getLastD 0))
    (hcin : isFirst = true → cin = b0 c1) :
    match row with
    | [] => True
    | w0 :: ws =>
      let out := run (sqRow1InvAux c0 c1 rest row isFirst) m s
      out.phase = s.phase ∧
      out.basis w0 = cin ∧
      AllZero ws out.basis ∧
      (∀ u, u ∉ w0 :: ws → out.basis u = s.basis u) := by
  induction rest generalizing row isFirst s m cin with
  | nil =>
    cases row <;> simp [AddGidneyChain] at hchain
  | cons a rs ih =>
    cases rs with
    | nil =>
      cases row with
      | nil => simp [AddGidneyChain] at hchain
      | cons w ws =>
        cases ws with
        | nil => simp [AddGidneyChain] at hchain
        | cons wTop ws' =>
          cases ws' with
          | cons _ _ => simp [AddGidneyChain] at hchain
          | nil =>
            simp only [List.dropLast, List.getLastD_cons, List.getLastD_nil, Row1U,
              AddGidneyChain] at hU hchain
            have hsub5 : [c0, c1, a, w, wTop].Sublist (c0 :: c1 :: ([a] ++ [w, wTop])) := by
              simp only [List.cons_append, List.nil_append]; exact List.Sublist.refl _
            have hnd5 := hsub5.nodup hnd
            have hnd_a : [c1, a, w, wTop].Nodup := (List.nodup_cons.mp hnd5).2
            obtain ⟨⟨hc1a, hc1w, hc1t⟩, ⟨haw, hat⟩, hwt⟩ := nodup4 hnd_a
            have ha_s : s.basis a = b0 a := hrest_eq a (by simp)
            have hc1_s : s.basis c1 = b0 c1 := hrest_eq c1 (by simp)
            have hw_after : (s.basis w ^^ s.basis a ^^ true ^^ s.basis c1) = cin := by
              rw [hchain.1, hU, ha_s, hc1_s]
              cases b0 a <;> cases b0 c1 <;> cases cin <;> rfl
            cases isFirst with
            | true =>
              have hc : cin = b0 c1 := hcin rfl
              simp only [sqRow1InvAux, ↓reduceIte]
              refine ⟨?_, ?_, ?_, ?_⟩
              · simp only [run, measureAndCorrect, correct]
                cases hm : m.headD false
                · simp only [Bool.false_eq_true, ↓reduceIte, correct, Bool.false_and, Bool.xor_false]
                · simp only [↓reduceIte, correct, writeBit_ne _ hwt.symm, writeBit_ne _ hat,
                    writeBit_ne _ haw, hchain.2, hU, hc, ha_s, maj]
                  cases s.phase <;> cases b0 a <;> cases b0 c1 <;> rfl
              · simp only [run, measureAndCorrect, correct_basis, writeBit_ne _ hwt, writeBit_self,
                  writeBit_ne _ hc1w, writeBit_ne _ haw]
                rw [← hw_after]; cases s.basis w <;> cases s.basis a <;> cases s.basis c1 <;> rfl
              · intro u hu; simp only [List.mem_singleton] at hu; subst hu
                simp [run, measureAndCorrect, correct_basis, writeBit_self]
              · intro u hu
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, not_or] at hu
                simp [run, measureAndCorrect, correct_basis, writeBit_ne _ hu.1, writeBit_ne _ hu.2]
            | false =>
              simp only [sqRow1InvAux, Bool.false_eq_true, ↓reduceIte]
              refine ⟨?_, ?_, ?_, ?_⟩
              · simp only [run, measureAndCorrect, correct]
                cases hm : m.headD false
                · simp only [Bool.false_eq_true, ↓reduceIte, correct, Bool.false_and, Bool.xor_false]
                · simp only [↓reduceIte, correct, writeBit_ne _ hwt.symm, writeBit_ne _ hwt,
                    writeBit_ne _ hat, writeBit_ne _ hc1t, writeBit_ne _ hc1w, writeBit_ne _ haw,
                    writeBit_self, hchain.2, hU, ha_s, hc1_s, maj]
                  have hw_eq : (!((s.basis w ^^ b0 a)) ^^ b0 c1) = cin := by
                    rw [hchain.1, hU]; cases b0 a <;> cases b0 c1 <;> cases cin <;> rfl
                  rw [hw_eq]
                  cases s.phase <;> cases b0 a <;> cases b0 c1 <;> cases cin <;> rfl
              · simp only [run, measureAndCorrect, correct_basis, writeBit_ne _ hwt, writeBit_self,
                  writeBit_ne _ hc1w, writeBit_ne _ haw]
                rw [← hw_after]; cases s.basis w <;> cases s.basis a <;> cases s.basis c1 <;> rfl
              · intro u hu; simp only [List.mem_singleton] at hu; subst hu
                simp [run, measureAndCorrect, correct_basis, writeBit_self]
              · intro u hu
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, not_or] at hu
                simp [run, measureAndCorrect, correct_basis, writeBit_ne _ hu.1, writeBit_ne _ hu.2]
    | cons r' rs' =>
      cases row with
      | nil => simp [AddGidneyChain] at hchain
      | cons w ws =>
        cases ws with
        | nil => simp [AddGidneyChain] at hchain
        | cons w' ws' =>
          have hdl_eq : (w :: w' :: ws').dropLast = w :: (w' :: ws').dropLast := rfl
          have hgl_eq : (w :: w' :: ws').getLastD 0 = (w' :: ws').getLastD 0 := by
            cases ws' <;> rfl
          rw [hdl_eq] at hU hchain
          rw [hgl_eq] at hchain
          have hdl_ne : ∃ wh wt, (w' :: ws').dropLast = wh :: wt := by
            cases ws' with
            | nil => simp [AddGidneyChain] at hchain
            | cons w2 ws2 => exact ⟨w', (w2 :: ws2).dropLast, rfl⟩
          obtain ⟨wh, wt, hdl2⟩ := hdl_ne
          have hwh_eq : wh = w' := by
            cases ws' with
            | nil => simp [AddGidneyChain] at hchain
            | cons w2 ws2 => simp [List.dropLast] at hdl2; exact hdl2.1.symm
          subst wh
          rw [hdl2] at hU hchain
          simp only [Row1U, AddGidneyChain] at hU hchain
          have hnd_next : (c0 :: c1 :: ((r' :: rs') ++ (w' :: ws'))).Nodup :=
            (List.Sublist.cons₂ _ (List.Sublist.cons₂ _
              ((List.sublist_cons_self a _).append (List.sublist_cons_self w _)))).nodup hnd
          have hsub6 : [c0, c1, a, r', w, w'].Sublist
              (c0 :: c1 :: ((a :: r' :: rs') ++ (w :: w' :: ws'))) := by
            simp only [List.cons_append, List.append_assoc]
            exact List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.cons₂ _
              (List.Sublist.cons₂ _ (List.sublist_append_of_sublist_right
                (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.nil_sublist _)))))))
          have hnd6 := hsub6.nodup hnd
          have hc0w : c0 ≠ w := by
            have h := (List.nodup_cons.mp hnd6).1; intro he; apply h; simp [he]
          have hc0w' : c0 ≠ w' := by
            have h := (List.nodup_cons.mp hnd6).1; intro he; apply h; simp [he]
          have hc1w : c1 ≠ w := by
            have h := (List.nodup_cons.mp (List.nodup_cons.mp hnd6).2).1; intro he; apply h; simp [he]
          have hc1w' : c1 ≠ w' := by
            have h := (List.nodup_cons.mp (List.nodup_cons.mp hnd6).2).1; intro he; apply h; simp [he]
          obtain ⟨⟨har', haw, haw'⟩, ⟨hr'w, hr'w'⟩, hww'⟩ :=
            nodup4 (List.nodup_cons.mp (List.nodup_cons.mp hnd6).2).2
          have hw_not_next : w ∉ c0 :: c1 :: ((r' :: rs') ++ (w' :: ws')) := by
            have hperm : List.Perm (w :: (c0 :: c1 :: ((r' :: rs') ++ (w' :: ws'))))
                (c0 :: c1 :: ((r' :: rs') ++ (w :: w' :: ws'))) := by
              have h1 := List.Perm.cons c0 (List.Perm.cons c1
                (List.perm_middle (a := w) (l₁ := r' :: rs') (l₂ := w' :: ws')).symm)
              exact ((List.Perm.swap c0 w _).trans (List.Perm.cons c0 (List.Perm.swap c1 w _))).trans h1
            have hsub : (c0 :: c1 :: ((r' :: rs') ++ (w :: w' :: ws'))).Sublist
                (c0 :: c1 :: ((a :: r' :: rs') ++ (w :: w' :: ws'))) :=
              List.Sublist.cons₂ _ (List.Sublist.cons₂ _ ((List.sublist_cons_self a _).append (List.Sublist.refl _)))
            exact (List.nodup_cons.mp (hperm.nodup_iff.mpr (hsub.nodup hnd))).1
          have ha_not_ws : a ∉ w' :: ws' := by
            have hsub : (a :: (w' :: ws')).Sublist (c0 :: c1 :: ((a :: r' :: rs') ++ (w :: w' :: ws'))) := by
              simp only [List.cons_append, List.append_assoc]
              exact List.Sublist.cons _ (List.Sublist.cons _ (List.Sublist.cons₂ _
                (List.Sublist.cons _ (List.sublist_append_of_sublist_right (List.Sublist.cons _ (List.Sublist.refl _))))))
            exact (List.nodup_cons.mp (hsub.nodup hnd)).1
          have hr'_not_ws : r' ∉ w' :: ws' := by
            have hsub : (r' :: (w' :: ws')).Sublist (c0 :: c1 :: ((a :: r' :: rs') ++ (w :: w' :: ws'))) := by
              simp only [List.cons_append, List.append_assoc]
              exact List.Sublist.cons _ (List.Sublist.cons _ (List.Sublist.cons _
                (List.Sublist.cons₂ _ (List.sublist_append_of_sublist_right (List.Sublist.cons _ (List.Sublist.refl _))))))
            exact (List.nodup_cons.mp (hsub.nodup hnd)).1
          have hc0_not_ws : c0 ∉ w' :: ws' := by
            have h := (List.nodup_cons.mp hnd).1; intro hm; apply h; simp [hm]
          have hc1_not_ws : c1 ∉ w' :: ws' := by
            have h := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1; intro hm; apply h; simp [hm]
          have hw'_not_ws' : w' ∉ ws' := by
            have hsub : (w' :: ws').Sublist (c0 :: c1 :: ((a :: r' :: rs') ++ (w :: w' :: ws'))) :=
              List.Sublist.cons _ (List.Sublist.cons _ (List.sublist_append_of_sublist_right
                (List.sublist_cons_self w _)))
            exact (List.nodup_cons.mp (hsub.nodup hnd)).1
          set pre : Program := [.CX a w, .CX r' w, .CX c0 w, .CX c1 w]
          set recP := sqRow1InvAux c0 c1 (r' :: rs') (w' :: ws') false
          set measW' : Program :=
            if isFirst then
              [.measureX w' [] [.Z c1, .CZ a r', .CZ a c0, .CZ c1 r', .CZ c1 c0]]
            else
              [.measureX w' [] [.CZ a w, .CZ a r', .CZ a c0, .CZ a c1,
                                .CZ w r', .CZ w c0, .CZ w c1]]
          have hpre_m : measurementCount pre = 0 := rfl
          set s1 := run pre [] s
          have hs1_out : ∀ u, u ≠ w → s1.basis u = s.basis u := fun u hu => by
            simp [s1, pre, run, writeBit_ne _ hu]
          have hs1_w : s1.basis w = cin := by
            simp only [s1, pre, run, writeBit_self, writeBit_ne _ hc1w, writeBit_ne _ hc0w,
              writeBit_ne _ hr'w, writeBit_ne _ haw]
            rw [hchain.1, hU.1, hrest_eq a (by simp), hrest_eq r' (by simp),
                hrest_eq c0 (by simp), hrest_eq c1 (by simp)]
            cases b0 a <;> cases b0 r' <;> cases b0 c0 <;> cases b0 c1 <;> cases cin <;> rfl
          have hs1_chain : AddGidneyChain (r' :: rs') (w' :: ws').dropLast b0
              (maj (b0 a) (b0 w) cin) s1.basis ((w' :: ws').getLastD 0) := by
            rw [hdl2]
            have htr : ∀ (l1 l2 : List Wire) (k : Bool),
                (∀ u ∈ l2, u ≠ w) → (w' :: ws').getLastD 0 ≠ w →
                AddGidneyChain l1 l2 b0 k s.basis ((w' :: ws').getLastD 0) →
                AddGidneyChain l1 l2 b0 k s1.basis ((w' :: ws').getLastD 0) := by
              intro l1
              induction l1 with
              | nil => intro _ _ _ _ hc; cases ‹List Wire› <;> exact hc
              | cons x xs' ihc =>
                intro l2 k hne2 hgl hc
                cases xs' with
                | nil =>
                  cases l2 with
                  | nil => exact hc
                  | cons y ys =>
                    cases ys with
                    | cons _ _ => exact hc
                    | nil =>
                      simp only [AddGidneyChain] at hc ⊢
                      rw [hs1_out y (hne2 y List.mem_cons_self), hs1_out _ hgl]; exact hc
                | cons x' xs'' =>
                  cases l2 with
                  | nil => exact hc
                  | cons y ys =>
                    cases ys with
                    | nil => exact hc
                    | cons y' ys' =>
                      simp only [AddGidneyChain] at hc ⊢
                      exact ⟨by rw [hs1_out y (hne2 y List.mem_cons_self)]; exact hc.1,
                        ihc (y' :: ys') _ (fun u hu => hne2 u (List.mem_cons_of_mem _ hu)) hgl hc.2⟩
            exact htr (r' :: rs') (w' :: wt) _
              (fun u hu he => hw_not_next (by
                have hmem : u ∈ w' :: ws' := List.dropLast_subset (w' :: ws') (hdl2 ▸ hu)
                rw [← he]; simp only [List.mem_cons, List.mem_append] at hmem ⊢; tauto))
              (fun he => hw_not_next (by
                have hmem : (w' :: ws').getLastD 0 ∈ w' :: ws' := getLastD_mem (w' :: ws') (List.cons_ne_nil _ _)
                rw [← he]; simp only [List.mem_cons, List.mem_append] at hmem ⊢; tauto))
              hchain.2
          have hsplit : run (sqRow1InvAux c0 c1 (a :: r' :: rs') (w :: w' :: ws') isFirst) m s =
              run measW' (m.drop (measurementCount recP)) (run recP (m.take (measurementCount recP)) s1) := by
            rw [sqRow1InvAux, List.append_assoc, run_append, hpre_m, List.take_zero, List.drop_zero, run_append]
          rw [hsplit]
          set s2 := run recP (m.take (measurementCount recP)) s1
          have hrec := ih (w' :: ws') false hnd_next s1 (m.take (measurementCount recP))
            (maj (b0 a) (b0 w) cin)
            (fun u hu => (hs1_out u (fun he => hw_not_next (by rw [← he]; simp only [List.mem_cons, List.mem_append] at hu ⊢; tauto))).trans
              (hrest_eq u (by simp only [List.mem_cons] at hu ⊢; tauto)))
            (by rw [hdl2]; exact hU.2) hs1_chain (by intro h; cases h)
          obtain ⟨hp2, hw'2, hzs2, hout2⟩ := hrec
          have hp2' : s2.phase = s.phase := hp2
          have hw'2' : s2.basis w' = maj (b0 a) (b0 w) cin := hw'2
          have hzs2' : AllZero ws' s2.basis := hzs2
          have hout2' : ∀ u ∉ w' :: ws', s2.basis u = s1.basis u := hout2
          have hs2_w : s2.basis w = cin :=
            (hout2' w (fun hm => hw_not_next (by simp only [List.mem_cons, List.mem_append] at hm ⊢; tauto))).trans hs1_w
          have hs2_a : s2.basis a = b0 a :=
            (hout2' a ha_not_ws).trans ((hs1_out a haw).trans (hrest_eq a (by simp)))
          have hs2_r' : s2.basis r' = b0 r' :=
            (hout2' r' hr'_not_ws).trans ((hs1_out r' hr'w).trans (hrest_eq r' (by simp)))
          have hs2_c0 : s2.basis c0 = b0 c0 :=
            (hout2' c0 hc0_not_ws).trans ((hs1_out c0 hc0w).trans (hrest_eq c0 (by simp)))
          have hs2_c1 : s2.basis c1 = b0 c1 :=
            (hout2' c1 hc1_not_ws).trans ((hs1_out c1 hc1w).trans (hrest_eq c1 (by simp)))
          refine ⟨?_, ?_, ?_, ?_⟩
          · cases isFirst with
            | true =>
              have hc : cin = b0 c1 := hcin rfl
              simp only [measW', ↓reduceIte, run, measureAndCorrect, correct]
              cases hm : (m.drop (measurementCount recP)).headD false
              · simp only [Bool.false_eq_true, ↓reduceIte, correct, Bool.false_and, Bool.xor_false, hp2']
              · simp only [↓reduceIte, correct, writeBit_ne _ hc1w', writeBit_ne _ haw',
                  writeBit_ne _ hr'w', writeBit_ne _ hc0w', hw'2', hU.1, hc,
                  hs2_a, hs2_r', hs2_c0, hs2_c1, hp2', maj]
                cases s.phase <;> cases b0 a <;> cases b0 r' <;> cases b0 c0 <;> cases b0 c1 <;> rfl
            | false =>
              simp only [measW', Bool.false_eq_true, ↓reduceIte, run, measureAndCorrect, correct]
              cases hm : (m.drop (measurementCount recP)).headD false
              · simp only [Bool.false_eq_true, ↓reduceIte, correct, Bool.false_and, Bool.xor_false, hp2']
              · simp only [↓reduceIte, correct, writeBit_ne _ hc1w', writeBit_ne _ haw',
                  writeBit_ne _ hr'w', writeBit_ne _ hc0w', writeBit_ne _ hww', hw'2', hU.1,
                  hs2_w, hs2_a, hs2_r', hs2_c0, hs2_c1, hp2', maj]
                cases s.phase <;> cases b0 a <;> cases b0 r' <;> cases b0 c0 <;> cases b0 c1 <;> cases cin <;> rfl
          · cases isFirst <;> simp only [measW', ↓reduceIte, Bool.false_eq_true, run, measureAndCorrect,
              correct_basis, writeBit_ne _ hww', hs2_w]
          · intro u hu
            simp only [List.mem_cons] at hu
            rcases hu with rfl | hrest
            · cases isFirst <;> simp only [measW', ↓reduceIte, Bool.false_eq_true, run, measureAndCorrect,
                correct_basis, writeBit_self]
            · have huw' : u ≠ w' := fun he => hw'_not_ws' (he ▸ hrest)
              cases isFirst <;> simp only [measW', ↓reduceIte, Bool.false_eq_true, run, measureAndCorrect,
                correct_basis, writeBit_ne _ huw', hzs2' u hrest]
          · intro u hu
            simp only [List.mem_cons, not_or] at hu
            cases isFirst <;>
              simp only [measW', ↓reduceIte, Bool.false_eq_true, run, measureAndCorrect, correct_basis,
                writeBit_ne _ hu.2.1, hout2' u (by simp [hu.2.1, hu.2.2]), hs1_out u hu.1]

theorem sqRow1InvAux_counts (c0 c1 : Wire) (rest row : List Wire) (isFirst : Bool)
    (hlen : row.length = rest.length + 1) (hne : rest ≠ []) :
    progCounts (sqRow1InvAux c0 c1 rest row isFirst) =
      if isFirst then
        if rest.length = 1 then ⟨0, 1, 5⟩
        else ⟨0, rest.length, 12 * rest.length - 5⟩
      else
        ⟨0, rest.length, 12 * rest.length - 3⟩ := by
  induction rest generalizing row isFirst with
  | nil => exact absurd rfl hne
  | cons a rs ih =>
    cases rs with
    | nil =>
      cases row with
      | nil => simp at hlen
      | cons w ws =>
        cases ws with
        | nil => simp at hlen
        | cons wTop ws' =>
          cases ws' with
          | cons _ _ => simp at hlen
          | nil => cases isFirst <;> rfl
    | cons r' rs' =>
      cases row with
      | nil => simp at hlen
      | cons w ws =>
        cases ws with
        | nil => simp at hlen
        | cons w' ws' =>
          have hrec := ih (w' :: ws') false (by simp at hlen ⊢; omega) (List.cons_ne_nil _ _)
          have hpre : progCounts [.CX a w, .CX r' w, .CX c0 w, .CX c1 w] = ⟨0, 0, 4⟩ := rfl
          cases isFirst with
          | true =>
            have hmw : progCounts [.measureX w' [] [.Z c1, .CZ a r', .CZ a c0, .CZ c1 r', .CZ c1 c0]] = ⟨0, 1, 6⟩ := rfl
            rw [sqRow1InvAux, progCounts_append, progCounts_append, hpre, hrec]
            simp only [Bool.false_eq_true, ↓reduceIte, hmw]
            have hne2 : (a :: r' :: rs').length ≠ 1 := by simp
            simp only [hne2, ↓reduceIte, Counts.add, List.length_cons]
            congr 1 <;> omega
          | false =>
            have hmw : progCounts [.measureX w' [] [.CZ a w, .CZ a r', .CZ a c0, .CZ a c1,
                .CZ w r', .CZ w c0, .CZ w c1]] = ⟨0, 1, 8⟩ := rfl
            rw [sqRow1InvAux, progCounts_append, progCounts_append, hpre, hrec]
            simp only [Bool.false_eq_true, ↓reduceIte, hmw, Counts.add, List.length_cons]
            congr 1 <;> omega

theorem sqRow1InvAux_wires (c0 c1 : Wire) (rest row : List Wire) (isFirst : Bool) :
    wires (sqRow1InvAux c0 c1 rest row isFirst) ⊆ (c0 :: c1 :: (rest ++ row)).toFinset := by
  induction rest generalizing row isFirst with
  | nil => simp [sqRow1InvAux, wires]
  | cons a rs ih =>
    cases rs with
    | nil =>
      cases row with
      | nil => simp [sqRow1InvAux, wires]
      | cons w ws =>
        cases ws with
        | nil => simp [sqRow1InvAux, wires]
        | cons wTop ws' =>
          cases ws' with
          | cons _ _ => simp [sqRow1InvAux, wires]
          | nil =>
            intro u hu
            cases isFirst <;>
              (simp [sqRow1InvAux, wires, Instr.wires, correctionWires] at hu;
               simp only [List.mem_toFinset, List.mem_cons, List.mem_append, List.mem_singleton];
               rcases hu with rfl | rfl | rfl | rfl <;> tauto)
    | cons r' rs' =>
      cases row with
      | nil => simp [sqRow1InvAux, wires]
      | cons w ws =>
        cases ws with
        | nil => simp [sqRow1InvAux, wires]
        | cons w' ws' =>
          intro u hu
          simp only [sqRow1InvAux, wires_append, Finset.mem_union] at hu
          rcases hu with (h1 | h2) | h3
          · simp [wires, Instr.wires] at h1
            simp only [List.mem_toFinset, List.mem_cons, List.mem_append]
            rcases h1 with rfl | rfl | rfl | rfl | rfl <;> tauto
          · have hm := ih (w' :: ws') false h2
            simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢; tauto
          · cases isFirst <;>
              (simp [wires, Instr.wires, correctionWires] at h3;
               simp only [List.mem_toFinset, List.mem_cons, List.mem_append];
               rcases h3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> tauto)

theorem sqRow1InvAux_physical (c0 c1 : Wire) (rest row : List Wire) (isFirst : Bool)
    (hnd : (c0 :: c1 :: (rest ++ row)).Nodup) :
    GatePhysical (sqRow1InvAux c0 c1 rest row isFirst) := by
  induction rest generalizing row isFirst with
  | nil => exact gatePhysical_nil
  | cons a rs ih =>
    cases rs with
    | nil =>
      cases row with
      | nil => exact gatePhysical_nil
      | cons w ws =>
        cases ws with
        | nil => exact gatePhysical_nil
        | cons wTop ws' =>
          cases ws' with
          | cons _ _ => exact gatePhysical_nil
          | nil =>
            obtain ⟨⟨hc1a, hc1w, _⟩, ⟨haw, _⟩, _⟩ := nodup4 (List.nodup_cons.mp hnd).2
            cases isFirst with
            | true =>
              simp only [sqRow1InvAux, ↓reduceIte]
              exact gatePhysical_cons haw (gatePhysical_cons trivial (gatePhysical_cons hc1w
                (gatePhysical_cons ⟨(fun _ h => nomatch h), (fun c hc => by
                  simp only [List.mem_singleton] at hc; subst hc; exact trivial)⟩ gatePhysical_nil)))
            | false =>
              simp only [sqRow1InvAux, Bool.false_eq_true, ↓reduceIte]
              exact gatePhysical_cons haw (gatePhysical_cons trivial (gatePhysical_cons hc1w
                (gatePhysical_cons ⟨(fun _ h => nomatch h), (fun c hc => by
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hc
                  rcases hc with rfl | rfl | rfl | rfl | rfl
                  · exact trivial
                  · exact trivial
                  · exact hc1a.symm
                  · exact haw
                  · exact hc1w)⟩ gatePhysical_nil)))
    | cons r' rs' =>
      cases row with
      | nil => exact gatePhysical_nil
      | cons w ws =>
        cases ws with
        | nil => exact gatePhysical_nil
        | cons w' ws' =>
          have hnd_next : (c0 :: c1 :: ((r' :: rs') ++ (w' :: ws'))).Nodup :=
            (List.Sublist.cons₂ _ (List.Sublist.cons₂ _
              ((List.sublist_cons_self a _).append (List.sublist_cons_self w _)))).nodup hnd
          have hsub5 : [c0, c1, a, r', w].Sublist (c0 :: c1 :: ((a :: r' :: rs') ++ (w :: w' :: ws'))) := by
            simp only [List.cons_append, List.append_assoc]
            exact List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.cons₂ _
              (List.Sublist.cons₂ _ (List.sublist_append_of_sublist_right
                (List.Sublist.cons₂ _ (List.nil_sublist _))))))
          have hnd5 := hsub5.nodup hnd
          have hc0a : c0 ≠ a := fun he => (List.nodup_cons.mp hnd5).1 (by simp [he])
          have hc0r' : c0 ≠ r' := fun he => (List.nodup_cons.mp hnd5).1 (by simp [he])
          have hc0w : c0 ≠ w := fun he => (List.nodup_cons.mp hnd5).1 (by simp [he])
          obtain ⟨⟨hc1a, hc1r', hc1w⟩, ⟨har', haw⟩, hr'w⟩ := nodup4 (List.nodup_cons.mp hnd5).2
          simp only [sqRow1InvAux]
          apply gatePhysical_append (gatePhysical_append _ (ih (w' :: ws') false hnd_next)) _
          · exact gatePhysical_cons haw (gatePhysical_cons hr'w
              (gatePhysical_cons hc0w (gatePhysical_cons hc1w gatePhysical_nil)))
          · cases isFirst with
            | true =>
              simp only [↓reduceIte]
              exact gatePhysical_cons ⟨(fun _ h => nomatch h), (fun c hc => by
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hc
                rcases hc with rfl | rfl | rfl | rfl | rfl
                · exact trivial
                · exact har'
                · exact hc0a.symm
                · exact hc1r'
                · exact fun he => (List.nodup_cons.mp hnd5).1 (by simp [he]))⟩ gatePhysical_nil
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact gatePhysical_cons ⟨(fun _ h => nomatch h), (fun c hc => by
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hc
                rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact haw
                · exact har'
                · exact hc0a.symm
                · exact hc1a.symm
                · exact hr'w.symm
                · exact hc0w.symm
                · exact hc1w.symm)⟩ gatePhysical_nil

theorem sqRow1Inv0T_counts (c0 c1 : Wire) (rest row : List Wire)
    (hlen : row.length = rest.length + 1) (hne : rest ≠ []) :
    progCounts (sqRow1Inv0T c0 c1 rest row) =
      if rest.length = 1 then ⟨0, 1, 10⟩
      else ⟨0, rest.length, 17 * rest.length - 5⟩ := by
  cases row with
  | nil => simp at hlen
  | cons w0 ws =>
    have h1 := xorWhenFalse_counts c1 (w0 :: ws)
    have h2 := sqRow1InvAux_counts c0 c1 rest (w0 :: ws) true hlen hne
    have h3 : progCounts [.CX c1 w0] = ⟨0, 0, 1⟩ := rfl
    have h4 := row0InitLoop_counts c0 (rest.drop 1) ((w0 :: ws).take (rest.length - 1))
      (by simp [hlen]; omega)
    rw [sqRow1Inv0T, progCounts_append, progCounts_append, progCounts_append, h1, h2, h3, h4]
    simp only [↓reduceIte, List.length_cons, List.length_drop]
    have hws_l : ws.length = rest.length := by simp only [List.length_cons] at hlen; omega
    have hpos : 1 ≤ rest.length := Nat.pos_of_ne_zero (fun h => hne (List.eq_nil_of_length_eq_zero h))
    by_cases hr1 : rest.length = 1
    · simp [hr1, hws_l, Counts.add]
    · simp only [hr1, ↓reduceIte, Counts.add]
      congr 1 <;> omega

theorem sqRow1Inv0T_wires (c0 c1 : Wire) (rest row : List Wire) :
    wires (sqRow1Inv0T c0 c1 rest row) ⊆ (c0 :: c1 :: (rest ++ row)).toFinset := by
  cases row with
  | nil => simp [sqRow1Inv0T, wires]
  | cons w0 ws =>
    intro u hu
    simp only [sqRow1Inv0T, wires_append, Finset.mem_union] at hu
    rcases hu with ((h1 | h2) | h3) | h4
    · have hm := xorWhenFalse_wires c1 (w0 :: ws) h1
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢; tauto
    · exact sqRow1InvAux_wires c0 c1 rest (w0 :: ws) true h2
    · simp [wires, Instr.wires] at h3
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append]
      rcases h3 with rfl | rfl <;> tauto
    · have hm := row0InitLoop_wires c0 (rest.drop 1) ((w0 :: ws).take (rest.length - 1)) h4
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢
      rcases hm with rfl | hr | hw
      · left; rfl
      · right; right; left; exact List.mem_of_mem_drop hr
      · right; right; right; exact List.mem_cons.mp (List.mem_of_mem_take hw)

theorem sqRow1Inv0T_physical (c0 c1 : Wire) (rest row : List Wire)
    (hnd : (c0 :: c1 :: (rest ++ row)).Nodup) :
    GatePhysical (sqRow1Inv0T c0 c1 rest row) := by
  cases row with
  | nil => exact gatePhysical_nil
  | cons w0 ws =>
    have hc1_not_row : c1 ∉ w0 :: ws := by
      have h := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1
      intro hm; apply h; simp [hm]
    have hc1w0 : c1 ≠ w0 := fun he => hc1_not_row (by simp [he])
    have hnd_r0 : (c0 :: (rest.drop 1 ++ (w0 :: ws).take (rest.length - 1))).Nodup := by
      have hsub : (c0 :: (rest.drop 1 ++ (w0 :: ws).take (rest.length - 1))).Sublist
          (c0 :: c1 :: (rest ++ (w0 :: ws))) :=
        List.Sublist.cons₂ _ (List.Sublist.cons _
          ((List.drop_sublist 1 rest).append (List.take_sublist _ (w0 :: ws))))
      exact hsub.nodup hnd
    simp only [sqRow1Inv0T]
    exact gatePhysical_append
      (gatePhysical_append
        (gatePhysical_append (xorWhenFalse_physical c1 (w0 :: ws) hc1_not_row)
          (sqRow1InvAux_physical c0 c1 rest (w0 :: ws) true hnd))
        (gatePhysical_cons hc1w0 gatePhysical_nil))
      (row0InitLoop_physical c0 (rest.drop 1) ((w0 :: ws).take (rest.length - 1)) hnd_r0)

theorem sqRow1Inv0T_cancel (c0 c1 : Wire) (rest row cs : List Wire)
    (hlen : row.length = rest.length + 1) (hne : rest ≠ [])
    (hcs : rest.length - 1 ≤ cs.length)
    (hnd : (c0 :: c1 :: (rest ++ row ++ cs)).Nodup)
    (s : State) (m1 m2 : List Bool)
    (hpre : Row1Pre c0 rest row s.basis) (hcs0 : AllZero cs s.basis) :
    let rowLo := row.dropLast
    let rowTop := row.getLastD 0
    let row1Make := xorWhenFalse c1 rowLo ++
      addGidney rest rowLo cs (some c1) (some rowTop) ++ xorWhenFalse c1 row
    run (sqRow1Inv0T c0 c1 rest row) m2 (run row1Make m1 s) = s := by
  intro rowLo rowTop row1Make
  cases row with
  | nil => simp at hlen
  | cons w0 ws =>
    have hrow_eq : w0 :: ws = rowLo ++ [rowTop] :=
      (dropLast_append_getLastD (w0 :: ws) (List.cons_ne_nil w0 ws)).symm
    have hlo_len : rowLo.length = rest.length := by
      have := congrArg List.length hrow_eq; simp at this hlen; omega
    have hnd_inv : (c0 :: c1 :: (rest ++ (w0 :: ws))).Nodup :=
      (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.sublist_append_left _ _))).nodup hnd
    have hnd_xwf_row : (c1 :: (w0 :: ws)).Nodup := by
      have hsub : (c1 :: (w0 :: ws)).Sublist (c0 :: c1 :: (rest ++ (w0 :: ws) ++ cs)) :=
        List.Sublist.cons _ (List.Sublist.cons₂ _
          ((List.sublist_append_of_sublist_right (List.Sublist.refl _)).trans (List.sublist_append_left _ _)))
      exact hsub.nodup hnd
    have hnd_xwf_lo : (c1 :: rowLo).Nodup :=
      (List.Sublist.cons₂ _ (List.dropLast_sublist _)).nodup hnd_xwf_row
    have hnd_add : (rest ++ rowLo ++ cs ++ (some c1).toList ++ (some rowTop).toList).Nodup := by
      have hperm : List.Perm (rest ++ rowLo ++ cs ++ [c1] ++ [rowTop])
          (c1 :: (rest ++ (rowLo ++ [rowTop]) ++ cs)) := by
        have h1 : List.Perm (rest ++ rowLo ++ cs ++ [c1] ++ [rowTop])
            (c1 :: (rest ++ rowLo ++ cs ++ [rowTop])) := by
          simp only [List.append_assoc]
          have hp := List.perm_middle (a := c1) (l₁ := rest ++ rowLo ++ cs) (l₂ := [rowTop])
          simpa only [List.append_assoc] using hp
        have h2 : List.Perm (rest ++ rowLo ++ cs ++ [rowTop])
            (rest ++ (rowLo ++ [rowTop]) ++ cs) := by
          simp only [List.append_assoc]
          refine List.Perm.append_left rest (List.Perm.append_left rowLo ?_)
          exact List.perm_append_singleton rowTop cs
        exact h1.trans (List.Perm.cons c1 h2)
      rw [← hrow_eq] at hperm
      exact hperm.nodup_iff.mpr (List.nodup_cons.mp hnd).2
    have hdisj_c : ∀ u ∈ c0 :: c1 :: rest, u ∉ w0 :: ws := by
      intro u hu hm
      have hnd_sep : ((c0 :: c1 :: rest) ++ (w0 :: ws)).Nodup := by
        simpa only [List.cons_append] using hnd_inv
      exact (List.nodup_append.mp hnd_sep).2.2 u hu u hm rfl
    have hdisj_cs : ∀ u ∈ cs, u ∉ w0 :: ws := by
      intro u hu hm
      have hnd_sep : ((w0 :: ws) ++ cs).Nodup :=
        (List.Sublist.cons _ (List.Sublist.cons _ (by
          simp only [List.append_assoc]; exact List.sublist_append_of_sublist_right (List.Sublist.refl _)))).nodup hnd
      exact (List.nodup_append.mp hnd_sep).2.2 u hm u hu rfl
    -- Step 1: cancel the outer `xorWhenFalse c1 (w0 :: ws)`!
    have hmx_lo : measurementCount (xorWhenFalse c1 rowLo) = 0 := by
      have h := xorWhenFalse_counts c1 rowLo; simp [progCounts] at h; exact h.2.1
    have hmx_row : measurementCount (xorWhenFalse c1 (w0 :: ws)) = 0 := by
      have h := xorWhenFalse_counts c1 (w0 :: ws); simp [progCounts] at h; exact h.2.1
    set s1 := run (xorWhenFalse c1 rowLo) [] s
    set s2 := run (addGidney rest rowLo cs (some c1) (some rowTop)) m1 s1
    have hmake_eq : run row1Make m1 s = run (xorWhenFalse c1 (w0 :: ws)) [] s2 := by
      dsimp only [row1Make]
      rw [List.append_assoc, run_append, hmx_lo, List.take_zero, List.drop_zero, run_append]
      have ht := run_take (addGidney rest rowLo cs (some c1) (some rowTop)) m1 s1
      rw [ht, ← run_take (xorWhenFalse c1 (w0 :: ws)), hmx_row, List.take_zero]
    rw [hmake_eq, sqRow1Inv0T, List.append_assoc, List.append_assoc, run_append, hmx_row,
      List.take_zero, List.drop_zero, xorWhenFalse_inv c1 (w0 :: ws) hnd_xwf_row s2 [] []]
    -- Now we run `sqRow1InvAux ... ++ [.CX c1 w0] ++ row0InitLoop ...` on `s2`!
    obtain ⟨hp1, hmem1, hout1⟩ := xorWhenFalse_spec c1 rowLo hnd_xwf_lo s []
    have hs1_cs0 : AllZero cs s1.basis := fun u hu =>
      (hout1 u (fun hm => hdisj_cs u hu (List.dropLast_subset _ hm))).trans (hcs0 u hu)
    have htop_not_lo : rowTop ∉ rowLo := by
      have hnd_r : (rowLo ++ [rowTop]).Nodup := hrow_eq ▸ (List.nodup_cons.mp hnd_xwf_row).2
      exact fun hm => (List.nodup_append.mp hnd_r).2.2 rowTop hm rowTop (by simp) rfl
    have htop0 : s.basis rowTop = false := by
      have hgen : ∀ (rs' r' : List Wire), r'.length = rs'.length + 1 → rs' ≠ [] →
          Row1Pre c0 rs' r' s.basis → s.basis (r'.getLastD 0) = false := by
        intro rs'
        induction rs' with
        | nil => intro _ _ h; exact absurd rfl h
        | cons a rs'' ihr =>
          intro r' hl _ hpr
          cases rs'' with
          | nil =>
            cases r' with
            | nil => simp at hl
            | cons w ws' =>
              cases ws' with
              | nil => simp at hl
              | cons wt ws'' =>
                cases ws'' with
                | cons _ _ => simp at hl
                | nil => exact hpr.2
          | cons r'2 rs''' =>
            cases r' with
            | nil => simp at hl
            | cons w ws' =>
              cases ws' with
              | nil => simp at hl
              | cons w1 ws'' =>
                have hgl : (w :: w1 :: ws'').getLastD 0 = (w1 :: ws'').getLastD 0 := by cases ws'' <;> rfl
                rw [hgl]
                exact ihr (w1 :: ws'') (by simp at hl ⊢; omega) (List.cons_ne_nil _ _) hpr.2
      exact hgen rest (w0 :: ws) hlen hne hpre
    have hs1_top0 : ∀ co, some rowTop = some co → s1.basis co = false := by
      intro co hce; injection hce with hce; subst hce
      exact (hout1 rowTop htop_not_lo).trans htop0
    obtain ⟨hp2, hval2, hout2⟩ := addGidney_spec rest rowLo cs (some c1) (some rowTop)
      hnd_add (by intro h; rw [h] at hlo_len; exact hne (List.eq_nil_of_length_eq_zero hlo_len.symm))
      (by omega) (by omega) s1 m1 hs1_cs0 hs1_top0
    dsimp only at hval2
    have hchain2 : AddGidneyChain rest rowLo s1.basis (s1.basis c1) s2.basis rowTop :=
      addGidneyChain_of_regValue rest rowLo s1.basis s2.basis (s1.basis c1) rowTop
        hlo_len.symm hne hval2
    have hs1_rest : ∀ u ∈ c0 :: c1 :: rest, s1.basis u = s.basis u := fun u hu =>
      hout1 u (fun hm => hdisj_c u hu (List.dropLast_subset _ hm))
    have hs2_rest : ∀ u ∈ c0 :: c1 :: rest, s2.basis u = s1.basis u := fun u hu =>
      hout2 u (fun hm => hdisj_c u hu (by rw [hrow_eq]; exact hm))
    have hU1 : Row1U c0 c1 rest rowLo s1.basis := by
      have hgen : ∀ (rs' r' : List Wire),
          r'.length = rs'.length + 1 → rs' ≠ [] →
          Row1Pre c0 rs' r' s.basis →
          (∀ u ∈ r'.dropLast, s1.basis u = (s.basis u ^^ !s.basis c1)) →
          (∀ u ∈ c0 :: c1 :: rs', s1.basis u = s.basis u) →
          Row1U c0 c1 rs' r'.dropLast s1.basis := by
        intro rs'
        induction rs' with
        | nil => intro _ _ h; exact absurd rfl h
        | cons a rs'' ihr =>
          intro r' hl _ hpr hfl hre
          cases rs'' with
          | nil =>
            cases r' with
            | nil => simp at hl
            | cons w ws' =>
              cases ws' with
              | nil => simp at hl
              | cons wt ws'' =>
                cases ws'' with
                | cons _ _ => simp at hl
                | nil =>
                  simp only [List.dropLast, Row1U, Row1Pre] at hpr ⊢
                  rw [hfl w (by simp), hpr.1, hre c1 (by simp)]
                  cases s.basis c1 <;> rfl
          | cons r2 rs''' =>
            cases r' with
            | nil => simp at hl
            | cons w ws' =>
              cases ws' with
              | nil => simp at hl
              | cons w1 ws'' =>
                have hdl : (w :: w1 :: ws'').dropLast = w :: (w1 :: ws'').dropLast := rfl
                rw [hdl]; simp only [Row1U, Row1Pre] at hpr ⊢
                refine ⟨?_, ihr (w1 :: ws'') (by simp at hl ⊢; omega) (List.cons_ne_nil _ _) hpr.2
                  (fun u hu => hfl u (by rw [hdl]; exact List.mem_cons_of_mem _ hu))
                  (fun u hu => hre u (by simp only [List.mem_cons] at hu ⊢; tauto))⟩
                rw [hfl w (by rw [hdl]; simp), hpr.1, hre r2 (by simp), hre c0 (by simp), hre c1 (by simp)]
                cases s.basis r2 <;> cases s.basis c0 <;> cases s.basis c1 <;> rfl
      exact hgen rest (w0 :: ws) hlen hne hpre (fun u hu => hmem1 u hu) hs1_rest
    rw [run_append]
    set auxP := sqRow1InvAux c0 c1 rest (w0 :: ws) true
    set s3 := run auxP (m2.take (measurementCount auxP)) s2
    have haux := sqRow1InvAux_spec c0 c1 rest (w0 :: ws) true hnd_inv s1.basis s2
      (m2.take (measurementCount auxP)) (s1.basis c1) hs2_rest hU1 hchain2 (fun _ => rfl)
    obtain ⟨hp3, hw0_3, hzs3, hout3⟩ := haux
    have hw0_3' : s3.basis w0 = s1.basis c1 := hw0_3
    have hs3_c1 : s3.basis c1 = s.basis c1 :=
      (hout3 c1 (hdisj_c c1 (by simp))).trans ((hs2_rest c1 (by simp)).trans (hs1_rest c1 (by simp)))
    have hmcx : measurementCount [.CX c1 w0] = 0 := rfl
    rw [run_append, hmcx, List.take_zero, List.drop_zero]
    set s4 := run [.CX c1 w0] [] s3
    have hc1w0 : c1 ≠ w0 := fun he => hdisj_c c1 (by simp) (by simp [he])
    have hs4_allZero : AllZero (w0 :: ws) s4.basis := by
      intro u hu
      simp only [List.mem_cons] at hu
      rcases hu with rfl | hrest
      · simp only [s4, run, writeBit_self, hw0_3', hs3_c1, hs1_rest c1 (by simp), Bool.xor_self]
      · have huw0 : u ≠ w0 := fun he => (List.nodup_cons.mp (List.nodup_cons.mp hnd_xwf_row).2).1 (he ▸ hrest)
        simp only [s4, run, writeBit_ne _ huw0]
        exact hzs3 u hrest
    have hs4_out : ∀ u, u ∉ w0 :: ws → s4.basis u = s.basis u := fun u hu => by
      have huw0 : u ≠ w0 := fun he => hu (by simp [he])
      simp only [s4, run, writeBit_ne _ huw0]
      rw [hout3 u hu, hout2 u (by simp only [Option.toList_some]; rw [← hrow_eq]; exact hu),
          hout1 u (fun hm => hu (List.dropLast_subset _ hm))]
    have hnd_r0 : (c0 :: (rest.drop 1 ++ (w0 :: ws).take (rest.length - 1))).Nodup :=
      (List.Sublist.cons₂ _ (List.Sublist.cons _
        ((List.drop_sublist 1 rest).append (List.take_sublist _ (w0 :: ws))))).nodup hnd_inv
    have hr0_len : (rest.drop 1).length = ((w0 :: ws).take (rest.length - 1)).length := by
      simp [hlen]; omega
    obtain ⟨hp5, hout5, hbits5, _⟩ :=
      row0InitLoop_spec c0 (rest.drop 1) ((w0 :: ws).take (rest.length - 1)) hr0_len hnd_r0 s4
        (m2.drop (measurementCount auxP)) (fun u hu => hs4_allZero u (List.mem_of_mem_take hu))
    apply state_ext
    · exact hp5.trans (hp3.trans (hp2.trans hp1))
    · intro u
      by_cases hu : u ∈ w0 :: ws
      · -- u is in w0 :: ws: either in prefix (restored by Row0Bits) or in last 2 bits (0 by Row1Pre)!
        have hpre_eq : ∀ (rs' r' : List Wire) (b_out : BasisState),
            r'.length = rs'.length + 1 → rs' ≠ [] →
            Row1Pre c0 rs' r' s.basis →
            Row0Bits c0 (rs'.drop 1) (r'.take (rs'.length - 1)) s4.basis b_out →
            (∀ x ∈ r'.drop (rs'.length - 1), b_out x = false) →
            (∀ x ∈ c0 :: rs', s4.basis x = s.basis x) →
            ∀ x ∈ r', b_out x = s.basis x := by
          intro rs'
          induction rs' with
          | nil => intro _ _ _ h; exact absurd rfl h
          | cons a rs'' ihr =>
            intro r' b_out hl _ hpr hb0 hdz hs4c x hx
            cases rs'' with
            | nil =>
              cases r' with
              | nil => simp at hl
              | cons w ws' =>
                cases ws' with
                | nil => simp at hl
                | cons wt ws'' =>
                  cases ws'' with
                  | cons _ _ => simp at hl
                  | nil =>
                    simp only [List.length_singleton, Nat.sub_self, List.drop_zero] at hdz
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
                    rcases hx with rfl | rfl
                    · exact (hdz x (by simp)).trans hpr.1.symm
                    · exact (hdz x (by simp)).trans hpr.2.symm
            | cons r2 rs''' =>
              cases r' with
              | nil => simp at hl
              | cons w ws' =>
                cases ws' with
                | nil => simp at hl
                | cons w1 ws'' =>
                  simp only [List.length_cons, Nat.add_sub_cancel, List.take_succ_cons,
                    List.drop_succ_cons, List.drop_zero, Row0Bits, Row1Pre] at hb0 hpr hdz
                  rcases List.mem_cons.mp hx with rfl | hrest
                  · rw [hb0.1, hs4c r2 (by simp), hs4c c0 (by simp), hpr.1]
                  · exact ihr (w1 :: ws'') b_out (by simp at hl ⊢; omega) (List.cons_ne_nil _ _)
                      hpr.2 hb0.2 hdz (fun y hy => hs4c y (by simp only [List.mem_cons] at hy ⊢; tauto))
                      x hrest
        exact hpre_eq rest (w0 :: ws) _ hlen hne hpre hbits5
          (fun x hx => by
            have hx_not : x ∉ (w0 :: ws).take (rest.length - 1) := by
              have hnd_r : ((w0 :: ws).take (rest.length - 1) ++ (w0 :: ws).drop (rest.length - 1)).Nodup := by
                rw [List.take_append_drop]; exact (List.nodup_cons.mp hnd_xwf_row).2
              exact fun hm => (List.nodup_append.mp hnd_r).2.2 x hm x hx rfl
            rw [hout5 x hx_not]; exact hs4_allZero x (List.mem_of_mem_drop hx))
          (fun x hx => hs4_out x (hdisj_c x (by simp only [List.mem_cons] at hx ⊢; tauto))) u hu
      · rw [hout5 u (fun hm => hu (List.mem_of_mem_take hm)), hs4_out u hu]

/-! ## Section 3: Full-Held Triangular Rows (`triRowsKeepMake`/`Clear`) and `praw`/`ptri` -/

def triContrib : List Wire → BasisState → Nat
  | [], _ => 0
  | [_], _ => 0
  | ci :: rest, b =>
      (if b ci then regValue rest b + 1 else 2 ^ rest.length - regValue rest b) +
      4 * triContrib rest b

theorem two_mul_triContrib (xs : List Wire) (b : BasisState) (h : 1 ≤ xs.length) :
    2 * triContrib xs b + 2 ^ xs.length * regValue xs b =
      regValue xs b * regValue xs b + regValue xs b + 2 ^ xs.length * (2 ^ (xs.length - 1) - 1) := by
  induction xs with
  | nil => simp at h
  | cons c rest ih =>
    cases rest with
    | nil =>
      simp only [triContrib, regValue_cons, regValue_nil, List.length_singleton, pow_one,
        Nat.sub_self, pow_zero, Nat.mul_zero, Nat.add_zero]
      cases b c <;> decide
    | cons r rs =>
      have hih := ih (by simp)
      set L := (r :: rs).length
      have hL1 : 1 ≤ L := by simp [L]
      have hpowL : 2 ^ (L - 1) ≥ 1 := Nat.one_le_pow _ _ (by decide)
      have hpow2 : 2 ^ L = 2 * 2 ^ (L - 1) := by
        cases hL : L with
        | zero => omega
        | succ m => simp [pow_succ, Nat.mul_comm]
      have hlt : regValue (r :: rs) b < 2 ^ L := regValue_lt (r :: rs) b
      simp only [triContrib, regValue_cons, List.length_cons, Nat.add_sub_cancel]
      change 2 * ((if b c then regValue (r :: rs) b + 1 else 2 ^ L - regValue (r :: rs) b) +
          4 * triContrib (r :: rs) b) +
          2 ^ (L + 1) * (b2n (b c) + 2 * regValue (r :: rs) b) =
        (b2n (b c) + 2 * regValue (r :: rs) b) * (b2n (b c) + 2 * regValue (r :: rs) b) +
          (b2n (b c) + 2 * regValue (r :: rs) b) + 2 ^ (L + 1) * (2 ^ L - 1)
      have hpowS : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [pow_succ, Nat.mul_comm]
      set R := regValue (r :: rs) b
      set T := triContrib (r :: rs) b
      have hih' : 2 * T + 2 ^ L * R = R * R + R + 2 ^ L * (2 ^ (L - 1) - 1) := hih
      cases hbc : b c with
      | true =>
        simp only [↓reduceIte, b2n]
        zify [hpowL, hlt.le, Nat.one_le_pow L 2 (by decide)] at hih' hpow2 hpowS ⊢
        nlinarith
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, b2n]
        zify [hpowL, hlt.le, Nat.one_le_pow L 2 (by decide)] at hih' hpow2 hpowS ⊢
        nlinarith

def triRowsKeepMake : List Wire → List Wire → List Wire → Program
  | ci :: r :: rs, dstTail, pool =>
      let rest := r :: rs
      let L := rest.length
      let row := dstTail.take (L + 1)
      let rowLo := dstTail.take L
      let rowTop := (dstTail.drop L).headD 0
      let cs := pool.take (L - 1)
      (xorWhenFalse ci rowLo ++ addGidneyKeep rest rowLo cs ci rowTop ++ xorWhenFalse ci row) ++
      triRowsKeepMake rest (dstTail.drop 2) (pool.drop (L - 1))
  | _, _, _ => []

def triRowsKeepClear : List Wire → List Wire → List Wire → Program
  | ci :: r :: rs, dstTail, pool =>
      let rest := r :: rs
      let L := rest.length
      let row := dstTail.take (L + 1)
      let rowLo := dstTail.take L
      let rowTop := (dstTail.drop L).headD 0
      let cs := pool.take (L - 1)
      triRowsKeepClear rest (dstTail.drop 2) (pool.drop (L - 1)) ++
      (xorWhenFalse ci row ++ subGidneyKept0T rest rowLo cs ci rowTop ++ xorWhenFalse ci rowLo)
  | _, _, _ => []

def triCarryNeed (k : Nat) : Nat := (k - 1) * (k - 2) / 2
def triTofNeed (k : Nat) : Nat := k * (k - 1) / 2

theorem triCarryNeed_succ (k : Nat) (h : 1 ≤ k) :
    triCarryNeed (k + 1) = (k - 1) + triCarryNeed k := by
  by_cases h1 : k = 1
  · subst h1; rfl
  · unfold triCarryNeed
    have h2 : 2 ≤ k := by omega
    have ha : k * (k - 1) = 2 * (k - 1) + (k - 1) * (k - 2) := by
      zify [h, h2]; ring
    have hb : (k + 1 - 1) * (k + 1 - 2) = k * (k - 1) := by
      have : k + 1 - 1 = k := by omega
      have : k + 1 - 2 = k - 1 := by omega
      rw [‹k + 1 - 1 = k›, ‹k + 1 - 2 = k - 1›]
    rw [hb, ha]; omega

theorem triTofNeed_succ (k : Nat) (h : 1 ≤ k) :
    triTofNeed (k + 1) = k + triTofNeed k := by
  unfold triTofNeed
  have h1 : (k + 1) * k = 2 * k + k * (k - 1) := by
    zify [h]; ring
  have h2 : (k + 1) * (k + 1 - 1) = (k + 1) * k := by simp
  rw [h2, h1]; omega

theorem triRowsKeepMake_counts (xs dstTail pool : List Wire)
    (hdst : 2 * xs.length - 2 ≤ dstTail.length) (hpool : triCarryNeed xs.length ≤ pool.length) :
    progCounts (triRowsKeepMake xs dstTail pool) =
      ⟨triTofNeed xs.length, 0, 10 * triTofNeed xs.length + 2 * (xs.length - 1)⟩ := by
  induction xs generalizing dstTail pool with
  | nil => rfl
  | cons ci rest ih =>
    cases rest with
    | nil => simp [triRowsKeepMake, triTofNeed, progCounts, toffoliCount, measurementCount, Challenge.gateSlots]
    | cons r rs =>
      set L := (r :: rs).length
      have hL_eq : L = rs.length + 1 := rfl
      have hL : 1 ≤ L := by omega
      have hcs_len : (pool.take (L - 1)).length = L - 1 := by
        have hcn := triCarryNeed_succ L (by omega)
        have hp' : triCarryNeed (L + 1) ≤ pool.length := by simpa [L] using hpool
        simp only [List.length_take]; omega
      have hrow_len : (dstTail.take (L + 1)).length = L + 1 := by
        have hd' : 2 * (L + 1) - 2 ≤ dstTail.length := by simpa [L] using hdst
        simp only [List.length_take]; omega
      have hlo_len : (dstTail.take L).length = L := by
        have hd' : 2 * (L + 1) - 2 ≤ dstTail.length := by simpa [L] using hdst
        simp only [List.length_take]; omega
      have hrec := ih (dstTail.drop 2) (pool.drop (L - 1))
        (by simp only [List.length_drop, List.length_cons] at hdst ⊢; omega)
        (by
          have hcn2 := triCarryNeed_succ L (by omega)
          have hp' : triCarryNeed (L + 1) ≤ pool.length := by simpa [L] using hpool
          have htl : (pool.drop (L - 1)).length = pool.length - (L - 1) := List.length_drop
          change triCarryNeed L ≤ (pool.drop (L - 1)).length
          omega)
      rw [triRowsKeepMake, progCounts_append, progCounts_append, progCounts_append,
        xorWhenFalse_counts, addGidneyKeep_counts _ _ _ _ _ hlo_len.symm (List.cons_ne_nil _ _) hcs_len,
        xorWhenFalse_counts, hrec, hlo_len, hrow_len]
      have htf2 := triTofNeed_succ L (by omega)
      rw [show (ci :: r :: rs).length = L + 1 from rfl]
      change Counts.add (Counts.add (Counts.add ⟨0, 0, 2 * L⟩ ⟨L, 0, 6 * L⟩) ⟨0, 0, 2 * (L + 1)⟩)
          ⟨triTofNeed L, 0, 10 * triTofNeed L + 2 * (L - 1)⟩ =
        ⟨triTofNeed (L + 1), 0, 10 * triTofNeed (L + 1) + 2 * (L + 1 - 1)⟩
      simp only [Counts.add]
      congr 1 <;> omega

theorem triRowsKeepClear_counts (xs dstTail pool : List Wire)
    (hdst : 2 * xs.length - 2 ≤ dstTail.length) (hpool : triCarryNeed xs.length ≤ pool.length) :
    progCounts (triRowsKeepClear xs dstTail pool) =
      ⟨0, triTofNeed xs.length, 10 * triTofNeed xs.length + 2 * (xs.length - 1)⟩ := by
  induction xs generalizing dstTail pool with
  | nil => rfl
  | cons ci rest ih =>
    cases rest with
    | nil => simp [triRowsKeepClear, triTofNeed, progCounts, toffoliCount, measurementCount, Challenge.gateSlots]
    | cons r rs =>
      set L := (r :: rs).length
      have hL_eq : L = rs.length + 1 := rfl
      have hL : 1 ≤ L := by omega
      have hcs_len : (pool.take (L - 1)).length = L - 1 := by
        have hcn := triCarryNeed_succ L (by omega)
        have hp' : triCarryNeed (L + 1) ≤ pool.length := by simpa [L] using hpool
        simp only [List.length_take]; omega
      have hrow_len : (dstTail.take (L + 1)).length = L + 1 := by
        have hd' : 2 * (L + 1) - 2 ≤ dstTail.length := by simpa [L] using hdst
        simp only [List.length_take]; omega
      have hlo_len : (dstTail.take L).length = L := by
        have hd' : 2 * (L + 1) - 2 ≤ dstTail.length := by simpa [L] using hdst
        simp only [List.length_take]; omega
      have hrec := ih (dstTail.drop 2) (pool.drop (L - 1))
        (by simp only [List.length_drop, List.length_cons] at hdst ⊢; omega)
        (by
          have hcn2 := triCarryNeed_succ L (by omega)
          have hp' : triCarryNeed (L + 1) ≤ pool.length := by simpa [L] using hpool
          have htl : (pool.drop (L - 1)).length = pool.length - (L - 1) := List.length_drop
          change triCarryNeed L ≤ (pool.drop (L - 1)).length
          omega)
      rw [triRowsKeepClear, progCounts_append, progCounts_append, progCounts_append,
        hrec, xorWhenFalse_counts,
        subGidneyKept0T_counts _ _ _ _ _ hlo_len.symm (List.cons_ne_nil _ _) hcs_len,
        xorWhenFalse_counts, hlo_len, hrow_len]
      have htf2 := triTofNeed_succ L (by omega)
      rw [show (ci :: r :: rs).length = L + 1 from rfl]
      change Counts.add ⟨0, triTofNeed L, 10 * triTofNeed L + 2 * (L - 1)⟩
          (Counts.add (Counts.add ⟨0, 0, 2 * (L + 1)⟩ ⟨0, L, 6 * L⟩) ⟨0, 0, 2 * L⟩) =
        ⟨0, triTofNeed (L + 1), 10 * triTofNeed (L + 1) + 2 * (L + 1 - 1)⟩
      simp only [Counts.add]
      congr 1 <;> omega

theorem triRowsKeepMake_wires (xs dstTail pool : List Wire)
    (hdst : 2 * xs.length - 2 ≤ dstTail.length) :
    wires (triRowsKeepMake xs dstTail pool) ⊆ (xs ++ dstTail ++ pool).toFinset := by
  induction xs generalizing dstTail pool with
  | nil => simp [triRowsKeepMake, wires]
  | cons ci rest ih =>
    cases rest with
    | nil => simp [triRowsKeepMake, wires]
    | cons r rs =>
      set L := (r :: rs).length
      have hL_eq : L = rs.length + 1 := rfl
      have htop_mem : (dstTail.drop L).headD 0 ∈ dstTail := by
        have hne : dstTail.drop L ≠ [] := by
          intro h; have := congrArg List.length h; simp only [List.length_drop, List.length_nil] at this
          simp only [List.length_cons] at hdst; omega
        cases h : dstTail.drop L with
        | nil => exact absurd h hne
        | cons x xs' =>
          simp only [List.headD_cons]
          exact List.mem_of_mem_drop (h ▸ List.mem_cons_self)
      intro u hu
      simp only [triRowsKeepMake, wires_append, Finset.mem_union] at hu
      rcases hu with ((h1 | h2) | h3) | h4
      · have hm := xorWhenFalse_wires ci (dstTail.take L) h1
        simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢
        rcases hm with rfl | ht
        · left; left; left; rfl
        · left; right; exact List.mem_of_mem_take ht
      · have hm := addGidneyKeep_wires (r :: rs) (dstTail.take L) (pool.take (L - 1)) ci
          ((dstTail.drop L).headD 0) h2
        simp only [List.mem_toFinset, List.mem_append, List.mem_cons, List.mem_singleton,
          List.not_mem_nil, or_false] at hm ⊢
        rcases hm with (((hr | hd) | hp) | (rfl | rfl))
        · left; left; right; exact hr
        · left; right; exact List.mem_of_mem_take hd
        · right; exact List.mem_of_mem_take hp
        · left; left; left; rfl
        · left; right; exact htop_mem
      · have hm := xorWhenFalse_wires ci (dstTail.take (L + 1)) h3
        simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢
        rcases hm with rfl | ht
        · left; left; left; rfl
        · left; right; exact List.mem_of_mem_take ht
      · have hm := ih (dstTail.drop 2) (pool.drop (L - 1))
          (by simp only [List.length_drop, List.length_cons] at hdst ⊢; omega) h4
        simp only [List.mem_toFinset, List.mem_append, List.mem_cons] at hm ⊢
        rcases hm with (hr | hd) | hp
        · left; left; right; exact hr
        · left; right; exact List.mem_of_mem_drop hd
        · right; exact List.mem_of_mem_drop hp

theorem triRowsKeepClear_wires (xs dstTail pool : List Wire)
    (hdst : 2 * xs.length - 2 ≤ dstTail.length) :
    wires (triRowsKeepClear xs dstTail pool) ⊆ (xs ++ dstTail ++ pool).toFinset := by
  induction xs generalizing dstTail pool with
  | nil => simp [triRowsKeepClear, wires]
  | cons ci rest ih =>
    cases rest with
    | nil => simp [triRowsKeepClear, wires]
    | cons r rs =>
      set L := (r :: rs).length
      have hL_eq : L = rs.length + 1 := rfl
      have htop_mem : (dstTail.drop L).headD 0 ∈ dstTail := by
        have hne : dstTail.drop L ≠ [] := by
          intro h; have := congrArg List.length h; simp only [List.length_drop, List.length_nil] at this
          simp only [List.length_cons] at hdst; omega
        cases h : dstTail.drop L with
        | nil => exact absurd h hne
        | cons x xs' =>
          simp only [List.headD_cons]
          exact List.mem_of_mem_drop (h ▸ List.mem_cons_self)
      intro u hu
      simp only [triRowsKeepClear, wires_append, Finset.mem_union] at hu
      rcases hu with h4 | ((h3 | h2) | h1)
      · have hm := ih (dstTail.drop 2) (pool.drop (L - 1))
          (by simp only [List.length_drop, List.length_cons] at hdst ⊢; omega) h4
        simp only [List.mem_toFinset, List.mem_append, List.mem_cons] at hm ⊢
        rcases hm with (hr | hd) | hp
        · left; left; right; exact hr
        · left; right; exact List.mem_of_mem_drop hd
        · right; exact List.mem_of_mem_drop hp
      · have hm := xorWhenFalse_wires ci (dstTail.take (L + 1)) h3
        simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢
        rcases hm with rfl | ht
        · left; left; left; rfl
        · left; right; exact List.mem_of_mem_take ht
      · have hm := subGidneyKept0T_wires (r :: rs) (dstTail.take L) (pool.take (L - 1)) ci
          ((dstTail.drop L).headD 0) h2
        simp only [List.mem_toFinset, List.mem_append, List.mem_cons, List.mem_singleton,
          List.not_mem_nil, or_false] at hm ⊢
        rcases hm with (((hr | hd) | hp) | (rfl | rfl))
        · left; left; right; exact hr
        · left; right; exact List.mem_of_mem_take hd
        · right; exact List.mem_of_mem_take hp
        · left; left; left; rfl
        · left; right; exact htop_mem
      · have hm := xorWhenFalse_wires ci (dstTail.take L) h1
        simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢
        rcases hm with rfl | ht
        · left; left; left; rfl
        · left; right; exact List.mem_of_mem_take ht

private theorem triRow_nodup_helpers (ci : Wire) (rest dstTail pool : List Wire)
    (hdst : rest.length + 1 ≤ dstTail.length)
    (hnd : ((ci :: rest) ++ dstTail ++ pool).Nodup) :
    let L := rest.length
    let row := dstTail.take (L + 1)
    let rowLo := dstTail.take L
    let rowTop := (dstTail.drop L).headD 0
    let cs := pool.take (L - 1)
    row = rowLo ++ [rowTop] ∧
    (ci :: row).Nodup ∧
    (ci :: rowLo).Nodup ∧
    (rest ++ rowLo ++ cs ++ [ci, rowTop]).Nodup ∧
    (rest ++ dstTail.drop 2 ++ pool.drop (L - 1)).Nodup := by
  intro L row rowLo rowTop cs
  have hdrop_ne : dstTail.drop L ≠ [] := by
    intro h; have := congrArg List.length h; simp at this; omega
  have hrow_eq : row = rowLo ++ [rowTop] := by
    dsimp only [row, rowLo, rowTop]
    cases h : dstTail.drop L with
    | nil => exact absurd h hdrop_ne
    | cons x xs' =>
      simp only [List.headD_cons]
      have hsplit : dstTail = dstTail.take L ++ x :: xs' := by
        rw [← h, List.take_append_drop]
      have hlen_t : (dstTail.take L).length = L := by simp; omega
      conv_lhs => rw [hsplit, List.take_append]
      rw [hlen_t]; simp [Nat.add_sub_cancel_left]
  have hnd_row : (ci :: row).Nodup := by
    have hsub : (ci :: row).Sublist ((ci :: rest) ++ dstTail ++ pool) := by
      simp only [List.cons_append, List.append_assoc]
      exact List.Sublist.cons₂ _ (List.sublist_append_of_sublist_right
        ((List.take_sublist _ _).trans (List.sublist_append_left _ _)))
    exact hsub.nodup hnd
  have hnd_lo : (ci :: rowLo).Nodup :=
    (List.Sublist.cons₂ _ (hrow_eq ▸ List.sublist_append_left rowLo [rowTop])).nodup hnd_row
  have hnd_keep : (rest ++ rowLo ++ cs ++ [ci, rowTop]).Nodup := by
    have hsub : ((ci :: rest) ++ row ++ cs).Sublist ((ci :: rest) ++ dstTail ++ pool) :=
      ((List.Sublist.refl _).append (List.take_sublist _ _)).append (List.take_sublist _ _)
    have hnd_sub := hsub.nodup hnd
    rw [hrow_eq] at hnd_sub
    have hperm : List.Perm (rest ++ rowLo ++ cs ++ [ci, rowTop])
        ((ci :: rest) ++ (rowLo ++ [rowTop]) ++ cs) := by
      have h1 : List.Perm (rest ++ rowLo ++ cs ++ [ci, rowTop])
          (ci :: (rest ++ rowLo ++ cs ++ [rowTop])) := by
        have hp := List.perm_middle (a := ci) (l₁ := rest ++ rowLo ++ cs) (l₂ := [rowTop])
        simpa only [List.append_assoc] using hp
      have h2 : List.Perm (rest ++ rowLo ++ cs ++ [rowTop])
          (rest ++ (rowLo ++ [rowTop]) ++ cs) := by
        simp only [List.append_assoc]
        exact List.Perm.append_left rest (List.Perm.append_left rowLo (List.perm_append_singleton rowTop cs))
      exact h1.trans (List.Perm.cons ci h2)
    exact hperm.nodup_iff.mpr hnd_sub
  have hnd_next : (rest ++ dstTail.drop 2 ++ pool.drop (L - 1)).Nodup :=
    (((List.sublist_cons_self ci rest).append (List.drop_sublist 2 dstTail)).append
      (List.drop_sublist (L - 1) pool)).nodup hnd
  exact ⟨hrow_eq, hnd_row, hnd_lo, hnd_keep, hnd_next⟩

theorem triRowsKeepMake_physical (xs dstTail pool : List Wire)
    (hdst : 2 * xs.length - 2 ≤ dstTail.length)
    (hnd : (xs ++ dstTail ++ pool).Nodup) :
    GatePhysical (triRowsKeepMake xs dstTail pool) := by
  induction xs generalizing dstTail pool with
  | nil => exact gatePhysical_nil
  | cons ci rest ih =>
    cases rest with
    | nil => exact gatePhysical_nil
    | cons r rs =>
      obtain ⟨_, hnd_row, hnd_lo, hnd_keep, hnd_next⟩ :=
        triRow_nodup_helpers ci (r :: rs) dstTail pool (by simp at hdst ⊢; omega) hnd
      simp only [triRowsKeepMake]
      exact gatePhysical_append
        (gatePhysical_append
          (gatePhysical_append (xorWhenFalse_physical ci _ (List.nodup_cons.mp hnd_lo).1)
            (addGidneyKeep_physical _ _ _ _ _ hnd_keep))
          (xorWhenFalse_physical ci _ (List.nodup_cons.mp hnd_row).1))
        (ih (dstTail.drop 2) (pool.drop ((r :: rs).length - 1)) (by simp at hdst ⊢; omega) hnd_next)

theorem triRowsKeepClear_physical (xs dstTail pool : List Wire)
    (hdst : 2 * xs.length - 2 ≤ dstTail.length)
    (hnd : (xs ++ dstTail ++ pool).Nodup) :
    GatePhysical (triRowsKeepClear xs dstTail pool) := by
  induction xs generalizing dstTail pool with
  | nil => exact gatePhysical_nil
  | cons ci rest ih =>
    cases rest with
    | nil => exact gatePhysical_nil
    | cons r rs =>
      obtain ⟨_, hnd_row, hnd_lo, hnd_keep, hnd_next⟩ :=
        triRow_nodup_helpers ci (r :: rs) dstTail pool (by simp at hdst ⊢; omega) hnd
      simp only [triRowsKeepClear]
      exact gatePhysical_append
        (ih (dstTail.drop 2) (pool.drop ((r :: rs).length - 1)) (by simp at hdst ⊢; omega) hnd_next)
        (gatePhysical_append
          (gatePhysical_append (xorWhenFalse_physical ci _ (List.nodup_cons.mp hnd_row).1)
            (subGidneyKept0T_physical _ _ _ _ _ hnd_keep))
          (xorWhenFalse_physical ci _ (List.nodup_cons.mp hnd_lo).1))

theorem triRowsKeep_spec (xs dstTail pool : List Wire)
    (hdst : dstTail.length = 2 * xs.length - 2)
    (hpool : triCarryNeed xs.length ≤ pool.length)
    (hnd : (xs ++ dstTail ++ pool).Nodup)
    (s : State) (m : List Bool)
    (hhi0 : AllZero (dstTail.drop (xs.length - 1)) s.basis)
    (hpool0 : AllZero pool s.basis) :
    let out := run (triRowsKeepMake xs dstTail pool) m s
    out.phase = s.phase ∧
    regValue dstTail out.basis = regValue (dstTail.take (xs.length - 1)) s.basis + triContrib xs s.basis ∧
    (∀ w, w ∉ dstTail ++ pool → out.basis w = s.basis w) := by
  induction xs generalizing dstTail pool s m with
  | nil =>
    have hdn : dstTail = [] := List.eq_nil_of_length_eq_zero (by simpa using hdst)
    subst hdn; exact ⟨rfl, rfl, fun _ _ => rfl⟩
  | cons ci rest ih =>
    cases rest with
    | nil =>
      have hdn : dstTail = [] := List.eq_nil_of_length_eq_zero (by simpa using hdst)
      subst hdn; exact ⟨rfl, rfl, fun _ _ => rfl⟩
    | cons r rs =>
      set L := (r :: rs).length
      have hL : 1 ≤ L := by simp [L]
      have hdst_ge : L + 1 ≤ dstTail.length := by simp [L] at hdst ⊢; omega
      obtain ⟨hrow_eq, hnd_row, hnd_lo, hnd_keep, hnd_next⟩ :=
        triRow_nodup_helpers ci (r :: rs) dstTail pool hdst_ge hnd
      set row := dstTail.take (L + 1)
      set rowLo := dstTail.take L
      set rowTop := (dstTail.drop L).headD 0
      set cs := pool.take (L - 1)
      have hlo_len : rowLo.length = L := by simp [rowLo]; omega
      have hrow_len : row.length = L + 1 := by simp [row]; omega
      have hcs_len : cs.length = L - 1 := by
        have hcn := triCarryNeed_succ L (by omega)
        have hp' : triCarryNeed (L + 1) ≤ pool.length := by simpa [L] using hpool
        simp only [cs, List.length_take]; omega
      have htop_mem : rowTop ∈ dstTail.drop L := by
        have hne : dstTail.drop L ≠ [] := by intro h; have := congrArg List.length h; simp at this; omega
        cases h : dstTail.drop L with
        | nil => exact absurd h hne
        | cons x xs' => simp [rowTop, h]
      have htop0 : s.basis rowTop = false := hhi0 rowTop (by simpa [L] using htop_mem)
      have hcs0 : AllZero cs s.basis := fun w hw => hpool0 w (List.mem_of_mem_take hw)
      have hrow_disj_x : ∀ w ∈ ci :: r :: rs, w ∉ row ++ cs := by
        intro w hw hm
        have hsub : ((ci :: r :: rs) ++ (row ++ cs)).Sublist ((ci :: r :: rs) ++ dstTail ++ pool) := by
          simp only [List.append_assoc]
          exact List.Sublist.append (List.Sublist.refl _)
            ((List.take_sublist _ _).append (List.take_sublist _ _))
        exact (List.nodup_append.mp (hsub.nodup hnd)).2.2 w hw w hm rfl
      have hrow_disj_dp : ∀ w ∈ dstTail.drop (L + 1) ++ pool.drop (L - 1), w ∉ row ++ cs := by
        intro w hw hm
        have hperm : List.Perm ((row ++ cs) ++ (dstTail.drop (L + 1) ++ pool.drop (L - 1)))
            (dstTail ++ pool) := by
          have h1 : List.Perm ((row ++ cs) ++ (dstTail.drop (L + 1) ++ pool.drop (L - 1)))
              ((row ++ dstTail.drop (L + 1)) ++ (cs ++ pool.drop (L - 1))) := by
            simp only [List.append_assoc]
            exact List.Perm.append_left row
              ((List.perm_append_comm_assoc cs (dstTail.drop (L + 1)) (pool.drop (L - 1))))
          rwa [List.take_append_drop, List.take_append_drop] at h1
        have hnd_dp : (dstTail ++ pool).Nodup := by
          have hsub : (dstTail ++ pool).Sublist ((ci :: r :: rs) ++ dstTail ++ pool) := by
            simp only [List.append_assoc]; exact List.sublist_append_of_sublist_right (List.Sublist.refl _)
          exact hsub.nodup hnd
        exact (List.nodup_append.mp (hperm.nodup_iff.mpr hnd_dp)).2.2 w hm w hw rfl
      -- Execute one row!
      set rowP := xorWhenFalse ci rowLo ++ addGidneyKeep (r :: rs) rowLo cs ci rowTop ++ xorWhenFalse ci row
      have hrowP_m : measurementCount rowP = 0 := by
        have h1 := xorWhenFalse_counts ci rowLo
        have h2 := addGidneyKeep_counts (r :: rs) rowLo cs ci rowTop hlo_len.symm (List.cons_ne_nil _ _) hcs_len
        have h3 := xorWhenFalse_counts ci row
        simp only [rowP, measurementCount_append]
        simp only [progCounts, Counts.mk.injEq] at h1 h2 h3
        omega
      rw [triRowsKeepMake, run_append, hrowP_m, List.take_zero, List.drop_zero]
      set s0a := run (xorWhenFalse ci rowLo) [] s
      set s0b := run (addGidneyKeep (r :: rs) rowLo cs ci rowTop) [] s0a
      set s1 := run rowP [] s
      have hs1_eq : s1 = run (xorWhenFalse ci row) [] s0b := by
        dsimp only [s1, rowP, s0b, s0a]
        have hm1 : measurementCount (xorWhenFalse ci rowLo) = 0 := by
          have h := xorWhenFalse_counts ci rowLo; simp [progCounts] at h; exact h.2.1
        have hm2 : measurementCount (addGidneyKeep (r :: rs) rowLo cs ci rowTop) = 0 := by
          have h := addGidneyKeep_counts (r :: rs) rowLo cs ci rowTop hlo_len.symm (List.cons_ne_nil _ _) hcs_len
          simp [progCounts] at h; exact h.2.1
        rw [List.append_assoc, run_append, hm1, List.take_zero, List.drop_zero, run_append, hm2,
          List.take_zero, List.drop_zero]
      obtain ⟨hp0a, _, hout0a⟩ := xorWhenFalse_spec ci rowLo hnd_lo s []
      have hval0a := xorWhenFalse_regValue ci rowLo hnd_lo s []
      have hs0a_cs0 : AllZero cs s0a.basis := fun w hw =>
        (hout0a w (fun hm => (List.nodup_append.mp (by
          have hsub : (rowLo ++ cs).Sublist ((ci :: r :: rs) ++ dstTail ++ pool) :=
            List.sublist_append_of_sublist_right ((List.take_sublist _ _).append (List.take_sublist _ _)) |> fun hs => by
              simpa only [List.append_assoc] using hs
          exact hsub.nodup hnd)).2.2 w hm w hw rfl)).trans (hcs0 w hw)
      have htop_not_lo : rowTop ∉ rowLo := by
        have hnd_r : (rowLo ++ [rowTop]).Nodup := hrow_eq ▸ (List.nodup_cons.mp hnd_row).2
        exact fun hm => (List.nodup_append.mp hnd_r).2.2 rowTop hm rowTop (List.mem_singleton_self _) rfl
      have hs0a_top0 : s0a.basis rowTop = false := (hout0a rowTop htop_not_lo).trans htop0
      have hs0a_ci : s0a.basis ci = s.basis ci := hout0a ci (List.nodup_cons.mp hnd_lo).1
      have hs0a_rest : regValue (r :: rs) s0a.basis = regValue (r :: rs) s.basis :=
        regValue_congr (r :: rs) _ _ (fun w hw => hout0a w (fun hm =>
          hrow_disj_x w (List.mem_cons_of_mem _ hw) (by rw [hrow_eq]; simp [hm])))
      obtain ⟨hp0b, hval0b, hout0b⟩ := addGidneyKeep_spec (r :: rs) rowLo cs ci rowTop
        hlo_len.symm (List.cons_ne_nil _ _) hcs_len hnd_keep s0a [] hs0a_cs0 hs0a_top0
      obtain ⟨hp0c, _, hout0c⟩ := xorWhenFalse_spec ci row hnd_row s0b []
      have hval0c := xorWhenFalse_regValue ci row hnd_row s0b []
      have hs0b_ci : s0b.basis ci = s.basis ci :=
        (hout0b ci (fun hm => hrow_disj_x ci List.mem_cons_self (by rw [hrow_eq]; simp only [List.mem_append] at hm ⊢; tauto))).trans hs0a_ci
      have hs1_ph : s1.phase = s.phase := by rw [hs1_eq]; exact hp0c.trans (hp0b.trans hp0a)
      have hs1_out : ∀ w, w ∉ row ++ cs → s1.basis w = s.basis w := fun w hw => by
        rw [hs1_eq]
        simp only [List.mem_append, not_or] at hw
        rw [hout0c w hw.1,
            hout0b w (fun hm => by rw [hrow_eq] at hw; simp only [List.mem_append, not_or] at hw hm; tauto),
            hout0a w (fun hm => hw.1 (by rw [hrow_eq]; simp [hm]))]
      have hs1_row_val : regValue row s1.basis =
          regValue rowLo s.basis + (if s.basis ci then regValue (r :: rs) s.basis + 1 else 2 ^ L - regValue (r :: rs) s.basis) := by
        rw [hs1_eq, hval0c, hs0b_ci, hrow_len]
        have hrow_v : regValue row s0b.basis = regValue rowLo s0b.basis + 2 ^ L * b2n (s0b.basis rowTop) := by
          rw [hrow_eq, regValue_append, regValue_cons, regValue_nil, hlo_len]; ring
        rw [hrow_v]
        rw [hlo_len] at hval0b
        rw [hval0b, hval0a, hs0a_rest, hs0a_ci, hlo_len]
        have hltA : regValue (r :: rs) s.basis < 2 ^ L := regValue_lt (r :: rs) s.basis
        have hltB : regValue rowLo s.basis < 2 ^ L := hlo_len ▸ regValue_lt rowLo s.basis
        have hpow : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [pow_succ, Nat.mul_comm]
        cases hci : s.basis ci <;> simp only [b2n, hci, ↓reduceIte, Bool.false_eq_true] <;> omega
      -- Now run the recursive tail on `s1`!
      have hs1_hi0 : AllZero ((dstTail.drop 2).drop ((r :: rs).length - 1)) s1.basis := by
        intro w hw
        rw [List.drop_drop] at hw
        have heq : 2 + ((r :: rs).length - 1) = L + 1 := by simp [L]; omega
        rw [heq] at hw
        rw [hs1_out w (hrow_disj_dp w (List.mem_append_left _ hw))]
        have hw' : w ∈ dstTail.drop L := by
          have hsub : (dstTail.drop (L + 1)).Sublist (dstTail.drop L) := by
            rw [show L + 1 = L + 1 from rfl, ← List.drop_drop]; exact List.drop_sublist 1 _
          exact hsub.subset hw
        exact hhi0 w (by simpa [L] using hw')
      have hs1_pool0 : AllZero (pool.drop (L - 1)) s1.basis := fun w hw => by
        rw [hs1_out w (hrow_disj_dp w (List.mem_append_right _ hw))]
        exact hpool0 w (List.mem_of_mem_drop hw)
      obtain ⟨hp2, hval2, hout2⟩ := ih (dstTail.drop 2) (pool.drop (L - 1))
        (by simp [L] at hdst ⊢; omega)
        (by
          have hcn2 := triCarryNeed_succ L (by omega)
          have hp' : triCarryNeed (L + 1) ≤ pool.length := by simpa [L] using hpool
          have htl : (pool.drop (L - 1)).length = pool.length - (L - 1) := List.length_drop
          change triCarryNeed L ≤ (pool.drop (L - 1)).length
          omega)
        hnd_next s1 m hs1_hi0 hs1_pool0
      have htake2_out : ∀ w ∈ dstTail.take 2,
          (run (triRowsKeepMake (r :: rs) (dstTail.drop 2) (pool.drop (L - 1))) m s1).basis w = s1.basis w := by
        intro w hw
        apply hout2 w
        have hnd_dp : (dstTail.take 2 ++ (dstTail.drop 2 ++ pool.drop (L - 1))).Nodup := by
          rw [← List.append_assoc, List.take_append_drop]
          have hsub : (dstTail ++ pool.drop (L - 1)).Sublist ((ci :: r :: rs) ++ dstTail ++ pool) := by
            simp only [List.append_assoc]
            exact List.sublist_append_of_sublist_right
              ((List.Sublist.refl _).append (List.drop_sublist _ _))
          exact hsub.nodup hnd
        exact fun hm => (List.nodup_append.mp hnd_dp).2.2 w hw w hm rfl
      have htri_s1 : triContrib (r :: rs) s1.basis = triContrib (r :: rs) s.basis := by
        have hcongr : ∀ (l : List Wire), (∀ w ∈ l, s1.basis w = s.basis w) →
            triContrib l s1.basis = triContrib l s.basis := by
          intro l
          induction l with
          | nil => intro _; rfl
          | cons a as' iht =>
            intro hag
            cases as' with
            | nil => rfl
            | cons a' as'' =>
              simp only [triContrib]
              rw [hag a List.mem_cons_self,
                  regValue_congr (a' :: as'') _ _ (fun w hw => hag w (List.mem_cons_of_mem _ hw)),
                  iht (fun w hw => hag w (List.mem_cons_of_mem _ hw))]
        exact hcongr (r :: rs) (fun w hw => hs1_out w (hrow_disj_x w (List.mem_cons_of_mem _ hw)))
      refine ⟨hp2.trans hs1_ph, ?_, ?_⟩
      · have hdst_split : dstTail = dstTail.take 2 ++ dstTail.drop 2 := (List.take_append_drop 2 dstTail).symm
        have htake2_len : (dstTail.take 2).length = 2 := by simp; omega
        conv_lhs => arg 1; rw [hdst_split]
        rw [regValue_append, htake2_len, regValue_congr (dstTail.take 2) _ _ htake2_out, hval2, htri_s1]
        have hrow_split : row = dstTail.take 2 ++ (dstTail.drop 2).take (L - 1) := by
          dsimp only [row]
          have h1 : (dstTail.take 2 ++ dstTail.drop 2).take (L + 1) =
              dstTail.take 2 ++ (dstTail.drop 2).take (L - 1) := by
            rw [List.take_append, htake2_len]
            have : L + 1 - 2 = L - 1 := by omega
            rw [this, List.take_of_length_le (by omega)]
          rwa [List.take_append_drop] at h1
        have hrow_v1 : regValue row s1.basis =
            regValue (dstTail.take 2) s1.basis + 4 * regValue ((dstTail.drop 2).take (L - 1)) s1.basis := by
          rw [hrow_split, regValue_append, htake2_len]; norm_num
        simp only [triContrib, List.length_cons, Nat.add_sub_cancel]
        change regValue (dstTail.take 2) s1.basis +
            2 ^ 2 * (regValue ((dstTail.drop 2).take (L - 1)) s1.basis + triContrib (r :: rs) s.basis) =
          regValue rowLo s.basis +
            ((if s.basis ci then regValue (r :: rs) s.basis + 1 else 2 ^ L - regValue (r :: rs) s.basis) +
             4 * triContrib (r :: rs) s.basis)
        omega
      · intro w hw
        simp only [List.mem_append, not_or] at hw
        rw [hout2 w (by simp only [List.mem_append, not_or]; exact ⟨fun hm => hw.1 (List.mem_of_mem_drop hm),
          fun hm => hw.2 (List.mem_of_mem_drop hm)⟩)]
        exact hs1_out w (by simp only [List.mem_append, not_or]; exact ⟨fun hm => hw.1 (List.mem_of_mem_take hm),
          fun hm => hw.2 (List.mem_of_mem_take hm)⟩)

theorem triRowsKeep_cancel (xs dstTail pool : List Wire)
    (hdst : 2 * xs.length - 2 ≤ dstTail.length)
    (hpool : triCarryNeed xs.length ≤ pool.length)
    (hnd : (xs ++ dstTail ++ pool).Nodup)
    (s : State) (m1 m2 : List Bool)
    (hhi0 : AllZero (dstTail.drop (xs.length - 1)) s.basis)
    (hpool0 : AllZero pool s.basis) :
    run (triRowsKeepClear xs dstTail pool) m2 (run (triRowsKeepMake xs dstTail pool) m1 s) = s := by
  induction xs generalizing dstTail pool s m1 m2 with
  | nil => rfl
  | cons ci rest ih =>
    cases rest with
    | nil => rfl
    | cons r rs =>
      set L := (r :: rs).length
      have hL : 1 ≤ L := by simp [L]
      have hdst_ge : L + 1 ≤ dstTail.length := by simp [L] at hdst ⊢; omega
      obtain ⟨hrow_eq, hnd_row, hnd_lo, hnd_keep, hnd_next⟩ :=
        triRow_nodup_helpers ci (r :: rs) dstTail pool hdst_ge hnd
      set row := dstTail.take (L + 1)
      set rowLo := dstTail.take L
      set rowTop := (dstTail.drop L).headD 0
      set cs := pool.take (L - 1)
      have hlo_len : rowLo.length = L := by simp [rowLo]; omega
      have hcs_len : cs.length = L - 1 := by
        have hcn := triCarryNeed_succ L (by omega)
        have hp' : triCarryNeed (L + 1) ≤ pool.length := by simpa [L] using hpool
        simp only [cs, List.length_take]; omega
      have htop_mem : rowTop ∈ dstTail.drop L := by
        have hne : dstTail.drop L ≠ [] := by intro h; have := congrArg List.length h; simp at this; omega
        cases h : dstTail.drop L with
        | nil => exact absurd h hne
        | cons x xs' => simp [rowTop, h]
      have htop0 : s.basis rowTop = false := hhi0 rowTop (by simpa [L] using htop_mem)
      have hcs0 : AllZero cs s.basis := fun w hw => hpool0 w (List.mem_of_mem_take hw)
      have hrow_disj_dp : ∀ w ∈ dstTail.drop (L + 1) ++ pool.drop (L - 1), w ∉ row ++ cs := by
        intro w hw hm
        have hperm : List.Perm ((row ++ cs) ++ (dstTail.drop (L + 1) ++ pool.drop (L - 1)))
            (dstTail ++ pool) := by
          have h1 : List.Perm ((row ++ cs) ++ (dstTail.drop (L + 1) ++ pool.drop (L - 1)))
              ((row ++ dstTail.drop (L + 1)) ++ (cs ++ pool.drop (L - 1))) := by
            simp only [List.append_assoc]
            exact List.Perm.append_left row
              (List.perm_append_comm_assoc cs (dstTail.drop (L + 1)) (pool.drop (L - 1)))
          rwa [List.take_append_drop, List.take_append_drop] at h1
        have hnd_dp : (dstTail ++ pool).Nodup := by
          have hsub : (dstTail ++ pool).Sublist ((ci :: r :: rs) ++ dstTail ++ pool) := by
            simp only [List.append_assoc]; exact List.sublist_append_of_sublist_right (List.Sublist.refl _)
          exact hsub.nodup hnd
        exact (List.nodup_append.mp (hperm.nodup_iff.mpr hnd_dp)).2.2 w hm w hw rfl
      set rowP := xorWhenFalse ci rowLo ++ addGidneyKeep (r :: rs) rowLo cs ci rowTop ++ xorWhenFalse ci row
      set rowC := xorWhenFalse ci row ++ subGidneyKept0T (r :: rs) rowLo cs ci rowTop ++ xorWhenFalse ci rowLo
      have hrowP_m : measurementCount rowP = 0 := by
        have h1 := xorWhenFalse_counts ci rowLo
        have h2 := addGidneyKeep_counts (r :: rs) rowLo cs ci rowTop hlo_len.symm (List.cons_ne_nil _ _) hcs_len
        have h3 := xorWhenFalse_counts ci row
        simp only [rowP, measurementCount_append]
        simp only [progCounts, Counts.mk.injEq] at h1 h2 h3; omega
      have hmk_eq : triRowsKeepMake (ci :: r :: rs) dstTail pool =
          rowP ++ triRowsKeepMake (r :: rs) (dstTail.drop 2) (pool.drop (L - 1)) := rfl
      have hcl_eq : triRowsKeepClear (ci :: r :: rs) dstTail pool =
          triRowsKeepClear (r :: rs) (dstTail.drop 2) (pool.drop (L - 1)) ++ rowC := rfl
      rw [hmk_eq, hcl_eq,
          run_append (triRowsKeepClear (r :: rs) (dstTail.drop 2) (pool.drop (L - 1))) rowC,
          run_append rowP, hrowP_m, List.take_zero, List.drop_zero]
      set s1 := run rowP [] s
      have hs1_out : ∀ w, w ∉ row ++ cs → s1.basis w = s.basis w := fun w hw => by
        have hm1 : measurementCount (xorWhenFalse ci rowLo) = 0 := by
          have h := xorWhenFalse_counts ci rowLo; simp [progCounts] at h; exact h.2.1
        have hm2 : measurementCount (addGidneyKeep (r :: rs) rowLo cs ci rowTop) = 0 := by
          have h := addGidneyKeep_counts (r :: rs) rowLo cs ci rowTop hlo_len.symm (List.cons_ne_nil _ _) hcs_len
          simp [progCounts] at h; exact h.2.1
        have hstep : s1 = run (xorWhenFalse ci row) []
            (run (addGidneyKeep (r :: rs) rowLo cs ci rowTop) [] (run (xorWhenFalse ci rowLo) [] s)) := by
          dsimp only [s1, rowP]
          rw [List.append_assoc, run_append, hm1, List.take_zero, List.drop_zero,
              run_append, hm2, List.take_zero, List.drop_zero]
        rw [hstep]
        obtain ⟨_, _, ho1⟩ := xorWhenFalse_spec ci rowLo hnd_lo s []
        have htop_not_lo : rowTop ∉ rowLo := by
          have hnd_r : (rowLo ++ [rowTop]).Nodup := hrow_eq ▸ (List.nodup_cons.mp hnd_row).2
          exact fun hm => (List.nodup_append.mp hnd_r).2.2 rowTop hm rowTop (List.mem_singleton_self _) rfl
        have hs0a_cs0 : AllZero cs (run (xorWhenFalse ci rowLo) [] s).basis := fun u hu =>
          (ho1 u (fun hm => (List.nodup_append.mp (by
            have hsub : (rowLo ++ cs).Sublist ((ci :: r :: rs) ++ dstTail ++ pool) := by
              simp only [List.append_assoc]
              exact List.sublist_append_of_sublist_right ((List.take_sublist _ _).append (List.take_sublist _ _))
            exact hsub.nodup hnd)).2.2 u hm u hu rfl)).trans (hcs0 u hu)
        obtain ⟨_, _, ho2⟩ := addGidneyKeep_spec (r :: rs) rowLo cs ci rowTop hlo_len.symm
          (List.cons_ne_nil _ _) hcs_len hnd_keep _ [] hs0a_cs0 ((ho1 rowTop htop_not_lo).trans htop0)
        obtain ⟨_, _, ho3⟩ := xorWhenFalse_spec ci row hnd_row _ []
        simp only [List.mem_append, not_or] at hw
        rw [ho3 w hw.1,
            ho2 w (fun hm => by rw [hrow_eq] at hw; simp only [List.mem_append, not_or] at hw hm; tauto),
            ho1 w (fun hm => hw.1 (by rw [hrow_eq]; simp [hm]))]
      have hs1_hi0 : AllZero ((dstTail.drop 2).drop ((r :: rs).length - 1)) s1.basis := by
        intro w hw; rw [List.drop_drop] at hw
        have heq : 2 + ((r :: rs).length - 1) = L + 1 := by simp [L]; omega
        rw [heq] at hw
        rw [hs1_out w (hrow_disj_dp w (List.mem_append_left _ hw))]
        have hw' : w ∈ dstTail.drop L := by
          have hsub : (dstTail.drop (L + 1)).Sublist (dstTail.drop L) := by
            rw [← List.drop_drop]; exact List.drop_sublist 1 _
          exact hsub.subset hw
        exact hhi0 w (by simpa [L] using hw')
      have hs1_pool0 : AllZero (pool.drop (L - 1)) s1.basis := fun w hw => by
        rw [hs1_out w (hrow_disj_dp w (List.mem_append_right _ hw))]
        exact hpool0 w (List.mem_of_mem_drop hw)
      have hrec := ih (dstTail.drop 2) (pool.drop (L - 1))
        (by simp [L] at hdst ⊢; omega)
        (by
          have hcn2 := triCarryNeed_succ L (by omega)
          have hp' : triCarryNeed (L + 1) ≤ pool.length := by simpa [L] using hpool
          have htl : (pool.drop (L - 1)).length = pool.length - (L - 1) := List.length_drop
          change triCarryNeed L ≤ (pool.drop (L - 1)).length
          omega)
        hnd_next s1 m1 (m2.take (measurementCount (triRowsKeepClear (r :: rs) (dstTail.drop 2) (pool.drop (L - 1)))))
        hs1_hi0 hs1_pool0
      rw [hrec]
      -- Now cancel `rowC` against `rowP`!
      have hm1 : measurementCount (xorWhenFalse ci rowLo) = 0 := by
        have h := xorWhenFalse_counts ci rowLo; simp [progCounts] at h; exact h.2.1
      have hm2 : measurementCount (addGidneyKeep (r :: rs) rowLo cs ci rowTop) = 0 := by
        have h := addGidneyKeep_counts (r :: rs) rowLo cs ci rowTop hlo_len.symm (List.cons_ne_nil _ _) hcs_len
        simp [progCounts] at h; exact h.2.1
      have hm3 : measurementCount (xorWhenFalse ci row) = 0 := by
        have h := xorWhenFalse_counts ci row; simp [progCounts] at h; exact h.2.1
      have hstep : s1 = run (xorWhenFalse ci row) []
          (run (addGidneyKeep (r :: rs) rowLo cs ci rowTop) [] (run (xorWhenFalse ci rowLo) [] s)) := by
        dsimp only [s1, rowP]
        rw [List.append_assoc, run_append, hm1, List.take_zero, List.drop_zero,
            run_append, hm2, List.take_zero, List.drop_zero]
      rw [hstep]
      dsimp only [rowC]
      rw [List.append_assoc, run_append, hm3, List.take_zero, List.drop_zero,
          xorWhenFalse_inv ci row hnd_row _ [] [], run_append]
      obtain ⟨_, _, ho1⟩ := xorWhenFalse_spec ci rowLo hnd_lo s []
      have htop_not_lo : rowTop ∉ rowLo := by
        have hnd_r : (rowLo ++ [rowTop]).Nodup := hrow_eq ▸ (List.nodup_cons.mp hnd_row).2
        exact fun hm => (List.nodup_append.mp hnd_r).2.2 rowTop hm rowTop (List.mem_singleton_self _) rfl
      have hs0a_cs0 : AllZero cs (run (xorWhenFalse ci rowLo) [] s).basis := fun u hu =>
        (ho1 u (fun hm => (List.nodup_append.mp (by
          have hsub : (rowLo ++ cs).Sublist ((ci :: r :: rs) ++ dstTail ++ pool) := by
            simp only [List.append_assoc]
            exact List.sublist_append_of_sublist_right ((List.take_sublist _ _).append (List.take_sublist _ _))
          exact hsub.nodup hnd)).2.2 u hm u hu rfl)).trans (hcs0 u hu)
      rw [addGidneyKeep_cancel (r :: rs) rowLo cs ci rowTop hlo_len.symm (List.cons_ne_nil _ _)
            hcs_len hnd_keep _ [] _ hs0a_cs0 ((ho1 rowTop htop_not_lo).trans htop0)]
      exact xorWhenFalse_inv ci rowLo hnd_lo s [] _

/-! ### Full-Held `prawNoTopFullHeld` and `ptriNoTopFullHeld` -/

def prawNoTopFullHeldMake (xs dstFrom1 pool : List Wire) : Program :=
  match xs with
  | c0 :: r0 :: r1 :: rs =>
      let rest0 := r0 :: r1 :: rs
      let k0 := rest0.length
      let row0Lo := dstFrom1.take k0
      let rLast := (dstFrom1.drop k0).headD 0
      let cs0 := pool.take (k0 - 2)
      prawRow0Make c0 rest0 row0Lo rLast cs0 ++
      triRowsKeepMake rest0 (dstFrom1.drop 2) pool
  | _ => []

def prawNoTopFullHeldClear (xs dstFrom1 pool : List Wire) : Program :=
  match xs with
  | c0 :: r0 :: r1 :: rs =>
      let rest0 := r0 :: r1 :: rs
      let k0 := rest0.length
      let row0Lo := dstFrom1.take k0
      let rLast := (dstFrom1.drop k0).headD 0
      triRowsKeepClear rest0 (dstFrom1.drop 2) pool ++
      prawRow0Clear c0 rest0 row0Lo rLast
  | _ => []

def ptriNoTopFullHeldMake (xs dstFrom1 pool : List Wire) : Program :=
  match xs with
  | c0 :: c1 :: r2 :: rs =>
      let rest0 := c1 :: r2 :: rs
      let rest1 := r2 :: rs
      let k0 := rest0.length
      let L1 := rest1.length
      let row1 := (dstFrom1.drop 2).take (L1 + 1)
      let row1Lo := (dstFrom1.drop 2).take L1
      let row1Top := (dstFrom1.drop (2 + L1)).headD 0
      let cs1 := pool.take (L1 - 1)
      row0InitLoop c0 rest0 (dstFrom1.take k0) ++
      (xorWhenFalse c1 row1Lo ++ addGidney rest1 row1Lo cs1 (some c1) (some row1Top) ++
        xorWhenFalse c1 row1) ++
      triRowsKeepMake rest1 (dstFrom1.drop 4) pool
  | _ => []

def ptriNoTopFullHeldClear (xs dstFrom1 pool : List Wire) : Program :=
  match xs with
  | c0 :: c1 :: r2 :: rs =>
      let rest0 := c1 :: r2 :: rs
      let rest1 := r2 :: rs
      let k0 := rest0.length
      let L1 := rest1.length
      let row1 := (dstFrom1.drop 2).take (L1 + 1)
      triRowsKeepClear rest1 (dstFrom1.drop 4) pool ++
      sqRow1Inv0T c0 c1 rest1 row1 ++
      row0InitLoop c0 rest0 (dstFrom1.take k0)
  | _ => []

def prawNoTopFullHeld_poolUsed (k : Nat) : Nat := triCarryNeed (k - 1)
def ptriNoTopFullHeld_poolUsed (k : Nat) : Nat := triCarryNeed (k - 2)

theorem prawNoTopFullHeldMake_counts (xs dstFrom1 pool : List Wire)
    (hge : 3 ≤ xs.length) (hdst : dstFrom1.length = 2 * xs.length - 2)
    (hpool : max (xs.length - 3) (triCarryNeed (xs.length - 1)) ≤ pool.length) :
    progCounts (prawNoTopFullHeldMake xs dstFrom1 pool) =
      Counts.add ⟨xs.length - 2, xs.length - 3, 7 * (xs.length - 1) - 5⟩
        ⟨triTofNeed (xs.length - 1), 0,
         10 * triTofNeed (xs.length - 1) + 2 * (xs.length - 2)⟩ := by
  rcases xs with _ | ⟨c0, _ | ⟨r0, _ | ⟨r1, rs⟩⟩⟩ <;> simp at hge
  set rest0 := r0 :: r1 :: rs
  have hxs_l : (c0 :: rest0).length = rs.length + 3 := rfl
  have hr0_l : rest0.length = rs.length + 2 := rfl
  rw [hxs_l] at hdst hpool
  have hpool_r : triCarryNeed rest0.length ≤ pool.length := by
    have : rs.length + 3 - 1 = rest0.length := by omega
    rw [this] at hpool; omega
  have hlen : rest0.length = (dstFrom1.take rest0.length).length := by simp [hdst, hr0_l]; omega
  have hcs : rest0.length - 2 ≤ (pool.take (rest0.length - 2)).length := by
    simp only [List.length_take, Nat.le_min]; exact ⟨le_rfl, by omega⟩
  rw [prawNoTopFullHeldMake, progCounts_append,
    prawRow0Make_counts c0 rest0 _ _ _ hlen (by simp [rest0]) hcs,
    triRowsKeepMake_counts rest0 (dstFrom1.drop 2) pool (by simp [hr0_l, hdst]; omega) hpool_r]
  rfl

theorem prawNoTopFullHeldClear_counts (xs dstFrom1 pool : List Wire)
    (hge : 3 ≤ xs.length) (hdst : dstFrom1.length = 2 * xs.length - 2)
    (hpool : triCarryNeed (xs.length - 1) ≤ pool.length) :
    progCounts (prawNoTopFullHeldClear xs dstFrom1 pool) =
      Counts.add ⟨0, triTofNeed (xs.length - 1),
                  10 * triTofNeed (xs.length - 1) + 2 * (xs.length - 2)⟩
        ⟨0, xs.length - 2, 7 * (xs.length - 1)⟩ := by
  rcases xs with _ | ⟨c0, _ | ⟨r0, _ | ⟨r1, rs⟩⟩⟩ <;> simp at hge
  set rest0 := r0 :: r1 :: rs
  have hxs_l : (c0 :: rest0).length = rs.length + 3 := rfl
  have hr0_l : rest0.length = rs.length + 2 := rfl
  rw [hxs_l] at hdst hpool
  have hpool_r : triCarryNeed rest0.length ≤ pool.length := by
    have : rs.length + 3 - 1 = rest0.length := by omega
    rwa [this] at hpool
  have hlen : rest0.length = (dstFrom1.take rest0.length).length := by simp [hdst, hr0_l]; omega
  rw [prawNoTopFullHeldClear, progCounts_append,
    triRowsKeepClear_counts rest0 (dstFrom1.drop 2) pool (by simp [hr0_l, hdst]; omega) hpool_r,
    prawRow0Clear_counts c0 rest0 _ _ hlen (by simp [rest0])]
  rfl

theorem ptriNoTopFullHeldMake_counts (xs dstFrom1 pool : List Wire)
    (hge : 3 ≤ xs.length) (hdst : dstFrom1.length = 2 * xs.length - 2)
    (hpool : max (xs.length - 3) (triCarryNeed (xs.length - 2)) ≤ pool.length) :
    progCounts (ptriNoTopFullHeldMake xs dstFrom1 pool) =
      Counts.add
        (Counts.add ⟨0, 0, 3 * (xs.length - 1)⟩
          (Counts.add (Counts.add ⟨0, 0, 2 * (xs.length - 2)⟩
            (addGidneyCnt (xs.length - 2) (xs.length - 2) true true))
            ⟨0, 0, 2 * (xs.length - 1)⟩))
        ⟨triTofNeed (xs.length - 2), 0,
         10 * triTofNeed (xs.length - 2) + 2 * (xs.length - 3)⟩ := by
  rcases xs with _ | ⟨c0, _ | ⟨c1, _ | ⟨r2, rs⟩⟩⟩ <;> simp at hge
  set rest0 := c1 :: r2 :: rs
  set rest1 := r2 :: rs
  have hxs_l : (c0 :: rest0).length = rs.length + 3 := rfl
  have hr0_l : rest0.length = rs.length + 2 := rfl
  have hr1_l : rest1.length = rs.length + 1 := rfl
  rw [hxs_l] at hdst hpool
  have hpool_r : triCarryNeed rest1.length ≤ pool.length := by
    have : rs.length + 3 - 2 = rest1.length := by omega
    rw [this] at hpool; omega
  have h0len : rest0.length = (dstFrom1.take rest0.length).length := by simp [hr0_l, hdst]; omega
  have hlo_len : ((dstFrom1.drop 2).take rest1.length).length = rest1.length := by
    simp [hr1_l, hdst]; omega
  have hrow_len : ((dstFrom1.drop 2).take (rest1.length + 1)).length = rest1.length + 1 := by
    simp [hr1_l, hdst]; omega
  have hcs_len : (pool.take (rest1.length - 1)).length = rest1.length - 1 := by
    simp only [List.length_take]; omega
  rw [ptriNoTopFullHeldMake, progCounts_append, progCounts_append, progCounts_append, progCounts_append,
    row0InitLoop_counts c0 rest0 _ h0len, xorWhenFalse_counts,
    addGidney_counts rest1 _ _ (some c1) (some _) (by rw [hlo_len, hcs_len]),
    xorWhenFalse_counts,
    triRowsKeepMake_counts rest1 (dstFrom1.drop 4) pool (by simp [hr1_l, hdst]; omega) hpool_r]
  dsimp only [rest1] at hlo_len hrow_len
  simp only [hlo_len, hrow_len, Option.isSome_some]
  rfl

theorem ptriNoTopFullHeldClear_counts (xs dstFrom1 pool : List Wire)
    (hge : 3 ≤ xs.length) (hdst : dstFrom1.length = 2 * xs.length - 2)
    (hpool : triCarryNeed (xs.length - 2) ≤ pool.length) :
    progCounts (ptriNoTopFullHeldClear xs dstFrom1 pool) =
      Counts.add
        (Counts.add ⟨0, triTofNeed (xs.length - 2),
          10 * triTofNeed (xs.length - 2) + 2 * (xs.length - 3)⟩
          (if xs.length - 2 = 1 then ⟨0, 1, 10⟩ else ⟨0, xs.length - 2, 17 * (xs.length - 2) - 5⟩))
        ⟨0, 0, 3 * (xs.length - 1)⟩ := by
  rcases xs with _ | ⟨c0, _ | ⟨c1, _ | ⟨r2, rs⟩⟩⟩ <;> simp at hge
  set rest0 := c1 :: r2 :: rs
  set rest1 := r2 :: rs
  have hxs_l : (c0 :: rest0).length = rs.length + 3 := rfl
  have hr0_l : rest0.length = rs.length + 2 := rfl
  have hr1_l : rest1.length = rs.length + 1 := rfl
  rw [hxs_l] at hdst hpool
  have hpool_r : triCarryNeed rest1.length ≤ pool.length := by
    have : rs.length + 3 - 2 = rest1.length := by omega
    rwa [this] at hpool
  have h0len : rest0.length = (dstFrom1.take rest0.length).length := by simp [hr0_l, hdst]; omega
  have hrow_len : ((dstFrom1.drop 2).take (rest1.length + 1)).length = rest1.length + 1 := by
    simp [hr1_l, hdst]; omega
  rw [ptriNoTopFullHeldClear, progCounts_append, progCounts_append,
    triRowsKeepClear_counts rest1 (dstFrom1.drop 4) pool (by simp [hr1_l, hdst]; omega) hpool_r,
    sqRow1Inv0T_counts c0 c1 rest1 _ hrow_len (List.cons_ne_nil _ _),
    row0InitLoop_counts c0 rest0 _ h0len]
  rfl

theorem prawNoTopFullHeldMake_wires (xs dstFrom1 pool : List Wire)
    (hge : 3 ≤ xs.length) (hdst : dstFrom1.length = 2 * xs.length - 2) :
    wires (prawNoTopFullHeldMake xs dstFrom1 pool) ⊆ (xs ++ dstFrom1 ++ pool).toFinset := by
  rcases xs with _ | ⟨c0, _ | ⟨r0, _ | ⟨r1, rs⟩⟩⟩ <;> simp at hge
  set rest0 := r0 :: r1 :: rs
  have hxs_l : (c0 :: rest0).length = rs.length + 3 := rfl
  have hr0_l : rest0.length = rs.length + 2 := rfl
  rw [hxs_l] at hdst
  have hlast_mem : (dstFrom1.drop rest0.length).headD 0 ∈ dstFrom1 := by
    have hne : dstFrom1.drop rest0.length ≠ [] := by
      intro h; have := congrArg List.length h; simp [hr0_l, hdst] at this; omega
    cases h : dstFrom1.drop rest0.length with
    | nil => exact absurd h hne
    | cons x xs' => simp only [List.headD_cons]; exact List.mem_of_mem_drop (h ▸ List.mem_cons_self)
  intro u hu
  rw [prawNoTopFullHeldMake] at hu
  simp only [wires_append, Finset.mem_union] at hu
  rcases hu with h1 | h2
  · have hm := prawRow0Make_wires c0 rest0 (dstFrom1.take rest0.length)
      ((dstFrom1.drop rest0.length).headD 0) (pool.take (rest0.length - 2))
      (by simp [hr0_l, hdst]; omega) h1
    simp only [List.mem_toFinset, List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at hm ⊢
    rcases hm with rfl | (((hr | hd) | rfl) | hp)
    · left; left; left; rfl
    · left; left; right; exact hr
    · left; right; exact List.mem_of_mem_take hd
    · left; right; exact hlast_mem
    · right; exact List.mem_of_mem_take hp
  · have hm := triRowsKeepMake_wires rest0 (dstFrom1.drop 2) pool (by simp [hr0_l, hdst]; omega) h2
    simp only [List.mem_toFinset, List.mem_append, List.mem_cons] at hm ⊢
    rcases hm with (hr | hd) | hp
    · left; left; right; exact hr
    · left; right; exact List.mem_of_mem_drop hd
    · right; exact hp

theorem prawNoTopFullHeldClear_wires (xs dstFrom1 pool : List Wire)
    (hge : 3 ≤ xs.length) (hdst : dstFrom1.length = 2 * xs.length - 2) :
    wires (prawNoTopFullHeldClear xs dstFrom1 pool) ⊆ (xs ++ dstFrom1 ++ pool).toFinset := by
  rcases xs with _ | ⟨c0, _ | ⟨r0, _ | ⟨r1, rs⟩⟩⟩ <;> simp at hge
  set rest0 := r0 :: r1 :: rs
  have hxs_l : (c0 :: rest0).length = rs.length + 3 := rfl
  have hr0_l : rest0.length = rs.length + 2 := rfl
  rw [hxs_l] at hdst
  have hlast_mem : (dstFrom1.drop rest0.length).headD 0 ∈ dstFrom1 := by
    have hne : dstFrom1.drop rest0.length ≠ [] := by
      intro h; have := congrArg List.length h; simp [hr0_l, hdst] at this; omega
    cases h : dstFrom1.drop rest0.length with
    | nil => exact absurd h hne
    | cons x xs' => simp only [List.headD_cons]; exact List.mem_of_mem_drop (h ▸ List.mem_cons_self)
  intro u hu
  rw [prawNoTopFullHeldClear] at hu
  simp only [wires_append, Finset.mem_union] at hu
  rcases hu with h2 | h1
  · have hm := triRowsKeepClear_wires rest0 (dstFrom1.drop 2) pool (by simp [hr0_l, hdst]; omega) h2
    simp only [List.mem_toFinset, List.mem_append, List.mem_cons] at hm ⊢
    rcases hm with (hr | hd) | hp
    · left; left; right; exact hr
    · left; right; exact List.mem_of_mem_drop hd
    · right; exact hp
  · have hm := prawRow0Clear_wires c0 rest0 (dstFrom1.take rest0.length)
      ((dstFrom1.drop rest0.length).headD 0) (by simp [rest0]) (by simp [hr0_l, hdst]; omega) h1
    simp only [List.mem_toFinset, List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at hm ⊢
    rcases hm with rfl | ((hr | hd) | rfl)
    · left; left; left; rfl
    · left; left; right; exact hr
    · left; right; exact List.mem_of_mem_take hd
    · left; right; exact hlast_mem

theorem ptriNoTopFullHeldMake_wires (xs dstFrom1 pool : List Wire)
    (hge : 3 ≤ xs.length) (hdst : dstFrom1.length = 2 * xs.length - 2) :
    wires (ptriNoTopFullHeldMake xs dstFrom1 pool) ⊆ (xs ++ dstFrom1 ++ pool).toFinset := by
  rcases xs with _ | ⟨c0, _ | ⟨c1, _ | ⟨r2, rs⟩⟩⟩ <;> simp at hge
  set rest0 := c1 :: r2 :: rs
  set rest1 := r2 :: rs
  have hxs_l : (c0 :: rest0).length = rs.length + 3 := rfl
  have hr0_l : rest0.length = rs.length + 2 := rfl
  have hr1_l : rest1.length = rs.length + 1 := rfl
  rw [hxs_l] at hdst
  have htop_mem : (dstFrom1.drop (2 + rest1.length)).headD 0 ∈ dstFrom1 := by
    have hne : dstFrom1.drop (2 + rest1.length) ≠ [] := by
      intro h; have := congrArg List.length h; simp [hr1_l, hdst] at this; omega
    cases h : dstFrom1.drop (2 + rest1.length) with
    | nil => exact absurd h hne
    | cons x xs' => simp only [List.headD_cons]; exact List.mem_of_mem_drop (h ▸ List.mem_cons_self)
  intro u hu
  rw [ptriNoTopFullHeldMake] at hu
  simp only [wires_append, Finset.mem_union] at hu
  rcases hu with (h0 | ((h1a | h1b) | h1c)) | h2
  · have hm := row0InitLoop_wires c0 rest0 (dstFrom1.take rest0.length) h0
    simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢
    rcases hm with rfl | hr | hd
    · left; left; left; rfl
    · left; left; right; exact hr
    · left; right; exact List.mem_of_mem_take hd
  · have hm := xorWhenFalse_wires c1 ((dstFrom1.drop 2).take rest1.length) h1a
    simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢
    rcases hm with rfl | hd
    · left; left; right; exact List.mem_cons_self
    · left; right; exact List.mem_of_mem_drop (List.mem_of_mem_take hd)
  · have hm := addGidney_wires rest1 ((dstFrom1.drop 2).take rest1.length)
      (pool.take (rest1.length - 1)) (some c1) (some ((dstFrom1.drop (2 + rest1.length)).headD 0)) h1b
    simp only [List.mem_toFinset, List.mem_append, List.mem_cons, Option.toList_some,
      List.mem_singleton, List.not_mem_nil, or_false] at hm ⊢
    rcases hm with ((((hr | hd) | hp) | rfl) | rfl)
    · left; left; right; right; exact hr
    · left; right; exact List.mem_of_mem_drop (List.mem_of_mem_take hd)
    · right; exact List.mem_of_mem_take hp
    · left; left; right; exact List.mem_cons_self
    · left; right; exact htop_mem
  · have hm := xorWhenFalse_wires c1 ((dstFrom1.drop 2).take (rest1.length + 1)) h1c
    simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢
    rcases hm with rfl | hd
    · left; left; right; exact List.mem_cons_self
    · left; right; exact List.mem_of_mem_drop (List.mem_of_mem_take hd)
  · have hm := triRowsKeepMake_wires rest1 (dstFrom1.drop 4) pool (by simp [hr1_l, hdst]; omega) h2
    simp only [List.mem_toFinset, List.mem_append, List.mem_cons] at hm ⊢
    rcases hm with (hr | hd) | hp
    · left; left; right; right; exact hr
    · left; right; exact List.mem_of_mem_drop hd
    · right; exact hp

theorem ptriNoTopFullHeldClear_wires (xs dstFrom1 pool : List Wire)
    (hge : 3 ≤ xs.length) (hdst : dstFrom1.length = 2 * xs.length - 2) :
    wires (ptriNoTopFullHeldClear xs dstFrom1 pool) ⊆ (xs ++ dstFrom1 ++ pool).toFinset := by
  rcases xs with _ | ⟨c0, _ | ⟨c1, _ | ⟨r2, rs⟩⟩⟩ <;> simp at hge
  set rest0 := c1 :: r2 :: rs
  set rest1 := r2 :: rs
  have hxs_l : (c0 :: rest0).length = rs.length + 3 := rfl
  have hr0_l : rest0.length = rs.length + 2 := rfl
  have hr1_l : rest1.length = rs.length + 1 := rfl
  rw [hxs_l] at hdst
  intro u hu
  rw [ptriNoTopFullHeldClear] at hu
  simp only [wires_append, Finset.mem_union] at hu
  rcases hu with (h2 | h1) | h0
  · have hm := triRowsKeepClear_wires rest1 (dstFrom1.drop 4) pool (by simp [hr1_l, hdst]; omega) h2
    simp only [List.mem_toFinset, List.mem_append, List.mem_cons] at hm ⊢
    rcases hm with (hr | hd) | hp
    · left; left; right; right; exact hr
    · left; right; exact List.mem_of_mem_drop hd
    · right; exact hp
  · have hm := sqRow1Inv0T_wires c0 c1 rest1 ((dstFrom1.drop 2).take (rest1.length + 1)) h1
    simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢
    rcases hm with rfl | rfl | hr | hd
    · left; left; left; rfl
    · left; left; right; exact List.mem_cons_self
    · left; left; right; right; exact hr
    · left; right; exact List.mem_of_mem_drop (List.mem_of_mem_take hd)
  · have hm := row0InitLoop_wires c0 rest0 (dstFrom1.take rest0.length) h0
    simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢
    rcases hm with rfl | hr | hd
    · left; left; left; rfl
    · left; left; right; exact hr
    · left; right; exact List.mem_of_mem_take hd

private theorem take_append_drop_headD {α : Type*} [Inhabited α] (l : List α) (n : Nat)
    (hn : n + 1 ≤ l.length) :
    l.take (n + 1) = l.take n ++ [(l.drop n).headD default] := by
  have hne : l.drop n ≠ [] := by intro h; have := congrArg List.length h; simp at this; omega
  cases h : l.drop n with
  | nil => exact absurd h hne
  | cons x xs' =>
    simp only [List.headD_cons]
    have hsp : l = l.take n ++ x :: xs' := by rw [← h, List.take_append_drop]
    have hlen : (l.take n).length = n := by simp; omega
    conv_lhs => rw [hsp, List.take_append]
    rw [hlen]; simp [Nat.add_sub_cancel_left]

theorem prawNoTopFullHeldMake_physical (xs dstFrom1 pool : List Wire)
    (hge : 3 ≤ xs.length) (hdst : dstFrom1.length = 2 * xs.length - 2)
    (hnd : (xs ++ dstFrom1 ++ pool).Nodup) :
    GatePhysical (prawNoTopFullHeldMake xs dstFrom1 pool) := by
  rcases xs with _ | ⟨c0, _ | ⟨r0, _ | ⟨r1, rs⟩⟩⟩ <;> simp at hge
  set rest0 := r0 :: r1 :: rs
  have hrow0 : dstFrom1.take (rest0.length + 1) =
      dstFrom1.take rest0.length ++ [(dstFrom1.drop rest0.length).headD 0] :=
    take_append_drop_headD dstFrom1 rest0.length (by simp [rest0, hdst]; omega)
  have hnd0 : (c0 :: (rest0 ++ dstFrom1.take rest0.length ++ [(dstFrom1.drop rest0.length).headD 0] ++
      pool.take (rest0.length - 2))).Nodup := by
    have hsub : (c0 :: (rest0 ++ dstFrom1.take (rest0.length + 1) ++ pool.take (rest0.length - 2))).Sublist
        ((c0 :: rest0) ++ dstFrom1 ++ pool) := by
      simp only [List.cons_append, List.append_assoc]
      exact List.Sublist.cons₂ _ (List.Sublist.append (List.Sublist.refl _)
        ((List.take_sublist _ _).append (List.take_sublist _ _)))
    simpa only [hrow0, List.append_assoc] using hsub.nodup hnd
  have hnd1 : (rest0 ++ dstFrom1.drop 2 ++ pool).Nodup :=
    (((List.sublist_cons_self c0 rest0).append (List.drop_sublist 2 dstFrom1)).append
      (List.Sublist.refl pool)).nodup hnd
  exact gatePhysical_append
    (prawRow0Make_physical c0 rest0 _ _ _ (by simp [rest0, hdst]; omega) hnd0)
    (triRowsKeepMake_physical rest0 (dstFrom1.drop 2) pool (by simp [rest0, hdst]; omega) hnd1)

theorem prawNoTopFullHeldClear_physical (xs dstFrom1 pool : List Wire)
    (hge : 3 ≤ xs.length) (hdst : dstFrom1.length = 2 * xs.length - 2)
    (hnd : (xs ++ dstFrom1 ++ pool).Nodup) :
    GatePhysical (prawNoTopFullHeldClear xs dstFrom1 pool) := by
  rcases xs with _ | ⟨c0, _ | ⟨r0, _ | ⟨r1, rs⟩⟩⟩ <;> simp at hge
  set rest0 := r0 :: r1 :: rs
  have hrow0 : dstFrom1.take (rest0.length + 1) =
      dstFrom1.take rest0.length ++ [(dstFrom1.drop rest0.length).headD 0] :=
    take_append_drop_headD dstFrom1 rest0.length (by simp [rest0, hdst]; omega)
  have hnd0 : (c0 :: (rest0 ++ dstFrom1.take rest0.length ++ [(dstFrom1.drop rest0.length).headD 0])).Nodup := by
    have hsub : (c0 :: (rest0 ++ dstFrom1.take (rest0.length + 1))).Sublist
        ((c0 :: rest0) ++ dstFrom1 ++ pool) := by
      simp only [List.cons_append, List.append_assoc]
      exact List.Sublist.cons₂ _ (List.Sublist.append (List.Sublist.refl _)
        ((List.take_sublist _ _).trans (List.sublist_append_left _ _)))
    simpa only [hrow0, List.append_assoc] using hsub.nodup hnd
  have hnd1 : (rest0 ++ dstFrom1.drop 2 ++ pool).Nodup :=
    (((List.sublist_cons_self c0 rest0).append (List.drop_sublist 2 dstFrom1)).append
      (List.Sublist.refl pool)).nodup hnd
  exact gatePhysical_append
    (triRowsKeepClear_physical rest0 (dstFrom1.drop 2) pool (by simp [rest0, hdst]; omega) hnd1)
    (prawRow0Clear_physical c0 rest0 _ _ (by simp [rest0]) (by simp [rest0, hdst]; omega) hnd0)

theorem ptriNoTopFullHeldMake_physical (xs dstFrom1 pool : List Wire)
    (hge : 3 ≤ xs.length) (hdst : dstFrom1.length = 2 * xs.length - 2)
    (hnd : (xs ++ dstFrom1 ++ pool).Nodup) :
    GatePhysical (ptriNoTopFullHeldMake xs dstFrom1 pool) := by
  rcases xs with _ | ⟨c0, _ | ⟨c1, _ | ⟨r2, rs⟩⟩⟩ <;> simp at hge
  set rest0 := c1 :: r2 :: rs
  set rest1 := r2 :: rs
  have hnd0 : (c0 :: (rest0 ++ dstFrom1.take rest0.length)).Nodup := by
    have hsub : (c0 :: (rest0 ++ dstFrom1.take rest0.length)).Sublist ((c0 :: rest0) ++ dstFrom1 ++ pool) := by
      simp only [List.cons_append, List.append_assoc]
      exact List.Sublist.cons₂ _ (List.Sublist.append (List.Sublist.refl _)
        ((List.take_sublist _ _).trans (List.sublist_append_left _ _)))
    exact hsub.nodup hnd
  have hnd_r1_base : ((c1 :: rest1) ++ dstFrom1.drop 2 ++ pool).Nodup :=
    (((List.sublist_cons_self c0 rest0).append (List.drop_sublist 2 dstFrom1)).append
      (List.Sublist.refl pool)).nodup hnd
  have hxs_l : (c0 :: rest0).length = rs.length + 3 := rfl
  have hr1_l : rest1.length = rs.length + 1 := rfl
  rw [hxs_l] at hdst
  obtain ⟨hrow1_eq, hnd_row1, hnd_lo1, hnd_keep1, _⟩ :=
    triRow_nodup_helpers c1 rest1 (dstFrom1.drop 2) pool (by simp [hr1_l, hdst]; omega) hnd_r1_base
  have htop_eq : ((dstFrom1.drop 2).drop rest1.length).headD 0 = (dstFrom1.drop (2 + rest1.length)).headD 0 := by
    rw [List.drop_drop]
  rw [htop_eq] at hrow1_eq hnd_keep1
  have hnd_add1 : (rest1 ++ (dstFrom1.drop 2).take rest1.length ++ pool.take (rest1.length - 1) ++
      (some c1).toList ++ (some ((dstFrom1.drop (2 + rest1.length)).headD 0)).toList).Nodup := by
    simpa only [Option.toList_some, List.append_assoc] using hnd_keep1
  have hnd2 : (rest1 ++ dstFrom1.drop 4 ++ pool).Nodup := by
    have hsub : (rest1 ++ dstFrom1.drop 4 ++ pool).Sublist ((c0 :: c1 :: rest1) ++ dstFrom1 ++ pool) :=
      (((List.sublist_cons_self c1 rest1).trans (List.sublist_cons_self c0 (c1 :: rest1))).append
        (List.drop_sublist 4 dstFrom1)).append (List.Sublist.refl pool)
    exact hsub.nodup hnd
  exact gatePhysical_append
    (gatePhysical_append
      (row0InitLoop_physical c0 rest0 _ hnd0)
      (gatePhysical_append
        (gatePhysical_append (xorWhenFalse_physical c1 _ (List.nodup_cons.mp hnd_lo1).1)
          (addGidney_physical _ _ _ _ _ hnd_add1))
        (xorWhenFalse_physical c1 _ (List.nodup_cons.mp hnd_row1).1)))
    (triRowsKeepMake_physical rest1 (dstFrom1.drop 4) pool (by simp [hr1_l, hdst]; omega) hnd2)

theorem ptriNoTopFullHeldClear_physical (xs dstFrom1 pool : List Wire)
    (hge : 3 ≤ xs.length) (hdst : dstFrom1.length = 2 * xs.length - 2)
    (hnd : (xs ++ dstFrom1 ++ pool).Nodup) :
    GatePhysical (ptriNoTopFullHeldClear xs dstFrom1 pool) := by
  rcases xs with _ | ⟨c0, _ | ⟨c1, _ | ⟨r2, rs⟩⟩⟩ <;> simp at hge
  set rest0 := c1 :: r2 :: rs
  set rest1 := r2 :: rs
  have hxs_l : (c0 :: rest0).length = rs.length + 3 := rfl
  have hr1_l : rest1.length = rs.length + 1 := rfl
  rw [hxs_l] at hdst
  have hnd0 : (c0 :: (rest0 ++ dstFrom1.take rest0.length)).Nodup := by
    have hsub : (c0 :: (rest0 ++ dstFrom1.take rest0.length)).Sublist ((c0 :: rest0) ++ dstFrom1 ++ pool) := by
      simp only [List.cons_append, List.append_assoc]
      exact List.Sublist.cons₂ _ (List.Sublist.append (List.Sublist.refl _)
        ((List.take_sublist _ _).trans (List.sublist_append_left _ _)))
    exact hsub.nodup hnd
  have hnd1 : (c0 :: c1 :: (rest1 ++ (dstFrom1.drop 2).take (rest1.length + 1))).Nodup := by
    have hsub : (c0 :: c1 :: (rest1 ++ (dstFrom1.drop 2).take (rest1.length + 1))).Sublist
        ((c0 :: c1 :: rest1) ++ dstFrom1 ++ pool) := by
      simp only [List.cons_append, List.append_assoc]
      exact List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.append (List.Sublist.refl _)
        (((List.take_sublist _ _).trans (List.drop_sublist 2 dstFrom1)).trans (List.sublist_append_left _ _))))
    exact hsub.nodup hnd
  have hnd2 : (rest1 ++ dstFrom1.drop 4 ++ pool).Nodup :=
    ((((List.sublist_cons_self c1 rest1).trans (List.sublist_cons_self c0 (c1 :: rest1))).append
      (List.drop_sublist 4 dstFrom1)).append (List.Sublist.refl pool)).nodup hnd
  exact gatePhysical_append
    (gatePhysical_append
      (triRowsKeepClear_physical rest1 (dstFrom1.drop 4) pool (by simp [hr1_l, hdst]; omega) hnd2)
      (sqRow1Inv0T_physical c0 c1 rest1 _ hnd1))
    (row0InitLoop_physical c0 rest0 _ hnd0)

theorem prawNoTopFullHeld_spec (xs dstFrom1 pool : List Wire)
    (hge : 3 ≤ xs.length) (hdst : dstFrom1.length = 2 * xs.length - 2)
    (hpool : max (xs.length - 3) (triCarryNeed (xs.length - 1)) ≤ pool.length)
    (hnd : (xs ++ dstFrom1 ++ pool).Nodup)
    (s : State) (m : List Bool)
    (hdst0 : AllZero dstFrom1 s.basis) (hpool0 : AllZero pool s.basis) :
    let out := run (prawNoTopFullHeldMake xs dstFrom1 pool) m s
    out.phase = s.phase ∧
    2 * regValue dstFrom1 out.basis + 2 ^ xs.length * regValue xs s.basis =
      regValue xs s.basis * regValue xs s.basis + regValue xs s.basis +
        2 ^ xs.length * (2 ^ (xs.length - 1) - 1) ∧
    (∀ w, w ∉ dstFrom1 ++ pool → out.basis w = s.basis w) := by
  rcases xs with _ | ⟨c0, _ | ⟨r0, _ | ⟨r1, rs⟩⟩⟩ <;> simp at hge
  set rest0 := r0 :: r1 :: rs
  set k0 := rest0.length
  have hxs_l : (c0 :: rest0).length = rs.length + 3 := rfl
  have hr0_l : rest0.length = rs.length + 2 := rfl
  have hk0_l : k0 = rs.length + 2 := rfl
  rw [hxs_l] at hdst hpool
  have hpool_r : triCarryNeed rest0.length ≤ pool.length := by
    have : rs.length + 3 - 1 = rest0.length := by omega
    rw [this] at hpool; omega
  have hrow0 : dstFrom1.take (k0 + 1) = dstFrom1.take k0 ++ [(dstFrom1.drop k0).headD 0] :=
    take_append_drop_headD dstFrom1 k0 (by simp [hk0_l, hdst]; omega)
  have hnd0 : (c0 :: (rest0 ++ dstFrom1.take k0 ++ [(dstFrom1.drop k0).headD 0] ++
      pool.take (k0 - 2))).Nodup := by
    have hsub : (c0 :: (rest0 ++ dstFrom1.take (k0 + 1) ++ pool.take (k0 - 2))).Sublist
        ((c0 :: rest0) ++ dstFrom1 ++ pool) := by
      simp only [List.cons_append, List.append_assoc]
      exact List.Sublist.cons₂ _ (List.Sublist.append (List.Sublist.refl _)
        ((List.take_sublist _ _).append (List.take_sublist _ _)))
    simpa only [hrow0, List.append_assoc] using hsub.nodup hnd
  have hnd1 : (rest0 ++ dstFrom1.drop 2 ++ pool).Nodup :=
    (((List.sublist_cons_self c0 rest0).append (List.drop_sublist 2 dstFrom1)).append
      (List.Sublist.refl pool)).nodup hnd
  rw [prawNoTopFullHeldMake, run_append]
  set p0 := prawRow0Make c0 rest0 (dstFrom1.take k0) ((dstFrom1.drop k0).headD 0) (pool.take (k0 - 2))
  set s1 := run p0 (m.take (measurementCount p0)) s
  obtain ⟨hp1, hval1, hout1⟩ := prawRow0_spec c0 rest0 (dstFrom1.take k0) ((dstFrom1.drop k0).headD 0)
    (pool.take (k0 - 2)) (by simp [hk0_l, hr0_l, hdst]; omega) (by simp [rest0])
    (by simp only [List.length_take, Nat.le_min]; exact ⟨le_rfl, by omega⟩)
    hnd0 s (m.take (measurementCount p0))
    (fun w hw => hdst0 w (List.mem_of_mem_take (hrow0 ▸ hw)))
    (fun w hw => hpool0 w (List.mem_of_mem_take hw))
  have hdisj_dp : ∀ w ∈ dstFrom1.drop (k0 + 1) ++ pool, w ∉ dstFrom1.take (k0 + 1) := by
    intro w hw hm
    have hnd_dp : (dstFrom1.take (k0 + 1) ++ (dstFrom1.drop (k0 + 1) ++ pool)).Nodup := by
      rw [← List.append_assoc, List.take_append_drop]
      have hsub : (dstFrom1 ++ pool).Sublist ((c0 :: rest0) ++ dstFrom1 ++ pool) := by
        simp only [List.append_assoc]; exact List.sublist_append_of_sublist_right (List.Sublist.refl _)
      exact hsub.nodup hnd
    exact (List.nodup_append.mp hnd_dp).2.2 w hm w hw rfl
  have hs1_hi0 : AllZero ((dstFrom1.drop 2).drop (rest0.length - 1)) s1.basis := by
    intro w hw; rw [List.drop_drop] at hw
    have heq : 2 + (rest0.length - 1) = k0 + 1 := by simp [hk0_l, hr0_l]; omega
    rw [heq] at hw
    rw [hout1 w (by rw [← hrow0]; exact hdisj_dp w (List.mem_append_left _ hw))]
    exact hdst0 w (List.mem_of_mem_drop hw)
  have hs1_pool0 : AllZero pool s1.basis := fun w hw => by
    rw [hout1 w (by rw [← hrow0]; exact hdisj_dp w (List.mem_append_right _ hw))]
    exact hpool0 w hw
  obtain ⟨hp2, hval2, hout2⟩ := triRowsKeep_spec rest0 (dstFrom1.drop 2) pool
    (by simp [hr0_l, hdst]; omega) hpool_r hnd1 s1 _ hs1_hi0 hs1_pool0
  have htake2_out : ∀ w ∈ dstFrom1.take 2,
      (run (triRowsKeepMake rest0 (dstFrom1.drop 2) pool) (m.drop (measurementCount p0)) s1).basis w = s1.basis w := by
    intro w hw
    apply hout2 w
    have hnd_dp : (dstFrom1.take 2 ++ (dstFrom1.drop 2 ++ pool)).Nodup := by
      rw [← List.append_assoc, List.take_append_drop]
      have hsub : (dstFrom1 ++ pool).Sublist ((c0 :: rest0) ++ dstFrom1 ++ pool) := by
        simp only [List.append_assoc]; exact List.sublist_append_of_sublist_right (List.Sublist.refl _)
      exact hsub.nodup hnd
    exact fun hm => (List.nodup_append.mp hnd_dp).2.2 w hw w hm rfl
  have htri_s1 : triContrib rest0 s1.basis = triContrib rest0 s.basis := by
    have hdisj_x : ∀ w ∈ rest0, w ∉ dstFrom1.take (k0 + 1) := fun w hw hm => by
      have hsub : (rest0 ++ dstFrom1.take (k0 + 1)).Sublist ((c0 :: rest0) ++ dstFrom1 ++ pool) :=
        ((List.sublist_cons_self c0 rest0).append (List.take_sublist _ _)).trans (List.sublist_append_left _ _)
      exact (List.nodup_append.mp (hsub.nodup hnd)).2.2 w hw w hm rfl
    have hcongr : ∀ (l : List Wire), (∀ w ∈ l, s1.basis w = s.basis w) →
        triContrib l s1.basis = triContrib l s.basis := by
      intro l; induction l with
      | nil => intro _; rfl
      | cons a as' iht =>
        intro hag; cases as' with
        | nil => rfl
        | cons a' as'' =>
          simp only [triContrib]
          rw [hag a List.mem_cons_self,
              regValue_congr (a' :: as'') _ _ (fun w hw => hag w (List.mem_cons_of_mem _ hw)),
              iht (fun w hw => hag w (List.mem_cons_of_mem _ hw))]
    exact hcongr rest0 (fun w hw => hout1 w (by rw [← hrow0]; exact hdisj_x w hw))
  refine ⟨hp2.trans hp1, ?_, ?_⟩
  · have hdst_sp : dstFrom1 = dstFrom1.take 2 ++ dstFrom1.drop 2 := (List.take_append_drop 2 dstFrom1).symm
    have ht2_len : (dstFrom1.take 2).length = 2 := by simp [hdst]; omega
    have hrow_sp : dstFrom1.take (k0 + 1) = dstFrom1.take 2 ++ (dstFrom1.drop 2).take (k0 - 1) := by
      have h1 : (dstFrom1.take 2 ++ dstFrom1.drop 2).take (k0 + 1) =
          dstFrom1.take 2 ++ (dstFrom1.drop 2).take (k0 - 1) := by
        rw [List.take_append, ht2_len, List.take_of_length_le (by omega)]
        have : k0 + 1 - 2 = k0 - 1 := by omega
        rw [this]
      rwa [List.take_append_drop] at h1
    have hrv_tot : regValue dstFrom1
        (run (triRowsKeepMake rest0 (dstFrom1.drop 2) pool) (m.drop (measurementCount p0)) s1).basis =
        triContrib (c0 :: rest0) s.basis := by
      conv_lhs => arg 1; rw [hdst_sp]
      rw [regValue_append, ht2_len, regValue_congr (dstFrom1.take 2) _ _ htake2_out, hval2, htri_s1]
      have hrv1 : regValue (dstFrom1.take (k0 + 1)) s1.basis =
          regValue (dstFrom1.take 2) s1.basis + 4 * regValue ((dstFrom1.drop 2).take (k0 - 1)) s1.basis := by
        rw [hrow_sp, regValue_append, ht2_len]; norm_num
      have hval1' : regValue (dstFrom1.take (k0 + 1)) s1.basis =
          (if s.basis c0 = true then regValue rest0 s.basis + 1 else 2 ^ rest0.length - regValue rest0 s.basis) := by
        rw [hrow0]; exact hval1
      have htc_eq : triContrib (c0 :: rest0) s.basis =
          (if s.basis c0 = true then regValue rest0 s.basis + 1 else 2 ^ rest0.length - regValue rest0 s.basis) +
            4 * triContrib rest0 s.basis := rfl
      rw [htc_eq, ← hval1', hrv1]
      dsimp only [k0]
      ring
    rw [hrv_tot]
    exact two_mul_triContrib (c0 :: rest0) s.basis (by simp)
  · intro w hw
    simp only [List.mem_append, not_or] at hw
    rw [hout2 w (by simp only [List.mem_append, not_or]; exact ⟨fun hm => hw.1 (List.mem_of_mem_drop hm), hw.2⟩),
        hout1 w (by rw [← hrow0]; exact fun hm => hw.1 (List.mem_of_mem_take hm))]

theorem prawNoTopFullHeld_cancel (xs dstFrom1 pool : List Wire)
    (hge : 3 ≤ xs.length) (hdst : dstFrom1.length = 2 * xs.length - 2)
    (hpool : max (xs.length - 3) (triCarryNeed (xs.length - 1)) ≤ pool.length)
    (hnd : (xs ++ dstFrom1 ++ pool).Nodup)
    (s : State) (m1 m2 : List Bool)
    (hdst0 : AllZero dstFrom1 s.basis) (hpool0 : AllZero pool s.basis) :
    run (prawNoTopFullHeldClear xs dstFrom1 pool) m2
      (run (prawNoTopFullHeldMake xs dstFrom1 pool) m1 s) = s := by
  rcases xs with _ | ⟨c0, _ | ⟨r0, _ | ⟨r1, rs⟩⟩⟩ <;> simp at hge
  set rest0 := r0 :: r1 :: rs
  set k0 := rest0.length
  have hxs_l : (c0 :: rest0).length = rs.length + 3 := rfl
  have hr0_l : rest0.length = rs.length + 2 := rfl
  have hk0_l : k0 = rs.length + 2 := rfl
  rw [hxs_l] at hdst hpool
  have hpool_r : triCarryNeed rest0.length ≤ pool.length := by
    have : rs.length + 3 - 1 = rest0.length := by omega
    rw [this] at hpool; omega
  have hrow0 : dstFrom1.take (k0 + 1) = dstFrom1.take k0 ++ [(dstFrom1.drop k0).headD 0] :=
    take_append_drop_headD dstFrom1 k0 (by simp [hk0_l, hdst]; omega)
  have hnd0 : (c0 :: (rest0 ++ dstFrom1.take k0 ++ [(dstFrom1.drop k0).headD 0] ++
      pool.take (k0 - 2))).Nodup := by
    have hsub : (c0 :: (rest0 ++ dstFrom1.take (k0 + 1) ++ pool.take (k0 - 2))).Sublist
        ((c0 :: rest0) ++ dstFrom1 ++ pool) := by
      simp only [List.cons_append, List.append_assoc]
      exact List.Sublist.cons₂ _ (List.Sublist.append (List.Sublist.refl _)
        ((List.take_sublist _ _).append (List.take_sublist _ _)))
    simpa only [hrow0, List.append_assoc] using hsub.nodup hnd
  have hnd1 : (rest0 ++ dstFrom1.drop 2 ++ pool).Nodup :=
    (((List.sublist_cons_self c0 rest0).append (List.drop_sublist 2 dstFrom1)).append
      (List.Sublist.refl pool)).nodup hnd
  rw [prawNoTopFullHeldMake, prawNoTopFullHeldClear, run_append, run_append]
  set p0 := prawRow0Make c0 rest0 (dstFrom1.take k0) ((dstFrom1.drop k0).headD 0) (pool.take (k0 - 2))
  set s1 := run p0 (m1.take (measurementCount p0)) s
  obtain ⟨_, _, hout1⟩ := prawRow0_spec c0 rest0 (dstFrom1.take k0) ((dstFrom1.drop k0).headD 0)
    (pool.take (k0 - 2)) (by simp [hk0_l, hr0_l, hdst]; omega) (by simp [rest0])
    (by simp only [List.length_take, Nat.le_min]; exact ⟨le_rfl, by omega⟩)
    hnd0 s _
    (fun w hw => hdst0 w (List.mem_of_mem_take (hrow0 ▸ hw)))
    (fun w hw => hpool0 w (List.mem_of_mem_take hw))
  have hdisj_dp : ∀ w ∈ dstFrom1.drop (k0 + 1) ++ pool, w ∉ dstFrom1.take (k0 + 1) := by
    intro w hw hm
    have hnd_dp : (dstFrom1.take (k0 + 1) ++ (dstFrom1.drop (k0 + 1) ++ pool)).Nodup := by
      rw [← List.append_assoc, List.take_append_drop]
      have hsub : (dstFrom1 ++ pool).Sublist ((c0 :: rest0) ++ dstFrom1 ++ pool) := by
        simp only [List.append_assoc]; exact List.sublist_append_of_sublist_right (List.Sublist.refl _)
      exact hsub.nodup hnd
    exact (List.nodup_append.mp hnd_dp).2.2 w hm w hw rfl
  have hs1_hi0 : AllZero ((dstFrom1.drop 2).drop (rest0.length - 1)) s1.basis := by
    intro w hw; rw [List.drop_drop] at hw
    have heq : 2 + (rest0.length - 1) = k0 + 1 := by simp [hk0_l, hr0_l]; omega
    rw [heq] at hw
    rw [hout1 w (by rw [← hrow0]; exact hdisj_dp w (List.mem_append_left _ hw))]
    exact hdst0 w (List.mem_of_mem_drop hw)
  have hs1_pool0 : AllZero pool s1.basis := fun w hw => by
    rw [hout1 w (by rw [← hrow0]; exact hdisj_dp w (List.mem_append_right _ hw))]
    exact hpool0 w hw
  rw [triRowsKeep_cancel rest0 (dstFrom1.drop 2) pool (by simp [hr0_l, hdst]; omega)
    hpool_r hnd1 s1 _ _ hs1_hi0 hs1_pool0]
  exact prawRow0_cancel c0 rest0 (dstFrom1.take k0) ((dstFrom1.drop k0).headD 0) (pool.take (k0 - 2))
    (by simp [hk0_l, hr0_l, hdst]; omega) (by simp [rest0])
    (by simp only [List.length_take, Nat.le_min]; exact ⟨le_rfl, by omega⟩)
    hnd0 s _ _
    (fun w hw => hdst0 w (List.mem_of_mem_take (hrow0 ▸ hw)))
    (fun w hw => hpool0 w (List.mem_of_mem_take hw))

theorem ptriNoTopFullHeld_spec (xs dstFrom1 pool : List Wire)
    (hge : 3 ≤ xs.length) (hdst : dstFrom1.length = 2 * xs.length - 2)
    (hpool : max (xs.length - 3) (triCarryNeed (xs.length - 2)) ≤ pool.length)
    (hnd : (xs ++ dstFrom1 ++ pool).Nodup)
    (s : State) (m : List Bool)
    (hdst0 : AllZero dstFrom1 s.basis) (hpool0 : AllZero pool s.basis) :
    let out := run (ptriNoTopFullHeldMake xs dstFrom1 pool) m s
    out.phase = s.phase ∧
    2 * regValue dstFrom1 out.basis + 2 + 2 ^ xs.length * regValue xs s.basis =
      regValue xs s.basis * regValue xs s.basis + regValue xs s.basis +
        2 ^ xs.length * (2 ^ (xs.length - 1) - 1) ∧
    (∀ w, w ∉ dstFrom1 ++ pool → out.basis w = s.basis w) := by
  rcases xs with _ | ⟨c0, _ | ⟨c1, _ | ⟨r2, rs⟩⟩⟩ <;> simp at hge
  set rest0 := c1 :: r2 :: rs
  set rest1 := r2 :: rs
  set k0 := rest0.length
  set L1 := rest1.length
  have hxs_l : (c0 :: rest0).length = rs.length + 3 := rfl
  have hr0_l : rest0.length = rs.length + 2 := rfl
  have hk0_l : k0 = rs.length + 2 := rfl
  have hL1_l : L1 = rs.length + 1 := rfl
  rw [hxs_l] at hdst hpool
  have hpool_r : triCarryNeed rest1.length ≤ pool.length := by
    have : rs.length + 3 - 2 = rest1.length := by omega
    rw [this] at hpool; omega
  set row1 := (dstFrom1.drop 2).take (L1 + 1)
  set row1Lo := (dstFrom1.drop 2).take L1
  set row1Top := (dstFrom1.drop (2 + L1)).headD 0
  set cs1 := pool.take (L1 - 1)
  have hnd0 : (c0 :: (rest0 ++ dstFrom1.take k0)).Nodup := by
    have hsub : (c0 :: (rest0 ++ dstFrom1.take k0)).Sublist ((c0 :: rest0) ++ dstFrom1 ++ pool) := by
      simp only [List.cons_append, List.append_assoc]
      exact List.Sublist.cons₂ _ (List.Sublist.append (List.Sublist.refl _)
        ((List.take_sublist _ _).trans (List.sublist_append_left _ _)))
    exact hsub.nodup hnd
  have hnd_r1_base : ((c1 :: rest1) ++ dstFrom1.drop 2 ++ pool).Nodup :=
    (((List.sublist_cons_self c0 rest0).append (List.drop_sublist 2 dstFrom1)).append
      (List.Sublist.refl pool)).nodup hnd
  obtain ⟨hrow1_eq, hnd_row1, hnd_lo1, hnd_keep1, _⟩ :=
    triRow_nodup_helpers c1 rest1 (dstFrom1.drop 2) pool (by simp [hL1_l, hdst]; omega) hnd_r1_base
  have htop_eq : ((dstFrom1.drop 2).drop L1).headD 0 = row1Top := by
    dsimp only [row1Top]; rw [List.drop_drop]
  rw [htop_eq] at hrow1_eq hnd_keep1
  have hnd_add1 : (rest1 ++ row1Lo ++ cs1 ++ (some c1).toList ++ (some row1Top).toList).Nodup := by
    simpa only [Option.toList_some, List.append_assoc] using hnd_keep1
  have hnd2 : (rest1 ++ dstFrom1.drop 4 ++ pool).Nodup :=
    ((((List.sublist_cons_self c1 rest1).trans (List.sublist_cons_self c0 rest0)).append
      (List.drop_sublist 4 dstFrom1)).append (List.Sublist.refl pool)).nodup hnd
  have hm0 : measurementCount (row0InitLoop c0 rest0 (dstFrom1.take k0)) = 0 :=
    row0InitLoop_meas c0 rest0 _ (by simp [hk0_l, hr0_l, hdst]; omega)
  rw [ptriNoTopFullHeldMake, List.append_assoc, run_append, hm0, List.take_zero, List.drop_zero, run_append]
  set s1 := run (row0InitLoop c0 rest0 (dstFrom1.take k0)) [] s
  obtain ⟨hp1, hout1, _, hval1⟩ := row0InitLoop_spec c0 rest0 (dstFrom1.take k0)
    (by simp [hk0_l, hr0_l, hdst]; omega) hnd0 s [] (fun w hw => hdst0 w (List.mem_of_mem_take hw))
  set row1P := xorWhenFalse c1 row1Lo ++ addGidney rest1 row1Lo cs1 (some c1) (some row1Top) ++ xorWhenFalse c1 row1
  set s2 := run row1P (m.take (measurementCount row1P)) s1
  -- Evaluate row1P on s1!
  have hmx_lo : measurementCount (xorWhenFalse c1 row1Lo) = 0 := by
    have h := xorWhenFalse_counts c1 row1Lo; simp [progCounts] at h; exact h.2.1
  have hmx_row : measurementCount (xorWhenFalse c1 row1) = 0 := by
    have h := xorWhenFalse_counts c1 row1; simp [progCounts] at h; exact h.2.1
  have hs2_eq : s2 = run (xorWhenFalse c1 row1) []
      (run (addGidney rest1 row1Lo cs1 (some c1) (some row1Top)) (m.take (measurementCount row1P))
        (run (xorWhenFalse c1 row1Lo) [] s1)) := by
    dsimp only [s2, row1P]
    rw [List.append_assoc, run_append, hmx_lo, List.take_zero, List.drop_zero, run_append]
    have hmt : measurementCount (addGidney rest1 row1Lo cs1 (some c1) (some row1Top)) =
        measurementCount row1P := by
      simp only [row1P, measurementCount_append, hmx_lo, hmx_row]; omega
    have hmt' : measurementCount (xorWhenFalse c1 row1Lo ++ (addGidney rest1 row1Lo cs1 (some c1) (some row1Top) ++ xorWhenFalse c1 row1)) =
        measurementCount row1P := by
      simp only [row1P, measurementCount_append]; omega
    rw [hmt, hmt', List.take_take, Nat.min_self, ← run_take (xorWhenFalse c1 row1), hmx_row, List.take_zero]
  have hlo1_len : row1Lo.length = L1 := by simp [row1Lo, hL1_l, hdst]; omega
  have hrow1_len : row1.length = L1 + 1 := by simp [row1, hL1_l, hdst]; omega
  have hcs1_len : cs1.length = L1 - 1 := by
    simp only [cs1, List.length_take]; omega
  have hdisj_dst_pool : ∀ w ∈ pool, w ∉ dstFrom1 := fun w hw hm => by
    have hsub : (dstFrom1 ++ pool).Sublist ((c0 :: rest0) ++ dstFrom1 ++ pool) := by
      simp only [List.append_assoc]; exact List.sublist_append_of_sublist_right (List.Sublist.refl _)
    exact (List.nodup_append.mp (hsub.nodup hnd)).2.2 w hm w hw rfl
  have hdisj_x_dst : ∀ w ∈ c0 :: rest0, w ∉ dstFrom1 := fun w hw hm => by
    have hsub : ((c0 :: rest0) ++ dstFrom1).Sublist ((c0 :: rest0) ++ dstFrom1 ++ pool) :=
      List.sublist_append_left _ _
    exact (List.nodup_append.mp (hsub.nodup hnd)).2.2 w hw w hm rfl
  have hs1_pool0 : AllZero pool s1.basis := fun w hw =>
    (hout1 w (fun hm => hdisj_dst_pool w hw (List.mem_of_mem_take hm))).trans (hpool0 w hw)
  have hs1_cs10 : AllZero cs1 s1.basis := fun w hw => hs1_pool0 w (List.mem_of_mem_take hw)
  have htop_not_k0 : row1Top ∉ dstFrom1.take k0 := by
    have htop_in : row1Top ∈ dstFrom1.drop k0 := by
      have hne : dstFrom1.drop (2 + L1) ≠ [] := by
        intro h; have := congrArg List.length h; simp [hL1_l, hdst] at this; omega
      have hsub : (dstFrom1.drop (2 + L1)).Sublist (dstFrom1.drop k0) := by
        have heq : 2 + L1 = k0 + 1 := by omega
        rw [heq, ← List.drop_drop]; exact List.drop_sublist 1 _
      cases h : dstFrom1.drop (2 + L1) with
      | nil => exact absurd h hne
      | cons x xs' => exact hsub.subset (by simp [row1Top, h])
    have hnd_d : (dstFrom1.take k0 ++ dstFrom1.drop k0).Nodup := by
      rw [List.take_append_drop]
      have hsub : dstFrom1.Sublist ((c0 :: rest0) ++ dstFrom1 ++ pool) :=
        (List.sublist_append_of_sublist_right (List.Sublist.refl _)).trans (List.sublist_append_left _ _)
      exact hsub.nodup hnd
    exact fun hm => (List.nodup_append.mp hnd_d).2.2 row1Top hm row1Top htop_in rfl
  have hs1_top0 : s1.basis row1Top = false := (hout1 row1Top htop_not_k0).trans (by
    have hne : dstFrom1.drop (2 + L1) ≠ [] := by
      intro h; have := congrArg List.length h; simp [hL1_l, hdst] at this; omega
    cases h : dstFrom1.drop (2 + L1) with
    | nil => exact absurd h hne
    | cons x xs' =>
      have hrt : row1Top = x := by simp [row1Top, h]
      rw [hrt]; exact hdst0 x (List.mem_of_mem_drop (h ▸ List.mem_cons_self)))
  set s1a := run (xorWhenFalse c1 row1Lo) [] s1
  obtain ⟨hp1a, _, hout1a⟩ := xorWhenFalse_spec c1 row1Lo hnd_lo1 s1 []
  have hval1a := xorWhenFalse_regValue c1 row1Lo hnd_lo1 s1 []
  have htop_not_lo1 : row1Top ∉ row1Lo := by
    have hnd_r : (row1Lo ++ [row1Top]).Nodup := hrow1_eq ▸ (List.nodup_cons.mp hnd_row1).2
    exact fun hm => (List.nodup_append.mp hnd_r).2.2 row1Top hm row1Top (List.mem_singleton_self _) rfl
  set s1b := run (addGidney rest1 row1Lo cs1 (some c1) (some row1Top)) (m.take (measurementCount row1P)) s1a
  obtain ⟨hp1b, hval1b, hout1b⟩ := addGidney_spec rest1 row1Lo cs1 (some c1) (some row1Top) hnd_add1
    (by intro h; rw [h] at hlo1_len; simp [hL1_l] at hlo1_len) (by omega) (by omega) s1a _
    (fun w hw => (hout1a w (fun hm => hdisj_dst_pool w (List.mem_of_mem_take hw)
      (List.mem_of_mem_drop (List.mem_of_mem_take hm)))).trans (hs1_cs10 w hw))
    (fun co hce => by injection hce with hce; subst hce; exact (hout1a row1Top htop_not_lo1).trans hs1_top0)
  dsimp only at hval1b
  obtain ⟨hp1c, _, hout1c⟩ := xorWhenFalse_spec c1 row1 hnd_row1 s1b []
  have hval1c := xorWhenFalse_regValue c1 row1 hnd_row1 s1b []
  have hs2_ph : s2.phase = s.phase := by rw [hs2_eq]; exact hp1c.trans (hp1b.trans (hp1a.trans hp1))
  have hs2_out : ∀ w, w ∉ row1 → s2.basis w = s1.basis w := fun w hw => by
    have hw_sp : w ∉ row1Lo ++ [row1Top] := by
      dsimp only [row1, row1Lo] at hw ⊢; rwa [← hrow1_eq]
    rw [hs2_eq, hout1c w hw, hout1b w (by simpa only [Option.toList_some] using hw_sp),
        hout1a w (fun hm => hw_sp (List.mem_append_left _ hm))]
  have hs1_c1 : s1.basis c1 = s.basis c1 := hout1 c1 (fun hm => hdisj_x_dst c1 (by simp [rest0]) (List.mem_of_mem_take hm))
  have hs1_rest1 : regValue rest1 s1.basis = regValue rest1 s.basis :=
    regValue_congr rest1 _ _ (fun w hw => hout1 w (fun hm => hdisj_x_dst w (by simp [rest0, rest1] at hw ⊢; tauto) (List.mem_of_mem_take hm)))
  have hs1a_c1 : s1a.basis c1 = s.basis c1 := (hout1a c1 (List.nodup_cons.mp hnd_lo1).1).trans hs1_c1
  have hs1a_rest1 : regValue rest1 s1a.basis = regValue rest1 s.basis :=
    (regValue_congr rest1 _ _ (fun w hw => hout1a w (fun hm => hdisj_x_dst w (by simp [rest0, rest1] at hw ⊢; tauto)
      (List.mem_of_mem_drop (List.mem_of_mem_take hm))))).trans hs1_rest1
  have hs1b_c1 : s1b.basis c1 = s.basis c1 :=
    (hout1b c1 (fun hm => hdisj_x_dst c1 (by simp [rest0]) (by
      rw [Option.toList_some] at hm
      have hm' : c1 ∈ row1 := by dsimp only [row1, row1Lo] at hm ⊢; rwa [hrow1_eq]
      exact List.mem_of_mem_drop (List.mem_of_mem_take hm')))).trans hs1a_c1
  have hs2_row1_val : regValue row1 s2.basis =
      regValue row1Lo s1.basis +
        (if s.basis c1 then regValue rest1 s.basis + 1 else 2 ^ L1 - regValue rest1 s.basis) := by
    rw [hs2_eq, hval1c, hs1b_c1, hrow1_len]
    have hrv : regValue row1 s1b.basis = regValue row1Lo s1b.basis + 2 ^ L1 * b2n (s1b.basis row1Top) := by
      have hre : row1 = row1Lo ++ [row1Top] := hrow1_eq
      rw [hre, regValue_append, regValue_cons, regValue_nil, hlo1_len]; ring
    rw [hrv]
    rw [hlo1_len] at hval1b
    rw [hval1b, hval1a, hs1a_rest1, hs1a_c1, hs1_c1, hlo1_len]
    have hltA : regValue rest1 s.basis < 2 ^ L1 := regValue_lt rest1 s.basis
    have hltB : regValue row1Lo s1.basis < 2 ^ L1 := hlo1_len ▸ regValue_lt row1Lo s1.basis
    have hpow : 2 ^ (L1 + 1) = 2 * 2 ^ L1 := by rw [pow_succ, Nat.mul_comm]
    cases hc1 : s.basis c1 <;> simp [b2n, hc1] <;> omega
  -- Now run `triRowsKeepMake rest1 (dstFrom1.drop 4) pool` on `s2`!
  have hs2_hi0 : AllZero ((dstFrom1.drop 4).drop (L1 - 1)) s2.basis := by
    intro w hw; rw [List.drop_drop] at hw
    have hw_not_r1 : w ∉ row1 := by
      have hnd_d : ((dstFrom1.drop 2).take (L1 + 1) ++ (dstFrom1.drop 2).drop (L1 + 1)).Nodup := by
        rw [List.take_append_drop]
        have hsub : (dstFrom1.drop 2).Sublist ((c0 :: rest0) ++ dstFrom1 ++ pool) :=
          (List.sublist_append_of_sublist_right (List.drop_sublist 2 dstFrom1)).trans (List.sublist_append_left _ _)
        exact hsub.nodup hnd
      have hw' : w ∈ (dstFrom1.drop 2).drop (L1 + 1) := by
        rw [List.drop_drop]; simpa only [show 2 + (L1 + 1) = 4 + (L1 - 1) by omega] using hw
      exact fun hm => (List.nodup_append.mp hnd_d).2.2 w hm w hw' rfl
    rw [hs2_out w hw_not_r1]
    have hw_not_k0 : w ∉ dstFrom1.take k0 := by
      have hnd_d : (dstFrom1.take k0 ++ dstFrom1.drop k0).Nodup := by
        rw [List.take_append_drop]
        have hsub : dstFrom1.Sublist ((c0 :: rest0) ++ dstFrom1 ++ pool) :=
          (List.sublist_append_of_sublist_right (List.Sublist.refl _)).trans (List.sublist_append_left _ _)
        exact hsub.nodup hnd
      have hw' : w ∈ dstFrom1.drop k0 := by
        have hsub : (dstFrom1.drop (4 + (L1 - 1))).Sublist (dstFrom1.drop k0) := by
          have heq : 4 + (L1 - 1) = k0 + 2 := by omega
          rw [heq, ← List.drop_drop]; exact List.drop_sublist 2 _
        exact hsub.subset hw
      exact fun hm => (List.nodup_append.mp hnd_d).2.2 w hm w hw' rfl
    rw [hout1 w hw_not_k0]; exact hdst0 w (List.mem_of_mem_drop hw)
  have hs2_pool0 : AllZero pool s2.basis := fun w hw => by
    rw [hs2_out w (fun hm => hdisj_dst_pool w hw (List.mem_of_mem_drop (List.mem_of_mem_take hm)))]
    exact hs1_pool0 w hw
  obtain ⟨hp3, hval3, hout3⟩ := triRowsKeep_spec rest1 (dstFrom1.drop 4) pool
    (by simp [hL1_l, hdst]; omega) hpool_r hnd2 s2 _ hs2_hi0 hs2_pool0
  have htake4_out : ∀ w ∈ dstFrom1.take 4,
      (run (triRowsKeepMake rest1 (dstFrom1.drop 4) pool) (m.drop (measurementCount row1P)) s2).basis w = s2.basis w := by
    intro w hw; apply hout3 w
    have hnd_dp : (dstFrom1.take 4 ++ (dstFrom1.drop 4 ++ pool)).Nodup := by
      rw [← List.append_assoc, List.take_append_drop]
      have hsub : (dstFrom1 ++ pool).Sublist ((c0 :: rest0) ++ dstFrom1 ++ pool) := by
        simp only [List.append_assoc]; exact List.sublist_append_of_sublist_right (List.Sublist.refl _)
      exact hsub.nodup hnd
    exact fun hm => (List.nodup_append.mp hnd_dp).2.2 w hw w hm rfl
  have htake2_s2 : ∀ w ∈ dstFrom1.take 2, s2.basis w = s1.basis w := by
    intro w hw; apply hs2_out w
    have hnd_d : (dstFrom1.take 2 ++ dstFrom1.drop 2).Nodup := by
      rw [List.take_append_drop]
      have hsub : dstFrom1.Sublist ((c0 :: rest0) ++ dstFrom1 ++ pool) :=
        (List.sublist_append_of_sublist_right (List.Sublist.refl _)).trans (List.sublist_append_left _ _)
      exact hsub.nodup hnd
    exact fun hm => (List.nodup_append.mp hnd_d).2.2 w hw w (List.mem_of_mem_take hm) rfl
  have htri_s2 : triContrib rest1 s2.basis = triContrib rest1 s.basis := by
    have hcongr : ∀ (l : List Wire), (∀ w ∈ l, s2.basis w = s.basis w) →
        triContrib l s2.basis = triContrib l s.basis := by
      intro l; induction l with
      | nil => intro _; rfl
      | cons a as' iht =>
        intro hag; cases as' with
        | nil => rfl
        | cons a' as'' =>
          simp only [triContrib]
          rw [hag a List.mem_cons_self,
              regValue_congr (a' :: as'') _ _ (fun w hw => hag w (List.mem_cons_of_mem _ hw)),
              iht (fun w hw => hag w (List.mem_cons_of_mem _ hw))]
    exact hcongr rest1 (fun w hw =>
      (hs2_out w (fun hm => hdisj_x_dst w (by simp [rest0, rest1] at hw ⊢; tauto) (List.mem_of_mem_drop (List.mem_of_mem_take hm)))).trans
      (hout1 w (fun hm => hdisj_x_dst w (by simp [rest0, rest1] at hw ⊢; tauto) (List.mem_of_mem_take hm))))
  refine ⟨hp3.trans hs2_ph, ?_, ?_⟩
  · -- Compute exact `regValue dstFrom1`!
    have hdst_sp : dstFrom1 = dstFrom1.take 2 ++ dstFrom1.drop 2 := (List.take_append_drop 2 dstFrom1).symm
    have hd2_sp : dstFrom1.drop 2 = (dstFrom1.drop 2).take 2 ++ dstFrom1.drop 4 := by
      have := (List.take_append_drop 2 (dstFrom1.drop 2)).symm; rwa [List.drop_drop] at this
    have ht4_sp : dstFrom1.take 4 = dstFrom1.take 2 ++ (dstFrom1.drop 2).take 2 := by
      have h1 : (dstFrom1.take 2 ++ dstFrom1.drop 2).take 4 =
          dstFrom1.take 2 ++ (dstFrom1.drop 2).take 2 := by
        rw [List.take_append, List.length_take_of_le (by omega),
            List.take_of_length_le (by simp)]
      rwa [List.take_append_drop] at h1
    have ht2_len : (dstFrom1.take 2).length = 2 := by simp [hdst]; omega
    have ht2b_len : ((dstFrom1.drop 2).take 2).length = 2 := by simp [hdst]; omega
    have hrv_out : regValue dstFrom1
        (run (triRowsKeepMake rest1 (dstFrom1.drop 4) pool) (m.drop (measurementCount row1P)) s2).basis =
        regValue (dstFrom1.take 2) s1.basis + 4 * regValue row1 s2.basis + 16 * triContrib rest1 s.basis := by
      have hsp4 : dstFrom1 = dstFrom1.take 4 ++ dstFrom1.drop 4 := (List.take_append_drop 4 dstFrom1).symm
      have ht4_len : (dstFrom1.take 4).length = 4 := by simp [hdst]; omega
      conv_lhs => arg 1; rw [hsp4]
      rw [regValue_append, ht4_len, regValue_congr (dstFrom1.take 4) _ _ htake4_out, hval3, htri_s2,
          ht4_sp, regValue_append, ht2_len, regValue_congr (dstFrom1.take 2) _ _ htake2_s2]
      have hrow1_sp : row1 = (dstFrom1.drop 2).take 2 ++ (dstFrom1.drop 4).take (L1 - 1) := by
        dsimp only [row1]
        have h1 : ((dstFrom1.drop 2).take 2 ++ dstFrom1.drop 4).take (L1 + 1) =
            (dstFrom1.drop 2).take 2 ++ (dstFrom1.drop 4).take (L1 - 1) := by
          rw [List.take_append, ht2b_len, List.take_of_length_le (by omega)]
          have : L1 + 1 - 2 = L1 - 1 := by omega
          rw [this]
        rwa [← hd2_sp] at h1
      have hrv_r1 : regValue row1 s2.basis =
          regValue ((dstFrom1.drop 2).take 2) s2.basis + 4 * regValue ((dstFrom1.drop 4).take (L1 - 1)) s2.basis := by
        rw [hrow1_sp, regValue_append, ht2b_len]; norm_num
      dsimp only [L1] at hrv_r1
      have : 2 ^ 2 = 4 := rfl
      have : 2 ^ 4 = 16 := rfl
      omega
    have hrow1Lo_val : regValue (dstFrom1.take k0) s1.basis =
        regValue (dstFrom1.take 2) s1.basis + 4 * regValue row1Lo s1.basis := by
      have hk0_sp : dstFrom1.take k0 = dstFrom1.take 2 ++ (dstFrom1.drop 2).take (L1 - 1) := by
        have h1 : (dstFrom1.take 2 ++ dstFrom1.drop 2).take k0 =
            dstFrom1.take 2 ++ (dstFrom1.drop 2).take (L1 - 1) := by
          rw [List.take_append, ht2_len, List.take_of_length_le (by omega)]
          have : k0 - 2 = L1 - 1 := by omega
          rw [this]
        rwa [List.take_append_drop] at h1
      have hlo_sp : row1Lo = (dstFrom1.drop 2).take (L1 - 1) ++ [(dstFrom1.drop k0).headD 0] := by
        dsimp only [row1Lo]
        have h1 := take_append_drop_headD (dstFrom1.drop 2) (L1 - 1) (by simp [hL1_l, hdst]; omega)
        have h2 : L1 - 1 + 1 = L1 := by omega
        have h3 : 2 + (L1 - 1) = k0 := by omega
        rw [h2, List.drop_drop, h3] at h1
        exact h1
      have hlast_zero : s1.basis ((dstFrom1.drop k0).headD 0) = false := by
        have hmem : (dstFrom1.drop k0).headD 0 ∈ dstFrom1.drop k0 := by
          have hne : dstFrom1.drop k0 ≠ [] := by
            intro h; have := congrArg List.length h; simp [hk0_l, hdst] at this; omega
          cases h : dstFrom1.drop k0 with
          | nil => exact absurd h hne
          | cons x xs' => simp [h]
        have hnot : (dstFrom1.drop k0).headD 0 ∉ dstFrom1.take k0 := by
          have hnd_d : (dstFrom1.take k0 ++ dstFrom1.drop k0).Nodup := by
            rw [List.take_append_drop]
            have hsub : dstFrom1.Sublist ((c0 :: rest0) ++ dstFrom1 ++ pool) :=
              (List.sublist_append_of_sublist_right (List.Sublist.refl _)).trans (List.sublist_append_left _ _)
            exact hsub.nodup hnd
          exact fun hm => (List.nodup_append.mp hnd_d).2.2 _ hm _ hmem rfl
        rw [hout1 _ hnot]; exact hdst0 _ (List.mem_of_mem_drop hmem)
      rw [hk0_sp, regValue_append, ht2_len, hlo_sp, regValue_append, regValue_cons, regValue_nil,
          hlast_zero]
      simp [b2n]
    have htot : regValue dstFrom1
        (run (triRowsKeepMake rest1 (dstFrom1.drop 4) pool) (m.drop (measurementCount row1P)) s2).basis + 1 =
        triContrib (c0 :: rest0) s.basis := by
      rw [hrv_out, hs2_row1_val]
      have h1 : regValue (dstFrom1.take k0) s1.basis + 1 =
          if s.basis c0 then regValue rest0 s.basis + 1 else 2 ^ k0 - regValue rest0 s.basis := by
        rw [hval1]
        have hlt : regValue rest0 s.basis < 2 ^ rest0.length := regValue_lt rest0 s.basis
        have hpos : 1 ≤ 2 ^ rest0.length := Nat.one_le_two_pow
        change (if s.basis c0 = true then regValue rest0 s.basis else 2 ^ rest0.length - 1 - regValue rest0 s.basis) + 1 =
          if s.basis c0 = true then regValue rest0 s.basis + 1 else 2 ^ rest0.length - regValue rest0 s.basis
        cases s.basis c0
        · simp only [Bool.false_eq_true, ↓reduceIte]; omega
        · simp only [↓reduceIte]
      have htc : triContrib (c0 :: rest0) s.basis =
          (if s.basis c0 then regValue rest0 s.basis + 1 else 2 ^ k0 - regValue rest0 s.basis) +
            4 * ((if s.basis c1 then regValue rest1 s.basis + 1 else 2 ^ L1 - regValue rest1 s.basis) +
                 4 * triContrib rest1 s.basis) := by
        simp only [rest0, rest1, k0, L1, triContrib]
      omega
    have htri_id := two_mul_triContrib (c0 :: rest0) s.basis (by simp)
    dsimp only [rest0, rest1] at htot htri_id ⊢
    omega
  · intro w hw
    simp only [List.mem_append, not_or] at hw
    rw [hout3 w (by simp only [List.mem_append, not_or]; exact ⟨fun hm => hw.1 (List.mem_of_mem_drop hm), hw.2⟩),
        hs2_out w (fun hm => hw.1 (List.mem_of_mem_drop (List.mem_of_mem_take hm))),
        hout1 w (fun hm => hw.1 (List.mem_of_mem_take hm))]

theorem ptriNoTopFullHeld_cancel (xs dstFrom1 pool : List Wire)
    (hge : 3 ≤ xs.length) (hdst : dstFrom1.length = 2 * xs.length - 2)
    (hpool : max (xs.length - 3) (triCarryNeed (xs.length - 2)) ≤ pool.length)
    (hnd : (xs ++ dstFrom1 ++ pool).Nodup)
    (s : State) (m1 m2 : List Bool)
    (hdst0 : AllZero dstFrom1 s.basis) (hpool0 : AllZero pool s.basis) :
    run (ptriNoTopFullHeldClear xs dstFrom1 pool) m2
      (run (ptriNoTopFullHeldMake xs dstFrom1 pool) m1 s) = s := by
  rcases xs with _ | ⟨c0, _ | ⟨c1, _ | ⟨r2, rs⟩⟩⟩ <;> simp at hge
  set rest0 := c1 :: r2 :: rs
  set rest1 := r2 :: rs
  set k0 := rest0.length
  set L1 := rest1.length
  have hxs_l : (c0 :: rest0).length = rs.length + 3 := rfl
  have hr0_l : rest0.length = rs.length + 2 := rfl
  have hk0_l : k0 = rs.length + 2 := rfl
  have hL1_l : L1 = rs.length + 1 := rfl
  rw [hxs_l] at hdst hpool
  have hpool_r : triCarryNeed rest1.length ≤ pool.length := by
    have : rs.length + 3 - 2 = rest1.length := by omega
    rw [this] at hpool; omega
  set row1 := (dstFrom1.drop 2).take (L1 + 1)
  set row1Lo := (dstFrom1.drop 2).take L1
  set row1Top := (dstFrom1.drop (2 + L1)).headD 0
  set cs1 := pool.take (L1 - 1)
  have hnd0 : (c0 :: (rest0 ++ dstFrom1.take k0)).Nodup := by
    have hsub : (c0 :: (rest0 ++ dstFrom1.take k0)).Sublist ((c0 :: rest0) ++ dstFrom1 ++ pool) := by
      simp only [List.cons_append, List.append_assoc]
      exact List.Sublist.cons₂ _ (List.Sublist.append (List.Sublist.refl _)
        ((List.take_sublist _ _).trans (List.sublist_append_left _ _)))
    exact hsub.nodup hnd
  have hnd_r1_base : ((c1 :: rest1) ++ dstFrom1.drop 2 ++ pool).Nodup :=
    (((List.sublist_cons_self c0 rest0).append (List.drop_sublist 2 dstFrom1)).append
      (List.Sublist.refl pool)).nodup hnd
  obtain ⟨hrow1_eq, hnd_row1, hnd_lo1, hnd_keep1, _⟩ :=
    triRow_nodup_helpers c1 rest1 (dstFrom1.drop 2) pool (by simp [hL1_l, hdst]; omega) hnd_r1_base
  have htop_eq : ((dstFrom1.drop 2).drop L1).headD 0 = row1Top := by
    dsimp only [row1Top]; rw [List.drop_drop]
  rw [htop_eq] at hrow1_eq hnd_keep1
  have hnd_inv1 : (c0 :: c1 :: (rest1 ++ row1 ++ cs1)).Nodup := by
    have hsub : (c0 :: c1 :: (rest1 ++ row1 ++ cs1)).Sublist ((c0 :: c1 :: rest1) ++ dstFrom1 ++ pool) := by
      simp only [List.cons_append, List.append_assoc]
      exact List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.append (List.Sublist.refl _)
        (((List.take_sublist _ _).trans (List.drop_sublist 2 dstFrom1)).append (List.take_sublist _ _))))
    exact hsub.nodup hnd
  have hnd2 : (rest1 ++ dstFrom1.drop 4 ++ pool).Nodup :=
    ((((List.sublist_cons_self c1 rest1).trans (List.sublist_cons_self c0 rest0)).append
      (List.drop_sublist 4 dstFrom1)).append (List.Sublist.refl pool)).nodup hnd
  have hm0 : measurementCount (row0InitLoop c0 rest0 (dstFrom1.take k0)) = 0 :=
    row0InitLoop_meas c0 rest0 _ (by simp [hk0_l, hr0_l, hdst]; omega)
  set p0 := row0InitLoop c0 rest0 (dstFrom1.take k0)
  set row1P := xorWhenFalse c1 row1Lo ++ addGidney rest1 row1Lo cs1 (some c1) (some row1Top) ++ xorWhenFalse c1 row1
  set s1 := run p0 [] s
  set s2 := run row1P (m1.take (measurementCount row1P)) s1
  have hmk_split : run (ptriNoTopFullHeldMake (c0 :: rest0) dstFrom1 pool) m1 s =
      run (triRowsKeepMake rest1 (dstFrom1.drop 4) pool) (m1.drop (measurementCount row1P)) s2 := by
    rw [ptriNoTopFullHeldMake, List.append_assoc, run_append, hm0, List.take_zero, List.drop_zero, run_append]
  rw [hmk_split, ptriNoTopFullHeldClear, List.append_assoc, run_append]
  -- Show `s2` satisfies `hi0` and `pool0` for `triRowsKeep_cancel`!
  obtain ⟨_, hout1, hbits1, _⟩ := row0InitLoop_spec c0 rest0 (dstFrom1.take k0)
    (by simp [hk0_l, hr0_l, hdst]; omega) hnd0 s [] (fun w hw => hdst0 w (List.mem_of_mem_take hw))
  have hdisj_dst_pool : ∀ w ∈ pool, w ∉ dstFrom1 := fun w hw hm => by
    have hsub : (dstFrom1 ++ pool).Sublist ((c0 :: rest0) ++ dstFrom1 ++ pool) := by
      simp only [List.append_assoc]; exact List.sublist_append_of_sublist_right (List.Sublist.refl _)
    exact (List.nodup_append.mp (hsub.nodup hnd)).2.2 w hm w hw rfl
  have hdisj_x_dst : ∀ w ∈ c0 :: rest0, w ∉ dstFrom1 := fun w hw hm => by
    have hsub : ((c0 :: rest0) ++ dstFrom1).Sublist ((c0 :: rest0) ++ dstFrom1 ++ pool) :=
      List.sublist_append_left _ _
    exact (List.nodup_append.mp (hsub.nodup hnd)).2.2 w hw w hm rfl
  have hs1_pool0 : AllZero pool s1.basis := fun w hw =>
    (hout1 w (fun hm => hdisj_dst_pool w hw (List.mem_of_mem_take hm))).trans (hpool0 w hw)
  have hmx_lo : measurementCount (xorWhenFalse c1 row1Lo) = 0 := by
    have h := xorWhenFalse_counts c1 row1Lo; simp [progCounts] at h; exact h.2.1
  have hmx_row : measurementCount (xorWhenFalse c1 row1) = 0 := by
    have h := xorWhenFalse_counts c1 row1; simp [progCounts] at h; exact h.2.1
  have hnd_add1 : (rest1 ++ row1Lo ++ cs1 ++ (some c1).toList ++ (some row1Top).toList).Nodup := by
    simpa only [Option.toList_some, List.append_assoc] using hnd_keep1
  have hlo1_len : row1Lo.length = L1 := by simp [row1Lo, hL1_l, hdst]; omega
  have hcs1_len : cs1.length = L1 - 1 := by
    simp only [cs1, List.length_take]; omega
  have htop_not_k0 : row1Top ∉ dstFrom1.take k0 := by
    have htop_in : row1Top ∈ dstFrom1.drop k0 := by
      have hne : dstFrom1.drop (2 + L1) ≠ [] := by
        intro h; have := congrArg List.length h; simp [hL1_l, hdst] at this; omega
      have hsub : (dstFrom1.drop (2 + L1)).Sublist (dstFrom1.drop k0) := by
        have heq : 2 + L1 = k0 + 1 := by omega
        rw [heq, ← List.drop_drop]; exact List.drop_sublist 1 _
      cases h : dstFrom1.drop (2 + L1) with
      | nil => exact absurd h hne
      | cons x xs' => exact hsub.subset (by simp [row1Top, h])
    have hnd_d : (dstFrom1.take k0 ++ dstFrom1.drop k0).Nodup := by
      rw [List.take_append_drop]
      have hsub : dstFrom1.Sublist ((c0 :: rest0) ++ dstFrom1 ++ pool) :=
        (List.sublist_append_of_sublist_right (List.Sublist.refl _)).trans (List.sublist_append_left _ _)
      exact hsub.nodup hnd
    exact fun hm => (List.nodup_append.mp hnd_d).2.2 row1Top hm row1Top htop_in rfl
  have hs1_top0 : s1.basis row1Top = false := (hout1 row1Top htop_not_k0).trans (by
    have hne : dstFrom1.drop (2 + L1) ≠ [] := by
      intro h; have := congrArg List.length h; simp [hL1_l, hdst] at this; omega
    cases h : dstFrom1.drop (2 + L1) with
    | nil => exact absurd h hne
    | cons x xs' =>
      have hrt : row1Top = x := by simp [row1Top, h]
      rw [hrt]; exact hdst0 x (List.mem_of_mem_drop (h ▸ List.mem_cons_self)))
  have htop_not_lo1 : row1Top ∉ row1Lo := by
    have hnd_r : (row1Lo ++ [row1Top]).Nodup := hrow1_eq ▸ (List.nodup_cons.mp hnd_row1).2
    exact fun hm => (List.nodup_append.mp hnd_r).2.2 row1Top hm row1Top (List.mem_singleton_self _) rfl
  have hs2_out : ∀ w, w ∉ row1 → s2.basis w = s1.basis w := fun w hw => by
    have hs2_eq : s2 = run (xorWhenFalse c1 row1) []
        (run (addGidney rest1 row1Lo cs1 (some c1) (some row1Top)) (m1.take (measurementCount row1P))
          (run (xorWhenFalse c1 row1Lo) [] s1)) := by
      dsimp only [s2, row1P]
      rw [List.append_assoc, run_append, hmx_lo, List.take_zero, List.drop_zero, run_append]
      have hmt : measurementCount (addGidney rest1 row1Lo cs1 (some c1) (some row1Top)) =
          measurementCount row1P := by simp only [row1P, measurementCount_append, hmx_lo, hmx_row]; omega
      have hmt' : measurementCount (xorWhenFalse c1 row1Lo ++ (addGidney rest1 row1Lo cs1 (some c1) (some row1Top) ++ xorWhenFalse c1 row1)) =
          measurementCount row1P := by simp only [row1P, measurementCount_append]; omega
      rw [hmt, hmt', List.take_take, Nat.min_self, ← run_take (xorWhenFalse c1 row1), hmx_row, List.take_zero]
    rw [hs2_eq]
    obtain ⟨_, _, ho1a⟩ := xorWhenFalse_spec c1 row1Lo hnd_lo1 s1 []
    obtain ⟨_, _, ho1b⟩ := addGidney_spec rest1 row1Lo cs1 (some c1) (some row1Top) hnd_add1
      (by intro h; rw [h] at hlo1_len; simp [hL1_l] at hlo1_len) (by omega) (by omega) _ _
      (fun u hu => (ho1a u (fun hm => hdisj_dst_pool u (List.mem_of_mem_take hu)
        (List.mem_of_mem_drop (List.mem_of_mem_take hm)))).trans (hs1_pool0 u (List.mem_of_mem_take hu)))
      (fun co hce => by injection hce with hce; subst hce; exact (ho1a row1Top htop_not_lo1).trans hs1_top0)
    obtain ⟨_, _, ho1c⟩ := xorWhenFalse_spec c1 row1 hnd_row1 _ []
    have hw_sp : w ∉ row1Lo ++ [row1Top] := by
      dsimp only [row1, row1Lo] at hw ⊢; rwa [← hrow1_eq]
    rw [ho1c w hw, ho1b w (by simpa only [Option.toList_some] using hw_sp),
        ho1a w (fun hm => hw_sp (List.mem_append_left _ hm))]
  have hs2_hi0 : AllZero ((dstFrom1.drop 4).drop (L1 - 1)) s2.basis := by
    intro w hw; rw [List.drop_drop] at hw
    have hw_not_r1 : w ∉ row1 := by
      have hnd_d : ((dstFrom1.drop 2).take (L1 + 1) ++ (dstFrom1.drop 2).drop (L1 + 1)).Nodup := by
        rw [List.take_append_drop]
        have hsub : (dstFrom1.drop 2).Sublist ((c0 :: rest0) ++ dstFrom1 ++ pool) :=
          (List.sublist_append_of_sublist_right (List.drop_sublist 2 dstFrom1)).trans (List.sublist_append_left _ _)
        exact hsub.nodup hnd
      have hw' : w ∈ (dstFrom1.drop 2).drop (L1 + 1) := by
        rw [List.drop_drop]; simpa only [show 2 + (L1 + 1) = 4 + (L1 - 1) by omega] using hw
      exact fun hm => (List.nodup_append.mp hnd_d).2.2 w hm w hw' rfl
    rw [hs2_out w hw_not_r1]
    have hw_not_k0 : w ∉ dstFrom1.take k0 := by
      have hnd_d : (dstFrom1.take k0 ++ dstFrom1.drop k0).Nodup := by
        rw [List.take_append_drop]
        have hsub : dstFrom1.Sublist ((c0 :: rest0) ++ dstFrom1 ++ pool) :=
          (List.sublist_append_of_sublist_right (List.Sublist.refl _)).trans (List.sublist_append_left _ _)
        exact hsub.nodup hnd
      have hw' : w ∈ dstFrom1.drop k0 := by
        have hsub : (dstFrom1.drop (4 + (L1 - 1))).Sublist (dstFrom1.drop k0) := by
          have heq : 4 + (L1 - 1) = k0 + 2 := by omega
          rw [heq, ← List.drop_drop]; exact List.drop_sublist 2 _
        exact hsub.subset hw
      exact fun hm => (List.nodup_append.mp hnd_d).2.2 w hm w hw' rfl
    rw [hout1 w hw_not_k0]; exact hdst0 w (List.mem_of_mem_drop hw)
  have hs2_pool0 : AllZero pool s2.basis := fun w hw => by
    rw [hs2_out w (fun hm => hdisj_dst_pool w hw (List.mem_of_mem_drop (List.mem_of_mem_take hm)))]
    exact hs1_pool0 w hw
  rw [triRowsKeep_cancel rest1 (dstFrom1.drop 4) pool (by simp [hL1_l, hdst]; omega)
    hpool_r hnd2 s2 _ _ hs2_hi0 hs2_pool0]
  rw [run_append]
  -- Prove `Row1Pre c0 rest1 row1 s1.basis` from `hbits1`!
  have hpre1 : Row1Pre c0 rest1 row1 s1.basis := by
    have hrow1_len : row1.length = L1 + 1 := by simp [row1, hL1_l, hdst]; omega
    have hrow1_take : row1.take (L1 - 1) = (dstFrom1.take k0).drop 2 := by
      dsimp only [row1]
      rw [List.take_take, Nat.min_eq_left (by omega), List.drop_take]
      have : k0 - 2 = L1 - 1 := by omega
      rw [this]
    have hrow1_drop_zero : AllZero (row1.drop (L1 - 1)) s1.basis := by
      intro w hw
      have hw_d : w ∈ dstFrom1.drop k0 := by
        dsimp only [row1] at hw
        have hsub : (((dstFrom1.drop 2).take (L1 + 1)).drop (L1 - 1)).Sublist (dstFrom1.drop k0) := by
          rw [List.drop_take, List.drop_drop]
          have : 2 + (L1 - 1) = k0 := by omega
          rw [this]; exact List.take_sublist _ _
        exact hsub.subset hw
      have hnot : w ∉ dstFrom1.take k0 := by
        have hnd_d : (dstFrom1.take k0 ++ dstFrom1.drop k0).Nodup := by
          rw [List.take_append_drop]
          have hsub : dstFrom1.Sublist ((c0 :: rest0) ++ dstFrom1 ++ pool) :=
            (List.sublist_append_of_sublist_right (List.Sublist.refl _)).trans (List.sublist_append_left _ _)
          exact hsub.nodup hnd
        exact fun hm => (List.nodup_append.mp hnd_d).2.2 w hm w hw_d rfl
      rw [hout1 w hnot]; exact hdst0 w (List.mem_of_mem_drop hw_d)
    have hbits_tail : Row0Bits c0 (rest1.drop 1) (row1.take (L1 - 1)) s.basis s1.basis := by
      rw [hrow1_take]
      rcases hdk : dstFrom1.take k0 with _ | ⟨d0, _ | ⟨d1, drest⟩⟩
      · have := congrArg List.length hdk; simp [hk0_l, hdst] at this; omega
      · have := congrArg List.length hdk; simp [hk0_l, hdst] at this; omega
      · rw [hdk] at hbits1
        dsimp only [rest0, Row0Bits] at hbits1
        dsimp only [s1, p0, rest0, rest1]
        rw [hdk]
        exact hbits1.2.2
    have hgen : ∀ (rs' r' : List Wire),
        r'.length = rs'.length + 1 → rs' ≠ [] →
        Row0Bits c0 (rs'.drop 1) (r'.take (rs'.length - 1)) s.basis s1.basis →
        AllZero (r'.drop (rs'.length - 1)) s1.basis →
        (∀ x ∈ c0 :: rs', s1.basis x = s.basis x) →
        Row1Pre c0 rs' r' s1.basis := by
      intro rs'; induction rs' with
      | nil => intro _ _ h; exact absurd rfl h
      | cons a rs'' ihr =>
        intro r' hl _ hb0 hdz hs1x
        cases rs'' with
        | nil =>
          cases r' with
          | nil => simp at hl
          | cons w ws' =>
            cases ws' with
            | nil => simp at hl
            | cons wt ws'' =>
              cases ws'' with
              | cons _ _ => simp at hl
              | nil =>
                simp only [List.length_singleton, Nat.sub_self, List.drop_zero] at hdz
                exact ⟨hdz w (by simp), hdz wt (by simp)⟩
        | cons r'2 rs''' =>
          cases r' with
          | nil => simp at hl
          | cons w ws' =>
            cases ws' with
            | nil => simp at hl
            | cons w1 ws'' =>
              simp only [List.length_cons, Nat.add_sub_cancel, List.take_succ_cons,
                List.drop_succ_cons, List.drop_zero, Row0Bits] at hb0 hdz
              refine ⟨?_, ihr (w1 :: ws'') (by simp at hl ⊢; omega) (List.cons_ne_nil _ _)
                hb0.2 hdz (fun x hx => hs1x x (by simp only [List.mem_cons] at hx ⊢; tauto))⟩
              rw [hb0.1, hs1x r'2 (by simp), hs1x c0 (by simp)]
    exact hgen rest1 row1 hrow1_len (List.cons_ne_nil _ _) hbits_tail hrow1_drop_zero
      (fun x hx => hout1 x (fun hm => hdisj_x_dst x (by simp only [List.mem_cons, rest0, rest1] at hx ⊢; tauto)
        (List.mem_of_mem_take hm)))
  have hdl_eq : row1.dropLast = row1Lo := by
    dsimp only [row1, row1Lo]
    rw [hrow1_eq, List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)]; simp; rfl
  have hgl_eq : row1.getLastD 0 = row1Top := by
    dsimp only [row1]
    rw [hrow1_eq]; exact getLastD_append_singleton row1Lo row1Top
  have hcancel1 := sqRow1Inv0T_cancel c0 c1 rest1 row1 cs1 (by simp [row1, hL1_l, hdst]; omega)
    (List.cons_ne_nil _ _) (by omega) hnd_inv1 s1
    (m1.take (measurementCount row1P))
    ((m2.drop (measurementCount (triRowsKeepClear rest1 (dstFrom1.drop 4) pool))).take
      (measurementCount (sqRow1Inv0T c0 c1 rest1 row1)))
    hpre1 (fun w hw => hs1_pool0 w (List.mem_of_mem_take hw))
  rw [hdl_eq, hgl_eq] at hcancel1
  dsimp only [s2, row1P]
  change run p0 _ (run (sqRow1Inv0T c0 c1 rest1 row1)
    ((m2.drop (measurementCount (triRowsKeepClear rest1 (dstFrom1.drop 4) pool))).take
      (measurementCount (sqRow1Inv0T c0 c1 rest1 row1)))
    (run (xorWhenFalse c1 row1Lo ++ addGidney rest1 row1Lo cs1 (some c1) (some row1Top) ++ xorWhenFalse c1 row1)
      (m1.take (measurementCount row1P)) s1)) = s
  rw [hcancel1]
  exact row0InitLoop_self_inv c0 rest0 (dstFrom1.take k0) (by simp [hk0_l, hr0_l, hdst]; omega) hnd0 s [] _

end ECDSAAdd.Entrant.OptSquareRows
