import ECDSAAdd.Submission.Entrant.Cut16
open ECDSAAdd

/-! Readout moving.  The window
`CCX a b u; CX u d; measureX u [] [CZ a b]; Mid; measureX d [] [CZ f g]`
with `u = 0` on entry, `d` untouched by `Mid` and `f`, `g` never written by `Mid` is simulated by
`measureX d [] [CZ f g, CZ a b]; Mid`: one Toffoli and two measurements fewer. -/

namespace ECDSAAdd.Entrant.StairPacket.Readout
open ECDSAAdd Arithmetic Challenge Baselines Secp256k1
open ECDSAAdd.Entrant.StairPacket.PortalCut
open ECDSAAdd.Entrant ECDSAAdd.Entrant.StairPacket
open ECDSAAdd.Entrant.StairPacket.HeldAnd (Go Gk Go_app ren_app)
open ECDSAAdd.Entrant.StairPacket.PostCut (pp_app)
open ECDSAAdd.RecordedQuantum (shiftPhase run_shift)
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

def oldW (a b u d f g : Wire) (Mid : Program) : Program :=
  [.CCX a b u, .CX u d, .measureX u [] [.CZ a b]] ++ (Mid ++ [.measureX d [] [.CZ f g]])

def newW (a b d f g : Wire) (Mid : Program) : Program :=
  .measureX d [] [.CZ f g, .CZ a b] :: Mid

theorem keep_of_pull {P : Program} {q : Wire} (h : pullP P (false,[q]) = some (false,[q]))
    (m : List Bool) (s : State) : (run P m s).basis q = s.basis q := by
  have := pullP_sound P (false,[q]) (false,[q]) h m s
  simpa [Aff.eval, parity] using this

theorem readout_local (a b u d f g : Wire) (Mid : Program)
    (hau : a ≠ u) (hbu : b ≠ u) (hdu : d ≠ u) (had : a ≠ d) (hbd : b ≠ d)
    (hfd : f ≠ d) (hgd : g ≠ d)
    (hd : d ∉ wires Mid)
    (hf : pullP Mid (false,[f]) = some (false,[f])) (hg : pullP Mid (false,[g]) = some (false,[g]))
    (s : State) (hu : s.basis u = false) (m : List Bool) :
    ∃ m', run (newW a b d f g Mid) m s = run (oldW a b u d f g Mid) m' s := by
  let n := measurementCount Mid
  let m2 := m.headD false
  let X : List Bool := m.tail.take n ++ List.replicate (n - m.tail.length) false
  have hX : X.length = n := by
    simp only [X, List.length_append, List.length_take, List.length_replicate]; omega
  refine ⟨false :: (X ++ m2 :: m.tail.drop n), ?_⟩
  let ab := s.basis a && s.basis b
  let d0 := s.basis d
  let s3 : State := ⟨s.phase, writeBit s.basis d (d0 ^^ ab)⟩
  let s1' : State := ⟨s.phase, writeBit s.basis d false⟩
  have hpre : run [.CCX a b u, .CX u d, .measureX u [] [.CZ a b]] [false] s = s3 := by
    simp only [run, measureAndCorrect, List.headD_cons]
    apply State.extensionality
    · simp [correct, s3]
    · funext w
      simp only [correct, writeBit, Function.update, s3, d0, ab]
      by_cases hwu : w = u
      · subst hwu; simp [hdu.symm, hu, hau, hbu]
      · by_cases hwd : w = d
        · subst hwd; simp [hwu, hdu, had, hbd, hu]
        · simp [hwu, hwd]
  have hold : run (oldW a b u d f g Mid) (false :: (X ++ m2 :: m.tail.drop n)) s =
      measureAndCorrect d [] [.CZ f g] m2 (run Mid X s3) := by
    rw [oldW, run_append]
    have h1 : measurementCount [Instr.CCX a b u, .CX u d, .measureX u [] [.CZ a b]] = 1 := rfl
    rw [h1]
    simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero]
    rw [hpre, run_append]
    simp only [n] at hX
    rw [List.take_left' hX, List.drop_left' hX]
    rfl
  have hX' : ∀ t, run Mid X t = run Mid m.tail t := by
    intro t
    simp only [X]
    rw [run_pad_false, ← run_take Mid m.tail]
  have hnew : run (newW a b d f g Mid) m s = run Mid X (measureAndCorrect d [] [.CZ f g, .CZ a b] m2 s) := by
    rw [hX']; rfl
  rw [hnew, hold]
  -- compare
  let S := wires Mid
  have hagree : ∀ w ∈ S, s3.basis w = s1'.basis w := by
    intro w hw
    have : w ≠ d := fun h => hd (h ▸ hw)
    simp [s3, s1', writeBit, Function.update, this]
  obtain ⟨hph, hbs⟩ := run_measured_locality Mid S (subset_refl _) s3 s1' X rfl hagree
  have hfA := keep_of_pull hf X s3
  have hgA := keep_of_pull hg X s3
  have hdA := run_preserves_outside Mid X s3 d hd
  have hdB := run_preserves_outside Mid X s1' d hd
  have hshift : measureAndCorrect d [] [.CZ f g, .CZ a b] m2 s =
      shiftPhase ((m2 && d0) ^^ ((m2 && (s.basis f && s.basis g)) ^^ (m2 && ab))) s1' := by
    apply State.extensionality
    · simp only [measureAndCorrect, shiftPhase, s1', ab, d0, writeBit]
      cases m2 <;> simp only [correct, Bool.false_eq_true, ↓reduceIte, if_true, if_false, Bool.true_and, Bool.false_and,
        Function.update_of_ne hfd, Function.update_of_ne hgd, Function.update_of_ne had,
        Function.update_of_ne hbd] <;>
      generalize s.phase = p <;> generalize s.basis d = x <;> generalize s.basis f = xf <;>
      generalize s.basis g = xg <;> generalize s.basis a = xa <;> generalize s.basis b = xb <;>
      revert p x xf xg xa xb <;> decide
    · cases m2 <;> simp only [measureAndCorrect, correct, shiftPhase, s1', Bool.false_eq_true, ↓reduceIte, if_true, if_false]
  rw [hshift, run_shift]
  have e1 : (run Mid X s3).basis d = (d0 ^^ ab) := by
    rw [hdA]; simp only [s3, writeBit, Function.update_self]
  have e2 : (run Mid X s3).basis f = s.basis f := by
    rw [hfA]; simp only [s3, writeBit, Function.update_of_ne hfd]
  have e3 : (run Mid X s3).basis g = s.basis g := by
    rw [hgA]; simp only [s3, writeBit, Function.update_of_ne hgd]
  apply State.extensionality
  · simp only [measureAndCorrect, shiftPhase, writeBit]
    rw [hph]
    cases m2 <;> simp only [correct, Bool.false_eq_true, ↓reduceIte, if_true, if_false, Bool.true_and, Bool.false_and,
        Function.update_of_ne hfd, Function.update_of_ne hgd, e1, e2, e3] <;>
      generalize (run Mid X s1').phase = p <;> generalize d0 = x <;> generalize s.basis f = xf <;>
      generalize s.basis g = xg <;> generalize ab = xa <;>
      revert p x xf xg xa <;> decide
  · funext w
    have key : (writeBit (run Mid X s3).basis d false) w = (run Mid X s1').basis w := by
      simp only [writeBit]
      by_cases hwd : w = d
      · rw [hwd, Function.update_self, hdB]; simp [s1', writeBit]
      · rw [Function.update_of_ne hwd]
        by_cases hwS : w ∈ S
        · exact hbs w hwS
        · rw [run_preserves_outside Mid X s3 w hwS, run_preserves_outside Mid X s1' w hwS]
          simp only [s3, s1', writeBit, Function.update_of_ne hwd]
    cases m2 <;> simpa only [measureAndCorrect, correct, shiftPhase, Bool.false_eq_true, ↓reduceIte, if_true, if_false] using key.symm

/-- `CutW` with a measurement inequality instead of an equality. -/
structure CutM (P Q : Program) (n : Nat) : Prop where
  sim : HeldAnd.Sim P Q
  cov : ∀ j ∈ P, j ∈ Q ∨ instructionValid j
  wsub : wires P ⊆ wires Q
  tof : toffoliCount P + n = toffoliCount Q
  mle : measurementCount P ≤ measurementCount Q
  slots : gateSlots P ≤ gateSlots Q

theorem CutM.ofW {P Q : Program} {n : Nat} (h : CutW P Q n) : CutM P Q n :=
  ⟨h.sim, h.cov, h.wsub, h.tof, le_of_eq h.mcount, h.slots⟩

theorem CutM.refl (P : Program) : CutM P P 0 := CutM.ofW (CutW.refl P)

theorem CutM.app {A A' B B' : Program} {n1 n2 : Nat} (h1 : CutM A A' n1) (h2 : CutM B B' n2) :
    CutM (A ++ B) (A' ++ B') (n1 + n2) where
  sim := HeldAnd.Sim.append h1.sim h2.sim
  cov := by
    intro j hj
    rcases List.mem_append.mp hj with h | h
    · rcases h1.cov j h with h' | h'
      · exact Or.inl (List.mem_append_left _ h')
      · exact Or.inr h'
    · rcases h2.cov j h with h' | h'
      · exact Or.inl (List.mem_append_right _ h')
      · exact Or.inr h'
  wsub := by rw [wires_append, wires_append]; exact Finset.union_subset_union h1.wsub h2.wsub
  tof := by have := h1.tof; have := h2.tof; simp only [toffoliCount_append]; omega
  mle := by have := h1.mle; have := h2.mle; simp only [measurementCount_append]; omega
  slots := by have := h1.slots; have := h2.slots; simp only [gateSlots_append]; omega

theorem CutM.trans {P Q R : Program} {n m : Nat} (h1 : CutM P Q n) (h2 : CutM Q R m) : CutM P R (n + m) where
  sim := HeldAnd.Sim.trans h1.sim h2.sim
  cov := by
    intro j hj
    rcases h1.cov j hj with h | h
    · exact h2.cov j h
    · exact Or.inr h
  wsub := Finset.Subset.trans h1.wsub h2.wsub
  tof := by have := h1.tof; have := h2.tof; omega
  mle := le_trans h1.mle h2.mle
  slots := le_trans h1.slots h2.slots

theorem CutM.cast {P Q : Program} {n m : Nat} (h : CutM P Q n) (e : n = m) : CutM P Q m := e ▸ h

theorem pad_len (m : List Bool) (n : Nat) :
    (m.take n ++ List.replicate (n - m.length) false).length = n := by
  simp only [List.length_append, List.length_take, List.length_replicate]; omega

theorem run_pad (P : Program) (m : List Bool) (s : State) :
    run P (m.take (measurementCount P) ++ List.replicate (measurementCount P - m.length) false) s = run P m s := by
  rw [run_pad_false, run_take]

/-- simulation of a middle piece under a precondition established by the prefix -/
theorem sim_cond (A B2 B C : Program) (Pre : State → Prop) (hA : ∀ m s, Pre (run A m s))
    (hB : ∀ t, Pre t → ∀ m, ∃ m', run B2 m t = run B m' t) :
    HeldAnd.Sim (A ++ (B2 ++ C)) (A ++ (B ++ C)) := by
  intro s m
  obtain ⟨m', h⟩ := hB (run A (m.take (measurementCount A)) s) (hA _ s)
    ((m.drop (measurementCount A)).take (measurementCount B2))
  refine ⟨(m.take (measurementCount A) ++ List.replicate (measurementCount A - m.length) false) ++
    ((m'.take (measurementCount B) ++ List.replicate (measurementCount B - m'.length) false) ++
      (m.drop (measurementCount A)).drop (measurementCount B2)), ?_⟩
  have hmA := pad_len m (measurementCount A)
  have hX := pad_len m' (measurementCount B)
  rw [run_append, run_append, run_append, run_append]
  rw [List.take_left' hmA, List.drop_left' hmA, List.take_left' hX, List.drop_left' hX]
  rw [run_pad_false, h, run_pad_false]
  simp only [run_take]

def midOf (Y : Program) (i j : Nat) : Program := (Y.drop (i + 3)).take (j - (i + 3))

def readAt (Y : Program) (i j : Nat) (a b d f g : Wire) : Program :=
  Y.take i ++ (.measureX d [] [.CZ f g, .CZ a b] :: (midOf Y i j ++ Y.drop (j + 1)))

def siteOK (Y : Program) (i j : Nat) (a b u d f g : Wire) : Bool :=
  decide (Y[i]? = some (.CCX a b u)) && decide (Y[i+1]? = some (.CX u d)) &&
  decide (Y[i+2]? = some (.measureX u [] [.CZ a b])) && decide (Y[j]? = some (.measureX d [] [.CZ f g])) &&
  decide (i + 3 ≤ j) &&
  decide (a ≠ u ∧ b ≠ u ∧ d ≠ u ∧ a ≠ d ∧ b ≠ d ∧ f ≠ d ∧ g ≠ d ∧ a ≠ b ∧ f ≠ g) &&
  decide (d ∉ wires (midOf Y i j)) &&
  decide (pullP (midOf Y i j) (false,[f]) = some (false,[f])) &&
  decide (pullP (midOf Y i j) (false,[g]) = some (false,[g])) &&
  constOK (Y.take i) u false

theorem split_site {Y : Program} {i j : Nat} {x0 x1 x2 xj : Instr}
    (h0 : Y[i]? = some x0) (h1 : Y[i+1]? = some x1) (h2 : Y[i+2]? = some x2) (hj : Y[j]? = some xj)
    (hij : i + 3 ≤ j) :
    Y = Y.take i ++ ([x0, x1, x2] ++ (midOf Y i j ++ [xj])) ++ Y.drop (j + 1) := by
  obtain ⟨l0, e0⟩ := List.getElem?_eq_some_iff.mp h0
  obtain ⟨l1, e1⟩ := List.getElem?_eq_some_iff.mp h1
  obtain ⟨l2, e2⟩ := List.getElem?_eq_some_iff.mp h2
  obtain ⟨lj, ej⟩ := List.getElem?_eq_some_iff.mp hj
  have d0 : Y.drop i = x0 :: x1 :: x2 :: Y.drop (i + 3) := by
    rw [List.drop_eq_getElem_cons l0, List.drop_eq_getElem_cons l1, List.drop_eq_getElem_cons l2, e0, e1, e2]
  have dj : Y.drop j = xj :: Y.drop (j + 1) := by rw [List.drop_eq_getElem_cons lj, ej]
  have dm : Y.drop (i + 3) = midOf Y i j ++ Y.drop j := by
    have := List.take_append_drop (j - (i + 3)) (Y.drop (i + 3))
    rw [List.drop_drop, show i + 3 + (j - (i + 3)) = j by omega] at this
    exact this.symm
  conv_lhs => rw [← List.take_append_drop i Y, d0, dm, dj]
  simp only [List.cons_append, List.nil_append, List.append_assoc]

theorem cutM_readout {Y : Program} {i j : Nat} {a b u d f g : Wire}
    (h : siteOK Y i j a b u d f g = true) : CutM (readAt Y i j a b d f g) Y 1 := by
  simp only [siteOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, hj⟩, hij⟩, ⟨hau, hbu, hdu, had, hbd, hfd, hgd, hab, hfg⟩⟩, hd⟩, hf⟩, hg⟩, hc⟩ := h
  have eY := split_site h0 h1 h2 hj hij
  have eN : readAt Y i j a b d f g =
      Y.take i ++ ([.measureX d [] [.CZ f g, .CZ a b]] ++ midOf Y i j) ++ Y.drop (j + 1) := by
    simp only [readAt, List.cons_append, List.nil_append, List.append_assoc]
  rw [eN]
  suffices hs : CutM (Y.take i ++ ([.measureX d [] [.CZ f g, .CZ a b]] ++ midOf Y i j) ++ Y.drop (j + 1))
      (Y.take i ++ ([.CCX a b u, .CX u d, .measureX u [] [.CZ a b]] ++
      (midOf Y i j ++ [.measureX d [] [.CZ f g]])) ++ Y.drop (j + 1)) 1 by
    rw [← eY] at hs; exact hs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := sim_cond (Y.take i) ([.measureX d [] [.CZ f g, .CZ a b]] ++ midOf Y i j)
      ([.CCX a b u, .CX u d, .measureX u [] [.CZ a b]] ++ (midOf Y i j ++ [.measureX d [] [.CZ f g]]))
      (Y.drop (j + 1)) (fun t => t.basis u = false)
      (fun m s => constOK_sound _ _ _ hc m s)
      (fun t ht m => readout_local a b u d f g (midOf Y i j) hau hbu hdu had hbd hfd hgd hd hf hg t ht m)
    simpa only [List.append_assoc] using this
  · intro x hx
    by_cases hxn : x = .measureX d [] [.CZ f g, .CZ a b]
    · right; subst hxn
      simp only [instructionValid, correctionValid, List.mem_cons, List.mem_nil_iff, or_false,
        forall_eq_or_imp, forall_eq]
      exact ⟨fun _ h => h.elim, hfg, hab⟩
    · left
      simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hx ⊢
      tauto
  · have hM : ∀ q ∈ wires [Instr.measureX d [] [.CZ f g, .CZ a b]],
        q ∈ wires [Instr.CCX a b u, .CX u d, .measureX u [] [.CZ a b]] ∨ q ∈ wires [Instr.measureX d [] [.CZ f g]] := by
      intro q hq
      simp only [wires, Instr.wires, correctionWires, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, Finset.notMem_empty, List.foldr] at hq ⊢
      tauto
    intro q hq
    simp only [wires_append, Finset.mem_union] at hq ⊢
    rcases hq with (h | (h | h)) | h
    · exact Or.inl (Or.inl h)
    · rcases hM q h with h' | h'
      · exact Or.inl (Or.inr (Or.inl h'))
      · exact Or.inl (Or.inr (Or.inr (Or.inr h')))
    · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr h
  · simp only [toffoliCount_append, toffoliCount]; omega
  · simp only [measurementCount_append, measurementCount]; omega
  · simp only [gateSlots_append]
    simp only [gateSlots, instructionSlots, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, List.length_cons, List.length_nil, List.map_append, List.sum_append]; omega

structure Site where
  k : Nat
  i : Nat
  j : Nat
  a : Wire
  b : Wire
  u : Wire
  d : Wire
  f : Wire
  g : Wire
  deriving DecidableEq, Repr, Inhabited

def Site.ok (s : Site) (Y : Program) : Bool := siteOK Y s.i s.j s.a s.b s.u s.d s.f s.g
def Site.edit (s : Site) (Y : Program) : Program := readAt Y s.i s.j s.a s.b s.d s.f s.g

def edit1 (L : List Program) (s : Site) : List Program := L.set s.k (s.edit (L.getD s.k []))
def editAll (L : List Program) (ss : List Site) : List Program := ss.foldl edit1 L

theorem flatten_set {L : List Program} {k : Nat} (hk : k < L.length) (Y : Program) :
    (L.set k Y).flatten = (L.take k).flatten ++ (Y ++ (L.drop (k + 1)).flatten) := by
  rw [List.set_eq_take_append_cons_drop, if_pos hk]
  simp only [List.flatten_append, List.flatten_cons]

theorem flatten_split {L : List Program} {k : Nat} (hk : k < L.length) :
    L.flatten = (L.take k).flatten ++ (L.getD k [] ++ (L.drop (k + 1)).flatten) := by
  conv_lhs => rw [← List.take_append_drop k L, List.drop_eq_getElem_cons hk]
  simp only [List.flatten_append, List.flatten_cons, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk,
    Option.getD_some]

theorem cutM_set {L : List Program} {k : Nat} (hk : k < L.length) {Y : Program} {n : Nat}
    (h : CutM Y (L.getD k []) n) : CutM (L.set k Y).flatten L.flatten n := by
  rw [flatten_set hk, flatten_split hk]
  exact ((CutM.refl _).app (h.app (CutM.refl _))).cast (by omega)

theorem editAll_cut : ∀ (ss : List Site) (L : List Program),
    (ss.map Site.k).Nodup → (∀ s ∈ ss, s.k < L.length ∧ s.ok (L.getD s.k []) = true) →
    CutM (editAll L ss).flatten L.flatten ss.length
  | [], L, _, _ => CutM.refl _
  | s :: ss, L, hn, hs => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hn
    obtain ⟨hk, hok⟩ := hs s List.mem_cons_self
    have h1 : CutM (edit1 L s).flatten L.flatten 1 := cutM_set hk (cutM_readout hok)
    have hlen : (edit1 L s).length = L.length := List.length_set
    have h2 := editAll_cut ss (edit1 L s) hn.2 (by
      intro t ht
      obtain ⟨tk, tok⟩ := hs t (List.mem_cons_of_mem _ ht)
      have hne : s.k ≠ t.k := fun e => hn.1 ⟨t, ht, e.symm⟩
      refine ⟨hlen ▸ tk, ?_⟩
      have : (edit1 L s).getD t.k [] = L.getD t.k [] := by
        simp only [edit1, List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]
      rw [this]; exact tok)
    exact (h2.trans h1).cast (by simp only [List.length_cons])

/-! ### The forward walk of `preG` as a list of placed pieces -/

set_option maxRecDepth 100000

def Pl (X : Program) : Program := Go (Stair44Outer.phasePlace (renameProgram Stair44WalkMap.rest X))
def LP : List Program := (Shadow20.MergeCut.interiorFC true).map Pl

theorem Pl_app (a b : Program) : Pl (a ++ b) = Pl a ++ Pl b := by
  simp only [Pl, ren_app, pp_app, Go_app]

theorem Pl_flatten (L : List Program) : Pl L.flatten = (L.map Pl).flatten := by
  induction L with
  | nil => rfl
  | cons x L ih => simp only [List.flatten_cons, Pl_app, ih, List.map_cons]

def preA (cx cy : Fp) : Program :=
  Go (Stair44PointMap.encodeY (EntryFuseOdd.entryYAllOdd layout (-cy))) ++
  Go (Stair44PointMap.switchX (FlagEntry.entryXNew layout (FlagEntry.pkW layout) (-cx))) ++
  Go (Stair44Outer.phasePlace (renameProgram Stair44WalkMap.first (Rolling1588TickGap.forward true 1 15))) ++
  Pl (Rolling1588TickGap.forward true 16 29)

def preB : Program := Go (Stair44Outer.phasePlace WindowWalkCosts.firstPackTail)

theorem preG_split (cx cy : Fp) : Go (HeldAnd.preG cx cy) = preA cx cy ++ (LP.flatten ++ preB) := by
  have hf : Shadow20.MergeCut.forward true = (Shadow20.MergeCut.interiorFC true).flatten := rfl
  unfold HeldAnd.preG WindowWalkCosts.forward
  rw [WindowWalkCosts.fwd_zero, List.append_nil, hf]
  simp only [preA, preB, LP, ← Pl_flatten, Pl, Go_app, pp_app, ren_app, List.append_assoc]
/-- the readout sites in the placed forward walk of `preG` (element, CCX index, late measurement index, wires) -/
def sitesF : List Site := [
  ⟨0, 219, 263, 4629, 5412, 5413, 4886, 5647, 4417⟩,
  ⟨5, 169, 210, 241, 5413, 5414, 242, 5399, 4415⟩,
  ⟨11, 169, 210, 233, 5413, 5414, 234, 5399, 4422⟩,
  ⟨17, 169, 210, 226, 5413, 5414, 227, 5399, 4430⟩,
  ⟨23, 169, 210, 218, 5413, 5414, 219, 5399, 4437⟩,
  ⟨29, 169, 210, 211, 5413, 5414, 212, 5399, 4445⟩,
  ⟨35, 169, 210, 203, 5413, 5414, 204, 5399, 4452⟩,
  ⟨41, 169, 210, 196, 5413, 5414, 197, 5399, 4460⟩,
  ⟨47, 169, 210, 188, 5413, 5414, 189, 5399, 4467⟩,
  ⟨53, 219, 275, 183, 5418, 5419, 184, 5399, 4482⟩,
  ⟨60, 219, 275, 173, 5418, 5419, 174, 5399, 4492⟩,
  ⟨67, 219, 275, 163, 5418, 5419, 164, 5399, 4502⟩,
  ⟨74, 219, 275, 153, 5418, 5419, 154, 5399, 4512⟩,
  ⟨81, 219, 275, 143, 5418, 5419, 144, 5399, 4522⟩,
  ⟨88, 219, 275, 133, 5418, 5419, 134, 5399, 4532⟩,
  ⟨95, 219, 275, 123, 5418, 5419, 124, 5399, 4542⟩,
  ⟨102, 219, 275, 113, 5418, 5419, 114, 5399, 4552⟩,
  ⟨109, 219, 275, 103, 5418, 5419, 104, 5399, 4562⟩,
  ⟨116, 219, 275, 93, 5418, 5419, 94, 5399, 4572⟩,
  ⟨123, 169, 210, 81, 5413, 5414, 82, 5399, 4575⟩,
  ⟨129, 169, 210, 73, 5413, 5414, 74, 5399, 4582⟩,
  ⟨135, 169, 210, 66, 5413, 5414, 67, 5399, 4590⟩,
  ⟨141, 169, 210, 58, 5413, 5414, 59, 5399, 4597⟩]

/-! ### The forward walk after the square (`fwdHeadOC_h31` inside `W2_Final`) -/

def L2 : List Program :=
  Shadow20.MergeCut.interiorPrefixF false ++
    (Shadow20.MergeCut.interiorEdges.flatMap (fun e => e.newF ++ Shadow20.MergeCut.interiorBodyF false e.right) ++
      (Shadow20.MergeCut.edge34P.newF ++ (Shadow20.MergeCut.mid4F ++
        (Shadow20.MergeCut_h31.edge45P_h31.newF ++ Shadow20.MergeCut_h31.mid5F_h31))))

def LQ : List Program := L2.map Pl

theorem fwdHead_eq : OneCtl.GW W2A_Peephole.fwdHeadOC_h31 = LQ.flatten := by
  show Pl W2A_Peephole.fwdHeadOC_h31 = _
  rw [W2A_Peephole.fwdHeadOC_h31, Pl_flatten]
  rfl

/-- the readout sites in the placed walk `LQ` -/
def sitesW : List Site := [
  ⟨0, 219, 263, 4629, 5412, 5413, 4886, 5647, 4417⟩,
  ⟨5, 169, 210, 241, 5413, 5414, 242, 5399, 4415⟩,
  ⟨11, 169, 210, 233, 5413, 5414, 234, 5399, 4422⟩,
  ⟨17, 169, 210, 226, 5413, 5414, 227, 5399, 4430⟩,
  ⟨23, 169, 210, 218, 5413, 5414, 219, 5399, 4437⟩,
  ⟨29, 169, 210, 211, 5413, 5414, 212, 5399, 4445⟩,
  ⟨35, 169, 210, 203, 5413, 5414, 204, 5399, 4452⟩,
  ⟨41, 169, 210, 196, 5413, 5414, 197, 5399, 4460⟩,
  ⟨47, 169, 210, 188, 5413, 5414, 189, 5399, 4467⟩,
  ⟨53, 219, 275, 183, 5418, 5419, 184, 5399, 4482⟩,
  ⟨60, 219, 275, 173, 5418, 5419, 174, 5399, 4492⟩,
  ⟨67, 219, 275, 163, 5418, 5419, 164, 5399, 4502⟩,
  ⟨74, 219, 275, 153, 5418, 5419, 154, 5399, 4512⟩,
  ⟨81, 219, 275, 143, 5418, 5419, 144, 5399, 4522⟩,
  ⟨88, 219, 275, 133, 5418, 5419, 134, 5399, 4532⟩,
  ⟨95, 219, 275, 123, 5418, 5419, 124, 5399, 4542⟩,
  ⟨102, 219, 275, 113, 5418, 5419, 114, 5399, 4552⟩,
  ⟨109, 219, 275, 103, 5418, 5419, 104, 5399, 4562⟩,
  ⟨116, 219, 275, 93, 5418, 5419, 94, 5399, 4572⟩,
  ⟨123, 169, 210, 81, 5413, 5414, 82, 5399, 4575⟩,
  ⟨129, 169, 210, 73, 5413, 5414, 74, 5399, 4582⟩,
  ⟨135, 169, 210, 66, 5413, 5414, 67, 5399, 4590⟩,
  ⟨141, 169, 210, 58, 5413, 5414, 59, 5399, 4597⟩,
  ⟨147, 169, 210, 51, 5413, 5414, 52, 5399, 4605⟩]

end ECDSAAdd.Entrant.StairPacket.Readout
