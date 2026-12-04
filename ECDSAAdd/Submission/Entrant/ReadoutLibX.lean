import ECDSAAdd.Submission.Entrant.ReadoutLib
open ECDSAAdd

/-! Readout moving with a NOT on the readout register in between.  The window
`CCX a b u; CX u d; measureX u [] [CZ a b]; M1; X d; M2; measureX d [] [CZ f g]`
(`u = 0` on entry, `d` untouched by `M1`, `M2`, and `f`, `g` never written) is simulated by
`X d; measureX d [] [CZ f g, CZ a b]; M1; M2`.  This is the last link of each carry-uncompute chain
in the backward walks. -/

namespace ECDSAAdd.Entrant.StairPacket.Readout
open ECDSAAdd Arithmetic Challenge Baselines Secp256k1
open ECDSAAdd.Entrant.StairPacket.PortalCut
open ECDSAAdd.Entrant ECDSAAdd.Entrant.StairPacket
open ECDSAAdd.Entrant.StairPacket.HeldAnd (Go Gk Go_app ren_app)
open ECDSAAdd.Entrant.StairPacket.PostCut (pp_app UH uh_len pgEdits bwd_split)
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 100000

def flipD (d : Wire) (t : State) : State := ⟨t.phase, writeBit t.basis d (!t.basis d)⟩

theorem run_flip (P : Program) (d : Wire) (hd : d ∉ wires P) (m : List Bool) (t : State) :
    run P m (flipD d t) = flipD d (run P m t) := by
  have hag : ∀ w ∈ wires P, (flipD d t).basis w = t.basis w := by
    intro w hw
    have : w ≠ d := fun h => hd (h ▸ hw)
    simp [flipD, writeBit, Function.update, this]
  obtain ⟨hph, hbs⟩ := run_measured_locality P (wires P) (subset_refl _) (flipD d t) t m rfl hag
  apply State.extensionality
  · simpa [flipD] using hph
  · funext w
    by_cases hw : w ∈ wires P
    · rw [hbs w hw]
      have : w ≠ d := fun h => hd (h ▸ hw)
      simp [flipD, writeBit, Function.update, this]
    · rw [run_preserves_outside P m _ w hw]
      by_cases hwd : w = d
      · subst hwd; simp [flipD, writeBit, run_preserves_outside P m t w hw]
      · simp [flipD, writeBit, Function.update, hwd, run_preserves_outside P m t w hw]

theorem pre_flip (a b u d : Wire) (hau : a ≠ u) (hbu : b ≠ u) (hdu : d ≠ u) (had : a ≠ d) (hbd : b ≠ d)
    (m : List Bool) (t : State) :
    run [.CCX a b u, .CX u d, .measureX u [] [.CZ a b]] m (flipD d t) =
      flipD d (run [.CCX a b u, .CX u d, .measureX u [] [.CZ a b]] m t) := by
  simp only [run, measureAndCorrect, flipD]
  apply State.extensionality
  · cases m.headD false <;> simp [correct, writeBit, Function.update, had, hbd, hdu, hdu.symm, hau, hbu]
  · funext w
    cases m.headD false <;>
    · simp only [correct, writeBit, Function.update, Bool.false_eq_true, ↓reduceIte]
      by_cases hwu : w = u
      · subst hwu; simp [hdu.symm, hau, hbu, had, hbd]
      · by_cases hwd : w = d
        · subst hwd; simp [hwu, had, hbd, hdu, Ne.symm hdu]
        · simp [hwu, hwd, had, hbd]

def oldX (a b u d f g : Wire) (M1 M2 : Program) : Program :=
  [.CCX a b u, .CX u d, .measureX u [] [.CZ a b]] ++ (M1 ++ (.X d :: (M2 ++ [.measureX d [] [.CZ f g]])))

def newX (a b d f g : Wire) (M1 M2 : Program) : Program :=
  .X d :: .measureX d [] [.CZ f g, .CZ a b] :: (M1 ++ M2)

theorem mid_flip (d : Wire) (M1 M2 T : Program) (hd1 : d ∉ wires M1) (τ : List Bool) (t : State) :
    run ((M1 ++ M2) ++ T) τ (flipD d t) = run (M1 ++ (.X d :: (M2 ++ T))) τ t := by
  conv_lhs => rw [List.append_assoc, run_append, run_flip M1 d hd1]
  conv_rhs => rw [run_append]
  rfl

theorem readout_localX (a b u d f g : Wire) (M1 M2 : Program)
    (hau : a ≠ u) (hbu : b ≠ u) (hdu : d ≠ u) (had : a ≠ d) (hbd : b ≠ d)
    (hfd : f ≠ d) (hgd : g ≠ d)
    (hd1 : d ∉ wires M1) (hd2 : d ∉ wires M2)
    (hf : pullP (M1 ++ M2) (false,[f]) = some (false,[f])) (hg : pullP (M1 ++ M2) (false,[g]) = some (false,[g]))
    (s : State) (hu : s.basis u = false) (m : List Bool) :
    ∃ m', run (newX a b d f g M1 M2) m s = run (oldX a b u d f g M1 M2) m' s := by
  have hd : d ∉ wires (M1 ++ M2) := by rw [wires_append, Finset.mem_union]; tauto
  have hu' : (flipD d s).basis u = false := by simp [flipD, writeBit, Function.update, hdu.symm, hu]
  obtain ⟨m', hm⟩ := readout_local a b u d f g (M1 ++ M2) hau hbu hdu had hbd hfd hgd hd hf hg (flipD d s) hu' m
  refine ⟨m', ?_⟩
  have e1 : run (newX a b d f g M1 M2) m s = run (newW a b d f g (M1 ++ M2)) m (flipD d s) := rfl
  rw [e1, hm]
  conv_lhs => rw [oldW, run_append, pre_flip a b u d hau hbu hdu had hbd, mid_flip d M1 M2 _ hd1]
  conv_rhs => rw [oldX, run_append]


def mid1Of (Y : Program) (i p : Nat) : Program := (Y.drop (i + 3)).take (p - (i + 3))
def mid2Of (Y : Program) (p j : Nat) : Program := (Y.drop (p + 1)).take (j - (p + 1))

def readAtX (Y : Program) (i p j : Nat) (a b d f g : Wire) : Program :=
  Y.take i ++ (.X d :: .measureX d [] [.CZ f g, .CZ a b] :: (mid1Of Y i p ++ (mid2Of Y p j ++ Y.drop (j + 1))))

def siteOKX (Y : Program) (i p j : Nat) (a b u d f g : Wire) : Bool :=
  decide (Y[i]? = some (.CCX a b u)) && decide (Y[i+1]? = some (.CX u d)) &&
  decide (Y[i+2]? = some (.measureX u [] [.CZ a b])) && decide (Y[p]? = some (.X d)) &&
  decide (Y[j]? = some (.measureX d [] [.CZ f g])) &&
  decide (i + 3 ≤ p) && decide (p + 1 ≤ j) &&
  decide (a ≠ u ∧ b ≠ u ∧ d ≠ u ∧ a ≠ d ∧ b ≠ d ∧ f ≠ d ∧ g ≠ d ∧ a ≠ b ∧ f ≠ g) &&
  decide (d ∉ wires (mid1Of Y i p)) && decide (d ∉ wires (mid2Of Y p j)) &&
  decide (pullP (mid1Of Y i p ++ mid2Of Y p j) (false,[f]) = some (false,[f])) &&
  decide (pullP (mid1Of Y i p ++ mid2Of Y p j) (false,[g]) = some (false,[g])) &&
  constOK (Y.take i) u false

theorem split_siteX {Y : Program} {i p j : Nat} {x0 x1 x2 xp xj : Instr}
    (h0 : Y[i]? = some x0) (h1 : Y[i+1]? = some x1) (h2 : Y[i+2]? = some x2) (hp : Y[p]? = some xp)
    (hj : Y[j]? = some xj) (hip : i + 3 ≤ p) (hpj : p + 1 ≤ j) :
    Y = Y.take i ++ ([x0, x1, x2] ++ (mid1Of Y i p ++ ([xp] ++ (mid2Of Y p j ++ [xj])))) ++ Y.drop (j + 1) := by
  obtain ⟨l0, e0⟩ := List.getElem?_eq_some_iff.mp h0
  obtain ⟨l1, e1⟩ := List.getElem?_eq_some_iff.mp h1
  obtain ⟨l2, e2⟩ := List.getElem?_eq_some_iff.mp h2
  obtain ⟨lp, ep⟩ := List.getElem?_eq_some_iff.mp hp
  obtain ⟨lj, ej⟩ := List.getElem?_eq_some_iff.mp hj
  have d0 : Y.drop i = x0 :: x1 :: x2 :: Y.drop (i + 3) := by
    rw [List.drop_eq_getElem_cons l0, List.drop_eq_getElem_cons l1, List.drop_eq_getElem_cons l2, e0, e1, e2]
  have dp : Y.drop p = xp :: Y.drop (p + 1) := by rw [List.drop_eq_getElem_cons lp, ep]
  have dj : Y.drop j = xj :: Y.drop (j + 1) := by rw [List.drop_eq_getElem_cons lj, ej]
  have dm1 : Y.drop (i + 3) = mid1Of Y i p ++ Y.drop p := by
    have := List.take_append_drop (p - (i + 3)) (Y.drop (i + 3))
    rw [List.drop_drop, show i + 3 + (p - (i + 3)) = p by omega] at this
    exact this.symm
  have dm2 : Y.drop (p + 1) = mid2Of Y p j ++ Y.drop j := by
    have := List.take_append_drop (j - (p + 1)) (Y.drop (p + 1))
    rw [List.drop_drop, show p + 1 + (j - (p + 1)) = j by omega] at this
    exact this.symm
  conv_lhs => rw [← List.take_append_drop i Y, d0, dm1, dp, dm2, dj]
  simp only [List.cons_append, List.nil_append, List.append_assoc]

theorem wires_newX_sub (a b u d f g : Wire) : ∀ q ∈ wires [Instr.X d, Instr.measureX d [] [.CZ f g, .CZ a b]],
    q ∈ wires [Instr.CCX a b u, .CX u d, .measureX u [] [.CZ a b]] ∨ q ∈ wires [Instr.measureX d [] [.CZ f g]] := by
  intro q hq
  simp only [wires, Instr.wires, correctionWires, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton, Finset.notMem_empty, List.foldr] at hq ⊢
  tauto

theorem cutM_readoutX {Y : Program} {i p j : Nat} {a b u d f g : Wire}
    (h : siteOKX Y i p j a b u d f g = true) : CutM (readAtX Y i p j a b d f g) Y 1 := by
  simp only [siteOKX, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, hp⟩, hj⟩, hip⟩, hpj⟩, ⟨hau, hbu, hdu, had, hbd, hfd, hgd, hab, hfg⟩⟩, hd1⟩,
    hd2⟩, hf⟩, hg⟩, hc⟩ := h
  have eY := split_siteX h0 h1 h2 hp hj hip hpj
  have eN : readAtX Y i p j a b d f g =
      Y.take i ++ ([.X d, .measureX d [] [.CZ f g, .CZ a b]] ++ (mid1Of Y i p ++ mid2Of Y p j)) ++ Y.drop (j + 1) := by
    simp only [readAtX, List.cons_append, List.nil_append, List.append_assoc]
  rw [eN]
  suffices hs : CutM (Y.take i ++ ([.X d, .measureX d [] [.CZ f g, .CZ a b]] ++ (mid1Of Y i p ++ mid2Of Y p j)) ++
      Y.drop (j + 1))
      (Y.take i ++ ([.CCX a b u, .CX u d, .measureX u [] [.CZ a b]] ++
      (mid1Of Y i p ++ ([.X d] ++ (mid2Of Y p j ++ [.measureX d [] [.CZ f g]])))) ++ Y.drop (j + 1)) 1 by
    rw [← eY] at hs; exact hs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := sim_cond (Y.take i) ([.X d, .measureX d [] [.CZ f g, .CZ a b]] ++ (mid1Of Y i p ++ mid2Of Y p j))
      ([.CCX a b u, .CX u d, .measureX u [] [.CZ a b]] ++
        (mid1Of Y i p ++ (.X d :: (mid2Of Y p j ++ [.measureX d [] [.CZ f g]]))))
      (Y.drop (j + 1)) (fun t => t.basis u = false)
      (fun m s => constOK_sound _ _ _ hc m s)
      (fun t ht m => readout_localX a b u d f g (mid1Of Y i p) (mid2Of Y p j) hau hbu hdu had hbd hfd hgd
        hd1 hd2 hf hg t ht m)
    simpa only [List.append_assoc, List.singleton_append] using this
  · intro x hx
    by_cases hxn : x = .measureX d [] [.CZ f g, .CZ a b]
    · right; subst hxn
      simp only [instructionValid, correctionValid, List.mem_cons, List.mem_nil_iff, or_false,
        forall_eq_or_imp, forall_eq]
      exact ⟨fun _ h => h.elim, hfg, hab⟩
    · left
      simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hx ⊢
      tauto
  · have hM := wires_newX_sub a b u d f g
    intro q hq
    simp only [wires_append, Finset.mem_union] at hq ⊢
    rcases hq with (h | (h | (h | h))) | h
    · exact Or.inl (Or.inl h)
    · rcases hM q h with h' | h'
      · exact Or.inl (Or.inr (Or.inl h'))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h')))))
    · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact Or.inr h
  · simp only [toffoliCount_append, toffoliCount]; omega
  · simp only [measurementCount_append, measurementCount]; omega
  · simp only [gateSlots_append]
    simp only [gateSlots, instructionSlots, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, List.length_cons, List.length_nil, List.map_append, List.sum_append]; omega


/-! ### Lists of X-sites -/

structure SiteX where
  k : Nat
  i : Nat
  p : Nat
  j : Nat
  a : Wire
  b : Wire
  u : Wire
  d : Wire
  f : Wire
  g : Wire
  deriving DecidableEq, Repr, Inhabited

def SiteX.ok (s : SiteX) (Y : Program) : Bool := siteOKX Y s.i s.p s.j s.a s.b s.u s.d s.f s.g
def SiteX.edit (s : SiteX) (Y : Program) : Program := readAtX Y s.i s.p s.j s.a s.b s.d s.f s.g

def editX1 (L : List Program) (s : SiteX) : List Program := L.set s.k (s.edit (L.getD s.k []))
def editAllX (L : List Program) (ss : List SiteX) : List Program := ss.foldl editX1 L

theorem editAllX_cut : ∀ (ss : List SiteX) (L : List Program),
    (ss.map SiteX.k).Nodup → (∀ s ∈ ss, s.k < L.length ∧ s.ok (L.getD s.k []) = true) →
    CutM (editAllX L ss).flatten L.flatten ss.length
  | [], L, _, _ => CutM.refl _
  | s :: ss, L, hn, hs => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hn
    obtain ⟨hk, hok⟩ := hs s List.mem_cons_self
    have h1 : CutM (editX1 L s).flatten L.flatten 1 := cutM_set hk (cutM_readoutX hok)
    have hlen : (editX1 L s).length = L.length := List.length_set
    have h2 := editAllX_cut ss (editX1 L s) hn.2 (by
      intro t ht
      obtain ⟨tk, tok⟩ := hs t (List.mem_cons_of_mem _ ht)
      have hne : s.k ≠ t.k := fun e => hn.1 ⟨t, ht, e.symm⟩
      refine ⟨hlen ▸ tk, ?_⟩
      have : (editX1 L s).getD t.k [] = L.getD t.k [] := by
        simp only [editX1, List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]
      rw [this]; exact tok)
    exact (h2.trans h1).cast (by simp only [List.length_cons])

/-! ### The backward walk of `postG` -/

def LRh : List Program := ((Shadow20.MergeCut.interiorRC true).take 5).map Pl
def LR5 : List Program := ((Shadow20.MergeCut.interiorRC true).drop 5).map Pl

def postT (cx cy : Fp) : Program :=
  Go (Stair44Outer.phasePlace (renameProgram Stair44WalkMap.rest (Rolling1588.reverse true 16 29) ++
      renameProgram Stair44WalkMap.first (Rolling1588.reverse true 1 15))) ++
    (Go (Stair44PointMap.switchX (Stair44Outer.phasePlace (ParityXExitInverse23Kernel.x1N cx.val))) ++
      Go (Stair44PointMap.encodeY (EntryFuseOdd.exitYAllOdd layout cy)))

theorem postG_split (cx cy : Fp) : Go (HeldAnd.postG cx cy) = (UH ++ LRh.flatten) ++ (LR5.flatten ++ postT cx cy) := by
  have hm : Shadow20.MergeCut.reverse true = (Shadow20.MergeCut.interiorRC true).flatten := rfl
  have hs : Pl (Shadow20.MergeCut.interiorRC true).flatten = LRh.flatten ++ LR5.flatten := by
    rw [Pl_flatten, LRh, LR5, ← List.flatten_append, ← List.map_append, List.take_append_drop]
  unfold HeldAnd.postG
  rw [Go_app, Go_app, Go_app, bwd_split, Go_app, hm]
  rw [show Go (Stair44Outer.phasePlace (renameProgram Stair44WalkMap.rest (Shadow20.MergeCut.interiorRC true).flatten)) =
    Pl (Shadow20.MergeCut.interiorRC true).flatten from rfl, hs]
  simp only [UH, postT, List.append_assoc]

theorem lrh_len : (UH ++ LRh.flatten).length = 5886 := by
  have h1 : LRh.flatten.length = ((Shadow20.MergeCut.interiorRC true).take 5).flatten.length := by
    simp only [LRh, ← Pl_flatten, Pl, Go, Stair44Outer.phasePlace, Stair44Outer.kernelPlace, renameProgram,
      normalizeProgram, List.length_map]
  rw [List.length_append, uh_len, h1]
  decide +kernel

theorem cutAt_append {A B : Program} {i : Nat} (g : List Instr) (hi : i < A.length) :
    cutAt (A ++ B) i g = cutAt A i g ++ B := by
  unfold cutAt
  rw [List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega)]
  simp only [List.append_assoc]

theorem length_cutAt (A : Program) (i : Nat) (g : List Instr) (hi : i < A.length) :
    (cutAt A i g).length = A.length - 1 + g.length := by
  simp only [cutAt, List.length_append, List.length_take, List.length_drop]; omega

theorem pgEdits_append {A B : Program} (hA : 5698 < A.length) : pgEdits (A ++ B) = pgEdits A ++ B := by
  have l1 := length_cutAt A 5698 [] hA
  have l2 := length_cutAt (cutAt A 5698 []) 5587 [.CX 5433 5434] (by simp at l1; omega)
  have l3 := length_cutAt (cutAt (cutAt A 5698 []) 5587 [.CX 5433 5434]) 5586 [.CX 5432 5433]
    (by simp at l1 l2; omega)
  simp only [List.length_nil, List.length_singleton] at l1 l2 l3
  unfold pgEdits
  rw [cutAt_append _ hA, cutAt_append _ (by omega), cutAt_append _ (by omega), cutAt_append _ (by omega)]

/-! ### The backward walk before the square (`RB_h31` inside `midGA_W2A`) -/

def LRW : List Program := (Shadow20.MergeCut_h31.interiorRC450P_h31.drop 5).map Pl

theorem rb_eq : W2A_Cert.RB_h31 = LRW.flatten ++ OneCtl.RB := by
  rw [W2A_Cert.RB_h31, show OneCtl.GW W2A_Peephole.revTailOC_h31 = Pl W2A_Peephole.revTailOC_h31 from rfl,
    W2A_Peephole.revTailOC_h31, Pl_flatten]
  rfl

end ECDSAAdd.Entrant.StairPacket.Readout
