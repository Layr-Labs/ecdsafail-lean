import ECDSAAdd.Submission.Entrant.MainW2A
open ECDSAAdd

/-! # Four constant-control Toffolis in the division portal piece (`-4 T`)

The division field kernel `XDf_h31` contains the portal piece `TailB3.dropCtl 440 (portalC 425)`. Four of its
Toffolis have a control that is constant whenever they run, on every input and every measurement record:

* raw gate 183 `CCX 1591 528 1592`, control `528` is always 1, becomes `CX 1591 1592`;
* raw gate 330 `CCX 1589 872 1590`, control `872` is always 1, becomes `CX 1589 1590`;
* raw gate 331 `CCX 1590 873 1591`, control `873` is always 1, becomes `CX 1590 1591`;
* raw gate 442 `CCX 872 1589 1590`, control `872` is always 0, is deleted.

The proof pulls an affine GF(2) form of each control backwards (`pullP`), with multiplicity, through the window
from the last field cell's `compare` to the gate. Each piece is checked by the kernel on its unplaced (raw)
generator. The certificates are moved through the renaming stack (`pullP_rename`, `pullP_renameOn`,
`pullP_Gk`) without unfolding the placed program. The cuts are then assembled into `entryP4` on top of
`W2A_Cert.entryW2A`. All four forms end as constants with no wires.

The window pieces, rebuilt by name from the exact rename stack, are defined first. -/

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic MappedCompressed DirectSkywalk Secp256k1 BalancedField
/-- the tail of `half (base 760) true base (base 2409)` from `compare` on (including the closing `X sign`) -/
def halfTailW : Program :=
  let L := Q6EndpointCell.ports base (base 2409)
  let r := base 760
  compare r true L ++ (exposure L).reverse ++ (prepareCompare L).reverse ++
    Q6LifetimeResearch.move r L.rmsb (shortConstAdd L h.toNat) ++
    (BalancedCleanup.prepareSign L.toLayout).reverse ++ [.X (base 2409)]
end ECDSAAdd.Entrant.P1Life

namespace ECDSAAdd.Entrant.RouteA.Rolling1588
open Arithmetic MappedCompressed DirectSkywalk Secp256k1 BalancedField
  OffsetBorrowedCanonical Rolling1588Lifetime CompressedFieldSupport
open ECDSAAdd.Entrant.Rolling1588
/-- raw (packet-level, before `shifted (pi 84)`) tail of `rawBasePacket true 84` from the last cell's `compare` -/
def pktTailW : Program :=
  renameProgram (Equiv.swap (packetCarry 84) (g 84 4))
      (renameProgram (Equiv.swap (base 719) (base 760)) P1Life.halfTailW) ++
    [.CX (base 2409) (g 84 4), .measureX (base 2409) [] [.Z (g 84 4)]] ++
    SW.selW (s 84 4) (base 2409) FrontierSW1591.swapBody ++ onPacket 84 rawClose
end ECDSAAdd.Entrant.RouteA.Rolling1588

section
open ECDSAAdd ECDSAAdd.Arithmetic ECDSAAdd.Entrant ECDSAAdd.Arithmetic.MappedCompressed
namespace ECDSAAdd.Entrant.StairPacket.WindowFieldCosts
open Arithmetic MappedCompressed Stair44Resources StairConcreteAssembly StairArchiveInactive
open StairArchiveRelease StairArchiveNativeCut StairArchiveTen StairArchiveGates
/-- `spk true 84` restricted to the tail, then the rest of `sten 83 false` (body level, before `tagSwap`) -/
def bodyTailW : Program :=
  renameProgram (Equiv.swap (base 720) signHost) (renameProgram rawSwap
    (StairLoan.rebindMany StairSchedule.exclusiveRoles (StairPhysicalLayout.hosts 87)
      (renameProgram (OB5.sig 511) (renameProgram (shifted (Placement5.pi 84)) RouteA.Rolling1588.pktTailW)))) ++
    fieldHook 83 (leave false)
/-- group-level tail: `tagSwap` body tail, `unpackTag`, `signBracket` -/
def groupTailW : Program := renameProgram tagSwap bodyTailW ++ unpackTag ++ signBracket
end ECDSAAdd.Entrant.StairPacket.WindowFieldCosts
end

namespace ECDSAAdd.Entrant.StairPacket.WinX
open ECDSAAdd Arithmetic Challenge Baselines
open Arithmetic MappedCompressed Secp256k1 BalancedField Baselines DirectSkywalk OB5
open StairConcreteAssembly Stair44Resources StairHostsSchedule Stair44Outer
open ECDSAAdd.Entrant ECDSAAdd.Entrant.StairPacket
open ECDSAAdd.Entrant.StairPacket.WindowParityCaller
open ECDSAAdd.Entrant.StairPacket.HeldAnd (Go Gk Gt)
/-- the placed window: last cell tail .. unpack 87 .. the division portal piece -/
def portalRaw : Program := TailB3.dropCtl 440 (Shadow20.MixedFredCut425.portalC 425)
def winPre : Program :=
  Gk (StairSchedule.fieldRename (renameProgram Prefix1590.borrow
    (WindowFieldCosts.groupTailW ++ checkpointPrimitives.unpack 87)))
def winPortal : Program :=
  Gk (StairSchedule.fieldRename (renameProgram Prefix1590.borrow (renameProgram TailB2.phiSeg87' portalRaw)))
def win : Program := winPre ++ winPortal
end ECDSAAdd.Entrant.StairPacket.WinX

/-! Backward affine-form certificates for constant controls. Wire lists retain multiplicity:
two occurrences cancel in the XOR interpretation. -/
namespace ECDSAAdd.Entrant.StairPacket.PortalCut

abbrev Aff := Bool × List Wire

def parity (qs : List Wire) (b : BasisState) : Bool := qs.foldr (fun q x => b q ^^ x) false

def Aff.eval (e : Aff) (b : BasisState) : Bool := e.1 ^^ parity e.2 b

def odd (t : Wire) (qs : List Wire) : Bool := qs.count t % 2 == 1

def pullI : Instr → Aff → Option Aff
  | .X t, e => some (e.1 ^^ odd t e.2, e.2)
  | .CX c t, e => some (if odd t e.2 then (e.1, c :: e.2) else e)
  | .CCX _ _ t, e => if odd t e.2 then none else some e
  | .measureX t _ _, e => some (e.1, e.2.filter (· != t))

def pullP : Program → Aff → Option Aff
  | [], e => some e
  | i :: p, e => (pullP p e).bind (pullI i)

theorem odd_cons_self (t : Wire) (qs : List Wire) : odd t (t :: qs) = !odd t qs := by
  unfold odd
  rw [List.count_cons_self]
  rcases Nat.mod_two_eq_zero_or_one (qs.count t) with h | h <;> simp [Nat.add_mod, h]

theorem odd_cons_ne (t q : Wire) (qs : List Wire) (h : q ≠ t) : odd t (q :: qs) = odd t qs := by
  unfold odd
  rw [List.count_cons_of_ne h]

theorem parity_update (t : Wire) (v : Bool) (b : BasisState) :
    ∀ qs : List Wire, parity qs (Function.update b t v) = (parity qs b ^^ (odd t qs && (v ^^ b t)))
  | [] => by simp [parity, odd]
  | q :: qs => by
    have ih := parity_update t v b qs
    simp only [parity, List.foldr_cons] at ih ⊢
    by_cases hq : q = t
    · subst hq
      rw [ih, odd_cons_self, Function.update_self]
      cases v <;> cases (b q) <;> cases (List.foldr (fun q x => b q ^^ x) false qs) <;> cases (odd q qs) <;> rfl
    · rw [ih, odd_cons_ne t q qs hq, Function.update_of_ne hq]
      cases (b q) <;> cases (List.foldr (fun q x => b q ^^ x) false qs) <;> cases (odd t qs && (v ^^ b t)) <;> rfl

theorem parity_filter_ne (t : Wire) (b : BasisState) :
    ∀ qs : List Wire, parity (qs.filter (· != t)) b = (parity qs b ^^ (odd t qs && b t))
  | [] => by simp [parity, odd]
  | q :: qs => by
    have ih := parity_filter_ne t b qs
    by_cases hq : q = t
    · subst hq
      rw [List.filter_cons_of_neg (by simp), ih, odd_cons_self]
      simp only [parity, List.foldr_cons]
      cases (b q) <;> cases (List.foldr (fun q x => b q ^^ x) false qs) <;> cases (odd q qs) <;> rfl
    · rw [List.filter_cons_of_pos (by simpa using hq), odd_cons_ne t q qs hq]
      simp only [parity, List.foldr_cons] at ih ⊢
      rw [ih]
      cases (b q) <;> cases (List.foldr (fun q x => b q ^^ x) false qs) <;> cases (odd t qs && b t) <;> rfl

theorem pullI_sound (i : Instr) (e e' : Aff) (h : pullI i e = some e') (m : List Bool) (s : State) :
    e.eval (run [i] m s).basis = e'.eval s.basis := by
  obtain ⟨c, qs⟩ := e
  cases i with
  | X t =>
    simp only [pullI, Option.some.injEq] at h; subst h
    simp only [run, Aff.eval, writeBit]
    rw [parity_update]
    cases (s.basis t) <;> cases (parity qs s.basis) <;> cases (odd t qs) <;> cases c <;> rfl
  | CX a t =>
    simp only [pullI, Option.some.injEq] at h; subst h
    simp only [run, Aff.eval, writeBit]
    rw [parity_update]
    by_cases ho : odd t qs = true
    · rw [if_pos ho]; simp only [parity, List.foldr_cons, ho]
      cases (s.basis t) <;> cases (s.basis a) <;> cases (List.foldr (fun q x => s.basis q ^^ x) false qs) <;> cases c <;> rfl
    · have ho' : odd t qs = false := by simpa using ho
      rw [if_neg ho, ho']; simp
  | CCX a b t =>
    simp only [pullI] at h
    by_cases ho : odd t qs = true
    · rw [if_pos ho] at h; exact absurd h (by simp)
    · have ho' : odd t qs = false := by simpa using ho
      rw [if_neg ho, Option.some.injEq] at h; subst h
      simp only [run, Aff.eval, writeBit]
      rw [parity_update, ho']; simp
  | measureX t c₀ c₁ =>
    simp only [pullI, Option.some.injEq] at h; subst h
    simp only [run, Aff.eval, measureAndCorrect, correct_basis, writeBit]
    rw [parity_update, parity_filter_ne]
    cases (s.basis t) <;> cases (parity qs s.basis) <;> cases (odd t qs) <;> cases c <;> rfl

theorem pullP_sound : ∀ (P : Program) (e e' : Aff), pullP P e = some e' →
    ∀ m s, e.eval (run P m s).basis = e'.eval s.basis
  | [], e, e', h, m, s => by simp only [pullP, Option.some.injEq] at h; subst h; rfl
  | i :: P, e, e', h, m, s => by
    simp only [pullP] at h
    cases hp : pullP P e with
    | none => rw [hp] at h; exact absurd h (by simp)
    | some e1 =>
      rw [hp, Option.bind_some] at h
      have h1 := pullP_sound P e e1 hp
      have e2 : run (i :: P) m s = run P (m.drop (measurementCount [i])) (run [i] (m.take (measurementCount [i])) s) := by
        have := run_append [i] P m s; simpa using this
      rw [e2, h1, pullI_sound i e1 e' h]

/-- a wire whose backward pull is the constant `c` has value `c` after the program, for every start -/
theorem pull_const (P : Program) (w : Wire) (c : Bool) (h : pullP P (false, [w]) = some (c, [])) (m : List Bool)
    (s : State) : (run P m s).basis w = c := by
  have := pullP_sound P (false, [w]) (c, []) h m s
  simpa [Aff.eval, parity] using this

theorem count_filter_ne (q r : Wire) (qs : List Wire) (h : r ≠ q) :
    (qs.filter (· != q)).count r = qs.count r := by
  rw [List.count_filter]; simp [h]

theorem parity_even : ∀ (n : Nat) (qs : List Wire), qs.length ≤ n → (∀ q ∈ qs, odd q qs = false) →
    ∀ b, parity qs b = false
  | 0, qs, hl, _, b => by
    have : qs = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hl); subst this; rfl
  | n + 1, [], _, _, b => rfl
  | n + 1, q :: rest, hl, he, b => by
    have hpf := parity_filter_ne q b (q :: rest)
    rw [he q List.mem_cons_self, Bool.false_and, Bool.xor_false] at hpf
    rw [← hpf]
    apply parity_even n
    · have h1 : ((q :: rest).filter (· != q)).length ≤ rest.length := by
        rw [List.filter_cons_of_neg (by simp)]; exact List.length_filter_le _ _
      simp only [List.length_cons] at hl; omega
    · intro r hr
      have hrq : r ≠ q := by
        have := (List.mem_filter.mp hr).2; simpa using this
      have hr' : r ∈ q :: rest := (List.mem_filter.mp hr).1
      unfold odd at he ⊢
      rw [count_filter_ne q r _ hrq]
      exact he r hr'

/-- Decide each gate's effect before returning the next form. In particular an absent
measurement target leaves the original list intact. -/
def stepS (i : Instr) (b : Bool) (qs : List Wire) : Option Aff :=
  match i with
  | .X t =>
    if odd t qs then
      if b then some (false, qs) else some (true, qs)
    else some (b, qs)
  | .CX c t => if odd t qs then some (b, c :: qs) else some (b, qs)
  | .CCX _ _ t => if odd t qs then none else some (b, qs)
  | .measureX t _ _ =>
    if t ∈ qs then
      match qs.filterTR (· != t) with
      | [] => some (b, [])
      | q :: rest => some (b, q :: rest)
    else some (b, qs)

/-- Process gates in reverse execution order. -/
def pullS : Program → Bool → List Wire → Option Aff
  | [], b, qs => some (b, qs)
  | i :: r, b, qs =>
    match stepS i b qs with
    | none => none
    | some (b', qs') => pullS r b' qs'

theorem stepS_eq (i : Instr) (b : Bool) (qs : List Wire) :
    stepS i b qs = pullI i (b, qs) := by
  cases i with
  | X t => cases h : odd t qs <;> cases b <;> simp [stepS, pullI, h]
  | CX c t => cases h : odd t qs <;> simp [stepS, pullI, h]
  | CCX a c t => rfl
  | measureX t l r =>
    by_cases ht : t ∈ qs
    · simp only [stepS, if_pos ht, pullI, ← List.filter_eq_filterTR]
      cases qs.filter (· != t) <;> rfl
    · have he : qs.filter (· != t) = qs := List.filter_eq_self.mpr
        (fun q hq => by simpa using (show q ≠ t from fun eq => ht (eq ▸ hq)))
      simp [stepS, pullI, ht, he]

/-- Compose certificates at a program boundary, pulling the right piece first. -/
theorem pullP_append (P Q : Program) (e : Aff) :
    pullP (P ++ Q) e = (pullP Q e).bind (pullP P) := by
  induction P with
  | nil => simp only [List.nil_append]; cases pullP Q e <;> rfl
  | cons i P ih => simp only [List.cons_append, pullP, ih, Option.bind_assoc]

theorem pullP_append_of {P Q : Program} {e mid pre : Aff}
    (hQ : pullP Q e = some mid) (hP : pullP P mid = some pre) :
    pullP (P ++ Q) e = some pre := by rw [pullP_append, hQ]; exact hP

private theorem pullS_eq (r : Program) (e : Aff) :
    pullS r e.1 e.2 = pullP r.reverse e := by
  induction r generalizing e with
  | nil => rfl
  | cons i r ih =>
    obtain ⟨b, qs⟩ := e
    simp only [List.reverse_cons, pullP_append, pullP, Option.bind_some, pullS, stepS_eq]
    cases h : pullI i (b, qs) with
    | none => rfl
    | some e' => obtain ⟨b', qs'⟩ := e'; exact ih (b', qs')

theorem pullS_rev (P : Program) (b : Bool) (qs : List Wire) :
    pullS P.reverse b qs = pullP P (b, qs) := by
  simpa only [List.reverse_reverse] using pullS_eq P.reverse (b, qs)

def constOK (P : Program) (w : Wire) (c : Bool) : Bool :=
  match pullS P.reverse false [w] with
  | some (c', qs) => (c' == c) && qs.all (fun q => !odd q qs)
  | none => false

theorem constOK_sound (P : Program) (w : Wire) (c : Bool) (h : constOK P w c = true) (m : List Bool) (s : State) :
    (run P m s).basis w = c := by
  simp only [constOK, pullS_rev] at h
  cases hp : pullP P (false, [w]) with
  | none => rw [hp] at h; exact absurd h (by simp)
  | some e =>
    obtain ⟨c', qs⟩ := e
    rw [hp] at h
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.not_eq_true'] at h
    have := pullP_sound P (false, [w]) (c', qs) hp m s
    simp only [Aff.eval, parity, List.foldr_cons, List.foldr_nil, Bool.xor_false, Bool.false_xor] at this
    rw [this, h.1]
    have hz := parity_even qs.length qs (le_refl _) h.2 s.basis
    simp only [parity] at hz
    rw [hz, Bool.xor_false]

/-- Close a cut using a transported certificate without unfolding the prefix. -/
theorem constOK_of_pull {P : Program} {w : Wire} {b : Bool} {qs : List Wire}
    (h : pullP P (false, [w]) = some (b, qs)) (he : ∀ q ∈ qs, odd q qs = false) :
    constOK P w b = true := by
  simpa [constOK, pullS_rev, h, List.all_eq_true] using he

theorem constOK_of_empty {P : Program} {w : Wire} {b : Bool}
    (h : pullP P (false, [w]) = some (b, [])) : constOK P w b = true :=
  constOK_of_pull h (by simp)

/-- Materialize the updated list of forms before advancing to the next gate. -/
private def stepForms (i : Instr) : List Aff → Option (List Aff)
  | [] => some []
  | (b, qs) :: es =>
    match stepS i b qs with
    | none => none
    | some (b', qs') =>
      match stepForms i es with
      | none => none
      | some fs => some ((b', qs') :: fs)

private theorem stepForms_eq (i : Instr) (es : List Aff) : stepForms i es = es.mapM (pullI i) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨b, qs⟩ := e
    rw [stepForms, stepS_eq, List.mapM_cons, ih]
    cases pullI i (b, qs) with
    | none => rfl
    | some e' => obtain ⟨b', qs'⟩ := e'; cases es.mapM (pullI i) <;> rfl

/-- All forms advance together. Any nonlinear target with odd multiplicity fails the batch. -/
def pullSM : Program → List Aff → Option (List Aff)
  | [], es => some es
  | i :: r, es => (stepForms i es).bind (pullSM r)

private theorem mapM_bind_forms (f g : Aff → Option Aff) (es : List Aff) :
    (es.mapM f).bind (List.mapM g) = es.mapM (fun e => (f e).bind g) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.mapM_cons]
    rw [← ih]
    cases hf : f e with
    | none => rfl
    | some a =>
      cases ht : es.mapM f <;> cases hg : g a <;>
        simp [hg, List.mapM_cons, Option.bind, pure, Bind.bind]

private theorem pullSM_eq (r : Program) (es : List Aff) :
    pullSM r es = es.mapM (pullP r.reverse) := by
  induction r generalizing es with
  | nil =>
    induction es with
    | nil => rfl
    | cons e es ih =>
      change some es = es.mapM (pullP []) at ih
      change some (e :: es) = (e :: es).mapM (pullP [])
      rw [List.mapM_cons, ← ih]; rfl
  | cons i r ih =>
    simp only [pullSM, stepForms_eq, List.reverse_cons]
    rw [show pullSM r = fun fs => fs.mapM (pullP r.reverse) from funext ih, mapM_bind_forms]
    congr 1
    funext e
    rw [pullP_append]; rfl

theorem pullSM_rev (P : Program) (es : List Aff) :
    pullSM P.reverse es = es.mapM (pullP P) := by
  simpa only [List.reverse_reverse] using pullSM_eq P.reverse es

/-- Skip a whole piece from a target-support proof. A read, including a correction
read, never changes the affine form unless the instruction targets one of its wires. -/
theorem pullP_frame_writes (P : Program) (e : Aff)
    (h : ∀ q ∈ e.2, q ∉ HeldAnd.writes P) : pullP P e = some e := by
  induction P with
  | nil => rfl
  | cons i P ih =>
    have ha : HeldAnd.tgtOf i ∉ e.2 := fun hm => h _ hm List.mem_cons_self
    have hr := ih (fun q hq hm => h q hq (List.mem_cons_of_mem _ hm))
    rw [pullP, hr, Option.bind_some]
    have ho : odd (HeldAnd.tgtOf i) e.2 = false := by simp [odd, List.count_eq_zero_of_not_mem ha]
    obtain ⟨b, qs⟩ := e
    rw [← stepS_eq]
    cases i <;> simp only [HeldAnd.tgtOf] at ha ho <;> simp [stepS, ha, ho]

theorem pullP_frame (P : Program) (e : Aff) (h : ∀ q ∈ e.2, q ∉ wires P) :
    pullP P e = some e :=
  pullP_frame_writes P e (fun q hq hm => h q hq (HeldAnd.writes_sub hm))

theorem pullP_empty (P : Program) (b : Bool) : pullP P (b, []) = some (b, []) :=
  pullP_frame_writes P (b, []) (by simp)

/-- Rename the variables, preserving their order and multiplicity. -/
def Aff.rename (f : Wire → Wire) (e : Aff) : Aff := (e.1, e.2.map f)

private theorem odd_map_on {D : Set Wire} {f : Wire → Wire} (hf : Set.InjOn f D)
    {t : Wire} (ht : t ∈ D) (qs : List Wire) (hs : ∀ q ∈ qs, q ∈ D) :
    odd (f t) (qs.map f) = odd t qs := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    have hr := ih (fun w hw => hs w (List.mem_cons_of_mem q hw))
    rw [List.map_cons]
    by_cases eq : q = t
    · subst q; rw [odd_cons_self, odd_cons_self, hr]
    · have ne : f q ≠ f t := fun h => eq (hf (hs q List.mem_cons_self) ht h)
      rw [odd_cons_ne _ _ _ ne, odd_cons_ne _ _ _ eq, hr]

private theorem filter_map_on {D : Set Wire} {f : Wire → Wire} (hf : Set.InjOn f D)
    {t : Wire} (ht : t ∈ D) (qs : List Wire) (hs : ∀ q ∈ qs, q ∈ D) :
    (qs.map f).filter (· != f t) = (qs.filter (· != t)).map f := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    have hr := ih (fun w hw => hs w (List.mem_cons_of_mem q hw))
    by_cases eq : q = t
    · subst q; simp [hr]
    · have ne : f q ≠ f t := fun h => eq (hf (hs q List.mem_cons_self) ht h)
      simp [eq, ne, hr]

private theorem pullI_rename_on {D : Set Wire} {f : Wire → Wire} (hf : Set.InjOn f D)
    {i : Instr} (hi : ∀ q ∈ i.wires, q ∈ D) {e e' : Aff} (he : ∀ q ∈ e.2, q ∈ D)
    (h : pullI i e = some e') :
    pullI (renameInstr f i) (e.rename f) = some (e'.rename f) ∧ (∀ q ∈ e'.2, q ∈ D) := by
  obtain ⟨b, qs⟩ := e
  have ht : HeldAnd.tgtOf i ∈ D := hi _ (by cases i <;> simp [HeldAnd.tgtOf, Instr.wires])
  have ho := odd_map_on hf ht qs he
  cases i with
  | X t =>
    simp only [pullI, Option.some.injEq] at h
    subst e'
    exact ⟨by simp [Aff.rename, renameInstr, pullI, HeldAnd.tgtOf] at ho ⊢; rw [ho], he⟩
  | CX a t =>
    change odd (f t) (qs.map f) = odd t qs at ho
    have ha : a ∈ D := hi _ (by simp [Instr.wires])
    cases hv : odd t qs <;> simp [pullI, hv] at h <;> subst e' <;>
      simp_all [Aff.rename, renameInstr, pullI, List.mem_cons]
  | CCX a c t =>
    change odd (f t) (qs.map f) = odd t qs at ho
    cases hv : odd t qs <;> simp [pullI, hv] at h
    subst e'
    exact ⟨by simp [Aff.rename, renameInstr, pullI, ho, hv], he⟩
  | measureX t l r =>
    simp only [pullI, Option.some.injEq] at h
    subst e'
    change t ∈ D at ht
    exact ⟨by simp [Aff.rename, renameInstr, pullI, filter_map_on hf ht qs he],
           fun q hq => he q (List.mem_filter.mp hq).1⟩

private theorem pullP_rename_mem {D : Set Wire} {f : Wire → Wire} (hf : Set.InjOn f D)
    (P : Program) (hP : ∀ q ∈ wires P, q ∈ D) {e e' : Aff} (he : ∀ q ∈ e.2, q ∈ D)
    (h : pullP P e = some e') :
    pullP (renameProgram f P) (e.rename f) = some (e'.rename f) ∧ (∀ q ∈ e'.2, q ∈ D) := by
  induction P generalizing e' with
  | nil =>
    simp only [pullP, Option.some.injEq] at h
    subst e'
    exact ⟨rfl, he⟩
  | cons i P ih =>
    simp only [pullP] at h
    cases hp : pullP P e with
    | none => simp [hp] at h
    | some mid =>
      rw [hp, Option.bind_some] at h
      obtain ⟨hr, hm⟩ := ih (fun q hq => hP q (Finset.mem_union_right _ hq)) hp
      obtain ⟨hs, hw⟩ := pullI_rename_on hf (fun q hq => hP q (Finset.mem_union_left _ hq)) hm h
      refine ⟨?_, hw⟩
      change (pullP (renameProgram f P) (e.rename f)).bind (pullI (renameInstr f i)) = _
      rw [hr]; exact hs

/-- An injective renaming on a common domain transports a successful pull. Only the
original program and starting form need domain certificates. -/
theorem pullP_renameOn {D : Set Wire} {f : Wire → Wire} (hf : Set.InjOn f D)
    {P : Program} (hP : ∀ q ∈ wires P, q ∈ D) {e e' : Aff} (he : ∀ q ∈ e.2, q ∈ D)
    (h : pullP P e = some e') :
    pullP (renameProgram f P) (e.rename f) = some (e'.rename f) :=
  (pullP_rename_mem hf P hP he h).1

theorem pullP_rename {f : Wire → Wire} (hf : Function.Injective f) {P : Program} {e e' : Aff}
    (h : pullP P e = some e') :
    pullP (renameProgram f P) (e.rename f) = some (e'.rename f) :=
  pullP_renameOn (D := Set.univ) hf.injOn (by simp) (by simp) h

open Baselines

private theorem pullI_normalize {i : Instr} {e e' : Aff} (h : pullI i e = some e') :
    pullI (normalizeInstr i) e = some e' := by
  cases i with
  | X t => exact h
  | CX c t => exact h
  | CCX a b t =>
    by_cases hab : a = b
    · cases ho : odd t e.2 <;> simp_all [pullI, normalizeInstr]
    · simpa [normalizeInstr, hab] using h
  | measureX t l r => exact h

theorem pullP_normalize {P : Program} {e e' : Aff} (h : pullP P e = some e') :
    pullP (normalizeProgram P) e = some e' := by
  induction P generalizing e' with
  | nil => exact h
  | cons i P ih =>
    change (pullP P e).bind (pullI i) = _ at h
    change (pullP (normalizeProgram P) e).bind (pullI (normalizeInstr i)) = _
    cases hp : pullP P e with
    | none => simp [hp] at h
    | some mid =>
      rw [hp, Option.bind_some] at h
      rw [ih hp, Option.bind_some]
      exact pullI_normalize h

theorem pullP_Gk {P : Program} (hP : wires P ⊆ StairSemanticFinal.callerDomain)
    {e e' : Aff} (he : ∀ q ∈ e.2, q ∈ StairSemanticFinal.callerDomain)
    (h : pullP P e = some e') :
    pullP (HeldAnd.Gk P) (e.rename HeldAnd.Fk) = some (e'.rename HeldAnd.Fk) := by
  rw [HeldAnd.Gk_eq]
  apply pullP_normalize
  apply pullP_renameOn (D := ↑StairSemanticFinal.callerDomain) (P := P) _ _ he h
  · intro a ha b hb hab
    exact HeldAnd.Fk_injOn a ha b hb hab
  · intro q hq
    exact @hP q hq

open Challenge

/-- replace the instruction at `i` by `g` -/
def cutAt (Y : Program) (i : Nat) (g : List Instr) : Program := Y.take i ++ g ++ Y.drop (i + 1)

theorem split_at {Y : Program} {i : Nat} {x : Instr} (h : Y[i]? = some x) : Y = Y.take i ++ x :: Y.drop (i + 1) :=
  HeldAnd.split_at h

theorem take_cutAt {Y : Program} {j i : Nat} {g : List Instr} (hij : i ≤ j) (hj : j < Y.length) :
    (cutAt Y j g).take i = Y.take i := by
  unfold cutAt
  rw [List.append_assoc, List.take_append_of_le_length (by rw [List.length_take]; omega), List.take_take]
  congr 1; omega

theorem getElem?_cutAt {Y : Program} {j i : Nat} {g : List Instr} (hij : i < j) (hj : j < Y.length) :
    (cutAt Y j g)[i]? = Y[i]? := by
  unfold cutAt
  rw [List.append_assoc, List.getElem?_append_left (by rw [List.length_take]; omega), List.getElem?_take_of_lt hij]

private theorem cutAt_cx (Y : Program) (i a t : Nat) :
    cutAt Y i [.CX a t] = OneCtl.patch Y i a t := by simp [cutAt, OneCtl.patch]

/-- A constant-one control can occur on either side of the CCX. The existing patch
relation records the exact slot equality and the list of allowed new instructions. -/
theorem cut1_pat (X Y : Program) (i : Nat) {w a t : Wire} {g : Instr} {N : List Instr}
    (hget : Y[i]? = some g) (hg : OneCtl.oneCtl w a t g) (hc : constOK (Y.take i) w true = true)
    (hN : Instr.CX a t ∈ N) : OneCtl.Pat N (X ++ cutAt Y i [.CX a t]) (X ++ Y) 1 := by
  rw [cutAt_cx]
  apply OneCtl.Pat.app (OneCtl.Pat.refl N X) (n2 := 1)
  obtain ⟨ht, hm, hs⟩ := OneCtl.patch_counts Y i w a t g hget hg
  refine ⟨?_, ?_, OneCtl.patch_wires Y i w a t g hget hg, ht, hm, hs⟩
  · intro s m
    refine ⟨m, ?_⟩
    have hr := OneCtl.one_run (Y.take i) (Y.drop (i + 1)) w a t g hg
      (fun s m => constOK_sound _ _ _ hc m s) s m
    exact hr.trans (congrArg (fun Q => run Q m s) (split_at hget).symm)
  · intro j hj
    rcases OneCtl.patch_mem Y i a t j hj with hj | rfl
    · exact Or.inl hj
    · exact Or.inr hN

/-- A CCX-to-CX replacement saves zero slots, so it cannot satisfy the slot field of
a one-Toffoli `CutV`. This obstruction also holds with any identical left context. -/
theorem cut1_not_CutV (X Y : Program) (i : Nat) {w a t : Wire} {g : Instr}
    (hget : Y[i]? = some g) (hg : OneCtl.oneCtl w a t g) :
    ¬ Absorb.CutV (X ++ cutAt Y i [.CX a t]) (X ++ Y) 1 := by
  intro cut
  have hs := cut.slots
  rw [cutAt_cx, gateSlots_append, gateSlots_append,
    (OneCtl.patch_counts Y i w a t g hget hg).2.2] at hs
  omega

private theorem delete_after (A B : Program) (a b t : Wire)
    (hc : constOK A a false = true ∨ constOK A b false = true) :
    Absorb.CutV (A ++ B) (A ++ .CCX a b t :: B) 1 where
  sim := by
    intro s m
    refine ⟨m, ?_⟩
    rw [run_append, run_append]
    simp only [run]
    rcases hc with hc | hc <;> rw [constOK_sound _ _ _ hc] <;>
      simp [writeBit, Function.update_eq_self]
  cov := by
    intro j hj
    left
    simp only [List.mem_append, List.mem_cons] at hj ⊢
    tauto
  wsub := by
    simp only [OneCtl.wires_app, SymPair.wires_cons']
    exact Finset.union_subset_union (Finset.Subset.refl _) Finset.subset_union_right
  tof := by simp only [toffoliCount_append, OneCtl.tc_cons_ccx]; omega
  mcount := by rw [measurementCount_append, measurementCount_append, OneCtl.mc_cons_ccx]
  slots := by simp only [gateSlots_append, OneCtl.gs_cons, instructionSlots]; omega

theorem cut0_rel (X Y : Program) (i : Nat) (a b t : Wire)
    (hget : Y[i]? = some (.CCX a b t))
    (hc : constOK (Y.take i) a false = true ∨ constOK (Y.take i) b false = true) :
    Absorb.CutV (X ++ cutAt Y i []) (X ++ Y) 1 := by
  apply Absorb.CutV.app (Absorb.CutV.refl X) (n2 := 1)
  have hr := delete_after (Y.take i) (Y.drop (i + 1)) a b t hc
  rw [← split_at hget] at hr
  simpa [cutAt] using hr

/-- Exact Toffoli savings and a lower bound on slot savings. A bundle can mix
slot-preserving patches and slot-saving deletions. -/
structure Savings (P Q : Program) (tofSaved slotsSaved : Nat) : Prop where
  sim : HeldAnd.Sim P Q
  cov : ∀ j ∈ P, j ∈ Q ∨ instructionValid j
  wsub : wires P ⊆ wires Q
  tof : toffoliCount P + tofSaved = toffoliCount Q
  mcount : measurementCount P = measurementCount Q
  slots : gateSlots P + slotsSaved ≤ gateSlots Q

theorem Savings.ofPat {N : List Instr} {P Q : Program} {n : Nat}
    (h : OneCtl.Pat N P Q n) (hv : ∀ j ∈ N, instructionValid j) : Savings P Q n 0 :=
  ⟨h.sim, fun j hj => (h.cov j hj).imp_right (hv j), h.wsub, h.tof, h.mcount, by rw [h.slots]; omega⟩

theorem Savings.ofCutV {P Q : Program} {n : Nat} (h : Absorb.CutV P Q n) : Savings P Q n n :=
  ⟨h.sim, h.cov, h.wsub, h.tof, h.mcount, h.slots⟩

theorem Savings.trans {P R Q : Program} {n m k l : Nat} (h : Savings P R n k) (g : Savings R Q m l) :
    Savings P Q (n + m) (k + l) where
  sim := HeldAnd.Sim.trans h.sim g.sim
  cov := fun j hj => (h.cov j hj).elim (g.cov j) Or.inr
  wsub := h.wsub.trans g.wsub
  tof := by have := h.tof; have := g.tof; omega
  mcount := h.mcount.trans g.mcount
  slots := by have := h.slots; have := g.slots; omega

theorem Savings.app {P Q R S : Program} {n m k l : Nat} (h : Savings P Q n k) (g : Savings R S m l) :
    Savings (P ++ R) (Q ++ S) (n + m) (k + l) where
  sim := HeldAnd.Sim.append h.sim g.sim
  cov := by
    intro j hj
    rcases List.mem_append.mp hj with hj | hj
    · exact (h.cov j hj).imp_left (List.mem_append_left _)
    · exact (g.cov j hj).imp_left (List.mem_append_right _)
  wsub := by rw [OneCtl.wires_app, OneCtl.wires_app]; exact Finset.union_subset_union h.wsub g.wsub
  tof := by have := h.tof; have := g.tof; simp only [toffoliCount_append]; omega
  mcount := by simp only [measurementCount_append, h.mcount, g.mcount]
  slots := by have := h.slots; have := g.slots; simp only [gateSlots_append]; omega

/-- Slot-accurate version of the replacement for direct composition with a deletion. -/
theorem cut_rel (X Y : Program) (i : Nat) (a b t : Wire) (g : Instr)
    (hget : Y[i]? = some (.CCX a b t))
    (hg : (g = .CX a t ∧ constOK (Y.take i) b true = true) ∨ (g = .CX b t ∧ constOK (Y.take i) a true = true))
    (hv : instructionValid g) : Savings (X ++ cutAt Y i [g]) (X ++ Y) 1 0 := by
  rcases hg with ⟨rfl, hc⟩ | ⟨rfl, hc⟩
  · exact Savings.ofPat (cut1_pat X Y i hget (Or.inl rfl) hc (N := [.CX a t]) (by simp)) (by simpa using hv)
  · exact Savings.ofPat (cut1_pat X Y i hget (Or.inr rfl) hc (N := [.CX b t]) (by simp)) (by simpa using hv)

end ECDSAAdd.Entrant.StairPacket.PortalCut

namespace ECDSAAdd.Entrant.StairPacket.PortalCut.RawHalf
open Arithmetic BalancedCircuit MappedCompressed DirectSkywalk Secp256k1 BalancedField

/-- The suffix is passed down the recursion so each carry block is emitted once. -/
def compareOnto (forward : Bool) :
    List Wire → List Wire → List Wire → Wire → Wire → Program → Program
  | [a], [b], _, cin, t, rest => Q6LifetimeResearch.compareLeaf forward a b cin t ++ rest
  | a::a'::as, b::b'::bs, c::cs, cin, t, rest =>
    majority a b cin c ++ compareOnto forward (a'::as) (b'::bs) cs c t (eraseCarry a b cin c ++ rest)
  | _, _, _, _, _, rest => rest

theorem compareOnto_eq (forward : Bool) (as bs cs : List Wire) (cin t : Wire) (rest : Program) :
    compareOnto forward as bs cs cin t rest = Q6LifetimeResearch.compareChain forward as bs cs cin t ++ rest := by
  induction as generalizing bs cs cin rest with
  | nil => rfl
  | cons a as ih =>
    cases as with
    | nil => cases bs with
      | nil => rfl
      | cons b bs => cases bs <;> rfl
    | cons a' as =>
      cases bs with
      | nil => rfl
      | cons b bs =>
        cases bs with
        | nil => rfl
        | cons b' bs =>
          cases cs with
          | nil => rfl
          | cons c cs => simp only [compareOnto, Q6LifetimeResearch.compareChain, ih, List.append_assoc]

def addOnto : List Wire → List Wire → Wire → Wire → Nat → Program → Program
  | x::x'::xs, c::cs, cin, one, k, rest =>
    let bit := decide (k % 2 = 1)
    literalConstStep bit x cin c ++ addOnto (x'::xs) cs c one (k / 2) (literalConstErase bit x cin c one ++ rest)
  | [x], _, cin, _, k, rest => literalConstSum (decide (k % 2 = 1)) x cin ++ rest
  | _, _, _, _, _, rest => rest

theorem addOnto_eq (xs cs : List Wire) (cin one : Wire) (k : Nat) (rest : Program) :
    addOnto xs cs cin one k rest = literalConstAdd xs cs cin one k ++ rest := by
  induction xs generalizing cs cin k rest with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons x' xs =>
      cases cs with
      | nil => rfl
      | cons c cs => simp only [addOnto, literalConstAdd, ih, List.append_assoc]

theorem compare_flat (forward : Bool) (as bs cs : List Wire) (cin t : Wire) :
    Q6LifetimeResearch.compareChain forward as bs cs cin t = compareOnto forward as bs cs cin t [] := by
  rw [compareOnto_eq, List.append_nil]

theorem add_flat (xs cs : List Wire) (cin one : Wire) (k : Nat) :
    literalConstAdd xs cs cin one k = addOnto xs cs cin one k [] := by
  rw [addOnto_eq, List.append_nil]

end ECDSAAdd.Entrant.StairPacket.PortalCut.RawHalf

namespace ECDSAAdd.Entrant.RouteA.Rolling1588
open Arithmetic MappedCompressed DirectSkywalk Secp256k1 BalancedField
  OffsetBorrowedCanonical Rolling1588Lifetime CompressedFieldSupport
open ECDSAAdd.Entrant.Rolling1588
/-- the gates of `rawBasePacket true 84` after the last cell's half window -/
def pktExtraW : Program :=
  [.CX (base 2409) (g 84 4), .measureX (base 2409) [] [.Z (g 84 4)]] ++
    SW.selW (s 84 4) (base 2409) FrontierSW1591.swapBody ++ onPacket 84 rawClose
def swapC : Equiv.Perm Wire := Equiv.swap (packetCarry 84) (g 84 4)
end ECDSAAdd.Entrant.RouteA.Rolling1588

section
open ECDSAAdd ECDSAAdd.Arithmetic ECDSAAdd.Entrant ECDSAAdd.Arithmetic.MappedCompressed
namespace ECDSAAdd.Entrant.StairPacket.WindowFieldCosts
open Arithmetic MappedCompressed Stair44Resources StairConcreteAssembly StairArchiveInactive
open StairArchiveRelease StairArchiveNativeCut StairArchiveTen StairArchiveGates
def gFrb : Wire → Wire :=
  (Equiv.swap FrontierEntry1591Field.work FrontierEntry1591Field.host) ∘ HostOB5.hostSwap ∘ Prefix1590.borrow
def gHook : Wire → Wire := gFrb ∘ tagSwap
def gPkt : Wire → Wire :=
  gHook ∘ (Equiv.swap (base 720) signHost) ∘ rawSwap ∘ (rebinder StairSchedule.exclusiveRoles (StairPhysicalLayout.hosts 87)) ∘
    OB5.sig 511 ∘ shifted (Placement5.pi 84)
def gHalf : Wire → Wire := gPkt ∘ RouteA.Rolling1588.swapC ∘ Equiv.swap (base 719) (base 760)
def gPor : Wire → Wire := gFrb ∘ TailB2.phiSeg87'
def hookW : Program := fieldHook 83 (leave false)
def tagbrW : Program := unpackTag ++ signBracket
def unpackW : Program := checkpointPrimitives.unpack 87

/-! nested renamings of the window pieces (exactly as they occur in `XDf_h31`) -/
def RFrb (P : Program) : Program := StairSchedule.fieldRename (renameProgram Prefix1590.borrow P)
def RHook (P : Program) : Program := RFrb (renameProgram tagSwap P)
def RPkt (P : Program) : Program :=
  RHook (renameProgram (Equiv.swap (base 720) signHost) (renameProgram rawSwap
    (renameProgram (rebinder StairSchedule.exclusiveRoles (StairPhysicalLayout.hosts 87))
      (renameProgram (OB5.sig 511) (renameProgram (shifted (Placement5.pi 84)) P)))))
def RHalf (P : Program) : Program :=
  RPkt (renameProgram RouteA.Rolling1588.swapC (renameProgram (Equiv.swap (base 719) (base 760)) P))
def RPor (P : Program) : Program := RFrb (renameProgram TailB2.phiSeg87' P)
open StairPacket.PortalCut in
def fFrb (e : Aff) : Aff :=
  Aff.rename (Equiv.swap FrontierEntry1591Field.work FrontierEntry1591Field.host)
    (Aff.rename HostOB5.hostSwap (Aff.rename Prefix1590.borrow e))
open StairPacket.PortalCut in
def fHook (e : Aff) : Aff := fFrb (Aff.rename tagSwap e)
open StairPacket.PortalCut in
def fPkt (e : Aff) : Aff :=
  fHook (Aff.rename (Equiv.swap (base 720) signHost) (Aff.rename rawSwap
    (Aff.rename (rebinder StairSchedule.exclusiveRoles (StairPhysicalLayout.hosts 87))
      (Aff.rename (OB5.sig 511) (Aff.rename (shifted (Placement5.pi 84)) e)))))
open StairPacket.PortalCut in
def fHalf (e : Aff) : Aff :=
  fPkt (Aff.rename RouteA.Rolling1588.swapC (Aff.rename (Equiv.swap (base 719) (base 760)) e))
open StairPacket.PortalCut in
def fPor (e : Aff) : Aff := fFrb (Aff.rename TailB2.phiSeg87' e)

theorem groupTailW_eq : groupTailW = renameProgram tagSwap bodyTailW ++ tagbrW := by
  simp only [groupTailW, tagbrW, List.append_assoc]
theorem bodyTailW_eq : bodyTailW =
    renameProgram (Equiv.swap (base 720) signHost) (renameProgram rawSwap
      (StairLoan.rebindMany StairSchedule.exclusiveRoles (StairPhysicalLayout.hosts 87)
        (renameProgram (OB5.sig 511) (renameProgram (shifted (Placement5.pi 84)) RouteA.Rolling1588.pktTailW)))) ++
      hookW := rfl
theorem pktTailW_eq : RouteA.Rolling1588.pktTailW =
    renameProgram RouteA.Rolling1588.swapC (renameProgram (Equiv.swap (base 719) (base 760)) P1Life.halfTailW) ++
      RouteA.Rolling1588.pktExtraW := by
  simp only [RouteA.Rolling1588.pktTailW, RouteA.Rolling1588.pktExtraW, RouteA.Rolling1588.swapC, List.append_assoc]
end ECDSAAdd.Entrant.StairPacket.WindowFieldCosts
end

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic MappedCompressed DirectSkywalk Secp256k1 BalancedField
def halfHead : Program :=
  [.X (base 2409)] ++ (p1Seed (Q6EndpointCell.ports base (base 2409)) ++
      rawAdd (base 760) (Q6EndpointCell.ports base (base 2409)) ++
      OneReuse.newPrepare (Q6EndpointCell.ports base (base 2409)) ++
      rotateRight (BalancedCircuit.rawTarget (Q6EndpointCell.ports base (base 2409))) ++
      fold (base 760) (Q6EndpointCell.ports base (base 2409)) ++
      BalancedCleanup.prepareSign (Q6EndpointCell.ports base (base 2409)).toLayout ++
      BiasedCircuit.flipBias (Q6EndpointCell.ports base (base 2409)) ++
      prepareCompare (Q6EndpointCell.ports base (base 2409)) ++
      exposure (Q6EndpointCell.ports base (base 2409)))
theorem half_split : half (base 760) true base (base 2409) = halfHead ++ halfTailW := by
  simp only [half, forward, halfTailW, halfHead, if_true, List.append_assoc]
end ECDSAAdd.Entrant.P1Life

namespace ECDSAAdd.Entrant.RouteA.Rolling1588
open Arithmetic MappedCompressed DirectSkywalk Secp256k1 BalancedField
  OffsetBorrowedCanonical Rolling1588Lifetime CompressedFieldSupport
open ECDSAAdd.Entrant.Rolling1588
open ECDSAAdd.Entrant.StairPacket.HeldAnd (ren_app)
def pktHeadW : Program :=
  onPacket 84 rawOpen ++ (rawCell true 84 3 ++ rawCell true 84 4 ++ onPacket 84 (rawTransition true 0) ++
      rawCell true 84 4 ++ rawCell true 84 3 ++ onPacket 84 (rawTransition true 1)) ++
      ([.CX (g 84 4) (base 2409), .CX (base 2409) (g 84 4)] ++
        renameProgram (Equiv.swap (packetCarry 84) (g 84 4)) (renameProgram (Equiv.swap (base 719) (base 760))
          P1Life.halfHead))
theorem rawBasePacket_split : rawBasePacket true 84 = pktHeadW ++ pktTailW := by
  have hc : rawCell true 84 4 = rawHalfWindow (P1Life.half (base 760) true base (base 2409)) 84 4 ++
      SW.selW (s 84 4) (base 2409) FrontierSW1591.swapBody := by
    simp only [rawCell, rawCellWith, if_true]
  rw [rawBasePacket, if_pos rfl, pktHeadW]
  simp only [hc, rawHalfWindow, ControlLoan1589.loanWindow, P1Life.half_split, ren_app, pktTailW, List.append_assoc]
end ECDSAAdd.Entrant.RouteA.Rolling1588

section
open ECDSAAdd ECDSAAdd.Arithmetic ECDSAAdd.Entrant ECDSAAdd.Arithmetic.MappedCompressed
namespace ECDSAAdd.Entrant.StairPacket.WindowFieldCosts
open Arithmetic MappedCompressed Stair44Resources StairConcreteAssembly StairArchiveInactive
open StairArchiveRelease StairArchiveNativeCut StairArchiveTen StairArchiveGates
open ECDSAAdd.Entrant.StairPacket.HeldAnd (ren_app)

theorem sten83_suffix : bodyTailW <:+ sten 83 false := by
  have hr : rpk true 84 = renameProgram rawSwap (StairLoan.rebindMany StairSchedule.exclusiveRoles
      (StairPhysicalLayout.hosts 87) (renameProgram (OB5.sig 511) (RouteA.Rolling1588.rawPacket true 84))) := by
    rw [rpk, if_pos (by decide)]
  refine ⟨fieldHook 83 (enter false) ++ sfirst 83 false ++ fieldHook 83 (shift false) ++
    renameProgram (Equiv.swap (base 720) signHost) (renameProgram rawSwap
      (StairLoan.rebindMany StairSchedule.exclusiveRoles (StairPhysicalLayout.hosts 87)
        (renameProgram (OB5.sig 511) (renameProgram (shifted (Placement5.pi 84)) RouteA.Rolling1588.pktHeadW)))), ?_⟩
  have hs : ssecond 83 false = spk true 84 := rfl
  rw [sten, hs, spk, hr, RouteA.Rolling1588.rawPacket, RouteA.Rolling1588.rawBasePacket_split]
  simp only [ren_app, PackCutShape.rebindMany_append, bodyTailW, List.append_assoc]

theorem body_suffix : sten 83 false <:+ group84SignBody true := by
  simp only [group84SignBody, ordered, if_true, Bool.not_true]
  iterate 42 (refine List.IsSuffix.trans ?_ (List.suffix_append _ _))
  exact List.suffix_refl _

theorem group_suffix : groupTailW <:+ group84Sign true := by
  obtain ⟨A, hA⟩ := sten83_suffix
  obtain ⟨B, hB⟩ := body_suffix
  refine ⟨signErase ++ egroup true 1 9 ++ packTag ++ renameProgram tagSwap (B ++ A), ?_⟩
  rw [group84Sign, ← hB, ← hA]
  simp only [ordered, if_true, groupTailW, ren_app, List.append_assoc]
end ECDSAAdd.Entrant.StairPacket.WindowFieldCosts
end



section
open ECDSAAdd ECDSAAdd.Arithmetic ECDSAAdd.Entrant ECDSAAdd.Entrant.StairPacket
namespace ECDSAAdd.Entrant.StairPacket.PortalCut
open ECDSAAdd Arithmetic Challenge Baselines
open ECDSAAdd.Entrant.StairPacket.HeldAnd (Sim Sim.triple)
open ECDSAAdd.Entrant.StairPacket.Absorb (CutV)
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- `CutV` without the slot decrease: CCX -> CX keeps the slot count. -/
structure CutW (P Q : Program) (n : Nat) : Prop where
  sim : Sim P Q
  cov : ∀ j ∈ P, j ∈ Q ∨ instructionValid j
  wsub : wires P ⊆ wires Q
  tof : toffoliCount P + n = toffoliCount Q
  mcount : measurementCount P = measurementCount Q
  slots : gateSlots P ≤ gateSlots Q

theorem CutW.refl (P : Program) : CutW P P 0 :=
  ⟨HeldAnd.Sim.refl P, fun j hj => Or.inl hj, Finset.Subset.refl _, rfl, rfl, le_refl _⟩

theorem CutW.app {A A' B B' : Program} {n1 n2 : Nat} (h1 : CutW A A' n1) (h2 : CutW B B' n2) :
    CutW (A ++ B) (A' ++ B') (n1 + n2) where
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
  mcount := by simp only [measurementCount_append, h1.mcount, h2.mcount]
  slots := by have := h1.slots; have := h2.slots; simp only [gateSlots_append]; omega

theorem CutW.trans {P Q R : Program} {n m : Nat} (h1 : CutW P Q n) (h2 : CutW Q R m) : CutW P R (n + m) where
  sim := HeldAnd.Sim.trans h1.sim h2.sim
  cov := by
    intro j hj
    rcases h1.cov j hj with h | h
    · exact h2.cov j h
    · exact Or.inr h
  wsub := Finset.Subset.trans h1.wsub h2.wsub
  tof := by have := h1.tof; have := h2.tof; omega
  mcount := h1.mcount.trans h2.mcount
  slots := le_trans h1.slots h2.slots

theorem CutW.cast {P Q : Program} {n m : Nat} (h : CutW P Q n) (e : n = m) : CutW P Q m := e ▸ h

theorem lt_of_get {Y : Program} {i : Nat} {x : Instr} (h : Y[i]? = some x) : i < Y.length := by
  by_contra hc; rw [List.getElem?_eq_none (by omega)] at h; exact absurd h (by simp)

theorem map_cutAt (f : Instr → Instr) (Y : Program) (i : Nat) (g : List Instr) :
    (cutAt Y i g).map f = cutAt (Y.map f) i (g.map f) := by
  simp only [cutAt, List.map_append, List.map_take, List.map_drop]

theorem length_cutAt1 {Y : Program} {i : Nat} {g : Instr} (hi : i < Y.length) : (cutAt Y i [g]).length = Y.length := by
  simp only [cutAt, List.length_append, List.length_take, List.length_drop, List.length_singleton]; omega

/-- a constant-1 control: `CCX a b t -> CX a t` after the window `W ++ Y.take i` -/
theorem cutW_cx (W Y : Program) (i : Nat) (a b t : Wire)
    (hget : Y[i]? = some (.CCX a b t)) (hv : a ≠ t)
    (hc : constOK (W ++ Y.take i) b true = true) :
    CutW (W ++ cutAt Y i [.CX a t]) (W ++ Y) 1 := by
  have hY := split_at hget
  have hcut : cutAt Y i [.CX a t] = Y.take i ++ .CX a t :: Y.drop (i + 1) := by simp [cutAt]
  have eN : W ++ cutAt Y i [.CX a t] = (W ++ Y.take i) ++ .CX a t :: Y.drop (i + 1) := by
    rw [hcut, List.append_assoc]
  have eO : W ++ Y = (W ++ Y.take i) ++ .CCX a b t :: Y.drop (i + 1) := by
    conv_lhs => rw [hY]
    rw [List.append_assoc]
  rw [eN, eO]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s m
    refine ⟨m, ?_⟩
    rw [run_append (W ++ Y.take i), run_append (W ++ Y.take i)]
    simp only [run, constOK_sound _ _ _ hc, Bool.and_true]
  · intro j hj
    rcases List.mem_append.mp hj with h | h
    · exact Or.inl (List.mem_append_left _ h)
    · rcases List.mem_cons.mp h with h | h
      · subst h; exact Or.inr hv
      · exact Or.inl (List.mem_append_right _ (List.mem_cons_of_mem _ h))
  · intro q hq
    simp only [wires_append, wires, Finset.mem_union, Instr.wires, Finset.mem_insert, Finset.mem_singleton] at hq ⊢
    tauto
  · simp [toffoliCount_append, toffoliCount]; omega
  · simp [measurementCount_append, measurementCount]
  · simp [gateSlots_append, gateSlots, instructionSlots]

/-- a constant-0 control: delete `CCX a b t` after the window `W ++ Y.take i` -/
theorem cutW_del (W Y : Program) (i : Nat) (a b t : Wire)
    (hget : Y[i]? = some (.CCX a b t))
    (hc : constOK (W ++ Y.take i) a false = true) :
    CutW (W ++ cutAt Y i []) (W ++ Y) 1 := by
  have hY := split_at hget
  have eN : W ++ cutAt Y i [] = (W ++ Y.take i) ++ Y.drop (i + 1) := by
    simp [cutAt, List.append_assoc]
  have eO : W ++ Y = (W ++ Y.take i) ++ .CCX a b t :: Y.drop (i + 1) := by
    conv_lhs => rw [hY]
    rw [List.append_assoc]
  rw [eN, eO]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s m
    refine ⟨m, ?_⟩
    rw [run_append (W ++ Y.take i), run_append (W ++ Y.take i)]
    simp only [run, measurementCount, Nat.add_zero, constOK_sound _ _ _ hc, Bool.false_and, Bool.xor_false, writeBit, Function.update_eq_self]
  · intro j hj
    rcases List.mem_append.mp hj with h | h
    · exact Or.inl (List.mem_append_left _ h)
    · exact Or.inl (List.mem_append_right _ (List.mem_cons_of_mem _ h))
  · intro q hq
    simp only [wires_append, wires, Finset.mem_union] at hq ⊢
    tauto
  · simp [toffoliCount_append, toffoliCount]; omega
  · simp [measurementCount_append, measurementCount]
  · simp [gateSlots_append, gateSlots, instructionSlots]

end ECDSAAdd.Entrant.StairPacket.PortalCut
end

section
namespace ECDSAAdd.Entrant.StairPacket.PortalCut
open ECDSAAdd Arithmetic Challenge Baselines MappedCompressed Secp256k1 BalancedField DirectSkywalk OB5
open StairConcreteAssembly Stair44Resources StairHostsSchedule Stair44Outer
open ECDSAAdd.Entrant ECDSAAdd.Entrant.StairPacket
open ECDSAAdd.Entrant.StairPacket.WindowParityCaller
open ECDSAAdd.Entrant.StairPacket.HeldAnd (Go Gk Gt Go_app Gk_app ren_app fr_app Sim Sim.triple)
open ECDSAAdd.Entrant.StairPacket.OneCtl (mrg)
open ECDSAAdd.Entrant.StairPacket.SignLoanCore (YDfB_Sign)
open ECDSAAdd.Entrant.StairPacket.SignLoanCore_h31
open ECDSAAdd.Entrant.StairPacket.W2A_Peephole
open ECDSAAdd.Entrant.StairPacket.W2A_Cert
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

def portalRaw : Program := TailB3.dropCtl 440 (Shadow20.MixedFredCut425.portalC 425)
def coreRest : Program := ([TailB3.dropCtl 440 (Shadow20.MixedFredCut425.enter15EC Shadow20.MixedWindow425.e4),
    Shadow15End.routed15E Shadow20.MixedWindow425.e4 0 1, Shadow15End.routed15E Shadow20.MixedWindow425.e4 1 14] ++
    Shadow20.MergeCut_h31.newF45_h31 ++
    [ArchiveE5_h31.archiveLoadE5 true, Shadow10End_h31.routedE5 1 9]).flatten

theorem coreFHead_split : coreFHeadOC_h31 = portalRaw ++ coreRest := by
  simp only [coreFHeadOC_h31, coreRest, portalRaw, List.cons_append, List.flatten_cons]

/-- the division portal piece without its four constant-control Toffolis (raw names) -/
def portalCut : Program :=
  cutAt (cutAt (cutAt (cutAt portalRaw 442 []) 331 [.CX 1590 1591]) 330 [.CX 1589 1590]) 183 [.CX 1591 1592]

def coreFHeadOC_P4 : Program := portalCut ++ coreRest

def XDf_P4 : Program :=
  StairSchedule.fieldRename (StairLoan.rebindMany StairSchedule.exclusiveRoles (hostPlan.firstPacket true)
      (JointOdd1588.placedFirstPacketOdd WindowCallerCosts.oddFirstHalf true)) ++
    (StairSchedule.fieldRename FourScratchWindow.clearProgram ++
      StairSchedule.fieldRename (renameProgram Prefix1590.borrow (WindowFieldCosts.group84Sign true ++
        (checkpointPrimitives.unpack 87 ++ renameProgram TailB2.phiSeg87' coreFHeadOC_P4))))

/-- placement of a portal-level piece -/
def PhiP (P : Program) : Program :=
  Gk (StairSchedule.fieldRename (renameProgram Prefix1590.borrow (renameProgram TailB2.phiSeg87' P)))

theorem PhiP_append (A B : Program) : PhiP (A ++ B) = PhiP A ++ PhiP B := by
  simp only [PhiP, Gk_app, fr_app, ren_app]

theorem PhiP_take (P : Program) (i : Nat) : PhiP (P.take i) = (PhiP P).take i := by
  simp only [PhiP, HeldAnd.Gk_eq, StairSchedule.fieldRename, StairSchedule.parityRename, renameProgram,
    normalizeProgram, List.map_take]

theorem PhiP_drop (P : Program) (i : Nat) : PhiP (P.drop i) = (PhiP P).drop i := by
  simp only [PhiP, HeldAnd.Gk_eq, StairSchedule.fieldRename, StairSchedule.parityRename, renameProgram,
    normalizeProgram, List.map_drop]

theorem PhiP_length (P : Program) : (PhiP P).length = P.length := by
  simp only [PhiP, HeldAnd.Gk_eq, StairSchedule.fieldRename, StairSchedule.parityRename, renameProgram,
    normalizeProgram, List.length_map]

theorem PhiP_cutAt (P : Program) (i : Nat) (g : List Instr) : PhiP (cutAt P i g) = cutAt (PhiP P) i (PhiP g) := by
  simp only [cutAt, PhiP_append, PhiP_take, PhiP_drop]

theorem PhiP_get {P : Program} {i : Nat} {x : Instr} (h : P[i]? = some x) {y : Instr} (hy : PhiP [x] = [y]) :
    (PhiP P)[i]? = some y := by
  have hP := split_at h
  have hl := lt_of_get h
  rw [hP, PhiP_append, show x :: P.drop (i + 1) = [x] ++ P.drop (i + 1) from rfl, PhiP_append, hy,
    List.getElem?_append_right (by rw [PhiP_length, List.length_take]; omega)]
  rw [PhiP_length, List.length_take, show i - min i P.length = 0 by omega]
  rfl

/-- the window before the portal piece: the last cell's tail, the sign bracket, `unpack 87` -/
def Wp : Program :=
  Gk (StairSchedule.fieldRename (renameProgram Prefix1590.borrow WindowFieldCosts.groupTailW)) ++
    Gk (StairSchedule.fieldRename (renameProgram Prefix1590.borrow (checkpointPrimitives.unpack 87)))

theorem portalRaw_len : portalRaw.length = 621 := by decide +kernel
theorem g442 : portalRaw[442]? = some (.CCX 872 1589 1590) := by decide +kernel
theorem g331 : portalRaw[331]? = some (.CCX 1590 873 1591) := by decide +kernel
theorem g330 : portalRaw[330]? = some (.CCX 1589 872 1590) := by decide +kernel
theorem g183 : portalRaw[183]? = some (.CCX 1591 528 1592) := by decide +kernel
theorem p442 : PhiP [.CCX 872 1589 1590] = [.CCX 5403 5061 5066] := by decide +kernel
theorem p331 : PhiP [.CCX 1590 873 1591] = [.CCX 5066 5404 5071] := by decide +kernel
theorem p330 : PhiP [.CCX 1589 872 1590] = [.CCX 5061 5403 5066] := by decide +kernel
theorem p183 : PhiP [.CCX 1591 528 1592] = [.CCX 5071 4627 5076] := by decide +kernel
theorem q331 : PhiP [.CX 1590 1591] = [.CX 5066 5071] := by decide +kernel
theorem q330 : PhiP [.CX 1589 1590] = [.CX 5061 5066] := by decide +kernel
theorem q183 : PhiP [.CX 1591 1592] = [.CX 5071 5076] := by decide +kernel


end ECDSAAdd.Entrant.StairPacket.PortalCut
end

section
open ECDSAAdd ECDSAAdd.Arithmetic ECDSAAdd.Entrant ECDSAAdd.Entrant.StairPacket
namespace ECDSAAdd.Entrant.StairPacket.PortalCut
open ECDSAAdd Arithmetic Challenge Baselines MappedCompressed Secp256k1 BalancedField DirectSkywalk
open StairConcreteAssembly Stair44Resources StairHostsSchedule Stair44Outer
open ECDSAAdd.Entrant.StairPacket.HeldAnd (Go Gk Gt Go_app Gk_app ren_app fr_app)
open ECDSAAdd.Entrant.StairPacket.SignLoanCore_h31
open ECDSAAdd.Entrant.StairPacket.W2A_Peephole
open ECDSAAdd.Entrant.StairPacket.W2A_Cert
open ECDSAAdd.Entrant.StairPacket.WindowFieldCosts (RFrb RHook RPkt RHalf RPor fFrb fHook fPkt fHalf fPor hookW tagbrW unpackW)
open ECDSAAdd.Entrant.StairPacket.PortalCut.RawHalf (compare_flat add_flat)
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.all false
set_option linter.constructorNameAsVariable false

/-! ### Raw certificates (strict pulls, checked by the kernel on unplaced pieces) -/

theorem quad_results {P : Program} {a b c d a' b' c' d' : Aff}
    (h : pullSM P.reverse [a, b, c, d] = some [a', b', c', d']) :
    pullP P a = some a' ∧ pullP P b = some b' ∧ pullP P c = some c' ∧ pullP P d = some d' := by
  rw [pullSM_rev] at h
  cases ha : pullP P a <;> cases hb : pullP P b <;> cases hc : pullP P c <;> cases hd : pullP P d <;>
    simp_all [List.mapM_cons]

set_option maxHeartbeats 0 in
theorem rp183 : pullP (portalRaw.take 183) (false, [528]) = some (true, [528]) := by
  rw [← pullS_rev]; decide +kernel
set_option maxHeartbeats 0 in
theorem rp330 : pullP (portalRaw.take 330) (false, [872]) = some (true, [528, 873, 527, 527, 1615, 872]) := by
  rw [← pullS_rev]; decide +kernel
set_option maxHeartbeats 0 in
theorem rp331 : pullP (portalRaw.take 331) (false, [873]) = some (true, [528, 873, 528, 528, 1615, 873]) := by
  rw [← pullS_rev]; decide +kernel
set_option maxHeartbeats 0 in
theorem rp442 : pullP (portalRaw.take 442) (false, [872]) = some (false, [528, 873, 527, 527, 1615, 872]) := by
  rw [← pullS_rev]; decide +kernel

set_option maxHeartbeats 0 in
theorem ru : pullSM unpackW.reverse
    [(true, [528]), (true, [528, 1561, 2425, 2425, 1765, 1560]), (true, [528, 1561, 528, 528, 1765, 1561]),
      (false, [528, 1561, 2425, 2425, 1765, 1560])] =
    some [(true, [528]), (true, [1560, 528, 1561, 2425, 2425, 1560]), (true, [528, 1561, 528, 528, 1561]),
      (false, [1560, 528, 1561, 2425, 2425, 1560])] := by decide +kernel

set_option maxHeartbeats 0 in
theorem rt : pullSM tagbrW.reverse
    [(true, [528]), (true, [1560, 528, 1561, 2425, 2425, 1560]), (true, [528, 1561, 528, 528, 1561]),
      (false, [1560, 528, 1561, 2425, 2425, 1560])] =
    some [(true, [528]), (true, [1560, 528, 1561, 2425, 2425, 1560]), (true, [528, 1561, 528, 528, 1561]),
      (false, [1560, 528, 1561, 2425, 2425, 1560])] := by decide +kernel

set_option maxHeartbeats 0 in
theorem rk : pullSM hookW.reverse
    [(true, [528]), (true, [1560, 528, 1561, 2425, 2425, 1560]), (true, [528, 1561, 528, 528, 1561]),
      (false, [1560, 528, 1561, 2425, 2425, 1560])] =
    some [(true, [528]), (true, [1560, 528, 1561, 2425, 2425, 1560]), (true, [528, 1561, 528, 528, 1561]),
      (false, [1560, 528, 1561, 2425, 2425, 1560])] := by decide +kernel

set_option maxHeartbeats 0 in
theorem rx : pullSM RouteA.Rolling1588.pktExtraW.reverse
    [(true, [528]), (true, [734, 528, 780, 2425, 2425, 734]), (true, [528, 780, 528, 528, 780]),
      (false, [734, 528, 780, 2425, 2425, 734])] =
    some [(true, [528]), (true, [734, 528, 780, 734]), (true, [528, 780, 528, 528, 780]),
      (false, [734, 528, 780, 734])] := by decide +kernel

set_option maxHeartbeats 0 in
theorem rh : pullSM P1Life.halfTailW.reverse
    [(true, [528]), (true, [734, 528, 780, 734]), (true, [528, 780, 528, 528, 780]),
      (false, [734, 528, 780, 734])] =
    some [(true, []), (true, []), (true, []), (false, [])] := by
  simp only [P1Life.halfTailW, P1Life.compare, P1Life.shortConstAdd, compare_flat, add_flat]
  decide +kernel

/-! ### Transport through the renamings (programs stay symbolic) -/

theorem tFrb {P : Program} {e e' : Aff} (h : pullP P e = some e') : pullP (RFrb P) (fFrb e) = some (fFrb e') :=
  pullP_rename (Equiv.injective _) (pullP_rename HostOB5.hostSwap_injective (pullP_rename (Equiv.injective _) h))
theorem tHook {P : Program} {e e' : Aff} (h : pullP P e = some e') : pullP (RHook P) (fHook e) = some (fHook e') :=
  tFrb (pullP_rename (Equiv.injective _) h)
theorem tPkt {P : Program} {e e' : Aff} (h : pullP P e = some e') : pullP (RPkt P) (fPkt e) = some (fPkt e') :=
  tHook (pullP_rename (Equiv.injective _) (pullP_rename (Equiv.injective _) (pullP_rename (Equiv.injective _)
    (pullP_rename (OB5.sig_injective 511 (by decide)) (pullP_rename (Equiv.injective _) h)))))
theorem tHalf {P : Program} {e e' : Aff} (h : pullP P e = some e') : pullP (RHalf P) (fHalf e) = some (fHalf e') :=
  tPkt (pullP_rename (Equiv.injective _) (pullP_rename (Equiv.injective _) h))
theorem tPor {P : Program} {e e' : Aff} (hP : ∀ q ∈ wires P, q ∈ {q | q ∈ TailB2.coreDomList'})
    (he : ∀ q ∈ e.2, q ∈ {q | q ∈ TailB2.coreDomList'}) (h : pullP P e = some e') :
    pullP (RPor P) (fPor e) = some (fPor e') :=
  tFrb (pullP_renameOn (fun a ha b hb eq => TailB2.phiSeg87'_inj a ha b hb eq) hP he h)

theorem portal_dom (i : Nat) : ∀ q ∈ wires (portalRaw.take i), q ∈ {q | q ∈ TailB2.coreDomList'} := by
  intro q hq
  have h1 : wires (portalRaw.take i) ⊆ wires portalRaw := TailB3.wires_sublist (List.take_sublist i portalRaw)
  have h2 : wires portalRaw ⊆ wires TailB3_h31.core450FY_h31 := by
    intro x hx
    rw [core450FY_h31_splitOC, coreFHead_split]
    simp only [wires_append, Finset.mem_union]
    exact Or.inl (Or.inl hx)
  exact List.mem_toFinset.mp (TailB3_h31.core450Y_h31_scope.1 (h2 (h1 hq)))

/-- the kernel-level window before placement: last cell tail .. `unpack 87` .. portal prefix -/
def K (i : Nat) : Program :=
  StairSchedule.fieldRename (renameProgram Prefix1590.borrow (WindowFieldCosts.groupTailW ++
    (checkpointPrimitives.unpack 87 ++ renameProgram TailB2.phiSeg87' (portalRaw.take i))))

theorem K_split (i : Nat) : K i =
    RHalf P1Life.halfTailW ++ (RPkt RouteA.Rolling1588.pktExtraW ++
      (RHook hookW ++ (RFrb tagbrW ++ (RFrb unpackW ++ RPor (portalRaw.take i))))) := by
  simp only [K, WindowFieldCosts.groupTailW_eq, WindowFieldCosts.bodyTailW_eq, WindowFieldCosts.pktTailW_eq,
    StairArchiveInactive.hosts_eq, fr_app, ren_app, List.append_assoc, RHalf, RPkt, RHook, RFrb, RPor, unpackW]

theorem chainK {i : Nat} {w : Wire} {c : Bool} {Fo Ui Uo Pi Ho : Aff}
    (hp : pullP (portalRaw.take i) (false, [w]) = some Fo)
    (hu : pullP unpackW Ui = some Uo) (ht : pullP tagbrW Uo = some Uo) (hk : pullP hookW Uo = some Uo)
    (hx : pullP RouteA.Rolling1588.pktExtraW Pi = some Ho) (hh : pullP P1Life.halfTailW Ho = some (c, []))
    (hw : w ∈ TailB2.coreDomList')
    (m1 : fPor Fo = fFrb Ui) (m2 : fFrb Uo = fHook Uo) (m3 : fHook Uo = fPkt Pi) (m4 : fPkt Ho = fHalf Ho) :
    pullP (K i) (fPor (false, [w])) = some (c, []) := by
  have t6 := tPor (portal_dom i) (by simpa using hw) hp
  rw [m1] at t6
  have t5 := tFrb hu
  have t4 := tFrb ht
  have t3 : pullP (RHook hookW) (fFrb Uo) = some (fPkt Pi) := by
    rw [m2, ← m3]; exact tHook hk
  have t2 : pullP (RPkt RouteA.Rolling1588.pktExtraW) (fPkt Pi) = some (fHalf Ho) := by
    rw [← m4]; exact tPkt hx
  have t1 : pullP (RHalf P1Life.halfTailW) (fHalf Ho) = some (c, []) := tHalf hh
  rw [K_split]
  exact pullP_append_of (pullP_append_of (pullP_append_of (pullP_append_of (pullP_append_of t6 t5) t4) t3) t2) t1

/-! ### Concrete chains for the four hits -/

theorem m1a : fPor (true, [528]) = fFrb (true, [528]) := by decide +kernel
theorem m1b : fPor (true, [528, 873, 527, 527, 1615, 872]) = fFrb (true, [528, 1561, 2425, 2425, 1765, 1560]) := by
  decide +kernel
theorem m1c : fPor (true, [528, 873, 528, 528, 1615, 873]) = fFrb (true, [528, 1561, 528, 528, 1765, 1561]) := by
  decide +kernel
theorem m1d : fPor (false, [528, 873, 527, 527, 1615, 872]) = fFrb (false, [528, 1561, 2425, 2425, 1765, 1560]) := by
  decide +kernel
theorem m2a (b : Bool) : fFrb (b, [528]) = fHook (b, [528]) := by cases b <;> decide +kernel
theorem m2b (b : Bool) : fFrb (b, [1560, 528, 1561, 2425, 2425, 1560]) = fHook (b, [1560, 528, 1561, 2425, 2425, 1560]) := by
  cases b <;> decide +kernel
theorem m2c (b : Bool) : fFrb (b, [528, 1561, 528, 528, 1561]) = fHook (b, [528, 1561, 528, 528, 1561]) := by
  cases b <;> decide +kernel
theorem m3a (b : Bool) : fHook (b, [528]) = fPkt (b, [528]) := by cases b <;> decide +kernel
theorem m3b (b : Bool) : fHook (b, [1560, 528, 1561, 2425, 2425, 1560]) = fPkt (b, [734, 528, 780, 2425, 2425, 734]) := by
  cases b <;> decide +kernel
theorem m3c (b : Bool) : fHook (b, [528, 1561, 528, 528, 1561]) = fPkt (b, [528, 780, 528, 528, 780]) := by
  cases b <;> decide +kernel
theorem m4a (b : Bool) : fPkt (b, [528]) = fHalf (b, [528]) := by cases b <;> decide +kernel
theorem m4b (b : Bool) : fPkt (b, [734, 528, 780, 734]) = fHalf (b, [734, 528, 780, 734]) := by
  cases b <;> decide +kernel
theorem m4c (b : Bool) : fPkt (b, [528, 780, 528, 528, 780]) = fHalf (b, [528, 780, 528, 528, 780]) := by
  cases b <;> decide +kernel

theorem s528 : fPor (false, [528]) = (false, [528]) := by decide +kernel
theorem s872 : fPor (false, [872]) = (false, [1560]) := by decide +kernel
theorem s873 : fPor (false, [873]) = (false, [1561]) := by decide +kernel

theorem k183 : pullP (K 183) (false, [528]) = some (true, []) := by
  rw [← s528]
  exact chainK rp183 (quad_results ru).1 (quad_results rt).1 (quad_results rk).1 (quad_results rx).1
    (quad_results rh).1 (by decide +kernel) m1a (m2a true) (m3a true) (m4a true)
theorem k330 : pullP (K 330) (false, [1560]) = some (true, []) := by
  rw [← s872]
  exact chainK rp330 (quad_results ru).2.1 (quad_results rt).2.1 (quad_results rk).2.1 (quad_results rx).2.1
    (quad_results rh).2.1 (by decide +kernel) m1b (m2b true) (m3b true) (m4b true)
theorem k331 : pullP (K 331) (false, [1561]) = some (true, []) := by
  rw [← s873]
  exact chainK rp331 (quad_results ru).2.2.1 (quad_results rt).2.2.1 (quad_results rk).2.2.1
    (quad_results rx).2.2.1 (quad_results rh).2.2.1 (by decide +kernel) m1c (m2c true) (m3c true) (m4c true)
theorem k442 : pullP (K 442) (false, [1560]) = some (false, []) := by
  rw [← s872]
  exact chainK rp442 (quad_results ru).2.2.2 (quad_results rt).2.2.2 (quad_results rk).2.2.2
    (quad_results rx).2.2.2 (quad_results rh).2.2.2 (by decide +kernel) m1d (m2b false) (m3b false) (m4b false)

/-! ### Placement -/

theorem XDf_caller : wires XDf_h31 ⊆ StairSemanticFinal.callerDomain := by
  intro q hq
  apply divSitesSign_h31
  simp only [divisionSign_h31, divBeforeSign_h31, entryFieldHostedCutNCSign_h31, PREd_W2A_split, Ad_W2A,
    wires_append, Finset.mem_union, hq, true_or, or_true]

theorem ren_sub (f : Wire → Wire) {X Y : Program} (h : X.Sublist Y) :
    (renameProgram f X).Sublist (renameProgram f Y) := h.map _

theorem fr_sub {X Y : Program} (h : X.Sublist Y) :
    (StairSchedule.fieldRename X).Sublist (StairSchedule.fieldRename Y) :=
  ren_sub _ (ren_sub _ h)

theorem K_sub (i : Nat) : wires (K i) ⊆ wires XDf_h31 := by
  obtain ⟨G0, hG0⟩ := WindowFieldCosts.group_suffix
  have h1 : (WindowFieldCosts.groupTailW ++
      (checkpointPrimitives.unpack 87 ++ renameProgram TailB2.phiSeg87' (portalRaw.take i))).Sublist
      (WindowFieldCosts.group84Sign true ++
        (checkpointPrimitives.unpack 87 ++ renameProgram TailB2.phiSeg87' coreFHeadOC_h31)) := by
    rw [← hG0, coreFHead_split]
    exact List.Sublist.append (List.sublist_append_right _ _) (List.Sublist.append (List.Sublist.refl _)
      (ren_sub _ ((List.take_sublist i portalRaw).trans (List.sublist_append_left _ _))))
  have hs : (K i).Sublist XDf_h31 := by
    unfold K
    rw [XDf_h31]
    exact (fr_sub (ren_sub _ h1)).trans ((List.sublist_append_right _ _).trans (List.sublist_append_right _ _))
  exact TailB3.wires_sublist hs

theorem Wp_take (i : Nat) : Wp ++ (PhiP portalRaw).take i = Gk (K i) := by
  rw [← PhiP_take]
  simp only [Wp, PhiP, K, fr_app, ren_app, Gk_app, List.append_assoc]

theorem placed {i : Nat} {kw w' : Wire} {c : Bool}
    (h : pullP (K i) (false, [kw]) = some (c, []))
    (hlo : 16 ≤ kw) (hhi : kw < 2330) (hw : HeldAnd.Fk kw = w') :
    constOK (Wp ++ (PhiP portalRaw).take i) w' c = true := by
  rw [Wp_take]
  apply constOK_of_empty
  have hG := pullP_Gk ((K_sub i).trans XDf_caller)
    (by intro q hq; simp only [List.mem_singleton] at hq; subst hq; exact SwapPair.caller_of_range hlo hhi) h
  simpa only [Aff.rename, List.map_cons, List.map_nil, hw] using hG

theorem c442 : constOK (Wp ++ (PhiP portalRaw).take 442) 5403 false = true :=
  placed k442 (by norm_num) (by norm_num) (by decide +kernel)
theorem c331 : constOK (Wp ++ (PhiP portalRaw).take 331) 5404 true = true :=
  placed k331 (by norm_num) (by norm_num) (by decide +kernel)
theorem c330 : constOK (Wp ++ (PhiP portalRaw).take 330) 5403 true = true :=
  placed k330 (by norm_num) (by norm_num) (by decide +kernel)
theorem c183 : constOK (Wp ++ (PhiP portalRaw).take 183) 4627 true = true :=
  placed k183 (by norm_num) (by norm_num) (by decide +kernel)

end ECDSAAdd.Entrant.StairPacket.PortalCut
end

section
namespace ECDSAAdd.Entrant.StairPacket.PortalCut
open ECDSAAdd Arithmetic Challenge Baselines MappedCompressed Secp256k1 BalancedField DirectSkywalk OB5
open StairConcreteAssembly Stair44Resources StairHostsSchedule Stair44Outer
open ECDSAAdd.Entrant ECDSAAdd.Entrant.StairPacket
open ECDSAAdd.Entrant.StairPacket.WindowParityCaller
open ECDSAAdd.Entrant.StairPacket.HeldAnd (Go Gk Gt Go_app Gk_app ren_app fr_app Sim Sim.triple)
open ECDSAAdd.Entrant.StairPacket.OneCtl (mrg)
open ECDSAAdd.Entrant.StairPacket.SignLoanCore (YDfB_Sign)
open ECDSAAdd.Entrant.StairPacket.SignLoanCore_h31
open ECDSAAdd.Entrant.StairPacket.W2A_Peephole
open ECDSAAdd.Entrant.StairPacket.W2A_Cert
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem portal_cut : CutW (Wp ++ PhiP portalCut) (Wp ++ PhiP portalRaw) 4 := by
  have hl : (PhiP portalRaw).length = 621 := by rw [PhiP_length, portalRaw_len]
  let Y := PhiP portalRaw
  let Y1 := cutAt Y 442 []
  let Y2 := cutAt Y1 331 [.CX 5066 5071]
  let Y3 := cutAt Y2 330 [.CX 5061 5066]
  let Y4 := cutAt Y3 183 [.CX 5071 5076]
  have hY : Y.length = 621 := hl
  have l1 : Y1.length = 620 := by
    simp only [Y1, cutAt, List.length_append, List.length_take, List.length_drop, List.length_nil, hY]
    omega
  have l2 : Y2.length = 620 := by rw [length_cutAt1 (by omega), l1]
  have l3 : Y3.length = 620 := by rw [length_cutAt1 (by omega), l2]
  have e : PhiP portalCut = Y4 := by
    simp only [portalCut, PhiP_cutAt, q331, q330, q183, Y4, Y3, Y2, Y1, Y]
    rfl
  rw [e]
  have r1 : CutW (Wp ++ Y1) (Wp ++ Y) 1 := cutW_del Wp Y 442 5403 5061 5066 (PhiP_get g442 p442) c442
  have r2 : CutW (Wp ++ Y2) (Wp ++ Y1) 1 := by
    refine cutW_cx Wp Y1 331 5066 5404 5071 ?_ (by decide) ?_
    · rw [getElem?_cutAt (by omega) (by omega)]; exact PhiP_get g331 p331
    · rw [take_cutAt (by omega) (by omega)]; exact c331
  have r3 : CutW (Wp ++ Y3) (Wp ++ Y2) 1 := by
    refine cutW_cx Wp Y2 330 5061 5403 5066 ?_ (by decide) ?_
    · rw [getElem?_cutAt (by omega) (by omega), getElem?_cutAt (by omega) (by omega)]; exact PhiP_get g330 p330
    · rw [take_cutAt (by omega) (by omega), take_cutAt (by omega) (by omega)]; exact c330
  have r4 : CutW (Wp ++ Y4) (Wp ++ Y3) 1 := by
    refine cutW_cx Wp Y3 183 5071 4627 5076 ?_ (by decide) ?_
    · rw [getElem?_cutAt (by omega) (by omega), getElem?_cutAt (by omega) (by omega),
        getElem?_cutAt (by omega) (by omega)]; exact PhiP_get g183 p183
    · rw [take_cutAt (by omega) (by omega), take_cutAt (by omega) (by omega), take_cutAt (by omega) (by omega)]
      exact c183
  exact (((r4.trans r3).trans r2).trans r1).cast rfl

end ECDSAAdd.Entrant.StairPacket.PortalCut
end

section
namespace ECDSAAdd.Entrant.StairPacket.PortalCut
open ECDSAAdd Arithmetic Challenge Baselines MappedCompressed Secp256k1 BalancedField DirectSkywalk OB5
open StairConcreteAssembly Stair44Resources StairHostsSchedule Stair44Outer
open ECDSAAdd.Entrant ECDSAAdd.Entrant.StairPacket
open ECDSAAdd.Entrant.StairPacket.WindowParityCaller
open ECDSAAdd.Entrant.StairPacket.HeldAnd (Go Gk Gt Go_app Gk_app ren_app fr_app Sim Sim.triple)
open ECDSAAdd.Entrant.StairPacket.OneCtl (mrg)
open ECDSAAdd.Entrant.StairPacket.SignLoanCore (YDfB_Sign)
open ECDSAAdd.Entrant.StairPacket.SignLoanCore_h31
open ECDSAAdd.Entrant.StairPacket.W2A_Peephole
open ECDSAAdd.Entrant.StairPacket.W2A_Cert
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem XDf_cut : CutW (Gk XDf_P4) (Gk XDf_h31) 4 := by
  obtain ⟨G0, hG0⟩ := WindowFieldCosts.group_suffix
  have eO : Gk XDf_h31 =
      (Gk (StairSchedule.fieldRename (StairLoan.rebindMany StairSchedule.exclusiveRoles (hostPlan.firstPacket true)
        (JointOdd1588.placedFirstPacketOdd WindowCallerCosts.oddFirstHalf true))) ++
       (Gk (StairSchedule.fieldRename FourScratchWindow.clearProgram) ++
        Gk (StairSchedule.fieldRename (renameProgram Prefix1590.borrow G0)))) ++
      ((Wp ++ PhiP portalRaw) ++ PhiP coreRest) := by
    rw [XDf_h31, ← hG0, coreFHead_split]
    simp only [Wp, PhiP, fr_app, ren_app, Gk_app, List.append_assoc]
  have eN : Gk XDf_P4 =
      (Gk (StairSchedule.fieldRename (StairLoan.rebindMany StairSchedule.exclusiveRoles (hostPlan.firstPacket true)
        (JointOdd1588.placedFirstPacketOdd WindowCallerCosts.oddFirstHalf true))) ++
       (Gk (StairSchedule.fieldRename FourScratchWindow.clearProgram) ++
        Gk (StairSchedule.fieldRename (renameProgram Prefix1590.borrow G0)))) ++
      ((Wp ++ PhiP portalCut) ++ PhiP coreRest) := by
    rw [XDf_P4, ← hG0, coreFHeadOC_P4]
    simp only [Wp, PhiP, fr_app, ren_app, Gk_app, List.append_assoc]
  rw [eO, eN]
  exact ((CutW.refl _).app (portal_cut.app (CutW.refl _))).cast rfl

def W1_P4 (C : Point) (cx cy : Fp) : Program :=
  Gt (HeldAnd.encA C) ++ Go (HeldAnd.preG cx cy) ++
    (Gk XDf_P4 ++ (mrg (KDp_h31.take 2429) 81 RKD_h31 ++ (SDa_h31 ++ Gk YDfB_Sign))) ++
    HeldAnd.Gd.take 1921

def entryP4 : Challenge.Entry := fun C => match C with
  | .zero => []
  | @WeierstrassCurve.Affine.Point.some _ _ _ cx cy hc =>
      W1_P4 (.some hc) cx cy ++ (HeldAnd.M1 ++ (W2_Final cx ++ (HeldAnd.M2 ++ Z2_Final (.some hc) cx cy)))

theorem entryP4_cut {cx cy : Fp} (hc : curve.toAffine.Nonsingular cx cy) :
    CutW (entryP4 (.some hc)) (entryW2A (.some hc)) 4 := by
  have r := CutW.refl
  have h1 : CutW (W1_P4 (.some hc) cx cy) (W1_Final (.some hc) cx cy) 4 :=
    ((((r _).app (r _)).app (XDf_cut.app (r _))).app (r _)).cast rfl
  exact (h1.app (r _)).cast rfl

def boundsP4 : Challenge.Bounds := ⟨2003735, 1444874, 1542, 72900000⟩

theorem certificateP4 : Challenge.Certificate entryP4 boundsP4 where
  correct C b R := by
    cases C with
    | zero => exact certificateW2A.correct .zero b R
    | @some cx cy hc => exact Sim.triple (entryP4_cut hc).sim (certificateW2A.correct _ b R)
  physical C i hi := by
    cases C with
    | zero => simp [entryP4] at hi
    | @some cx cy hc =>
      rcases (entryP4_cut hc).cov i hi with h | h
      · exact certificateW2A.physical _ i h
      · exact h
  toffoli_le C := by
    cases C with
    | zero => change toffoliCount [] ≤ _; unfold toffoliCount; exact Nat.zero_le _
    | @some cx cy hc =>
      have h1 := (entryP4_cut hc).tof
      have h2 := certificateW2A.toffoli_le (.some hc)
      simp only [boundsW2A] at h2
      show toffoliCount (entryP4 (.some hc)) ≤ 2003735
      omega
  measurements_le C := by
    cases C with
    | zero => change measurementCount [] ≤ _; unfold measurementCount; exact Nat.zero_le _
    | @some cx cy hc =>
      rw [(entryP4_cut hc).mcount]
      exact certificateW2A.measurements_le (.some hc)
  qubits_le C := by
    cases C with
    | zero => exact certificateW2A.qubits_le .zero
    | @some cx cy hc =>
      have h2 := certificateW2A.qubits_le (.some hc)
      exact le_trans (Finset.card_le_card (Finset.union_subset_union (Finset.Subset.refl _) (entryP4_cut hc).wsub)) h2
  gateSlots_le C := by
    cases C with
    | zero => exact certificateW2A.gateSlots_le .zero
    | @some cx cy hc =>
      exact le_trans (entryP4_cut hc).slots (certificateW2A.gateSlots_le (.some hc))

end ECDSAAdd.Entrant.StairPacket.PortalCut
end

-- ===== MERGED Main =====

namespace ECDSAAdd.Entrant

def entry : Challenge.Entry := StairPacket.PortalCut.entryP4
def bounds : Challenge.Bounds := StairPacket.PortalCut.boundsP4
theorem certificate : Challenge.Certificate entry bounds := StairPacket.PortalCut.certificateP4

end ECDSAAdd.Entrant
