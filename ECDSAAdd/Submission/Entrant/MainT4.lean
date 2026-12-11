import ECDSAAdd.Challenge.Contract
import ECDSAAdd.Framework.Semantics
import ECDSAAdd.Framework.WireRename
import ECDSAAdd.Framework.WireRenamePool
import ECDSAAdd.Submission.Entrant.MainW3
import ECDSAAdd.Submission.Entrant.MainT4A
/-!
`MainT4` continues `MainT4A` (from `KnownRel2` on: the relational known-bit interpreter and the Toom-4 square).
-/
set_option linter.constructorNameAsVariable false


namespace ECDSAAdd.Entrant.KnownRel2
open ECDSAAdd Arithmetic Challenge KnownBitWindowSplice
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! A two-wire relational known-bit interpreter. It tracks one dependent wire `A` relative to a reference wire
`B`: `A` is unknown, a constant, or equal to `B xor b`. The reference wire itself is never assumed known; any
write to it that is not a plain flip forgets the relation. A Toffoli whose two controls are exactly `A` and `B`
is rewritten when the relation holds: `A = B` turns it into `CX A t`, and `A = not B` drops it. -/

inductive RV where
  | unk : RV
  | cst (b : Bool) : RV
  | rel (b : Bool) : RV
deriving DecidableEq, Repr

def Sound2 (A B : Wire) : RV → State → Prop
  | .unk, _ => True
  | .cst b, s => s.basis A = b
  | .rel b, s => s.basis A = (s.basis B ^^ b)

def flipRV : RV → RV
  | .unk => .unk
  | .cst b => .cst (!b)
  | .rel b => .rel (!b)

def flipRef : RV → RV
  | .rel b => .rel (!b)
  | e => e

def dropRel : RV → RV
  | .rel _ => .unk
  | e => e

def addRef : RV → RV
  | .unk => .unk
  | .cst b => .rel b
  | .rel b => .cst b

def next2 (A B : Wire) (e : RV) : Instr → RV
  | .X t => if t = A then flipRV e else if t = B then flipRef e else e
  | .CX c t =>
    if t = A then (if c = B then addRef e else .unk)
    else if t = B then dropRel e else e
  | .CCX _ _ t => if t = A then .unk else if t = B then dropRel e else e
  | .measureX t _ _ => if t = A then .cst false else if t = B then dropRel e else e

theorem next2_sound (A B : Wire) (hAB : A ≠ B) (e : RV) (i : Instr) (s : State) (m : List Bool)
    (h : Sound2 A B e s) : Sound2 A B (next2 A B e i) (run [i] m s) := by
  have hBA : B ≠ A := fun h' => hAB h'.symm
  cases i with
  | X t =>
    simp only [next2]
    by_cases htA : t = A
    · subst htA
      cases e <;> simp_all [Sound2, flipRV, run, writeBit, Function.update_apply, hBA]
    · by_cases htB : t = B
      · subst htB
        cases e <;> simp_all [Sound2, flipRef, run, writeBit, Function.update_apply, htA, Ne.symm htA]
      · cases e <;> simp_all [Sound2, run, writeBit, Function.update_apply, Ne.symm htA, Ne.symm htB]
  | CX c t =>
    simp only [next2]
    by_cases htA : t = A
    · subst htA
      by_cases hcB : c = B
      · subst hcB
        cases e with
        | unk => simp [addRef, Sound2]
        | cst b =>
          simp only [Sound2] at h
          simp only [Sound2, addRef, run, writeBit, Function.update_self, Function.update_of_ne hBA, h,
            eq_self, ite_true]
          cases b <;> cases (s.basis c) <;> rfl
        | rel b =>
          simp only [Sound2] at h
          simp only [Sound2, addRef, run, writeBit, Function.update_self, h, eq_self, ite_true]
          cases b <;> cases (s.basis c) <;> rfl
      · simp [hcB, Sound2]
    · by_cases htB : t = B
      · subst htB
        cases e <;> simp_all [Sound2, dropRel, run, writeBit, Function.update_apply, htA, Ne.symm htA]
      · cases e <;> simp_all [Sound2, run, writeBit, Function.update_apply, Ne.symm htA, Ne.symm htB]
  | CCX a b t =>
    simp only [next2]
    by_cases htA : t = A
    · simp [htA, Sound2]
    · by_cases htB : t = B
      · subst htB
        cases e <;> simp_all [Sound2, dropRel, run, writeBit, Function.update_apply, htA, Ne.symm htA]
      · cases e <;> simp_all [Sound2, run, writeBit, Function.update_apply, Ne.symm htA, Ne.symm htB]
  | measureX t c0 c1 =>
    simp only [next2]
    by_cases htA : t = A
    · subst htA
      simp [Sound2, run, measureAndCorrect, writeBit, Function.update_apply]
    · by_cases htB : t = B
      · subst htB
        cases e <;> simp_all [Sound2, dropRel, run, measureAndCorrect, writeBit, Function.update_apply, htA,
          Ne.symm htA]
      · cases e <;> simp_all [Sound2, run, measureAndCorrect, writeBit, Function.update_apply, Ne.symm htA,
          Ne.symm htB]

def isPair (A B c d : Wire) : Bool := (c == A && d == B) || (c == B && d == A)

def rewrite2 (A B : Wire) (e : RV) : Instr → Program
  | .CCX c d t =>
    if isPair A B c d then
      match e with
      | .rel false => [.CX A t]
      | .rel true => []
      | _ => [.CCX c d t]
    else [.CCX c d t]
  | i => [i]

theorem rewrite2_measurements (A B : Wire) (e : RV) (i : Instr) :
    measurementCount (rewrite2 A B e i) = measurementCount [i] := by
  cases i with
  | CCX c d t =>
    simp only [rewrite2]
    split_ifs
    · cases e with
      | unk => rfl
      | cst b => rfl
      | rel b => cases b <;> rfl
    · rfl
  | X _ | CX _ _ | measureX _ _ _ => rfl

theorem rewrite2_slots (A B : Wire) (e : RV) (i : Instr) :
    Challenge.gateSlots (rewrite2 A B e i) ≤ Challenge.gateSlots [i] := by
  cases i with
  | CCX c d t =>
    simp only [rewrite2]
    split_ifs
    · cases e with
      | unk => exact Nat.le_refl _
      | cst b => exact Nat.le_refl _
      | rel b => cases b <;> simp [Challenge.gateSlots, Challenge.instructionSlots]
    · exact Nat.le_refl _
  | X _ | CX _ _ | measureX _ _ _ => exact Nat.le_refl _

theorem rewrite2_support (A B : Wire) (e : RV) (i : Instr) :
    wires (rewrite2 A B e i) ⊆ wires [i] := by
  cases i with
  | CCX c d t =>
    simp only [rewrite2]
    split_ifs with hp
    · cases e with
      | unk => exact Finset.Subset.refl _
      | cst b => exact Finset.Subset.refl _
      | rel b =>
        cases b
        · intro q hq
          simp only [isPair, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hp
          simp only [wires, Instr.wires, Finset.union_empty, Finset.mem_insert, Finset.mem_singleton] at hq ⊢
          rcases hp with ⟨hc, hd⟩ | ⟨hc, hd⟩ <;> rcases hq with hq | hq <;> subst hq <;> simp [hc, hd]
        · simp [wires]
    · exact Finset.Subset.refl _
  | X _ | CX _ _ | measureX _ _ _ => exact Finset.Subset.refl _

theorem rewrite2_physical (A B : Wire) (e : RV) (i : Instr) (h : GatePhysical [i]) :
    GatePhysical (rewrite2 A B e i) := by
  cases i with
  | CCX c d t =>
    simp only [rewrite2]
    split_ifs with hp
    · cases e with
      | unk => exact h
      | cst b => exact h
      | rel b =>
        cases b
        · have hi := h (.CCX c d t) (by simp)
          simp only [RecordedQuantum.PhysicalInstr, ProperGate] at hi
          simp only [isPair, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hp
          intro j hj
          simp only [List.mem_singleton] at hj
          subst hj
          simp only [RecordedQuantum.PhysicalInstr, ProperGate]
          rcases hp with ⟨hc, _⟩ | ⟨_, hd⟩
          · rw [← hc]; exact hi.1
          · rw [← hd]; exact hi.2
        · intro j hj; simp at hj
    · exact h
  | X _ | CX _ _ | measureX _ _ _ => exact h

theorem rewrite2_run (A B : Wire) (e : RV) (i : Instr) (s : State) (m : List Bool)
    (h : Sound2 A B e s) : run (rewrite2 A B e i) m s = run [i] m s := by
  cases i with
  | CCX c d t =>
    simp only [rewrite2]
    split_ifs with hp
    · cases e with
      | unk => rfl
      | cst b => rfl
      | rel b =>
        simp only [Sound2] at h
        simp only [isPair, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hp
        cases b
        · simp only [Bool.xor_false] at h
          have hcd : (s.basis c && s.basis d) = s.basis A := by
            rcases hp with ⟨hc, hd⟩ | ⟨hc, hd⟩ <;> rw [hc, hd, h] <;> cases s.basis B <;> rfl
          simp only [run, hcd]
        · have hcd : (s.basis c && s.basis d) = false := by
            rcases hp with ⟨hc, hd⟩ | ⟨hc, hd⟩ <;> rw [hc, hd, h] <;> cases s.basis B <;> rfl
          simp only [run, hcd, Bool.xor_false, writeBit, Function.update_eq_self]
    · rfl
  | X _ | CX _ _ | measureX _ _ _ => rfl

def compile2 (A B : Wire) : RV → Program → Program
  | _, [] => []
  | e, i :: p => rewrite2 A B e i ++ compile2 A B (next2 A B e i) p

def saved2I (A B : Wire) (e : RV) : Instr → Nat
  | .CCX c d _ =>
    if isPair A B c d then
      match e with
      | .rel _ => 1
      | _ => 0
    else 0
  | _ => 0

private theorem saved2I_eq (A B : Wire) (e : RV) (i : Instr) :
    toffoliCount (rewrite2 A B e i) + saved2I A B e i = toffoliCount [i] := by
  cases i with
  | CCX c d t =>
    simp only [rewrite2, saved2I]
    split_ifs
    · cases e with
      | unk => rfl
      | cst b => rfl
      | rel b => cases b <;> rfl
    · rfl
  | X _ | CX _ _ | measureX _ _ _ => rfl

private def forceRV {α : Type} : RV → (RV → α) → α
  | .unk, k => k .unk
  | .cst false, k => k (.cst false)
  | .cst true, k => k (.cst true)
  | .rel false, k => k (.rel false)
  | .rel true, k => k (.rel true)

private theorem forceRV_eq {α : Type} (x : RV) (k : RV → α) : forceRV x k = k x := by
  cases x with
  | unk => rfl
  | cst b => cases b <;> rfl
  | rel b => cases b <;> rfl

def scan2Aux (A B : Wire) : RV → Nat → Program → RV × Nat
  | e, acc, [] => (e, acc)
  | e, acc, i :: p =>
    forceRV (next2 A B e i) fun e' =>
      match saved2I A B e i with
      | 0 => scan2Aux A B e' acc p
      | s => scan2Aux A B e' (acc + s) p

def scan2 (A B : Wire) (e : RV) (p : Program) : RV × Nat :=
  scan2Aux A B e 0 p

private theorem scan2Aux_cons (A B : Wire) (e : RV) (acc : Nat) (i : Instr) (p : Program) :
    scan2Aux A B e acc (i :: p) = scan2Aux A B (next2 A B e i) (acc + saved2I A B e i) p := by
  simp only [scan2Aux, forceRV_eq]
  cases saved2I A B e i with
  | zero => simp
  | succ n => rfl

private theorem scan2Aux_shift (A B : Wire) (e : RV) (acc : Nat) (p : Program) :
    scan2Aux A B e acc p = ((scan2Aux A B e 0 p).1, acc + (scan2Aux A B e 0 p).2) := by
  induction p generalizing e acc with
  | nil => simp [scan2Aux]
  | cons i p ih =>
    rw [scan2Aux_cons, scan2Aux_cons]
    rw [ih (next2 A B e i) (acc + saved2I A B e i)]
    rw [ih (next2 A B e i) (0 + saved2I A B e i)]
    simp only [Nat.zero_add, Nat.add_assoc]

private theorem scan2_cons (A B : Wire) (e : RV) (i : Instr) (p : Program) :
    scan2 A B e (i :: p) =
      ((scan2 A B (next2 A B e i) p).1, saved2I A B e i + (scan2 A B (next2 A B e i) p).2) := by
  unfold scan2
  rw [scan2Aux_cons, Nat.zero_add]
  exact scan2Aux_shift A B (next2 A B e i) (saved2I A B e i) p

theorem compile2_measurements (A B : Wire) (e : RV) (p : Program) :
    measurementCount (compile2 A B e p) = measurementCount p := by
  induction p generalizing e with
  | nil => rfl
  | cons i p ih =>
    simp only [compile2, measurementCount_append, rewrite2_measurements, ih]
    exact (measurementCount_append [i] p).symm

theorem compile2_toffoli (A B : Wire) (e : RV) (p : Program) :
    toffoliCount (compile2 A B e p) + (scan2 A B e p).2 = toffoliCount p := by
  induction p generalizing e with
  | nil => rfl
  | cons i p ih =>
    have h1 := ih (next2 A B e i)
    have h2 := saved2I_eq A B e i
    have h3 : toffoliCount (i :: p) = toffoliCount [i] + toffoliCount p := toffoliCount_append [i] p
    rw [compile2, toffoliCount_append, scan2_cons, h3]
    dsimp only
    omega

theorem compile2_slots (A B : Wire) (e : RV) (p : Program) :
    gateSlots (compile2 A B e p) ≤ gateSlots p := by
  induction p generalizing e with
  | nil => exact Nat.le_refl _
  | cons i p ih =>
    have h1 := ih (next2 A B e i)
    have h2 := rewrite2_slots A B e i
    have h3 : gateSlots (i :: p) = gateSlots [i] + gateSlots p := gateSlots_append [i] p
    rw [compile2, gateSlots_append, h3]
    omega

theorem compile2_support (A B : Wire) (e : RV) (p : Program) :
    wires (compile2 A B e p) ⊆ wires p := by
  induction p generalizing e with
  | nil => exact Finset.Subset.refl _
  | cons i p ih =>
    change wires (rewrite2 A B e i ++ compile2 A B (next2 A B e i) p) ⊆ wires ([i] ++ p)
    rw [wires_append, wires_append]
    exact Finset.union_subset_union (rewrite2_support A B e i) (ih _)

theorem compile2_physical (A B : Wire) (e : RV) (p : Program) (h : GatePhysical p) :
    GatePhysical (compile2 A B e p) := by
  induction p generalizing e with
  | nil => exact h
  | cons i p ih =>
    rw [compile2, gatePhysical_append]
    refine ⟨rewrite2_physical A B e i (fun j hj => ?_), ih _ (fun j hj => h j (List.mem_cons_of_mem i hj))⟩
    obtain rfl := List.mem_singleton.mp hj
    exact h _ (by simp)

theorem compile2_run_sound (A B : Wire) (hAB : A ≠ B) (e : RV) (p : Program)
    (s : State) (m : List Bool) (h : Sound2 A B e s) :
    run (compile2 A B e p) m s = run p m s ∧ Sound2 A B (scan2 A B e p).1 (run p m s) := by
  induction p generalizing e s m with
  | nil => exact ⟨rfl, h⟩
  | cons i p ih =>
    have hrw := rewrite2_run A B e i s (m.take (measurementCount [i])) h
    have hns := next2_sound A B hAB e i s (m.take (measurementCount [i])) h
    have hrec := ih (next2 A B e i) (run [i] (m.take (measurementCount [i])) s)
      (m.drop (measurementCount [i])) hns
    constructor
    · change run (rewrite2 A B e i ++ compile2 A B (next2 A B e i) p) m s = run ([i] ++ p) m s
      rw [run_append, run_append, rewrite2_measurements, hrw]
      exact hrec.1
    · change Sound2 A B (scan2 A B e (i :: p)).1 (run ([i] ++ p) m s)
      rw [scan2_cons, run_append]
      exact hrec.2

structure Ref2 (A B : Wire) (eIn eOut : RV) (old new : Program) (saved : Nat) : Prop where
  sameRun : ∀ tape s, Sound2 A B eIn s → run new tape s = run old tape s
  postSound : ∀ tape s, Sound2 A B eIn s → Sound2 A B eOut (run old tape s)
  sameM : measurementCount new = measurementCount old
  saveT : toffoliCount new + saved = toffoliCount old
  slots : gateSlots new ≤ gateSlots old
  support : wires new ⊆ wires old
  physical : GatePhysical old → GatePhysical new

theorem Ref2.of_scan (A B : Wire) (hAB : A ≠ B) (eIn eOut : RV) (p : Program) (saved : Nat)
    (h : scan2 A B eIn p = (eOut, saved)) :
    Ref2 A B eIn eOut p (compile2 A B eIn p) saved where
  sameRun m s hs := (compile2_run_sound A B hAB eIn p s m hs).1
  postSound m s hs := by
    have h2 := (compile2_run_sound A B hAB eIn p s m hs).2
    rw [h] at h2
    exact h2
  sameM := compile2_measurements A B eIn p
  saveT := by
    have ht := compile2_toffoli A B eIn p
    rw [h] at ht
    exact ht
  slots := compile2_slots A B eIn p
  support := compile2_support A B eIn p
  physical := compile2_physical A B eIn p

theorem Ref2.keep_of_scan (A B : Wire) (hAB : A ≠ B) (eIn eOut : RV) (p : Program) (s0 : Nat)
    (h : scan2 A B eIn p = (eOut, s0)) :
    Ref2 A B eIn eOut p p 0 where
  sameRun _ _ _ := rfl
  postSound m s hs := by
    have h2 := (compile2_run_sound A B hAB eIn p s m hs).2
    rw [h] at h2
    exact h2
  sameM := rfl
  saveT := by omega
  slots := le_rfl
  support := Finset.Subset.refl _
  physical := id

theorem Ref2.append {A B : Wire} {e0 e1 e2 : RV} {p q u v : Program} {a b : Nat}
    (h1 : Ref2 A B e0 e1 p q a) (h2 : Ref2 A B e1 e2 u v b) :
    Ref2 A B e0 e2 (p ++ u) (q ++ v) (a + b) where
  sameRun m s hs := by
    rw [run_append, run_append, h1.sameM, h1.sameRun _ s hs]
    exact h2.sameRun _ _ (h1.postSound _ s hs)
  postSound m s hs := by
    rw [run_append]
    exact h2.postSound _ _ (h1.postSound _ s hs)
  sameM := by simp only [measurementCount_append, h1.sameM, h2.sameM]
  saveT := by
    simp only [toffoliCount_append]
    have ha := h1.saveT
    have hb := h2.saveT
    omega
  slots := by
    simp only [gateSlots_append]
    exact Nat.add_le_add h1.slots h2.slots
  support := by
    simp only [wires_append]
    exact Finset.union_subset_union h1.support h2.support
  physical hp := by
    rw [gatePhysical_append] at hp ⊢
    exact ⟨h1.physical hp.1, h2.physical hp.2⟩

theorem Ref2.to_refinement {A B : Wire} {eOut : RV} {p q : Program} {saved : Nat}
    (h : Ref2 A B .unk eOut p q saved) : Refinement p q saved :=
  ⟨fun m s => h.sameRun m s trivial, h.sameM, h.saveT, h.slots, h.support, h.physical⟩

end ECDSAAdd.Entrant.KnownRel2

section
namespace ECDSAAdd.Entrant.W4_Toom4_Square

open ECDSAAdd ECDSAAdd.Arithmetic ECDSAAdd.Secp256k1
open ECDSAAdd.Entrant.KnownBitWindowSplice ECDSAAdd.Entrant.KnownBitCompilerResearch
set_option maxRecDepth 100000
set_option maxHeartbeats 15000000

private abbrev exactParts := coreO24_Toom4_parts


private structure ForwardWindows where
  before : Program
  first : Program
  between : Program
  second : Program
  third : Program
  after : Program

private structure ReverseWindow where
  before : Program
  pair : Program
  after : Program

private def forwardWindows (y3_0 : Wire) (L : LeafRegs) (pool : Pool) :
    ForwardWindows :=
  let r0Hi := L.r0Hi; let r6Hi := L.r6Hi
  -- Op01: r2 = (r1 - r2) >> 1
  let (r2, p1) := grow L.r2 2 pool
  let (p01, _, p2) := rsubKBC L.r1 r2 p1
  let (r2, p3) := rshiftRelease r2 1 p2
  -- Op02: r1 = r1 - r2
  let (p02, _, p4) := subKBC r2 L.r1 none none p3
  let (r1, p5) := shrinkTop L.r1 1 p4
  -- Op03: r4 = (r3 - r4) >> 2
  let (r4, p6) := grow L.r4 1 p5
  let (p03, _, p7) := rsubKBC L.r3 r4 p6
  let (r4, p8) := rshiftRelease r4 2 p7
  -- Op04: r3 = r3 - (r4 << 1)
  let (p04, _, p9) := subKBC r4 L.r3.tail none none p8
  let (r3, p10) := shrinkTop L.r3 1 p9
  -- Op05: r1 = r1 - r6
  let (z1, p11) := alloc1 p10
  let (p05, _, p12) := subKBC (y3_0 :: z1 :: r6Hi) r1 none none p11
  let p13 := release1 z1 p12
  -- Op06: r3 = r3 - (r6 << 6)
  let (z1b, p14) := alloc1 p13
  let (p06, _, p15) := subKBC (y3_0 :: z1b :: r6Hi) (r3.drop 6) none none p14
  let p16 := release1 z1b p15
  let (r3, p17) := shrinkTop r3 1 p16
  -- Op07: r3 = r3 - r1
  let (p07, _, p18) := subKBC r1 r3 none none p17
  -- Op08: r1 = r1 - r0
  let (w1, z1c, z2c, p19) := alloc3 p18
  let (p08b, _, p20) := subKBC (w1 :: z1c :: z2c :: r0Hi) r1 none none p19
  let p08 := [.X w1] ++ p08b ++ [.X w1]
  let p21 := release [w1, z1c, z2c] p20
  -- Op09: r3 = r3 // 3
  let (p09, _, p22) := exactDiv3KBC r3 p21
  let (r3, p23) := shrinkTop r3 1 p22
  -- Op10: r3 = (r3 - r1) >> 2
  let (p10g, _, p24) := subKBC r1 r3 none none p23
  let (r3, p25) := rshiftRelease r3 2 p24
  let (r3, p26) := shrinkTop r3 1 p25
  -- Op11: r1 = r1 - r3
  let (p11g, _, p27) := subKBC r3 r1 none none p26
  let (r1, p28) := shrinkTop r1 1 p27
  -- Op12: r5 = (r5 - r6) >> 1
  let (z1d, p29) := alloc1 p28
  let (p12g, _, p30) := subKBC (y3_0 :: z1d :: r6Hi) L.r5 none none p29
  let p31 := release1 z1d p30
  let (r5, p32) := rshiftRelease L.r5 1 p31
  -- Op13: r5 = r5 - (r3 << 1)
  let (p13g, _, p33) := subKBC r3 (r5.drop 1) none none p32
  -- Op14: r5 = r5 - (r1 << 3)
  let (p14g, _, p34) := subKBC r1 (r5.drop 3) none none p33
  -- Op15: r5 = r5 - (r0 << 5)
  let (w1b, z1e, z2e, p35) := alloc3 p34
  let (p15b, _, p36) := subKBC (w1b :: z1e :: z2e :: r0Hi) (r5.drop 5) none none p35
  let p15g := [.X w1b] ++ p15b ++ [.X w1b]
  let p37 := release [w1b, z1e, z2e] p36
  let (r5, p38) := shrinkTop r5 1 p37
  -- Op16: r4 = r4 + r5
  let (r4, p39) := grow r4 1 p38
  let (p16g, _, p40) := addKBC r5 r4 none none p39
  -- Op17: r5 = (r5 << 1) - r4
  let (r5, p41) := lshiftAlloc r5 1 p40
  let (p17g, _, p42) := subKBC r4 r5 none none p41
  -- Op18: r5 = r5 // 15 (signed) + zero top 4 sign-extended bits
  let (p18a, _, p43) := exactDiv15KBC r5 p42
  let r5_130 := (r5.drop 130).headD 0
  let p18g := p18a ++ fanOut r5_130 (slice r5 131 135)
  let (r5, p44) := shrinkTop r5 4 p43
  -- Op19: r4 = r4 - (r2 << 3)
  let (p19g, _, p45) := subKBC r2 (r4.drop 3) none none p44
  let (r4, p46) := shrinkTop r4 1 p45
  -- Op20: r4 = r4 // 9
  let (p20g, _, p47) := exactDiv9KBC r4 p46
  let (r4, p48) := shrinkTop r4 4 p47
  -- Op21: r2 = r2 - r4
  let (p21g, _, p49) := subKBC r4 r2 none none p48
  let (_, p50) := shrinkTop r2 1 p49
  -- Op22: r4 = (r4 + r5) >> 1 (c1 even => release low 2 bits + top 1 bit)
  let (r4, p51) := grow r4 1 p50
  let (p22g, _, p52) := addKBC r5 r4 none none p51
  let (r4, p53) := rshiftRelease r4 2 p52
  let (r4, p54) := shrinkTop r4 1 p53
  -- Op23: r5 = c1 - r5 = c5 (even => release low 1 bit + top 2 bits)
  let (z0, p55) := alloc1 p54
  let (p23g, _, _) := rsubKBC (z0 :: r4) r5 p55
  ⟨p01 ++ p02 ++ p03 ++ p04 ++ p05 ++ p06, p07 ++ p08, p09 ++ p10g ++ p11g ++ p12g ++ p13g, p14g ++ p15g, p16g ++ p17g, p18g ++ p19g ++ p20g ++ p21g ++ p22g ++ p23g⟩

private def reverseWindowBlocks (y3_0 : Wire) (I : InterpRegs) (K : InterpKept) (pool : Pool) :
    ReverseWindow :=
  let r0Hi := I.r0Hi; let r6Hi := I.r6Hi
  let r4 := I.c1Hi; let r1 := I.c2; let r2 := I.c3; let r3 := I.c4; let r5 := I.c5Hi
  -- Op23 rev
  let (r5, p1) := grow r5 2 pool
  let (r5, p2) := lshiftAlloc r5 1 p1
  let (z0, p3) := alloc1 p2
  let (p23g, p4) := rsubKBCRev (z0 :: r4) r5 K.k23 p3
  let p5 := release1 z0 p4
  -- Op22 rev
  let (r4, p6) := grow r4 1 p5
  let (r4, p7) := lshiftAlloc r4 2 p6
  let (p22g, p8) := addKBCRev r5 r4 K.k22 none none p7
  let (r4, p9) := shrinkTop r4 1 p8
  -- Op21 rev
  let (r2, p10) := grow r2 1 p9
  let (p21g, p11) := subKBCRev r4 r2 K.k21 none none p10
  -- Op20 rev
  let (r4, p12) := grow r4 4 p11
  let (p20g, p13) := exactMul9KBC r4 K.k20 p12
  -- Op19 rev
  let (r4, p14) := grow r4 1 p13
  let (p19g, p15) := subKBCRev r2 (r4.drop 3) K.k19 none none p14
  -- Op18 rev
  let (r5, p16) := grow r5 4 p15
  let r5_130 := (r5.drop 130).headD 0
  let p18a := fanOut r5_130 (slice r5 131 135)
  let (p18b, p17) := exactMul15KBC r5 K.k18 p16
  -- Op17 rev
  let (p17g, p18) := subKBCRev r4 r5 K.k17 none none p17
  let (r5, p19) := rshiftRelease r5 1 p18
  -- Op16 rev
  let (p16g, p20) := addKBCRev r5 r4 K.k16 none none p19
  let (r4, p21) := shrinkTop r4 1 p20
  -- Op15 rev
  let (r5, p22) := grow r5 1 p21
  let (w1, z1, z2, p23p) := alloc3 p22
  let (p15b, p24) := subKBCRev (w1 :: z1 :: z2 :: r0Hi) (r5.drop 5) K.k15 none none p23p
  let p15g := [.X w1] ++ p15b ++ [.X w1]
  let p25 := release [w1, z1, z2] p24
  -- Op14, Op13, Op12 rev
  let (p14g, p26) := subKBCRev r1 (r5.drop 3) K.k14 none none p25
  let (p13g, p27) := subKBCRev r3 (r5.drop 1) K.k13 none none p26
  let (r5, p28) := lshiftAlloc r5 1 p27
  let (z1b, p29) := alloc1 p28
  let (p12g, p30) := subKBCRev (y3_0 :: z1b :: r6Hi) r5 K.k12 none none p29
  let p31 := release1 z1b p30
  -- Op11, Op10, Op09 rev
  let (r1, p32) := grow r1 1 p31
  let (p11g, p33) := subKBCRev r3 r1 K.k11 none none p32
  let (r3, p34) := grow r3 1 p33
  let (r3, p35) := lshiftAlloc r3 2 p34
  let (p10g, p36) := subKBCRev r1 r3 K.k10 none none p35
  let (r3, p37) := grow r3 1 p36
  let (p09g, p38) := exactMul3KBC r3 K.k09 p37
  -- Op08, Op07, Op06, Op05 rev
  let (w1b, z1c, z2c, p39) := alloc3 p38
  let (p08b, p40) := subKBCRev (w1b :: z1c :: z2c :: r0Hi) r1 K.k08 none none p39
  let p08g := [.X w1b] ++ p08b ++ [.X w1b]
  let p41 := release [w1b, z1c, z2c] p40
  let (p07g, p42) := subKBCRev r1 r3 K.k07 none none p41
  let (r3, p43) := grow r3 1 p42
  let (z1d, p44) := alloc1 p43
  let (p06g, p45) := subKBCRev (y3_0 :: z1d :: r6Hi) (r3.drop 6) K.k06 none none p44
  let p46 := release1 z1d p45
  let (z1e, p47) := alloc1 p46
  let (p05g, p48) := subKBCRev (y3_0 :: z1e :: r6Hi) r1 K.k05 none none p47
  let p49 := release1 z1e p48
  -- Op04, Op03, Op02, Op01 rev
  let (r3, p50) := grow r3 1 p49
  let (p04g, p51) := subKBCRev r4 r3.tail K.k04 none none p50
  let (r4, p52) := lshiftAlloc r4 2 p51
  let (p03g, p53) := rsubKBCRev r3 r4 K.k03 p52
  let (_, p54) := shrinkTop r4 1 p53
  let (r1, p55) := grow r1 1 p54
  let (p02g, p56) := subKBCRev r2 r1 K.k02 none none p55
  let (r2, p57) := lshiftAlloc r2 1 p56
  let (p01g, _) := rsubKBCRev r1 r2 K.k01 p57
  ⟨p23g ++ p22g ++ p21g ++ p20g ++ p19g ++ p18a ++ p18b ++ p17g ++ p16g ++ p15g ++ p14g ++ p13g ++ p12g, p11g ++ p10g, p09g ++ p08g ++ p07g ++ p06g ++ p05g ++ p04g ++ p03g ++ p02g ++ p01g⟩

private def ForwardWindows.original (f : ForwardWindows) : Program :=
  f.before ++ f.first ++ f.between ++ f.second ++ f.third ++ f.after

private def ReverseWindow.original (r : ReverseWindow) : Program :=
  r.before ++ r.pair ++ r.after

private theorem fwdWindows_shape (y : Wire) (L : LeafRegs) (pool : Pool) :
    (toom4InterpFwd y L pool).1 = (forwardWindows y L pool).original := by
  simp only [toom4InterpFwd, forwardWindows, ForwardWindows.original, List.append_assoc]

private theorem revWindow_shape (y : Wire) (I : InterpRegs) (K : InterpKept) (pool : Pool) :
    (toom4InterpRev y I K pool).1 = (reverseWindowBlocks y I K pool).original := by
  simp only [toom4InterpRev, reverseWindowBlocks, ReverseWindow.original, List.append_assoc]

private def coreWindows (out M : List Wire) (G : Wire) (pool : Pool)
    (propBanks : Nat) (keepBlocks : Bool) : ForwardWindows × ReverseWindow :=
  let y := (M.drop 191).headD 0
  let (_, _, L, p37) := toom4LeavesMake M pool
  let (_, I, K, p38) := toom4InterpFwd y L p37
  let (_, C, p39) := toom4CascadeFwd y I p38
  let (_, F, p40) := toom4FoldFwd I C propBanks keepBlocks p39
  let (_, p41) := qprogTqCtrl G F.W_lo out p40
  let (_, p42) := toom4FoldRev F p41
  let (_, p43) := toom4CascadeRev y I C p42
  (forwardWindows y L p37, reverseWindowBlocks y I K p43)

private theorem coreWindows_shape (out M : List Wire) (G : Wire) (pool : Pool)
    (propBanks : Nat) (keepBlocks : Bool) :
    let p := buildToom4CoreParts out M G pool propBanks keepBlocks
    let w := coreWindows out M G pool propBanks keepBlocks
    p.interpFwd = w.1.original ∧ p.interpRev = w.2.original := by
  unfold buildToom4CoreParts coreWindows
  dsimp (config := { etaStruct := .none }) only
  set y := (M.drop 191).headD 0
  rcases hLM : toom4LeavesMake M pool with ⟨_, _, L, p37⟩
  dsimp (config := { etaStruct := .none }) only
  rcases hIF : toom4InterpFwd y L p37 with ⟨interpF, I, K, p38⟩
  dsimp (config := { etaStruct := .none }) only
  rcases hCF : toom4CascadeFwd y I p38 with ⟨_, C, p39⟩
  dsimp (config := { etaStruct := .none }) only
  rcases hFF : toom4FoldFwd I C propBanks keepBlocks p39 with ⟨_, F, p40⟩
  dsimp (config := { etaStruct := .none }) only
  rcases hQ : qprogTqCtrl G F.W_lo out p40 with ⟨_, p41⟩
  dsimp (config := { etaStruct := .none }) only
  rcases hFR : toom4FoldRev F p41 with ⟨_, p42⟩
  dsimp (config := { etaStruct := .none }) only
  rcases hCR : toom4CascadeRev y I C p42 with ⟨_, p43⟩
  dsimp (config := { etaStruct := .none }) only
  rcases hIR : toom4InterpRev y I K p43 with ⟨interpR, back, p44⟩
  dsimp (config := { etaStruct := .none }) only
  rcases hLC : toom4LeavesClear M back p44 with ⟨_, _, _⟩
  dsimp (config := { etaStruct := .none }) only
  exact ⟨(congrArg Prod.fst hIF).symm.trans (fwdWindows_shape y L p37),
    (congrArg Prod.fst hIR).symm.trans (revWindow_shape y I K p43)⟩

private def ForwardWindows.optimized (f : ForwardWindows) : Program :=
  f.before ++ optimize f.first 1031 418 ++ f.between ++
    optimize f.second 1020 413 ++ optimize f.third 902 300 ++ f.after

private theorem ForwardWindows.refinement (f : ForwardWindows)
    (h1 : WindowSaves f.first 1031 418 1) (h2 : WindowSaves f.second 1020 413 1)
    (h3 : WindowSaves f.third 902 300 1) : Refinement f.original f.optimized 3 := by
  exact (((((Refinement.refl f.before).append (optimize_refinement f.first 1031 418 1 h1)).append
    (Refinement.refl f.between)).append (optimize_refinement f.second 1020 413 1 h2)).append
    (optimize_refinement f.third 902 300 1 h3)).append (Refinement.refl f.after)

private def ReverseWindow.optimized (r : ReverseWindow) : Program :=
  r.before ++ optimize r.pair 1104 1189 ++ r.after

private theorem ReverseWindow.refinement (r : ReverseWindow)
    (h : WindowSaves r.pair 1104 1189 2) : Refinement r.original r.optimized 2 :=
  ((Refinement.refl r.before).append (optimize_refinement r.pair 1104 1189 2 h)).append
    (Refinement.refl r.after)

private abbrev exactWindows := coreWindows toom4Out toom4M toom4G cleanPool1005 4 true

private def optimizedCore (p : Toom4CoreParts) : Program :=
  p.leavesMakeFull ++ exactWindows.1.optimized ++ p.cascadeFwd ++
    optimize p.foldFwd 8050 178 ++ p.qprogTq ++ p.foldRev ++ p.cascadeRev ++
    exactWindows.2.optimized ++ p.leavesClearFull

private def forward1Literal : Program := [
  .measureX 5539 [] [.CZ 5529 5131],
  .CX 5529 5131,
  .measureX 5529 [] [.CZ 5572 5132],
  .CX 5572 5132,
  .CX 5581 5572,
  .measureX 5572 [] [.CZ 4442 5133, .CZ 5581 5133],
  .CX 4442 5133,
  .CX 5538 5581,
  .measureX 5581 [] [.CZ 4441 5134, .CZ 5538 5134],
  .CX 4441 5134,
  .CX 5530 5538,
  .measureX 5538 [] [.CZ 4440 5135, .CZ 5530 5135],
  .CX 4440 5135,
  .CX 5573 5530,
  .measureX 5530 [] [.CZ 4439 5136, .CZ 5573 5136],
  .CX 4439 5136,
  .CX 5580 5573,
  .measureX 5573 [] [.CZ 4438 5137, .CZ 5580 5137],
  .CX 4438 5137,
  .CX 5537 5580,
  .measureX 5580 [] [.CZ 4437 5138, .CZ 5537 5138],
  .CX 4437 5138,
  .CX 5531 5537,
  .measureX 5537 [] [.CZ 4436 5139, .CZ 5531 5139],
  .CX 4436 5139,
  .CX 5574 5531,
  .measureX 5531 [] [.CZ 4435 5140, .CZ 5574 5140],
  .CX 4435 5140,
  .CX 5579 5574,
  .measureX 5574 [] [.CZ 4434 5141, .CZ 5579 5141],
  .CX 4434 5141,
  .CX 5536 5579,
  .measureX 5579 [] [.CZ 4433 5142, .CZ 5536 5142],
  .CX 4433 5142,
  .CX 5532 5536,
  .measureX 5536 [] [.CZ 4432 5143, .CZ 5532 5143],
  .CX 4432 5143,
  .CX 5575 5532,
  .measureX 5532 [] [.CZ 4431 5399, .CZ 5575 5399],
  .CX 4431 5399,
  .CX 5578 5575,
  .measureX 5575 [] [.CZ 4430 5402, .CZ 5578 5402],
  .CX 4430 5402,
  .CX 5535 5578,
  .measureX 5578 [] [.CZ 4429 5403, .CZ 5535 5403],
  .CX 4429 5403,
  .CX 5533 5535,
  .measureX 5535 [] [.CZ 4428 5404, .CZ 5533 5404],
  .CX 4428 5404,
  .CX 5564 5533,
  .measureX 5533 [] [.CZ 4427 5405, .CZ 5564 5405],
  .CX 4427 5405,
  .CX 4252 5564,
  .measureX 5564 [] [.CZ 4426 5406, .CZ 4252 5406],
  .CX 4426 5406,
  .CX 5547 4252,
  .measureX 4252 [] [.CZ 4425 5407, .CZ 5547 5407],
  .CX 4425 5407,
  .CX 4253 5547,
  .measureX 5547 [] [.CZ 4424 5408, .CZ 4253 5408],
  .CX 4424 5408,
  .CX 5563 4253,
  .measureX 4253 [] [.CZ 4423 5409, .CZ 5563 5409],
  .CX 4423 5409,
  .CX 4254 5563,
  .measureX 5563 [] [.CZ 4422 5410, .CZ 4254 5410],
  .CX 4422 5410,
  .CX 5548 4254,
  .measureX 4254 [] [.CZ 4421 5411, .CZ 5548 5411],
  .CX 4421 5411,
  .CX 4255 5548,
  .measureX 5548 [] [.CZ 4420 5412, .CZ 4255 5412],
  .CX 4420 5412,
  .CX 5639 4255,
  .measureX 4255 [] [.CZ 4419 5413, .CZ 5639 5413],
  .CX 4419 5413,
  .CX 5638 5639,
  .measureX 5639 [] [.CZ 4418 5414, .CZ 5638 5414],
  .CX 4418 5414,
  .CX 5637 5638,
  .measureX 5638 [] [.CZ 4417 5415, .CZ 5637 5415],
  .CX 4417 5415,
  .CX 4262 5637,
  .measureX 5637 [] [.CZ 4416 5416, .CZ 4262 5416],
  .CX 4416 5416,
  .CX 4261 4262,
  .measureX 4262 [] [.CZ 4415 5417, .CZ 4261 5417],
  .CX 4415 5417,
  .CX 4260 4261,
  .measureX 4261 [] [.CZ 4414 5418, .CZ 4260 5418],
  .CX 4414 5418,
  .CX 4259 4260,
  .measureX 4260 [] [.CZ 4413 5419, .CZ 4259 5419],
  .CX 4413 5419,
  .CX 5534 4259,
  .measureX 4259 [] [.CZ 4412 5420, .CZ 5534 5420],
  .CX 4412 5420,
  .CX 5577 5534,
  .measureX 5534 [] [.CZ 4411 5421, .CZ 5577 5421],
  .CX 4411 5421,
  .CX 5642 5577,
  .measureX 5577 [] [.CZ 4410 5422, .CZ 5642 5422],
  .CX 4410 5422,
  .CX 5643 5642,
  .measureX 5642 [] [.CZ 4409 5423, .CZ 5643 5423],
  .CX 4409 5423,
  .CX 5644 5643,
  .measureX 5643 [] [.CZ 4408 5424, .CZ 5644 5424],
  .CX 4408 5424,
  .CX 5645 5644,
  .measureX 5644 [] [.CZ 4407 5425, .CZ 5645 5425],
  .CX 4407 5425,
  .CX 5646 5645,
  .measureX 5645 [] [.CZ 4406 5426, .CZ 5646 5426],
  .CX 4406 5426,
  .CX 5647 5646,
  .measureX 5646 [] [.CZ 4405 5427, .CZ 5647 5427],
  .CX 4405 5427,
  .CX 5648 5647,
  .measureX 5647 [] [.CZ 4404 5428, .CZ 5648 5428],
  .CX 4404 5428,
  .CX 5649 5648,
  .measureX 5648 [] [.CZ 4403 5429, .CZ 5649 5429],
  .CX 4403 5429,
  .CX 5650 5649,
  .measureX 5649 [] [.CZ 4402 5430, .CZ 5650 5430],
  .CX 4402 5430,
  .CX 5651 5650,
  .measureX 5650 [] [.CZ 4401 5431, .CZ 5651 5431],
  .CX 4401 5431,
  .CX 5652 5651,
  .measureX 5651 [] [.CZ 4400 5432, .CZ 5652 5432],
  .CX 4400 5432,
  .CX 5653 5652,
  .measureX 5652 [] [.CZ 4399 5433, .CZ 5653 5433],
  .CX 4399 5433,
  .CX 5654 5653,
  .measureX 5653 [] [.CZ 4398 5434, .CZ 5654 5434],
  .CX 4398 5434,
  .CX 5655 5654,
  .measureX 5654 [] [.CZ 4397 5435, .CZ 5655 5435],
  .CX 4397 5435,
  .CX 5570 5655,
  .measureX 5655 [] [.CZ 4396 5436, .CZ 5570 5436],
  .CX 4396 5436,
  .CX 5527 5570,
  .measureX 5570 [] [.CZ 4395 5437, .CZ 5527 5437],
  .CX 4395 5437,
  .CX 5129 5527,
  .measureX 5527 [] [.CZ 4394 5438, .CZ 5129 5438],
  .CX 4394 5438,
  .X 4251,
  .X 5030,
  .X 5031,
  .X 5032,
  .X 5096,
  .X 5033,
  .X 5095,
  .X 5034,
  .X 5094,
  .X 5035,
  .X 5093,
  .X 5036,
  .X 5092,
  .X 5037,
  .X 5091,
  .X 5038,
  .X 5090,
  .X 5039,
  .X 5089,
  .X 5040,
  .X 5088,
  .X 5041,
  .X 5087,
  .X 5042,
  .X 5086,
  .X 5043,
  .X 5085,
  .X 5044,
  .X 5084,
  .X 5045,
  .X 5083,
  .X 5046,
  .X 5082,
  .X 5047,
  .X 5081,
  .X 5048,
  .X 5080,
  .X 5049,
  .X 5079,
  .X 5050,
  .X 5078,
  .X 5051,
  .X 5077,
  .X 5052,
  .X 5076,
  .X 5053,
  .X 5075,
  .X 5054,
  .X 5074,
  .X 5055,
  .X 5073,
  .X 5056,
  .X 5072,
  .X 5057,
  .X 5071,
  .X 5058,
  .X 5070,
  .X 5059,
  .X 5069,
  .X 5060,
  .X 5068,
  .X 5061,
  .X 5067,
  .X 5062,
  .X 5066,
  .X 5063,
  .X 5065,
  .X 5064,
  .X 5452,
  .X 5451,
  .X 5450,
  .X 5449,
  .X 5448,
  .X 5447,
  .X 5446,
  .X 5445,
  .X 5444,
  .X 5443,
  .X 5442,
  .X 5441,
  .X 5440,
  .X 5439,
  .X 5438,
  .X 5437,
  .X 5436,
  .X 5435,
  .X 5434,
  .X 5433,
  .X 5432,
  .X 5431,
  .X 5430,
  .X 5429,
  .X 5428,
  .X 5427,
  .X 5426,
  .X 5425,
  .X 5424,
  .X 5423,
  .X 5422,
  .X 5421,
  .X 5420,
  .X 5419,
  .X 5418,
  .X 5417,
  .X 5416,
  .X 5415,
  .X 5414,
  .X 5413,
  .X 5412,
  .X 5411,
  .X 5410,
  .X 5409,
  .X 5408,
  .X 5407,
  .X 5406,
  .X 5405,
  .X 5404,
  .X 5403,
  .X 5402,
  .X 5399,
  .X 5143,
  .X 5142,
  .X 5141,
  .X 5140,
  .X 5139,
  .X 5138,
  .X 5137,
  .X 5136,
  .X 5135,
  .X 5134,
  .X 5133,
  .X 5132,
  .X 5131,
  .X 5130,
  .X 5539,
  .X 4312,
  .X 4313,
  .X 4314,
  .X 4315,
  .X 4316,
  .X 4317,
  .X 4318,
  .X 4319,
  .X 4320,
  .X 4321,
  .X 4322,
  .X 4323,
  .X 4324,
  .X 4325,
  .X 4326,
  .X 4327,
  .X 4328,
  .X 4329,
  .X 4330,
  .X 4331,
  .X 4332,
  .X 4333,
  .X 4334,
  .X 4335,
  .X 4336,
  .X 4337,
  .X 4338,
  .X 4339,
  .X 4340,
  .X 4341,
  .X 4342,
  .X 4343,
  .X 4344,
  .X 4345,
  .X 4346,
  .X 4347,
  .X 4348,
  .X 4349,
  .X 4350,
  .X 4351,
  .X 4352,
  .X 4353,
  .X 4354,
  .X 4355,
  .X 4356,
  .X 4357,
  .X 4358,
  .X 4359,
  .X 4360,
  .X 4361,
  .X 4362,
  .X 4363,
  .X 4364,
  .X 4365,
  .X 4366,
  .X 4367,
  .X 4368,
  .X 4369,
  .X 4370,
  .X 4371,
  .X 4372,
  .X 4373,
  .X 4374,
  .X 4375,
  .X 4376,
  .X 4377,
  .X 4378,
  .X 4379,
  .X 4380,
  .X 4381,
  .X 4382,
  .X 4383,
  .X 4384,
  .X 4385,
  .X 4386,
  .X 4387,
  .X 4388,
  .X 4389,
  .X 4390,
  .X 4391,
  .X 4392,
  .X 4393,
  .X 4394,
  .X 4395,
  .X 4396,
  .X 4397,
  .X 4398,
  .X 4399,
  .X 4400,
  .X 4401,
  .X 4402,
  .X 4403,
  .X 4404,
  .X 4405,
  .X 4406,
  .X 4407,
  .X 4408,
  .X 4409,
  .X 4410,
  .X 4411,
  .X 4412,
  .X 4413,
  .X 4414,
  .X 4415,
  .X 4416,
  .X 4417,
  .X 4418,
  .X 4419,
  .X 4420,
  .X 4421,
  .X 4422,
  .X 4423,
  .X 4424,
  .X 4425,
  .X 4426,
  .X 4427,
  .X 4428,
  .X 4429,
  .X 4430,
  .X 4431,
  .X 4432,
  .X 4433,
  .X 4434,
  .X 4435,
  .X 4436,
  .X 4437,
  .X 4438,
  .X 4439,
  .X 4440,
  .X 4441,
  .X 4442,
  .CCX 5539 4312 5538
]

private def forward2Literal : Program := [
  .measureX 5529 [] [.CZ 5539 5098],
  .CX 5539 5098,
  .CX 4262 5539,
  .measureX 5539 [] [.CZ 4441 5099, .CZ 4262 5099],
  .CX 4441 5099,
  .CX 4261 4262,
  .measureX 4262 [] [.CZ 4440 5100, .CZ 4261 5100],
  .CX 4440 5100,
  .CX 4260 4261,
  .measureX 4261 [] [.CZ 4439 5101, .CZ 4260 5101],
  .CX 4439 5101,
  .CX 4259 4260,
  .measureX 4260 [] [.CZ 4438 5102, .CZ 4259 5102],
  .CX 4438 5102,
  .CX 5534 4259,
  .measureX 4259 [] [.CZ 4437 5103, .CZ 5534 5103],
  .CX 4437 5103,
  .CX 5577 5534,
  .measureX 5534 [] [.CZ 4436 5104, .CZ 5577 5104],
  .CX 4436 5104,
  .CX 5642 5577,
  .measureX 5577 [] [.CZ 4435 5105, .CZ 5642 5105],
  .CX 4435 5105,
  .CX 5643 5642,
  .measureX 5642 [] [.CZ 4434 5106, .CZ 5643 5106],
  .CX 4434 5106,
  .CX 5644 5643,
  .measureX 5643 [] [.CZ 4433 5107, .CZ 5644 5107],
  .CX 4433 5107,
  .CX 5645 5644,
  .measureX 5644 [] [.CZ 4432 5108, .CZ 5645 5108],
  .CX 4432 5108,
  .CX 5646 5645,
  .measureX 5645 [] [.CZ 4431 5109, .CZ 5646 5109],
  .CX 4431 5109,
  .CX 5647 5646,
  .measureX 5646 [] [.CZ 4430 4924, .CZ 5647 4924],
  .CX 4430 4924,
  .CX 5648 5647,
  .measureX 5647 [] [.CZ 4429 4925, .CZ 5648 4925],
  .CX 4429 4925,
  .CX 5649 5648,
  .measureX 5648 [] [.CZ 4428 4923, .CZ 5649 4923],
  .CX 4428 4923,
  .CX 5650 5649,
  .measureX 5649 [] [.CZ 4427 4926, .CZ 5650 4926],
  .CX 4427 4926,
  .CX 5651 5650,
  .measureX 5650 [] [.CZ 4426 4922, .CZ 5651 4922],
  .CX 4426 4922,
  .CX 5652 5651,
  .measureX 5651 [] [.CZ 4425 4927, .CZ 5652 4927],
  .CX 4425 4927,
  .CX 5653 5652,
  .measureX 5652 [] [.CZ 4424 4921, .CZ 5653 4921],
  .CX 4424 4921,
  .CX 5530 5653,
  .measureX 5653 [] [.CZ 4423 4928, .CZ 5530 4928],
  .CX 4423 4928,
  .CX 5538 5530,
  .measureX 5530 [] [.CZ 4422 4920, .CZ 5538 4920],
  .CX 4422 4920,
  .CX 5528 5538,
  .measureX 5538 [] [.CZ 4421 4929, .CZ 5528 4929],
  .CX 4421 4929,
  .CX 5571 5528,
  .measureX 5528 [] [.CZ 4420 4919, .CZ 5571 4919],
  .CX 4420 4919,
  .CX 5582 5571,
  .measureX 5571 [] [.CZ 4419 4930, .CZ 5582 4930],
  .CX 4419 4930,
  .CX 5527 5582,
  .measureX 5582 [] [.CZ 4418 4918, .CZ 5527 4918],
  .CX 4418 4918,
  .CX 5570 5527,
  .measureX 5527 [] [.CZ 4417 4931, .CZ 5570 4931],
  .CX 4417 4931,
  .CX 5655 5570,
  .measureX 5570 [] [.CZ 4416 4917, .CZ 5655 4917],
  .CX 4416 4917,
  .CX 5540 5655,
  .measureX 5655 [] [.CZ 4415 4932, .CZ 5540 4932],
  .CX 4415 4932,
  .CX 5583 5540,
  .measureX 5540 [] [.CZ 4414 4916, .CZ 5583 4916],
  .CX 4414 4916,
  .CX 4256 5583,
  .measureX 5583 [] [.CZ 4413 4933, .CZ 4256 4933],
  .CX 4413 4933,
  .CX 5586 4256,
  .measureX 4256 [] [.CZ 4412 4915, .CZ 5586 4915],
  .CX 4412 4915,
  .CX 5543 5586,
  .measureX 5586 [] [.CZ 4411 4934, .CZ 5543 4934],
  .CX 4411 4934,
  .CX 5525 5543,
  .measureX 5543 [] [.CZ 4410 4914, .CZ 5525 4914],
  .CX 4410 4914,
  .CX 5568 5525,
  .measureX 5525 [] [.CZ 4409 4935, .CZ 5568 4935],
  .CX 4409 4935,
  .CX 5585 5568,
  .measureX 5568 [] [.CZ 4408 4913, .CZ 5585 4913],
  .CX 4408 4913,
  .CX 5542 5585,
  .measureX 5585 [] [.CZ 4407 4936, .CZ 5542 4936],
  .CX 4407 4936,
  .CX 5526 5542,
  .measureX 5542 [] [.CZ 4406 4912, .CZ 5526 4912],
  .CX 4406 4912,
  .CX 5569 5526,
  .measureX 5526 [] [.CZ 4405 4937, .CZ 5569 4937],
  .CX 4405 4937,
  .CX 5584 5569,
  .measureX 5569 [] [.CZ 4404 4911, .CZ 5584 4911],
  .CX 4404 4911,
  .CX 5028 5584,
  .measureX 5584 [] [.CZ 4403 4938, .CZ 5028 4938],
  .CX 4403 4938,
  .CX 5640 5028,
  .measureX 5028 [] [.CZ 4402 4910, .CZ 5640 4910],
  .CX 4402 4910,
  .CX 5567 5640,
  .measureX 5640 [] [.CZ 4401 4939, .CZ 5567 4939],
  .CX 4401 4939,
  .CX 5524 5567,
  .measureX 5567 [] [.CZ 4400 4909, .CZ 5524 4909],
  .CX 4400 4909,
  .CX 5544 5524,
  .measureX 5524 [] [.CZ 4399 4940, .CZ 5544 4940],
  .CX 4399 4940,
  .CX 5587 5544,
  .measureX 5544 [] [.CZ 4398 4908, .CZ 5587 4908],
  .CX 4398 4908,
  .CX 5566 5587,
  .measureX 5587 [] [.CZ 4397 4941, .CZ 5566 4941],
  .CX 4397 4941,
  .CX 5588 5566,
  .measureX 5566 [] [.CZ 4396 4907, .CZ 5588 4907],
  .CX 4396 4907,
  .CX 5545 5588,
  .measureX 5588 [] [.CZ 4395 4942, .CZ 5545 4942],
  .CX 4395 4942,
  .CX 4442 5545,
  .measureX 5545 [] [.CZ 4394 4906, .CZ 4442 4906],
  .CX 4394 4906,
  .CX 5573 4442,
  .measureX 4442 [] [.CZ 4393 4943, .CZ 5573 4943],
  .CX 4393 4943,
  .X 4480,
  .X 4469,
  .X 4481,
  .X 4468,
  .X 4482,
  .X 4467,
  .X 4483,
  .X 4466,
  .X 4484,
  .X 4465,
  .X 4485,
  .X 4464,
  .X 4486,
  .X 4463,
  .X 4487,
  .X 4462,
  .X 4488,
  .X 4461,
  .X 4489,
  .X 4460,
  .X 4490,
  .X 4459,
  .X 4491,
  .X 4458,
  .X 4492,
  .X 4457,
  .X 4493,
  .X 4456,
  .X 4494,
  .X 4455,
  .X 4495,
  .X 4454,
  .X 4496,
  .X 4453,
  .X 4497,
  .X 4452,
  .X 4498,
  .X 4451,
  .X 4499,
  .X 4450,
  .X 4500,
  .X 4449,
  .X 4501,
  .X 4448,
  .X 4502,
  .X 4447,
  .X 4503,
  .X 4446,
  .X 4504,
  .X 4445,
  .X 4505,
  .X 4444,
  .X 4506,
  .X 4507,
  .X 4508,
  .X 4957,
  .X 4956,
  .X 4955,
  .X 4894,
  .X 4954,
  .X 4895,
  .X 4953,
  .X 4896,
  .X 4952,
  .X 4897,
  .X 4951,
  .X 4898,
  .X 4950,
  .X 4899,
  .X 4949,
  .X 4900,
  .X 4948,
  .X 4901,
  .X 4947,
  .X 4902,
  .X 4946,
  .X 4903,
  .X 4945,
  .X 4904,
  .X 4944,
  .X 4905,
  .X 4943,
  .X 4906,
  .X 4942,
  .X 4907,
  .X 4941,
  .X 4908,
  .X 4940,
  .X 4909,
  .X 4939,
  .X 4910,
  .X 4938,
  .X 4911,
  .X 4937,
  .X 4912,
  .X 4936,
  .X 4913,
  .X 4935,
  .X 4914,
  .X 4934,
  .X 4915,
  .X 4933,
  .X 4916,
  .X 4932,
  .X 4917,
  .X 4931,
  .X 4918,
  .X 4930,
  .X 4919,
  .X 4929,
  .X 4920,
  .X 4928,
  .X 4921,
  .X 4927,
  .X 4922,
  .X 4926,
  .X 4923,
  .X 4925,
  .X 4924,
  .X 5109,
  .X 5108,
  .X 5107,
  .X 5106,
  .X 5105,
  .X 5104,
  .X 5103,
  .X 5102,
  .X 5101,
  .X 5100,
  .X 5099,
  .X 5098,
  .X 5097,
  .X 5529,
  .X 4481,
  .X 4468,
  .X 4482,
  .X 4467,
  .X 4483,
  .X 4466,
  .X 4484,
  .X 4465,
  .X 4485,
  .X 4464,
  .X 4486,
  .X 4463,
  .X 4487,
  .X 4462,
  .X 4488,
  .X 4461,
  .X 4489,
  .X 4460,
  .X 4490,
  .X 4459,
  .X 4491,
  .X 4458,
  .X 4492,
  .X 4457,
  .X 4493,
  .X 4456,
  .X 4494,
  .X 4455,
  .X 4495,
  .X 4454,
  .X 4496,
  .X 4453,
  .X 4497,
  .X 4452,
  .X 4498,
  .X 4451,
  .X 4499,
  .X 4450,
  .X 4500,
  .X 4449,
  .X 4501,
  .X 4448,
  .X 4502,
  .X 4447,
  .X 4503,
  .X 4446,
  .X 4504,
  .X 4445,
  .X 4505,
  .X 4444,
  .X 4506,
  .X 4507,
  .X 4508,
  .X 4957,
  .X 4956,
  .X 4955,
  .X 4894,
  .X 4954,
  .X 4895,
  .X 4953,
  .X 4896,
  .X 4952,
  .X 4897,
  .X 4951,
  .X 4898,
  .X 4950,
  .X 4899,
  .X 4949,
  .X 4900,
  .X 4948,
  .X 4901,
  .X 4947,
  .X 4902,
  .X 4946,
  .X 4903,
  .X 4945,
  .X 4904,
  .X 4944,
  .X 4905,
  .X 4943,
  .X 4906,
  .X 4942,
  .X 4907,
  .X 4941,
  .X 4908,
  .X 4940,
  .X 4909,
  .X 4939,
  .X 4910,
  .X 4938,
  .X 4911,
  .X 4937,
  .X 4912,
  .X 4936,
  .X 4913,
  .X 4935,
  .X 4914,
  .X 4934,
  .X 4915,
  .X 4933,
  .X 4916,
  .X 4932,
  .X 4917,
  .X 4931,
  .X 4918,
  .X 4930,
  .X 4919,
  .X 4929,
  .X 4920,
  .X 4928,
  .X 4921,
  .X 4927,
  .X 4922,
  .X 4926,
  .X 4923,
  .X 4925,
  .X 4924,
  .X 5109,
  .X 5108,
  .X 5107,
  .X 5106,
  .X 5105,
  .X 5104,
  .X 5103,
  .X 5102,
  .X 5101,
  .X 5100,
  .X 5099,
  .X 5098,
  .X 5097,
  .CCX 5529 4481 4260
]

private def forward3Literal : Program := [
  .measureX 4442 [] [.CZ 5098 4443, .CZ 5128 4443],
  .CX 5098 4443,
  .CX 5029 5128,
  .measureX 5128 [] [.CZ 5099 5522, .CZ 5029 5522],
  .CX 5099 5522,
  .CX 5546 5029,
  .measureX 5029 [] [.CZ 5100 5521, .CZ 5546 5521],
  .CX 5100 5521,
  .CX 5523 5546,
  .measureX 5546 [] [.CZ 5101 5520, .CZ 5523 5520],
  .CX 5101 5520,
  .CX 5565 5523,
  .measureX 5523 [] [.CZ 5102 5519, .CZ 5565 5519],
  .CX 5102 5519,
  .CX 5589 5565,
  .measureX 5565 [] [.CZ 5103 5518, .CZ 5589 5518],
  .CX 5103 5518,
  .CX 5030 5589,
  .measureX 5589 [] [.CZ 5104 5517, .CZ 5030 5517],
  .CX 5104 5517,
  .CX 4251 5030,
  .measureX 5030 [] [.CZ 5105 5516, .CZ 4251 5516],
  .CX 5105 5516,
  .CX 5637 4251,
  .measureX 4251 [] [.CZ 5106 5515, .CZ 5637 5515],
  .CX 5106 5515,
  .CX 5638 5637,
  .measureX 5637 [] [.CZ 5107 5514, .CZ 5638 5514],
  .CX 5107 5514,
  .CX 5639 5638,
  .measureX 5638 [] [.CZ 5108 5513, .CZ 5639 5513],
  .CX 5108 5513,
  .CX 4255 5639,
  .measureX 5639 [] [.CZ 5109 5512, .CZ 4255 5512],
  .CX 5109 5512,
  .CX 5548 4255,
  .measureX 4255 [] [.CZ 4924 5511, .CZ 5548 5511],
  .CX 4924 5511,
  .CX 4254 5548,
  .measureX 5548 [] [.CZ 4925 5510, .CZ 4254 5510],
  .CX 4925 5510,
  .CX 5563 4254,
  .measureX 4254 [] [.CZ 4923 5509, .CZ 5563 5509],
  .CX 4923 5509,
  .CX 4253 5563,
  .measureX 5563 [] [.CZ 4926 5508, .CZ 4253 5508],
  .CX 4926 5508,
  .CX 5547 4253,
  .measureX 4253 [] [.CZ 4922 5507, .CZ 5547 5507],
  .CX 4922 5507,
  .CX 4252 5547,
  .measureX 5547 [] [.CZ 4927 5506, .CZ 4252 5506],
  .CX 4927 5506,
  .CX 5564 4252,
  .measureX 4252 [] [.CZ 4921 5505, .CZ 5564 5505],
  .CX 4921 5505,
  .CX 5533 5564,
  .measureX 5564 [] [.CZ 4928 5504, .CZ 5533 5504],
  .CX 4928 5504,
  .CX 5535 5533,
  .measureX 5533 [] [.CZ 4920 5503, .CZ 5535 5503],
  .CX 4920 5503,
  .CX 5578 5535,
  .measureX 5535 [] [.CZ 4929 5502, .CZ 5578 5502],
  .CX 4929 5502,
  .CX 5575 5578,
  .measureX 5578 [] [.CZ 4919 5501, .CZ 5575 5501],
  .CX 4919 5501,
  .CX 5532 5575,
  .measureX 5575 [] [.CZ 4930 5500, .CZ 5532 5500],
  .CX 4930 5500,
  .CX 5536 5532,
  .measureX 5532 [] [.CZ 4918 5499, .CZ 5536 5499],
  .CX 4918 5499,
  .CX 5579 5536,
  .measureX 5536 [] [.CZ 4931 5498, .CZ 5579 5498],
  .CX 4931 5498,
  .CX 5574 5579,
  .measureX 5579 [] [.CZ 4917 5497, .CZ 5574 5497],
  .CX 4917 5497,
  .CX 5531 5574,
  .measureX 5574 [] [.CZ 4932 5496, .CZ 5531 5496],
  .CX 4932 5496,
  .CX 5537 5531,
  .measureX 5531 [] [.CZ 4916 5495, .CZ 5537 5495],
  .CX 4916 5495,
  .CX 5580 5537,
  .measureX 5537 [] [.CZ 4933 5494, .CZ 5580 5494],
  .CX 4933 5494,
  .CX 5655 5580,
  .measureX 5580 [] [.CZ 4915 5493, .CZ 5655 5493],
  .CX 4915 5493,
  .CX 5570 5655,
  .measureX 5655 [] [.CZ 4934 5492, .CZ 5570 5492],
  .CX 4934 5492,
  .CX 5527 5570,
  .measureX 5570 [] [.CZ 4914 5491, .CZ 5527 5491],
  .CX 4914 5491,
  .CX 5582 5527,
  .measureX 5527 [] [.CZ 4935 5490, .CZ 5582 5490],
  .CX 4935 5490,
  .CX 5571 5582,
  .measureX 5582 [] [.CZ 4913 5489, .CZ 5571 5489],
  .CX 4913 5489,
  .CX 5528 5571,
  .measureX 5571 [] [.CZ 4936 5488, .CZ 5528 5488],
  .CX 4936 5488,
  .CX 5538 5528,
  .measureX 5528 [] [.CZ 4912 5487, .CZ 5538 5487],
  .CX 4912 5487,
  .CX 5530 5538,
  .measureX 5538 [] [.CZ 4937 5486, .CZ 5530 5486],
  .CX 4937 5486,
  .CX 5653 5530,
  .measureX 5530 [] [.CZ 4911 5485, .CZ 5653 5485],
  .CX 4911 5485,
  .CX 5652 5653,
  .measureX 5653 [] [.CZ 4938 5484, .CZ 5652 5484],
  .CX 4938 5484,
  .CX 5651 5652,
  .measureX 5652 [] [.CZ 4910 5483, .CZ 5651 5483],
  .CX 4910 5483,
  .CX 5650 5651,
  .measureX 5651 [] [.CZ 4939 5482, .CZ 5650 5482],
  .CX 4939 5482,
  .CX 5649 5650,
  .measureX 5650 [] [.CZ 4909 5481, .CZ 5649 5481],
  .CX 4909 5481,
  .CX 5648 5649,
  .measureX 5649 [] [.CZ 4940 5480, .CZ 5648 5480],
  .CX 4940 5480,
  .CX 5647 5648,
  .measureX 5648 [] [.CZ 4908 5479, .CZ 5647 5479],
  .CX 4908 5479,
  .CX 5646 5647,
  .measureX 5647 [] [.CZ 4941 5478, .CZ 5646 5478],
  .CX 4941 5478,
  .CX 5645 5646,
  .measureX 5646 [] [.CZ 4907 5477, .CZ 5645 5477],
  .CX 4907 5477,
  .CX 5644 5645,
  .measureX 5645 [] [.CZ 4942 5476, .CZ 5644 5476],
  .CX 4942 5476,
  .CX 5643 5644,
  .measureX 5644 [] [.CZ 4906 5475, .CZ 5643 5475],
  .CX 4906 5475,
  .CX 5642 5643,
  .measureX 5643 [] [.CZ 4943 5474, .CZ 5642 5474],
  .CX 4943 5474,
  .CX 5577 5642,
  .measureX 5642 [] [.CZ 4905 5473, .CZ 5577 5473],
  .CX 4905 5473,
  .CX 5534 5577,
  .measureX 5577 [] [.CZ 4944 5472, .CZ 5534 5472],
  .CX 4944 5472,
  .CX 4259 5534,
  .measureX 5534 [] [.CZ 4904 5471, .CZ 4259 5471],
  .CX 4904 5471,
  .CX 4260 4259,
  .measureX 4259 [] [.CZ 4945 5470, .CZ 4260 5470],
  .CX 4945 5470,
  .CX 4262 4260,
  .measureX 4260 [] [.CZ 4903 5469, .CZ 4262 5469],
  .CX 4903 5469,
  .X 4442,
  .X 4471,
  .X 4479,
  .X 4470,
  .X 4480,
  .X 4469,
  .X 4481,
  .X 4468,
  .X 4482,
  .X 4467,
  .X 4483,
  .X 4466,
  .X 4484,
  .X 4465,
  .X 4485,
  .X 4464,
  .X 4486,
  .X 4463,
  .X 4487,
  .X 4462,
  .X 4488,
  .X 4461,
  .X 4489,
  .X 4460,
  .X 4490,
  .X 4459,
  .X 4491,
  .X 4458,
  .X 4492,
  .X 4457,
  .X 4493,
  .X 4456,
  .X 4494,
  .X 4455,
  .X 4495,
  .X 4454,
  .X 4496,
  .X 4453,
  .X 4497,
  .X 4452,
  .X 4498,
  .X 4451,
  .X 4499,
  .X 4450,
  .X 4500,
  .X 4449,
  .X 4501,
  .X 4448,
  .X 4502,
  .X 4447,
  .X 4503,
  .X 4446,
  .X 4504,
  .X 4445,
  .X 4505,
  .X 4444,
  .X 4506,
  .X 4507,
  .X 4508,
  .X 4957,
  .X 4956,
  .X 4955,
  .X 4894,
  .X 4954,
  .X 4895,
  .X 4953,
  .X 4896,
  .X 4952,
  .X 4897,
  .X 4951,
  .X 4898,
  .X 4950,
  .X 4899,
  .X 4949,
  .X 4900,
  .X 4948,
  .X 4901,
  .X 4947,
  .X 4902,
  .X 4946,
  .X 4903,
  .X 4945,
  .X 4904,
  .X 4944,
  .X 4905,
  .X 4943,
  .X 4906,
  .X 4942,
  .X 4907,
  .X 4941,
  .X 4908,
  .X 4940,
  .X 4909,
  .X 4939,
  .X 4910,
  .X 4938,
  .X 4911,
  .X 4937,
  .X 4912,
  .X 4936,
  .X 4913,
  .X 4935,
  .X 4914,
  .X 4934,
  .X 4915,
  .X 4933,
  .X 4916,
  .X 4932,
  .X 4917,
  .X 4931,
  .X 4918,
  .X 4930,
  .X 4919,
  .X 4929,
  .X 4920,
  .X 4928,
  .X 4921,
  .X 4927,
  .X 4922,
  .X 4926,
  .X 4923,
  .X 4925,
  .X 4924,
  .X 5109,
  .X 5108,
  .X 5107,
  .X 5106,
  .X 5105,
  .X 5104,
  .X 5103,
  .X 5102,
  .X 5101,
  .X 5100,
  .X 5099,
  .X 5098,
  .CCX 5127 4442 5029
]

private def foldLiteral : Program := [
  .measureX 5640 [] [.CZ 4189 4575, .CZ 5028 4575],
  .CX 4189 4575,
  .CX 5584 5028,
  .measureX 5028 [] [.CZ 4190 4576, .CZ 5584 4576],
  .CX 4190 4576,
  .CX 5569 5584,
  .measureX 5584 [] [.CZ 4191 4577, .CZ 5569 4577],
  .CX 4191 4577,
  .CX 5526 5569,
  .measureX 5569 [] [.CZ 4192 4578, .CZ 5526 4578],
  .CX 4192 4578,
  .CX 5542 5526,
  .measureX 5526 [] [.CZ 4193 4579, .CZ 5542 4579],
  .CX 4193 4579,
  .CX 5585 5542,
  .measureX 5542 [] [.CZ 4194 4580, .CZ 5585 4580],
  .CX 4194 4580,
  .CX 5568 5585,
  .measureX 5585 [] [.CZ 4195 4581, .CZ 5568 4581],
  .CX 4195 4581,
  .CX 5532 5568,
  .measureX 5568 [] [.CZ 4196 4582, .CZ 5532 4582],
  .CX 4196 4582,
  .CX 5536 5532,
  .measureX 5532 [] [.CZ 4197 4583, .CZ 5536 4583],
  .CX 4197 4583,
  .CX 5579 5536,
  .measureX 5536 [] [.CZ 4198 4584, .CZ 5579 4584],
  .CX 4198 4584,
  .CX 5574 5579,
  .measureX 5579 [] [.CZ 4199 4585, .CZ 5574 4585],
  .CX 4199 4585,
  .CX 5531 5574,
  .measureX 5574 [] [.CZ 4200 4586, .CZ 5531 4586],
  .CX 4200 4586,
  .CX 5537 5531,
  .measureX 5531 [] [.CZ 4201 4587, .CZ 5537 4587],
  .CX 4201 4587,
  .CX 5580 5537,
  .measureX 5537 [] [.CZ 4202 4588, .CZ 5580 4588],
  .CX 4202 4588,
  .CX 5655 5580,
  .measureX 5580 [] [.CZ 4203 4589, .CZ 5655 4589],
  .CX 4203 4589,
  .CX 5545 5655,
  .measureX 5655 [] [.CZ 4204 4590, .CZ 5545 4590],
  .CX 4204 4590,
  .CX 4260 5545,
  .measureX 5545 [] [.CZ 4205 4591, .CZ 4260 4591],
  .CX 4205 4591,
  .CX 5639 4260,
  .measureX 4260 [] [.CZ 4206 4592, .CZ 5639 4592],
  .CX 4206 4592,
  .CX 5638 5639,
  .measureX 5639 [] [.CZ 4207 4593, .CZ 5638 4593],
  .CX 4207 4593,
  .CX 5099 5638,
  .measureX 5638 [] [.CZ 4208 4594, .CZ 5099 4594],
  .CX 4208 4594,
  .CX 5100 5099,
  .measureX 5099 [] [.CZ 4209 4595, .CZ 5100 4595],
  .CX 4209 4595,
  .CX 5101 5100,
  .measureX 5100 [] [.CZ 4210 4596, .CZ 5101 4596],
  .CX 4210 4596,
  .CX 5653 5101,
  .measureX 5101 [] [.CZ 4211 4597, .CZ 5653 4597],
  .CX 4211 4597,
  .CX 5652 5653,
  .measureX 5653 [] [.CZ 4212 4598, .CZ 5652 4598],
  .CX 4212 4598,
  .CX 5651 5652,
  .measureX 5652 [] [.CZ 4213 4599, .CZ 5651 4599],
  .CX 4213 4599,
  .CX 5650 5651,
  .measureX 5651 [] [.CZ 4214 4600, .CZ 5650 4600],
  .CX 4214 4600,
  .CX 5649 5650,
  .measureX 5650 [] [.CZ 4215 4601, .CZ 5649 4601],
  .CX 4215 4601,
  .CX 5648 5649,
  .measureX 5649 [] [.CZ 4216 4602, .CZ 5648 4602],
  .CX 4216 4602,
  .CX 5647 5648,
  .measureX 5648 [] [.CZ 4217 4603, .CZ 5647 4603],
  .CX 4217 4603,
  .CX 5646 5647,
  .measureX 5647 [] [.CZ 4218 4604, .CZ 5646 4604],
  .CX 4218 4604,
  .CX 5645 5646,
  .measureX 5646 [] [.CZ 4219 4605, .CZ 5645 4605],
  .CX 4219 4605,
  .CX 5644 5645,
  .measureX 5645 [] [.CZ 4220 4606, .CZ 5644 4606],
  .CX 4220 4606,
  .CX 5643 5644,
  .measureX 5644 [] [.CZ 4221 4607, .CZ 5643 4607],
  .CX 4221 4607,
  .CX 5642 5643,
  .measureX 5643 [] [.CZ 4222 4608, .CZ 5642 4608],
  .CX 4222 4608,
  .CX 5577 5642,
  .measureX 5642 [] [.CZ 4223 4609, .CZ 5577 4609],
  .CX 4223 4609,
  .CX 5534 5577,
  .measureX 5577 [] [.CZ 4224 4610, .CZ 5534 4610],
  .CX 4224 4610,
  .CX 5522 5534,
  .measureX 5534 [] [.CZ 4225 4611, .CZ 5522 4611],
  .CX 4225 4611,
  .CX 5521 5522,
  .measureX 5522 [] [.CZ 4226 4612, .CZ 5521 4612],
  .CX 4226 4612,
  .CX 4252 5521,
  .measureX 5521 [] [.CZ 4227 4613, .CZ 4252 4613],
  .CX 4227 4613,
  .CX 5564 4252,
  .measureX 4252 [] [.CZ 4228 4614, .CZ 5564 4614],
  .CX 4228 4614,
  .CX 5539 5564,
  .measureX 5564 [] [.CZ 4229 4615, .CZ 5539 4615],
  .CX 4229 4615,
  .CX 5529 5539,
  .measureX 5539 [] [.CZ 4230 4616, .CZ 5529 4616],
  .CX 4230 4616,
  .CX 5540 5529,
  .measureX 5529 [] [.CZ 4231 4617, .CZ 5540 4617],
  .CX 4231 4617,
  .CX 5583 5540,
  .measureX 5540 [] [.CZ 4232 4618, .CZ 5583 4618],
  .CX 4232 4618,
  .CX 4256 5583,
  .measureX 5583 [] [.CZ 4233 4619, .CZ 4256 4619],
  .CX 4233 4619,
  .CX 5586 4256,
  .measureX 4256 [] [.CZ 4234 4620, .CZ 5586 4620],
  .CX 4234 4620,
  .CX 5543 5586,
  .measureX 5586 [] [.CZ 4235 4621, .CZ 5543 4621],
  .CX 4235 4621,
  .CX 5538 5543,
  .measureX 5543 [] [.CZ 4236 4622, .CZ 5538 4622],
  .CX 4236 4622,
  .CX 5528 5538,
  .measureX 5538 [] [.CZ 4237 4623, .CZ 5528 4623],
  .CX 4237 4623,
  .CX 5571 5528,
  .measureX 5528 [] [.CZ 4238 4624, .CZ 5571 4624],
  .CX 4238 4624,
  .CX 5582 5571,
  .measureX 5571 [] [.CZ 4239 4625, .CZ 5582 4625],
  .CX 4239 4625,
  .CX 5527 5582,
  .measureX 5582 [] [.CZ 4240 4626, .CZ 5527 4626],
  .CX 4240 4626,
  .CX 5570 5527,
  .measureX 5527 [] [.CZ 4241 4627, .CZ 5570 4627],
  .CX 4241 4627,
  .CX 5026 5570,
  .measureX 5570 [] [.CZ 4242 4628, .CZ 5026 4628],
  .CX 4242 4628,
  .CX 4257 5026,
  .measureX 5026 [] [.CZ 4243 4629, .CZ 4257 4629],
  .CX 4243 4629,
  .CX 4442 4257,
  .measureX 4257 [] [.CZ 4244 4832, .CZ 4442 4832],
  .CX 4244 4832,
  .CX 5103 4442,
  .measureX 4442 [] [.CZ 4245 4886, .CZ 5103 4886],
  .CX 4245 4886,
  .CX 5578 5103,
  .measureX 5103 [] [.CZ 4116 4887, .CZ 5578 4887],
  .CX 4116 4887,
  .CX 5563 5578,
  .measureX 5578 [] [.CZ 4117 4888, .CZ 5563 4888],
  .CX 4117 4888,
  .X 5640,
  .CCX 5031 5640 5542
]

private def reverseLiteral : Program := [
  .measureX 5030 [] [.CZ 5438 4392, .CZ 4251 4392],
  .CX 5438 4392,
  .CX 5637 4251,
  .measureX 4251 [] [.CZ 5439 4391, .CZ 5637 4391],
  .CX 5439 4391,
  .CX 5101 5637,
  .measureX 5637 [] [.CZ 5440 4390, .CZ 5101 4390],
  .CX 5440 4390,
  .CX 5653 5101,
  .measureX 5101 [] [.CZ 5441 4389, .CZ 5653 4389],
  .CX 5441 4389,
  .CX 4255 5653,
  .measureX 5653 [] [.CZ 5442 4388, .CZ 4255 4388],
  .CX 5442 4388,
  .CX 5548 4255,
  .measureX 4255 [] [.CZ 5443 4387, .CZ 5548 4387],
  .CX 5443 4387,
  .CX 4254 5548,
  .measureX 5548 [] [.CZ 5444 4386, .CZ 4254 4386],
  .CX 5444 4386,
  .CX 5563 4254,
  .measureX 4254 [] [.CZ 5445 4385, .CZ 5563 4385],
  .CX 5445 4385,
  .CX 4253 5563,
  .measureX 5563 [] [.CZ 5446 4384, .CZ 4253 4384],
  .CX 5446 4384,
  .CX 5547 4253,
  .measureX 4253 [] [.CZ 5447 4383, .CZ 5547 4383],
  .CX 5447 4383,
  .CX 4252 5547,
  .measureX 5547 [] [.CZ 5448 4382, .CZ 4252 4382],
  .CX 5448 4382,
  .CX 5564 4252,
  .measureX 4252 [] [.CZ 5449 4381, .CZ 5564 4381],
  .CX 5449 4381,
  .CX 5533 5564,
  .measureX 5564 [] [.CZ 5450 4380, .CZ 5533 4380],
  .CX 5450 4380,
  .CX 5535 5533,
  .measureX 5533 [] [.CZ 5451 4379, .CZ 5535 4379],
  .CX 5451 4379,
  .CX 5578 5535,
  .measureX 5535 [] [.CZ 5452 4378, .CZ 5578 4378],
  .CX 5452 4378,
  .CX 5575 5578,
  .measureX 5578 [] [.CZ 5064 4377, .CZ 5575 4377],
  .CX 5064 4377,
  .CX 5532 5575,
  .measureX 5575 [] [.CZ 5065 4376, .CZ 5532 4376],
  .CX 5065 4376,
  .CX 5536 5532,
  .measureX 5532 [] [.CZ 5063 4375, .CZ 5536 4375],
  .CX 5063 4375,
  .CX 5579 5536,
  .measureX 5536 [] [.CZ 5066 4374, .CZ 5579 4374],
  .CX 5066 4374,
  .CX 5574 5579,
  .measureX 5579 [] [.CZ 5062 4373, .CZ 5574 4373],
  .CX 5062 4373,
  .CX 5531 5574,
  .measureX 5574 [] [.CZ 5067 4372, .CZ 5531 4372],
  .CX 5067 4372,
  .CX 5537 5531,
  .measureX 5531 [] [.CZ 5061 4371, .CZ 5537 4371],
  .CX 5061 4371,
  .CX 5580 5537,
  .measureX 5537 [] [.CZ 5068 4370, .CZ 5580 4370],
  .CX 5068 4370,
  .CX 5573 5580,
  .measureX 5580 [] [.CZ 5060 4369, .CZ 5573 4369],
  .CX 5060 4369,
  .CX 5029 5573,
  .measureX 5573 [] [.CZ 5069 4368, .CZ 5029 4368],
  .CX 5069 4368,
  .CX 5577 5029,
  .measureX 5029 [] [.CZ 5059 4367, .CZ 5577 4367],
  .CX 5059 4367,
  .CX 5528 5577,
  .measureX 5577 [] [.CZ 5070 4366, .CZ 5528 4366],
  .CX 5070 4366,
  .CX 5571 5528,
  .measureX 5528 [] [.CZ 5058 4365, .CZ 5571 4365],
  .CX 5058 4365,
  .CX 5582 5571,
  .measureX 5571 [] [.CZ 5071 4364, .CZ 5582 4364],
  .CX 5071 4364,
  .CX 5527 5582,
  .measureX 5582 [] [.CZ 5057 4363, .CZ 5527 4363],
  .CX 5057 4363,
  .CX 5570 5527,
  .measureX 5527 [] [.CZ 5072 4362, .CZ 5570 4362],
  .CX 5072 4362,
  .CX 5545 5570,
  .measureX 5570 [] [.CZ 5056 4361, .CZ 5545 4361],
  .CX 5056 4361,
  .CX 5654 5545,
  .measureX 5545 [] [.CZ 5073 4360, .CZ 5654 4360],
  .CX 5073 4360,
  .CX 5639 5654,
  .measureX 5654 [] [.CZ 5055 4359, .CZ 5639 4359],
  .CX 5055 4359,
  .CX 5650 5639,
  .measureX 5639 [] [.CZ 5074 4358, .CZ 5650 4358],
  .CX 5074 4358,
  .CX 5651 5650,
  .measureX 5650 [] [.CZ 5054 4357, .CZ 5651 4357],
  .CX 5054 4357,
  .CX 5652 5651,
  .measureX 5651 [] [.CZ 5075 4356, .CZ 5652 4356],
  .CX 5075 4356,
  .CX 5645 5652,
  .measureX 5652 [] [.CZ 5053 4355, .CZ 5645 4355],
  .CX 5053 4355,
  .CX 5646 5645,
  .measureX 5645 [] [.CZ 5076 4354, .CZ 5646 4354],
  .CX 5076 4354,
  .CX 5647 5646,
  .measureX 5646 [] [.CZ 5052 4353, .CZ 5647 4353],
  .CX 5052 4353,
  .CX 5648 5647,
  .measureX 5647 [] [.CZ 5077 4352, .CZ 5648 4352],
  .CX 5077 4352,
  .CX 5649 5648,
  .measureX 5648 [] [.CZ 5051 4351, .CZ 5649 4351],
  .CX 5051 4351,
  .CX 5644 5649,
  .measureX 5649 [] [.CZ 5078 4350, .CZ 5644 4350],
  .CX 5078 4350,
  .CX 5643 5644,
  .measureX 5644 [] [.CZ 5050 4349, .CZ 5643 4349],
  .CX 5050 4349,
  .CX 5642 5643,
  .measureX 5643 [] [.CZ 5079 4348, .CZ 5642 4348],
  .CX 5079 4348,
  .CX 5538 5642,
  .measureX 5642 [] [.CZ 5049 4347, .CZ 5538 4347],
  .CX 5049 4347,
  .CX 5583 5538,
  .measureX 5538 [] [.CZ 5080 4346, .CZ 5583 4346],
  .CX 5080 4346,
  .CX 4259 5583,
  .measureX 5583 [] [.CZ 5048 4345, .CZ 4259 4345],
  .CX 5048 4345,
  .CX 4260 4259,
  .measureX 4259 [] [.CZ 5081 4344, .CZ 4260 4344],
  .CX 5081 4344,
  .CX 4261 4260,
  .measureX 4260 [] [.CZ 5047 4343, .CZ 4261 4343],
  .CX 5047 4343,
  .CX 4262 4261,
  .measureX 4261 [] [.CZ 5082 4342, .CZ 4262 4342],
  .CX 5082 4342,
  .CX 5539 4262,
  .measureX 4262 [] [.CZ 5046 4341, .CZ 5539 4341],
  .CX 5046 4341,
  .CX 5540 5539,
  .measureX 5539 [] [.CZ 5083 4340, .CZ 5540 4340],
  .CX 5083 4340,
  .CX 5128 5540,
  .measureX 5540 [] [.CZ 5045 4339, .CZ 5128 4339],
  .CX 5045 4339,
  .CX 5530 5128,
  .measureX 5128 [] [.CZ 5084 4338, .CZ 5530 4338],
  .CX 5084 4338,
  .CX 5546 5530,
  .measureX 5530 [] [.CZ 5044 4337, .CZ 5546 4337],
  .CX 5044 4337,
  .CX 5523 5546,
  .measureX 5546 [] [.CZ 5085 4336, .CZ 5523 4336],
  .CX 5085 4336,
  .CX 5565 5523,
  .measureX 5523 [] [.CZ 5043 4335, .CZ 5565 4335],
  .CX 5043 4335,
  .CX 5589 5565,
  .measureX 5565 [] [.CZ 5086 4334, .CZ 5589 4334],
  .CX 5086 4334,
  .CX 5655 5589,
  .measureX 5589 [] [.CZ 5042 4333, .CZ 5655 4333],
  .CX 5042 4333,
  .CX 5588 5655,
  .measureX 5655 [] [.CZ 5087 4332, .CZ 5588 4332],
  .CX 5087 4332,
  .CX 5566 5588,
  .measureX 5588 [] [.CZ 5041 4331, .CZ 5566 4331],
  .CX 5041 4331,
  .CX 5587 5566,
  .measureX 5566 [] [.CZ 5088 4330, .CZ 5587 4330],
  .CX 5088 4330,
  .CX 5544 5587,
  .measureX 5587 [] [.CZ 5040 4329, .CZ 5544 4329],
  .CX 5040 4329,
  .CX 5524 5544,
  .measureX 5544 [] [.CZ 5089 4328, .CZ 5524 4328],
  .CX 5089 4328,
  .CX 5567 5524,
  .measureX 5524 [] [.CZ 5039 4327, .CZ 5567 4327],
  .CX 5039 4327,
  .CX 5584 5567,
  .measureX 5567 [] [.CZ 5090 4326, .CZ 5584 4326],
  .CX 5090 4326,
  .CX 5028 5584,
  .measureX 5584 [] [.CZ 5038 4325, .CZ 5028 4325],
  .CX 5038 4325,
  .CX 5640 5028,
  .measureX 5028 [] [.CZ 5091 4324, .CZ 5640 4324],
  .CX 5091 4324,
  .CX 5569 5640,
  .measureX 5640 [] [.CZ 5037 4323, .CZ 5569 4323],
  .CX 5037 4323,
  .CX 5526 5569,
  .measureX 5569 [] [.CZ 5092 4322, .CZ 5526 4322],
  .CX 5092 4322,
  .CX 5542 5526,
  .measureX 5526 [] [.CZ 5036 4321, .CZ 5542 4321],
  .CX 5036 4321,
  .CX 5521 5542,
  .measureX 5542 [] [.CZ 5093 4320, .CZ 5521 4320],
  .CX 5093 4320,
  .CX 5522 5521,
  .measureX 5521 [] [.CZ 5035 4319, .CZ 5522 4319],
  .CX 5035 4319,
  .CX 5525 5522,
  .measureX 5522 [] [.CZ 5094 4318, .CZ 5525 4318],
  .CX 5094 4318,
  .CX 5543 5525,
  .measureX 5525 [] [.CZ 5034 4317, .CZ 5543 4317],
  .CX 5034 4317,
  .CX 5586 5543,
  .measureX 5543 [] [.CZ 5095 4316, .CZ 5586 4316],
  .CX 5095 4316,
  .CX 4256 5586,
  .measureX 5586 [] [.CZ 5033 4315, .CZ 4256 4315],
  .CX 5033 4315,
  .CX 5534 4256,
  .measureX 4256 [] [.CZ 5096 4314, .CZ 5534 4314],
  .CX 5096 4314,
  .CX 5529 5534,
  .measureX 5534 [] [.CZ 5032 4313, .CZ 5529 4313],
  .CX 5032 4313,
  .measureX 5529 [] [.CZ 5031 4312],
  .CX 5031 4312,
  .X 4312,
  .X 4313,
  .X 4314,
  .X 4315,
  .X 4316,
  .X 4317,
  .X 4318,
  .X 4319,
  .X 4320,
  .X 4321,
  .X 4322,
  .X 4323,
  .X 4324,
  .X 4325,
  .X 4326,
  .X 4327,
  .X 4328,
  .X 4329,
  .X 4330,
  .X 4331,
  .X 4332,
  .X 4333,
  .X 4334,
  .X 4335,
  .X 4336,
  .X 4337,
  .X 4338,
  .X 4339,
  .X 4340,
  .X 4341,
  .X 4342,
  .X 4343,
  .X 4344,
  .X 4345,
  .X 4346,
  .X 4347,
  .X 4348,
  .X 4349,
  .X 4350,
  .X 4351,
  .X 4352,
  .X 4353,
  .X 4354,
  .X 4355,
  .X 4356,
  .X 4357,
  .X 4358,
  .X 4359,
  .X 4360,
  .X 4361,
  .X 4362,
  .X 4363,
  .X 4364,
  .X 4365,
  .X 4366,
  .X 4367,
  .X 4368,
  .X 4369,
  .X 4370,
  .X 4371,
  .X 4372,
  .X 4373,
  .X 4374,
  .X 4375,
  .X 4376,
  .X 4377,
  .X 4378,
  .X 4379,
  .X 4380,
  .X 4381,
  .X 4382,
  .X 4383,
  .X 4384,
  .X 4385,
  .X 4386,
  .X 4387,
  .X 4388,
  .X 4389,
  .X 4390,
  .X 4391,
  .X 4392,
  .X 4393,
  .X 4312,
  .X 4313,
  .X 4314,
  .X 4315,
  .X 4316,
  .X 4317,
  .X 4318,
  .X 4319,
  .X 4320,
  .X 4321,
  .X 4322,
  .X 4323,
  .X 4324,
  .X 4325,
  .X 4326,
  .X 4327,
  .X 4328,
  .X 4329,
  .X 4330,
  .X 4331,
  .X 4332,
  .X 4333,
  .X 4334,
  .X 4335,
  .X 4336,
  .X 4337,
  .X 4338,
  .X 4339,
  .X 4340,
  .X 4341,
  .X 4342,
  .X 4343,
  .X 4344,
  .X 4345,
  .X 4346,
  .X 4347,
  .X 4348,
  .X 4349,
  .X 4350,
  .X 4351,
  .X 4352,
  .X 4353,
  .X 4354,
  .X 4355,
  .X 4356,
  .X 4357,
  .X 4358,
  .X 4359,
  .X 4360,
  .X 4361,
  .X 4362,
  .X 4363,
  .X 4364,
  .X 4365,
  .X 4366,
  .X 4367,
  .X 4368,
  .X 4369,
  .X 4370,
  .X 4371,
  .X 4372,
  .X 4373,
  .X 4374,
  .X 4375,
  .X 4376,
  .X 4377,
  .X 4378,
  .X 4379,
  .X 4380,
  .X 4381,
  .X 4382,
  .X 4383,
  .X 4384,
  .X 4385,
  .X 4386,
  .X 4387,
  .X 4388,
  .X 4389,
  .X 4390,
  .X 4391,
  .X 4392,
  .X 4393,
  .X 4394,
  .X 4395,
  .X 4396,
  .X 4397,
  .X 4398,
  .X 4399,
  .X 4400,
  .X 4401,
  .X 4402,
  .X 4403,
  .X 4404,
  .X 4405,
  .X 4406,
  .X 4407,
  .X 4408,
  .X 4409,
  .X 4410,
  .X 4411,
  .X 4412,
  .X 4413,
  .X 4414,
  .X 4415,
  .X 4416,
  .X 4417,
  .X 4418,
  .X 4419,
  .X 4420,
  .X 4421,
  .X 4422,
  .X 4423,
  .X 4424,
  .X 4425,
  .X 4426,
  .X 4427,
  .X 4428,
  .X 4429,
  .X 4430,
  .X 4431,
  .X 4432,
  .X 4433,
  .X 4434,
  .X 4435,
  .X 4436,
  .X 4437,
  .X 4438,
  .X 4439,
  .X 4440,
  .X 4441,
  .X 4442,
  .X 5030,
  .X 4251,
  .X 5031,
  .X 5032,
  .X 5096,
  .X 5033,
  .X 5095,
  .X 5034,
  .X 5094,
  .X 5035,
  .X 5093,
  .X 5036,
  .X 5092,
  .X 5037,
  .X 5091,
  .X 5038,
  .X 5090,
  .X 5039,
  .X 5089,
  .X 5040,
  .X 5088,
  .X 5041,
  .X 5087,
  .X 5042,
  .X 5086,
  .X 5043,
  .X 5085,
  .X 5044,
  .X 5084,
  .X 5045,
  .X 5083,
  .X 5046,
  .X 5082,
  .X 5047,
  .X 5081,
  .X 5048,
  .X 5080,
  .X 5049,
  .X 5079,
  .X 5050,
  .X 5078,
  .X 5051,
  .X 5077,
  .X 5052,
  .X 5076,
  .X 5053,
  .X 5075,
  .X 5054,
  .X 5074,
  .X 5055,
  .X 5073,
  .X 5056,
  .X 5072,
  .X 5057,
  .X 5071,
  .X 5058,
  .X 5070,
  .X 5059,
  .X 5069,
  .X 5060,
  .X 5068,
  .X 5061,
  .X 5067,
  .X 5062,
  .X 5066,
  .X 5063,
  .X 5065,
  .X 5064,
  .X 5452,
  .X 5451,
  .X 5450,
  .X 5449,
  .X 5448,
  .X 5447,
  .X 5446,
  .X 5445,
  .X 5444,
  .X 5443,
  .X 5442,
  .X 5441,
  .X 5440,
  .X 5439,
  .X 5438,
  .X 5437,
  .X 5436,
  .X 5435,
  .X 5434,
  .X 5433,
  .X 5432,
  .X 5431,
  .X 5430,
  .X 5429,
  .X 5428,
  .X 5427,
  .X 5426,
  .X 5425,
  .X 5424,
  .X 5423,
  .X 5422,
  .X 5421,
  .X 5420,
  .X 5419,
  .X 5418,
  .X 5417,
  .X 5416,
  .X 5415,
  .X 5414,
  .X 5413,
  .X 5412,
  .X 5411,
  .X 5410,
  .X 5409,
  .X 5408,
  .X 5407,
  .X 5406,
  .X 5405,
  .X 5404,
  .X 5403,
  .X 5402,
  .X 5399,
  .X 5143,
  .X 5142,
  .X 5141,
  .X 5140,
  .X 5139,
  .X 5138,
  .X 5137,
  .X 5136,
  .X 5135,
  .X 5134,
  .X 5133,
  .X 5132,
  .X 5131,
  .X 5440,
  .X 5439,
  .X 5438,
  .X 5437,
  .X 5436,
  .X 5435,
  .X 5434,
  .X 5433,
  .X 5432,
  .X 5431,
  .X 5430,
  .X 5429,
  .X 5428,
  .X 5427,
  .X 5426,
  .X 5425,
  .X 5424,
  .X 5423,
  .X 5422,
  .X 5421,
  .X 5420,
  .X 5419,
  .X 5418,
  .X 5417,
  .X 5416,
  .X 5415,
  .X 5414,
  .X 5413,
  .X 5412,
  .X 5411,
  .X 5410,
  .X 5409,
  .X 5408,
  .X 5407,
  .X 5406,
  .X 5405,
  .X 5404,
  .X 5403,
  .X 5402,
  .X 5399,
  .X 5143,
  .X 5142,
  .X 5141,
  .X 5140,
  .X 5139,
  .X 5138,
  .X 5137,
  .X 5136,
  .X 5135,
  .X 5134,
  .X 5133,
  .X 5132,
  .X 5131,
  .CX 5130 4392,
  .CX 5130 5440,
  .CCX 4392 5440 5637,
  .CX 5130 5637,
  .CX 5130 4392,
  .CX 5637 4393,
  .CX 5637 5439,
  .CCX 4393 5439 5101,
  .CX 5637 5101,
  .CX 5637 4393,
  .CX 5101 4394,
  .CX 5101 5438,
  .CCX 4394 5438 5653,
  .CX 5101 5653,
  .CX 5101 4394,
  .CX 5653 4395,
  .CX 5653 5437,
  .CCX 4395 5437 4255,
  .CX 5653 4255,
  .CX 5653 4395,
  .CX 4255 4396,
  .CX 4255 5436,
  .CCX 4396 5436 5548,
  .CX 4255 5548,
  .CX 4255 4396,
  .CX 5548 4397,
  .CX 5548 5435,
  .CCX 4397 5435 4254,
  .CX 5548 4254,
  .CX 5548 4397,
  .CX 4254 4398,
  .CX 4254 5434,
  .CCX 4398 5434 5563,
  .CX 4254 5563,
  .CX 4254 4398,
  .CX 5563 4399,
  .CX 5563 5433,
  .CCX 4399 5433 4253,
  .CX 5563 4253,
  .CX 5563 4399,
  .CX 4253 4400,
  .CX 4253 5432,
  .CCX 4400 5432 5547,
  .CX 4253 5547,
  .CX 4253 4400,
  .CX 5547 4401,
  .CX 5547 5431,
  .CCX 4401 5431 4252,
  .CX 5547 4252,
  .CX 5547 4401,
  .CX 4252 4402,
  .CX 4252 5430,
  .CCX 4402 5430 5564,
  .CX 4252 5564,
  .CX 4252 4402,
  .CX 5564 4403,
  .CX 5564 5429,
  .CCX 4403 5429 5533,
  .CX 5564 5533,
  .CX 5564 4403,
  .CX 5533 4404,
  .CX 5533 5428,
  .CCX 4404 5428 5535,
  .CX 5533 5535,
  .CX 5533 4404,
  .CX 5535 4405,
  .CX 5535 5427,
  .CCX 4405 5427 5578,
  .CX 5535 5578,
  .CX 5535 4405,
  .CX 5578 4406,
  .CX 5578 5426,
  .CCX 4406 5426 5575,
  .CX 5578 5575,
  .CX 5578 4406,
  .CX 5575 4407,
  .CX 5575 5425,
  .CCX 4407 5425 5532,
  .CX 5575 5532,
  .CX 5575 4407,
  .CX 5532 4408,
  .CX 5532 5424,
  .CCX 4408 5424 5536,
  .CX 5532 5536,
  .CX 5532 4408,
  .CX 5536 4409,
  .CX 5536 5423,
  .CCX 4409 5423 5579,
  .CX 5536 5579,
  .CX 5536 4409,
  .CX 5579 4410,
  .CX 5579 5422,
  .CCX 4410 5422 5574,
  .CX 5579 5574,
  .CX 5579 4410,
  .CX 5574 4411,
  .CX 5574 5421,
  .CCX 4411 5421 5531,
  .CX 5574 5531,
  .CX 5574 4411,
  .CX 5531 4412,
  .CX 5531 5420,
  .CCX 4412 5420 5537,
  .CX 5531 5537,
  .CX 5531 4412,
  .CX 5537 4413,
  .CX 5537 5419,
  .CCX 4413 5419 5580,
  .CX 5537 5580,
  .CX 5537 4413,
  .CX 5580 4414,
  .CX 5580 5418,
  .CCX 4414 5418 5573,
  .CX 5580 5573,
  .CX 5580 4414,
  .CX 5573 4415,
  .CX 5573 5417,
  .CCX 4415 5417 5029,
  .CX 5573 5029,
  .CX 5573 4415,
  .CX 5029 4416,
  .CX 5029 5416,
  .CCX 4416 5416 5577,
  .CX 5029 5577,
  .CX 5029 4416,
  .CX 5577 4417,
  .CX 5577 5415,
  .CCX 4417 5415 5528,
  .CX 5577 5528,
  .CX 5577 4417,
  .CX 5528 4418,
  .CX 5528 5414,
  .CCX 4418 5414 5571,
  .CX 5528 5571,
  .CX 5528 4418,
  .CX 5571 4419,
  .CX 5571 5413,
  .CCX 4419 5413 5582,
  .CX 5571 5582,
  .CX 5571 4419,
  .CX 5582 4420,
  .CX 5582 5412,
  .CCX 4420 5412 5527,
  .CX 5582 5527,
  .CX 5582 4420,
  .CX 5527 4421,
  .CX 5527 5411,
  .CCX 4421 5411 5570,
  .CX 5527 5570,
  .CX 5527 4421,
  .CX 5570 4422,
  .CX 5570 5410,
  .CCX 4422 5410 5545,
  .CX 5570 5545,
  .CX 5570 4422,
  .CX 5545 4423,
  .CX 5545 5409,
  .CCX 4423 5409 5654,
  .CX 5545 5654,
  .CX 5545 4423,
  .CX 5654 4424,
  .CX 5654 5408,
  .CCX 4424 5408 5639,
  .CX 5654 5639,
  .CX 5654 4424,
  .CX 5639 4425,
  .CX 5639 5407,
  .CCX 4425 5407 5650,
  .CX 5639 5650,
  .CX 5639 4425,
  .CX 5650 4426,
  .CX 5650 5406,
  .CCX 4426 5406 5651,
  .CX 5650 5651,
  .CX 5650 4426,
  .CX 5651 4427,
  .CX 5651 5405,
  .CCX 4427 5405 5652,
  .CX 5651 5652,
  .CX 5651 4427,
  .CX 5652 4428,
  .CX 5652 5404,
  .CCX 4428 5404 5645,
  .CX 5652 5645,
  .CX 5652 4428,
  .CX 5645 4429,
  .CX 5645 5403,
  .CCX 4429 5403 5646,
  .CX 5645 5646,
  .CX 5645 4429,
  .CX 5646 4430,
  .CX 5646 5402,
  .CCX 4430 5402 5647,
  .CX 5646 5647,
  .CX 5646 4430,
  .CX 5647 4431,
  .CX 5647 5399,
  .CCX 4431 5399 5648,
  .CX 5647 5648,
  .CX 5647 4431,
  .CX 5648 4432,
  .CX 5648 5143,
  .CCX 4432 5143 5649,
  .CX 5648 5649,
  .CX 5648 4432,
  .CX 5649 4433,
  .CX 5649 5142,
  .CCX 4433 5142 5644,
  .CX 5649 5644,
  .CX 5649 4433,
  .CX 5644 4434,
  .CX 5644 5141,
  .CCX 4434 5141 5643,
  .CX 5644 5643,
  .CX 5644 4434,
  .CX 5643 4435,
  .CX 5643 5140,
  .CCX 4435 5140 5642,
  .CX 5643 5642,
  .CX 5643 4435,
  .CX 5642 4436,
  .CX 5642 5139,
  .CCX 4436 5139 5538,
  .CX 5642 5538,
  .CX 5642 4436,
  .CX 5538 4437,
  .CX 5538 5138,
  .CCX 4437 5138 5583,
  .CX 5538 5583,
  .CX 5538 4437,
  .CX 5583 4438,
  .CX 5583 5137,
  .CCX 4438 5137 4259,
  .CX 5583 4259,
  .CX 5583 4438,
  .CX 4259 4439,
  .CX 4259 5136,
  .CCX 4439 5136 4260,
  .CX 4259 4260,
  .CX 4259 4439,
  .CX 4260 4440,
  .CX 4260 5135,
  .CCX 4440 5135 4261,
  .CX 4260 4261,
  .CX 4260 4440,
  .CX 4261 4441,
  .CX 4261 5134,
  .CCX 4441 5134 4262,
  .CX 4261 4262,
  .CX 4261 4441,
  .CX 4262 4442,
  .CX 4262 5133,
  .CCX 4442 5133 5539,
  .CX 4262 5539,
  .CX 4262 4442,
  .CCX 5539 5132 5540,
  .CX 5540 5131,
  .measureX 5540 [] [.CZ 5539 5132],
  .CX 5539 5132,
  .CX 4262 5539,
  .measureX 5539 [] [.CZ 4442 5133, .CZ 4262 5133],
  .CX 4442 5133,
  .CX 4261 4262,
  .measureX 4262 [] [.CZ 4441 5134, .CZ 4261 5134],
  .CX 4441 5134,
  .CX 4260 4261,
  .measureX 4261 [] [.CZ 4440 5135, .CZ 4260 5135],
  .CX 4440 5135,
  .CX 4259 4260,
  .measureX 4260 [] [.CZ 4439 5136, .CZ 4259 5136],
  .CX 4439 5136,
  .CX 5583 4259,
  .measureX 4259 [] [.CZ 4438 5137, .CZ 5583 5137],
  .CX 4438 5137,
  .CX 5538 5583,
  .measureX 5583 [] [.CZ 4437 5138, .CZ 5538 5138],
  .CX 4437 5138,
  .CX 5642 5538,
  .measureX 5538 [] [.CZ 4436 5139, .CZ 5642 5139],
  .CX 4436 5139,
  .CX 5643 5642,
  .measureX 5642 [] [.CZ 4435 5140, .CZ 5643 5140],
  .CX 4435 5140,
  .CX 5644 5643,
  .measureX 5643 [] [.CZ 4434 5141, .CZ 5644 5141],
  .CX 4434 5141,
  .CX 5649 5644,
  .measureX 5644 [] [.CZ 4433 5142, .CZ 5649 5142],
  .CX 4433 5142,
  .CX 5648 5649,
  .measureX 5649 [] [.CZ 4432 5143, .CZ 5648 5143],
  .CX 4432 5143,
  .CX 5647 5648,
  .measureX 5648 [] [.CZ 4431 5399, .CZ 5647 5399],
  .CX 4431 5399,
  .CX 5646 5647,
  .measureX 5647 [] [.CZ 4430 5402, .CZ 5646 5402],
  .CX 4430 5402,
  .CX 5645 5646,
  .measureX 5646 [] [.CZ 4429 5403, .CZ 5645 5403],
  .CX 4429 5403,
  .CX 5652 5645,
  .measureX 5645 [] [.CZ 4428 5404, .CZ 5652 5404],
  .CX 4428 5404,
  .CX 5651 5652,
  .measureX 5652 [] [.CZ 4427 5405, .CZ 5651 5405],
  .CX 4427 5405,
  .CX 5650 5651,
  .measureX 5651 [] [.CZ 4426 5406, .CZ 5650 5406],
  .CX 4426 5406,
  .CX 5639 5650,
  .measureX 5650 [] [.CZ 4425 5407, .CZ 5639 5407],
  .CX 4425 5407,
  .CX 5654 5639,
  .measureX 5639 [] [.CZ 4424 5408, .CZ 5654 5408],
  .CX 4424 5408,
  .CX 5545 5654,
  .measureX 5654 [] [.CZ 4423 5409, .CZ 5545 5409],
  .CX 4423 5409,
  .CX 5570 5545,
  .measureX 5545 [] [.CZ 4422 5410, .CZ 5570 5410],
  .CX 4422 5410,
  .CX 5527 5570,
  .measureX 5570 [] [.CZ 4421 5411, .CZ 5527 5411],
  .CX 4421 5411,
  .CX 5582 5527,
  .measureX 5527 [] [.CZ 4420 5412, .CZ 5582 5412],
  .CX 4420 5412,
  .CX 5571 5582,
  .measureX 5582 [] [.CZ 4419 5413, .CZ 5571 5413],
  .CX 4419 5413,
  .CX 5528 5571,
  .measureX 5571 [] [.CZ 4418 5414, .CZ 5528 5414],
  .CX 4418 5414,
  .CX 5577 5528,
  .measureX 5528 [] [.CZ 4417 5415, .CZ 5577 5415],
  .CX 4417 5415,
  .CX 5029 5577,
  .measureX 5577 [] [.CZ 4416 5416, .CZ 5029 5416],
  .CX 4416 5416,
  .CX 5573 5029,
  .measureX 5029 [] [.CZ 4415 5417, .CZ 5573 5417],
  .CX 4415 5417,
  .CX 5580 5573,
  .measureX 5573 [] [.CZ 4414 5418, .CZ 5580 5418],
  .CX 4414 5418,
  .CX 5537 5580,
  .measureX 5580 [] [.CZ 4413 5419, .CZ 5537 5419],
  .CX 4413 5419,
  .CX 5531 5537,
  .measureX 5537 [] [.CZ 4412 5420, .CZ 5531 5420],
  .CX 4412 5420,
  .CX 5574 5531,
  .measureX 5531 [] [.CZ 4411 5421, .CZ 5574 5421],
  .CX 4411 5421,
  .CX 5579 5574,
  .measureX 5574 [] [.CZ 4410 5422, .CZ 5579 5422],
  .CX 4410 5422,
  .CX 5536 5579,
  .measureX 5579 [] [.CZ 4409 5423, .CZ 5536 5423],
  .CX 4409 5423,
  .CX 5532 5536,
  .measureX 5536 [] [.CZ 4408 5424, .CZ 5532 5424],
  .CX 4408 5424,
  .CX 5575 5532,
  .measureX 5532 [] [.CZ 4407 5425, .CZ 5575 5425],
  .CX 4407 5425,
  .CX 5578 5575,
  .measureX 5575 [] [.CZ 4406 5426, .CZ 5578 5426],
  .CX 4406 5426,
  .CX 5535 5578,
  .measureX 5578 [] [.CZ 4405 5427, .CZ 5535 5427],
  .CX 4405 5427,
  .CX 5533 5535,
  .measureX 5535 [] [.CZ 4404 5428, .CZ 5533 5428],
  .CX 4404 5428,
  .CX 5564 5533,
  .measureX 5533 [] [.CZ 4403 5429, .CZ 5564 5429],
  .CX 4403 5429,
  .CX 4252 5564,
  .measureX 5564 [] [.CZ 4402 5430, .CZ 4252 5430],
  .CX 4402 5430,
  .CX 5547 4252,
  .measureX 4252 [] [.CZ 4401 5431, .CZ 5547 5431],
  .CX 4401 5431,
  .CX 4253 5547,
  .measureX 5547 [] [.CZ 4400 5432, .CZ 4253 5432],
  .CX 4400 5432,
  .CX 5563 4253,
  .measureX 4253 [] [.CZ 4399 5433, .CZ 5563 5433],
  .CX 4399 5433,
  .CX 4254 5563,
  .measureX 5563 [] [.CZ 4398 5434, .CZ 4254 5434],
  .CX 4398 5434,
  .CX 5548 4254,
  .measureX 4254 [] [.CZ 4397 5435, .CZ 5548 5435],
  .CX 4397 5435,
  .CX 4255 5548,
  .measureX 5548 [] [.CZ 4396 5436, .CZ 4255 5436],
  .CX 4396 5436,
  .CX 5653 4255,
  .measureX 4255 [] [.CZ 4395 5437, .CZ 5653 5437],
  .CX 4395 5437,
  .CX 5101 5653,
  .measureX 5653 [] [.CZ 4394 5438, .CZ 5101 5438],
  .CX 4394 5438,
  .CX 5637 5101,
  .measureX 5101 [] [.CZ 4393 5439, .CZ 5637 5439],
  .CX 4393 5439,
  .CX 5130 5637,
  .measureX 5637 [] [.CZ 4392 5440, .CZ 5130 5440],
  .CX 4392 5440,
  .X 5440,
  .X 5439,
  .X 5438,
  .X 5437,
  .X 5436,
  .X 5435,
  .X 5434,
  .X 5433,
  .X 5432,
  .X 5431,
  .X 5430,
  .X 5429,
  .X 5428,
  .X 5427,
  .X 5426,
  .X 5425,
  .X 5424,
  .X 5423,
  .X 5422,
  .X 5421,
  .X 5420,
  .X 5419,
  .X 5418,
  .X 5417,
  .X 5416,
  .X 5415,
  .X 5414,
  .X 5413,
  .X 5412,
  .X 5411,
  .X 5410,
  .X 5409,
  .X 5408,
  .X 5407,
  .X 5406,
  .X 5405,
  .X 5404,
  .X 5403,
  .X 5402,
  .X 5399,
  .X 5143,
  .X 5142,
  .X 5141,
  .X 5140,
  .X 5139,
  .X 5138,
  .X 5137,
  .X 5136,
  .X 5135,
  .X 5134,
  .X 5133,
  .X 5132,
  .X 5131,
  .X 5030,
  .X 4251,
  .X 5031,
  .X 5032,
  .X 5096,
  .X 5033,
  .X 5095,
  .X 5034,
  .X 5094,
  .X 5035,
  .X 5093,
  .X 5036,
  .X 5092,
  .X 5037,
  .X 5091,
  .X 5038,
  .X 5090,
  .X 5039,
  .X 5089,
  .X 5040,
  .X 5088,
  .X 5041,
  .X 5087,
  .X 5042,
  .X 5086,
  .X 5043,
  .X 5085,
  .X 5044,
  .X 5084,
  .X 5045,
  .X 5083,
  .X 5046,
  .X 5082,
  .X 5047,
  .X 5081,
  .X 5048,
  .X 5080,
  .X 5049,
  .X 5079,
  .X 5050,
  .X 5078,
  .X 5051,
  .X 5077,
  .X 5052,
  .X 5076,
  .X 5053,
  .X 5075,
  .X 5054,
  .X 5074,
  .X 5055,
  .X 5073,
  .X 5056,
  .X 5072,
  .X 5057,
  .X 5071,
  .X 5058,
  .X 5070,
  .X 5059,
  .X 5069,
  .X 5060,
  .X 5068,
  .X 5061,
  .X 5067,
  .X 5062,
  .X 5066,
  .X 5063,
  .X 5065,
  .X 5064,
  .X 5452,
  .X 5451,
  .X 5450,
  .X 5449,
  .X 5448,
  .X 5447,
  .X 5446,
  .X 5445,
  .X 5444,
  .X 5443,
  .X 5442,
  .X 5441,
  .CCX 4312 5030 5540,
  .CX 5540 4313,
  .CX 5540 4251,
  .CCX 4313 4251 5539
]


private theorem forward1Window : window exactWindows.1.first 1031 418 = forward1Literal := by
  unfold window
  decide +kernel

private theorem forward1Saved : WindowSaves exactWindows.1.first 1031 418 1 := by
  unfold WindowSaves
  rw [forward1Window]
  decide +kernel


private theorem forward2Window : window exactWindows.1.second 1020 413 = forward2Literal := by
  unfold window
  decide +kernel

private theorem forward2Saved : WindowSaves exactWindows.1.second 1020 413 1 := by
  unfold WindowSaves
  rw [forward2Window]
  decide +kernel


private theorem forward3Window : window exactWindows.1.third 902 300 = forward3Literal := by
  unfold window
  decide +kernel

private theorem forward3Saved : WindowSaves exactWindows.1.third 902 300 1 := by
  unfold WindowSaves
  rw [forward3Window]
  decide +kernel


private theorem foldWindow : window exactParts.foldFwd 8050 178 = foldLiteral := by
  unfold window
  decide +kernel

private theorem foldSaved : WindowSaves exactParts.foldFwd 8050 178 1 := by
  unfold WindowSaves
  rw [foldWindow]
  decide +kernel


private theorem reverseWindow : window exactWindows.2.pair 1104 1189 = reverseLiteral := by
  unfold window
  decide +kernel

private theorem reverseSaved : WindowSaves exactWindows.2.pair 1104 1189 2 := by
  unfold WindowSaves
  rw [reverseWindow]
  decide +kernel


private theorem actualCoreRefinement : Refinement placedToom4 (optimizedCore exactParts) 6 := by
  have hShape := coreWindows_shape toom4Out toom4M toom4G cleanPool1005 4 true
  have hF : Refinement exactParts.interpFwd exactWindows.1.optimized 3 :=
    Eq.mpr (congrArg (fun p => Refinement p exactWindows.1.optimized 3) hShape.1)
      (exactWindows.1.refinement forward1Saved forward2Saved forward3Saved)
  have hR : Refinement exactParts.interpRev exactWindows.2.optimized 2 :=
    Eq.mpr (congrArg (fun p => Refinement p exactWindows.2.optimized 2) hShape.2)
      (exactWindows.2.refinement reverseSaved)
  exact stages_refinement exactParts.leavesMakeFull exactParts.interpFwd exactWindows.1.optimized
    exactParts.cascadeFwd exactParts.foldFwd exactParts.qprogTq exactParts.foldRev
    exactParts.cascadeRev exactParts.interpRev exactWindows.2.optimized exactParts.leavesClearFull
    hF foldSaved hR

private structure RevLeadBlocks where
  casPrefix : Program
  casTail : Program
  b23 : Program
  b22 : Program
  bRest : Program

private def RevLeadBlocks.casOriginal (r : RevLeadBlocks) : Program :=
  r.casPrefix ++ r.casTail

private def RevLeadBlocks.beforeOriginal (r : RevLeadBlocks) : Program :=
  r.b23 ++ r.b22 ++ r.bRest

private def eAllF : KnownBit4.Env4 := ⟨some false, some false, some false, some false⟩
private def eNo0 : KnownBit4.Env4 := ⟨none, some false, some false, some false⟩
private def eTail : KnownBit4.Env4 := ⟨none, none, none, some false⟩

private def RevLeadBlocks.optimized (r : RevLeadBlocks) : Program :=
  r.casPrefix ++ r.casTail ++
    KnownBit4.compile4 4257 4442 5026 5530 eAllF r.b23 ++
    KnownBit4.compile4 4257 4442 5026 5530 eAllF r.b22 ++
    KnownBit4.compile4 4257 4442 5026 5530 eNo0 r.bRest

private def revLeadBlocks (y3_0 : Wire) (I : InterpRegs) (C : CascadeState)
    (K : InterpKept) (pool42 : Pool) : RevLeadBlocks :=
  let (cp6, cp1) := addKBCRev (slice I.c5Hi 63 128) C.c6 C.kc6 none none pool42
  let cp2 := release [C.c6_0, C.c6_1] cp1
  let (cp5, cp3) := addKBCRev (slice I.c4 65 130) I.c5Hi C.kc5 none none cp2
  let (cp4, cp4p) := addKBCRev (slice I.c3 64 130) I.c4 C.kc4 none none cp3
  let (cp3g, cp5p) := addKBCRev (slice I.c2 64 130) I.c3 C.kc3 none none cp4p
  let (cp2g, cp6p) := addKBCRev (slice I.c1Hi 63 128) I.c2 C.kc2 (some C.k1) none cp5p
  let (cs62, cp6a) := alloc 62 cp6p
  let cp1g := subGidney (slice I.r0Hi 62 125) (slice I.c1Hi 0 63) cs62 none (some C.k1)
  let pool := release1 C.k1 (release cs62 cp6a)
  let r0Hi := I.r0Hi; let r6Hi := I.r6Hi
  let r4 := I.c1Hi; let r1 := I.c2; let r2 := I.c3; let r3 := I.c4; let r5 := I.c5Hi
  let (r5, p1) := grow r5 2 pool
  let (r5, p2) := lshiftAlloc r5 1 p1
  let (z0, p3) := alloc1 p2
  let (p23g, p4) := rsubKBCRev (z0 :: r4) r5 K.k23 p3
  let p5 := release1 z0 p4
  let (r4, p6) := grow r4 1 p5
  let (r4, p7) := lshiftAlloc r4 2 p6
  let (p22g, p8) := addKBCRev r5 r4 K.k22 none none p7
  let (r4, p9) := shrinkTop r4 1 p8
  let (r2, p10) := grow r2 1 p9
  let (p21g, p11) := subKBCRev r4 r2 K.k21 none none p10
  let (r4, p12) := grow r4 4 p11
  let (p20g, p13) := exactMul9KBC r4 K.k20 p12
  let (r4, p14) := grow r4 1 p13
  let (p19g, p15) := subKBCRev r2 (r4.drop 3) K.k19 none none p14
  let (r5, p16) := grow r5 4 p15
  let r5_130 := (r5.drop 130).headD 0
  let p18a := fanOut r5_130 (slice r5 131 135)
  let (p18b, p17) := exactMul15KBC r5 K.k18 p16
  let (p17g, p18) := subKBCRev r4 r5 K.k17 none none p17
  let (r5, p19) := rshiftRelease r5 1 p18
  let (p16g, p20) := addKBCRev r5 r4 K.k16 none none p19
  let (_, p21) := shrinkTop r4 1 p20
  let (r5, p22) := grow r5 1 p21
  let (w1, z1, z2, p23p) := alloc3 p22
  let (p15b, p24) := subKBCRev (w1 :: z1 :: z2 :: r0Hi) (r5.drop 5) K.k15 none none p23p
  let p15g := [.X w1] ++ p15b ++ [.X w1]
  let p25 := release [w1, z1, z2] p24
  let (p14g, p26) := subKBCRev r1 (r5.drop 3) K.k14 none none p25
  let (p13g, p27) := subKBCRev r3 (r5.drop 1) K.k13 none none p26
  let (r5, p28) := lshiftAlloc r5 1 p27
  let (z1b, p29) := alloc1 p28
  let (p12g, _) := subKBCRev (y3_0 :: z1b :: r6Hi) r5 K.k12 none none p29
  ⟨cp6 ++ [.CX y3_0 C.c6_0] ++ cp5 ++ cp4 ++ cp3g ++ cp2g, cp1g,
   p23g, p22g, p21g ++ p20g ++ p19g ++ p18a ++ p18b ++ p17g ++ p16g ++ p15g ++ p14g ++ p13g ++ p12g⟩

private theorem revLeadBlocks_shape (y : Wire) (I : InterpRegs) (C : CascadeState)
    (K : InterpKept) (pool42 : Pool) :
    let res := toom4CascadeRev y I C pool42
    let r := revLeadBlocks y I C K pool42
    res.1 = r.casOriginal ∧ (reverseWindowBlocks y I K res.2).before = r.beforeOriginal := by
  simp only [toom4CascadeRev, reverseWindowBlocks, revLeadBlocks,
    RevLeadBlocks.casOriginal, RevLeadBlocks.beforeOriginal, List.append_assoc]
  exact ⟨trivial, trivial⟩

private def exactRevLead : RevLeadBlocks :=
  let y := (toom4M.drop 191).headD 0
  let (_, _, L, p37) := toom4LeavesMake toom4M cleanPool1005
  let (_, I, K, p38) := toom4InterpFwd y L p37
  let (_, C, p39) := toom4CascadeFwd y I p38
  let (_, F, p40) := toom4FoldFwd I C 4 true p39
  let (_, p41) := qprogTqCtrl toom4G F.W_lo toom4Out p40
  let (_, p42) := toom4FoldRev F p41
  revLeadBlocks y I C K p42

private theorem exactRevLead_shape :
    exactParts.cascadeRev = exactRevLead.casOriginal ∧
    exactWindows.2.before = exactRevLead.beforeOriginal := by
  unfold exactParts coreO24_Toom4_parts exactWindows exactRevLead buildToom4CoreParts coreWindows
  dsimp (config := { etaStruct := .none }) only
  set y := (toom4M.drop 191).headD 0
  rcases toom4LeavesMake toom4M cleanPool1005 with ⟨_, _, L, p37⟩
  dsimp (config := { etaStruct := .none }) only
  rcases toom4InterpFwd y L p37 with ⟨_, I, K, p38⟩
  dsimp (config := { etaStruct := .none }) only
  rcases toom4CascadeFwd y I p38 with ⟨_, C, p39⟩
  dsimp (config := { etaStruct := .none }) only
  rcases toom4FoldFwd I C 4 true p39 with ⟨_, F, p40⟩
  dsimp (config := { etaStruct := .none }) only
  rcases qprogTqCtrl toom4G F.W_lo toom4Out p40 with ⟨_, p41⟩
  dsimp (config := { etaStruct := .none }) only
  rcases toom4FoldRev F p41 with ⟨_, p42⟩
  dsimp (config := { etaStruct := .none }) only
  have hLead := revLeadBlocks_shape y I C K p42
  rcases hCR : toom4CascadeRev y I C p42 with ⟨_, p43⟩
  rw [hCR] at hLead
  dsimp (config := { etaStruct := .none }) only at hLead ⊢
  rcases toom4InterpRev y I K p43 with ⟨_, back, p44⟩
  dsimp (config := { etaStruct := .none }) only
  rcases toom4LeavesClear toom4M back p44 with ⟨_, _, _⟩
  dsimp (config := { etaStruct := .none }) only
  exact hLead

private def revLeadCheck (r : RevLeadBlocks) : Bool :=
  match r with
  | ⟨_, casTail, b23, b22, bRest⟩ =>
    decide (KnownBit4.scan4 4257 4442 5026 5530 KnownBit4.empty4 casTail = (eAllF, 0)) &&
    decide (KnownBit4.scan4 4257 4442 5026 5530 eAllF b23 = (eAllF, 1)) &&
    decide (KnownBit4.scan4 4257 4442 5026 5530 eAllF b22 = (eNo0, 1)) &&
    decide (KnownBit4.scan4 4257 4442 5026 5530 eNo0 bRest = (eTail, 5))

private theorem revLead_ok : revLeadCheck exactRevLead = true := by
  decide +kernel

private theorem RevLeadBlocks.refinement (r : RevLeadBlocks) (h : revLeadCheck r = true) :
    Refinement (r.casOriginal ++ r.beforeOriginal) r.optimized 7 := by
  rcases r with ⟨casPrefix, casTail, b23, b22, bRest⟩
  simp only [revLeadCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨h0, h23⟩, h22⟩, hRest⟩
  have hc :=
    (((KnownBit4.Ref4.keep_of_scan 4257 4442 5026 5530 KnownBit4.empty4 eAllF casTail 0 h0).append
      (KnownBit4.Ref4.of_scan 4257 4442 5026 5530 eAllF eAllF b23 1 h23)).append
      (KnownBit4.Ref4.of_scan 4257 4442 5026 5530 eAllF eNo0 b22 1 h22)).append
      (KnownBit4.Ref4.of_scan 4257 4442 5026 5530 eNo0 eTail bRest 5 hRest)
  have hChain : Refinement
      (casTail ++ b23 ++ b22 ++ bRest)
      (casTail ++
        KnownBit4.compile4 4257 4442 5026 5530 eAllF b23 ++
        KnownBit4.compile4 4257 4442 5026 5530 eAllF b22 ++
        KnownBit4.compile4 4257 4442 5026 5530 eNo0 bRest) 7 := hc.to_refinement
  have hFull := (Refinement.refl casPrefix).append hChain
  simpa only [RevLeadBlocks.casOriginal, RevLeadBlocks.beforeOriginal, RevLeadBlocks.optimized,
    List.append_assoc] using hFull

private def optimizedCore2 (p : Toom4CoreParts) : Program :=
  p.leavesMakeFull ++ exactWindows.1.optimized ++ p.cascadeFwd ++
    optimize p.foldFwd 8050 178 ++ p.qprogTq ++ p.foldRev ++
    exactRevLead.optimized ++
    optimize exactWindows.2.pair 1104 1189 ++ exactWindows.2.after ++
    p.leavesClearFull

private theorem actualCoreRefinement2 : Refinement placedToom4 (optimizedCore2 exactParts) 13 := by
  have hLead := exactRevLead.refinement revLead_ok
  have hShape := exactRevLead_shape
  have hLead' : Refinement (exactParts.cascadeRev ++ exactWindows.2.before) exactRevLead.optimized 7 := by
    rw [hShape.1, hShape.2]
    exact hLead
  have hPre := Refinement.refl
    (exactParts.leavesMakeFull ++ exactWindows.1.optimized ++ exactParts.cascadeFwd ++
      optimize exactParts.foldFwd 8050 178 ++ exactParts.qprogTq ++ exactParts.foldRev)
  have hPost := Refinement.refl
    (optimize exactWindows.2.pair 1104 1189 ++ exactWindows.2.after ++ exactParts.leavesClearFull)
  have hStep := (hPre.append hLead').append hPost
  have hStep' : Refinement (optimizedCore exactParts) (optimizedCore2 exactParts) 7 := by
    unfold optimizedCore optimizedCore2 ReverseWindow.optimized
    simpa only [List.append_assoc] using hStep
  exact actualCoreRefinement.trans hStep'

/-! ### A relational known bit across the third forward window (`-1 T`)

In `exactWindows.1.after` the Toffoli `CCX 4442 5127 5545` (offset 26,826 of `toom4InterpFwd`) has two controls
that always hold the same bit: `4442` is cleared by the measurement that opens the third forward window, set by
`X`, loaded with `5127 xor 1` by `CX 5127 4442` and flipped back by `X`, and neither wire is written again before
the Toffoli. The two-wire relational interpreter `KnownRel2` (dependent wire `4442`, reference wire `5127`) scans
the optimized third window part from the all-unknown environment and then compiles `exactWindows.1.after`,
turning this Toffoli into `CX 4442 5545`. One structural `decide +kernel`; no gate-list literals. -/

private def relAfterCheck (f : ForwardWindows) : Bool :=
  decide (KnownRel2.scan2 4442 5127 .unk (optimize f.third 902 300) = (.rel false, 0)) &&
  decide (KnownRel2.scan2 4442 5127 (.rel false) f.after = (.unk, 1))

private theorem relAfter_ok : relAfterCheck exactWindows.1 = true := by
  decide +kernel

private def optimizedCore3 (p : Toom4CoreParts) : Program :=
  p.leavesMakeFull ++ exactWindows.1.before ++ optimize exactWindows.1.first 1031 418 ++
    exactWindows.1.between ++ optimize exactWindows.1.second 1020 413 ++ optimize exactWindows.1.third 902 300 ++
    KnownRel2.compile2 4442 5127 (.rel false) exactWindows.1.after ++
    p.cascadeFwd ++ optimize p.foldFwd 8050 178 ++ p.qprogTq ++ p.foldRev ++
    exactRevLead.optimized ++
    optimize exactWindows.2.pair 1104 1189 ++ exactWindows.2.after ++
    p.leavesClearFull

private theorem actualCoreRefinement3 : Refinement placedToom4 (optimizedCore3 exactParts) 14 := by
  have h := relAfter_ok
  simp only [relAfterCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h0, h1⟩ := h
  have hne : (4442 : Wire) ≠ 5127 := by decide
  have hRel : Refinement (optimize exactWindows.1.third 902 300 ++ exactWindows.1.after)
      (optimize exactWindows.1.third 902 300 ++ KnownRel2.compile2 4442 5127 (.rel false) exactWindows.1.after)
      1 :=
    ((KnownRel2.Ref2.keep_of_scan 4442 5127 hne .unk (.rel false) _ 0 h0).append
      (KnownRel2.Ref2.of_scan 4442 5127 hne (.rel false) .unk _ 1 h1)).to_refinement
  have hPre := Refinement.refl
    (exactParts.leavesMakeFull ++ exactWindows.1.before ++ optimize exactWindows.1.first 1031 418 ++
      exactWindows.1.between ++ optimize exactWindows.1.second 1020 413)
  have hPost := Refinement.refl
    (exactParts.cascadeFwd ++ optimize exactParts.foldFwd 8050 178 ++ exactParts.qprogTq ++ exactParts.foldRev ++
      exactRevLead.optimized ++
      optimize exactWindows.2.pair 1104 1189 ++ exactWindows.2.after ++
      exactParts.leavesClearFull)
  have hStep := (hPre.append hRel).append hPost
  have hStep' : Refinement (optimizedCore2 exactParts) (optimizedCore3 exactParts) 1 := by
    unfold optimizedCore2 optimizedCore3 ForwardWindows.optimized
    simpa only [List.append_assoc] using hStep
  exact actualCoreRefinement2.trans hStep'

def squareToom4Optimized (k : Fp) : Program :=
  SquareOdd.fanY ++
    renameProgram SquareOdd.rotY (optimizedCore3 exactParts) ++
    SquareOdd.fanY ++
    W4_Q1518_SquareB.routed24 (k + ((ControlLoan1589BFFold.K : Fp) + (foldDelta : Fp)))

attribute [local irreducible] placedToom4 optimizedCore3 W4_Q1518_SquareB.routed24 in
theorem squareToom4_refinement (k : Fp) :
    Refinement (squareToom4 k) (squareToom4Optimized k) 14 := by
  rw [squareToom4, squareToom4Optimized]
  exact (((Refinement.refl SquareOdd.fanY).append
    (actualCoreRefinement3.rename SquareOdd.rotY)).append (Refinement.refl SquareOdd.fanY)).append
    (Refinement.refl (W4_Q1518_SquareB.routed24 (k + ((ControlLoan1589BFFold.K : Fp) + (foldDelta : Fp)))))

end ECDSAAdd.Entrant.W4_Toom4_Square
end
