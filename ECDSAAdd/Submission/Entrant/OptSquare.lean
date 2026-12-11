import ECDSAAdd.Submission.Entrant.MainT4
import ECDSAAdd.Submission.Entrant.OptSquareK2

/-!
# `OptSquare`: Optimized Toom-4 Leaf Schedule (`+1,026 T` over stock `squareToom4Optimized`)

Replaces Toom-4 leaves `R5` (`m = 68, h = 34`), `R1` (`m = 66, h = 33`), and `R6` (`m = 64, h = 32`)
with held-carry Karatsuba squarers (`OptSquareK2.k2HeldV3Make` / `k2HeldV3Clear`), reusing the exact
wire registers `(L, p37)` of stock `toom4LeavesMake` and `(leafRegsBack, p44)` of `toom4InterpRev`
so that the optimized middle stages (`toom4MidOptimized`, `14 T` credit) plug in unchanged.

Leaf execution schedule (`pool = 1,005`, `pFree ≥ 82`, `L` has `920` wires):
- Make: `R5 (k2) → (R1 (k2), R6 (k2), R2) → (R3, R4) → R0`
- Clear: `R0 → (R4, R3) → (R2, R6 (k2), R1 (k2)) → R5 (k2)`

Net verified Toffoli reduction over `squareToom4Optimized`: `1,026 T` (`toffoliCount coreO24_Opt = 43,980`).
-/

set_option linter.constructorNameAsVariable false
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option maxRecDepth 4000
set_option maxHeartbeats 4000000

namespace ECDSAAdd.Entrant.OptSquare

open ECDSAAdd ECDSAAdd.Secp256k1 ECDSAAdd.Arithmetic ECDSAAdd.Entrant
open W4_Toom4_Square W4_Toom4_Sem W4_Toom4_Arith7

private abbrev b2n (x : Bool) : Nat := if x then 1 else 0
private theorem regValue_nil (b : BasisState) : regValue [] b = 0 := rfl
private theorem regValue_cons (w : Wire) (ws : List Wire) (b : BasisState) :
    regValue (w :: ws) b = b2n (b w) + 2 * regValue ws b := OptSquareCore.regValue_cons w ws b
private theorem writeBit_ne (b : BasisState) {w u : Wire} (h : u ≠ w) (v : Bool) :
    writeBit b w v u = b u := OptSquareCore.writeBit_ne b h v

/-! ## Section 1: List-Count, Arithmetic, and `ProgStat` Bridge Helpers -/

private theorem count_take_drop (l : List Wire) (k : Nat) (w : Wire) :
    (l.take k).count w + (l.drop k).count w = l.count w := by
  rw [← List.count_append, List.take_append_drop]

private theorem count_headD_tail (l : List Wire) (hl : 1 ≤ l.length) (w : Wire) :
    ([l.headD 0] : List Wire).count w + l.tail.count w = l.count w := by
  cases l with
  | nil => simp at hl
  | cons a as => simp only [List.headD_cons, List.tail_cons, List.count_cons, List.count_nil]; omega

private theorem headD_mem_of_pos (l : List Wire) (hl : 1 ≤ l.length) : l.headD 0 ∈ l := by
  cases l with
  | nil => simp at hl
  | cons a as => simp

private theorem mem_tail_of_mem {l : List Wire} {w : Wire} (h : w ∈ l.tail) : w ∈ l := by
  cases l with
  | nil => simp at h
  | cons a as => exact List.mem_cons_of_mem a h

private theorem count_tail_le (l : List Wire) (w : Wire) : l.tail.count w ≤ l.count w := by
  cases l with
  | nil => simp
  | cons a as => simp only [List.tail_cons, List.count_cons]; omega

private theorem count_mem_of_le {l1 l2 : List Wire}
    (hle : ∀ w, l1.count w ≤ l2.count w) {q : Wire} (hq : q ∈ l1) : q ∈ l2 := by
  have h1 : 0 < l1.count q := List.count_pos_iff.mpr hq
  exact List.count_pos_iff.mp (Nat.lt_of_lt_of_le h1 (hle q))

private theorem allZero_of_count_le {l1 l2 : List Wire} {b : BasisState}
    (hle : ∀ w, l1.count w ≤ l2.count w) (hz : W4_Toom4_Sem.AllZero l2 b) :
    W4_Toom4_Sem.AllZero l1 b :=
  fun q hq => hz q (count_mem_of_le hle hq)

private theorem regValue_tail_of_odd (l : List Wire) (b : BasisState) (k : Nat)
    (hl : 1 ≤ l.length) (h : regValue l b = 2 * k + 1) : regValue l.tail b = k := by
  cases l with
  | nil => simp at hl
  | cons a as =>
    simp only [List.tail_cons, regValue_cons] at h ⊢
    cases hba : b a <;> simp [b2n, hba] at h <;> omega

private theorem regValue_headD_mod2 (l : List Wire) (b : BasisState) (hl : 1 ≤ l.length) :
    b2n (b (l.headD 0)) = regValue l b % 2 := by
  cases l with
  | nil => simp at hl
  | cons a as =>
    simp only [List.headD_cons, regValue_cons]
    cases b a <;> simp [b2n]

private theorem sq_mod4 (n : Nat) :
    (n * n) % 4 = n % 2 ∧ n * n = n % 2 + 4 * ((n * n) / 4) := by
  have h : n = 2 * (n / 2) + n % 2 := (Nat.div_add_mod n 2).symm
  have hsq : n * n = 4 * ((n / 2) * (n / 2) + (n / 2) * (n % 2)) + (n % 2) * (n % 2) := by
    calc n * n = (2 * (n / 2) + n % 2) * (2 * (n / 2) + n % 2) := by rw [← h]
      _ = 4 * ((n / 2) * (n / 2) + (n / 2) * (n % 2)) + (n % 2) * (n % 2) := by ring
  have hm : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases hm with hm | hm <;> rw [hm] at hsq ⊢ <;> constructor <;> omega

private theorem run_X_single (u : Wire) (m : List Bool) (s : State) :
    (run [.X u] m s).phase = s.phase ∧
    (run [.X u] m s).basis u = !s.basis u ∧
    (∀ q, q ≠ u → (run [.X u] m s).basis q = s.basis q) := by
  refine ⟨rfl, ?_, ?_⟩
  · simp [run, writeBit_self]
  · intro q hq; simp [run, writeBit_ne _ hq]

private theorem run_CX_single (c t : Wire) (hne : c ≠ t) (m : List Bool) (s : State) :
    (run [.CX c t] m s).phase = s.phase ∧
    (run [.CX c t] m s).basis t = (s.basis t ^^ s.basis c) ∧
    (∀ q, q ≠ t → (run [.CX c t] m s).basis q = s.basis q) := by
  refine ⟨rfl, ?_, ?_⟩
  · simp [run, writeBit_self]
  · intro q hq; simp [run, writeBit_ne _ hq]

private theorem odd_abs_diff_sq_identity (a b : Nat) :
    (2 * (if a < b then b - a - 1 else a - b) + 1) ^ 2 =
      Int.natAbs (((2 * a + 1 : Nat) : Int) - 2 * (b : Int)) *
      Int.natAbs (((2 * a + 1 : Nat) : Int) - 2 * (b : Int)) := by
  have hab : 2 * (if a < b then b - a - 1 else a - b) + 1 =
      Int.natAbs (((2 * a + 1 : Nat) : Int) - 2 * (b : Int)) := by
    by_cases h : a < b
    · rw [if_pos h]
      have hsub : (((2 * a + 1 : Nat) : Int) - 2 * (b : Int)) = -((2 * (b - a - 1) + 1 : Nat) : Int) := by
        omega
      rw [hsub, Int.natAbs_neg, Int.natAbs_natCast]
    · rw [if_neg h]
      have hsub : (((2 * a + 1 : Nat) : Int) - 2 * (b : Int)) = ((2 * (a - b) + 1 : Nat) : Int) := by
        omega
      rw [hsub, Int.natAbs_natCast]
  rw [sq, hab]

private theorem abs_diff_sq_identity (a b : Nat) :
    (if a < b then b - a else a - b) ^ 2 =
      Int.natAbs ((a : Int) - (b : Int)) * Int.natAbs ((a : Int) - (b : Int)) := by
  have hab : (if a < b then b - a else a - b) = Int.natAbs ((a : Int) - (b : Int)) := by
    by_cases h : a < b
    · rw [if_pos h]
      have hsub : (a : Int) - (b : Int) = -((b - a : Nat) : Int) := by omega
      rw [hsub, Int.natAbs_neg, Int.natAbs_natCast]
    · rw [if_neg h]
      have hsub : (a : Int) - (b : Int) = ((a - b : Nat) : Int) := by omega
      rw [hsub, Int.natAbs_natCast]
  rw [sq, hab]

private def toSquareCounts (c : OptSquareCore.Counts) : W4_Toom4_Square.Counts :=
  ⟨c.toffoli, c.measures, c.slots⟩

private theorem k2HeldV3Make_stat {U : List Wire} (h : Nat) (xs dst pool : List Wire)
    (hh : 3 ≤ h) (hxs : xs.length = 2 * h) (hdst : dst.length = 4 * h)
    (hpool : OptSquareK2.k2PoolNeed h ≤ pool.length)
    (hctx : CtxOK U (xs ++ dst ++ pool)) :
    ProgStat U (OptSquareK2.k2HeldV3Make xs dst pool)
      (toSquareCounts (OptSquareK2.k2HeldV3MakeCnt h)) := by
  have hc := OptSquareK2.k2HeldV3Make_counts h xs dst pool hh hxs hdst hpool
  exact {
    sub := fun w hw => hctx.sub w (List.mem_toFinset.mp
      (OptSquareK2.k2HeldV3Make_wires h xs dst pool hh hxs hdst hpool hw))
    phys := OptSquareK2.k2HeldV3Make_physical h xs dst pool hh hxs hdst hpool hctx.nodup
    tc := congrArg OptSquareCore.Counts.toffoli hc
    mc := congrArg OptSquareCore.Counts.measures hc
    sl := congrArg OptSquareCore.Counts.slots hc
  }

private theorem k2HeldV3Clear_stat {U : List Wire} (h : Nat) (xs dst pool : List Wire)
    (hh : 3 ≤ h) (hxs : xs.length = 2 * h) (hdst : dst.length = 4 * h)
    (hpool : OptSquareK2.k2PoolNeed h ≤ pool.length)
    (hctx : CtxOK U (xs ++ dst ++ pool)) :
    ProgStat U (OptSquareK2.k2HeldV3Clear xs dst pool)
      (toSquareCounts (OptSquareK2.k2HeldV3ClearCnt h)) := by
  have hc := OptSquareK2.k2HeldV3Clear_counts h xs dst pool hh hxs hdst hpool
  exact {
    sub := fun w hw => hctx.sub w (List.mem_toFinset.mp
      (OptSquareK2.k2HeldV3Clear_wires h xs dst pool hh hxs hdst hpool hw))
    phys := OptSquareK2.k2HeldV3Clear_physical h xs dst pool hh hxs hdst hpool hctx.nodup
    tc := congrArg OptSquareCore.Counts.toffoli hc
    mc := congrArg OptSquareCore.Counts.measures hc
    sl := congrArg OptSquareCore.Counts.slots hc
  }

/-! ## Section 2: Optimized Leaf Blocks (Make & Clear) -/

/-- Block R5 Make (`h = 34`, `k2HeldV3Make`): computes `r5 = (8 y0 + 4 y1 + 2 y2 + y3)^2`.
    Requires `866 ≤ sc5.length` (sufficient clean pool for `k2HeldV3Make`). -/
def makeR5Opt (y0r y1 y2 y3 r5 sc5 : List Wire) : Program :=
  let one   := sc5.headD 0
  let r0    := sc5.tail
  let v0    := r0.take 67
  let r1    := r0.drop 67
  let v1    := r1.take 67
  let r2    := r1.drop 67
  let gHalf := r2.take 68
  let pool5 := r2.drop 68
  let y0    := one :: y0r
  [.X one] ++ addShiftedOop y2 y0 2 v0 ++ addShiftedOop y3 y1 2 v1 ++ addShiftedOop v1 v0 1 gHalf ++
    OptSquareK2.k2HeldV3Make gHalf r5 pool5 ++
    uncomputeAddShiftedOop0T v1 v0 1 gHalf ++ uncomputeAddShiftedOop0T y3 y1 2 v1 ++
    uncomputeAddShiftedOop0T y2 y0 2 v0 ++ [.X one]

/-- Block R5 Clear (`h = 34`, `k2HeldV3Clear`): uncomputes `r5`. -/
def clearR5Opt (y0r y1 y2 y3 r5 sc5 : List Wire) : Program :=
  let one   := sc5.headD 0
  let r0    := sc5.tail
  let v0    := r0.take 67
  let r1    := r0.drop 67
  let v1    := r1.take 67
  let r2    := r1.drop 67
  let gHalf := r2.take 68
  let pool5 := r2.drop 68
  let y0    := one :: y0r
  [.X one] ++ addShiftedOop y2 y0 2 v0 ++ addShiftedOop y3 y1 2 v1 ++ addShiftedOop v1 v0 1 gHalf ++
    OptSquareK2.k2HeldV3Clear gHalf r5 pool5 ++
    uncomputeAddShiftedOop0T v1 v0 1 gHalf ++ uncomputeAddShiftedOop0T y3 y1 2 v1 ++
    uncomputeAddShiftedOop0T y2 y0 2 v0 ++ [.X one]

/-- Block R6 Make (`h = 32`, `k2HeldV3Make`): computes `r6Hi = (y3^2) / 4`.
    Requires `535 ≤ sc6.length` (sufficient clean pool for `k2HeldV3Make`). -/
def makeR6Opt (y3 r6Hi sc6 : List Wire) : Program :=
  let r6_0  := sc6.headD 0
  let r0    := sc6.tail
  let r6_1  := r0.headD 0
  let pool6 := r0.tail
  OptSquareK2.k2HeldV3Make y3 (r6_0 :: r6_1 :: r6Hi) pool6 ++ [.CX (y3.headD 0) r6_0]

/-- Block R6 Clear (`h = 32`, `k2HeldV3Clear`): uncomputes `r6Hi`. -/
def clearR6Opt (y3 r6Hi sc6 : List Wire) : Program :=
  let r6_0  := sc6.headD 0
  let r0    := sc6.tail
  let r6_1  := r0.headD 0
  let pool6 := r0.tail
  [.CX (y3.headD 0) r6_0] ++ OptSquareK2.k2HeldV3Clear y3 (r6_0 :: r6_1 :: r6Hi) pool6

/-- Block R1 Make (`h = 33`, `k2HeldV3Make`): given precomputed `t1 = y1 + y3`, computes
    `r1 = (y0 + y2 + t1)^2` using scratch `sc1` (`632 ≤ sc1.length`). -/
def makeR1Opt (y0r y2 t1 r1 sc1 : List Wire) : Program :=
  let g1    := sc1.take 66
  let pool1 := sc1.drop 66
  let one   := pool1.headD 0
  let t0    := pool1.tail.take 65
  let y0    := one :: y0r
  [.X one] ++ addOddOutOfPlace y0 y2 t0 ++ addOutOfPlace t0 t1 g1 ++
    uncomputeAddOop0T y0 y2 t0 ++ [.X one] ++
    OptSquareK2.k2HeldV3Make g1 r1 pool1 ++
    [.X one] ++ addOddOutOfPlace y0 y2 t0 ++ uncomputeAddOop0T t0 t1 g1 ++
    uncomputeAddOop0T y0 y2 t0 ++ [.X one]

/-- Block R1 Clear (`h = 33`, `k2HeldV3Clear`): given precomputed `t1 = y1 + y3`, uncomputes `r1`. -/
def clearR1Opt (y0r y2 t1 r1 sc1 : List Wire) : Program :=
  let g1    := sc1.take 66
  let pool1 := sc1.drop 66
  let one   := pool1.headD 0
  let t0    := pool1.tail.take 65
  let y0    := one :: y0r
  [.X one] ++ addOddOutOfPlace y0 y2 t0 ++ addOutOfPlace t0 t1 g1 ++
    uncomputeAddOop0T y0 y2 t0 ++ [.X one] ++
    OptSquareK2.k2HeldV3Clear g1 r1 pool1 ++
    [.X one] ++ addOddOutOfPlace y0 y2 t0 ++ uncomputeAddOop0T t0 t1 g1 ++
    uncomputeAddOop0T y0 y2 t0 ++ [.X one]

/-- Block R2 Make: given precomputed `t1 = y1 + y3`, computes `r2 = |y0 + y2 - t1|^2`
    using scratch `sc2` (`389 ≤ sc2.length`). -/
def makeR2Opt (y0r y2 t1 r2 sc2 : List Wire) : Program :=
  let one   := sc2.headD 0
  let r0    := sc2.tail
  let t0    := r0.take 65
  let s1    := r0.drop 65
  let gM1   := s1.take 65
  let s2    := s1.drop 65
  let sgnM1 := s2.headD 0
  let pool2 := s2.tail
  let y0    := one :: y0r
  let (eB2, dM1, p9) := absDiffOop t0 t1 gM1 sgnM1 pool2
  let (pR2, p11) := directSquareMake gM1 r2 false p9
  let (eC1, _) := uncomputeAbsDiffOop0T t0 t1 gM1 sgnM1 dM1 p11
  [.X one] ++ addOddOutOfPlace y0 y2 t0 ++ eB2 ++ pR2 ++ eC1 ++
    uncomputeAddOop0T y0 y2 t0 ++ [.X one]

/-- Block R2 Clear: given precomputed `t1 = y1 + y3`, uncomputes `r2`
    using scratch `sc2` (`389 ≤ sc2.length`). -/
def clearR2Opt (y0r y2 t1 r2 sc2 : List Wire) : Program :=
  let one   := sc2.headD 0
  let r0    := sc2.tail
  let t0    := r0.take 65
  let s1    := r0.drop 65
  let gM1   := s1.take 65
  let s2    := s1.drop 65
  let sgnM1 := s2.headD 0
  let pool2 := s2.tail
  let y0    := one :: y0r
  let (e6b, dM1, p9) := absDiffOop t0 t1 gM1 sgnM1 pool2
  let (pR2, p11) := directSquareClear gM1 r2 false p9
  let (e7a, _) := uncomputeAbsDiffOop0T t0 t1 gM1 sgnM1 dM1 p11
  [.X one] ++ addOddOutOfPlace y0 y2 t0 ++ e6b ++ pR2 ++ e7a ++
    uncomputeAddOop0T y0 y2 t0 ++ [.X one]

/-- Fused Block R1–R6–R2 Make: keeps `t1 = y1 + y3` alive across `R1 (k2)`, `R6 (k2)`, and `R2`.
    Requires `470 ≤ sc162.length`. -/
def makeR162Opt (y0r y1 y2 y3 r1 r2 r6Hi sc162 : List Wire) : Program :=
  let t1  := sc162.take 65
  let rem := sc162.drop 65
  addOutOfPlace y1 y3 t1 ++
    makeR1Opt y0r y2 t1 r1 (r2 ++ r6Hi ++ rem) ++
    makeR6Opt y3 r6Hi (r2 ++ rem) ++
    makeR2Opt y0r y2 t1 r2 rem ++
    uncomputeAddOop0T y1 y3 t1

/-- Fused Block R2–R6–R1 Clear: keeps `t1 = y1 + y3` alive across `R2`, `R6 (k2)`, and `R1 (k2)`.
    Requires `470 ≤ sc162.length`. -/
def clearR261Opt (y0r y1 y2 y3 r1 r2 r6Hi sc162 : List Wire) : Program :=
  let t1  := sc162.take 65
  let rem := sc162.drop 65
  addOutOfPlace y1 y3 t1 ++
    clearR2Opt y0r y2 t1 r2 rem ++
    clearR6Opt y3 r6Hi (r2 ++ rem) ++
    clearR1Opt y0r y2 t1 r1 (r2 ++ r6Hi ++ rem) ++
    uncomputeAddOop0T y1 y3 t1

/-- Block R3–R4 Make (with `u0` spill/reload for R4): computes `r3` and `r4`.
    Uses `r4` (`135 ≥ 66`) as pool for R3, and spilled `u0` (`67 ≥ 66`) as pool for R4.
    Requires `204 ≤ sc34.length`. -/
def makeR34Opt (y0r y1 y2 y3 r3 r4 sc34 : List Wire) : Program :=
  let one   := sc34.headD 0
  let s0    := sc34.tail
  let u0    := s0.take 67
  let s1    := s0.drop 67
  let u1    := s1.take 67
  let s2    := s1.drop 67
  let g2    := s2.take 67
  let s3    := s2.drop 67
  let sgnM2 := s3.headD 0
  let r4Top := s3.tail.headD 0
  let y0    := one :: y0r
  let (pR3, _) := directSquareMake g2 r3 true r4
  let (pR4, _) := directSquareMake g2 (r4 ++ [r4Top]) true u0
  [.X one] ++ addShiftedOop y0 y2 2 u0 ++ addShiftedOop y1 y3 2 u1 ++ addOutOfPlace u0.tail u1 g2 ++
    pR3 ++ uncomputeAddOop0T u0.tail u1 g2 ++ oddAbsDiffHalfMake u0.tail u1 g2 sgnM2 ++
    uncomputeAddShiftedOop0T y0 y2 2 u0 ++ pR4 ++ addShiftedOop y0 y2 2 u0 ++
    oddAbsDiffHalfClear u0.tail u1 g2 sgnM2 ++ uncomputeAddShiftedOop0T y1 y3 2 u1 ++
    uncomputeAddShiftedOop0T y0 y2 2 u0 ++ [.X one]

/-- Block R4–R3 Clear (with `u0` spill/reload for R4): uncomputes `r4` and `r3`. -/
def clearR43Opt (y0r y1 y2 y3 r3 r4 sc34 : List Wire) : Program :=
  let one   := sc34.headD 0
  let s0    := sc34.tail
  let u0    := s0.take 67
  let s1    := s0.drop 67
  let u1    := s1.take 67
  let s2    := s1.drop 67
  let g2    := s2.take 67
  let s3    := s2.drop 67
  let sgnM2 := s3.headD 0
  let r4Top := s3.tail.headD 0
  let y0    := one :: y0r
  let (pR4, _) := directSquareClear g2 (r4 ++ [r4Top]) true u0
  let (pR3, _) := directSquareClear g2 r3 true r4
  [.X one] ++ addShiftedOop y0 y2 2 u0 ++ addShiftedOop y1 y3 2 u1 ++
    oddAbsDiffHalfMake u0.tail u1 g2 sgnM2 ++
    uncomputeAddShiftedOop0T y0 y2 2 u0 ++ pR4 ++ addShiftedOop y0 y2 2 u0 ++
    oddAbsDiffHalfClear u0.tail u1 g2 sgnM2 ++ addOutOfPlace u0.tail u1 g2 ++
    pR3 ++ uncomputeAddOop0T u0.tail u1 g2 ++ uncomputeAddShiftedOop0T y1 y3 2 u1 ++
    uncomputeAddShiftedOop0T y0 y2 2 u0 ++ [.X one]

/-- Complete optimized Stage 1 (Leaf Make) writing into fixed `(L, pFree)`. -/
def toom4LeavesMakeOpt (M : List Wire) (L : LeafRegs) (pFree : Pool) : Program :=
  let y0r   := slice M 0 63
  let y1    := slice M 63 127
  let y2    := slice M 127 191
  let y3    := slice M 191 255
  let sc5   := L.r0Hi ++ L.r1 ++ L.r2 ++ L.r3 ++ L.r4 ++ L.r6Hi ++ pFree
  let sc162 := L.r0Hi ++ L.r3 ++ L.r4 ++ pFree
  let sc34  := L.r0Hi ++ pFree
  makeR5Opt y0r y1 y2 y3 L.r5 sc5 ++
    makeR162Opt y0r y1 y2 y3 L.r1 L.r2 L.r6Hi sc162 ++
    makeR34Opt y0r y1 y2 y3 L.r3 L.r4 sc34 ++
    (directSquareMake y0r L.r0Hi true pFree).1

/-- Complete optimized Stage 9 (Leaf Clear) uncomputing fixed `(L, pFree)`. -/
def toom4LeavesClearOpt (M : List Wire) (L : LeafRegs) (pFree : Pool) : Program :=
  let y0r   := slice M 0 63
  let y1    := slice M 63 127
  let y2    := slice M 127 191
  let y3    := slice M 191 255
  let sc34  := L.r0Hi ++ pFree
  let sc162 := L.r0Hi ++ L.r3 ++ L.r4 ++ pFree
  let sc5   := L.r0Hi ++ L.r1 ++ L.r2 ++ L.r3 ++ L.r4 ++ L.r6Hi ++ pFree
  (directSquareClear y0r L.r0Hi true pFree).1 ++
    clearR43Opt y0r y1 y2 y3 L.r3 L.r4 sc34 ++
    clearR261Opt y0r y1 y2 y3 L.r1 L.r2 L.r6Hi sc162 ++
    clearR5Opt y0r y1 y2 y3 L.r5 sc5

/-! ## Section 3: Pure-`Nat` Shadow Counts & `ProgStat` Theorems -/

def makeR5OptCnt : W4_Toom4_Square.Counts :=
  (⟨0, 0, 1⟩ : W4_Toom4_Square.Counts).add
    (addShiftedOopCnt 64 64 2 67) |>.add
    (addShiftedOopCnt 64 64 2 67) |>.add
    (addShiftedOopCnt 67 67 1 68) |>.add
    (toSquareCounts (OptSquareK2.k2HeldV3MakeCnt 34)) |>.add
    (uncomputeAddShiftedOop0TCnt 67 67 1 68) |>.add
    (uncomputeAddShiftedOop0TCnt 64 64 2 67) |>.add
    (uncomputeAddShiftedOop0TCnt 64 64 2 67) |>.add
    ⟨0, 0, 1⟩

def clearR5OptCnt : W4_Toom4_Square.Counts :=
  (⟨0, 0, 1⟩ : W4_Toom4_Square.Counts).add
    (addShiftedOopCnt 64 64 2 67) |>.add
    (addShiftedOopCnt 64 64 2 67) |>.add
    (addShiftedOopCnt 67 67 1 68) |>.add
    (toSquareCounts (OptSquareK2.k2HeldV3ClearCnt 34)) |>.add
    (uncomputeAddShiftedOop0TCnt 67 67 1 68) |>.add
    (uncomputeAddShiftedOop0TCnt 64 64 2 67) |>.add
    (uncomputeAddShiftedOop0TCnt 64 64 2 67) |>.add
    ⟨0, 0, 1⟩

def makeR6OptCnt : W4_Toom4_Square.Counts :=
  (toSquareCounts (OptSquareK2.k2HeldV3MakeCnt 32)).add ⟨0, 0, 1⟩

def clearR6OptCnt : W4_Toom4_Square.Counts :=
  (⟨0, 0, 1⟩ : W4_Toom4_Square.Counts).add (toSquareCounts (OptSquareK2.k2HeldV3ClearCnt 32))

def makeR1OptCnt : W4_Toom4_Square.Counts :=
  (⟨0, 0, 1⟩ : W4_Toom4_Square.Counts).add
    (addOddOutOfPlaceCnt 64 64 65) |>.add
    (addOutOfPlaceCnt 65 65 66) |>.add
    (uncomputeAddOop0TCnt 64 64 65) |>.add
    ⟨0, 0, 1⟩ |>.add
    (toSquareCounts (OptSquareK2.k2HeldV3MakeCnt 33)) |>.add
    ⟨0, 0, 1⟩ |>.add
    (addOddOutOfPlaceCnt 64 64 65) |>.add
    (uncomputeAddOop0TCnt 65 65 66) |>.add
    (uncomputeAddOop0TCnt 64 64 65) |>.add
    ⟨0, 0, 1⟩

def clearR1OptCnt : W4_Toom4_Square.Counts :=
  (⟨0, 0, 1⟩ : W4_Toom4_Square.Counts).add
    (addOddOutOfPlaceCnt 64 64 65) |>.add
    (addOutOfPlaceCnt 65 65 66) |>.add
    (uncomputeAddOop0TCnt 64 64 65) |>.add
    ⟨0, 0, 1⟩ |>.add
    (toSquareCounts (OptSquareK2.k2HeldV3ClearCnt 33)) |>.add
    ⟨0, 0, 1⟩ |>.add
    (addOddOutOfPlaceCnt 64 64 65) |>.add
    (uncomputeAddOop0TCnt 65 65 66) |>.add
    (uncomputeAddOop0TCnt 64 64 65) |>.add
    ⟨0, 0, 1⟩

def makeR2OptCnt (p2Len : Nat) : W4_Toom4_Square.Counts :=
  let rB2 := absDiffOopCnt 65 65 65 p2Len
  let rC1 := uncomputeAbsDiffOop0TCnt 65 65 65 65 rB2.2.2
  (⟨0, 0, 1⟩ : W4_Toom4_Square.Counts).add
    (addOddOutOfPlaceCnt 64 64 65) |>.add
    rB2.2.1 |>.add
    (directSquareMakeCnt 65 130 false) |>.add
    rC1.1 |>.add
    (uncomputeAddOop0TCnt 64 64 65) |>.add
    ⟨0, 0, 1⟩

def clearR2OptCnt (p2Len : Nat) : W4_Toom4_Square.Counts :=
  let r6b := absDiffOopCnt 65 65 65 p2Len
  let r7a := uncomputeAbsDiffOop0TCnt 65 65 65 65 r6b.2.2
  (⟨0, 0, 1⟩ : W4_Toom4_Square.Counts).add
    (addOddOutOfPlaceCnt 64 64 65) |>.add
    r6b.2.1 |>.add
    (directSquareClearCnt 65 130 false) |>.add
    r7a.1 |>.add
    (uncomputeAddOop0TCnt 64 64 65) |>.add
    ⟨0, 0, 1⟩

def makeR162OptCnt (p2Len : Nat) : W4_Toom4_Square.Counts :=
  (addOutOfPlaceCnt 64 64 65).add
    makeR1OptCnt |>.add
    makeR6OptCnt |>.add
    (makeR2OptCnt p2Len) |>.add
    (uncomputeAddOop0TCnt 64 64 65)

def clearR261OptCnt (p2Len : Nat) : W4_Toom4_Square.Counts :=
  (addOutOfPlaceCnt 64 64 65).add
    (clearR2OptCnt p2Len) |>.add
    clearR6OptCnt |>.add
    clearR1OptCnt |>.add
    (uncomputeAddOop0TCnt 64 64 65)

def makeR34OptCnt : W4_Toom4_Square.Counts :=
  (⟨0, 0, 1⟩ : W4_Toom4_Square.Counts).add
    (addShiftedOopCnt 64 64 2 67) |>.add
    (addShiftedOopCnt 64 64 2 67) |>.add
    (addOutOfPlaceCnt 66 67 67) |>.add
    (directSquareMakeCnt 67 136 true) |>.add
    (uncomputeAddOop0TCnt 66 67 67) |>.add
    (oddAbsDiffHalfMakeCnt 66 67 67) |>.add
    (uncomputeAddShiftedOop0TCnt 64 64 2 67) |>.add
    (directSquareMakeCnt 67 136 true) |>.add
    (addShiftedOopCnt 64 64 2 67) |>.add
    (oddAbsDiffHalfClearCnt 66 67 67) |>.add
    (uncomputeAddShiftedOop0TCnt 64 64 2 67) |>.add
    (uncomputeAddShiftedOop0TCnt 64 64 2 67) |>.add
    ⟨0, 0, 1⟩

def clearR43OptCnt : W4_Toom4_Square.Counts :=
  (⟨0, 0, 1⟩ : W4_Toom4_Square.Counts).add
    (addShiftedOopCnt 64 64 2 67) |>.add
    (addShiftedOopCnt 64 64 2 67) |>.add
    (oddAbsDiffHalfMakeCnt 66 67 67) |>.add
    (uncomputeAddShiftedOop0TCnt 64 64 2 67) |>.add
    (directSquareClearCnt 67 136 true) |>.add
    (addShiftedOopCnt 64 64 2 67) |>.add
    (oddAbsDiffHalfClearCnt 66 67 67) |>.add
    (addOutOfPlaceCnt 66 67 67) |>.add
    (directSquareClearCnt 67 136 true) |>.add
    (uncomputeAddOop0TCnt 66 67 67) |>.add
    (uncomputeAddShiftedOop0TCnt 64 64 2 67) |>.add
    (uncomputeAddShiftedOop0TCnt 64 64 2 67) |>.add
    ⟨0, 0, 1⟩

def toom4LeavesMakeOptCnt (pFreeLen : Nat) : W4_Toom4_Square.Counts :=
  makeR5OptCnt.add (makeR162OptCnt (199 + pFreeLen)) |>.add
    makeR34OptCnt |>.add (directSquareMakeCnt 63 125 true)

def toom4LeavesClearOptCnt (pFreeLen : Nat) : W4_Toom4_Square.Counts :=
  (directSquareClearCnt 63 125 true).add clearR43OptCnt |>.add
    (clearR261OptCnt (199 + pFreeLen)) |>.add clearR5OptCnt

theorem leavesOpt_tc_savings :
    (toom4LeavesMakeOptCnt 85).tc + (toom4LeavesClearOptCnt 85).tc + 1026 =
      (toom4LeavesMakeCnt 1005).2.1.tc + (toom4LeavesClearCnt 85).2.1.tc := by
  decide

theorem leavesOpt_mc_le :
    (toom4LeavesMakeOptCnt 85).mc + (toom4LeavesClearOptCnt 85).mc ≤
      (toom4LeavesMakeCnt 1005).2.1.mc + (toom4LeavesClearCnt 85).2.1.mc := by
  decide

theorem leavesOpt_sl_le :
    (toom4LeavesMakeOptCnt 85).sl + (toom4LeavesClearOptCnt 85).sl ≤
      (toom4LeavesMakeCnt 1005).2.1.sl + (toom4LeavesClearCnt 85).2.1.sl + 100000 := by
  decide

section StatProofs

attribute [local irreducible]
  addOutOfPlace uncomputeAddOop0T addOddOutOfPlace addShiftedOop uncomputeAddShiftedOop0T
  absDiffOop uncomputeAbsDiffOop0T oddAbsDiffHalfMake oddAbsDiffHalfClear
  directSquareMake directSquareClear OptSquareK2.k2HeldV3Make OptSquareK2.k2HeldV3Clear
  addOutOfPlaceCnt uncomputeAddOop0TCnt addOddOutOfPlaceCnt addShiftedOopCnt uncomputeAddShiftedOop0TCnt
  absDiffOopCnt uncomputeAbsDiffOop0TCnt oddAbsDiffHalfMakeCnt oddAbsDiffHalfClearCnt
  directSquareMakeCnt directSquareClearCnt OptSquareK2.k2HeldV3MakeCnt OptSquareK2.k2HeldV3ClearCnt
  ECDSAAdd.wires ECDSAAdd.toffoliCount ECDSAAdd.measurementCount Challenge.gateSlots

private theorem makeR5Opt_stat {U : List Wire} (y0r y1 y2 y3 r5 sc5 : List Wire)
    (hctx : CtxOK U (y0r ++ y1 ++ y2 ++ y3 ++ r5 ++ sc5))
    (hy0r : y0r.length = 63) (hy1 : y1.length = 64) (hy2 : y2.length = 64) (hy3 : y3.length = 64)
    (hr5 : r5.length = 136) (hsc : 866 ≤ sc5.length) :
    ProgStat U (makeR5Opt y0r y1 y2 y3 r5 sc5) makeR5OptCnt := by
  unfold makeR5Opt makeR5OptCnt
  dsimp only
  set one := sc5.headD 0
  set r0 := sc5.tail
  set v0 := r0.take 67
  set r1 := r0.drop 67
  set v1 := r1.take 67
  set r2 := r1.drop 67
  set gHalf := r2.take 68
  set pool5 := r2.drop 68
  have hcnt : ∀ w, ([one] : List Wire).count w + v0.count w + v1.count w + gHalf.count w + pool5.count w = sc5.count w := by
    intro w
    have h0 := count_headD_tail sc5 (by omega) w
    have h1 := count_take_drop r0 67 w
    have h2 := count_take_drop r1 67 w
    have h3 := count_take_drop r2 68 w
    dsimp only [one, r0, v0, r1, v1, r2, gHalf, pool5] at h0 h1 h2 h3 ⊢; omega
  have hr0_l : r0.length = sc5.length - 1 := List.length_tail
  have hv0_l : v0.length = 67 := by simp [v0, hr0_l]; omega
  have hr1_l : r1.length = sc5.length - 68 := by simp [r1, hr0_l]; omega
  have hv1_l : v1.length = 67 := by simp [v1, hr1_l]; omega
  have hr2_l : r2.length = sc5.length - 135 := by simp [r2, hr1_l]; omega
  have hgH_l : gHalf.length = 68 := by simp [gHalf, hr2_l]; omega
  have hp5_l : 663 ≤ pool5.length := by simp [pool5, hr2_l]; omega
  have hone_U : one ∈ U := CtxOK.mem_of_count_le hctx (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)
  have hc_v0 : CtxOK U (y2 ++ (one :: y0r) ++ v0) :=
    CtxOK.of_count_le hctx (fun w => by
      have := hcnt w; simp only [List.count_append, List.count_cons, List.count_nil] at this ⊢; omega)
  have hc_v1 : CtxOK U (y3 ++ y1 ++ v1) :=
    CtxOK.of_count_le hctx (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)
  have hc_gH : CtxOK U (v1 ++ v0 ++ gHalf) :=
    CtxOK.of_count_le hctx (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)
  have hc_k2 : CtxOK U (gHalf ++ r5 ++ pool5) :=
    CtxOK.of_count_le hctx (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)
  have h1 := ProgStat.X hone_U
  have h2 := addShiftedOop_stat y2 (one :: y0r) 2 v0 hc_v0
  have h3 := addShiftedOop_stat y3 y1 2 v1 hc_v1
  have h4 := addShiftedOop_stat v1 v0 1 gHalf hc_gH
  have h5 := k2HeldV3Make_stat 34 gHalf r5 pool5 (by decide) (by omega) hr5 (le_trans (by decide) hp5_l) hc_k2
  have h6 := uncomputeAddShiftedOop0T_stat v1 v0 1 gHalf hc_gH
  have h7 := uncomputeAddShiftedOop0T_stat y3 y1 2 v1 hc_v1
  have h8 := uncomputeAddShiftedOop0T_stat y2 (one :: y0r) 2 v0 hc_v0
  simp only [List.length_cons, hy0r, hy1, hy2, hy3, hv0_l, hv1_l, hgH_l] at h2 h3 h4 h6 h7 h8
  exact (((((((h1.append h2).append h3).append h4).append h5).append h6).append h7).append h8).append h1

private theorem clearR5Opt_stat {U : List Wire} (y0r y1 y2 y3 r5 sc5 : List Wire)
    (hctx : CtxOK U (y0r ++ y1 ++ y2 ++ y3 ++ r5 ++ sc5))
    (hy0r : y0r.length = 63) (hy1 : y1.length = 64) (hy2 : y2.length = 64) (hy3 : y3.length = 64)
    (hr5 : r5.length = 136) (hsc : 866 ≤ sc5.length) :
    ProgStat U (clearR5Opt y0r y1 y2 y3 r5 sc5) clearR5OptCnt := by
  unfold clearR5Opt clearR5OptCnt
  dsimp only
  set one := sc5.headD 0
  set r0 := sc5.tail
  set v0 := r0.take 67
  set r1 := r0.drop 67
  set v1 := r1.take 67
  set r2 := r1.drop 67
  set gHalf := r2.take 68
  set pool5 := r2.drop 68
  have hcnt : ∀ w, ([one] : List Wire).count w + v0.count w + v1.count w + gHalf.count w + pool5.count w = sc5.count w := by
    intro w
    have h0 := count_headD_tail sc5 (by omega) w
    have h1 := count_take_drop r0 67 w
    have h2 := count_take_drop r1 67 w
    have h3 := count_take_drop r2 68 w
    dsimp only [one, r0, v0, r1, v1, r2, gHalf, pool5] at h0 h1 h2 h3 ⊢; omega
  have hr0_l : r0.length = sc5.length - 1 := List.length_tail
  have hv0_l : v0.length = 67 := by simp [v0, hr0_l]; omega
  have hr1_l : r1.length = sc5.length - 68 := by simp [r1, hr0_l]; omega
  have hv1_l : v1.length = 67 := by simp [v1, hr1_l]; omega
  have hr2_l : r2.length = sc5.length - 135 := by simp [r2, hr1_l]; omega
  have hgH_l : gHalf.length = 68 := by simp [gHalf, hr2_l]; omega
  have hp5_l : 663 ≤ pool5.length := by simp [pool5, hr2_l]; omega
  have hone_U : one ∈ U := CtxOK.mem_of_count_le hctx (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)
  have hc_v0 : CtxOK U (y2 ++ (one :: y0r) ++ v0) :=
    CtxOK.of_count_le hctx (fun w => by
      have := hcnt w; simp only [List.count_append, List.count_cons, List.count_nil] at this ⊢; omega)
  have hc_v1 : CtxOK U (y3 ++ y1 ++ v1) :=
    CtxOK.of_count_le hctx (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)
  have hc_gH : CtxOK U (v1 ++ v0 ++ gHalf) :=
    CtxOK.of_count_le hctx (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)
  have hc_k2 : CtxOK U (gHalf ++ r5 ++ pool5) :=
    CtxOK.of_count_le hctx (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)
  have h1 := ProgStat.X hone_U
  have h2 := addShiftedOop_stat y2 (one :: y0r) 2 v0 hc_v0
  have h3 := addShiftedOop_stat y3 y1 2 v1 hc_v1
  have h4 := addShiftedOop_stat v1 v0 1 gHalf hc_gH
  have h5 := k2HeldV3Clear_stat 34 gHalf r5 pool5 (by decide) (by omega) hr5 (le_trans (by decide) hp5_l) hc_k2
  have h6 := uncomputeAddShiftedOop0T_stat v1 v0 1 gHalf hc_gH
  have h7 := uncomputeAddShiftedOop0T_stat y3 y1 2 v1 hc_v1
  have h8 := uncomputeAddShiftedOop0T_stat y2 (one :: y0r) 2 v0 hc_v0
  simp only [List.length_cons, hy0r, hy1, hy2, hy3, hv0_l, hv1_l, hgH_l] at h2 h3 h4 h6 h7 h8
  exact (((((((h1.append h2).append h3).append h4).append h5).append h6).append h7).append h8).append h1

private theorem makeR6Opt_stat {U : List Wire} (y3 r6Hi sc6 : List Wire)
    (hctx : CtxOK U (y3 ++ r6Hi ++ sc6))
    (hy3 : y3.length = 64) (hr6 : r6Hi.length = 126) (hsc : 535 ≤ sc6.length) :
    ProgStat U (makeR6Opt y3 r6Hi sc6) makeR6OptCnt := by
  unfold makeR6Opt makeR6OptCnt
  dsimp only
  set r6_0 := sc6.headD 0
  set r0 := sc6.tail
  set r6_1 := r0.headD 0
  set pool6 := r0.tail
  have hcnt : ∀ w, ([r6_0] : List Wire).count w + ([r6_1] : List Wire).count w + pool6.count w = sc6.count w := by
    intro w
    have h0 := count_headD_tail sc6 (by omega) w
    have h1 := count_headD_tail r0 (by simp [r0]; omega) w
    dsimp only [r6_0, r0, r6_1, pool6] at h0 h1 ⊢; omega
  have hp6_l : 533 ≤ pool6.length := by simp [pool6, r0]; omega
  have hc_k2 : CtxOK U (y3 ++ (r6_0 :: r6_1 :: r6Hi) ++ pool6) :=
    CtxOK.of_count_le hctx (fun w => by
      have := hcnt w; simp only [List.count_append, List.count_cons, List.count_nil] at this ⊢; omega)
  have hy3_0_cnt : ∀ w, ([y3.headD 0] : List Wire).count w ≤ y3.count w := by
    intro w; have := count_headD_tail y3 (by omega) w; omega
  have hy3_U : y3.headD 0 ∈ U :=
    CtxOK.mem_of_count_le hctx (fun w => by have _c0 := hy3_0_cnt w; simp only [List.count_append]; clear * - _c0; omega)
  have hr60_U : r6_0 ∈ U :=
    CtxOK.mem_of_count_le hctx (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)
  have hne : y3.headD 0 ≠ r6_0 :=
    CtxOK.ne_of_count_le hctx (fun w => by
      have h1 := hy3_0_cnt w; have h2 := hcnt w
      simp only [List.count_append, List.count_cons, List.count_nil] at h1 h2 ⊢; omega)
  exact (k2HeldV3Make_stat 32 y3 (r6_0 :: r6_1 :: r6Hi) pool6 (by decide) hy3 (by simp [hr6])
    (le_trans (by decide) hp6_l) hc_k2).append (ProgStat.CX hy3_U hr60_U hne)

private theorem clearR6Opt_stat {U : List Wire} (y3 r6Hi sc6 : List Wire)
    (hctx : CtxOK U (y3 ++ r6Hi ++ sc6))
    (hy3 : y3.length = 64) (hr6 : r6Hi.length = 126) (hsc : 535 ≤ sc6.length) :
    ProgStat U (clearR6Opt y3 r6Hi sc6) clearR6OptCnt := by
  unfold clearR6Opt clearR6OptCnt
  dsimp only
  set r6_0 := sc6.headD 0
  set r0 := sc6.tail
  set r6_1 := r0.headD 0
  set pool6 := r0.tail
  have hcnt : ∀ w, ([r6_0] : List Wire).count w + ([r6_1] : List Wire).count w + pool6.count w = sc6.count w := by
    intro w
    have h0 := count_headD_tail sc6 (by omega) w
    have h1 := count_headD_tail r0 (by simp [r0]; omega) w
    dsimp only [r6_0, r0, r6_1, pool6] at h0 h1 ⊢; omega
  have hp6_l : 533 ≤ pool6.length := by simp [pool6, r0]; omega
  have hc_k2 : CtxOK U (y3 ++ (r6_0 :: r6_1 :: r6Hi) ++ pool6) :=
    CtxOK.of_count_le hctx (fun w => by
      have := hcnt w; simp only [List.count_append, List.count_cons, List.count_nil] at this ⊢; omega)
  have hy3_0_cnt : ∀ w, ([y3.headD 0] : List Wire).count w ≤ y3.count w := by
    intro w; have := count_headD_tail y3 (by omega) w; omega
  have hy3_U : y3.headD 0 ∈ U :=
    CtxOK.mem_of_count_le hctx (fun w => by have _c0 := hy3_0_cnt w; simp only [List.count_append]; clear * - _c0; omega)
  have hr60_U : r6_0 ∈ U :=
    CtxOK.mem_of_count_le hctx (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)
  have hne : y3.headD 0 ≠ r6_0 :=
    CtxOK.ne_of_count_le hctx (fun w => by
      have h1 := hy3_0_cnt w; have h2 := hcnt w
      simp only [List.count_append, List.count_cons, List.count_nil] at h1 h2 ⊢; omega)
  exact (ProgStat.CX hy3_U hr60_U hne).append
    (k2HeldV3Clear_stat 32 y3 (r6_0 :: r6_1 :: r6Hi) pool6 (by decide) hy3 (by simp [hr6])
      (le_trans (by decide) hp6_l) hc_k2)

private theorem makeR1Opt_stat {U : List Wire} (y0r y2 t1 r1 sc1 : List Wire)
    (hctx : CtxOK U (y0r ++ y2 ++ t1 ++ r1 ++ sc1))
    (hy0r : y0r.length = 63) (hy2 : y2.length = 64) (ht1 : t1.length = 65)
    (hr1 : r1.length = 132) (hsc : 632 ≤ sc1.length) :
    ProgStat U (makeR1Opt y0r y2 t1 r1 sc1) makeR1OptCnt := by
  unfold makeR1Opt makeR1OptCnt
  dsimp only
  set g1 := sc1.take 66
  set pool1 := sc1.drop 66
  set one := pool1.headD 0
  set t0 := pool1.tail.take 65
  have hg1_l : g1.length = 66 := by simp [g1]; omega
  have hp1_l : 566 ≤ pool1.length := by simp [pool1]; omega
  have ht0_l : t0.length = 65 := by simp [t0]; omega
  have hcnt : ∀ w, g1.count w + pool1.count w = sc1.count w := fun w => count_take_drop sc1 66 w
  have hp1_cnt : ∀ w, ([one] : List Wire).count w + t0.count w ≤ pool1.count w := by
    intro w
    have h0 := count_headD_tail pool1 (by omega) w
    have h1 := count_take_drop pool1.tail 65 w
    dsimp only [one, t0] at h0 h1 ⊢; omega
  have hone_U : one ∈ U := CtxOK.mem_of_count_le hctx (fun w => by
    have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [List.count_append]; clear * - _c0 _c1; omega)
  have hc_t0 : CtxOK U ((one :: y0r) ++ y2 ++ t0) :=
    CtxOK.of_count_le hctx (fun w => by
      have _c0 := hcnt w; have _c1 := hp1_cnt w
      simp only [List.count_append, List.count_cons, List.count_nil] at _c0 _c1 ⊢; omega)
  have hc_g1 : CtxOK U (t0 ++ t1 ++ g1) :=
    CtxOK.of_count_le hctx (fun w => by
      have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [List.count_append]; clear * - _c0 _c1; omega)
  have hc_k2 : CtxOK U (g1 ++ r1 ++ pool1) :=
    CtxOK.of_count_le hctx (fun w => by
      have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)
  have h1 := ProgStat.X hone_U
  have h2 := addOddOutOfPlace_stat (one :: y0r) y2 t0 hc_t0
  have h3 := addOutOfPlace_stat t0 t1 g1 hc_g1
  have h4 := uncomputeAddOop0T_stat (one :: y0r) y2 t0 hc_t0
  have h6 := k2HeldV3Make_stat 33 g1 r1 pool1 (by decide) hg1_l hr1 (le_trans (by decide) hp1_l) hc_k2
  have h9 := uncomputeAddOop0T_stat t0 t1 g1 hc_g1
  simp only [List.length_cons, hy0r, hy2, ht1, ht0_l, hg1_l] at h2 h3 h4 h9
  exact (((((((((h1.append h2).append h3).append h4).append h1).append h6).append h1).append h2).append h9).append h4).append h1

private theorem clearR1Opt_stat {U : List Wire} (y0r y2 t1 r1 sc1 : List Wire)
    (hctx : CtxOK U (y0r ++ y2 ++ t1 ++ r1 ++ sc1))
    (hy0r : y0r.length = 63) (hy2 : y2.length = 64) (ht1 : t1.length = 65)
    (hr1 : r1.length = 132) (hsc : 632 ≤ sc1.length) :
    ProgStat U (clearR1Opt y0r y2 t1 r1 sc1) clearR1OptCnt := by
  unfold clearR1Opt clearR1OptCnt
  dsimp only
  set g1 := sc1.take 66
  set pool1 := sc1.drop 66
  set one := pool1.headD 0
  set t0 := pool1.tail.take 65
  have hg1_l : g1.length = 66 := by simp [g1]; omega
  have hp1_l : 566 ≤ pool1.length := by simp [pool1]; omega
  have ht0_l : t0.length = 65 := by simp [t0]; omega
  have hcnt : ∀ w, g1.count w + pool1.count w = sc1.count w := fun w => count_take_drop sc1 66 w
  have hp1_cnt : ∀ w, ([one] : List Wire).count w + t0.count w ≤ pool1.count w := by
    intro w
    have h0 := count_headD_tail pool1 (by omega) w
    have h1 := count_take_drop pool1.tail 65 w
    dsimp only [one, t0] at h0 h1 ⊢; omega
  have hone_U : one ∈ U := CtxOK.mem_of_count_le hctx (fun w => by
    have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [List.count_append]; clear * - _c0 _c1; omega)
  have hc_t0 : CtxOK U ((one :: y0r) ++ y2 ++ t0) :=
    CtxOK.of_count_le hctx (fun w => by
      have _c0 := hcnt w; have _c1 := hp1_cnt w
      simp only [List.count_append, List.count_cons, List.count_nil] at _c0 _c1 ⊢; omega)
  have hc_g1 : CtxOK U (t0 ++ t1 ++ g1) :=
    CtxOK.of_count_le hctx (fun w => by
      have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [List.count_append]; clear * - _c0 _c1; omega)
  have hc_k2 : CtxOK U (g1 ++ r1 ++ pool1) :=
    CtxOK.of_count_le hctx (fun w => by
      have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)
  have h1 := ProgStat.X hone_U
  have h2 := addOddOutOfPlace_stat (one :: y0r) y2 t0 hc_t0
  have h3 := addOutOfPlace_stat t0 t1 g1 hc_g1
  have h4 := uncomputeAddOop0T_stat (one :: y0r) y2 t0 hc_t0
  have h6 := k2HeldV3Clear_stat 33 g1 r1 pool1 (by decide) hg1_l hr1 (le_trans (by decide) hp1_l) hc_k2
  have h9 := uncomputeAddOop0T_stat t0 t1 g1 hc_g1
  simp only [List.length_cons, hy0r, hy2, ht1, ht0_l, hg1_l] at h2 h3 h4 h9
  exact (((((((((h1.append h2).append h3).append h4).append h1).append h6).append h1).append h2).append h9).append h4).append h1

private theorem makeR2Opt_stat {U : List Wire} (y0r y2 t1 r2 sc2 : List Wire)
    (hctx : CtxOK U (y0r ++ y2 ++ t1 ++ r2 ++ sc2))
    (hy0r : y0r.length = 63) (hy2 : y2.length = 64) (ht1 : t1.length = 65)
    (hr2 : r2.length = 130) (hsc : 389 ≤ sc2.length) :
    ProgStat U (makeR2Opt y0r y2 t1 r2 sc2) (makeR2OptCnt (sc2.length - 132)) := by
  unfold makeR2Opt makeR2OptCnt
  dsimp only
  set one := sc2.headD 0
  set r0 := sc2.tail
  set t0 := r0.take 65
  set s1 := r0.drop 65
  set gM1 := s1.take 65
  set s2 := s1.drop 65
  set sgnM1 := s2.headD 0
  set pool2 := s2.tail
  have hcnt : ∀ w, ([one] : List Wire).count w + t0.count w + gM1.count w + ([sgnM1] : List Wire).count w + pool2.count w = sc2.count w := by
    intro w
    have h0 := count_headD_tail sc2 (by omega) w
    have h1 := count_take_drop r0 65 w
    have h2 := count_take_drop s1 65 w
    have h3 := count_headD_tail s2 (by simp [s2, s1, r0]; omega) w
    dsimp only [one, r0, t0, s1, gM1, s2, sgnM1, pool2] at h0 h1 h2 h3 ⊢; omega
  have ht0_l : t0.length = 65 := by simp [t0, r0]; omega
  have hgM1_l : gM1.length = 65 := by simp [gM1, s1, r0]; omega
  have hp2_l : pool2.length = sc2.length - 132 := by simp [pool2, s2, s1, r0]
  have hc_ad : CtxOK U (t0 ++ t1 ++ gM1 ++ [sgnM1] ++ pool2) :=
    CtxOK.of_count_le hctx (fun w => by
      have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)
  have hok_ad : (absDiffOopCnt t0.length t1.length gM1.length pool2.length).1 = true := by
    rw [ht0_l, ht1, hgM1_l, hp2_l]; unfold absDiffOopCnt; dsimp only; rw [if_pos (by omega)]
  have hB2 := absDiffOop_stat t0 t1 gM1 sgnM1 pool2 hc_ad hok_ad
  rcases he2 : absDiffOop t0 t1 gM1 sgnM1 pool2 with ⟨eB2, dM1, p9⟩
  rw [he2] at hB2; dsimp only at hB2 ⊢
  have hdM1_l : dM1.length = 65 := by rw [hB2.2.1, ht0_l, ht1]; rfl
  have hp9_l : p9.length = (absDiffOopCnt 65 65 65 (sc2.length - 132)).2.2 := by
    simpa [ht0_l, ht1, hgM1_l, hp2_l] using hB2.2.2.1
  have hp9_ge : 192 ≤ p9.length := by
    rw [hp9_l]; unfold absDiffOopCnt; dsimp only; rw [if_pos (by omega)]; dsimp only; omega
  have hc_r2 : CtxOK U (gM1 ++ r2 ++ p9) :=
    CtxOK.of_count_le hctx (fun w => by
      have h1 := hcnt w; have h2 := hB2.2.2.2 w; simp only [List.count_append] at h1 h2 ⊢; omega)
  have hR2 := directSquareMake_stat gM1 r2 false p9 hc_r2 (by omega) (by simp [hr2, hgM1_l]) (by simp [hgM1_l]; omega)
  rcases he3 : directSquareMake gM1 r2 false p9 with ⟨pR2, p11⟩
  rw [he3] at hR2; dsimp only at hR2 ⊢
  have hc_uad : CtxOK U (t0 ++ t1 ++ gM1 ++ [sgnM1] ++ dM1 ++ p11) :=
    CtxOK.of_count_le hctx (fun w => by
      have h1 := hcnt w; have h2 := hB2.2.2.2 w; have h3 := hR2.2.2 w
      simp only [List.count_append] at h1 h2 h3 ⊢; omega)
  have hC1 := uncomputeAbsDiffOop0T_stat t0 t1 gM1 sgnM1 dM1 p11 hc_uad
  rcases he4 : uncomputeAbsDiffOop0T t0 t1 gM1 sgnM1 dM1 p11 with ⟨eC1, p12⟩
  rw [he4] at hC1; dsimp only at hC1 ⊢
  have hone_U : one ∈ U := CtxOK.mem_of_count_le hctx (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)
  have hc_t0 : CtxOK U ((one :: y0r) ++ y2 ++ t0) :=
    CtxOK.of_count_le hctx (fun w => by
      have := hcnt w; simp only [List.count_append, List.count_cons, List.count_nil] at this ⊢; omega)
  have h_x := ProgStat.X hone_U
  have h_t0 := addOddOutOfPlace_stat (one :: y0r) y2 t0 hc_t0
  have h_ut0 := uncomputeAddOop0T_stat (one :: y0r) y2 t0 hc_t0
  have hB2_s := hB2.1
  have hR2_s := hR2.1
  have hC1_s := hC1.1
  simp only [List.length_cons, hy0r, hy2, ht1, ht0_l, hgM1_l, hr2, hdM1_l, hp2_l, hR2.2.1, hp9_l]
    at h_t0 hB2_s hR2_s hC1_s h_ut0
  exact (((((h_x.append h_t0).append hB2_s).append hR2_s).append hC1_s).append h_ut0).append h_x

private theorem clearR2Opt_stat {U : List Wire} (y0r y2 t1 r2 sc2 : List Wire)
    (hctx : CtxOK U (y0r ++ y2 ++ t1 ++ r2 ++ sc2))
    (hy0r : y0r.length = 63) (hy2 : y2.length = 64) (ht1 : t1.length = 65)
    (hr2 : r2.length = 130) (hsc : 389 ≤ sc2.length) :
    ProgStat U (clearR2Opt y0r y2 t1 r2 sc2) (clearR2OptCnt (sc2.length - 132)) := by
  unfold clearR2Opt clearR2OptCnt
  dsimp only
  set one := sc2.headD 0
  set r0 := sc2.tail
  set t0 := r0.take 65
  set s1 := r0.drop 65
  set gM1 := s1.take 65
  set s2 := s1.drop 65
  set sgnM1 := s2.headD 0
  set pool2 := s2.tail
  have hcnt : ∀ w, ([one] : List Wire).count w + t0.count w + gM1.count w + ([sgnM1] : List Wire).count w + pool2.count w = sc2.count w := by
    intro w
    have h0 := count_headD_tail sc2 (by omega) w
    have h1 := count_take_drop r0 65 w
    have h2 := count_take_drop s1 65 w
    have h3 := count_headD_tail s2 (by simp [s2, s1, r0]; omega) w
    dsimp only [one, r0, t0, s1, gM1, s2, sgnM1, pool2] at h0 h1 h2 h3 ⊢; omega
  have ht0_l : t0.length = 65 := by simp [t0, r0]; omega
  have hgM1_l : gM1.length = 65 := by simp [gM1, s1, r0]; omega
  have hp2_l : pool2.length = sc2.length - 132 := by simp [pool2, s2, s1, r0]
  have hc_ad : CtxOK U (t0 ++ t1 ++ gM1 ++ [sgnM1] ++ pool2) :=
    CtxOK.of_count_le hctx (fun w => by
      have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)
  have hok_ad : (absDiffOopCnt t0.length t1.length gM1.length pool2.length).1 = true := by
    rw [ht0_l, ht1, hgM1_l, hp2_l]; unfold absDiffOopCnt; dsimp only; rw [if_pos (by omega)]
  have h6b := absDiffOop_stat t0 t1 gM1 sgnM1 pool2 hc_ad hok_ad
  rcases he1 : absDiffOop t0 t1 gM1 sgnM1 pool2 with ⟨e6b, dM1, p9⟩
  rw [he1] at h6b; dsimp only at h6b ⊢
  have hdM1_l : dM1.length = 65 := by rw [h6b.2.1, ht0_l, ht1]; rfl
  have hp9_l : p9.length = (absDiffOopCnt 65 65 65 (sc2.length - 132)).2.2 := by
    simpa [ht0_l, ht1, hgM1_l, hp2_l] using h6b.2.2.1
  have hp9_ge : 192 ≤ p9.length := by
    rw [hp9_l]; unfold absDiffOopCnt; dsimp only; rw [if_pos (by omega)]; dsimp only; omega
  have hc_r2 : CtxOK U (gM1 ++ r2 ++ p9) :=
    CtxOK.of_count_le hctx (fun w => by
      have h1 := hcnt w; have h2 := h6b.2.2.2 w; simp only [List.count_append] at h1 h2 ⊢; omega)
  have hR2 := directSquareClear_stat gM1 r2 false p9 hc_r2 (by omega) (by simp [hr2, hgM1_l]) (by simp [hgM1_l]; omega)
  rcases he2 : directSquareClear gM1 r2 false p9 with ⟨pR2, p11⟩
  rw [he2] at hR2; dsimp only at hR2 ⊢
  have hc_uad : CtxOK U (t0 ++ t1 ++ gM1 ++ [sgnM1] ++ dM1 ++ p11) :=
    CtxOK.of_count_le hctx (fun w => by
      have h1 := hcnt w; have h2 := h6b.2.2.2 w; have h3 := hR2.2.2 w
      simp only [List.count_append] at h1 h2 h3 ⊢; omega)
  have h7a := uncomputeAbsDiffOop0T_stat t0 t1 gM1 sgnM1 dM1 p11 hc_uad
  rcases he3 : uncomputeAbsDiffOop0T t0 t1 gM1 sgnM1 dM1 p11 with ⟨e7a, p12⟩
  rw [he3] at h7a; dsimp only at h7a ⊢
  have hone_U : one ∈ U := CtxOK.mem_of_count_le hctx (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)
  have hc_t0 : CtxOK U ((one :: y0r) ++ y2 ++ t0) :=
    CtxOK.of_count_le hctx (fun w => by
      have := hcnt w; simp only [List.count_append, List.count_cons, List.count_nil] at this ⊢; omega)
  have h_x := ProgStat.X hone_U
  have h_t0 := addOddOutOfPlace_stat (one :: y0r) y2 t0 hc_t0
  have h_ut0 := uncomputeAddOop0T_stat (one :: y0r) y2 t0 hc_t0
  have h6b_s := h6b.1
  have hR2_s := hR2.1
  have h7a_s := h7a.1
  simp only [List.length_cons, hy0r, hy2, ht1, ht0_l, hgM1_l, hr2, hdM1_l, hp2_l, hR2.2.1, hp9_l]
    at h_t0 h6b_s hR2_s h7a_s h_ut0
  exact (((((h_x.append h_t0).append h6b_s).append hR2_s).append h7a_s).append h_ut0).append h_x

private theorem makeR162Opt_stat {U : List Wire} (y0r y1 y2 y3 r1 r2 r6Hi sc162 : List Wire)
    (hctx : CtxOK U (y0r ++ y1 ++ y2 ++ y3 ++ r1 ++ r2 ++ r6Hi ++ sc162))
    (hy0r : y0r.length = 63) (hy1 : y1.length = 64) (hy2 : y2.length = 64) (hy3 : y3.length = 64)
    (hr1 : r1.length = 132) (hr2 : r2.length = 130) (hr6 : r6Hi.length = 126)
    (hsc : 470 ≤ sc162.length) :
    ProgStat U (makeR162Opt y0r y1 y2 y3 r1 r2 r6Hi sc162) (makeR162OptCnt (sc162.length - 197)) := by
  unfold makeR162Opt makeR162OptCnt
  dsimp only
  set t1 := sc162.take 65
  set rem := sc162.drop 65
  have ht1_l : t1.length = 65 := by simp [t1]; omega
  have hrem_l : rem.length = sc162.length - 65 := by simp [rem]
  have hcnt : ∀ w, t1.count w + rem.count w = sc162.count w := fun w => count_take_drop sc162 65 w
  have hc_t1 : CtxOK U (y1 ++ y3 ++ t1) :=
    CtxOK.of_count_le hctx (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)
  have hc_r1 : CtxOK U (y0r ++ y2 ++ t1 ++ r1 ++ (r2 ++ r6Hi ++ rem)) :=
    CtxOK.of_count_le hctx (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)
  have hc_r6 : CtxOK U (y3 ++ r6Hi ++ (r2 ++ rem)) :=
    CtxOK.of_count_le hctx (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)
  have hc_r2 : CtxOK U (y0r ++ y2 ++ t1 ++ r2 ++ rem) :=
    CtxOK.of_count_le hctx (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)
  have h_t1 := addOutOfPlace_stat y1 y3 t1 hc_t1
  have h_ut1 := uncomputeAddOop0T_stat y1 y3 t1 hc_t1
  simp only [hy1, hy3, ht1_l] at h_t1 h_ut1
  have h1 := makeR1Opt_stat y0r y2 t1 r1 (r2 ++ r6Hi ++ rem) hc_r1 hy0r hy2 ht1_l hr1
    (by simp only [List.length_append, hr2, hr6, hrem_l]; omega)
  have h6 := makeR6Opt_stat y3 r6Hi (r2 ++ rem) hc_r6 hy3 hr6
    (by simp only [List.length_append, hr2, hrem_l]; omega)
  have h2 := makeR2Opt_stat y0r y2 t1 r2 rem hc_r2 hy0r hy2 ht1_l hr2 (by omega)
  have hsub : rem.length - 132 = sc162.length - 197 := by omega
  rw [hsub] at h2
  exact (((h_t1.append h1).append h6).append h2).append h_ut1

private theorem clearR261Opt_stat {U : List Wire} (y0r y1 y2 y3 r1 r2 r6Hi sc162 : List Wire)
    (hctx : CtxOK U (y0r ++ y1 ++ y2 ++ y3 ++ r1 ++ r2 ++ r6Hi ++ sc162))
    (hy0r : y0r.length = 63) (hy1 : y1.length = 64) (hy2 : y2.length = 64) (hy3 : y3.length = 64)
    (hr1 : r1.length = 132) (hr2 : r2.length = 130) (hr6 : r6Hi.length = 126)
    (hsc : 470 ≤ sc162.length) :
    ProgStat U (clearR261Opt y0r y1 y2 y3 r1 r2 r6Hi sc162) (clearR261OptCnt (sc162.length - 197)) := by
  unfold clearR261Opt clearR261OptCnt
  dsimp only
  set t1 := sc162.take 65
  set rem := sc162.drop 65
  have ht1_l : t1.length = 65 := by simp [t1]; omega
  have hrem_l : rem.length = sc162.length - 65 := by simp [rem]
  have hcnt : ∀ w, t1.count w + rem.count w = sc162.count w := fun w => count_take_drop sc162 65 w
  have hc_t1 : CtxOK U (y1 ++ y3 ++ t1) :=
    CtxOK.of_count_le hctx (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)
  have hc_r1 : CtxOK U (y0r ++ y2 ++ t1 ++ r1 ++ (r2 ++ r6Hi ++ rem)) :=
    CtxOK.of_count_le hctx (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)
  have hc_r6 : CtxOK U (y3 ++ r6Hi ++ (r2 ++ rem)) :=
    CtxOK.of_count_le hctx (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)
  have hc_r2 : CtxOK U (y0r ++ y2 ++ t1 ++ r2 ++ rem) :=
    CtxOK.of_count_le hctx (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)
  have h_t1 := addOutOfPlace_stat y1 y3 t1 hc_t1
  have h_ut1 := uncomputeAddOop0T_stat y1 y3 t1 hc_t1
  simp only [hy1, hy3, ht1_l] at h_t1 h_ut1
  have h2 := clearR2Opt_stat y0r y2 t1 r2 rem hc_r2 hy0r hy2 ht1_l hr2 (by omega)
  have hsub : rem.length - 132 = sc162.length - 197 := by omega
  rw [hsub] at h2
  have h6 := clearR6Opt_stat y3 r6Hi (r2 ++ rem) hc_r6 hy3 hr6
    (by simp only [List.length_append, hr2, hrem_l]; omega)
  have h1 := clearR1Opt_stat y0r y2 t1 r1 (r2 ++ r6Hi ++ rem) hc_r1 hy0r hy2 ht1_l hr1
    (by simp only [List.length_append, hr2, hr6, hrem_l]; omega)
  exact (((h_t1.append h2).append h6).append h1).append h_ut1

private theorem makeR34Opt_stat {U : List Wire} (y0r y1 y2 y3 r3 r4 sc34 : List Wire)
    (hctx : CtxOK U (y0r ++ y1 ++ y2 ++ y3 ++ r3 ++ r4 ++ sc34))
    (hy0r : y0r.length = 63) (hy1 : y1.length = 64) (hy2 : y2.length = 64) (hy3 : y3.length = 64)
    (hr3 : r3.length = 136) (hr4 : r4.length = 135) (hsc : 204 ≤ sc34.length) :
    ProgStat U (makeR34Opt y0r y1 y2 y3 r3 r4 sc34) makeR34OptCnt := by
  unfold makeR34Opt makeR34OptCnt
  dsimp only
  set one := sc34.headD 0
  set s0 := sc34.tail
  set u0 := s0.take 67
  set s1 := s0.drop 67
  set u1 := s1.take 67
  set s2 := s1.drop 67
  set g2 := s2.take 67
  set s3 := s2.drop 67
  set sgnM2 := s3.headD 0
  set r4Top := s3.tail.headD 0
  have hcnt : ∀ w, ([one] : List Wire).count w + u0.count w + u1.count w + g2.count w +
      ([sgnM2] : List Wire).count w + ([r4Top] : List Wire).count w ≤ sc34.count w := by
    intro w
    have h0 := count_headD_tail sc34 (by omega) w
    have h1 := count_take_drop s0 67 w
    have h2 := count_take_drop s1 67 w
    have h3 := count_take_drop s2 67 w
    have hs3_l : 2 ≤ s3.length := by simp [s3, s2, s1, s0]; omega
    have h4 := count_headD_tail s3 (by omega) w
    have h5 := count_headD_tail s3.tail (by simp; omega) w
    dsimp only [one, s0, u0, s1, u1, s2, g2, s3, sgnM2, r4Top] at h0 h1 h2 h3 h4 h5 ⊢; omega
  have hu0_l : u0.length = 67 := by simp [u0, s0]; omega
  have hu0t_l : u0.tail.length = 66 := by simp [hu0_l]
  have hu1_l : u1.length = 67 := by simp [u1, s1, s0]; omega
  have hg2_l : g2.length = 67 := by simp [g2, s2, s1, s0]; omega
  have hone_U : one ∈ U := CtxOK.mem_of_count_le hctx (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)
  have hc_u0 : CtxOK U ((one :: y0r) ++ y2 ++ u0) :=
    CtxOK.of_count_le hctx (fun w => by
      have := hcnt w; simp only [List.count_append, List.count_cons, List.count_nil] at this ⊢; omega)
  have hc_u1 : CtxOK U (y1 ++ y3 ++ u1) :=
    CtxOK.of_count_le hctx (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)
  have hc_g2 : CtxOK U (u0.tail ++ u1 ++ g2) :=
    CtxOK.of_count_le hctx (fun w => by
      have h1 := hcnt w; have h2 := count_tail_le u0 w; simp only [List.count_append]; omega)
  have hc_r3 : CtxOK U (g2 ++ r3 ++ r4) :=
    CtxOK.of_count_le hctx (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)
  have hc_oad : CtxOK U (u0.tail ++ u1 ++ g2 ++ [sgnM2]) :=
    CtxOK.of_count_le hctx (fun w => by
      have h1 := hcnt w; have h2 := count_tail_le u0 w; simp only [List.count_append]; omega)
  have hc_r4 : CtxOK U (g2 ++ (r4 ++ [r4Top]) ++ u0) :=
    CtxOK.of_count_le hctx (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)
  have hR3 := directSquareMake_stat g2 r3 true r4 hc_r3 (by omega) (by simp [hr3, hg2_l]) (by simp [hr4, hg2_l])
  rcases he1 : directSquareMake g2 r3 true r4 with ⟨pR3, _⟩
  rw [he1] at hR3; dsimp only at hR3 ⊢
  have hR4 := directSquareMake_stat g2 (r4 ++ [r4Top]) true u0 hc_r4 (by omega) (by simp [hr4, hg2_l]) (by simp [hu0_l, hg2_l])
  rcases he2 : directSquareMake g2 (r4 ++ [r4Top]) true u0 with ⟨pR4, _⟩
  rw [he2] at hR4; dsimp only at hR4 ⊢
  have h_x := ProgStat.X hone_U
  have h_u0 := addShiftedOop_stat (one :: y0r) y2 2 u0 hc_u0
  have h_u1 := addShiftedOop_stat y1 y3 2 u1 hc_u1
  have h_g2 := addOutOfPlace_stat u0.tail u1 g2 hc_g2
  have h_ug2 := uncomputeAddOop0T_stat u0.tail u1 g2 hc_g2
  have h_om := oddAbsDiffHalfMake_stat u0.tail u1 g2 sgnM2 hc_oad
  have h_uu0 := uncomputeAddShiftedOop0T_stat (one :: y0r) y2 2 u0 hc_u0
  have h_oc := oddAbsDiffHalfClear_stat u0.tail u1 g2 sgnM2 hc_oad
  have h_uu1 := uncomputeAddShiftedOop0T_stat y1 y3 2 u1 hc_u1
  have hR3_s := hR3.1; have hR4_s := hR4.1
  simp only [List.length_cons, List.length_append, List.length_singleton,
    hy0r, hy1, hy2, hy3, hu0_l, hu0t_l, hu1_l, hg2_l, hr3, hr4]
    at h_u0 h_u1 h_g2 hR3_s h_ug2 h_om h_uu0 hR4_s h_oc h_uu1
  exact ((((((((((((h_x.append h_u0).append h_u1).append h_g2).append hR3_s).append h_ug2).append
    h_om).append h_uu0).append hR4_s).append h_u0).append h_oc).append h_uu1).append h_uu0).append h_x

private theorem clearR43Opt_stat {U : List Wire} (y0r y1 y2 y3 r3 r4 sc34 : List Wire)
    (hctx : CtxOK U (y0r ++ y1 ++ y2 ++ y3 ++ r3 ++ r4 ++ sc34))
    (hy0r : y0r.length = 63) (hy1 : y1.length = 64) (hy2 : y2.length = 64) (hy3 : y3.length = 64)
    (hr3 : r3.length = 136) (hr4 : r4.length = 135) (hsc : 204 ≤ sc34.length) :
    ProgStat U (clearR43Opt y0r y1 y2 y3 r3 r4 sc34) clearR43OptCnt := by
  unfold clearR43Opt clearR43OptCnt
  dsimp only
  set one := sc34.headD 0
  set s0 := sc34.tail
  set u0 := s0.take 67
  set s1 := s0.drop 67
  set u1 := s1.take 67
  set s2 := s1.drop 67
  set g2 := s2.take 67
  set s3 := s2.drop 67
  set sgnM2 := s3.headD 0
  set r4Top := s3.tail.headD 0
  have hcnt : ∀ w, ([one] : List Wire).count w + u0.count w + u1.count w + g2.count w +
      ([sgnM2] : List Wire).count w + ([r4Top] : List Wire).count w ≤ sc34.count w := by
    intro w
    have h0 := count_headD_tail sc34 (by omega) w
    have h1 := count_take_drop s0 67 w
    have h2 := count_take_drop s1 67 w
    have h3 := count_take_drop s2 67 w
    have hs3_l : 2 ≤ s3.length := by simp [s3, s2, s1, s0]; omega
    have h4 := count_headD_tail s3 (by omega) w
    have h5 := count_headD_tail s3.tail (by simp; omega) w
    dsimp only [one, s0, u0, s1, u1, s2, g2, s3, sgnM2, r4Top] at h0 h1 h2 h3 h4 h5 ⊢; omega
  have hu0_l : u0.length = 67 := by simp [u0, s0]; omega
  have hu0t_l : u0.tail.length = 66 := by simp [hu0_l]
  have hu1_l : u1.length = 67 := by simp [u1, s1, s0]; omega
  have hg2_l : g2.length = 67 := by simp [g2, s2, s1, s0]; omega
  have hone_U : one ∈ U := CtxOK.mem_of_count_le hctx (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)
  have hc_u0 : CtxOK U ((one :: y0r) ++ y2 ++ u0) :=
    CtxOK.of_count_le hctx (fun w => by
      have := hcnt w; simp only [List.count_append, List.count_cons, List.count_nil] at this ⊢; omega)
  have hc_u1 : CtxOK U (y1 ++ y3 ++ u1) :=
    CtxOK.of_count_le hctx (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)
  have hc_g2 : CtxOK U (u0.tail ++ u1 ++ g2) :=
    CtxOK.of_count_le hctx (fun w => by
      have h1 := hcnt w; have h2 := count_tail_le u0 w; simp only [List.count_append]; omega)
  have hc_r3 : CtxOK U (g2 ++ r3 ++ r4) :=
    CtxOK.of_count_le hctx (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)
  have hc_oad : CtxOK U (u0.tail ++ u1 ++ g2 ++ [sgnM2]) :=
    CtxOK.of_count_le hctx (fun w => by
      have h1 := hcnt w; have h2 := count_tail_le u0 w; simp only [List.count_append]; omega)
  have hc_r4 : CtxOK U (g2 ++ (r4 ++ [r4Top]) ++ u0) :=
    CtxOK.of_count_le hctx (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)
  have hR4 := directSquareClear_stat g2 (r4 ++ [r4Top]) true u0 hc_r4 (by omega) (by simp [hr4, hg2_l]) (by simp [hu0_l, hg2_l])
  rcases he1 : directSquareClear g2 (r4 ++ [r4Top]) true u0 with ⟨pR4, _⟩
  rw [he1] at hR4; dsimp only at hR4 ⊢
  have hR3 := directSquareClear_stat g2 r3 true r4 hc_r3 (by omega) (by simp [hr3, hg2_l]) (by simp [hr4, hg2_l])
  rcases he2 : directSquareClear g2 r3 true r4 with ⟨pR3, _⟩
  rw [he2] at hR3; dsimp only at hR3 ⊢
  have h_x := ProgStat.X hone_U
  have h_u0 := addShiftedOop_stat (one :: y0r) y2 2 u0 hc_u0
  have h_u1 := addShiftedOop_stat y1 y3 2 u1 hc_u1
  have h_om := oddAbsDiffHalfMake_stat u0.tail u1 g2 sgnM2 hc_oad
  have h_uu0 := uncomputeAddShiftedOop0T_stat (one :: y0r) y2 2 u0 hc_u0
  have h_oc := oddAbsDiffHalfClear_stat u0.tail u1 g2 sgnM2 hc_oad
  have h_g2 := addOutOfPlace_stat u0.tail u1 g2 hc_g2
  have h_ug2 := uncomputeAddOop0T_stat u0.tail u1 g2 hc_g2
  have h_uu1 := uncomputeAddShiftedOop0T_stat y1 y3 2 u1 hc_u1
  have hR4_s := hR4.1; have hR3_s := hR3.1
  simp only [List.length_cons, List.length_append, List.length_singleton,
    hy0r, hy1, hy2, hy3, hu0_l, hu0t_l, hu1_l, hg2_l, hr3, hr4]
    at h_u0 h_u1 h_om h_uu0 hR4_s h_oc h_g2 hR3_s h_ug2 h_uu1
  exact ((((((((((((h_x.append h_u0).append h_u1).append h_om).append h_uu0).append hR4_s).append
    h_u0).append h_oc).append h_g2).append hR3_s).append h_ug2).append h_uu1).append h_uu0).append h_x

theorem toom4LeavesMakeOpt_stat {U : List Wire} (M : List Wire) (L : LeafRegs) (pFree : Pool)
    (hctx : CtxOK U (M ++ W4_Toom4_Sem7a.leafRegsWires L ++ pFree))
    (hM : M.length = 255) (hL : W4_Toom4_Sem7a.LeafRegsLen L) (hp : 82 ≤ pFree.length) :
    ProgStat U (toom4LeavesMakeOpt M L pFree) (toom4LeavesMakeOptCnt pFree.length) := by
  unfold toom4LeavesMakeOpt toom4LeavesMakeOptCnt
  dsimp only
  obtain ⟨hr0, hr1, hr2, hr3, hr4, hr5, hr6⟩ := hL
  obtain ⟨hy0r, hy1, hy2, hy3, hMcnt, _, _, _, _, _, _⟩ :=
    W4_Toom4_Sem7a.M_limbs_spec M hM (fun _ => false)
  set y0r := slice M 0 63
  set y1 := slice M 63 127
  set y2 := slice M 127 191
  set y3 := slice M 191 255
  set sc5 := L.r0Hi ++ L.r1 ++ L.r2 ++ L.r3 ++ L.r4 ++ L.r6Hi ++ pFree
  set sc162 := L.r0Hi ++ L.r3 ++ L.r4 ++ pFree
  set sc34 := L.r0Hi ++ pFree
  have hLw : ∀ w, (W4_Toom4_Sem7a.leafRegsWires L).count w =
      L.r0Hi.count w + L.r1.count w + L.r2.count w + L.r3.count w + L.r4.count w + L.r5.count w + L.r6Hi.count w := by
    intro w; simp only [W4_Toom4_Sem7a.leafRegsWires, List.count_append]
  have hc5 : CtxOK U (y0r ++ y1 ++ y2 ++ y3 ++ L.r5 ++ sc5) :=
    CtxOK.of_count_le hctx (fun w => by
      have h1 := hMcnt w; have h2 := hLw w; simp only [sc5, List.count_append] at h1 h2 ⊢; omega)
  have hc162 : CtxOK U (y0r ++ y1 ++ y2 ++ y3 ++ L.r1 ++ L.r2 ++ L.r6Hi ++ sc162) :=
    CtxOK.of_count_le hctx (fun w => by
      have h1 := hMcnt w; have h2 := hLw w; simp only [sc162, List.count_append] at h1 h2 ⊢; omega)
  have hc34 : CtxOK U (y0r ++ y1 ++ y2 ++ y3 ++ L.r3 ++ L.r4 ++ sc34) :=
    CtxOK.of_count_le hctx (fun w => by
      have h1 := hMcnt w; have h2 := hLw w; simp only [sc34, List.count_append] at h1 h2 ⊢; omega)
  have hc0 : CtxOK U (y0r ++ L.r0Hi ++ pFree) :=
    CtxOK.of_count_le hctx (fun w => by
      have h1 := hMcnt w; have h2 := hLw w; simp only [List.count_append] at h1 h2 ⊢; omega)
  have hsc5_l : 866 ≤ sc5.length := by simp only [sc5, List.length_append, hr0, hr1, hr2, hr3, hr4, hr6]; omega
  have hsc162_eq : sc162.length - 197 = 199 + pFree.length := by
    simp only [sc162, List.length_append, hr0, hr3, hr4]; omega
  have hsc162_l : 470 ≤ sc162.length := by simp only [sc162, List.length_append, hr0, hr3, hr4]; omega
  have hsc34_l : 204 ≤ sc34.length := by simp only [sc34, List.length_append, hr0]; omega
  have h5 := makeR5Opt_stat y0r y1 y2 y3 L.r5 sc5 hc5 hy0r hy1 hy2 hy3 hr5 hsc5_l
  have h162 := makeR162Opt_stat y0r y1 y2 y3 L.r1 L.r2 L.r6Hi sc162 hc162 hy0r hy1 hy2 hy3 hr1 hr2 hr6 hsc162_l
  rw [hsc162_eq] at h162
  have h34 := makeR34Opt_stat y0r y1 y2 y3 L.r3 L.r4 sc34 hc34 hy0r hy1 hy2 hy3 hr3 hr4 hsc34_l
  have h0 := (directSquareMake_stat y0r L.r0Hi true pFree hc0 (by omega) (by simp [hy0r, hr0]) (by simp [hy0r]; omega)).1
  simp only [hy0r, hr0] at h0
  exact ((h5.append h162).append h34).append h0

theorem toom4LeavesClearOpt_stat {U : List Wire} (M : List Wire) (L : LeafRegs) (pFree : Pool)
    (hctx : CtxOK U (M ++ W4_Toom4_Sem7a.leafRegsWires L ++ pFree))
    (hM : M.length = 255) (hL : W4_Toom4_Sem7a.LeafRegsLen L) (hp : 82 ≤ pFree.length) :
    ProgStat U (toom4LeavesClearOpt M L pFree) (toom4LeavesClearOptCnt pFree.length) := by
  unfold toom4LeavesClearOpt toom4LeavesClearOptCnt
  dsimp only
  obtain ⟨hr0, hr1, hr2, hr3, hr4, hr5, hr6⟩ := hL
  obtain ⟨hy0r, hy1, hy2, hy3, hMcnt, _, _, _, _, _, _⟩ :=
    W4_Toom4_Sem7a.M_limbs_spec M hM (fun _ => false)
  set y0r := slice M 0 63
  set y1 := slice M 63 127
  set y2 := slice M 127 191
  set y3 := slice M 191 255
  set sc34 := L.r0Hi ++ pFree
  set sc162 := L.r0Hi ++ L.r3 ++ L.r4 ++ pFree
  set sc5 := L.r0Hi ++ L.r1 ++ L.r2 ++ L.r3 ++ L.r4 ++ L.r6Hi ++ pFree
  have hLw : ∀ w, (W4_Toom4_Sem7a.leafRegsWires L).count w =
      L.r0Hi.count w + L.r1.count w + L.r2.count w + L.r3.count w + L.r4.count w + L.r5.count w + L.r6Hi.count w := by
    intro w; simp only [W4_Toom4_Sem7a.leafRegsWires, List.count_append]
  have hc0 : CtxOK U (y0r ++ L.r0Hi ++ pFree) :=
    CtxOK.of_count_le hctx (fun w => by
      have h1 := hMcnt w; have h2 := hLw w; simp only [List.count_append] at h1 h2 ⊢; omega)
  have hc34 : CtxOK U (y0r ++ y1 ++ y2 ++ y3 ++ L.r3 ++ L.r4 ++ sc34) :=
    CtxOK.of_count_le hctx (fun w => by
      have h1 := hMcnt w; have h2 := hLw w; simp only [sc34, List.count_append] at h1 h2 ⊢; omega)
  have hc162 : CtxOK U (y0r ++ y1 ++ y2 ++ y3 ++ L.r1 ++ L.r2 ++ L.r6Hi ++ sc162) :=
    CtxOK.of_count_le hctx (fun w => by
      have h1 := hMcnt w; have h2 := hLw w; simp only [sc162, List.count_append] at h1 h2 ⊢; omega)
  have hc5 : CtxOK U (y0r ++ y1 ++ y2 ++ y3 ++ L.r5 ++ sc5) :=
    CtxOK.of_count_le hctx (fun w => by
      have h1 := hMcnt w; have h2 := hLw w; simp only [sc5, List.count_append] at h1 h2 ⊢; omega)
  have hsc5_l : 866 ≤ sc5.length := by simp only [sc5, List.length_append, hr0, hr1, hr2, hr3, hr4, hr6]; omega
  have hsc162_eq : sc162.length - 197 = 199 + pFree.length := by
    simp only [sc162, List.length_append, hr0, hr3, hr4]; omega
  have hsc162_l : 470 ≤ sc162.length := by simp only [sc162, List.length_append, hr0, hr3, hr4]; omega
  have hsc34_l : 204 ≤ sc34.length := by simp only [sc34, List.length_append, hr0]; omega
  have h0 := (directSquareClear_stat y0r L.r0Hi true pFree hc0 (by omega) (by simp [hy0r, hr0]) (by simp [hy0r]; omega)).1
  simp only [hy0r, hr0] at h0
  have h43 := clearR43Opt_stat y0r y1 y2 y3 L.r3 L.r4 sc34 hc34 hy0r hy1 hy2 hy3 hr3 hr4 hsc34_l
  have h261 := clearR261Opt_stat y0r y1 y2 y3 L.r1 L.r2 L.r6Hi sc162 hc162 hy0r hy1 hy2 hy3 hr1 hr2 hr6 hsc162_l
  rw [hsc162_eq] at h261
  have h5 := clearR5Opt_stat y0r y1 y2 y3 L.r5 sc5 hc5 hy0r hy1 hy2 hy3 hr5 hsc5_l
  exact ((h0.append h43).append h261).append h5

end StatProofs

/-! ## Section 4: Per-Block Semantic Specifications & Stage 1 / Stage 9 Specs -/

private theorem makeR5Opt_spec (y0r y1 y2 y3 r5 sc5 : List Wire)
    (hnd : (y0r ++ y1 ++ y2 ++ y3 ++ r5 ++ sc5).Nodup)
    (hy0r : y0r.length = 63) (hy1 : y1.length = 64) (hy2 : y2.length = 64) (hy3 : y3.length = 64)
    (hr5 : r5.length = 136) (hsc : 866 ≤ sc5.length)
    (s0 : State) (m : List Bool)
    (hr5_0 : W4_Toom4_Sem.AllZero r5 s0.basis) (hsc_0 : W4_Toom4_Sem.AllZero sc5 s0.basis) :
    let out := run (makeR5Opt y0r y1 y2 y3 r5 sc5) m s0
    let y0V := 2 * regValue y0r s0.basis + 1
    let y1V := regValue y1 s0.basis
    let y2V := regValue y2 s0.basis
    let y3V := regValue y3 s0.basis
    out.phase = s0.phase ∧
    regValue r5 out.basis = (8 * y0V + 4 * y1V + 2 * y2V + y3V) * (8 * y0V + 4 * y1V + 2 * y2V + y3V) ∧
    W4_Toom4_Sem.AllZero sc5 out.basis ∧
    ∀ q, q ∉ r5 ++ sc5 → out.basis q = s0.basis q := by
  unfold makeR5Opt; dsimp only
  set one := sc5.headD 0
  set r0 := sc5.tail
  set v0 := r0.take 67
  set r1 := r0.drop 67
  set v1 := r1.take 67
  set r2 := r1.drop 67
  set gHalf := r2.take 68
  set pool5 := r2.drop 68
  set y0 := one :: y0r
  set y0V := 2 * regValue y0r s0.basis + 1
  set y1V := regValue y1 s0.basis
  set y2V := regValue y2 s0.basis
  set y3V := regValue y3 s0.basis
  have hcnt : ∀ w, ([one] : List Wire).count w + v0.count w + v1.count w + gHalf.count w + pool5.count w = sc5.count w := by
    intro w
    have h0 := count_headD_tail sc5 (by omega) w
    have h1 := count_take_drop r0 67 w
    have h2 := count_take_drop r1 67 w
    have h3 := count_take_drop r2 68 w
    dsimp only [one, r0, v0, r1, v1, r2, gHalf, pool5] at h0 h1 h2 h3 ⊢; omega
  have hv0_l : v0.length = 67 := by simp [v0, r0]; omega
  have hv1_l : v1.length = 67 := by simp [v1, r1, r0]; omega
  have hgH_l : gHalf.length = 68 := by simp [gHalf, r2, r1, r0]; omega
  have hp5_l : 663 ≤ pool5.length := by simp [pool5, r2, r1, r0]; omega
  have hy0_lt : y0V < 2 ^ 64 := by have := regValue_lt y0r s0.basis; rw [hy0r] at this; omega
  have hy1_lt : y1V < 2 ^ 64 := by simpa [hy1] using regValue_lt y1 s0.basis
  have hy2_lt : y2V < 2 ^ 64 := by simpa [hy2] using regValue_lt y2 s0.basis
  have hy3_lt : y3V < 2 ^ 64 := by simpa [hy3] using regValue_lt y3 s0.basis
  -- Split `run`
  obtain ⟨m_pre7, m9, hr⟩ := run_append2 _ _ m s0; rw [hr]; clear hr
  obtain ⟨m_pre6, m8, hr⟩ := run_append2 _ _ m_pre7 s0; rw [hr]; clear hr
  obtain ⟨m_pre5, m7, hr⟩ := run_append2 _ _ m_pre6 s0; rw [hr]; clear hr
  obtain ⟨m_pre4, m6, hr⟩ := run_append2 _ _ m_pre5 s0; rw [hr]; clear hr
  obtain ⟨m_pre3, m5, hr⟩ := run_append2 _ _ m_pre4 s0; rw [hr]; clear hr
  obtain ⟨m_pre2, m4, hr⟩ := run_append2 _ _ m_pre3 s0; rw [hr]; clear hr
  obtain ⟨m_pre1, m3, hr⟩ := run_append2 _ _ m_pre2 s0; rw [hr]; clear hr
  obtain ⟨m1, m2, hr⟩ := run_append2 _ _ m_pre1 s0; rw [hr]; clear hr
  -- Step 1: [.X one]
  obtain ⟨hp1, h1_one, h1_fr⟩ := run_X_single one m1 s0
  generalize run [.X one] m1 s0 = s1 at *
  have hs1_one : s1.basis one = true := by rw [h1_one, hsc_0 one (headD_mem_of_pos sc5 (by omega))]; rfl
  have h1_disj : ∀ (sub : List Wire), (∀ w, ([one] : List Wire).count w + sub.count w ≤ (y0r ++ y1 ++ y2 ++ y3 ++ r5 ++ sc5).count w) →
      ∀ q ∈ sub, s1.basis q = s0.basis q := fun sub hle q hq =>
    h1_fr q (fun he => W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd hle (by simp : one ∈ [one]) (he ▸ hq))
  have hs1_y0 : regValue y0 s1.basis = y0V := by
    rw [regValue_cons, hs1_one, regValue_congr y0r s1.basis s0.basis (h1_disj y0r (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega))]
    simp [b2n, y0V]; omega
  have hs1_y1 : regValue y1 s1.basis = y1V :=
    regValue_congr y1 _ _ (h1_disj y1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega))
  have hs1_y2 : regValue y2 s1.basis = y2V :=
    regValue_congr y2 _ _ (h1_disj y2 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega))
  have hs1_y3 : regValue y3 s1.basis = y3V :=
    regValue_congr y3 _ _ (h1_disj y3 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega))
  -- Step 2: addShiftedOop y2 y0 2 v0
  have hnd_v0 : (y2 ++ y0 ++ v0).Nodup :=
    nodup_of_count_le hnd (fun w => by have _c0 := hcnt w; simp only [y0, List.count_append, List.count_cons, List.count_nil] at _c0 ⊢; clear * - _c0; omega)
  have hs1_v00 : W4_Toom4_Sem.AllZero v0 s1.basis := fun q hq =>
    (h1_disj v0 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq).trans
      (hsc_0 q (count_mem_of_le (fun w => by have _c0 := hcnt w; clear * - _c0; omega) hq))
  obtain ⟨hp2, h2_v0, h2_fr⟩ := addShiftedOop_spec y2 y0 2 v0 hnd_v0 (by omega) (by simp [hy2, hv0_l]) (by simp [y0, hy0r, hv0_l]) s1 m2 hs1_v00
  generalize run (addShiftedOop y2 y0 2 v0) m2 s1 = s2 at *
  have hs2_v0 : regValue v0 s2.basis = y2V + 4 * y0V := by
    rw [h2_v0, hs1_y2, hs1_y0, hv0_l, Nat.mod_eq_of_lt (by omega)]; omega
  have h2_disj : ∀ (sub : List Wire), (∀ w, v0.count w + sub.count w ≤ (y0r ++ y1 ++ y2 ++ y3 ++ r5 ++ sc5).count w) →
      ∀ q ∈ sub, s2.basis q = s1.basis q := fun sub hle q hq =>
    h2_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hle w; clear * - _c0; omega) hq)
  -- Step 3: addShiftedOop y3 y1 2 v1
  have hnd_v1 : (y3 ++ y1 ++ v1).Nodup :=
    nodup_of_count_le hnd (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)
  have hs2_v10 : W4_Toom4_Sem.AllZero v1 s2.basis := fun q hq =>
    ((h2_disj v1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq).trans
      (h1_disj v1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq)).trans
      (hsc_0 q (count_mem_of_le (fun w => by have _c0 := hcnt w; clear * - _c0; omega) hq))
  obtain ⟨hp3, h3_v1, h3_fr⟩ := addShiftedOop_spec y3 y1 2 v1 hnd_v1 (by omega) (by simp [hy3, hv1_l]) (by simp [hy1, hv1_l]) s2 m3 hs2_v10
  generalize run (addShiftedOop y3 y1 2 v1) m3 s2 = s3 at *
  have hs3_v1 : regValue v1 s3.basis = y3V + 4 * y1V := by
    rw [h3_v1, regValue_congr y3 _ _ (h2_disj y3 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)),
        regValue_congr y1 _ _ (h2_disj y1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)),
        hs1_y3, hs1_y1, hv1_l, Nat.mod_eq_of_lt (by omega)]; omega
  have h3_disj : ∀ (sub : List Wire), (∀ w, v1.count w + sub.count w ≤ (y0r ++ y1 ++ y2 ++ y3 ++ r5 ++ sc5).count w) →
      ∀ q ∈ sub, s3.basis q = s2.basis q := fun sub hle q hq =>
    h3_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hle w; clear * - _c0; omega) hq)
  -- Step 4: addShiftedOop v1 v0 1 gHalf
  have hnd_gH : (v1 ++ v0 ++ gHalf).Nodup :=
    nodup_of_count_le hnd (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)
  have hs3_gH0 : W4_Toom4_Sem.AllZero gHalf s3.basis := fun q hq =>
    (((h3_disj gHalf (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq).trans
      (h2_disj gHalf (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq)).trans
      (h1_disj gHalf (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq)).trans
      (hsc_0 q (count_mem_of_le (fun w => by have _c0 := hcnt w; clear * - _c0; omega) hq))
  obtain ⟨hp4, h4_gH, h4_fr⟩ := addShiftedOop_spec v1 v0 1 gHalf hnd_gH (by omega) (by omega) (by omega) s3 m4 hs3_gH0
  generalize run (addShiftedOop v1 v0 1 gHalf) m4 s3 = s4 at *
  have hs3_v0 : regValue v0 s3.basis = y2V + 4 * y0V :=
    (regValue_congr v0 _ _ (h3_disj v0 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega))).trans hs2_v0
  have hs4_gH : regValue gHalf s4.basis = 8 * y0V + 4 * y1V + 2 * y2V + y3V := by
    rw [h4_gH, hs3_v1, hs3_v0, hgH_l, Nat.mod_eq_of_lt (by omega)]; ring
  have h4_disj : ∀ (sub : List Wire), (∀ w, gHalf.count w + sub.count w ≤ (y0r ++ y1 ++ y2 ++ y3 ++ r5 ++ sc5).count w) →
      ∀ q ∈ sub, s4.basis q = s3.basis q := fun sub hle q hq =>
    h4_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hle w; clear * - _c0; omega) hq)
  -- Step 5: k2HeldV3Make gHalf r5 pool5
  have hnd_k2 : (gHalf ++ r5 ++ pool5).Nodup :=
    nodup_of_count_le hnd (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)
  have hs4_r50 : W4_Toom4_Sem.AllZero r5 s4.basis := fun q hq =>
    ((((h4_disj r5 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq).trans
      (h3_disj r5 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq)).trans
      (h2_disj r5 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq)).trans
      (h1_disj r5 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq)).trans (hr5_0 q hq)
  have hs4_p50 : W4_Toom4_Sem.AllZero pool5 s4.basis := fun q hq =>
    ((((h4_disj pool5 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq).trans
      (h3_disj pool5 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq)).trans
      (h2_disj pool5 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq)).trans
      (h1_disj pool5 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq)).trans
      (hsc_0 q (count_mem_of_le (fun w => by have _c0 := hcnt w; clear * - _c0; omega) hq))
  obtain ⟨hp5, h5_r5, h5_p50, h5_fr⟩ := OptSquareK2.k2HeldV3Make_spec 34 gHalf r5 pool5 (by decide) hgH_l hr5
    (le_trans (by decide) hp5_l) hnd_k2 s4 m5 hs4_r50 hs4_p50
  generalize run (OptSquareK2.k2HeldV3Make gHalf r5 pool5) m5 s4 = s5 at *
  have h5_disj : ∀ (sub : List Wire), (∀ w, r5.count w + sub.count w ≤ (y0r ++ y1 ++ y2 ++ y3 ++ r5 ++ sc5).count w) →
      ∀ q ∈ sub, s5.basis q = s4.basis q := fun sub hle q hq =>
    h5_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hle w; clear * - _c0; omega) hq)
  -- Step 6: uncomputeAddShiftedOop0T v1 v0 1 gHalf
  have hs5_gH : regValue gHalf s5.basis = (regValue v1 s5.basis + 2 ^ 1 * regValue v0 s5.basis) % 2 ^ gHalf.length := by
    rw [regValue_congr gHalf _ _ (h5_disj gHalf (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)),
        regValue_congr v1 _ _ (h5_disj v1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)),
        regValue_congr v0 _ _ (h5_disj v0 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)),
        regValue_congr v1 _ _ (h4_disj v1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)),
        regValue_congr v0 _ _ (h4_disj v0 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega))]
    exact h4_gH
  obtain ⟨hp6, h6_gH0, h6_fr⟩ := uncomputeAddShiftedOop0T_spec v1 v0 1 gHalf hnd_gH (by omega) (by omega) (by omega) s5 m6 hs5_gH
  generalize run (uncomputeAddShiftedOop0T v1 v0 1 gHalf) m6 s5 = s6 at *
  have h6_disj : ∀ (sub : List Wire), (∀ w, gHalf.count w + sub.count w ≤ (y0r ++ y1 ++ y2 ++ y3 ++ r5 ++ sc5).count w) →
      ∀ q ∈ sub, s6.basis q = s5.basis q := fun sub hle q hq =>
    h6_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hle w; clear * - _c0; omega) hq)
  -- Step 7: uncomputeAddShiftedOop0T y3 y1 2 v1
  have hs6_v1 : regValue v1 s6.basis = (regValue y3 s6.basis + 2 ^ 2 * regValue y1 s6.basis) % 2 ^ v1.length := by
    have hEq := fun (sub : List Wire) (hle : ∀ w, (gHalf.count w + r5.count w) + sub.count w ≤ (y0r ++ y1 ++ y2 ++ y3 ++ r5 ++ sc5).count w) =>
      fun q hq => ((h6_disj sub (fun w => by have _c0 := hle w; clear * - _c0; omega) q hq).trans
        (h5_disj sub (fun w => by have _c0 := hle w; clear * - _c0; omega) q hq)).trans
        (h4_disj sub (fun w => by have _c0 := hle w; clear * - _c0; omega) q hq)
    rw [regValue_congr v1 _ _ (hEq v1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)),
        regValue_congr y3 _ _ (hEq y3 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)),
        regValue_congr y1 _ _ (hEq y1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)),
        regValue_congr y3 _ _ (h3_disj y3 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)),
        regValue_congr y1 _ _ (h3_disj y1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega))]
    exact h3_v1
  obtain ⟨hp7, h7_v10, h7_fr⟩ := uncomputeAddShiftedOop0T_spec y3 y1 2 v1 hnd_v1 (by omega) (by simp [hy3, hv1_l]) (by simp [hy1, hv1_l]) s6 m7 hs6_v1
  generalize run (uncomputeAddShiftedOop0T y3 y1 2 v1) m7 s6 = s7 at *
  have h7_disj : ∀ (sub : List Wire), (∀ w, v1.count w + sub.count w ≤ (y0r ++ y1 ++ y2 ++ y3 ++ r5 ++ sc5).count w) →
      ∀ q ∈ sub, s7.basis q = s6.basis q := fun sub hle q hq =>
    h7_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hle w; clear * - _c0; omega) hq)
  -- Step 8: uncomputeAddShiftedOop0T y2 y0 2 v0
  have hs7_v0 : regValue v0 s7.basis = (regValue y2 s7.basis + 2 ^ 2 * regValue y0 s7.basis) % 2 ^ v0.length := by
    have hEq := fun (sub : List Wire) (hle : ∀ w, (v1.count w + gHalf.count w + r5.count w) + sub.count w ≤ (y0r ++ y1 ++ y2 ++ y3 ++ r5 ++ sc5).count w) =>
      fun q hq => ((((h7_disj sub (fun w => by have _c0 := hle w; clear * - _c0; omega) q hq).trans
        (h6_disj sub (fun w => by have _c0 := hle w; clear * - _c0; omega) q hq)).trans
        (h5_disj sub (fun w => by have _c0 := hle w; clear * - _c0; omega) q hq)).trans
        (h4_disj sub (fun w => by have _c0 := hle w; clear * - _c0; omega) q hq)).trans
        (h3_disj sub (fun w => by have _c0 := hle w; clear * - _c0; omega) q hq)
    rw [regValue_congr v0 _ _ (hEq v0 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)),
        regValue_congr y2 _ _ (hEq y2 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)),
        regValue_congr y0 _ _ (hEq y0 (fun w => by have _c0 := hcnt w; simp only [y0, List.count_append, List.count_cons, List.count_nil] at _c0 ⊢; clear * - _c0; omega)),
        regValue_congr y2 _ _ (h2_disj y2 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)),
        regValue_congr y0 _ _ (h2_disj y0 (fun w => by have _c0 := hcnt w; simp only [y0, List.count_append, List.count_cons, List.count_nil] at _c0 ⊢; clear * - _c0; omega))]
    exact h2_v0
  obtain ⟨hp8, h8_v00, h8_fr⟩ := uncomputeAddShiftedOop0T_spec y2 y0 2 v0 hnd_v0 (by omega) (by simp [hy2, hv0_l]) (by simp [y0, hy0r, hv0_l]) s7 m8 hs7_v0
  generalize run (uncomputeAddShiftedOop0T y2 y0 2 v0) m8 s7 = s8 at *
  have h8_disj : ∀ (sub : List Wire), (∀ w, v0.count w + sub.count w ≤ (y0r ++ y1 ++ y2 ++ y3 ++ r5 ++ sc5).count w) →
      ∀ q ∈ sub, s8.basis q = s7.basis q := fun sub hle q hq =>
    h8_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hle w; clear * - _c0; omega) hq)
  -- Step 9: [.X one]
  obtain ⟨hp9, h9_one, h9_fr⟩ := run_X_single one m9 s8
  generalize run [.X one] m9 s8 = s9 at *
  have h9_disj : ∀ (sub : List Wire), (∀ w, ([one] : List Wire).count w + sub.count w ≤ (y0r ++ y1 ++ y2 ++ y3 ++ r5 ++ sc5).count w) →
      ∀ q ∈ sub, s9.basis q = s8.basis q := fun sub hle q hq =>
    h9_fr q (fun he => W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd hle (by simp : one ∈ [one]) (he ▸ hq))
  refine ⟨by rw [hp9, hp8, hp7, hp6, hp5, hp4, hp3, hp2, hp1], ?_, ?_, ?_⟩
  · have hr5_eq : ∀ q ∈ r5, s9.basis q = s5.basis q := fun q hq =>
      (((h9_disj r5 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq).trans
        (h8_disj r5 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq)).trans
        (h7_disj r5 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq)).trans
        (h6_disj r5 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq)
    rw [regValue_congr r5 _ _ hr5_eq, h5_r5, hs4_gH]
  · intro q hq
    have hq_mem : q ∈ [one] ++ v0 ++ v1 ++ gHalf ++ pool5 :=
      count_mem_of_le (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) hq
    simp only [List.mem_append, List.mem_singleton] at hq_mem
    rcases hq_mem with (((rfl | hv0m) | hv1m) | hgHm) | hp5m
    · rw [h9_one]
      have h18 : s8.basis one = s1.basis one :=
        ((((((h8_disj [one] (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) one (by simp)).trans
          (h7_disj [one] (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) one (by simp))).trans
          (h6_disj [one] (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) one (by simp))).trans
          (h5_disj [one] (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) one (by simp))).trans
          (h4_disj [one] (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) one (by simp))).trans
          (h3_disj [one] (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) one (by simp))).trans
          (h2_disj [one] (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) one (by simp))
      rw [h18, hs1_one]; rfl
    · rw [h9_disj v0 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hv0m, h8_v00 q hv0m]
    · rw [h9_disj v1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hv1m,
          h8_disj v1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hv1m, h7_v10 q hv1m]
    · rw [h9_disj gHalf (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hgHm,
          h8_disj gHalf (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hgHm,
          h7_disj gHalf (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hgHm, h6_gH0 q hgHm]
    · rw [h9_disj pool5 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hp5m,
          h8_disj pool5 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hp5m,
          h7_disj pool5 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hp5m,
          h6_disj pool5 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hp5m, h5_p50 q hp5m]
  · intro q hq
    simp only [List.mem_append, not_or] at hq
    have hq_sc : ∀ sub : List Wire, (∀ w, sub.count w ≤ sc5.count w) → q ∉ sub := fun sub hle hm =>
      hq.2 (count_mem_of_le hle hm)
    rw [h9_fr q (fun he => hq_sc [one] (fun w => by have _c0 := hcnt w; clear * - _c0; omega) (by simp [he])),
        h8_fr q (hq_sc v0 (fun w => by have _c0 := hcnt w; clear * - _c0; omega)),
        h7_fr q (hq_sc v1 (fun w => by have _c0 := hcnt w; clear * - _c0; omega)),
        h6_fr q (hq_sc gHalf (fun w => by have _c0 := hcnt w; clear * - _c0; omega)),
        h5_fr q hq.1,
        h4_fr q (hq_sc gHalf (fun w => by have _c0 := hcnt w; clear * - _c0; omega)),
        h3_fr q (hq_sc v1 (fun w => by have _c0 := hcnt w; clear * - _c0; omega)),
        h2_fr q (hq_sc v0 (fun w => by have _c0 := hcnt w; clear * - _c0; omega)),
        h1_fr q (fun he => hq_sc [one] (fun w => by have _c0 := hcnt w; clear * - _c0; omega) (by simp [he]))]

private theorem clearR5Opt_spec (y0r y1 y2 y3 r5 sc5 : List Wire)
    (hnd : (y0r ++ y1 ++ y2 ++ y3 ++ r5 ++ sc5).Nodup)
    (hy0r : y0r.length = 63) (hy1 : y1.length = 64) (hy2 : y2.length = 64) (hy3 : y3.length = 64)
    (hr5 : r5.length = 136) (hsc : 866 ≤ sc5.length)
    (s0 : State) (m : List Bool)
    (hr5_v : regValue r5 s0.basis =
      (8 * (2 * regValue y0r s0.basis + 1) + 4 * regValue y1 s0.basis + 2 * regValue y2 s0.basis + regValue y3 s0.basis) *
      (8 * (2 * regValue y0r s0.basis + 1) + 4 * regValue y1 s0.basis + 2 * regValue y2 s0.basis + regValue y3 s0.basis))
    (hsc_0 : W4_Toom4_Sem.AllZero sc5 s0.basis) :
    let out := run (clearR5Opt y0r y1 y2 y3 r5 sc5) m s0
    out.phase = s0.phase ∧
    W4_Toom4_Sem.AllZero r5 out.basis ∧
    W4_Toom4_Sem.AllZero sc5 out.basis ∧
    ∀ q, q ∉ r5 ++ sc5 → out.basis q = s0.basis q := by
  unfold clearR5Opt; dsimp only
  set one := sc5.headD 0
  set r0 := sc5.tail
  set v0 := r0.take 67
  set r1 := r0.drop 67
  set v1 := r1.take 67
  set r2 := r1.drop 67
  set gHalf := r2.take 68
  set pool5 := r2.drop 68
  set y0 := one :: y0r
  set y0V := 2 * regValue y0r s0.basis + 1
  set y1V := regValue y1 s0.basis
  set y2V := regValue y2 s0.basis
  set y3V := regValue y3 s0.basis
  have hcnt : ∀ w, ([one] : List Wire).count w + v0.count w + v1.count w + gHalf.count w + pool5.count w = sc5.count w := by
    intro w
    have h0 := count_headD_tail sc5 (by omega) w
    have h1 := count_take_drop r0 67 w
    have h2 := count_take_drop r1 67 w
    have h3 := count_take_drop r2 68 w
    dsimp only [one, r0, v0, r1, v1, r2, gHalf, pool5] at h0 h1 h2 h3 ⊢; omega
  have hv0_l : v0.length = 67 := by simp [v0, r0]; omega
  have hv1_l : v1.length = 67 := by simp [v1, r1, r0]; omega
  have hgH_l : gHalf.length = 68 := by simp [gHalf, r2, r1, r0]; omega
  have hp5_l : 663 ≤ pool5.length := by simp [pool5, r2, r1, r0]; omega
  have hy0_lt : y0V < 2 ^ 64 := by have := regValue_lt y0r s0.basis; rw [hy0r] at this; omega
  have hy1_lt : y1V < 2 ^ 64 := by simpa [hy1] using regValue_lt y1 s0.basis
  have hy2_lt : y2V < 2 ^ 64 := by simpa [hy2] using regValue_lt y2 s0.basis
  have hy3_lt : y3V < 2 ^ 64 := by simpa [hy3] using regValue_lt y3 s0.basis
  obtain ⟨m_pre7, m9, hr⟩ := run_append2 _ _ m s0; rw [hr]; clear hr
  obtain ⟨m_pre6, m8, hr⟩ := run_append2 _ _ m_pre7 s0; rw [hr]; clear hr
  obtain ⟨m_pre5, m7, hr⟩ := run_append2 _ _ m_pre6 s0; rw [hr]; clear hr
  obtain ⟨m_pre4, m6, hr⟩ := run_append2 _ _ m_pre5 s0; rw [hr]; clear hr
  obtain ⟨m_pre3, m5, hr⟩ := run_append2 _ _ m_pre4 s0; rw [hr]; clear hr
  obtain ⟨m_pre2, m4, hr⟩ := run_append2 _ _ m_pre3 s0; rw [hr]; clear hr
  obtain ⟨m_pre1, m3, hr⟩ := run_append2 _ _ m_pre2 s0; rw [hr]; clear hr
  obtain ⟨m1, m2, hr⟩ := run_append2 _ _ m_pre1 s0; rw [hr]; clear hr
  obtain ⟨hp1, h1_one, h1_fr⟩ := run_X_single one m1 s0
  generalize run [.X one] m1 s0 = s1 at *
  have hs1_one : s1.basis one = true := by rw [h1_one, hsc_0 one (headD_mem_of_pos sc5 (by omega))]; rfl
  have h1_disj : ∀ (sub : List Wire), (∀ w, ([one] : List Wire).count w + sub.count w ≤ (y0r ++ y1 ++ y2 ++ y3 ++ r5 ++ sc5).count w) →
      ∀ q ∈ sub, s1.basis q = s0.basis q := fun sub hle q hq =>
    h1_fr q (fun he => W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd hle (by simp : one ∈ [one]) (he ▸ hq))
  have hs1_y0 : regValue y0 s1.basis = y0V := by
    rw [regValue_cons, hs1_one, regValue_congr y0r s1.basis s0.basis (h1_disj y0r (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega))]
    simp [b2n, y0V]; omega
  have hs1_y1 : regValue y1 s1.basis = y1V :=
    regValue_congr y1 _ _ (h1_disj y1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega))
  have hs1_y2 : regValue y2 s1.basis = y2V :=
    regValue_congr y2 _ _ (h1_disj y2 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega))
  have hs1_y3 : regValue y3 s1.basis = y3V :=
    regValue_congr y3 _ _ (h1_disj y3 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega))
  have hnd_v0 : (y2 ++ y0 ++ v0).Nodup :=
    nodup_of_count_le hnd (fun w => by have _c0 := hcnt w; simp only [y0, List.count_append, List.count_cons, List.count_nil] at _c0 ⊢; clear * - _c0; omega)
  have hs1_v00 : W4_Toom4_Sem.AllZero v0 s1.basis := fun q hq =>
    (h1_disj v0 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq).trans
      (hsc_0 q (count_mem_of_le (fun w => by have _c0 := hcnt w; clear * - _c0; omega) hq))
  obtain ⟨hp2, h2_v0, h2_fr⟩ := addShiftedOop_spec y2 y0 2 v0 hnd_v0 (by omega) (by simp [hy2, hv0_l]) (by simp [y0, hy0r, hv0_l]) s1 m2 hs1_v00
  generalize run (addShiftedOop y2 y0 2 v0) m2 s1 = s2 at *
  have hs2_v0 : regValue v0 s2.basis = y2V + 4 * y0V := by
    rw [h2_v0, hs1_y2, hs1_y0, hv0_l, Nat.mod_eq_of_lt (by omega)]; omega
  have h2_disj : ∀ (sub : List Wire), (∀ w, v0.count w + sub.count w ≤ (y0r ++ y1 ++ y2 ++ y3 ++ r5 ++ sc5).count w) →
      ∀ q ∈ sub, s2.basis q = s1.basis q := fun sub hle q hq =>
    h2_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hle w; clear * - _c0; omega) hq)
  have hnd_v1 : (y3 ++ y1 ++ v1).Nodup :=
    nodup_of_count_le hnd (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)
  have hs2_v10 : W4_Toom4_Sem.AllZero v1 s2.basis := fun q hq =>
    ((h2_disj v1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq).trans
      (h1_disj v1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq)).trans
      (hsc_0 q (count_mem_of_le (fun w => by have _c0 := hcnt w; clear * - _c0; omega) hq))
  obtain ⟨hp3, h3_v1, h3_fr⟩ := addShiftedOop_spec y3 y1 2 v1 hnd_v1 (by omega) (by simp [hy3, hv1_l]) (by simp [hy1, hv1_l]) s2 m3 hs2_v10
  generalize run (addShiftedOop y3 y1 2 v1) m3 s2 = s3 at *
  have hs3_v1 : regValue v1 s3.basis = y3V + 4 * y1V := by
    rw [h3_v1, regValue_congr y3 _ _ (h2_disj y3 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)),
        regValue_congr y1 _ _ (h2_disj y1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)),
        hs1_y3, hs1_y1, hv1_l, Nat.mod_eq_of_lt (by omega)]; omega
  have h3_disj : ∀ (sub : List Wire), (∀ w, v1.count w + sub.count w ≤ (y0r ++ y1 ++ y2 ++ y3 ++ r5 ++ sc5).count w) →
      ∀ q ∈ sub, s3.basis q = s2.basis q := fun sub hle q hq =>
    h3_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hle w; clear * - _c0; omega) hq)
  have hnd_gH : (v1 ++ v0 ++ gHalf).Nodup :=
    nodup_of_count_le hnd (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)
  have hs3_gH0 : W4_Toom4_Sem.AllZero gHalf s3.basis := fun q hq =>
    (((h3_disj gHalf (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq).trans
      (h2_disj gHalf (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq)).trans
      (h1_disj gHalf (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq)).trans
      (hsc_0 q (count_mem_of_le (fun w => by have _c0 := hcnt w; clear * - _c0; omega) hq))
  obtain ⟨hp4, h4_gH, h4_fr⟩ := addShiftedOop_spec v1 v0 1 gHalf hnd_gH (by omega) (by omega) (by omega) s3 m4 hs3_gH0
  generalize run (addShiftedOop v1 v0 1 gHalf) m4 s3 = s4 at *
  have hs3_v0 : regValue v0 s3.basis = y2V + 4 * y0V :=
    (regValue_congr v0 _ _ (h3_disj v0 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega))).trans hs2_v0
  have hs4_gH : regValue gHalf s4.basis = 8 * y0V + 4 * y1V + 2 * y2V + y3V := by
    rw [h4_gH, hs3_v1, hs3_v0, hgH_l, Nat.mod_eq_of_lt (by omega)]; ring
  have h4_disj : ∀ (sub : List Wire), (∀ w, gHalf.count w + sub.count w ≤ (y0r ++ y1 ++ y2 ++ y3 ++ r5 ++ sc5).count w) →
      ∀ q ∈ sub, s4.basis q = s3.basis q := fun sub hle q hq =>
    h4_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hle w; clear * - _c0; omega) hq)
  have hnd_k2 : (gHalf ++ r5 ++ pool5).Nodup :=
    nodup_of_count_le hnd (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)
  have hs4_r5v : regValue r5 s4.basis = regValue gHalf s4.basis * regValue gHalf s4.basis := by
    rw [regValue_congr r5 _ _ (fun q hq =>
      (((h4_disj r5 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq).trans
        (h3_disj r5 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq)).trans
        (h2_disj r5 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq)).trans
        (h1_disj r5 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq)),
      hs4_gH]
    exact hr5_v
  have hs4_p50 : W4_Toom4_Sem.AllZero pool5 s4.basis := fun q hq =>
    ((((h4_disj pool5 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq).trans
      (h3_disj pool5 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq)).trans
      (h2_disj pool5 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq)).trans
      (h1_disj pool5 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq)).trans
      (hsc_0 q (count_mem_of_le (fun w => by have _c0 := hcnt w; clear * - _c0; omega) hq))
  obtain ⟨hp5, h5_r50, h5_p50, h5_fr⟩ := OptSquareK2.k2HeldV3Clear_spec 34 gHalf r5 pool5 (by decide) hgH_l hr5
    (le_trans (by decide) hp5_l) hnd_k2 s4 m5 hs4_r5v hs4_p50
  generalize run (OptSquareK2.k2HeldV3Clear gHalf r5 pool5) m5 s4 = s5 at *
  have h5_disj : ∀ (sub : List Wire), (∀ w, r5.count w + sub.count w ≤ (y0r ++ y1 ++ y2 ++ y3 ++ r5 ++ sc5).count w) →
      ∀ q ∈ sub, s5.basis q = s4.basis q := fun sub hle q hq =>
    h5_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hle w; clear * - _c0; omega) hq)
  have hs5_gH : regValue gHalf s5.basis = (regValue v1 s5.basis + 2 ^ 1 * regValue v0 s5.basis) % 2 ^ gHalf.length := by
    rw [regValue_congr gHalf _ _ (h5_disj gHalf (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)),
        regValue_congr v1 _ _ (h5_disj v1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)),
        regValue_congr v0 _ _ (h5_disj v0 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)),
        regValue_congr v1 _ _ (h4_disj v1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)),
        regValue_congr v0 _ _ (h4_disj v0 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega))]
    exact h4_gH
  obtain ⟨hp6, h6_gH0, h6_fr⟩ := uncomputeAddShiftedOop0T_spec v1 v0 1 gHalf hnd_gH (by omega) (by omega) (by omega) s5 m6 hs5_gH
  generalize run (uncomputeAddShiftedOop0T v1 v0 1 gHalf) m6 s5 = s6 at *
  have h6_disj : ∀ (sub : List Wire), (∀ w, gHalf.count w + sub.count w ≤ (y0r ++ y1 ++ y2 ++ y3 ++ r5 ++ sc5).count w) →
      ∀ q ∈ sub, s6.basis q = s5.basis q := fun sub hle q hq =>
    h6_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hle w; clear * - _c0; omega) hq)
  have hs6_v1 : regValue v1 s6.basis = (regValue y3 s6.basis + 2 ^ 2 * regValue y1 s6.basis) % 2 ^ v1.length := by
    have hEq := fun (sub : List Wire) (hle : ∀ w, (gHalf.count w + r5.count w) + sub.count w ≤ (y0r ++ y1 ++ y2 ++ y3 ++ r5 ++ sc5).count w) =>
      fun q hq => ((h6_disj sub (fun w => by have _c0 := hle w; clear * - _c0; omega) q hq).trans
        (h5_disj sub (fun w => by have _c0 := hle w; clear * - _c0; omega) q hq)).trans
        (h4_disj sub (fun w => by have _c0 := hle w; clear * - _c0; omega) q hq)
    rw [regValue_congr v1 _ _ (hEq v1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)),
        regValue_congr y3 _ _ (hEq y3 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)),
        regValue_congr y1 _ _ (hEq y1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)),
        regValue_congr y3 _ _ (h3_disj y3 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)),
        regValue_congr y1 _ _ (h3_disj y1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega))]
    exact h3_v1
  obtain ⟨hp7, h7_v10, h7_fr⟩ := uncomputeAddShiftedOop0T_spec y3 y1 2 v1 hnd_v1 (by omega) (by simp [hy3, hv1_l]) (by simp [hy1, hv1_l]) s6 m7 hs6_v1
  generalize run (uncomputeAddShiftedOop0T y3 y1 2 v1) m7 s6 = s7 at *
  have h7_disj : ∀ (sub : List Wire), (∀ w, v1.count w + sub.count w ≤ (y0r ++ y1 ++ y2 ++ y3 ++ r5 ++ sc5).count w) →
      ∀ q ∈ sub, s7.basis q = s6.basis q := fun sub hle q hq =>
    h7_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hle w; clear * - _c0; omega) hq)
  have hs7_v0 : regValue v0 s7.basis = (regValue y2 s7.basis + 2 ^ 2 * regValue y0 s7.basis) % 2 ^ v0.length := by
    have hEq := fun (sub : List Wire) (hle : ∀ w, (v1.count w + gHalf.count w + r5.count w) + sub.count w ≤ (y0r ++ y1 ++ y2 ++ y3 ++ r5 ++ sc5).count w) =>
      fun q hq => ((((h7_disj sub (fun w => by have _c0 := hle w; clear * - _c0; omega) q hq).trans
        (h6_disj sub (fun w => by have _c0 := hle w; clear * - _c0; omega) q hq)).trans
        (h5_disj sub (fun w => by have _c0 := hle w; clear * - _c0; omega) q hq)).trans
        (h4_disj sub (fun w => by have _c0 := hle w; clear * - _c0; omega) q hq)).trans
        (h3_disj sub (fun w => by have _c0 := hle w; clear * - _c0; omega) q hq)
    rw [regValue_congr v0 _ _ (hEq v0 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)),
        regValue_congr y2 _ _ (hEq y2 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)),
        regValue_congr y0 _ _ (hEq y0 (fun w => by have _c0 := hcnt w; simp only [y0, List.count_append, List.count_cons, List.count_nil] at _c0 ⊢; clear * - _c0; omega)),
        regValue_congr y2 _ _ (h2_disj y2 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)),
        regValue_congr y0 _ _ (h2_disj y0 (fun w => by have _c0 := hcnt w; simp only [y0, List.count_append, List.count_cons, List.count_nil] at _c0 ⊢; clear * - _c0; omega))]
    exact h2_v0
  obtain ⟨hp8, h8_v00, h8_fr⟩ := uncomputeAddShiftedOop0T_spec y2 y0 2 v0 hnd_v0 (by omega) (by simp [hy2, hv0_l]) (by simp [y0, hy0r, hv0_l]) s7 m8 hs7_v0
  generalize run (uncomputeAddShiftedOop0T y2 y0 2 v0) m8 s7 = s8 at *
  have h8_disj : ∀ (sub : List Wire), (∀ w, v0.count w + sub.count w ≤ (y0r ++ y1 ++ y2 ++ y3 ++ r5 ++ sc5).count w) →
      ∀ q ∈ sub, s8.basis q = s7.basis q := fun sub hle q hq =>
    h8_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hle w; clear * - _c0; omega) hq)
  obtain ⟨hp9, h9_one, h9_fr⟩ := run_X_single one m9 s8
  generalize run [.X one] m9 s8 = s9 at *
  have h9_disj : ∀ (sub : List Wire), (∀ w, ([one] : List Wire).count w + sub.count w ≤ (y0r ++ y1 ++ y2 ++ y3 ++ r5 ++ sc5).count w) →
      ∀ q ∈ sub, s9.basis q = s8.basis q := fun sub hle q hq =>
    h9_fr q (fun he => W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd hle (by simp : one ∈ [one]) (he ▸ hq))
  refine ⟨by rw [hp9, hp8, hp7, hp6, hp5, hp4, hp3, hp2, hp1], ?_, ?_, ?_⟩
  · intro q hq
    rw [h9_disj r5 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq,
        h8_disj r5 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq,
        h7_disj r5 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq,
        h6_disj r5 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq, h5_r50 q hq]
  · intro q hq
    have hq_mem : q ∈ [one] ++ v0 ++ v1 ++ gHalf ++ pool5 :=
      count_mem_of_le (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) hq
    simp only [List.mem_append, List.mem_singleton] at hq_mem
    rcases hq_mem with (((rfl | hv0m) | hv1m) | hgHm) | hp5m
    · rw [h9_one]
      have h18 : s8.basis one = s1.basis one :=
        ((((((h8_disj [one] (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) one (by simp)).trans
          (h7_disj [one] (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) one (by simp))).trans
          (h6_disj [one] (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) one (by simp))).trans
          (h5_disj [one] (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) one (by simp))).trans
          (h4_disj [one] (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) one (by simp))).trans
          (h3_disj [one] (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) one (by simp))).trans
          (h2_disj [one] (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) one (by simp))
      rw [h18, hs1_one]; rfl
    · rw [h9_disj v0 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hv0m, h8_v00 q hv0m]
    · rw [h9_disj v1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hv1m,
          h8_disj v1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hv1m, h7_v10 q hv1m]
    · rw [h9_disj gHalf (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hgHm,
          h8_disj gHalf (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hgHm,
          h7_disj gHalf (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hgHm, h6_gH0 q hgHm]
    · rw [h9_disj pool5 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hp5m,
          h8_disj pool5 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hp5m,
          h7_disj pool5 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hp5m,
          h6_disj pool5 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hp5m, h5_p50 q hp5m]
  · intro q hq
    simp only [List.mem_append, not_or] at hq
    have hq_sc : ∀ sub : List Wire, (∀ w, sub.count w ≤ sc5.count w) → q ∉ sub := fun sub hle hm =>
      hq.2 (count_mem_of_le hle hm)
    rw [h9_fr q (fun he => hq_sc [one] (fun w => by have _c0 := hcnt w; clear * - _c0; omega) (by simp [he])),
        h8_fr q (hq_sc v0 (fun w => by have _c0 := hcnt w; clear * - _c0; omega)),
        h7_fr q (hq_sc v1 (fun w => by have _c0 := hcnt w; clear * - _c0; omega)),
        h6_fr q (hq_sc gHalf (fun w => by have _c0 := hcnt w; clear * - _c0; omega)),
        h5_fr q hq.1,
        h4_fr q (hq_sc gHalf (fun w => by have _c0 := hcnt w; clear * - _c0; omega)),
        h3_fr q (hq_sc v1 (fun w => by have _c0 := hcnt w; clear * - _c0; omega)),
        h2_fr q (hq_sc v0 (fun w => by have _c0 := hcnt w; clear * - _c0; omega)),
        h1_fr q (fun he => hq_sc [one] (fun w => by have _c0 := hcnt w; clear * - _c0; omega) (by simp [he]))]

private theorem makeR6Opt_spec (y3 r6Hi sc6 : List Wire)
    (hnd : (y3 ++ r6Hi ++ sc6).Nodup)
    (hy3 : y3.length = 64) (hr6 : r6Hi.length = 126) (hsc : 535 ≤ sc6.length)
    (s0 : State) (m : List Bool)
    (hr6_0 : W4_Toom4_Sem.AllZero r6Hi s0.basis) (hsc_0 : W4_Toom4_Sem.AllZero sc6 s0.basis) :
    let out := run (makeR6Opt y3 r6Hi sc6) m s0
    out.phase = s0.phase ∧
    regValue r6Hi out.basis = (regValue y3 s0.basis * regValue y3 s0.basis) / 4 ∧
    W4_Toom4_Sem.AllZero sc6 out.basis ∧
    ∀ q, q ∉ r6Hi ++ sc6 → out.basis q = s0.basis q := by
  unfold makeR6Opt; dsimp only
  set r6_0 := sc6.headD 0
  set r0 := sc6.tail
  set r6_1 := r0.headD 0
  set pool6 := r0.tail
  have hcnt : ∀ w, ([r6_0] : List Wire).count w + ([r6_1] : List Wire).count w + pool6.count w = sc6.count w := by
    intro w
    have h0 := count_headD_tail sc6 (by omega) w
    have h1 := count_headD_tail r0 (by simp [r0]; omega) w
    dsimp only [r6_0, r0, r6_1, pool6] at h0 h1 ⊢; omega
  have hp6_l : 533 ≤ pool6.length := by simp [pool6, r0]; omega
  have hnd_k2 : (y3 ++ (r6_0 :: r6_1 :: r6Hi) ++ pool6).Nodup :=
    nodup_of_count_le hnd (fun w => by
      have := hcnt w; simp only [List.count_append, List.count_cons, List.count_nil] at this ⊢; omega)
  have hd0 : W4_Toom4_Sem.AllZero (r6_0 :: r6_1 :: r6Hi) s0.basis := fun q hq => by
    simp only [List.mem_cons] at hq
    rcases hq with rfl | rfl | hq
    · exact hsc_0 r6_0 (count_mem_of_le (fun w => by have _c0 := hcnt w; clear * - _c0; omega) (by simp : r6_0 ∈ [r6_0]))
    · exact hsc_0 r6_1 (count_mem_of_le (fun w => by have _c0 := hcnt w; clear * - _c0; omega) (by simp : r6_1 ∈ [r6_1]))
    · exact hr6_0 q hq
  have hp0 : W4_Toom4_Sem.AllZero pool6 s0.basis :=
    allZero_of_count_le (fun w => by have _c0 := hcnt w; clear * - _c0; omega) hsc_0
  obtain ⟨m1, m2, hr⟩ := run_append2 _ _ m s0; rw [hr]; clear hr
  obtain ⟨hp1, h1_val, h1_p60, h1_fr⟩ := OptSquareK2.k2HeldV3Make_spec 32 y3 (r6_0 :: r6_1 :: r6Hi) pool6
    (by decide) hy3 (by simp [hr6]) (le_trans (by decide) hp6_l) hnd_k2 s0 m1 hd0 hp0
  generalize run (OptSquareK2.k2HeldV3Make y3 (r6_0 :: r6_1 :: r6Hi) pool6) m1 s0 = s1 at *
  have hy3_0_cnt : ∀ w, ([y3.headD 0] : List Wire).count w ≤ y3.count w := by
    intro w; have := count_headD_tail y3 (by omega) w; omega
  have hne : y3.headD 0 ≠ r6_0 :=
    ne_of_nodup_count hnd (fun w => by
      have h1 := hy3_0_cnt w; have h2 := hcnt w
      simp only [List.count_append, List.count_cons, List.count_nil] at h1 h2 ⊢; omega)
  obtain ⟨hp2, h2_r60, h2_fr⟩ := run_CX_single (y3.headD 0) r6_0 hne m2 s1
  generalize run [.CX (y3.headD 0) r6_0] m2 s1 = s2 at *
  have hs1_y30 : s1.basis (y3.headD 0) = s0.basis (y3.headD 0) :=
    h1_fr _ (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by
      have h1 := hy3_0_cnt w; have h2 := hcnt w
      simp only [List.count_append, List.count_cons, List.count_nil] at h1 h2 ⊢; omega) (by simp : y3.headD 0 ∈ [y3.headD 0]))
  have h1_decomp : b2n (s1.basis r6_0) + 2 * b2n (s1.basis r6_1) + 4 * regValue r6Hi s1.basis =
      regValue y3 s0.basis * regValue y3 s0.basis := by
    simp only [regValue_cons] at h1_val; omega
  obtain ⟨hmod1, hmod2⟩ := sq_mod4 (regValue y3 s0.basis)
  have hb0 := regValue_headD_mod2 y3 s0.basis (by omega)
  have hbits : s1.basis r6_0 = s0.basis (y3.headD 0) ∧ s1.basis r6_1 = false ∧
      regValue r6Hi s1.basis = (regValue y3 s0.basis * regValue y3 s0.basis) / 4 := by
    have hstep : ∀ (a b c : Bool) (d y : Nat),
        b2n a + 2 * b2n b + 4 * d = y * y →
        y * y = y % 2 + 4 * ((y * y) / 4) →
        b2n c = y % 2 →
        a = c ∧ b = false ∧ d = (y * y) / 4 := by
      intro a b c d y hd hm hb
      rw [hm, ← hb] at hd
      cases a <;> cases b <;> cases c <;> simp [b2n] at hd ⊢ <;> omega
    exact hstep (s1.basis r6_0) (s1.basis r6_1) (s0.basis (y3.headD 0))
      (regValue r6Hi s1.basis) (regValue y3 s0.basis) h1_decomp hmod2 hb0
  refine ⟨by rw [hp2, hp1], ?_, ?_, ?_⟩
  · have hr6_eq : ∀ q ∈ r6Hi, s2.basis q = s1.basis q := fun q hq =>
      h2_fr q (fun he => W4_Toom4_Sem7a.not_mem_of_nodup_add_count (sub2 := [r6_0]) hnd (fun w => by
        have := hcnt w; simp only [List.count_append]; omega) hq (by simp [he]))
    rw [regValue_congr r6Hi _ _ hr6_eq]; exact hbits.2.2
  · intro q hq
    have hqm : q ∈ [r6_0] ++ [r6_1] ++ pool6 :=
      count_mem_of_le (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) hq
    simp only [List.mem_append, List.mem_singleton] at hqm
    rcases hqm with (rfl | rfl) | hqp
    · rw [h2_r60, hs1_y30, hbits.1, Bool.xor_self]
    · have hne1 : r6_1 ≠ r6_0 := ne_of_nodup_count hnd (fun w => by
        have := hcnt w; simp only [List.count_append, List.count_cons, List.count_nil] at this ⊢; omega)
      rw [h2_fr r6_1 hne1, hbits.2.1]
    · have hnep : q ≠ r6_0 := fun he => W4_Toom4_Sem7a.not_mem_of_nodup_add_count (sub2 := [r6_0]) hnd (fun w => by
        have := hcnt w; simp only [List.count_append]; omega) hqp (by simp [he])
      rw [h2_fr q hnep, h1_p60 q hqp]
  · intro q hq
    simp only [List.mem_append, not_or] at hq
    have hq_sc : ∀ sub : List Wire, (∀ w, sub.count w ≤ sc6.count w) → q ∉ sub := fun sub hle hm =>
      hq.2 (count_mem_of_le hle hm)
    have hqr0 : q ≠ r6_0 := fun he => hq_sc [r6_0] (fun w => by have _c0 := hcnt w; clear * - _c0; omega) (by simp [he])
    have hqr1 : q ≠ r6_1 := fun he => hq_sc [r6_1] (fun w => by have _c0 := hcnt w; clear * - _c0; omega) (by simp [he])
    rw [h2_fr q hqr0, h1_fr q (by simp only [List.mem_cons, not_or]; exact ⟨hqr0, hqr1, hq.1⟩)]

private theorem clearR6Opt_spec (y3 r6Hi sc6 : List Wire)
    (hnd : (y3 ++ r6Hi ++ sc6).Nodup)
    (hy3 : y3.length = 64) (hr6 : r6Hi.length = 126) (hsc : 535 ≤ sc6.length)
    (s0 : State) (m : List Bool)
    (hr6_v : regValue r6Hi s0.basis = (regValue y3 s0.basis * regValue y3 s0.basis) / 4)
    (hsc_0 : W4_Toom4_Sem.AllZero sc6 s0.basis) :
    let out := run (clearR6Opt y3 r6Hi sc6) m s0
    out.phase = s0.phase ∧
    W4_Toom4_Sem.AllZero r6Hi out.basis ∧
    W4_Toom4_Sem.AllZero sc6 out.basis ∧
    ∀ q, q ∉ r6Hi ++ sc6 → out.basis q = s0.basis q := by
  unfold clearR6Opt; dsimp only
  set r6_0 := sc6.headD 0
  set r0 := sc6.tail
  set r6_1 := r0.headD 0
  set pool6 := r0.tail
  have hcnt : ∀ w, ([r6_0] : List Wire).count w + ([r6_1] : List Wire).count w + pool6.count w = sc6.count w := by
    intro w
    have h0 := count_headD_tail sc6 (by omega) w
    have h1 := count_headD_tail r0 (by simp [r0]; omega) w
    dsimp only [r6_0, r0, r6_1, pool6] at h0 h1 ⊢; omega
  have hp6_l : 533 ≤ pool6.length := by simp [pool6, r0]; omega
  have hnd_k2 : (y3 ++ (r6_0 :: r6_1 :: r6Hi) ++ pool6).Nodup :=
    nodup_of_count_le hnd (fun w => by
      have := hcnt w; simp only [List.count_append, List.count_cons, List.count_nil] at this ⊢; omega)
  have hy3_0_cnt : ∀ w, ([y3.headD 0] : List Wire).count w ≤ y3.count w := by
    intro w; have := count_headD_tail y3 (by omega) w; omega
  have hne : y3.headD 0 ≠ r6_0 :=
    ne_of_nodup_count hnd (fun w => by
      have h1 := hy3_0_cnt w; have h2 := hcnt w
      simp only [List.count_append, List.count_cons, List.count_nil] at h1 h2 ⊢; omega)
  obtain ⟨m1, m2, hr⟩ := run_append2 _ _ m s0; rw [hr]; clear hr
  obtain ⟨hp1, h1_r60, h1_fr⟩ := run_CX_single (y3.headD 0) r6_0 hne m1 s0
  generalize run [.CX (y3.headD 0) r6_0] m1 s0 = s1 at *
  have h1_disj : ∀ (sub : List Wire), (∀ w, ([r6_0] : List Wire).count w + sub.count w ≤ (y3 ++ r6Hi ++ sc6).count w) →
      ∀ q ∈ sub, s1.basis q = s0.basis q := fun sub hle q hq =>
    h1_fr q (fun he => W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd hle (by simp : r6_0 ∈ [r6_0]) (he ▸ hq))
  have hs1_r60 : s1.basis r6_0 = s0.basis (y3.headD 0) := by
    rw [h1_r60, hsc_0 r6_0 (count_mem_of_le (fun w => by have _c0 := hcnt w; clear * - _c0; omega) (by simp : r6_0 ∈ [r6_0])), Bool.false_xor]
  have hs1_r61 : s1.basis r6_1 = false :=
    (h1_disj [r6_1] (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) r6_1 (by simp)).trans
      (hsc_0 r6_1 (count_mem_of_le (fun w => by have _c0 := hcnt w; clear * - _c0; omega) (by simp : r6_1 ∈ [r6_1])))
  have hs1_y3 : regValue y3 s1.basis = regValue y3 s0.basis :=
    regValue_congr y3 _ _ (h1_disj y3 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega))
  have hs1_r6Hi : regValue r6Hi s1.basis = regValue r6Hi s0.basis :=
    regValue_congr r6Hi _ _ (h1_disj r6Hi (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega))
  have hs1_val : regValue (r6_0 :: r6_1 :: r6Hi) s1.basis = regValue y3 s1.basis * regValue y3 s1.basis := by
    rw [regValue_cons, regValue_cons, hs1_r60, hs1_r61, hs1_r6Hi, hs1_y3, hr6_v,
        regValue_headD_mod2 y3 s0.basis (by omega)]
    have hmod := (sq_mod4 (regValue y3 s0.basis)).2
    simp [b2n]; omega
  have hs1_p60 : W4_Toom4_Sem.AllZero pool6 s1.basis := fun q hq =>
    (h1_disj pool6 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq).trans
      (hsc_0 q (count_mem_of_le (fun w => by have _c0 := hcnt w; clear * - _c0; omega) hq))
  obtain ⟨hp2, h2_d0, h2_p60, h2_fr⟩ := OptSquareK2.k2HeldV3Clear_spec 32 y3 (r6_0 :: r6_1 :: r6Hi) pool6
    (by decide) hy3 (by simp [hr6]) (le_trans (by decide) hp6_l) hnd_k2 s1 m2 hs1_val hs1_p60
  refine ⟨by rw [hp2, hp1], ?_, ?_, ?_⟩
  · exact fun q hq => h2_d0 q (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq))
  · intro q hq
    have hqm : q ∈ [r6_0] ++ [r6_1] ++ pool6 :=
      count_mem_of_le (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) hq
    simp only [List.mem_append, List.mem_singleton] at hqm
    rcases hqm with (rfl | rfl) | hqp
    · exact h2_d0 r6_0 (by simp)
    · exact h2_d0 r6_1 (by simp)
    · exact h2_p60 q hqp
  · intro q hq
    simp only [List.mem_append, not_or] at hq
    have hq_sc : ∀ sub : List Wire, (∀ w, sub.count w ≤ sc6.count w) → q ∉ sub := fun sub hle hm =>
      hq.2 (count_mem_of_le hle hm)
    have hqr0 : q ≠ r6_0 := fun he => hq_sc [r6_0] (fun w => by have _c0 := hcnt w; clear * - _c0; omega) (by simp [he])
    have hqr1 : q ≠ r6_1 := fun he => hq_sc [r6_1] (fun w => by have _c0 := hcnt w; clear * - _c0; omega) (by simp [he])
    rw [h2_fr q (by simp only [List.mem_cons, not_or]; exact ⟨hqr0, hqr1, hq.1⟩), h1_fr q hqr0]

private theorem makeR1Opt_spec (y0r y2 t1 r1 sc1 : List Wire)
    (hnd : (y0r ++ y2 ++ t1 ++ r1 ++ sc1).Nodup)
    (hy0r : y0r.length = 63) (hy2 : y2.length = 64) (ht1 : t1.length = 65)
    (hr1 : r1.length = 132) (hsc : 632 ≤ sc1.length)
    (s0 : State) (m : List Bool)
    (hr1_0 : W4_Toom4_Sem.AllZero r1 s0.basis) (hsc_0 : W4_Toom4_Sem.AllZero sc1 s0.basis) :
    let out := run (makeR1Opt y0r y2 t1 r1 sc1) m s0
    let y0V := 2 * regValue y0r s0.basis + 1
    let y2V := regValue y2 s0.basis
    let t1V := regValue t1 s0.basis
    out.phase = s0.phase ∧
    regValue r1 out.basis = (y0V + y2V + t1V) * (y0V + y2V + t1V) ∧
    W4_Toom4_Sem.AllZero sc1 out.basis ∧
    ∀ q, q ∉ r1 ++ sc1 → out.basis q = s0.basis q := by
  unfold makeR1Opt; dsimp only
  set g1 := sc1.take 66
  set pool1 := sc1.drop 66
  set one := pool1.headD 0
  set t0 := pool1.tail.take 65
  set rem1 := pool1.tail.drop 65
  set y0 := one :: y0r
  set y0V := 2 * regValue y0r s0.basis + 1
  set y2V := regValue y2 s0.basis
  set t1V := regValue t1 s0.basis
  have hg1_l : g1.length = 66 := by simp [g1]; omega
  have hp1_l : 566 ≤ pool1.length := by simp [pool1]; omega
  have ht0_l : t0.length = 65 := by simp [t0]; omega
  have hcnt : ∀ w, g1.count w + pool1.count w = sc1.count w := fun w => count_take_drop sc1 66 w
  have hp1_cnt : ∀ w, ([one] : List Wire).count w + t0.count w + rem1.count w = pool1.count w := by
    intro w
    have h0 := count_headD_tail pool1 (by omega) w
    have h1 := count_take_drop pool1.tail 65 w
    dsimp only [one, t0, rem1] at h0 h1 ⊢; omega
  have hy0_lt : y0V < 2 ^ 64 := by have := regValue_lt y0r s0.basis; rw [hy0r] at this; omega
  have hy2_lt : y2V < 2 ^ 64 := by simpa [hy2] using regValue_lt y2 s0.basis
  have ht1_lt : t1V < 2 ^ 65 := by simpa [ht1] using regValue_lt t1 s0.basis
  obtain ⟨m_pre9, m11, hr⟩ := run_append2 _ _ m s0; rw [hr]; clear hr
  obtain ⟨m_pre8, m10, hr⟩ := run_append2 _ _ m_pre9 s0; rw [hr]; clear hr
  obtain ⟨m_pre7, m9, hr⟩ := run_append2 _ _ m_pre8 s0; rw [hr]; clear hr
  obtain ⟨m_pre6, m8, hr⟩ := run_append2 _ _ m_pre7 s0; rw [hr]; clear hr
  obtain ⟨m_pre5, m7, hr⟩ := run_append2 _ _ m_pre6 s0; rw [hr]; clear hr
  obtain ⟨m_pre4, m6, hr⟩ := run_append2 _ _ m_pre5 s0; rw [hr]; clear hr
  obtain ⟨m_pre3, m5, hr⟩ := run_append2 _ _ m_pre4 s0; rw [hr]; clear hr
  obtain ⟨m_pre2, m4, hr⟩ := run_append2 _ _ m_pre3 s0; rw [hr]; clear hr
  obtain ⟨m_pre1, m3, hr⟩ := run_append2 _ _ m_pre2 s0; rw [hr]; clear hr
  obtain ⟨m1, m2, hr⟩ := run_append2 _ _ m_pre1 s0; rw [hr]; clear hr
  -- Step 1: [.X one]
  obtain ⟨hp1, h1_one, h1_fr⟩ := run_X_single one m1 s0
  generalize run [.X one] m1 s0 = st1 at *
  have hst1_one : st1.basis one = true := by
    rw [h1_one, hsc_0 one (count_mem_of_le (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; clear * - _c0 _c1; omega) (by simp : one ∈ [one]))]; rfl
  have h1_disj : ∀ (sub : List Wire), (∀ w, ([one] : List Wire).count w + sub.count w ≤ (y0r ++ y2 ++ t1 ++ r1 ++ sc1).count w) →
      ∀ q ∈ sub, st1.basis q = s0.basis q := fun sub hle q hq =>
    h1_fr q (fun he => W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd hle (by simp : one ∈ [one]) (he ▸ hq))
  have hst1_y0 : regValue y0 st1.basis = y0V := by
    rw [regValue_cons, hst1_one, regValue_congr y0r _ _ (h1_disj y0r (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [List.count_append]; clear * - _c0 _c1; omega))]
    simp [b2n, y0V]; omega
  have hst1_y2 : regValue y2 st1.basis = y2V :=
    regValue_congr y2 _ _ (h1_disj y2 (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [List.count_append]; clear * - _c0 _c1; omega))
  have hst1_t1 : regValue t1 st1.basis = t1V :=
    regValue_congr t1 _ _ (h1_disj t1 (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [List.count_append]; clear * - _c0 _c1; omega))
  -- Step 2: addOddOutOfPlace y0 y2 t0
  have hnd_t0 : (y0 ++ y2 ++ t0).Nodup :=
    nodup_of_count_le hnd (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [y0, List.count_append, List.count_cons, List.count_nil] at _c0 _c1 ⊢; clear * - _c0 _c1; omega)
  have hst1_t00 : W4_Toom4_Sem.AllZero t0 st1.basis := fun q hq =>
    (h1_disj t0 (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [List.count_append]; clear * - _c0 _c1; omega) q hq).trans
      (hsc_0 q (count_mem_of_le (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; clear * - _c0 _c1; omega) hq))
  rw [run_addOddOutOfPlace one y0r y2 t0 m2 st1 hst1_one]
  obtain ⟨hp2, h2_t0, h2_fr⟩ := addOutOfPlace_spec y0 y2 t0 hnd_t0 (by simp [y0, hy0r, ht0_l]) (by omega) st1 m2 hst1_t00
  generalize run (addOutOfPlace y0 y2 t0) m2 st1 = st2 at *
  have hst2_t0 : regValue t0 st2.basis = y0V + y2V := by
    rw [h2_t0, hst1_y0, hst1_y2, ht0_l, Nat.mod_eq_of_lt (by omega)]
  have h2_disj : ∀ (sub : List Wire), (∀ w, t0.count w + sub.count w ≤ (y0r ++ y2 ++ t1 ++ r1 ++ sc1).count w) →
      ∀ q ∈ sub, st2.basis q = st1.basis q := fun sub hle q hq =>
    h2_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hle w; clear * - _c0; omega) hq)
  -- Step 3: addOutOfPlace t0 t1 g1
  have hnd_g1 : (t0 ++ t1 ++ g1).Nodup :=
    nodup_of_count_le hnd (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [List.count_append]; clear * - _c0 _c1; omega)
  have hst2_g10 : W4_Toom4_Sem.AllZero g1 st2.basis := fun q hq =>
    ((h2_disj g1 (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [List.count_append]; clear * - _c0 _c1; omega) q hq).trans
      (h1_disj g1 (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [List.count_append]; clear * - _c0 _c1; omega) q hq)).trans
      (hsc_0 q (count_mem_of_le (fun w => by have _c0 := hcnt w; clear * - _c0; omega) hq))
  obtain ⟨hp3, h3_g1, h3_fr⟩ := addOutOfPlace_spec t0 t1 g1 hnd_g1 (by omega) (by omega) st2 m3 hst2_g10
  generalize run (addOutOfPlace t0 t1 g1) m3 st2 = st3 at *
  have hst2_t1 : regValue t1 st2.basis = t1V :=
    (regValue_congr t1 _ _ (h2_disj t1 (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [List.count_append]; clear * - _c0 _c1; omega))).trans hst1_t1
  have hst3_g1 : regValue g1 st3.basis = y0V + y2V + t1V := by
    rw [h3_g1, hst2_t0, hst2_t1, hg1_l, Nat.mod_eq_of_lt (by omega)]
  have h3_disj : ∀ (sub : List Wire), (∀ w, g1.count w + sub.count w ≤ (y0r ++ y2 ++ t1 ++ r1 ++ sc1).count w) →
      ∀ q ∈ sub, st3.basis q = st2.basis q := fun sub hle q hq =>
    h3_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hle w; clear * - _c0; omega) hq)
  -- Step 4: uncomputeAddOop0T y0 y2 t0
  have hst3_t0 : regValue t0 st3.basis = (regValue y0 st3.basis + regValue y2 st3.basis) % 2 ^ t0.length := by
    rw [regValue_congr t0 _ _ (h3_disj t0 (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [List.count_append]; clear * - _c0 _c1; omega)),
        regValue_congr y0 _ _ (fun q hq => (h3_disj y0 (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [y0, List.count_append, List.count_cons, List.count_nil] at _c0 _c1 ⊢; clear * - _c0 _c1; omega) q hq).trans
          (h2_disj y0 (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [y0, List.count_append, List.count_cons, List.count_nil] at _c0 _c1 ⊢; clear * - _c0 _c1; omega) q hq)),
        regValue_congr y2 _ _ (fun q hq => (h3_disj y2 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq).trans
          (h2_disj y2 (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [List.count_append]; clear * - _c0 _c1; omega) q hq))]
    exact h2_t0
  obtain ⟨hp4, h4_t00, h4_fr⟩ := uncomputeAddOop0T_spec y0 y2 t0 hnd_t0 (by simp [y0, hy0r, ht0_l]) (by omega) st3 m4 hst3_t0
  generalize run (uncomputeAddOop0T y0 y2 t0) m4 st3 = st4 at *
  have h4_disj : ∀ (sub : List Wire), (∀ w, t0.count w + sub.count w ≤ (y0r ++ y2 ++ t1 ++ r1 ++ sc1).count w) →
      ∀ q ∈ sub, st4.basis q = st3.basis q := fun sub hle q hq =>
    h4_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hle w; clear * - _c0; omega) hq)
  -- Step 5: [.X one]
  obtain ⟨hp5, h5_one, h5_fr⟩ := run_X_single one m5 st4
  generalize run [.X one] m5 st4 = st5 at *
  have h5_disj : ∀ (sub : List Wire), (∀ w, ([one] : List Wire).count w + sub.count w ≤ (y0r ++ y2 ++ t1 ++ r1 ++ sc1).count w) →
      ∀ q ∈ sub, st5.basis q = st4.basis q := fun sub hle q hq =>
    h5_fr q (fun he => W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd hle (by simp : one ∈ [one]) (he ▸ hq))
  have hst5_one : st5.basis one = false := by
    rw [h5_one,
        h4_disj [one] (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [List.count_append]; clear * - _c0 _c1; omega) one (by simp),
        h3_disj [one] (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [List.count_append]; clear * - _c0 _c1; omega) one (by simp),
        h2_disj [one] (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [List.count_append]; clear * - _c0 _c1; omega) one (by simp),
        hst1_one]; rfl
  have hst5_p10 : W4_Toom4_Sem.AllZero pool1 st5.basis := fun q hq => by
    have hqm : q ∈ [one] ++ t0 ++ rem1 :=
      count_mem_of_le (fun w => by have _c0 := hp1_cnt w; simp only [List.count_append]; clear * - _c0; omega) hq
    simp only [List.mem_append, List.mem_singleton] at hqm
    rcases hqm with (rfl | ht0m) | hremm
    · exact hst5_one
    · rw [h5_disj t0 (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [List.count_append]; clear * - _c0 _c1; omega) q ht0m, h4_t00 q ht0m]
    · rw [h5_disj rem1 (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [List.count_append]; clear * - _c0 _c1; omega) q hremm,
          h4_disj rem1 (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [List.count_append]; clear * - _c0 _c1; omega) q hremm,
          h3_disj rem1 (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [List.count_append]; clear * - _c0 _c1; omega) q hremm,
          h2_disj rem1 (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [List.count_append]; clear * - _c0 _c1; omega) q hremm,
          h1_disj rem1 (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [List.count_append]; clear * - _c0 _c1; omega) q hremm,
          hsc_0 q (count_mem_of_le (fun w => by have _c0 := hcnt w; clear * - _c0; omega) hq)]
  have hst5_r10 : W4_Toom4_Sem.AllZero r1 st5.basis := fun q hq =>
    (((((h5_disj r1 (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [List.count_append]; clear * - _c0 _c1; omega) q hq).trans
      (h4_disj r1 (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [List.count_append]; clear * - _c0 _c1; omega) q hq)).trans
      (h3_disj r1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq)).trans
      (h2_disj r1 (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [List.count_append]; clear * - _c0 _c1; omega) q hq)).trans
      (h1_disj r1 (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [List.count_append]; clear * - _c0 _c1; omega) q hq)).trans (hr1_0 q hq)
  have hst5_g1 : regValue g1 st5.basis = y0V + y2V + t1V :=
    (regValue_congr g1 _ _ (fun q hq =>
      (h5_disj g1 (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [List.count_append]; clear * - _c0 _c1; omega) q hq).trans
      (h4_disj g1 (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [List.count_append]; clear * - _c0 _c1; omega) q hq))).trans hst3_g1
  -- Step 6: k2HeldV3Make g1 r1 pool1
  have hnd_k2 : (g1 ++ r1 ++ pool1).Nodup :=
    nodup_of_count_le hnd (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)
  obtain ⟨hp6, h6_r1, h6_p10, h6_fr⟩ := OptSquareK2.k2HeldV3Make_spec 33 g1 r1 pool1 (by decide) hg1_l hr1
    (le_trans (by decide) hp1_l) hnd_k2 st5 m6 hst5_r10 hst5_p10
  generalize run (OptSquareK2.k2HeldV3Make g1 r1 pool1) m6 st5 = st6 at *
  have h6_disj : ∀ (sub : List Wire), (∀ w, r1.count w + sub.count w ≤ (y0r ++ y2 ++ t1 ++ r1 ++ sc1).count w) →
      ∀ q ∈ sub, st6.basis q = st5.basis q := fun sub hle q hq =>
    h6_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hle w; clear * - _c0; omega) hq)
  -- Step 7: [.X one]
  obtain ⟨hp7, h7_one, h7_fr⟩ := run_X_single one m7 st6
  generalize run [.X one] m7 st6 = st7 at *
  have hst7_one : st7.basis one = true := by
    rw [h7_one, h6_p10 one (headD_mem_of_pos pool1 (by omega))]; rfl
  have h7_disj : ∀ (sub : List Wire), (∀ w, ([one] : List Wire).count w + sub.count w ≤ (y0r ++ y2 ++ t1 ++ r1 ++ sc1).count w) →
      ∀ q ∈ sub, st7.basis q = st6.basis q := fun sub hle q hq =>
    h7_fr q (fun he => W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd hle (by simp : one ∈ [one]) (he ▸ hq))
  have h6to0_disj : ∀ (sub : List Wire), (∀ w, (r1.count w + sc1.count w) + sub.count w ≤ (y0r ++ y2 ++ t1 ++ r1 ++ sc1).count w) →
      ∀ q ∈ sub, st7.basis q = s0.basis q := fun sub hle q hq =>
    ((((((h7_disj sub (fun w => by have _c0 := hle w; have _c1 := hcnt w; have _c2 := hp1_cnt w; clear * - _c0 _c1 _c2; omega) q hq).trans
      (h6_disj sub (fun w => by have _c0 := hle w; clear * - _c0; omega) q hq)).trans
      (h5_disj sub (fun w => by have _c0 := hle w; have _c1 := hcnt w; have _c2 := hp1_cnt w; clear * - _c0 _c1 _c2; omega) q hq)).trans
      (h4_disj sub (fun w => by have _c0 := hle w; have _c1 := hcnt w; have _c2 := hp1_cnt w; clear * - _c0 _c1 _c2; omega) q hq)).trans
      (h3_disj sub (fun w => by have _c0 := hle w; have _c1 := hcnt w; clear * - _c0 _c1; omega) q hq)).trans
      (h2_disj sub (fun w => by have _c0 := hle w; have _c1 := hcnt w; have _c2 := hp1_cnt w; clear * - _c0 _c1 _c2; omega) q hq)).trans
      (h1_disj sub (fun w => by have _c0 := hle w; have _c1 := hcnt w; have _c2 := hp1_cnt w; clear * - _c0 _c1 _c2; omega) q hq)
  have hst7_y0 : regValue y0 st7.basis = y0V := by
    rw [regValue_cons, hst7_one, regValue_congr y0r _ _ (h6to0_disj y0r (fun w => by simp only [List.count_append]; clear * -; omega))]
    simp [b2n, y0V]; omega
  have hst7_y2 : regValue y2 st7.basis = y2V :=
    regValue_congr y2 _ _ (h6to0_disj y2 (fun w => by simp only [List.count_append]; clear * -; omega))
  have hst7_t1 : regValue t1 st7.basis = t1V :=
    regValue_congr t1 _ _ (h6to0_disj t1 (fun w => by simp only [List.count_append]; clear * -; omega))
  -- Step 8: addOddOutOfPlace y0 y2 t0
  have hst7_t00 : W4_Toom4_Sem.AllZero t0 st7.basis := fun q hq =>
    (h7_disj t0 (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [List.count_append]; clear * - _c0 _c1; omega) q hq).trans
      (h6_p10 q (count_mem_of_le (fun w => by have _c0 := hp1_cnt w; clear * - _c0; omega) hq))
  rw [run_addOddOutOfPlace one y0r y2 t0 m8 st7 hst7_one]
  obtain ⟨hp8, h8_t0, h8_fr⟩ := addOutOfPlace_spec y0 y2 t0 hnd_t0 (by simp [y0, hy0r, ht0_l]) (by omega) st7 m8 hst7_t00
  generalize run (addOutOfPlace y0 y2 t0) m8 st7 = st8 at *
  have hst8_t0 : regValue t0 st8.basis = y0V + y2V := by
    rw [h8_t0, hst7_y0, hst7_y2, ht0_l, Nat.mod_eq_of_lt (by omega)]
  have h8_disj : ∀ (sub : List Wire), (∀ w, t0.count w + sub.count w ≤ (y0r ++ y2 ++ t1 ++ r1 ++ sc1).count w) →
      ∀ q ∈ sub, st8.basis q = st7.basis q := fun sub hle q hq =>
    h8_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hle w; clear * - _c0; omega) hq)
  -- Step 9: uncomputeAddOop0T t0 t1 g1
  have hst8_g1 : regValue g1 st8.basis = (regValue t0 st8.basis + regValue t1 st8.basis) % 2 ^ g1.length := by
    have hg1_eq : regValue g1 st8.basis = y0V + y2V + t1V :=
      (regValue_congr g1 _ _ (fun q hq =>
        ((h8_disj g1 (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [List.count_append]; clear * - _c0 _c1; omega) q hq).trans
          (h7_disj g1 (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [List.count_append]; clear * - _c0 _c1; omega) q hq)).trans
          (h6_disj g1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq))).trans hst5_g1
    have ht1_eq : regValue t1 st8.basis = t1V :=
      (regValue_congr t1 _ _ (h8_disj t1 (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [List.count_append]; clear * - _c0 _c1; omega))).trans hst7_t1
    rw [hg1_eq, hst8_t0, ht1_eq, hg1_l, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨hp9, h9_g10, h9_fr⟩ := uncomputeAddOop0T_spec t0 t1 g1 hnd_g1 (by omega) (by omega) st8 m9 hst8_g1
  generalize run (uncomputeAddOop0T t0 t1 g1) m9 st8 = st9 at *
  have h9_disj : ∀ (sub : List Wire), (∀ w, g1.count w + sub.count w ≤ (y0r ++ y2 ++ t1 ++ r1 ++ sc1).count w) →
      ∀ q ∈ sub, st9.basis q = st8.basis q := fun sub hle q hq =>
    h9_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hle w; clear * - _c0; omega) hq)
  -- Step 10: uncomputeAddOop0T y0 y2 t0
  have hst9_t0 : regValue t0 st9.basis = (regValue y0 st9.basis + regValue y2 st9.basis) % 2 ^ t0.length := by
    rw [regValue_congr t0 _ _ (h9_disj t0 (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [List.count_append]; clear * - _c0 _c1; omega)),
        regValue_congr y0 _ _ (fun q hq => (h9_disj y0 (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [y0, List.count_append, List.count_cons, List.count_nil] at _c0 _c1 ⊢; clear * - _c0 _c1; omega) q hq).trans
          (h8_disj y0 (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [y0, List.count_append, List.count_cons, List.count_nil] at _c0 _c1 ⊢; clear * - _c0 _c1; omega) q hq)),
        regValue_congr y2 _ _ (fun q hq => (h9_disj y2 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq).trans
          (h8_disj y2 (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [List.count_append]; clear * - _c0 _c1; omega) q hq))]
    exact h8_t0
  obtain ⟨hp10, h10_t00, h10_fr⟩ := uncomputeAddOop0T_spec y0 y2 t0 hnd_t0 (by simp [y0, hy0r, ht0_l]) (by omega) st9 m10 hst9_t0
  generalize run (uncomputeAddOop0T y0 y2 t0) m10 st9 = st10 at *
  have h10_disj : ∀ (sub : List Wire), (∀ w, t0.count w + sub.count w ≤ (y0r ++ y2 ++ t1 ++ r1 ++ sc1).count w) →
      ∀ q ∈ sub, st10.basis q = st9.basis q := fun sub hle q hq =>
    h10_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hle w; clear * - _c0; omega) hq)
  -- Step 11: [.X one]
  obtain ⟨hp11, h11_one, h11_fr⟩ := run_X_single one m11 st10
  generalize run [.X one] m11 st10 = st11 at *
  have h11_disj : ∀ (sub : List Wire), (∀ w, ([one] : List Wire).count w + sub.count w ≤ (y0r ++ y2 ++ t1 ++ r1 ++ sc1).count w) →
      ∀ q ∈ sub, st11.basis q = st10.basis q := fun sub hle q hq =>
    h11_fr q (fun he => W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd hle (by simp : one ∈ [one]) (he ▸ hq))
  refine ⟨by rw [hp11, hp10, hp9, hp8, hp7, hp6, hp5, hp4, hp3, hp2, hp1], ?_, ?_, ?_⟩
  · have hr1_eq : ∀ q ∈ r1, st11.basis q = st6.basis q := fun q hq =>
      ((((h11_disj r1 (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [List.count_append]; clear * - _c0 _c1; omega) q hq).trans
        (h10_disj r1 (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [List.count_append]; clear * - _c0 _c1; omega) q hq)).trans
        (h9_disj r1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq)).trans
        (h8_disj r1 (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [List.count_append]; clear * - _c0 _c1; omega) q hq)).trans
        (h7_disj r1 (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [List.count_append]; clear * - _c0 _c1; omega) q hq)
    rw [regValue_congr r1 _ _ hr1_eq, h6_r1, hst5_g1]
  · intro q hq
    have hqm : q ∈ g1 ++ [one] ++ t0 ++ rem1 :=
      count_mem_of_le (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [List.count_append]; clear * - _c0 _c1; omega) hq
    simp only [List.mem_append, List.mem_singleton] at hqm
    rcases hqm with ((hg1m | rfl) | ht0m) | hremm
    · rw [h11_disj g1 (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [List.count_append]; clear * - _c0 _c1; omega) q hg1m,
          h10_disj g1 (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [List.count_append]; clear * - _c0 _c1; omega) q hg1m,
          h9_g10 q hg1m]
    · rw [h11_one,
          h10_disj [one] (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [List.count_append]; clear * - _c0 _c1; omega) one (by simp),
          h9_disj [one] (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [List.count_append]; clear * - _c0 _c1; omega) one (by simp),
          h8_disj [one] (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [List.count_append]; clear * - _c0 _c1; omega) one (by simp),
          hst7_one]; rfl
    · rw [h11_disj t0 (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [List.count_append]; clear * - _c0 _c1; omega) q ht0m,
          h10_t00 q ht0m]
    · rw [h11_disj rem1 (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [List.count_append]; clear * - _c0 _c1; omega) q hremm,
          h10_disj rem1 (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [List.count_append]; clear * - _c0 _c1; omega) q hremm,
          h9_disj rem1 (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [List.count_append]; clear * - _c0 _c1; omega) q hremm,
          h8_disj rem1 (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [List.count_append]; clear * - _c0 _c1; omega) q hremm,
          h7_disj rem1 (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [List.count_append]; clear * - _c0 _c1; omega) q hremm,
          h6_p10 q (count_mem_of_le (fun w => by have _c0 := hp1_cnt w; clear * - _c0; omega) hremm)]
  · intro q hq
    simp only [List.mem_append, not_or] at hq
    have hq_sc : ∀ sub : List Wire, (∀ w, sub.count w ≤ sc1.count w) → q ∉ sub := fun sub hle hm =>
      hq.2 (count_mem_of_le hle hm)
    rw [h11_fr q (fun he => hq_sc [one] (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; clear * - _c0 _c1; omega) (by simp [he])),
        h10_fr q (hq_sc t0 (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; clear * - _c0 _c1; omega)),
        h9_fr q (hq_sc g1 (fun w => by have _c0 := hcnt w; clear * - _c0; omega)),
        h8_fr q (hq_sc t0 (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; clear * - _c0 _c1; omega)),
        h7_fr q (fun he => hq_sc [one] (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; clear * - _c0 _c1; omega) (by simp [he])),
        h6_fr q hq.1,
        h5_fr q (fun he => hq_sc [one] (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; clear * - _c0 _c1; omega) (by simp [he])),
        h4_fr q (hq_sc t0 (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; clear * - _c0 _c1; omega)),
        h3_fr q (hq_sc g1 (fun w => by have _c0 := hcnt w; clear * - _c0; omega)),
        h2_fr q (hq_sc t0 (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; clear * - _c0 _c1; omega)),
        h1_fr q (fun he => hq_sc [one] (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; clear * - _c0 _c1; omega) (by simp [he]))]

private theorem clearR1Opt_spec (y0r y2 t1 r1 sc1 : List Wire)
    (hnd : (y0r ++ y2 ++ t1 ++ r1 ++ sc1).Nodup)
    (hy0r : y0r.length = 63) (hy2 : y2.length = 64) (ht1 : t1.length = 65)
    (hr1 : r1.length = 132) (hsc : 632 ≤ sc1.length)
    (s0 : State) (m : List Bool)
    (hr1_v : regValue r1 s0.basis =
      (2 * regValue y0r s0.basis + 1 + regValue y2 s0.basis + regValue t1 s0.basis) *
      (2 * regValue y0r s0.basis + 1 + regValue y2 s0.basis + regValue t1 s0.basis))
    (hsc_0 : W4_Toom4_Sem.AllZero sc1 s0.basis) :
    let out := run (clearR1Opt y0r y2 t1 r1 sc1) m s0
    out.phase = s0.phase ∧
    W4_Toom4_Sem.AllZero r1 out.basis ∧
    W4_Toom4_Sem.AllZero sc1 out.basis ∧
    ∀ q, q ∉ r1 ++ sc1 → out.basis q = s0.basis q := by
  unfold clearR1Opt; dsimp only
  set g1 := sc1.take 66
  set pool1 := sc1.drop 66
  set one := pool1.headD 0
  set t0 := pool1.tail.take 65
  set rem1 := pool1.tail.drop 65
  set y0 := one :: y0r
  set y0V := 2 * regValue y0r s0.basis + 1
  set y2V := regValue y2 s0.basis
  set t1V := regValue t1 s0.basis
  have hg1_l : g1.length = 66 := by simp [g1]; omega
  have hp1_l : 566 ≤ pool1.length := by simp [pool1]; omega
  have ht0_l : t0.length = 65 := by simp [t0]; omega
  have hcnt : ∀ w, g1.count w + pool1.count w = sc1.count w := fun w => count_take_drop sc1 66 w
  have hp1_cnt : ∀ w, ([one] : List Wire).count w + t0.count w + rem1.count w = pool1.count w := by
    intro w
    have h0 := count_headD_tail pool1 (by omega) w
    have h1 := count_take_drop pool1.tail 65 w
    dsimp only [one, t0, rem1] at h0 h1 ⊢; omega
  have hy0_lt : y0V < 2 ^ 64 := by have := regValue_lt y0r s0.basis; rw [hy0r] at this; omega
  have hy2_lt : y2V < 2 ^ 64 := by simpa [hy2] using regValue_lt y2 s0.basis
  have ht1_lt : t1V < 2 ^ 65 := by simpa [ht1] using regValue_lt t1 s0.basis
  obtain ⟨m_pre9, m11, hr⟩ := run_append2 _ _ m s0; rw [hr]; clear hr
  obtain ⟨m_pre8, m10, hr⟩ := run_append2 _ _ m_pre9 s0; rw [hr]; clear hr
  obtain ⟨m_pre7, m9, hr⟩ := run_append2 _ _ m_pre8 s0; rw [hr]; clear hr
  obtain ⟨m_pre6, m8, hr⟩ := run_append2 _ _ m_pre7 s0; rw [hr]; clear hr
  obtain ⟨m_pre5, m7, hr⟩ := run_append2 _ _ m_pre6 s0; rw [hr]; clear hr
  obtain ⟨m_pre4, m6, hr⟩ := run_append2 _ _ m_pre5 s0; rw [hr]; clear hr
  obtain ⟨m_pre3, m5, hr⟩ := run_append2 _ _ m_pre4 s0; rw [hr]; clear hr
  obtain ⟨m_pre2, m4, hr⟩ := run_append2 _ _ m_pre3 s0; rw [hr]; clear hr
  obtain ⟨m_pre1, m3, hr⟩ := run_append2 _ _ m_pre2 s0; rw [hr]; clear hr
  obtain ⟨m1, m2, hr⟩ := run_append2 _ _ m_pre1 s0; rw [hr]; clear hr
  -- Step 1: [.X one]
  obtain ⟨hp1, h1_one, h1_fr⟩ := run_X_single one m1 s0
  generalize run [.X one] m1 s0 = st1 at *
  have hst1_one : st1.basis one = true := by
    rw [h1_one, hsc_0 one (count_mem_of_le (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; clear * - _c0 _c1; omega) (by simp : one ∈ [one]))]; rfl
  have h1_disj : ∀ (sub : List Wire), (∀ w, ([one] : List Wire).count w + sub.count w ≤ (y0r ++ y2 ++ t1 ++ r1 ++ sc1).count w) →
      ∀ q ∈ sub, st1.basis q = s0.basis q := fun sub hle q hq =>
    h1_fr q (fun he => W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd hle (by simp : one ∈ [one]) (he ▸ hq))
  have hst1_y0 : regValue y0 st1.basis = y0V := by
    rw [regValue_cons, hst1_one, regValue_congr y0r _ _ (h1_disj y0r (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [List.count_append]; clear * - _c0 _c1; omega))]
    simp [b2n, y0V]; omega
  have hst1_y2 : regValue y2 st1.basis = y2V :=
    regValue_congr y2 _ _ (h1_disj y2 (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [List.count_append]; clear * - _c0 _c1; omega))
  have hst1_t1 : regValue t1 st1.basis = t1V :=
    regValue_congr t1 _ _ (h1_disj t1 (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [List.count_append]; clear * - _c0 _c1; omega))
  -- Step 2: addOddOutOfPlace y0 y2 t0
  have hnd_t0 : (y0 ++ y2 ++ t0).Nodup :=
    nodup_of_count_le hnd (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [y0, List.count_append, List.count_cons, List.count_nil] at _c0 _c1 ⊢; clear * - _c0 _c1; omega)
  have hst1_t00 : W4_Toom4_Sem.AllZero t0 st1.basis := fun q hq =>
    (h1_disj t0 (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [List.count_append]; clear * - _c0 _c1; omega) q hq).trans
      (hsc_0 q (count_mem_of_le (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; clear * - _c0 _c1; omega) hq))
  rw [run_addOddOutOfPlace one y0r y2 t0 m2 st1 hst1_one]
  obtain ⟨hp2, h2_t0, h2_fr⟩ := addOutOfPlace_spec y0 y2 t0 hnd_t0 (by simp [y0, hy0r, ht0_l]) (by omega) st1 m2 hst1_t00
  generalize run (addOutOfPlace y0 y2 t0) m2 st1 = st2 at *
  have hst2_t0 : regValue t0 st2.basis = y0V + y2V := by
    rw [h2_t0, hst1_y0, hst1_y2, ht0_l, Nat.mod_eq_of_lt (by omega)]
  have h2_disj : ∀ (sub : List Wire), (∀ w, t0.count w + sub.count w ≤ (y0r ++ y2 ++ t1 ++ r1 ++ sc1).count w) →
      ∀ q ∈ sub, st2.basis q = st1.basis q := fun sub hle q hq =>
    h2_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hle w; clear * - _c0; omega) hq)
  -- Step 3: addOutOfPlace t0 t1 g1
  have hnd_g1 : (t0 ++ t1 ++ g1).Nodup :=
    nodup_of_count_le hnd (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [List.count_append]; clear * - _c0 _c1; omega)
  have hst2_g10 : W4_Toom4_Sem.AllZero g1 st2.basis := fun q hq =>
    ((h2_disj g1 (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [List.count_append]; clear * - _c0 _c1; omega) q hq).trans
      (h1_disj g1 (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [List.count_append]; clear * - _c0 _c1; omega) q hq)).trans
      (hsc_0 q (count_mem_of_le (fun w => by have _c0 := hcnt w; clear * - _c0; omega) hq))
  obtain ⟨hp3, h3_g1, h3_fr⟩ := addOutOfPlace_spec t0 t1 g1 hnd_g1 (by omega) (by omega) st2 m3 hst2_g10
  generalize run (addOutOfPlace t0 t1 g1) m3 st2 = st3 at *
  have hst2_t1 : regValue t1 st2.basis = t1V :=
    (regValue_congr t1 _ _ (h2_disj t1 (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [List.count_append]; clear * - _c0 _c1; omega))).trans hst1_t1
  have hst3_g1 : regValue g1 st3.basis = y0V + y2V + t1V := by
    rw [h3_g1, hst2_t0, hst2_t1, hg1_l, Nat.mod_eq_of_lt (by omega)]
  have h3_disj : ∀ (sub : List Wire), (∀ w, g1.count w + sub.count w ≤ (y0r ++ y2 ++ t1 ++ r1 ++ sc1).count w) →
      ∀ q ∈ sub, st3.basis q = st2.basis q := fun sub hle q hq =>
    h3_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hle w; clear * - _c0; omega) hq)
  -- Step 4: uncomputeAddOop0T y0 y2 t0
  have hst3_t0 : regValue t0 st3.basis = (regValue y0 st3.basis + regValue y2 st3.basis) % 2 ^ t0.length := by
    rw [regValue_congr t0 _ _ (h3_disj t0 (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [List.count_append]; clear * - _c0 _c1; omega)),
        regValue_congr y0 _ _ (fun q hq => (h3_disj y0 (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [y0, List.count_append, List.count_cons, List.count_nil] at _c0 _c1 ⊢; clear * - _c0 _c1; omega) q hq).trans
          (h2_disj y0 (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [y0, List.count_append, List.count_cons, List.count_nil] at _c0 _c1 ⊢; clear * - _c0 _c1; omega) q hq)),
        regValue_congr y2 _ _ (fun q hq => (h3_disj y2 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq).trans
          (h2_disj y2 (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [List.count_append]; clear * - _c0 _c1; omega) q hq))]
    exact h2_t0
  obtain ⟨hp4, h4_t00, h4_fr⟩ := uncomputeAddOop0T_spec y0 y2 t0 hnd_t0 (by simp [y0, hy0r, ht0_l]) (by omega) st3 m4 hst3_t0
  generalize run (uncomputeAddOop0T y0 y2 t0) m4 st3 = st4 at *
  have h4_disj : ∀ (sub : List Wire), (∀ w, t0.count w + sub.count w ≤ (y0r ++ y2 ++ t1 ++ r1 ++ sc1).count w) →
      ∀ q ∈ sub, st4.basis q = st3.basis q := fun sub hle q hq =>
    h4_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hle w; clear * - _c0; omega) hq)
  -- Step 5: [.X one]
  obtain ⟨hp5, h5_one, h5_fr⟩ := run_X_single one m5 st4
  generalize run [.X one] m5 st4 = st5 at *
  have h5_disj : ∀ (sub : List Wire), (∀ w, ([one] : List Wire).count w + sub.count w ≤ (y0r ++ y2 ++ t1 ++ r1 ++ sc1).count w) →
      ∀ q ∈ sub, st5.basis q = st4.basis q := fun sub hle q hq =>
    h5_fr q (fun he => W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd hle (by simp : one ∈ [one]) (he ▸ hq))
  have hst5_one : st5.basis one = false := by
    rw [h5_one,
        h4_disj [one] (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [List.count_append]; clear * - _c0 _c1; omega) one (by simp),
        h3_disj [one] (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [List.count_append]; clear * - _c0 _c1; omega) one (by simp),
        h2_disj [one] (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [List.count_append]; clear * - _c0 _c1; omega) one (by simp),
        hst1_one]; rfl
  have hst5_p10 : W4_Toom4_Sem.AllZero pool1 st5.basis := fun q hq => by
    have hqm : q ∈ [one] ++ t0 ++ rem1 :=
      count_mem_of_le (fun w => by have _c0 := hp1_cnt w; simp only [List.count_append]; clear * - _c0; omega) hq
    simp only [List.mem_append, List.mem_singleton] at hqm
    rcases hqm with (rfl | ht0m) | hremm
    · exact hst5_one
    · rw [h5_disj t0 (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [List.count_append]; clear * - _c0 _c1; omega) q ht0m, h4_t00 q ht0m]
    · rw [h5_disj rem1 (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [List.count_append]; clear * - _c0 _c1; omega) q hremm,
          h4_disj rem1 (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [List.count_append]; clear * - _c0 _c1; omega) q hremm,
          h3_disj rem1 (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [List.count_append]; clear * - _c0 _c1; omega) q hremm,
          h2_disj rem1 (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [List.count_append]; clear * - _c0 _c1; omega) q hremm,
          h1_disj rem1 (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [List.count_append]; clear * - _c0 _c1; omega) q hremm,
          hsc_0 q (count_mem_of_le (fun w => by have _c0 := hcnt w; clear * - _c0; omega) hq)]
  have hst5_g1 : regValue g1 st5.basis = y0V + y2V + t1V :=
    (regValue_congr g1 _ _ (fun q hq =>
      (h5_disj g1 (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [List.count_append]; clear * - _c0 _c1; omega) q hq).trans
      (h4_disj g1 (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [List.count_append]; clear * - _c0 _c1; omega) q hq))).trans hst3_g1
  have hst5_r1v : regValue r1 st5.basis = regValue g1 st5.basis * regValue g1 st5.basis := by
    rw [regValue_congr r1 _ _ (fun q hq =>
      ((((h5_disj r1 (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [List.count_append]; clear * - _c0 _c1; omega) q hq).trans
        (h4_disj r1 (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [List.count_append]; clear * - _c0 _c1; omega) q hq)).trans
        (h3_disj r1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq)).trans
        (h2_disj r1 (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [List.count_append]; clear * - _c0 _c1; omega) q hq)).trans
        (h1_disj r1 (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [List.count_append]; clear * - _c0 _c1; omega) q hq)),
      hst5_g1]
    exact hr1_v
  -- Step 6: k2HeldV3Clear g1 r1 pool1
  have hnd_k2 : (g1 ++ r1 ++ pool1).Nodup :=
    nodup_of_count_le hnd (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)
  obtain ⟨hp6, h6_r10, h6_p10, h6_fr⟩ := OptSquareK2.k2HeldV3Clear_spec 33 g1 r1 pool1 (by decide) hg1_l hr1
    (le_trans (by decide) hp1_l) hnd_k2 st5 m6 hst5_r1v hst5_p10
  generalize run (OptSquareK2.k2HeldV3Clear g1 r1 pool1) m6 st5 = st6 at *
  have h6_disj : ∀ (sub : List Wire), (∀ w, r1.count w + sub.count w ≤ (y0r ++ y2 ++ t1 ++ r1 ++ sc1).count w) →
      ∀ q ∈ sub, st6.basis q = st5.basis q := fun sub hle q hq =>
    h6_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hle w; clear * - _c0; omega) hq)
  -- Step 7: [.X one]
  obtain ⟨hp7, h7_one, h7_fr⟩ := run_X_single one m7 st6
  generalize run [.X one] m7 st6 = st7 at *
  have hst7_one : st7.basis one = true := by
    rw [h7_one, h6_p10 one (headD_mem_of_pos pool1 (by omega))]; rfl
  have h7_disj : ∀ (sub : List Wire), (∀ w, ([one] : List Wire).count w + sub.count w ≤ (y0r ++ y2 ++ t1 ++ r1 ++ sc1).count w) →
      ∀ q ∈ sub, st7.basis q = st6.basis q := fun sub hle q hq =>
    h7_fr q (fun he => W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd hle (by simp : one ∈ [one]) (he ▸ hq))
  have h6to0_disj : ∀ (sub : List Wire), (∀ w, (r1.count w + sc1.count w) + sub.count w ≤ (y0r ++ y2 ++ t1 ++ r1 ++ sc1).count w) →
      ∀ q ∈ sub, st7.basis q = s0.basis q := fun sub hle q hq =>
    ((((((h7_disj sub (fun w => by have _c0 := hle w; have _c1 := hcnt w; have _c2 := hp1_cnt w; clear * - _c0 _c1 _c2; omega) q hq).trans
      (h6_disj sub (fun w => by have _c0 := hle w; clear * - _c0; omega) q hq)).trans
      (h5_disj sub (fun w => by have _c0 := hle w; have _c1 := hcnt w; have _c2 := hp1_cnt w; clear * - _c0 _c1 _c2; omega) q hq)).trans
      (h4_disj sub (fun w => by have _c0 := hle w; have _c1 := hcnt w; have _c2 := hp1_cnt w; clear * - _c0 _c1 _c2; omega) q hq)).trans
      (h3_disj sub (fun w => by have _c0 := hle w; have _c1 := hcnt w; clear * - _c0 _c1; omega) q hq)).trans
      (h2_disj sub (fun w => by have _c0 := hle w; have _c1 := hcnt w; have _c2 := hp1_cnt w; clear * - _c0 _c1 _c2; omega) q hq)).trans
      (h1_disj sub (fun w => by have _c0 := hle w; have _c1 := hcnt w; have _c2 := hp1_cnt w; clear * - _c0 _c1 _c2; omega) q hq)
  have hst7_y0 : regValue y0 st7.basis = y0V := by
    rw [regValue_cons, hst7_one, regValue_congr y0r _ _ (h6to0_disj y0r (fun w => by simp only [List.count_append]; clear * -; omega))]
    simp [b2n, y0V]; omega
  have hst7_y2 : regValue y2 st7.basis = y2V :=
    regValue_congr y2 _ _ (h6to0_disj y2 (fun w => by simp only [List.count_append]; clear * -; omega))
  have hst7_t1 : regValue t1 st7.basis = t1V :=
    regValue_congr t1 _ _ (h6to0_disj t1 (fun w => by simp only [List.count_append]; clear * -; omega))
  -- Step 8: addOddOutOfPlace y0 y2 t0
  have hst7_t00 : W4_Toom4_Sem.AllZero t0 st7.basis := fun q hq =>
    (h7_disj t0 (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [List.count_append]; clear * - _c0 _c1; omega) q hq).trans
      (h6_p10 q (count_mem_of_le (fun w => by have _c0 := hp1_cnt w; clear * - _c0; omega) hq))
  rw [run_addOddOutOfPlace one y0r y2 t0 m8 st7 hst7_one]
  obtain ⟨hp8, h8_t0, h8_fr⟩ := addOutOfPlace_spec y0 y2 t0 hnd_t0 (by simp [y0, hy0r, ht0_l]) (by omega) st7 m8 hst7_t00
  generalize run (addOutOfPlace y0 y2 t0) m8 st7 = st8 at *
  have hst8_t0 : regValue t0 st8.basis = y0V + y2V := by
    rw [h8_t0, hst7_y0, hst7_y2, ht0_l, Nat.mod_eq_of_lt (by omega)]
  have h8_disj : ∀ (sub : List Wire), (∀ w, t0.count w + sub.count w ≤ (y0r ++ y2 ++ t1 ++ r1 ++ sc1).count w) →
      ∀ q ∈ sub, st8.basis q = st7.basis q := fun sub hle q hq =>
    h8_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hle w; clear * - _c0; omega) hq)
  -- Step 9: uncomputeAddOop0T t0 t1 g1
  have hst8_g1 : regValue g1 st8.basis = (regValue t0 st8.basis + regValue t1 st8.basis) % 2 ^ g1.length := by
    have hg1_eq : regValue g1 st8.basis = y0V + y2V + t1V :=
      (regValue_congr g1 _ _ (fun q hq =>
        ((h8_disj g1 (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [List.count_append]; clear * - _c0 _c1; omega) q hq).trans
          (h7_disj g1 (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [List.count_append]; clear * - _c0 _c1; omega) q hq)).trans
          (h6_disj g1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq))).trans hst5_g1
    have ht1_eq : regValue t1 st8.basis = t1V :=
      (regValue_congr t1 _ _ (h8_disj t1 (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [List.count_append]; clear * - _c0 _c1; omega))).trans hst7_t1
    rw [hg1_eq, hst8_t0, ht1_eq, hg1_l, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨hp9, h9_g10, h9_fr⟩ := uncomputeAddOop0T_spec t0 t1 g1 hnd_g1 (by omega) (by omega) st8 m9 hst8_g1
  generalize run (uncomputeAddOop0T t0 t1 g1) m9 st8 = st9 at *
  have h9_disj : ∀ (sub : List Wire), (∀ w, g1.count w + sub.count w ≤ (y0r ++ y2 ++ t1 ++ r1 ++ sc1).count w) →
      ∀ q ∈ sub, st9.basis q = st8.basis q := fun sub hle q hq =>
    h9_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hle w; clear * - _c0; omega) hq)
  -- Step 10: uncomputeAddOop0T y0 y2 t0
  have hst9_t0 : regValue t0 st9.basis = (regValue y0 st9.basis + regValue y2 st9.basis) % 2 ^ t0.length := by
    rw [regValue_congr t0 _ _ (h9_disj t0 (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [List.count_append]; clear * - _c0 _c1; omega)),
        regValue_congr y0 _ _ (fun q hq => (h9_disj y0 (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [y0, List.count_append, List.count_cons, List.count_nil] at _c0 _c1 ⊢; clear * - _c0 _c1; omega) q hq).trans
          (h8_disj y0 (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [y0, List.count_append, List.count_cons, List.count_nil] at _c0 _c1 ⊢; clear * - _c0 _c1; omega) q hq)),
        regValue_congr y2 _ _ (fun q hq => (h9_disj y2 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq).trans
          (h8_disj y2 (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [List.count_append]; clear * - _c0 _c1; omega) q hq))]
    exact h8_t0
  obtain ⟨hp10, h10_t00, h10_fr⟩ := uncomputeAddOop0T_spec y0 y2 t0 hnd_t0 (by simp [y0, hy0r, ht0_l]) (by omega) st9 m10 hst9_t0
  generalize run (uncomputeAddOop0T y0 y2 t0) m10 st9 = st10 at *
  have h10_disj : ∀ (sub : List Wire), (∀ w, t0.count w + sub.count w ≤ (y0r ++ y2 ++ t1 ++ r1 ++ sc1).count w) →
      ∀ q ∈ sub, st10.basis q = st9.basis q := fun sub hle q hq =>
    h10_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hle w; clear * - _c0; omega) hq)
  -- Step 11: [.X one]
  obtain ⟨hp11, h11_one, h11_fr⟩ := run_X_single one m11 st10
  generalize run [.X one] m11 st10 = st11 at *
  have h11_disj : ∀ (sub : List Wire), (∀ w, ([one] : List Wire).count w + sub.count w ≤ (y0r ++ y2 ++ t1 ++ r1 ++ sc1).count w) →
      ∀ q ∈ sub, st11.basis q = st10.basis q := fun sub hle q hq =>
    h11_fr q (fun he => W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd hle (by simp : one ∈ [one]) (he ▸ hq))
  refine ⟨by rw [hp11, hp10, hp9, hp8, hp7, hp6, hp5, hp4, hp3, hp2, hp1], ?_, ?_, ?_⟩
  · intro q hq
    rw [h11_disj r1 (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [List.count_append]; clear * - _c0 _c1; omega) q hq,
        h10_disj r1 (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [List.count_append]; clear * - _c0 _c1; omega) q hq,
        h9_disj r1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq,
        h8_disj r1 (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [List.count_append]; clear * - _c0 _c1; omega) q hq,
        h7_disj r1 (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [List.count_append]; clear * - _c0 _c1; omega) q hq,
        h6_r10 q hq]
  · intro q hq
    have hqm : q ∈ g1 ++ [one] ++ t0 ++ rem1 :=
      count_mem_of_le (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [List.count_append]; clear * - _c0 _c1; omega) hq
    simp only [List.mem_append, List.mem_singleton] at hqm
    rcases hqm with ((hg1m | rfl) | ht0m) | hremm
    · rw [h11_disj g1 (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [List.count_append]; clear * - _c0 _c1; omega) q hg1m,
          h10_disj g1 (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [List.count_append]; clear * - _c0 _c1; omega) q hg1m,
          h9_g10 q hg1m]
    · rw [h11_one,
          h10_disj [one] (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [List.count_append]; clear * - _c0 _c1; omega) one (by simp),
          h9_disj [one] (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [List.count_append]; clear * - _c0 _c1; omega) one (by simp),
          h8_disj [one] (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [List.count_append]; clear * - _c0 _c1; omega) one (by simp),
          hst7_one]; rfl
    · rw [h11_disj t0 (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [List.count_append]; clear * - _c0 _c1; omega) q ht0m,
          h10_t00 q ht0m]
    · rw [h11_disj rem1 (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [List.count_append]; clear * - _c0 _c1; omega) q hremm,
          h10_disj rem1 (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [List.count_append]; clear * - _c0 _c1; omega) q hremm,
          h9_disj rem1 (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [List.count_append]; clear * - _c0 _c1; omega) q hremm,
          h8_disj rem1 (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [List.count_append]; clear * - _c0 _c1; omega) q hremm,
          h7_disj rem1 (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; simp only [List.count_append]; clear * - _c0 _c1; omega) q hremm,
          h6_p10 q (count_mem_of_le (fun w => by have _c0 := hp1_cnt w; clear * - _c0; omega) hremm)]
  · intro q hq
    simp only [List.mem_append, not_or] at hq
    have hq_sc : ∀ sub : List Wire, (∀ w, sub.count w ≤ sc1.count w) → q ∉ sub := fun sub hle hm =>
      hq.2 (count_mem_of_le hle hm)
    rw [h11_fr q (fun he => hq_sc [one] (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; clear * - _c0 _c1; omega) (by simp [he])),
        h10_fr q (hq_sc t0 (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; clear * - _c0 _c1; omega)),
        h9_fr q (hq_sc g1 (fun w => by have _c0 := hcnt w; clear * - _c0; omega)),
        h8_fr q (hq_sc t0 (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; clear * - _c0 _c1; omega)),
        h7_fr q (fun he => hq_sc [one] (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; clear * - _c0 _c1; omega) (by simp [he])),
        h6_fr q hq.1,
        h5_fr q (fun he => hq_sc [one] (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; clear * - _c0 _c1; omega) (by simp [he])),
        h4_fr q (hq_sc t0 (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; clear * - _c0 _c1; omega)),
        h3_fr q (hq_sc g1 (fun w => by have _c0 := hcnt w; clear * - _c0; omega)),
        h2_fr q (hq_sc t0 (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; clear * - _c0 _c1; omega)),
        h1_fr q (fun he => hq_sc [one] (fun w => by have _c0 := hcnt w; have _c1 := hp1_cnt w; clear * - _c0 _c1; omega) (by simp [he]))]

private theorem makeR2Opt_spec (y0r y2 t1 r2 sc2 : List Wire)
    (hnd : (y0r ++ y2 ++ t1 ++ r2 ++ sc2).Nodup)
    (hy0r : y0r.length = 63) (hy2 : y2.length = 64) (ht1 : t1.length = 65)
    (hr2 : r2.length = 130) (hsc : 389 ≤ sc2.length)
    (s0 : State) (m : List Bool)
    (hr2_0 : W4_Toom4_Sem.AllZero r2 s0.basis) (hsc_0 : W4_Toom4_Sem.AllZero sc2 s0.basis) :
    let out := run (makeR2Opt y0r y2 t1 r2 sc2) m s0
    let y0V := 2 * regValue y0r s0.basis + 1
    let y2V := regValue y2 s0.basis
    let t1V := regValue t1 s0.basis
    out.phase = s0.phase ∧
    regValue r2 out.basis =
      Int.natAbs (((y0V + y2V : Nat) : Int) - (t1V : Int)) *
      Int.natAbs (((y0V + y2V : Nat) : Int) - (t1V : Int)) ∧
    W4_Toom4_Sem.AllZero sc2 out.basis ∧
    ∀ q, q ∉ r2 ++ sc2 → out.basis q = s0.basis q := by
  unfold makeR2Opt; dsimp only
  set one := sc2.headD 0
  set r0 := sc2.tail
  set t0 := r0.take 65
  set s1l := r0.drop 65
  set gM1 := s1l.take 65
  set s2l := s1l.drop 65
  set sgnM1 := s2l.headD 0
  set pool2 := s2l.tail
  set y0 := one :: y0r
  set y0V := 2 * regValue y0r s0.basis + 1
  set y2V := regValue y2 s0.basis
  set t1V := regValue t1 s0.basis
  have hcnt : ∀ w, ([one] : List Wire).count w + t0.count w + gM1.count w + ([sgnM1] : List Wire).count w + pool2.count w = sc2.count w := by
    intro w
    have h0 := count_headD_tail sc2 (by omega) w
    have h1 := count_take_drop r0 65 w
    have h2 := count_take_drop s1l 65 w
    have h3 := count_headD_tail s2l (by simp [s2l, s1l, r0]; omega) w
    dsimp only [one, r0, t0, s1l, gM1, s2l, sgnM1, pool2] at h0 h1 h2 h3 ⊢; omega
  have ht0_l : t0.length = 65 := by simp [t0, r0]; omega
  have hgM1_l : gM1.length = 65 := by simp [gM1, s1l, r0]; omega
  have hp2_l : 257 ≤ pool2.length := by simp [pool2, s2l, s1l, r0]; omega
  have hy0_lt : y0V < 2 ^ 64 := by have := regValue_lt y0r s0.basis; rw [hy0r] at this; omega
  have hy2_lt : y2V < 2 ^ 64 := by simpa [hy2] using regValue_lt y2 s0.basis
  rcases hB2_eq : absDiffOop t0 t1 gM1 sgnM1 pool2 with ⟨eB2, dM1, p9⟩; dsimp only
  rcases hR2_eq : directSquareMake gM1 r2 false p9 with ⟨pR2, p11⟩; dsimp only
  rcases hC1_eq : uncomputeAbsDiffOop0T t0 t1 gM1 sgnM1 dM1 p11 with ⟨eC1, p12⟩; dsimp only
  obtain ⟨m_pre5, m7, hr⟩ := run_append2 _ _ m s0; rw [hr]; clear hr
  obtain ⟨m_pre4, m6, hr⟩ := run_append2 _ _ m_pre5 s0; rw [hr]; clear hr
  obtain ⟨m_pre3, m5, hr⟩ := run_append2 _ _ m_pre4 s0; rw [hr]; clear hr
  obtain ⟨m_pre2, m4, hr⟩ := run_append2 _ _ m_pre3 s0; rw [hr]; clear hr
  obtain ⟨m_pre1, m3, hr⟩ := run_append2 _ _ m_pre2 s0; rw [hr]; clear hr
  obtain ⟨m1, m2, hr⟩ := run_append2 _ _ m_pre1 s0; rw [hr]; clear hr
  -- Step 1: [.X one]
  obtain ⟨hp1, h1_one, h1_fr⟩ := run_X_single one m1 s0
  generalize run [.X one] m1 s0 = st1 at *
  have hst1_one : st1.basis one = true := by rw [h1_one, hsc_0 one (headD_mem_of_pos sc2 (by omega))]; rfl
  have h1_disj : ∀ (sub : List Wire), (∀ w, ([one] : List Wire).count w + sub.count w ≤ (y0r ++ y2 ++ t1 ++ r2 ++ sc2).count w) →
      ∀ q ∈ sub, st1.basis q = s0.basis q := fun sub hle q hq =>
    h1_fr q (fun he => W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd hle (by simp : one ∈ [one]) (he ▸ hq))
  have hst1_y0 : regValue y0 st1.basis = y0V := by
    rw [regValue_cons, hst1_one, regValue_congr y0r _ _ (h1_disj y0r (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega))]
    simp [b2n, y0V]; omega
  have hst1_y2 : regValue y2 st1.basis = y2V :=
    regValue_congr y2 _ _ (h1_disj y2 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega))
  have hst1_t1 : regValue t1 st1.basis = t1V :=
    regValue_congr t1 _ _ (h1_disj t1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega))
  -- Step 2: addOddOutOfPlace y0 y2 t0
  have hnd_t0 : (y0 ++ y2 ++ t0).Nodup :=
    nodup_of_count_le hnd (fun w => by have _c0 := hcnt w; simp only [y0, List.count_append, List.count_cons, List.count_nil] at _c0 ⊢; clear * - _c0; omega)
  have hst1_t00 : W4_Toom4_Sem.AllZero t0 st1.basis := fun q hq =>
    (h1_disj t0 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq).trans
      (hsc_0 q (count_mem_of_le (fun w => by have _c0 := hcnt w; clear * - _c0; omega) hq))
  rw [run_addOddOutOfPlace one y0r y2 t0 m2 st1 hst1_one]
  obtain ⟨hp2, h2_t0, h2_fr⟩ := addOutOfPlace_spec y0 y2 t0 hnd_t0 (by simp [y0, hy0r, ht0_l]) (by omega) st1 m2 hst1_t00
  generalize run (addOutOfPlace y0 y2 t0) m2 st1 = st2 at *
  have hst2_t0 : regValue t0 st2.basis = y0V + y2V := by
    rw [h2_t0, hst1_y0, hst1_y2, ht0_l, Nat.mod_eq_of_lt (by omega)]
  have h2_disj : ∀ (sub : List Wire), (∀ w, t0.count w + sub.count w ≤ (y0r ++ y2 ++ t1 ++ r2 ++ sc2).count w) →
      ∀ q ∈ sub, st2.basis q = st1.basis q := fun sub hle q hq =>
    h2_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hle w; clear * - _c0; omega) hq)
  have hst2_t1 : regValue t1 st2.basis = t1V :=
    (regValue_congr t1 _ _ (h2_disj t1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega))).trans hst1_t1
  -- Step 3: absDiffOop t0 t1 gM1 sgnM1 pool2
  have hnd_ad : (t0 ++ t1 ++ gM1 ++ [sgnM1] ++ pool2).Nodup :=
    nodup_of_count_le hnd (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)
  have hst2_gM10 : W4_Toom4_Sem.AllZero gM1 st2.basis := fun q hq =>
    ((h2_disj gM1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq).trans
      (h1_disj gM1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq)).trans
      (hsc_0 q (count_mem_of_le (fun w => by have _c0 := hcnt w; clear * - _c0; omega) hq))
  have hst2_sgn0 : st2.basis sgnM1 = false :=
    ((h2_disj [sgnM1] (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) sgnM1 (by simp)).trans
      (h1_disj [sgnM1] (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) sgnM1 (by simp))).trans
      (hsc_0 sgnM1 (count_mem_of_le (fun w => by have _c0 := hcnt w; clear * - _c0; omega) (by simp : sgnM1 ∈ [sgnM1])))
  have hst2_p20 : W4_Toom4_Sem.AllZero pool2 st2.basis := fun q hq =>
    ((h2_disj pool2 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq).trans
      (h1_disj pool2 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq)).trans
      (hsc_0 q (count_mem_of_le (fun w => by have _c0 := hcnt w; clear * - _c0; omega) hq))
  have hB2 := absDiffOop_spec t0 t1 gM1 sgnM1 pool2 hnd_ad (by omega) (by omega) (by omega)
    st2 m3 hst2_gM10 hst2_sgn0 hst2_p20
  rw [hB2_eq] at hB2; dsimp only at hB2
  obtain ⟨hp3, h3_gM1, h3_sgn, h3_dM1, hdM1_l, hp9_perm, h3_fr⟩ := hB2
  generalize run eB2 m3 st2 = st3 at *
  have h3_disj : ∀ (sub : List Wire), (∀ w, (gM1.count w + ([sgnM1] : List Wire).count w + dM1.count w) + sub.count w ≤ (y0r ++ y2 ++ t1 ++ r2 ++ sc2).count w) →
      ∀ q ∈ sub, st3.basis q = st2.basis q := fun sub hle q hq =>
    h3_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hle w; simp only [List.count_append] at _c0 ⊢; clear * - _c0; omega) hq)
  -- Step 4: directSquareMake gM1 r2 false p9
  have hnd_r2 : (gM1 ++ r2 ++ p9).Nodup :=
    nodup_of_count_le hnd (fun w => by have h1 := hcnt w; have h2 := hp9_perm.count_eq (a := w); simp only [List.count_append] at h1 h2 ⊢; omega)
  have hp9_ge : 3 * gM1.length - 3 ≤ p9.length := by
    have hl := hp9_perm.length_eq; rw [List.length_append, hdM1_l] at hl; omega
  have hst3_r20 : W4_Toom4_Sem.AllZero r2 st3.basis := fun q hq =>
    (((h3_disj r2 (fun w => by have _c0 := hcnt w; have _c1 := hp9_perm.count_eq (a := w); simp only [List.count_append] at _c0 _c1 ⊢; clear * - _c0 _c1; omega) q hq).trans
      (h2_disj r2 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq)).trans
      (h1_disj r2 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq)).trans (hr2_0 q hq)
  have hst3_p90 : W4_Toom4_Sem.AllZero p9 st3.basis := fun q hq =>
    (h3_disj p9 (fun w => by have _c0 := hcnt w; have _c1 := hp9_perm.count_eq (a := w); simp only [List.count_append] at _c0 _c1 ⊢; clear * - _c0 _c1; omega) q hq).trans
      (hst2_p20 q (hp9_perm.subset (List.mem_append_right _ hq)))
  have hR2 := directSquareMake_even_spec gM1 r2 p9 hnd_r2 (by omega) (by omega) hp9_ge st3 m4 hst3_r20 hst3_p90
  rw [hR2_eq] at hR2; dsimp only at hR2
  obtain ⟨hp4, h4_r2, hp11_perm, h4_fr⟩ := hR2
  generalize run pR2 m4 st3 = st4 at *
  have h4_disj : ∀ (sub : List Wire), (∀ w, r2.count w + sub.count w ≤ (y0r ++ y2 ++ t1 ++ r2 ++ sc2).count w) →
      ∀ q ∈ sub, st4.basis q = st3.basis q := fun sub hle q hq =>
    h4_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hle w; clear * - _c0; omega) hq)
  -- Step 5: uncomputeAbsDiffOop0T t0 t1 gM1 sgnM1 dM1 p11
  have hnd_uad : (t0 ++ t1 ++ gM1 ++ [sgnM1] ++ dM1 ++ p11).Nodup :=
    nodup_of_count_le hnd (fun w => by
      have h1 := hcnt w; have h2 := hp9_perm.count_eq (a := w); have h3 := hp11_perm.count_eq (a := w)
      simp only [List.count_append] at h1 h2 h3 ⊢; omega)
  have hs4_eq3 : ∀ (sub : List Wire), (∀ w, r2.count w + sub.count w ≤ (y0r ++ y2 ++ t1 ++ r2 ++ sc2).count w) →
      regValue sub st4.basis = regValue sub st3.basis := fun sub hle => regValue_congr sub _ _ (h4_disj sub hle)
  have hs3_t0 : regValue t0 st3.basis = regValue t0 st2.basis :=
    regValue_congr t0 _ _ (h3_disj t0 (fun w => by have _c0 := hcnt w; have _c1 := hp9_perm.count_eq (a := w); simp only [List.count_append] at _c0 _c1 ⊢; clear * - _c0 _c1; omega))
  have hs3_t1 : regValue t1 st3.basis = regValue t1 st2.basis :=
    regValue_congr t1 _ _ (h3_disj t1 (fun w => by have _c0 := hcnt w; have _c1 := hp9_perm.count_eq (a := w); simp only [List.count_append] at _c0 _c1 ⊢; clear * - _c0 _c1; omega))
  have hC1 := uncomputeAbsDiffOop0T_spec t0 t1 gM1 sgnM1 dM1 p11 hnd_uad (by omega) (by omega) (by omega) st4 m5
    (by rw [hs4_eq3 gM1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega),
            hs4_eq3 t0 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega),
            hs4_eq3 t1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega), hs3_t0, hs3_t1]; exact h3_gM1)
    (by rw [h4_disj [sgnM1] (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) sgnM1 (by simp),
            hs4_eq3 t0 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega),
            hs4_eq3 t1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega), hs3_t0, hs3_t1]; exact h3_sgn)
    (by rw [hs4_eq3 dM1 (fun w => by have _c0 := hcnt w; have _c1 := hp9_perm.count_eq (a := w); simp only [List.count_append] at _c0 _c1 ⊢; clear * - _c0 _c1; omega),
            hs4_eq3 t0 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega),
            hs4_eq3 t1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega), hs3_t0, hs3_t1, hdM1_l]; exact h3_dM1)
  rw [hC1_eq] at hC1; dsimp only at hC1
  obtain ⟨hp5, h5_gM10, h5_sgn0, h5_dM10, _, h5_fr⟩ := hC1
  generalize run eC1 m5 st4 = st5 at *
  have h5_disj : ∀ (sub : List Wire), (∀ w, (gM1.count w + ([sgnM1] : List Wire).count w + dM1.count w) + sub.count w ≤ (y0r ++ y2 ++ t1 ++ r2 ++ sc2).count w) →
      ∀ q ∈ sub, st5.basis q = st4.basis q := fun sub hle q hq =>
    h5_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hle w; simp only [List.count_append] at _c0 ⊢; clear * - _c0; omega) hq)
  -- Step 6: uncomputeAddOop0T y0 y2 t0
  have hst5_t0 : regValue t0 st5.basis = (regValue y0 st5.basis + regValue y2 st5.basis) % 2 ^ t0.length := by
    have hEq := fun (sub : List Wire) (hle : ∀ w, (r2.count w + gM1.count w + ([sgnM1] : List Wire).count w + pool2.count w) + sub.count w ≤ (y0r ++ y2 ++ t1 ++ r2 ++ sc2).count w) =>
      fun q hq => ((h5_disj sub (fun w => by have _c0 := hle w; have _c1 := hp9_perm.count_eq (a := w); simp only [List.count_append] at _c0 _c1 ⊢; clear * - _c0 _c1; omega) q hq).trans
        (h4_disj sub (fun w => by have _c0 := hle w; clear * - _c0; omega) q hq)).trans
        (h3_disj sub (fun w => by have _c0 := hle w; have _c1 := hp9_perm.count_eq (a := w); simp only [List.count_append] at _c0 _c1 ⊢; clear * - _c0 _c1; omega) q hq)
    rw [regValue_congr t0 _ _ (hEq t0 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)),
        regValue_congr y0 _ _ (hEq y0 (fun w => by have _c0 := hcnt w; simp only [y0, List.count_append, List.count_cons, List.count_nil] at _c0 ⊢; clear * - _c0; omega)),
        regValue_congr y2 _ _ (hEq y2 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)),
        regValue_congr y0 _ _ (h2_disj y0 (fun w => by have _c0 := hcnt w; simp only [y0, List.count_append, List.count_cons, List.count_nil] at _c0 ⊢; clear * - _c0; omega)),
        regValue_congr y2 _ _ (h2_disj y2 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega))]
    exact h2_t0
  obtain ⟨hp6, h6_t00, h6_fr⟩ := uncomputeAddOop0T_spec y0 y2 t0 hnd_t0 (by simp [y0, hy0r, ht0_l]) (by omega) st5 m6 hst5_t0
  generalize run (uncomputeAddOop0T y0 y2 t0) m6 st5 = st6 at *
  have h6_disj : ∀ (sub : List Wire), (∀ w, t0.count w + sub.count w ≤ (y0r ++ y2 ++ t1 ++ r2 ++ sc2).count w) →
      ∀ q ∈ sub, st6.basis q = st5.basis q := fun sub hle q hq =>
    h6_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hle w; clear * - _c0; omega) hq)
  -- Step 7: [.X one]
  obtain ⟨hp7, h7_one, h7_fr⟩ := run_X_single one m7 st6
  generalize run [.X one] m7 st6 = st7 at *
  have h7_disj : ∀ (sub : List Wire), (∀ w, ([one] : List Wire).count w + sub.count w ≤ (y0r ++ y2 ++ t1 ++ r2 ++ sc2).count w) →
      ∀ q ∈ sub, st7.basis q = st6.basis q := fun sub hle q hq =>
    h7_fr q (fun he => W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd hle (by simp : one ∈ [one]) (he ▸ hq))
  refine ⟨by rw [hp7, hp6, hp5, hp4, hp3, hp2, hp1], ?_, ?_, ?_⟩
  · have hr2_eq : ∀ q ∈ r2, st7.basis q = st4.basis q := fun q hq =>
      ((h7_disj r2 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq).trans
        (h6_disj r2 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq)).trans
        (h5_disj r2 (fun w => by have _c0 := hcnt w; have _c1 := hp9_perm.count_eq (a := w); simp only [List.count_append] at _c0 _c1 ⊢; clear * - _c0 _c1; omega) q hq)
    rw [regValue_congr r2 _ _ hr2_eq, h4_r2, h3_gM1, hst2_t0, hst2_t1]
    exact abs_diff_sq_identity (y0V + y2V) t1V
  · intro q hq
    have hqm : q ∈ [one] ++ t0 ++ gM1 ++ [sgnM1] ++ dM1 ++ p9 :=
      count_mem_of_le (fun w => by
        have h1 := hcnt w; have h2 := hp9_perm.count_eq (a := w); simp only [List.count_append] at h1 h2 ⊢; omega) hq
    simp only [List.mem_append, List.mem_singleton] at hqm
    rcases hqm with ((((rfl | ht0m) | hgM1m) | rfl) | hdM1m) | hp9m
    · rw [h7_one,
          h6_disj [one] (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) one (by simp),
          h5_disj [one] (fun w => by have _c0 := hcnt w; have _c1 := hp9_perm.count_eq (a := w); simp only [List.count_append] at _c0 _c1 ⊢; clear * - _c0 _c1; omega) one (by simp),
          h4_disj [one] (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) one (by simp),
          h3_disj [one] (fun w => by have _c0 := hcnt w; have _c1 := hp9_perm.count_eq (a := w); simp only [List.count_append] at _c0 _c1 ⊢; clear * - _c0 _c1; omega) one (by simp),
          h2_disj [one] (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) one (by simp),
          hst1_one]; rfl
    · rw [h7_disj t0 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q ht0m, h6_t00 q ht0m]
    · rw [h7_disj gM1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hgM1m,
          h6_disj gM1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hgM1m, h5_gM10 q hgM1m]
    · rw [h7_disj [sgnM1] (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) sgnM1 (by simp),
          h6_disj [sgnM1] (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) sgnM1 (by simp), h5_sgn0]
    · rw [h7_disj dM1 (fun w => by have _c0 := hcnt w; have _c1 := hp9_perm.count_eq (a := w); simp only [List.count_append] at _c0 _c1 ⊢; clear * - _c0 _c1; omega) q hdM1m,
          h6_disj dM1 (fun w => by have _c0 := hcnt w; have _c1 := hp9_perm.count_eq (a := w); simp only [List.count_append] at _c0 _c1 ⊢; clear * - _c0 _c1; omega) q hdM1m, h5_dM10 q hdM1m]
    · rw [h7_disj p9 (fun w => by have _c0 := hcnt w; have _c1 := hp9_perm.count_eq (a := w); simp only [List.count_append] at _c0 _c1 ⊢; clear * - _c0 _c1; omega) q hp9m,
          h6_disj p9 (fun w => by have _c0 := hcnt w; have _c1 := hp9_perm.count_eq (a := w); simp only [List.count_append] at _c0 _c1 ⊢; clear * - _c0 _c1; omega) q hp9m,
          h5_disj p9 (fun w => by have _c0 := hcnt w; have _c1 := hp9_perm.count_eq (a := w); simp only [List.count_append] at _c0 _c1 ⊢; clear * - _c0 _c1; omega) q hp9m,
          h4_disj p9 (fun w => by have _c0 := hcnt w; have _c1 := hp9_perm.count_eq (a := w); simp only [List.count_append] at _c0 _c1 ⊢; clear * - _c0 _c1; omega) q hp9m,
          hst3_p90 q hp9m]
  · intro q hq
    simp only [List.mem_append, not_or] at hq
    have hq_sc : ∀ sub : List Wire, (∀ w, sub.count w ≤ sc2.count w) → q ∉ sub := fun sub hle hm =>
      hq.2 (count_mem_of_le hle hm)
    have hq_ad : q ∉ gM1 ++ [sgnM1] ++ dM1 := hq_sc _ (fun w => by
      have := hcnt w; have := hp9_perm.count_eq (a := w); simp only [List.count_append] at *; omega)
    rw [h7_fr q (fun he => hq_sc [one] (fun w => by have _c0 := hcnt w; clear * - _c0; omega) (by simp [he])),
        h6_fr q (hq_sc t0 (fun w => by have _c0 := hcnt w; clear * - _c0; omega)),
        h5_fr q hq_ad, h4_fr q hq.1, h3_fr q hq_ad,
        h2_fr q (hq_sc t0 (fun w => by have _c0 := hcnt w; clear * - _c0; omega)),
        h1_fr q (fun he => hq_sc [one] (fun w => by have _c0 := hcnt w; clear * - _c0; omega) (by simp [he]))]

private theorem clearR2Opt_spec (y0r y2 t1 r2 sc2 : List Wire)
    (hnd : (y0r ++ y2 ++ t1 ++ r2 ++ sc2).Nodup)
    (hy0r : y0r.length = 63) (hy2 : y2.length = 64) (ht1 : t1.length = 65)
    (hr2 : r2.length = 130) (hsc : 389 ≤ sc2.length)
    (s0 : State) (m : List Bool)
    (hr2_v : regValue r2 s0.basis =
      Int.natAbs (((2 * regValue y0r s0.basis + 1 + regValue y2 s0.basis : Nat) : Int) - (regValue t1 s0.basis : Int)) *
      Int.natAbs (((2 * regValue y0r s0.basis + 1 + regValue y2 s0.basis : Nat) : Int) - (regValue t1 s0.basis : Int)))
    (hsc_0 : W4_Toom4_Sem.AllZero sc2 s0.basis) :
    let out := run (clearR2Opt y0r y2 t1 r2 sc2) m s0
    out.phase = s0.phase ∧
    W4_Toom4_Sem.AllZero r2 out.basis ∧
    W4_Toom4_Sem.AllZero sc2 out.basis ∧
    ∀ q, q ∉ r2 ++ sc2 → out.basis q = s0.basis q := by
  unfold clearR2Opt; dsimp only
  set one := sc2.headD 0
  set r0 := sc2.tail
  set t0 := r0.take 65
  set s1l := r0.drop 65
  set gM1 := s1l.take 65
  set s2l := s1l.drop 65
  set sgnM1 := s2l.headD 0
  set pool2 := s2l.tail
  set y0 := one :: y0r
  set y0V := 2 * regValue y0r s0.basis + 1
  set y2V := regValue y2 s0.basis
  set t1V := regValue t1 s0.basis
  have hcnt : ∀ w, ([one] : List Wire).count w + t0.count w + gM1.count w + ([sgnM1] : List Wire).count w + pool2.count w = sc2.count w := by
    intro w
    have h0 := count_headD_tail sc2 (by omega) w
    have h1 := count_take_drop r0 65 w
    have h2 := count_take_drop s1l 65 w
    have h3 := count_headD_tail s2l (by simp [s2l, s1l, r0]; omega) w
    dsimp only [one, r0, t0, s1l, gM1, s2l, sgnM1, pool2] at h0 h1 h2 h3 ⊢; omega
  have ht0_l : t0.length = 65 := by simp [t0, r0]; omega
  have hgM1_l : gM1.length = 65 := by simp [gM1, s1l, r0]; omega
  have hp2_l : 257 ≤ pool2.length := by simp [pool2, s2l, s1l, r0]; omega
  have hy0_lt : y0V < 2 ^ 64 := by have := regValue_lt y0r s0.basis; rw [hy0r] at this; omega
  have hy2_lt : y2V < 2 ^ 64 := by simpa [hy2] using regValue_lt y2 s0.basis
  rcases h6b_eq : absDiffOop t0 t1 gM1 sgnM1 pool2 with ⟨e6b, dM1, p9⟩; dsimp only
  rcases hR2_eq : directSquareClear gM1 r2 false p9 with ⟨pR2, p11⟩; dsimp only
  rcases h7a_eq : uncomputeAbsDiffOop0T t0 t1 gM1 sgnM1 dM1 p11 with ⟨e7a, p12⟩; dsimp only
  obtain ⟨m_pre5, m7, hr⟩ := run_append2 _ _ m s0; rw [hr]; clear hr
  obtain ⟨m_pre4, m6, hr⟩ := run_append2 _ _ m_pre5 s0; rw [hr]; clear hr
  obtain ⟨m_pre3, m5, hr⟩ := run_append2 _ _ m_pre4 s0; rw [hr]; clear hr
  obtain ⟨m_pre2, m4, hr⟩ := run_append2 _ _ m_pre3 s0; rw [hr]; clear hr
  obtain ⟨m_pre1, m3, hr⟩ := run_append2 _ _ m_pre2 s0; rw [hr]; clear hr
  obtain ⟨m1, m2, hr⟩ := run_append2 _ _ m_pre1 s0; rw [hr]; clear hr
  -- Step 1: [.X one]
  obtain ⟨hp1, h1_one, h1_fr⟩ := run_X_single one m1 s0
  generalize run [.X one] m1 s0 = st1 at *
  have hst1_one : st1.basis one = true := by rw [h1_one, hsc_0 one (headD_mem_of_pos sc2 (by omega))]; rfl
  have h1_disj : ∀ (sub : List Wire), (∀ w, ([one] : List Wire).count w + sub.count w ≤ (y0r ++ y2 ++ t1 ++ r2 ++ sc2).count w) →
      ∀ q ∈ sub, st1.basis q = s0.basis q := fun sub hle q hq =>
    h1_fr q (fun he => W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd hle (by simp : one ∈ [one]) (he ▸ hq))
  have hst1_y0 : regValue y0 st1.basis = y0V := by
    rw [regValue_cons, hst1_one, regValue_congr y0r _ _ (h1_disj y0r (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega))]
    simp [b2n, y0V]; omega
  have hst1_y2 : regValue y2 st1.basis = y2V :=
    regValue_congr y2 _ _ (h1_disj y2 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega))
  have hst1_t1 : regValue t1 st1.basis = t1V :=
    regValue_congr t1 _ _ (h1_disj t1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega))
  -- Step 2: addOddOutOfPlace y0 y2 t0
  have hnd_t0 : (y0 ++ y2 ++ t0).Nodup :=
    nodup_of_count_le hnd (fun w => by have _c0 := hcnt w; simp only [y0, List.count_append, List.count_cons, List.count_nil] at _c0 ⊢; clear * - _c0; omega)
  have hst1_t00 : W4_Toom4_Sem.AllZero t0 st1.basis := fun q hq =>
    (h1_disj t0 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq).trans
      (hsc_0 q (count_mem_of_le (fun w => by have _c0 := hcnt w; clear * - _c0; omega) hq))
  rw [run_addOddOutOfPlace one y0r y2 t0 m2 st1 hst1_one]
  obtain ⟨hp2, h2_t0, h2_fr⟩ := addOutOfPlace_spec y0 y2 t0 hnd_t0 (by simp [y0, hy0r, ht0_l]) (by omega) st1 m2 hst1_t00
  generalize run (addOutOfPlace y0 y2 t0) m2 st1 = st2 at *
  have hst2_t0 : regValue t0 st2.basis = y0V + y2V := by
    rw [h2_t0, hst1_y0, hst1_y2, ht0_l, Nat.mod_eq_of_lt (by omega)]
  have h2_disj : ∀ (sub : List Wire), (∀ w, t0.count w + sub.count w ≤ (y0r ++ y2 ++ t1 ++ r2 ++ sc2).count w) →
      ∀ q ∈ sub, st2.basis q = st1.basis q := fun sub hle q hq =>
    h2_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hle w; clear * - _c0; omega) hq)
  have hst2_t1 : regValue t1 st2.basis = t1V :=
    (regValue_congr t1 _ _ (h2_disj t1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega))).trans hst1_t1
  -- Step 3: absDiffOop t0 t1 gM1 sgnM1 pool2
  have hnd_ad : (t0 ++ t1 ++ gM1 ++ [sgnM1] ++ pool2).Nodup :=
    nodup_of_count_le hnd (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)
  have hst2_gM10 : W4_Toom4_Sem.AllZero gM1 st2.basis := fun q hq =>
    ((h2_disj gM1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq).trans
      (h1_disj gM1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq)).trans
      (hsc_0 q (count_mem_of_le (fun w => by have _c0 := hcnt w; clear * - _c0; omega) hq))
  have hst2_sgn0 : st2.basis sgnM1 = false :=
    ((h2_disj [sgnM1] (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) sgnM1 (by simp)).trans
      (h1_disj [sgnM1] (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) sgnM1 (by simp))).trans
      (hsc_0 sgnM1 (count_mem_of_le (fun w => by have _c0 := hcnt w; clear * - _c0; omega) (by simp : sgnM1 ∈ [sgnM1])))
  have hst2_p20 : W4_Toom4_Sem.AllZero pool2 st2.basis := fun q hq =>
    ((h2_disj pool2 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq).trans
      (h1_disj pool2 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq)).trans
      (hsc_0 q (count_mem_of_le (fun w => by have _c0 := hcnt w; clear * - _c0; omega) hq))
  have h6b := absDiffOop_spec t0 t1 gM1 sgnM1 pool2 hnd_ad (by omega) (by omega) (by omega)
    st2 m3 hst2_gM10 hst2_sgn0 hst2_p20
  rw [h6b_eq] at h6b; dsimp only at h6b
  obtain ⟨hp3, h3_gM1, h3_sgn, h3_dM1, hdM1_l, hp9_perm, h3_fr⟩ := h6b
  generalize run e6b m3 st2 = st3 at *
  have h3_disj : ∀ (sub : List Wire), (∀ w, (gM1.count w + ([sgnM1] : List Wire).count w + dM1.count w) + sub.count w ≤ (y0r ++ y2 ++ t1 ++ r2 ++ sc2).count w) →
      ∀ q ∈ sub, st3.basis q = st2.basis q := fun sub hle q hq =>
    h3_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hle w; simp only [List.count_append] at _c0 ⊢; clear * - _c0; omega) hq)
  -- Step 4: directSquareClear gM1 r2 false p9
  have hnd_r2 : (gM1 ++ r2 ++ p9).Nodup :=
    nodup_of_count_le hnd (fun w => by have h1 := hcnt w; have h2 := hp9_perm.count_eq (a := w); simp only [List.count_append] at h1 h2 ⊢; omega)
  have hp9_ge : 3 * gM1.length - 3 ≤ p9.length := by
    have hl := hp9_perm.length_eq; rw [List.length_append, hdM1_l] at hl; omega
  have hst3_r2v : regValue r2 st3.basis = regValue gM1 st3.basis ^ 2 := by
    rw [regValue_congr r2 _ _ (fun q hq =>
      ((h3_disj r2 (fun w => by have _c0 := hcnt w; have _c1 := hp9_perm.count_eq (a := w); simp only [List.count_append] at _c0 _c1 ⊢; clear * - _c0 _c1; omega) q hq).trans
        (h2_disj r2 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq)).trans
        (h1_disj r2 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq)),
      h3_gM1, hst2_t0, hst2_t1, abs_diff_sq_identity (y0V + y2V) t1V]
    exact hr2_v
  have hst3_p90 : W4_Toom4_Sem.AllZero p9 st3.basis := fun q hq =>
    (h3_disj p9 (fun w => by have _c0 := hcnt w; have _c1 := hp9_perm.count_eq (a := w); simp only [List.count_append] at _c0 _c1 ⊢; clear * - _c0 _c1; omega) q hq).trans
      (hst2_p20 q (hp9_perm.subset (List.mem_append_right _ hq)))
  have hR2 := directSquareClear_even_spec gM1 r2 p9 hnd_r2 (by omega) (by omega) hp9_ge st3 m4 hst3_r2v hst3_p90
  rw [hR2_eq] at hR2; dsimp only at hR2
  obtain ⟨hp4, h4_r20, hp11_perm, h4_fr⟩ := hR2
  generalize run pR2 m4 st3 = st4 at *
  have h4_disj : ∀ (sub : List Wire), (∀ w, r2.count w + sub.count w ≤ (y0r ++ y2 ++ t1 ++ r2 ++ sc2).count w) →
      ∀ q ∈ sub, st4.basis q = st3.basis q := fun sub hle q hq =>
    h4_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hle w; clear * - _c0; omega) hq)
  -- Step 5: uncomputeAbsDiffOop0T t0 t1 gM1 sgnM1 dM1 p11
  have hnd_uad : (t0 ++ t1 ++ gM1 ++ [sgnM1] ++ dM1 ++ p11).Nodup :=
    nodup_of_count_le hnd (fun w => by
      have h1 := hcnt w; have h2 := hp9_perm.count_eq (a := w); have h3 := hp11_perm.count_eq (a := w)
      simp only [List.count_append] at h1 h2 h3 ⊢; omega)
  have hs4_eq3 : ∀ (sub : List Wire), (∀ w, r2.count w + sub.count w ≤ (y0r ++ y2 ++ t1 ++ r2 ++ sc2).count w) →
      regValue sub st4.basis = regValue sub st3.basis := fun sub hle => regValue_congr sub _ _ (h4_disj sub hle)
  have hs3_t0 : regValue t0 st3.basis = regValue t0 st2.basis :=
    regValue_congr t0 _ _ (h3_disj t0 (fun w => by have _c0 := hcnt w; have _c1 := hp9_perm.count_eq (a := w); simp only [List.count_append] at _c0 _c1 ⊢; clear * - _c0 _c1; omega))
  have hs3_t1 : regValue t1 st3.basis = regValue t1 st2.basis :=
    regValue_congr t1 _ _ (h3_disj t1 (fun w => by have _c0 := hcnt w; have _c1 := hp9_perm.count_eq (a := w); simp only [List.count_append] at _c0 _c1 ⊢; clear * - _c0 _c1; omega))
  have h7a := uncomputeAbsDiffOop0T_spec t0 t1 gM1 sgnM1 dM1 p11 hnd_uad (by omega) (by omega) (by omega) st4 m5
    (by rw [hs4_eq3 gM1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega),
            hs4_eq3 t0 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega),
            hs4_eq3 t1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega), hs3_t0, hs3_t1]; exact h3_gM1)
    (by rw [h4_disj [sgnM1] (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) sgnM1 (by simp),
            hs4_eq3 t0 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega),
            hs4_eq3 t1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega), hs3_t0, hs3_t1]; exact h3_sgn)
    (by rw [hs4_eq3 dM1 (fun w => by have _c0 := hcnt w; have _c1 := hp9_perm.count_eq (a := w); simp only [List.count_append] at _c0 _c1 ⊢; clear * - _c0 _c1; omega),
            hs4_eq3 t0 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega),
            hs4_eq3 t1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega), hs3_t0, hs3_t1, hdM1_l]; exact h3_dM1)
  rw [h7a_eq] at h7a; dsimp only at h7a
  obtain ⟨hp5, h5_gM10, h5_sgn0, h5_dM10, _, h5_fr⟩ := h7a
  generalize run e7a m5 st4 = st5 at *
  have h5_disj : ∀ (sub : List Wire), (∀ w, (gM1.count w + ([sgnM1] : List Wire).count w + dM1.count w) + sub.count w ≤ (y0r ++ y2 ++ t1 ++ r2 ++ sc2).count w) →
      ∀ q ∈ sub, st5.basis q = st4.basis q := fun sub hle q hq =>
    h5_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hle w; simp only [List.count_append] at _c0 ⊢; clear * - _c0; omega) hq)
  -- Step 6: uncomputeAddOop0T y0 y2 t0
  have hst5_t0 : regValue t0 st5.basis = (regValue y0 st5.basis + regValue y2 st5.basis) % 2 ^ t0.length := by
    have hEq := fun (sub : List Wire) (hle : ∀ w, (r2.count w + gM1.count w + ([sgnM1] : List Wire).count w + pool2.count w) + sub.count w ≤ (y0r ++ y2 ++ t1 ++ r2 ++ sc2).count w) =>
      fun q hq => ((h5_disj sub (fun w => by have _c0 := hle w; have _c1 := hp9_perm.count_eq (a := w); simp only [List.count_append] at _c0 _c1 ⊢; clear * - _c0 _c1; omega) q hq).trans
        (h4_disj sub (fun w => by have _c0 := hle w; clear * - _c0; omega) q hq)).trans
        (h3_disj sub (fun w => by have _c0 := hle w; have _c1 := hp9_perm.count_eq (a := w); simp only [List.count_append] at _c0 _c1 ⊢; clear * - _c0 _c1; omega) q hq)
    rw [regValue_congr t0 _ _ (hEq t0 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)),
        regValue_congr y0 _ _ (hEq y0 (fun w => by have _c0 := hcnt w; simp only [y0, List.count_append, List.count_cons, List.count_nil] at _c0 ⊢; clear * - _c0; omega)),
        regValue_congr y2 _ _ (hEq y2 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)),
        regValue_congr y0 _ _ (h2_disj y0 (fun w => by have _c0 := hcnt w; simp only [y0, List.count_append, List.count_cons, List.count_nil] at _c0 ⊢; clear * - _c0; omega)),
        regValue_congr y2 _ _ (h2_disj y2 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega))]
    exact h2_t0
  obtain ⟨hp6, h6_t00, h6_fr⟩ := uncomputeAddOop0T_spec y0 y2 t0 hnd_t0 (by simp [y0, hy0r, ht0_l]) (by omega) st5 m6 hst5_t0
  generalize run (uncomputeAddOop0T y0 y2 t0) m6 st5 = st6 at *
  have h6_disj : ∀ (sub : List Wire), (∀ w, t0.count w + sub.count w ≤ (y0r ++ y2 ++ t1 ++ r2 ++ sc2).count w) →
      ∀ q ∈ sub, st6.basis q = st5.basis q := fun sub hle q hq =>
    h6_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hle w; clear * - _c0; omega) hq)
  -- Step 7: [.X one]
  obtain ⟨hp7, h7_one, h7_fr⟩ := run_X_single one m7 st6
  generalize run [.X one] m7 st6 = st7 at *
  have h7_disj : ∀ (sub : List Wire), (∀ w, ([one] : List Wire).count w + sub.count w ≤ (y0r ++ y2 ++ t1 ++ r2 ++ sc2).count w) →
      ∀ q ∈ sub, st7.basis q = st6.basis q := fun sub hle q hq =>
    h7_fr q (fun he => W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd hle (by simp : one ∈ [one]) (he ▸ hq))
  refine ⟨by rw [hp7, hp6, hp5, hp4, hp3, hp2, hp1], ?_, ?_, ?_⟩
  · intro q hq
    rw [h7_disj r2 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq,
        h6_disj r2 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq,
        h5_disj r2 (fun w => by have _c0 := hcnt w; have _c1 := hp9_perm.count_eq (a := w); simp only [List.count_append] at _c0 _c1 ⊢; clear * - _c0 _c1; omega) q hq,
        h4_r20 q hq]
  · intro q hq
    have hqm : q ∈ [one] ++ t0 ++ gM1 ++ [sgnM1] ++ dM1 ++ p9 :=
      count_mem_of_le (fun w => by
        have h1 := hcnt w; have h2 := hp9_perm.count_eq (a := w); simp only [List.count_append] at h1 h2 ⊢; omega) hq
    simp only [List.mem_append, List.mem_singleton] at hqm
    rcases hqm with ((((rfl | ht0m) | hgM1m) | rfl) | hdM1m) | hp9m
    · rw [h7_one,
          h6_disj [one] (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) one (by simp),
          h5_disj [one] (fun w => by have _c0 := hcnt w; have _c1 := hp9_perm.count_eq (a := w); simp only [List.count_append] at _c0 _c1 ⊢; clear * - _c0 _c1; omega) one (by simp),
          h4_disj [one] (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) one (by simp),
          h3_disj [one] (fun w => by have _c0 := hcnt w; have _c1 := hp9_perm.count_eq (a := w); simp only [List.count_append] at _c0 _c1 ⊢; clear * - _c0 _c1; omega) one (by simp),
          h2_disj [one] (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) one (by simp),
          hst1_one]; rfl
    · rw [h7_disj t0 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q ht0m, h6_t00 q ht0m]
    · rw [h7_disj gM1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hgM1m,
          h6_disj gM1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hgM1m, h5_gM10 q hgM1m]
    · rw [h7_disj [sgnM1] (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) sgnM1 (by simp),
          h6_disj [sgnM1] (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) sgnM1 (by simp), h5_sgn0]
    · rw [h7_disj dM1 (fun w => by have _c0 := hcnt w; have _c1 := hp9_perm.count_eq (a := w); simp only [List.count_append] at _c0 _c1 ⊢; clear * - _c0 _c1; omega) q hdM1m,
          h6_disj dM1 (fun w => by have _c0 := hcnt w; have _c1 := hp9_perm.count_eq (a := w); simp only [List.count_append] at _c0 _c1 ⊢; clear * - _c0 _c1; omega) q hdM1m, h5_dM10 q hdM1m]
    · rw [h7_disj p9 (fun w => by have _c0 := hcnt w; have _c1 := hp9_perm.count_eq (a := w); simp only [List.count_append] at _c0 _c1 ⊢; clear * - _c0 _c1; omega) q hp9m,
          h6_disj p9 (fun w => by have _c0 := hcnt w; have _c1 := hp9_perm.count_eq (a := w); simp only [List.count_append] at _c0 _c1 ⊢; clear * - _c0 _c1; omega) q hp9m,
          h5_disj p9 (fun w => by have _c0 := hcnt w; have _c1 := hp9_perm.count_eq (a := w); simp only [List.count_append] at _c0 _c1 ⊢; clear * - _c0 _c1; omega) q hp9m,
          h4_disj p9 (fun w => by have _c0 := hcnt w; have _c1 := hp9_perm.count_eq (a := w); simp only [List.count_append] at _c0 _c1 ⊢; clear * - _c0 _c1; omega) q hp9m,
          hst3_p90 q hp9m]
  · intro q hq
    simp only [List.mem_append, not_or] at hq
    have hq_sc : ∀ sub : List Wire, (∀ w, sub.count w ≤ sc2.count w) → q ∉ sub := fun sub hle hm =>
      hq.2 (count_mem_of_le hle hm)
    have hq_ad : q ∉ gM1 ++ [sgnM1] ++ dM1 := hq_sc _ (fun w => by
      have := hcnt w; have := hp9_perm.count_eq (a := w); simp only [List.count_append] at *; omega)
    rw [h7_fr q (fun he => hq_sc [one] (fun w => by have _c0 := hcnt w; clear * - _c0; omega) (by simp [he])),
        h6_fr q (hq_sc t0 (fun w => by have _c0 := hcnt w; clear * - _c0; omega)),
        h5_fr q hq_ad, h4_fr q hq.1, h3_fr q hq_ad,
        h2_fr q (hq_sc t0 (fun w => by have _c0 := hcnt w; clear * - _c0; omega)),
        h1_fr q (fun he => hq_sc [one] (fun w => by have _c0 := hcnt w; clear * - _c0; omega) (by simp [he]))]

private theorem makeR162Opt_spec (y0r y1 y2 y3 r1 r2 r6Hi sc162 : List Wire)
    (hnd : (y0r ++ y1 ++ y2 ++ y3 ++ r1 ++ r2 ++ r6Hi ++ sc162).Nodup)
    (hy0r : y0r.length = 63) (hy1 : y1.length = 64) (hy2 : y2.length = 64) (hy3 : y3.length = 64)
    (hr1 : r1.length = 132) (hr2 : r2.length = 130) (hr6 : r6Hi.length = 126)
    (hsc : 470 ≤ sc162.length)
    (s0 : State) (m : List Bool)
    (hr1_0 : W4_Toom4_Sem.AllZero r1 s0.basis) (hr2_0 : W4_Toom4_Sem.AllZero r2 s0.basis)
    (hr6_0 : W4_Toom4_Sem.AllZero r6Hi s0.basis) (hsc_0 : W4_Toom4_Sem.AllZero sc162 s0.basis) :
    let out := run (makeR162Opt y0r y1 y2 y3 r1 r2 r6Hi sc162) m s0
    let y0V := 2 * regValue y0r s0.basis + 1
    let y1V := regValue y1 s0.basis
    let y2V := regValue y2 s0.basis
    let y3V := regValue y3 s0.basis
    out.phase = s0.phase ∧
    regValue r1 out.basis = (y0V + y1V + y2V + y3V) * (y0V + y1V + y2V + y3V) ∧
    regValue r2 out.basis =
      Int.natAbs (((y0V + y2V : Nat) : Int) - ((y1V + y3V : Nat) : Int)) *
      Int.natAbs (((y0V + y2V : Nat) : Int) - ((y1V + y3V : Nat) : Int)) ∧
    regValue r6Hi out.basis = (y3V * y3V) / 4 ∧
    W4_Toom4_Sem.AllZero sc162 out.basis ∧
    ∀ q, q ∉ r1 ++ r2 ++ r6Hi ++ sc162 → out.basis q = s0.basis q := by
  unfold makeR162Opt; dsimp only
  set t1 := sc162.take 65
  set rem := sc162.drop 65
  set y0V := 2 * regValue y0r s0.basis + 1
  set y1V := regValue y1 s0.basis
  set y2V := regValue y2 s0.basis
  set y3V := regValue y3 s0.basis
  have ht1_l : t1.length = 65 := by simp [t1]; omega
  have hrem_l : 405 ≤ rem.length := by simp [rem]; omega
  have hcnt : ∀ w, t1.count w + rem.count w = sc162.count w := fun w => count_take_drop sc162 65 w
  have hy1_lt : y1V < 2 ^ 64 := by simpa [hy1] using regValue_lt y1 s0.basis
  have hy3_lt : y3V < 2 ^ 64 := by simpa [hy3] using regValue_lt y3 s0.basis
  obtain ⟨m_pre3, m5, hr⟩ := run_append2 _ _ m s0; rw [hr]; clear hr
  obtain ⟨m_pre2, m4, hr⟩ := run_append2 _ _ m_pre3 s0; rw [hr]; clear hr
  obtain ⟨m_pre1, m3, hr⟩ := run_append2 _ _ m_pre2 s0; rw [hr]; clear hr
  obtain ⟨m1, m2, hr⟩ := run_append2 _ _ m_pre1 s0; rw [hr]; clear hr
  -- Step 1: addOutOfPlace y1 y3 t1
  have hnd_t1 : (y1 ++ y3 ++ t1).Nodup :=
    nodup_of_count_le hnd (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)
  have hs0_t10 : W4_Toom4_Sem.AllZero t1 s0.basis :=
    allZero_of_count_le (fun w => by have _c0 := hcnt w; clear * - _c0; omega) hsc_0
  obtain ⟨hp1, h1_t1, h1_fr⟩ := addOutOfPlace_spec y1 y3 t1 hnd_t1 (by omega) (by omega) s0 m1 hs0_t10
  generalize run (addOutOfPlace y1 y3 t1) m1 s0 = st1 at *
  have hst1_t1 : regValue t1 st1.basis = y1V + y3V := by
    rw [h1_t1, ht1_l, Nat.mod_eq_of_lt (by omega)]
  have h1_disj : ∀ (sub : List Wire), (∀ w, t1.count w + sub.count w ≤ (y0r ++ y1 ++ y2 ++ y3 ++ r1 ++ r2 ++ r6Hi ++ sc162).count w) →
      ∀ q ∈ sub, st1.basis q = s0.basis q := fun sub hle q hq =>
    h1_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hle w; clear * - _c0; omega) hq)
  -- Step 2: makeR1Opt y0r y2 t1 r1 (r2 ++ r6Hi ++ rem)
  have hnd_r1 : (y0r ++ y2 ++ t1 ++ r1 ++ (r2 ++ r6Hi ++ rem)).Nodup :=
    nodup_of_count_le hnd (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)
  have hst1_r10 : W4_Toom4_Sem.AllZero r1 st1.basis := fun q hq =>
    (h1_disj r1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq).trans (hr1_0 q hq)
  have hst1_sc10 : W4_Toom4_Sem.AllZero (r2 ++ r6Hi ++ rem) st1.basis := fun q hq => by
    rw [h1_disj (r2 ++ r6Hi ++ rem) (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq]
    simp only [List.mem_append] at hq
    rcases hq with (h | h) | h
    · exact hr2_0 q h
    · exact hr6_0 q h
    · exact hsc_0 q (count_mem_of_le (fun w => by have _c0 := hcnt w; clear * - _c0; omega) h)
  obtain ⟨hp2, h2_r1, h2_sc10, h2_fr⟩ := makeR1Opt_spec y0r y2 t1 r1 (r2 ++ r6Hi ++ rem) hnd_r1 hy0r hy2 ht1_l hr1
    (by simp only [List.length_append, hr2, hr6]; omega) st1 m2 hst1_r10 hst1_sc10
  generalize run (makeR1Opt y0r y2 t1 r1 (r2 ++ r6Hi ++ rem)) m2 st1 = st2 at *
  have h2_disj : ∀ (sub : List Wire), (∀ w, (r1.count w + r2.count w + r6Hi.count w + rem.count w) + sub.count w ≤ (y0r ++ y1 ++ y2 ++ y3 ++ r1 ++ r2 ++ r6Hi ++ sc162).count w) →
      ∀ q ∈ sub, st2.basis q = st1.basis q := fun sub hle q hq =>
    h2_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hle w; simp only [List.count_append] at _c0 ⊢; clear * - _c0; omega) hq)
  -- Step 3: makeR6Opt y3 r6Hi (r2 ++ rem)
  have hnd_r6 : (y3 ++ r6Hi ++ (r2 ++ rem)).Nodup :=
    nodup_of_count_le hnd (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)
  obtain ⟨hp3, h3_r6, h3_sc60, h3_fr⟩ := makeR6Opt_spec y3 r6Hi (r2 ++ rem) hnd_r6 hy3 hr6
    (by simp only [List.length_append, hr2]; omega) st2 m3
    (allZero_of_count_le (fun w => by simp only [List.count_append]; clear * -; omega) h2_sc10)
    (allZero_of_count_le (fun w => by simp only [List.count_append]; clear * -; omega) h2_sc10)
  generalize run (makeR6Opt y3 r6Hi (r2 ++ rem)) m3 st2 = st3 at *
  have h3_disj : ∀ (sub : List Wire), (∀ w, (r6Hi.count w + r2.count w + rem.count w) + sub.count w ≤ (y0r ++ y1 ++ y2 ++ y3 ++ r1 ++ r2 ++ r6Hi ++ sc162).count w) →
      ∀ q ∈ sub, st3.basis q = st2.basis q := fun sub hle q hq =>
    h3_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hle w; simp only [List.count_append] at _c0 ⊢; clear * - _c0; omega) hq)
  -- Step 4: makeR2Opt y0r y2 t1 r2 rem
  have hnd_r2 : (y0r ++ y2 ++ t1 ++ r2 ++ rem).Nodup :=
    nodup_of_count_le hnd (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)
  obtain ⟨hp4, h4_r2, h4_rem0, h4_fr⟩ := makeR2Opt_spec y0r y2 t1 r2 rem hnd_r2 hy0r hy2 ht1_l hr2 (by omega) st3 m4
    (allZero_of_count_le (fun w => by simp only [List.count_append]; clear * -; omega) h3_sc60)
    (allZero_of_count_le (fun w => by simp only [List.count_append]; clear * -; omega) h3_sc60)
  generalize run (makeR2Opt y0r y2 t1 r2 rem) m4 st3 = st4 at *
  have h4_disj : ∀ (sub : List Wire), (∀ w, (r2.count w + rem.count w) + sub.count w ≤ (y0r ++ y1 ++ y2 ++ y3 ++ r1 ++ r2 ++ r6Hi ++ sc162).count w) →
      ∀ q ∈ sub, st4.basis q = st3.basis q := fun sub hle q hq =>
    h4_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hle w; simp only [List.count_append] at _c0 ⊢; clear * - _c0; omega) hq)
  -- Step 5: uncomputeAddOop0T y1 y3 t1
  have h4to1 : ∀ (sub : List Wire), (∀ w, (r1.count w + r2.count w + r6Hi.count w + rem.count w) + sub.count w ≤ (y0r ++ y1 ++ y2 ++ y3 ++ r1 ++ r2 ++ r6Hi ++ sc162).count w) →
      ∀ q ∈ sub, st4.basis q = st1.basis q := fun sub hle q hq =>
    ((h4_disj sub (fun w => by have _c0 := hle w; clear * - _c0; omega) q hq).trans
      (h3_disj sub (fun w => by have _c0 := hle w; clear * - _c0; omega) q hq)).trans
      (h2_disj sub (fun w => by have _c0 := hle w; clear * - _c0; omega) q hq)
  have hst4_t1 : regValue t1 st4.basis = (regValue y1 st4.basis + regValue y3 st4.basis) % 2 ^ t1.length := by
    rw [regValue_congr t1 _ _ (h4to1 t1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)),
        regValue_congr y1 _ _ (fun q hq => (h4to1 y1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq).trans
          (h1_disj y1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq)),
        regValue_congr y3 _ _ (fun q hq => (h4to1 y3 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq).trans
          (h1_disj y3 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq))]
    exact h1_t1
  obtain ⟨hp5, h5_t10, h5_fr⟩ := uncomputeAddOop0T_spec y1 y3 t1 hnd_t1 (by omega) (by omega) st4 m5 hst4_t1
  generalize run (uncomputeAddOop0T y1 y3 t1) m5 st4 = st5 at *
  have h5_disj : ∀ (sub : List Wire), (∀ w, t1.count w + sub.count w ≤ (y0r ++ y1 ++ y2 ++ y3 ++ r1 ++ r2 ++ r6Hi ++ sc162).count w) →
      ∀ q ∈ sub, st5.basis q = st4.basis q := fun sub hle q hq =>
    h5_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hle w; clear * - _c0; omega) hq)
  -- Limb congruences
  have hy0r_st1 : regValue y0r st1.basis = regValue y0r s0.basis :=
    regValue_congr y0r _ _ (h1_disj y0r (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega))
  have hy2_st1 : regValue y2 st1.basis = y2V :=
    regValue_congr y2 _ _ (h1_disj y2 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega))
  have hy3_st2 : regValue y3 st2.basis = y3V :=
    regValue_congr y3 _ _ (fun q hq =>
      (h2_disj y3 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq).trans
      (h1_disj y3 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq))
  have hy0r_st3 : regValue y0r st3.basis = regValue y0r s0.basis :=
    (regValue_congr y0r _ _ (fun q hq =>
      (h3_disj y0r (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq).trans
      (h2_disj y0r (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq))).trans hy0r_st1
  have hy2_st3 : regValue y2 st3.basis = y2V :=
    (regValue_congr y2 _ _ (fun q hq =>
      (h3_disj y2 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq).trans
      (h2_disj y2 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq))).trans hy2_st1
  have ht1_st3 : regValue t1 st3.basis = y1V + y3V :=
    (regValue_congr t1 _ _ (fun q hq =>
      (h3_disj t1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq).trans
      (h2_disj t1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq))).trans hst1_t1
  refine ⟨by rw [hp5, hp4, hp3, hp2, hp1], ?_, ?_, ?_, ?_, ?_⟩
  · have hr1_eq : ∀ q ∈ r1, st5.basis q = st2.basis q := fun q hq =>
      ((h5_disj r1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq).trans
        (h4_disj r1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq)).trans
        (h3_disj r1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq)
    rw [regValue_congr r1 _ _ hr1_eq, h2_r1, hy0r_st1, hy2_st1, hst1_t1]
    dsimp only [y0V]; ring
  · have hr2_eq : ∀ q ∈ r2, st5.basis q = st4.basis q := fun q hq =>
      h5_disj r2 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq
    rw [regValue_congr r2 _ _ hr2_eq, h4_r2, hy0r_st3, hy2_st3, ht1_st3]
  · have hr6_eq : ∀ q ∈ r6Hi, st5.basis q = st3.basis q := fun q hq =>
      (h5_disj r6Hi (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq).trans
        (h4_disj r6Hi (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq)
    rw [regValue_congr r6Hi _ _ hr6_eq, h3_r6, hy3_st2]
  · intro q hq
    have hqm : q ∈ t1 ++ rem := count_mem_of_le (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) hq
    simp only [List.mem_append] at hqm
    rcases hqm with ht1m | hremm
    · exact h5_t10 q ht1m
    · rw [h5_disj rem (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hremm, h4_rem0 q hremm]
  · intro q hq
    have hq_sub : ∀ sub : List Wire, (∀ w, sub.count w ≤ (r1 ++ r2 ++ r6Hi ++ sc162).count w) → q ∉ sub :=
      fun sub hle hm => hq (count_mem_of_le hle hm)
    rw [h5_fr q (hq_sub t1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)),
        h4_fr q (hq_sub (r2 ++ rem) (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)),
        h3_fr q (hq_sub (r6Hi ++ (r2 ++ rem)) (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)),
        h2_fr q (hq_sub (r1 ++ (r2 ++ r6Hi ++ rem)) (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)),
        h1_fr q (hq_sub t1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega))]

private theorem clearR261Opt_spec (y0r y1 y2 y3 r1 r2 r6Hi sc162 : List Wire)
    (hnd : (y0r ++ y1 ++ y2 ++ y3 ++ r1 ++ r2 ++ r6Hi ++ sc162).Nodup)
    (hy0r : y0r.length = 63) (hy1 : y1.length = 64) (hy2 : y2.length = 64) (hy3 : y3.length = 64)
    (hr1 : r1.length = 132) (hr2 : r2.length = 130) (hr6 : r6Hi.length = 126)
    (hsc : 470 ≤ sc162.length)
    (s0 : State) (m : List Bool)
    (hr1_v : regValue r1 s0.basis =
      (2 * regValue y0r s0.basis + 1 + regValue y1 s0.basis + regValue y2 s0.basis + regValue y3 s0.basis) *
      (2 * regValue y0r s0.basis + 1 + regValue y1 s0.basis + regValue y2 s0.basis + regValue y3 s0.basis))
    (hr2_v : regValue r2 s0.basis =
      Int.natAbs (((2 * regValue y0r s0.basis + 1 + regValue y2 s0.basis : Nat) : Int) -
                  ((regValue y1 s0.basis + regValue y3 s0.basis : Nat) : Int)) *
      Int.natAbs (((2 * regValue y0r s0.basis + 1 + regValue y2 s0.basis : Nat) : Int) -
                  ((regValue y1 s0.basis + regValue y3 s0.basis : Nat) : Int)))
    (hr6_v : regValue r6Hi s0.basis = (regValue y3 s0.basis * regValue y3 s0.basis) / 4)
    (hsc_0 : W4_Toom4_Sem.AllZero sc162 s0.basis) :
    let out := run (clearR261Opt y0r y1 y2 y3 r1 r2 r6Hi sc162) m s0
    out.phase = s0.phase ∧
    W4_Toom4_Sem.AllZero r1 out.basis ∧
    W4_Toom4_Sem.AllZero r2 out.basis ∧
    W4_Toom4_Sem.AllZero r6Hi out.basis ∧
    W4_Toom4_Sem.AllZero sc162 out.basis ∧
    ∀ q, q ∉ r1 ++ r2 ++ r6Hi ++ sc162 → out.basis q = s0.basis q := by
  unfold clearR261Opt; dsimp only
  set t1 := sc162.take 65
  set rem := sc162.drop 65
  set y0V := 2 * regValue y0r s0.basis + 1
  set y1V := regValue y1 s0.basis
  set y2V := regValue y2 s0.basis
  set y3V := regValue y3 s0.basis
  have ht1_l : t1.length = 65 := by simp [t1]; omega
  have hrem_l : 405 ≤ rem.length := by simp [rem]; omega
  have hcnt : ∀ w, t1.count w + rem.count w = sc162.count w := fun w => count_take_drop sc162 65 w
  have hy1_lt : y1V < 2 ^ 64 := by simpa [hy1] using regValue_lt y1 s0.basis
  have hy3_lt : y3V < 2 ^ 64 := by simpa [hy3] using regValue_lt y3 s0.basis
  obtain ⟨m_pre3, m5, hr⟩ := run_append2 _ _ m s0; rw [hr]; clear hr
  obtain ⟨m_pre2, m4, hr⟩ := run_append2 _ _ m_pre3 s0; rw [hr]; clear hr
  obtain ⟨m_pre1, m3, hr⟩ := run_append2 _ _ m_pre2 s0; rw [hr]; clear hr
  obtain ⟨m1, m2, hr⟩ := run_append2 _ _ m_pre1 s0; rw [hr]; clear hr
  -- Step 1: addOutOfPlace y1 y3 t1
  have hnd_t1 : (y1 ++ y3 ++ t1).Nodup :=
    nodup_of_count_le hnd (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)
  have hs0_t10 : W4_Toom4_Sem.AllZero t1 s0.basis :=
    allZero_of_count_le (fun w => by have _c0 := hcnt w; clear * - _c0; omega) hsc_0
  obtain ⟨hp1, h1_t1, h1_fr⟩ := addOutOfPlace_spec y1 y3 t1 hnd_t1 (by omega) (by omega) s0 m1 hs0_t10
  generalize run (addOutOfPlace y1 y3 t1) m1 s0 = st1 at *
  have hst1_t1 : regValue t1 st1.basis = y1V + y3V := by
    rw [h1_t1, ht1_l, Nat.mod_eq_of_lt (by omega)]
  have h1_disj : ∀ (sub : List Wire), (∀ w, t1.count w + sub.count w ≤ (y0r ++ y1 ++ y2 ++ y3 ++ r1 ++ r2 ++ r6Hi ++ sc162).count w) →
      ∀ q ∈ sub, st1.basis q = s0.basis q := fun sub hle q hq =>
    h1_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hle w; clear * - _c0; omega) hq)
  -- Step 2: clearR2Opt y0r y2 t1 r2 rem
  have hnd_r2 : (y0r ++ y2 ++ t1 ++ r2 ++ rem).Nodup :=
    nodup_of_count_le hnd (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)
  have hst1_rem0 : W4_Toom4_Sem.AllZero rem st1.basis := fun q hq =>
    (h1_disj rem (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq).trans
      (hsc_0 q (count_mem_of_le (fun w => by have _c0 := hcnt w; clear * - _c0; omega) hq))
  have hst1_r2v : regValue r2 st1.basis =
      Int.natAbs (((2 * regValue y0r st1.basis + 1 + regValue y2 st1.basis : Nat) : Int) - (regValue t1 st1.basis : Int)) *
      Int.natAbs (((2 * regValue y0r st1.basis + 1 + regValue y2 st1.basis : Nat) : Int) - (regValue t1 st1.basis : Int)) := by
    rw [regValue_congr r2 _ _ (h1_disj r2 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)),
        regValue_congr y0r _ _ (h1_disj y0r (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)),
        regValue_congr y2 _ _ (h1_disj y2 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)),
        hst1_t1]
    exact hr2_v
  obtain ⟨hp2, h2_r20, h2_rem0, h2_fr⟩ := clearR2Opt_spec y0r y2 t1 r2 rem hnd_r2 hy0r hy2 ht1_l hr2 (by omega) st1 m2 hst1_r2v hst1_rem0
  generalize run (clearR2Opt y0r y2 t1 r2 rem) m2 st1 = st2 at *
  have h2_disj : ∀ (sub : List Wire), (∀ w, (r2.count w + rem.count w) + sub.count w ≤ (y0r ++ y1 ++ y2 ++ y3 ++ r1 ++ r2 ++ r6Hi ++ sc162).count w) →
      ∀ q ∈ sub, st2.basis q = st1.basis q := fun sub hle q hq =>
    h2_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hle w; simp only [List.count_append] at _c0 ⊢; clear * - _c0; omega) hq)
  -- Step 3: clearR6Opt y3 r6Hi (r2 ++ rem)
  have hnd_r6 : (y3 ++ r6Hi ++ (r2 ++ rem)).Nodup :=
    nodup_of_count_le hnd (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)
  have hst2_sc60 : W4_Toom4_Sem.AllZero (r2 ++ rem) st2.basis := fun q hq =>
    (List.mem_append.mp hq).elim (h2_r20 q) (h2_rem0 q)
  have hst2_r6v : regValue r6Hi st2.basis = (regValue y3 st2.basis * regValue y3 st2.basis) / 4 := by
    rw [regValue_congr r6Hi _ _ (fun q hq =>
          (h2_disj r6Hi (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq).trans
          (h1_disj r6Hi (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq)),
        regValue_congr y3 _ _ (fun q hq =>
          (h2_disj y3 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq).trans
          (h1_disj y3 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq))]
    exact hr6_v
  obtain ⟨hp3, h3_r60, h3_sc60, h3_fr⟩ := clearR6Opt_spec y3 r6Hi (r2 ++ rem) hnd_r6 hy3 hr6
    (by simp only [List.length_append, hr2]; omega) st2 m3 hst2_r6v hst2_sc60
  generalize run (clearR6Opt y3 r6Hi (r2 ++ rem)) m3 st2 = st3 at *
  have h3_disj : ∀ (sub : List Wire), (∀ w, (r6Hi.count w + r2.count w + rem.count w) + sub.count w ≤ (y0r ++ y1 ++ y2 ++ y3 ++ r1 ++ r2 ++ r6Hi ++ sc162).count w) →
      ∀ q ∈ sub, st3.basis q = st2.basis q := fun sub hle q hq =>
    h3_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hle w; simp only [List.count_append] at _c0 ⊢; clear * - _c0; omega) hq)
  -- Step 4: clearR1Opt y0r y2 t1 r1 (r2 ++ r6Hi ++ rem)
  have hnd_r1 : (y0r ++ y2 ++ t1 ++ r1 ++ (r2 ++ r6Hi ++ rem)).Nodup :=
    nodup_of_count_le hnd (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)
  have hst3_sc10 : W4_Toom4_Sem.AllZero (r2 ++ r6Hi ++ rem) st3.basis := fun q hq => by
    simp only [List.mem_append] at hq
    rcases hq with (h | h) | h
    · exact h3_sc60 q (List.mem_append_left _ h)
    · exact h3_r60 q h
    · exact h3_sc60 q (List.mem_append_right _ h)
  have hst3_r1v : regValue r1 st3.basis =
      (2 * regValue y0r st3.basis + 1 + regValue y2 st3.basis + regValue t1 st3.basis) *
      (2 * regValue y0r st3.basis + 1 + regValue y2 st3.basis + regValue t1 st3.basis) := by
    have h3to0 := fun (sub : List Wire) (hle : ∀ w, (r6Hi.count w + r2.count w + sc162.count w) + sub.count w ≤ (y0r ++ y1 ++ y2 ++ y3 ++ r1 ++ r2 ++ r6Hi ++ sc162).count w) =>
      fun q hq => ((h3_disj sub (fun w => by have _c0 := hle w; have _c1 := hcnt w; clear * - _c0 _c1; omega) q hq).trans
        (h2_disj sub (fun w => by have _c0 := hle w; have _c1 := hcnt w; clear * - _c0 _c1; omega) q hq)).trans
        (h1_disj sub (fun w => by have _c0 := hle w; have _c1 := hcnt w; clear * - _c0 _c1; omega) q hq)
    have ht1_st3 : regValue t1 st3.basis = y1V + y3V :=
      (regValue_congr t1 _ _ (fun q hq =>
        (h3_disj t1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq).trans
        (h2_disj t1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq))).trans hst1_t1
    rw [regValue_congr r1 _ _ (h3to0 r1 (fun w => by simp only [List.count_append]; clear * -; omega)),
        regValue_congr y0r _ _ (h3to0 y0r (fun w => by simp only [List.count_append]; clear * -; omega)),
        regValue_congr y2 _ _ (h3to0 y2 (fun w => by simp only [List.count_append]; clear * -; omega)),
        ht1_st3, hr1_v]
    dsimp only [y1V, y3V]; ring
  obtain ⟨hp4, h4_r10, h4_sc10, h4_fr⟩ := clearR1Opt_spec y0r y2 t1 r1 (r2 ++ r6Hi ++ rem) hnd_r1 hy0r hy2 ht1_l hr1
    (by simp only [List.length_append, hr2, hr6]; omega) st3 m4 hst3_r1v hst3_sc10
  generalize run (clearR1Opt y0r y2 t1 r1 (r2 ++ r6Hi ++ rem)) m4 st3 = st4 at *
  have h4_disj : ∀ (sub : List Wire), (∀ w, (r1.count w + r2.count w + r6Hi.count w + rem.count w) + sub.count w ≤ (y0r ++ y1 ++ y2 ++ y3 ++ r1 ++ r2 ++ r6Hi ++ sc162).count w) →
      ∀ q ∈ sub, st4.basis q = st3.basis q := fun sub hle q hq =>
    h4_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hle w; simp only [List.count_append] at _c0 ⊢; clear * - _c0; omega) hq)
  -- Step 5: uncomputeAddOop0T y1 y3 t1
  have h4to1 : ∀ (sub : List Wire), (∀ w, (r1.count w + r2.count w + r6Hi.count w + rem.count w) + sub.count w ≤ (y0r ++ y1 ++ y2 ++ y3 ++ r1 ++ r2 ++ r6Hi ++ sc162).count w) →
      ∀ q ∈ sub, st4.basis q = st1.basis q := fun sub hle q hq =>
    ((h4_disj sub (fun w => by have _c0 := hle w; clear * - _c0; omega) q hq).trans
      (h3_disj sub (fun w => by have _c0 := hle w; clear * - _c0; omega) q hq)).trans
      (h2_disj sub (fun w => by have _c0 := hle w; clear * - _c0; omega) q hq)
  have hst4_t1 : regValue t1 st4.basis = (regValue y1 st4.basis + regValue y3 st4.basis) % 2 ^ t1.length := by
    rw [regValue_congr t1 _ _ (h4to1 t1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)),
        regValue_congr y1 _ _ (fun q hq => (h4to1 y1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq).trans
          (h1_disj y1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq)),
        regValue_congr y3 _ _ (fun q hq => (h4to1 y3 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq).trans
          (h1_disj y3 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq))]
    exact h1_t1
  obtain ⟨hp5, h5_t10, h5_fr⟩ := uncomputeAddOop0T_spec y1 y3 t1 hnd_t1 (by omega) (by omega) st4 m5 hst4_t1
  generalize run (uncomputeAddOop0T y1 y3 t1) m5 st4 = st5 at *
  have h5_disj : ∀ (sub : List Wire), (∀ w, t1.count w + sub.count w ≤ (y0r ++ y1 ++ y2 ++ y3 ++ r1 ++ r2 ++ r6Hi ++ sc162).count w) →
      ∀ q ∈ sub, st5.basis q = st4.basis q := fun sub hle q hq =>
    h5_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hle w; clear * - _c0; omega) hq)
  refine ⟨by rw [hp5, hp4, hp3, hp2, hp1], ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    rw [h5_disj r1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq, h4_r10 q hq]
  · intro q hq
    rw [h5_disj r2 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq,
        h4_sc10 q (by simp [hq])]
  · intro q hq
    rw [h5_disj r6Hi (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq,
        h4_sc10 q (by simp [hq])]
  · intro q hq
    have hqm : q ∈ t1 ++ rem := count_mem_of_le (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) hq
    simp only [List.mem_append] at hqm
    rcases hqm with ht1m | hremm
    · exact h5_t10 q ht1m
    · rw [h5_disj rem (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hremm,
          h4_sc10 q (by simp [hremm])]
  · intro q hq
    have hq_sub : ∀ sub : List Wire, (∀ w, sub.count w ≤ (r1 ++ r2 ++ r6Hi ++ sc162).count w) → q ∉ sub :=
      fun sub hle hm => hq (count_mem_of_le hle hm)
    rw [h5_fr q (hq_sub t1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)),
        h4_fr q (hq_sub (r1 ++ (r2 ++ r6Hi ++ rem)) (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)),
        h3_fr q (hq_sub (r6Hi ++ (r2 ++ rem)) (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)),
        h2_fr q (hq_sub (r2 ++ rem) (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)),
        h1_fr q (hq_sub t1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega))]

private theorem makeR34Opt_spec (y0r y1 y2 y3 r3 r4 sc34 : List Wire)
    (hnd : (y0r ++ y1 ++ y2 ++ y3 ++ r3 ++ r4 ++ sc34).Nodup)
    (hy0r : y0r.length = 63) (hy1 : y1.length = 64) (hy2 : y2.length = 64) (hy3 : y3.length = 64)
    (hr3 : r3.length = 136) (hr4 : r4.length = 135) (hsc : 204 ≤ sc34.length)
    (s0 : State) (m : List Bool)
    (hr3_0 : W4_Toom4_Sem.AllZero r3 s0.basis) (hr4_0 : W4_Toom4_Sem.AllZero r4 s0.basis)
    (hsc_0 : W4_Toom4_Sem.AllZero sc34 s0.basis) :
    let out := run (makeR34Opt y0r y1 y2 y3 r3 r4 sc34) m s0
    let y0V := 2 * regValue y0r s0.basis + 1
    let y1V := regValue y1 s0.basis
    let y2V := regValue y2 s0.basis
    let y3V := regValue y3 s0.basis
    out.phase = s0.phase ∧
    regValue r3 out.basis = (y0V + 2 * y1V + 4 * y2V + 8 * y3V) * (y0V + 2 * y1V + 4 * y2V + 8 * y3V) ∧
    regValue r4 out.basis =
      Int.natAbs (((y0V + 4 * y2V : Nat) : Int) - 2 * ((y1V + 4 * y3V : Nat) : Int)) *
      Int.natAbs (((y0V + 4 * y2V : Nat) : Int) - 2 * ((y1V + 4 * y3V : Nat) : Int)) ∧
    W4_Toom4_Sem.AllZero sc34 out.basis ∧
    ∀ q, q ∉ r3 ++ r4 ++ sc34 → out.basis q = s0.basis q := by
  unfold makeR34Opt; dsimp only
  set one := sc34.headD 0
  set l0 := sc34.tail
  set u0 := l0.take 67
  set l1 := l0.drop 67
  set u1 := l1.take 67
  set l2 := l1.drop 67
  set g2 := l2.take 67
  set l3 := l2.drop 67
  set sgnM2 := l3.headD 0
  set r4Top := l3.tail.headD 0
  set rem34 := l3.tail.tail
  set y0 := one :: y0r
  set y0V := 2 * regValue y0r s0.basis + 1
  set y1V := regValue y1 s0.basis
  set y2V := regValue y2 s0.basis
  set y3V := regValue y3 s0.basis
  have hcnt : ∀ w, ([one] : List Wire).count w + u0.count w + u1.count w + g2.count w +
      ([sgnM2] : List Wire).count w + ([r4Top] : List Wire).count w + rem34.count w = sc34.count w := by
    intro w
    have h0 := count_headD_tail sc34 (by omega) w
    have h1 := count_take_drop l0 67 w
    have h2 := count_take_drop l1 67 w
    have h3 := count_take_drop l2 67 w
    have hl3 : 2 ≤ l3.length := by simp [l3, l2, l1, l0]; omega
    have h4 := count_headD_tail l3 (by omega) w
    have h5 := count_headD_tail l3.tail (by simp; omega) w
    dsimp only [one, l0, u0, l1, u1, l2, g2, l3, sgnM2, r4Top, rem34] at h0 h1 h2 h3 h4 h5 ⊢; omega
  have hu0_l : u0.length = 67 := by simp [u0, l0]; omega
  have hu0t_l : u0.tail.length = 66 := by simp [hu0_l]
  have hu1_l : u1.length = 67 := by simp [u1, l1, l0]; omega
  have hg2_l : g2.length = 67 := by simp [g2, l2, l1, l0]; omega
  have hy0r_lt : regValue y0r s0.basis < 2 ^ 63 := by simpa [hy0r] using regValue_lt y0r s0.basis
  have hy0_lt : y0V < 2 ^ 64 := by omega
  have hy1_lt : y1V < 2 ^ 64 := by simpa [hy1] using regValue_lt y1 s0.basis
  have hy2_lt : y2V < 2 ^ 64 := by simpa [hy2] using regValue_lt y2 s0.basis
  have hy3_lt : y3V < 2 ^ 64 := by simpa [hy3] using regValue_lt y3 s0.basis
  rcases hR3_eq : directSquareMake g2 r3 true r4 with ⟨pR3, _⟩; dsimp only
  rcases hR4_eq : directSquareMake g2 (r4 ++ [r4Top]) true u0 with ⟨pR4, _⟩; dsimp only
  obtain ⟨m_pre12, m14, hr⟩ := run_append2 _ _ m s0; rw [hr]; clear hr
  obtain ⟨m_pre11, m13, hr⟩ := run_append2 _ _ m_pre12 s0; rw [hr]; clear hr
  obtain ⟨m_pre10, m12, hr⟩ := run_append2 _ _ m_pre11 s0; rw [hr]; clear hr
  obtain ⟨m_pre9, m11, hr⟩ := run_append2 _ _ m_pre10 s0; rw [hr]; clear hr
  obtain ⟨m_pre8, m10, hr⟩ := run_append2 _ _ m_pre9 s0; rw [hr]; clear hr
  obtain ⟨m_pre7, m9, hr⟩ := run_append2 _ _ m_pre8 s0; rw [hr]; clear hr
  obtain ⟨m_pre6, m8, hr⟩ := run_append2 _ _ m_pre7 s0; rw [hr]; clear hr
  obtain ⟨m_pre5, m7, hr⟩ := run_append2 _ _ m_pre6 s0; rw [hr]; clear hr
  obtain ⟨m_pre4, m6, hr⟩ := run_append2 _ _ m_pre5 s0; rw [hr]; clear hr
  obtain ⟨m_pre3, m5, hr⟩ := run_append2 _ _ m_pre4 s0; rw [hr]; clear hr
  obtain ⟨m_pre2, m4, hr⟩ := run_append2 _ _ m_pre3 s0; rw [hr]; clear hr
  obtain ⟨m_pre1, m3, hr⟩ := run_append2 _ _ m_pre2 s0; rw [hr]; clear hr
  obtain ⟨m1, m2, hr⟩ := run_append2 _ _ m_pre1 s0; rw [hr]; clear hr
  -- Step 1: [.X one]
  obtain ⟨hp1, h1_one, h1_fr⟩ := run_X_single one m1 s0
  generalize run [.X one] m1 s0 = st1 at *
  have hst1_one : st1.basis one = true := by rw [h1_one, hsc_0 one (headD_mem_of_pos sc34 (by omega))]; rfl
  have h1_disj : ∀ (sub : List Wire), (∀ w, ([one] : List Wire).count w + sub.count w ≤ (y0r ++ y1 ++ y2 ++ y3 ++ r3 ++ r4 ++ sc34).count w) →
      ∀ q ∈ sub, st1.basis q = s0.basis q := fun sub hle q hq =>
    h1_fr q (fun he => W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd hle (by simp : one ∈ [one]) (he ▸ hq))
  have hst1_y0 : regValue y0 st1.basis = y0V := by
    rw [regValue_cons, hst1_one, regValue_congr y0r _ _ (h1_disj y0r (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega))]
    simp [b2n, y0V]; omega
  have hst1_y1 : regValue y1 st1.basis = y1V :=
    regValue_congr y1 _ _ (h1_disj y1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega))
  have hst1_y2 : regValue y2 st1.basis = y2V :=
    regValue_congr y2 _ _ (h1_disj y2 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega))
  have hst1_y3 : regValue y3 st1.basis = y3V :=
    regValue_congr y3 _ _ (h1_disj y3 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega))
  -- Step 2: addShiftedOop y0 y2 2 u0
  have hnd_u0 : (y0 ++ y2 ++ u0).Nodup :=
    nodup_of_count_le hnd (fun w => by have _c0 := hcnt w; simp only [y0, List.count_append, List.count_cons, List.count_nil] at _c0 ⊢; clear * - _c0; omega)
  have hst1_u00 : W4_Toom4_Sem.AllZero u0 st1.basis := fun q hq =>
    (h1_disj u0 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq).trans
      (hsc_0 q (count_mem_of_le (fun w => by have _c0 := hcnt w; clear * - _c0; omega) hq))
  obtain ⟨hp2, h2_u0, h2_fr⟩ := addShiftedOop_spec y0 y2 2 u0 hnd_u0 (by simp [y0, hy0r]) (by simp [y0, hy0r, hu0_l]) (by simp [hy2, hu0_l]) st1 m2 hst1_u00
  generalize run (addShiftedOop y0 y2 2 u0) m2 st1 = st2 at *
  have hst2_u0 : regValue u0 st2.basis = y0V + 4 * y2V := by
    rw [h2_u0, hst1_y0, hst1_y2, hu0_l, Nat.mod_eq_of_lt (by omega)]; omega
  have h2_disj : ∀ (sub : List Wire), (∀ w, u0.count w + sub.count w ≤ (y0r ++ y1 ++ y2 ++ y3 ++ r3 ++ r4 ++ sc34).count w) →
      ∀ q ∈ sub, st2.basis q = st1.basis q := fun sub hle q hq =>
    h2_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hle w; clear * - _c0; omega) hq)
  -- Step 3: addShiftedOop y1 y3 2 u1
  have hnd_u1 : (y1 ++ y3 ++ u1).Nodup :=
    nodup_of_count_le hnd (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)
  have hst2_u10 : W4_Toom4_Sem.AllZero u1 st2.basis := fun q hq =>
    ((h2_disj u1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq).trans
      (h1_disj u1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq)).trans
      (hsc_0 q (count_mem_of_le (fun w => by have _c0 := hcnt w; clear * - _c0; omega) hq))
  obtain ⟨hp3, h3_u1, h3_fr⟩ := addShiftedOop_spec y1 y3 2 u1 hnd_u1 (by omega) (by omega) (by omega) st2 m3 hst2_u10
  generalize run (addShiftedOop y1 y3 2 u1) m3 st2 = st3 at *
  have hst3_u1 : regValue u1 st3.basis = y1V + 4 * y3V := by
    rw [h3_u1, regValue_congr y1 _ _ (h2_disj y1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)),
        regValue_congr y3 _ _ (h2_disj y3 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)),
        hst1_y1, hst1_y3, hu1_l, Nat.mod_eq_of_lt (by omega)]; omega
  have h3_disj : ∀ (sub : List Wire), (∀ w, u1.count w + sub.count w ≤ (y0r ++ y1 ++ y2 ++ y3 ++ r3 ++ r4 ++ sc34).count w) →
      ∀ q ∈ sub, st3.basis q = st2.basis q := fun sub hle q hq =>
    h3_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hle w; clear * - _c0; omega) hq)
  have hst3_u0 : regValue u0 st3.basis = y0V + 4 * y2V :=
    (regValue_congr u0 _ _ (h3_disj u0 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega))).trans hst2_u0
  have hst3_u0t : regValue u0.tail st3.basis = regValue y0r s0.basis + 2 * y2V :=
    regValue_tail_of_odd u0 st3.basis _ (by omega) (by rw [hst3_u0]; dsimp only [y0V]; omega)
  -- Step 4: addOutOfPlace u0.tail u1 g2
  have hnd_g2 : (u0.tail ++ u1 ++ g2).Nodup :=
    nodup_of_count_le hnd (fun w => by have _c0 := hcnt w; have _c1 := count_tail_le u0 w; simp only [List.count_append]; clear * - _c0 _c1; omega)
  have hst3_g20 : W4_Toom4_Sem.AllZero g2 st3.basis := fun q hq =>
    (((h3_disj g2 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq).trans
      (h2_disj g2 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq)).trans
      (h1_disj g2 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq)).trans
      (hsc_0 q (count_mem_of_le (fun w => by have _c0 := hcnt w; clear * - _c0; omega) hq))
  obtain ⟨hp4, h4_g2, h4_fr⟩ := addOutOfPlace_spec u0.tail u1 g2 hnd_g2 (by omega) (by omega) st3 m4 hst3_g20
  generalize run (addOutOfPlace u0.tail u1 g2) m4 st3 = st4 at *
  have hst4_g2 : regValue g2 st4.basis = regValue y0r s0.basis + 2 * y2V + (y1V + 4 * y3V) := by
    rw [h4_g2, hst3_u0t, hst3_u1, hg2_l, Nat.mod_eq_of_lt (by omega)]
  have h4_disj : ∀ (sub : List Wire), (∀ w, g2.count w + sub.count w ≤ (y0r ++ y1 ++ y2 ++ y3 ++ r3 ++ r4 ++ sc34).count w) →
      ∀ q ∈ sub, st4.basis q = st3.basis q := fun sub hle q hq =>
    h4_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hle w; clear * - _c0; omega) hq)
  -- Step 5: directSquareMake g2 r3 true r4
  have hnd_r3 : (g2 ++ r3 ++ r4).Nodup :=
    nodup_of_count_le hnd (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)
  have hst4_r30 : W4_Toom4_Sem.AllZero r3 st4.basis := fun q hq =>
    ((((h4_disj r3 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq).trans
      (h3_disj r3 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq)).trans
      (h2_disj r3 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq)).trans
      (h1_disj r3 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq)).trans (hr3_0 q hq)
  have hst4_r40 : W4_Toom4_Sem.AllZero r4 st4.basis := fun q hq =>
    ((((h4_disj r4 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq).trans
      (h3_disj r4 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq)).trans
      (h2_disj r4 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq)).trans
      (h1_disj r4 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq)).trans (hr4_0 q hq)
  have hR3 := directSquareMake_oddFull_spec g2 r3 r4 hnd_r3 (by omega) (by omega) (by omega) st4 m5 hst4_r30 hst4_r40
  rw [hR3_eq] at hR3; dsimp only at hR3
  obtain ⟨hp5, h5_r3, _, h5_fr⟩ := hR3
  generalize run pR3 m5 st4 = st5 at *
  have h5_disj : ∀ (sub : List Wire), (∀ w, r3.count w + sub.count w ≤ (y0r ++ y1 ++ y2 ++ y3 ++ r3 ++ r4 ++ sc34).count w) →
      ∀ q ∈ sub, st5.basis q = st4.basis q := fun sub hle q hq =>
    h5_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hle w; clear * - _c0; omega) hq)
  -- Step 6: uncomputeAddOop0T u0.tail u1 g2
  have hst5_g2 : regValue g2 st5.basis = (regValue u0.tail st5.basis + regValue u1 st5.basis) % 2 ^ g2.length := by
    rw [regValue_congr g2 _ _ (h5_disj g2 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)),
        regValue_congr u0.tail _ _ (h5_disj u0.tail (fun w => by have _c0 := hcnt w; have _c1 := count_tail_le u0 w; simp only [List.count_append]; clear * - _c0 _c1; omega)),
        regValue_congr u1 _ _ (h5_disj u1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)),
        regValue_congr u0.tail _ _ (h4_disj u0.tail (fun w => by have _c0 := hcnt w; have _c1 := count_tail_le u0 w; simp only [List.count_append]; clear * - _c0 _c1; omega)),
        regValue_congr u1 _ _ (h4_disj u1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega))]
    exact h4_g2
  obtain ⟨hp6, h6_g20, h6_fr⟩ := uncomputeAddOop0T_spec u0.tail u1 g2 hnd_g2 (by omega) (by omega) st5 m6 hst5_g2
  generalize run (uncomputeAddOop0T u0.tail u1 g2) m6 st5 = st6 at *
  have h6_disj : ∀ (sub : List Wire), (∀ w, g2.count w + sub.count w ≤ (y0r ++ y1 ++ y2 ++ y3 ++ r3 ++ r4 ++ sc34).count w) →
      ∀ q ∈ sub, st6.basis q = st5.basis q := fun sub hle q hq =>
    h6_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hle w; clear * - _c0; omega) hq)
  -- Step 7: oddAbsDiffHalfMake u0.tail u1 g2 sgnM2
  have hnd_oad : (u0.tail ++ u1 ++ g2 ++ [sgnM2]).Nodup :=
    nodup_of_count_le hnd (fun w => by have _c0 := hcnt w; have _c1 := count_tail_le u0 w; simp only [List.count_append]; clear * - _c0 _c1; omega)
  have hst6_sgn0 : st6.basis sgnM2 = false :=
    ((((((h6_disj [sgnM2] (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) sgnM2 (by simp)).trans
      (h5_disj [sgnM2] (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) sgnM2 (by simp))).trans
      (h4_disj [sgnM2] (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) sgnM2 (by simp))).trans
      (h3_disj [sgnM2] (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) sgnM2 (by simp))).trans
      (h2_disj [sgnM2] (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) sgnM2 (by simp))).trans
      (h1_disj [sgnM2] (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) sgnM2 (by simp))).trans
      (hsc_0 sgnM2 (count_mem_of_le (fun w => by have _c0 := hcnt w; clear * - _c0; omega) (by simp : sgnM2 ∈ [sgnM2])))
  obtain ⟨hp7, h7_sgn, h7_g2, h7_fr⟩ := oddAbsDiffHalfMake_spec u0.tail u1 g2 sgnM2 hnd_oad (by omega) (by omega) st6 m7 h6_g20 hst6_sgn0
  generalize run (oddAbsDiffHalfMake u0.tail u1 g2 sgnM2) m7 st6 = st7 at *
  have hst6_u0t : regValue u0.tail st6.basis = regValue y0r s0.basis + 2 * y2V :=
    (regValue_congr u0.tail _ _ (fun q hq =>
      ((h6_disj u0.tail (fun w => by have _c0 := hcnt w; have _c1 := count_tail_le u0 w; simp only [List.count_append]; clear * - _c0 _c1; omega) q hq).trans
        (h5_disj u0.tail (fun w => by have _c0 := hcnt w; have _c1 := count_tail_le u0 w; simp only [List.count_append]; clear * - _c0 _c1; omega) q hq)).trans
        (h4_disj u0.tail (fun w => by have _c0 := hcnt w; have _c1 := count_tail_le u0 w; simp only [List.count_append]; clear * - _c0 _c1; omega) q hq))).trans hst3_u0t
  have hst6_u1 : regValue u1 st6.basis = y1V + 4 * y3V :=
    (regValue_congr u1 _ _ (fun q hq =>
      ((h6_disj u1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq).trans
        (h5_disj u1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq)).trans
        (h4_disj u1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq))).trans hst3_u1
  have h7_disj : ∀ (sub : List Wire), (∀ w, (g2.count w + ([sgnM2] : List Wire).count w) + sub.count w ≤ (y0r ++ y1 ++ y2 ++ y3 ++ r3 ++ r4 ++ sc34).count w) →
      ∀ q ∈ sub, st7.basis q = st6.basis q := fun sub hle q hq =>
    h7_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hle w; simp only [List.count_append] at _c0 ⊢; clear * - _c0; omega) hq)
  -- Step 8: SPILL u0 (`uncomputeAddShiftedOop0T y0 y2 2 u0`)
  have hst7_u0 : regValue u0 st7.basis = (regValue y0 st7.basis + 2 ^ 2 * regValue y2 st7.basis) % 2 ^ u0.length := by
    have hEq := fun (sub : List Wire) (hle : ∀ w, (g2.count w + ([sgnM2] : List Wire).count w + r3.count w + u1.count w) + sub.count w ≤ (y0r ++ y1 ++ y2 ++ y3 ++ r3 ++ r4 ++ sc34).count w) =>
      fun q hq => ((((h7_disj sub (fun w => by have _c0 := hle w; clear * - _c0; omega) q hq).trans
        (h6_disj sub (fun w => by have _c0 := hle w; clear * - _c0; omega) q hq)).trans
        (h5_disj sub (fun w => by have _c0 := hle w; clear * - _c0; omega) q hq)).trans
        (h4_disj sub (fun w => by have _c0 := hle w; clear * - _c0; omega) q hq)).trans
        (h3_disj sub (fun w => by have _c0 := hle w; clear * - _c0; omega) q hq)
    rw [regValue_congr u0 _ _ (hEq u0 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)),
        regValue_congr y0 _ _ (hEq y0 (fun w => by have _c0 := hcnt w; simp only [y0, List.count_append, List.count_cons, List.count_nil] at _c0 ⊢; clear * - _c0; omega)),
        regValue_congr y2 _ _ (hEq y2 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)),
        regValue_congr y0 _ _ (h2_disj y0 (fun w => by have _c0 := hcnt w; simp only [y0, List.count_append, List.count_cons, List.count_nil] at _c0 ⊢; clear * - _c0; omega)),
        regValue_congr y2 _ _ (h2_disj y2 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega))]
    exact h2_u0
  obtain ⟨hp8, h8_u00, h8_fr⟩ := uncomputeAddShiftedOop0T_spec y0 y2 2 u0 hnd_u0 (by simp [y0, hy0r]) (by simp [y0, hy0r, hu0_l]) (by simp [hy2, hu0_l]) st7 m8 hst7_u0
  generalize run (uncomputeAddShiftedOop0T y0 y2 2 u0) m8 st7 = st8 at *
  have h8_disj : ∀ (sub : List Wire), (∀ w, u0.count w + sub.count w ≤ (y0r ++ y1 ++ y2 ++ y3 ++ r3 ++ r4 ++ sc34).count w) →
      ∀ q ∈ sub, st8.basis q = st7.basis q := fun sub hle q hq =>
    h8_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hle w; clear * - _c0; omega) hq)
  -- Step 9: directSquareMake g2 (r4 ++ [r4Top]) true u0
  have hnd_r4 : (g2 ++ (r4 ++ [r4Top]) ++ u0).Nodup :=
    nodup_of_count_le hnd (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)
  have hst8_r4f0 : W4_Toom4_Sem.AllZero (r4 ++ [r4Top]) st8.basis := fun q hq => by
    have hq_eq : st8.basis q = s0.basis q :=
      (((((((h8_disj (r4 ++ [r4Top]) (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq).trans
        (h7_disj (r4 ++ [r4Top]) (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq)).trans
        (h6_disj (r4 ++ [r4Top]) (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq)).trans
        (h5_disj (r4 ++ [r4Top]) (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq)).trans
        (h4_disj (r4 ++ [r4Top]) (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq)).trans
        (h3_disj (r4 ++ [r4Top]) (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq)).trans
        (h2_disj (r4 ++ [r4Top]) (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq)).trans
        (h1_disj (r4 ++ [r4Top]) (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq)
    rw [hq_eq]
    simp only [List.mem_append, List.mem_singleton] at hq
    rcases hq with h | rfl
    · exact hr4_0 q h
    · exact hsc_0 r4Top (count_mem_of_le (fun w => by have _c0 := hcnt w; clear * - _c0; omega) (by simp : r4Top ∈ [r4Top]))
  have hR4 := directSquareMake_oddFull_spec g2 (r4 ++ [r4Top]) u0 hnd_r4 (by omega)
    (by simp [hr4, hg2_l]) (by omega) st8 m9 hst8_r4f0 h8_u00
  rw [hR4_eq] at hR4; dsimp only at hR4
  obtain ⟨hp9, h9_r4f, _, h9_fr⟩ := hR4
  generalize run pR4 m9 st8 = st9 at *
  have h9_disj : ∀ (sub : List Wire), (∀ w, (r4.count w + ([r4Top] : List Wire).count w) + sub.count w ≤ (y0r ++ y1 ++ y2 ++ y3 ++ r3 ++ r4 ++ sc34).count w) →
      ∀ q ∈ sub, st9.basis q = st8.basis q := fun sub hle q hq =>
    h9_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hle w; simp only [List.count_append] at _c0 ⊢; clear * - _c0; omega) hq)
  -- Split r4 ++ [r4Top]: since value < 2^135, r4Top = false!
  have hst8_g2 : regValue g2 st8.basis =
      if regValue y0r s0.basis + 2 * y2V < y1V + 4 * y3V
      then (y1V + 4 * y3V) - (regValue y0r s0.basis + 2 * y2V) - 1
      else (regValue y0r s0.basis + 2 * y2V) - (y1V + 4 * y3V) := by
    rw [regValue_congr g2 _ _ (h8_disj g2 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)),
        h7_g2, hst6_u0t, hst6_u1]
  have h9_r4_top : regValue r4 st9.basis =
      Int.natAbs (((y0V + 4 * y2V : Nat) : Int) - 2 * ((y1V + 4 * y3V : Nat) : Int)) *
      Int.natAbs (((y0V + 4 * y2V : Nat) : Int) - 2 * ((y1V + 4 * y3V : Nat) : Int)) ∧
      st9.basis r4Top = false := by
    have hsq_eq : (2 * regValue g2 st8.basis + 1) ^ 2 =
        Int.natAbs (((y0V + 4 * y2V : Nat) : Int) - 2 * ((y1V + 4 * y3V : Nat) : Int)) *
        Int.natAbs (((y0V + 4 * y2V : Nat) : Int) - 2 * ((y1V + 4 * y3V : Nat) : Int)) := by
      rw [hst8_g2]
      have hid := odd_abs_diff_sq_identity (regValue y0r s0.basis + 2 * y2V) (y1V + 4 * y3V)
      have ha : 2 * (regValue y0r s0.basis + 2 * y2V) + 1 = y0V + 4 * y2V := by dsimp only [y0V]; omega
      rwa [ha] at hid
    have hlt_base : 2 * regValue g2 st8.basis + 1 < 10 * 2 ^ 64 := by
      rw [hst8_g2]; split_ifs <;> omega
    have hlt_sq : (2 * regValue g2 st8.basis + 1) ^ 2 < 2 ^ 135 := by
      calc (2 * regValue g2 st8.basis + 1) ^ 2
          < (10 * 2 ^ 64) ^ 2 := Nat.pow_lt_pow_left hlt_base (by decide)
        _ = 100 * 2 ^ 128 := by ring
        _ < 128 * 2 ^ 128 := by omega
        _ = 2 ^ 135 := by norm_num
    rw [regValue_append, regValue_cons, regValue_nil, hr4] at h9_r4f
    have hlt_r4 : regValue r4 st9.basis < 2 ^ 135 := hr4 ▸ regValue_lt r4 st9.basis
    cases ht : st9.basis r4Top
    · simp [ht, b2n] at h9_r4f
      exact ⟨h9_r4f.trans hsq_eq, rfl⟩
    · simp [ht, b2n] at h9_r4f
      omega
  -- Step 10: RELOAD u0 (`addShiftedOop y0 y2 2 u0`)
  have hst9_u00 : W4_Toom4_Sem.AllZero u0 st9.basis := fun q hq =>
    (h9_disj u0 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq).trans (h8_u00 q hq)
  obtain ⟨hp10, h10_u0, h10_fr⟩ := addShiftedOop_spec y0 y2 2 u0 hnd_u0 (by simp [y0, hy0r]) (by simp [y0, hy0r, hu0_l]) (by simp [hy2, hu0_l]) st9 m10 hst9_u00
  generalize run (addShiftedOop y0 y2 2 u0) m10 st9 = st10 at *
  have h10_disj : ∀ (sub : List Wire), (∀ w, u0.count w + sub.count w ≤ (y0r ++ y1 ++ y2 ++ y3 ++ r3 ++ r4 ++ sc34).count w) →
      ∀ q ∈ sub, st10.basis q = st9.basis q := fun sub hle q hq =>
    h10_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hle w; clear * - _c0; omega) hq)
  have hst9_y0 : regValue y0 st9.basis = y0V := by
    have hEq : ∀ q ∈ y0, st9.basis q = st1.basis q := fun q hq =>
      (((((((h9_disj y0 (fun w => by have _c0 := hcnt w; simp only [y0, List.count_append, List.count_cons, List.count_nil] at _c0 ⊢; clear * - _c0; omega) q hq).trans
        (h8_disj y0 (fun w => by have _c0 := hcnt w; simp only [y0, List.count_append, List.count_cons, List.count_nil] at _c0 ⊢; clear * - _c0; omega) q hq)).trans
        (h7_disj y0 (fun w => by have _c0 := hcnt w; simp only [y0, List.count_append, List.count_cons, List.count_nil] at _c0 ⊢; clear * - _c0; omega) q hq)).trans
        (h6_disj y0 (fun w => by have _c0 := hcnt w; simp only [y0, List.count_append, List.count_cons, List.count_nil] at _c0 ⊢; clear * - _c0; omega) q hq)).trans
        (h5_disj y0 (fun w => by have _c0 := hcnt w; simp only [y0, List.count_append, List.count_cons, List.count_nil] at _c0 ⊢; clear * - _c0; omega) q hq)).trans
        (h4_disj y0 (fun w => by have _c0 := hcnt w; simp only [y0, List.count_append, List.count_cons, List.count_nil] at _c0 ⊢; clear * - _c0; omega) q hq)).trans
        (h3_disj y0 (fun w => by have _c0 := hcnt w; simp only [y0, List.count_append, List.count_cons, List.count_nil] at _c0 ⊢; clear * - _c0; omega) q hq)).trans
        (h2_disj y0 (fun w => by have _c0 := hcnt w; simp only [y0, List.count_append, List.count_cons, List.count_nil] at _c0 ⊢; clear * - _c0; omega) q hq)
    rw [regValue_congr y0 _ _ hEq]; exact hst1_y0
  have hst9_y2 : regValue y2 st9.basis = y2V := by
    have hEq : ∀ q ∈ y2, st9.basis q = st1.basis q := fun q hq =>
      (((((((h9_disj y2 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq).trans
        (h8_disj y2 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq)).trans
        (h7_disj y2 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq)).trans
        (h6_disj y2 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq)).trans
        (h5_disj y2 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq)).trans
        (h4_disj y2 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq)).trans
        (h3_disj y2 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq)).trans
        (h2_disj y2 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq)
    rw [regValue_congr y2 _ _ hEq]; exact hst1_y2
  have hst10_u0 : regValue u0 st10.basis = y0V + 4 * y2V := by
    rw [h10_u0, hst9_y0, hst9_y2, hu0_l, Nat.mod_eq_of_lt (by omega)]; omega
  have hst10_u0t : regValue u0.tail st10.basis = regValue y0r s0.basis + 2 * y2V :=
    regValue_tail_of_odd u0 st10.basis _ (by omega) (by rw [hst10_u0]; dsimp only [y0V]; omega)
  -- Step 11: oddAbsDiffHalfClear u0.tail u1 g2 sgnM2
  have hst10_u1 : regValue u1 st10.basis = y1V + 4 * y3V :=
    (regValue_congr u1 _ _ (fun q hq =>
      (((h10_disj u1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq).trans
        (h9_disj u1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq)).trans
        (h8_disj u1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq)).trans
        (h7_disj u1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq))).trans hst6_u1
  have hst10_sgn : st10.basis sgnM2 = decide (regValue u0.tail st10.basis < regValue u1 st10.basis) := by
    rw [h10_disj [sgnM2] (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) sgnM2 (by simp),
        h9_disj [sgnM2] (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) sgnM2 (by simp),
        h8_disj [sgnM2] (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) sgnM2 (by simp),
        h7_sgn, hst6_u0t, hst6_u1, hst10_u0t, hst10_u1]
  have hst10_g2 : regValue g2 st10.basis =
      if regValue u0.tail st10.basis < regValue u1 st10.basis
      then regValue u1 st10.basis - regValue u0.tail st10.basis - 1
      else regValue u0.tail st10.basis - regValue u1 st10.basis := by
    rw [regValue_congr g2 _ _ (fun q hq =>
          (h10_disj g2 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq).trans
          (h9_disj g2 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq)),
        hst8_g2, hst10_u0t, hst10_u1]
  obtain ⟨hp11, h11_g20, h11_sgn0, h11_fr⟩ := oddAbsDiffHalfClear_spec u0.tail u1 g2 sgnM2 hnd_oad (by omega) (by omega) st10 m11 hst10_sgn hst10_g2
  generalize run (oddAbsDiffHalfClear u0.tail u1 g2 sgnM2) m11 st10 = st11 at *
  have h11_disj : ∀ (sub : List Wire), (∀ w, (g2.count w + ([sgnM2] : List Wire).count w) + sub.count w ≤ (y0r ++ y1 ++ y2 ++ y3 ++ r3 ++ r4 ++ sc34).count w) →
      ∀ q ∈ sub, st11.basis q = st10.basis q := fun sub hle q hq =>
    h11_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hle w; simp only [List.count_append] at _c0 ⊢; clear * - _c0; omega) hq)
  -- Step 12: uncomputeAddShiftedOop0T y1 y3 2 u1
  have hst11_u1 : regValue u1 st11.basis = (regValue y1 st11.basis + 2 ^ 2 * regValue y3 st11.basis) % 2 ^ u1.length := by
    have hEq := fun (sub : List Wire) (hle : ∀ w, (r3.count w + r4.count w + ([r4Top] : List Wire).count w + u0.count w + g2.count w + ([sgnM2] : List Wire).count w) + sub.count w ≤ (y0r ++ y1 ++ y2 ++ y3 ++ r3 ++ r4 ++ sc34).count w) =>
      fun q hq => (((((((h11_disj sub (fun w => by have _c0 := hle w; clear * - _c0; omega) q hq).trans
        (h10_disj sub (fun w => by have _c0 := hle w; clear * - _c0; omega) q hq)).trans
        (h9_disj sub (fun w => by have _c0 := hle w; clear * - _c0; omega) q hq)).trans
        (h8_disj sub (fun w => by have _c0 := hle w; clear * - _c0; omega) q hq)).trans
        (h7_disj sub (fun w => by have _c0 := hle w; clear * - _c0; omega) q hq)).trans
        (h6_disj sub (fun w => by have _c0 := hle w; clear * - _c0; omega) q hq)).trans
        (h5_disj sub (fun w => by have _c0 := hle w; clear * - _c0; omega) q hq)).trans
        (h4_disj sub (fun w => by have _c0 := hle w; clear * - _c0; omega) q hq)
    rw [regValue_congr u1 _ _ (hEq u1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)),
        regValue_congr y1 _ _ (hEq y1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)),
        regValue_congr y3 _ _ (hEq y3 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)),
        regValue_congr y1 _ _ (h3_disj y1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)),
        regValue_congr y3 _ _ (h3_disj y3 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega))]
    exact h3_u1
  obtain ⟨hp12, h12_u10, h12_fr⟩ := uncomputeAddShiftedOop0T_spec y1 y3 2 u1 hnd_u1 (by omega) (by omega) (by omega) st11 m12 hst11_u1
  generalize run (uncomputeAddShiftedOop0T y1 y3 2 u1) m12 st11 = st12 at *
  have h12_disj : ∀ (sub : List Wire), (∀ w, u1.count w + sub.count w ≤ (y0r ++ y1 ++ y2 ++ y3 ++ r3 ++ r4 ++ sc34).count w) →
      ∀ q ∈ sub, st12.basis q = st11.basis q := fun sub hle q hq =>
    h12_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hle w; clear * - _c0; omega) hq)
  -- Step 13: uncomputeAddShiftedOop0T y0 y2 2 u0
  have hst12_u0 : regValue u0 st12.basis = (regValue y0 st12.basis + 2 ^ 2 * regValue y2 st12.basis) % 2 ^ u0.length := by
    have hEq := fun (sub : List Wire) (hle : ∀ w, (u1.count w + g2.count w + ([sgnM2] : List Wire).count w) + sub.count w ≤ (y0r ++ y1 ++ y2 ++ y3 ++ r3 ++ r4 ++ sc34).count w) =>
      fun q hq => (h12_disj sub (fun w => by have _c0 := hle w; clear * - _c0; omega) q hq).trans
        (h11_disj sub (fun w => by have _c0 := hle w; clear * - _c0; omega) q hq)
    rw [regValue_congr u0 _ _ (hEq u0 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)),
        regValue_congr y0 _ _ (hEq y0 (fun w => by have _c0 := hcnt w; simp only [y0, List.count_append, List.count_cons, List.count_nil] at _c0 ⊢; clear * - _c0; omega)),
        regValue_congr y2 _ _ (hEq y2 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)),
        regValue_congr y0 _ _ (h10_disj y0 (fun w => by have _c0 := hcnt w; simp only [y0, List.count_append, List.count_cons, List.count_nil] at _c0 ⊢; clear * - _c0; omega)),
        regValue_congr y2 _ _ (h10_disj y2 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega))]
    exact h10_u0
  obtain ⟨hp13, h13_u00, h13_fr⟩ := uncomputeAddShiftedOop0T_spec y0 y2 2 u0 hnd_u0 (by simp [y0, hy0r]) (by simp [y0, hy0r, hu0_l]) (by simp [hy2, hu0_l]) st12 m13 hst12_u0
  generalize run (uncomputeAddShiftedOop0T y0 y2 2 u0) m13 st12 = st13 at *
  have h13_disj : ∀ (sub : List Wire), (∀ w, u0.count w + sub.count w ≤ (y0r ++ y1 ++ y2 ++ y3 ++ r3 ++ r4 ++ sc34).count w) →
      ∀ q ∈ sub, st13.basis q = st12.basis q := fun sub hle q hq =>
    h13_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hle w; clear * - _c0; omega) hq)
  -- Step 14: [.X one]
  obtain ⟨hp14, h14_one, h14_fr⟩ := run_X_single one m14 st13
  generalize run [.X one] m14 st13 = st14 at *
  have h14_disj : ∀ (sub : List Wire), (∀ w, ([one] : List Wire).count w + sub.count w ≤ (y0r ++ y1 ++ y2 ++ y3 ++ r3 ++ r4 ++ sc34).count w) →
      ∀ q ∈ sub, st14.basis q = st13.basis q := fun sub hle q hq =>
    h14_fr q (fun he => W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd hle (by simp : one ∈ [one]) (he ▸ hq))
  refine ⟨by rw [hp14, hp13, hp12, hp11, hp10, hp9, hp8, hp7, hp6, hp5, hp4, hp3, hp2, hp1], ?_, ?_, ?_, ?_⟩
  · have hr3_eq : ∀ q ∈ r3, st14.basis q = st5.basis q := fun q hq =>
      ((((((((h14_disj r3 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq).trans
        (h13_disj r3 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq)).trans
        (h12_disj r3 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq)).trans
        (h11_disj r3 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq)).trans
        (h10_disj r3 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq)).trans
        (h9_disj r3 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq)).trans
        (h8_disj r3 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq)).trans
        (h7_disj r3 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq)).trans
        (h6_disj r3 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq)
    rw [regValue_congr r3 _ _ hr3_eq, h5_r3, hst4_g2, sq]
    have hlin : 2 * (regValue y0r s0.basis + 2 * y2V + (y1V + 4 * y3V)) + 1 = y0V + 2 * y1V + 4 * y2V + 8 * y3V := by
      dsimp only [y0V]; omega
    rw [hlin]
  · have hr4_eq : ∀ q ∈ r4, st14.basis q = st9.basis q := fun q hq =>
      ((((h14_disj r4 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq).trans
        (h13_disj r4 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq)).trans
        (h12_disj r4 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq)).trans
        (h11_disj r4 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq)).trans
        (h10_disj r4 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq)
    rw [regValue_congr r4 _ _ hr4_eq]; exact h9_r4_top.1
  · intro q hq
    have hqm : q ∈ [one] ++ u0 ++ u1 ++ g2 ++ [sgnM2] ++ [r4Top] ++ rem34 :=
      count_mem_of_le (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) hq
    simp only [List.mem_append, List.mem_singleton] at hqm
    rcases hqm with (((((rfl | hu0m) | hu1m) | hg2m) | rfl) | rfl) | hremm
    · rw [h14_one]
      have h131 : st13.basis one = st1.basis one :=
        (((((((((((h13_disj [one] (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) one (by simp)).trans
          (h12_disj [one] (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) one (by simp))).trans
          (h11_disj [one] (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) one (by simp))).trans
          (h10_disj [one] (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) one (by simp))).trans
          (h9_disj [one] (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) one (by simp))).trans
          (h8_disj [one] (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) one (by simp))).trans
          (h7_disj [one] (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) one (by simp))).trans
          (h6_disj [one] (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) one (by simp))).trans
          (h5_disj [one] (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) one (by simp))).trans
          (h4_disj [one] (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) one (by simp))).trans
          (h3_disj [one] (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) one (by simp))).trans
          (h2_disj [one] (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) one (by simp))
      rw [h131, hst1_one]; rfl
    · rw [h14_disj u0 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hu0m, h13_u00 q hu0m]
    · rw [h14_disj u1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hu1m,
          h13_disj u1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hu1m, h12_u10 q hu1m]
    · rw [h14_disj g2 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hg2m,
          h13_disj g2 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hg2m,
          h12_disj g2 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hg2m, h11_g20 q hg2m]
    · rw [h14_disj [sgnM2] (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) sgnM2 (by simp),
          h13_disj [sgnM2] (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) sgnM2 (by simp),
          h12_disj [sgnM2] (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) sgnM2 (by simp),
          h11_sgn0]
    · rw [h14_disj [r4Top] (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) r4Top (by simp),
          h13_disj [r4Top] (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) r4Top (by simp),
          h12_disj [r4Top] (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) r4Top (by simp),
          h11_disj [r4Top] (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) r4Top (by simp),
          h10_disj [r4Top] (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) r4Top (by simp),
          h9_r4_top.2]
    · rw [h14_disj rem34 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hremm,
          h13_disj rem34 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hremm,
          h12_disj rem34 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hremm,
          h11_disj rem34 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hremm,
          h10_disj rem34 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hremm,
          h9_disj rem34 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hremm,
          h8_disj rem34 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hremm,
          h7_disj rem34 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hremm,
          h6_disj rem34 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hremm,
          h5_disj rem34 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hremm,
          h4_disj rem34 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hremm,
          h3_disj rem34 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hremm,
          h2_disj rem34 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hremm,
          h1_disj rem34 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hremm,
          hsc_0 q hq]
  · intro q hq
    simp only [List.mem_append, not_or] at hq
    have hq_sc : ∀ sub : List Wire, (∀ w, sub.count w ≤ sc34.count w) → q ∉ sub := fun sub hle hm =>
      hq.2 (count_mem_of_le hle hm)
    have hq_r4f : q ∉ r4 ++ [r4Top] := fun hm => by
      simp only [List.mem_append, List.mem_singleton] at hm
      rcases hm with h | rfl
      · exact hq.1.2 h
      · exact hq_sc [r4Top] (fun w => by have _c0 := hcnt w; clear * - _c0; omega) (by simp)
    rw [h14_fr q (fun he => hq_sc [one] (fun w => by have _c0 := hcnt w; clear * - _c0; omega) (by simp [he])),
        h13_fr q (hq_sc u0 (fun w => by have _c0 := hcnt w; clear * - _c0; omega)),
        h12_fr q (hq_sc u1 (fun w => by have _c0 := hcnt w; clear * - _c0; omega)),
        h11_fr q (hq_sc (g2 ++ [sgnM2]) (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)),
        h10_fr q (hq_sc u0 (fun w => by have _c0 := hcnt w; clear * - _c0; omega)),
        h9_fr q hq_r4f,
        h8_fr q (hq_sc u0 (fun w => by have _c0 := hcnt w; clear * - _c0; omega)),
        h7_fr q (hq_sc (g2 ++ [sgnM2]) (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)),
        h6_fr q (hq_sc g2 (fun w => by have _c0 := hcnt w; clear * - _c0; omega)),
        h5_fr q hq.1.1,
        h4_fr q (hq_sc g2 (fun w => by have _c0 := hcnt w; clear * - _c0; omega)),
        h3_fr q (hq_sc u1 (fun w => by have _c0 := hcnt w; clear * - _c0; omega)),
        h2_fr q (hq_sc u0 (fun w => by have _c0 := hcnt w; clear * - _c0; omega)),
        h1_fr q (fun he => hq_sc [one] (fun w => by have _c0 := hcnt w; clear * - _c0; omega) (by simp [he]))]

private theorem clearR43Opt_spec (y0r y1 y2 y3 r3 r4 sc34 : List Wire)
    (hnd : (y0r ++ y1 ++ y2 ++ y3 ++ r3 ++ r4 ++ sc34).Nodup)
    (hy0r : y0r.length = 63) (hy1 : y1.length = 64) (hy2 : y2.length = 64) (hy3 : y3.length = 64)
    (hr3 : r3.length = 136) (hr4 : r4.length = 135) (hsc : 204 ≤ sc34.length)
    (s0 : State) (m : List Bool)
    (hr3_v : regValue r3 s0.basis =
      (2 * regValue y0r s0.basis + 1 + 2 * regValue y1 s0.basis + 4 * regValue y2 s0.basis + 8 * regValue y3 s0.basis) *
      (2 * regValue y0r s0.basis + 1 + 2 * regValue y1 s0.basis + 4 * regValue y2 s0.basis + 8 * regValue y3 s0.basis))
    (hr4_v : regValue r4 s0.basis =
      Int.natAbs (((2 * regValue y0r s0.basis + 1 + 4 * regValue y2 s0.basis : Nat) : Int) -
                  2 * ((regValue y1 s0.basis + 4 * regValue y3 s0.basis : Nat) : Int)) *
      Int.natAbs (((2 * regValue y0r s0.basis + 1 + 4 * regValue y2 s0.basis : Nat) : Int) -
                  2 * ((regValue y1 s0.basis + 4 * regValue y3 s0.basis : Nat) : Int)))
    (hsc_0 : W4_Toom4_Sem.AllZero sc34 s0.basis) :
    let out := run (clearR43Opt y0r y1 y2 y3 r3 r4 sc34) m s0
    out.phase = s0.phase ∧
    W4_Toom4_Sem.AllZero r3 out.basis ∧
    W4_Toom4_Sem.AllZero r4 out.basis ∧
    W4_Toom4_Sem.AllZero sc34 out.basis ∧
    ∀ q, q ∉ r3 ++ r4 ++ sc34 → out.basis q = s0.basis q := by
  unfold clearR43Opt; dsimp only
  set one := sc34.headD 0
  set l0 := sc34.tail
  set u0 := l0.take 67
  set l1 := l0.drop 67
  set u1 := l1.take 67
  set l2 := l1.drop 67
  set g2 := l2.take 67
  set l3 := l2.drop 67
  set sgnM2 := l3.headD 0
  set r4Top := l3.tail.headD 0
  set rem34 := l3.tail.tail
  set y0 := one :: y0r
  set y0V := 2 * regValue y0r s0.basis + 1
  set y1V := regValue y1 s0.basis
  set y2V := regValue y2 s0.basis
  set y3V := regValue y3 s0.basis
  have hcnt : ∀ w, ([one] : List Wire).count w + u0.count w + u1.count w + g2.count w +
      ([sgnM2] : List Wire).count w + ([r4Top] : List Wire).count w + rem34.count w = sc34.count w := by
    intro w
    have h0 := count_headD_tail sc34 (by omega) w
    have h1 := count_take_drop l0 67 w
    have h2 := count_take_drop l1 67 w
    have h3 := count_take_drop l2 67 w
    have hl3 : 2 ≤ l3.length := by simp [l3, l2, l1, l0]; omega
    have h4 := count_headD_tail l3 (by omega) w
    have h5 := count_headD_tail l3.tail (by simp; omega) w
    dsimp only [one, l0, u0, l1, u1, l2, g2, l3, sgnM2, r4Top, rem34] at h0 h1 h2 h3 h4 h5 ⊢; omega
  have hu0_l : u0.length = 67 := by simp [u0, l0]; omega
  have hu0t_l : u0.tail.length = 66 := by simp [hu0_l]
  have hu1_l : u1.length = 67 := by simp [u1, l1, l0]; omega
  have hg2_l : g2.length = 67 := by simp [g2, l2, l1, l0]; omega
  have hy0r_lt : regValue y0r s0.basis < 2 ^ 63 := by simpa [hy0r] using regValue_lt y0r s0.basis
  have hy0_lt : y0V < 2 ^ 64 := by omega
  have hy1_lt : y1V < 2 ^ 64 := by simpa [hy1] using regValue_lt y1 s0.basis
  have hy2_lt : y2V < 2 ^ 64 := by simpa [hy2] using regValue_lt y2 s0.basis
  have hy3_lt : y3V < 2 ^ 64 := by simpa [hy3] using regValue_lt y3 s0.basis
  rcases hR4_eq : directSquareClear g2 (r4 ++ [r4Top]) true u0 with ⟨pR4, _⟩; dsimp only
  rcases hR3_eq : directSquareClear g2 r3 true r4 with ⟨pR3, _⟩; dsimp only
  obtain ⟨m_pre12, m14, hr⟩ := run_append2 _ _ m s0; rw [hr]; clear hr
  obtain ⟨m_pre11, m13, hr⟩ := run_append2 _ _ m_pre12 s0; rw [hr]; clear hr
  obtain ⟨m_pre10, m12, hr⟩ := run_append2 _ _ m_pre11 s0; rw [hr]; clear hr
  obtain ⟨m_pre9, m11, hr⟩ := run_append2 _ _ m_pre10 s0; rw [hr]; clear hr
  obtain ⟨m_pre8, m10, hr⟩ := run_append2 _ _ m_pre9 s0; rw [hr]; clear hr
  obtain ⟨m_pre7, m9, hr⟩ := run_append2 _ _ m_pre8 s0; rw [hr]; clear hr
  obtain ⟨m_pre6, m8, hr⟩ := run_append2 _ _ m_pre7 s0; rw [hr]; clear hr
  obtain ⟨m_pre5, m7, hr⟩ := run_append2 _ _ m_pre6 s0; rw [hr]; clear hr
  obtain ⟨m_pre4, m6, hr⟩ := run_append2 _ _ m_pre5 s0; rw [hr]; clear hr
  obtain ⟨m_pre3, m5, hr⟩ := run_append2 _ _ m_pre4 s0; rw [hr]; clear hr
  obtain ⟨m_pre2, m4, hr⟩ := run_append2 _ _ m_pre3 s0; rw [hr]; clear hr
  obtain ⟨m_pre1, m3, hr⟩ := run_append2 _ _ m_pre2 s0; rw [hr]; clear hr
  obtain ⟨m1, m2, hr⟩ := run_append2 _ _ m_pre1 s0; rw [hr]; clear hr
  -- Step 1: [.X one]
  obtain ⟨hp1, h1_one, h1_fr⟩ := run_X_single one m1 s0
  generalize run [.X one] m1 s0 = st1 at *
  have hst1_one : st1.basis one = true := by rw [h1_one, hsc_0 one (headD_mem_of_pos sc34 (by omega))]; rfl
  have h1_disj : ∀ (sub : List Wire), (∀ w, ([one] : List Wire).count w + sub.count w ≤ (y0r ++ y1 ++ y2 ++ y3 ++ r3 ++ r4 ++ sc34).count w) →
      ∀ q ∈ sub, st1.basis q = s0.basis q := fun sub hle q hq =>
    h1_fr q (fun he => W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd hle (by simp : one ∈ [one]) (he ▸ hq))
  have hst1_y0 : regValue y0 st1.basis = y0V := by
    rw [regValue_cons, hst1_one, regValue_congr y0r _ _ (h1_disj y0r (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega))]
    simp [b2n, y0V]; omega
  have hst1_y1 : regValue y1 st1.basis = y1V :=
    regValue_congr y1 _ _ (h1_disj y1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega))
  have hst1_y2 : regValue y2 st1.basis = y2V :=
    regValue_congr y2 _ _ (h1_disj y2 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega))
  have hst1_y3 : regValue y3 st1.basis = y3V :=
    regValue_congr y3 _ _ (h1_disj y3 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega))
  -- Step 2: addShiftedOop y0 y2 2 u0
  have hnd_u0 : (y0 ++ y2 ++ u0).Nodup :=
    nodup_of_count_le hnd (fun w => by have _c0 := hcnt w; simp only [y0, List.count_append, List.count_cons, List.count_nil] at _c0 ⊢; clear * - _c0; omega)
  have hst1_u00 : W4_Toom4_Sem.AllZero u0 st1.basis := fun q hq =>
    (h1_disj u0 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq).trans
      (hsc_0 q (count_mem_of_le (fun w => by have _c0 := hcnt w; clear * - _c0; omega) hq))
  obtain ⟨hp2, h2_u0, h2_fr⟩ := addShiftedOop_spec y0 y2 2 u0 hnd_u0 (by simp [y0, hy0r]) (by simp [y0, hy0r, hu0_l]) (by simp [hy2, hu0_l]) st1 m2 hst1_u00
  generalize run (addShiftedOop y0 y2 2 u0) m2 st1 = st2 at *
  have hst2_u0 : regValue u0 st2.basis = y0V + 4 * y2V := by
    rw [h2_u0, hst1_y0, hst1_y2, hu0_l, Nat.mod_eq_of_lt (by omega)]; omega
  have h2_disj : ∀ (sub : List Wire), (∀ w, u0.count w + sub.count w ≤ (y0r ++ y1 ++ y2 ++ y3 ++ r3 ++ r4 ++ sc34).count w) →
      ∀ q ∈ sub, st2.basis q = st1.basis q := fun sub hle q hq =>
    h2_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hle w; clear * - _c0; omega) hq)
  -- Step 3: addShiftedOop y1 y3 2 u1
  have hnd_u1 : (y1 ++ y3 ++ u1).Nodup :=
    nodup_of_count_le hnd (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)
  have hst2_u10 : W4_Toom4_Sem.AllZero u1 st2.basis := fun q hq =>
    ((h2_disj u1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq).trans
      (h1_disj u1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq)).trans
      (hsc_0 q (count_mem_of_le (fun w => by have _c0 := hcnt w; clear * - _c0; omega) hq))
  obtain ⟨hp3, h3_u1, h3_fr⟩ := addShiftedOop_spec y1 y3 2 u1 hnd_u1 (by omega) (by omega) (by omega) st2 m3 hst2_u10
  generalize run (addShiftedOop y1 y3 2 u1) m3 st2 = st3 at *
  have hst3_u1 : regValue u1 st3.basis = y1V + 4 * y3V := by
    rw [h3_u1, regValue_congr y1 _ _ (h2_disj y1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)),
        regValue_congr y3 _ _ (h2_disj y3 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)),
        hst1_y1, hst1_y3, hu1_l, Nat.mod_eq_of_lt (by omega)]; omega
  have h3_disj : ∀ (sub : List Wire), (∀ w, u1.count w + sub.count w ≤ (y0r ++ y1 ++ y2 ++ y3 ++ r3 ++ r4 ++ sc34).count w) →
      ∀ q ∈ sub, st3.basis q = st2.basis q := fun sub hle q hq =>
    h3_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hle w; clear * - _c0; omega) hq)
  have hst3_u0 : regValue u0 st3.basis = y0V + 4 * y2V :=
    (regValue_congr u0 _ _ (h3_disj u0 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega))).trans hst2_u0
  have hst3_u0t : regValue u0.tail st3.basis = regValue y0r s0.basis + 2 * y2V :=
    regValue_tail_of_odd u0 st3.basis _ (by omega) (by rw [hst3_u0]; dsimp only [y0V]; omega)
  -- Step 4: oddAbsDiffHalfMake u0.tail u1 g2 sgnM2
  have hnd_oad : (u0.tail ++ u1 ++ g2 ++ [sgnM2]).Nodup :=
    nodup_of_count_le hnd (fun w => by have _c0 := hcnt w; have _c1 := count_tail_le u0 w; simp only [List.count_append]; clear * - _c0 _c1; omega)
  have hst3_zero : ∀ (sub : List Wire), (∀ w, sub.count w ≤ g2.count w + ([sgnM2] : List Wire).count w + ([r4Top] : List Wire).count w + rem34.count w) →
      W4_Toom4_Sem.AllZero sub st3.basis := fun sub hle q hq =>
    (((h3_disj sub (fun w => by have _c0 := hcnt w; have _c1 := hle w; simp only [List.count_append]; clear * - _c0 _c1; omega) q hq).trans
      (h2_disj sub (fun w => by have _c0 := hcnt w; have _c1 := hle w; simp only [List.count_append]; clear * - _c0 _c1; omega) q hq)).trans
      (h1_disj sub (fun w => by have _c0 := hcnt w; have _c1 := hle w; simp only [List.count_append]; clear * - _c0 _c1; omega) q hq)).trans
      (hsc_0 q (count_mem_of_le (fun w => by have _c0 := hcnt w; have _c1 := hle w; clear * - _c0 _c1; omega) hq))
  obtain ⟨hp4, h4_sgn, h4_g2, h4_fr⟩ := oddAbsDiffHalfMake_spec u0.tail u1 g2 sgnM2 hnd_oad (by omega) (by omega) st3 m4
    (hst3_zero g2 (fun w => by clear * -; omega)) (hst3_zero [sgnM2] (fun w => by clear * -; omega) sgnM2 (by simp))
  generalize run (oddAbsDiffHalfMake u0.tail u1 g2 sgnM2) m4 st3 = st4 at *
  have h4_disj : ∀ (sub : List Wire), (∀ w, (g2.count w + ([sgnM2] : List Wire).count w) + sub.count w ≤ (y0r ++ y1 ++ y2 ++ y3 ++ r3 ++ r4 ++ sc34).count w) →
      ∀ q ∈ sub, st4.basis q = st3.basis q := fun sub hle q hq =>
    h4_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hle w; simp only [List.count_append] at _c0 ⊢; clear * - _c0; omega) hq)
  -- Step 5: SPILL u0 (`uncomputeAddShiftedOop0T y0 y2 2 u0`)
  have hst4_u0 : regValue u0 st4.basis = (regValue y0 st4.basis + 2 ^ 2 * regValue y2 st4.basis) % 2 ^ u0.length := by
    have hEq := fun (sub : List Wire) (hle : ∀ w, (g2.count w + ([sgnM2] : List Wire).count w + u1.count w) + sub.count w ≤ (y0r ++ y1 ++ y2 ++ y3 ++ r3 ++ r4 ++ sc34).count w) =>
      fun q hq => (h4_disj sub (fun w => by have _c0 := hle w; clear * - _c0; omega) q hq).trans
        (h3_disj sub (fun w => by have _c0 := hle w; clear * - _c0; omega) q hq)
    rw [regValue_congr u0 _ _ (hEq u0 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)),
        regValue_congr y0 _ _ (hEq y0 (fun w => by have _c0 := hcnt w; simp only [y0, List.count_append, List.count_cons, List.count_nil] at _c0 ⊢; clear * - _c0; omega)),
        regValue_congr y2 _ _ (hEq y2 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)),
        regValue_congr y0 _ _ (h2_disj y0 (fun w => by have _c0 := hcnt w; simp only [y0, List.count_append, List.count_cons, List.count_nil] at _c0 ⊢; clear * - _c0; omega)),
        regValue_congr y2 _ _ (h2_disj y2 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega))]
    exact h2_u0
  obtain ⟨hp5, h5_u00, h5_fr⟩ := uncomputeAddShiftedOop0T_spec y0 y2 2 u0 hnd_u0 (by simp [y0, hy0r]) (by simp [y0, hy0r, hu0_l]) (by simp [hy2, hu0_l]) st4 m5 hst4_u0
  generalize run (uncomputeAddShiftedOop0T y0 y2 2 u0) m5 st4 = st5 at *
  have h5_disj : ∀ (sub : List Wire), (∀ w, u0.count w + sub.count w ≤ (y0r ++ y1 ++ y2 ++ y3 ++ r3 ++ r4 ++ sc34).count w) →
      ∀ q ∈ sub, st5.basis q = st4.basis q := fun sub hle q hq =>
    h5_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hle w; clear * - _c0; omega) hq)
  -- Step 6: directSquareClear g2 (r4 ++ [r4Top]) true u0
  have hnd_r4 : (g2 ++ (r4 ++ [r4Top]) ++ u0).Nodup :=
    nodup_of_count_le hnd (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)
  have hst5_g2 : regValue g2 st5.basis =
      if regValue y0r s0.basis + 2 * y2V < y1V + 4 * y3V
      then (y1V + 4 * y3V) - (regValue y0r s0.basis + 2 * y2V) - 1
      else (regValue y0r s0.basis + 2 * y2V) - (y1V + 4 * y3V) := by
    rw [regValue_congr g2 _ _ (h5_disj g2 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)),
        h4_g2, hst3_u0t, hst3_u1]
  have hst5_r4fv : regValue (r4 ++ [r4Top]) st5.basis = (2 * regValue g2 st5.basis + 1) ^ 2 := by
    have hr4_eq : regValue r4 st5.basis = regValue r4 s0.basis :=
      regValue_congr r4 _ _ (fun q hq =>
        ((((h5_disj r4 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq).trans
          (h4_disj r4 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq)).trans
          (h3_disj r4 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq)).trans
          (h2_disj r4 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq)).trans
          (h1_disj r4 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq))
    have htop0 : st5.basis r4Top = false :=
      ((h5_disj [r4Top] (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) r4Top (by simp)).trans
        (h4_disj [r4Top] (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) r4Top (by simp))).trans
        (hst3_zero [r4Top] (fun w => by clear * -; omega) r4Top (by simp))
    rw [regValue_append, regValue_cons, regValue_nil, htop0, hr4_eq, hr4_v, hst5_g2]
    simp only [b2n, Nat.mul_zero, Nat.add_zero]
    have hid := odd_abs_diff_sq_identity (regValue y0r s0.basis + 2 * y2V) (y1V + 4 * y3V)
    have ha : 2 * (regValue y0r s0.basis + 2 * y2V) + 1 = y0V + 4 * y2V := by dsimp only [y0V]; omega
    rw [ha] at hid; exact hid.symm
  have hR4 := directSquareClear_oddFull_spec g2 (r4 ++ [r4Top]) u0 hnd_r4 (by omega)
    (by simp [hr4, hg2_l]) (by omega) st5 m6 hst5_r4fv h5_u00
  rw [hR4_eq] at hR4; dsimp only at hR4
  obtain ⟨hp6, h6_r4f0, _, h6_fr⟩ := hR4
  generalize run pR4 m6 st5 = st6 at *
  have h6_disj : ∀ (sub : List Wire), (∀ w, (r4.count w + ([r4Top] : List Wire).count w) + sub.count w ≤ (y0r ++ y1 ++ y2 ++ y3 ++ r3 ++ r4 ++ sc34).count w) →
      ∀ q ∈ sub, st6.basis q = st5.basis q := fun sub hle q hq =>
    h6_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hle w; simp only [List.count_append] at _c0 ⊢; clear * - _c0; omega) hq)
  -- Step 7: RELOAD u0 (`addShiftedOop y0 y2 2 u0`)
  have hst6_u00 : W4_Toom4_Sem.AllZero u0 st6.basis := fun q hq =>
    (h6_disj u0 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq).trans (h5_u00 q hq)
  obtain ⟨hp7, h7_u0, h7_fr⟩ := addShiftedOop_spec y0 y2 2 u0 hnd_u0 (by simp [y0, hy0r]) (by simp [y0, hy0r, hu0_l]) (by simp [hy2, hu0_l]) st6 m7 hst6_u00
  generalize run (addShiftedOop y0 y2 2 u0) m7 st6 = st7 at *
  have h7_disj : ∀ (sub : List Wire), (∀ w, u0.count w + sub.count w ≤ (y0r ++ y1 ++ y2 ++ y3 ++ r3 ++ r4 ++ sc34).count w) →
      ∀ q ∈ sub, st7.basis q = st6.basis q := fun sub hle q hq =>
    h7_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hle w; clear * - _c0; omega) hq)
  have hst6_y0 : regValue y0 st6.basis = y0V :=
    (regValue_congr y0 _ _ (fun q hq =>
      ((((h6_disj y0 (fun w => by have _c0 := hcnt w; simp only [y0, List.count_append, List.count_cons, List.count_nil] at _c0 ⊢; clear * - _c0; omega) q hq).trans
        (h5_disj y0 (fun w => by have _c0 := hcnt w; simp only [y0, List.count_append, List.count_cons, List.count_nil] at _c0 ⊢; clear * - _c0; omega) q hq)).trans
        (h4_disj y0 (fun w => by have _c0 := hcnt w; simp only [y0, List.count_append, List.count_cons, List.count_nil] at _c0 ⊢; clear * - _c0; omega) q hq)).trans
        (h3_disj y0 (fun w => by have _c0 := hcnt w; simp only [y0, List.count_append, List.count_cons, List.count_nil] at _c0 ⊢; clear * - _c0; omega) q hq)).trans
        (h2_disj y0 (fun w => by have _c0 := hcnt w; simp only [y0, List.count_append, List.count_cons, List.count_nil] at _c0 ⊢; clear * - _c0; omega) q hq))).trans hst1_y0
  have hst6_y2 : regValue y2 st6.basis = y2V :=
    (regValue_congr y2 _ _ (fun q hq =>
      ((((h6_disj y2 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq).trans
        (h5_disj y2 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq)).trans
        (h4_disj y2 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq)).trans
        (h3_disj y2 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq)).trans
        (h2_disj y2 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq))).trans hst1_y2
  have hst7_u0 : regValue u0 st7.basis = y0V + 4 * y2V := by
    rw [h7_u0, hst6_y0, hst6_y2, hu0_l, Nat.mod_eq_of_lt (by omega)]; omega
  have hst7_u0t : regValue u0.tail st7.basis = regValue y0r s0.basis + 2 * y2V :=
    regValue_tail_of_odd u0 st7.basis _ (by omega) (by rw [hst7_u0]; dsimp only [y0V]; omega)
  have hst7_u1 : regValue u1 st7.basis = y1V + 4 * y3V :=
    (regValue_congr u1 _ _ (fun q hq =>
      (((h7_disj u1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq).trans
        (h6_disj u1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq)).trans
        (h5_disj u1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq)).trans
        (h4_disj u1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq))).trans hst3_u1
  -- Step 8: oddAbsDiffHalfClear u0.tail u1 g2 sgnM2
  have hst7_sgn : st7.basis sgnM2 = decide (regValue u0.tail st7.basis < regValue u1 st7.basis) := by
    rw [h7_disj [sgnM2] (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) sgnM2 (by simp),
        h6_disj [sgnM2] (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) sgnM2 (by simp),
        h5_disj [sgnM2] (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) sgnM2 (by simp),
        h4_sgn, hst3_u0t, hst3_u1, hst7_u0t, hst7_u1]
  have hst7_g2 : regValue g2 st7.basis =
      if regValue u0.tail st7.basis < regValue u1 st7.basis
      then regValue u1 st7.basis - regValue u0.tail st7.basis - 1
      else regValue u0.tail st7.basis - regValue u1 st7.basis := by
    rw [regValue_congr g2 _ _ (fun q hq =>
          (h7_disj g2 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq).trans
          (h6_disj g2 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq)),
        hst5_g2, hst7_u0t, hst7_u1]
  obtain ⟨hp8, h8_g20, h8_sgn0, h8_fr⟩ := oddAbsDiffHalfClear_spec u0.tail u1 g2 sgnM2 hnd_oad (by omega) (by omega) st7 m8 hst7_sgn hst7_g2
  generalize run (oddAbsDiffHalfClear u0.tail u1 g2 sgnM2) m8 st7 = st8 at *
  have h8_disj : ∀ (sub : List Wire), (∀ w, (g2.count w + ([sgnM2] : List Wire).count w) + sub.count w ≤ (y0r ++ y1 ++ y2 ++ y3 ++ r3 ++ r4 ++ sc34).count w) →
      ∀ q ∈ sub, st8.basis q = st7.basis q := fun sub hle q hq =>
    h8_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hle w; simp only [List.count_append] at _c0 ⊢; clear * - _c0; omega) hq)
  -- Step 9: addOutOfPlace u0.tail u1 g2
  have hnd_g2 : (u0.tail ++ u1 ++ g2).Nodup :=
    nodup_of_count_le hnd (fun w => by have _c0 := hcnt w; have _c1 := count_tail_le u0 w; simp only [List.count_append]; clear * - _c0 _c1; omega)
  obtain ⟨hp9, h9_g2, h9_fr⟩ := addOutOfPlace_spec u0.tail u1 g2 hnd_g2 (by omega) (by omega) st8 m9 h8_g20
  generalize run (addOutOfPlace u0.tail u1 g2) m9 st8 = st9 at *
  have hst8_u0t : regValue u0.tail st8.basis = regValue y0r s0.basis + 2 * y2V :=
    (regValue_congr u0.tail _ _ (h8_disj u0.tail (fun w => by have _c0 := hcnt w; have _c1 := count_tail_le u0 w; simp only [List.count_append]; clear * - _c0 _c1; omega))).trans hst7_u0t
  have hst8_u1 : regValue u1 st8.basis = y1V + 4 * y3V :=
    (regValue_congr u1 _ _ (h8_disj u1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega))).trans hst7_u1
  have hst9_g2 : regValue g2 st9.basis = regValue y0r s0.basis + 2 * y2V + (y1V + 4 * y3V) := by
    rw [h9_g2, hst8_u0t, hst8_u1, hg2_l, Nat.mod_eq_of_lt (by omega)]
  have h9_disj : ∀ (sub : List Wire), (∀ w, g2.count w + sub.count w ≤ (y0r ++ y1 ++ y2 ++ y3 ++ r3 ++ r4 ++ sc34).count w) →
      ∀ q ∈ sub, st9.basis q = st8.basis q := fun sub hle q hq =>
    h9_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hle w; clear * - _c0; omega) hq)
  -- Step 10: directSquareClear g2 r3 true r4
  have hnd_r3 : (g2 ++ r3 ++ r4).Nodup :=
    nodup_of_count_le hnd (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)
  have hst9_r40 : W4_Toom4_Sem.AllZero r4 st9.basis := fun q hq =>
    (((h9_disj r4 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq).trans
      (h8_disj r4 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq)).trans
      (h7_disj r4 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq)).trans
      (h6_r4f0 q (List.mem_append_left _ hq))
  have hst9_r3v : regValue r3 st9.basis = (2 * regValue g2 st9.basis + 1) ^ 2 := by
    rw [regValue_congr r3 _ _ (fun q hq =>
      ((((((((h9_disj r3 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq).trans
        (h8_disj r3 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq)).trans
        (h7_disj r3 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq)).trans
        (h6_disj r3 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq)).trans
        (h5_disj r3 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq)).trans
        (h4_disj r3 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq)).trans
        (h3_disj r3 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq)).trans
        (h2_disj r3 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq)).trans
        (h1_disj r3 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq)),
      hr3_v, hst9_g2, sq]
    have hlin : 2 * (regValue y0r s0.basis + 2 * y2V + (y1V + 4 * y3V)) + 1 =
        2 * regValue y0r s0.basis + 1 + 2 * y1V + 4 * y2V + 8 * y3V := by omega
    rw [hlin]
  have hR3 := directSquareClear_oddFull_spec g2 r3 r4 hnd_r3 (by omega) (by omega) (by omega) st9 m10 hst9_r3v hst9_r40
  rw [hR3_eq] at hR3; dsimp only at hR3
  obtain ⟨hp10, h10_r30, _, h10_fr⟩ := hR3
  generalize run pR3 m10 st9 = st10 at *
  have h10_disj : ∀ (sub : List Wire), (∀ w, r3.count w + sub.count w ≤ (y0r ++ y1 ++ y2 ++ y3 ++ r3 ++ r4 ++ sc34).count w) →
      ∀ q ∈ sub, st10.basis q = st9.basis q := fun sub hle q hq =>
    h10_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hle w; clear * - _c0; omega) hq)
  -- Step 11: uncomputeAddOop0T u0.tail u1 g2
  have hst10_g2 : regValue g2 st10.basis = (regValue u0.tail st10.basis + regValue u1 st10.basis) % 2 ^ g2.length := by
    rw [regValue_congr g2 _ _ (h10_disj g2 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)),
        regValue_congr u0.tail _ _ (h10_disj u0.tail (fun w => by have _c0 := hcnt w; have _c1 := count_tail_le u0 w; simp only [List.count_append]; clear * - _c0 _c1; omega)),
        regValue_congr u1 _ _ (h10_disj u1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)),
        regValue_congr u0.tail _ _ (h9_disj u0.tail (fun w => by have _c0 := hcnt w; have _c1 := count_tail_le u0 w; simp only [List.count_append]; clear * - _c0 _c1; omega)),
        regValue_congr u1 _ _ (h9_disj u1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega))]
    exact h9_g2
  obtain ⟨hp11, h11_g20, h11_fr⟩ := uncomputeAddOop0T_spec u0.tail u1 g2 hnd_g2 (by omega) (by omega) st10 m11 hst10_g2
  generalize run (uncomputeAddOop0T u0.tail u1 g2) m11 st10 = st11 at *
  have h11_disj : ∀ (sub : List Wire), (∀ w, g2.count w + sub.count w ≤ (y0r ++ y1 ++ y2 ++ y3 ++ r3 ++ r4 ++ sc34).count w) →
      ∀ q ∈ sub, st11.basis q = st10.basis q := fun sub hle q hq =>
    h11_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hle w; clear * - _c0; omega) hq)
  -- Step 12: uncomputeAddShiftedOop0T y1 y3 2 u1
  have hst11_u1 : regValue u1 st11.basis = (regValue y1 st11.basis + 2 ^ 2 * regValue y3 st11.basis) % 2 ^ u1.length := by
    have hEq := fun (sub : List Wire) (hle : ∀ w, (r3.count w + r4.count w + ([r4Top] : List Wire).count w + u0.count w + g2.count w + ([sgnM2] : List Wire).count w) + sub.count w ≤ (y0r ++ y1 ++ y2 ++ y3 ++ r3 ++ r4 ++ sc34).count w) =>
      fun q hq => (((((((h11_disj sub (fun w => by have _c0 := hle w; clear * - _c0; omega) q hq).trans
        (h10_disj sub (fun w => by have _c0 := hle w; clear * - _c0; omega) q hq)).trans
        (h9_disj sub (fun w => by have _c0 := hle w; clear * - _c0; omega) q hq)).trans
        (h8_disj sub (fun w => by have _c0 := hle w; clear * - _c0; omega) q hq)).trans
        (h7_disj sub (fun w => by have _c0 := hle w; clear * - _c0; omega) q hq)).trans
        (h6_disj sub (fun w => by have _c0 := hle w; clear * - _c0; omega) q hq)).trans
        (h5_disj sub (fun w => by have _c0 := hle w; clear * - _c0; omega) q hq)).trans
        (h4_disj sub (fun w => by have _c0 := hle w; clear * - _c0; omega) q hq)
    rw [regValue_congr u1 _ _ (hEq u1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)),
        regValue_congr y1 _ _ (hEq y1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)),
        regValue_congr y3 _ _ (hEq y3 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)),
        regValue_congr y1 _ _ (h3_disj y1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)),
        regValue_congr y3 _ _ (h3_disj y3 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega))]
    exact h3_u1
  obtain ⟨hp12, h12_u10, h12_fr⟩ := uncomputeAddShiftedOop0T_spec y1 y3 2 u1 hnd_u1 (by omega) (by omega) (by omega) st11 m12 hst11_u1
  generalize run (uncomputeAddShiftedOop0T y1 y3 2 u1) m12 st11 = st12 at *
  have h12_disj : ∀ (sub : List Wire), (∀ w, u1.count w + sub.count w ≤ (y0r ++ y1 ++ y2 ++ y3 ++ r3 ++ r4 ++ sc34).count w) →
      ∀ q ∈ sub, st12.basis q = st11.basis q := fun sub hle q hq =>
    h12_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hle w; clear * - _c0; omega) hq)
  -- Step 13: uncomputeAddShiftedOop0T y0 y2 2 u0
  have hst12_u0 : regValue u0 st12.basis = (regValue y0 st12.basis + 2 ^ 2 * regValue y2 st12.basis) % 2 ^ u0.length := by
    have hEq := fun (sub : List Wire) (hle : ∀ w, (u1.count w + r3.count w + g2.count w + ([sgnM2] : List Wire).count w) + sub.count w ≤ (y0r ++ y1 ++ y2 ++ y3 ++ r3 ++ r4 ++ sc34).count w) =>
      fun q hq => ((((h12_disj sub (fun w => by have _c0 := hle w; clear * - _c0; omega) q hq).trans
        (h11_disj sub (fun w => by have _c0 := hle w; clear * - _c0; omega) q hq)).trans
        (h10_disj sub (fun w => by have _c0 := hle w; clear * - _c0; omega) q hq)).trans
        (h9_disj sub (fun w => by have _c0 := hle w; clear * - _c0; omega) q hq)).trans
        (h8_disj sub (fun w => by have _c0 := hle w; clear * - _c0; omega) q hq)
    rw [regValue_congr u0 _ _ (hEq u0 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)),
        regValue_congr y0 _ _ (hEq y0 (fun w => by have _c0 := hcnt w; simp only [y0, List.count_append, List.count_cons, List.count_nil] at _c0 ⊢; clear * - _c0; omega)),
        regValue_congr y2 _ _ (hEq y2 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)),
        regValue_congr y0 _ _ (h7_disj y0 (fun w => by have _c0 := hcnt w; simp only [y0, List.count_append, List.count_cons, List.count_nil] at _c0 ⊢; clear * - _c0; omega)),
        regValue_congr y2 _ _ (h7_disj y2 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega))]
    exact h7_u0
  obtain ⟨hp13, h13_u00, h13_fr⟩ := uncomputeAddShiftedOop0T_spec y0 y2 2 u0 hnd_u0 (by simp [y0, hy0r]) (by simp [y0, hy0r, hu0_l]) (by simp [hy2, hu0_l]) st12 m13 hst12_u0
  generalize run (uncomputeAddShiftedOop0T y0 y2 2 u0) m13 st12 = st13 at *
  have h13_disj : ∀ (sub : List Wire), (∀ w, u0.count w + sub.count w ≤ (y0r ++ y1 ++ y2 ++ y3 ++ r3 ++ r4 ++ sc34).count w) →
      ∀ q ∈ sub, st13.basis q = st12.basis q := fun sub hle q hq =>
    h13_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hle w; clear * - _c0; omega) hq)
  -- Step 14: [.X one]
  obtain ⟨hp14, h14_one, h14_fr⟩ := run_X_single one m14 st13
  generalize run [.X one] m14 st13 = st14 at *
  have h14_disj : ∀ (sub : List Wire), (∀ w, ([one] : List Wire).count w + sub.count w ≤ (y0r ++ y1 ++ y2 ++ y3 ++ r3 ++ r4 ++ sc34).count w) →
      ∀ q ∈ sub, st14.basis q = st13.basis q := fun sub hle q hq =>
    h14_fr q (fun he => W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd hle (by simp : one ∈ [one]) (he ▸ hq))
  refine ⟨by rw [hp14, hp13, hp12, hp11, hp10, hp9, hp8, hp7, hp6, hp5, hp4, hp3, hp2, hp1], ?_, ?_, ?_, ?_⟩
  · intro q hq
    rw [h14_disj r3 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq,
        h13_disj r3 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq,
        h12_disj r3 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq,
        h11_disj r3 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq, h10_r30 q hq]
  · intro q hq
    rw [h14_disj r4 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq,
        h13_disj r4 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq,
        h12_disj r4 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq,
        h11_disj r4 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq,
        h10_disj r4 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hq, hst9_r40 q hq]
  · intro q hq
    have hqm : q ∈ [one] ++ u0 ++ u1 ++ g2 ++ [sgnM2] ++ [r4Top] ++ rem34 :=
      count_mem_of_le (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) hq
    simp only [List.mem_append, List.mem_singleton] at hqm
    rcases hqm with (((((rfl | hu0m) | hu1m) | hg2m) | rfl) | rfl) | hremm
    · rw [h14_one]
      have h131 : st13.basis one = st1.basis one :=
        (((((((((((h13_disj [one] (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) one (by simp)).trans
          (h12_disj [one] (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) one (by simp))).trans
          (h11_disj [one] (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) one (by simp))).trans
          (h10_disj [one] (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) one (by simp))).trans
          (h9_disj [one] (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) one (by simp))).trans
          (h8_disj [one] (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) one (by simp))).trans
          (h7_disj [one] (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) one (by simp))).trans
          (h6_disj [one] (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) one (by simp))).trans
          (h5_disj [one] (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) one (by simp))).trans
          (h4_disj [one] (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) one (by simp))).trans
          (h3_disj [one] (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) one (by simp))).trans
          (h2_disj [one] (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) one (by simp))
      rw [h131, hst1_one]; rfl
    · rw [h14_disj u0 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hu0m, h13_u00 q hu0m]
    · rw [h14_disj u1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hu1m,
          h13_disj u1 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hu1m, h12_u10 q hu1m]
    · rw [h14_disj g2 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hg2m,
          h13_disj g2 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hg2m,
          h12_disj g2 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hg2m, h11_g20 q hg2m]
    · rw [h14_disj [sgnM2] (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) sgnM2 (by simp),
          h13_disj [sgnM2] (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) sgnM2 (by simp),
          h12_disj [sgnM2] (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) sgnM2 (by simp),
          h11_disj [sgnM2] (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) sgnM2 (by simp),
          h10_disj [sgnM2] (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) sgnM2 (by simp),
          h9_disj [sgnM2] (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) sgnM2 (by simp),
          h8_sgn0]
    · rw [h14_disj [r4Top] (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) r4Top (by simp),
          h13_disj [r4Top] (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) r4Top (by simp),
          h12_disj [r4Top] (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) r4Top (by simp),
          h11_disj [r4Top] (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) r4Top (by simp),
          h10_disj [r4Top] (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) r4Top (by simp),
          h9_disj [r4Top] (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) r4Top (by simp),
          h8_disj [r4Top] (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) r4Top (by simp),
          h7_disj [r4Top] (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) r4Top (by simp),
          h6_r4f0 r4Top (by simp)]
    · rw [h14_disj rem34 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hremm,
          h13_disj rem34 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hremm,
          h12_disj rem34 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hremm,
          h11_disj rem34 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hremm,
          h10_disj rem34 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hremm,
          h9_disj rem34 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hremm,
          h8_disj rem34 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hremm,
          h7_disj rem34 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hremm,
          h6_disj rem34 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hremm,
          h5_disj rem34 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hremm,
          h4_disj rem34 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hremm,
          h3_disj rem34 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hremm,
          h2_disj rem34 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hremm,
          h1_disj rem34 (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega) q hremm,
          hsc_0 q hq]
  · intro q hq
    simp only [List.mem_append, not_or] at hq
    have hq_sc : ∀ sub : List Wire, (∀ w, sub.count w ≤ sc34.count w) → q ∉ sub := fun sub hle hm =>
      hq.2 (count_mem_of_le hle hm)
    have hq_r4f : q ∉ r4 ++ [r4Top] := fun hm => by
      simp only [List.mem_append, List.mem_singleton] at hm
      rcases hm with h | rfl
      · exact hq.1.2 h
      · exact hq_sc [r4Top] (fun w => by have _c0 := hcnt w; clear * - _c0; omega) (by simp)
    rw [h14_fr q (fun he => hq_sc [one] (fun w => by have _c0 := hcnt w; clear * - _c0; omega) (by simp [he])),
        h13_fr q (hq_sc u0 (fun w => by have _c0 := hcnt w; clear * - _c0; omega)),
        h12_fr q (hq_sc u1 (fun w => by have _c0 := hcnt w; clear * - _c0; omega)),
        h11_fr q (hq_sc g2 (fun w => by have _c0 := hcnt w; clear * - _c0; omega)),
        h10_fr q hq.1.1,
        h9_fr q (hq_sc g2 (fun w => by have _c0 := hcnt w; clear * - _c0; omega)),
        h8_fr q (hq_sc (g2 ++ [sgnM2]) (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)),
        h7_fr q (hq_sc u0 (fun w => by have _c0 := hcnt w; clear * - _c0; omega)),
        h6_fr q hq_r4f,
        h5_fr q (hq_sc u0 (fun w => by have _c0 := hcnt w; clear * - _c0; omega)),
        h4_fr q (hq_sc (g2 ++ [sgnM2]) (fun w => by have _c0 := hcnt w; simp only [List.count_append]; clear * - _c0; omega)),
        h3_fr q (hq_sc u1 (fun w => by have _c0 := hcnt w; clear * - _c0; omega)),
        h2_fr q (hq_sc u0 (fun w => by have _c0 := hcnt w; clear * - _c0; omega)),
        h1_fr q (fun he => hq_sc [one] (fun w => by have _c0 := hcnt w; clear * - _c0; omega) (by simp [he]))]

/-- Complete Stage 1 specification for `toom4LeavesMakeOpt`. -/
theorem toom4LeavesMakeOpt_spec (M : List Wire) (L : LeafRegs) (pFree : Pool)
    (hnd : (M ++ W4_Toom4_Sem7a.leafRegsWires L ++ pFree).Nodup)
    (hM : M.length = 255) (hL : W4_Toom4_Sem7a.LeafRegsLen L) (hp : 82 ≤ pFree.length)
    (s0 : State) (m : List Bool)
    (hL0 : W4_Toom4_Sem.AllZero (W4_Toom4_Sem7a.leafRegsWires L) s0.basis)
    (hp0 : W4_Toom4_Sem.AllZero pFree s0.basis) :
    let out := run (toom4LeavesMakeOpt M L pFree) m s0
    let mVal := regValue M s0.basis
    out.phase = s0.phase ∧
    W4_Toom4_Sem7a.LeafValues (W4_Toom4_Sem7a.y0rOf mVal) (W4_Toom4_Sem7a.y1Of mVal)
      (W4_Toom4_Sem7a.y2Of mVal) (W4_Toom4_Sem7a.y3Of mVal) L out.basis ∧
    W4_Toom4_Sem.AllZero pFree out.basis ∧
    ∀ q, q ∉ W4_Toom4_Sem7a.leafRegsWires L ++ pFree → out.basis q = s0.basis q := by
  unfold toom4LeavesMakeOpt; dsimp only
  obtain ⟨hr0, hr1, hr2, hr3, hr4, hr5, hr6⟩ := hL
  obtain ⟨hy0r, hy1, hy2, hy3, hMcnt, hv0, hv1, hv2, hv3, _, _⟩ :=
    W4_Toom4_Sem7a.M_limbs_spec M hM s0.basis
  set y0r := slice M 0 63
  set y1 := slice M 63 127
  set y2 := slice M 127 191
  set y3 := slice M 191 255
  set sc5 := L.r0Hi ++ L.r1 ++ L.r2 ++ L.r3 ++ L.r4 ++ L.r6Hi ++ pFree
  set sc162 := L.r0Hi ++ L.r3 ++ L.r4 ++ pFree
  set sc34 := L.r0Hi ++ pFree
  have hLw : ∀ w, (W4_Toom4_Sem7a.leafRegsWires L).count w =
      L.r0Hi.count w + L.r1.count w + L.r2.count w + L.r3.count w + L.r4.count w + L.r5.count w + L.r6Hi.count w := by
    intro w; simp only [W4_Toom4_Sem7a.leafRegsWires, List.count_append]
  have hAll0 : W4_Toom4_Sem.AllZero (W4_Toom4_Sem7a.leafRegsWires L ++ pFree) s0.basis := fun q hq =>
    (List.mem_append.mp hq).elim (hL0 q) (hp0 q)
  obtain ⟨m_pre2, m0, hr⟩ := run_append2 _ _ m s0; rw [hr]; clear hr
  obtain ⟨m_pre1, m34, hr⟩ := run_append2 _ _ m_pre2 s0; rw [hr]; clear hr
  obtain ⟨m5, m162, hr⟩ := run_append2 _ _ m_pre1 s0; rw [hr]; clear hr
  -- 1. R5
  have hnd5 : (y0r ++ y1 ++ y2 ++ y3 ++ L.r5 ++ sc5).Nodup :=
    nodup_of_count_le hnd (fun w => by have _c0 := hMcnt w; have _c1 := hLw w; simp only [sc5, List.count_append] at _c0 _c1 ⊢; clear * - _c0 _c1; omega)
  obtain ⟨hp5, h5_r5, h5_sc0, h5_fr⟩ := makeR5Opt_spec y0r y1 y2 y3 L.r5 sc5 hnd5 hy0r hy1 hy2 hy3 hr5
    (by simp only [sc5, List.length_append, hr0, hr1, hr2, hr3, hr4, hr6]; omega) s0 m5
    (allZero_of_count_le (fun w => by have _c0 := hLw w; simp only [List.count_append]; clear * - _c0; omega) hAll0)
    (allZero_of_count_le (fun w => by have _c0 := hLw w; simp only [sc5, List.count_append]; clear * - _c0; omega) hAll0)
  generalize run (makeR5Opt y0r y1 y2 y3 L.r5 sc5) m5 s0 = s1 at *
  have hs1_M : ∀ q ∈ M, s1.basis q = s0.basis q := fun q hq =>
    h5_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by
      have := hLw w; simp only [sc5, List.count_append] at *; omega) hq)
  -- 2. (R1, R6, R2)
  have hnd162 : (y0r ++ y1 ++ y2 ++ y3 ++ L.r1 ++ L.r2 ++ L.r6Hi ++ sc162).Nodup :=
    nodup_of_count_le hnd (fun w => by have _c0 := hMcnt w; have _c1 := hLw w; simp only [sc162, List.count_append] at _c0 _c1 ⊢; clear * - _c0 _c1; omega)
  obtain ⟨hp162, h162_r1, h162_r2, h162_r6, h162_sc0, h162_fr⟩ := makeR162Opt_spec y0r y1 y2 y3 L.r1 L.r2 L.r6Hi sc162
    hnd162 hy0r hy1 hy2 hy3 hr1 hr2 hr6
    (by simp only [sc162, List.length_append, hr0, hr3, hr4]; omega) s1 m162
    (allZero_of_count_le (fun w => by simp only [sc5, List.count_append]; clear * -; omega) h5_sc0)
    (allZero_of_count_le (fun w => by simp only [sc5, List.count_append]; clear * -; omega) h5_sc0)
    (allZero_of_count_le (fun w => by simp only [sc5, List.count_append]; clear * -; omega) h5_sc0)
    (allZero_of_count_le (fun w => by simp only [sc5, sc162, List.count_append]; clear * -; omega) h5_sc0)
  generalize run (makeR162Opt y0r y1 y2 y3 L.r1 L.r2 L.r6Hi sc162) m162 s1 = s2 at *
  have hs2_M : ∀ q ∈ M, s2.basis q = s0.basis q := fun q hq =>
    (h162_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by
      have := hLw w; simp only [sc162, List.count_append] at *; omega) hq)).trans (hs1_M q hq)
  -- 3. (R3, R4)
  have hnd34 : (y0r ++ y1 ++ y2 ++ y3 ++ L.r3 ++ L.r4 ++ sc34).Nodup :=
    nodup_of_count_le hnd (fun w => by have _c0 := hMcnt w; have _c1 := hLw w; simp only [sc34, List.count_append] at _c0 _c1 ⊢; clear * - _c0 _c1; omega)
  obtain ⟨hp34, h34_r3, h34_r4, h34_sc0, h34_fr⟩ := makeR34Opt_spec y0r y1 y2 y3 L.r3 L.r4 sc34 hnd34 hy0r hy1 hy2 hy3 hr3 hr4
    (by simp only [sc34, List.length_append, hr0]; omega) s2 m34
    (allZero_of_count_le (fun w => by simp only [sc162, List.count_append]; clear * -; omega) h162_sc0)
    (allZero_of_count_le (fun w => by simp only [sc162, List.count_append]; clear * -; omega) h162_sc0)
    (allZero_of_count_le (fun w => by simp only [sc162, sc34, List.count_append]; clear * -; omega) h162_sc0)
  generalize run (makeR34Opt y0r y1 y2 y3 L.r3 L.r4 sc34) m34 s2 = s3 at *
  have hs3_M : ∀ q ∈ M, s3.basis q = s0.basis q := fun q hq =>
    (h34_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by
      have := hLw w; simp only [sc34, List.count_append] at *; omega) hq)).trans (hs2_M q hq)
  -- 4. R0
  have hnd0 : (y0r ++ L.r0Hi ++ pFree).Nodup :=
    nodup_of_count_le hnd (fun w => by have _c0 := hMcnt w; have _c1 := hLw w; simp only [List.count_append] at _c0 _c1 ⊢; clear * - _c0 _c1; omega)
  have hR0 := directSquareMake_oddStripped_spec y0r L.r0Hi pFree hnd0 (by omega) (by omega) (by omega) s3 m0
    (allZero_of_count_le (fun w => by simp only [sc34, List.count_append]; clear * -; omega) h34_sc0)
    (allZero_of_count_le (fun w => by simp only [sc34, List.count_append]; clear * -; omega) h34_sc0)
  obtain ⟨hp0s, h0_r0, _, h0_fr⟩ := hR0
  generalize run (directSquareMake y0r L.r0Hi true pFree).1 m0 s3 = s4 at *
  -- Limb congruences
  have hy_s1 : regValue y0r s1.basis = W4_Toom4_Sem7a.y0rOf (regValue M s0.basis) ∧
      regValue y1 s1.basis = W4_Toom4_Sem7a.y1Of (regValue M s0.basis) ∧
      regValue y2 s1.basis = W4_Toom4_Sem7a.y2Of (regValue M s0.basis) ∧
      regValue y3 s1.basis = W4_Toom4_Sem7a.y3Of (regValue M s0.basis) :=
    ⟨(regValue_congr y0r _ _ (fun q hq => hs1_M q (count_mem_of_le (fun w => by have _c0 := hMcnt w; clear * - _c0; omega) hq))).trans hv0,
     (regValue_congr y1 _ _ (fun q hq => hs1_M q (count_mem_of_le (fun w => by have _c0 := hMcnt w; clear * - _c0; omega) hq))).trans hv1,
     (regValue_congr y2 _ _ (fun q hq => hs1_M q (count_mem_of_le (fun w => by have _c0 := hMcnt w; clear * - _c0; omega) hq))).trans hv2,
     (regValue_congr y3 _ _ (fun q hq => hs1_M q (count_mem_of_le (fun w => by have _c0 := hMcnt w; clear * - _c0; omega) hq))).trans hv3⟩
  have hy_s2 : regValue y0r s2.basis = W4_Toom4_Sem7a.y0rOf (regValue M s0.basis) ∧
      regValue y1 s2.basis = W4_Toom4_Sem7a.y1Of (regValue M s0.basis) ∧
      regValue y2 s2.basis = W4_Toom4_Sem7a.y2Of (regValue M s0.basis) ∧
      regValue y3 s2.basis = W4_Toom4_Sem7a.y3Of (regValue M s0.basis) :=
    ⟨(regValue_congr y0r _ _ (fun q hq => hs2_M q (count_mem_of_le (fun w => by have _c0 := hMcnt w; clear * - _c0; omega) hq))).trans hv0,
     (regValue_congr y1 _ _ (fun q hq => hs2_M q (count_mem_of_le (fun w => by have _c0 := hMcnt w; clear * - _c0; omega) hq))).trans hv1,
     (regValue_congr y2 _ _ (fun q hq => hs2_M q (count_mem_of_le (fun w => by have _c0 := hMcnt w; clear * - _c0; omega) hq))).trans hv2,
     (regValue_congr y3 _ _ (fun q hq => hs2_M q (count_mem_of_le (fun w => by have _c0 := hMcnt w; clear * - _c0; omega) hq))).trans hv3⟩
  have hy_s3 : regValue y0r s3.basis = W4_Toom4_Sem7a.y0rOf (regValue M s0.basis) :=
    (regValue_congr y0r _ _ (fun q hq => hs3_M q (count_mem_of_le (fun w => by have _c0 := hMcnt w; clear * - _c0; omega) hq))).trans hv0
  refine ⟨by rw [hp0s, hp34, hp162, hp5], ?_, ?_, ?_⟩
  · -- LeafValues
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [h0_r0, hy_s3, sq]
    · rw [regValue_congr L.r1 _ _ (fun q hq =>
        (h0_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hLw w; simp only [List.count_append]; clear * - _c0; omega) hq)).trans
        (h34_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hLw w; simp only [sc34, List.count_append]; clear * - _c0; omega) hq))),
        h162_r1, hy_s1.1, hy_s1.2.1, hy_s1.2.2.1, hy_s1.2.2.2]
    · rw [regValue_congr L.r2 _ _ (fun q hq =>
        (h0_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hLw w; simp only [List.count_append]; clear * - _c0; omega) hq)).trans
        (h34_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hLw w; simp only [sc34, List.count_append]; clear * - _c0; omega) hq))),
        h162_r2, hy_s1.1, hy_s1.2.1, hy_s1.2.2.1, hy_s1.2.2.2]
    · rw [regValue_congr L.r3 _ _ (fun q hq =>
        h0_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hLw w; simp only [List.count_append]; clear * - _c0; omega) hq)),
        h34_r3, hy_s2.1, hy_s2.2.1, hy_s2.2.2.1, hy_s2.2.2.2]
    · rw [regValue_congr L.r4 _ _ (fun q hq =>
        h0_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hLw w; simp only [List.count_append]; clear * - _c0; omega) hq)),
        h34_r4, hy_s2.1, hy_s2.2.1, hy_s2.2.2.1, hy_s2.2.2.2]
    · rw [regValue_congr L.r5 _ _ (fun q hq =>
        ((h0_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hLw w; simp only [List.count_append]; clear * - _c0; omega) hq)).trans
          (h34_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hLw w; simp only [sc34, List.count_append]; clear * - _c0; omega) hq))).trans
          (h162_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hLw w; simp only [sc162, List.count_append]; clear * - _c0; omega) hq))),
        h5_r5, hv0, hv1, hv2, hv3]
    · rw [regValue_congr L.r6Hi _ _ (fun q hq =>
        (h0_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hLw w; simp only [List.count_append]; clear * - _c0; omega) hq)).trans
          (h34_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hLw w; simp only [sc34, List.count_append]; clear * - _c0; omega) hq))),
        h162_r6, hy_s1.2.2.2]
  · intro q hq
    rw [h0_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hLw w; simp only [List.count_append]; clear * - _c0; omega) hq)]
    exact h34_sc0 q (List.mem_append_right _ hq)
  · intro q hq
    have hq_sub : ∀ sub : List Wire, (∀ w, sub.count w ≤ (W4_Toom4_Sem7a.leafRegsWires L ++ pFree).count w) → q ∉ sub :=
      fun sub hle hm => hq (count_mem_of_le hle hm)
    rw [h0_fr q (hq_sub L.r0Hi (fun w => by have _c0 := hLw w; simp only [List.count_append]; clear * - _c0; omega)),
        h34_fr q (hq_sub (L.r3 ++ L.r4 ++ sc34) (fun w => by have _c0 := hLw w; simp only [sc34, List.count_append]; clear * - _c0; omega)),
        h162_fr q (hq_sub (L.r1 ++ L.r2 ++ L.r6Hi ++ sc162) (fun w => by have _c0 := hLw w; simp only [sc162, List.count_append]; clear * - _c0; omega)),
        h5_fr q (hq_sub (L.r5 ++ sc5) (fun w => by have _c0 := hLw w; simp only [sc5, List.count_append]; clear * - _c0; omega))]

/-- Complete Stage 9 specification for `toom4LeavesClearOpt`. -/
theorem toom4LeavesClearOpt_spec (M : List Wire) (L : LeafRegs) (pFree : Pool)
    (hnd : (M ++ W4_Toom4_Sem7a.leafRegsWires L ++ pFree).Nodup)
    (hM : M.length = 255) (hL : W4_Toom4_Sem7a.LeafRegsLen L) (hp : 82 ≤ pFree.length)
    (s0 : State) (m : List Bool)
    (hLv : W4_Toom4_Sem7a.LeafValues (W4_Toom4_Sem7a.y0rOf (regValue M s0.basis))
      (W4_Toom4_Sem7a.y1Of (regValue M s0.basis))
      (W4_Toom4_Sem7a.y2Of (regValue M s0.basis))
      (W4_Toom4_Sem7a.y3Of (regValue M s0.basis)) L s0.basis)
    (hp0 : W4_Toom4_Sem.AllZero pFree s0.basis) :
    let out := run (toom4LeavesClearOpt M L pFree) m s0
    out.phase = s0.phase ∧
    W4_Toom4_Sem.AllZero (W4_Toom4_Sem7a.leafRegsWires L ++ pFree) out.basis ∧
    ∀ q, q ∉ W4_Toom4_Sem7a.leafRegsWires L ++ pFree → out.basis q = s0.basis q := by
  unfold toom4LeavesClearOpt; dsimp only
  obtain ⟨hr0, hr1, hr2, hr3, hr4, hr5, hr6⟩ := hL
  obtain ⟨hLv0, hLv1, hLv2, hLv3, hLv4, hLv5, hLv6⟩ := hLv
  obtain ⟨hy0r, hy1, hy2, hy3, hMcnt, hv0, hv1, hv2, hv3, _, _⟩ :=
    W4_Toom4_Sem7a.M_limbs_spec M hM s0.basis
  set y0r := slice M 0 63
  set y1 := slice M 63 127
  set y2 := slice M 127 191
  set y3 := slice M 191 255
  set sc34 := L.r0Hi ++ pFree
  set sc162 := L.r0Hi ++ L.r3 ++ L.r4 ++ pFree
  set sc5 := L.r0Hi ++ L.r1 ++ L.r2 ++ L.r3 ++ L.r4 ++ L.r6Hi ++ pFree
  have hLw : ∀ w, (W4_Toom4_Sem7a.leafRegsWires L).count w =
      L.r0Hi.count w + L.r1.count w + L.r2.count w + L.r3.count w + L.r4.count w + L.r5.count w + L.r6Hi.count w := by
    intro w; simp only [W4_Toom4_Sem7a.leafRegsWires, List.count_append]
  obtain ⟨m_pre2, m5, hr⟩ := run_append2 _ _ m s0; rw [hr]; clear hr
  obtain ⟨m_pre1, m261, hr⟩ := run_append2 _ _ m_pre2 s0; rw [hr]; clear hr
  obtain ⟨m0, m43, hr⟩ := run_append2 _ _ m_pre1 s0; rw [hr]; clear hr
  -- 1. Clear R0
  have hnd0 : (y0r ++ L.r0Hi ++ pFree).Nodup :=
    nodup_of_count_le hnd (fun w => by have _c0 := hMcnt w; have _c1 := hLw w; simp only [List.count_append] at _c0 _c1 ⊢; clear * - _c0 _c1; omega)
  have hR0 := directSquareClear_oddStripped_spec y0r L.r0Hi pFree hnd0 (by omega) (by omega) (by omega) s0 m0
    (by rw [hv0, sq]; exact hLv0) hp0
  obtain ⟨hp0s, h0_r00, _, h0_fr⟩ := hR0
  generalize run (directSquareClear y0r L.r0Hi true pFree).1 m0 s0 = s1 at *
  have hs1_sc340 : W4_Toom4_Sem.AllZero sc34 s1.basis := fun q hq => by
    simp only [sc34, List.mem_append] at hq
    rcases hq with h | h
    · exact h0_r00 q h
    · rw [h0_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hLw w; simp only [List.count_append]; clear * - _c0; omega) h)]
      exact hp0 q h
  have hs1_M : ∀ q ∈ M, s1.basis q = s0.basis q := fun q hq =>
    h0_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hLw w; simp only [List.count_append]; clear * - _c0; omega) hq)
  have hy_s1 : regValue y0r s1.basis = W4_Toom4_Sem7a.y0rOf (regValue M s0.basis) ∧
      regValue y1 s1.basis = W4_Toom4_Sem7a.y1Of (regValue M s0.basis) ∧
      regValue y2 s1.basis = W4_Toom4_Sem7a.y2Of (regValue M s0.basis) ∧
      regValue y3 s1.basis = W4_Toom4_Sem7a.y3Of (regValue M s0.basis) :=
    ⟨(regValue_congr y0r _ _ (fun q hq => hs1_M q (count_mem_of_le (fun w => by have _c0 := hMcnt w; clear * - _c0; omega) hq))).trans hv0,
     (regValue_congr y1 _ _ (fun q hq => hs1_M q (count_mem_of_le (fun w => by have _c0 := hMcnt w; clear * - _c0; omega) hq))).trans hv1,
     (regValue_congr y2 _ _ (fun q hq => hs1_M q (count_mem_of_le (fun w => by have _c0 := hMcnt w; clear * - _c0; omega) hq))).trans hv2,
     (regValue_congr y3 _ _ (fun q hq => hs1_M q (count_mem_of_le (fun w => by have _c0 := hMcnt w; clear * - _c0; omega) hq))).trans hv3⟩
  -- 2. Clear (R4, R3)
  have hnd34 : (y0r ++ y1 ++ y2 ++ y3 ++ L.r3 ++ L.r4 ++ sc34).Nodup :=
    nodup_of_count_le hnd (fun w => by have _c0 := hMcnt w; have _c1 := hLw w; simp only [sc34, List.count_append] at _c0 _c1 ⊢; clear * - _c0 _c1; omega)
  obtain ⟨hp43, h43_r30, h43_r40, h43_sc0, h43_fr⟩ := clearR43Opt_spec y0r y1 y2 y3 L.r3 L.r4 sc34 hnd34 hy0r hy1 hy2 hy3 hr3 hr4
    (by simp only [sc34, List.length_append, hr0]; omega) s1 m43
    (by rw [regValue_congr L.r3 _ _ (fun q hq => h0_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hLw w; simp only [List.count_append]; clear * - _c0; omega) hq)),
            hy_s1.1, hy_s1.2.1, hy_s1.2.2.1, hy_s1.2.2.2]; exact hLv3)
    (by rw [regValue_congr L.r4 _ _ (fun q hq => h0_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hLw w; simp only [List.count_append]; clear * - _c0; omega) hq)),
            hy_s1.1, hy_s1.2.1, hy_s1.2.2.1, hy_s1.2.2.2]; exact hLv4)
    hs1_sc340
  generalize run (clearR43Opt y0r y1 y2 y3 L.r3 L.r4 sc34) m43 s1 = s2 at *
  have hs2_sc1620 : W4_Toom4_Sem.AllZero sc162 s2.basis := fun q hq => by
    simp only [sc162, List.mem_append] at hq
    rcases hq with ((h | h) | h) | h
    · exact h43_sc0 q (List.mem_append_left _ h)
    · exact h43_r30 q h
    · exact h43_r40 q h
    · exact h43_sc0 q (List.mem_append_right _ h)
  have hs2_M : ∀ q ∈ M, s2.basis q = s0.basis q := fun q hq =>
    (h43_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hLw w; simp only [sc34, List.count_append]; clear * - _c0; omega) hq)).trans (hs1_M q hq)
  have hy_s2 : regValue y0r s2.basis = W4_Toom4_Sem7a.y0rOf (regValue M s0.basis) ∧
      regValue y1 s2.basis = W4_Toom4_Sem7a.y1Of (regValue M s0.basis) ∧
      regValue y2 s2.basis = W4_Toom4_Sem7a.y2Of (regValue M s0.basis) ∧
      regValue y3 s2.basis = W4_Toom4_Sem7a.y3Of (regValue M s0.basis) :=
    ⟨(regValue_congr y0r _ _ (fun q hq => hs2_M q (count_mem_of_le (fun w => by have _c0 := hMcnt w; clear * - _c0; omega) hq))).trans hv0,
     (regValue_congr y1 _ _ (fun q hq => hs2_M q (count_mem_of_le (fun w => by have _c0 := hMcnt w; clear * - _c0; omega) hq))).trans hv1,
     (regValue_congr y2 _ _ (fun q hq => hs2_M q (count_mem_of_le (fun w => by have _c0 := hMcnt w; clear * - _c0; omega) hq))).trans hv2,
     (regValue_congr y3 _ _ (fun q hq => hs2_M q (count_mem_of_le (fun w => by have _c0 := hMcnt w; clear * - _c0; omega) hq))).trans hv3⟩
  -- 3. Clear (R2, R6, R1)
  have hnd162 : (y0r ++ y1 ++ y2 ++ y3 ++ L.r1 ++ L.r2 ++ L.r6Hi ++ sc162).Nodup :=
    nodup_of_count_le hnd (fun w => by have _c0 := hMcnt w; have _c1 := hLw w; simp only [sc162, List.count_append] at _c0 _c1 ⊢; clear * - _c0 _c1; omega)
  obtain ⟨hp261, h261_r10, h261_r20, h261_r60, h261_sc0, h261_fr⟩ := clearR261Opt_spec y0r y1 y2 y3 L.r1 L.r2 L.r6Hi sc162
    hnd162 hy0r hy1 hy2 hy3 hr1 hr2 hr6
    (by simp only [sc162, List.length_append, hr0, hr3, hr4]; omega) s2 m261
    (by rw [regValue_congr L.r1 _ _ (fun q hq =>
          (h43_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hLw w; simp only [sc34, List.count_append]; clear * - _c0; omega) hq)).trans
          (h0_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hLw w; simp only [List.count_append]; clear * - _c0; omega) hq))),
        hy_s2.1, hy_s2.2.1, hy_s2.2.2.1, hy_s2.2.2.2]; exact hLv1)
    (by rw [regValue_congr L.r2 _ _ (fun q hq =>
          (h43_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hLw w; simp only [sc34, List.count_append]; clear * - _c0; omega) hq)).trans
          (h0_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hLw w; simp only [List.count_append]; clear * - _c0; omega) hq))),
        hy_s2.1, hy_s2.2.1, hy_s2.2.2.1, hy_s2.2.2.2]; exact hLv2)
    (by rw [regValue_congr L.r6Hi _ _ (fun q hq =>
          (h43_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hLw w; simp only [sc34, List.count_append]; clear * - _c0; omega) hq)).trans
          (h0_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hLw w; simp only [List.count_append]; clear * - _c0; omega) hq))),
        hy_s2.2.2.2]; exact hLv6)
    hs2_sc1620
  generalize run (clearR261Opt y0r y1 y2 y3 L.r1 L.r2 L.r6Hi sc162) m261 s2 = s3 at *
  have hs3_sc50 : W4_Toom4_Sem.AllZero sc5 s3.basis := fun q hq => by
    simp only [sc5, List.mem_append] at hq
    rcases hq with (((((h | h) | h) | h) | h) | h) | h
    · exact h261_sc0 q (by simp [sc162, h])
    · exact h261_r10 q h
    · exact h261_r20 q h
    · exact h261_sc0 q (by simp [sc162, h])
    · exact h261_sc0 q (by simp [sc162, h])
    · exact h261_r60 q h
    · exact h261_sc0 q (by simp [sc162, h])
  have hs3_M : ∀ q ∈ M, s3.basis q = s0.basis q := fun q hq =>
    (h261_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hLw w; simp only [sc162, List.count_append]; clear * - _c0; omega) hq)).trans (hs2_M q hq)
  have hy_s3 : regValue y0r s3.basis = W4_Toom4_Sem7a.y0rOf (regValue M s0.basis) ∧
      regValue y1 s3.basis = W4_Toom4_Sem7a.y1Of (regValue M s0.basis) ∧
      regValue y2 s3.basis = W4_Toom4_Sem7a.y2Of (regValue M s0.basis) ∧
      regValue y3 s3.basis = W4_Toom4_Sem7a.y3Of (regValue M s0.basis) :=
    ⟨(regValue_congr y0r _ _ (fun q hq => hs3_M q (count_mem_of_le (fun w => by have _c0 := hMcnt w; clear * - _c0; omega) hq))).trans hv0,
     (regValue_congr y1 _ _ (fun q hq => hs3_M q (count_mem_of_le (fun w => by have _c0 := hMcnt w; clear * - _c0; omega) hq))).trans hv1,
     (regValue_congr y2 _ _ (fun q hq => hs3_M q (count_mem_of_le (fun w => by have _c0 := hMcnt w; clear * - _c0; omega) hq))).trans hv2,
     (regValue_congr y3 _ _ (fun q hq => hs3_M q (count_mem_of_le (fun w => by have _c0 := hMcnt w; clear * - _c0; omega) hq))).trans hv3⟩
  -- 4. Clear R5
  have hnd5 : (y0r ++ y1 ++ y2 ++ y3 ++ L.r5 ++ sc5).Nodup :=
    nodup_of_count_le hnd (fun w => by have _c0 := hMcnt w; have _c1 := hLw w; simp only [sc5, List.count_append] at _c0 _c1 ⊢; clear * - _c0 _c1; omega)
  obtain ⟨hp5, h5_r50, h5_sc0, h5_fr⟩ := clearR5Opt_spec y0r y1 y2 y3 L.r5 sc5 hnd5 hy0r hy1 hy2 hy3 hr5
    (by simp only [sc5, List.length_append, hr0, hr1, hr2, hr3, hr4, hr6]; omega) s3 m5
    (by rw [regValue_congr L.r5 _ _ (fun q hq =>
          ((h261_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hLw w; simp only [sc162, List.count_append]; clear * - _c0; omega) hq)).trans
            (h43_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hLw w; simp only [sc34, List.count_append]; clear * - _c0; omega) hq))).trans
            (h0_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _c0 := hLw w; simp only [List.count_append]; clear * - _c0; omega) hq))),
        hy_s3.1, hy_s3.2.1, hy_s3.2.2.1, hy_s3.2.2.2]; exact hLv5)
    hs3_sc50
  refine ⟨by rw [hp5, hp261, hp43, hp0s], ?_, ?_⟩
  · intro q hq
    have hqm : q ∈ L.r5 ++ sc5 :=
      count_mem_of_le (fun w => by have _c0 := hLw w; simp only [sc5, List.count_append]; clear * - _c0; omega) hq
    simp only [List.mem_append] at hqm
    rcases hqm with h | h
    · exact h5_r50 q h
    · exact h5_sc0 q h
  · intro q hq
    have hq_sub : ∀ sub : List Wire, (∀ w, sub.count w ≤ (W4_Toom4_Sem7a.leafRegsWires L ++ pFree).count w) → q ∉ sub :=
      fun sub hle hm => hq (count_mem_of_le hle hm)
    rw [h5_fr q (hq_sub (L.r5 ++ sc5) (fun w => by have _c0 := hLw w; simp only [sc5, List.count_append]; clear * - _c0; omega)),
        h261_fr q (hq_sub (L.r1 ++ L.r2 ++ L.r6Hi ++ sc162) (fun w => by have _c0 := hLw w; simp only [sc162, List.count_append]; clear * - _c0; omega)),
        h43_fr q (hq_sub (L.r3 ++ L.r4 ++ sc34) (fun w => by have _c0 := hLw w; simp only [sc34, List.count_append]; clear * - _c0; omega)),
        h0_fr q (hq_sub L.r0Hi (fun w => by have _c0 := hLw w; simp only [List.count_append]; clear * - _c0; omega))]

/-! ## Section 5: `coreO24_Opt` Definition & Complete End-to-End `CoreToom4Spec` Proof -/

/-- Exact `(leafRegs, p37, leafRegsBack, p44)` tuple extracted from stock `buildToom4CoreParts`. -/
def toom4LeafRegs : LeafRegs :=
  (toom4LeavesMake toom4M cleanPool1005).2.2.1

def toom4P37 : Pool :=
  (toom4LeavesMake toom4M cleanPool1005).2.2.2

def toom4BackTupleOf (out M : List Wire) (G : Wire) (pool : Pool)
    (pb : Nat) (kb : Bool) : LeafRegs × Pool :=
  let y3_0 := (M.drop 191).headD 0
  let (_, _, leafRegs, p37) := toom4LeavesMake M pool
  let (_, iRegs, iKept, p38) := toom4InterpFwd y3_0 leafRegs p37
  let (_, cSt, p39) := toom4CascadeFwd y3_0 iRegs p38
  let (_, fSt, p40) := toom4FoldFwd iRegs cSt pb kb p39
  let (_, p41) := qprogTqCtrl G fSt.W_lo out p40
  let (_, p42) := toom4FoldRev fSt p41
  let (_, p43) := toom4CascadeRev y3_0 iRegs cSt p42
  let (_, leafRegsBack, p44) := toom4InterpRev y3_0 iRegs iKept p43
  (leafRegsBack, p44)

def toom4BackTuple : LeafRegs × Pool :=
  toom4BackTupleOf toom4Out toom4M toom4G cleanPool1005 4 true

def leavesMakeOpt : Program :=
  toom4LeavesMakeOpt toom4M toom4LeafRegs toom4P37

def leavesClearOpt : Program :=
  toom4LeavesClearOpt toom4M toom4BackTuple.1 toom4BackTuple.2

/-- Complete optimized `Q = 1,518` Toom-4 core:
    `leavesMakeOpt ++ toom4MidOptimized ++ leavesClearOpt` (net `-1,026 T` across `leavesMakeOpt` + `leavesClearOpt`,
    plus `-14 T` in `toom4MidOptimized`) = `43,980 T` (`1,026 T` below `optimizedCore3`, `1,040 T` below `coreO24_Toom4`). -/
def coreO24_Opt : Program :=
  leavesMakeOpt ++ toom4MidOptimized ++ leavesClearOpt

private def toom4MidOriginalOf (out M : List Wire) (G : Wire) (pool : Pool) : Program :=
  let pts := buildToom4CoreParts out M G pool 4 true
  pts.interpFwd ++ pts.cascadeFwd ++ pts.foldFwd ++ pts.qprogTq ++
    pts.foldRev ++ pts.cascadeRev ++ pts.interpRev

attribute [local irreducible] toom4LeavesMake toom4InterpFwd
  toom4CascadeFwd toom4FoldFwd qprogTqCtrl toom4FoldRev toom4CascadeRev toom4InterpRev
  toom4LeavesMakeOpt toom4LeavesClearOpt in
private theorem coreO24_Opt_spec_gen (out M : List Wire) (G : Wire) (pool : Pool)
    (midOpt : Program)
    (hMidSameRun : ∀ tape s, run midOpt tape s = run (toom4MidOriginalOf out M G pool) tape s)
    (hnd : (out ++ M ++ [G] ++ pool).Nodup)
    (hout : out.length = 256) (hM : M.length = 255) (hpoolLen : pool.length = 1005) :
    ∀ (X Mval : Nat) (Bc : Bool) (_hX : X < p) (_hM : Mval < 2 ^ 255)
      (s0 : State) (m : List Bool),
      s0.basis G = Bc →
      regValue out s0.basis = X →
      regValue M s0.basis = Mval →
      (∀ q ∈ pool, s0.basis q = false) →
      let coreP := toom4LeavesMakeOpt M (toom4LeavesMake M pool).2.2.1 (toom4LeavesMake M pool).2.2.2 ++
        midOpt ++
        toom4LeavesClearOpt M (toom4BackTupleOf out M G pool 4 true).1 (toom4BackTupleOf out M G pool 4 true).2
      (run coreP m s0).phase = s0.phase ∧
      regValue out (run coreP m s0).basis =
        p - 1 - ((X + p - (if Bc then ((2 * Mval + 1) * (2 * Mval + 1) + foldDelta) % p else 0)) % p) ∧
      ∀ q, q ∉ out → (run coreP m s0).basis q = s0.basis q := by
  intro X Mval Bc hX _hM s0 m hG hOut hMval hPool0
  dsimp only
  set y3_0 := (M.drop 191).headD 0
  obtain ⟨leavesMakeFull, mkProgs, leafRegs, p37, hMk⟩ :
      ∃ a b c d, toom4LeavesMake M pool = (a, b, c, d) := by
    rcases toom4LeavesMake M pool with ⟨a, b, c, d⟩; exact ⟨a, b, c, d, rfl⟩
  obtain ⟨pInterpF, iRegs, iKept, p38, hIF⟩ :
      ∃ a b c d, toom4InterpFwd y3_0 leafRegs p37 = (a, b, c, d) := by
    rcases toom4InterpFwd y3_0 leafRegs p37 with ⟨a, b, c, d⟩; exact ⟨a, b, c, d, rfl⟩
  obtain ⟨pCascF, cSt, p39, hCF⟩ :
      ∃ a b c, toom4CascadeFwd y3_0 iRegs p38 = (a, b, c) := by
    rcases toom4CascadeFwd y3_0 iRegs p38 with ⟨a, b, c⟩; exact ⟨a, b, c, rfl⟩
  obtain ⟨pFoldF, fSt, p40, hFF⟩ :
      ∃ a b c, toom4FoldFwd iRegs cSt 4 true p39 = (a, b, c) := by
    rcases toom4FoldFwd iRegs cSt 4 true p39 with ⟨a, b, c⟩; exact ⟨a, b, c, rfl⟩
  obtain ⟨pQp, p41, hQp⟩ :
      ∃ a b, qprogTqCtrl G fSt.W_lo out p40 = (a, b) := by
    rcases qprogTqCtrl G fSt.W_lo out p40 with ⟨a, b⟩; exact ⟨a, b, rfl⟩
  obtain ⟨pFoldR, p42, hFR⟩ :
      ∃ a b, toom4FoldRev fSt p41 = (a, b) := by
    rcases toom4FoldRev fSt p41 with ⟨a, b⟩; exact ⟨a, b, rfl⟩
  obtain ⟨pCascR, p43, hCR⟩ :
      ∃ a b, toom4CascadeRev y3_0 iRegs cSt p42 = (a, b) := by
    rcases toom4CascadeRev y3_0 iRegs cSt p42 with ⟨a, b⟩; exact ⟨a, b, rfl⟩
  obtain ⟨pInterpR, leafRegsBack, p44, hIR⟩ :
      ∃ a b c, toom4InterpRev y3_0 iRegs iKept p43 = (a, b, c) := by
    rcases toom4InterpRev y3_0 iRegs iKept p43 with ⟨a, b, c⟩; exact ⟨a, b, c, rfl⟩
  have hBack_eq : toom4BackTupleOf out M G pool 4 true = (leafRegsBack, p44) := by
    unfold toom4BackTupleOf; dsimp only; rw [hMk]; dsimp only; rw [hIF]; dsimp only
    rw [hCF]; dsimp only; rw [hFF]; dsimp only; rw [hQp]; dsimp only
    rw [hFR]; dsimp only; rw [hCR]; dsimp only; rw [hIR]
  have hMid_eq : toom4MidOriginalOf out M G pool =
      pInterpF ++ pCascF ++ (pFoldF ++ pQp ++ pFoldR) ++ pCascR ++ pInterpR := by
    unfold toom4MidOriginalOf buildToom4CoreParts
    dsimp only; rw [hMk]; dsimp only; rw [hIF]; dsimp only; rw [hCF]; dsimp only
    rw [hFF]; dsimp only; rw [hQp]; dsimp only; rw [hFR]; dsimp only
    rw [hCR]; dsimp only; rw [hIR]; dsimp only
    simp only [List.append_assoc]
  -- Extract structural properties of `(leafRegs, p37)` and `(iRegs, iKept, cSt, p39)` on dummy zero state
  let sZ : State := ⟨false, fun _ => false⟩
  have hzM : regValue M sZ.basis = 0 := (allZero_iff_regValue_zero M _).mp (fun _ _ => rfl)
  have hzP : W4_Toom4_Sem.AllZero pool sZ.basis := fun _ _ => rfl
  have hMkZ := W4_Toom4_Sem7a.toom4LeavesMake_spec M pool
    (nodup_of_count_le hnd (fun w => by simp only [List.count_append]; clear * -; omega)) hM (by omega) sZ [] hzP
  rw [hMk] at hMkZ; dsimp only at hMkZ
  obtain ⟨hL_len, hp37_l, hPerm1, _, hLvZ, hp37_0Z, hfr1Z⟩ := hMkZ
  have hy3_cnt : ∀ w, ([y3_0] : List Wire).count w ≤ M.count w :=
    (W4_Toom4_Sem7a.headD_drop_191_spec M hM sZ.basis).1
  have hy3_0Z : (run leavesMakeFull [] sZ).basis y3_0 = false := by
    rw [hfr1Z y3_0 (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by
      have := hy3_cnt w; simp only [List.count_append]; omega) (by simp : y3_0 ∈ [y3_0]))]
  have hIFZ := W4_Toom4_Sem7a.toom4InterpFwd_spec y3_0 leafRegs p37
    (nodup_of_count_le hnd (fun w => by
      have := hy3_cnt w; have := hPerm1.count_eq (a := w); simp only [List.count_append] at *; omega))
    hL_len (by omega) 0 0 0 0 (by decide) (by decide) (by decide) (by decide)
    (run leavesMakeFull [] sZ) [] (by rw [hy3_0Z]; rfl)
    (by simpa only [hzM, W4_Toom4_Sem7a.y0rOf, W4_Toom4_Sem7a.y1Of, W4_Toom4_Sem7a.y2Of, W4_Toom4_Sem7a.y3Of] using hLvZ) hp37_0Z
  rw [hIF] at hIFZ; dsimp only at hIFZ
  obtain ⟨hI_len, hp38_ge, hPerm2, _, hIvZ, hp38_0Z, _, hfr2Z⟩ := hIFZ
  have hy3_0Z2 : (run pInterpF [] (run leavesMakeFull [] sZ)).basis y3_0 = false := by
    rw [hfr2Z y3_0 (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by
      have := hy3_cnt w; have := hPerm1.count_eq (a := w); simp only [List.count_append] at *; omega) (by simp : y3_0 ∈ [y3_0])), hy3_0Z]
  have hCFZ := W4_Toom4_Sem7a.toom4CascadeFwd_spec y3_0 iRegs p38
    (nodup_of_count_le hnd (fun w => by
      have := hy3_cnt w; have := hPerm1.count_eq (a := w); have := hPerm2.count_eq (a := w)
      simp only [List.count_append] at *; omega))
    hI_len (by omega) 0 0 0 0 (by decide) (by decide) (by decide) (by decide)
    (run pInterpF [] (run leavesMakeFull [] sZ)) [] (by rw [hy3_0Z2]; rfl) hIvZ hp38_0Z
  rw [hCF] at hCFZ; dsimp only at hCFZ
  obtain ⟨hc6_eq, hp39_ge, hPerm3, _, hCvZ, _, _, _⟩ := hCFZ
  have hPermPool : List.Perm (W4_Toom4_Sem7a.interpRegsWires iRegs ++ W4_Toom4_Sem7a.interpKeptWires iKept ++
      W4_Toom4_Sem7a.cascadeExtraWires cSt ++ p39) pool :=
    W4_Toom4_Sem7a.perm_of_count_eq (fun w => by
      have := hPerm1.count_eq (a := w); have := hPerm2.count_eq (a := w); have := hPerm3.count_eq (a := w)
      simp only [List.count_append] at *; omega)
  have hWhiH_Z := W4_Toom4_Sem7a.whi_h_spec iRegs cSt hI_len hc6_eq 0 0 0 0 (by decide) (by decide) (by decide) (by decide)
    (run pCascF [] (run pInterpF [] (run leavesMakeFull [] sZ))).basis hCvZ
  have hWhi_len : (slice iRegs.r0Hi 0 61 ++ [((iRegs.r0Hi.drop 61).headD 0)] ++
      slice iRegs.c1Hi 0 63 ++ slice iRegs.c2 0 64 ++ slice iRegs.c3 0 64).length = 253 := hWhiH_Z.1
  have hH_len : (slice iRegs.c4 0 64 ++ [((iRegs.c4.drop 64).headD 0)] ++
      slice iRegs.c5Hi 0 63 ++ slice cSt.c6 0 128).length = 256 := hWhiH_Z.2.1
  have hWhiH_cnt := hWhiH_Z.2.2.1
  have hnd_fold : (out ++ [G] ++
      (slice iRegs.r0Hi 0 61 ++ [((iRegs.r0Hi.drop 61).headD 0)] ++
        slice iRegs.c1Hi 0 63 ++ slice iRegs.c2 0 64 ++ slice iRegs.c3 0 64) ++
      (slice iRegs.c4 0 64 ++ [((iRegs.c4.drop 64).headD 0)] ++
        slice iRegs.c5Hi 0 63 ++ slice cSt.c6 0 128) ++ p39).Nodup :=
    nodup_of_count_le hnd (fun w => by
      have hCw : ([cSt.c6_0, cSt.c6_1] : List Wire).count w ≤ (W4_Toom4_Sem7a.cascadeExtraWires cSt).count w := by
        simp only [W4_Toom4_Sem7a.cascadeExtraWires, List.count_append, List.count_cons, List.count_nil]; omega
      have hW := hWhiH_cnt w; have hP := hPermPool.count_eq (a := w)
      simp only [List.count_append, List.count_cons, List.count_nil] at hCw hW hP ⊢; omega)
  -- Now trace `run coreP m s0`!
  rw [hMk, hBack_eq]; dsimp only
  obtain ⟨mMk, mMid, mCl, hrun3⟩ := run_append3
    (toom4LeavesMakeOpt M leafRegs p37) midOpt
    (toom4LeavesClearOpt M leafRegsBack p44) m s0
  rw [hrun3]; clear hrun3
  -- Stage 1: `toom4LeavesMakeOpt`
  set mVal := regValue M s0.basis
  have hmVal_lt : mVal < 2 ^ 255 := by rw [← hM]; exact regValue_lt M s0.basis
  obtain ⟨hy0r_lt, _, hy1_lt, hy2_lt, hy3_lt, hdecomp⟩ := odd_limb_decomp mVal hmVal_lt
  have hy3_0_s0 : (s0.basis y3_0).toNat = W4_Toom4_Sem7a.y3Of mVal % 2 :=
    (W4_Toom4_Sem7a.headD_drop_191_spec M hM s0.basis).2
  have hMkOpt := toom4LeavesMakeOpt_spec M leafRegs p37
    (nodup_of_count_le hnd (fun w => by have _c0 := hPerm1.count_eq (a := w); simp only [List.count_append] at _c0 ⊢; clear * - _c0; omega))
    hM hL_len (by omega) s0 mMk
    (allZero_of_count_le (fun w => by have _c0 := hPerm1.count_eq (a := w); simp only [List.count_append] at _c0 ⊢; clear * - _c0; omega) hPool0)
    (allZero_of_count_le (fun w => by have _c0 := hPerm1.count_eq (a := w); simp only [List.count_append] at _c0 ⊢; clear * - _c0; omega) hPool0)
  generalize run (toom4LeavesMakeOpt M leafRegs p37) mMk s0 = s1 at *
  obtain ⟨hs1_ph, hs1_Lv, hs1_p37_0, hs1_fr_lp⟩ := hMkOpt
  have hs1_fr : ∀ q, q ∉ pool → s1.basis q = s0.basis q := fun q hq =>
    hs1_fr_lp q (fun hm => hq (hPerm1.subset hm))
  have hs1_y3_0 : (s1.basis y3_0).toNat = W4_Toom4_Sem7a.y3Of mVal % 2 := by
    rw [hs1_fr y3_0 (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by
      have := hy3_cnt w; simp only [List.count_append]; omega) (by simp : y3_0 ∈ [y3_0])), hy3_0_s0]
  -- Middle (`midOpt` = `toom4MidOriginalOf` via `hMidSameRun`)
  rw [hMidSameRun mMid s1, hMid_eq]
  obtain ⟨m_preR, mIR, hr⟩ := run_append2 _ _ mMid s1; rw [hr]; clear hr
  obtain ⟨m_preCR, mCR, hr⟩ := run_append2 _ _ m_preR s1; rw [hr]; clear hr
  obtain ⟨m_preF, mFold, hr⟩ := run_append2 _ _ m_preCR s1; rw [hr]; clear hr
  obtain ⟨mIF, mCF, hr⟩ := run_append2 _ _ m_preF s1; rw [hr]; clear hr
  -- Stage 2: InterpFwd
  have hIFS := W4_Toom4_Sem7a.toom4InterpFwd_spec y3_0 leafRegs p37
    (nodup_of_count_le hnd (fun w => by
      have := hy3_cnt w; have := hPerm1.count_eq (a := w); simp only [List.count_append] at *; omega))
    hL_len (by omega)
    (W4_Toom4_Sem7a.y0rOf mVal) (W4_Toom4_Sem7a.y1Of mVal) (W4_Toom4_Sem7a.y2Of mVal) (W4_Toom4_Sem7a.y3Of mVal)
    hy0r_lt hy1_lt hy2_lt hy3_lt s1 mIF hs1_y3_0 hs1_Lv hs1_p37_0
  rw [hIF] at hIFS; dsimp only at hIFS
  generalize run pInterpF mIF s1 = s2 at *
  obtain ⟨_, _, _, hs2_ph, hs2_Iv, hs2_p38_0, ⟨avI, havI_rel, hLayI, hs2_KbI⟩, hs2_fr⟩ := hIFS
  have hs2_y3_0 : (s2.basis y3_0).toNat = W4_Toom4_Sem7a.y3Of mVal % 2 := by
    rw [hs2_fr y3_0 (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by
      have := hy3_cnt w; have := hPerm1.count_eq (a := w); simp only [List.count_append] at *; omega) (by simp : y3_0 ∈ [y3_0])), hs1_y3_0]
  -- Stage 3: CascadeFwd
  have hCFS := W4_Toom4_Sem7a.toom4CascadeFwd_spec y3_0 iRegs p38
    (nodup_of_count_le hnd (fun w => by
      have := hy3_cnt w; have := hPerm1.count_eq (a := w); have := hPerm2.count_eq (a := w)
      simp only [List.count_append] at *; omega))
    hI_len (by omega)
    (W4_Toom4_Sem7a.y0rOf mVal) (W4_Toom4_Sem7a.y1Of mVal) (W4_Toom4_Sem7a.y2Of mVal) (W4_Toom4_Sem7a.y3Of mVal)
    hy0r_lt hy1_lt hy2_lt hy3_lt s2 mCF hs2_y3_0 hs2_Iv hs2_p38_0
  rw [hCF] at hCFS; dsimp only at hCFS
  generalize run pCascF mCF s2 = s3 at *
  obtain ⟨_, _, _, hs3_ph, hs3_Cv, hs3_p39_0, ⟨avC, havC_rel, hLayC, hs3_KbC⟩, hs3_fr⟩ := hCFS
  have hs3_fr0 : ∀ q, q ∉ pool → s3.basis q = s0.basis q := fun q hq => by
    rw [hs3_fr q (fun hm => hq (count_mem_of_le (fun w => by
          have := hPerm1.count_eq (a := w); have := hPerm2.count_eq (a := w); simp only [List.count_append] at *; omega) hm)),
        hs2_fr q (fun hm => hq (hPerm1.subset hm)),
        hs1_fr q hq]
  have hs3_KbI : W4_Toom4_Sem7a.InterpKeptBits (W4_Toom4_Sem7a.y0rOf mVal) (W4_Toom4_Sem7a.y1Of mVal)
      (W4_Toom4_Sem7a.y2Of mVal) (W4_Toom4_Sem7a.y3Of mVal) iKept s3.basis :=
    hs2_KbI.congr (fun w hw => hs3_fr w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hPerm1.count_eq (a := u); have := hPerm2.count_eq (a := u); simp only [List.count_append] at *; omega) hw))
  have hs3_y3_0 : (s3.basis y3_0).toNat = W4_Toom4_Sem7a.y3Of mVal % 2 := by
    rw [hs3_fr0 y3_0 (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by
      have := hy3_cnt w; simp only [List.count_append]; omega) (by simp : y3_0 ∈ [y3_0])), hy3_0_s0]
  have hWhiH_s3 := W4_Toom4_Sem7a.whi_h_spec iRegs cSt hI_len hc6_eq
    (W4_Toom4_Sem7a.y0rOf mVal) (W4_Toom4_Sem7a.y1Of mVal) (W4_Toom4_Sem7a.y2Of mVal) (W4_Toom4_Sem7a.y3Of mVal)
    hy0r_lt hy1_lt hy2_lt hy3_lt s3.basis hs3_Cv
  have hsq_eq : 1 + 8 * regValue (slice iRegs.r0Hi 0 61 ++ [((iRegs.r0Hi.drop 61).headD 0)] ++
      slice iRegs.c1Hi 0 63 ++ slice iRegs.c2 0 64 ++ slice iRegs.c3 0 64) s3.basis +
      2 ^ 256 * regValue (slice iRegs.c4 0 64 ++ [((iRegs.c4.drop 64).headD 0)] ++
      slice iRegs.c5Hi 0 63 ++ slice cSt.c6 0 128) s3.basis =
      (2 * mVal + 1) * (2 * mVal + 1) := by
    rw [hWhiH_s3.2.2.2]; unfold W4_Toom4_Sem7a.y0rOf W4_Toom4_Sem7a.y1Of W4_Toom4_Sem7a.y2Of W4_Toom4_Sem7a.y3Of
    rw [← hdecomp]
  -- Stages 4–6: FoldFwd ++ QprogTq ++ FoldRev
  have hout_disj : ∀ q ∈ out, q ∉ pool := fun q hq =>
    W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by simp only [List.count_append]; clear * -; omega) hq
  have hout_s3 : ∀ q ∈ out, s3.basis q = s0.basis q := fun q hq => hs3_fr0 q (hout_disj q hq)
  have hG_not_pool : G ∉ pool :=
    W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by simp only [List.count_append]; clear * -; omega) (by simp : G ∈ [G])
  have hG_s3 : s3.basis G = s0.basis G := hs3_fr0 G hG_not_pool
  have hXlt_s3 : regValue out s3.basis < p := by rw [regValue_congr out _ _ hout_s3, hOut]; exact hX
  have hMid := W4_Toom4_Sem7b.fold_qprog_roundtrip iRegs cSt out G 4 true p39
    hout hWhi_len hH_len (by decide) (by omega) hnd_fold s3 mFold hs3_p39_0 hXlt_s3
  dsimp only at hMid
  rw [hFF] at hMid; dsimp only at hMid
  rw [hQp] at hMid; dsimp only at hMid
  rw [hFR] at hMid; dsimp only at hMid
  generalize run (pFoldF ++ pQp ++ pFoldR) mFold s3 = s5 at *
  obtain ⟨hs5_ph, hPerm42, hp42_0, hs5_out, hfr53⟩ := hMid
  -- Stage 7: CascadeRev
  have hPermPool42 : List.Perm (W4_Toom4_Sem7a.interpRegsWires iRegs ++ W4_Toom4_Sem7a.interpKeptWires iKept ++
      W4_Toom4_Sem7a.cascadeExtraWires cSt ++ p42) pool :=
    W4_Toom4_Sem7a.perm_of_count_eq (fun w => by
      have := hPermPool.count_eq (a := w); have := hPerm42.count_eq (a := w); simp only [List.count_append] at *; omega)
  have hs5_y3_0 : (s5.basis y3_0).toNat = W4_Toom4_Sem7a.y3Of mVal % 2 := by
    rw [hfr53 y3_0 (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by
      have := hy3_cnt w; have := hPermPool.count_eq (a := w); simp only [List.count_append] at *; omega) (by simp : y3_0 ∈ [y3_0])), hs3_y3_0]
  have hs5_M : regValue M s5.basis = mVal :=
    regValue_congr M _ _ (fun w hw =>
      (hfr53 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hPermPool.count_eq (a := u); simp only [List.count_append] at *; omega) hw)).trans
      (hs3_fr0 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by simp only [List.count_append]; clear * -; omega) hw)))
  have hs5_Cv : W4_Toom4_Sem7a.CascadeValues (W4_Toom4_Sem7a.y0rOf mVal) (W4_Toom4_Sem7a.y1Of mVal)
      (W4_Toom4_Sem7a.y2Of mVal) (W4_Toom4_Sem7a.y3Of mVal) iRegs cSt s5.basis := by
    have hI53 : ∀ w ∈ W4_Toom4_Sem7a.interpRegsWires iRegs, s5.basis w = s3.basis w := fun w hw =>
      hfr53 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hPermPool.count_eq (a := u); simp only [List.count_append] at *; omega) hw)
    have hC53 : ∀ w ∈ cSt.c6, s5.basis w = s3.basis w := fun w hw =>
      hfr53 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have h1 : ([cSt.c6_0, cSt.c6_1] : List Wire).count u ≤ (W4_Toom4_Sem7a.cascadeExtraWires cSt).count u := by
          simp only [W4_Toom4_Sem7a.cascadeExtraWires, List.count_append, List.count_cons, List.count_nil]; omega
        have h2 : iRegs.r6Hi.count u ≤ (W4_Toom4_Sem7a.interpRegsWires iRegs).count u := by
          simp only [W4_Toom4_Sem7a.interpRegsWires, List.count_append]; omega
        rw [hc6_eq]; have := hPermPool.count_eq (a := u)
        simp only [List.count_append, List.count_cons, List.count_nil] at h1 h2 this ⊢; omega) hw)
    refine ⟨
      (regValue_congr _ _ _ (fun w hw => hI53 w (by simp [W4_Toom4_Sem7a.interpRegsWires, hw]))).trans hs3_Cv.1,
      (regValue_congr _ _ _ (fun w hw => hI53 w (by simp [W4_Toom4_Sem7a.interpRegsWires, hw]))).trans hs3_Cv.2.1,
      (regValue_congr _ _ _ (fun w hw => hI53 w (by simp [W4_Toom4_Sem7a.interpRegsWires, hw]))).trans hs3_Cv.2.2.1,
      (regValue_congr _ _ _ (fun w hw => hI53 w (by simp [W4_Toom4_Sem7a.interpRegsWires, hw]))).trans hs3_Cv.2.2.2.1,
      (regValue_congr _ _ _ (fun w hw => hI53 w (by simp [W4_Toom4_Sem7a.interpRegsWires, hw]))).trans hs3_Cv.2.2.2.2.1,
      (regValue_congr _ _ _ (fun w hw => hI53 w (by simp [W4_Toom4_Sem7a.interpRegsWires, hw]))).trans hs3_Cv.2.2.2.2.2.1,
      (regValue_congr _ _ _ hC53).trans hs3_Cv.2.2.2.2.2.2⟩
  have hs5_KbC : W4_Toom4_Sem7a.CascadeKeptBits (W4_Toom4_Sem7a.y0rOf mVal) (W4_Toom4_Sem7a.y1Of mVal)
      (W4_Toom4_Sem7a.y2Of mVal) (W4_Toom4_Sem7a.y3Of mVal) cSt s5.basis :=
    hs3_KbC.congr (fun w hw => hfr53 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hPermPool.count_eq (a := u); simp only [List.count_append] at *; omega) hw))
  have hs5_KbI : W4_Toom4_Sem7a.InterpKeptBits (W4_Toom4_Sem7a.y0rOf mVal) (W4_Toom4_Sem7a.y1Of mVal)
      (W4_Toom4_Sem7a.y2Of mVal) (W4_Toom4_Sem7a.y3Of mVal) iKept s5.basis :=
    hs3_KbI.congr (fun w hw => hfr53 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hPermPool.count_eq (a := u); simp only [List.count_append] at *; omega) hw))
  have hCRS := W4_Toom4_Sem7a.toom4CascadeRev_spec y3_0 iRegs cSt p42
    (nodup_of_count_le hnd (fun w => by
      have := hy3_cnt w; have := hPermPool42.count_eq (a := w); simp only [List.count_append] at *; omega))
    hI_len hc6_eq avC (by rw [hPerm42.length_eq]; exact havC_rel) hLayC
    (W4_Toom4_Sem7a.y0rOf mVal) (W4_Toom4_Sem7a.y1Of mVal) (W4_Toom4_Sem7a.y2Of mVal) (W4_Toom4_Sem7a.y3Of mVal)
    hy0r_lt hy1_lt hy2_lt hy3_lt s5 mCR hs5_y3_0 hs5_Cv hs5_KbC hp42_0
  rw [hCR] at hCRS; dsimp only at hCRS
  generalize run pCascR mCR s5 = s6 at *
  obtain ⟨hPerm43, hs6_ph, hs6_Iv, hs6_p43_0, hs6_fr⟩ := hCRS
  have hPerm43_38 : List.Perm p43 p38 :=
    W4_Toom4_Sem7a.perm_of_count_eq (fun w => by
      have := hPerm43.count_eq (a := w); have := hPerm42.count_eq (a := w); have := hPerm3.count_eq (a := w)
      simp only [List.count_append] at *; omega)
  have hPermPool43 : List.Perm (W4_Toom4_Sem7a.interpRegsWires iRegs ++ W4_Toom4_Sem7a.interpKeptWires iKept ++ p43) pool :=
    W4_Toom4_Sem7a.perm_of_count_eq (fun w => by
      have := hPermPool42.count_eq (a := w); have := hPerm43.count_eq (a := w); simp only [List.count_append] at *; omega)
  have hs6_y3_0 : (s6.basis y3_0).toNat = W4_Toom4_Sem7a.y3Of mVal % 2 := by
    rw [hs6_fr y3_0 (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hy3_cnt u; have := hPermPool42.count_eq (a := u); simp only [List.count_append] at *; omega) (by simp : y3_0 ∈ [y3_0])), hs5_y3_0]
  have hs6_KbI : W4_Toom4_Sem7a.InterpKeptBits (W4_Toom4_Sem7a.y0rOf mVal) (W4_Toom4_Sem7a.y1Of mVal)
      (W4_Toom4_Sem7a.y2Of mVal) (W4_Toom4_Sem7a.y3Of mVal) iKept s6.basis :=
    hs5_KbI.congr (fun w hw => hs6_fr w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hPermPool42.count_eq (a := u); simp only [List.count_append] at *; omega) hw))
  -- Stage 8: InterpRev
  have hIRS := W4_Toom4_Sem7a.toom4InterpRev_spec y3_0 iRegs iKept p43
    (nodup_of_count_le hnd (fun w => by
      have := hy3_cnt w; have := hPermPool43.count_eq (a := w); simp only [List.count_append] at *; omega))
    hI_len avI (by rw [hPerm43_38.length_eq]; exact havI_rel) hLayI
    (W4_Toom4_Sem7a.y0rOf mVal) (W4_Toom4_Sem7a.y1Of mVal) (W4_Toom4_Sem7a.y2Of mVal) (W4_Toom4_Sem7a.y3Of mVal)
    hy0r_lt hy1_lt hy2_lt hy3_lt s6 mIR hs6_y3_0 hs6_Iv hs6_KbI hs6_p43_0
  rw [hIR] at hIRS; dsimp only at hIRS
  generalize run pInterpR mIR s6 = s7 at *
  obtain ⟨hLb_len, hPerm44, hs7_ph, hs7_Lv, hs7_p44_0, hs7_fr⟩ := hIRS
  have hPermPool44 : List.Perm (W4_Toom4_Sem7a.leafRegsWires leafRegsBack ++ p44) pool :=
    W4_Toom4_Sem7a.perm_of_count_eq (fun w => by
      have := hPerm44.count_eq (a := w); have := hPermPool43.count_eq (a := w); simp only [List.count_append] at *; omega)
  have hp44_ge : 82 ≤ p44.length := by
    have hlen := hPermPool44.length_eq
    have hLw_len : (W4_Toom4_Sem7a.leafRegsWires leafRegsBack).length = 920 := by
      obtain ⟨a0, a1, a2, a3, a4, a5, a6⟩ := hLb_len
      simp only [W4_Toom4_Sem7a.leafRegsWires, List.length_append, a0, a1, a2, a3, a4, a5, a6]
    rw [List.length_append, hLw_len, hpoolLen] at hlen; omega
  have hs7_M : regValue M s7.basis = mVal :=
    (regValue_congr M _ _ (fun w hw =>
      (hs7_fr w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hPermPool43.count_eq (a := u); simp only [List.count_append] at *; omega) hw)).trans
      (hs6_fr w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hPermPool42.count_eq (a := u); simp only [List.count_append] at *; omega) hw)))).trans hs5_M
  -- Stage 9: `toom4LeavesClearOpt`
  have hLCOpt := toom4LeavesClearOpt_spec M leafRegsBack p44
    (nodup_of_count_le hnd (fun w => by have _c0 := hPermPool44.count_eq (a := w); simp only [List.count_append] at _c0 ⊢; clear * - _c0; omega))
    hM hLb_len hp44_ge s7 mCl (by rw [hs7_M]; exact hs7_Lv) hs7_p44_0
  generalize run (toom4LeavesClearOpt M leafRegsBack p44) mCl s7 = s8 at *
  obtain ⟨hs8_ph, hs8_lp0, hs8_fr⟩ := hLCOpt
  have hs8_pool0 : W4_Toom4_Sem.AllZero pool s8.basis :=
    AllZero.of_perm hPermPool44.symm hs8_lp0
  have hs8_fr5 : ∀ q, q ∉ pool → s8.basis q = s5.basis q := fun q hq => by
    rw [hs8_fr q (fun hm => hq (hPermPool44.subset hm)),
        hs7_fr q (fun hm => hq (count_mem_of_le (fun u => by
          have := hPermPool43.count_eq (a := u); simp only [List.count_append] at *; omega) hm)),
        hs6_fr q (fun hm => hq (count_mem_of_le (fun u => by
          have := hPermPool42.count_eq (a := u); simp only [List.count_append] at *; omega) hm))]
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

attribute [local irreducible] toom4Out toom4M cleanPool1005 buildToom4CoreParts toom4LeavesMake
  toom4InterpFwd toom4CascadeFwd toom4FoldFwd qprogTqCtrl toom4FoldRev toom4CascadeRev
  toom4InterpRev toom4LeavesMakeOpt toom4LeavesClearOpt toom4MidOptimized toom4BackTupleOf in
/-- Exact Hoare specification `CoreToom4Spec coreO24_Opt`. -/
theorem coreO24_Opt_spec : W4_Toom4_Outer.CoreToom4Spec coreO24_Opt :=
  coreO24_Opt_spec_gen toom4Out toom4M toom4G cleanPool1005 toom4MidOptimized
    toom4Mid_refinement.sameRun
    toom4AllWires_nodup toom4Out_length toom4M_length cleanPool1005_length

/-! ## Section 6: Exact Static Certificate (`coreO24_Opt_static`) & `squareOpt` -/

attribute [local irreducible] toom4LeavesMake toom4InterpFwd
  toom4CascadeFwd toom4FoldFwd qprogTqCtrl toom4FoldRev toom4CascadeRev toom4InterpRev in
private theorem toom4BackTupleOf_props (out M : List Wire) (G : Wire) (pool : Pool)
    (hnd : (out ++ M ++ [G] ++ pool).Nodup)
    (hout : out.length = 256) (hM : M.length = 255) (hpoolLen : pool.length = 1005) :
    W4_Toom4_Sem7a.LeafRegsLen (toom4BackTupleOf out M G pool 4 true).1 ∧
    (toom4BackTupleOf out M G pool 4 true).2.length = 85 ∧
    List.Perm (W4_Toom4_Sem7a.leafRegsWires (toom4BackTupleOf out M G pool 4 true).1 ++
      (toom4BackTupleOf out M G pool 4 true).2) pool := by
  set y3_0 := (M.drop 191).headD 0
  obtain ⟨leavesMakeFull, mkProgs, leafRegs, p37, hMk⟩ :
      ∃ a b c d, toom4LeavesMake M pool = (a, b, c, d) := by
    rcases toom4LeavesMake M pool with ⟨a, b, c, d⟩; exact ⟨a, b, c, d, rfl⟩
  obtain ⟨pInterpF, iRegs, iKept, p38, hIF⟩ :
      ∃ a b c d, toom4InterpFwd y3_0 leafRegs p37 = (a, b, c, d) := by
    rcases toom4InterpFwd y3_0 leafRegs p37 with ⟨a, b, c, d⟩; exact ⟨a, b, c, d, rfl⟩
  obtain ⟨pCascF, cSt, p39, hCF⟩ :
      ∃ a b c, toom4CascadeFwd y3_0 iRegs p38 = (a, b, c) := by
    rcases toom4CascadeFwd y3_0 iRegs p38 with ⟨a, b, c⟩; exact ⟨a, b, c, rfl⟩
  obtain ⟨pFoldF, fSt, p40, hFF⟩ :
      ∃ a b c, toom4FoldFwd iRegs cSt 4 true p39 = (a, b, c) := by
    rcases toom4FoldFwd iRegs cSt 4 true p39 with ⟨a, b, c⟩; exact ⟨a, b, c, rfl⟩
  obtain ⟨pQp, p41, hQp⟩ :
      ∃ a b, qprogTqCtrl G fSt.W_lo out p40 = (a, b) := by
    rcases qprogTqCtrl G fSt.W_lo out p40 with ⟨a, b⟩; exact ⟨a, b, rfl⟩
  obtain ⟨pFoldR, p42, hFR⟩ :
      ∃ a b, toom4FoldRev fSt p41 = (a, b) := by
    rcases toom4FoldRev fSt p41 with ⟨a, b⟩; exact ⟨a, b, rfl⟩
  obtain ⟨pCascR, p43, hCR⟩ :
      ∃ a b, toom4CascadeRev y3_0 iRegs cSt p42 = (a, b) := by
    rcases toom4CascadeRev y3_0 iRegs cSt p42 with ⟨a, b⟩; exact ⟨a, b, rfl⟩
  obtain ⟨pInterpR, leafRegsBack, p44, hIR⟩ :
      ∃ a b c, toom4InterpRev y3_0 iRegs iKept p43 = (a, b, c) := by
    rcases toom4InterpRev y3_0 iRegs iKept p43 with ⟨a, b, c⟩; exact ⟨a, b, c, rfl⟩
  have hBack_eq : toom4BackTupleOf out M G pool 4 true = (leafRegsBack, p44) := by
    unfold toom4BackTupleOf; dsimp only; rw [hMk]; dsimp only; rw [hIF]; dsimp only
    rw [hCF]; dsimp only; rw [hFF]; dsimp only; rw [hQp]; dsimp only
    rw [hFR]; dsimp only; rw [hCR]; dsimp only; rw [hIR]
  rw [hBack_eq]; dsimp only
  let sZ : State := ⟨false, fun _ => false⟩
  have hzM : regValue M sZ.basis = 0 := (allZero_iff_regValue_zero M _).mp (fun _ _ => rfl)
  have hzP : W4_Toom4_Sem.AllZero pool sZ.basis := fun _ _ => rfl
  have hMkZ := W4_Toom4_Sem7a.toom4LeavesMake_spec M pool
    (nodup_of_count_le hnd (fun w => by simp only [List.count_append]; clear * -; omega)) hM (by omega) sZ [] hzP
  rw [hMk] at hMkZ; dsimp only at hMkZ
  obtain ⟨hL_len, hp37_l, hPerm1, _, hLvZ, hp37_0Z, hfr1Z⟩ := hMkZ
  have hy3_cnt : ∀ w, ([y3_0] : List Wire).count w ≤ M.count w :=
    (W4_Toom4_Sem7a.headD_drop_191_spec M hM sZ.basis).1
  have hy3_0Z : (run leavesMakeFull [] sZ).basis y3_0 = false := by
    rw [hfr1Z y3_0 (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by
      have := hy3_cnt w; simp only [List.count_append]; omega) (by simp : y3_0 ∈ [y3_0]))]
  have hIFZ := W4_Toom4_Sem7a.toom4InterpFwd_spec y3_0 leafRegs p37
    (nodup_of_count_le hnd (fun w => by
      have := hy3_cnt w; have := hPerm1.count_eq (a := w); simp only [List.count_append] at *; omega))
    hL_len (by omega) 0 0 0 0 (by decide) (by decide) (by decide) (by decide)
    (run leavesMakeFull [] sZ) [] (by rw [hy3_0Z]; rfl)
    (by simpa only [hzM, W4_Toom4_Sem7a.y0rOf, W4_Toom4_Sem7a.y1Of, W4_Toom4_Sem7a.y2Of, W4_Toom4_Sem7a.y3Of] using hLvZ) hp37_0Z
  rw [hIF] at hIFZ; dsimp only at hIFZ
  obtain ⟨hI_len, hp38_ge, hPerm2, _, hIvZ, hp38_0Z, ⟨avI, havI_rel, hLayI, hs2_KbI⟩, hfr2Z⟩ := hIFZ
  have hy3_0Z2 : (run pInterpF [] (run leavesMakeFull [] sZ)).basis y3_0 = false := by
    rw [hfr2Z y3_0 (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by
      have := hy3_cnt w; have := hPerm1.count_eq (a := w); simp only [List.count_append] at *; omega) (by simp : y3_0 ∈ [y3_0])), hy3_0Z]
  have hCFZ := W4_Toom4_Sem7a.toom4CascadeFwd_spec y3_0 iRegs p38
    (nodup_of_count_le hnd (fun w => by
      have := hy3_cnt w; have := hPerm1.count_eq (a := w); have := hPerm2.count_eq (a := w)
      simp only [List.count_append] at *; omega))
    hI_len (by omega) 0 0 0 0 (by decide) (by decide) (by decide) (by decide)
    (run pInterpF [] (run leavesMakeFull [] sZ)) [] (by rw [hy3_0Z2]; rfl) hIvZ hp38_0Z
  rw [hCF] at hCFZ; dsimp only at hCFZ
  obtain ⟨hc6_eq, hp39_ge, hPerm3, _, hCvZ, hp39_0Z, ⟨avC, havC_rel, hLayC, hs3_KbC⟩, hfr3Z⟩ := hCFZ
  have hPermPool : List.Perm (W4_Toom4_Sem7a.interpRegsWires iRegs ++ W4_Toom4_Sem7a.interpKeptWires iKept ++
      W4_Toom4_Sem7a.cascadeExtraWires cSt ++ p39) pool :=
    W4_Toom4_Sem7a.perm_of_count_eq (fun w => by
      have := hPerm1.count_eq (a := w); have := hPerm2.count_eq (a := w); have := hPerm3.count_eq (a := w)
      simp only [List.count_append] at *; omega)
  have hWhiH_Z := W4_Toom4_Sem7a.whi_h_spec iRegs cSt hI_len hc6_eq 0 0 0 0 (by decide) (by decide) (by decide) (by decide)
    (run pCascF [] (run pInterpF [] (run leavesMakeFull [] sZ))).basis hCvZ
  have hnd_fold : (out ++ [G] ++
      (slice iRegs.r0Hi 0 61 ++ [((iRegs.r0Hi.drop 61).headD 0)] ++
        slice iRegs.c1Hi 0 63 ++ slice iRegs.c2 0 64 ++ slice iRegs.c3 0 64) ++
      (slice iRegs.c4 0 64 ++ [((iRegs.c4.drop 64).headD 0)] ++
        slice iRegs.c5Hi 0 63 ++ slice cSt.c6 0 128) ++ p39).Nodup :=
    nodup_of_count_le hnd (fun w => by
      have hCw : ([cSt.c6_0, cSt.c6_1] : List Wire).count w ≤ (W4_Toom4_Sem7a.cascadeExtraWires cSt).count w := by
        simp only [W4_Toom4_Sem7a.cascadeExtraWires, List.count_append, List.count_cons, List.count_nil]; omega
      have hW := hWhiH_Z.2.2.1 w; have hP := hPermPool.count_eq (a := w)
      simp only [List.count_append, List.count_cons, List.count_nil] at hCw hW hP ⊢; omega)
  generalize run pCascF [] (run pInterpF [] (run leavesMakeFull [] sZ)) = s3 at *
  have hs3_out0 : regValue out s3.basis < p := by
    have h0 : W4_Toom4_Sem.AllZero out s3.basis := fun q hq => by
      have hq_pool : q ∉ pool :=
        W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by simp only [List.count_append]; clear * -; omega) hq
      rw [hfr3Z q (fun hm => hq_pool
            (count_mem_of_le (fun w => by have h1 := hPerm1.count_eq (a := w); have h2 := hPerm2.count_eq (a := w); simp only [List.count_append] at h1 h2 ⊢; omega) hm)),
          hfr2Z q (fun hm => hq_pool (hPerm1.subset hm)),
          hfr1Z q hq_pool]
    rw [(allZero_iff_regValue_zero out _).mp h0]; exact p_pos
  have hMid := W4_Toom4_Sem7b.fold_qprog_roundtrip iRegs cSt out G 4 true p39
    hout hWhiH_Z.1 hWhiH_Z.2.1 (by decide) (by omega) hnd_fold s3 [] hp39_0Z hs3_out0
  dsimp only at hMid; rw [hFF] at hMid; dsimp only at hMid; rw [hQp] at hMid; dsimp only at hMid; rw [hFR] at hMid; dsimp only at hMid
  obtain ⟨_, hPerm42, hp42_0, _, hfr53⟩ := hMid
  generalize run (pFoldF ++ pQp ++ pFoldR) [] s3 = s5 at *
  have hPermPool42 : List.Perm (W4_Toom4_Sem7a.interpRegsWires iRegs ++ W4_Toom4_Sem7a.interpKeptWires iKept ++
      W4_Toom4_Sem7a.cascadeExtraWires cSt ++ p42) pool :=
    W4_Toom4_Sem7a.perm_of_count_eq (fun w => by
      have := hPermPool.count_eq (a := w); have := hPerm42.count_eq (a := w); simp only [List.count_append] at *; omega)
  have hy3_0Z5 : (s5.basis y3_0).toNat = 0 := by
    rw [hfr53 y3_0 (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by
      have := hy3_cnt w; have := hPermPool.count_eq (a := w); simp only [List.count_append] at *; omega) (by simp : y3_0 ∈ [y3_0])),
      hfr3Z y3_0 (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by
        have := hy3_cnt w; have := hPerm1.count_eq (a := w); have := hPerm2.count_eq (a := w); simp only [List.count_append] at *; omega) (by simp : y3_0 ∈ [y3_0])),
      hy3_0Z2]; rfl
  have hs5_Cv : W4_Toom4_Sem7a.CascadeValues 0 0 0 0 iRegs cSt s5.basis := by
    have hI53 : ∀ w ∈ W4_Toom4_Sem7a.interpRegsWires iRegs, s5.basis w = s3.basis w := fun w hw =>
      hfr53 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hPermPool.count_eq (a := u); simp only [List.count_append] at *; omega) hw)
    have hC53 : ∀ w ∈ cSt.c6, s5.basis w = s3.basis w := fun w hw =>
      hfr53 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have h1 : ([cSt.c6_0, cSt.c6_1] : List Wire).count u ≤ (W4_Toom4_Sem7a.cascadeExtraWires cSt).count u := by
          simp only [W4_Toom4_Sem7a.cascadeExtraWires, List.count_append, List.count_cons, List.count_nil]; omega
        have h2 : iRegs.r6Hi.count u ≤ (W4_Toom4_Sem7a.interpRegsWires iRegs).count u := by
          simp only [W4_Toom4_Sem7a.interpRegsWires, List.count_append]; omega
        rw [hc6_eq]; have := hPermPool.count_eq (a := u)
        simp only [List.count_append, List.count_cons, List.count_nil] at h1 h2 this ⊢; omega) hw)
    refine ⟨
      (regValue_congr _ _ _ (fun w hw => hI53 w (by simp [W4_Toom4_Sem7a.interpRegsWires, hw]))).trans hCvZ.1,
      (regValue_congr _ _ _ (fun w hw => hI53 w (by simp [W4_Toom4_Sem7a.interpRegsWires, hw]))).trans hCvZ.2.1,
      (regValue_congr _ _ _ (fun w hw => hI53 w (by simp [W4_Toom4_Sem7a.interpRegsWires, hw]))).trans hCvZ.2.2.1,
      (regValue_congr _ _ _ (fun w hw => hI53 w (by simp [W4_Toom4_Sem7a.interpRegsWires, hw]))).trans hCvZ.2.2.2.1,
      (regValue_congr _ _ _ (fun w hw => hI53 w (by simp [W4_Toom4_Sem7a.interpRegsWires, hw]))).trans hCvZ.2.2.2.2.1,
      (regValue_congr _ _ _ (fun w hw => hI53 w (by simp [W4_Toom4_Sem7a.interpRegsWires, hw]))).trans hCvZ.2.2.2.2.2.1,
      (regValue_congr _ _ _ hC53).trans hCvZ.2.2.2.2.2.2⟩
  have hs5_KbC : W4_Toom4_Sem7a.CascadeKeptBits 0 0 0 0 cSt s5.basis :=
    hs3_KbC.congr (fun w hw => hfr53 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hPermPool.count_eq (a := u); simp only [List.count_append] at *; omega) hw))
  have hs3_KbI : W4_Toom4_Sem7a.InterpKeptBits 0 0 0 0 iKept s3.basis :=
    hs2_KbI.congr (fun w hw => hfr3Z w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hPerm1.count_eq (a := u); have := hPerm2.count_eq (a := u); simp only [List.count_append] at *; omega) hw))
  have hs5_KbI : W4_Toom4_Sem7a.InterpKeptBits 0 0 0 0 iKept s5.basis :=
    hs3_KbI.congr (fun w hw => hfr53 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hPermPool.count_eq (a := u); simp only [List.count_append] at *; omega) hw))
  have hCRS := W4_Toom4_Sem7a.toom4CascadeRev_spec y3_0 iRegs cSt p42
    (nodup_of_count_le hnd (fun w => by
      have := hy3_cnt w; have := hPermPool42.count_eq (a := w); simp only [List.count_append] at *; omega))
    hI_len hc6_eq avC (by rw [hPerm42.length_eq]; exact havC_rel) hLayC
    0 0 0 0 (by decide) (by decide) (by decide) (by decide) s5 [] hy3_0Z5 hs5_Cv hs5_KbC hp42_0
  rw [hCR] at hCRS; dsimp only at hCRS
  obtain ⟨hPerm43, _, hs6_Iv, hs6_p43_0, hs6_fr⟩ := hCRS
  generalize run pCascR [] s5 = s6 at *
  have hPerm43_38 : List.Perm p43 p38 :=
    W4_Toom4_Sem7a.perm_of_count_eq (fun w => by
      have := hPerm43.count_eq (a := w); have := hPerm42.count_eq (a := w); have := hPerm3.count_eq (a := w)
      simp only [List.count_append] at *; omega)
  have hPermPool43 : List.Perm (W4_Toom4_Sem7a.interpRegsWires iRegs ++ W4_Toom4_Sem7a.interpKeptWires iKept ++ p43) pool :=
    W4_Toom4_Sem7a.perm_of_count_eq (fun w => by
      have := hPermPool42.count_eq (a := w); have := hPerm43.count_eq (a := w); simp only [List.count_append] at *; omega)
  have hs6_y3_0 : (s6.basis y3_0).toNat = 0 := by
    rw [hs6_fr y3_0 (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hy3_cnt u; have := hPermPool42.count_eq (a := u); simp only [List.count_append] at *; omega) (by simp : y3_0 ∈ [y3_0])), hy3_0Z5]
  have hs6_KbI : W4_Toom4_Sem7a.InterpKeptBits 0 0 0 0 iKept s6.basis :=
    hs5_KbI.congr (fun w hw => hs6_fr w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hPermPool42.count_eq (a := u); simp only [List.count_append] at *; omega) hw))
  have hIRS := W4_Toom4_Sem7a.toom4InterpRev_spec y3_0 iRegs iKept p43
    (nodup_of_count_le hnd (fun w => by
      have := hy3_cnt w; have := hPermPool43.count_eq (a := w); simp only [List.count_append] at *; omega))
    hI_len avI (by rw [hPerm43_38.length_eq]; exact havI_rel) hLayI
    0 0 0 0 (by decide) (by decide) (by decide) (by decide) s6 [] hs6_y3_0 hs6_Iv hs6_KbI hs6_p43_0
  rw [hIR] at hIRS; dsimp only at hIRS
  obtain ⟨hLb_len, hPerm44, _, _, _, _⟩ := hIRS
  have hPermPool44 : List.Perm (W4_Toom4_Sem7a.leafRegsWires leafRegsBack ++ p44) pool :=
    W4_Toom4_Sem7a.perm_of_count_eq (fun w => by
      have := hPerm44.count_eq (a := w); have := hPermPool43.count_eq (a := w); simp only [List.count_append] at *; omega)
  have hp44_l : p44.length = 85 := by
    have hlen := hPermPool44.length_eq
    have hLw_len : (W4_Toom4_Sem7a.leafRegsWires leafRegsBack).length = 920 := by
      obtain ⟨a0, a1, a2, a3, a4, a5, a6⟩ := hLb_len
      simp only [W4_Toom4_Sem7a.leafRegsWires, List.length_append, a0, a1, a2, a3, a4, a5, a6]
    rw [List.length_append, hLw_len, hpoolLen] at hlen; omega
  exact ⟨hLb_len, hp44_l, hPermPool44⟩

attribute [local irreducible] toom4Out toom4M cleanPool1005 toom4BackTupleOf in
private theorem toom4BackTuple_props :
    W4_Toom4_Sem7a.LeafRegsLen toom4BackTuple.1 ∧
    toom4BackTuple.2.length = 85 ∧
    List.Perm (W4_Toom4_Sem7a.leafRegsWires toom4BackTuple.1 ++ toom4BackTuple.2) cleanPool1005 :=
  toom4BackTupleOf_props toom4Out toom4M toom4G cleanPool1005
    toom4AllWires_nodup toom4Out_length toom4M_length cleanPool1005_length

private theorem buildToom4Core_eq_split (out M : List Wire) (G : Wire) (pool : Pool)
    (pb : Nat) (kb : Bool) :
    let pts := buildToom4CoreParts out M G pool pb kb
    (buildToom4Core out M G pool pb kb).1 =
      pts.leavesMakeFull ++
        (pts.interpFwd ++ pts.cascadeFwd ++ pts.foldFwd ++ pts.qprogTq ++
          pts.foldRev ++ pts.cascadeRev ++ pts.interpRev) ++
        pts.leavesClearFull := by
  dsimp only [buildToom4Core]
  simp only [List.append_assoc]

private theorem coreO24_Toom4_eq_split :
    coreO24_Toom4 =
      coreO24_Toom4_parts.leavesMakeFull ++ toom4MidOriginal ++ coreO24_Toom4_parts.leavesClearFull :=
  buildToom4Core_eq_split toom4Out toom4M toom4G cleanPool1005 4 true

attribute [local irreducible] toom4LeavesMake toom4LeavesClear toom4InterpFwd toom4CascadeFwd
  toom4FoldFwd qprogTqCtrl toom4FoldRev toom4CascadeRev toom4InterpRev in
private theorem buildToom4CoreParts_leavesMakeFull (out M : List Wire) (G : Wire) (pool : Pool)
    (pb : Nat) (kb : Bool) :
    (buildToom4CoreParts out M G pool pb kb).leavesMakeFull = (toom4LeavesMake M pool).1 := by
  unfold buildToom4CoreParts
  rcases toom4LeavesMake M pool with ⟨a, b, c, d⟩; rfl

attribute [local irreducible] toom4LeavesMake toom4LeavesClear toom4InterpFwd toom4CascadeFwd
  toom4FoldFwd qprogTqCtrl toom4FoldRev toom4CascadeRev toom4InterpRev in
private theorem buildToom4CoreParts_leavesClearFull (out M : List Wire) (G : Wire) (pool : Pool)
    (pb : Nat) (kb : Bool) :
    (buildToom4CoreParts out M G pool pb kb).leavesClearFull =
      (toom4LeavesClear M (toom4BackTupleOf out M G pool pb kb).1
        (toom4BackTupleOf out M G pool pb kb).2).1 := by
  unfold buildToom4CoreParts toom4BackTupleOf
  dsimp (config := { etaStruct := .none }) only

attribute [local irreducible] buildToom4CoreParts toom4BackTupleOf toom4LeavesMake toom4LeavesClear in
private theorem coreO24_leavesMakeFull_eq :
    coreO24_Toom4_parts.leavesMakeFull = (toom4LeavesMake toom4M cleanPool1005).1 :=
  buildToom4CoreParts_leavesMakeFull toom4Out toom4M toom4G cleanPool1005 4 true

attribute [local irreducible] buildToom4CoreParts toom4BackTupleOf toom4LeavesMake toom4LeavesClear in
private theorem coreO24_leavesClearFull_eq :
    coreO24_Toom4_parts.leavesClearFull =
      (toom4LeavesClear toom4M toom4BackTuple.1 toom4BackTuple.2).1 :=
  buildToom4CoreParts_leavesClearFull toom4Out toom4M toom4G cleanPool1005 4 true

attribute [local irreducible] toom4Out toom4M cleanPool1005 toom4U
  toom4LeavesMake toom4LeavesClear toom4InterpFwd toom4CascadeFwd toom4FoldFwd
  qprogTqCtrl toom4FoldRev toom4CascadeRev toom4InterpRev
  toom4LeavesMakeOpt toom4LeavesClearOpt toom4MidOriginal toom4MidOptimized
  coreO24_Toom4 coreO24_Toom4_parts coreO24_Opt toom4BackTupleOf in
/-- Complete static certificate for `coreO24_Opt` (`43,980 T`, `≤ 44,143 M`, `≤ 711,291` slots,
    all wires in `toom4U`, all instructions physical). -/
theorem coreO24_Opt_static :
    (∀ w ∈ wires coreO24_Opt, w ∈ toom4U) ∧
    GatePhysical coreO24_Opt ∧
    toffoliCount coreO24_Opt = 43980 ∧
    measurementCount coreO24_Opt ≤ 44143 ∧
    Challenge.gateSlots coreO24_Opt ≤ 711291 := by
  have hOrig := coreO24_Toom4_stat
  rw [coreO24_Toom4_eq_split] at hOrig
  -- Stock leaves stat
  have hctx_mp : CtxOK toom4U (toom4M ++ cleanPool1005) :=
    CtxOK.of_count_le toom4U_ctxOK (fun w => by simp only [List.count_append]; clear * -; omega)
  have hMkStock := toom4LeavesMake_stat toom4M cleanPool1005 hctx_mp toom4M_length
    (by rw [cleanPool1005_length]; decide)
  rw [cleanPool1005_length] at hMkStock
  have hL_len : W4_Toom4_Sem7a.LeafRegsLen toom4LeafRegs := hMkStock.2.1
  have hp37_l : toom4P37.length = 85 := by
    have h := hMkStock.2.2.1; change toom4P37.length = (toom4LeavesMakeCnt 1005).2.2 at h
    have hv : (toom4LeavesMakeCnt 1005).2.2 = 85 := by decide
    omega
  have hPerm1_cnt : ∀ w, (W4_Toom4_Sem7a.leafRegsWires toom4LeafRegs).count w + toom4P37.count w = cleanPool1005.count w :=
    hMkStock.2.2.2
  have hctx_mk : CtxOK toom4U (toom4M ++ W4_Toom4_Sem7a.leafRegsWires toom4LeafRegs ++ toom4P37) :=
    CtxOK.of_count_le toom4U_ctxOK (fun w => by
      have := hPerm1_cnt w; simp only [List.count_append] at this ⊢; omega)
  have hMkOptStat := toom4LeavesMakeOpt_stat toom4M toom4LeafRegs toom4P37 hctx_mk toom4M_length hL_len (by omega)
  rw [hp37_l] at hMkOptStat
  -- Back tuple + clear stat
  obtain ⟨hLb_len, hp44_l, hPerm44⟩ := toom4BackTuple_props
  have hctx_cl : CtxOK toom4U (toom4M ++ W4_Toom4_Sem7a.leafRegsWires toom4BackTuple.1 ++ toom4BackTuple.2) :=
    CtxOK.of_count_le toom4U_ctxOK (fun w => by
      have := hPerm44.count_eq (a := w); simp only [List.count_append] at this ⊢; omega)
  have hClStock := toom4LeavesClear_stat toom4M toom4BackTuple.1 toom4BackTuple.2 hctx_cl toom4M_length hLb_len
    (by rw [hp44_l]; decide)
  rw [hp44_l] at hClStock
  have hClOptStat := toom4LeavesClearOpt_stat toom4M toom4BackTuple.1 toom4BackTuple.2 hctx_cl toom4M_length hLb_len (by omega)
  rw [hp44_l] at hClOptStat
  -- Identify `coreO24_Toom4_parts.leavesMakeFull` and `.leavesClearFull` (symbolic, 0 kernel WHNF!)
  have hLM_eq := coreO24_leavesMakeFull_eq
  have hLC_eq := coreO24_leavesClearFull_eq
  -- Middle properties from `hOrig` and `toom4Mid_refinement`
  have hMidRef := toom4Mid_refinement
  have hMidOrig_sub : ∀ w ∈ wires toom4MidOriginal, w ∈ toom4U := fun w hw =>
    hOrig.sub w (by simp only [wires_append, Finset.mem_union]; left; right; exact hw)
  have hValidToGP : ∀ {p : Program}, (∀ i ∈ p, Challenge.instructionValid i) → GatePhysical p := by
    intro p hp i hi
    have h := hp i hi
    cases i with
    | X _ | measureX _ _ _ => exact trivial
    | CX _ _ => exact h
    | CCX _ _ _ => exact ⟨h.2.1, h.2.2⟩
  have hMidOrig_gp : GatePhysical toom4MidOriginal :=
    hValidToGP (fun i hi => hOrig.phys i (by simp only [List.mem_append]; left; right; exact hi))
  have hMidOpt_gp : GatePhysical toom4MidOptimized := hMidRef.physical hMidOrig_gp
  have hMkOpt_gp : GatePhysical leavesMakeOpt := hValidToGP hMkOptStat.phys
  have hClOpt_gp : GatePhysical leavesClearOpt := hValidToGP hClOptStat.phys
  -- Combine all 3 pieces!
  have hT_orig := hOrig.tc
  have hM_orig := hOrig.mc
  have hS_orig := hOrig.sl
  simp only [toffoliCount_append, measurementCount_append, Challenge.gateSlots_append,
    hLM_eq, hLC_eq, hMkStock.1.tc, hMkStock.1.mc, hMkStock.1.sl,
    hClStock.1.tc, hClStock.1.mc, hClStock.1.sl] at hT_orig hM_orig hS_orig
  have hT_mid := hMidRef.saveT
  have hM_mid := hMidRef.sameM
  have hS_mid := hMidRef.slots
  have hTcDiff := leavesOpt_tc_savings
  have hMcLe := leavesOpt_mc_le
  have hSlLe := leavesOpt_sl_le
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    simp only [coreO24_Opt, leavesMakeOpt, leavesClearOpt, wires_append, Finset.mem_union] at hw
    rcases hw with (h1 | h2) | h3
    · exact hMkOptStat.sub w h1
    · exact hMidOrig_sub w (hMidRef.support h2)
    · exact hClOptStat.sub w h3
  · rw [coreO24_Opt, gatePhysical_append, gatePhysical_append]
    exact ⟨⟨hMkOpt_gp, hMidOpt_gp⟩, hClOpt_gp⟩
  · simp only [coreO24_Opt, leavesMakeOpt, leavesClearOpt, toffoliCount_append, hMkOptStat.tc, hClOptStat.tc]
    omega
  · simp only [coreO24_Opt, leavesMakeOpt, leavesClearOpt, measurementCount_append, hMkOptStat.mc, hClOptStat.mc]
    omega
  · simp only [coreO24_Opt, leavesMakeOpt, leavesClearOpt, Challenge.gateSlots_append, hMkOptStat.sl, hClOptStat.sl]
    omega

/-- Full `Q = 1,518` optimized odd-word square (`45,002 T`, `≤ 45,170 M`, `≤ 736,804` slots;
    credit `+3,502 T` over stock `squareNC`, `+1,026 T` over `squareToom4Optimized`). -/
def squareOpt (k : Fp) : Program :=
  SquareOdd.fanY ++
    renameProgram SquareOdd.rotY coreO24_Opt ++
    SquareOdd.fanY ++
    W4_Q1518_SquareB.routed24 (k + ((ControlLoan1589BFFold.K : Fp) + (foldDelta : Fp)))

theorem squareOpt_oddNC (k : Fp) : SqOddContract.SquareOddNC (squareOpt k) k :=
  W4_Toom4_Outer.squareToom4_oddNC_gen coreO24_Opt coreO24_Opt_spec k

end ECDSAAdd.Entrant.OptSquare
