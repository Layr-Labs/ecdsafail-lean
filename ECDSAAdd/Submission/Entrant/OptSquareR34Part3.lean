import ECDSAAdd.Submission.Entrant.OptSquareR34Part2

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open private
  ECDSAAdd.Entrant.OptSquare.count_mem_of_le
  ECDSAAdd.Entrant.OptSquare.count_tail_le
  ECDSAAdd.Entrant.OptSquare.odd_abs_diff_sq_identity
from ECDSAAdd.Submission.Entrant.MainT4

namespace ECDSAAdd.Entrant.OptSquareR34

open ECDSAAdd ECDSAAdd.Secp256k1 ECDSAAdd.Arithmetic ECDSAAdd.Entrant
open W4_Toom4_Square W4_Toom4_Sem W4_Toom4_Arith7 W4_Toom4_Sem7a

/-! ## 2. Modified 21-Op Interpolation & Cascade Step 4 -/

/-- `InterpRegs` with `c4` of length `131` (holds `(-c4) mod 2^131`, with `c4[130] = (c4 > 0)`). -/
structure InterpKeptR34 where
  k01 : List BankEntry
  k02 : List BankEntry
  k03 : List BankEntry
  k04 : List BankEntry
  k05 : List BankEntry
  k06 : List BankEntry
  k07 : List BankEntry
  k08 : List BankEntry
  k09 : List BankEntry
  k10 : List BankEntry
  k11 : List BankEntry
  k12 : List BankEntry
  k13 : List BankEntry
  k14 : List BankEntry
  k15 : List BankEntry
  k16 : List BankEntry
  k17 : List BankEntry
  k18 : List BankEntry
  k19 : List BankEntry
  k20 : List BankEntry
  k21 : List BankEntry

/-- 21-op interpolation consuming negated `R3`/`R4`, emitting positive `c1Hi, c2, c3, c5Hi`
    and `(-c4) mod 2^131` in `r3` (131 bits). Saves `-6 T` at Op 02 and `-6 T` at Op 09 (fwd+rev)! -/
def toom4InterpFwdR34 (y3_0 : Wire) (L : LeafRegs) (pool : Pool) :
    Program × InterpRegs × InterpKeptR34 × Pool :=
  let r0Hi := L.r0Hi; let r6Hi := L.r6Hi
  -- 01: r2 = (r1 - r2) / 2 -> O1 = c1 + c3 + c5 (unchanged)
  let (r2, p1) := grow L.r2 2 pool
  let (q01, k01, p2) := rsubKBC L.r1 r2 p1
  let (r2, p3) := rshiftRelease r2 1 p2                       -- r2 : 131
  -- 02: r4 = 2 * ((val4 + s4*2^132) - val3) mod 2^133 -> +O2 (134b, positive!)
  let r4_0 := L.r4.headD 0
  let s4   := (L.r4.drop 1).headD 0
  let r4_2 := (L.r4.drop 2).headD 0
  let r4_133 := L.r4.drop 3 ++ [s4]                           -- 133 bits
  let r3_133 := L.r3.drop 3                                   -- 133 bits
  let p4 := release1 r4_2 p3                                  -- av = 85 (releases 0 wire r4_2!)
  let (q02, k02, p5) := subKBC r3_133 r4_133 none none p4     -- 133 bits (-3 T vs 136b rsubKBC!)
  let r4 := r4_0 :: r4_133                                    -- 134 bits (= +O2)
  -- 03: r1 = r1 - R0 (unchanged)
  let (w1, z1, z2, p7) := alloc3 p5
  let (q03b, k03, p8) := subKBC (w1 :: z1 :: z2 :: r0Hi) L.r1 none none p7
  let q03 := [.X w1] ++ q03b ++ [.X w1]
  let p9 := release [w1, z1, z2] p8
  -- 04: r1 = r1 - R6 (unchanged)
  let (z3, p10) := alloc1 p9
  let (q04, k04, p11) := subKBC (y3_0 :: z3 :: r6Hi) L.r1 none none p10
  let p12 := release1 z3 p11
  -- 05: r5 = r5 - 16 r1 (unchanged)
  let (q05, k05, p13) := subKBC L.r1 (L.r5.drop 4) none none p12
  -- 06: r1 = r1 - r2 -> c2 + c4 (unchanged)
  let (q06, k06, p14) := subKBC r2 L.r1 none none p13
  let (r1, p15) := shrinkTop L.r1 1 p14                       -- r1 : 131
  -- 07: r3 = r3 + 4 r1 (addKBC!)
  let (q07, k07, p16) := addKBC r1 (L.r3.drop 2) none none p15
  -- 08: r3 = r3 + 64 R6 (addKBC!)
  let (z4, p17) := alloc1 p16
  let (q08, k08, p18) := addKBC (y3_0 :: z4 :: r6Hi) (L.r3.drop 6) none none p17
  let p19 := release1 z4 p18
  -- 09: r3 = (r3 + (R0 - 1)) / 4 -> (-b9) mod 2^134 (addKBC on 133b, no alloc3, -3 T!)
  let (q09, k09, p22) := addKBC r0Hi (L.r3.drop 3) none none p19
  let (r3, p23) := rshiftRelease L.r3 2 p22                   -- r3 : 134 (= -b9)
  -- 10: r5 = r5 - 4 r3 -> +r10 (subKBC!)
  let (q10, k10, p24) := subKBC r3 (L.r5.drop 2) none none p23
  -- 11: r3 = (2 r3 + r4) / 2 -> (-3 c4) mod 2^134 (addKBC!)
  let (r3, p25) := lshiftAlloc r3 1 p24                       -- r3 : 135
  let (q11, k11, p26) := addKBC r4 r3 none none p25
  let (r3, p27) := rshiftRelease r3 1 p26                     -- r3 : 134
  let b132 := (r3.drop 132).headD 0
  let b133 := (r3.drop 133).headD 0
  let q11s : Program := [.CX b132 b133]
  let p28 := release1 b133 p27                                -- keep b132 (= c4 > 0)!
  let r3_132 := r3.take 132                                   -- r3_132 : 132
  -- 12: r3_132 = r3_132 / 3 -> (-c4) mod 2^132
  let (q12a, k12, p29) := exactDiv3KBC r3_132 p28
  let b130 := (r3_132.drop 130).headD 0
  let b131 := (r3_132.drop 131).headD 0
  let q12s : Program := [.CX b131 b132, .CX b130 b131]
  let p30 := release [b132, b131] p29
  let r3_131 := r3_132.take 131                               -- r3_131 : 131 (bit 130 = c4 > 0!)
  -- 13: r1 = r1 + r3_131 -> +c2 (addKBC!)
  let (q13, k13, p31) := addKBC r3_131 r1 none none p30
  let (r1, p32) := shrinkTop r1 1 p31                         -- r1 : 130
  -- 14..21: unchanged!
  let (z7, p33) := alloc1 p32
  let (q14, k14, p34) := subKBC (y3_0 :: z7 :: r6Hi) L.r5 none none p33
  let p35 := release1 z7 p34
  let (w1c, z8, z9, p36) := alloc3 p35
  let (q15b, k15, p37) := subKBC (w1c :: z8 :: z9 :: r0Hi) (L.r5.drop 6) none none p36
  let q15 := [.X w1c] ++ q15b ++ [.X w1c]
  let p38 := release [w1c, z8, z9] p37
  let (r5, p39) := rshiftRelease L.r5 2 p38                   -- r5 : 134
  let (r5, p40) := shrinkTop r5 1 p39                         -- r5 : 133
  let (q16, k16, p41) := exactDiv9KBC r5 p40
  let (r5, p42) := shrinkTop r5 4 p41                         -- r5 : 129
  let (q17, k17, p43) := subKBC r5 (r2.drop 1) none none p42
  let (r2, p44) := shrinkTop r2 1 p43                         -- r2 : 130
  let (q18, k18, p45) := subKBC r2 (r4.drop 2) none none p44
  let (r5, p46) := lshiftAlloc r5 1 p45                       -- r5 : 130
  let (r5, p47) := grow r5 4 p46                              -- r5 : 134
  let (q19, k19, p48) := rsubKBC r4 r5 p47
  let (r5, p49) := rshiftRelease r5 1 p48                     -- r5 : 133
  let (r5, p50) := shrinkTop r5 1 p49                         -- r5 : 132
  let (q20, k20, p51) := exactDiv15KBC r5 p50
  let (r5, p52) := shrinkTop r5 4 p51                         -- r5 : 128
  let (q21, k21, p53) := subKBC r5 (r4.drop 5) none none p52
  let (r4, p54) := shrinkTop r4 5 p53                         -- r4 : 129
  let (r4, p55) := rshiftRelease r4 1 p54                     -- r4 : 128
  let prg :=
    q01 ++ q02 ++ q03 ++ q04 ++ q05 ++ q06 ++ q07 ++ q08 ++ q09 ++ q10 ++
    q11 ++ q11s ++ q12a ++ q12s ++ q13 ++ q14 ++ q15 ++ q16 ++ q17 ++ q18 ++
    q19 ++ q20 ++ q21
  (prg, ⟨r0Hi, r4, r1, r2, r3_131, r5, r6Hi⟩,
   ⟨k01, k02, k03, k04, k05, k06, k07, k08, k09, k10, k11, k12, k13, k14, k15, k16, k17, k18, k19, k20, k21⟩, p55)

/-- Exact inverse of `toom4InterpFwdR34`. -/
def toom4InterpRevR34 (y3_0 : Wire) (I : InterpRegs) (K : InterpKeptR34) (pool : Pool) :
    Program × LeafRegs × Pool :=
  let r0Hi := I.r0Hi; let r6Hi := I.r6Hi
  let r4 := I.c1Hi; let r1 := I.c2; let r2 := I.c3; let r3_131 := I.c4; let r5 := I.c5Hi
  -- 21 rev .. 14 rev (unchanged!)
  let (r4, p1) := lshiftAlloc r4 1 pool                       -- r4 : 129
  let (r4, p2) := grow r4 5 p1                                -- r4 : 134
  let (q21, p3) := subKBCRev r5 (r4.drop 5) K.k21 none none p2
  let (r5, p4) := grow r5 4 p3                                -- r5 : 132
  let (q20, p5) := exactMul15KBC r5 K.k20 p4
  let (r5, p6) := grow r5 1 p5                                -- r5 : 133
  let (r5, p7) := lshiftAlloc r5 1 p6                         -- r5 : 134
  let (q19, p8) := rsubKBCRev r4 r5 K.k19 p7
  let (r5, p9) := shrinkTop r5 4 p8                           -- r5 : 130
  let (r5, p10) := rshiftRelease r5 1 p9                      -- r5 : 129
  let (q18, p11) := subKBCRev r2 (r4.drop 2) K.k18 none none p10
  let (r2, p12) := grow r2 1 p11                              -- r2 : 131
  let (q17, p13) := subKBCRev r5 (r2.drop 1) K.k17 none none p12
  let (r5, p14) := grow r5 4 p13                              -- r5 : 133
  let (q16, p15) := exactMul9KBC r5 K.k16 p14
  let (r5, p16) := grow r5 1 p15                              -- r5 : 134
  let (r5, p17) := lshiftAlloc r5 2 p16                       -- r5 : 136
  let (w1, z1, z2, p18) := alloc3 p17
  let (q15b, p19) := subKBCRev (w1 :: z1 :: z2 :: r0Hi) (r5.drop 6) K.k15 none none p18
  let q15 := [.X w1] ++ q15b ++ [.X w1]
  let p20 := release [w1, z1, z2] p19
  let (z3, p21) := alloc1 p20
  let (q14, p22) := subKBCRev (y3_0 :: z3 :: r6Hi) r5 K.k14 none none p21
  let p23 := release1 z3 p22
  -- 13 rev: r1 = r1 - r3_131 (addKBCRev!)
  let (r1, p24) := grow r1 1 p23                              -- r1 : 131
  let (q13, p25) := addKBCRev r3_131 r1 K.k13 none none p24
  -- 12 rev: grow r3_131 by 1 (b131) + alloc1 (b132), restore sign bits, exactMul3KBC
  let (b131, b132, p26) := alloc2 p25
  let b130 := (r3_131.drop 130).headD 0
  let r3_132 := r3_131 ++ [b131]
  let q12s : Program := [.CX b130 b131, .CX b131 b132]
  let (q12a, p27) := exactMul3KBC r3_132 K.k12 p26
  -- 11 rev: alloc1 (b133), restore b133, lshiftAlloc 1, addKBCRev, rshiftRelease 1
  let (b133, p28) := alloc1 p27
  let q11s : Program := [.CX b132 b133]
  let r3_134 := r3_132 ++ [b132, b133]
  let (r3_135, p29) := lshiftAlloc r3_134 1 p28
  let (q11, p30) := addKBCRev r4 r3_135 K.k11 none none p29
  let (r3_134b, p31) := rshiftRelease r3_135 1 p30
  -- 10 rev: subKBCRev
  let (q10, p32) := subKBCRev r3_134b (r5.drop 2) K.k10 none none p31
  -- 09 rev: lshiftAlloc 2, addKBCRev r0Hi (r3.drop 3) (133b, no alloc3!)
  let (r3_136, p33) := lshiftAlloc r3_134b 2 p32
  let (q09, p36) := addKBCRev r0Hi (r3_136.drop 3) K.k09 none none p33
  -- 08 rev: addKBCRev
  let (z6, p37) := alloc1 p36
  let (q08, p38) := addKBCRev (y3_0 :: z6 :: r6Hi) (r3_136.drop 6) K.k08 none none p37
  let p39 := release1 z6 p38
  -- 07 rev: addKBCRev
  let (q07, p40) := addKBCRev r1 (r3_136.drop 2) K.k07 none none p39
  -- 06..03 rev (unchanged)
  let (r1, p41) := grow r1 1 p40
  let (q06, p42) := subKBCRev r2 r1 K.k06 none none p41
  let (q05, p43) := subKBCRev r1 (r5.drop 4) K.k05 none none p42
  let (z7, p44) := alloc1 p43
  let (q04, p45) := subKBCRev (y3_0 :: z7 :: r6Hi) r1 K.k04 none none p44
  let p46 := release1 z7 p45
  let (w1c, z8, z9, p47) := alloc3 p46
  let (q03b, p48) := subKBCRev (w1c :: z8 :: z9 :: r0Hi) r1 K.k03 none none p47
  let q03 := [.X w1c] ++ q03b ++ [.X w1c]
  let p49 := release [w1c, z8, z9] p48
  -- 02 rev: subKBCRev on 133 bits, restore r4 = [r4_0, s4, r4_2] ++ r4_132!
  let r4_0 := r4.headD 0
  let r4_133 := r4.tail
  let (q02, p51) := subKBCRev (r3_136.drop 3) r4_133 K.k02 none none p49
  let (r4_2, p52) := alloc1 p51
  let s4 := (r4_133.drop 132).headD 0
  let r4_orig := r4_0 :: s4 :: r4_2 :: r4_133.take 132
  -- 01 rev (unchanged)
  let (r2, p53) := lshiftAlloc r2 1 p52
  let (q01, p54) := rsubKBCRev r1 r2 K.k01 p53
  let (r2, p55) := shrinkTop r2 2 p54
  let prg :=
    q21 ++ q20 ++ q19 ++ q18 ++ q17 ++ q16 ++ q15 ++ q14 ++ q13 ++ q12s ++ q12a ++
    q11s ++ q11 ++ q10 ++ q09 ++ q08 ++ q07 ++ q06 ++ q05 ++ q04 ++ q03 ++ q02 ++ q01
  (prg, ⟨r0Hi, r1, r2, r3_136, r4_orig, r5, r6Hi⟩, p55)

/-- `toom4CascadeFwd` with Step 4 flipped to `rsubKBC` on `131` bits (`c3_hi - (-c4) = +(c3_hi + c4)`!),
    shrinking `I.c4[130]` (now `0`) back to `130` bits so Steps 5–6 and Fold/qprogTq are 100% unchanged!
    Returns `(prg, c4_130, cSt, pool7)` where `c4_130` (130b) is disjoint from `pool7` (which holds `I.c4[130]`). -/
def toom4CascadeFwdR34 (y3_0 : Wire) (I : InterpRegs) (pool : Pool) :
    Program × List Wire × CascadeState × Pool :=
  let (k1, p0) := alloc1 pool
  let (cs62, p0a) := alloc 62 p0
  let p1 := addGidney (W4_Toom4_Square.slice I.r0Hi 62 125) (W4_Toom4_Square.slice I.c1Hi 0 63) cs62 none (some k1)
  let pool1 := release cs62 p0a
  let (p2, kc2, pool2) := addKBC (W4_Toom4_Square.slice I.c1Hi 63 128) I.c2 (some k1) none pool1
  let (p3, kc3, pool3) := addKBC (W4_Toom4_Square.slice I.c2 64 130) I.c3 none none pool2
  let (p4, kc4, pool4) := rsubKBC (W4_Toom4_Square.slice I.c3 64 130) I.c4 pool3
  let (c4_130, pool4a) := shrinkTop I.c4 1 pool4
  let (p5, kc5, pool5) := addKBC (W4_Toom4_Square.slice c4_130 65 130) I.c5Hi none none pool4a
  let (c6_0, c6_1, pool6) := alloc2 pool5
  let c6 := c6_0 :: c6_1 :: I.r6Hi
  let (p6, kc6, pool7) := addKBC (W4_Toom4_Square.slice I.c5Hi 63 128) c6 none none pool6
  (p1 ++ p2 ++ p3 ++ p4 ++ p5 ++ [.CX y3_0 c6_0] ++ p6,
   c4_130, ⟨k1, kc2, kc3, kc4, kc5, kc6, c6_0, c6_1, c6⟩, pool7)

/-- Inverse of `toom4CascadeFwdR34`: takes `c4_130` (130b, disjoint from `pool`), grows 1 wire from `pool3`
    for `c4_131` before `rsubKBCRev`, and returns `(prg, c4_131, pool7)` disjoint from `pool7`! -/
def toom4CascadeRevR34 (y3_0 : Wire) (I : InterpRegs) (c4_130 : List Wire) (C : CascadeState) (pool : Pool) :
    Program × List Wire × Pool :=
  let (p6, pool1) := addKBCRev (W4_Toom4_Square.slice I.c5Hi 63 128) C.c6 C.kc6 none none pool
  let pool2 := release [C.c6_0, C.c6_1] pool1
  let (p5, pool3) := addKBCRev (W4_Toom4_Square.slice c4_130 65 130) I.c5Hi C.kc5 none none pool2
  let (c4_131, pool3a) := grow c4_130 1 pool3
  let (p4, pool4) := rsubKBCRev (W4_Toom4_Square.slice I.c3 64 130) c4_131 C.kc4 pool3a
  let (p3, pool5) := addKBCRev (W4_Toom4_Square.slice I.c2 64 130) I.c3 C.kc3 none none pool4
  let (p2, pool6) := addKBCRev (W4_Toom4_Square.slice I.c1Hi 63 128) I.c2 C.kc2 (some C.k1) none pool5
  let (cs62, pool6a) := alloc 62 pool6
  let p1 := subGidneyCout0T (W4_Toom4_Square.slice I.r0Hi 62 125) (W4_Toom4_Square.slice I.c1Hi 0 63) cs62 none C.k1
  let pool7 := release1 C.k1 (release cs62 pool6a)
  (p6 ++ [.CX y3_0 C.c6_0] ++ p5 ++ p4 ++ p3 ++ p2 ++ p1, c4_131, pool7)

/-! ## 2b. Interpolation R34 Interfaces, Arithmetic, Static & Semantic Proofs -/

def interpKeptWiresR34 (K : InterpKeptR34) : List Wire :=
  keptWires K.k01 ++ keptWires K.k02 ++ keptWires K.k03 ++ keptWires K.k04 ++
  keptWires K.k05 ++ keptWires K.k06 ++ keptWires K.k07 ++ keptWires K.k08 ++
  keptWires K.k09 ++ keptWires K.k10 ++ keptWires K.k11 ++ keptWires K.k12 ++
  keptWires K.k13 ++ keptWires K.k14 ++ keptWires K.k15 ++ keptWires K.k16 ++
  keptWires K.k17 ++ keptWires K.k18 ++ keptWires K.k19 ++ keptWires K.k20 ++
  keptWires K.k21

def InterpRegsLenR34 (I : InterpRegs) : Prop :=
  I.r0Hi.length = 125 ∧ I.c1Hi.length = 128 ∧ I.c2.length = 130 ∧
  I.c3.length = 130 ∧ I.c4.length = 131 ∧ I.c5Hi.length = 128 ∧ I.r6Hi.length = 126

def InterpValuesR34 (y0r y1 y2 y3 : Nat) (I : InterpRegs) (b : BasisState) : Prop :=
  regValue I.r0Hi b = (y0r * y0r + y0r) / 2 ∧
  regValue I.c1Hi b = iv_c1 y0r y1 / 2 ∧
  regValue I.c2 b = iv_c2 y0r y1 y2 ∧
  regValue I.c3 b = iv_c3 y0r y1 y2 y3 ∧
  regValue I.c4 b = (2 ^ 131 - iv_c4 y1 y2 y3) % 2 ^ 131 ∧
  b ((I.c4.drop 130).headD 0) = decide (0 < iv_c4 y1 y2 y3) ∧
  regValue I.c5Hi b = iv_c5 y2 y3 / 2 ∧
  regValue I.r6Hi b = (y3 * y3) / 4

structure InterpAvR34 where
  a01 : Nat
  a02 : Nat
  a03 : Nat
  a04 : Nat
  a05 : Nat
  a06 : Nat
  a07 : Nat
  a08 : Nat
  a09 : Nat
  a10 : Nat
  a11 : Nat
  a12 : Nat
  a13 : Nat
  a14 : Nat
  a15 : Nat
  a16 : Nat
  a17 : Nat
  a18 : Nat
  a19 : Nat
  a20 : Nat
  a21 : Nat

structure InterpAvRelR34 (K : InterpKeptR34) (avEnd : Nat) (av : InterpAvR34) : Prop where
  hEnd : avEnd = av.a21 + 6
  h21  : av.a21 + K.k21.length = av.a20 + 4
  h20  : av.a20 + K.k20.length = av.a19 + 2
  h19  : av.a19 + K.k19.length + 5 = av.a18
  h18  : av.a18 + K.k18.length = av.a17 + 1
  h17  : av.a17 + K.k17.length = av.a16 + 4
  h16  : av.a16 + K.k16.length = av.a15 + 6
  h15  : av.a15 + K.k15.length + 2 = av.a14
  h14  : av.a14 + K.k14.length = av.a13
  h13  : av.a13 + K.k13.length = av.a12 + 2
  h12  : av.a12 + K.k12.length = av.a11 + 2
  h11  : av.a11 + K.k11.length + 1 = av.a10
  h10  : av.a10 + K.k10.length = av.a09 + 2
  h09  : av.a09 + K.k09.length = av.a08 + 1
  h08  : av.a08 + K.k08.length + 1 = av.a07
  h07  : av.a07 + K.k07.length = av.a06 + 1
  h06  : av.a06 + K.k06.length = av.a05
  h05  : av.a05 + K.k05.length = av.a04 + 1
  h04  : av.a04 + K.k04.length = av.a03 + 2
  h03  : av.a03 + K.k03.length + 3 = av.a02
  h02  : av.a02 + K.k02.length = av.a01 + 2
  h01_pos : 1 ≤ av.a01
  h19_pos : 1 ≤ av.a19

structure InterpKeptLayoutsR34 (K : InterpKeptR34) (av : InterpAvR34) : Prop where
  l01 : KbcLayout 0 132 (av.a01 - 1) K.k01
  l02 : KbcLayout 0 133 av.a02 K.k02
  l03 : KbcLayout 0 132 av.a03 K.k03
  l04 : KbcLayout 0 132 av.a04 K.k04
  l05 : KbcLayout 0 132 av.a05 K.k05
  l06 : KbcLayout 0 132 av.a06 K.k06
  l07 : KbcLayout 0 134 av.a07 K.k07
  l08 : KbcLayout 0 130 av.a08 K.k08
  l09 : KbcLayout 0 133 av.a09 K.k09
  l10 : KbcLayout 0 134 av.a10 K.k10
  l11 : KbcLayout 0 135 av.a11 K.k11
  l12 : KbcLayout 1 132 av.a12 K.k12
  l13 : KbcLayout 0 131 av.a13 K.k13
  l14 : KbcLayout 0 136 av.a14 K.k14
  l15 : KbcLayout 0 130 av.a15 K.k15
  l16 : KbcLayout 3 133 av.a16 K.k16
  l17 : KbcLayout 0 130 av.a17 K.k17
  l18 : KbcLayout 0 132 av.a18 K.k18
  l19 : KbcLayout 0 134 (av.a19 - 1) K.k19
  l20 : KbcLayout 0 132 av.a20 K.k20
  l21 : KbcLayout 0 129 av.a21 K.k21

/-- Operand values for the negated-`R3`/`R4` interpolation ops. -/
def ivR34_nr3 (y0r y1 y2 y3 : Nat) : Nat := (2 ^ 133 - iv_r3 y0r y1 y2 y3 / 8) % 2 ^ 133
def ivR34_nr4 (y0r y1 y2 y3 : Nat) : Nat := (2 ^ 133 - iv_r4 y0r y1 y2 y3 / 8) % 2 ^ 133
def ivR34_nb7 (y0r y1 y2 y3 : Nat) : Nat := (2 ^ 134 - W4_Toom4_L2.ivL2_b7 y0r y1 y2 y3 / 4) % 2 ^ 134
def ivR34_nb8 (y0r y1 y2 y3 : Nat) : Nat := (2 ^ 134 - W4_Toom4_L2.ivL2_b8 y0r y1 y2 y3 / 4) % 2 ^ 134
def ivR34_nb9 (y0r y1 y2 y3 : Nat) : Nat := (2 ^ 134 - W4_Toom4_L2.ivL2_b9 y0r y1 y2 y3) % 2 ^ 134
def ivR34_n3c4 (y1 y2 y3 : Nat) : Nat := (2 ^ 134 - 3 * iv_c4 y1 y2 y3) % 2 ^ 134
def ivR34_nc4_132 (y1 y2 y3 : Nat) : Nat := (2 ^ 132 - iv_c4 y1 y2 y3) % 2 ^ 132
def ivR34_nc4_131 (y1 y2 y3 : Nat) : Nat := (2 ^ 131 - iv_c4 y1 y2 y3) % 2 ^ 131

structure InterpKeptBitsR34 (y0r y1 y2 y3 : Nat) (K : InterpKeptR34) (b : BasisState) : Prop where
  b01 : RsubKbcKept (iv_r1 y0r y1 y2 y3) (iv_r2 y0r y1 y2 y3) K.k01 b
  b02 : SubKbcKept (ivR34_nr3 y0r y1 y2 y3) (ivR34_nr4 y0r y1 y2 y3) false K.k02 b
  b03 : SubKbcKept (iv_c0 y0r) (iv_r1 y0r y1 y2 y3) false K.k03 b
  b04 : SubKbcKept (iv_c6 y3) (W4_Toom4_L2.ivL2_a3 y0r y1 y2 y3) false K.k04 b
  b05 : SubKbcKept (W4_Toom4_L2.ivL2_a4 y0r y1 y2 y3) (iv_r5 y0r y1 y2 y3 / 2 ^ 4) false K.k05 b
  b06 : SubKbcKept (iv_S1 y0r y1 y2 y3) (W4_Toom4_L2.ivL2_a4 y0r y1 y2 y3) false K.k06 b
  b07 : AddKbcKept (W4_Toom4_L2.ivL2_e1 y0r y1 y2 y3) (2 * ivR34_nr3 y0r y1 y2 y3) false K.k07 b
  b08 : AddKbcKept (iv_c6 y3) (ivR34_nb7 y0r y1 y2 y3 / 2 ^ 4) false K.k08 b
  b09 : AddKbcKept ((y0r * y0r + y0r) / 2) (ivR34_nb8 y0r y1 y2 y3 / 2) false K.k09 b
  b10 : SubKbcKept (ivR34_nb9 y0r y1 y2 y3) (W4_Toom4_L2.ivL2_r5s y0r y1 y2 y3 / 2 ^ 2) false K.k10 b
  b11 : AddKbcKept (iv_S2 y0r y1 y2 y3) ((2 * ivR34_nb9 y0r y1 y2 y3) % 2 ^ 135) false K.k11 b
  b12 : Div2kp1Kept 1 (ivR34_nc4_132 y1 y2 y3) K.k12 b
  b13 : AddKbcKept (ivR34_nc4_131 y1 y2 y3) (W4_Toom4_L2.ivL2_e1 y0r y1 y2 y3) false K.k13 b
  b14 : SubKbcKept (iv_c6 y3) (W4_Toom4_L2.ivL2_r10 y0r y1 y2 y3) false K.k14 b
  b15 : SubKbcKept (iv_c0 y0r) (W4_Toom4_L2.ivL2_r14 y0r y1 y2 y3 / 2 ^ 6) false K.k15 b
  b16 : Div2kp1Kept 3 (W4_Toom4_L2.ivL2_s y0r y1 y2 y3 / 2) K.k16 b
  b17 : SubKbcKept (W4_Toom4_L2.ivL2_s y0r y1 y2 y3 / 2) (iv_S1 y0r y1 y2 y3 / 2 ^ 1) false K.k17 b
  b18 : SubKbcKept (iv_c3 y0r y1 y2 y3) (iv_S2 y0r y1 y2 y3 / 2 ^ 2) false K.k18 b
  b19 : RsubKbcKept (W4_Toom4_L2.ivL2_r4f y0r y1 y2 y3) (W4_Toom4_L2.ivL2_s y0r y1 y2 y3) K.k19 b
  b20 : Div2km1Kept 4 (iv_c5 y2 y3 / 2) K.k20 b
  b21 : SubKbcKept (iv_c5 y2 y3 / 2) (W4_Toom4_L2.ivL2_r4f y0r y1 y2 y3 / 2 ^ 5) false K.k21 b

theorem InterpKeptBitsR34.congr {y0r y1 y2 y3 : Nat} {K : InterpKeptR34} {b1 b2 : BasisState}
    (h : ∀ w ∈ interpKeptWiresR34 K, b2 w = b1 w) (hk : InterpKeptBitsR34 y0r y1 y2 y3 K b1) :
    InterpKeptBitsR34 y0r y1 y2 y3 K b2 := by
  have sub : ∀ {ks : List BankEntry}, (∀ w ∈ keptWires ks, w ∈ interpKeptWiresR34 K) →
      ∀ w ∈ keptWires ks, b2 w = b1 w := fun hs w hw => h w (hs w hw)
  have subS : ∀ {ks : List BankEntry}, (∀ w ∈ keptWires ks, w ∈ interpKeptWiresR34 K) →
      ∀ w ∈ keptWires ks, b1 w = b2 w := fun hs w hw => (h w (hs w hw)).symm
  exact ⟨
    hk.b01.congr (sub fun w hw => by simp [interpKeptWiresR34, hw]),
    hk.b02.congr (sub fun w hw => by simp [interpKeptWiresR34, hw]),
    hk.b03.congr (sub fun w hw => by simp [interpKeptWiresR34, hw]),
    hk.b04.congr (sub fun w hw => by simp [interpKeptWiresR34, hw]),
    hk.b05.congr (sub fun w hw => by simp [interpKeptWiresR34, hw]),
    hk.b06.congr (sub fun w hw => by simp [interpKeptWiresR34, hw]),
    hk.b07.congr (sub fun w hw => by simp [interpKeptWiresR34, hw]),
    hk.b08.congr (sub fun w hw => by simp [interpKeptWiresR34, hw]),
    hk.b09.congr (sub fun w hw => by simp [interpKeptWiresR34, hw]),
    hk.b10.congr (sub fun w hw => by simp [interpKeptWiresR34, hw]),
    hk.b11.congr (sub fun w hw => by simp [interpKeptWiresR34, hw]),
    hk.b12.congr (subS fun w hw => by simp [interpKeptWiresR34, hw]),
    hk.b13.congr (sub fun w hw => by simp [interpKeptWiresR34, hw]),
    hk.b14.congr (sub fun w hw => by simp [interpKeptWiresR34, hw]),
    hk.b15.congr (sub fun w hw => by simp [interpKeptWiresR34, hw]),
    hk.b16.congr (subS fun w hw => by simp [interpKeptWiresR34, hw]),
    hk.b17.congr (sub fun w hw => by simp [interpKeptWiresR34, hw]),
    hk.b18.congr (sub fun w hw => by simp [interpKeptWiresR34, hw]),
    hk.b19.congr (sub fun w hw => by simp [interpKeptWiresR34, hw]),
    hk.b20.congr (subS fun w hw => by simp [interpKeptWiresR34, hw]),
    hk.b21.congr (sub fun w hw => by simp [interpKeptWiresR34, hw])⟩

theorem r34_arith_facts (y0r y1 y2 y3 : Nat)
    (hy0r : y0r < 2 ^ 63) (hy1 : y1 < 2 ^ 64) (hy2 : y2 < 2 ^ 64) (hy3 : y3 < 2 ^ 64) :
    ((ivR34_nr4 y0r y1 y2 y3 + 2 ^ 133 - ivR34_nr3 y0r y1 y2 y3) % 2 ^ 133 = iv_S2 y0r y1 y2 y3 / 2 ∧
     2 * (iv_S2 y0r y1 y2 y3 / 2) = iv_S2 y0r y1 y2 y3 ∧
     iv_S2 y0r y1 y2 y3 < 2 ^ 134) ∧
    (ivR34_nr3 y0r y1 y2 y3 < 2 ^ 133) ∧
    ((2 * ivR34_nr3 y0r y1 y2 y3 + W4_Toom4_L2.ivL2_e1 y0r y1 y2 y3) % 2 ^ 134 = ivR34_nb7 y0r y1 y2 y3) ∧
    (ivR34_nb7 y0r y1 y2 y3 % 2 ^ 4 +
      2 ^ 4 * ((ivR34_nb7 y0r y1 y2 y3 / 2 ^ 4 + iv_c6 y3) % 2 ^ 130) = ivR34_nb8 y0r y1 y2 y3) ∧
    (ivR34_nb8 y0r y1 y2 y3 % 2 +
      2 * ((ivR34_nb8 y0r y1 y2 y3 / 2 + (y0r * y0r + y0r) / 2) % 2 ^ 133) = ivR34_nb9 y0r y1 y2 y3 ∧
     ivR34_nb9 y0r y1 y2 y3 < 2 ^ 134) ∧
    (W4_Toom4_L2.ivL2_r5s y0r y1 y2 y3 % 2 ^ 2 +
      2 ^ 2 * ((W4_Toom4_L2.ivL2_r5s y0r y1 y2 y3 / 2 ^ 2 + 2 ^ 134 - ivR34_nb9 y0r y1 y2 y3) % 2 ^ 134) =
      W4_Toom4_L2.ivL2_r10 y0r y1 y2 y3) ∧
    ((iv_S2 y0r y1 y2 y3 + (2 * ivR34_nb9 y0r y1 y2 y3) % 2 ^ 135) % 2 ^ 135 = 2 * ivR34_n3c4 y1 y2 y3 % 2 ^ 135 ∧
     ((2 * ivR34_nb9 y0r y1 y2 y3) % 2 ^ 135 + iv_S2 y0r y1 y2 y3) % 2 ^ 135 / 2 = ivR34_n3c4 y1 y2 y3) ∧
    (ivR34_n3c4 y1 y2 y3 % 2 ^ 132 = (2 ^ 132 - 3 * iv_c4 y1 y2 y3) % 2 ^ 132 ∧
     ivR34_nc4_132 y1 y2 y3 < 2 ^ 132 ∧
     ∀ q, q < 2 ^ 132 → (3 * q) % 2 ^ 132 = ivR34_n3c4 y1 y2 y3 % 2 ^ 132 → q = ivR34_nc4_132 y1 y2 y3) ∧
    ((ivR34_nc4_131 y1 y2 y3 + W4_Toom4_L2.ivL2_e1 y0r y1 y2 y3) % 2 ^ 131 = iv_c2 y0r y1 y2) := by
  have F := W4_Toom4_L2.interpL2_arith y0r y1 y2 y3 hy0r hy1 hy2 hy3
  have hy0 : iv_y0 y0r < 2 ^ 64 := by unfold iv_y0; omega
  obtain ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6⟩ := coeff_bounds (iv_y0 y0r) y1 y2 y3 hy0 hy1 hy2 hy3
  have hr3_mod8 : iv_r3 y0r y1 y2 y3 % 8 = 1 := by
    have hlin : iv_y0 y0r + 2 * y1 + 4 * y2 + 8 * y3 = 2 * (y0r + y1 + 2 * y2 + 4 * y3) + 1 := by
      unfold iv_y0; omega
    unfold iv_r3; rw [hlin]
    set m := y0r + y1 + 2 * y2 + 4 * y3
    have hex : ∃ q, m * m + m = 2 * q := by
      rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ⟨2 * k * k + k, by rw [hk]; ring⟩
      · exact ⟨2 * k * k + 3 * k + 1, by rw [hk]; ring⟩
    obtain ⟨q, hq⟩ := hex
    have hsq : (2 * m + 1) ^ 2 = 1 + 8 * q := by
      calc (2 * m + 1) ^ 2 = 1 + 4 * (m * m + m) := by ring
        _ = 1 + 4 * (2 * q) := by rw [hq]
        _ = 1 + 8 * q := by ring
    rw [← pow_two, hsq]; omega
  have hr4_mod8 : iv_r4 y0r y1 y2 y3 % 8 = 1 := by
    have hid := ECDSAAdd.Entrant.OptSquare.odd_abs_diff_sq_identity (y0r + 2 * y2) (y1 + 4 * y3)
    have ha : 2 * (y0r + 2 * y2) + 1 = iv_y0 y0r + 4 * y2 := by unfold iv_y0; omega
    rw [ha] at hid
    set g := if y0r + 2 * y2 < y1 + 4 * y3 then y1 + 4 * y3 - (y0r + 2 * y2) - 1 else y0r + 2 * y2 - (y1 + 4 * y3)
    have hex : ∃ q, g * g + g = 2 * q := by
      rcases Nat.even_or_odd g with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ⟨2 * k * k + k, by rw [hk]; ring⟩
      · exact ⟨2 * k * k + 3 * k + 1, by rw [hk]; ring⟩
    obtain ⟨q, hq⟩ := hex
    have hr4_eq : iv_r4 y0r y1 y2 y3 = (2 * g + 1) ^ 2 := by
      unfold iv_r4
      have harg : (iv_y0 y0r + 4 * y2 : Int) - 2 * (y1 + 4 * y3 : Int) =
          ((iv_y0 y0r + 4 * y2 : Nat) : Int) - ((2 * (y1 + 4 * y3) : Nat) : Int) := by push_cast; ring
      zify at hid ⊢
      rw [← pow_two, harg]
      rw [show |((iv_y0 y0r + 4 * y2 : Nat) : Int) - ((2 * (y1 + 4 * y3) : Nat) : Int)| =
          ((((iv_y0 y0r + 4 * y2 : Nat) : Int) - ((2 * (y1 + 4 * y3) : Nat) : Int)).natAbs : Int) from
        (Int.natCast_natAbs _).symm]
      simpa [pow_two, g] using hid.symm
    have hsq : (2 * g + 1) ^ 2 = 1 + 8 * q := by
      calc (2 * g + 1) ^ 2 = 1 + 4 * (g * g + g) := by ring
        _ = 1 + 4 * (2 * q) := by rw [hq]
        _ = 1 + 8 * q := by ring
    rw [hr4_eq, hsq]; omega
  have hr3_lt : iv_r3 y0r y1 y2 y3 < 2 ^ 136 := by
    have hs : iv_y0 y0r + 2 * y1 + 4 * y2 + 8 * y3 < 2 ^ 68 := by omega
    unfold iv_r3
    calc (iv_y0 y0r + 2 * y1 + 4 * y2 + 8 * y3) * (iv_y0 y0r + 2 * y1 + 4 * y2 + 8 * y3)
        < 2 ^ 68 * 2 ^ 68 := Nat.mul_lt_mul_of_lt_of_lt hs hs
      _ = 2 ^ 136 := by norm_num
  have hr4_lt : iv_r4 y0r y1 y2 y3 < 2 ^ 136 := by
    have h1 : (iv_y0 y0r : Int) + 4 * y2 < 5 * 2 ^ 64 := by omega
    have h2 : 2 * (y1 : Int) + 8 * y3 < 10 * 2 ^ 64 := by omega
    have hpos1 : (0 : Int) ≤ (iv_y0 y0r : Int) + 4 * y2 := by positivity
    have hpos2 : (0 : Int) ≤ 2 * (y1 : Int) + 8 * y3 := by positivity
    unfold iv_r4; zify
    set d : Int := (iv_y0 y0r : Int) - 2 * y1 + 4 * y2 - 8 * y3
    have hd_abs : |d| < 2 ^ 68 := by
      rw [abs_lt]; constructor <;> omega
    calc |((iv_y0 y0r : Int) + 4 * y2 - 2 * (y1 + 4 * y3))| *
          |((iv_y0 y0r : Int) + 4 * y2 - 2 * (y1 + 4 * y3))|
        = |d| ^ 2 := by rw [pow_two]; congr 1 <;> congr 1 <;> dsimp only [d] <;> ring
      _ < (2 ^ 68 : Int) ^ 2 := by nlinarith [abs_nonneg d]
      _ = (2 ^ 136 : Int) := by norm_num
  have hS2_ev : 2 * (iv_S2 y0r y1 y2 y3 / 2) = iv_S2 y0r y1 y2 y3 := by
    have hf := F.f02; omega
  have hS2_lt : iv_S2 y0r y1 y2 y3 < 2 ^ 134 := by
    have hf := F.f02; omega
  have h02 : (ivR34_nr4 y0r y1 y2 y3 + 2 ^ 133 - ivR34_nr3 y0r y1 y2 y3) % 2 ^ 133 = iv_S2 y0r y1 y2 y3 / 2 := by
    unfold ivR34_nr4 ivR34_nr3; have hf := F.f02; omega
  have hnr3_lt : ivR34_nr3 y0r y1 y2 y3 < 2 ^ 133 := by unfold ivR34_nr3; omega
  have h07 : (2 * ivR34_nr3 y0r y1 y2 y3 + W4_Toom4_L2.ivL2_e1 y0r y1 y2 y3) % 2 ^ 134 = ivR34_nb7 y0r y1 y2 y3 := by
    unfold ivR34_nr3 ivR34_nb7; have hf := F.f07; have hl := F.l06; omega
  have h08 : ivR34_nb7 y0r y1 y2 y3 % 2 ^ 4 +
      2 ^ 4 * ((ivR34_nb7 y0r y1 y2 y3 / 2 ^ 4 + iv_c6 y3) % 2 ^ 130) = ivR34_nb8 y0r y1 y2 y3 := by
    have hb7_m4 : W4_Toom4_L2.ivL2_b7 y0r y1 y2 y3 % 4 = 1 := by
      have hf7 := F.f07; omega
    set b7 := W4_Toom4_L2.ivL2_b7 y0r y1 y2 y3
    set c6 := iv_c6 y3
    set b8 := W4_Toom4_L2.ivL2_b8 y0r y1 y2 y3
    have hf8 := F.f08
    change b7 % 64 + 64 * ((b7 / 64 + 2 ^ 130 - c6) % 2 ^ 130) = b8 at hf8
    have hb7_eq : b7 = 1 + 4 * (b7 / 4) := by omega
    set q := b7 / 4
    have hq_div : b7 / 64 = q / 16 := by omega
    have hq_mod : b7 % 64 = 1 + 4 * (q % 16) := by omega
    rw [hq_div, hq_mod] at hf8
    have hb8q : b8 / 4 = q % 16 + 16 * ((q / 16 + 2 ^ 130 - c6) % 2 ^ 130) := by omega
    unfold ivR34_nb7 ivR34_nb8
    change (2 ^ 134 - q) % 2 ^ 134 % 16 + 16 * (((2 ^ 134 - q) % 2 ^ 134 / 16 + c6) % 2 ^ 130) =
      (2 ^ 134 - b8 / 4) % 2 ^ 134
    rw [hb8q]
    set x := (2 ^ 134 - q) % 2 ^ 134
    have hsplit : x % 16 + 16 * ((x / 16 + c6) % 2 ^ 130) = (x + 16 * c6) % 2 ^ 134 := by omega
    rw [hsplit]
    have hmod_add : (x + 16 * c6) % 2 ^ 134 = (2 ^ 134 - q + 16 * c6) % 2 ^ 134 := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [hmod_add]
    set M := (2 ^ 134 : Nat)
    set M130 := (2 ^ 130 : Nat)
    have hM : M = 16 * M130 := by norm_num [M, M130]
    have hsum_zero : ((M - q + 16 * c6) + (q % 16 + 16 * ((q / 16 + M130 - c6) % M130))) % M = 0 := by
      have hq_lt : q < M := by
        have hlt := F.f07
        have h1 : W4_Toom4_L2.ivL2_b7 y0r y1 y2 y3 < 2 ^ 136 := by
          have := Nat.mod_lt (iv_r3 y0r y1 y2 y3 / 2 ^ 2 + 2 ^ 134 - W4_Toom4_L2.ivL2_e1 y0r y1 y2 y3) (by norm_num : 0 < 2 ^ 134)
          omega
        change W4_Toom4_L2.ivL2_b7 y0r y1 y2 y3 / 4 < 2 ^ 134; omega
      have h16c6 : 16 * c6 < M := by have hc6_lt : c6 < 2 ^ 128 := hc6; omega
      have hinner : (q % 16 + 16 * ((q / 16 + M130 - c6) % M130)) % M = (q + M - 16 * c6) % M := by
        have hstep : 16 * ((q / 16 + M130 - c6) % M130) = (16 * (q / 16 + M130 - c6)) % (16 * M130) :=
          (Nat.mul_mod_mul_left 16 _ M130).symm
        rw [hM, hstep, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have hmul : q % 16 + 16 * (q / 16 + M130 - c6) = q + 16 * M130 - 16 * c6 := by omega
        rw [hmul]
      rw [Nat.add_mod, hinner, ← Nat.add_mod]
      have htot : (M - q + 16 * c6) + (q + M - 16 * c6) = 2 * M := by omega
      rw [htot, Nat.mul_mod_left]
    have hq_lt : q < M := by
      have hlt := F.f07
      have h1 : W4_Toom4_L2.ivL2_b7 y0r y1 y2 y3 < 2 ^ 136 := by
        have := Nat.mod_lt (iv_r3 y0r y1 y2 y3 / 2 ^ 2 + 2 ^ 134 - W4_Toom4_L2.ivL2_e1 y0r y1 y2 y3) (by norm_num : 0 < 2 ^ 134)
        omega
      change W4_Toom4_L2.ivL2_b7 y0r y1 y2 y3 / 4 < 2 ^ 134; omega
    have hrhs_lt : q % 16 + 16 * ((q / 16 + M130 - c6) % M130) < M := by
      have := Nat.mod_lt (q / 16 + M130 - c6) (by norm_num : 0 < M130)
      rw [hM]; omega
    set A := (M - q + 16 * c6) % M
    set B := q % 16 + 16 * ((q / 16 + M130 - c6) % M130)
    have hAB : (A + B) % M = 0 := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact hsum_zero
    have hA_lt : A < M := Nat.mod_lt _ (by norm_num [M])
    rcases Nat.eq_zero_or_pos B with hB0 | hBpos
    · rw [hB0] at hAB ⊢; simpa [Nat.mod_eq_of_lt hA_lt] using hAB
    · have hdiv : A + B = M * ((A + B) / M) := by have := Nat.div_add_mod (A + B) M; omega
      have hq1 : (A + B) / M = 1 := by
        have hpos : 0 < (A + B) / M := by
          by_contra h0
          have hz : (A + B) / M = 0 := Nat.eq_zero_of_not_pos h0
          rw [hz, Nat.mul_zero] at hdiv; omega
        have hlt2 : (A + B) / M < 2 := Nat.div_lt_of_lt_mul (by omega)
        omega
      rw [hq1, Nat.mul_one] at hdiv
      rw [Nat.mod_eq_of_lt (by omega : M - B < M)]; omega
  have h09 : ivR34_nb8 y0r y1 y2 y3 % 2 +
      2 * ((ivR34_nb8 y0r y1 y2 y3 / 2 + (y0r * y0r + y0r) / 2) % 2 ^ 133) = ivR34_nb9 y0r y1 y2 y3 := by
    have hb7_m4 : W4_Toom4_L2.ivL2_b7 y0r y1 y2 y3 % 4 = 1 := by
      have hf7 := F.f07; omega
    have hb8_m4 : W4_Toom4_L2.ivL2_b8 y0r y1 y2 y3 % 4 = 1 := by
      have hf8 := F.f08; omega
    have hc0_eq : iv_c0 y0r = 1 + 8 * ((y0r * y0r + y0r) / 2) := F.c0e.symm
    have hstep : (2 ^ 134 - W4_Toom4_L2.ivL2_b8 y0r y1 y2 y3 / 4 + 2 * ((y0r * y0r + y0r) / 2)) % 2 ^ 134 =
        (2 ^ 134 - W4_Toom4_L2.ivL2_b9 y0r y1 y2 y3) % 2 ^ 134 := by
      have hf9 := F.f09
      rw [hc0_eq] at hf9
      set b8q := W4_Toom4_L2.ivL2_b8 y0r y1 y2 y3 / 4
      set k := (y0r * y0r + y0r) / 2
      set b9 := W4_Toom4_L2.ivL2_b9 y0r y1 y2 y3
      have hb8_eq : W4_Toom4_L2.ivL2_b8 y0r y1 y2 y3 = 1 + 4 * b8q := by omega
      rw [hb8_eq] at hf9
      have hsub : (1 + 4 * b8q + 2 ^ 136 - (1 + 8 * k)) % 2 ^ 136 = 4 * ((b8q + 2 ^ 134 - 2 * k) % 2 ^ 134) := by
        have h1 : 1 + 4 * b8q + 2 ^ 136 - (1 + 8 * k) = 4 * (b8q + 2 ^ 134 - 2 * k) := by omega
        rw [h1]
        have h2 : (2 ^ 136 : Nat) = 4 * 2 ^ 134 := by norm_num
        rw [h2, Nat.mul_mod_mul_left]
      rw [hsub] at hf9
      have hb9_eq : (b8q + 2 ^ 134 - 2 * k) % 2 ^ 134 = b9 := by omega
      have hb8q_lt : b8q < 2 ^ 134 := by
        have hlt := F.f08
        have h1 : W4_Toom4_L2.ivL2_b8 y0r y1 y2 y3 < 2 ^ 136 := by
          have := Nat.mod_lt (W4_Toom4_L2.ivL2_b7 y0r y1 y2 y3 / 2 ^ 6 + 2 ^ 130 - iv_c6 y3) (by norm_num : 0 < 2 ^ 130)
          omega
        change W4_Toom4_L2.ivL2_b8 y0r y1 y2 y3 / 4 < 2 ^ 134; omega
      have h2k_lt : 2 * k < 2 ^ 134 := by
        have hc0_lt : iv_c0 y0r < 2 ^ 128 := hc0; omega
      have hb9_lt : b9 < 2 ^ 134 := by
        rw [← hb9_eq]; exact Nat.mod_lt _ (by norm_num)
      set M := (2 ^ 134 : Nat)
      have hsum : ((M - b8q + 2 * k) + b9) % M = 0 := by
        rw [Nat.add_mod, ← hb9_eq, Nat.mod_mod, ← Nat.add_mod]
        have htot : (M - b8q + 2 * k) + (b8q + M - 2 * k) = 2 * M := by omega
        rw [htot, Nat.mul_mod_left]
      set A := (M - b8q + 2 * k) % M
      have hAB : (A + b9) % M = 0 := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact hsum
      have hA_lt : A < M := Nat.mod_lt _ (by norm_num [M])
      rcases Nat.eq_zero_or_pos b9 with h0 | hpos
      · rw [h0] at hAB ⊢; simpa [Nat.mod_eq_of_lt hA_lt] using hAB
      · have hdiv : A + b9 = M * ((A + b9) / M) := by have := Nat.div_add_mod (A + b9) M; omega
        have hq1 : (A + b9) / M = 1 := by
          have hp : 0 < (A + b9) / M := by
            by_contra h0
            have hz : (A + b9) / M = 0 := Nat.eq_zero_of_not_pos h0
            rw [hz, Nat.mul_zero] at hdiv; omega
          have hl2 : (A + b9) / M < 2 := Nat.div_lt_of_lt_mul (by omega)
          omega
        rw [hq1, Nat.mul_one] at hdiv
        rw [Nat.mod_eq_of_lt (by omega : M - b9 < M)]; omega
    unfold ivR34_nb8 ivR34_nb9
    set x := (2 ^ 134 - W4_Toom4_L2.ivL2_b8 y0r y1 y2 y3 / 4) % 2 ^ 134
    set k := (y0r * y0r + y0r) / 2
    have hmod_eq : (x + 2 * k) % 2 ^ 134 = (2 ^ 134 - W4_Toom4_L2.ivL2_b9 y0r y1 y2 y3) % 2 ^ 134 := by
      have hx : x % 2 ^ 134 = (2 ^ 134 - W4_Toom4_L2.ivL2_b8 y0r y1 y2 y3 / 4) % 2 ^ 134 := Nat.mod_mod _ _
      rw [Nat.add_mod, hx, ← Nat.add_mod, hstep]
    have hsplit : x % 2 + 2 * ((x / 2 + k) % 2 ^ 133) = (x + 2 * k) % 2 ^ 134 := by
      omega
    exact hsplit.trans hmod_eq
  have hnb9_lt : ivR34_nb9 y0r y1 y2 y3 < 2 ^ 134 := by unfold ivR34_nb9; omega
  have h10 : W4_Toom4_L2.ivL2_r5s y0r y1 y2 y3 % 2 ^ 2 +
      2 ^ 2 * ((W4_Toom4_L2.ivL2_r5s y0r y1 y2 y3 / 2 ^ 2 + 2 ^ 134 - ivR34_nb9 y0r y1 y2 y3) % 2 ^ 134) =
      W4_Toom4_L2.ivL2_r10 y0r y1 y2 y3 := by
    unfold ivR34_nb9
    have hf := F.f10
    set r5q := W4_Toom4_L2.ivL2_r5s y0r y1 y2 y3 / 2 ^ 2
    set b9 := W4_Toom4_L2.ivL2_b9 y0r y1 y2 y3
    have hb9_lt : b9 < 2 ^ 134 := by
      have hlt : 2 ^ 2 * b9 < 2 ^ 136 := by rw [← F.f09]; exact Nat.mod_lt _ (by norm_num)
      have hpow : (2 ^ 136 : Nat) = 2 ^ 2 * 2 ^ 134 := by norm_num
      rw [hpow] at hlt; exact Nat.lt_of_mul_lt_mul_left hlt
    have heq : (r5q + 2 ^ 134 - (2 ^ 134 - b9) % 2 ^ 134) % 2 ^ 134 = (r5q + b9) % 2 ^ 134 := by
      rcases Nat.eq_zero_or_pos b9 with h0 | hp
      · rw [h0]; simp
      · rw [Nat.mod_eq_of_lt (by omega : 2 ^ 134 - b9 < 2 ^ 134)]
        have : r5q + 2 ^ 134 - (2 ^ 134 - b9) = r5q + b9 := by omega
        rw [this]
    rw [heq]; exact hf
  have h11a : (iv_S2 y0r y1 y2 y3 + (2 * ivR34_nb9 y0r y1 y2 y3) % 2 ^ 135) % 2 ^ 135 =
      2 * ivR34_n3c4 y1 y2 y3 % 2 ^ 135 := by
    have hf := F.f11
    have hl := F.l11
    set s2 := iv_S2 y0r y1 y2 y3
    set b9 := W4_Toom4_L2.ivL2_b9 y0r y1 y2 y3
    set c4 := iv_c4 y1 y2 y3
    have hb9_eq : ivR34_nb9 y0r y1 y2 y3 = (2 ^ 134 - b9) % 2 ^ 134 := rfl
    have hc4_eq : ivR34_n3c4 y1 y2 y3 = (2 ^ 134 - 3 * c4) % 2 ^ 134 := rfl
    rw [hb9_eq, hc4_eq]
    have h2m : (2 * ((2 ^ 134 - b9) % 2 ^ 134)) % 2 ^ 135 = (2 * (2 ^ 134 - b9)) % 2 ^ 135 := by
      have h : (2 ^ 135 : Nat) = 2 * 2 ^ 134 := by norm_num
      rw [h, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, Nat.mod_mod]
    have h2c : (2 * ((2 ^ 134 - 3 * c4) % 2 ^ 134)) % 2 ^ 135 = (2 * (2 ^ 134 - 3 * c4)) % 2 ^ 135 := by
      have h : (2 ^ 135 : Nat) = 2 * 2 ^ 134 := by norm_num
      rw [h, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, Nat.mod_mod]
    rw [Nat.add_mod, h2m, ← Nat.add_mod, h2c]
    have hsum : (s2 + 2 * (2 ^ 134 - b9) + 2 ^ 1 * (3 * c4)) % 2 ^ 135 = 0 := by
      have hb9_lt : b9 < 2 ^ 134 := by
        have hlt : 2 ^ 2 * b9 < 2 ^ 136 := by
          rw [← F.f09]; exact Nat.mod_lt _ (by norm_num)
        have hpow : (2 ^ 136 : Nat) = 2 ^ 2 * 2 ^ 134 := by norm_num
        rw [hpow] at hlt
        exact Nat.lt_of_mul_lt_mul_left hlt
      have hs2_lt : s2 < 2 ^ 134 := hS2_lt
      have hadd : (s2 + 2 * (2 ^ 134 - b9)) + (2 ^ 1 * b9 + 2 ^ 135 - s2) = 2 * 2 ^ 135 := by
        set M := (2 ^ 134 : Nat)
        have h2M : (2 ^ 135 : Nat) = 2 * M := by norm_num
        rw [h2M]; omega
      have h1 := Nat.add_mod (s2 + 2 * (2 ^ 134 - b9)) (2 ^ 1 * b9 + 2 ^ 135 - s2) (2 ^ 135)
      rw [hadd, Nat.mul_mod_left, hf] at h1
      rw [← Nat.mod_add_mod]
      exact h1.symm
    have hrhs : 2 * (2 ^ 134 - 3 * c4) % 2 ^ 135 = (2 ^ 135 - 2 ^ 1 * (3 * c4)) % 2 ^ 135 := by
      have : 2 * (2 ^ 134 - 3 * c4) = 2 ^ 135 - 2 ^ 1 * (3 * c4) := by
        set M := (2 ^ 134 : Nat)
        have h2M : (2 ^ 135 : Nat) = 2 * M := by norm_num
        rw [h2M]; omega
      rw [this]
    rw [hrhs]
    set X := (s2 + 2 * (2 ^ 134 - b9)) % 2 ^ 135
    set Y := 2 ^ 1 * (3 * c4)
    have hXY : (X + Y) % 2 ^ 135 = 0 := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, hsum]
    have hX_lt : X < 2 ^ 135 := Nat.mod_lt _ (by norm_num)
    have hY_lt : Y < 2 ^ 135 := by
      have : 2 * (3 * c4) < 2 * 2 ^ 134 := Nat.mul_lt_mul_of_pos_left (by omega) (by norm_num)
      simpa [Y, show (2 ^ 135 : Nat) = 2 * 2 ^ 134 by norm_num] using this
    set M5 := (2 ^ 135 : Nat)
    have hM5 : 0 < M5 := by norm_num [M5]
    rcases Nat.eq_zero_or_pos Y with hY0 | hYpos
    · rw [hY0] at hXY ⊢
      simpa [Nat.mod_eq_of_lt hX_lt] using hXY
    · have hsum_lt : X + Y < 2 * M5 := by omega
      have hXY_eq : X + Y = M5 := by
        have hdiv : X + Y = M5 * ((X + Y) / M5) := by
          have := Nat.div_add_mod (X + Y) M5; omega
        have hq_pos : 0 < (X + Y) / M5 := by
          by_contra h0
          have hz : (X + Y) / M5 = 0 := Nat.eq_zero_of_not_pos h0
          rw [hz, Nat.mul_zero] at hdiv; omega
        have hq_lt : (X + Y) / M5 < 2 := Nat.div_lt_of_lt_mul (by omega)
        have hq1 : (X + Y) / M5 = 1 := by omega
        rw [hq1, Nat.mul_one] at hdiv; exact hdiv
      rw [Nat.mod_eq_of_lt (by omega : M5 - Y < M5)]
      have hres : X = M5 - Y := by omega
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      exact hres
  have h11b : ((2 * ivR34_nb9 y0r y1 y2 y3) % 2 ^ 135 + iv_S2 y0r y1 y2 y3) % 2 ^ 135 / 2 =
      ivR34_n3c4 y1 y2 y3 := by
    rw [Nat.add_comm, h11a]
    have hlt : ivR34_n3c4 y1 y2 y3 < 2 ^ 134 := by unfold ivR34_n3c4; omega
    have : 2 * ivR34_n3c4 y1 y2 y3 < 2 ^ 135 := by omega
    rw [Nat.mod_eq_of_lt this]
    exact Nat.mul_div_right _ (by norm_num)
  have h12a : ivR34_n3c4 y1 y2 y3 % 2 ^ 132 = (2 ^ 132 - 3 * iv_c4 y1 y2 y3) % 2 ^ 132 := by
    unfold ivR34_n3c4
    set c4 := iv_c4 y1 y2 y3
    have hl := F.l11
    have h1 : ((2 ^ 134 - 3 * c4) % 2 ^ 134) % 2 ^ 132 = (2 ^ 134 - 3 * c4) % 2 ^ 132 :=
      Nat.mod_mod_of_dvd _ (by norm_num : (2 ^ 132 : Nat) ∣ 2 ^ 134)
    rw [h1]
    have h2 : 2 ^ 134 - 3 * c4 = 3 * 2 ^ 132 + (2 ^ 132 - 3 * c4) := by omega
    rw [h2, Nat.add_comm, Nat.add_mul_mod_self_right]
  have hnc4_lt : ivR34_nc4_132 y1 y2 y3 < 2 ^ 132 := by unfold ivR34_nc4_132; omega
  have h12u : ∀ q, q < 2 ^ 132 → (3 * q) % 2 ^ 132 = ivR34_n3c4 y1 y2 y3 % 2 ^ 132 →
      q = ivR34_nc4_132 y1 y2 y3 := by
    intro q hq hmod
    rw [h12a] at hmod
    have hl := F.l12
    have hsum : (3 * ((q + iv_c4 y1 y2 y3) % 2 ^ 132)) % 2 ^ 132 = 0 := by
      set c4 := iv_c4 y1 y2 y3
      have h3c4_lt : 3 * c4 < 2 ^ 132 := F.l11
      have : (3 * ((q + c4) % 2 ^ 132)) % 2 ^ 132 = (3 * q + 3 * c4) % 2 ^ 132 := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]; congr 1; ring
      rw [this, Nat.add_mod, hmod, ← Nat.add_mod]
      have hcancel : 2 ^ 132 - 3 * c4 + 3 * c4 = 2 ^ 132 := Nat.sub_add_cancel (Nat.le_of_lt h3c4_lt)
      rw [hcancel, Nat.mod_self]
    have hz : (q + iv_c4 y1 y2 y3) % 2 ^ 132 = 0 :=
      W4_Toom4_L2.l2_mul_mod_unique 3 132 ((q + iv_c4 y1 y2 y3) % 2 ^ 132) 0 (by norm_num)
        (Nat.mod_lt _ (by norm_num)) (by norm_num) (by simpa using hsum)
    unfold ivR34_nc4_132
    set c4 := iv_c4 y1 y2 y3
    set M := (2 ^ 132 : Nat)
    have hc4_lt : c4 < M := by have := F.l12; omega
    rcases Nat.eq_zero_or_pos c4 with hc0 | hcpos
    · rw [hc0] at hz ⊢
      simpa [Nat.mod_eq_of_lt hq] using hz
    · have hsum_lt : q + c4 < 2 * M := by omega
      have hdiv : q + c4 = M * ((q + c4) / M) := by
        have := Nat.div_add_mod (q + c4) M; omega
      have hq_pos : 0 < (q + c4) / M := by
        by_contra h0; push_neg at h0
        have : (q + c4) / M = 0 := by omega
        rw [this, Nat.mul_zero] at hdiv; omega
      have hq_lt : (q + c4) / M < 2 := Nat.div_lt_of_lt_mul (by omega)
      have hq1 : (q + c4) / M = 1 := by omega
      rw [hq1, Nat.mul_one] at hdiv
      rw [Nat.mod_eq_of_lt (by omega : M - c4 < M)]; omega
  have h13 : (ivR34_nc4_131 y1 y2 y3 + W4_Toom4_L2.ivL2_e1 y0r y1 y2 y3) % 2 ^ 131 = iv_c2 y0r y1 y2 := by
    unfold ivR34_nc4_131
    set c4 := iv_c4 y1 y2 y3
    set e1 := W4_Toom4_L2.ivL2_e1 y0r y1 y2 y3
    set c2 := iv_c2 y0r y1 y2
    have hl12 : c4 < 2 ^ 131 := by have := F.l12; omega
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hadd : (2 ^ 131 - c4) + e1 = e1 + 2 ^ 131 - c4 := by omega
    rw [hadd]
    exact F.f13
  exact ⟨⟨h02, hS2_ev, hS2_lt⟩, hnr3_lt, h07, h08, ⟨h09, hnb9_lt⟩, h10, ⟨h11a, h11b⟩,
    ⟨h12a, hnc4_lt, h12u⟩, h13⟩

/-! ### Static Counts for `toom4InterpFwdR34`, `toom4InterpRevR34`, `toom4CascadeFwdR34`, `toom4CascadeRevR34` -/

structure InterpKeptShapeR34 where
  k01 : List (Nat × Nat)
  k02 : List (Nat × Nat)
  k03 : List (Nat × Nat)
  k04 : List (Nat × Nat)
  k05 : List (Nat × Nat)
  k06 : List (Nat × Nat)
  k07 : List (Nat × Nat)
  k08 : List (Nat × Nat)
  k09 : List (Nat × Nat)
  k10 : List (Nat × Nat)
  k11 : List (Nat × Nat)
  k12 : List (Nat × Nat)
  k13 : List (Nat × Nat)
  k14 : List (Nat × Nat)
  k15 : List (Nat × Nat)
  k16 : List (Nat × Nat)
  k17 : List (Nat × Nat)
  k18 : List (Nat × Nat)
  k19 : List (Nat × Nat)
  k20 : List (Nat × Nat)
  k21 : List (Nat × Nat)
  deriving DecidableEq, Repr

def interpKeptShapeR34 (K : InterpKeptR34) : InterpKeptShapeR34 :=
  ⟨W4_Toom4_L2.bkShL2 K.k01, W4_Toom4_L2.bkShL2 K.k02, W4_Toom4_L2.bkShL2 K.k03, W4_Toom4_L2.bkShL2 K.k04,
   W4_Toom4_L2.bkShL2 K.k05, W4_Toom4_L2.bkShL2 K.k06, W4_Toom4_L2.bkShL2 K.k07, W4_Toom4_L2.bkShL2 K.k08,
   W4_Toom4_L2.bkShL2 K.k09, W4_Toom4_L2.bkShL2 K.k10, W4_Toom4_L2.bkShL2 K.k11, W4_Toom4_L2.bkShL2 K.k12,
   W4_Toom4_L2.bkShL2 K.k13, W4_Toom4_L2.bkShL2 K.k14, W4_Toom4_L2.bkShL2 K.k15, W4_Toom4_L2.bkShL2 K.k16,
   W4_Toom4_L2.bkShL2 K.k17, W4_Toom4_L2.bkShL2 K.k18, W4_Toom4_L2.bkShL2 K.k19, W4_Toom4_L2.bkShL2 K.k20,
   W4_Toom4_L2.bkShL2 K.k21⟩

def toom4InterpFwdR34Cnt (av : Nat) : Bool × Counts × InterpKeptShapeR34 × Nat :=
  let (ok01, c01, sh01, a01) := rsubKBCCnt 132 132 (av - 2)
  let (ok02, c02, sh02, a02) := subKBCCnt 133 133 false false (a01 + 1 + 1)
  let (ok03, c03, sh03, a03) := subKBCCnt 128 132 false false (a02 - 3)
  let (ok04, c04, sh04, a04) := subKBCCnt 128 132 false false (3 + a03 - 1)
  let (ok05, c05, sh05, a05) := subKBCCnt 132 132 false false (a04 + 1)
  let (ok06, c06, sh06, a06) := subKBCCnt 131 132 false false a05
  let (ok07, c07, sh07, a07) := addKBCCnt 131 134 false false (a06 + 1)
  let (ok08, c08, sh08, a08) := addKBCCnt 128 130 false false (a07 - 1)
  let (ok09, c09, sh09, a09) := addKBCCnt 125 133 false false (a08 + 1)
  let (ok10, c10, sh10, a10) := subKBCCnt 134 134 false false (a09 + 2)
  let (ok11, c11, sh11, a11) := addKBCCnt 134 135 false false (a10 - 1)
  let (ok12, c12, sh12, a12) := exactDiv2kp1KBCCnt 132 1 (a11 + 1 + 1)
  let (ok13, c13, sh13, a13) := addKBCCnt 131 131 false false (a12 + 2)
  let (ok14, c14, sh14, a14) := subKBCCnt 128 136 false false (a13 + 1 - 1)
  let (ok15, c15, sh15, a15) := subKBCCnt 128 130 false false (a14 + 1 - 3)
  let (ok16, c16, sh16, a16) := exactDiv2kp1KBCCnt 133 3 (3 + a15 + 2 + 1)
  let (ok17, c17, sh17, a17) := subKBCCnt 129 130 false false (a16 + 4)
  let (ok18, c18, sh18, a18) := subKBCCnt 130 132 false false (a17 + 1)
  let (ok19, c19, sh19, a19) := rsubKBCCnt 134 134 (a18 - 1 - 4)
  let (ok20, c20, sh20, a20) := exactDiv2km1KBCCnt 132 4 (a19 + 1 + 1)
  let (ok21, c21, sh21, a21) := subKBCCnt 128 129 false false (a20 + 4)
  let ok := decide (2 ≤ av) && ok01 && ok02 && decide (3 ≤ a02) && ok03 && decide (1 ≤ 3 + a03) &&
    ok04 && ok05 && ok06 && ok07 && decide (1 ≤ a07) && ok08 && ok09 && ok10 &&
    decide (1 ≤ a10) && ok11 && ok12 && ok13 && decide (1 ≤ a13 + 1) && ok14 &&
    decide (3 ≤ a14 + 1) && ok15 && ok16 && ok17 && ok18 && decide (1 ≤ a18) &&
    decide (4 ≤ a18 - 1) && ok19 && ok20 && ok21
  let c03f := ((⟨0, 0, 1⟩ : Counts).add c03).add ⟨0, 0, 1⟩
  let c15f := ((⟨0, 0, 1⟩ : Counts).add c15).add ⟨0, 0, 1⟩
  let cnt := (((((((((((((((((((((c01.add c02).add c03f).add c04).add c05).add c06).add c07).add c08).add c09).add c10).add c11).add ⟨0, 0, 1⟩).add c12).add ⟨0, 0, 2⟩).add c13).add c14).add c15f).add c16).add c17).add c18).add c19).add c20).add c21
  let sh : InterpKeptShapeR34 := ⟨sh01, sh02, sh03, sh04, sh05, sh06, sh07, sh08, sh09, sh10, sh11, sh12, sh13, sh14, sh15, sh16, sh17, sh18, sh19, sh20, sh21⟩
  (ok, cnt, sh, a21 + 5 + 1)

def toom4InterpRevR34Cnt (sh : InterpKeptShapeR34) (av : Nat) : Bool × Counts × Nat :=
  let (ok21, c21, a21) := subKBCRevCnt 128 129 sh.k21 false false (av - 1 - 5)
  let (ok20, c20, a20) := exactMul2km1KBCCnt 132 4 sh.k20 (a21 - 4)
  let (ok19, c19, a19) := rsubKBCRevCnt 134 134 sh.k19 (a20 - 1 - 1)
  let (ok18, c18, a18) := subKBCRevCnt 130 132 sh.k18 false false (a19 + 4 + 1)
  let (ok17, c17, a17) := subKBCRevCnt 129 130 sh.k17 false false (a18 - 1)
  let (ok16, c16, a16) := exactMul2kp1KBCCnt 133 3 sh.k16 (a17 - 4)
  let (ok15, c15, a15) := subKBCRevCnt 128 130 sh.k15 false false (a16 - 1 - 2 - 3)
  let (ok14, c14, a14) := subKBCRevCnt 128 136 sh.k14 false false (3 + a15 - 1)
  let (ok13, c13, a13) := addKBCRevCnt 131 131 sh.k13 false false (a14 + 1 - 1)
  let (ok12, c12, a12) := exactMul2kp1KBCCnt 132 1 sh.k12 (a13 - 2)
  let (ok11, c11, a11) := addKBCRevCnt 134 135 sh.k11 false false (a12 - 1 - 1)
  let (ok10, c10, a10) := subKBCRevCnt 134 134 sh.k10 false false (a11 + 1)
  let (ok09, c09, a09) := addKBCRevCnt 125 133 sh.k09 false false (a10 - 2)
  let (ok08, c08, a08) := addKBCRevCnt 128 130 sh.k08 false false (a09 - 1)
  let (ok07, c07, a07) := addKBCRevCnt 131 134 sh.k07 false false (a08 + 1)
  let (ok06, c06, a06) := subKBCRevCnt 131 132 sh.k06 false false (a07 - 1)
  let (ok05, c05, a05) := subKBCRevCnt 132 132 sh.k05 false false a06
  let (ok04, c04, a04) := subKBCRevCnt 128 132 sh.k04 false false (a05 - 1)
  let (ok03, c03, a03) := subKBCRevCnt 128 132 sh.k03 false false (a04 + 1 - 3)
  let (ok02, c02, a02) := subKBCRevCnt 133 133 sh.k02 false false (3 + a03)
  let (ok01, c01, a01) := rsubKBCRevCnt 132 132 sh.k01 (a02 - 1 - 1)
  let ok := decide (1 ≤ av) && decide (5 ≤ av - 1) && ok21 && decide (4 ≤ a21) && ok20 &&
    decide (1 ≤ a20) && decide (1 ≤ a20 - 1) && ok19 && ok18 && decide (1 ≤ a18) && ok17 &&
    decide (4 ≤ a17) && ok16 && decide (1 ≤ a16) && decide (2 ≤ a16 - 1) &&
    decide (3 ≤ a16 - 1 - 2) && ok15 && decide (1 ≤ 3 + a15) && ok14 && decide (1 ≤ a14 + 1) &&
    ok13 && decide (2 ≤ a13) && ok12 && decide (1 ≤ a12) && decide (1 ≤ a12 - 1) && ok11 && ok10 &&
    decide (2 ≤ a10) && ok09 && decide (1 ≤ a09) && ok08 && ok07 && decide (1 ≤ a07) && ok06 &&
    ok05 && decide (1 ≤ a05) && ok04 && decide (3 ≤ a04 + 1) && ok03 && ok02 &&
    decide (1 ≤ a02) && decide (1 ≤ a02 - 1) && ok01
  let c15f := ((⟨0, 0, 1⟩ : Counts).add c15).add ⟨0, 0, 1⟩
  let c03f := ((⟨0, 0, 1⟩ : Counts).add c03).add ⟨0, 0, 1⟩
  let cnt := (((((((((((((((((((((c21.add c20).add c19).add c18).add c17).add c16).add c15f).add c14).add c13).add ⟨0, 0, 2⟩).add c12).add ⟨0, 0, 1⟩).add c11).add c10).add c09).add c08).add c07).add c06).add c05).add c04).add c03f).add c02).add c01
  (ok, cnt, a01 + 2)

def toom4CascadeFwdR34Cnt (av : Nat) : Bool × Counts × CascadeShape × Nat :=
  let ok1 := decide (63 ≤ av)
  let c1 := addGidneyCnt 63 63 false true
  let av1 := av - 1
  let r2 := addKBCCnt 65 130 true false av1
  let r3 := addKBCCnt 66 130 false false r2.2.2.2
  let r4 := rsubKBCCnt 66 131 r3.2.2.2
  let r5 := addKBCCnt 65 128 false false (r4.2.2.2 + 1)
  let ok6 := decide (2 ≤ r5.2.2.2)
  let av6 := r5.2.2.2 - 2
  let r6 := addKBCCnt 65 128 false false av6
  let ok := ok1 && r2.1 && r3.1 && r4.1 && r5.1 && ok6 && r6.1
  let cnt := c1.add r2.2.1 |>.add r3.2.1 |>.add r4.2.1 |>.add r5.2.1 |>.add ⟨0, 0, 1⟩ |>.add r6.2.1
  (ok, cnt, ⟨r2.2.2.1, r3.2.2.1, r4.2.2.1, r5.2.2.1, r6.2.2.1⟩, r6.2.2.2)

def toom4CascadeRevR34Cnt (sh : CascadeShape) (av : Nat) : Bool × Counts × Nat :=
  let r6 := addKBCRevCnt 65 128 sh.kc6 false false av
  let av2 := 2 + r6.2.2
  let r5 := addKBCRevCnt 65 128 sh.kc5 false false av2
  let ok4g := decide (1 ≤ r5.2.2)
  let r4 := rsubKBCRevCnt 66 131 sh.kc4 (r5.2.2 - 1)
  let r3 := addKBCRevCnt 66 130 sh.kc3 false false r4.2.2
  let r2 := addKBCRevCnt 65 130 sh.kc2 true false r3.2.2
  let ok1 := decide (62 ≤ r2.2.2)
  let c1 := subGidneyCout0TCnt 63 63 false
  let av7 := r2.2.2 + 1
  let ok := r6.1 && r5.1 && ok4g && r4.1 && r3.1 && r2.1 && ok1
  let cnt := r6.2.1.add ⟨0, 0, 1⟩ |>.add r5.2.1 |>.add r4.2.1 |>.add r3.2.1 |>.add r2.2.1 |>.add c1
  (ok, cnt, av7)

section R34StatProofs

attribute [local irreducible]
  alloc alloc1 alloc2 alloc3 release release1
  grow shrinkTop rshiftRelease lshiftAlloc
  addGidney subGidneyCout0T addKBC addKBCRev subKBC subKBCRev rsubKBC rsubKBCRev
  exactDiv2kp1KBC exactMul2kp1KBC exactDiv2km1KBC exactMul2km1KBC
  addGidneyCnt subGidneyCout0TCnt addKBCCnt addKBCRevCnt subKBCCnt subKBCRevCnt
  rsubKBCCnt rsubKBCRevCnt exactDiv2kp1KBCCnt exactMul2kp1KBCCnt
  exactDiv2km1KBCCnt exactMul2km1KBCCnt
  ECDSAAdd.wires ECDSAAdd.toffoliCount ECDSAAdd.measurementCount Challenge.gateSlots

private theorem progStat_CX' {U : List Wire} {c t : Wire}
    (hc : c ∈ U) (ht : t ∈ U) (hne : c ≠ t) :
    ProgStat U [.CX c t] ⟨0, 0, 1⟩ :=
  ProgStat.CX hc ht hne

theorem toom4CascadeFwdR34_stat {U : List Wire} (y3_0 : Wire) (I : InterpRegs) (pool : Pool)
    (hctx : CtxOK U ([y3_0] ++ W4_Toom4_Square.interpRegsWires I ++ pool)) (hI : InterpRegsLenR34 I)
    (hok : (toom4CascadeFwdR34Cnt pool.length).1 = true) :
    let res := toom4CascadeFwdR34 y3_0 I pool
    let cnt := toom4CascadeFwdR34Cnt pool.length
    ProgStat U res.1 cnt.2.1 ∧
    res.2.1.length = 130 ∧
    W4_Toom4_Square.cascadeStateShape res.2.2.1 = cnt.2.2.1 ∧
    res.2.2.2.length = cnt.2.2.2 ∧
    W4_Toom4_Square.CascadeInv I res.2.2.1 ∧
    ∀ w, (W4_Toom4_Square.interpRegsWires { I with c4 := res.2.1 }).count w +
      (W4_Toom4_Square.cascadeStateWires res.2.2.1).count w + res.2.2.2.count w =
      (W4_Toom4_Square.interpRegsWires I).count w + pool.count w := by
  unfold toom4CascadeFwdR34Cnt at hok ⊢
  unfold toom4CascadeFwdR34
  dsimp (config := { etaStruct := .none }) only at hok ⊢
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨ok1, ok2⟩, ok3⟩, ok4⟩, ok5⟩, ok6⟩, ok7⟩ := hok
  have h63 : 63 ≤ pool.length := of_decide_eq_true ok1
  obtain ⟨hr0_l, hc1_l, hc2_l, hc3_l, hc4_l, hc5_l, hr6_l⟩ := hI
  have hIw : ∀ w, (W4_Toom4_Square.interpRegsWires I).count w =
      I.r0Hi.count w + I.c1Hi.count w + I.c2.count w + I.c3.count w +
      I.c4.count w + I.c5Hi.count w + I.r6Hi.count w := fun w => by
    simp only [W4_Toom4_Square.interpRegsWires, List.count_append]
  have hs1a : (W4_Toom4_Square.slice I.r0Hi 62 125).length = 63 := W4_Toom4_Square.slice_length_of_le _ 62 125 (by omega)
  have hs1b : (W4_Toom4_Square.slice I.c1Hi 0 63).length = 63 := W4_Toom4_Square.slice_length_of_le _ 0 63 (by omega)
  have hs2 : (W4_Toom4_Square.slice I.c1Hi 63 128).length = 65 := W4_Toom4_Square.slice_length_of_le _ 63 128 (by omega)
  have hs3 : (W4_Toom4_Square.slice I.c2 64 130).length = 66 := W4_Toom4_Square.slice_length_of_le _ 64 130 (by omega)
  have hs4 : (W4_Toom4_Square.slice I.c3 64 130).length = 66 := W4_Toom4_Square.slice_length_of_le _ 64 130 (by omega)
  have hs6 : (W4_Toom4_Square.slice I.c5Hi 63 128).length = 65 := W4_Toom4_Square.slice_length_of_le _ 63 128 (by omega)
  have ha1 := W4_Toom4_Square.alloc1_spec pool (by omega)
  rcases he1 : alloc1 pool with ⟨k1, p0⟩; rw [he1] at ha1; dsimp (config := { etaStruct := .none }) only at ha1 ⊢; clear he1
  have ha62 := W4_Toom4_Square.alloc_spec 62 p0 (by rw [ha1.1]; omega)
  rcases he62 : alloc 62 p0 with ⟨cs62, p0a⟩; rw [he62] at ha62; dsimp (config := { etaStruct := .none }) only at ha62 ⊢; clear he62
  have hr62 := W4_Toom4_Square.release_spec cs62 p0a
  obtain ⟨pool1, hpool1⟩ : ∃ z, release cs62 p0a = z := ⟨_, rfl⟩; rw [hpool1] at hr62 ⊢; clear hpool1
  have hp1_l : pool1.length = pool.length - 1 := by rw [hr62.1, ha62.1, ha62.2.1, ha1.1]; omega
  have hp1_c : ∀ w, [k1].count w + pool1.count w = pool.count w := fun w => by
    rw [hr62.2 w]; have ha1w := ha1.2 w; have ha62w := ha62.2.2 w; omega
  have h1 := W4_Toom4_Square.addGidney_stat (W4_Toom4_Square.slice I.r0Hi 62 125) (W4_Toom4_Square.slice I.c1Hi 0 63) cs62 none (some k1)
    (hctx.of_count_le fun w => by
      have hiw := hIw w; have hsl1 := W4_Toom4_Square.count_slice_le I.r0Hi 62 125 w
      have hsl2 := W4_Toom4_Square.count_slice_le I.c1Hi 0 63 w; have ha1w := ha1.2 w; have ha62w := ha62.2.2 w
      simp only [W4_Toom4_Square.optL_none, W4_Toom4_Square.optL_some, List.count_append, List.count_nil]; omega)
    (by rw [hs1b, ha62.1])
  rw [hs1a, hs1b, Option.isSome_none, Option.isSome_some] at h1
  have h2 := W4_Toom4_Square.addKBC_stat (W4_Toom4_Square.slice I.c1Hi 63 128) I.c2 (some k1) none pool1
    (hctx.of_count_le fun w => by
      have hiw := hIw w; have hsl := W4_Toom4_Square.count_slice_le I.c1Hi 63 128 w; have hp1w := hp1_c w
      simp only [W4_Toom4_Square.optL_none, W4_Toom4_Square.optL_some, List.count_append, List.count_nil]; omega)
    (by rw [hs2, hc2_l, hp1_l]; exact ok2)
  rcases he2 : addKBC (W4_Toom4_Square.slice I.c1Hi 63 128) I.c2 (some k1) none pool1 with ⟨p2, kc2, pool2⟩
  rw [he2, hs2, hc2_l, Option.isSome_some, Option.isSome_none, hp1_l] at h2; dsimp (config := { etaStruct := .none }) only at h2 ⊢; clear he2
  have h3 := W4_Toom4_Square.addKBC_stat (W4_Toom4_Square.slice I.c2 64 130) I.c3 none none pool2
    (hctx.of_count_le fun w => by
      have hiw := hIw w; have hsl := W4_Toom4_Square.count_slice_le I.c2 64 130 w; have hp1w := hp1_c w; have h2w := h2.2.2.2 w
      simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_nil]; omega)
    (by rw [hs3, hc3_l, h2.2.2.1]; exact ok3)
  rcases he3 : addKBC (W4_Toom4_Square.slice I.c2 64 130) I.c3 none none pool2 with ⟨p3, kc3, pool3⟩
  rw [he3, hs3, hc3_l, Option.isSome_none, h2.2.2.1] at h3; dsimp (config := { etaStruct := .none }) only at h3 ⊢; clear he3
  have h4 := W4_Toom4_Square.rsubKBC_stat (W4_Toom4_Square.slice I.c3 64 130) I.c4 pool3
    (hctx.of_count_le fun w => by
      have hiw := hIw w; have hsl := W4_Toom4_Square.count_slice_le I.c3 64 130 w; have hp1w := hp1_c w
      have h2w := h2.2.2.2 w; have h3w := h3.2.2.2 w; simp only [List.count_append]; omega)
    (by rw [hs4, hc4_l, h3.2.2.1]; exact ok4)
  rcases he4 : rsubKBC (W4_Toom4_Square.slice I.c3 64 130) I.c4 pool3 with ⟨p4, kc4, pool4⟩
  rw [he4, hs4, hc4_l, h3.2.2.1] at h4; dsimp (config := { etaStruct := .none }) only at h4 ⊢; clear he4
  have hsh := W4_Toom4_Square.shrinkTop_spec I.c4 1 pool4 (by omega)
  rcases hesh : shrinkTop I.c4 1 pool4 with ⟨c4_130, pool4a⟩
  rw [hesh] at hsh; dsimp (config := { etaStruct := .none }) only at hsh ⊢; clear hesh
  have hc4_130_l : c4_130.length = 130 := by omega
  have hp4a_l : pool4a.length = (rsubKBCCnt 66 131 (addKBCCnt 66 130 false false (addKBCCnt 65 130 true false (pool.length - 1)).2.2.2).2.2.2).2.2.2 + 1 := by
    rw [hsh.2.1, h4.2.2.1]
  have hs5 : (W4_Toom4_Square.slice c4_130 65 130).length = 65 := W4_Toom4_Square.slice_length_of_le _ 65 130 (by omega)
  have h5 := W4_Toom4_Square.addKBC_stat (W4_Toom4_Square.slice c4_130 65 130) I.c5Hi none none pool4a
    (hctx.of_count_le fun w => by
      have hiw := hIw w; have hsl := W4_Toom4_Square.count_slice_le c4_130 65 130 w; have hshw := hsh.2.2 w
      have hp1w := hp1_c w; have h2w := h2.2.2.2 w; have h3w := h3.2.2.2 w; have h4w := h4.2.2.2 w
      simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_nil]; omega)
    (by rw [hs5, hc5_l, hp4a_l]; exact ok5)
  rcases he5 : addKBC (W4_Toom4_Square.slice c4_130 65 130) I.c5Hi none none pool4a with ⟨p5, kc5, pool5⟩
  rw [he5, hs5, hc5_l, Option.isSome_none, hp4a_l] at h5; dsimp (config := { etaStruct := .none }) only at h5 ⊢; clear he5
  have ha6 := W4_Toom4_Square.alloc2_spec pool5 (by rw [h5.2.2.1]; exact of_decide_eq_true ok6)
  rcases he6a : alloc2 pool5 with ⟨c6_0, c6_1, pool6⟩; rw [he6a] at ha6; dsimp (config := { etaStruct := .none }) only at ha6 ⊢; clear he6a
  set c6 := c6_0 :: c6_1 :: I.r6Hi
  have hc6_l : c6.length = 128 := by simp [c6, hr6_l]
  have hc6_c : ∀ w, c6.count w = [c6_0].count w + [c6_1].count w + I.r6Hi.count w := fun w => by
    simp only [c6, List.count_cons, List.count_nil]; omega
  have h6 := W4_Toom4_Square.addKBC_stat (W4_Toom4_Square.slice I.c5Hi 63 128) c6 none none pool6
    (hctx.of_count_le fun w => by
      have hiw := hIw w; have hsl := W4_Toom4_Square.count_slice_le I.c5Hi 63 128 w; have hc6w := hc6_c w
      have hshw := hsh.2.2 w; have hp1w := hp1_c w; have h2w := h2.2.2.2 w; have h3w := h3.2.2.2 w
      have h4w := h4.2.2.2 w; have h5w := h5.2.2.2 w; have ha6w := ha6.2 w
      simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_nil]; omega)
    (by rw [hs6, hc6_l, ha6.1, h5.2.2.1]; exact ok7)
  rcases he6 : addKBC (W4_Toom4_Square.slice I.c5Hi 63 128) c6 none none pool6 with ⟨p6, kc6, pool7⟩
  rw [he6, hs6, hc6_l, Option.isSome_none, ha6.1, h5.2.2.1] at h6; dsimp (config := { etaStruct := .none }) only at h6 ⊢; clear he6
  have hCX : ProgStat U [.CX y3_0 c6_0] ⟨0, 0, 1⟩ :=
    progStat_CX'
      (hctx.mem_of_count_le fun w => by simp only [List.count_append]; omega)
      (hctx.mem_of_count_le fun w => by
        have hiw := hIw w; have hc6w := hc6_c w
        have hshw := hsh.2.2 w; have hp1w := hp1_c w; have h2w := h2.2.2.2 w; have h3w := h3.2.2.2 w
        have h4w := h4.2.2.2 w; have h5w := h5.2.2.2 w; have ha6w := ha6.2 w
        simp only [List.count_append, List.count_cons, List.count_nil] at *; omega)
      (hctx.ne_of_count_le fun w => by
        have hiw := hIw w; have hc6w := hc6_c w
        have hshw := hsh.2.2 w; have hp1w := hp1_c w; have h2w := h2.2.2.2 w; have h3w := h3.2.2.2 w
        have h4w := h4.2.2.2 w; have h5w := h5.2.2.2 w; have ha6w := ha6.2 w
        simp only [List.count_append, List.count_cons, List.count_nil] at *; omega)
  refine ⟨((((((h1.append h2.1).append h3.1).append h4.1).append h5.1).append hCX).append h6.1),
    hc4_130_l, ?_, h6.2.2.1, rfl, fun w => ?_⟩
  · simp only [W4_Toom4_Square.cascadeStateShape, h2.2.1, h3.2.1, h4.2.1, h5.2.1, h6.2.1]
  · have hshw := hsh.2.2 w; have hp1w := hp1_c w; have h2w := h2.2.2.2 w; have h3w := h3.2.2.2 w
    have h4w := h4.2.2.2 w; have h5w := h5.2.2.2 w; have ha6w := ha6.2 w; have h6w := h6.2.2.2 w
    simp only [W4_Toom4_Square.interpRegsWires, W4_Toom4_Square.cascadeStateWires,
      List.count_append, List.count_cons, List.count_nil] at *
    omega

theorem toom4CascadeRevR34_stat {U : List Wire} (y3_0 : Wire) (I : InterpRegs)
    (c4_130 : List Wire) (C : CascadeState) (pool : Pool)
    (hctx : CtxOK U ([y3_0] ++ W4_Toom4_Square.interpRegsWires { I with c4 := c4_130 } ++
      W4_Toom4_Square.cascadeStateWires C ++ pool))
    (hI : W4_Toom4_Square.InterpRegsLen { I with c4 := c4_130 })
    (hInv : W4_Toom4_Square.CascadeInv I C)
    (hok : (toom4CascadeRevR34Cnt (W4_Toom4_Square.cascadeStateShape C) pool.length).1 = true) :
    let res := toom4CascadeRevR34 y3_0 I c4_130 C pool
    let cnt := toom4CascadeRevR34Cnt (W4_Toom4_Square.cascadeStateShape C) pool.length
    ProgStat U res.1 cnt.2.1 ∧
    res.2.1.length = 131 ∧
    res.2.2.length = cnt.2.2 ∧
    ∀ w, res.2.1.count w + res.2.2.count w =
      c4_130.count w + (W4_Toom4_Square.cascadeStateWires C).count w + pool.count w := by
  unfold toom4CascadeRevR34Cnt W4_Toom4_Square.cascadeStateShape at hok ⊢
  unfold toom4CascadeRevR34
  dsimp (config := { etaStruct := .none }) only at hok ⊢
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨ok6, ok5⟩, ok4g⟩, ok4⟩, ok3⟩, ok2⟩, ok1⟩ := hok
  obtain ⟨hr0_l, hc1_l, hc2_l, hc3_l, hc4_l, hc5_l, hr6_l⟩ := hI
  dsimp only at hr0_l hc1_l hc2_l hc3_l hc4_l hc5_l hr6_l
  have hIw : ∀ w, (W4_Toom4_Square.interpRegsWires { I with c4 := c4_130 }).count w =
      I.r0Hi.count w + I.c1Hi.count w + I.c2.count w + I.c3.count w +
      c4_130.count w + I.c5Hi.count w + I.r6Hi.count w := fun w => by
    simp only [W4_Toom4_Square.interpRegsWires, List.count_append]
  have hCw : ∀ w, (W4_Toom4_Square.cascadeStateWires C).count w =
      [C.k1].count w + (C.kc2.map BankEntry.kc).count w + (C.kc3.map BankEntry.kc).count w +
      (C.kc4.map BankEntry.kc).count w + (C.kc5.map BankEntry.kc).count w +
      (C.kc6.map BankEntry.kc).count w + [C.c6_0].count w + [C.c6_1].count w := fun w => by
    simp only [W4_Toom4_Square.cascadeStateWires, List.count_append, List.count_cons, List.count_nil]; omega
  have hc6_l : C.c6.length = 128 := by rw [hInv]; simp [hr6_l]
  have hc6_c : ∀ w, C.c6.count w = [C.c6_0].count w + [C.c6_1].count w + I.r6Hi.count w := fun w => by
    rw [hInv]; simp only [List.count_cons, List.count_nil]; omega
  have hs1a : (W4_Toom4_Square.slice I.r0Hi 62 125).length = 63 := W4_Toom4_Square.slice_length_of_le _ 62 125 (by omega)
  have hs1b : (W4_Toom4_Square.slice I.c1Hi 0 63).length = 63 := W4_Toom4_Square.slice_length_of_le _ 0 63 (by omega)
  have hs2 : (W4_Toom4_Square.slice I.c1Hi 63 128).length = 65 := W4_Toom4_Square.slice_length_of_le _ 63 128 (by omega)
  have hs3 : (W4_Toom4_Square.slice I.c2 64 130).length = 66 := W4_Toom4_Square.slice_length_of_le _ 64 130 (by omega)
  have hs4 : (W4_Toom4_Square.slice I.c3 64 130).length = 66 := W4_Toom4_Square.slice_length_of_le _ 64 130 (by omega)
  have hs5 : (W4_Toom4_Square.slice c4_130 65 130).length = 65 := W4_Toom4_Square.slice_length_of_le _ 65 130 (by omega)
  have hs6 : (W4_Toom4_Square.slice I.c5Hi 63 128).length = 65 := W4_Toom4_Square.slice_length_of_le _ 63 128 (by omega)
  have h6 := W4_Toom4_Square.addKBCRev_stat (W4_Toom4_Square.slice I.c5Hi 63 128) C.c6 C.kc6 none none pool
    (hctx.of_count_le fun w => by
      have hiw := hIw w; have hcw := hCw w; have hc6w := hc6_c w; have hsl := W4_Toom4_Square.count_slice_le I.c5Hi 63 128 w
      simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_nil]; omega)
    (by rw [hs6, hc6_l]; exact ok6)
  rw [hs6, hc6_l, Option.isSome_none] at h6
  rcases he6 : addKBCRev (W4_Toom4_Square.slice I.c5Hi 63 128) C.c6 C.kc6 none none pool with ⟨p6, pool1⟩
  rw [he6] at h6; dsimp only at h6 ⊢; clear he6
  have hr2 := W4_Toom4_Square.release_spec [C.c6_0, C.c6_1] pool1
  set pool2 := release [C.c6_0, C.c6_1] pool1
  have hp2_l : pool2.length = 2 + (addKBCRevCnt 65 128 (C.kc6.map (fun e => (e.pos, e.bsz))) false false pool.length).2.2 := by
    rw [hr2.1, h6.2.1]; rfl
  have hCX : ProgStat U [.CX y3_0 C.c6_0] ⟨0, 0, 1⟩ :=
    progStat_CX'
      (hctx.mem_of_count_le fun w => by simp only [List.count_append]; omega)
      (hctx.mem_of_count_le fun w => by have h := hCw w; simp only [List.count_append]; omega)
      (hctx.ne_of_count_le fun w => by have h := hCw w; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega)
  have h5 := W4_Toom4_Square.addKBCRev_stat (W4_Toom4_Square.slice c4_130 65 130) I.c5Hi C.kc5 none none pool2
    (hctx.of_count_le fun w => by
      have hiw := hIw w; have hcw := hCw w; have hsl := W4_Toom4_Square.count_slice_le c4_130 65 130 w
      have h6w := h6.2.2 w; have hr2w := hr2.2 w
      simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by rw [hs5, hc5_l, hp2_l]; exact ok5)
  rw [hs5, hc5_l, Option.isSome_none, hp2_l] at h5
  rcases he5 : addKBCRev (W4_Toom4_Square.slice c4_130 65 130) I.c5Hi C.kc5 none none pool2 with ⟨p5, pool3⟩
  rw [he5] at h5; dsimp only at h5 ⊢; clear he5
  have hg4 := W4_Toom4_Square.grow_spec c4_130 1 pool3 (by rw [h5.2.1]; exact of_decide_eq_true ok4g)
  rcases he4g : grow c4_130 1 pool3 with ⟨c4_131, pool3a⟩
  rw [he4g] at hg4; dsimp only at hg4 ⊢; clear he4g
  have hc4_131_l : c4_131.length = 131 := by omega
  have hp3a_l : pool3a.length = (addKBCRevCnt 65 128 (C.kc5.map (fun e => (e.pos, e.bsz))) false false
      (2 + (addKBCRevCnt 65 128 (C.kc6.map (fun e => (e.pos, e.bsz))) false false pool.length).2.2)).2.2 - 1 := by
    rw [hg4.2.1, h5.2.1]
  have h4 := W4_Toom4_Square.rsubKBCRev_stat (W4_Toom4_Square.slice I.c3 64 130) c4_131 C.kc4 pool3a
    (hctx.of_count_le fun w => by
      have hiw := hIw w; have hcw := hCw w; have hsl := W4_Toom4_Square.count_slice_le I.c3 64 130 w
      have h6w := h6.2.2 w; have hr2w := hr2.2 w; have h5w := h5.2.2 w; have hgw := hg4.2.2 w
      simp only [List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by rw [hs4, hc4_131_l, hp3a_l]; exact ok4)
  rw [hs4, hc4_131_l, hp3a_l] at h4
  rcases he4 : rsubKBCRev (W4_Toom4_Square.slice I.c3 64 130) c4_131 C.kc4 pool3a with ⟨p4, pool4⟩
  rw [he4] at h4; dsimp only at h4 ⊢; clear he4
  have h3 := W4_Toom4_Square.addKBCRev_stat (W4_Toom4_Square.slice I.c2 64 130) I.c3 C.kc3 none none pool4
    (hctx.of_count_le fun w => by
      have hiw := hIw w; have hcw := hCw w; have hsl := W4_Toom4_Square.count_slice_le I.c2 64 130 w
      have h6w := h6.2.2 w; have hr2w := hr2.2 w; have h5w := h5.2.2 w; have hgw := hg4.2.2 w; have h4w := h4.2.2 w
      simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by rw [hs3, hc3_l, h4.2.1]; exact ok3)
  rw [hs3, hc3_l, Option.isSome_none, h4.2.1] at h3
  rcases he3 : addKBCRev (W4_Toom4_Square.slice I.c2 64 130) I.c3 C.kc3 none none pool4 with ⟨p3, pool5⟩
  rw [he3] at h3; dsimp only at h3 ⊢; clear he3
  have h2 := W4_Toom4_Square.addKBCRev_stat (W4_Toom4_Square.slice I.c1Hi 63 128) I.c2 C.kc2 (some C.k1) none pool5
    (hctx.of_count_le fun w => by
      have hiw := hIw w; have hcw := hCw w; have hsl := W4_Toom4_Square.count_slice_le I.c1Hi 63 128 w
      have h6w := h6.2.2 w; have hr2w := hr2.2 w; have h5w := h5.2.2 w; have hgw := hg4.2.2 w
      have h4w := h4.2.2 w; have h3w := h3.2.2 w
      simp only [W4_Toom4_Square.optL_none, W4_Toom4_Square.optL_some, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by rw [hs2, hc2_l, h3.2.1]; exact ok2)
  rw [hs2, hc2_l, Option.isSome_some, Option.isSome_none, h3.2.1] at h2
  rcases he2 : addKBCRev (W4_Toom4_Square.slice I.c1Hi 63 128) I.c2 C.kc2 (some C.k1) none pool5 with ⟨p2, pool6⟩
  rw [he2] at h2; dsimp only at h2 ⊢; clear he2
  have ha62 := W4_Toom4_Square.alloc_spec 62 pool6 (by rw [h2.2.1]; exact of_decide_eq_true ok1)
  rcases he62 : alloc 62 pool6 with ⟨cs62, pool6a⟩; rw [he62] at ha62; dsimp only at ha62 ⊢; clear he62
  have h1 := W4_Toom4_Square.subGidneyCout0T_stat (W4_Toom4_Square.slice I.r0Hi 62 125) (W4_Toom4_Square.slice I.c1Hi 0 63) cs62 none C.k1
    (hctx.of_count_le fun w => by
      have hiw := hIw w; have hcw := hCw w; have hsl1 := W4_Toom4_Square.count_slice_le I.r0Hi 62 125 w
      have hsl2 := W4_Toom4_Square.count_slice_le I.c1Hi 0 63 w; have h6w := h6.2.2 w; have hr2w := hr2.2 w
      have h5w := h5.2.2 w; have hgw := hg4.2.2 w; have h4w := h4.2.2 w; have h3w := h3.2.2 w
      have h2w := h2.2.2 w; have ha62w := ha62.2.2 w
      simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by rw [hs1b, ha62.1])
  rw [hs1a, hs1b, Option.isSome_none] at h1
  have hr62 := W4_Toom4_Square.release_spec cs62 pool6a
  have hrel1 := W4_Toom4_Square.release1_spec C.k1 (release cs62 pool6a)
  refine ⟨((((((h6.1.append hCX).append h5.1).append h4.1).append h3.1).append h2.1).append h1),
    hc4_131_l, ?_, fun w => ?_⟩
  · dsimp only
    have h62 : 62 ≤ pool6.length := by rw [h2.2.1]; exact of_decide_eq_true ok1
    rw [hrel1.1, hr62.1, ha62.1, ha62.2.1, h2.2.1]; omega
  · have hcw := hCw w; have h6w := h6.2.2 w; have hr2w := hr2.2 w; have h5w := h5.2.2 w
    have hgw := hg4.2.2 w; have h4w := h4.2.2 w; have h3w := h3.2.2 w; have h2w := h2.2.2 w
    have ha62w := ha62.2.2 w; have hr62w := hr62.2 w; have hrel1w := hrel1.2 w
    simp only [List.count_append, List.count_cons, List.count_nil] at hr2w hrel1w hcw ⊢
    omega

private theorem r4_split3 (r4 : List Wire) (hr4 : 3 ≤ r4.length) :
    r4 = r4.headD 0 :: (r4.drop 1).headD 0 :: (r4.drop 2).headD 0 :: r4.drop 3 := by
  rcases r4 with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;> simp at hr4 ⊢

private theorem split_top1 (l : List Wire) (n : Nat) (hl : l.length = n + 1) :
    l = l.take n ++ [(l.drop n).headD 0] := by
  have hd : (l.drop n).length = 1 := by simp [hl]
  rcases he : l.drop n with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · simp [he] at hd
  · have := List.take_append_drop n l; rw [he] at this; simpa using this.symm
  · simp [he] at hd

private theorem split_top2 (l : List Wire) (n : Nat) (hl : l.length = n + 2) :
    l = l.take n ++ [(l.drop n).headD 0, (l.drop (n + 1)).headD 0] := by
  have hd : (l.drop n).length = 2 := by simp [hl]
  rcases he : l.drop n with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · simp [he] at hd
  · simp [he] at hd
  · have h1 := List.take_append_drop n l
    have h2 : l.drop (n + 1) = [b] := by
      have : l.drop (n + 1) = (l.drop n).drop 1 := by rw [List.drop_drop]
      rw [this, he]; rfl
    rw [he] at h1; rw [h2]; simpa using h1.symm
  · simp [he] at hd

private theorem count_eq_zero_of_head_eq {a b : Wire} {l : List Wire} (h : a = b) :
    [a].count b = 1 := by simp [h]

private theorem progStat_X' {U : List Wire} {a : Wire} (ha : a ∈ U) :
    ProgStat U [.X a] ⟨0, 0, 1⟩ := ProgStat.X ha

private def InterpFwdPostR34_Static (U : List Wire) (L : LeafRegs) (pool : Pool)
    (res : Program × InterpRegs × InterpKeptR34 × Pool)
    (cnt : Bool × Counts × InterpKeptShapeR34 × Nat) : Prop :=
  ProgStat U res.1 cnt.2.1 ∧
  InterpRegsLenR34 res.2.1 ∧
  interpKeptShapeR34 res.2.2.1 = cnt.2.2.1 ∧
  res.2.2.2.length = cnt.2.2.2 ∧
  ∀ w, (W4_Toom4_Square.interpRegsWires res.2.1).count w +
    (interpKeptWiresR34 res.2.2.1).count w + res.2.2.2.count w =
    (W4_Toom4_Square.leafRegsWires L).count w + pool.count w

set_option maxHeartbeats 1000000 in
theorem toom4InterpFwdR34_stat {U : List Wire} (y3_0 : Wire) (L : LeafRegs) (pool : Pool)
    (hctx : CtxOK U ([y3_0] ++ W4_Toom4_Square.leafRegsWires L ++ pool)) (hL : W4_Toom4_Square.LeafRegsLen L)
    (hok : (toom4InterpFwdR34Cnt pool.length).1 = true) :
    let res := toom4InterpFwdR34 y3_0 L pool
    let cnt := toom4InterpFwdR34Cnt pool.length
    ProgStat U res.1 cnt.2.1 ∧
    InterpRegsLenR34 res.2.1 ∧
    interpKeptShapeR34 res.2.2.1 = cnt.2.2.1 ∧
    res.2.2.2.length = cnt.2.2.2 ∧
    ∀ w, (W4_Toom4_Square.interpRegsWires res.2.1).count w +
      (interpKeptWiresR34 res.2.2.1).count w + res.2.2.2.count w =
      (W4_Toom4_Square.leafRegsWires L).count w + pool.count w := by
  change InterpFwdPostR34_Static U L pool (toom4InterpFwdR34 y3_0 L pool) (toom4InterpFwdR34Cnt pool.length)
  unfold toom4InterpFwdR34Cnt at hok ⊢
  obtain ⟨_r, hs01⟩ : ∃ z, rsubKBCCnt 132 132 (pool.length - 2) = z := ⟨_, rfl⟩; rw [hs01] at hok ⊢; rcases _r with ⟨ok01, c01, sh01, a01⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs02⟩ : ∃ z, subKBCCnt 133 133 false false (a01 + 1 + 1) = z := ⟨_, rfl⟩; rw [hs02] at hok ⊢; rcases _r with ⟨ok02, c02, sh02, a02⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs03⟩ : ∃ z, subKBCCnt 128 132 false false (a02 - 3) = z := ⟨_, rfl⟩; rw [hs03] at hok ⊢; rcases _r with ⟨ok03, c03, sh03, a03⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs04⟩ : ∃ z, subKBCCnt 128 132 false false (3 + a03 - 1) = z := ⟨_, rfl⟩; rw [hs04] at hok ⊢; rcases _r with ⟨ok04, c04, sh04, a04⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs05⟩ : ∃ z, subKBCCnt 132 132 false false (a04 + 1) = z := ⟨_, rfl⟩; rw [hs05] at hok ⊢; rcases _r with ⟨ok05, c05, sh05, a05⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs06⟩ : ∃ z, subKBCCnt 131 132 false false a05 = z := ⟨_, rfl⟩; rw [hs06] at hok ⊢; rcases _r with ⟨ok06, c06, sh06, a06⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs07⟩ : ∃ z, addKBCCnt 131 134 false false (a06 + 1) = z := ⟨_, rfl⟩; rw [hs07] at hok ⊢; rcases _r with ⟨ok07, c07, sh07, a07⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs08⟩ : ∃ z, addKBCCnt 128 130 false false (a07 - 1) = z := ⟨_, rfl⟩; rw [hs08] at hok ⊢; rcases _r with ⟨ok08, c08, sh08, a08⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs09⟩ : ∃ z, addKBCCnt 125 133 false false (a08 + 1) = z := ⟨_, rfl⟩; rw [hs09] at hok ⊢; rcases _r with ⟨ok09, c09, sh09, a09⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs10⟩ : ∃ z, subKBCCnt 134 134 false false (a09 + 2) = z := ⟨_, rfl⟩; rw [hs10] at hok ⊢; rcases _r with ⟨ok10, c10, sh10, a10⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs11⟩ : ∃ z, addKBCCnt 134 135 false false (a10 - 1) = z := ⟨_, rfl⟩; rw [hs11] at hok ⊢; rcases _r with ⟨ok11, c11, sh11, a11⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs12⟩ : ∃ z, exactDiv2kp1KBCCnt 132 1 (a11 + 1 + 1) = z := ⟨_, rfl⟩; rw [hs12] at hok ⊢; rcases _r with ⟨ok12, c12, sh12, a12⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs13⟩ : ∃ z, addKBCCnt 131 131 false false (a12 + 2) = z := ⟨_, rfl⟩; rw [hs13] at hok ⊢; rcases _r with ⟨ok13, c13, sh13, a13⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs14⟩ : ∃ z, subKBCCnt 128 136 false false (a13 + 1 - 1) = z := ⟨_, rfl⟩; rw [hs14] at hok ⊢; rcases _r with ⟨ok14, c14, sh14, a14⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs15⟩ : ∃ z, subKBCCnt 128 130 false false (a14 + 1 - 3) = z := ⟨_, rfl⟩; rw [hs15] at hok ⊢; rcases _r with ⟨ok15, c15, sh15, a15⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs16⟩ : ∃ z, exactDiv2kp1KBCCnt 133 3 (3 + a15 + 2 + 1) = z := ⟨_, rfl⟩; rw [hs16] at hok ⊢; rcases _r with ⟨ok16, c16, sh16, a16⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs17⟩ : ∃ z, subKBCCnt 129 130 false false (a16 + 4) = z := ⟨_, rfl⟩; rw [hs17] at hok ⊢; rcases _r with ⟨ok17, c17, sh17, a17⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs18⟩ : ∃ z, subKBCCnt 130 132 false false (a17 + 1) = z := ⟨_, rfl⟩; rw [hs18] at hok ⊢; rcases _r with ⟨ok18, c18, sh18, a18⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs19⟩ : ∃ z, rsubKBCCnt 134 134 (a18 - 1 - 4) = z := ⟨_, rfl⟩; rw [hs19] at hok ⊢; rcases _r with ⟨ok19, c19, sh19, a19⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs20⟩ : ∃ z, exactDiv2km1KBCCnt 132 4 (a19 + 1 + 1) = z := ⟨_, rfl⟩; rw [hs20] at hok ⊢; rcases _r with ⟨ok20, c20, sh20, a20⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs21⟩ : ∃ z, subKBCCnt 128 129 false false (a20 + 4) = z := ⟨_, rfl⟩; rw [hs21] at hok ⊢; rcases _r with ⟨ok21, c21, sh21, a21⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨okc0, ok01⟩, ok02⟩, okc3⟩, ok03⟩, okc5⟩, ok04⟩, ok05⟩, ok06⟩, ok07⟩, okc10⟩, ok08⟩, ok09⟩, ok10⟩, okc14⟩, ok11⟩, ok12⟩, ok13⟩, okc18⟩, ok14⟩, okc20⟩, ok15⟩, ok16⟩, ok17⟩, ok18⟩, okc25⟩, okc26⟩, ok19⟩, ok20⟩, ok21⟩ := hok
  obtain ⟨hr0_l, hr1_l, hr2_l, hr3_l, hr4_l, hr5_l, hr6_l⟩ := hL
  unfold toom4InterpFwdR34 exactDiv3KBC exactDiv9KBC exactDiv15KBC
  dsimp (config := { etaStruct := .none }) only
  have hI0 : ∀ w, L.r0Hi.count w + L.r1.count w + L.r2.count w + L.r3.count w + L.r4.count w +
      L.r5.count w + L.r6Hi.count w + pool.count w = (W4_Toom4_Square.leafRegsWires L).count w + pool.count w := fun w => by
    simp only [W4_Toom4_Square.leafRegsWires, List.count_append]
  -- 01
  have hq1 := W4_Toom4_Square.grow_spec L.r2 2 pool (of_decide_eq_true okc0)
  rcases he : grow L.r2 2 pool with ⟨r2_1, p1⟩; rw [he] at hq1; dsimp (config := { etaStruct := .none }) only at hq1 ⊢; clear he
  have h01 := W4_Toom4_Square.rsubKBC_stat L.r1 r2_1 p1
    (hctx.of_count_le fun w => by have := hI0 w; have := hq1.2.2 w; simp only [List.count_append]; omega)
    (by rw [hr1_l, hq1.1, hr2_l, hq1.2.1, hs01]; exact ok01)
  rcases he : rsubKBC L.r1 r2_1 p1 with ⟨q01, k01, p2⟩; rw [he, hr1_l, hq1.1, hr2_l, hq1.2.1, hs01] at h01; dsimp (config := { etaStruct := .none }) only at h01 ⊢; clear he
  have hq3 := W4_Toom4_Square.rshiftRelease_spec r2_1 1 p2 (by omega)
  rcases he : rshiftRelease r2_1 1 p2 with ⟨r2_2, p3⟩; rw [he] at hq3; dsimp (config := { etaStruct := .none }) only at hq3 ⊢; clear he
  have hl_r2_2 : r2_2.length = 131 := by omega
  have hpl_p3 : p3.length = a01 + 1 := by omega
  have hI1 : ∀ w, L.r0Hi.count w + L.r1.count w + r2_2.count w + L.r3.count w + L.r4.count w + L.r5.count w + L.r6Hi.count w +
      (k01.map BankEntry.kc).count w + p3.count w = (W4_Toom4_Square.leafRegsWires L).count w + pool.count w := fun w => by
    have := hI0 w; have := hq1.2.2 w; have := h01.2.2.2 w; have := hq3.2.2 w; omega
  -- 02
  set r4_0 := L.r4.headD 0
  set s4 := (L.r4.drop 1).headD 0
  set r4_2 := (L.r4.drop 2).headD 0
  set r4_133 := L.r4.drop 3 ++ [s4]
  set r3_133 := L.r3.drop 3
  have hr4_sp := r4_split3 L.r4 (by omega)
  have hr4_cnt : ∀ w, [r4_0].count w + [s4].count w + [r4_2].count w + (L.r4.drop 3).count w = L.r4.count w := fun w => by
    conv_rhs => rw [hr4_sp]
    simp only [List.count_cons, List.count_nil, r4_0, s4, r4_2]; omega
  have hl_r4_133 : r4_133.length = 133 := by simp [r4_133, hr4_l]
  have hl_r3_133 : r3_133.length = 133 := by simp [r3_133, hr3_l]
  have hrp4 := W4_Toom4_Square.release1_spec r4_2 p3
  obtain ⟨p4, hp4⟩ : ∃ z, release1 r4_2 p3 = z := ⟨_, rfl⟩; rw [hp4] at hrp4 ⊢; clear hp4
  have hpl_p4 : p4.length = a01 + 1 + 1 := by omega
  have h02 := W4_Toom4_Square.subKBC_stat r3_133 r4_133 none none p4
    (hctx.of_count_le fun w => by
      have := hI1 w; have := hr4_cnt w; have := hrp4.2 w; have := W4_Toom4_Sem.count_drop_le L.r3 3 w
      simp only [W4_Toom4_Square.optL_none, r4_133, r3_133, List.count_append, List.count_nil] at *; omega)
    (by rw [hl_r3_133, hl_r4_133, hpl_p4, Option.isSome_none, hs02]; exact ok02)
  rcases he : subKBC r3_133 r4_133 none none p4 with ⟨q02, k02, p5⟩
  rw [he, hl_r3_133, hl_r4_133, Option.isSome_none, hpl_p4, hs02] at h02; dsimp (config := { etaStruct := .none }) only at h02 ⊢; clear he
  set r4_2s := r4_0 :: r4_133
  have hl_r4_2s : r4_2s.length = 134 := by simp [r4_2s, hl_r4_133]
  have hI2 : ∀ w, L.r0Hi.count w + L.r1.count w + r2_2.count w + L.r3.count w + r4_2s.count w + L.r5.count w + L.r6Hi.count w +
      ((k01.map BankEntry.kc).count w + (k02.map BankEntry.kc).count w) + p5.count w = (W4_Toom4_Square.leafRegsWires L).count w + pool.count w := fun w => by
    have := hI1 w; have := hr4_cnt w; have := hrp4.2 w; have := h02.2.2.2 w
    simp only [r4_2s, r4_133, List.count_cons, List.count_append, List.count_nil] at *; omega
  -- 03
  have ha03 := W4_Toom4_Square.alloc3_spec p5 (by rw [h02.2.2.1]; exact of_decide_eq_true okc3)
  rcases he : alloc3 p5 with ⟨w1, z1, z2, p7⟩; rw [he] at ha03; dsimp (config := { etaStruct := .none }) only at ha03 ⊢; clear he
  have hs03l : (w1 :: z1 :: z2 :: L.r0Hi).length = 128 := by simp [hr0_l]
  have h03 := W4_Toom4_Square.subKBC_stat (w1 :: z1 :: z2 :: L.r0Hi) L.r1 none none p7
    (hctx.of_count_le fun w => by
      have := hI2 w; have := ha03.2 w
      simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by rw [hs03l, hr1_l, ha03.1, h02.2.2.1, Option.isSome_none, hs03]; exact ok03)
  rcases he : subKBC (w1 :: z1 :: z2 :: L.r0Hi) L.r1 none none p7 with ⟨q03b, k03, p8⟩
  rw [he, hs03l, hr1_l, Option.isSome_none, ha03.1, h02.2.2.1, hs03] at h03; dsimp (config := { etaStruct := .none }) only at h03 ⊢; clear he
  have hX03 := progStat_X' (a := w1) (hctx.mem_of_count_le fun w => by
    have := hI2 w; have := ha03.2 w
    have hle : [w1].count w ≤ [w1, z1, z2].count w := (List.singleton_sublist.mpr (by simp)).count_le w
    simp only [List.count_append] at *; omega)
  have hP03 := (hX03.append h03.1).append hX03
  have hr03 := W4_Toom4_Square.release_spec [w1, z1, z2] p8
  obtain ⟨p9, he⟩ : ∃ z, release [w1, z1, z2] p8 = z := ⟨_, rfl⟩; rw [he] at hr03 ⊢; clear he
  have hpl_p9 : p9.length = 3 + a03 := by rw [hr03.1, h03.2.2.1]; rfl
  have hI3 : ∀ w, L.r0Hi.count w + L.r1.count w + r2_2.count w + L.r3.count w + r4_2s.count w + L.r5.count w + L.r6Hi.count w +
      ((k01.map BankEntry.kc).count w + (k02.map BankEntry.kc).count w + (k03.map BankEntry.kc).count w) + p9.count w =
      (W4_Toom4_Square.leafRegsWires L).count w + pool.count w := fun w => by
    have := hI2 w; have := ha03.2 w; have := h03.2.2.2 w; have := hr03.2 w
    simp only [List.count_cons, List.count_nil, List.count_append] at *; omega
  -- 04
  have ha04 := W4_Toom4_Square.alloc1_spec p9 (by rw [hpl_p9]; exact of_decide_eq_true okc5)
  rcases he : alloc1 p9 with ⟨z3, p10⟩; rw [he] at ha04; dsimp (config := { etaStruct := .none }) only at ha04 ⊢; clear he
  have hs04l : (y3_0 :: z3 :: L.r6Hi).length = 128 := by simp [hr6_l]
  have h04 := W4_Toom4_Square.subKBC_stat (y3_0 :: z3 :: L.r6Hi) L.r1 none none p10
    (hctx.of_count_le fun w => by
      have := hI3 w; have := ha04.2 w
      simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by rw [hs04l, hr1_l, ha04.1, hpl_p9, Option.isSome_none, hs04]; exact ok04)
  rcases he : subKBC (y3_0 :: z3 :: L.r6Hi) L.r1 none none p10 with ⟨q04, k04, p11⟩
  rw [he, hs04l, hr1_l, Option.isSome_none, ha04.1, hpl_p9, hs04] at h04; dsimp (config := { etaStruct := .none }) only at h04 ⊢; clear he
  have hr04 := W4_Toom4_Square.release1_spec z3 p11
  obtain ⟨p12, he⟩ : ∃ z, release1 z3 p11 = z := ⟨_, rfl⟩; rw [he] at hr04 ⊢; clear he
  have hpl_p12 : p12.length = a04 + 1 := by omega
  have hI4 : ∀ w, L.r0Hi.count w + L.r1.count w + r2_2.count w + L.r3.count w + r4_2s.count w + L.r5.count w + L.r6Hi.count w +
      ((k01.map BankEntry.kc).count w + (k02.map BankEntry.kc).count w + (k03.map BankEntry.kc).count w + (k04.map BankEntry.kc).count w) + p12.count w =
      (W4_Toom4_Square.leafRegsWires L).count w + pool.count w := fun w => by
    have := hI3 w; have := ha04.2 w; have := h04.2.2.2 w; have := hr04.2 w
    simp only [List.count_cons, List.count_nil, List.count_append] at *; omega
  -- 05
  have hd05 : (L.r5.drop 4).length = 132 := by simp [hr5_l]
  have h05 := W4_Toom4_Square.subKBC_stat L.r1 (L.r5.drop 4) none none p12
    (hctx.of_count_le fun w => by
      have := hI4 w; have := W4_Toom4_Sem.count_drop_le L.r5 4 w
      simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_nil] at *; omega)
    (by rw [hr1_l, hd05, hpl_p12, Option.isSome_none, hs05]; exact ok05)
  rcases he : subKBC L.r1 (L.r5.drop 4) none none p12 with ⟨q05, k05, p13⟩
  rw [he, hr1_l, hd05, Option.isSome_none, hpl_p12, hs05] at h05; dsimp (config := { etaStruct := .none }) only at h05 ⊢; clear he
  -- 06
  have h06 := W4_Toom4_Square.subKBC_stat r2_2 L.r1 none none p13
    (hctx.of_count_le fun w => by
      have := hI4 w; have := h05.2.2.2 w
      simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_nil] at *; omega)
    (by rw [hl_r2_2, hr1_l, h05.2.2.1, Option.isSome_none, hs06]; exact ok06)
  rcases he : subKBC r2_2 L.r1 none none p13 with ⟨q06, k06, p14⟩
  rw [he, hl_r2_2, hr1_l, Option.isSome_none, h05.2.2.1, hs06] at h06; dsimp (config := { etaStruct := .none }) only at h06 ⊢; clear he
  have hq15 := W4_Toom4_Square.shrinkTop_spec L.r1 1 p14 (by omega)
  rcases he : shrinkTop L.r1 1 p14 with ⟨r1_1, p15⟩; rw [he] at hq15; dsimp (config := { etaStruct := .none }) only at hq15 ⊢; clear he
  have hl_r1_1 : r1_1.length = 131 := by omega
  have hpl_p15 : p15.length = a06 + 1 := by omega
  have hI6 : ∀ w, L.r0Hi.count w + r1_1.count w + r2_2.count w + L.r3.count w + r4_2s.count w + L.r5.count w + L.r6Hi.count w +
      ((k01.map BankEntry.kc).count w + (k02.map BankEntry.kc).count w + (k03.map BankEntry.kc).count w +
       (k04.map BankEntry.kc).count w + (k05.map BankEntry.kc).count w + (k06.map BankEntry.kc).count w) + p15.count w =
      (W4_Toom4_Square.leafRegsWires L).count w + pool.count w := fun w => by
    have := hI4 w; have := h05.2.2.2 w; have := h06.2.2.2 w; have := hq15.2.2 w; omega
  -- 07
  have hd07 : (L.r3.drop 2).length = 134 := by simp [hr3_l]
  have h07 := W4_Toom4_Square.addKBC_stat r1_1 (L.r3.drop 2) none none p15
    (hctx.of_count_le fun w => by
      have := hI6 w; have := W4_Toom4_Sem.count_drop_le L.r3 2 w
      simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_nil] at *; omega)
    (by rw [hl_r1_1, hd07, hpl_p15, Option.isSome_none, hs07]; exact ok07)
  rcases he : addKBC r1_1 (L.r3.drop 2) none none p15 with ⟨q07, k07, p16⟩
  rw [he, hl_r1_1, hd07, Option.isSome_none, hpl_p15, hs07] at h07; dsimp (config := { etaStruct := .none }) only at h07 ⊢; clear he
  -- 08
  have ha08 := W4_Toom4_Square.alloc1_spec p16 (by rw [h07.2.2.1]; exact of_decide_eq_true okc10)
  rcases he : alloc1 p16 with ⟨z4, p17⟩; rw [he] at ha08; dsimp (config := { etaStruct := .none }) only at ha08 ⊢; clear he
  have hs08l : (y3_0 :: z4 :: L.r6Hi).length = 128 := by simp [hr6_l]
  have hd08 : (L.r3.drop 6).length = 130 := by simp [hr3_l]
  have h08 := W4_Toom4_Square.addKBC_stat (y3_0 :: z4 :: L.r6Hi) (L.r3.drop 6) none none p17
    (hctx.of_count_le fun w => by
      have := hI6 w; have := h07.2.2.2 w; have := ha08.2 w; have := W4_Toom4_Sem.count_drop_le L.r3 6 w
      simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by rw [hs08l, hd08, ha08.1, h07.2.2.1, Option.isSome_none, hs08]; exact ok08)
  rcases he : addKBC (y3_0 :: z4 :: L.r6Hi) (L.r3.drop 6) none none p17 with ⟨q08, k08, p18⟩
  rw [he, hs08l, hd08, Option.isSome_none, ha08.1, h07.2.2.1, hs08] at h08; dsimp (config := { etaStruct := .none }) only at h08 ⊢; clear he
  have hr08 := W4_Toom4_Square.release1_spec z4 p18
  obtain ⟨p19, he⟩ : ∃ z, release1 z4 p18 = z := ⟨_, rfl⟩; rw [he] at hr08 ⊢; clear he
  have hpl_p19 : p19.length = a08 + 1 := by omega
  -- 09 (NO alloc3!)
  have h09 := W4_Toom4_Square.addKBC_stat L.r0Hi (L.r3.drop 3) none none p19
    (hctx.of_count_le fun w => by
      have := hI6 w; have := h07.2.2.2 w; have := ha08.2 w; have := h08.2.2.2 w; have := hr08.2 w
      have := W4_Toom4_Sem.count_drop_le L.r3 3 w
      simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by rw [hr0_l, hl_r3_133, hpl_p19, Option.isSome_none, hs09]; exact ok09)
  rcases he : addKBC L.r0Hi (L.r3.drop 3) none none p19 with ⟨q09, k09, p22⟩
  rw [he, hr0_l, hl_r3_133, Option.isSome_none, hpl_p19, hs09] at h09; dsimp (config := { etaStruct := .none }) only at h09 ⊢; clear he
  have hq23 := W4_Toom4_Square.rshiftRelease_spec L.r3 2 p22 (by omega)
  rcases he : rshiftRelease L.r3 2 p22 with ⟨r3_1, p23⟩; rw [he] at hq23; dsimp (config := { etaStruct := .none }) only at hq23 ⊢; clear he
  have hl_r3_1 : r3_1.length = 134 := by omega
  have hpl_p23 : p23.length = a09 + 2 := by omega
  have hI9 : ∀ w, L.r0Hi.count w + r1_1.count w + r2_2.count w + r3_1.count w + r4_2s.count w + L.r5.count w + L.r6Hi.count w +
      ((k01.map BankEntry.kc).count w + (k02.map BankEntry.kc).count w + (k03.map BankEntry.kc).count w +
       (k04.map BankEntry.kc).count w + (k05.map BankEntry.kc).count w + (k06.map BankEntry.kc).count w +
       (k07.map BankEntry.kc).count w + (k08.map BankEntry.kc).count w + (k09.map BankEntry.kc).count w) + p23.count w =
      (W4_Toom4_Square.leafRegsWires L).count w + pool.count w := fun w => by
    have := hI6 w; have := h07.2.2.2 w; have := ha08.2 w; have := h08.2.2.2 w; have := hr08.2 w
    have := h09.2.2.2 w; have := hq23.2.2 w; simp only [List.count_cons, List.count_nil] at *; omega
  -- 10
  have hd10 : (L.r5.drop 2).length = 134 := by simp [hr5_l]
  have h10 := W4_Toom4_Square.subKBC_stat r3_1 (L.r5.drop 2) none none p23
    (hctx.of_count_le fun w => by
      have := hI9 w; have := W4_Toom4_Sem.count_drop_le L.r5 2 w
      simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_nil] at *; omega)
    (by rw [hl_r3_1, hd10, hpl_p23, Option.isSome_none, hs10]; exact ok10)
  rcases he : subKBC r3_1 (L.r5.drop 2) none none p23 with ⟨q10, k10, p24⟩
  rw [he, hl_r3_1, hd10, Option.isSome_none, hpl_p23, hs10] at h10; dsimp (config := { etaStruct := .none }) only at h10 ⊢; clear he
  -- 11
  have hq25 := W4_Toom4_Square.lshiftAlloc_spec r3_1 1 p24 (by rw [h10.2.2.1]; exact of_decide_eq_true okc14)
  rcases he : lshiftAlloc r3_1 1 p24 with ⟨r3_2, p25⟩; rw [he] at hq25; dsimp (config := { etaStruct := .none }) only at hq25 ⊢; clear he
  have hl_r3_2 : r3_2.length = 135 := by omega
  have hpl_p25 : p25.length = a10 - 1 := by omega
  have h11 := W4_Toom4_Square.addKBC_stat r4_2s r3_2 none none p25
    (hctx.of_count_le fun w => by
      have := hI9 w; have := h10.2.2.2 w; have := hq25.2.2 w
      simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_nil] at *; omega)
    (by rw [hl_r4_2s, hl_r3_2, hpl_p25, Option.isSome_none, hs11]; exact ok11)
  rcases he : addKBC r4_2s r3_2 none none p25 with ⟨q11, k11, p26⟩
  rw [he, hl_r4_2s, hl_r3_2, Option.isSome_none, hpl_p25, hs11] at h11; dsimp (config := { etaStruct := .none }) only at h11 ⊢; clear he
  have hq27 := W4_Toom4_Square.rshiftRelease_spec r3_2 1 p26 (by omega)
  rcases he : rshiftRelease r3_2 1 p26 with ⟨r3_3, p27⟩; rw [he] at hq27; dsimp (config := { etaStruct := .none }) only at hq27 ⊢; clear he
  have hl_r3_3 : r3_3.length = 134 := by omega
  have hI11 : ∀ w, L.r0Hi.count w + r1_1.count w + r2_2.count w + r3_3.count w + r4_2s.count w + L.r5.count w + L.r6Hi.count w +
      ((k01.map BankEntry.kc).count w + (k02.map BankEntry.kc).count w + (k03.map BankEntry.kc).count w +
       (k04.map BankEntry.kc).count w + (k05.map BankEntry.kc).count w + (k06.map BankEntry.kc).count w +
       (k07.map BankEntry.kc).count w + (k08.map BankEntry.kc).count w + (k09.map BankEntry.kc).count w +
       (k10.map BankEntry.kc).count w + (k11.map BankEntry.kc).count w) + p27.count w =
      (W4_Toom4_Square.leafRegsWires L).count w + pool.count w := fun w => by
    have := hI9 w; have := h10.2.2.2 w; have := hq25.2.2 w; have := h11.2.2.2 w; have := hq27.2.2 w; omega
  set b132 := (r3_3.drop 132).headD 0
  set b133 := (r3_3.drop 133).headD 0
  set r3_132 := r3_3.take 132
  have hr3_3_sp := split_top2 r3_3 132 hl_r3_3
  have hr3_3_cnt : ∀ w, r3_132.count w + [b132].count w + [b133].count w = r3_3.count w := fun w => by
    conv_rhs => rw [hr3_3_sp]
    simp only [r3_132, b132, b133, List.count_append, List.count_cons, List.count_nil, Nat.add_zero]
    rw [show 132 + 1 = 133 by rfl]; omega
  have hq11s : ProgStat U [.CX b132 b133] ⟨0, 0, 1⟩ :=
    progStat_CX'
      (hctx.mem_of_count_le fun w => by have := hI11 w; have := hr3_3_cnt w; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega)
      (hctx.mem_of_count_le fun w => by have := hI11 w; have := hr3_3_cnt w; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega)
      (hctx.ne_of_count_le fun w => by have := hI11 w; have := hr3_3_cnt w; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega)
  have hrp28 := W4_Toom4_Square.release1_spec b133 p27
  obtain ⟨p28, he⟩ : ∃ z, release1 b133 p27 = z := ⟨_, rfl⟩; rw [he] at hrp28 ⊢; clear he
  have hpl_p28 : p28.length = a11 + 1 + 1 := by omega
  have hl_r3_132 : r3_132.length = 132 := by simp [r3_132, hl_r3_3]
  -- 12
  have h12 := W4_Toom4_Square.exactDiv2kp1KBC_stat r3_132 1 p28
    (hctx.of_count_le fun w => by have := hI11 w; have := hr3_3_cnt w; have := hrp28.2 w; simp only [List.count_append]; omega)
    (le_refl 1) (by rw [hl_r3_132, hpl_p28, hs12]; exact ok12)
  rcases he : exactDiv2kp1KBC r3_132 1 p28 with ⟨q12a, k12, p29⟩
  rw [he, hl_r3_132, hpl_p28, hs12] at h12; dsimp (config := { etaStruct := .none }) only at h12 ⊢; clear he
  set b130 := (r3_132.drop 130).headD 0
  set b131 := (r3_132.drop 131).headD 0
  set r3_131 := r3_132.take 131
  have hr3_132_sp := split_top2 r3_132 130 hl_r3_132
  have hr3_132_cnt : ∀ w, (r3_132.take 130).count w + [b130].count w + [b131].count w = r3_132.count w := fun w => by
    conv_rhs => rw [hr3_132_sp]
    simp only [b130, b131, List.count_append, List.count_cons, List.count_nil, Nat.add_zero]
    rw [show 130 + 1 = 131 by rfl]; omega
  have hr3_131_cnt : ∀ w, r3_131.count w + [b131].count w = r3_132.count w := fun w => by
    have := split_top1 r3_132 131 hl_r3_132
    conv_rhs => rw [this]
    simp only [r3_131, b131, List.count_append, List.count_cons, List.count_nil]
  have hl_r3_131 : r3_131.length = 131 := by simp [r3_131, hl_r3_132]
  have hI12a : ∀ w, r3_132.count w + [b132].count w + p29.count w ≤ (W4_Toom4_Square.leafRegsWires L).count w + pool.count w := fun w => by
    have := hI11 w; have := hr3_3_cnt w; have := hrp28.2 w; have := h12.2.2.2 w; omega
  have hq12s : ProgStat U [.CX b131 b132, .CX b130 b131] ⟨0, 0, 2⟩ := by
    have hcx1 : ProgStat U [.CX b131 b132] ⟨0, 0, 1⟩ := progStat_CX'
      (hctx.mem_of_count_le fun w => by have := hI12a w; have := hr3_132_cnt w; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega)
      (hctx.mem_of_count_le fun w => by have := hI12a w; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega)
      (hctx.ne_of_count_le fun w => by have := hI12a w; have := hr3_132_cnt w; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega)
    have hcx2 : ProgStat U [.CX b130 b131] ⟨0, 0, 1⟩ := progStat_CX'
      (hctx.mem_of_count_le fun w => by have := hI12a w; have := hr3_132_cnt w; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega)
      (hctx.mem_of_count_le fun w => by have := hI12a w; have := hr3_132_cnt w; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega)
      (hctx.ne_of_count_le fun w => by have := hI12a w; have := hr3_132_cnt w; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega)
    exact hcx1.append hcx2
  have hrp30 := W4_Toom4_Square.release_spec [b132, b131] p29
  obtain ⟨p30, he⟩ : ∃ z, release [b132, b131] p29 = z := ⟨_, rfl⟩; rw [he] at hrp30 ⊢; clear he
  have hpl_p30 : p30.length = a12 + 2 := by rw [hrp30.1, h12.2.2.1]; simp; omega
  have hI12 : ∀ w, L.r0Hi.count w + r1_1.count w + r2_2.count w + r3_131.count w + r4_2s.count w + L.r5.count w + L.r6Hi.count w +
      ((k01.map BankEntry.kc).count w + (k02.map BankEntry.kc).count w + (k03.map BankEntry.kc).count w +
       (k04.map BankEntry.kc).count w + (k05.map BankEntry.kc).count w + (k06.map BankEntry.kc).count w +
       (k07.map BankEntry.kc).count w + (k08.map BankEntry.kc).count w + (k09.map BankEntry.kc).count w +
       (k10.map BankEntry.kc).count w + (k11.map BankEntry.kc).count w + (k12.map BankEntry.kc).count w) + p30.count w =
      (W4_Toom4_Square.leafRegsWires L).count w + pool.count w := fun w => by
    have := hI11 w; have := hr3_3_cnt w; have := hrp28.2 w; have := h12.2.2.2 w; have := hr3_131_cnt w; have := hrp30.2 w
    simp only [List.count_cons, List.count_nil] at *; omega
  -- 13
  have h13 := W4_Toom4_Square.addKBC_stat r3_131 r1_1 none none p30
    (hctx.of_count_le fun w => by have := hI12 w; simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_nil]; omega)
    (by rw [hl_r3_131, hl_r1_1, hpl_p30, Option.isSome_none, hs13]; exact ok13)
  rcases he : addKBC r3_131 r1_1 none none p30 with ⟨q13, k13, p31⟩
  rw [he, hl_r3_131, hl_r1_1, Option.isSome_none, hpl_p30, hs13] at h13; dsimp (config := { etaStruct := .none }) only at h13 ⊢; clear he
  have hq32 := W4_Toom4_Square.shrinkTop_spec r1_1 1 p31 (by omega)
  rcases he : shrinkTop r1_1 1 p31 with ⟨r1_2, p32⟩; rw [he] at hq32; dsimp (config := { etaStruct := .none }) only at hq32 ⊢; clear he
  have hl_r1_2 : r1_2.length = 130 := by omega
  have hpl_p32 : p32.length = a13 + 1 := by omega
  have hI13 : ∀ w, L.r0Hi.count w + r1_2.count w + r2_2.count w + r3_131.count w + r4_2s.count w + L.r5.count w + L.r6Hi.count w +
      ((k01.map BankEntry.kc).count w + (k02.map BankEntry.kc).count w + (k03.map BankEntry.kc).count w +
       (k04.map BankEntry.kc).count w + (k05.map BankEntry.kc).count w + (k06.map BankEntry.kc).count w +
       (k07.map BankEntry.kc).count w + (k08.map BankEntry.kc).count w + (k09.map BankEntry.kc).count w +
       (k10.map BankEntry.kc).count w + (k11.map BankEntry.kc).count w + (k12.map BankEntry.kc).count w +
       (k13.map BankEntry.kc).count w) + p32.count w =
      (W4_Toom4_Square.leafRegsWires L).count w + pool.count w := fun w => by
    have := hI12 w; have := h13.2.2.2 w; have := hq32.2.2 w; omega
  -- 14
  have ha14 := W4_Toom4_Square.alloc1_spec p32 (by rw [hpl_p32]; exact of_decide_eq_true okc18)
  rcases he : alloc1 p32 with ⟨z7, p33⟩; rw [he] at ha14; dsimp (config := { etaStruct := .none }) only at ha14 ⊢; clear he
  have hs14l : (y3_0 :: z7 :: L.r6Hi).length = 128 := by simp [hr6_l]
  have h14 := W4_Toom4_Square.subKBC_stat (y3_0 :: z7 :: L.r6Hi) L.r5 none none p33
    (hctx.of_count_le fun w => by
      have := hI13 w; have := ha14.2 w
      simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by rw [hs14l, hr5_l, ha14.1, hpl_p32, Option.isSome_none, hs14]; exact ok14)
  rcases he : subKBC (y3_0 :: z7 :: L.r6Hi) L.r5 none none p33 with ⟨q14, k14, p34⟩
  rw [he, hs14l, hr5_l, Option.isSome_none, ha14.1, hpl_p32, hs14] at h14; dsimp (config := { etaStruct := .none }) only at h14 ⊢; clear he
  have hr14 := W4_Toom4_Square.release1_spec z7 p34
  obtain ⟨p35, he⟩ : ∃ z, release1 z7 p34 = z := ⟨_, rfl⟩; rw [he] at hr14 ⊢; clear he
  have hpl_p35 : p35.length = a14 + 1 := by omega
  -- 15
  have ha15 := W4_Toom4_Square.alloc3_spec p35 (by rw [hpl_p35]; exact of_decide_eq_true okc20)
  rcases he : alloc3 p35 with ⟨w1c, z8, z9, p36⟩; rw [he] at ha15; dsimp (config := { etaStruct := .none }) only at ha15 ⊢; clear he
  have hs15l : (w1c :: z8 :: z9 :: L.r0Hi).length = 128 := by simp [hr0_l]
  have hd15 : (L.r5.drop 6).length = 130 := by simp [hr5_l]
  have h15 := W4_Toom4_Square.subKBC_stat (w1c :: z8 :: z9 :: L.r0Hi) (L.r5.drop 6) none none p36
    (hctx.of_count_le fun w => by
      have := hI13 w; have := ha14.2 w; have := h14.2.2.2 w; have := hr14.2 w; have := ha15.2 w
      have := W4_Toom4_Sem.count_drop_le L.r5 6 w
      simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by rw [hs15l, hd15, ha15.1, hpl_p35, Option.isSome_none, hs15]; exact ok15)
  rcases he : subKBC (w1c :: z8 :: z9 :: L.r0Hi) (L.r5.drop 6) none none p36 with ⟨q15b, k15, p37⟩
  rw [he, hs15l, hd15, Option.isSome_none, ha15.1, hpl_p35, hs15] at h15; dsimp (config := { etaStruct := .none }) only at h15 ⊢; clear he
  have hX15 := progStat_X' (a := w1c) (hctx.mem_of_count_le fun w => by
    have := hI13 w; have := ha14.2 w; have := h14.2.2.2 w; have := hr14.2 w; have := ha15.2 w
    have hle : [w1c].count w ≤ [w1c, z8, z9].count w := (List.singleton_sublist.mpr (by simp)).count_le w
    simp only [List.count_append] at *; omega)
  have hP15 := (hX15.append h15.1).append hX15
  have hr15 := W4_Toom4_Square.release_spec [w1c, z8, z9] p37
  obtain ⟨p38, he⟩ : ∃ z, release [w1c, z8, z9] p37 = z := ⟨_, rfl⟩; rw [he] at hr15 ⊢; clear he
  have hpl_p38 : p38.length = 3 + a15 := by rw [hr15.1, h15.2.2.1]; rfl
  have hq39 := W4_Toom4_Square.rshiftRelease_spec L.r5 2 p38 (by omega)
  rcases he : rshiftRelease L.r5 2 p38 with ⟨r5_1, p39⟩; rw [he] at hq39; dsimp (config := { etaStruct := .none }) only at hq39 ⊢; clear he
  have hq40 := W4_Toom4_Square.shrinkTop_spec r5_1 1 p39 (by omega)
  rcases he : shrinkTop r5_1 1 p39 with ⟨r5_2, p40⟩; rw [he] at hq40; dsimp (config := { etaStruct := .none }) only at hq40 ⊢; clear he
  have hl_r5_2 : r5_2.length = 133 := by omega
  have hpl_p40 : p40.length = 3 + a15 + 2 + 1 := by omega
  -- 16
  have h16 := W4_Toom4_Square.exactDiv2kp1KBC_stat r5_2 3 p40
    (hctx.of_count_le fun w => by
      have := hI13 w; have := ha14.2 w; have := h14.2.2.2 w; have := hr14.2 w
      have := ha15.2 w; have := h15.2.2.2 w; have := hr15.2 w; have := hq39.2.2 w; have := hq40.2.2 w
      simp only [List.count_cons, List.count_nil, List.count_append] at *; omega)
    (by omega) (by rw [hl_r5_2, hpl_p40, hs16]; exact ok16)
  rcases he : exactDiv2kp1KBC r5_2 3 p40 with ⟨q16, k16, p41⟩
  rw [he, hl_r5_2, hpl_p40, hs16] at h16; dsimp (config := { etaStruct := .none }) only at h16 ⊢; clear he
  have hq42 := W4_Toom4_Square.shrinkTop_spec r5_2 4 p41 (by omega)
  rcases he : shrinkTop r5_2 4 p41 with ⟨r5_3, p42⟩; rw [he] at hq42; dsimp (config := { etaStruct := .none }) only at hq42 ⊢; clear he
  have hl_r5_3 : r5_3.length = 129 := by omega
  have hpl_p42 : p42.length = a16 + 4 := by omega
  have hI16 : ∀ w, L.r0Hi.count w + r1_2.count w + r2_2.count w + r3_131.count w + r4_2s.count w + r5_3.count w + L.r6Hi.count w +
      ((k01.map BankEntry.kc).count w + (k02.map BankEntry.kc).count w + (k03.map BankEntry.kc).count w +
       (k04.map BankEntry.kc).count w + (k05.map BankEntry.kc).count w + (k06.map BankEntry.kc).count w +
       (k07.map BankEntry.kc).count w + (k08.map BankEntry.kc).count w + (k09.map BankEntry.kc).count w +
       (k10.map BankEntry.kc).count w + (k11.map BankEntry.kc).count w + (k12.map BankEntry.kc).count w +
       (k13.map BankEntry.kc).count w + (k14.map BankEntry.kc).count w + (k15.map BankEntry.kc).count w +
       (k16.map BankEntry.kc).count w) + p42.count w =
      (W4_Toom4_Square.leafRegsWires L).count w + pool.count w := fun w => by
    have c1 := hI13 w; have c2 := ha14.2 w; have c3 := h14.2.2.2 w; have c4 := hr14.2 w; have c5 := ha15.2 w
    have c6 := h15.2.2.2 w; have c7 := hr15.2 w; have c8 := hq39.2.2 w; have c9 := hq40.2.2 w; have c10 := h16.2.2.2 w; have c11 := hq42.2.2 w
    simp only [List.count_cons, List.count_nil, List.count_append] at c2 c4 c5 c7; linarith only [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11]
  -- 17
  have hd17 : (r2_2.drop 1).length = 130 := by simp [hl_r2_2]
  have h17 := W4_Toom4_Square.subKBC_stat r5_3 (r2_2.drop 1) none none p42
    (hctx.of_count_le fun w => by
      have := hI16 w; have := W4_Toom4_Sem.count_drop_le r2_2 1 w
      simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_nil] at *; omega)
    (by rw [hl_r5_3, hd17, hpl_p42, Option.isSome_none, hs17]; exact ok17)
  rcases he : subKBC r5_3 (r2_2.drop 1) none none p42 with ⟨q17, k17, p43⟩
  rw [he, hl_r5_3, hd17, Option.isSome_none, hpl_p42, hs17] at h17; dsimp (config := { etaStruct := .none }) only at h17 ⊢; clear he
  have hq44 := W4_Toom4_Square.shrinkTop_spec r2_2 1 p43 (by omega)
  rcases he : shrinkTop r2_2 1 p43 with ⟨r2_3, p44⟩; rw [he] at hq44; dsimp (config := { etaStruct := .none }) only at hq44 ⊢; clear he
  have hl_r2_3 : r2_3.length = 130 := by omega
  have hpl_p44 : p44.length = a17 + 1 := by omega
  -- 18
  have hd18 : (r4_2s.drop 2).length = 132 := by simp [hl_r4_2s]
  have h18 := W4_Toom4_Square.subKBC_stat r2_3 (r4_2s.drop 2) none none p44
    (hctx.of_count_le fun w => by
      have := hI16 w; have := h17.2.2.2 w; have := hq44.2.2 w; have := W4_Toom4_Sem.count_drop_le r4_2s 2 w
      simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_nil] at *; omega)
    (by rw [hl_r2_3, hd18, hpl_p44, Option.isSome_none, hs18]; exact ok18)
  rcases he : subKBC r2_3 (r4_2s.drop 2) none none p44 with ⟨q18, k18, p45⟩
  rw [he, hl_r2_3, hd18, Option.isSome_none, hpl_p44, hs18] at h18; dsimp (config := { etaStruct := .none }) only at h18 ⊢; clear he
  -- 19
  have hq46 := W4_Toom4_Square.lshiftAlloc_spec r5_3 1 p45 (by rw [h18.2.2.1]; exact of_decide_eq_true okc25)
  rcases he : lshiftAlloc r5_3 1 p45 with ⟨r5_4, p46⟩; rw [he] at hq46; dsimp (config := { etaStruct := .none }) only at hq46 ⊢; clear he
  have hq47 := W4_Toom4_Square.grow_spec r5_4 4 p46 (by rw [hq46.2.1, h18.2.2.1]; exact of_decide_eq_true okc26)
  rcases he : grow r5_4 4 p46 with ⟨r5_5, p47⟩; rw [he] at hq47; dsimp (config := { etaStruct := .none }) only at hq47 ⊢; clear he
  have hl_r5_5 : r5_5.length = 134 := by omega
  have hpl_p47 : p47.length = a18 - 1 - 4 := by omega
  have h19 := W4_Toom4_Square.rsubKBC_stat r4_2s r5_5 p47
    (hctx.of_count_le fun w => by
      have := hI16 w; have := h17.2.2.2 w; have := hq44.2.2 w; have := h18.2.2.2 w; have := hq46.2.2 w; have := hq47.2.2 w
      simp only [List.count_append] at *; omega)
    (by rw [hl_r4_2s, hl_r5_5, hpl_p47, hs19]; exact ok19)
  rcases he : rsubKBC r4_2s r5_5 p47 with ⟨q19, k19, p48⟩
  rw [he, hl_r4_2s, hl_r5_5, hpl_p47, hs19] at h19; dsimp (config := { etaStruct := .none }) only at h19 ⊢; clear he
  have hq49 := W4_Toom4_Square.rshiftRelease_spec r5_5 1 p48 (by omega)
  rcases he : rshiftRelease r5_5 1 p48 with ⟨r5_6, p49⟩; rw [he] at hq49; dsimp (config := { etaStruct := .none }) only at hq49 ⊢; clear he
  have hq50 := W4_Toom4_Square.shrinkTop_spec r5_6 1 p49 (by omega)
  rcases he : shrinkTop r5_6 1 p49 with ⟨r5_7, p50⟩; rw [he] at hq50; dsimp (config := { etaStruct := .none }) only at hq50 ⊢; clear he
  have hl_r5_7 : r5_7.length = 132 := by omega
  have hpl_p50 : p50.length = a19 + 1 + 1 := by omega
  -- 20
  have h20 := W4_Toom4_Square.exactDiv2km1KBC_stat r5_7 4 p50
    (hctx.of_count_le fun w => by
      have := hI16 w; have := h17.2.2.2 w; have := hq44.2.2 w; have := h18.2.2.2 w
      have := hq46.2.2 w; have := hq47.2.2 w; have := h19.2.2.2 w; have := hq49.2.2 w; have := hq50.2.2 w
      simp only [List.count_append] at *; omega)
    (by omega) (by rw [hl_r5_7, hpl_p50, hs20]; exact ok20)
  rcases he : exactDiv2km1KBC r5_7 4 p50 with ⟨q20, k20, p51⟩
  rw [he, hl_r5_7, hpl_p50, hs20] at h20; dsimp (config := { etaStruct := .none }) only at h20 ⊢; clear he
  have hq52 := W4_Toom4_Square.shrinkTop_spec r5_7 4 p51 (by omega)
  rcases he : shrinkTop r5_7 4 p51 with ⟨r5_8, p52⟩; rw [he] at hq52; dsimp (config := { etaStruct := .none }) only at hq52 ⊢; clear he
  have hl_r5_8 : r5_8.length = 128 := by omega
  have hpl_p52 : p52.length = a20 + 4 := by omega
  -- 21
  have hd21 : (r4_2s.drop 5).length = 129 := by simp [hl_r4_2s]
  have h21 := W4_Toom4_Square.subKBC_stat r5_8 (r4_2s.drop 5) none none p52
    (hctx.of_count_le fun w => by
      have := hI16 w; have := h17.2.2.2 w; have := hq44.2.2 w; have := h18.2.2.2 w; have := hq46.2.2 w
      have := hq47.2.2 w; have := h19.2.2.2 w; have := hq49.2.2 w; have := hq50.2.2 w
      have := h20.2.2.2 w; have := hq52.2.2 w; have := W4_Toom4_Sem.count_drop_le r4_2s 5 w
      simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_nil] at *; omega)
    (by rw [hl_r5_8, hd21, hpl_p52, Option.isSome_none, hs21]; exact ok21)
  rcases he : subKBC r5_8 (r4_2s.drop 5) none none p52 with ⟨q21, k21, p53⟩
  rw [he, hl_r5_8, hd21, Option.isSome_none, hpl_p52, hs21] at h21; dsimp (config := { etaStruct := .none }) only at h21 ⊢; clear he
  have hq54 := W4_Toom4_Square.shrinkTop_spec r4_2s 5 p53 (by omega)
  rcases he : shrinkTop r4_2s 5 p53 with ⟨r4_3, p54⟩; rw [he] at hq54; dsimp (config := { etaStruct := .none }) only at hq54 ⊢; clear he
  have hq55 := W4_Toom4_Square.rshiftRelease_spec r4_3 1 p54 (by omega)
  rcases he : rshiftRelease r4_3 1 p54 with ⟨r4_4, p55⟩; rw [he] at hq55; dsimp (config := { etaStruct := .none }) only at hq55 ⊢; clear he
  dsimp only [InterpFwdPostR34_Static, InterpRegsLenR34]
  refine ⟨(((((((((((((((((((((h01.1.append h02.1).append hP03).append h04.1).append h05.1).append h06.1).append
    h07.1).append h08.1).append h09.1).append h10.1).append h11.1).append hq11s).append h12.1).append hq12s).append
    h13.1).append h14.1).append hP15).append h16.1).append h17.1).append h18.1).append h19.1).append h20.1).append h21.1,
    ⟨hr0_l, by omega, hl_r1_2, hl_r2_3, hl_r3_131, hl_r5_8, hr6_l⟩,
    ?_, by omega, fun w => ?_⟩
  · simp only [interpKeptShapeR34, W4_Toom4_L2.bkShL2, h01.2.1, h02.2.1, h03.2.1, h04.2.1, h05.2.1, h06.2.1,
      h07.2.1, h08.2.1, h09.2.1, h10.2.1, h11.2.1, h12.2.1, h13.2.1, h14.2.1, h15.2.1, h16.2.1,
      h17.2.1, h18.2.1, h19.2.1, h20.2.1, h21.2.1]
  · have c1 := hI16 w; have c2 := h17.2.2.2 w; have c3 := hq44.2.2 w; have c4 := h18.2.2.2 w; have c5 := hq46.2.2 w
    have c6 := hq47.2.2 w; have c7 := h19.2.2.2 w; have c8 := hq49.2.2 w; have c9 := hq50.2.2 w; have c10 := h20.2.2.2 w
    have c11 := hq52.2.2 w; have c12 := h21.2.2.2 w; have c13 := hq54.2.2 w; have c14 := hq55.2.2 w
    simp only [W4_Toom4_Square.interpRegsWires, interpKeptWiresR34, keptWires, List.count_append]
    linarith only [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14]

private def InterpRevPostR34_Static (U : List Wire) (I : InterpRegs) (K : InterpKeptR34) (pool : Pool)
    (res : Program × LeafRegs × Pool) (cnt : Bool × Counts × Nat) : Prop :=
  ProgStat U res.1 cnt.2.1 ∧
  W4_Toom4_Square.LeafRegsLen res.2.1 ∧
  res.2.2.length = cnt.2.2 ∧
  ∀ w, (W4_Toom4_Square.leafRegsWires res.2.1).count w + res.2.2.count w =
    (W4_Toom4_Square.interpRegsWires I).count w + (interpKeptWiresR34 K).count w + pool.count w

set_option maxHeartbeats 2000000 in
theorem toom4InterpRevR34_stat {U : List Wire} (y3_0 : Wire) (I : InterpRegs) (K : InterpKeptR34) (pool : Pool)
    (hctx : CtxOK U ([y3_0] ++ W4_Toom4_Square.interpRegsWires I ++ interpKeptWiresR34 K ++ pool))
    (hI : InterpRegsLenR34 I)
    (hok : (toom4InterpRevR34Cnt (interpKeptShapeR34 K) pool.length).1 = true) :
    let res := toom4InterpRevR34 y3_0 I K pool
    let cnt := toom4InterpRevR34Cnt (interpKeptShapeR34 K) pool.length
    ProgStat U res.1 cnt.2.1 ∧
    W4_Toom4_Square.LeafRegsLen res.2.1 ∧
    res.2.2.length = cnt.2.2 ∧
    ∀ w, (W4_Toom4_Square.leafRegsWires res.2.1).count w + res.2.2.count w =
      (W4_Toom4_Square.interpRegsWires I).count w + (interpKeptWiresR34 K).count w + pool.count w := by
  change InterpRevPostR34_Static U I K pool (toom4InterpRevR34 y3_0 I K pool) (toom4InterpRevR34Cnt (interpKeptShapeR34 K) pool.length)
  unfold toom4InterpRevR34Cnt interpKeptShapeR34 W4_Toom4_L2.bkShL2 at hok ⊢
  dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs21⟩ : ∃ z, subKBCRevCnt 128 129 (K.k21.map (fun e => (e.pos, e.bsz))) false false (pool.length - 1 - 5) = z := ⟨_, rfl⟩; rw [hs21] at hok ⊢; rcases _r with ⟨ok21, c21, a21⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs20⟩ : ∃ z, exactMul2km1KBCCnt 132 4 (K.k20.map (fun e => (e.pos, e.bsz))) (a21 - 4) = z := ⟨_, rfl⟩; rw [hs20] at hok ⊢; rcases _r with ⟨ok20, c20, a20⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs19⟩ : ∃ z, rsubKBCRevCnt 134 134 (K.k19.map (fun e => (e.pos, e.bsz))) (a20 - 1 - 1) = z := ⟨_, rfl⟩; rw [hs19] at hok ⊢; rcases _r with ⟨ok19, c19, a19⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs18⟩ : ∃ z, subKBCRevCnt 130 132 (K.k18.map (fun e => (e.pos, e.bsz))) false false (a19 + 4 + 1) = z := ⟨_, rfl⟩; rw [hs18] at hok ⊢; rcases _r with ⟨ok18, c18, a18⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs17⟩ : ∃ z, subKBCRevCnt 129 130 (K.k17.map (fun e => (e.pos, e.bsz))) false false (a18 - 1) = z := ⟨_, rfl⟩; rw [hs17] at hok ⊢; rcases _r with ⟨ok17, c17, a17⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs16⟩ : ∃ z, exactMul2kp1KBCCnt 133 3 (K.k16.map (fun e => (e.pos, e.bsz))) (a17 - 4) = z := ⟨_, rfl⟩; rw [hs16] at hok ⊢; rcases _r with ⟨ok16, c16, a16⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs15⟩ : ∃ z, subKBCRevCnt 128 130 (K.k15.map (fun e => (e.pos, e.bsz))) false false (a16 - 1 - 2 - 3) = z := ⟨_, rfl⟩; rw [hs15] at hok ⊢; rcases _r with ⟨ok15, c15, a15⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs14⟩ : ∃ z, subKBCRevCnt 128 136 (K.k14.map (fun e => (e.pos, e.bsz))) false false (3 + a15 - 1) = z := ⟨_, rfl⟩; rw [hs14] at hok ⊢; rcases _r with ⟨ok14, c14, a14⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs13⟩ : ∃ z, addKBCRevCnt 131 131 (K.k13.map (fun e => (e.pos, e.bsz))) false false (a14 + 1 - 1) = z := ⟨_, rfl⟩; rw [hs13] at hok ⊢; rcases _r with ⟨ok13, c13, a13⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs12⟩ : ∃ z, exactMul2kp1KBCCnt 132 1 (K.k12.map (fun e => (e.pos, e.bsz))) (a13 - 2) = z := ⟨_, rfl⟩; rw [hs12] at hok ⊢; rcases _r with ⟨ok12, c12, a12⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs11⟩ : ∃ z, addKBCRevCnt 134 135 (K.k11.map (fun e => (e.pos, e.bsz))) false false (a12 - 1 - 1) = z := ⟨_, rfl⟩; rw [hs11] at hok ⊢; rcases _r with ⟨ok11, c11, a11⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs10⟩ : ∃ z, subKBCRevCnt 134 134 (K.k10.map (fun e => (e.pos, e.bsz))) false false (a11 + 1) = z := ⟨_, rfl⟩; rw [hs10] at hok ⊢; rcases _r with ⟨ok10, c10, a10⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs09⟩ : ∃ z, addKBCRevCnt 125 133 (K.k09.map (fun e => (e.pos, e.bsz))) false false (a10 - 2) = z := ⟨_, rfl⟩; rw [hs09] at hok ⊢; rcases _r with ⟨ok09, c09, a09⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs08⟩ : ∃ z, addKBCRevCnt 128 130 (K.k08.map (fun e => (e.pos, e.bsz))) false false (a09 - 1) = z := ⟨_, rfl⟩; rw [hs08] at hok ⊢; rcases _r with ⟨ok08, c08, a08⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs07⟩ : ∃ z, addKBCRevCnt 131 134 (K.k07.map (fun e => (e.pos, e.bsz))) false false (a08 + 1) = z := ⟨_, rfl⟩; rw [hs07] at hok ⊢; rcases _r with ⟨ok07, c07, a07⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs06⟩ : ∃ z, subKBCRevCnt 131 132 (K.k06.map (fun e => (e.pos, e.bsz))) false false (a07 - 1) = z := ⟨_, rfl⟩; rw [hs06] at hok ⊢; rcases _r with ⟨ok06, c06, a06⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs05⟩ : ∃ z, subKBCRevCnt 132 132 (K.k05.map (fun e => (e.pos, e.bsz))) false false a06 = z := ⟨_, rfl⟩; rw [hs05] at hok ⊢; rcases _r with ⟨ok05, c05, a05⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs04⟩ : ∃ z, subKBCRevCnt 128 132 (K.k04.map (fun e => (e.pos, e.bsz))) false false (a05 - 1) = z := ⟨_, rfl⟩; rw [hs04] at hok ⊢; rcases _r with ⟨ok04, c04, a04⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs03⟩ : ∃ z, subKBCRevCnt 128 132 (K.k03.map (fun e => (e.pos, e.bsz))) false false (a04 + 1 - 3) = z := ⟨_, rfl⟩; rw [hs03] at hok ⊢; rcases _r with ⟨ok03, c03, a03⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs02⟩ : ∃ z, subKBCRevCnt 133 133 (K.k02.map (fun e => (e.pos, e.bsz))) false false (3 + a03) = z := ⟨_, rfl⟩; rw [hs02] at hok ⊢; rcases _r with ⟨ok02, c02, a02⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs01⟩ : ∃ z, rsubKBCRevCnt 132 132 (K.k01.map (fun e => (e.pos, e.bsz))) (a02 - 1 - 1) = z := ⟨_, rfl⟩; rw [hs01] at hok ⊢; rcases _r with ⟨ok01, c01, a01⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨okc0, okc1⟩, ok21⟩, okc3⟩, ok20⟩, okc5⟩, okc6⟩, ok19⟩, ok18⟩, okc9⟩, ok17⟩, okc11⟩, ok16⟩, okc13⟩, okc14⟩, okc15⟩, ok15⟩, okc17⟩, ok14⟩, okc19⟩, ok13⟩, okc21⟩, ok12⟩, okc23⟩, okc24⟩, ok11⟩, ok10⟩, okc27⟩, ok09⟩, okc29⟩, ok08⟩, ok07⟩, okc32⟩, ok06⟩, ok05⟩, okc35⟩, ok04⟩, okc37⟩, ok03⟩, ok02⟩, okc40⟩, okc41⟩, ok01⟩ := hok
  obtain ⟨hr0_l, hc1_l, hc2_l, hc3_l, hc4_l, hc5_l, hr6_l⟩ := hI
  unfold toom4InterpRevR34 exactMul3KBC exactMul9KBC exactMul15KBC
  dsimp (config := { etaStruct := .none }) only
  obtain ⟨totW, htotW⟩ : ∃ f : Wire → Nat, ∀ w, f w = (W4_Toom4_Square.interpRegsWires I).count w + (interpKeptWiresR34 K).count w + pool.count w := ⟨_, fun _ => rfl⟩
  have hI0 : ∀ w, I.r0Hi.count w + I.c1Hi.count w + I.c2.count w + I.c3.count w + I.c4.count w + I.c5Hi.count w + I.r6Hi.count w +
      (K.k01.map BankEntry.kc).count w + (K.k02.map BankEntry.kc).count w + (K.k03.map BankEntry.kc).count w +
      (K.k04.map BankEntry.kc).count w + (K.k05.map BankEntry.kc).count w + (K.k06.map BankEntry.kc).count w +
      (K.k07.map BankEntry.kc).count w + (K.k08.map BankEntry.kc).count w + (K.k09.map BankEntry.kc).count w +
      (K.k10.map BankEntry.kc).count w + (K.k11.map BankEntry.kc).count w + (K.k12.map BankEntry.kc).count w +
      (K.k13.map BankEntry.kc).count w + (K.k14.map BankEntry.kc).count w + (K.k15.map BankEntry.kc).count w +
      (K.k16.map BankEntry.kc).count w + (K.k17.map BankEntry.kc).count w + (K.k18.map BankEntry.kc).count w +
      (K.k19.map BankEntry.kc).count w + (K.k20.map BankEntry.kc).count w + (K.k21.map BankEntry.kc).count w +
      pool.count w = totW w := fun w => by
    rw [htotW]; simp only [W4_Toom4_Square.interpRegsWires, interpKeptWiresR34, keptWires, List.count_append]; omega
  -- 21..14
  have hq1 := W4_Toom4_Square.lshiftAlloc_spec I.c1Hi 1 pool (of_decide_eq_true okc0)
  rcases he : lshiftAlloc I.c1Hi 1 pool with ⟨r4_1, p1⟩; rw [he] at hq1; dsimp (config := { etaStruct := .none }) only at hq1 ⊢; clear he
  have hq2 := W4_Toom4_Square.grow_spec r4_1 5 p1 (by rw [hq1.2.1]; exact of_decide_eq_true okc1)
  rcases he : grow r4_1 5 p1 with ⟨r4_2, p2⟩; rw [he] at hq2; dsimp (config := { etaStruct := .none }) only at hq2 ⊢; clear he
  have hl_r4_2 : r4_2.length = 134 := by omega
  have hpl_p2 : p2.length = pool.length - 1 - 5 := by omega
  have hd21 : (r4_2.drop 5).length = 129 := by simp [hl_r4_2]
  have h21 := W4_Toom4_Square.subKBCRev_stat I.c5Hi (r4_2.drop 5) K.k21 none none p2
    (hctx.of_count_le fun w => by have := htotW w; have := hI0 w; simp only [List.count_append]; have := hq1.2.2 w; have := hq2.2.2 w; have := W4_Toom4_Sem.count_drop_le r4_2 5 w; simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_nil]; omega)
    (by rw [hc5_l, hd21, hpl_p2, Option.isSome_none, hs21]; exact ok21)
  rcases he : subKBCRev I.c5Hi (r4_2.drop 5) K.k21 none none p2 with ⟨q21, p3⟩; rw [he, hc5_l, hd21, Option.isSome_none, hpl_p2, hs21] at h21; dsimp (config := { etaStruct := .none }) only at h21 ⊢; clear he
  have hq4 := W4_Toom4_Square.grow_spec I.c5Hi 4 p3 (by rw [h21.2.1]; exact of_decide_eq_true okc3)
  rcases he : grow I.c5Hi 4 p3 with ⟨r5_1, p4⟩; rw [he] at hq4; dsimp (config := { etaStruct := .none }) only at hq4 ⊢; clear he
  have hl_r5_1 : r5_1.length = 132 := by omega
  have hpl_p4 : p4.length = a21 - 4 := by omega
  have h20 := W4_Toom4_Square.exactMul2km1KBC_stat r5_1 4 K.k20 p4
    (hctx.of_count_le fun w => by have := htotW w; have := hI0 w; have := hq1.2.2 w; have := hq2.2.2 w; have := h21.2.2 w; have := hq4.2.2 w; simp only [List.count_append]; omega)
    (by omega) (by rw [hl_r5_1, hpl_p4, hs20]; exact ok20)
  rcases he : exactMul2km1KBC r5_1 4 K.k20 p4 with ⟨q20, p5⟩; rw [he, hl_r5_1, hpl_p4, hs20] at h20; dsimp (config := { etaStruct := .none }) only at h20 ⊢; clear he
  have hq6 := W4_Toom4_Square.grow_spec r5_1 1 p5 (by rw [h20.2.1]; exact of_decide_eq_true okc5)
  rcases he : grow r5_1 1 p5 with ⟨r5_2, p6⟩; rw [he] at hq6; dsimp (config := { etaStruct := .none }) only at hq6 ⊢; clear he
  have hq7 := W4_Toom4_Square.lshiftAlloc_spec r5_2 1 p6 (by rw [hq6.2.1, h20.2.1]; exact of_decide_eq_true okc6)
  rcases he : lshiftAlloc r5_2 1 p6 with ⟨r5_3, p7⟩; rw [he] at hq7; dsimp (config := { etaStruct := .none }) only at hq7 ⊢; clear he
  have hl_r5_3 : r5_3.length = 134 := by omega
  have hpl_p7 : p7.length = a20 - 1 - 1 := by omega
  have h19 := W4_Toom4_Square.rsubKBCRev_stat r4_2 r5_3 K.k19 p7
    (hctx.of_count_le fun w => by have := htotW w; have := hI0 w; have := hq1.2.2 w; have := hq2.2.2 w; have := h21.2.2 w; have := hq4.2.2 w; have := h20.2.2 w; have := hq6.2.2 w; have := hq7.2.2 w; simp only [List.count_append]; omega)
    (by rw [hl_r4_2, hl_r5_3, hpl_p7, hs19]; exact ok19)
  rcases he : rsubKBCRev r4_2 r5_3 K.k19 p7 with ⟨q19, p8⟩; rw [he, hl_r4_2, hl_r5_3, hpl_p7, hs19] at h19; dsimp (config := { etaStruct := .none }) only at h19 ⊢; clear he
  have hq9 := W4_Toom4_Square.shrinkTop_spec r5_3 4 p8 (by omega)
  rcases he : shrinkTop r5_3 4 p8 with ⟨r5_4, p9⟩; rw [he] at hq9; dsimp (config := { etaStruct := .none }) only at hq9 ⊢; clear he
  have hq10 := W4_Toom4_Square.rshiftRelease_spec r5_4 1 p9 (by omega)
  rcases he : rshiftRelease r5_4 1 p9 with ⟨r5_5, p10⟩; rw [he] at hq10; dsimp (config := { etaStruct := .none }) only at hq10 ⊢; clear he
  have hl_r5_5 : r5_5.length = 129 := by omega
  have hpl_p10 : p10.length = a19 + 4 + 1 := by omega
  have hd18 : (r4_2.drop 2).length = 132 := by simp [hl_r4_2]
  have h18 := W4_Toom4_Square.subKBCRev_stat I.c3 (r4_2.drop 2) K.k18 none none p10
    (hctx.of_count_le fun w => by
      have := htotW w; have := hI0 w; simp only [List.count_append]; have := hq1.2.2 w; have := hq2.2.2 w; have := h21.2.2 w; have := hq4.2.2 w; have := h20.2.2 w
      have := hq6.2.2 w; have := hq7.2.2 w; have := h19.2.2 w; have := hq9.2.2 w; have := hq10.2.2 w
      have := W4_Toom4_Sem.count_drop_le r4_2 2 w; simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_nil]; omega)
    (by rw [hc3_l, hd18, hpl_p10, Option.isSome_none, hs18]; exact ok18)
  rcases he : subKBCRev I.c3 (r4_2.drop 2) K.k18 none none p10 with ⟨q18, p11⟩; rw [he, hc3_l, hd18, Option.isSome_none, hpl_p10, hs18] at h18; dsimp (config := { etaStruct := .none }) only at h18 ⊢; clear he
  have hq12 := W4_Toom4_Square.grow_spec I.c3 1 p11 (by rw [h18.2.1]; exact of_decide_eq_true okc9)
  rcases he : grow I.c3 1 p11 with ⟨r2_1, p12⟩; rw [he] at hq12; dsimp (config := { etaStruct := .none }) only at hq12 ⊢; clear he
  have hl_r2_1 : r2_1.length = 131 := by omega
  have hpl_p12 : p12.length = a18 - 1 := by omega
  have hd17 : (r2_1.drop 1).length = 130 := by simp [hl_r2_1]
  have h17 := W4_Toom4_Square.subKBCRev_stat r5_5 (r2_1.drop 1) K.k17 none none p12
    (hctx.of_count_le fun w => by
      have := htotW w; have := hI0 w; simp only [List.count_append]; have := hq1.2.2 w; have := hq2.2.2 w; have := h21.2.2 w; have := hq4.2.2 w; have := h20.2.2 w
      have := hq6.2.2 w; have := hq7.2.2 w; have := h19.2.2 w; have := hq9.2.2 w; have := hq10.2.2 w
      have := h18.2.2 w; have := hq12.2.2 w; have := W4_Toom4_Sem.count_drop_le r2_1 1 w
      simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_nil]; omega)
    (by rw [hl_r5_5, hd17, hpl_p12, Option.isSome_none, hs17]; exact ok17)
  rcases he : subKBCRev r5_5 (r2_1.drop 1) K.k17 none none p12 with ⟨q17, p13⟩; rw [he, hl_r5_5, hd17, Option.isSome_none, hpl_p12, hs17] at h17; dsimp (config := { etaStruct := .none }) only at h17 ⊢; clear he
  have hI17 : ∀ w, I.r0Hi.count w + r4_2.count w + I.c2.count w + r2_1.count w + I.c4.count w + r5_5.count w + I.r6Hi.count w +
      (K.k01.map BankEntry.kc).count w + (K.k02.map BankEntry.kc).count w + (K.k03.map BankEntry.kc).count w +
      (K.k04.map BankEntry.kc).count w + (K.k05.map BankEntry.kc).count w + (K.k06.map BankEntry.kc).count w +
      (K.k07.map BankEntry.kc).count w + (K.k08.map BankEntry.kc).count w + (K.k09.map BankEntry.kc).count w +
      (K.k10.map BankEntry.kc).count w + (K.k11.map BankEntry.kc).count w + (K.k12.map BankEntry.kc).count w +
      (K.k13.map BankEntry.kc).count w + (K.k14.map BankEntry.kc).count w + (K.k15.map BankEntry.kc).count w +
      (K.k16.map BankEntry.kc).count w + p13.count w = totW w := fun w => by
    have hA : I.c5Hi.count w + r4_2.count w + p2.count w = I.c1Hi.count w + I.c5Hi.count w + pool.count w := by
      have := hq1.2.2 w; have := hq2.2.2 w; omega
    have hB : r5_1.count w + p4.count w = I.c5Hi.count w + (K.k21.map BankEntry.kc).count w + p2.count w := by
      have := h21.2.2 w; have := hq4.2.2 w; omega
    have hC : r5_3.count w + p7.count w = r5_1.count w + (K.k20.map BankEntry.kc).count w + p4.count w := by
      have := h20.2.2 w; have := hq6.2.2 w; have := hq7.2.2 w; omega
    have hD : r5_5.count w + p10.count w = r5_3.count w + (K.k19.map BankEntry.kc).count w + p7.count w := by
      have := h19.2.2 w; have := hq9.2.2 w; have := hq10.2.2 w; omega
    have hE : r2_1.count w + p13.count w =
        I.c3.count w + (K.k18.map BankEntry.kc).count w + (K.k17.map BankEntry.kc).count w + p10.count w := by
      have := h18.2.2 w; have := hq12.2.2 w; have := h17.2.2 w; omega
    linarith only [hA, hB, hC, hD, hE, hI0 w]
  have hq14 := W4_Toom4_Square.grow_spec r5_5 4 p13 (by rw [h17.2.1]; exact of_decide_eq_true okc11)
  rcases he : grow r5_5 4 p13 with ⟨r5_6, p14⟩; rw [he] at hq14; dsimp (config := { etaStruct := .none }) only at hq14 ⊢; clear he
  have hl_r5_6 : r5_6.length = 133 := by omega
  have hpl_p14 : p14.length = a17 - 4 := by omega
  have h16 := W4_Toom4_Square.exactMul2kp1KBC_stat r5_6 3 K.k16 p14
    (hctx.of_count_le fun w => by have := htotW w; have := hI17 w; have := hq14.2.2 w; simp only [List.count_append]; omega)
    (by omega) (by rw [hl_r5_6, hpl_p14, hs16]; exact ok16)
  rcases he : exactMul2kp1KBC r5_6 3 K.k16 p14 with ⟨q16, p15⟩; rw [he, hl_r5_6, hpl_p14, hs16] at h16; dsimp (config := { etaStruct := .none }) only at h16 ⊢; clear he
  have hq16 := W4_Toom4_Square.grow_spec r5_6 1 p15 (by rw [h16.2.1]; exact of_decide_eq_true okc13)
  rcases he : grow r5_6 1 p15 with ⟨r5_7, p16⟩; rw [he] at hq16; dsimp (config := { etaStruct := .none }) only at hq16 ⊢; clear he
  have hq17 := W4_Toom4_Square.lshiftAlloc_spec r5_7 2 p16 (by rw [hq16.2.1, h16.2.1]; exact of_decide_eq_true okc14)
  rcases he : lshiftAlloc r5_7 2 p16 with ⟨r5_8, p17⟩; rw [he] at hq17; dsimp (config := { etaStruct := .none }) only at hq17 ⊢; clear he
  have ha15 := W4_Toom4_Square.alloc3_spec p17 (by rw [hq17.2.1, hq16.2.1, h16.2.1]; exact of_decide_eq_true okc15)
  rcases he : alloc3 p17 with ⟨w1, z1, z2, p18⟩; rw [he] at ha15; dsimp (config := { etaStruct := .none }) only at ha15 ⊢; clear he
  have hl_r5_8 : r5_8.length = 136 := by omega
  have hpl_p18 : p18.length = a16 - 1 - 2 - 3 := by omega
  have hs15l : (w1 :: z1 :: z2 :: I.r0Hi).length = 128 := by simp [hr0_l]
  have hd15 : (r5_8.drop 6).length = 130 := by simp [hl_r5_8]
  have h15 := W4_Toom4_Square.subKBCRev_stat (w1 :: z1 :: z2 :: I.r0Hi) (r5_8.drop 6) K.k15 none none p18
    (hctx.of_count_le fun w => by
      have := htotW w; have := hI17 w; simp only [List.count_append]; have := hq14.2.2 w; have := h16.2.2 w; have := hq16.2.2 w; have := hq17.2.2 w; have := ha15.2 w
      have := W4_Toom4_Sem.count_drop_le r5_8 6 w
      simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by rw [hs15l, hd15, hpl_p18, Option.isSome_none, hs15]; exact ok15)
  rcases he : subKBCRev (w1 :: z1 :: z2 :: I.r0Hi) (r5_8.drop 6) K.k15 none none p18 with ⟨q15b, p19⟩; rw [he, hs15l, hd15, Option.isSome_none, hpl_p18, hs15] at h15; dsimp (config := { etaStruct := .none }) only at h15 ⊢; clear he
  have hX15 := progStat_X' (a := w1) (hctx.mem_of_count_le fun w => by
    have c0 := htotW w; have c1 := hI17 w; have c2 := hq14.2.2 w; have c3 := h16.2.2 w; have c4 := hq16.2.2 w; have c5 := hq17.2.2 w; have c6 := ha15.2 w
    simp only [List.count_append, List.count_cons, List.count_nil] at c0 c1 c2 c3 c4 c5 c6 ⊢; omega)
  have hP15 := (hX15.append h15.1).append hX15
  have hr15 := W4_Toom4_Square.release_spec [w1, z1, z2] p19
  obtain ⟨p20, he⟩ : ∃ z, release [w1, z1, z2] p19 = z := ⟨_, rfl⟩; rw [he] at hr15 ⊢; clear he
  have ha14 := W4_Toom4_Square.alloc1_spec p20 (by rw [hr15.1, h15.2.1]; exact of_decide_eq_true okc17)
  rcases he : alloc1 p20 with ⟨z3, p21⟩; rw [he] at ha14; dsimp (config := { etaStruct := .none }) only at ha14 ⊢; clear he
  have hs14l : (y3_0 :: z3 :: I.r6Hi).length = 128 := by simp [hr6_l]
  have hpl_p21 : p21.length = 3 + a15 - 1 := by rw [ha14.1, hr15.1, h15.2.1]; simp
  have h14 := W4_Toom4_Square.subKBCRev_stat (y3_0 :: z3 :: I.r6Hi) r5_8 K.k14 none none p21
    (hctx.of_count_le fun w => by
      have := htotW w; have := hI17 w; simp only [List.count_append]; have := hq14.2.2 w; have := h16.2.2 w; have := hq16.2.2 w; have := hq17.2.2 w; have := ha15.2 w
      have := h15.2.2 w; have := hr15.2 w; have := ha14.2 w
      simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by rw [hs14l, hl_r5_8, hpl_p21, Option.isSome_none, hs14]; exact ok14)
  rcases he : subKBCRev (y3_0 :: z3 :: I.r6Hi) r5_8 K.k14 none none p21 with ⟨q14, p22⟩; rw [he, hs14l, hl_r5_8, Option.isSome_none, hpl_p21, hs14] at h14; dsimp (config := { etaStruct := .none }) only at h14 ⊢; clear he
  have hr14 := W4_Toom4_Square.release1_spec z3 p22
  obtain ⟨p23, he⟩ : ∃ z, release1 z3 p22 = z := ⟨_, rfl⟩; rw [he] at hr14 ⊢; clear he
  have hI14 : ∀ w, I.r0Hi.count w + r4_2.count w + I.c2.count w + r2_1.count w + I.c4.count w + r5_8.count w + I.r6Hi.count w +
      (K.k01.map BankEntry.kc).count w + (K.k02.map BankEntry.kc).count w + (K.k03.map BankEntry.kc).count w +
      (K.k04.map BankEntry.kc).count w + (K.k05.map BankEntry.kc).count w + (K.k06.map BankEntry.kc).count w +
      (K.k07.map BankEntry.kc).count w + (K.k08.map BankEntry.kc).count w + (K.k09.map BankEntry.kc).count w +
      (K.k10.map BankEntry.kc).count w + (K.k11.map BankEntry.kc).count w + (K.k12.map BankEntry.kc).count w +
      (K.k13.map BankEntry.kc).count w + p23.count w = totW w := fun w => by
    have c1 := hI17 w; have c2 := hq14.2.2 w; have c3 := h16.2.2 w; have c4 := hq16.2.2 w; have c5 := hq17.2.2 w
    have c6 := ha15.2 w; have c7 := h15.2.2 w; have c8 := hr15.2 w; have c9 := ha14.2 w; have c10 := h14.2.2 w; have c11 := hr14.2 w
    simp only [List.count_cons, List.count_nil] at c6 c8 c9 c11; linarith only [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11]
  -- 13
  have hq24 := W4_Toom4_Square.grow_spec I.c2 1 p23 (by rw [hr14.1, h14.2.1]; exact of_decide_eq_true okc19)
  rcases he : grow I.c2 1 p23 with ⟨r1_1, p24⟩; rw [he] at hq24; dsimp (config := { etaStruct := .none }) only at hq24 ⊢; clear he
  have hl_r1_1 : r1_1.length = 131 := by omega
  have hpl_p24 : p24.length = a14 + 1 - 1 := by omega
  have h13 := W4_Toom4_Square.addKBCRev_stat I.c4 r1_1 K.k13 none none p24
    (hctx.of_count_le fun w => by have := htotW w; have := hI14 w; simp only [List.count_append]; have := hq24.2.2 w; simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_nil]; omega)
    (by rw [hc4_l, hl_r1_1, hpl_p24, Option.isSome_none, hs13]; exact ok13)
  rcases he : addKBCRev I.c4 r1_1 K.k13 none none p24 with ⟨q13, p25⟩; rw [he, hc4_l, hl_r1_1, Option.isSome_none, hpl_p24, hs13] at h13; dsimp (config := { etaStruct := .none }) only at h13 ⊢; clear he
  -- 12
  have ha26 := W4_Toom4_Square.alloc2_spec p25 (by rw [h13.2.1]; exact of_decide_eq_true okc21)
  rcases he : alloc2 p25 with ⟨b131, b132, p26⟩; rw [he] at ha26; dsimp (config := { etaStruct := .none }) only at ha26 ⊢; clear he
  set b130 := (I.c4.drop 130).headD 0
  set r3_132 := I.c4 ++ [b131]
  have hl_r3_132 : r3_132.length = 132 := by simp [r3_132, hc4_l]
  have hpl_p26 : p26.length = a13 - 2 := by omega
  have hb130_le : ∀ w, [b130].count w ≤ I.c4.count w := fun w => W4_Toom4_Square.count_drop_headD_le (by omega) w
  have h12_sub : ∀ w, [b130].count w + [b131].count w + [b132].count w ≤ totW w := fun w => by
    have := htotW w; have := hI14 w; have := hq24.2.2 w; have := h13.2.2 w; have := ha26.2 w; have := hb130_le w; omega
  have hq12s : ProgStat U [.CX b130 b131, .CX b131 b132] ⟨0, 0, 2⟩ :=
    (progStat_CX'
      (hctx.mem_of_count_le fun w => by have := htotW w; have := h12_sub w; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega)
      (hctx.mem_of_count_le fun w => by have := htotW w; have := h12_sub w; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega)
      (hctx.ne_of_count_le fun w => by have := htotW w; have := h12_sub w; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega)).append
    (progStat_CX'
      (hctx.mem_of_count_le fun w => by have := htotW w; have := h12_sub w; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega)
      (hctx.mem_of_count_le fun w => by have := htotW w; have := h12_sub w; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega)
      (hctx.ne_of_count_le fun w => by have := htotW w; have := h12_sub w; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega))
  have h12 := W4_Toom4_Square.exactMul2kp1KBC_stat r3_132 1 K.k12 p26
    (hctx.of_count_le fun w => by
      have := htotW w; have := hI14 w; simp only [List.count_append]; have := hq24.2.2 w; have := h13.2.2 w; have := ha26.2 w
      simp only [r3_132, List.count_append]; omega)
    (le_refl 1) (by rw [hl_r3_132, hpl_p26, hs12]; exact ok12)
  rcases he : exactMul2kp1KBC r3_132 1 K.k12 p26 with ⟨q12a, p27⟩; rw [he, hl_r3_132, hpl_p26, hs12] at h12; dsimp (config := { etaStruct := .none }) only at h12 ⊢; clear he
  -- 11
  have ha28 := W4_Toom4_Square.alloc1_spec p27 (by rw [h12.2.1]; exact of_decide_eq_true okc23)
  rcases he : alloc1 p27 with ⟨b133, p28⟩; rw [he] at ha28; dsimp (config := { etaStruct := .none }) only at ha28 ⊢; clear he
  have hq11s : ProgStat U [.CX b132 b133] ⟨0, 0, 1⟩ :=
    progStat_CX'
      (hctx.mem_of_count_le fun w => by have := htotW w; have := hI14 w; simp only [List.count_append]; have := hq24.2.2 w; have := h13.2.2 w; have := ha26.2 w; have := h12.2.2 w; have := ha28.2 w; omega)
      (hctx.mem_of_count_le fun w => by have := htotW w; have := hI14 w; simp only [List.count_append]; have := hq24.2.2 w; have := h13.2.2 w; have := ha26.2 w; have := h12.2.2 w; have := ha28.2 w; omega)
      (hctx.ne_of_count_le fun w => by have c0 := htotW w; have c1 := hI14 w; have c2 := hq24.2.2 w; have c3 := h13.2.2 w; have c4 := ha26.2 w; have c5 := h12.2.2 w; have c6 := ha28.2 w; simp only [List.count_append, List.count_cons, List.count_nil] at c0 c1 c2 c3 c4 c5 c6 ⊢; omega)
  set r3_134 := r3_132 ++ [b132, b133]
  have hl_r3_134 : r3_134.length = 134 := by simp [r3_134, hl_r3_132]
  have hq29 := W4_Toom4_Square.lshiftAlloc_spec r3_134 1 p28 (by rw [ha28.1, h12.2.1]; exact of_decide_eq_true okc24)
  rcases he : lshiftAlloc r3_134 1 p28 with ⟨r3_135, p29⟩; rw [he] at hq29; dsimp (config := { etaStruct := .none }) only at hq29 ⊢; clear he
  have hl_r3_135 : r3_135.length = 135 := by omega
  have hpl_p29 : p29.length = a12 - 1 - 1 := by omega
  have h11 := W4_Toom4_Square.addKBCRev_stat r4_2 r3_135 K.k11 none none p29
    (hctx.of_count_le fun w => by
      have := htotW w; have := hI14 w; simp only [List.count_append]; have := hq24.2.2 w; have := h13.2.2 w; have := ha26.2 w; have := h12.2.2 w; have := ha28.2 w; have := hq29.2.2 w
      simp only [W4_Toom4_Square.optL_none, r3_134, r3_132, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by rw [hl_r4_2, hl_r3_135, hpl_p29, Option.isSome_none, hs11]; exact ok11)
  rcases he : addKBCRev r4_2 r3_135 K.k11 none none p29 with ⟨q11, p30⟩; rw [he, hl_r4_2, hl_r3_135, Option.isSome_none, hpl_p29, hs11] at h11; dsimp (config := { etaStruct := .none }) only at h11 ⊢; clear he
  have hq31 := W4_Toom4_Square.rshiftRelease_spec r3_135 1 p30 (by omega)
  rcases he : rshiftRelease r3_135 1 p30 with ⟨r3_134b, p31⟩; rw [he] at hq31; dsimp (config := { etaStruct := .none }) only at hq31 ⊢; clear he
  have hl_r3_134b : r3_134b.length = 134 := by omega
  have hpl_p31 : p31.length = a11 + 1 := by omega
  have hI11 : ∀ w, I.r0Hi.count w + r4_2.count w + r1_1.count w + r2_1.count w + r3_134b.count w + r5_8.count w + I.r6Hi.count w +
      (K.k01.map BankEntry.kc).count w + (K.k02.map BankEntry.kc).count w + (K.k03.map BankEntry.kc).count w +
      (K.k04.map BankEntry.kc).count w + (K.k05.map BankEntry.kc).count w + (K.k06.map BankEntry.kc).count w +
      (K.k07.map BankEntry.kc).count w + (K.k08.map BankEntry.kc).count w + (K.k09.map BankEntry.kc).count w +
      (K.k10.map BankEntry.kc).count w + p31.count w = totW w := fun w => by
    have c1 := hI14 w; have c2 := hq24.2.2 w; have c3 := h13.2.2 w; have c4 := ha26.2 w; have c5 := h12.2.2 w
    have c6 := ha28.2 w; have c7 := hq29.2.2 w; have c8 := h11.2.2 w; have c9 := hq31.2.2 w
    simp only [r3_134, r3_132, List.count_append, List.count_cons, List.count_nil] at c4 c5 c6 c7 c8 c9
    linarith only [c1, c2, c3, c4, c5, c6, c7, c8, c9]
  -- 10..07
  have hd10 : (r5_8.drop 2).length = 134 := by simp [hl_r5_8]
  have h10 := W4_Toom4_Square.subKBCRev_stat r3_134b (r5_8.drop 2) K.k10 none none p31
    (hctx.of_count_le fun w => by have := htotW w; have := hI11 w; simp only [List.count_append]; have := W4_Toom4_Sem.count_drop_le r5_8 2 w; simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_nil]; omega)
    (by rw [hl_r3_134b, hd10, hpl_p31, Option.isSome_none, hs10]; exact ok10)
  rcases he : subKBCRev r3_134b (r5_8.drop 2) K.k10 none none p31 with ⟨q10, p32⟩; rw [he, hl_r3_134b, hd10, Option.isSome_none, hpl_p31, hs10] at h10; dsimp (config := { etaStruct := .none }) only at h10 ⊢; clear he
  have hq33 := W4_Toom4_Square.lshiftAlloc_spec r3_134b 2 p32 (by rw [h10.2.1]; exact of_decide_eq_true okc27)
  rcases he : lshiftAlloc r3_134b 2 p32 with ⟨r3_136, p33⟩; rw [he] at hq33; dsimp (config := { etaStruct := .none }) only at hq33 ⊢; clear he
  have hl_r3_136 : r3_136.length = 136 := by omega
  have hpl_p33 : p33.length = a10 - 2 := by omega
  have hd09 : (r3_136.drop 3).length = 133 := by simp [hl_r3_136]
  have h09 := W4_Toom4_Square.addKBCRev_stat I.r0Hi (r3_136.drop 3) K.k09 none none p33
    (hctx.of_count_le fun w => by have := htotW w; have := hI11 w; simp only [List.count_append]; have := h10.2.2 w; have := hq33.2.2 w; have := W4_Toom4_Sem.count_drop_le r3_136 3 w; simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_nil]; omega)
    (by rw [hr0_l, hd09, hpl_p33, Option.isSome_none, hs09]; exact ok09)
  rcases he : addKBCRev I.r0Hi (r3_136.drop 3) K.k09 none none p33 with ⟨q09, p36⟩; rw [he, hr0_l, hd09, Option.isSome_none, hpl_p33, hs09] at h09; dsimp (config := { etaStruct := .none }) only at h09 ⊢; clear he
  have ha37 := W4_Toom4_Square.alloc1_spec p36 (by rw [h09.2.1]; exact of_decide_eq_true okc29)
  rcases he : alloc1 p36 with ⟨z6, p37⟩; rw [he] at ha37; dsimp (config := { etaStruct := .none }) only at ha37 ⊢; clear he
  have hs08l : (y3_0 :: z6 :: I.r6Hi).length = 128 := by simp [hr6_l]
  have hd08 : (r3_136.drop 6).length = 130 := by simp [hl_r3_136]
  have hpl_p37 : p37.length = a09 - 1 := by omega
  have h08 := W4_Toom4_Square.addKBCRev_stat (y3_0 :: z6 :: I.r6Hi) (r3_136.drop 6) K.k08 none none p37
    (hctx.of_count_le fun w => by
      have := htotW w; have := hI11 w; simp only [List.count_append]; have := h10.2.2 w; have := hq33.2.2 w; have := h09.2.2 w; have := ha37.2 w
      have := W4_Toom4_Sem.count_drop_le r3_136 6 w
      simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by rw [hs08l, hd08, hpl_p37, Option.isSome_none, hs08]; exact ok08)
  rcases he : addKBCRev (y3_0 :: z6 :: I.r6Hi) (r3_136.drop 6) K.k08 none none p37 with ⟨q08, p38⟩; rw [he, hs08l, hd08, Option.isSome_none, hpl_p37, hs08] at h08; dsimp (config := { etaStruct := .none }) only at h08 ⊢; clear he
  have hr39 := W4_Toom4_Square.release1_spec z6 p38
  obtain ⟨p39, he⟩ : ∃ z, release1 z6 p38 = z := ⟨_, rfl⟩; rw [he] at hr39 ⊢; clear he
  have hd07 : (r3_136.drop 2).length = 134 := by simp [hl_r3_136]
  have hpl_p39 : p39.length = a08 + 1 := by omega
  have h07 := W4_Toom4_Square.addKBCRev_stat r1_1 (r3_136.drop 2) K.k07 none none p39
    (hctx.of_count_le fun w => by
      have := htotW w; have := hI11 w; simp only [List.count_append]; have := h10.2.2 w; have := hq33.2.2 w; have := h09.2.2 w; have := ha37.2 w; have := h08.2.2 w; have := hr39.2 w
      have := W4_Toom4_Sem.count_drop_le r3_136 2 w
      simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by rw [hl_r1_1, hd07, hpl_p39, Option.isSome_none, hs07]; exact ok07)
  rcases he : addKBCRev r1_1 (r3_136.drop 2) K.k07 none none p39 with ⟨q07, p40⟩; rw [he, hl_r1_1, hd07, Option.isSome_none, hpl_p39, hs07] at h07; dsimp (config := { etaStruct := .none }) only at h07 ⊢; clear he
  have hI07 : ∀ w, I.r0Hi.count w + r4_2.count w + r1_1.count w + r2_1.count w + r3_136.count w + r5_8.count w + I.r6Hi.count w +
      (K.k01.map BankEntry.kc).count w + (K.k02.map BankEntry.kc).count w + (K.k03.map BankEntry.kc).count w +
      (K.k04.map BankEntry.kc).count w + (K.k05.map BankEntry.kc).count w + (K.k06.map BankEntry.kc).count w + p40.count w = totW w := fun w => by
    have c1 := hI11 w; have c2 := h10.2.2 w; have c3 := hq33.2.2 w; have c4 := h09.2.2 w; have c5 := ha37.2 w
    have c6 := h08.2.2 w; have c7 := hr39.2 w; have c8 := h07.2.2 w
    simp only [List.count_cons, List.count_nil] at c5 c7; linarith only [c1, c2, c3, c4, c5, c6, c7, c8]
  -- 06..01
  have hq41 := W4_Toom4_Square.grow_spec r1_1 1 p40 (by rw [h07.2.1]; exact of_decide_eq_true okc32)
  rcases he : grow r1_1 1 p40 with ⟨r1_2, p41⟩; rw [he] at hq41; dsimp (config := { etaStruct := .none }) only at hq41 ⊢; clear he
  have hl_r1_2 : r1_2.length = 132 := by omega
  have hpl_p41 : p41.length = a07 - 1 := by omega
  have h06 := W4_Toom4_Square.subKBCRev_stat r2_1 r1_2 K.k06 none none p41
    (hctx.of_count_le fun w => by have := htotW w; have := hI07 w; simp only [List.count_append]; have := hq41.2.2 w; simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_nil]; omega)
    (by rw [hl_r2_1, hl_r1_2, hpl_p41, Option.isSome_none, hs06]; exact ok06)
  rcases he : subKBCRev r2_1 r1_2 K.k06 none none p41 with ⟨q06, p42⟩; rw [he, hl_r2_1, hl_r1_2, Option.isSome_none, hpl_p41, hs06] at h06; dsimp (config := { etaStruct := .none }) only at h06 ⊢; clear he
  have hd05 : (r5_8.drop 4).length = 132 := by simp [hl_r5_8]
  have h05 := W4_Toom4_Square.subKBCRev_stat r1_2 (r5_8.drop 4) K.k05 none none p42
    (hctx.of_count_le fun w => by have := htotW w; have := hI07 w; simp only [List.count_append]; have := hq41.2.2 w; have := h06.2.2 w; have := W4_Toom4_Sem.count_drop_le r5_8 4 w; simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_nil]; omega)
    (by rw [hl_r1_2, hd05, h06.2.1, Option.isSome_none, hs05]; exact ok05)
  rcases he : subKBCRev r1_2 (r5_8.drop 4) K.k05 none none p42 with ⟨q05, p43⟩; rw [he, hl_r1_2, hd05, Option.isSome_none, h06.2.1, hs05] at h05; dsimp (config := { etaStruct := .none }) only at h05 ⊢; clear he
  have ha44 := W4_Toom4_Square.alloc1_spec p43 (by rw [h05.2.1]; exact of_decide_eq_true okc35)
  rcases he : alloc1 p43 with ⟨z7, p44⟩; rw [he] at ha44; dsimp (config := { etaStruct := .none }) only at ha44 ⊢; clear he
  have hs04l : (y3_0 :: z7 :: I.r6Hi).length = 128 := by simp [hr6_l]
  have hpl_p44 : p44.length = a05 - 1 := by omega
  have h04 := W4_Toom4_Square.subKBCRev_stat (y3_0 :: z7 :: I.r6Hi) r1_2 K.k04 none none p44
    (hctx.of_count_le fun w => by have := htotW w; have := hI07 w; simp only [List.count_append]; have := hq41.2.2 w; have := h06.2.2 w; have := h05.2.2 w; have := ha44.2 w; simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by rw [hs04l, hl_r1_2, hpl_p44, Option.isSome_none, hs04]; exact ok04)
  rcases he : subKBCRev (y3_0 :: z7 :: I.r6Hi) r1_2 K.k04 none none p44 with ⟨q04, p45⟩; rw [he, hs04l, hl_r1_2, Option.isSome_none, hpl_p44, hs04] at h04; dsimp (config := { etaStruct := .none }) only at h04 ⊢; clear he
  have hr46 := W4_Toom4_Square.release1_spec z7 p45
  obtain ⟨p46, he⟩ : ∃ z, release1 z7 p45 = z := ⟨_, rfl⟩; rw [he] at hr46 ⊢; clear he
  have ha47 := W4_Toom4_Square.alloc3_spec p46 (by rw [hr46.1, h04.2.1]; exact of_decide_eq_true okc37)
  rcases he : alloc3 p46 with ⟨w1c, z8, z9, p47⟩; rw [he] at ha47; dsimp (config := { etaStruct := .none }) only at ha47 ⊢; clear he
  have hs03l : (w1c :: z8 :: z9 :: I.r0Hi).length = 128 := by simp [hr0_l]
  have hpl_p47 : p47.length = a04 + 1 - 3 := by omega
  have h03 := W4_Toom4_Square.subKBCRev_stat (w1c :: z8 :: z9 :: I.r0Hi) r1_2 K.k03 none none p47
    (hctx.of_count_le fun w => by have := htotW w; have := hI07 w; simp only [List.count_append]; have := hq41.2.2 w; have := h06.2.2 w; have := h05.2.2 w; have := ha44.2 w; have := h04.2.2 w; have := hr46.2 w; have := ha47.2 w; simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by rw [hs03l, hl_r1_2, hpl_p47, Option.isSome_none, hs03]; exact ok03)
  rcases he : subKBCRev (w1c :: z8 :: z9 :: I.r0Hi) r1_2 K.k03 none none p47 with ⟨q03b, p48⟩; rw [he, hs03l, hl_r1_2, Option.isSome_none, hpl_p47, hs03] at h03; dsimp (config := { etaStruct := .none }) only at h03 ⊢; clear he
  have hX03 := progStat_X' (a := w1c) (hctx.mem_of_count_le fun w => by have c0 := htotW w; have c1 := hI07 w; have c2 := hq41.2.2 w; have c3 := h06.2.2 w; have c4 := h05.2.2 w; have c5 := ha44.2 w; have c6 := h04.2.2 w; have c7 := hr46.2 w; have c8 := ha47.2 w; simp only [List.count_append, List.count_cons, List.count_nil] at c0 c1 c2 c3 c4 c5 c6 c7 c8 ⊢; omega)
  have hP03 := (hX03.append h03.1).append hX03
  have hr49 := W4_Toom4_Square.release_spec [w1c, z8, z9] p48
  obtain ⟨p49, he⟩ : ∃ z, release [w1c, z8, z9] p48 = z := ⟨_, rfl⟩; rw [he] at hr49 ⊢; clear he
  set r4_0 := r4_2.headD 0
  set r4_133 := r4_2.tail
  have hr4_cons : r4_2 = r4_0 :: r4_133 := by cases r4_2 with | nil => simp at hl_r4_2 | cons a t => rfl
  have hl_r4_133 : r4_133.length = 133 := by simp [r4_133, hl_r4_2]
  have hpl_p49 : p49.length = 3 + a03 := by rw [hr49.1, h03.2.1]; rfl
  have h02 := W4_Toom4_Square.subKBCRev_stat (r3_136.drop 3) r4_133 K.k02 none none p49
    (hctx.of_count_le fun w => by
      have := htotW w; have := hI07 w; simp only [List.count_append]; have := hq41.2.2 w; have := h06.2.2 w; have := h05.2.2 w; have := ha44.2 w; have := h04.2.2 w
      have := hr46.2 w; have := ha47.2 w; have := h03.2.2 w; have := hr49.2 w
      have := W4_Toom4_Sem.count_drop_le r3_136 3 w; have := W4_Toom4_Square.count_tail_le r4_2 w
      simp only [W4_Toom4_Square.optL_none, r4_133, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by rw [hd09, hl_r4_133, hpl_p49, Option.isSome_none, hs02]; exact ok02)
  rcases he : subKBCRev (r3_136.drop 3) r4_133 K.k02 none none p49 with ⟨q02, p51⟩; rw [he, hd09, hl_r4_133, Option.isSome_none, hpl_p49, hs02] at h02; dsimp (config := { etaStruct := .none }) only at h02 ⊢; clear he
  have ha52 := W4_Toom4_Square.alloc1_spec p51 (by rw [h02.2.1]; exact of_decide_eq_true okc40)
  rcases he : alloc1 p51 with ⟨r4_2w, p52⟩; rw [he] at ha52; dsimp (config := { etaStruct := .none }) only at ha52 ⊢; clear he
  set s4 := (r4_133.drop 132).headD 0
  set r4_orig := r4_0 :: s4 :: r4_2w :: r4_133.take 132
  have hl_r4_orig : r4_orig.length = 135 := by simp [r4_orig, hl_r4_133]
  have hr4_orig_cnt : ∀ w, r4_orig.count w = r4_2.count w + [r4_2w].count w := fun w => by
    have hsp := split_top1 r4_133 132 hl_r4_133
    have h1 : r4_133.count w = (r4_133.take 132).count w + [s4].count w := by
      conv_lhs => rw [hsp]
      simp only [s4, List.count_append, List.count_cons, List.count_nil]
    have h2 : r4_2.count w = [r4_0].count w + r4_133.count w := by
      conv_lhs => rw [hr4_cons]
      simp only [List.count_cons, List.count_nil]; omega
    simp only [r4_orig, s4, List.count_cons, List.count_nil] at h1 h2 ⊢; omega
  have hq53 := W4_Toom4_Square.lshiftAlloc_spec r2_1 1 p52 (by rw [ha52.1, h02.2.1]; exact of_decide_eq_true okc41)
  rcases he : lshiftAlloc r2_1 1 p52 with ⟨r2_2, p53⟩; rw [he] at hq53; dsimp (config := { etaStruct := .none }) only at hq53 ⊢; clear he
  have hl_r2_2 : r2_2.length = 132 := by omega
  have hpl_p53 : p53.length = a02 - 1 - 1 := by omega
  have h01 := W4_Toom4_Square.rsubKBCRev_stat r1_2 r2_2 K.k01 p53
    (hctx.of_count_le fun w => by
      have := htotW w; have := hI07 w; simp only [List.count_append]; have := hq41.2.2 w; have := h06.2.2 w; have := h05.2.2 w; have := ha44.2 w; have := h04.2.2 w
      have := hr46.2 w; have := ha47.2 w; have := h03.2.2 w; have := hr49.2 w; have := h02.2.2 w; have := ha52.2 w; have := hq53.2.2 w
      simp only [List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by rw [hl_r1_2, hl_r2_2, hpl_p53, hs01]; exact ok01)
  rcases he : rsubKBCRev r1_2 r2_2 K.k01 p53 with ⟨q01, p54⟩; rw [he, hl_r1_2, hl_r2_2, hpl_p53, hs01] at h01; dsimp (config := { etaStruct := .none }) only at h01 ⊢; clear he
  have hq55 := W4_Toom4_Square.shrinkTop_spec r2_2 2 p54 (by omega)
  rcases he : shrinkTop r2_2 2 p54 with ⟨r2_3, p55⟩; rw [he] at hq55; dsimp (config := { etaStruct := .none }) only at hq55 ⊢; clear he
  dsimp only [InterpRevPostR34_Static, W4_Toom4_Square.LeafRegsLen]
  refine ⟨(((((((((((((((((((((h21.1.append h20.1).append h19.1).append h18.1).append h17.1).append h16.1).append
    hP15).append h14.1).append h13.1).append hq12s).append h12.1).append hq11s).append h11.1).append
    h10.1).append h09.1).append h08.1).append h07.1).append h06.1).append h05.1).append h04.1).append hP03).append h02.1).append h01.1,
    ⟨hr0_l, hl_r1_2, by omega, hl_r3_136, hl_r4_orig, hl_r5_8, hr6_l⟩,
    by omega, fun w => ?_⟩
  have c0 := htotW w; have c1 := hI07 w; have c2 := hq41.2.2 w; have c3 := h06.2.2 w; have c4 := h05.2.2 w
  have c5 := ha44.2 w; have c6 := h04.2.2 w; have c7 := hr46.2 w; have c8 := ha47.2 w; have c9 := h03.2.2 w
  have c10 := hr49.2 w; have c11 := h02.2.2 w; have c12 := ha52.2 w; have c13 := hq53.2.2 w; have c14 := h01.2.2 w
  have c15 := hq55.2.2 w; have c16 := hr4_orig_cnt w
  simp only [W4_Toom4_Square.leafRegsWires, List.count_append, List.count_cons, List.count_nil] at c0 c5 c7 c8 c10 c12 c16 ⊢
  linarith only [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16]

end R34StatProofs

/-! ## 2c. Cascade R34 Semantic Proofs -/

section CascadeR34Sem

attribute [local irreducible]
  alloc alloc1 alloc2 alloc3 release release1
  grow shrinkTop rshiftRelease lshiftAlloc
  addKBC addKBCRev subKBC subKBCRev rsubKBC rsubKBCRev
  addGidney subGidneyCout0T ECDSAAdd.run

private theorem perm_len_kept_r34 {ks : List BankEntry} {p1 p0 : Pool}
    (hp : List.Perm (keptWires ks ++ p1) p0) : ks.length + p1.length = p0.length := by
  have h := hp.length_eq; rw [List.length_append, keptWires, List.length_map] at h; exact h

private theorem perm_len_rev_r34 {p1 p0 : Pool} {ks : List BankEntry}
    (hp : List.Perm p1 (keptWires ks ++ p0)) : p1.length = ks.length + p0.length := by
  have h := hp.length_eq; rw [List.length_append, keptWires, List.length_map] at h; exact h

private theorem ne_of_nodup_count_r34 {L A : List Wire} {a w : Wire}
    (hnd : L.Nodup) (hle : ∀ u, A.count u + [a].count u ≤ L.count u) (hw : w ∈ A) : w ≠ a :=
  fun he => W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd hle hw (by simp [he])

private theorem regValue_slice_hi_r34 {r : List Wire} {lo hi : Nat} (hle : r.length ≤ hi) (b : BasisState) :
    regValue (W4_Toom4_Square.slice r lo hi) b = regValue r b / 2 ^ lo := by
  rw [slice_eq_drop r lo hi hle, regValue_drop_eq]

private theorem cascade_bounds_r34 {y0r y1 y2 y3 : Nat}
    (hy0r : y0r < 2 ^ 63) (hy1 : y1 < 2 ^ 64) (hy2 : y2 < 2 ^ 64) (hy3 : y3 < 2 ^ 64) :
    cv_k1 y0r y1 < 2 ^ 128 ∧ cv_k2 y0r y1 y2 < 2 ^ 130 ∧ cv_k3 y0r y1 y2 y3 < 2 ^ 130 ∧
    cv_k4 y0r y1 y2 y3 < 2 ^ 130 ∧ cv_k5 y0r y1 y2 y3 < 2 ^ 128 ∧ cv_k6 y0r y1 y2 y3 < 2 ^ 128 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, _, _, _⟩ :=
    cascade_exact hy0r hy1 hy2 hy3 (rfl : cv_r0Hi y0r = _)
      (rfl : cv_k1 y0r y1 = _) (rfl : cv_k2 y0r y1 y2 = _) (rfl : cv_k3 y0r y1 y2 y3 = _)
      (rfl : cv_k4 y0r y1 y2 y3 = _) (rfl : cv_k5 y0r y1 y2 y3 = _) (rfl : cv_k6 y0r y1 y2 y3 = _)
      rfl rfl
  exact ⟨h1, h2, h3, h4, h5, h6⟩

private theorem run_CX_spec_r34 (c t : Wire) (s : State) (m : List Bool) :
    (run [.CX c t] m s).phase = s.phase ∧
    (run [.CX c t] m s).basis t = (s.basis t ^^ s.basis c) ∧
    ∀ q, q ≠ t → (run [.CX c t] m s).basis q = s.basis q := by
  exact W4_Toom4_Sem7a.run_CX_spec c t s m

structure CascadeAvRelR34 (C : CascadeState) (avEnd : Nat) (av : CascadeAv) : Prop where
  hEnd : avEnd = av.a6
  h6   : av.a6 + C.kc6.length + 2 = av.a5
  h5   : av.a5 + C.kc5.length = av.a4 + 1
  h4   : av.a4 + C.kc4.length = av.a3
  h3   : av.a3 + C.kc3.length = av.a2
  h2   : av.a2 + C.kc2.length = av.a1
  h1_ge : 62 ≤ av.a1
  h4_pos : 1 ≤ av.a4

structure CascadeLayoutsR34 (C : CascadeState) (av : CascadeAv) : Prop where
  l2 : KbcLayout 0 130 av.a2 C.kc2
  l3 : KbcLayout 0 130 av.a3 C.kc3
  l4 : KbcLayout 0 131 (av.a4 - 1) C.kc4
  l5 : KbcLayout 0 128 av.a5 C.kc5
  l6 : KbcLayout 0 128 av.a6 C.kc6

structure CascadeKeptBitsR34 (y0r y1 y2 y3 : Nat) (C : CascadeState) (b : BasisState) : Prop where
  b1 : b C.k1 = decide (2 ^ 63 ≤ ((2 * y0r + 1) * y1) % 2 ^ 63 + cv_r0Hi y0r / 2 ^ 62)
  b2 : AddKbcKept (((2 * y0r + 1) * y1) / 2 ^ 63) (c2Of (2 * y0r + 1) y1 y2)
         (decide (2 ^ 63 ≤ ((2 * y0r + 1) * y1) % 2 ^ 63 + cv_r0Hi y0r / 2 ^ 62)) C.kc2 b
  b3 : AddKbcKept (cv_k2 y0r y1 y2 / 2 ^ 64) (c3Of (2 * y0r + 1) y1 y2 y3) false C.kc3 b
  b4 : RsubKbcKept (cv_k3 y0r y1 y2 y3 / 2 ^ 64) (ivR34_nc4_131 y1 y2 y3) C.kc4 b
  b5 : AddKbcKept (cv_k4 y0r y1 y2 y3 / 2 ^ 65) (y2 * y3) false C.kc5 b
  b6 : AddKbcKept (cv_k5 y0r y1 y2 y3 / 2 ^ 63) (c6Of y3) false C.kc6 b

theorem CascadeKeptBitsR34.congr {y0r y1 y2 y3 : Nat} {C : CascadeState} {b1 b2 : BasisState}
    (h : ∀ w ∈ cascadeExtraWires C, b2 w = b1 w) (hk : CascadeKeptBitsR34 y0r y1 y2 y3 C b1) :
    CascadeKeptBitsR34 y0r y1 y2 y3 C b2 := by
  have sub : ∀ {ks : List BankEntry}, (∀ w ∈ keptWires ks, w ∈ cascadeExtraWires C) →
      ∀ w ∈ keptWires ks, b2 w = b1 w := fun hs w hw => h w (hs w hw)
  exact ⟨
    (h C.k1 (by simp [cascadeExtraWires])).trans hk.b1,
    hk.b2.congr (sub fun w hw => by simp [cascadeExtraWires, hw]),
    hk.b3.congr (sub fun w hw => by simp [cascadeExtraWires, hw]),
    hk.b4.congr (sub fun w hw => by simp [cascadeExtraWires, hw]),
    hk.b5.congr (sub fun w hw => by simp [cascadeExtraWires, hw]),
    hk.b6.congr (sub fun w hw => by simp [cascadeExtraWires, hw])⟩

theorem toom4CascadeFwdR34_spec (y3_0 : Wire) (I : InterpRegs) (pool : Pool)
    (hnd : ([y3_0] ++ W4_Toom4_Sem7a.interpRegsWires I ++ pool).Nodup)
    (hI : InterpRegsLenR34 I) (hpoolLen : 78 ≤ pool.length)
    (y0r y1 y2 y3 : Nat) (hy0r : y0r < 2 ^ 63) (hy1 : y1 < 2 ^ 64) (hy2 : y2 < 2 ^ 64) (hy3 : y3 < 2 ^ 64)
    (s0 : State) (m : List Bool)
    (hy3_0 : (s0.basis y3_0).toNat = y3 % 2)
    (hIv : InterpValuesR34 y0r y1 y2 y3 I s0.basis)
    (hpool0 : AllZero pool s0.basis) :
    let res := toom4CascadeFwdR34 y3_0 I pool
    let c4_130 := res.2.1
    let C := res.2.2.1
    let p39 := res.2.2.2
    let out := run res.1 m s0
    c4_130.length = 130 ∧
    C.c6 = C.c6_0 :: C.c6_1 :: I.r6Hi ∧
    pool.length - 8 ≤ p39.length ∧
    List.Perm (c4_130 ++ cascadeExtraWires C ++ p39) (I.c4 ++ pool) ∧
    out.phase = s0.phase ∧
    CascadeValues y0r y1 y2 y3 { I with c4 := c4_130 } C out.basis ∧
    AllZero p39 out.basis ∧
    (∃ av : CascadeAv,
      CascadeAvRelR34 C p39.length av ∧
      CascadeLayoutsR34 C av ∧
      CascadeKeptBitsR34 y0r y1 y2 y3 C out.basis) ∧
    ∀ q, q ∉ W4_Toom4_Sem7a.interpRegsWires I ++ pool → out.basis q = s0.basis q := by
  obtain ⟨hr0_l, hc1_l, hc2_l, hc3_l, hc4_l, hc5_l, hr6_l⟩ := hI
  have hIw : ∀ w, (W4_Toom4_Sem7a.interpRegsWires I).count w =
      I.r0Hi.count w + I.c1Hi.count w + I.c2.count w + I.c3.count w +
      I.c4.count w + I.c5Hi.count w + I.r6Hi.count w := fun w => by
    simp only [W4_Toom4_Sem7a.interpRegsWires, List.count_append]
  have hsl1a_l : (W4_Toom4_Square.slice I.r0Hi 62 125).length = 63 := W4_Toom4_Square.slice_length_of_le I.r0Hi 62 125 (by omega)
  have hsl1b_l : (W4_Toom4_Square.slice I.c1Hi 0 63).length = 63 := W4_Toom4_Square.slice_length_of_le I.c1Hi 0 63 (by omega)
  have hsl2_l : (W4_Toom4_Square.slice I.c1Hi 63 128).length = 65 := W4_Toom4_Square.slice_length_of_le I.c1Hi 63 128 (by omega)
  have hsl3_l : (W4_Toom4_Square.slice I.c2 64 130).length = 66 := W4_Toom4_Square.slice_length_of_le I.c2 64 130 (by omega)
  have hsl4_l : (W4_Toom4_Square.slice I.c3 64 130).length = 66 := W4_Toom4_Square.slice_length_of_le I.c3 64 130 (by omega)
  have hsl6_l : (W4_Toom4_Square.slice I.c5Hi 63 128).length = 65 := W4_Toom4_Square.slice_length_of_le I.c5Hi 63 128 (by omega)
  unfold toom4CascadeFwdR34
  dsimp (config := { etaStruct := .none }) only
  -- Peel pool perms
  have ha1 := alloc1_perm pool (by omega)
  rcases h1a : alloc1 pool with ⟨k1, p0⟩; rw [h1a] at ha1; dsimp (config := { etaStruct := .none }) only at ha1 ⊢; clear h1a
  have ha62 := alloc_perm 62 p0 (by omega)
  rcases h1b : alloc 62 p0 with ⟨cs62, p0a⟩; rw [h1b] at ha62; dsimp (config := { etaStruct := .none }) only at ha62 ⊢; clear h1b
  have hr62 := release_perm cs62 p0a
  obtain ⟨pool1, hp1e⟩ : ∃ z, release cs62 p0a = z := ⟨_, rfl⟩; rw [hp1e] at hr62 ⊢; clear hp1e
  have hC1 : ∀ w, [k1].count w + pool1.count w = pool.count w := fun w => by
    have := ha1.2.count_eq (a := w); have := ha62.2.2.count_eq (a := w); have := hr62.2.count_eq (a := w)
    simp only [List.count_append, List.count_cons, List.count_nil] at *; omega
  have hC1a : ∀ w, [k1].count w + cs62.count w + p0a.count w = pool.count w := fun w => by
    have := ha1.2.count_eq (a := w); have := ha62.2.2.count_eq (a := w)
    simp only [List.count_append, List.count_cons, List.count_nil] at *; omega
  have hp1_l : pool1.length = pool.length - 1 := by
    have := hr62.1; have := ha62.2.1; have := ha62.1; have := ha1.1; omega
  have h2p := addKBC_pool_perm (W4_Toom4_Square.slice I.c1Hi 63 128) I.c2 (some k1) none pool1
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hC1 w; have := W4_Toom4_Square.count_slice_le I.c1Hi 63 128 w
      simp only [W4_Toom4_Sem.optL_some, W4_Toom4_Sem.optL_none, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by omega) (by omega) (le_kbcCap_of_le_two_mul (by omega))
  rcases h2 : addKBC (W4_Toom4_Square.slice I.c1Hi 63 128) I.c2 (some k1) none pool1 with ⟨p2, kc2, pool2⟩
  rw [h2] at h2p; dsimp (config := { etaStruct := .none }) only at h2p ⊢
  have hkc2_le := addKBC_kept_le_one (W4_Toom4_Square.slice I.c1Hi 63 128) I.c2 (some k1) none pool1 (by omega) (by omega) (by omega)
  rw [h2] at hkc2_le; dsimp only at hkc2_le
  have hp2_l : kc2.length + pool2.length = pool1.length := perm_len_kept_r34 h2p.2
  have hC2 : ∀ w, [k1].count w + (keptWires kc2).count w + pool2.count w = pool.count w := fun w => by
    have := hC1 w; have := h2p.2.count_eq (a := w); simp only [List.count_append] at *; omega
  have h3p := addKBC_pool_perm (W4_Toom4_Square.slice I.c2 64 130) I.c3 none none pool2
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hC2 w; have := W4_Toom4_Square.count_slice_le I.c2 64 130 w
      simp only [W4_Toom4_Sem.optL_none, List.count_append, List.count_nil] at *; omega)
    (by omega) (by omega) (le_kbcCap_of_le_two_mul (by omega))
  rcases h3 : addKBC (W4_Toom4_Square.slice I.c2 64 130) I.c3 none none pool2 with ⟨p3, kc3, pool3⟩
  rw [h3] at h3p; dsimp (config := { etaStruct := .none }) only at h3p ⊢
  have hkc3_le := addKBC_kept_le_one (W4_Toom4_Square.slice I.c2 64 130) I.c3 none none pool2 (by omega) (by omega) (by omega)
  rw [h3] at hkc3_le; dsimp only at hkc3_le
  have hp3_l : kc3.length + pool3.length = pool2.length := perm_len_kept_r34 h3p.2
  have hC3 : ∀ w, [k1].count w + (keptWires kc2).count w + (keptWires kc3).count w + pool3.count w = pool.count w := fun w => by
    have := hC2 w; have := h3p.2.count_eq (a := w); simp only [List.count_append] at *; omega
  have h4p := rsubKBC_pool_perm (W4_Toom4_Square.slice I.c3 64 130) I.c4 pool3
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hC3 w; have := W4_Toom4_Square.count_slice_le I.c3 64 130 w
      simp only [List.count_append] at *; omega)
    (by omega) (by omega) (by omega) (le_kbcCap_of_le_two_mul (by omega))
  rcases h4 : rsubKBC (W4_Toom4_Square.slice I.c3 64 130) I.c4 pool3 with ⟨p4, kc4, pool4⟩
  rw [h4] at h4p; dsimp (config := { etaStruct := .none }) only at h4p ⊢
  have hkc4_le := rsubKBC_kept_le_one (W4_Toom4_Square.slice I.c3 64 130) I.c4 pool3 (by omega) (by omega) (by omega)
  rw [h4] at hkc4_le; dsimp only at hkc4_le
  have hp4_l : kc4.length + pool4.length = pool3.length := perm_len_kept_r34 h4p.2.2
  have hsh := shrinkTop_perm I.c4 1 pool4 (by omega)
  rcases hshe : shrinkTop I.c4 1 pool4 with ⟨c4_130, pool4a⟩
  rw [hshe] at hsh; dsimp (config := { etaStruct := .none }) only at hsh ⊢
  have hc4_130_l : c4_130.length = 130 := by omega
  have hp4a_l : pool4a.length = pool4.length + 1 := by omega
  have hC4a : ∀ w, c4_130.count w + [k1].count w + (keptWires kc2).count w + (keptWires kc3).count w +
      (keptWires kc4).count w + pool4a.count w = I.c4.count w + pool.count w := fun w => by
    have := hC3 w; have := h4p.2.2.count_eq (a := w); have := hsh.2.2.count_eq (a := w)
    simp only [List.count_append] at *; omega
  have hsl5_l : (W4_Toom4_Square.slice c4_130 65 130).length = 65 := W4_Toom4_Square.slice_length_of_le c4_130 65 130 (by omega)
  have h5p := addKBC_pool_perm (W4_Toom4_Square.slice c4_130 65 130) I.c5Hi none none pool4a
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hC4a w; have := W4_Toom4_Square.count_slice_le c4_130 65 130 w
      simp only [W4_Toom4_Sem.optL_none, List.count_append, List.count_nil] at *; omega)
    (by omega) (by omega) (le_kbcCap_of_le_two_mul (by omega))
  rcases h5 : addKBC (W4_Toom4_Square.slice c4_130 65 130) I.c5Hi none none pool4a with ⟨p5, kc5, pool5⟩
  rw [h5] at h5p; dsimp (config := { etaStruct := .none }) only at h5p ⊢
  have hkc5_le := addKBC_kept_le_one (W4_Toom4_Square.slice c4_130 65 130) I.c5Hi none none pool4a (by omega) (by omega) (by omega)
  rw [h5] at hkc5_le; dsimp only at hkc5_le
  have hp5_l : kc5.length + pool5.length = pool4a.length := perm_len_kept_r34 h5p.2
  have ha6 := alloc2_perm pool5 (by omega)
  rcases h6a : alloc2 pool5 with ⟨c6_0, c6_1, pool6⟩; rw [h6a] at ha6; dsimp (config := { etaStruct := .none }) only at ha6 ⊢; clear h6a
  set c6 := c6_0 :: c6_1 :: I.r6Hi
  have hc6_l : c6.length = 128 := by simp [c6, hr6_l]
  have hCa : ∀ w, c4_130.count w + [k1].count w + (keptWires kc2).count w + (keptWires kc3).count w +
      (keptWires kc4).count w + (keptWires kc5).count w + [c6_0, c6_1].count w + pool6.count w =
      I.c4.count w + pool.count w := fun w => by
    have := hC4a w; have := h5p.2.count_eq (a := w); have := ha6.2.2.count_eq (a := w)
    simp only [List.count_append, List.count_cons, List.count_nil] at *; omega
  have h6p := addKBC_pool_perm (W4_Toom4_Square.slice I.c5Hi 63 128) c6 none none pool6
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hCa w; have := W4_Toom4_Square.count_slice_le I.c5Hi 63 128 w
      simp only [W4_Toom4_Sem.optL_none, c6, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by omega) (by omega) (le_kbcCap_of_le_two_mul (by omega))
  rcases h6 : addKBC (W4_Toom4_Square.slice I.c5Hi 63 128) c6 none none pool6 with ⟨p6, kc6, pool7⟩
  rw [h6] at h6p; dsimp (config := { etaStruct := .none }) only at h6p ⊢
  have hkc6_le := addKBC_kept_le_one (W4_Toom4_Square.slice I.c5Hi 63 128) c6 none none pool6 (by omega) (by omega) (by omega)
  rw [h6] at hkc6_le; dsimp only at hkc6_le
  have hp6_l : kc6.length + pool7.length = pool6.length := perm_len_kept_r34 h6p.2
  have hC6 : ∀ w, c4_130.count w + [k1].count w + (keptWires kc2).count w + (keptWires kc3).count w +
      (keptWires kc4).count w + (keptWires kc5).count w + (keptWires kc6).count w + [c6_0, c6_1].count w + pool7.count w =
      I.c4.count w + pool.count w := fun w => by
    have := hCa w; have := h6p.2.count_eq (a := w); simp only [List.count_append] at *; omega
  set C : CascadeState := ⟨k1, kc2, kc3, kc4, kc5, kc6, c6_0, c6_1, c6⟩
  have hPermAll : List.Perm (c4_130 ++ cascadeExtraWires C ++ pool7) (I.c4 ++ pool) :=
    W4_Toom4_Sem7a.perm_of_count_eq fun w => by
      have := hC6 w; simp only [cascadeExtraWires, C, List.count_append]; omega
  set av : CascadeAv := ⟨pool1.length, pool2.length, pool3.length, pool4.length, pool5.length, pool7.length⟩
  have havRel : CascadeAvRelR34 C pool7.length av :=
    ⟨rfl, by dsimp [av, C]; omega, by dsimp [av, C]; omega, by dsimp [av, C]; omega,
     by dsimp [av, C]; omega, by dsimp [av, C]; omega, by dsimp [av]; omega, by dsimp [av]; omega⟩
  have hLay : CascadeLayoutsR34 C av :=
    ⟨by simpa [hc2_l, av, C] using h2p.1,
     by simpa [hc3_l, av, C] using h3p.1,
     by simpa [hc4_l, av, C] using h4p.2.1,
     by simpa [hc5_l, av, C] using h5p.1,
     by simpa [hc6_l, av, C] using h6p.1⟩
  have hp7_ge : pool.length - 8 ≤ pool7.length := by omega
  -- Now trace `run`
  obtain ⟨hv_r0, hv_c1, hv_c2, hv_c3, hv_c4, hv_c4_top, hv_c5, hv_r6⟩ := hIv
  obtain ⟨hk1_lt, hk2_lt, hk3_lt, hk4_lt, hk5_lt, hk6_lt⟩ := cascade_bounds_r34 hy0r hy1 hy2 hy3
  have hm1 : (((2 * y0r + 1) * y1) % 2 ^ 63 + cv_r0Hi y0r / 2 ^ 62) % 2 ^ 63 = cv_k1 y0r y1 % 2 ^ 63 ∧
      ((2 * y0r + 1) * y1) / 2 ^ 63 + (decide (2 ^ 63 ≤ ((2 * y0r + 1) * y1) % 2 ^ 63 + cv_r0Hi y0r / 2 ^ 62)).toNat =
        cv_k1 y0r y1 / 2 ^ 63 := by
    unfold cv_k1
    have hq := Nat.div_add_mod ((2 * y0r + 1) * y1) (2 ^ 63)
    have hlt : cv_r0Hi y0r / 2 ^ 62 < 2 ^ 63 := by
      unfold cv_r0Hi
      have hsq : y0r * y0r + y0r < 2 ^ 126 := by
        have h1 : y0r + 1 ≤ 2 ^ 63 := Nat.succ_le_of_lt hy0r
        calc y0r * y0r + y0r = y0r * (y0r + 1) := by ring
          _ < 2 ^ 63 * 2 ^ 63 := Nat.mul_lt_mul_of_lt_of_le hy0r h1 (by norm_num)
          _ = 2 ^ 126 := by norm_num
      have hdiv : (y0r * y0r + y0r) / 2 < 2 ^ 125 := by omega
      omega
    by_cases hc : 2 ^ 63 ≤ ((2 * y0r + 1) * y1) % 2 ^ 63 + cv_r0Hi y0r / 2 ^ 62
    · simp only [decide_eq_true hc, Bool.toNat_true]; constructor <;> omega
    · simp only [decide_eq_false hc, Bool.toNat_false]; constructor <;> omega
  set p1 := addGidney (W4_Toom4_Square.slice I.r0Hi 62 125) (W4_Toom4_Square.slice I.c1Hi 0 63) cs62 none (some k1)
  simp only [List.append_assoc]
  obtain ⟨mA, mB, hrAB⟩ := run_append2 (p1 ++ p2 ++ p3 ++ p4) (p5 ++ [.CX y3_0 c6_0] ++ p6) m s0
  rw [show p1 ++ (p2 ++ (p3 ++ (p4 ++ (p5 ++ ([.CX y3_0 c6_0] ++ p6))))) = (p1 ++ p2 ++ p3 ++ p4) ++ (p5 ++ [.CX y3_0 c6_0] ++ p6) by simp [List.append_assoc]]
  rw [hrAB]; clear hrAB
  obtain ⟨m123, m4, hr4⟩ := run_append2 (p1 ++ p2 ++ p3) p4 mA s0; rw [hr4]; clear hr4
  obtain ⟨m12, m3, hr3⟩ := run_append2 (p1 ++ p2) p3 m123 s0; rw [hr3]; clear hr3
  obtain ⟨m1, m2, hr2⟩ := run_append2 p1 p2 m12 s0; rw [hr2]; clear hr2
  -- Step 1: addGidney
  have hcs62_0 : AllZero cs62 s0.basis := hpool0.sub cs62 fun w => by have := hC1a w; omega
  have hk1_0 : s0.basis k1 = false := hpool0.mem_of_count (by have := hC1a k1; simp at this; omega)
  have hc1_split_nd : (W4_Toom4_Square.slice I.c1Hi 0 63 ++ W4_Toom4_Square.slice I.c1Hi 63 128).Nodup := by
    have heq : W4_Toom4_Square.slice I.c1Hi 0 63 ++ W4_Toom4_Square.slice I.c1Hi 63 128 = I.c1Hi := by
      simp only [W4_Toom4_Square.slice, List.drop_zero]; rw [show 128 - 63 = (I.c1Hi.drop 63).length by simp [hc1_l], List.take_length]
      exact List.take_append_drop 63 I.c1Hi
    rw [heq]; exact nodup_of_count_le_local hnd fun w => by have := hIw w; simp only [List.count_append]; omega
  have hs0_c1_lo : regValue (W4_Toom4_Square.slice I.c1Hi 0 63) s0.basis = ((2 * y0r + 1) * y1) % 2 ^ 63 := by
    rw [regValue_slice_eq, Nat.pow_zero, Nat.div_one, Nat.sub_zero, hv_c1,
      (W4_Toom4_L2.interpL2_arith y0r y1 y2 y3 hy0r hy1 hy2 hy3).c1h]
  have hs0_c1_hi : regValue (W4_Toom4_Square.slice I.c1Hi 63 128) s0.basis = ((2 * y0r + 1) * y1) / 2 ^ 63 := by
    rw [regValue_slice_hi_r34 (by omega), hv_c1,
      (W4_Toom4_L2.interpL2_arith y0r y1 y2 y3 hy0r hy1 hy2 hy3).c1h]
  have hs0_sl1a : regValue (W4_Toom4_Square.slice I.r0Hi 62 125) s0.basis = cv_r0Hi y0r / 2 ^ 62 := by
    rw [regValue_slice_hi_r34 (by omega), hv_r0]; rfl
  have ho1 := addGidney_spec (W4_Toom4_Square.slice I.r0Hi 62 125) (W4_Toom4_Square.slice I.c1Hi 0 63) cs62 none (some k1)
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hC1a w; have := W4_Toom4_Square.count_slice_le I.r0Hi 62 125 w; have := W4_Toom4_Square.count_slice_le I.c1Hi 0 63 w
      simp only [W4_Toom4_Sem.optL_none, W4_Toom4_Sem.optL_some, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by omega) (by omega) (by rw [hsl1b_l, ha62.1]) s0 m1 hcs62_0
  obtain ⟨s1, hs1e⟩ : ∃ z, run p1 m1 s0 = z := ⟨_, rfl⟩; rw [hs1e] at ho1 ⊢; clear hs1e
  have ho1_fr : ∀ q, q ∉ W4_Toom4_Square.slice I.c1Hi 0 63 ++ [k1] → s1.basis q = s0.basis q := fun q hq =>
    ho1.2.2.2 q (by simpa [W4_Toom4_Sem.optL_none, W4_Toom4_Sem.optL_some] using hq)
  have ho1_fr_c1 : ∀ q, q ∉ I.c1Hi ++ [k1] → s1.basis q = s0.basis q := fun q hq =>
    ho1_fr q (W4_Toom4_Sem7a.not_mem_of_count_le (fun u => by have := W4_Toom4_Square.count_slice_le I.c1Hi 0 63 u; simp only [List.count_append]; omega) hq)
  have hs1_c1_lo : regValue (W4_Toom4_Square.slice I.c1Hi 0 63) s1.basis = cv_k1 y0r y1 % 2 ^ 63 := by
    rw [ho1.2.1, hsl1b_l, hs0_c1_lo, hs0_sl1a, optVal_none, Nat.add_zero]; exact hm1.1
  have hs1_c1_hi : regValue (W4_Toom4_Square.slice I.c1Hi 63 128) s1.basis = ((2 * y0r + 1) * y1) / 2 ^ 63 := by
    have hc1_eq_sp : W4_Toom4_Square.slice I.c1Hi 0 63 ++ W4_Toom4_Square.slice I.c1Hi 63 128 = I.c1Hi := by
      simp only [W4_Toom4_Square.slice, List.drop_zero]; rw [show 128 - 63 = (I.c1Hi.drop 63).length by simp [hc1_l], List.take_length]
      exact List.take_append_drop 63 I.c1Hi
    rw [regValue_congr (W4_Toom4_Square.slice I.c1Hi 63 128) _ _ (fun w hw => ho1_fr w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd
      (fun u => by
        have := hIw u; have := hC1 u
        have hsp : (W4_Toom4_Square.slice I.c1Hi 0 63).count u + (W4_Toom4_Square.slice I.c1Hi 63 128).count u = I.c1Hi.count u := by
          rw [← List.count_append, hc1_eq_sp]
        simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) hw)), hs0_c1_hi]
  have hs1_c1 : regValue I.c1Hi s1.basis = cv_k1 y0r y1 % 2 ^ 63 + 2 ^ 63 * (((2 * y0r + 1) * y1) / 2 ^ 63) := by
    rw [W4_Toom4_Sem7a.regValue_split_63 I.c1Hi hc1_l s1.basis, hs1_c1_lo, hs1_c1_hi]
  have hs1_k1 : s1.basis k1 = decide (2 ^ 63 ≤ ((2 * y0r + 1) * y1) % 2 ^ 63 + cv_r0Hi y0r / 2 ^ 62) := by
    rw [ho1.2.2.1 k1 rfl, hk1_0, Bool.false_xor, hsl1b_l, hs0_c1_lo, hs0_sl1a, optVal_none, Nat.add_zero]
  have hs1_p1_0 : AllZero pool1 s1.basis :=
    (hpool0.sub pool1 fun w => by have := hC1 w; omega).of_frame ho1_fr_c1
      (fun w hw => W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; have := hC1 u; simp only [List.count_append]; omega) hw)
  have hs1_c2 : regValue I.c2 s1.basis = c2Of (2 * y0r + 1) y1 y2 :=
    (regValue_congr I.c2 _ _ (fun w hw => ho1_fr_c1 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; have := hC1 u; simp only [List.count_append]; omega) hw))).trans hv_c2
  -- Step 2
  have ho2 := addKBC_spec (W4_Toom4_Square.slice I.c1Hi 63 128) I.c2 (some k1) none pool1
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hC1 w; have := W4_Toom4_Square.count_slice_le I.c1Hi 63 128 w
      simp only [W4_Toom4_Sem.optL_some, W4_Toom4_Sem.optL_none, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by omega) (by omega) (le_kbcCap_of_le_two_mul (by omega)) s1 m2 hs1_p1_0
  rw [h2] at ho2; dsimp only at ho2
  obtain ⟨s2, hs2e⟩ : ∃ z, run p2 m2 s1 = z := ⟨_, rfl⟩; rw [hs2e] at ho2 ⊢; clear hs2e
  have ho2_fr : ∀ q, q ∉ I.c2 ++ keptWires kc2 → s2.basis q = s1.basis q := fun q hq =>
    ho2.2.2.2.2.2.2 q (by simpa [W4_Toom4_Sem.optL_none] using hq)
  have hs2_c2 : regValue I.c2 s2.basis = cv_k2 y0r y1 y2 := by
    rw [ho2.2.1, hs1_c1_hi, hs1_c2, hc2_l, optBit_some, hs1_k1, Nat.add_assoc, hm1.2]
    exact Nat.mod_eq_of_lt hk2_lt
  have hs2_b2 : AddKbcKept (((2 * y0r + 1) * y1) / 2 ^ 63) (c2Of (2 * y0r + 1) y1 y2)
      (decide (2 ^ 63 ≤ ((2 * y0r + 1) * y1) % 2 ^ 63 + cv_r0Hi y0r / 2 ^ 62)) kc2 s2.basis := by
    simpa only [hs1_c1_hi, hs1_c2, optBit_some, hs1_k1] using ho2.2.2.2.1
  have hs2_p2_0 : AllZero pool2 s2.basis :=
    (hs1_p1_0.sub pool2 fun w => by have := hC1 w; have := hC2 w; omega).of_frame ho2_fr
      (fun w hw => W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; have := hC2 u; simp only [List.count_append]; omega) hw)
  have hs2_c3 : regValue I.c3 s2.basis = c3Of (2 * y0r + 1) y1 y2 y3 :=
    (regValue_congr I.c3 _ _ (fun w hw => (ho2_fr w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; have := hC2 u; simp only [List.count_append]; omega) hw)).trans
      (ho1_fr_c1 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; have := hC1 u; simp only [List.count_append]; omega) hw)))).trans hv_c3
  -- Step 3
  have ho3 := addKBC_spec (W4_Toom4_Square.slice I.c2 64 130) I.c3 none none pool2
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hC2 w; have := W4_Toom4_Square.count_slice_le I.c2 64 130 w
      simp only [W4_Toom4_Sem.optL_none, List.count_append, List.count_nil] at *; omega)
    (by omega) (by omega) (le_kbcCap_of_le_two_mul (by omega)) s2 m3 hs2_p2_0
  rw [h3] at ho3; dsimp only at ho3
  obtain ⟨s3, hs3e⟩ : ∃ z, run p3 m3 s2 = z := ⟨_, rfl⟩; rw [hs3e] at ho3 ⊢; clear hs3e
  have ho3_fr : ∀ q, q ∉ I.c3 ++ keptWires kc3 → s3.basis q = s2.basis q := fun q hq =>
    ho3.2.2.2.2.2.2 q (by simpa [W4_Toom4_Sem.optL_none] using hq)
  have hs2_sl3 : regValue (W4_Toom4_Square.slice I.c2 64 130) s2.basis = cv_k2 y0r y1 y2 / 2 ^ 64 := by
    rw [regValue_slice_hi_r34 (by omega), hs2_c2]
  have hs3_c3 : regValue I.c3 s3.basis = cv_k3 y0r y1 y2 y3 := by
    rw [ho3.2.1, hs2_sl3, hs2_c3, hc3_l, optBit_none, Bool.toNat_false, Nat.add_zero]
    exact Nat.mod_eq_of_lt hk3_lt
  have hs3_b3 : AddKbcKept (cv_k2 y0r y1 y2 / 2 ^ 64) (c3Of (2 * y0r + 1) y1 y2 y3) false kc3 s3.basis := by
    simpa only [hs2_sl3, hs2_c3, optBit_none] using ho3.2.2.2.1
  have hs3_p3_0 : AllZero pool3 s3.basis :=
    (hs2_p2_0.sub pool3 fun w => by have := hC2 w; have := hC3 w; omega).of_frame ho3_fr
      (fun w hw => W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; have := hC3 u; simp only [List.count_append]; omega) hw)
  have hs3_c4 : regValue I.c4 s3.basis = ivR34_nc4_131 y1 y2 y3 :=
    (regValue_congr I.c4 _ _ (fun w hw => ((ho3_fr w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; have := hC3 u; simp only [List.count_append]; omega) hw)).trans
      (ho2_fr w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; have := hC2 u; simp only [List.count_append]; omega) hw))).trans
      (ho1_fr_c1 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; have := hC1 u; simp only [List.count_append]; omega) hw)))).trans hv_c4
  -- Step 4: rsubKBC (W4_Toom4_Square.slice I.c3 64 130) I.c4 pool3
  have ho4 := rsubKBC_spec (W4_Toom4_Square.slice I.c3 64 130) I.c4 pool3
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hC3 w; have := W4_Toom4_Square.count_slice_le I.c3 64 130 w; simp only [List.count_append] at *; omega)
    (by omega) (by omega) (by omega) (le_kbcCap_of_le_two_mul (by omega)) s3 m4 hs3_p3_0
  rw [h4] at ho4; dsimp only at ho4
  obtain ⟨s4, hs4e⟩ : ∃ z, run p4 m4 s3 = z := ⟨_, rfl⟩; rw [hs4e] at ho4 ⊢; clear hs4e
  have ho4_fr : ∀ q, q ∉ I.c4 ++ keptWires kc4 → s4.basis q = s3.basis q := ho4.2.2.2.2.2.2
  have hs3_sl4 : regValue (W4_Toom4_Square.slice I.c3 64 130) s3.basis = cv_k3 y0r y1 y2 y3 / 2 ^ 64 := by
    rw [regValue_slice_hi_r34 (by omega), hs3_c3]
  have hs4_c4_131 : regValue I.c4 s4.basis = cv_k4 y0r y1 y2 y3 := by
    rw [ho4.2.1, hs3_sl4, hs3_c4, hc4_l]
    have hdef : cv_k4 y0r y1 y2 y3 = cv_k3 y0r y1 y2 y3 / 2 ^ 64 + iv_c4 y1 y2 y3 := by
      unfold cv_k4 iv_c4; exact Nat.add_comm _ _
    have hc4_lt : iv_c4 y1 y2 y3 < 2 ^ 130 := (W4_Toom4_L2.interpL2_arith y0r y1 y2 y3 hy0r hy1 hy2 hy3).l12
    unfold ivR34_nc4_131; omega
  have hs4_c4_130 : regValue c4_130 s4.basis = cv_k4 y0r y1 y2 y3 := by
    have hc4_def : c4_130 = I.c4.take 130 := by unfold shrinkTop at hshe; simp [hc4_l] at hshe; exact hshe.1.symm
    rw [hc4_def, regValue_take_eq, hs4_c4_131]; exact Nat.mod_eq_of_lt hk4_lt
  have hs4_top_0 : ∀ w ∈ (I.c4.drop 130), s4.basis w = false := by
    have hdrop_v : regValue (I.c4.drop 130) s4.basis = 0 := by
      rw [regValue_drop_eq, hs4_c4_131]; exact Nat.div_eq_of_lt hk4_lt
    exact (allZero_iff_regValue_zero (I.c4.drop 130) s4.basis).mpr hdrop_v
  have hs4_b4 : RsubKbcKept (cv_k3 y0r y1 y2 y3 / 2 ^ 64) (ivR34_nc4_131 y1 y2 y3) kc4 s4.basis := by
    simpa only [hs3_sl4, hs3_c4] using ho4.2.2.1
  have hs4_p4_0 : AllZero pool4 s4.basis :=
    (hs3_p3_0.sub pool4 fun w => by have := hC3 w; have := h4p.2.2.count_eq (a := w); simp only [List.count_append] at *; omega).of_frame ho4_fr
      (fun w hw => W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hIw u; have := hC3 u; have := h4p.2.2.count_eq (a := u); simp only [List.count_append] at *; omega) hw)
  have hs4_p4a_0 : AllZero pool4a s4.basis := fun w hw => by
    have hmem : w ∈ I.c4.drop 130 ∨ w ∈ pool4 := by
      have : pool4a = (I.c4.drop 130).reverse ++ pool4 := by unfold shrinkTop at hshe; simp [release, hc4_l] at hshe; exact hshe.2.symm
      rw [this] at hw; simpa using hw
    rcases hmem with hd | hp
    · exact hs4_top_0 w hd
    · exact hs4_p4_0 w hp
  -- Block B: p5 ++ [.CX y3_0 c6_0] ++ p6
  obtain ⟨m5, mCX, m6, hrunB⟩ := run_append3 p5 [.CX y3_0 c6_0] p6 mB s4; rw [hrunB]; clear hrunB
  have h40 : ∀ q, q ∉ I.c1Hi ++ I.c2 ++ I.c3 ++ I.c4 ++ [k1] ++ keptWires kc2 ++ keptWires kc3 ++ keptWires kc4 →
      s4.basis q = s0.basis q := fun q hq => by
    rw [ho4_fr q (W4_Toom4_Sem7a.not_mem_of_count_le (fun u => by simp only [List.count_append]; omega) hq),
      ho3_fr q (W4_Toom4_Sem7a.not_mem_of_count_le (fun u => by simp only [List.count_append]; omega) hq),
      ho2_fr q (W4_Toom4_Sem7a.not_mem_of_count_le (fun u => by simp only [List.count_append]; omega) hq),
      ho1_fr_c1 q (W4_Toom4_Sem7a.not_mem_of_count_le (fun u => by simp only [List.count_append]; omega) hq)]
  have hC4_tot : ∀ w, [k1].count w + (keptWires kc2).count w + (keptWires kc3).count w +
      (keptWires kc4).count w + pool4.count w = pool.count w := fun w => by
    have := hC3 w; have := h4p.2.2.count_eq (a := w); simp only [List.count_append] at *; omega
  have hs4_c5 : regValue I.c5Hi s4.basis = y2 * y3 :=
    (regValue_congr I.c5Hi _ _ (fun w hw => h40 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; have := hC4_tot u; simp only [List.count_append]; omega) hw))).trans
      (hv_c5.trans (W4_Toom4_L2.interpL2_arith y0r y1 y2 y3 hy0r hy1 hy2 hy3).c5h)
  -- Step 5
  have ho5 := addKBC_spec (W4_Toom4_Square.slice c4_130 65 130) I.c5Hi none none pool4a
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hC4a w; have := W4_Toom4_Square.count_slice_le c4_130 65 130 w
      simp only [W4_Toom4_Sem.optL_none, List.count_append, List.count_nil] at *; omega)
    (by omega) (by omega) (le_kbcCap_of_le_two_mul (by omega)) s4 m5 hs4_p4a_0
  rw [h5] at ho5; dsimp only at ho5
  obtain ⟨s5, hs5e⟩ : ∃ z, run p5 m5 s4 = z := ⟨_, rfl⟩; rw [hs5e] at ho5 ⊢; clear hs5e
  have ho5_fr : ∀ q, q ∉ I.c5Hi ++ keptWires kc5 → s5.basis q = s4.basis q := fun q hq =>
    ho5.2.2.2.2.2.2 q (by simpa [W4_Toom4_Sem.optL_none] using hq)
  have hs4_sl5 : regValue (W4_Toom4_Square.slice c4_130 65 130) s4.basis = cv_k4 y0r y1 y2 y3 / 2 ^ 65 := by
    rw [regValue_slice_hi_r34 (by omega), hs4_c4_130]
  have hs5_c5 : regValue I.c5Hi s5.basis = cv_k5 y0r y1 y2 y3 := by
    rw [ho5.2.1, hs4_sl5, hs4_c5, hc5_l, optBit_none, Bool.toNat_false, Nat.add_zero]
    exact Nat.mod_eq_of_lt hk5_lt
  have hs5_b5 : AddKbcKept (cv_k4 y0r y1 y2 y3 / 2 ^ 65) (y2 * y3) false kc5 s5.basis := by
    simpa only [hs4_sl5, hs4_c5, optBit_none] using ho5.2.2.2.1
  have hs5_p5_0 : AllZero pool5 s5.basis :=
    (hs4_p4a_0.sub pool5 fun w => by have := h5p.2.count_eq (a := w); simp only [List.count_append] at *; omega).of_frame ho5_fr
      (fun w hw => W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hIw u; have := hC4a u; have := h5p.2.count_eq (a := u); simp only [List.count_append] at *; omega) hw)
  have hs5_c6_0 : s5.basis c6_0 = false := hs5_p5_0.mem_of_count (by have := ha6.2.2.count_eq (a := c6_0); simp at this; omega)
  have hs5_c6_1 : s5.basis c6_1 = false := hs5_p5_0.mem_of_count (by have := ha6.2.2.count_eq (a := c6_1); simp only [List.count_cons, List.count_nil, beq_self_eq_true, ↓reduceIte] at this; omega)
  have hs5_p6_0 : AllZero pool6 s5.basis := hs5_p5_0.sub pool6 fun w => by have := ha6.2.2.count_eq (a := w); simp only [List.count_cons] at this; omega
  have hs5_y3_0 : (s5.basis y3_0).toNat = y3 % 2 := by
    rw [ho5_fr y3_0 (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; have := hCa u; simp only [List.count_append]; omega) (by simp : y3_0 ∈ [y3_0])),
      h40 y3_0 (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; have := hC4_tot u; simp only [List.count_append]; omega) (by simp : y3_0 ∈ [y3_0])), hy3_0]
  have hs5_r6 : regValue I.r6Hi s5.basis = (y3 * y3) / 4 :=
    (regValue_congr I.r6Hi _ _ (fun w hw => (ho5_fr w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; have := hCa u; simp only [List.count_append]; omega) hw)).trans
      (h40 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; have := hC4_tot u; simp only [List.count_append]; omega) hw)))).trans hv_r6
  -- Step CX + Step 6
  have hcx := run_CX_spec_r34 y3_0 c6_0 s5 mCX
  obtain ⟨s5b, hs5be⟩ : ∃ z, run [.CX y3_0 c6_0] mCX s5 = z := ⟨_, rfl⟩; rw [hs5be] at hcx ⊢; clear hs5be
  have hc6_ne : c6_1 ≠ c6_0 := by
    have hnd2 : [c6_0, c6_1].Nodup := nodup_of_count_le_local hnd fun u => by have := hIw u; have := hCa u; simp only [List.count_append]; omega
    rw [List.nodup_cons] at hnd2; intro he; exact hnd2.1 (by simp [he])
  have hs5b_c6_0 : (s5b.basis c6_0).toNat = y3 % 2 := by rw [hcx.2.1, hs5_c6_0, Bool.false_xor, hs5_y3_0]
  have hs5b_c6_1 : s5b.basis c6_1 = false := by rw [hcx.2.2 c6_1 hc6_ne, hs5_c6_1]
  have hs5b_r6 : regValue I.r6Hi s5b.basis = (y3 * y3) / 4 :=
    (regValue_congr I.r6Hi _ _ (fun w hw => hcx.2.2 w (ne_of_nodup_count_r34 hnd (fun u => by have := hIw u; have := hCa u; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) hw))).trans hs5_r6
  have hs5b_c6 : regValue c6 s5b.basis = c6Of y3 := regValue_r6_full hy3 hs5b_c6_0 hs5b_c6_1 hs5b_r6
  have hs5b_p6_0 : AllZero pool6 s5b.basis := fun w hw => by
    rw [hcx.2.2 w (ne_of_nodup_count_r34 hnd (fun u => by have := hIw u; have := hCa u; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) hw)]; exact hs5_p6_0 w hw
  have hs5b_c5 : regValue I.c5Hi s5b.basis = cv_k5 y0r y1 y2 y3 :=
    (regValue_congr I.c5Hi _ _ (fun w hw => hcx.2.2 w (ne_of_nodup_count_r34 hnd (fun u => by have := hIw u; have := hCa u; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) hw))).trans hs5_c5
  have ho6 := addKBC_spec (W4_Toom4_Square.slice I.c5Hi 63 128) c6 none none pool6
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hCa w; have := W4_Toom4_Square.count_slice_le I.c5Hi 63 128 w
      simp only [W4_Toom4_Sem.optL_none, c6, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by omega) (by omega) (le_kbcCap_of_le_two_mul (by omega)) s5b m6 hs5b_p6_0
  rw [h6] at ho6; dsimp only at ho6
  obtain ⟨s6, hs6e⟩ : ∃ z, run p6 m6 s5b = z := ⟨_, rfl⟩; rw [hs6e] at ho6 ⊢; clear hs6e
  have ho6_fr : ∀ q, q ∉ c6 ++ keptWires kc6 → s6.basis q = s5b.basis q := fun q hq =>
    ho6.2.2.2.2.2.2 q (by simpa [W4_Toom4_Sem.optL_none] using hq)
  have hs5b_sl6 : regValue (W4_Toom4_Square.slice I.c5Hi 63 128) s5b.basis = cv_k5 y0r y1 y2 y3 / 2 ^ 63 := by
    rw [regValue_slice_hi_r34 (by omega), hs5b_c5]
  have hs6_c6 : regValue c6 s6.basis = cv_k6 y0r y1 y2 y3 := by
    rw [ho6.2.1, hs5b_sl6, hs5b_c6, hc6_l, optBit_none, Bool.toNat_false, Nat.add_zero]
    exact Nat.mod_eq_of_lt hk6_lt
  have hs6_b6 : AddKbcKept (cv_k5 y0r y1 y2 y3 / 2 ^ 63) (c6Of y3) false kc6 s6.basis := by
    simpa only [hs5b_sl6, hs5b_c6, optBit_none] using ho6.2.2.2.1
  have hs6_p7_0 : AllZero pool7 s6.basis :=
    (hs5b_p6_0.sub pool7 fun w => by have := h6p.2.count_eq (a := w); simp only [List.count_append] at *; omega).of_frame ho6_fr
      (fun w hw => W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; have := hC6 u; simp only [c6, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)
  -- Frame helpers
  have h65 : ∀ q, q ∉ c6 ++ keptWires kc6 → s6.basis q = s5.basis q := fun q hq =>
    (ho6_fr q hq).trans (hcx.2.2 q (fun he => hq (by simp [c6, he])))
  have h64 : ∀ q, q ∉ I.c5Hi ++ c6 ++ keptWires kc5 ++ keptWires kc6 → s6.basis q = s4.basis q := fun q hq =>
    (h65 q (W4_Toom4_Sem7a.not_mem_of_count_le (fun u => by simp only [List.count_append]; omega) hq)).trans
    (ho5_fr q (W4_Toom4_Sem7a.not_mem_of_count_le (fun u => by simp only [List.count_append]; omega) hq))
  have h63 : ∀ q, q ∉ I.c4 → q ∉ I.c5Hi ++ c6 ++ keptWires kc4 ++ keptWires kc5 ++ keptWires kc6 → s6.basis q = s3.basis q := fun q hqc4 hq =>
    (h64 q (W4_Toom4_Sem7a.not_mem_of_count_le (fun u => by simp only [List.count_append]; omega) hq)).trans
    (ho4_fr q (by simp only [List.mem_append, not_or]; exact ⟨hqc4, fun hm => hq (by simp [hm])⟩))
  have h62 : ∀ q, q ∉ I.c4 → q ∉ I.c3 ++ I.c5Hi ++ c6 ++ keptWires kc3 ++ keptWires kc4 ++ keptWires kc5 ++ keptWires kc6 → s6.basis q = s2.basis q := fun q hqc4 hq =>
    (h63 q hqc4 (W4_Toom4_Sem7a.not_mem_of_count_le (fun u => by simp only [List.count_append]; omega) hq)).trans
    (ho3_fr q (W4_Toom4_Sem7a.not_mem_of_count_le (fun u => by simp only [List.count_append]; omega) hq))
  have h61 : ∀ q, q ∉ I.c4 → q ∉ I.c2 ++ I.c3 ++ I.c5Hi ++ c6 ++ keptWires kc2 ++ keptWires kc3 ++ keptWires kc4 ++ keptWires kc5 ++ keptWires kc6 → s6.basis q = s1.basis q := fun q hqc4 hq =>
    (h62 q hqc4 (W4_Toom4_Sem7a.not_mem_of_count_le (fun u => by simp only [List.count_append]; omega) hq)).trans
    (ho2_fr q (W4_Toom4_Sem7a.not_mem_of_count_le (fun u => by simp only [List.count_append]; omega) hq))
  have hfr_all : ∀ q, q ∉ W4_Toom4_Sem7a.interpRegsWires I ++ pool → s6.basis q = s0.basis q := fun q hq =>
    (h64 q (W4_Toom4_Sem7a.not_mem_of_count_le (fun u => by have := hIw u; have := hC6 u; simp only [c6, List.count_append, List.count_cons, List.count_nil] at *; omega) hq)).trans
    (h40 q (W4_Toom4_Sem7a.not_mem_of_count_le (fun u => by have := hIw u; have := hC4_tot u; simp only [List.count_append]; omega) hq))
  refine ⟨hc4_130_l, trivial, hp7_ge, (by simpa only [List.append_assoc] using hPermAll),
    by rw [ho6.1, hcx.1, ho5.1, ho4.1, ho3.1, ho2.1, ho1.1], ?_, hs6_p7_0, ⟨av, havRel, hLay, ?_⟩, hfr_all⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hs6_c6⟩
    · exact (regValue_congr I.r0Hi _ _ (fun w hw => h61 w
        (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; simp only [List.count_append]; omega) hw)
        (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; have := hC6 u; simp only [c6, List.count_append, List.count_cons, List.count_nil] at *; omega) hw))).trans
        ((regValue_congr I.r0Hi _ _ (fun w hw => ho1_fr_c1 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; have := hC1 u; simp only [List.count_append]; omega) hw))).trans hv_r0)
    · exact (regValue_congr I.c1Hi _ _ (fun w hw => h61 w
        (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; simp only [List.count_append]; omega) hw)
        (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; have := hC6 u; simp only [c6, List.count_append, List.count_cons, List.count_nil] at *; omega) hw))).trans hs1_c1
    · exact (regValue_congr I.c2 _ _ (fun w hw => h62 w
        (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; simp only [List.count_append]; omega) hw)
        (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; have := hC6 u; simp only [c6, List.count_append, List.count_cons, List.count_nil] at *; omega) hw))).trans hs2_c2
    · exact (regValue_congr I.c3 _ _ (fun w hw => h63 w
        (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; simp only [List.count_append]; omega) hw)
        (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; have := hC6 u; simp only [c6, List.count_append, List.count_cons, List.count_nil] at *; omega) hw))).trans hs3_c3
    · exact (regValue_congr c4_130 _ _ (fun w hw => h64 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; have := hC6 u; have := hsh.2.2.count_eq (a := u); simp only [c6, List.count_append, List.count_cons, List.count_nil] at *; omega) hw))).trans hs4_c4_130
    · exact (regValue_congr I.c5Hi _ _ (fun w hw => h65 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; have := hC6 u; simp only [c6, List.count_append, List.count_cons, List.count_nil] at *; omega) hw))).trans hs5_c5
  · exact ⟨
      (h61 k1
        (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; have := hC4_tot u; simp only [List.count_append]; omega) (by simp : k1 ∈ [k1]))
        (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; have := hC6 u; simp only [c6, List.count_append, List.count_cons, List.count_nil] at *; omega) (by simp : k1 ∈ [k1]))).trans hs1_k1,
      hs2_b2.congr (fun w hw => h62 w
        (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; have := hC4_tot u; simp only [C, List.count_append]; omega) hw)
        (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; have := hC6 u; simp only [C, c6, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)),
      hs3_b3.congr (fun w hw => h63 w
        (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; have := hC4_tot u; simp only [C, List.count_append]; omega) hw)
        (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; have := hC6 u; simp only [C, c6, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)),
      hs4_b4.congr (fun w hw => h64 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; have := hC6 u; simp only [C, c6, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)),
      hs5_b5.congr (fun w hw => h65 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; have := hC6 u; simp only [C, c6, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)),
      hs6_b6⟩

theorem toom4CascadeRevR34_spec (y3_0 : Wire) (I : InterpRegs) (c4_130 : List Wire)
    (C : CascadeState) (pool : Pool)
    (hnd : ([y3_0] ++ W4_Toom4_Sem7a.interpRegsWires { I with c4 := c4_130 } ++ cascadeExtraWires C ++ pool).Nodup)
    (hI : W4_Toom4_Sem7a.InterpRegsLen { I with c4 := c4_130 })
    (hc6_eq : C.c6 = C.c6_0 :: C.c6_1 :: I.r6Hi)
    (av : CascadeAv) (havRel : CascadeAvRelR34 C pool.length av) (hLay : CascadeLayoutsR34 C av)
    (y0r y1 y2 y3 : Nat) (hy0r : y0r < 2 ^ 63) (hy1 : y1 < 2 ^ 64) (hy2 : y2 < 2 ^ 64) (hy3 : y3 < 2 ^ 64)
    (s0 : State) (m : List Bool)
    (hy3_0 : (s0.basis y3_0).toNat = y3 % 2)
    (hCv : CascadeValues y0r y1 y2 y3 { I with c4 := c4_130 } C s0.basis)
    (hKb : CascadeKeptBitsR34 y0r y1 y2 y3 C s0.basis)
    (hpool0 : AllZero pool s0.basis) :
    let res := toom4CascadeRevR34 y3_0 I c4_130 C pool
    let c4_131 := res.2.1
    let p43 := res.2.2
    let out := run res.1 m s0
    c4_131.length = 131 ∧
    List.Perm (c4_131 ++ p43) (c4_130 ++ cascadeExtraWires C ++ pool) ∧
    out.phase = s0.phase ∧
    InterpValuesR34 y0r y1 y2 y3 { I with c4 := c4_131 } out.basis ∧
    AllZero p43 out.basis ∧
    ∀ q, q ∉ W4_Toom4_Sem7a.interpRegsWires { I with c4 := c4_130 } ++ cascadeExtraWires C ++ pool → out.basis q = s0.basis q := by
  obtain ⟨hr0_l, hc1_l, hc2_l, hc3_l, hc4_l, hc5_l, hr6_l⟩ := hI
  dsimp only at hr0_l hc1_l hc2_l hc3_l hc4_l hc5_l hr6_l
  have hc6_l : C.c6.length = 128 := by rw [hc6_eq]; simp [hr6_l]
  have hIw : ∀ w, (W4_Toom4_Sem7a.interpRegsWires { I with c4 := c4_130 }).count w =
      I.r0Hi.count w + I.c1Hi.count w + I.c2.count w + I.c3.count w + c4_130.count w + I.c5Hi.count w + I.r6Hi.count w := fun w => by
    simp only [W4_Toom4_Sem7a.interpRegsWires, List.count_append]
  have hCw : ∀ w, (cascadeExtraWires C).count w =
      [C.c6_0, C.c6_1].count w + [C.k1].count w + (keptWires C.kc2).count w +
      (keptWires C.kc3).count w + (keptWires C.kc4).count w + (keptWires C.kc5).count w +
      (keptWires C.kc6).count w := fun w => by
    simp only [cascadeExtraWires, List.count_append]
  have hsl1a_l : (W4_Toom4_Square.slice I.r0Hi 62 125).length = 63 := W4_Toom4_Square.slice_length_of_le I.r0Hi 62 125 (by omega)
  have hsl1b_l : (W4_Toom4_Square.slice I.c1Hi 0 63).length = 63 := W4_Toom4_Square.slice_length_of_le I.c1Hi 0 63 (by omega)
  have hsl2_l : (W4_Toom4_Square.slice I.c1Hi 63 128).length = 65 := W4_Toom4_Square.slice_length_of_le I.c1Hi 63 128 (by omega)
  have hsl3_l : (W4_Toom4_Square.slice I.c2 64 130).length = 66 := W4_Toom4_Square.slice_length_of_le I.c2 64 130 (by omega)
  have hsl4_l : (W4_Toom4_Square.slice I.c3 64 130).length = 66 := W4_Toom4_Square.slice_length_of_le I.c3 64 130 (by omega)
  have hsl5_l : (W4_Toom4_Square.slice c4_130 65 130).length = 65 := W4_Toom4_Square.slice_length_of_le c4_130 65 130 (by omega)
  have hsl6_l : (W4_Toom4_Square.slice I.c5Hi 63 128).length = 65 := W4_Toom4_Square.slice_length_of_le I.c5Hi 63 128 (by omega)
  have hp0_l : pool.length = av.a6 := havRel.hEnd
  unfold toom4CascadeRevR34
  dsimp (config := { etaStruct := .none }) only
  -- Peel pool perms
  have h6p := addKBCRev_pool_perm (W4_Toom4_Square.slice I.c5Hi 63 128) C.c6 C.kc6 none none pool
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hCw w; have := W4_Toom4_Square.count_slice_le I.c5Hi 63 128 w
      simp only [W4_Toom4_Sem.optL_none, hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by omega) (by omega) av.a6 (by rw [hc6_l]; exact hLay.l6) (by omega)
  rcases h6 : addKBCRev (W4_Toom4_Square.slice I.c5Hi 63 128) C.c6 C.kc6 none none pool with ⟨p6, pool1⟩
  rw [h6] at h6p; dsimp (config := { etaStruct := .none }) only at h6p ⊢
  have hp1_l : pool1.length = C.kc6.length + av.a6 := by have := perm_len_rev_r34 h6p; omega
  have hrp := release_perm [C.c6_0, C.c6_1] pool1
  obtain ⟨pool2, hr⟩ : ∃ z, release [C.c6_0, C.c6_1] pool1 = z := ⟨_, rfl⟩; rw [hr] at hrp ⊢
  have hp2_l : pool2.length = av.a5 := by have := hrp.1; have := havRel.h6; simp at *; omega
  have hR6 : ∀ w, pool2.count w = [C.c6_0, C.c6_1].count w + (keptWires C.kc6).count w + pool.count w := fun w => by
    have := h6p.count_eq (a := w); have := hrp.2.count_eq (a := w); simp only [List.count_append] at *; omega
  have h5p := addKBCRev_pool_perm (W4_Toom4_Square.slice c4_130 65 130) I.c5Hi C.kc5 none none pool2
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hCw w; have := hR6 w; have := W4_Toom4_Square.count_slice_le c4_130 65 130 w
      simp only [W4_Toom4_Sem.optL_none, List.count_append, List.count_nil] at *; omega)
    (by omega) (by omega) av.a5 (by rw [hc5_l]; exact hLay.l5) (by omega)
  rcases h5 : addKBCRev (W4_Toom4_Square.slice c4_130 65 130) I.c5Hi C.kc5 none none pool2 with ⟨p5, pool3⟩
  rw [h5] at h5p; dsimp (config := { etaStruct := .none }) only at h5p ⊢
  have hp3_l : pool3.length = av.a4 + 1 := by have := perm_len_rev_r34 h5p; have := havRel.h5; omega
  have hR5 : ∀ w, pool3.count w = [C.c6_0, C.c6_1].count w + (keptWires C.kc5).count w + (keptWires C.kc6).count w + pool.count w := fun w => by
    have := hR6 w; have := h5p.count_eq (a := w); simp only [List.count_append] at *; omega
  have hgp := grow_perm c4_130 1 pool3 (by omega)
  rcases hg : grow c4_130 1 pool3 with ⟨c4_131, pool3a⟩
  rw [hg] at hgp; dsimp (config := { etaStruct := .none }) only at hgp ⊢
  have hc4_131_l : c4_131.length = 131 := by omega
  have hp3a_l : pool3a.length = av.a4 := by omega
  have hR5a : ∀ w, c4_131.count w + pool3a.count w = c4_130.count w + [C.c6_0, C.c6_1].count w +
      (keptWires C.kc5).count w + (keptWires C.kc6).count w + pool.count w := fun w => by
    have := hR5 w; have := hgp.2.2.count_eq (a := w); simp only [List.count_append] at *; omega
  have h4p := rsubKBCRev_pool_perm (W4_Toom4_Square.slice I.c3 64 130) c4_131 C.kc4 pool3a
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hCw w; have := hR5a w; have := W4_Toom4_Square.count_slice_le I.c3 64 130 w
      simp only [List.count_append] at *; omega)
    (by omega) (by omega) (av.a4 - 1) (by rw [hc4_131_l]; exact hLay.l4) (by have := havRel.h4_pos; omega)
  rcases h4 : rsubKBCRev (W4_Toom4_Square.slice I.c3 64 130) c4_131 C.kc4 pool3a with ⟨p4, pool4⟩
  rw [h4] at h4p; dsimp (config := { etaStruct := .none }) only at h4p ⊢
  have hp4_l : pool4.length = av.a3 := by have := perm_len_rev_r34 h4p; have := havRel.h4; omega
  have hR4 : ∀ w, c4_131.count w + pool4.count w = c4_130.count w + [C.c6_0, C.c6_1].count w +
      (keptWires C.kc4).count w + (keptWires C.kc5).count w + (keptWires C.kc6).count w + pool.count w := fun w => by
    have := hR5a w; have := h4p.count_eq (a := w); simp only [List.count_append] at *; omega
  have h3p := addKBCRev_pool_perm (W4_Toom4_Square.slice I.c2 64 130) I.c3 C.kc3 none none pool4
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hCw w; have := hR4 w; have := W4_Toom4_Square.count_slice_le I.c2 64 130 w
      simp only [W4_Toom4_Sem.optL_none, List.count_append, List.count_nil] at *; omega)
    (by omega) (by omega) av.a3 (by rw [hc3_l]; exact hLay.l3) (by omega)
  rcases h3 : addKBCRev (W4_Toom4_Square.slice I.c2 64 130) I.c3 C.kc3 none none pool4 with ⟨p3, pool5⟩
  rw [h3] at h3p; dsimp (config := { etaStruct := .none }) only at h3p ⊢
  have hp5_l : pool5.length = av.a2 := by have := perm_len_rev_r34 h3p; have := havRel.h3; omega
  have hR3 : ∀ w, c4_131.count w + pool5.count w = c4_130.count w + [C.c6_0, C.c6_1].count w +
      (keptWires C.kc3).count w + (keptWires C.kc4).count w + (keptWires C.kc5).count w +
      (keptWires C.kc6).count w + pool.count w := fun w => by
    have := hR4 w; have := h3p.count_eq (a := w); simp only [List.count_append] at *; omega
  have h2p := addKBCRev_pool_perm (W4_Toom4_Square.slice I.c1Hi 63 128) I.c2 C.kc2 (some C.k1) none pool5
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hCw w; have := hR3 w; have := W4_Toom4_Square.count_slice_le I.c1Hi 63 128 w
      simp only [W4_Toom4_Sem.optL_some, W4_Toom4_Sem.optL_none, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by omega) (by omega) av.a2 (by rw [hc2_l]; exact hLay.l2) (by omega)
  rcases h2 : addKBCRev (W4_Toom4_Square.slice I.c1Hi 63 128) I.c2 C.kc2 (some C.k1) none pool5 with ⟨p2, pool6⟩
  rw [h2] at h2p; dsimp (config := { etaStruct := .none }) only at h2p ⊢
  have hp6_l : pool6.length = av.a1 := by have := perm_len_rev_r34 h2p; have := havRel.h2; omega
  have hR2 : ∀ w, c4_131.count w + pool6.count w = c4_130.count w + [C.c6_0, C.c6_1].count w +
      (keptWires C.kc2).count w + (keptWires C.kc3).count w + (keptWires C.kc4).count w +
      (keptWires C.kc5).count w + (keptWires C.kc6).count w + pool.count w := fun w => by
    have := hR3 w; have := h2p.count_eq (a := w); simp only [List.count_append] at *; omega
  have ha62 := alloc_perm 62 pool6 (by have := havRel.h1_ge; omega)
  rcases h1a : alloc 62 pool6 with ⟨cs62, pool6a⟩; rw [h1a] at ha62; dsimp (config := { etaStruct := .none }) only at ha62 ⊢; clear h1a
  have hrel62 := release_perm cs62 pool6a
  have hrelk1 := release1_perm C.k1 (release cs62 pool6a)
  have hPermAll : List.Perm (c4_131 ++ release1 C.k1 (release cs62 pool6a)) (c4_130 ++ cascadeExtraWires C ++ pool) :=
    W4_Toom4_Sem7a.perm_of_count_eq fun w => by
      have := hR2 w; have := ha62.2.2.count_eq (a := w); have := hrel62.2.count_eq (a := w)
      have := hrelk1.2.count_eq (a := w); have := hCw w
      simp only [List.count_append, List.count_cons, List.count_nil] at *; omega
  -- Now trace `run`
  obtain ⟨hv_r0, hv_c1, hv_c2, hv_c3, hv_c4, hv_c5, hv_c6⟩ := hCv
  obtain ⟨hk1_lt, hk2_lt, hk3_lt, hk4_lt, hk5_lt, hk6_lt⟩ := cascade_bounds_r34 hy0r hy1 hy2 hy3
  have hm1 : (((2 * y0r + 1) * y1) % 2 ^ 63 + cv_r0Hi y0r / 2 ^ 62) % 2 ^ 63 = cv_k1 y0r y1 % 2 ^ 63 ∧
      ((2 * y0r + 1) * y1) / 2 ^ 63 + (decide (2 ^ 63 ≤ ((2 * y0r + 1) * y1) % 2 ^ 63 + cv_r0Hi y0r / 2 ^ 62)).toNat =
        cv_k1 y0r y1 / 2 ^ 63 := by
    unfold cv_k1
    have hq := Nat.div_add_mod ((2 * y0r + 1) * y1) (2 ^ 63)
    have hlt : cv_r0Hi y0r / 2 ^ 62 < 2 ^ 63 := by
      unfold cv_r0Hi
      have hsq : y0r * y0r + y0r < 2 ^ 126 := by
        have h1 : y0r + 1 ≤ 2 ^ 63 := Nat.succ_le_of_lt hy0r
        calc y0r * y0r + y0r = y0r * (y0r + 1) := by ring
          _ < 2 ^ 63 * 2 ^ 63 := Nat.mul_lt_mul_of_lt_of_le hy0r h1 (by norm_num)
          _ = 2 ^ 126 := by norm_num
      have hdiv : (y0r * y0r + y0r) / 2 < 2 ^ 125 := by omega
      omega
    by_cases hc : 2 ^ 63 ≤ ((2 * y0r + 1) * y1) % 2 ^ 63 + cv_r0Hi y0r / 2 ^ 62
    · simp only [decide_eq_true hc, Bool.toNat_true]; constructor <;> omega
    · simp only [decide_eq_false hc, Bool.toNat_false]; constructor <;> omega
  simp only [List.append_assoc]
  obtain ⟨mA, mB, hrAB⟩ := run_append2 (p6 ++ [.CX y3_0 C.c6_0] ++ p5 ++ p4) (p3 ++ p2 ++ subGidneyCout0T (W4_Toom4_Square.slice I.r0Hi 62 125) (W4_Toom4_Square.slice I.c1Hi 0 63) cs62 none C.k1) m s0
  rw [show p6 ++ ([.CX y3_0 C.c6_0] ++ (p5 ++ (p4 ++ (p3 ++ (p2 ++ subGidneyCout0T (W4_Toom4_Square.slice I.r0Hi 62 125) (W4_Toom4_Square.slice I.c1Hi 0 63) cs62 none C.k1))))) =
      (p6 ++ [.CX y3_0 C.c6_0] ++ p5 ++ p4) ++ (p3 ++ p2 ++ subGidneyCout0T (W4_Toom4_Square.slice I.r0Hi 62 125) (W4_Toom4_Square.slice I.c1Hi 0 63) cs62 none C.k1) by simp [List.append_assoc]]
  rw [hrAB]; clear hrAB
  obtain ⟨m6CX5, m4, hr4⟩ := run_append2 (p6 ++ [.CX y3_0 C.c6_0] ++ p5) p4 mA s0; rw [hr4]; clear hr4
  obtain ⟨m6, mCX, m5, hr5⟩ := run_append3 p6 [.CX y3_0 C.c6_0] p5 m6CX5 s0; rw [hr5]; clear hr5
  obtain ⟨m3, m2, m1, hr1⟩ := run_append3 p3 p2 (subGidneyCout0T (W4_Toom4_Square.slice I.r0Hi 62 125) (W4_Toom4_Square.slice I.c1Hi 0 63) cs62 none C.k1) mB (run p4 m4 (run p5 m5 (run [.CX y3_0 C.c6_0] mCX (run p6 m6 s0)))); rw [hr1]; clear hr1
  -- Step 6 rev
  have ho6 := addKBCRev_spec (W4_Toom4_Square.slice I.c5Hi 63 128) C.c6 C.kc6 none none pool
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hCw w; have := W4_Toom4_Square.count_slice_le I.c5Hi 63 128 w
      simp only [W4_Toom4_Sem.optL_none, hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by omega) (by omega) av.a6 (by rw [hc6_l]; exact hLay.l6) (by omega)
    (cv_k5 y0r y1 y2 y3 / 2 ^ 63) (c6Of y3) false (by rw [hc6_l]; exact (leaf_r6_props y3 hy3).1)
    s0 m6 hpool0 (by rw [regValue_slice_hi_r34 (by omega), hv_c5])
    (by rw [hc6_l, Bool.toNat_false, Nat.add_zero, hv_c6]
        exact (Nat.mod_eq_of_lt hk6_lt).symm)
    rfl hKb.b6
  rw [h6] at ho6; dsimp only at ho6
  obtain ⟨s1, hs1e⟩ : ∃ z, run p6 m6 s0 = z := ⟨_, rfl⟩; rw [hs1e] at ho6 ⊢; clear hs1e
  have ho6_fr : ∀ q, q ∉ C.c6 ++ keptWires C.kc6 → s1.basis q = s0.basis q := fun q hq =>
    ho6.2.2.2.2.2 q (by simpa [W4_Toom4_Sem.optL_none] using hq)
  have hs1_c6 : regValue C.c6 s1.basis = c6Of y3 := ho6.2.1
  have hs1_y3_0 : (s1.basis y3_0).toNat = y3 % 2 := by
    rw [ho6_fr y3_0 (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hIw u; have := hCw u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) (by simp : y3_0 ∈ [y3_0])), hy3_0]
  have hs1_r6 : regValue I.r6Hi s1.basis = (y3 * y3) / 4 := by
    have hsplit : regValue C.c6 s1.basis = (s1.basis C.c6_0).toNat + 2 * (s1.basis C.c6_1).toNat + 4 * regValue I.r6Hi s1.basis := by
      rw [hc6_eq, regValue_cons_eq, regValue_cons_eq]; ring
    have heq : (s1.basis C.c6_0).toNat + 2 * (s1.basis C.c6_1).toNat + 4 * regValue I.r6Hi s1.basis = y3 * y3 := by
      simpa [c6Of] using hsplit.symm.trans hs1_c6
    obtain ⟨_, _, hr6_m2, hr6_d2m2, _⟩ := leaf_r6_props y3 hy3
    have hlt0 : (s1.basis C.c6_0).toNat < 2 := by cases s1.basis C.c6_0 <;> decide
    have hlt1 : (s1.basis C.c6_1).toNat < 2 := by cases s1.basis C.c6_1 <;> decide
    omega
  have hcx := run_CX_spec_r34 y3_0 C.c6_0 s1 mCX
  obtain ⟨s1b, hs1be⟩ : ∃ z, run [.CX y3_0 C.c6_0] mCX s1 = z := ⟨_, rfl⟩; rw [hs1be] at hcx ⊢; clear hs1be
  have hbit_c6 : s1.basis C.c6_0 = s1.basis y3_0 ∧ s1.basis C.c6_1 = false := by
    have hsplit : regValue C.c6 s1.basis = (s1.basis C.c6_0).toNat + 2 * (s1.basis C.c6_1).toNat + 4 * regValue I.r6Hi s1.basis := by
      rw [hc6_eq, regValue_cons_eq, regValue_cons_eq]; ring
    have heq : (s1.basis C.c6_0).toNat + 2 * (s1.basis C.c6_1).toNat + 4 * regValue I.r6Hi s1.basis = y3 * y3 := by
      simpa [c6Of] using hsplit.symm.trans hs1_c6
    obtain ⟨_, _, hr6_m2, hr6_d2m2, _⟩ := leaf_r6_props y3 hy3
    have hlt0 : (s1.basis C.c6_0).toNat < 2 := by cases s1.basis C.c6_0 <;> decide
    have hlt1 : (s1.basis C.c6_1).toNat < 2 := by cases s1.basis C.c6_1 <;> decide
    have h0 : (s1.basis C.c6_0).toNat = (s1.basis y3_0).toNat := by rw [hs1_y3_0]; omega
    have h1 : (s1.basis C.c6_1).toNat = 0 := by omega
    exact ⟨by cases h_a : s1.basis C.c6_0 <;> cases h_b : s1.basis y3_0 <;> simp [h_a, h_b] at h0 ⊢,
      by cases h_a : s1.basis C.c6_1 <;> simp [h_a] at h1 ⊢⟩
  have hs1b_c6_0 : s1b.basis C.c6_0 = false := by rw [hcx.2.1, hbit_c6.1, Bool.xor_self]
  have hc6_ne : C.c6_1 ≠ C.c6_0 := by
    have hnd2 : [C.c6_0, C.c6_1].Nodup := nodup_of_count_le_local hnd fun u => by have := hCw u; simp only [List.count_append]; omega
    rw [List.nodup_cons] at hnd2; intro he; exact hnd2.1 (by simp [he])
  have hs1b_c6_1 : s1b.basis C.c6_1 = false := by rw [hcx.2.2 C.c6_1 hc6_ne, hbit_c6.2]
  have h1b0 : ∀ q, q ∉ C.c6 ++ keptWires C.kc6 → s1b.basis q = s0.basis q := fun q hq =>
    (hcx.2.2 q (fun he => hq (by simp [hc6_eq, he]))).trans (ho6_fr q hq)
  have hs1b_p2_0 : AllZero pool2 s1b.basis := fun w hw => by
    have hmem := hrp.2.subset hw
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with (rfl | rfl) | hp1
    · exact hs1b_c6_0
    · exact hs1b_c6_1
    · rw [hcx.2.2 w (ne_of_nodup_count_r34 hnd (fun u => by
        have := hCw u; have := h6p.count_eq (a := u); simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) hp1)]
      have hmk := h6p.subset hp1
      simp only [List.mem_append] at hmk
      rcases hmk with hk | hp
      · exact ho6.2.2.2.1 w hk
      · rw [ho6_fr w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := hIw u; have := hCw u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hp)]
        exact hpool0 w hp
  -- Step 5 rev
  have ho5 := addKBCRev_spec (W4_Toom4_Square.slice c4_130 65 130) I.c5Hi C.kc5 none none pool2
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hCw w; have := hR6 w; have := W4_Toom4_Square.count_slice_le c4_130 65 130 w
      simp only [W4_Toom4_Sem.optL_none, List.count_append, List.count_nil] at *; omega)
    (by omega) (by omega) av.a5 (by rw [hc5_l]; exact hLay.l5) (by omega)
    (cv_k4 y0r y1 y2 y3 / 2 ^ 65) (y2 * y3) false
    (by rw [hc5_l]; calc y2 * y3 < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul_of_lt_of_lt hy2 hy3
      _ = 2 ^ 128 := by norm_num)
    s1b m5 hs1b_p2_0
    (by rw [regValue_slice_hi_r34 (by omega), regValue_congr c4_130 _ _ (fun w hw => h1b0 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := hIw u; have := hCw u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)), hv_c4])
    (by rw [hc5_l, Bool.toNat_false, Nat.add_zero, regValue_congr I.c5Hi _ _ (fun w hw => h1b0 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := hIw u; have := hCw u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)), hv_c5]; exact (Nat.mod_eq_of_lt hk5_lt).symm)
    rfl (hKb.b5.congr (fun w hw => h1b0 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hIw u; have := hCw u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)))
  rw [h5] at ho5; dsimp only at ho5
  obtain ⟨s2, hs2e⟩ : ∃ z, run p5 m5 s1b = z := ⟨_, rfl⟩; rw [hs2e] at ho5 ⊢; clear hs2e
  have ho5_fr : ∀ q, q ∉ I.c5Hi ++ keptWires C.kc5 → s2.basis q = s1b.basis q := fun q hq =>
    ho5.2.2.2.2.2 q (by simpa [W4_Toom4_Sem.optL_none] using hq)
  have h20 : ∀ q, q ∉ I.c5Hi ++ C.c6 ++ keptWires C.kc5 ++ keptWires C.kc6 → s2.basis q = s0.basis q := fun q hq =>
    (ho5_fr q (W4_Toom4_Sem7a.not_mem_of_count_le (fun u => by simp only [List.count_append]; omega) hq)).trans
    (h1b0 q (W4_Toom4_Sem7a.not_mem_of_count_le (fun u => by simp only [List.count_append]; omega) hq))
  have hs2_p3_0 : AllZero pool3 s2.basis := fun w hw => by
    have hm := h5p.subset hw; simp only [List.mem_append] at hm
    rcases hm with hk | hp
    · exact ho5.2.2.2.1 w hk
    · rw [ho5_fr w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hIw u; have := hCw u; have := hR6 u; simp only [List.count_append] at *; omega) hp)]
      exact hs1b_p2_0 w hp
  have hs2_c4_131 : regValue c4_131 s2.basis = cv_k4 y0r y1 y2 y3 := by
    have hgw : c4_131 = c4_130 ++ (alloc 1 pool3).1 := by unfold grow at hg; simp at hg; exact hg.1.symm
    have htop0 : AllZero (alloc 1 pool3).1 s2.basis :=
      hs2_p3_0.sub _ fun w => by have := (alloc_perm 1 pool3 (by omega)).2.2.count_eq (a := w); simp only [List.count_append] at *; omega
    rw [hgw, regValue_append_eq, (allZero_iff_regValue_zero _ _).mp htop0, Nat.mul_zero, Nat.add_zero,
      regValue_congr c4_130 _ _ (fun w hw => h20 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hIw u; have := hCw u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)), hv_c4]
  have hs2_p3a_0 : AllZero pool3a s2.basis :=
    hs2_p3_0.sub pool3a fun w => by
      have hpa : pool3a = (alloc 1 pool3).2 := by unfold grow at hg; simp at hg; exact hg.2.symm
      have := (alloc_perm 1 pool3 (by omega)).2.2.count_eq (a := w)
      rw [hpa]; simp only [List.count_append] at this; omega
  -- Step 4 rev: rsubKBCRev (W4_Toom4_Square.slice I.c3 64 130) c4_131 C.kc4 pool3a
  have hnc4_lt : ivR34_nc4_131 y1 y2 y3 < 2 ^ 131 := by unfold ivR34_nc4_131; omega
  have ho4 := rsubKBCRev_spec (W4_Toom4_Square.slice I.c3 64 130) c4_131 C.kc4 pool3a
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hCw w; have := hR5a w; have := W4_Toom4_Square.count_slice_le I.c3 64 130 w
      simp only [List.count_append] at *; omega)
    (by omega) (by omega) (av.a4 - 1) (by rw [hc4_131_l]; exact hLay.l4) (by have := havRel.h4_pos; omega)
    (cv_k3 y0r y1 y2 y3 / 2 ^ 64) (ivR34_nc4_131 y1 y2 y3) (by rw [hc4_131_l]; exact hnc4_lt)
    s2 m4 hs2_p3a_0
    (by rw [regValue_slice_hi_r34 (by omega), regValue_congr I.c3 _ _ (fun w hw => h20 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := hIw u; have := hCw u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)), hv_c3])
    (by rw [hc4_131_l, hs2_c4_131]
        have hdef : cv_k4 y0r y1 y2 y3 = cv_k3 y0r y1 y2 y3 / 2 ^ 64 + iv_c4 y1 y2 y3 := by
          unfold cv_k4 iv_c4; exact Nat.add_comm _ _
        have hc4_lt : iv_c4 y1 y2 y3 < 2 ^ 130 := (W4_Toom4_L2.interpL2_arith y0r y1 y2 y3 hy0r hy1 hy2 hy3).l12
        unfold ivR34_nc4_131; omega)
    (hKb.b4.congr (fun w hw => h20 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hIw u; have := hCw u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)))
  rw [h4] at ho4; dsimp only at ho4
  obtain ⟨s3, hs3e⟩ : ∃ z, run p4 m4 s2 = z := ⟨_, rfl⟩; rw [hs3e] at ho4 ⊢; clear hs3e
  have ho4_fr : ∀ q, q ∉ c4_131 ++ keptWires C.kc4 → s3.basis q = s2.basis q := ho4.2.2.2.2
  have hs3_c4_top : s3.basis ((c4_131.drop 130).headD 0) = decide (0 < iv_c4 y1 y2 y3) := by
    have hbit := congrArg (fun x => x / 2 ^ 130) ho4.2.1
    dsimp only at hbit
    rw [← regValue_drop_eq c4_131 130 s3.basis] at hbit
    have hd1 : (c4_131.drop 130).length = 1 := by simp [hc4_131_l]
    have hrc : regValue (c4_131.drop 130) s3.basis = (s3.basis ((c4_131.drop 130).headD 0)).toNat := by
      rcases he : c4_131.drop 130 with _ | ⟨a, _ | ⟨b, t⟩⟩ <;> simp [he] at hd1 ⊢; cases s3.basis a <;> rfl
    rw [hrc] at hbit
    have hc4_lt : iv_c4 y1 y2 y3 < 2 ^ 130 := (W4_Toom4_L2.interpL2_arith y0r y1 y2 y3 hy0r hy1 hy2 hy3).l12
    unfold ivR34_nc4_131 at hbit
    by_cases hpos : 0 < iv_c4 y1 y2 y3
    · rw [decide_eq_true hpos]
      have hmod : (2 ^ 131 - iv_c4 y1 y2 y3) % 2 ^ 131 = 2 ^ 131 - iv_c4 y1 y2 y3 := Nat.mod_eq_of_lt (by omega)
      rw [hmod] at hbit
      have hdiv1 : (2 ^ 131 - iv_c4 y1 y2 y3) / 2 ^ 130 = 1 := by
        have hlo : 1 ≤ (2 ^ 131 - iv_c4 y1 y2 y3) / 2 ^ 130 := (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
        have hhi : (2 ^ 131 - iv_c4 y1 y2 y3) / 2 ^ 130 < 2 := Nat.div_lt_of_lt_mul (by omega)
        omega
      rw [hdiv1] at hbit
      cases hb : s3.basis ((c4_131.drop 130).headD 0)
      · rw [hb] at hbit; simp at hbit
      · rfl
    · rw [decide_eq_false hpos]
      have hz : iv_c4 y1 y2 y3 = 0 := by omega
      rw [hz] at hbit
      simp only [Nat.sub_zero, Nat.mod_self, Nat.zero_div] at hbit
      cases hb : s3.basis ((c4_131.drop 130).headD 0)
      · rfl
      · rw [hb] at hbit; simp at hbit
  have hs3_p4_0 : AllZero pool4 s3.basis := fun w hw => by
    have hm := h4p.subset hw; simp only [List.mem_append] at hm
    rcases hm with hk | hp
    · exact ho4.2.2.1 w hk
    · rw [ho4_fr w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hIw u; have := hCw u; have := hR5a u; simp only [List.count_append] at *; omega) hp)]
      exact hs2_p3a_0 w hp
  have h30 : ∀ q, q ∉ c4_130 ++ I.c5Hi ++ C.c6 ++ keptWires C.kc4 ++ keptWires C.kc5 ++ keptWires C.kc6 ++ pool → s3.basis q = s0.basis q := fun q hq =>
    (ho4_fr q (W4_Toom4_Sem7a.not_mem_of_count_le (fun u => by have := hR5a u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hq)).trans
    (h20 q (W4_Toom4_Sem7a.not_mem_of_count_le (fun u => by simp only [List.count_append]; omega) hq))
  -- Step 3 rev
  have ho3 := addKBCRev_spec (W4_Toom4_Square.slice I.c2 64 130) I.c3 C.kc3 none none pool4
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hCw w; have := hR4 w; have := W4_Toom4_Square.count_slice_le I.c2 64 130 w
      simp only [W4_Toom4_Sem.optL_none, List.count_append, List.count_nil] at *; omega)
    (by omega) (by omega) av.a3 (by rw [hc3_l]; exact hLay.l3) (by omega)
    (cv_k2 y0r y1 y2 / 2 ^ 64) (c3Of (2 * y0r + 1) y1 y2 y3) false (by rw [hc3_l]; unfold cv_k3 at hk3_lt; omega)
    s3 m3 hs3_p4_0
    (by rw [regValue_slice_hi_r34 (by omega), regValue_congr I.c2 _ _ (fun w hw => h30 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := hIw u; have := hCw u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)), hv_c2])
    (by rw [hc3_l, Bool.toNat_false, Nat.add_zero, regValue_congr I.c3 _ _ (fun w hw => h30 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := hIw u; have := hCw u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)), hv_c3]; exact (Nat.mod_eq_of_lt hk3_lt).symm)
    rfl (hKb.b3.congr (fun w hw => h30 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hIw u; have := hCw u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)))
  rw [h3] at ho3; dsimp only at ho3
  obtain ⟨s4, hs4e⟩ : ∃ z, run p3 m3 s3 = z := ⟨_, rfl⟩; rw [hs4e] at ho3 ⊢; clear hs4e
  have ho3_fr : ∀ q, q ∉ I.c3 ++ keptWires C.kc3 → s4.basis q = s3.basis q := fun q hq =>
    ho3.2.2.2.2.2 q (by simpa [W4_Toom4_Sem.optL_none] using hq)
  have hs4_p5_0 : AllZero pool5 s4.basis := fun w hw => by
    have hm := h3p.subset hw; simp only [List.mem_append] at hm
    rcases hm with hk | hp
    · exact ho3.2.2.2.1 w hk
    · rw [ho3_fr w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hIw u; have := hCw u; have := hR4 u; simp only [List.count_append] at *; omega) hp)]
      exact hs3_p4_0 w hp
  have h40 : ∀ q, q ∉ I.c3 ++ c4_130 ++ I.c5Hi ++ C.c6 ++ keptWires C.kc3 ++ keptWires C.kc4 ++ keptWires C.kc5 ++ keptWires C.kc6 ++ pool → s4.basis q = s0.basis q := fun q hq =>
    (ho3_fr q (W4_Toom4_Sem7a.not_mem_of_count_le (fun u => by simp only [List.count_append]; omega) hq)).trans
    (h30 q (W4_Toom4_Sem7a.not_mem_of_count_le (fun u => by simp only [List.count_append]; omega) hq))
  -- Step 2 rev
  have ho2 := addKBCRev_spec (W4_Toom4_Square.slice I.c1Hi 63 128) I.c2 C.kc2 (some C.k1) none pool5
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hCw w; have := hR3 w; have := W4_Toom4_Square.count_slice_le I.c1Hi 63 128 w
      simp only [W4_Toom4_Sem.optL_some, W4_Toom4_Sem.optL_none, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by omega) (by omega) av.a2 (by rw [hc2_l]; exact hLay.l2) (by omega)
    (((2 * y0r + 1) * y1) / 2 ^ 63) (c2Of (2 * y0r + 1) y1 y2)
    (decide (2 ^ 63 ≤ ((2 * y0r + 1) * y1) % 2 ^ 63 + cv_r0Hi y0r / 2 ^ 62))
    (by rw [hc2_l]; unfold cv_k2 at hk2_lt; omega)
    s4 m2 hs4_p5_0
    (by rw [regValue_slice_hi_r34 (by omega), regValue_congr I.c1Hi _ _ (fun w hw => h40 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := hIw u; have := hCw u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)), hv_c1, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt (Nat.mod_lt _ (by decide)), Nat.zero_add])
    (by rw [hc2_l, regValue_congr I.c2 _ _ (fun w hw => h40 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := hIw u; have := hCw u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)),
          hv_c2, Nat.add_assoc, hm1.2]
        exact (Nat.mod_eq_of_lt hk2_lt).symm)
    (by rw [optBit_some, h40 C.k1 (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := hIw u; have := hCw u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) (by simp : C.k1 ∈ [C.k1])), hKb.b1])
    (hKb.b2.congr (fun w hw => h40 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hIw u; have := hCw u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)))
  rw [h2] at ho2; dsimp only at ho2
  obtain ⟨s5, hs5e⟩ : ∃ z, run p2 m2 s4 = z := ⟨_, rfl⟩; rw [hs5e] at ho2 ⊢; clear hs5e
  have ho2_fr : ∀ q, q ∉ I.c2 ++ keptWires C.kc2 → s5.basis q = s4.basis q := fun q hq =>
    ho2.2.2.2.2.2 q (by simpa [W4_Toom4_Sem.optL_some, W4_Toom4_Sem.optL_none] using hq)
  have hs5_p6_0 : AllZero pool6 s5.basis := fun w hw => by
    have hm := h2p.subset hw; simp only [List.mem_append] at hm
    rcases hm with hk | hp
    · exact ho2.2.2.2.1 w hk
    · rw [ho2_fr w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hIw u; have := hCw u; have := hR3 u; simp only [List.count_append] at *; omega) hp)]
      exact hs4_p5_0 w hp
  have h50 : ∀ q, q ∉ I.c2 ++ I.c3 ++ c4_130 ++ I.c5Hi ++ C.c6 ++ keptWires C.kc2 ++ keptWires C.kc3 ++ keptWires C.kc4 ++ keptWires C.kc5 ++ keptWires C.kc6 ++ pool → s5.basis q = s0.basis q := fun q hq =>
    (ho2_fr q (W4_Toom4_Sem7a.not_mem_of_count_le (fun u => by simp only [List.count_append]; omega) hq)).trans
    (h40 q (W4_Toom4_Sem7a.not_mem_of_count_le (fun u => by simp only [List.count_append]; omega) hq))
  -- Step 1 rev: subGidneyCout0T
  have hcs62_0 : AllZero cs62 s5.basis := hs5_p6_0.sub cs62 fun w => by have := ha62.2.2.count_eq (a := w); simp only [List.count_append] at *; omega
  have hr0_div_lt : cv_r0Hi y0r / 2 ^ 62 < 2 ^ 63 := by
    unfold cv_r0Hi
    have hsq : y0r * y0r + y0r < 2 ^ 126 := by
      have h1 : y0r + 1 ≤ 2 ^ 63 := Nat.succ_le_of_lt hy0r
      calc y0r * y0r + y0r = y0r * (y0r + 1) := by ring
        _ < 2 ^ 63 * 2 ^ 63 := Nat.mul_lt_mul_of_lt_of_le hy0r h1 (by norm_num)
        _ = 2 ^ 126 := by norm_num
    omega
  have hs5_sl1a : regValue (W4_Toom4_Square.slice I.r0Hi 62 125) s5.basis = cv_r0Hi y0r / 2 ^ 62 := by
    rw [regValue_congr (W4_Toom4_Square.slice I.r0Hi 62 125) _ _ (fun w hw => h50 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hIw u; have := hCw u; have := W4_Toom4_Square.count_slice_le I.r0Hi 62 125 u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)),
      regValue_slice_hi_r34 (by omega), hv_r0]
  have hs5_c1_lo : regValue (W4_Toom4_Square.slice I.c1Hi 0 63) s5.basis = (((2 * y0r + 1) * y1) % 2 ^ 63 + cv_r0Hi y0r / 2 ^ 62) % 2 ^ 63 := by
    rw [regValue_congr (W4_Toom4_Square.slice I.c1Hi 0 63) _ _ (fun w hw => h50 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hIw u; have := hCw u; have := W4_Toom4_Square.count_slice_le I.c1Hi 0 63 u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)),
      regValue_slice_eq, Nat.pow_zero, Nat.div_one, Nat.sub_zero, hv_c1, Nat.add_mul_mod_self_left, Nat.mod_mod_of_dvd _ (dvd_refl _), ← hm1.1]
  have hs5_k1_cond : s5.basis C.k1 =
      decide (regValue (W4_Toom4_Square.slice I.c1Hi 0 63) s5.basis < regValue (W4_Toom4_Square.slice I.r0Hi 62 125) s5.basis + optVal none s5.basis) := by
    rw [h50 C.k1 (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hIw u; have := hCw u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) (by simp : C.k1 ∈ [C.k1])), hKb.b1,
      hs5_c1_lo, hs5_sl1a, optVal_none, Nat.add_zero]
    by_cases hc : 2 ^ 63 ≤ ((2 * y0r + 1) * y1) % 2 ^ 63 + cv_r0Hi y0r / 2 ^ 62
    · rw [decide_eq_true hc, decide_eq_true (by omega)]
    · rw [decide_eq_false hc, decide_eq_false (by omega)]
  have ho1 := subGidneyCout0T_spec (W4_Toom4_Square.slice I.r0Hi 62 125) (W4_Toom4_Square.slice I.c1Hi 0 63) cs62 none C.k1
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hCw w; have := hR2 w; have := ha62.2.2.count_eq (a := w)
      have := W4_Toom4_Square.count_slice_le I.r0Hi 62 125 w; have := W4_Toom4_Square.count_slice_le I.c1Hi 0 63 w
      simp only [W4_Toom4_Sem.optL_none, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by omega) (by omega) (by rw [hsl1b_l, ha62.1]) s5 m1 hcs62_0 hs5_k1_cond
  obtain ⟨s6, hs6e⟩ : ∃ z, run (subGidneyCout0T (W4_Toom4_Square.slice I.r0Hi 62 125) (W4_Toom4_Square.slice I.c1Hi 0 63) cs62 none C.k1) m1 s5 = z := ⟨_, rfl⟩
  rw [hs6e] at ho1 ⊢; clear hs6e
  have ho1_fr : ∀ q, q ∉ W4_Toom4_Square.slice I.c1Hi 0 63 ++ [C.k1] → s6.basis q = s5.basis q := fun q hq =>
    ho1.2.2.2 q (by simpa [W4_Toom4_Sem.optL_none] using hq)
  have hc1_eq_sp : W4_Toom4_Square.slice I.c1Hi 0 63 ++ W4_Toom4_Square.slice I.c1Hi 63 128 = I.c1Hi := by
    simp only [W4_Toom4_Square.slice, List.drop_zero]; rw [show 128 - 63 = (I.c1Hi.drop 63).length by simp [hc1_l], List.take_length]
    exact List.take_append_drop 63 I.c1Hi
  have h60 : ∀ q, q ∉ W4_Toom4_Square.slice I.c1Hi 0 63 ++ I.c2 ++ I.c3 ++ c4_130 ++ I.c5Hi ++ I.r6Hi ++ cascadeExtraWires C ++ pool → s6.basis q = s0.basis q := fun q hq =>
    (ho1_fr q (W4_Toom4_Sem7a.not_mem_of_count_le (fun u => by have := hCw u; simp only [List.count_append]; omega) hq)).trans
    (h50 q (W4_Toom4_Sem7a.not_mem_of_count_le (fun u => by have := hCw u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hq))
  have hs6_p43_0 : AllZero (release1 C.k1 (release cs62 pool6a)) s6.basis := fun w hw => by
    have hm := (hrelk1.2.trans (hrel62.2.cons C.k1)).subset hw
    simp only [List.mem_cons, List.mem_append] at hm
    rcases hm with rfl | hcs | hp6a
    · exact ho1.2.2.1
    · rw [ho1_fr w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hIw u; have := hCw u; have := hR2 u; have := ha62.2.2.count_eq (a := u); have := W4_Toom4_Square.count_slice_le I.c1Hi 0 63 u
        simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) hcs)]
      exact hcs62_0 w hcs
    · rw [ho1_fr w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hIw u; have := hCw u; have := hR2 u; have := ha62.2.2.count_eq (a := u); have := W4_Toom4_Square.count_slice_le I.c1Hi 0 63 u
        simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) hp6a)]
      exact hs5_p6_0 w (ha62.2.2.subset (List.mem_append_right _ hp6a))
  have hs6_c1_lo : regValue (W4_Toom4_Square.slice I.c1Hi 0 63) s6.basis = ((2 * y0r + 1) * y1) % 2 ^ 63 := by
    rw [ho1.2.1, hsl1b_l, hs5_c1_lo, hs5_sl1a, optVal_none, Nat.add_zero]
    omega
  have hs6_c1 : regValue I.c1Hi s6.basis = iv_c1 y0r y1 / 2 := by
    rw [W4_Toom4_Sem7a.regValue_split_63 I.c1Hi hc1_l s6.basis, hs6_c1_lo,
      regValue_congr (W4_Toom4_Square.slice I.c1Hi 63 128) _ _ (fun w hw => h60 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hIw u; have := hCw u
        have hsp : (W4_Toom4_Square.slice I.c1Hi 0 63).count u + (W4_Toom4_Square.slice I.c1Hi 63 128).count u = I.c1Hi.count u := by rw [← List.count_append, hc1_eq_sp]
        simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)),
      regValue_slice_hi_r34 (by omega), hv_c1, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt (Nat.mod_lt _ (by decide)), Nat.zero_add]
    have hc1h := (W4_Toom4_L2.interpL2_arith y0r y1 y2 y3 hy0r hy1 hy2 hy3).c1h
    rw [hc1h]; omega
  refine ⟨hc4_131_l, (by simpa only [List.append_assoc] using hPermAll), by rw [ho1.1, ho2.1, ho3.1, ho4.1, ho5.1, hcx.1, ho6.1], ?_, hs6_p43_0, fun q hq => ?_⟩
  · refine ⟨?_, hs6_c1, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (regValue_congr I.r0Hi _ _ (fun w hw => h60 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hIw u; have := hCw u; have := W4_Toom4_Square.count_slice_le I.c1Hi 0 63 u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hw))).trans hv_r0
    · exact (regValue_congr I.c2 _ _ (fun w hw => ho1_fr w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hIw u; have := hCw u; have := W4_Toom4_Square.count_slice_le I.c1Hi 0 63 u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hw))).trans ho2.2.1
    · exact (regValue_congr I.c3 _ _ (fun w hw => (ho1_fr w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hIw u; have := hCw u; have := hR2 u; have := W4_Toom4_Square.count_slice_le I.c1Hi 0 63 u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)).trans
        (ho2_fr w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := hIw u; have := hCw u; have := hR3 u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)))).trans ho3.2.1
    · exact (regValue_congr c4_131 _ _ (fun w hw => (ho1_fr w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hIw u; have := hCw u; have := hR2 u; have := W4_Toom4_Square.count_slice_le I.c1Hi 0 63 u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)).trans
        ((ho2_fr w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := hIw u; have := hCw u; have := hR3 u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)).trans
        (ho3_fr w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := hIw u; have := hCw u; have := hR4 u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hw))))).trans ho4.2.1
    · rw [(ho1_fr _ (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hIw u; have := hCw u; have := hR2 u; have := W4_Toom4_Square.count_slice_le I.c1Hi 0 63 u; have := W4_Toom4_Square.count_drop_headD_le (l := c4_131) (k := 130) (by omega) u
        simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) (by simp : (c4_131.drop 130).headD 0 ∈ [(c4_131.drop 130).headD 0]))),
        (ho2_fr _ (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := hIw u; have := hCw u; have := hR3 u; have := W4_Toom4_Square.count_drop_headD_le (l := c4_131) (k := 130) (by omega) u
          simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) (by simp : (c4_131.drop 130).headD 0 ∈ [(c4_131.drop 130).headD 0]))),
        (ho3_fr _ (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := hIw u; have := hCw u; have := hR4 u; have := W4_Toom4_Square.count_drop_headD_le (l := c4_131) (k := 130) (by omega) u
          simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) (by simp : (c4_131.drop 130).headD 0 ∈ [(c4_131.drop 130).headD 0]))), hs3_c4_top]
    · exact (regValue_congr I.c5Hi _ _ (fun w hw => (ho1_fr w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hIw u; have := hCw u; have := hR2 u; have := W4_Toom4_Square.count_slice_le I.c1Hi 0 63 u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)).trans
        ((ho2_fr w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := hIw u; have := hCw u; have := hR3 u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)).trans
        ((ho3_fr w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := hIw u; have := hCw u; have := hR4 u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)).trans
        (ho4_fr w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := hIw u; have := hCw u; have := hR5a u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)))))).trans
        (by rw [ho5.2.1]; have := (W4_Toom4_L2.interpL2_arith y0r y1 y2 y3 hy0r hy1 hy2 hy3).c5h; omega)
    · exact (regValue_congr I.r6Hi _ _ (fun w hw => (ho1_fr w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hIw u; have := hCw u; have := hR2 u; have := W4_Toom4_Square.count_slice_le I.c1Hi 0 63 u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)).trans
        ((ho2_fr w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := hIw u; have := hCw u; have := hR3 u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)).trans
        ((ho3_fr w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := hIw u; have := hCw u; have := hR4 u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)).trans
        ((ho4_fr w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := hIw u; have := hCw u; have := hR5a u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)).trans
        ((ho5_fr w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := hIw u; have := hCw u; have := hR6 u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)).trans
        (hcx.2.2 w (ne_of_nodup_count_r34 hnd (fun u => by
          have := hIw u; have := hCw u; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) hw)))))))).trans hs1_r6
  · exact h60 q (W4_Toom4_Sem7a.not_mem_of_count_le (fun u => by
      have := hIw u; have := hCw u; have := hR2 u; have := W4_Toom4_Square.count_slice_le I.c1Hi 0 63 u
      simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hq)

end CascadeR34Sem

end ECDSAAdd.Entrant.OptSquareR34
