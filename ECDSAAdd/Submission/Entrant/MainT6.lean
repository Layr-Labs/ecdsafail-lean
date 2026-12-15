import ECDSAAdd.Submission.Entrant.MainT5

/-!
# `OptSquareKnownL4`: known-control windows after the forward interpolation

`OptSquareKnownL3` (in `MainT5`) scans operations 01-19 of the forward interpolation with tables that start
from leaf facts. Two further observations give eight more known-control Toffolis in the middle stages:

* The same tables, carried over operations 20-21 and the first 1,210 instructions of
  `W4_Toom4_Square.toom4CascadeFwd`, make one more Toffoli of the cascade known-control.
* After `measureX` a wire is clear, and the gadgets later reuse such wires as controls. A `KnownTabL` pass
  whose tables start with no known wire (`nonesT`) is sound from any state, so a window of a program can be
  compiled without any facts about its prefix. Five windows (one in `toom4FoldFwd`, four in
  `toom4InterpRevL2`) remove seven Toffolis, with between one and four tracked wires each.

The windows are given as segments (`cutSegs`) of the middle stages after the scanned prefix; the reverse
interpolation is listed per operation (`toom4InterpRevL2Ops`) so that each window lemma only evaluates the
operations it reads.
-/

section
set_option maxRecDepth 100000
set_option linter.unusedVariables false
namespace ECDSAAdd.Entrant.W4_Toom4_L2
open ECDSAAdd ECDSAAdd.Arithmetic ECDSAAdd.Entrant W4_Toom4_Square W4_Toom4_Sem W4_Toom4_Arith7 W4_Toom4_Sem7a

/-- The 21 operation programs of `toom4InterpRevL2`, as a list. -/
def toom4InterpRevL2Ops (y3_0 : Wire) (I : InterpRegs) (K : InterpKeptL2) (pool : Pool) :
    List Program :=
  let r0Hi := I.r0Hi; let r6Hi := I.r6Hi
  let r4 := I.c1Hi; let r1 := I.c2; let r2 := I.c3; let r3 := I.c4; let r5 := I.c5Hi
  -- 21 rev: r4 = 2 r4 + 32 r5
  let (r4, p1) := lshiftAlloc r4 1 pool                       -- r4 : 129
  let (r4, p2) := grow r4 5 p1                                -- r4 : 134
  let (q21, p3) := subKBCRev r5 (r4.drop 5) K.k21 none none p2
  -- 20 rev: r5 = 15 r5
  let (r5, p4) := grow r5 4 p3                                -- r5 : 132
  let (q20, p5) := exactMul15KBC r5 K.k20 p4
  -- 19 rev: r5 = r4 - 2 r5
  let (r5, p6) := grow r5 1 p5                                -- r5 : 133
  let (r5, p7) := lshiftAlloc r5 1 p6                         -- r5 : 134
  let (q19, p8) := rsubKBCRev r4 r5 K.k19 p7
  let (r5, p9) := shrinkTop r5 4 p8                           -- r5 : 130
  let (r5, p10) := rshiftRelease r5 1 p9                      -- r5 : 129
  -- 18 rev: r4 = r4 + 4 r2
  let (q18, p11) := subKBCRev r2 (r4.drop 2) K.k18 none none p10
  -- 17 rev: r2 = r2 + 2 r5
  let (r2, p12) := grow r2 1 p11                              -- r2 : 131
  let (q17, p13) := subKBCRev r5 (r2.drop 1) K.k17 none none p12
  -- 16 rev: r5 = 9 r5
  let (r5, p14) := grow r5 4 p13                              -- r5 : 133
  let (q16, p15) := exactMul9KBC r5 K.k16 p14
  -- 15 rev: r5 = 4 r5 + 64 R0
  let (r5, p16) := grow r5 1 p15                              -- r5 : 134
  let (r5, p17) := lshiftAlloc r5 2 p16                       -- r5 : 136
  let (w1, z1, z2, p18) := alloc3 p17
  let (q15b, p19) := subKBCRev (w1 :: z1 :: z2 :: r0Hi) (r5.drop 6) K.k15 none none p18
  let q15 := [.X w1] ++ q15b ++ [.X w1]
  let p20 := release [w1, z1, z2] p19
  -- 14 rev: r5 = r5 + R6
  let (z3, p21) := alloc1 p20
  let (q14, p22) := subKBCRev (y3_0 :: z3 :: r6Hi) r5 K.k14 none none p21
  let p23 := release1 z3 p22
  -- 13 rev: r1 = r1 + r3
  let (r1, p24) := grow r1 1 p23                              -- r1 : 131
  let (q13, p25) := subKBCRev r3 r1 K.k13 none none p24
  -- 12 rev: r3 = 3 r3
  let (r3, p26) := grow r3 2 p25                              -- r3 : 132
  let (q12, p27) := exactMul3KBC r3 K.k12 p26
  -- 11 rev: r3 = (2 r3 + r4) / 2
  let (r3, p28) := grow r3 2 p27                              -- r3 : 134
  let (r3, p29) := lshiftAlloc r3 1 p28                       -- r3 : 135
  let (q11, p30) := subKBCRev r4 r3 K.k11 none none p29
  let (r3, p31) := rshiftRelease r3 1 p30                     -- r3 : 134
  -- 10 rev: r5 = r5 - 4 r3
  let (q10, p32) := addKBCRev r3 (r5.drop 2) K.k10 none none p31
  -- 09 rev: r3 = 4 r3 + R0
  let (r3, p33) := lshiftAlloc r3 2 p32                       -- r3 : 136
  let (w1b, z4, z5, p34) := alloc3 p33
  let (q09b, p35) := subKBCRev (w1b :: z4 :: z5 :: r0Hi) r3 K.k09 none none p34
  let q09 := [.X w1b] ++ q09b ++ [.X w1b]
  let p36 := release [w1b, z4, z5] p35
  -- 08 rev: r3 = r3 + 64 R6
  let (z6, p37) := alloc1 p36
  let (q08, p38) := subKBCRev (y3_0 :: z6 :: r6Hi) (r3.drop 6) K.k08 none none p37
  let p39 := release1 z6 p38
  -- 07 rev: r3 = r3 + 4 r1
  let (q07, p40) := subKBCRev r1 (r3.drop 2) K.k07 none none p39
  -- 06 rev: r1 = r1 + r2
  let (r1, p41) := grow r1 1 p40                              -- r1 : 132
  let (q06, p42) := subKBCRev r2 r1 K.k06 none none p41
  -- 05 rev: r5 = r5 + 16 r1
  let (q05, p43) := subKBCRev r1 (r5.drop 4) K.k05 none none p42
  -- 04 rev: r1 = r1 + R6
  let (z7, p44) := alloc1 p43
  let (q04, p45) := subKBCRev (y3_0 :: z7 :: r6Hi) r1 K.k04 none none p44
  let p46 := release1 z7 p45
  -- 03 rev: r1 = r1 + R0
  let (w1c, z8, z9, p47) := alloc3 p46
  let (q03b, p48) := subKBCRev (w1c :: z8 :: z9 :: r0Hi) r1 K.k03 none none p47
  let q03 := [.X w1c] ++ q03b ++ [.X w1c]
  let p49 := release [w1c, z8, z9] p48
  -- 02 rev: r4 = r3 - 4 r4
  let (r4, p50) := lshiftAlloc r4 2 p49                       -- r4 : 136
  let (q02, p51) := rsubKBCRev r3 r4 K.k02 p50
  let (r4, p52) := shrinkTop r4 1 p51                         -- r4 : 135
  -- 01 rev: r2 = r1 - 2 r2
  let (r2, p53) := lshiftAlloc r2 1 p52                       -- r2 : 132
  let (q01, p54) := rsubKBCRev r1 r2 K.k01 p53
  let (r2, p55) := shrinkTop r2 2 p54                         -- r2 : 130
  [q21, q20, q19, q18, q17, q16, q15, q14, q13, q12, q11, q10, q09, q08, q07, q06, q05, q04, q03, q02, q01]

theorem toom4InterpRevL2_ops (y3_0 : Wire) (I : InterpRegs) (K : InterpKeptL2) (pool : Pool) :
    (toom4InterpRevL2 y3_0 I K pool).1 = joinOps (toom4InterpRevL2Ops y3_0 I K pool) := by
  dsimp only [toom4InterpRevL2, toom4InterpRevL2Ops, joinOps]
  simp only [List.append_nil, List.append_assoc]

end ECDSAAdd.Entrant.W4_Toom4_L2
end

section
set_option maxRecDepth 100000
set_option linter.unusedVariables false
namespace ECDSAAdd.Entrant.W4_Toom4_Square
open ECDSAAdd ECDSAAdd.Secp256k1 ECDSAAdd.Entrant ECDSAAdd.Arithmetic
open ControlledPointLayout StairSiteAvoidance W4_Q1518_SquareB

/-- The pieces of `toom4FoldFwd`, as a list. -/
def toom4FoldFwdOps (I : InterpRegs) (C : CascadeState) (propBanks : Nat) (_keepBlocks : Bool)
    (pool : Pool) : List Program :=
  let Whi := slice I.r0Hi 0 61 ++ [((I.r0Hi.drop 61).headD 0)] ++
             slice I.c1Hi 0 63 ++ slice I.c2 0 64 ++ slice I.c3 0 64
  let H   := slice I.c4 0 64 ++ [((I.c4.drop 64).headD 0)] ++
             slice I.c5Hi 0 63 ++ slice C.c6 0 128
  let (b1, p1) := alloc1 pool
  let (pf1, kf1, p2) := addKBC (slice H 0 224) (slice Whi 29 253) none (some b1) p1
  let (b2, p3) := alloc1 p2
  let (pf2, kf2, p4) := addKBC (slice H 0 246) (slice Whi 7 253) none (some b2) p3
  let (b3, p5) := alloc1 p4
  let (pf3, kf3, p6) := subKBC (slice H 0 250) (slice Whi 3 253) none (some b3) p5
  let (b4, p7) := alloc1 p6
  let (pf4, kf4, p8) := addKBC (slice H 0 252) (slice Whi 1 253) none (some b4) p7
  let (w0, w1l, w2l, p9) := alloc3 p8
  let Wlo := w0 :: w1l :: w2l :: Whi
  let (b5, p10) := alloc1 p9
  let (pf5, kf5, p11) := addKBC (slice H 0 256) (slice Wlo 0 256) none (some b5) p10
  -- Step F2 v2 (0-T OOP SPos + ~b3 fusion -> Q_new = Q_true + 1, foldDelta = secpC)
  let (pSpB, stSp, p12) := buildSPosV2 H b1 b2 b3 b4 b5 p11
  let (c22p, p13) := alloc1 p12
  -- split at bit 234 (`sp` is 10 bits): the split carry `kF2` stays live until the reverse pass
  let (kF2, p13a) := alloc1 p13
  let (cs9a, p13b) := alloc 9 p13a
  let pAddSpLo := addGidney stSp.sp (slice H 224 234) cs9a none (some kF2)
  let p13c := release cs9a p13b
  let (cs11a, p14) := alloc 11 p13c
  let pAddSpHi := addGidney [] (slice H 234 246) cs11a (some kF2) (some c22p)
  let pAddSp := pAddSpLo ++ pAddSpHi
  let p15 := release cs11a p14
  let (pSpU, p16) := unbuildSPosV2_0T H b1 b2 b3 b4 b5 stSp p15
  let (q32, p17) := alloc1 p16
  let Q := slice H 224 256 ++ [q32]
  let (cs10, p18) := alloc 10 p17
  let pQhi := addGidney [c22p] (slice Q 22 33) cs10 none none
  let p21 := release cs10 p18
  -- Step F3a
  let (u1, u2, u3, u4, u5, p23) := alloc5 p21
  let (bHi, u66, p24) := alloc2 p23
  let (cs33, p25) := alloc 33 p24
  let cs32a := cs33.take 32
  let (neg, p26) := alloc1 p25
  let pu1 := addGidney Q (slice Wlo 32 66) cs33 none (some u1)
  let pu2 := addGidney Q (slice Wlo 10 43) cs32a none (some u2)
  let pu3 := subGidney Q (slice Wlo 6 39)  cs32a none (some u3)
  let pu4 := addGidney Q (slice Wlo 4 37)  cs32a none (some u4)
  let pu5 := addGidney Q (slice Wlo 0 33)  cs32a none (some u5)
  let pPre := [.CX u1 u66, .X u2, .CCX u2 u3 neg, .X u2, .CX neg u66, .CX u3 u2]
  let pAddV := addGidneyOpt (v33OptWires u2 u3 u4 u5 neg) (slice Wlo 33 66) cs32a none (some u66)
  let pPost := [.CX u3 u2, .measureX neg [] [.Z u3, .CZ u2 u3]]
  let p27 := release cs33 (release1 neg p26)
  -- Step F3b (pos=66)
  let (pProp1, kPropBanks, propPos, curPropC, p34) := propKbcLoop propBanks Wlo 66 u66 bHi p27
  let (pProp2, p35) :=
    if propPos < 256 then
      let (pd, p34a) := dec1Kbank (slice Wlo propPos 256) curPropC (some bHi) p34
      (notReg (slice Wlo propPos 256) ++ pd ++ notReg (slice Wlo propPos 256), p34a)
    else ([], p34)
  -- Step F4 (Fused bHi + normalizeWloModP)
  let (pNorm, normSt, p44) := fusedBhiNormFwd Wlo bHi p35
  [pf1, pf2, pf3, pf4, [.X w0], pf5, pSpB, pAddSp, pSpU, pQhi, pu1, pu2, pu3, pu4, pu5, pPre, pAddV, pPost,
    pProp1, pProp2, pNorm]

theorem toom4FoldFwd_ops (I : InterpRegs) (C : CascadeState) (propBanks : Nat) (kb : Bool) (pool : Pool) :
    (toom4FoldFwd I C propBanks kb pool).1 = W4_Toom4_L2.joinOps (toom4FoldFwdOps I C propBanks kb pool) := by
  dsimp only [toom4FoldFwd, toom4FoldFwdOps, W4_Toom4_L2.joinOps]
  simp only [List.append_nil, List.append_assoc]

end ECDSAAdd.Entrant.W4_Toom4_Square
end

section
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ECDSAAdd.Entrant.OptSquareKnownL4

open ECDSAAdd Challenge ECDSAAdd.Arithmetic ECDSAAdd.Secp256k1

/-- The parts of the middle stages (`W4_Toom4_Square.toom4MidOriginal` concatenates them). -/
def parts := W4_Toom4_L2.coreO24_Toom4_partsL2

/-- The cascade after the forward interpolation, from leaf registers `L` and free pool `p37`. -/
def cascOf (y3 : Wire) (L : W4_Toom4_Square.LeafRegs) (p37 : List Wire) :=
  W4_Toom4_Square.toom4CascadeFwd y3 (W4_Toom4_L2.toom4InterpFwdL2 y3 L p37).2.1
    (W4_Toom4_L2.toom4InterpFwdL2 y3 L p37).2.2.2

/-- The fold after the cascade. -/
def foldOf (y3 : Wire) (L : W4_Toom4_Square.LeafRegs) (p37 : List Wire) :=
  W4_Toom4_Square.toom4FoldFwd (W4_Toom4_L2.toom4InterpFwdL2 y3 L p37).2.1 (cascOf y3 L p37).2.1 4 true
    (cascOf y3 L p37).2.2

/-- The inputs of the reverse interpolation: interpolation registers, kept banks and the pool after the
    reverse cascade. -/
def revArgsOf (y3 : Wire) (L : W4_Toom4_Square.LeafRegs) (p37 : List Wire) :
    W4_Toom4_Square.InterpRegs × W4_Toom4_L2.InterpKeptL2 × List Wire :=
  ((W4_Toom4_L2.toom4InterpFwdL2 y3 L p37).2.1, (W4_Toom4_L2.toom4InterpFwdL2 y3 L p37).2.2.1,
    (W4_Toom4_Square.toom4CascadeRev y3 (W4_Toom4_L2.toom4InterpFwdL2 y3 L p37).2.1 (cascOf y3 L p37).2.1
      (W4_Toom4_Square.toom4FoldRev (foldOf y3 L p37).2.1
        (W4_Toom4_Square.qprogTqCtrl W4_Toom4_Square.toom4G (foldOf y3 L p37).2.1.W_lo
          W4_Toom4_Square.toom4Out (foldOf y3 L p37).2.2).2).2).2)

/-- The stages of `parts` in terms of the leaf registers and free pool after the leaf schedule. -/
theorem stages_eq0 :
    parts.interpFwd = (W4_Toom4_L2.toom4InterpFwdL2 ((W4_Toom4_Square.toom4M.drop 191).headD 0)
        OptSquare.toom4LeafRegs OptSquare.toom4P37).1 ∧
      parts.cascadeFwd = (cascOf ((W4_Toom4_Square.toom4M.drop 191).headD 0)
        OptSquare.toom4LeafRegs OptSquare.toom4P37).1 ∧
      parts.foldFwd = (foldOf ((W4_Toom4_Square.toom4M.drop 191).headD 0)
        OptSquare.toom4LeafRegs OptSquare.toom4P37).1 ∧
      parts.interpRev = (W4_Toom4_L2.toom4InterpRevL2 ((W4_Toom4_Square.toom4M.drop 191).headD 0)
        (revArgsOf ((W4_Toom4_Square.toom4M.drop 191).headD 0) OptSquare.toom4LeafRegs OptSquare.toom4P37).1
        (revArgsOf ((W4_Toom4_Square.toom4M.drop 191).headD 0) OptSquare.toom4LeafRegs
          OptSquare.toom4P37).2.1
        (revArgsOf ((W4_Toom4_Square.toom4M.drop 191).headD 0) OptSquare.toom4LeafRegs
          OptSquare.toom4P37).2.2).1 := by
  unfold parts W4_Toom4_L2.coreO24_Toom4_partsL2 W4_Toom4_L2.buildToom4CorePartsL2 revArgsOf foldOf cascOf
    OptSquare.toom4LeafRegs OptSquare.toom4P37
  all_goals rcases W4_Toom4_Square.toom4LeavesMake W4_Toom4_Square.toom4M W4_Toom4_Square.cleanPool1005 with
    ⟨a, b, L, p37⟩
  all_goals try dsimp only
  all_goals rcases W4_Toom4_L2.toom4InterpFwdL2 ((W4_Toom4_Square.toom4M.drop 191).headD 0) L p37 with
    ⟨q, i, k, p38⟩
  all_goals try dsimp only
  all_goals rcases W4_Toom4_Square.toom4CascadeFwd ((W4_Toom4_Square.toom4M.drop 191).headD 0) i p38 with
    ⟨pCF, c, p39⟩
  all_goals try dsimp only
  all_goals rcases W4_Toom4_Square.toom4FoldFwd i c 4 true p39 with ⟨pFF, f, p40⟩
  all_goals try dsimp only
  all_goals rcases W4_Toom4_Square.qprogTqCtrl W4_Toom4_Square.toom4G f.W_lo W4_Toom4_Square.toom4Out p40 with
    ⟨pQp, p41⟩
  all_goals try dsimp only
  all_goals rcases W4_Toom4_Square.toom4FoldRev f p41 with ⟨pFR, p42⟩
  all_goals try dsimp only
  all_goals rcases W4_Toom4_Square.toom4CascadeRev ((W4_Toom4_Square.toom4M.drop 191).headD 0) i c p42 with
    ⟨pCR, p43⟩
  all_goals try dsimp only
  all_goals rcases W4_Toom4_L2.toom4InterpRevL2 ((W4_Toom4_Square.toom4M.drop 191).headD 0) i k p43 with
    ⟨pIR, lb, p44⟩
  all_goals try dsimp only
  all_goals rcases W4_Toom4_Square.toom4LeavesClear W4_Toom4_Square.toom4M lb p44 with ⟨lc, cp, p45⟩
  all_goals exact ⟨rfl, rfl, rfl, rfl⟩

/-- The cascade at the literal leaf registers. -/
def cascL : Program := (cascOf OptSquareKnownL3.litY3 OptSquareKnownL3.litRegs OptSquareKnownL3.litPool).1

/-- The pieces of the fold at the literal leaf registers. -/
def foldOps : List Program :=
  W4_Toom4_Square.toom4FoldFwdOps
    (W4_Toom4_L2.toom4InterpFwdL2 OptSquareKnownL3.litY3 OptSquareKnownL3.litRegs OptSquareKnownL3.litPool).2.1
    (cascOf OptSquareKnownL3.litY3 OptSquareKnownL3.litRegs OptSquareKnownL3.litPool).2.1 4 true
    (cascOf OptSquareKnownL3.litY3 OptSquareKnownL3.litRegs OptSquareKnownL3.litPool).2.2

def fop (k : Nat) : Program := foldOps.getD k []

/-- The operations of the reverse interpolation at the literal leaf registers. -/
def revOps : List Program :=
  W4_Toom4_L2.toom4InterpRevL2Ops OptSquareKnownL3.litY3
    (revArgsOf OptSquareKnownL3.litY3 OptSquareKnownL3.litRegs OptSquareKnownL3.litPool).1
    (revArgsOf OptSquareKnownL3.litY3 OptSquareKnownL3.litRegs OptSquareKnownL3.litPool).2.1
    (revArgsOf OptSquareKnownL3.litY3 OptSquareKnownL3.litRegs OptSquareKnownL3.litPool).2.2

def rop (k : Nat) : Program := revOps.getD k []

theorem stages_eq :
    parts.interpFwd = W4_Toom4_L2.joinOps OptSquareKnownL3.opsL ∧ parts.cascadeFwd = cascL ∧
      parts.foldFwd = W4_Toom4_L2.joinOps foldOps ∧ parts.interpRev = W4_Toom4_L2.joinOps revOps := by
  obtain ⟨hL, hP, hy⟩ := OptSquareKnownL3.lits_facts
  have h := stages_eq0
  rw [hL, hP, hy] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, h2, ?_, ?_⟩
  · rw [h1, W4_Toom4_L2.toom4InterpFwdL2_ops]
    rfl
  · rw [h3, foldOf, W4_Toom4_Square.toom4FoldFwd_ops]
    rfl
  · rw [h4, W4_Toom4_L2.toom4InterpRevL2_ops]
    rfl

/-! ## Segments compiled with no known tables -/

/-- Tables with no known wire. -/
def nonesT (T : List Wire) : List (Option Nat) := T.map fun _ => none

theorem getT_nones (T : List Wire) (q : Wire) : KnownTabL.getT T (nonesT T) q = none := by
  induction T with
  | nil => rfl
  | cons t T ih =>
    simp only [nonesT] at ih ⊢
    simp only [List.map_cons, KnownTabL.getT]
    split
    · rfl
    · exact ih

/-- Tables with no known wire are sound for every state. -/
theorem soundT_nones (T : List Wire) (s : State) : KnownTabL.SoundT 0 T (nonesT T) s := by
  intro q
  show KnownTabL.MatchesT 0 (KnownTabL.getT T (nonesT T) q) (s.basis q)
  rw [getT_nones]
  trivial

/-- A segment is kept (`none`) or compiled with tracked wires `T` and no known tables (`some T`). -/
def segProg : Program × Option (List Wire) → Program
  | (p, none) => p
  | (p, some T) => KnownTabL.compileT 1 T (nonesT T) p

def segSaved : Program × Option (List Wire) → Nat
  | (_, none) => 0
  | (p, some T) => KnownTabL.scanT 1 T (nonesT T) 0 p

def cutSegs : List (Program × Option (List Wire)) → Program
  | [] => []
  | x :: xs => segProg x ++ cutSegs xs

def plainSegs : List (Program × Option (List Wire)) → Program
  | [] => []
  | x :: xs => x.1 ++ plainSegs xs

def savedSegs : List (Program × Option (List Wire)) → Nat
  | [] => 0
  | x :: xs => segSaved x + savedSegs xs

theorem segProg_measurements (x : Program × Option (List Wire)) :
    measurementCount (segProg x) = measurementCount x.1 := by
  rcases x with ⟨p, _ | T⟩
  · rfl
  · exact KnownTabL.compileT_measurements 1 T _ p

theorem segProg_run (x : Program × Option (List Wire)) (m : List Bool) (s : State) :
    run (segProg x) m s = run x.1 m s := by
  rcases x with ⟨p, _ | T⟩
  · rfl
  · exact KnownTabL.compileT_run 0 1 (by decide) T _ p s m (soundT_nones T s)

theorem cutSegs_measurements : ∀ segs : List (Program × Option (List Wire)),
    measurementCount (cutSegs segs) = measurementCount (plainSegs segs)
  | [] => rfl
  | x :: xs => by
    simp only [cutSegs, plainSegs, measurementCount_append, segProg_measurements, cutSegs_measurements xs]

theorem cutSegs_run : ∀ (segs : List (Program × Option (List Wire))) (m : List Bool) (s : State),
    run (cutSegs segs) m s = run (plainSegs segs) m s
  | [], _, _ => rfl
  | x :: xs, m, s => by
    simp only [cutSegs, plainSegs]
    rw [run_append, run_append, segProg_measurements, segProg_run, cutSegs_run xs]

theorem segProg_static (x : Program × Option (List Wire)) :
    wires (segProg x) ⊆ wires x.1 ∧ (GatePhysical x.1 → GatePhysical (segProg x)) ∧
      toffoliCount (segProg x) + segSaved x = toffoliCount x.1 ∧ gateSlots (segProg x) ≤ gateSlots x.1 := by
  rcases x with ⟨p, _ | T⟩
  · exact ⟨Finset.Subset.refl _, id, rfl, le_refl _⟩
  · exact ⟨KnownTabL.compileT_support 1 T _ p, KnownTabL.compileT_physical 1 T _ p,
      KnownTabL.compileT_toffoli 1 T _ p, KnownTabL.compileT_slots 1 T _ p⟩

theorem cutSegs_static : ∀ segs : List (Program × Option (List Wire)),
    wires (cutSegs segs) ⊆ wires (plainSegs segs) ∧
      (GatePhysical (plainSegs segs) → GatePhysical (cutSegs segs)) ∧
      toffoliCount (cutSegs segs) + savedSegs segs = toffoliCount (plainSegs segs) ∧
      gateSlots (cutSegs segs) ≤ gateSlots (plainSegs segs)
  | [] => ⟨Finset.Subset.refl _, id, rfl, le_refl _⟩
  | x :: xs => by
    obtain ⟨h1, h2, h3, h4⟩ := segProg_static x
    obtain ⟨i1, i2, i3, i4⟩ := cutSegs_static xs
    simp only [cutSegs, plainSegs, savedSegs, wires_append, gatePhysical_append, toffoliCount_append,
      Challenge.gateSlots_append]
    exact ⟨Finset.union_subset_union h1 i1, fun h => ⟨h2 h.1, i2 h.2⟩, by omega, by omega⟩

theorem joinOps_drop (l : List Program) (k k' : Nat) (hk : k' = k + 1) :
    W4_Toom4_L2.joinOps (l.drop k) = l.getD k [] ++ W4_Toom4_L2.joinOps (l.drop k') := by
  subst hk
  induction l generalizing k with
  | nil => simp [W4_Toom4_L2.joinOps]
  | cons p ps ih =>
    cases k with
    | zero => simp [W4_Toom4_L2.joinOps]
    | succ k => simp only [List.drop_succ_cons, List.getD_cons_succ]; exact ih k

theorem take_app_drop_app {α : Type} (l r : List α) (n : Nat) : l.take n ++ (l.drop n ++ r) = l ++ r := by
  rw [← List.append_assoc, List.take_append_drop]

/-! ## The scanned head: operations 01-21 and the head of the cascade -/

set_option maxRecDepth 1000000 in
theorem opsL_len : OptSquareKnownL3.opsL.length = 21 := by
  decide +kernel

def tab20 : List (Option Nat) :=
  [some 0, some 0, some 0, some 0, none, some 0, none, none, some 0, some 0, none, none, none, some 0, none,
    none, some 0, some 0, some 0, some 0, some 0]
def tab21 : List (Option Nat) :=
  [some 0, some 0, some 0, some 0, none, some 0, none, none, some 0, some 0, none, none, none, some 0, none,
    none, some 0, some 0, some 0, some 0, some 0]

set_option maxRecDepth 1000000 in
theorem op19 : OptSquareKnownL2.runS 3 OptSquareKnownL3.midW OptSquareKnownL3.tab19 0
    (OptSquareKnownL3.opsL.getD 19 []) = (0, tab20) := by
  decide +kernel
set_option maxRecDepth 1000000 in
theorem op20 : OptSquareKnownL2.runS 3 OptSquareKnownL3.midW tab20 0
    (OptSquareKnownL3.opsL.getD 20 []) = (0, tab21) := by
  decide +kernel
set_option maxRecDepth 1000000 in
/-- One Toffoli of the cascade has a known control. -/
theorem cascScan : KnownTabL.scanT 3 OptSquareKnownL3.midW tab21 0 (cascL.take 1210) = 1 := by
  decide +kernel

/-- The scanned head of the middle stages: the whole forward interpolation and 1,210 instructions of the
    cascade. -/
def headH : Program := W4_Toom4_L2.joinOps OptSquareKnownL3.opsL ++ cascL.take 1210

theorem headScan : KnownTabL.scanT 3 OptSquareKnownL3.midW OptSquareKnownL3.tab00 0 headH = 16 := by
  have q0 := OptSquareKnownL3.runS_take_zero 3 OptSquareKnownL3.midW OptSquareKnownL3.opsL
    OptSquareKnownL3.tab00
  have q1 := OptSquareKnownL3.runS_step _ _ _ _ _ _ _ _ _ q0 OptSquareKnownL3.op00
  have q2 := OptSquareKnownL3.runS_step _ _ _ _ _ _ _ _ _ q1 OptSquareKnownL3.op01
  have q3 := OptSquareKnownL3.runS_step _ _ _ _ _ _ _ _ _ q2 OptSquareKnownL3.op02
  have q4 := OptSquareKnownL3.runS_step _ _ _ _ _ _ _ _ _ q3 OptSquareKnownL3.op03
  have q5 := OptSquareKnownL3.runS_step _ _ _ _ _ _ _ _ _ q4 OptSquareKnownL3.op04
  have q6 := OptSquareKnownL3.runS_step _ _ _ _ _ _ _ _ _ q5 OptSquareKnownL3.op05
  have q7 := OptSquareKnownL3.runS_step _ _ _ _ _ _ _ _ _ q6 OptSquareKnownL3.op06
  have q8 := OptSquareKnownL3.runS_step _ _ _ _ _ _ _ _ _ q7 OptSquareKnownL3.op07
  have q9 := OptSquareKnownL3.runS_step _ _ _ _ _ _ _ _ _ q8 OptSquareKnownL3.op08
  have q10 := OptSquareKnownL3.runS_step _ _ _ _ _ _ _ _ _ q9 OptSquareKnownL3.op09
  have q11 := OptSquareKnownL3.runS_step _ _ _ _ _ _ _ _ _ q10 OptSquareKnownL3.op10
  have q12 := OptSquareKnownL3.runS_step _ _ _ _ _ _ _ _ _ q11 OptSquareKnownL3.op11
  have q13 := OptSquareKnownL3.runS_step _ _ _ _ _ _ _ _ _ q12 OptSquareKnownL3.op12
  have q14 := OptSquareKnownL3.runS_step _ _ _ _ _ _ _ _ _ q13 OptSquareKnownL3.op13
  have q15 := OptSquareKnownL3.runS_step _ _ _ _ _ _ _ _ _ q14 OptSquareKnownL3.op14
  have q16 := OptSquareKnownL3.runS_step _ _ _ _ _ _ _ _ _ q15 OptSquareKnownL3.op15
  have q17 := OptSquareKnownL3.runS_step _ _ _ _ _ _ _ _ _ q16 OptSquareKnownL3.op16
  have q18 := OptSquareKnownL3.runS_step _ _ _ _ _ _ _ _ _ q17 OptSquareKnownL3.op17
  have q19 := OptSquareKnownL3.runS_step _ _ _ _ _ _ _ _ _ q18 OptSquareKnownL3.op18
  have q20 := OptSquareKnownL3.runS_step _ _ _ _ _ _ _ _ _ q19 op19
  have q21 := OptSquareKnownL3.runS_step _ _ _ _ _ _ _ _ _ q20 op20
  rw [List.take_of_length_le (by rw [opsL_len])] at q21
  rw [OptSquareKnownL2.runS_eq, Prod.mk.injEq] at q21
  rw [headH, OptSquareKnownL2.scanT_append, q21.2, q21.1, KnownTabL.scanT_shift, cascScan]

/-! ## Windows with no known tables -/

set_option maxRecDepth 1000000 in
/-- In the fold, a clear wire (`5652`) is reused as a control. -/
theorem winF : KnownTabL.scanT 1 [5652] (nonesT [5652]) 0 ((fop 3).drop 1845 ++ fop 4 ++ (fop 5).take 1) = 1 := by
  decide +kernel
set_option maxRecDepth 1000000 in
theorem win1 : KnownTabL.scanT 1 [5640, 5647] (nonesT [5640, 5647]) 0
    ((rop 1).drop 1179 ++ (rop 2).take 645) = 1 := by
  decide +kernel
set_option maxRecDepth 1000000 in
theorem win2a : OptSquareKnownL2.runS 1 [4471, 4478, 5131, 5641] (nonesT [4471, 4478, 5131, 5641]) 0
    ((rop 5).drop 912) = (0, [some 0, some 0, some 0, some 0]) := by
  decide +kernel
set_option maxRecDepth 1000000 in
theorem win2b : OptSquareKnownL2.runS 1 [4471, 4478, 5131, 5641] [some 0, some 0, some 0, some 0] 0
    (rop 6) = (1, [some 0, some 0, some 0, some 0]) := by
  decide +kernel
set_option maxRecDepth 1000000 in
theorem win2c : KnownTabL.scanT 1 [4471, 4478, 5131, 5641] [some 0, some 0, some 0, some 0] 0
    ((rop 7).take 747) = 2 := by
  decide +kernel
/-- The second reverse window, checked in three parts. -/
theorem win2 : KnownTabL.scanT 1 [4471, 4478, 5131, 5641] (nonesT [4471, 4478, 5131, 5641]) 0
    ((rop 5).drop 912 ++ rop 6 ++ (rop 7).take 747) = 3 := by
  have hA := win2a
  have hB := win2b
  rw [OptSquareKnownL2.runS_eq, Prod.mk.injEq] at hA hB
  rw [OptSquareKnownL2.scanT_append, OptSquareKnownL2.stT_append, OptSquareKnownL2.scanT_append, hA.1, hA.2,
    KnownTabL.scanT_shift, hB.1, hB.2, KnownTabL.scanT_shift, win2c]

set_option maxRecDepth 1000000 in
theorem win3 : KnownTabL.scanT 1 [5646] (nonesT [5646]) 0 ((rop 9).drop 930 ++ (rop 10).take 786) = 1 := by
  decide +kernel
set_option maxRecDepth 1000000 in
theorem win4 : KnownTabL.scanT 1 [4261, 5030, 5540, 5569, 5652] (nonesT [4261, 5030, 5540, 5569, 5652]) 0
    ((rop 11).drop 1011 ++ (rop 12).take 789) = 3 := by
  decide +kernel

/-- The middle stages after `headH`, with the five windows marked. -/
def segs : List (Program × Option (List Wire)) :=
  [(cascL.drop 1210 ++ fop 0 ++ fop 1 ++ fop 2 ++ (fop 3).take 1845, none),
   ((fop 3).drop 1845 ++ fop 4 ++ (fop 5).take 1, some [5652]),
   ((fop 5).drop 1 ++ W4_Toom4_L2.joinOps (foldOps.drop 6) ++ parts.qprogTq ++ parts.foldRev ++
      parts.cascadeRev ++ rop 0 ++ (rop 1).take 1179, none),
   ((rop 1).drop 1179 ++ (rop 2).take 645, some [5640, 5647]),
   ((rop 2).drop 645 ++ rop 3 ++ rop 4 ++ (rop 5).take 912, none),
   ((rop 5).drop 912 ++ rop 6 ++ (rop 7).take 747, some [4471, 4478, 5131, 5641]),
   ((rop 7).drop 747 ++ rop 8 ++ (rop 9).take 930, none),
   ((rop 9).drop 930 ++ (rop 10).take 786, some [5646]),
   ((rop 10).drop 786 ++ (rop 11).take 1011, none),
   ((rop 11).drop 1011 ++ (rop 12).take 789, some [4261, 5030, 5540, 5569, 5652]),
   ((rop 12).drop 789 ++ W4_Toom4_L2.joinOps (revOps.drop 13), none)]

theorem segs_saved : savedSegs segs = 9 := by
  have e : ∀ (p : Program) (T : List Wire), segSaved (p, some T) = KnownTabL.scanT 1 T (nonesT T) 0 p :=
    fun _ _ => rfl
  have z : ∀ p : Program, segSaved (p, none) = 0 := fun _ => rfl
  unfold segs
  rw [savedSegs, savedSegs, savedSegs, savedSegs, savedSegs, savedSegs, savedSegs, savedSegs, savedSegs,
    savedSegs, savedSegs, savedSegs, z, z, z, z, z, z, e, e, e, e, e, winF, win1, win2, win3, win4]

theorem mid_parts : W4_Toom4_Square.toom4MidOptimized = parts.interpFwd ++ parts.cascadeFwd ++
    parts.foldFwd ++ parts.qprogTq ++ parts.foldRev ++ parts.cascadeRev ++ parts.interpRev := by
  unfold W4_Toom4_Square.toom4MidOptimized W4_Toom4_Square.toom4MidOriginal parts
  rfl

theorem revOps_expand : W4_Toom4_L2.joinOps revOps = rop 0 ++ (rop 1 ++ (rop 2 ++ (rop 3 ++ (rop 4 ++
    (rop 5 ++ (rop 6 ++ (rop 7 ++ (rop 8 ++ (rop 9 ++ (rop 10 ++ (rop 11 ++ (rop 12 ++
      W4_Toom4_L2.joinOps (revOps.drop 13))))))))))))) := by
  have h0 : W4_Toom4_L2.joinOps revOps = W4_Toom4_L2.joinOps (revOps.drop 0) := by rw [List.drop_zero]
  rw [h0, joinOps_drop revOps 0 1 rfl, joinOps_drop revOps 1 2 rfl, joinOps_drop revOps 2 3 rfl,
    joinOps_drop revOps 3 4 rfl, joinOps_drop revOps 4 5 rfl, joinOps_drop revOps 5 6 rfl,
    joinOps_drop revOps 6 7 rfl, joinOps_drop revOps 7 8 rfl, joinOps_drop revOps 8 9 rfl,
    joinOps_drop revOps 9 10 rfl, joinOps_drop revOps 10 11 rfl, joinOps_drop revOps 11 12 rfl,
    joinOps_drop revOps 12 13 rfl]
  rfl

theorem foldOps_expand : W4_Toom4_L2.joinOps foldOps = fop 0 ++ (fop 1 ++ (fop 2 ++ (fop 3 ++ (fop 4 ++
    (fop 5 ++ W4_Toom4_L2.joinOps (foldOps.drop 6)))))) := by
  have h0 : W4_Toom4_L2.joinOps foldOps = W4_Toom4_L2.joinOps (foldOps.drop 0) := by rw [List.drop_zero]
  rw [h0, joinOps_drop foldOps 0 1 rfl, joinOps_drop foldOps 1 2 rfl, joinOps_drop foldOps 2 3 rfl,
    joinOps_drop foldOps 3 4 rfl, joinOps_drop foldOps 4 5 rfl, joinOps_drop foldOps 5 6 rfl]
  rfl

attribute [local irreducible] parts revOps foldOps cascL in
theorem mid_eq : W4_Toom4_Square.toom4MidOptimized = headH ++ plainSegs segs := by
  obtain ⟨hI, hC, hF, hR⟩ := stages_eq
  rw [mid_parts, hI, hC, hF, hR, foldOps_expand, revOps_expand]
  simp only [headH, segs, plainSegs, List.append_assoc, List.append_nil, take_app_drop_app]

/-! ## The core -/

/-- The middle stages with the head pass and the five windows compiled. -/
def midCut : Program :=
  KnownTabL.compileT 3 OptSquareKnownL3.midW OptSquareKnownL3.tab00 headH ++ cutSegs segs

def coreO24_Known4 : Program := OptSquare.leavesMakeOpt ++ midCut ++ OptSquare.leavesClearOpt

theorem run_sandwich (L A B R : Program) (m : List Bool) (s : State)
    (hM : measurementCount A = measurementCount B)
    (hAB : ∀ m1 m2, run A m2 (run L m1 s) = run B m2 (run L m1 s)) :
    run (L ++ A ++ R) m s = run (L ++ B ++ R) m s := by
  rw [run_append (L ++ A), run_append (L ++ B), run_append L A, run_append L B]
  simp only [measurementCount_append, hM]
  rw [hAB]

attribute [local irreducible] OptSquare.leavesMakeOpt W4_Toom4_Square.toom4MidOptimized
  OptSquare.leavesClearOpt W4_Toom4_Square.cleanPool1005 in
theorem coreO24_Opt_eq :
    OptSquare.coreO24_Opt = OptSquare.leavesMakeOpt ++ (headH ++ plainSegs segs) ++ OptSquare.leavesClearOpt := by
  rw [← mid_eq]
  rfl

attribute [local irreducible] OptSquare.leavesMakeOpt W4_Toom4_Square.toom4MidOptimized
  OptSquare.leavesClearOpt W4_Toom4_Square.cleanPool1005 in
theorem coreO24_Known4_run (s : State) (m : List Bool)
    (hPool : ∀ q ∈ W4_Toom4_Square.cleanPool1005, s.basis q = false) :
    run coreO24_Known4 m s = run OptSquare.coreO24_Opt m s := by
  rw [coreO24_Opt_eq, coreO24_Known4, midCut]
  apply run_sandwich
  · simp only [measurementCount_append, KnownTabL.compileT_measurements, cutSegs_measurements]
  · intro m1 m2
    obtain ⟨j, hj, hS⟩ := OptSquareKnownL3.midW_sound s m1 hPool
    rw [run_append, run_append, KnownTabL.compileT_measurements, KnownTabL.compileT_run j 3 hj _ _ _ _ _ hS,
      cutSegs_run]

attribute [local irreducible] OptSquare.leavesMakeOpt W4_Toom4_Square.toom4MidOptimized
  OptSquare.leavesClearOpt W4_Toom4_Square.cleanPool1005 in
theorem coreO24_Known4_spec : W4_Toom4_Outer.CoreToom4Spec coreO24_Known4 := by
  intro X M Bc hX hM s m hG hOut hMv hPool
  rw [coreO24_Known4_run s m hPool]
  exact OptSquare.coreO24_Opt_spec X M Bc hX hM s m hG hOut hMv hPool

/-- Static facts after replacing `H` by `C` and `P` by `S` in `L ++ (H ++ P) ++ R`. -/
theorem static_replace (L H P R C S : Program) (U : List Wire) (k1 k2 nT nM nS : Nat)
    (hC : wires C ⊆ wires H) (hCP : GatePhysical H → GatePhysical C)
    (hCT : toffoliCount C + k1 = toffoliCount H) (hCM : measurementCount C = measurementCount H)
    (hCS : Challenge.gateSlots C ≤ Challenge.gateSlots H)
    (hS : wires S ⊆ wires P) (hSP : GatePhysical P → GatePhysical S)
    (hST : toffoliCount S + k2 = toffoliCount P) (hSM : measurementCount S = measurementCount P)
    (hSS : Challenge.gateSlots S ≤ Challenge.gateSlots P)
    (hOld : (∀ w ∈ wires (L ++ (H ++ P) ++ R), w ∈ U) ∧
      GatePhysical (L ++ (H ++ P) ++ R) ∧
      toffoliCount (L ++ (H ++ P) ++ R) = nT + k1 + k2 ∧
      measurementCount (L ++ (H ++ P) ++ R) ≤ nM ∧
      Challenge.gateSlots (L ++ (H ++ P) ++ R) ≤ nS) :
    (∀ w ∈ wires (L ++ (C ++ S) ++ R), w ∈ U) ∧
      GatePhysical (L ++ (C ++ S) ++ R) ∧
      toffoliCount (L ++ (C ++ S) ++ R) = nT ∧
      measurementCount (L ++ (C ++ S) ++ R) ≤ nM ∧
      Challenge.gateSlots (L ++ (C ++ S) ++ R) ≤ nS := by
  obtain ⟨hW, hP, hT, hM, hSl⟩ := hOld
  simp only [gatePhysical_append] at hP
  simp only [toffoliCount_append] at hT
  simp only [measurementCount_append] at hM
  simp only [Challenge.gateSlots_append] at hSl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    apply hW w
    simp only [wires_append, Finset.mem_union] at hw ⊢
    rcases hw with (h1 | h2 | h3) | h4
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr (Or.inl (hC h2)))
    · exact Or.inl (Or.inr (Or.inr (hS h3)))
    · exact Or.inr h4
  · simp only [gatePhysical_append]
    exact ⟨⟨hP.1.1, hCP hP.1.2.1, hSP hP.1.2.2⟩, hP.2⟩
  · simp only [toffoliCount_append]; omega
  · simp only [measurementCount_append]; omega
  · simp only [Challenge.gateSlots_append]; omega

attribute [local irreducible] OptSquare.leavesMakeOpt W4_Toom4_Square.toom4MidOptimized
  OptSquare.leavesClearOpt W4_Toom4_Square.cleanPool1005 headH in
theorem coreO24_Known4_static :
    (∀ w ∈ wires coreO24_Known4, w ∈ W4_Toom4_Square.toom4U) ∧
    GatePhysical coreO24_Known4 ∧
    toffoliCount coreO24_Known4 = 42680 ∧
    measurementCount coreO24_Known4 ≤ 44300 ∧
    Challenge.gateSlots coreO24_Known4 ≤ 712000 := by
  have hOld := OptSquare.coreO24_Opt_static
  rw [coreO24_Opt_eq] at hOld
  obtain ⟨c1, c2, c3, c4⟩ := cutSegs_static segs
  rw [segs_saved] at c3
  have hRT := KnownTabL.compileT_toffoli 3 OptSquareKnownL3.midW OptSquareKnownL3.tab00 headH
  rw [headScan] at hRT
  exact static_replace _ _ _ _ _ _ _ 16 9 42680 44300 712000
    (KnownTabL.compileT_support _ _ _ _) (KnownTabL.compileT_physical _ _ _ _) hRT
    (KnownTabL.compileT_measurements _ _ _ _) (KnownTabL.compileT_slots _ _ _ _)
    c1 c2 c3 (cutSegs_measurements segs) c4 hOld

/-- `OptSquare.squareOpt` over the cut core `coreO24_Known4`. -/
def squareKnown (k : Fp) : Program :=
  SquareOdd.fanY ++
    renameProgram SquareOdd.rotY coreO24_Known4 ++
    SquareOdd.fanY ++
    W4_Q1518_SquareB.routed24 (k + ((ControlLoan1589BFFold.K : Fp) + (W4_Toom4_Square.foldDelta : Fp)))

theorem squareKnown_oddNC (k : Fp) : SqOddContract.SquareOddNC (squareKnown k) k :=
  W4_Toom4_Outer.squareToom4_oddNC_gen coreO24_Known4 coreO24_Known4_spec k

end ECDSAAdd.Entrant.OptSquareKnownL4
end
