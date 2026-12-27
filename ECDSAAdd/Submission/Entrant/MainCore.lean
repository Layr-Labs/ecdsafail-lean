import ECDSAAdd.Submission.Entrant.OptSquareR34
import ECDSAAdd.Challenge.Contract
import ECDSAAdd.Framework.Semantics
import ECDSAAdd.Framework.WireRename
import ECDSAAdd.Submission.Entrant.FullLogic
import ECDSAAdd.Submission.Entrant.StairSideA
import ECDSAAdd.Submission.Entrant.Stair44Stock
import ECDSAAdd.Submission.Entrant.OddField
import ECDSAAdd.Submission.Entrant.MainP1
import ECDSAAdd.Submission.Entrant.Mixed20D
import ECDSAAdd.Submission.Entrant.MainM0
import ECDSAAdd.Submission.Entrant.MainA
import ECDSAAdd.Submission.Entrant.Wave3Initial
import ECDSAAdd.Framework.WireRenamePool
import ECDSAAdd.Submission.Entrant.DeadCarry
import ECDSAAdd.Framework.Cost
import ECDSAAdd.Submission.Entrant.MainW3
import ECDSAAdd.Submission.Entrant.MainT4
import ECDSAAdd.Submission.Entrant.MainCoreA
import ECDSAAdd.Submission.Entrant.MainCoreB
import ECDSAAdd.Submission.Entrant.MainCoreC

set_option linter.constructorNameAsVariable false
set_option linter.constructorNameAsVariable false
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 12000000

section UEC_Wire_Inlined

/-!
# `UECWire`: Zero-Barrel End-to-End Assembly of `UnifiedEraseChain` (`-1,086 T` raw / `-1,085 T` net vs HEAD `Z2`)

Assembles all 50 zero-barrel pieces from `UECBlocks` into:
- `divide_UEC` (`RefPS divide_UEC divide_Stack_Z 553 1`)
- `multiply_UEC k` (`RefPS (multiply_UEC k) (multiply_Stack_Z k) 533 1`)
- `contractsUEC sqP hSq : N1CertV1aT4.ContractsP divide_UEC multiply_UEC sqP 18131 22652 15446035`
  (parameterized over ANY `sqP : Fp → Program`, ready for 1-line `C-Full` square stacking!)
- `certificateUEC : Challenge.Certificate entryUEC ⟨2018900, 1510288, 1518, 72000000⟩`
-/

namespace ECDSAAdd.Entrant.UECWire

open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open Baselines ControlledPointLayout CompressedPointDialog
open StairPhysicalLayout StairSiteAvoidance Stair44PointMap Stair44Outer StairConcreteAssembly StairPacket
open W4_Q1518_Walk380 W4_Q1518_OuterSquare W4_Q1518_LoanDefs W4_Q1518_ShadowBridge W4_Q1518_Assembly
open W4_Q1518_Late450 W4_Q1518_Late450_Stack Rolling1588Lifetime
open W4_Q1518_ShadowCodec450 W4_Q1518_ShadowCodec450Bridge W4_Q1518_ShadowCodec450Core W4_Q1518_ShadowCodec450Wire
open W4_Q1518_SweepConstGeWire
open ECDSAAdd.Entrant.UnifiedEraseChain
open ECDSAAdd.Entrant.UECBlocks

open private
  ECDSAAdd.Entrant.StairPacket.Shadow20.MergeCut.InteriorEdge.newR
  ECDSAAdd.Entrant.StairPacket.Shadow20.MergeCut.InteriorEdge.closeR
  ECDSAAdd.Entrant.StairPacket.Shadow20.MergeCut.InteriorEdge.leaveTailR
  ECDSAAdd.Entrant.StairPacket.Shadow20.MergeCut.InteriorEdge.routeHeadR
  ECDSAAdd.Entrant.StairPacket.Shadow20.MergeCut.InteriorEdge.replacedR
  from ECDSAAdd.Submission.Entrant.MainM0


set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-! ## Section 1: Universal Zero-Barrel List & `readoutSwapAt` Split Lemmas -/

private theorem readoutSwapAt_append_left {i j : Nat} {A B : Program}
    (hij : i + 3 ≤ j) (hj : j < A.length) :
    readoutSwapAt i j (A ++ B) = readoutSwapAt i j A ++ B := by
  unfold readoutSwapAt
  rw [List.drop_append_of_le_length (by omega)]
  cases hd : A.drop i with
  | nil =>
    have : (A.drop i).length = 0 := by rw [hd]; rfl
    rw [List.length_drop] at this; omega
  | cons g0 r0 =>
    cases r0 with
    | nil =>
      have : (A.drop i).length = 1 := by rw [hd]; rfl
      rw [List.length_drop] at this; omega
    | cons g1 r1 =>
      cases r1 with
      | nil =>
        have : (A.drop i).length = 2 := by rw [hd]; rfl
        rw [List.length_drop] at this; omega
      | cons g2 rest =>
        have hrestLen : j - (i + 3) < rest.length := by
          have : (A.drop i).length = rest.length + 3 := by rw [hd]; simp
          rw [List.length_drop] at this; omega
        simp only [List.cons_append]
        cases g0 <;> cases g1 <;> cases g2 <;> try rfl
        rename_i a b u u' d u'' c0u c1u
        cases c0u with
        | cons _ _ => rfl
        | nil =>
          dsimp only
          by_cases hcond : (u == u' && u == u'' && isCZPair a b c1u && u != d && a != d && b != d && a != u && b != u && a != b) = true
          · rw [if_pos hcond, if_pos hcond]
            rw [List.drop_append_of_le_length (by omega)]
            cases hsp : rest.drop (j - (i + 3)) with
            | nil =>
              have : (rest.drop (j - (i + 3))).length = 0 := by rw [hsp]; rfl
              rw [List.length_drop] at this; omega
            | cons gd suf =>
              simp only [List.cons_append]
              cases gd <;> try rfl
              rename_i t c0d c1d
              dsimp only
              by_cases htd : (t == d) = true
              · rw [if_pos htd, if_pos htd]
                rw [List.take_append_of_le_length (by omega),
                    List.take_append_of_le_length (by omega)]
                simp only [List.append_assoc]
              · rw [if_neg htd, if_neg htd]
          · rw [if_neg hcond, if_neg hcond]

private theorem readoutSwapAt_append_right {i j : Nat} {A B : Program}
    (hi : A.length ≤ i) (hij : i + 3 ≤ j) :
    readoutSwapAt i j (A ++ B) = A ++ readoutSwapAt (i - A.length) (j - A.length) B := by
  unfold readoutSwapAt
  rw [List.drop_append, List.drop_eq_nil_of_le hi, List.nil_append]
  have hspan : j - (i + 3) = (j - A.length) - ((i - A.length) + 3) := by omega
  rw [hspan]
  cases hd : B.drop (i - A.length) with
  | nil => rfl
  | cons g0 r0 =>
    cases r0 with
    | nil => cases g0 <;> rfl
    | cons g1 r1 =>
      cases r1 with
      | nil => cases g0 <;> cases g1 <;> rfl
      | cons g2 rest =>
        cases g0 <;> cases g1 <;> cases g2 <;> try rfl
        rename_i a b u u' d u'' c0u c1u
        cases c0u with
        | cons _ _ => rfl
        | nil =>
          dsimp only
          by_cases hcond : (u == u' && u == u'' && isCZPair a b c1u && u != d && a != d && b != d && a != u && b != u && a != b) = true
          · rw [if_pos hcond, if_pos hcond]
            cases hsp : rest.drop ((j - A.length) - ((i - A.length) + 3)) with
            | nil => rfl
            | cons gd suf =>
              cases gd <;> try rfl
              rename_i t c0d c1d
              dsimp only
              by_cases htd : (t == d) = true
              · rw [if_pos htd, if_pos htd]
                rw [List.take_append, List.take_of_length_le hi]
                simp only [List.append_assoc]
              · rw [if_neg htd, if_neg htd]
          · rw [if_neg hcond, if_neg hcond]

private theorem ccxToCxAt_append_left {idx : Nat} {b : Bool} {A B : Program}
    (hidx : idx < A.length) :
    ccxToCxAt idx b (A ++ B) = ccxToCxAt idx b A ++ B := by
  unfold ccxToCxAt
  rw [List.drop_append_of_le_length (by omega)]
  cases hd : A.drop idx with
  | nil =>
    have : (A.drop idx).length = 0 := by rw [hd]; rfl
    rw [List.length_drop] at this; omega
  | cons g suf =>
    simp only [List.cons_append]
    cases g <;> try rfl
    dsimp only
    rw [List.take_append_of_le_length (by omega)]
    simp only [List.append_assoc]

private theorem ccxToCxAt_append_right {idx : Nat} {b : Bool} {A B : Program}
    (hidx : A.length ≤ idx) :
    ccxToCxAt idx b (A ++ B) = A ++ ccxToCxAt (idx - A.length) b B := by
  unfold ccxToCxAt
  rw [List.drop_append, List.drop_eq_nil_of_le hidx, List.nil_append]
  cases hd : B.drop (idx - A.length) with
  | nil => rfl
  | cons g suf =>
    cases g <;> try rfl
    dsimp only
    rw [List.take_append, List.take_of_length_le hidx]
    simp only [List.append_assoc]

private theorem length_cut_mid {α : Type} (L : List α) (k c : Nat) (h : k + c ≤ L.length) :
    (L.take (L.length - k - c) ++ L.drop (L.length - k)).length = L.length - c := by
  simp only [List.length_append, List.length_take, List.length_drop]; omega

private theorem ccxToCxAt_length (idx : Nat) (b : Bool) (P : Program) :
    (ccxToCxAt idx b P).length = P.length := by
  unfold ccxToCxAt
  cases hd : P.drop idx with
  | nil => rfl
  | cons g suf =>
    cases g <;> try rfl
    dsimp only
    have hP := (List.take_append_drop idx P).symm
    rw [hd] at hP
    have hL := congrArg List.length hP
    simp only [List.length_append, List.length_cons, List.length_nil] at hL ⊢
    omega

private theorem flatten_flatMap {α β : Type*} (l : List α) (f : α → List (List β)) :
    (l.flatMap f).flatten = l.flatMap (fun x => (f x).flatten) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons, List.flatten_append, ih]

/-- Zero-barrel forward leave split isolating `readoutSwapAt (iR - p0) (jR - p0) (GateMirror.forward befMid)`. -/
private theorem fwd_leave_mid_readout_eq
    (befPre befMid befSuf aft : List GateMirror.Gate) (barrel tail : Program)
    (k1 k2 c2 p0 iR jR : Nat)
    (hp0 : befPre.length = p0)
    (hiR : p0 ≤ iR) (hij : iR + 3 ≤ jR) (hj : jR < p0 + befMid.length)
    (h1 : k1 + 6 ≤ aft.length) (h2 : 6 + k2 + c2 ≤ aft.length) :
    let bef := befPre ++ befMid ++ befSuf
    let L := GateMirror.forward bef ++ barrel ++ GateMirror.forward aft
    let leaveC := L.take (L.length - k1 - 6) ++ L.drop (L.length - k1)
    let P := leaveC.take (leaveC.length - k2 - c2) ++ tail
    readoutSwapAt iR jR P =
      GateMirror.forward befPre ++
      readoutSwapAt (iR - p0) (jR - p0) (GateMirror.forward befMid) ++
      (GateMirror.forward befSuf ++ P.drop bef.length) := by
  intro bef L leaveC P
  have hLf : (GateMirror.forward bef).length = bef.length := by simp [GateMirror.forward]
  have hLa : (GateMirror.forward aft).length = aft.length := by simp [GateMirror.forward]
  have hLlen : L.length = bef.length + barrel.length + aft.length := by
    simp [L, hLf, hLa, Nat.add_assoc]
  have hClen : leaveC.length = L.length - 6 := length_cut_mid L k1 6 (by omega)
  have hPtake : P.take bef.length = GateMirror.forward bef := by
    dsimp only [P]
    rw [List.take_append_of_le_length (by rw [List.length_take]; omega),
        List.take_take, Nat.min_eq_left (by omega)]
    dsimp only [leaveC]
    rw [List.take_append_of_le_length (by rw [List.length_take]; omega),
        List.take_take, Nat.min_eq_left (by omega)]
    have hL2 : L = GateMirror.forward bef ++ (barrel ++ GateMirror.forward aft) := by
      simp [L, List.append_assoc]
    rw [hL2, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hPeq : P = GateMirror.forward befPre ++
      (GateMirror.forward befMid ++ (GateMirror.forward befSuf ++ P.drop bef.length)) := by
    have h := (List.take_append_drop bef.length P).symm
    rw [hPtake] at h
    have hf : GateMirror.forward bef =
        GateMirror.forward befPre ++ GateMirror.forward befMid ++ GateMirror.forward befSuf := by
      simp [bef, GateMirror.forward, List.map_append]
    rw [hf] at h
    simpa only [List.append_assoc] using h
  have hPreLen : (GateMirror.forward befPre).length = p0 := by simp [GateMirror.forward, hp0]
  have hMidLen : (GateMirror.forward befMid).length = befMid.length := by simp [GateMirror.forward]
  conv_lhs => rw [hPeq]
  rw [readoutSwapAt_append_right (by omega) hij, hPreLen,
      readoutSwapAt_append_left (by omega) (by omega), List.append_assoc]

/-- Zero-barrel reverse unleave split isolating `readoutSwapAt (iR - preLen) (jR - preLen) ((GateMirror.inverse aftMidSuf).drop (preLen + shift + 6))`. -/
private theorem rev_unleave_mid_readout_eq
    (aftPre aftMidSuf bef : List GateMirror.Gate) (barrel pre : Program)
    (k1 shift iR jR : Nat)
    (hk1 : k1 ≤ pre.length) (hpre : pre.length ≤ iR) (hij : iR + 3 ≤ jR)
    (hj : jR + 6 + shift < aftMidSuf.length) :
    let aft := aftPre ++ aftMidSuf
    let U := GateMirror.inverse aft ++ barrel ++ GateMirror.inverse bef
    let unleaveC := U.take k1 ++ U.drop (k1 + 6)
    let P := pre ++ unleaveC.drop (pre.length + shift)
    readoutSwapAt iR jR P =
      pre ++
      readoutSwapAt (iR - pre.length) (jR - pre.length) ((GateMirror.inverse aftMidSuf).drop (pre.length + 6 + shift)) ++
      (GateMirror.inverse aftPre ++ (barrel ++ GateMirror.inverse bef)) := by
  intro aft U unleaveC P
  have hUlen : U.length = aft.length + barrel.length + bef.length := by
    simp [U, GateMirror.inverse, Nat.add_assoc]
  have hAftLen : aft.length = aftPre.length + aftMidSuf.length := by simp [aft]
  have hTk : (U.take k1).length = k1 := by rw [List.length_take]; omega
  have hDropC : unleaveC.drop (pre.length + shift) = U.drop (pre.length + 6 + shift) := by
    dsimp only [unleaveC]
    rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, hTk, List.drop_drop]
    congr 1; omega
  have hInv : GateMirror.inverse aft = GateMirror.inverse aftMidSuf ++ GateMirror.inverse aftPre := by
    simp [aft, GateMirror.inverse, List.reverse_append, List.map_append]
  have hUdrop : U.drop (pre.length + 6 + shift) =
      (GateMirror.inverse aftMidSuf).drop (pre.length + 6 + shift) ++
      (GateMirror.inverse aftPre ++ (barrel ++ GateMirror.inverse bef)) := by
    have hU2 : U = GateMirror.inverse aftMidSuf ++ (GateMirror.inverse aftPre ++ (barrel ++ GateMirror.inverse bef)) := by
      simp [U, hInv, List.append_assoc]
    rw [hU2, List.drop_append_of_le_length (by simp [GateMirror.inverse]; omega)]
  have hPeq : P = pre ++
      ((GateMirror.inverse aftMidSuf).drop (pre.length + 6 + shift) ++
       (GateMirror.inverse aftPre ++ (barrel ++ GateMirror.inverse bef))) := by
    dsimp only [P]; rw [hDropC, hUdrop]
  rw [hPeq, readoutSwapAt_append_right hpre hij,
      readoutSwapAt_append_left (by omega) (by rw [List.length_drop]; simp [GateMirror.inverse]; omega),
      List.append_assoc]

/-! ## Section 2: `RefPS` Helpers (`rebindMany`, `flatMap`, `kernelPlace`, `phasePlace`, `bkpZ`, `renameOn`) -/

private theorem refPS_rebindMany (rs hs : List Wire) {P Q : Program} {dT dS : Nat}
    (h : RefPS P Q dT dS) :
    RefPS (StairLoan.rebindMany rs hs P) (StairLoan.rebindMany rs hs Q) dT dS := by
  induction rs generalizing hs with
  | nil => exact h
  | cons r rs ih =>
    cases hs with
    | nil => exact h
    | cons x hs =>
      simp only [StairLoan.rebindMany]
      exact (ih hs).rename_inj _ (Equiv.swap r x).injective

private theorem refPS_flatMap {α : Type*} (l : List α) (f g : α → Program) (dT dS : α → Nat)
    (h : ∀ x ∈ l, RefPS (f x) (g x) (dT x) (dS x)) :
    RefPS (l.flatMap f) (l.flatMap g) (l.map dT).sum (l.map dS).sum := by
  induction l with
  | nil => exact RefPS.refl []
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.map_cons, List.sum_cons]
    exact (h x (by simp)).app (ih (fun y hy => h y (by simp [hy])))

private theorem refPS_fieldRename {P Q : Program} {dT dS : Nat} (h : RefPS P Q dT dS) :
    RefPS (StairSchedule.fieldRename P) (StairSchedule.fieldRename Q) dT dS := by
  unfold StairSchedule.fieldRename StairSchedule.parityRename
  exact (h.rename_inj _ HostOB5.hostSwap_injective).rename_inj _ (Equiv.injective _)

private theorem refPS_kernelPlace {P Q : Program} {dT dS : Nat}
    (h : RefPS P Q dT dS) (hdom : wires Q ⊆ StairSemanticFinal.callerDomain) :
    RefPS (kernelPlace P) (kernelPlace Q) dT dS := by
  unfold kernelPlace
  have hinj := StairSemanticFinal.wireFn2_injOn_caller layout layout_widths layout_nodup
  exact h.renameOn _ (fun a ha b hb e => hinj a (hdom ha) b (hdom hb) e)

private theorem refPS_phasePlace {P Q : Program} {dT dS : Nat}
    (h : RefPS P Q dT dS)
    (hdom : wires (renameProgram phaseHost Q) ⊆ StairSemanticFinal.callerDomain) :
    RefPS (phasePlace P) (phasePlace Q) dT dS := by
  unfold phasePlace
  exact refPS_kernelPlace (h.rename_inj phaseHost (Equiv.injective _)) hdom

private theorem xsG_len (ws : List Wire) : (Partial.xsG ws).length = ws.length := by simp [Partial.xsG]
private theorem togglesG_len (c : Wire) (ws : List Wire) : (Partial.togglesG c ws).length = ws.length := by simp [Partial.togglesG]
private theorem swapsG_len (ps : List (Wire × Wire)) : (Partial.swapsG ps).length = 3 * ps.length := by
  induction ps with | nil => rfl | cons p ps ih => simp [Partial.swapsG, Partial.swapG, ih]; omega
private theorem chainPre7_len (c seq : Nat → Wire) : ∀ i n, (DeadJoin.chainPre7 c seq i n).length = n
  | _, 0 => rfl | i, n + 1 => by simp [DeadJoin.chainPre7, chainPre7_len c seq (i + 1) n]
private theorem chainPost7_len (c seq : Nat → Wire) : ∀ i n, (DeadJoin.chainPost7 c seq i n).length = n
  | _, 0 => rfl | i, n + 1 => by simp [DeadJoin.chainPost7, chainPost7_len c seq (i + 1) n]
private theorem chainG_len (c seq : Nat → Wire) (body : List GateMirror.Gate) :
    ∀ i n, (Partial.chainG c seq body i n).length = 2 * n + body.length
  | _, 0 => by simp [Partial.chainG] | i, n + 1 => by simp [Partial.chainG, chainG_len c seq body (i + 1) n]; omega
private theorem parityG_len (a out x : Wire) (recs : List Wire) :
    (Shadow7.parityG a out x recs).length = 2 * recs.length + 3 := by
  simp [Shadow7.parityG, togglesG_len]; omega

private def c7Len (s : Nat) : Nat := 13 + 3 * (Shadow7.wpP (s + 15) - 2 + 6)
private def c150Len : Nat := 13 + 3 * (Shadow20.wpP20 165 - 2 + 6)
private def c20Len (s : Nat) : Nat := 23 + 3 * (Shadow20.nextWp20 s - 2 + 6)
private def c15ELen (s : Nat) : Nat := 13 + 3 * (Shadow15End.nextWp15E s - 2 + 6)

private theorem c7_len (s : Nat) : (Shadow7.leaveClose s).length = c7Len s := by
  simp [Shadow7.leaveClose, Shadow7.closeFlag, parityG_len, swapsG_len, Shadow7.movesP, c7Len]
private theorem c150_len : Shadow20.leaveClose150To20.length = c150Len := by
  simp [Shadow20.leaveClose150To20, Shadow7.closeFlag, parityG_len, swapsG_len, Shadow20.movesP150To20, c150Len]
private theorem c20_len (s : Nat) : (Shadow20.leaveClose20 s).length = c20Len s := by
  simp [Shadow20.leaveClose20, Shadow20.closeFlag20, Shadow20.closeRecs20, parityG_len, swapsG_len, Shadow20.movesP20, c20Len]
private theorem c15E_len (s : Nat) : (Shadow15End.leaveClose15E s).length = c15ELen s := by
  simp [Shadow15End.leaveClose15E, Shadow15End.closeFlag15E, Shadow15End.closeRecs15E, parityG_len, swapsG_len, Shadow15End.moves15E, c15ELen]

-- Before splits (all 4 families: short, wide, end15, e5)
private def shortBefPre (s : Nat) : List GateMirror.Gate :=
  ScanRowGordo.firstRows s (Shadow7.sbP s) ++ ScanRowGordo.shortCell s (Shadow7.sbP s)
private def shortBefSuf (s : Nat) : List GateMirror.Gate :=
  DeadJoin.row0New s ++ CRTBarrel.LeaveAdjustTrim.postPrefix s ++ CRTBarrel.leaveAdjustCoreTrim s

private theorem shortBef_split (s : Nat) :
    CRTBarrel.before s = shortBefPre s ++ shortBefMid s ++ shortBefSuf s ∧ (shortBefPre s).length = 54 := by
  refine ⟨?_, ?_⟩
  · unfold CRTBarrel.before Clean1556.before5RowClean Clean1556.rawTailClean shortBefPre shortBefMid shortBefSuf
    simp only [List.append_assoc]
  · unfold shortBefPre ScanRowGordo.firstRows ScanRowGordo.shortCell
    have hf0 : (Shadow7.fix0P s (Shadow7.sbP s)).length = 70 := rfl
    simp only [List.length_append, List.length_take, List.length_cons, List.length_nil, hf0]; decide

private def wideBefPre (s : Nat) : List GateMirror.Gate :=
  let h := Shadow20.sbP20 s
  Shadow20.firstRows20 s h ++ Shadow20.shortCell20 s h ++ Shadow20.headEnd20 s h
private def wideBefSuf (s : Nat) : List GateMirror.Gate :=
  let h := Shadow20.sbP20 s
  [.cx (h + 1583) 1559] ++ Shadow20.headC0_20 s ++
  [.make (Shadow20.tagsP20.getD 0 0) (Shadow20.a0P20 s - 1) (Shadow20.e0P20 s + 6),
   .cx (Shadow20.e0P20 s + 6) (Shadow20.a0P20 s - 1)] ++
  Shadow20.WideSelectorNormalized.headC1Trim s

private theorem wideBef_split (s : Nat) :
    Shadow20.WideSelectorNormalized.beforeRow s = wideBefPre s ++ wideBefMid s ++ wideBefSuf s ∧ (wideBefPre s).length = 70 := by
  refine ⟨?_, ?_⟩
  · unfold Shadow20.WideSelectorNormalized.beforeRow wideBefPre wideBefMid wideBefSuf
    simp only [List.append_assoc]
  · unfold wideBefPre Shadow20.firstRows20 Shadow20.shortCell20 Shadow20.headEnd20
    have hf0 : (Shadow20.fix0P20 s (Shadow20.sbP20 s)).length = 90 := rfl
    simp only [List.length_append, List.length_take, List.length_cons, List.length_nil, List.length_map, List.length_range, hf0]; decide

private def end15BefPre (s : Nat) : List GateMirror.Gate :=
  let h := Shadow15End.sb15E s
  Shadow15End.firstRows15E s h ++ Shadow15End.shortCell15E s h ++ Shadow15End.headEnd15E s h
private def end15BefSuf (s : Nat) : List GateMirror.Gate :=
  let h := Shadow15End.sb15E s
  [.cx (h + 1578) 1559] ++ Shadow15End.headC0_15E s ++
  [.make (Partial.tagsP.getD 0 0) (Shadow15End.a015E s - 1 + 0) (Shadow15End.e015E s + 6),
   .cx (Shadow15End.e015E s + 6) (Shadow15End.a015E s - 1 + 0)] ++
  Shadow15End.headC1_15EPre s ++ Shadow15End.leaveAdjustCore15EShort s

private theorem end15Bef_split (s : Nat) :
    Shadow15End.beforeRow15E s = end15BefPre s ++ end15BefMid s ++ end15BefSuf s ∧ (end15BefPre s).length = 55 := by
  refine ⟨?_, ?_⟩
  · unfold Shadow15End.beforeRow15E Shadow15End.beforeRow15EPre end15BefPre end15BefMid end15BefSuf
    simp only [List.append_assoc]
  · unfold end15BefPre Shadow15End.firstRows15E Shadow15End.shortCell15E Shadow15End.headEnd15E
    have hf0 : (Shadow7.fix0P s (Shadow15End.sb15E s)).length = 70 := rfl
    simp only [List.length_append, List.length_take, List.length_cons, List.length_nil, hf0]; decide

private theorem end15Bef_split2 (s : Nat) :
    Shadow15End.beforeRow15E s = end15BefPre s ++ end15BefMidSuf s := by
  unfold Shadow15End.beforeRow15E Shadow15End.beforeRow15EPre end15BefPre end15BefMidSuf
  simp only [List.append_assoc]

private def e5BefPre : List GateMirror.Gate :=
  Shadow10End_h31.fix0E5 Shadow10End_h31.sE5 Shadow10End_h31.hE5 ++
  Shadow10End_h31.leaveFix1E5 Shadow10End_h31.sE5

private theorem e5Bef_split :
    Shadow10End_h31.beforeE5 = e5BefPre ++ e5BefMidSuf ∧ e5BefPre.length = 60 := by
  refine ⟨?_, by decide⟩
  unfold Shadow10End_h31.beforeE5 e5BefPre e5BefMidSuf
  simp only [List.append_assoc]

-- After splits (all 6 families: short, 150, wide, end15, e4, e5)
private def shortAftPre (s : Nat) : List GateMirror.Gate :=
  DeadJoin.keptHead s ++ KeptParity.placed s ++ DeadJoin.selPre s ++
  DeadJoin.receiver 1565 false (DeadJoin.selectorSources s) ++ DeadJoin.selPost s

private theorem shortAft_split (s : Nat) :
    CRTBarrel.afterPart s = shortAftPre s ++ shortAftMidSuf s := by
  unfold CRTBarrel.afterPart DeadJoin.after7S DeadJoin.linkPre7 DeadJoin.afterPre7Tail shortAftPre shortAftMidSuf
  simp only [List.append_assoc]

private def aft150Pre : List GateMirror.Gate :=
  Shadow20.tailD0_150 ++ Shadow20.tailD1S150 ++ [.cx (Shadow7.e0P 150 + 4) 1559]

private theorem aft150_split : Shadow20.afterRow150 = aft150Pre ++ aft150MidSuf := by
  unfold Shadow20.afterRow150 Shadow20.tailE0_150 aft150Pre aft150MidSuf
  simp only [List.append_assoc]

private def wideAftPre (s : Nat) : List GateMirror.Gate :=
  Shadow20.WideSelectorNormalized.tailD0 s ++ Shadow20.WideSelectorNormalized.tailD1 s ++
  [.cx (Shadow20.e0P20 s + 4) 1559]

private theorem wideAft_split (s : Nat) :
    Shadow20.WideSelectorNormalized.afterRow s = wideAftPre s ++ wideAftMidSuf s := by
  unfold Shadow20.WideSelectorNormalized.afterRow Shadow20.tailE0_20 wideAftPre wideAftMidSuf
  simp only [List.append_assoc]

private theorem end15Aft_split (s : Nat) :
    Shadow15End.afterRow15E s = end15AftPre s ++ end15AftMidSuf s := by
  unfold Shadow15End.afterRow15E Shadow15End.tailE0_15E end15AftPre end15AftMidSuf
  simp only [List.append_assoc]

private theorem e4Aft_split :
    Shadow15End.E4_h31.afterRowE4 = e4AftPre ++ e4AftMidSuf := by
  unfold Shadow15End.E4_h31.afterRowE4 Shadow15End.E4_h31.tailE0_E4 e4AftPre e4AftMidSuf
  simp only [List.append_assoc]

private theorem e5Aft_split :
    Shadow10End_h31.afterPartE5 = e5AftPre ++ e5AftMidSuf := by
  unfold Shadow10End_h31.afterPartE5 e5AftPre e5AftMidSuf
  simp only [List.append_assoc]

-- Closed-form `aftMidSuf` length bounds (pure `Nat`, zero list evaluation!)
private theorem aft150MidSuf_ge : 687 + 6 + 30 ≤ aft150MidSuf.length := by decide
private theorem shortBefMid_len_ok : ∀ s ∈ ([45, 60, 75, 90, 105, 120, 135, 150] : List Nat),
    210 < 54 + (shortBefMid s).length := by decide +kernel
private theorem wideBefMid_len_ok : ∀ s ∈ ([165, 185, 205, 225, 245, 265, 285, 305, 325, 345] : List Nat),
    275 < 70 + (wideBefMid s).length := by decide +kernel
private theorem end15BefMid_len_ok : ∀ s ∈ ([365, 380, 395, 410, 425] : List Nat),
    210 < 55 + (end15BefMid s).length := by decide +kernel
private theorem shortAftMidSuf_len_ok : ∀ t ∈ ([(45, 294, 21), (60, 353, 24), (75, 399, 21), (90, 458, 24),
    (105, 504, 21), (120, 563, 24), (135, 609, 21)] : List (Nat × Nat × Nat)),
    t.2.1 + 6 + t.2.2 < (shortAftMidSuf t.1).length := by decide +kernel
private theorem wideAftMidSuf_len_ok : ∀ t ∈ ([(165, 759, 30), (185, 829, 30), (205, 892, 30), (225, 962, 30),
    (245, 965, 30), (265, 895, 30), (285, 829, 30), (305, 759, 30), (325, 689, 30), (345, 613, 24)] : List (Nat × Nat × Nat)),
    t.2.1 + 6 + t.2.2 < (wideAftMidSuf t.1).length := by decide +kernel
private theorem end15AftMidSuf_len_ok : ∀ t ∈ ([(365, 543, 21), (380, 497, 24), (395, 438, 21), (410, 392, 24)] : List (Nat × Nat × Nat)),
    t.2.1 + 6 + t.2.2 < (end15AftMidSuf t.1).length := by decide +kernel
private theorem e4AftMidSuf_len_ok : 327 + 6 + 15 < e4AftMidSuf.length := by decide +kernel
private theorem e5BefMidSuf_len_ok : 140 < 60 + e5BefMidSuf.length := by decide +kernel
private theorem e5AftMidSuf_len_ok : 283 + 6 + 24 < e5AftMidSuf.length := by decide +kernel

-- Helper for `P` replaced via equality `P = A ++ mid ++ B`
private theorem refPS_of_split3 {P mid mid' A B : Program} {dT dS : Nat}
    (hEq : P = A ++ mid ++ B) (hR : RefPS mid' mid dT dS) :
    RefPS (A ++ mid' ++ B) P dT dS := by
  rw [hEq]
  exact (((RefPS.refl A).app hR).app (RefPS.refl B)).cast (by omega) (by omega)

/-! ## Section 4: Optimized Leaf Blocks & `RefPS` Proofs (All 21 Interior Edges + All Named Gadgets) -/

attribute [local irreducible]
  CRTBarrel.barrel Shadow20.barrel20 Shadow15End.barrel15E Shadow10End_h31.barrelE5
  CRTBarrel.before CRTBarrel.afterPart Shadow20.afterRow150
  Shadow20.WideSelectorNormalized.beforeRow Shadow20.WideSelectorNormalized.afterRow
  Shadow15End.beforeRow15E Shadow15End.afterRow15E
  Shadow15End.E4_h31.afterRowE4 Shadow10End_h31.beforeE5 Shadow10End_h31.afterPartE5

-- Helper: dispatch `opt_fwd_*` by `InteriorWindow`!
private def optFwdOf : Shadow20.MergeCut.InteriorWindow → Program
  | .short ⟨0, _⟩ => opt_fwd_short_45 | .short ⟨1, _⟩ => opt_fwd_short_60
  | .short ⟨2, _⟩ => opt_fwd_short_75 | .short ⟨3, _⟩ => opt_fwd_short_90
  | .short ⟨4, _⟩ => opt_fwd_short_105 | .short ⟨5, _⟩ => opt_fwd_short_120
  | .short ⟨6, _⟩ => opt_fwd_short_135 | .short ⟨7, _⟩ => opt_fwd_short_150
  | .wide ⟨0, _⟩ => opt_fwd_wide_165 | .wide ⟨1, _⟩ => opt_fwd_wide_185
  | .wide ⟨2, _⟩ => opt_fwd_wide_205 | .wide ⟨3, _⟩ => opt_fwd_wide_225
  | .wide ⟨4, _⟩ => opt_fwd_wide_245 | .wide ⟨5, _⟩ => opt_fwd_wide_265
  | .wide ⟨6, _⟩ => opt_fwd_wide_285 | .wide ⟨7, _⟩ => opt_fwd_wide_305
  | .wide ⟨8, _⟩ => opt_fwd_wide_325 | .wide ⟨9, _⟩ => opt_fwd_wide_345
  | .end15 ⟨0, _⟩ => opt_fwd_end15_365 | .end15 ⟨1, _⟩ => opt_fwd_end15_380
  | .end15 ⟨2, _⟩ => opt_fwd_end15_395 | .end15 ⟨3, _⟩ => opt_fwd_end15_410
  | .end15 ⟨4, _⟩ => opt_fwd_end15_425 | _ => []

private def optRevOf : Shadow20.MergeCut.InteriorWindow → Program
  | .short ⟨0, _⟩ => opt_rev_short_45 | .short ⟨1, _⟩ => opt_rev_short_60
  | .short ⟨2, _⟩ => opt_rev_short_75 | .short ⟨3, _⟩ => opt_rev_short_90
  | .short ⟨4, _⟩ => opt_rev_short_105 | .short ⟨5, _⟩ => opt_rev_short_120
  | .short ⟨6, _⟩ => opt_rev_short_135 | .short ⟨7, _⟩ => opt_rev_short_150
  | .wide ⟨0, _⟩ => opt_rev_wide_165 | .wide ⟨1, _⟩ => opt_rev_wide_185
  | .wide ⟨2, _⟩ => opt_rev_wide_205 | .wide ⟨3, _⟩ => opt_rev_wide_225
  | .wide ⟨4, _⟩ => opt_rev_wide_245 | .wide ⟨5, _⟩ => opt_rev_wide_265
  | .wide ⟨6, _⟩ => opt_rev_wide_285 | .wide ⟨7, _⟩ => opt_rev_wide_305
  | .wide ⟨8, _⟩ => opt_rev_wide_325 | .wide ⟨9, _⟩ => opt_rev_wide_345
  | .end15 ⟨0, _⟩ => opt_rev_end15_365 | .end15 ⟨1, _⟩ => opt_rev_end15_380
  | .end15 ⟨2, _⟩ => opt_rev_end15_395 | .end15 ⟨3, _⟩ => opt_rev_end15_410
  | .end15 ⟨4, _⟩ => opt_rev_e4_h31 | _ => []

private def edgeSaveF : Shadow20.MergeCut.InteriorEdge → Nat
  | ⟨.wide _, _, _, _⟩ => 17
  | _ => 12

private def edgeSaveR : Shadow20.MergeCut.InteriorEdge → Nat
  | ⟨.short ⟨0, _⟩, _, _, _⟩ => 6 | ⟨.short ⟨1, _⟩, _, _, _⟩ => 7
  | ⟨.short ⟨2, _⟩, _, _, _⟩ => 6 | ⟨.short ⟨3, _⟩, _, _, _⟩ => 7
  | ⟨.short ⟨4, _⟩, _, _, _⟩ => 6 | ⟨.short ⟨5, _⟩, _, _, _⟩ => 7
  | ⟨.short ⟨6, _⟩, _, _, _⟩ => 6 | ⟨.short ⟨7, _⟩, _, _, _⟩ => 9
  | ⟨.wide ⟨9, _⟩, _, _, _⟩ => 7 | ⟨.wide _, _, _, _⟩ => 9
  | ⟨.end15 ⟨0, _⟩, _, _, _⟩ => 7 | ⟨.end15 ⟨1, _⟩, _, _, _⟩ => 8
  | ⟨.end15 ⟨2, _⟩, _, _, _⟩ => 7 | _ => 0

-- Generic forward & reverse edge replacement definitions (ZERO barrel unfolding!)
private def replFwd (befPre befSuf : List GateMirror.Gate) (befLen : Nat) (optMid origP : Program) : Program :=
  GateMirror.forward befPre ++ optMid ++ (GateMirror.forward befSuf ++ origP.drop befLen)

private def replRevShort (s : Nat) (optMid pre : Program) (barrel : Program) (bef : List GateMirror.Gate) : Program :=
  pre ++ optMid ++ (GateMirror.inverse (shortAftPre s) ++ (barrel ++ GateMirror.inverse bef))

private def replRev150 (optMid pre : Program) (barrel : Program) (bef : List GateMirror.Gate) : Program :=
  pre ++ optMid ++ (GateMirror.inverse aft150Pre ++ (barrel ++ GateMirror.inverse bef))

private def replRevWide (s : Nat) (optMid pre : Program) (barrel : Program) (bef : List GateMirror.Gate) : Program :=
  pre ++ optMid ++ (GateMirror.inverse (wideAftPre s) ++ (barrel ++ GateMirror.inverse bef))

private def replRevEnd15 (s : Nat) (optMid pre : Program) (barrel : Program) : Program :=
  pre ++ (optMid ++ (GateMirror.inverse (end15AftPre s) ++ (barrel ++ GateMirror.inverse (end15BefMidSuf s)))) ++
    GateMirror.inverse (end15BefPre s)

private def edgeF0_UEC (e : Shadow20.MergeCut.InteriorEdge) : Program :=
  match e.newF with
  | f0 :: _ =>
    match e.left with
    | .short j =>
      let s := StairPacket.start j
      replFwd (shortBefPre s) (shortBefSuf s) (CRTBarrel.before s).length (optFwdOf e.left) f0
    | .wide j =>
      let s := Shadow20.start20 j
      replFwd (wideBefPre s) (wideBefSuf s) (Shadow20.WideSelectorNormalized.beforeRow s).length (optFwdOf e.left) f0
    | .end15 j =>
      let s := Shadow15End.start15E j
      replFwd (end15BefPre s) (end15BefSuf s) (Shadow15End.beforeRow15E s).length (optFwdOf e.left) f0
  | [] => []

private def edgeNewF_UEC (e : Shadow20.MergeCut.InteriorEdge) : List Program :=
  match e.newF with
  | _ :: rest => edgeF0_UEC e :: rest
  | [] => []

private def edgeR2_UEC (e : Shadow20.MergeCut.InteriorEdge) : Program :=
  match e.left with
  | .short j =>
    let s := StairPacket.start j
    if j.val = 7 then replRev150 opt_rev_short_150 e.closeR (CRTBarrel.barrel 150 true) (CRTBarrel.before 150)
    else replRevShort s (optRevOf e.left) e.closeR (CRTBarrel.barrel s true) (CRTBarrel.before s)
  | .wide j =>
    let s := Shadow20.start20 j
    replRevWide s (optRevOf e.left) e.closeR (Shadow20.barrel20 s true) (Shadow20.WideSelectorNormalized.beforeRow s)
  | .end15 j =>
    let s := Shadow15End.start15E j
    replRevEnd15 s (optRevOf e.left) e.closeR (Shadow15End.barrel15E s true)

private def edgeNewR_UEC (e : Shadow20.MergeCut.InteriorEdge) : List Program :=
  match e.newR with
  | [r0, r1, _] => [r0, r1, edgeR2_UEC e]
  | xs => xs

-- Helper: `edgeNewF_S` / `edgeNewR_S` single-element lift (mirrors `Main.lean:10025`)
private def mcFCloseW (e : Shadow20.MergeCut.InteriorEdge) : Program := GateMirror.forward e.left.close
private def mcFCutW (e : Shadow20.MergeCut.InteriorEdge) : Nat := e.left.leaveF.length - (mcFCloseW e).length - 3 * e.count
private def mcFHeadW (e : Shadow20.MergeCut.InteriorEdge) : Program := e.left.leaveF.take (mcFCutW e)
private def mcFFusedW (e : Shadow20.MergeCut.InteriorEdge) : Program :=
  [.CX e.c e.r] ++ Shadow20.MergeCut.fE e.r e.loPairs ++ [.CX e.c e.r]
private def mcFOtherW (e : Shadow20.MergeCut.InteriorEdge) : Program := Shadow20.MergeCut.passT e.r e.otherPairs
private def mcFTailW (e : Shadow20.MergeCut.InteriorEdge) : Program := e.right.routeF.drop (3 * e.allPairs.length)

private theorem edgeNewF_UEC_of (e : Shadow20.MergeCut.InteriorEdge) {d : Nat}
    (h : RefPS (edgeF0_UEC e) (readoutSwapAt (edgeFPos e.left).1 (edgeFPos e.left).2
        (mcFHeadW e ++ (mcFFusedW e ++ mcFCloseW e))) d 0) :
    RefPS (edgeNewF_UEC e).flatten (edgeNewF_S e).flatten d 0 := by
  change RefPS (edgeF0_UEC e ++ (e.right.enterF ++ (mcFOtherW e ++ mcFTailW e ++ [])))
    (readoutSwapAt (edgeFPos e.left).1 (edgeFPos e.left).2
      (mcFHeadW e ++ (mcFFusedW e ++ mcFCloseW e)) ++ (e.right.enterF ++ (mcFOtherW e ++ mcFTailW e ++ []))) d 0
  exact h.appR _

private theorem edgeNewR_UEC_of (e : Shadow20.MergeCut.InteriorEdge) {d : Nat}
    (h : RefPS (edgeR2_UEC e) (readoutSwapAt (edgeRPos e.left).1 (edgeRPos e.left).2 (e.closeR ++ e.leaveTailR)) d 0) :
    RefPS (edgeNewR_UEC e).flatten (edgeNewR_S e).flatten d 0 := by
  change RefPS ((e.routeHeadR ++ e.replacedR) ++ (e.right.enterR ++ (edgeR2_UEC e ++ [])))
    ((e.routeHeadR ++ e.replacedR) ++ (e.right.enterR ++
      (readoutSwapAt (edgeRPos e.left).1 (edgeRPos e.left).2 (e.closeR ++ e.leaveTailR) ++ []))) d 0
  exact RefPS.appL _ (RefPS.appL _ (h.appR _))

-- Generic short / short7 / wide / end15 edge F & R lift theorems!
private theorem short_edgeF_uec (j : Fin 26) (hj24 : j.val ≤ 24) (hj7 : j.val ≠ 7)
    (r : Shadow20.MergeCut.InteriorWindow) (first cnt : Nat)
    (hRef : RefP (optFwdOf (.short j)) (readoutSwapAt (169 - 54) (210 - 54) (GateMirror.forward (shortBefMid (StairPacket.start j)))) 12)
    (hbef : 210 < 54 + (shortBefMid (StairPacket.start j)).length)
    (hbnd : c7Len (StairPacket.start j) + 6 + 3 * cnt ≤ (shortAftMidSuf (StairPacket.start j)).length) :
    let e : Shadow20.MergeCut.InteriorEdge := ⟨.short j, r, first, cnt⟩
    RefPS (edgeNewF_UEC e).flatten (edgeNewF_S e).flatten 12 0 := by
  intro e
  apply edgeNewF_UEC_of e
  set s := StairPacket.start j
  have hcl : (mcFCloseW e).length = c7Len s := by
    change (GateMirror.forward e.left.close).length = c7Len s
    simp [e, Shadow20.MergeCut.InteriorWindow.close, hj7, GateMirror.forward, c7_len, s]
  have hK : Shadow20.MixedFredCut425.K15 j = c7Len s := by
    simp [Shadow20.MixedFredCut425.K15, GateMirror.forward, c7_len, s]
  have ⟨hBef, hBefLen⟩ := shortBef_split s
  have hAft := shortAft_split s
  have hAftLen : (shortAftMidSuf s).length ≤ (CRTBarrel.afterPart s).length := by rw [hAft, List.length_append]; omega
  have hlf : e.left.leaveF =
      (GateMirror.forward (shortBefPre s ++ shortBefMid s ++ shortBefSuf s) ++
        CRTBarrel.barrel s false ++ GateMirror.forward (CRTBarrel.afterPart s)).take
          ((GateMirror.forward (shortBefPre s ++ shortBefMid s ++ shortBefSuf s) ++
            CRTBarrel.barrel s false ++ GateMirror.forward (CRTBarrel.afterPart s)).length - c7Len s - 6) ++
      (GateMirror.forward (shortBefPre s ++ shortBefMid s ++ shortBefSuf s) ++
        CRTBarrel.barrel s false ++ GateMirror.forward (CRTBarrel.afterPart s)).drop
          ((GateMirror.forward (shortBefPre s ++ shortBefMid s ++ shortBefSuf s) ++
            CRTBarrel.barrel s false ++ GateMirror.forward (CRTBarrel.afterPart s)).length - c7Len s) := by
    simp only [e, Shadow20.MergeCut.InteriorWindow.leaveF, hj7, ite_false, Shadow20.MixedFredCut425.leave15C,
      hj24, ite_true, CRTBarrel.leave, hK, ← hBef]; rfl
  have hfh : mcFHeadW e = e.left.leaveF.take (e.left.leaveF.length - c7Len s - 3 * cnt) := by
    change e.left.leaveF.take (e.left.leaveF.length - (mcFCloseW e).length - 3 * cnt) = _; rw [hcl]
  have hEq := fwd_leave_mid_readout_eq (shortBefPre s) (shortBefMid s) (shortBefSuf s) (CRTBarrel.afterPart s)
    (CRTBarrel.barrel s false) (mcFFusedW e ++ mcFCloseW e) (c7Len s) (c7Len s) (3 * cnt) 54 169 210
    hBefLen (by decide) (by decide) hbef (by omega) (by omega)
  have hEq' : readoutSwapAt (edgeFPos e.left).1 (edgeFPos e.left).2 (mcFHeadW e ++ (mcFFusedW e ++ mcFCloseW e)) =
      GateMirror.forward (shortBefPre s) ++
      readoutSwapAt (169 - 54) (210 - 54) (GateMirror.forward (shortBefMid s)) ++
      (GateMirror.forward (shortBefSuf s) ++ (mcFHeadW e ++ (mcFFusedW e ++ mcFCloseW e)).drop (CRTBarrel.before s).length) := by
    change readoutSwapAt 169 210 _ = _
    rw [hfh, hlf, hBef]; exact hEq
  have hDef : edgeF0_UEC e =
      GateMirror.forward (shortBefPre s) ++ optFwdOf (.short j) ++
      (GateMirror.forward (shortBefSuf s) ++ (mcFHeadW e ++ (mcFFusedW e ++ mcFCloseW e)).drop (CRTBarrel.before s).length) := rfl
  rw [hDef]
  exact refPS_of_split3 hEq' hRef.toRefPS

private theorem short7_edgeF_uec :
    let e : Shadow20.MergeCut.InteriorEdge := ⟨.short 7, .wide 0, 172, 10⟩
    RefPS (edgeNewF_UEC e).flatten (edgeNewF_S e).flatten 12 0 := by
  intro e
  apply edgeNewF_UEC_of e
  have hcl : (mcFCloseW e).length = c150Len := by
    change (GateMirror.forward e.left.close).length = c150Len
    simp [e, Shadow20.MergeCut.InteriorWindow.close, GateMirror.forward, c150_len]
  have hK : Shadow20.MixedFredCut425.K150 = c150Len := by
    simp [Shadow20.MixedFredCut425.K150, GateMirror.forward, c150_len]
  have ⟨hBef, hBefLen⟩ := shortBef_split 150
  have hAft := aft150_split
  have hAftLen : aft150MidSuf.length ≤ Shadow20.afterRow150.length := by rw [hAft, List.length_append]; omega
  have hbnd : c150Len + 6 + 3 * 10 ≤ aft150MidSuf.length := by
    have ha := aft150MidSuf_ge; have hc : c150Len + 6 + 3 * 10 ≤ 687 + 6 + 30 := by decide
    omega
  have hbef : 210 < 54 + (shortBefMid 150).length := shortBefMid_len_ok 150 (by decide)
  have hlf : e.left.leaveF =
      (GateMirror.forward (shortBefPre 150 ++ shortBefMid 150 ++ shortBefSuf 150) ++
        CRTBarrel.barrel 150 false ++ GateMirror.forward Shadow20.afterRow150).take
          ((GateMirror.forward (shortBefPre 150 ++ shortBefMid 150 ++ shortBefSuf 150) ++
            CRTBarrel.barrel 150 false ++ GateMirror.forward Shadow20.afterRow150).length - c150Len - 6) ++
      (GateMirror.forward (shortBefPre 150 ++ shortBefMid 150 ++ shortBefSuf 150) ++
        CRTBarrel.barrel 150 false ++ GateMirror.forward Shadow20.afterRow150).drop
          ((GateMirror.forward (shortBefPre 150 ++ shortBefMid 150 ++ shortBefSuf 150) ++
            CRTBarrel.barrel 150 false ++ GateMirror.forward Shadow20.afterRow150).length - c150Len) := by
    dsimp only [e, Shadow20.MergeCut.InteriorWindow.leaveF]; rw [if_pos (by decide)]
    unfold Shadow20.MixedFredCut425.leave150C Shadow20.leave150To20Red; rw [hK, hBef]
  have hfh : mcFHeadW e = e.left.leaveF.take (e.left.leaveF.length - c150Len - 3 * 10) := by
    change e.left.leaveF.take (e.left.leaveF.length - (mcFCloseW e).length - 3 * 10) = _; rw [hcl]
  have hEq := fwd_leave_mid_readout_eq (shortBefPre 150) (shortBefMid 150) (shortBefSuf 150) Shadow20.afterRow150
    (CRTBarrel.barrel 150 false) (mcFFusedW e ++ mcFCloseW e) c150Len c150Len (3 * 10) 54 169 210
    hBefLen (by decide) (by decide) hbef (by omega) (by omega)
  have hEq' : readoutSwapAt (edgeFPos e.left).1 (edgeFPos e.left).2 (mcFHeadW e ++ (mcFFusedW e ++ mcFCloseW e)) =
      GateMirror.forward (shortBefPre 150) ++
      readoutSwapAt (169 - 54) (210 - 54) (GateMirror.forward (shortBefMid 150)) ++
      (GateMirror.forward (shortBefSuf 150) ++ (mcFHeadW e ++ (mcFFusedW e ++ mcFCloseW e)).drop (CRTBarrel.before 150).length) := by
    change readoutSwapAt 169 210 _ = _
    rw [hfh, hlf, hBef]; exact hEq
  have hDef : edgeF0_UEC e =
      GateMirror.forward (shortBefPre 150) ++ opt_fwd_short_150 ++
      (GateMirror.forward (shortBefSuf 150) ++ (mcFHeadW e ++ (mcFFusedW e ++ mcFCloseW e)).drop (CRTBarrel.before 150).length) := rfl
  rw [hDef]
  exact refPS_of_split3 hEq' ref_fwd_short_150.toRefPS

private theorem wide_edgeF_uec (j : Fin 10) (r : Shadow20.MergeCut.InteriorWindow) (first cnt : Nat)
    (hRef : RefP (optFwdOf (.wide j)) (readoutSwapAt (219 - 70) (275 - 70) (GateMirror.forward (wideBefMid (Shadow20.start20 j)))) 17)
    (hbef : 275 < 70 + (wideBefMid (Shadow20.start20 j)).length)
    (hbnd : c20Len (Shadow20.start20 j) + 6 + 3 * cnt ≤ (wideAftMidSuf (Shadow20.start20 j)).length) :
    let e : Shadow20.MergeCut.InteriorEdge := ⟨.wide j, r, first, cnt⟩
    RefPS (edgeNewF_UEC e).flatten (edgeNewF_S e).flatten 17 0 := by
  intro e
  apply edgeNewF_UEC_of e
  set s := Shadow20.start20 j
  have hcl : (mcFCloseW e).length = c20Len s := by
    change (GateMirror.forward e.left.close).length = c20Len s
    simp [e, Shadow20.MergeCut.InteriorWindow.close, GateMirror.forward, c20_len, s]
  have hK : Shadow20.MixedFredCut425.K20 j = c20Len s := by
    simp [Shadow20.MixedFredCut425.K20, GateMirror.forward, c20_len, s]
  have ⟨hBef, hBefLen⟩ := wideBef_split s
  have hAft := wideAft_split s
  have hAftLen : (wideAftMidSuf s).length ≤ (Shadow20.WideSelectorNormalized.afterRow s).length := by rw [hAft, List.length_append]; omega
  have hlf : e.left.leaveF =
      (GateMirror.forward (wideBefPre s ++ wideBefMid s ++ wideBefSuf s) ++
        Shadow20.barrel20 s false ++ GateMirror.forward (Shadow20.WideSelectorNormalized.afterRow s)).take
          ((GateMirror.forward (wideBefPre s ++ wideBefMid s ++ wideBefSuf s) ++
            Shadow20.barrel20 s false ++ GateMirror.forward (Shadow20.WideSelectorNormalized.afterRow s)).length - c20Len s - 6) ++
      (GateMirror.forward (wideBefPre s ++ wideBefMid s ++ wideBefSuf s) ++
        Shadow20.barrel20 s false ++ GateMirror.forward (Shadow20.WideSelectorNormalized.afterRow s)).drop
          ((GateMirror.forward (wideBefPre s ++ wideBefMid s ++ wideBefSuf s) ++
            Shadow20.barrel20 s false ++ GateMirror.forward (Shadow20.WideSelectorNormalized.afterRow s)).length - c20Len s) := by
    dsimp only [e, Shadow20.MergeCut.InteriorWindow.leaveF]
    unfold Shadow20.MixedFredCut425.leave20C Shadow20.leaveP20Red; dsimp only; rw [hK, hBef]
  have hfh : mcFHeadW e = e.left.leaveF.take (e.left.leaveF.length - c20Len s - 3 * cnt) := by
    change e.left.leaveF.take (e.left.leaveF.length - (mcFCloseW e).length - 3 * cnt) = _; rw [hcl]
  have hEq := fwd_leave_mid_readout_eq (wideBefPre s) (wideBefMid s) (wideBefSuf s)
    (Shadow20.WideSelectorNormalized.afterRow s) (Shadow20.barrel20 s false) (mcFFusedW e ++ mcFCloseW e)
    (c20Len s) (c20Len s) (3 * cnt) 70 219 275 hBefLen (by decide) (by decide) hbef (by omega) (by omega)
  have hEq' : readoutSwapAt (edgeFPos e.left).1 (edgeFPos e.left).2 (mcFHeadW e ++ (mcFFusedW e ++ mcFCloseW e)) =
      GateMirror.forward (wideBefPre s) ++
      readoutSwapAt (219 - 70) (275 - 70) (GateMirror.forward (wideBefMid s)) ++
      (GateMirror.forward (wideBefSuf s) ++ (mcFHeadW e ++ (mcFFusedW e ++ mcFCloseW e)).drop (Shadow20.WideSelectorNormalized.beforeRow s).length) := by
    change readoutSwapAt 219 275 _ = _
    rw [hfh, hlf, hBef]; exact hEq
  have hDef : edgeF0_UEC e =
      GateMirror.forward (wideBefPre s) ++ optFwdOf (.wide j) ++
      (GateMirror.forward (wideBefSuf s) ++ (mcFHeadW e ++ (mcFFusedW e ++ mcFCloseW e)).drop (Shadow20.WideSelectorNormalized.beforeRow s).length) := rfl
  rw [hDef]
  exact refPS_of_split3 hEq' hRef.toRefPS

private theorem end15_edgeF_uec (j : Fin 5) (r : Shadow20.MergeCut.InteriorWindow) (first cnt : Nat)
    (hRef : RefP (optFwdOf (.end15 j)) (readoutSwapAt (169 - 55) (210 - 55) (GateMirror.forward (end15BefMid (Shadow15End.start15E j)))) 12)
    (hbef : 210 < 55 + (end15BefMid (Shadow15End.start15E j)).length)
    (hbnd : c15ELen (Shadow15End.start15E j) + 6 + 3 * cnt ≤ (end15AftMidSuf (Shadow15End.start15E j)).length) :
    let e : Shadow20.MergeCut.InteriorEdge := ⟨.end15 j, r, first, cnt⟩
    RefPS (edgeNewF_UEC e).flatten (edgeNewF_S e).flatten 12 0 := by
  intro e
  apply edgeNewF_UEC_of e
  set s := Shadow15End.start15E j
  have hcl : (mcFCloseW e).length = c15ELen s := by
    change (GateMirror.forward e.left.close).length = c15ELen s
    simp [e, Shadow20.MergeCut.InteriorWindow.close, GateMirror.forward, c15E_len, s]
  have hK : Shadow20.MixedFredCut425.K15E j = c15ELen s := by
    simp [Shadow20.MixedFredCut425.K15E, GateMirror.forward, c15E_len, s]
  have ⟨hBef, hBefLen⟩ := end15Bef_split s
  have hAft := end15Aft_split s
  have hAftLen : (end15AftMidSuf s).length ≤ (Shadow15End.afterRow15E s).length := by rw [hAft, List.length_append]; omega
  have hlf : e.left.leaveF =
      (GateMirror.forward (end15BefPre s ++ end15BefMid s ++ end15BefSuf s) ++
        Shadow15End.barrel15E s false ++ GateMirror.forward (Shadow15End.afterRow15E s)).take
          ((GateMirror.forward (end15BefPre s ++ end15BefMid s ++ end15BefSuf s) ++
            Shadow15End.barrel15E s false ++ GateMirror.forward (Shadow15End.afterRow15E s)).length - c15ELen s - 6) ++
      (GateMirror.forward (end15BefPre s ++ end15BefMid s ++ end15BefSuf s) ++
        Shadow15End.barrel15E s false ++ GateMirror.forward (Shadow15End.afterRow15E s)).drop
          ((GateMirror.forward (end15BefPre s ++ end15BefMid s ++ end15BefSuf s) ++
            Shadow15End.barrel15E s false ++ GateMirror.forward (Shadow15End.afterRow15E s)).length - c15ELen s) := by
    dsimp only [e, Shadow20.MergeCut.InteriorWindow.leaveF]
    unfold Shadow20.MixedFredCut425.leave15EC Shadow15End.leaveP15E; rw [hK, hBef]
  have hfh : mcFHeadW e = e.left.leaveF.take (e.left.leaveF.length - c15ELen s - 3 * cnt) := by
    change e.left.leaveF.take (e.left.leaveF.length - (mcFCloseW e).length - 3 * cnt) = _; rw [hcl]
  have hEq := fwd_leave_mid_readout_eq (end15BefPre s) (end15BefMid s) (end15BefSuf s)
    (Shadow15End.afterRow15E s) (Shadow15End.barrel15E s false) (mcFFusedW e ++ mcFCloseW e)
    (c15ELen s) (c15ELen s) (3 * cnt) 55 169 210 hBefLen (by decide) (by decide) hbef (by omega) (by omega)
  have hEq' : readoutSwapAt (edgeFPos e.left).1 (edgeFPos e.left).2 (mcFHeadW e ++ (mcFFusedW e ++ mcFCloseW e)) =
      GateMirror.forward (end15BefPre s) ++
      readoutSwapAt (169 - 55) (210 - 55) (GateMirror.forward (end15BefMid s)) ++
      (GateMirror.forward (end15BefSuf s) ++ (mcFHeadW e ++ (mcFFusedW e ++ mcFCloseW e)).drop (Shadow15End.beforeRow15E s).length) := by
    change readoutSwapAt 169 210 _ = _
    rw [hfh, hlf, hBef]; exact hEq
  have hDef : edgeF0_UEC e =
      GateMirror.forward (end15BefPre s) ++ optFwdOf (.end15 j) ++
      (GateMirror.forward (end15BefSuf s) ++ (mcFHeadW e ++ (mcFFusedW e ++ mcFCloseW e)).drop (Shadow15End.beforeRow15E s).length) := rfl
  rw [hDef]
  exact refPS_of_split3 hEq' hRef.toRefPS

-- Generic short / short7 / wide / end15 edge R lift theorems!
private theorem short_edgeR_uec (j : Fin 26) (hj24 : j.val ≤ 24) (hj7 : j.val ≠ 7)
    (r : Shadow20.MergeCut.InteriorWindow) (first cnt i0 j0 d : Nat)
    (hpos : edgeRPos (.short j) = (i0, j0))
    (hpre : (Shadow7.leaveClose (StairPacket.start j)).length ≤ i0)
    (hij : i0 + 3 ≤ j0)
    (hjLen : j0 + 6 + 3 * cnt < (shortAftMidSuf (StairPacket.start j)).length)
    (hRef : RefP (optRevOf (.short j))
      (let p := (Shadow7.leaveClose (StairPacket.start j)).length
       readoutSwapAt (i0 - p) (j0 - p) ((GateMirror.inverse (shortAftMidSuf (StairPacket.start j))).drop (p + 6 + 3 * cnt))) d) :
    let e : Shadow20.MergeCut.InteriorEdge := ⟨.short j, r, first, cnt⟩
    RefPS (edgeNewR_UEC e).flatten (edgeNewR_S e).flatten d 0 := by
  intro e
  apply edgeNewR_UEC_of e
  set s := StairPacket.start j
  have hcl : e.closeR.length = (Shadow7.leaveClose s).length := by
    change (GateMirror.inverse e.left.close).length = _; simp [e, Shadow20.MergeCut.InteriorWindow.close, hj7, GateMirror.inverse, s]
  have hK : Shadow20.MixedFredCut425.K15 j = (Shadow7.leaveClose s).length := by
    simp [Shadow20.MixedFredCut425.K15, GateMirror.forward, s]
  have hAft := shortAft_split s
  have hlr : e.left.leaveR =
      (GateMirror.inverse (shortAftPre s ++ shortAftMidSuf s) ++ CRTBarrel.barrel s true ++ GateMirror.inverse (CRTBarrel.before s)).take e.closeR.length ++
      (GateMirror.inverse (shortAftPre s ++ shortAftMidSuf s) ++ CRTBarrel.barrel s true ++ GateMirror.inverse (CRTBarrel.before s)).drop (e.closeR.length + 6) := by
    simp only [e, Shadow20.MergeCut.InteriorWindow.leaveR, hj7, ite_false, Shadow20.MixedFredCut425.unleave15C,
      hj24, ite_true, CRTBarrel.unleave, hK, hcl, ← hAft]; rfl
  have hEq := rev_unleave_mid_readout_eq (shortAftPre s) (shortAftMidSuf s) (CRTBarrel.before s)
    (CRTBarrel.barrel s true) e.closeR e.closeR.length (3 * cnt) i0 j0 (le_refl _) (by omega) hij hjLen
  have hEq' : readoutSwapAt (edgeRPos e.left).1 (edgeRPos e.left).2 (e.closeR ++ e.leaveTailR) =
      e.closeR ++
      readoutSwapAt (i0 - (Shadow7.leaveClose s).length) (j0 - (Shadow7.leaveClose s).length)
        ((GateMirror.inverse (shortAftMidSuf s)).drop ((Shadow7.leaveClose s).length + 6 + 3 * cnt)) ++
      (GateMirror.inverse (shortAftPre s) ++ (CRTBarrel.barrel s true ++ GateMirror.inverse (CRTBarrel.before s))) := by
    change readoutSwapAt (edgeRPos (.short j)).1 (edgeRPos (.short j)).2 (e.closeR ++ e.left.leaveR.drop (e.closeR.length + 3 * cnt)) = _
    rw [hpos, hlr]; simpa only [hcl] using hEq
  have hDef : edgeR2_UEC e = replRevShort s (optRevOf (.short j)) e.closeR (CRTBarrel.barrel s true) (CRTBarrel.before s) := by
    simp [edgeR2_UEC, e, hj7, s]
  rw [hDef]; unfold replRevShort
  exact refPS_of_split3 hEq' hRef.toRefPS

private theorem short7_edgeR_uec :
    let e : Shadow20.MergeCut.InteriorEdge := ⟨.short 7, .wide 0, 172, 10⟩
    RefPS (edgeNewR_UEC e).flatten (edgeNewR_S e).flatten 9 0 := by
  intro e
  apply edgeNewR_UEC_of e
  have hcl : e.closeR.length = Shadow20.leaveClose150To20.length := by
    change (GateMirror.inverse e.left.close).length = _; simp [e, Shadow20.MergeCut.InteriorWindow.close, GateMirror.inverse]
  have hK : Shadow20.MixedFredCut425.K150 = Shadow20.leaveClose150To20.length := by
    simp [Shadow20.MixedFredCut425.K150, GateMirror.forward]
  have hAft := aft150_split
  have hlr : e.left.leaveR =
      (GateMirror.inverse (aft150Pre ++ aft150MidSuf) ++ CRTBarrel.barrel 150 true ++ GateMirror.inverse (CRTBarrel.before 150)).take e.closeR.length ++
      (GateMirror.inverse (aft150Pre ++ aft150MidSuf) ++ CRTBarrel.barrel 150 true ++ GateMirror.inverse (CRTBarrel.before 150)).drop (e.closeR.length + 6) := by
    dsimp only [e, Shadow20.MergeCut.InteriorWindow.leaveR]; rw [if_pos (by decide)]
    unfold Shadow20.MixedFredCut425.unleave150C Shadow20.leaveInv150To20Red; rw [hK, hcl, hAft]
  have hpre : Shadow20.leaveClose150To20.length ≤ 651 := by rw [c150_len]; decide
  have hjLen : 674 + 6 + 30 < aft150MidSuf.length := by have := aft150MidSuf_ge; omega
  have hEq := rev_unleave_mid_readout_eq aft150Pre aft150MidSuf (CRTBarrel.before 150)
    (CRTBarrel.barrel 150 true) e.closeR e.closeR.length 30 651 674 (le_refl _) (by omega) (by decide) hjLen
  have hEq' : readoutSwapAt (edgeRPos e.left).1 (edgeRPos e.left).2 (e.closeR ++ e.leaveTailR) =
      e.closeR ++ zb_rev_short_150 ++
      (GateMirror.inverse aft150Pre ++ (CRTBarrel.barrel 150 true ++ GateMirror.inverse (CRTBarrel.before 150))) := by
    change readoutSwapAt 651 674 (e.closeR ++ e.left.leaveR.drop (e.closeR.length + 30)) = _
    rw [hlr]; simpa only [hcl, zb_rev_short_150] using hEq
  have hDef : edgeR2_UEC e = replRev150 opt_rev_short_150 e.closeR (CRTBarrel.barrel 150 true) (CRTBarrel.before 150) := rfl
  rw [hDef]; unfold replRev150
  exact refPS_of_split3 hEq' ref_rev_short_150.toRefPS

private theorem wide_edgeR_uec (j : Fin 10) (r : Shadow20.MergeCut.InteriorWindow) (first cnt i0 j0 d : Nat)
    (hpos : edgeRPos (.wide j) = (i0, j0))
    (hpre : (Shadow20.leaveClose20 (Shadow20.start20 j)).length ≤ i0)
    (hij : i0 + 3 ≤ j0)
    (hjLen : j0 + 6 + 3 * cnt < (wideAftMidSuf (Shadow20.start20 j)).length)
    (hRef : RefP (optRevOf (.wide j))
      (let p := (Shadow20.leaveClose20 (Shadow20.start20 j)).length
       readoutSwapAt (i0 - p) (j0 - p) ((GateMirror.inverse (wideAftMidSuf (Shadow20.start20 j))).drop (p + 6 + 3 * cnt))) d) :
    let e : Shadow20.MergeCut.InteriorEdge := ⟨.wide j, r, first, cnt⟩
    RefPS (edgeNewR_UEC e).flatten (edgeNewR_S e).flatten d 0 := by
  intro e
  apply edgeNewR_UEC_of e
  set s := Shadow20.start20 j
  have hcl : e.closeR.length = (Shadow20.leaveClose20 s).length := by
    change (GateMirror.inverse e.left.close).length = _; simp [e, Shadow20.MergeCut.InteriorWindow.close, GateMirror.inverse, s]
  have hK : Shadow20.MixedFredCut425.K20 j = (Shadow20.leaveClose20 s).length := by
    simp [Shadow20.MixedFredCut425.K20, GateMirror.forward, s]
  have hAft := wideAft_split s
  have hlr : e.left.leaveR =
      (GateMirror.inverse (wideAftPre s ++ wideAftMidSuf s) ++ Shadow20.barrel20 s true ++ GateMirror.inverse (Shadow20.WideSelectorNormalized.beforeRow s)).take e.closeR.length ++
      (GateMirror.inverse (wideAftPre s ++ wideAftMidSuf s) ++ Shadow20.barrel20 s true ++ GateMirror.inverse (Shadow20.WideSelectorNormalized.beforeRow s)).drop (e.closeR.length + 6) := by
    dsimp only [e, Shadow20.MergeCut.InteriorWindow.leaveR]
    unfold Shadow20.MixedFredCut425.unleave20C Shadow20.leaveInvP20Red; dsimp only; rw [hK, hcl, hAft]
  have hEq := rev_unleave_mid_readout_eq (wideAftPre s) (wideAftMidSuf s) (Shadow20.WideSelectorNormalized.beforeRow s)
    (Shadow20.barrel20 s true) e.closeR e.closeR.length (3 * cnt) i0 j0 (le_refl _) (by omega) hij hjLen
  have hEq' : readoutSwapAt (edgeRPos e.left).1 (edgeRPos e.left).2 (e.closeR ++ e.leaveTailR) =
      e.closeR ++
      readoutSwapAt (i0 - (Shadow20.leaveClose20 s).length) (j0 - (Shadow20.leaveClose20 s).length)
        ((GateMirror.inverse (wideAftMidSuf s)).drop ((Shadow20.leaveClose20 s).length + 6 + 3 * cnt)) ++
      (GateMirror.inverse (wideAftPre s) ++ (Shadow20.barrel20 s true ++ GateMirror.inverse (Shadow20.WideSelectorNormalized.beforeRow s))) := by
    change readoutSwapAt (edgeRPos (.wide j)).1 (edgeRPos (.wide j)).2 (e.closeR ++ e.left.leaveR.drop (e.closeR.length + 3 * cnt)) = _
    rw [hpos, hlr]; simpa only [hcl] using hEq
  have hDef : edgeR2_UEC e = replRevWide s (optRevOf (.wide j)) e.closeR (Shadow20.barrel20 s true) (Shadow20.WideSelectorNormalized.beforeRow s) := rfl
  rw [hDef]; unfold replRevWide
  exact refPS_of_split3 hEq' hRef.toRefPS

private theorem end15_edgeR_uec (j : Fin 5) (r : Shadow20.MergeCut.InteriorWindow) (first cnt i0 j0 d : Nat)
    (hpos : edgeRPos (.end15 j) = (i0, j0))
    (hpre : (Shadow15End.leaveClose15E (Shadow15End.start15E j)).length ≤ i0)
    (hij : i0 + 3 ≤ j0)
    (hjLen : j0 + 6 + 3 * cnt < (end15AftMidSuf (Shadow15End.start15E j)).length)
    (hRef : let s := Shadow15End.start15E j; let p := (Shadow15End.leaveClose15E s).length
      RefP (optRevOf (.end15 j) ++ (GateMirror.inverse (end15AftPre s) ++ (Shadow15End.barrel15E s true ++ GateMirror.inverse (end15BefMidSuf s))))
           (readoutSwapAt (i0 - p) (j0 - p) ((GateMirror.inverse (end15AftMidSuf s)).drop (p + 6 + 3 * cnt)) ++
             (GateMirror.inverse (end15AftPre s) ++ (Shadow15End.barrel15E s true ++ GateMirror.inverse (end15BefMidSuf s)))) d) :
    let e : Shadow20.MergeCut.InteriorEdge := ⟨.end15 j, r, first, cnt⟩
    RefPS (edgeNewR_UEC e).flatten (edgeNewR_S e).flatten d 0 := by
  intro e
  apply edgeNewR_UEC_of e
  set s := Shadow15End.start15E j
  have hcl : e.closeR.length = (Shadow15End.leaveClose15E s).length := by
    change (GateMirror.inverse e.left.close).length = _; simp [e, Shadow20.MergeCut.InteriorWindow.close, GateMirror.inverse, s]
  have hK : Shadow20.MixedFredCut425.K15E j = (Shadow15End.leaveClose15E s).length := by
    simp [Shadow20.MixedFredCut425.K15E, GateMirror.forward, s]
  have hAft := end15Aft_split s
  have hBefInv : GateMirror.inverse (Shadow15End.beforeRow15E s) =
      GateMirror.inverse (end15BefMidSuf s) ++ GateMirror.inverse (end15BefPre s) := by
    rw [end15Bef_split2 s]; simp [GateMirror.inverse, List.reverse_append, List.map_append]
  have hlr : e.left.leaveR =
      (GateMirror.inverse (end15AftPre s ++ end15AftMidSuf s) ++ Shadow15End.barrel15E s true ++ GateMirror.inverse (Shadow15End.beforeRow15E s)).take e.closeR.length ++
      (GateMirror.inverse (end15AftPre s ++ end15AftMidSuf s) ++ Shadow15End.barrel15E s true ++ GateMirror.inverse (Shadow15End.beforeRow15E s)).drop (e.closeR.length + 6) := by
    dsimp only [e, Shadow20.MergeCut.InteriorWindow.leaveR]
    unfold Shadow20.MixedFredCut425.unleave15EC Shadow15End.leaveInvP15E; rw [hK, hcl, hAft]
  have hEq := rev_unleave_mid_readout_eq (end15AftPre s) (end15AftMidSuf s) (Shadow15End.beforeRow15E s)
    (Shadow15End.barrel15E s true) e.closeR e.closeR.length (3 * cnt) i0 j0 (le_refl _) (by omega) hij hjLen
  have hEq' : readoutSwapAt (edgeRPos e.left).1 (edgeRPos e.left).2 (e.closeR ++ e.leaveTailR) =
      e.closeR ++
      (readoutSwapAt (i0 - (Shadow15End.leaveClose15E s).length) (j0 - (Shadow15End.leaveClose15E s).length)
        ((GateMirror.inverse (end15AftMidSuf s)).drop ((Shadow15End.leaveClose15E s).length + 6 + 3 * cnt)) ++
       (GateMirror.inverse (end15AftPre s) ++ (Shadow15End.barrel15E s true ++ GateMirror.inverse (end15BefMidSuf s)))) ++
      GateMirror.inverse (end15BefPre s) := by
    change readoutSwapAt (edgeRPos (.end15 j)).1 (edgeRPos (.end15 j)).2 (e.closeR ++ e.left.leaveR.drop (e.closeR.length + 3 * cnt)) = _
    rw [hpos, hlr]
    have h1 := hEq; rw [hBefInv] at h1
    rw [hcl] at h1 ⊢; rw [hBefInv]
    simpa only [List.append_assoc] using h1
  have hDef : edgeR2_UEC e = replRevEnd15 s (optRevOf (.end15 j)) e.closeR (Shadow15End.barrel15E s true) := rfl
  rw [hDef]; unfold replRevEnd15
  exact refPS_of_split3 hEq' hRef.toRefPS

-- Master lookup for ALL 21 `interiorEdges` (F & R)!
attribute [local irreducible] edgeNewF_UEC edgeNewF_S edgeNewR_UEC edgeNewR_S in
private theorem interiorEdges_F_uec : ∀ e ∈ Shadow20.MergeCut.interiorEdges,
    RefPS (edgeNewF_UEC e).flatten (edgeNewF_S e).flatten (edgeSaveF e) 0 := by
  intro e he
  simp only [Shadow20.MergeCut.interiorEdges, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact short_edgeF_uec 0 (by decide) (by decide) _ _ 7 ref_fwd_short_45 (shortBefMid_len_ok 45 (by decide)) (Nat.le_trans (by decide : c7Len 45 + 6 + 3 * 7 ≤ 294 + 6 + 21) (Nat.le_of_lt (shortAftMidSuf_len_ok (45, 294, 21) (by decide))))
  · exact short_edgeF_uec 1 (by decide) (by decide) _ _ 8 ref_fwd_short_60 (shortBefMid_len_ok 60 (by decide)) (Nat.le_trans (by decide : c7Len 60 + 6 + 3 * 8 ≤ 353 + 6 + 24) (Nat.le_of_lt (shortAftMidSuf_len_ok (60, 353, 24) (by decide))))
  · exact short_edgeF_uec 2 (by decide) (by decide) _ _ 7 ref_fwd_short_75 (shortBefMid_len_ok 75 (by decide)) (Nat.le_trans (by decide : c7Len 75 + 6 + 3 * 7 ≤ 399 + 6 + 21) (Nat.le_of_lt (shortAftMidSuf_len_ok (75, 399, 21) (by decide))))
  · exact short_edgeF_uec 3 (by decide) (by decide) _ _ 8 ref_fwd_short_90 (shortBefMid_len_ok 90 (by decide)) (Nat.le_trans (by decide : c7Len 90 + 6 + 3 * 8 ≤ 458 + 6 + 24) (Nat.le_of_lt (shortAftMidSuf_len_ok (90, 458, 24) (by decide))))
  · exact short_edgeF_uec 4 (by decide) (by decide) _ _ 7 ref_fwd_short_105 (shortBefMid_len_ok 105 (by decide)) (Nat.le_trans (by decide : c7Len 105 + 6 + 3 * 7 ≤ 504 + 6 + 21) (Nat.le_of_lt (shortAftMidSuf_len_ok (105, 504, 21) (by decide))))
  · exact short_edgeF_uec 5 (by decide) (by decide) _ _ 8 ref_fwd_short_120 (shortBefMid_len_ok 120 (by decide)) (Nat.le_trans (by decide : c7Len 120 + 6 + 3 * 8 ≤ 563 + 6 + 24) (Nat.le_of_lt (shortAftMidSuf_len_ok (120, 563, 24) (by decide))))
  · exact short_edgeF_uec 6 (by decide) (by decide) _ _ 7 ref_fwd_short_135 (shortBefMid_len_ok 135 (by decide)) (Nat.le_trans (by decide : c7Len 135 + 6 + 3 * 7 ≤ 609 + 6 + 21) (Nat.le_of_lt (shortAftMidSuf_len_ok (135, 609, 21) (by decide))))
  · exact short7_edgeF_uec
  · exact wide_edgeF_uec 0 _ _ 10 ref_fwd_wide_165 (wideBefMid_len_ok 165 (by decide)) (Nat.le_trans (by decide : c20Len 165 + 6 + 3 * 10 ≤ 759 + 6 + 30) (Nat.le_of_lt (wideAftMidSuf_len_ok (165, 759, 30) (by decide))))
  · exact wide_edgeF_uec 1 _ _ 10 ref_fwd_wide_185 (wideBefMid_len_ok 185 (by decide)) (Nat.le_trans (by decide : c20Len 185 + 6 + 3 * 10 ≤ 829 + 6 + 30) (Nat.le_of_lt (wideAftMidSuf_len_ok (185, 829, 30) (by decide))))
  · exact wide_edgeF_uec 2 _ _ 10 ref_fwd_wide_205 (wideBefMid_len_ok 205 (by decide)) (Nat.le_trans (by decide : c20Len 205 + 6 + 3 * 10 ≤ 892 + 6 + 30) (Nat.le_of_lt (wideAftMidSuf_len_ok (205, 892, 30) (by decide))))
  · exact wide_edgeF_uec 3 _ _ 10 ref_fwd_wide_225 (wideBefMid_len_ok 225 (by decide)) (Nat.le_trans (by decide : c20Len 225 + 6 + 3 * 10 ≤ 962 + 6 + 30) (Nat.le_of_lt (wideAftMidSuf_len_ok (225, 962, 30) (by decide))))
  · exact wide_edgeF_uec 4 _ _ 10 ref_fwd_wide_245 (wideBefMid_len_ok 245 (by decide)) (Nat.le_trans (by decide : c20Len 245 + 6 + 3 * 10 ≤ 965 + 6 + 30) (Nat.le_of_lt (wideAftMidSuf_len_ok (245, 965, 30) (by decide))))
  · exact wide_edgeF_uec 5 _ _ 10 ref_fwd_wide_265 (wideBefMid_len_ok 265 (by decide)) (Nat.le_trans (by decide : c20Len 265 + 6 + 3 * 10 ≤ 895 + 6 + 30) (Nat.le_of_lt (wideAftMidSuf_len_ok (265, 895, 30) (by decide))))
  · exact wide_edgeF_uec 6 _ _ 10 ref_fwd_wide_285 (wideBefMid_len_ok 285 (by decide)) (Nat.le_trans (by decide : c20Len 285 + 6 + 3 * 10 ≤ 829 + 6 + 30) (Nat.le_of_lt (wideAftMidSuf_len_ok (285, 829, 30) (by decide))))
  · exact wide_edgeF_uec 7 _ _ 10 ref_fwd_wide_305 (wideBefMid_len_ok 305 (by decide)) (Nat.le_trans (by decide : c20Len 305 + 6 + 3 * 10 ≤ 759 + 6 + 30) (Nat.le_of_lt (wideAftMidSuf_len_ok (305, 759, 30) (by decide))))
  · exact wide_edgeF_uec 8 _ _ 10 ref_fwd_wide_325 (wideBefMid_len_ok 325 (by decide)) (Nat.le_trans (by decide : c20Len 325 + 6 + 3 * 10 ≤ 689 + 6 + 30) (Nat.le_of_lt (wideAftMidSuf_len_ok (325, 689, 30) (by decide))))
  · exact wide_edgeF_uec 9 _ _ 8 ref_fwd_wide_345 (wideBefMid_len_ok 345 (by decide)) (Nat.le_trans (by decide : c20Len 345 + 6 + 3 * 8 ≤ 613 + 6 + 24) (Nat.le_of_lt (wideAftMidSuf_len_ok (345, 613, 24) (by decide))))
  · exact end15_edgeF_uec 0 _ _ 7 ref_fwd_end15_365 (end15BefMid_len_ok 365 (by decide)) (Nat.le_trans (by decide : c15ELen 365 + 6 + 3 * 7 ≤ 543 + 6 + 21) (Nat.le_of_lt (end15AftMidSuf_len_ok (365, 543, 21) (by decide))))
  · exact end15_edgeF_uec 1 _ _ 8 ref_fwd_end15_380 (end15BefMid_len_ok 380 (by decide)) (Nat.le_trans (by decide : c15ELen 380 + 6 + 3 * 8 ≤ 497 + 6 + 24) (Nat.le_of_lt (end15AftMidSuf_len_ok (380, 497, 24) (by decide))))
  · exact end15_edgeF_uec 2 _ _ 7 ref_fwd_end15_395 (end15BefMid_len_ok 395 (by decide)) (Nat.le_trans (by decide : c15ELen 395 + 6 + 3 * 7 ≤ 438 + 6 + 21) (Nat.le_of_lt (end15AftMidSuf_len_ok (395, 438, 21) (by decide))))

attribute [local irreducible] edgeNewF_UEC edgeNewF_S edgeNewR_UEC edgeNewR_S in
private theorem interiorEdges_R_uec : ∀ e ∈ Shadow20.MergeCut.interiorEdges,
    RefPS (edgeNewR_UEC e).flatten (edgeNewR_S e).flatten (edgeSaveR e) 0 := by
  intro e he
  simp only [Shadow20.MergeCut.interiorEdges, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact short_edgeR_uec 0 (by decide) (by decide) _ _ 7 277 294 6 rfl (by rw [c7_len]; decide) (by decide) (shortAftMidSuf_len_ok (45, 294, 21) (by decide)) ref_rev_short_45
  · exact short_edgeR_uec 1 (by decide) (by decide) _ _ 8 334 353 7 rfl (by rw [c7_len]; decide) (by decide) (shortAftMidSuf_len_ok (60, 353, 24) (by decide)) ref_rev_short_60
  · exact short_edgeR_uec 2 (by decide) (by decide) _ _ 7 382 399 6 rfl (by rw [c7_len]; decide) (by decide) (shortAftMidSuf_len_ok (75, 399, 21) (by decide)) ref_rev_short_75
  · exact short_edgeR_uec 3 (by decide) (by decide) _ _ 8 439 458 7 rfl (by rw [c7_len]; decide) (by decide) (shortAftMidSuf_len_ok (90, 458, 24) (by decide)) ref_rev_short_90
  · exact short_edgeR_uec 4 (by decide) (by decide) _ _ 7 487 504 6 rfl (by rw [c7_len]; decide) (by decide) (shortAftMidSuf_len_ok (105, 504, 21) (by decide)) ref_rev_short_105
  · exact short_edgeR_uec 5 (by decide) (by decide) _ _ 8 544 563 7 rfl (by rw [c7_len]; decide) (by decide) (shortAftMidSuf_len_ok (120, 563, 24) (by decide)) ref_rev_short_120
  · exact short_edgeR_uec 6 (by decide) (by decide) _ _ 7 592 609 6 rfl (by rw [c7_len]; decide) (by decide) (shortAftMidSuf_len_ok (135, 609, 21) (by decide)) ref_rev_short_135
  · exact short7_edgeR_uec
  · exact wide_edgeR_uec 0 _ _ 10 736 759 9 rfl (by rw [c20_len]; decide) (by decide) (wideAftMidSuf_len_ok (165, 759, 30) (by decide)) ref_rev_wide_165
  · exact wide_edgeR_uec 1 _ _ 10 806 829 9 rfl (by rw [c20_len]; decide) (by decide) (wideAftMidSuf_len_ok (185, 829, 30) (by decide)) ref_rev_wide_185
  · exact wide_edgeR_uec 2 _ _ 10 869 892 9 rfl (by rw [c20_len]; decide) (by decide) (wideAftMidSuf_len_ok (205, 892, 30) (by decide)) ref_rev_wide_205
  · exact wide_edgeR_uec 3 _ _ 10 939 962 9 rfl (by rw [c20_len]; decide) (by decide) (wideAftMidSuf_len_ok (225, 962, 30) (by decide)) ref_rev_wide_225
  · exact wide_edgeR_uec 4 _ _ 10 942 965 9 rfl (by rw [c20_len]; decide) (by decide) (wideAftMidSuf_len_ok (245, 965, 30) (by decide)) ref_rev_wide_245
  · exact wide_edgeR_uec 5 _ _ 10 872 895 9 rfl (by rw [c20_len]; decide) (by decide) (wideAftMidSuf_len_ok (265, 895, 30) (by decide)) ref_rev_wide_265
  · exact wide_edgeR_uec 6 _ _ 10 806 829 9 rfl (by rw [c20_len]; decide) (by decide) (wideAftMidSuf_len_ok (285, 829, 30) (by decide)) ref_rev_wide_285
  · exact wide_edgeR_uec 7 _ _ 10 736 759 9 rfl (by rw [c20_len]; decide) (by decide) (wideAftMidSuf_len_ok (305, 759, 30) (by decide)) ref_rev_wide_305
  · exact wide_edgeR_uec 8 _ _ 10 666 689 9 rfl (by rw [c20_len]; decide) (by decide) (wideAftMidSuf_len_ok (325, 689, 30) (by decide)) ref_rev_wide_325
  · exact wide_edgeR_uec 9 _ _ 8 594 613 7 rfl (by rw [c20_len]; decide) (by decide) (wideAftMidSuf_len_ok (345, 613, 24) (by decide)) ref_rev_wide_345
  · exact end15_edgeR_uec 0 _ _ 7 526 543 7 rfl (by rw [c15E_len]; decide) (by decide) (end15AftMidSuf_len_ok (365, 543, 21) (by decide)) ref_full_rev_end15_365
  · exact end15_edgeR_uec 1 _ _ 8 478 497 8 rfl (by rw [c15E_len]; decide) (by decide) (end15AftMidSuf_len_ok (380, 497, 24) (by decide)) ref_full_rev_end15_380
  · exact end15_edgeR_uec 2 _ _ 7 421 438 7 rfl (by rw [c15E_len]; decide) (by decide) (end15AftMidSuf_len_ok (395, 438, 21) (by decide)) ref_full_rev_end15_395

/-! ## Section 5: Named Gadgets (`interiorPrefixF`, `portalCM450`, `leave15EC_*`, `leaveX`, `edge34P`, `edge45P`, `leaveXE5`, `unleaveXE5`) -/

private def interiorPrefixF_UEC (d : Bool) : List Program :=
  match Shadow20.MergeCut.interiorPrefixF d with
  | _ :: rest => opt_portalC45 :: rest
  | [] => []

private theorem interiorPrefixF_UEC_ref (d : Bool) :
    RefPS (interiorPrefixF_UEC d).flatten (interiorPrefixF_S d).flatten 13 0 := by
  unfold interiorPrefixF_UEC interiorPrefixF_S Shadow20.MergeCut.interiorPrefixF
  simp only [List.flatten_cons]
  exact ref_portalC45.toRefPS.appR _

private def leave15EC_e0_cut7_UEC : Program :=
  replFwd (end15BefPre 365) (end15BefSuf 365) (Shadow15End.beforeRow15E 365).length opt_fwd_end15_365 leave15EC_e0_cut7

private def leave15EC_e2_cut7_UEC : Program :=
  replFwd (end15BefPre 395) (end15BefSuf 395) (Shadow15End.beforeRow15E 395).length opt_fwd_end15_395 leave15EC_e2_cut7

private def leaveX_UEC : Program :=
  replFwd (end15BefPre 410) (end15BefSuf 410) (Shadow15End.beforeRow15E 410).length opt_fwd_end15_410 Shadow20.MergeCut.leaveX

private def unleave15EC_e0_cut7_UEC : Program :=
  let pre := (Shadow20.MixedFredCut425.unleave15EC Shadow20.MixedWindow425.e0).take (Shadow20.MixedFredCut425.K15E Shadow20.MixedWindow425.e0)
  replRevEnd15 365 opt_rev_end15_365 pre (Shadow15End.barrel15E 365 true)

private def unleave15EC_e2_cut7_UEC : Program :=
  let pre := (Shadow20.MixedFredCut425.unleave15EC Shadow20.MixedWindow425.e2).take (Shadow20.MixedFredCut425.K15E Shadow20.MixedWindow425.e2)
  replRevEnd15 395 opt_rev_end15_395 pre (Shadow15End.barrel15E 395 true)

private def unleaveX_UEC : Program :=
  replRevEnd15 410 opt_rev_end15_410 Shadow20.MergeCut.unA (Shadow15End.barrel15E 410 true)

private def edge34P_newF_UEC : List Program :=
  match Shadow20.MergeCut.edge34P.newF with
  | f0 :: rest => replFwd (end15BefPre 410) (end15BefSuf 410) (Shadow15End.beforeRow15E 410).length opt_fwd_end15_410 f0 :: rest
  | [] => []

private def edge34P_newR_UEC : List Program :=
  match Shadow20.MergeCut.edge34P.newR with
  | [r0, r1, _] => [r0, r1, replRevEnd15 410 opt_rev_end15_410 Shadow20.MergeCut.edge34P.closeR (Shadow15End.barrel15E 410 true)]
  | xs => xs

private def edge45P_newF_UEC : List Program :=
  match Shadow20.MergeCut_h31.edge45P_h31.newF with
  | f0 :: rest => replFwd (end15BefPre 425) (end15BefSuf 425) (Shadow15End.beforeRow15E 425).length opt_fwd_end15_425 f0 :: rest
  | [] => []

private def edge45P_newR_UEC : List Program :=
  match Shadow20.MergeCut_h31.edge45P_h31.newR with
  | [r0, r1, _] =>
    [r0, r1, Shadow20.MergeCut_h31.edge45P_h31.closeR ++
      (opt_rev_e4_h31 ++ (zb_rev_e4_mid ++ (Shadow15End.barrel15E 425 true ++ zb_rev_end15_bef_425))) ++
      GateMirror.inverse (end15BefPre 425)]
  | xs => xs

private def leaveXE5_UEC : Program :=
  GateMirror.forward e5BefPre ++ opt_fwd_e5 ++
    (ccxToCxAt 2299 false Shadow20.MergeCut_h31.leaveXE5_h31).drop Shadow10End_h31.beforeE5.length

private def unleaveXE5_UEC : Program :=
  (opt_rev_e5_head ++ (zb_rev_e5_mid ++ (Shadow10End_h31.barrelE5 true ++ opt_rev_e5_bef))) ++
    GateMirror.inverse e5BefPre

-- Helper for named `end15` forward cuts (`leave15EC_e0_cut7`, `leave15EC_e2_cut7`, `leaveX`, `edge34P`, `edge45P`)
private theorem named_end15_F_split (j : Fin 5) (aft : List GateMirror.Gate) (tail : Program) (k1 k2 c2 : Nat)
    (P : Program)
    (hP : let s := Shadow15End.start15E j
      let L := GateMirror.forward (Shadow15End.beforeRow15E s) ++ Shadow15End.barrel15E s false ++ GateMirror.forward aft
      let leaveC := L.take (L.length - k1 - 6) ++ L.drop (L.length - k1)
      P = leaveC.take (leaveC.length - k2 - c2) ++ tail)
    (h1 : k1 + 6 ≤ aft.length) (h2 : 6 + k2 + c2 ≤ aft.length)
    (hbef : 210 < 55 + (end15BefMid (Shadow15End.start15E j)).length) :
    let s := Shadow15End.start15E j
    readoutSwapAt 169 210 P =
      GateMirror.forward (end15BefPre s) ++
      readoutSwapAt (169 - 55) (210 - 55) (GateMirror.forward (end15BefMid s)) ++
      (GateMirror.forward (end15BefSuf s) ++ P.drop (Shadow15End.beforeRow15E s).length) := by
  intro s
  have ⟨hBef, hBefLen⟩ := end15Bef_split s
  have hEq := fwd_leave_mid_readout_eq (end15BefPre s) (end15BefMid s) (end15BefSuf s) aft
    (Shadow15End.barrel15E s false) tail k1 k2 c2 55 169 210 hBefLen (by decide) (by decide) hbef h1 h2
  rw [hP, hBef]; exact hEq

private theorem named_end15_F_uec (j : Fin 5) (aft : List GateMirror.Gate) (tail : Program) (k1 k2 c2 : Nat)
    (P : Program)
    (hP : let s := Shadow15End.start15E j
      let L := GateMirror.forward (Shadow15End.beforeRow15E s) ++ Shadow15End.barrel15E s false ++ GateMirror.forward aft
      let leaveC := L.take (L.length - k1 - 6) ++ L.drop (L.length - k1)
      P = leaveC.take (leaveC.length - k2 - c2) ++ tail)
    (h1 : k1 + 6 ≤ aft.length) (h2 : 6 + k2 + c2 ≤ aft.length)
    (hRef : RefP (optFwdOf (.end15 j)) (readoutSwapAt (169 - 55) (210 - 55) (GateMirror.forward (end15BefMid (Shadow15End.start15E j)))) 12)
    (hbef : 210 < 55 + (end15BefMid (Shadow15End.start15E j)).length) :
    let s := Shadow15End.start15E j
    RefPS (replFwd (end15BefPre s) (end15BefSuf s) (Shadow15End.beforeRow15E s).length (optFwdOf (.end15 j)) P)
          (readoutSwapAt 169 210 P) 12 0 :=
  refPS_of_split3 (named_end15_F_split j aft tail k1 k2 c2 P hP h1 h2 hbef) hRef.toRefPS

private theorem leave15EC_e0_cut7_UEC_ref : RefPS leave15EC_e0_cut7_UEC leave15EC_e0_cut7_S 12 0 := by
  have hAft := end15Aft_split 365
  have hAftLen : (end15AftMidSuf 365).length ≤ (Shadow15End.afterRow15E 365).length := by rw [hAft, List.length_append]; omega
  have hb := end15AftMidSuf_len_ok (365, 543, 21) (by decide); dsimp only at hb
  have hc : c15ELen 365 + 6 + 21 ≤ 543 + 6 + 21 := by decide
  have hK : Shadow20.MixedFredCut425.K15E Shadow20.MixedWindow425.e0 = c15ELen 365 := by
    simp [Shadow20.MixedFredCut425.K15E, Shadow20.MixedWindow425.e0, Shadow15End.start15E, GateMirror.forward, c15E_len]
  refine named_end15_F_uec ⟨0, by decide⟩ (Shadow15End.afterRow15E 365) _ (c15ELen 365) (c15ELen 365) 21 leave15EC_e0_cut7
    (by unfold leave15EC_e0_cut7 Shadow20.MixedFredCut425.leave15EC Shadow15End.leaveP15E; rw [hK]; rfl)
    (by omega) (by omega)
    ref_fwd_end15_365 (end15BefMid_len_ok 365 (by decide))

private theorem edge34P_newF_UEC_ref : RefPS edge34P_newF_UEC.flatten edge34P_newF_S.flatten 12 0 := by
  unfold edge34P_newF_UEC edge34P_newF_S Shadow20.MergeCut.PEdge.newF
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
  have hAft := end15Aft_split 410
  have hAftLen : (end15AftMidSuf 410).length ≤ (Shadow15End.afterRow15E 410).length := by rw [hAft, List.length_append]; omega
  have hb := end15AftMidSuf_len_ok (410, 392, 24) (by decide); dsimp only at hb
  have hc : c15ELen 410 + 6 + 24 ≤ 392 + 6 + 24 := by decide
  refine (named_end15_F_uec Shadow20.MixedWindow425.e3 (Shadow15End.afterRow15E 410) _ (c15ELen 410) (c15ELen 410) 24 _
    (by
      have hK : Shadow20.MixedFredCut425.K15E Shadow20.MixedWindow425.e3 = c15ELen 410 := by
        simp [Shadow20.MixedFredCut425.K15E, Shadow20.MixedWindow425.e3, Shadow15End.start15E, GateMirror.forward, c15E_len]
      have hcl : Shadow20.MergeCut.edge34P.fClose.length = c15ELen 410 := by
        simp [Shadow20.MergeCut.PEdge.fClose, Shadow20.MergeCut.edge34P, GateMirror.forward, c15E_len, Shadow15End.start15E, Shadow20.MixedWindow425.e3]
      simp only [Shadow20.MergeCut.PEdge.fHead, Shadow20.MergeCut.PEdge.fCut, hcl]
      change (Shadow20.MixedFredCut425.leave15EC Shadow20.MixedWindow425.e3).take
          ((Shadow20.MixedFredCut425.leave15EC Shadow20.MixedWindow425.e3).length - c15ELen 410 - 24) ++ _ = _
      unfold Shadow20.MixedFredCut425.leave15EC Shadow15End.leaveP15E; rw [hK]; rfl)
    (by omega) (by omega)
    ref_fwd_end15_410 (end15BefMid_len_ok 410 (by decide))).appR _

private theorem edge45P_newF_UEC_ref : RefPS edge45P_newF_UEC.flatten edge45P_newF_S.flatten 12 0 := by
  unfold edge45P_newF_UEC edge45P_newF_S Shadow20.MergeCut.PEdge.newF
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
  have hAft := e4Aft_split
  have hAftLen : e4AftMidSuf.length ≤ Shadow15End.E4_h31.afterRowE4.length := by rw [hAft, List.length_append]; omega
  have hb := e4AftMidSuf_len_ok
  have hK : Shadow15End.E4_h31.KE4 = 121 := by decide
  refine (named_end15_F_uec Shadow20.MixedWindow425.e4 Shadow15End.E4_h31.afterRowE4 _ Shadow15End.E4_h31.KE4 Shadow15End.E4_h31.KE4 15 _
    (by
      have hcl : Shadow20.MergeCut_h31.edge45P_h31.fClose.length = Shadow15End.E4_h31.KE4 := by
        simp [Shadow20.MergeCut.PEdge.fClose, Shadow20.MergeCut_h31.edge45P_h31, Shadow15End.E4_h31.KE4]
      simp only [Shadow20.MergeCut.PEdge.fHead, Shadow20.MergeCut.PEdge.fCut, hcl]
      change Shadow15End.E4_h31.leaveE4C_h31.take
          (Shadow15End.E4_h31.leaveE4C_h31.length - Shadow15End.E4_h31.KE4 - 15) ++ _ = _
      unfold Shadow15End.E4_h31.leaveE4C_h31 Shadow15End.E4_h31.leaveE4_h31; rfl)
    (by omega) (by omega) ref_fwd_end15_425 (end15BefMid_len_ok 425 (by decide))).appR _

private theorem leaveXE5_UEC_ref : RefPS leaveXE5_UEC leaveXE5_S 8 0 := by
  have ⟨hBef, hBefLen⟩ := e5Bef_split
  have hAft := e5Aft_split
  have hAftLen : e5AftMidSuf.length ≤ Shadow10End_h31.afterPartE5.length := by rw [hAft, List.length_append]; omega
  have hb := e5AftMidSuf_len_ok
  have hK : Shadow20.MixedWindow450_h31.KE5_h31 = 84 := by decide
  have hBefTotal : Shadow10End_h31.beforeE5.length = 376 := by
    have : e5BefMidSuf.length = 316 := by decide +kernel
    rw [hBef, List.length_append, hBefLen, this]
  -- Strip `ccxToCxAt 2299` first (since 376 ≤ 2299!)
  have hPtake : Shadow20.MergeCut_h31.leaveXE5_h31.take Shadow10End_h31.beforeE5.length =
      GateMirror.forward Shadow10End_h31.beforeE5 := by
    set L := GateMirror.forward Shadow10End_h31.beforeE5 ++ Shadow10End_h31.barrelE5 false ++ GateMirror.forward Shadow10End_h31.afterPartE5
    have hLf : (GateMirror.forward Shadow10End_h31.beforeE5).length = 376 := by simp [GateMirror.forward, hBefTotal]
    have hLa : (GateMirror.forward Shadow10End_h31.afterPartE5).length = Shadow10End_h31.afterPartE5.length := by simp [GateMirror.forward]
    have hLlen : L.length = 376 + (Shadow10End_h31.barrelE5 false).length + Shadow10End_h31.afterPartE5.length := by
      simp [L, hLf, hLa, Nat.add_assoc]
    have hCeq : Shadow20.MixedWindow450_h31.leaveE5C_h31 =
        L.take (L.length - 84 - 6) ++ L.drop (L.length - 84) := by
      unfold Shadow20.MixedWindow450_h31.leaveE5C_h31 Shadow10End_h31.leaveE5; rw [hK]
    have hClen : Shadow20.MixedWindow450_h31.leaveE5C_h31.length = L.length - 6 := by
      rw [hCeq]; exact length_cut_mid L 84 6 (by omega)
    unfold Shadow20.MergeCut_h31.leaveXE5_h31 Shadow20.MergeCut_h31.leaveAE5_h31 Shadow20.MergeCut_h31.leaveA_lenE5_h31
    rw [hK, List.take_append_of_le_length (by rw [List.length_take]; omega),
        List.take_take, Nat.min_eq_left (by omega), hCeq,
        List.take_append_of_le_length (by rw [List.length_take]; omega),
        List.take_take, Nat.min_eq_left (by omega)]
    have hL2 : L = GateMirror.forward Shadow10End_h31.beforeE5 ++ (Shadow10End_h31.barrelE5 false ++ GateMirror.forward Shadow10End_h31.afterPartE5) := by
      simp [L, List.append_assoc]
    rw [hL2, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hXeq : Shadow20.MergeCut_h31.leaveXE5_h31 =
      GateMirror.forward Shadow10End_h31.beforeE5 ++ Shadow20.MergeCut_h31.leaveXE5_h31.drop Shadow10End_h31.beforeE5.length := by
    rw [← hPtake, List.take_append_drop]
  have hCcx : ccxToCxAt 2299 false Shadow20.MergeCut_h31.leaveXE5_h31 =
      GateMirror.forward Shadow10End_h31.beforeE5 ++
      (ccxToCxAt 2299 false Shadow20.MergeCut_h31.leaveXE5_h31).drop Shadow10End_h31.beforeE5.length := by
    have h0 : ccxToCxAt 2299 false Shadow20.MergeCut_h31.leaveXE5_h31 =
        GateMirror.forward Shadow10End_h31.beforeE5 ++
        ccxToCxAt (2299 - (GateMirror.forward Shadow10End_h31.beforeE5).length) false
          (Shadow20.MergeCut_h31.leaveXE5_h31.drop Shadow10End_h31.beforeE5.length) := by
      conv_lhs => rw [hXeq]
      exact ccxToCxAt_append_right (by simp [GateMirror.forward, hBefTotal])
    rw [h0]; congr 1
    rw [List.drop_append_of_le_length (by simp [GateMirror.forward])]
    simp [GateMirror.forward]
  have hEq : leaveXE5_S =
      GateMirror.forward e5BefPre ++ zb_fwd_e5 ++
      (ccxToCxAt 2299 false Shadow20.MergeCut_h31.leaveXE5_h31).drop Shadow10End_h31.beforeE5.length := by
    unfold leaveXE5_S zb_fwd_e5
    conv_lhs => rw [hCcx]
    have hf : GateMirror.forward Shadow10End_h31.beforeE5 = GateMirror.forward e5BefPre ++ GateMirror.forward e5BefMidSuf := by
      rw [hBef]; simp [GateMirror.forward, List.map_append]
    rw [hf, List.append_assoc, readoutSwapAt_append_right (by simp [GateMirror.forward, hBefLen]) (by decide)]
    have hPreLen : (GateMirror.forward e5BefPre).length = 60 := by simp [GateMirror.forward, hBefLen]
    rw [hPreLen, readoutSwapAt_append_left (by decide) (by have := e5BefMidSuf_len_ok; simp [GateMirror.forward]; omega), List.append_assoc]
  exact refPS_of_split3 hEq ref_fwd_e5.toRefPS

-- Named `end15` reverse cuts (`unleave15EC_e0_cut7`, `unleave15EC_e2_cut7`, `unleaveX`, `edge34P`, `edge45P`, `unleaveXE5`)
private theorem named_end15_R_uec (j : Fin 5) (pre : Program) (shift i0 j0 d : Nat)
    (hpreLen : pre.length = (Shadow15End.leaveClose15E (Shadow15End.start15E j)).length)
    (hpre : (Shadow15End.leaveClose15E (Shadow15End.start15E j)).length ≤ i0)
    (hij : i0 + 3 ≤ j0)
    (hjLen : j0 + 6 + shift < (end15AftMidSuf (Shadow15End.start15E j)).length)
    (hRef : let s := Shadow15End.start15E j; let p := (Shadow15End.leaveClose15E s).length
      RefP (optRevOf (.end15 j) ++ (GateMirror.inverse (end15AftPre s) ++ (Shadow15End.barrel15E s true ++ GateMirror.inverse (end15BefMidSuf s))))
           (readoutSwapAt (i0 - p) (j0 - p) ((GateMirror.inverse (end15AftMidSuf s)).drop (p + 6 + shift)) ++
             (GateMirror.inverse (end15AftPre s) ++ (Shadow15End.barrel15E s true ++ GateMirror.inverse (end15BefMidSuf s)))) d) :
    let s := Shadow15End.start15E j
    let U := Shadow20.MixedFredCut425.unleave15EC j
    RefPS (replRevEnd15 s (optRevOf (.end15 j)) pre (Shadow15End.barrel15E s true))
          (readoutSwapAt i0 j0 (pre ++ U.drop (pre.length + shift))) d 0 := by
  intro s U
  have hK : Shadow20.MixedFredCut425.K15E j = (Shadow15End.leaveClose15E s).length := by
    simp [Shadow20.MixedFredCut425.K15E, GateMirror.forward, s]
  have hAft := end15Aft_split s
  have hBefInv : GateMirror.inverse (Shadow15End.beforeRow15E s) =
      GateMirror.inverse (end15BefMidSuf s) ++ GateMirror.inverse (end15BefPre s) := by
    rw [end15Bef_split2 s]; simp [GateMirror.inverse, List.reverse_append, List.map_append]
  have hU : U =
      (GateMirror.inverse (end15AftPre s ++ end15AftMidSuf s) ++ Shadow15End.barrel15E s true ++ GateMirror.inverse (Shadow15End.beforeRow15E s)).take pre.length ++
      (GateMirror.inverse (end15AftPre s ++ end15AftMidSuf s) ++ Shadow15End.barrel15E s true ++ GateMirror.inverse (Shadow15End.beforeRow15E s)).drop (pre.length + 6) := by
    dsimp only [U]; unfold Shadow20.MixedFredCut425.unleave15EC Shadow15End.leaveInvP15E; rw [hK, ← hpreLen, hAft]
  have hEq := rev_unleave_mid_readout_eq (end15AftPre s) (end15AftMidSuf s) (Shadow15End.beforeRow15E s)
    (Shadow15End.barrel15E s true) pre pre.length shift i0 j0 (le_refl _) (by omega) hij hjLen
  have hEq' : readoutSwapAt i0 j0 (pre ++ U.drop (pre.length + shift)) =
      pre ++
      (readoutSwapAt (i0 - (Shadow15End.leaveClose15E s).length) (j0 - (Shadow15End.leaveClose15E s).length)
        ((GateMirror.inverse (end15AftMidSuf s)).drop ((Shadow15End.leaveClose15E s).length + 6 + shift)) ++
       (GateMirror.inverse (end15AftPre s) ++ (Shadow15End.barrel15E s true ++ GateMirror.inverse (end15BefMidSuf s)))) ++
      GateMirror.inverse (end15BefPre s) := by
    rw [hU]
    have h1 := hEq; rw [hBefInv] at h1
    rw [hpreLen] at h1 ⊢; rw [hBefInv]
    simpa only [List.append_assoc] using h1
  unfold replRevEnd15
  exact refPS_of_split3 hEq' hRef.toRefPS

private theorem unleave15EC_e0_cut7_UEC_ref : RefPS unleave15EC_e0_cut7_UEC unleave15EC_e0_cut7_S 7 0 := by
  have hK : Shadow20.MixedFredCut425.K15E Shadow20.MixedWindow425.e0 = (Shadow15End.leaveClose15E 365).length := by
    simp [Shadow20.MixedFredCut425.K15E, Shadow20.MixedWindow425.e0, Shadow15End.start15E, GateMirror.forward]
  have hAftLen : (end15AftMidSuf 365).length ≤ (Shadow15End.afterRow15E 365).length := by
    rw [end15Aft_split 365, List.length_append]; omega
  have hb := end15AftMidSuf_len_ok (365, 543, 21) (by decide); dsimp only at hb
  set pre := (Shadow20.MixedFredCut425.unleave15EC Shadow20.MixedWindow425.e0).take (Shadow20.MixedFredCut425.K15E Shadow20.MixedWindow425.e0)
  have hpreL : pre.length = (Shadow15End.leaveClose15E 365).length := by
    dsimp only [pre]; unfold Shadow20.MixedFredCut425.unleave15EC Shadow15End.leaveInvP15E
    have hs : Shadow15End.start15E Shadow20.MixedWindow425.e0 = 365 := rfl
    rw [hK, hs, List.length_take, List.length_append, List.length_take, List.length_append, List.length_append,
        GateMirror.inverse, List.length_reverse, List.length_map]
    have hc : (Shadow15End.leaveClose15E 365).length ≤ 526 := by rw [c15E_len]; decide
    omega
  have hpk : pre.length = Shadow20.MixedFredCut425.K15E Shadow20.MixedWindow425.e0 := hpreL.trans hK.symm
  have h0 := named_end15_R_uec Shadow20.MixedWindow425.e0 pre 21 526 543 7 hpreL (by rw [c15E_len]; decide) (by decide) hb ref_full_rev_end15_365
  unfold unleave15EC_e0_cut7_UEC unleave15EC_e0_cut7_S unleave15EC_e0_cut7
  change RefPS (replRevEnd15 365 opt_rev_end15_365 pre (Shadow15End.barrel15E 365 true))
               (readoutSwapAt 526 543 (pre ++ (Shadow20.MixedFredCut425.unleave15EC Shadow20.MixedWindow425.e0).drop (Shadow20.MixedFredCut425.K15E Shadow20.MixedWindow425.e0 + 21))) 7 0
  rw [← hpk]; exact h0

private theorem edge34P_newR_UEC_ref : RefPS edge34P_newR_UEC.flatten edge34P_newR_S.flatten 8 0 := by
  unfold edge34P_newR_UEC edge34P_newR_S Shadow20.MergeCut.PEdge.newR
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
  refine RefPS.appL _ (RefPS.appL _ ?_)
  have hcl : Shadow20.MergeCut.edge34P.closeR.length = (Shadow15End.leaveClose15E 410).length := by
    simp [Shadow20.MergeCut.PEdge.closeR, Shadow20.MergeCut.edge34P, GateMirror.inverse, Shadow15End.start15E, Shadow20.MixedWindow425.e3]
  have hb := end15AftMidSuf_len_ok (410, 392, 24) (by decide); dsimp only at hb
  have h0 := named_end15_R_uec Shadow20.MixedWindow425.e3 Shadow20.MergeCut.edge34P.closeR 24 373 392 8 hcl (by rw [c15E_len]; decide) (by decide) hb ref_full_rev_end15_410
  unfold Shadow20.MergeCut.PEdge.leaveTailR
  exact h0

private theorem edge45P_newR_UEC_ref : RefPS edge45P_newR_UEC.flatten edge45P_newR_S.flatten 5 0 := by
  unfold edge45P_newR_UEC edge45P_newR_S Shadow20.MergeCut.PEdge.newR
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
  refine RefPS.appL _ (RefPS.appL _ ?_)
  have hcl : Shadow20.MergeCut_h31.edge45P_h31.closeR.length = Shadow15End.E4_h31.KE4 := by
    simp [Shadow20.MergeCut.PEdge.closeR, Shadow20.MergeCut_h31.edge45P_h31, Shadow15End.E4_h31.KE4, GateMirror.inverse, GateMirror.forward]
  have hK : Shadow15End.E4_h31.KE4 = 121 := by decide
  have hBefInv : GateMirror.inverse (Shadow15End.beforeRow15E 425) =
      zb_rev_end15_bef_425 ++ GateMirror.inverse (end15BefPre 425) := by
    rw [end15Bef_split2 425]; simp [zb_rev_end15_bef_425, GateMirror.inverse, List.reverse_append, List.map_append]
  have hU : Shadow15End.E4_h31.unleaveE4C_h31 =
      (GateMirror.inverse (e4AftPre ++ e4AftMidSuf) ++ Shadow15End.barrel15E 425 true ++ GateMirror.inverse (Shadow15End.beforeRow15E 425)).take Shadow20.MergeCut_h31.edge45P_h31.closeR.length ++
      (GateMirror.inverse (e4AftPre ++ e4AftMidSuf) ++ Shadow15End.barrel15E 425 true ++ GateMirror.inverse (Shadow15End.beforeRow15E 425)).drop (Shadow20.MergeCut_h31.edge45P_h31.closeR.length + 6) := by
    unfold Shadow15End.E4_h31.unleaveE4C_h31 Shadow15End.E4_h31.leaveInvE4_h31; rw [hcl, e4Aft_split]
  have hEq := rev_unleave_mid_readout_eq e4AftPre e4AftMidSuf (Shadow15End.beforeRow15E 425)
    (Shadow15End.barrel15E 425 true) Shadow20.MergeCut_h31.edge45P_h31.closeR Shadow20.MergeCut_h31.edge45P_h31.closeR.length
    15 314 327 (le_refl _) (by omega) (by decide) e4AftMidSuf_len_ok
  have hEq' : readoutSwapAt 314 327 (Shadow20.MergeCut_h31.edge45P_h31.closeR ++ Shadow20.MergeCut_h31.edge45P_h31.leaveTailR) =
      Shadow20.MergeCut_h31.edge45P_h31.closeR ++
      (zb_rev_e4_h31 ++ (zb_rev_e4_mid ++ (Shadow15End.barrel15E 425 true ++ zb_rev_end15_bef_425))) ++
      GateMirror.inverse (end15BefPre 425) := by
    change readoutSwapAt 314 327 (Shadow20.MergeCut_h31.edge45P_h31.closeR ++ Shadow15End.E4_h31.unleaveE4C_h31.drop (Shadow20.MergeCut_h31.edge45P_h31.closeR.length + 15)) = _
    rw [hU]
    have h1 := hEq; rw [hBefInv] at h1
    rw [hcl] at h1 ⊢; rw [hBefInv]
    simpa only [zb_rev_e4_h31, zb_rev_e4_mid, List.append_assoc] using h1
  exact refPS_of_split3 hEq' ref_full_rev_e4_h31.toRefPS

private theorem unleaveXE5_S_split : unleaveXE5_S =
    (zb_rev_e5_head ++ (zb_rev_e5_mid ++ (Shadow10End_h31.barrelE5 true ++ zb_rev_e5_bef))) ++
    GateMirror.inverse e5BefPre := by
  have hK : Shadow20.MixedWindow450_h31.KE5_h31 = Shadow10End_h31.leaveCloseE5.length := by
    simp only [Shadow20.MixedWindow450_h31.KE5_h31, GateMirror.forward, List.length_map]
  have hK84 : Shadow10End_h31.leaveCloseE5.length = 84 := by decide
  have hAftLen : e5AftMidSuf.length = 328 := by decide +kernel
  have hInvAft : GateMirror.inverse Shadow10End_h31.afterPartE5 =
      GateMirror.inverse e5AftMidSuf ++ GateMirror.inverse e5AftPre := by
    rw [e5Aft_split]; simp only [GateMirror.inverse, List.reverse_append, List.map_append]
  have hInvBef : GateMirror.inverse Shadow10End_h31.beforeE5 =
      zb_rev_e5_bef ++ GateMirror.inverse e5BefPre := by
    rw [e5Bef_split.1]; simp only [zb_rev_e5_bef, GateMirror.inverse, List.reverse_append, List.map_append]
  have hClosePre : (GateMirror.inverse e5AftMidSuf).take 84 = GateMirror.inverse Shadow10End_h31.leaveCloseE5 := by
    have h1 : GateMirror.inverse e5AftMidSuf = GateMirror.inverse Shadow10End_h31.leaveCloseE5 ++
        GateMirror.inverse (Shadow10End_h31.leaveLowStoreE5 ++ Shadow10End_h31.leaveStoreMappedE5 ++ Shadow10End_h31.leaveLowCloseE5) := by
      unfold e5AftMidSuf; simp only [GateMirror.inverse, List.reverse_append, List.map_append, List.append_assoc]
    have hLc : (GateMirror.inverse Shadow10End_h31.leaveCloseE5).length = 84 := by
      simp only [GateMirror.inverse, List.length_map, List.length_reverse, hK84]
    rw [h1, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  set U := GateMirror.inverse Shadow10End_h31.afterPartE5 ++ Shadow10End_h31.barrelE5 true ++ GateMirror.inverse Shadow10End_h31.beforeE5
  have hUlen : 84 ≤ U.length := by
    simp only [U, List.length_append, GateMirror.inverse, List.length_map, List.length_reverse, e5Aft_split, hAftLen]
    omega
  have hAftInvLen : (GateMirror.inverse e5AftMidSuf).length = 328 := by
    simp only [GateMirror.inverse, List.length_map, List.length_reverse, hAftLen]
  have hUnA : Shadow20.MergeCut_h31.unAE5_h31 = GateMirror.inverse Shadow10End_h31.leaveCloseE5 := by
    unfold Shadow20.MergeCut_h31.unAE5_h31 Shadow20.MixedWindow450_h31.unleaveE5C_h31 Shadow10End_h31.leaveInvE5
    change (U.take Shadow20.MixedWindow450_h31.KE5_h31 ++ U.drop (Shadow20.MixedWindow450_h31.KE5_h31 + 6)).take Shadow20.MixedWindow450_h31.KE5_h31 = _
    rw [hK, hK84, List.take_append_of_le_length (by rw [List.length_take]; omega),
        List.take_take, Nat.min_eq_left (le_refl _)]
    have hU2 : U = GateMirror.inverse e5AftMidSuf ++ (GateMirror.inverse e5AftPre ++ (Shadow10End_h31.barrelE5 true ++ GateMirror.inverse Shadow10End_h31.beforeE5)) := by
      simp only [U, hInvAft, List.append_assoc]
    rw [hU2, List.take_append_of_le_length (by omega), hClosePre]
  have hUnB : Shadow20.MergeCut_h31.unBE5_h31 =
      (GateMirror.inverse e5AftMidSuf).drop (84 + 6 + 24) ++
      (zb_rev_e5_mid ++ (Shadow10End_h31.barrelE5 true ++ (zb_rev_e5_bef ++ GateMirror.inverse e5BefPre))) := by
    unfold Shadow20.MergeCut_h31.unBE5_h31 Shadow20.MixedWindow450_h31.unleaveE5C_h31 Shadow10End_h31.leaveInvE5
    change (U.take Shadow20.MixedWindow450_h31.KE5_h31 ++ U.drop (Shadow20.MixedWindow450_h31.KE5_h31 + 6)).drop (Shadow20.MixedWindow450_h31.KE5_h31 + 24) = _
    rw [hK, hK84]
    have hTk : (U.take 84).length = 84 := by rw [List.length_take]; omega
    rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, hTk, List.drop_drop]
    have hU2 : U = GateMirror.inverse e5AftMidSuf ++ (zb_rev_e5_mid ++ (Shadow10End_h31.barrelE5 true ++ (zb_rev_e5_bef ++ GateMirror.inverse e5BefPre))) := by
      simp only [U, hInvAft, hInvBef, zb_rev_e5_mid, List.append_assoc]
    rw [show 84 + 6 + (84 + 24 - 84) = 84 + 6 + 24 by omega, hU2,
        List.drop_append_of_le_length (by omega)]
  set Hraw : Program := GateMirror.inverse Shadow10End_h31.leaveCloseE5 ++ (GateMirror.inverse e5AftMidSuf).drop (84 + 6 + 24)
  have hHlen : Hraw.length = 298 := by
    simp only [Hraw, List.length_append, List.length_drop, GateMirror.inverse, List.length_map, List.length_reverse, hK84, hAftLen]
  unfold unleaveXE5_S Shadow20.MergeCut_h31.unleaveXE5_h31
  rw [hUnA, hUnB]
  have h1 : GateMirror.inverse Shadow10End_h31.leaveCloseE5 ++
      ((GateMirror.inverse e5AftMidSuf).drop (84 + 6 + 24) ++
        (zb_rev_e5_mid ++ (Shadow10End_h31.barrelE5 true ++ (zb_rev_e5_bef ++ GateMirror.inverse e5BefPre)))) =
      Hraw ++ (zb_rev_e5_mid ++ (Shadow10End_h31.barrelE5 true ++ (zb_rev_e5_bef ++ GateMirror.inverse e5BefPre))) := by
    simp only [Hraw, List.append_assoc]
  have hC1len : (ccxToCxAt 82 true Hraw).length = 298 := by rw [ccxToCxAt_length, hHlen]
  have hC2len : (ccxToCxAt 168 false (ccxToCxAt 82 true Hraw)).length = 298 := by rw [ccxToCxAt_length, hC1len]
  rw [h1, ccxToCxAt_append_left (by omega), ccxToCxAt_append_left (by omega),
      readoutSwapAt_append_left (by decide) (by omega)]
  have hHeadEq : readoutSwapAt 264 283 (ccxToCxAt 168 false (ccxToCxAt 82 true Hraw)) = zb_rev_e5_head := by
    unfold zb_rev_e5_head; dsimp only; rw [hK84]
  rw [hHeadEq]; simp only [List.append_assoc]

private theorem unleaveXE5_UEC_ref : RefPS unleaveXE5_UEC unleaveXE5_S 9 1 := by
  have hStep1 : RefPS (opt_rev_e5_head ++ (zb_rev_e5_mid ++ (Shadow10End_h31.barrelE5 true ++ zb_rev_e5_bef)))
                      (zb_rev_e5_head ++ (zb_rev_e5_mid ++ (Shadow10End_h31.barrelE5 true ++ zb_rev_e5_bef))) 8 0 :=
    ref_full_rev_e5_head.toRefPS
  have hStep2 : RefPS (opt_rev_e5_head ++ (zb_rev_e5_mid ++ (Shadow10End_h31.barrelE5 true ++ opt_rev_e5_bef)))
                      (opt_rev_e5_head ++ (zb_rev_e5_mid ++ (Shadow10End_h31.barrelE5 true ++ zb_rev_e5_bef))) 1 1 :=
    RefPS.appL _ (RefPS.appL _ (RefPS.appL _ ref_rev_e5_bef))
  have hComb : RefPS (opt_rev_e5_head ++ (zb_rev_e5_mid ++ (Shadow10End_h31.barrelE5 true ++ opt_rev_e5_bef)))
                     (zb_rev_e5_head ++ (zb_rev_e5_mid ++ (Shadow10End_h31.barrelE5 true ++ zb_rev_e5_bef))) 9 1 :=
    (hStep2.trans hStep1).cast (by omega) (by omega)
  rw [unleaveXE5_S_split]
  exact hComb.appR _

/-! ## Section 6: Walk & Core Assemblies (`walkTrue380F`, `walkTrue380R`, `walkFalse450Ext24R`, `mulBeforeExit`, `entryFieldHosted`, `exitFieldHosted`) -/

private theorem edgesPreMid_sub : ∀ e ∈ edgesPreMid, e ∈ Shadow20.MergeCut.interiorEdges := by
  intro e he; exact List.mem_of_mem_take he
private theorem edgesMidCore24_sub : ∀ e ∈ edgesMidCore24, e ∈ Shadow20.MergeCut.interiorEdges := by
  intro e he; exact List.mem_of_mem_drop (List.mem_of_mem_take he)
private theorem edgesPostMid24To380_sub : ∀ e ∈ edgesPostMid24To380, e ∈ Shadow20.MergeCut.interiorEdges := by
  intro e he; exact List.mem_of_mem_drop (List.mem_of_mem_take he)
private theorem edgesPostMid24To425_sub : ∀ e ∈ edgesPostMid24To425, e ∈ Shadow20.MergeCut.interiorEdges := by
  intro e he; exact List.mem_of_mem_drop he
private theorem edgesPost67To380_sub : ∀ e ∈ edgesPost67To380, e ∈ Shadow20.MergeCut.interiorEdges := by
  intro e he; exact List.mem_of_mem_drop (List.mem_of_mem_take he)
private theorem edgesPost67To425_sub : ∀ e ∈ edgesPost67To425, e ∈ Shadow20.MergeCut.interiorEdges := by
  intro e he; exact List.mem_of_mem_drop he
private theorem edge56_mem : edge56 ∈ Shadow20.MergeCut.interiorEdges := by decide
private theorem edge67_mem : edge67 ∈ Shadow20.MergeCut.interiorEdges := by decide
private def midSpan24RawF_UEC (d : Bool) : Program :=
  (edgesMidCore24.flatMap (fun e => edgeNewF_UEC e ++ Shadow20.MergeCut.interiorBodyF d e.right) ++
    edgeNewF_UEC edge56 ++
    [Shadow20.MixedWindow.packW d 135 125, Shadow7.archiveLoadP ⟨5, by decide⟩ d]).flatten

private theorem midSpan24RawF_UEC_ref (d : Bool) :
    RefPS (midSpan24RawF_UEC d) (midSpan24RawF_S d) 60 0 := by
  unfold midSpan24RawF_UEC midSpan24RawF_S
  simp only [List.flatten_append, flatten_flatMap]
  have h1 := refPS_flatMap edgesMidCore24
    (fun e => (edgeNewF_UEC e).flatten ++ (Shadow20.MergeCut.interiorBodyF d e.right).flatten)
    (fun e => (edgeNewF_S e).flatten ++ (Shadow20.MergeCut.interiorBodyF d e.right).flatten)
    edgeSaveF (fun _ => 0)
    (fun e he => (interiorEdges_F_uec e (edgesMidCore24_sub e he)).appR _)
  have h2 := interiorEdges_F_uec edge56 edge56_mem
  exact ((h1.app h2).app (RefPS.refl _)).cast (by decide : _ = 60) (by decide : _ = 0)

private def midSpan24RawR_exact_UEC (d : Bool) : Program :=
  ([Shadow7.archiveRestoreP ⟨5, by decide⟩ d, Shadow20.MixedWindow.unpackW d 135 125] ++
    edgeNewR_UEC edge56 ++ Shadow20.MergeCut.interiorBodyR d (.short 5) ++
    edgeNewR_UEC ⟨.short 4, .short 5, 195, 7⟩ ++
    Shadow20.MergeCut.interiorBodyR d (.short 4) ++
    edgeNewR_UEC ⟨.short 3, .short 4, 202, 8⟩ ++
    Shadow20.MergeCut.interiorBodyR d (.short 3) ++
    edgeNewR_UEC ⟨.short 2, .short 3, 210, 7⟩ ++
    Shadow20.MergeCut.interiorBodyR d (.short 2) ++
    edgeNewR_UEC ⟨.short 1, .short 2, 217, 8⟩).flatten

private theorem midSpan24RawR_exact_UEC_ref (d : Bool) :
    RefPS (midSpan24RawR_exact_UEC d) (midSpan24RawR_exact_S d) 33 0 := by
  unfold midSpan24RawR_exact_UEC midSpan24RawR_exact_S
  simp only [List.flatten_append]
  have h5 := interiorEdges_R_uec edge56 edge56_mem
  have h4 := interiorEdges_R_uec ⟨.short 4, .short 5, 195, 7⟩ (by decide)
  have h3 := interiorEdges_R_uec ⟨.short 3, .short 4, 202, 8⟩ (by decide)
  have h2 := interiorEdges_R_uec ⟨.short 2, .short 3, 210, 7⟩ (by decide)
  have h1 := interiorEdges_R_uec ⟨.short 1, .short 2, 217, 8⟩ (by decide)
  exact ((((((((((RefPS.refl _).app h5).app (RefPS.refl _)).app h4).app (RefPS.refl _)).app h3).app (RefPS.refl _)).app h2).app (RefPS.refl _)).app h1).cast (by decide : _ = 33) (by decide : _ = 0)

private def mixedTrue380F_UEC : Program :=
  (interiorPrefixF_UEC true ++
    edgesPreMid.flatMap (fun e => edgeNewF_UEC e ++ Shadow20.MergeCut.interiorBodyF true e.right)).flatten ++
  rebindShadow7Mid24 (midSpan24RawF_UEC true) ++
  ([Shadow7.routed ⟨6, by decide⟩ 1 14] ++
    edgesPostMid24To380.flatMap (fun e => edgeNewF_UEC e ++ Shadow20.MergeCut.interiorBodyF true e.right) ++
    [leave15EC_e0_cut7_UEC,
     ParkEndpoint380.parkP380, lowOrientCutWalk380_66, parkFlags380Walk,
     Shadow20.MixedWindow.packW true 380 370, Shadow7.exitLoadP 380 true]).flatten

private theorem mixedTrue380F_UEC_ref : RefPS mixedTrue380F_UEC mixedTrue380F_S 291 0 := by
  unfold mixedTrue380F_UEC mixedTrue380F_S
  have hA : RefPS
      (interiorPrefixF_UEC true ++ edgesPreMid.flatMap (fun e => edgeNewF_UEC e ++ Shadow20.MergeCut.interiorBodyF true e.right)).flatten
      (interiorPrefixF_S true ++ edgesPreMid.flatMap (fun e => edgeNewF_S e ++ Shadow20.MergeCut.interiorBodyF true e.right)).flatten 25 0 := by
    simp only [List.flatten_append, flatten_flatMap]
    have hpre := refPS_flatMap edgesPreMid
      (fun e => (edgeNewF_UEC e).flatten ++ (Shadow20.MergeCut.interiorBodyF true e.right).flatten)
      (fun e => (edgeNewF_S e).flatten ++ (Shadow20.MergeCut.interiorBodyF true e.right).flatten)
      edgeSaveF (fun _ => 0)
      (fun e he => (interiorEdges_F_uec e (edgesPreMid_sub e he)).appR _)
    exact ((interiorPrefixF_UEC_ref true).app hpre).cast (by decide : _ = 25) (by decide : _ = 0)
  have hB : RefPS (rebindShadow7Mid24 (midSpan24RawF_UEC true)) (rebindShadow7Mid24 (midSpan24RawF_S true)) 60 0 :=
    refPS_rebindMany _ _ (midSpan24RawF_UEC_ref true)
  have hC : RefPS
      ([Shadow7.routed ⟨6, by decide⟩ 1 14] ++
        edgesPostMid24To380.flatMap (fun e => edgeNewF_UEC e ++ Shadow20.MergeCut.interiorBodyF true e.right) ++
        [leave15EC_e0_cut7_UEC, ParkEndpoint380.parkP380, lowOrientCutWalk380_66, parkFlags380Walk,
         Shadow20.MixedWindow.packW true 380 370, Shadow7.exitLoadP 380 true]).flatten
      ([Shadow7.routed ⟨6, by decide⟩ 1 14] ++
        edgesPostMid24To380.flatMap (fun e => edgeNewF_S e ++ Shadow20.MergeCut.interiorBodyF true e.right) ++
        [leave15EC_e0_cut7_S, ParkEndpoint380.parkP380, lowOrientCutWalk380_66, parkFlags380Walk,
         Shadow20.MixedWindow.packW true 380 370, Shadow7.exitLoadP 380 true]).flatten 206 0 := by
    simp only [List.flatten_append, flatten_flatMap, List.flatten_cons]
    have hpost := refPS_flatMap edgesPostMid24To380
      (fun e => (edgeNewF_UEC e).flatten ++ (Shadow20.MergeCut.interiorBodyF true e.right).flatten)
      (fun e => (edgeNewF_S e).flatten ++ (Shadow20.MergeCut.interiorBodyF true e.right).flatten)
      edgeSaveF (fun _ => 0)
      (fun e he => (interiorEdges_F_uec e (edgesPostMid24To380_sub e he)).appR _)
    exact (((RefPS.refl _).app hpost).app (leave15EC_e0_cut7_UEC_ref.appR _)).cast (by decide : _ = 206) (by decide : _ = 0)
  exact ((hA.app hB).app hC).cast (by omega) (by omega)

private def walkTrue380F_UEC : Program :=
  renameProgram Stair44WalkMap.first (Rolling1588TickGap.forward true 1 15) ++
  renameProgram Stair44WalkMap.rest (Rolling1588TickGap.forward true 16 29 ++ mixedTrue380F_UEC)

private theorem walkTrue380F_UEC_ref : RefPS walkTrue380F_UEC walkTrue380F_S 291 0 := by
  unfold walkTrue380F_UEC walkTrue380F_S
  exact RefPS.appL _ ((RefPS.appL _ mixedTrue380F_UEC_ref).rename_inj _ (Equiv.injective _))

private def mixedTrue380R_UEC : Program :=
  ([Shadow7.exitRestoreP 380 true, Shadow20.MixedWindow.unpackW true 380 370,
    unparkFlags380Walk, lowOrientCutWalk380_66, ParkEndpoint380.parkInvP380,
    unleave15EC_e0_cut7_UEC] ++
    Shadow20.MergeCut.interiorBodyR true (.end15 0) ++
    edgesPost67To380.reverse.flatMap (fun e => edgeNewR_UEC e ++ Shadow20.MergeCut.interiorBodyR true e.left) ++
    edgeNewR_UEC edge67 ++ [StairPacket.TickCut.Hosted.unroutedHigh ⟨6, by decide⟩ 1 14]).flatten ++
  rebindShadow7Mid24 (midSpan24RawR_exact_UEC true) ++
  (Shadow20.MergeCut.interiorBodyR true (.short 1) ++
    edgesPreMid.reverse.flatMap (fun e => edgeNewR_UEC e ++ Shadow20.MergeCut.interiorBodyR true e.left) ++
    Shadow20.MergeCut.interiorSuffixR).flatten

private theorem mixedTrue380R_UEC_ref : RefPS mixedTrue380R_UEC mixedTrue380R_S 149 0 := by
  unfold mixedTrue380R_UEC mixedTrue380R_S
  have hA : RefPS
      ([Shadow7.exitRestoreP 380 true, Shadow20.MixedWindow.unpackW true 380 370,
        unparkFlags380Walk, lowOrientCutWalk380_66, ParkEndpoint380.parkInvP380,
        unleave15EC_e0_cut7_UEC] ++
        Shadow20.MergeCut.interiorBodyR true (.end15 0) ++
        edgesPost67To380.reverse.flatMap (fun e => edgeNewR_UEC e ++ Shadow20.MergeCut.interiorBodyR true e.left) ++
        edgeNewR_UEC edge67 ++ [StairPacket.TickCut.Hosted.unroutedHigh ⟨6, by decide⟩ 1 14]).flatten
      ([Shadow7.exitRestoreP 380 true, Shadow20.MixedWindow.unpackW true 380 370,
        unparkFlags380Walk, lowOrientCutWalk380_66, ParkEndpoint380.parkInvP380,
        unleave15EC_e0_cut7_S] ++
        Shadow20.MergeCut.interiorBodyR true (.end15 0) ++
        edgesPost67To380.reverse.flatMap (fun e => edgeNewR_S e ++ Shadow20.MergeCut.interiorBodyR true e.left) ++
        edgeNewR_S edge67 ++ [StairPacket.TickCut.Hosted.unroutedHigh ⟨6, by decide⟩ 1 14]).flatten 110 0 := by
    simp only [List.flatten_append, flatten_flatMap, List.flatten_cons]
    have h1 := refPS_flatMap edgesPost67To380.reverse
      (fun e => (edgeNewR_UEC e).flatten ++ (Shadow20.MergeCut.interiorBodyR true e.left).flatten)
      (fun e => (edgeNewR_S e).flatten ++ (Shadow20.MergeCut.interiorBodyR true e.left).flatten)
      edgeSaveR (fun _ => 0)
      (fun e he => (interiorEdges_R_uec e (edgesPost67To380_sub e (List.mem_reverse.mp he))).appR _)
    have h67 := interiorEdges_R_uec edge67 edge67_mem
    have hu0 : RefPS
        (Shadow7.exitRestoreP 380 true ++ (Shadow20.MixedWindow.unpackW true 380 370 ++
          (unparkFlags380Walk ++ (lowOrientCutWalk380_66 ++ (ParkEndpoint380.parkInvP380 ++ (unleave15EC_e0_cut7_UEC ++ []))))))
        (Shadow7.exitRestoreP 380 true ++ (Shadow20.MixedWindow.unpackW true 380 370 ++
          (unparkFlags380Walk ++ (lowOrientCutWalk380_66 ++ (ParkEndpoint380.parkInvP380 ++ (unleave15EC_e0_cut7_S ++ [])))))) 7 0 :=
      RefPS.appL _ (RefPS.appL _ (RefPS.appL _ (RefPS.appL _ (RefPS.appL _ (unleave15EC_e0_cut7_UEC_ref.appR _)))))
    exact ((((hu0.app (RefPS.refl _)).app h1).app h67).app (RefPS.refl _)).cast (by decide : _ = 110) (by decide : _ = 0)
  have hB : RefPS (rebindShadow7Mid24 (midSpan24RawR_exact_UEC true)) (rebindShadow7Mid24 (midSpan24RawR_exact_S true)) 33 0 :=
    refPS_rebindMany _ _ (midSpan24RawR_exact_UEC_ref true)
  have hC : RefPS
      (Shadow20.MergeCut.interiorBodyR true (.short 1) ++
        edgesPreMid.reverse.flatMap (fun e => edgeNewR_UEC e ++ Shadow20.MergeCut.interiorBodyR true e.left) ++
        Shadow20.MergeCut.interiorSuffixR).flatten
      (Shadow20.MergeCut.interiorBodyR true (.short 1) ++
        edgesPreMid.reverse.flatMap (fun e => edgeNewR_S e ++ Shadow20.MergeCut.interiorBodyR true e.left) ++
        Shadow20.MergeCut.interiorSuffixR).flatten 6 0 := by
    simp only [List.flatten_append, flatten_flatMap]
    have hpre := refPS_flatMap edgesPreMid.reverse
      (fun e => (edgeNewR_UEC e).flatten ++ (Shadow20.MergeCut.interiorBodyR true e.left).flatten)
      (fun e => (edgeNewR_S e).flatten ++ (Shadow20.MergeCut.interiorBodyR true e.left).flatten)
      edgeSaveR (fun _ => 0)
      (fun e he => (interiorEdges_R_uec e (edgesPreMid_sub e (List.mem_reverse.mp he))).appR _)
    exact (((RefPS.refl _).app hpre).app (RefPS.refl _)).cast (by decide : _ = 6) (by decide : _ = 0)
  exact ((hA.app hB).app hC).cast (by omega) (by omega)

private def walkTrue380R_UEC : Program :=
  renameProgram Stair44WalkMap.rest (mixedTrue380R_UEC ++ Rolling1588.reverse true 16 29) ++
  renameProgram Stair44WalkMap.first (Rolling1588.reverse true 1 15)

private theorem walkTrue380R_UEC_ref : RefPS walkTrue380R_UEC walkTrue380R_S 149 0 := by
  unfold walkTrue380R_UEC walkTrue380R_S
  exact ((mixedTrue380R_UEC_ref.appR _).rename_inj _ (Equiv.injective _)).appR _

private def headNew450R_UEC : List Program :=
  [Shadow7.exitRestoreP 450 false, Shadow20.MergeCut_h31.recvXE5_h31, opt_portalCM450,
   ParkEndpoint450.parkInvP450, unleaveXE5_UEC]

private def reversePrefix450P_UEC : List Program :=
  headNew450R_UEC ++ (Shadow20.MergeCut_h31.mid5R_h31 ++ (edge45P_newR_UEC ++ (Shadow20.MergeCut.mid4R ++ edge34P_newR_UEC)))

private def mixedFalse450Ext24R_UEC : Program :=
  (reversePrefix450P_UEC ++
    [Shadow15End.TickCut15E.unrouted15EHigh Shadow20.MixedWindow425.e3 1 14,
     Shadow15End.archiveRestoreP15E ⟨2, by decide⟩ false,
     Shadow20.MixedWindow.unpackW false 410 400] ++
    edgesPost67To425.reverse.flatMap (fun e => edgeNewR_UEC e ++ Shadow20.MergeCut.interiorBodyR false e.left) ++
    edgeNewR_UEC edge67 ++ [StairPacket.TickCut.Hosted.unroutedHigh ⟨6, by decide⟩ 1 14]).flatten ++
  rebindShadow7Mid24 (midSpan24RawR_exact_UEC false) ++
  (Shadow20.MergeCut.interiorBodyR false (.short 1) ++
    edgesPreMid.reverse.flatMap (fun e => edgeNewR_UEC e ++ Shadow20.MergeCut.interiorBodyR false e.left) ++
    Shadow20.MergeCut.interiorSuffixR).flatten

private theorem mixedFalse450Ext24R_UEC_ref : RefPS mixedFalse450Ext24R_UEC mixedFalse450Ext24R_S 206 1 := by
  unfold mixedFalse450Ext24R_UEC mixedFalse450Ext24R_S
  have hHead : RefPS reversePrefix450P_UEC.flatten reversePrefix450P_S.flatten 42 1 := by
    unfold reversePrefix450P_UEC reversePrefix450P_S headNew450R_UEC headNew450R_S
    simp only [List.flatten_append, List.flatten_cons]
    have hH : RefPS
        (Shadow7.exitRestoreP 450 false ++ (Shadow20.MergeCut_h31.recvXE5_h31 ++ (opt_portalCM450 ++ (ParkEndpoint450.parkInvP450 ++ (unleaveXE5_UEC ++ [])))))
        (Shadow7.exitRestoreP 450 false ++ (Shadow20.MergeCut_h31.recvXE5_h31 ++ (portalCM450_S ++ (ParkEndpoint450.parkInvP450 ++ (unleaveXE5_S ++ []))))) 29 1 :=
      RefPS.appL _ (RefPS.appL _ ((ref_portalCM450.toRefPS.app (RefPS.appL _ (unleaveXE5_UEC_ref.appR _))).cast (by omega) (by omega)))
    exact (hH.app (RefPS.appL _ (edge45P_newR_UEC_ref.app (RefPS.appL _ edge34P_newR_UEC_ref)))).cast (by omega) (by omega)
  have hA : RefPS
      (reversePrefix450P_UEC ++
        [Shadow15End.TickCut15E.unrouted15EHigh Shadow20.MixedWindow425.e3 1 14,
         Shadow15End.archiveRestoreP15E ⟨2, by decide⟩ false,
         Shadow20.MixedWindow.unpackW false 410 400] ++
        edgesPost67To425.reverse.flatMap (fun e => edgeNewR_UEC e ++ Shadow20.MergeCut.interiorBodyR false e.left) ++
        edgeNewR_UEC edge67 ++ [StairPacket.TickCut.Hosted.unroutedHigh ⟨6, by decide⟩ 1 14]).flatten
      (reversePrefix450P_S ++
        [Shadow15End.TickCut15E.unrouted15EHigh Shadow20.MixedWindow425.e3 1 14,
         Shadow15End.archiveRestoreP15E ⟨2, by decide⟩ false,
         Shadow20.MixedWindow.unpackW false 410 400] ++
        edgesPost67To425.reverse.flatMap (fun e => edgeNewR_S e ++ Shadow20.MergeCut.interiorBodyR false e.left) ++
        edgeNewR_S edge67 ++ [StairPacket.TickCut.Hosted.unroutedHigh ⟨6, by decide⟩ 1 14]).flatten 167 1 := by
    simp only [List.flatten_append, flatten_flatMap]
    have h1 := refPS_flatMap edgesPost67To425.reverse
      (fun e => (edgeNewR_UEC e).flatten ++ (Shadow20.MergeCut.interiorBodyR false e.left).flatten)
      (fun e => (edgeNewR_S e).flatten ++ (Shadow20.MergeCut.interiorBodyR false e.left).flatten)
      edgeSaveR (fun _ => 0)
      (fun e he => (interiorEdges_R_uec e (edgesPost67To425_sub e (List.mem_reverse.mp he))).appR _)
    have h67 := interiorEdges_R_uec edge67 edge67_mem
    exact ((((hHead.app (RefPS.refl _)).app h1).app h67).app (RefPS.refl _)).cast (by decide : _ = 167) (by decide : _ = 1)
  have hB : RefPS (rebindShadow7Mid24 (midSpan24RawR_exact_UEC false)) (rebindShadow7Mid24 (midSpan24RawR_exact_S false)) 33 0 :=
    refPS_rebindMany _ _ (midSpan24RawR_exact_UEC_ref false)
  have hC : RefPS
      (Shadow20.MergeCut.interiorBodyR false (.short 1) ++
        edgesPreMid.reverse.flatMap (fun e => edgeNewR_UEC e ++ Shadow20.MergeCut.interiorBodyR false e.left) ++
        Shadow20.MergeCut.interiorSuffixR).flatten
      (Shadow20.MergeCut.interiorBodyR false (.short 1) ++
        edgesPreMid.reverse.flatMap (fun e => edgeNewR_S e ++ Shadow20.MergeCut.interiorBodyR false e.left) ++
        Shadow20.MergeCut.interiorSuffixR).flatten 6 0 := by
    simp only [List.flatten_append, flatten_flatMap]
    have hpre := refPS_flatMap edgesPreMid.reverse
      (fun e => (edgeNewR_UEC e).flatten ++ (Shadow20.MergeCut.interiorBodyR false e.left).flatten)
      (fun e => (edgeNewR_S e).flatten ++ (Shadow20.MergeCut.interiorBodyR false e.left).flatten)
      edgeSaveR (fun _ => 0)
      (fun e he => (interiorEdges_R_uec e (edgesPreMid_sub e (List.mem_reverse.mp he))).appR _)
    exact (((RefPS.refl _).app hpre).app (RefPS.refl _)).cast (by decide : _ = 6) (by decide : _ = 0)
  exact ((hA.app hB).app hC).cast (by omega) (by omega)

private def walkFalse450Ext24R_UEC (tail : Nat) : Program :=
  renameProgram Stair44WalkMap.rest (Rolling1588.reverse false 451 tail ++
    mixedFalse450Ext24R_UEC ++ Rolling1588.reverse false 16 29) ++
  renameProgram Stair44WalkMap.first (Rolling1588.reverse false 1 15)

private theorem walkFalse450Ext24R_UEC_ref (tail : Nat) :
    RefPS (walkFalse450Ext24R_UEC tail) (walkFalse450Ext24R_S tail) 206 1 := by
  unfold walkFalse450Ext24R_UEC walkFalse450Ext24R_S
  exact (((RefPS.appL _ mixedFalse450Ext24R_UEC_ref).appR _).rename_inj _ (Equiv.injective _)).appR _

private def mulBeforeExit_mid_UEC : Program :=
  (interiorPrefixF_UEC false ++
    edgesPreMid.flatMap (fun e => edgeNewF_UEC e ++ Shadow20.MergeCut.interiorBodyF false e.right)).flatten ++
  rebindShadow7Mid24 (midSpan24RawF_UEC false) ++
  ([Shadow7.routed ⟨6, by decide⟩ 1 14] ++
    edgesPostMid24To425.flatMap (fun e => edgeNewF_UEC e ++ Shadow20.MergeCut.interiorBodyF false e.right) ++
    edge34P_newF_UEC ++ Shadow20.MergeCut.mid4F ++ edge45P_newF_UEC ++ Shadow20.MergeCut_h31.mid5F_h31 ++
    [leaveXE5_UEC, ParkEndpoint450.parkP450, Shadow20.MergeCut.portalInvM450]).flatten

private def mulBeforeExit_mid_S : Program :=
  (interiorPrefixF_S false ++
    edgesPreMid.flatMap (fun e => edgeNewF_S e ++ Shadow20.MergeCut.interiorBodyF false e.right)).flatten ++
  rebindShadow7Mid24 (midSpan24RawF_S false) ++
  ([Shadow7.routed ⟨6, by decide⟩ 1 14] ++
    edgesPostMid24To425.flatMap (fun e => edgeNewF_S e ++ Shadow20.MergeCut.interiorBodyF false e.right) ++
    edge34P_newF_S ++ Shadow20.MergeCut.mid4F ++ edge45P_newF_S ++ Shadow20.MergeCut_h31.mid5F_h31 ++
    [leaveXE5_S, ParkEndpoint450.parkP450, Shadow20.MergeCut.portalInvM450]).flatten

private theorem mulBeforeExit_mid_UEC_ref : RefPS mulBeforeExit_mid_UEC mulBeforeExit_mid_S 347 0 := by
  unfold mulBeforeExit_mid_UEC mulBeforeExit_mid_S
  have hA : RefPS
      (interiorPrefixF_UEC false ++ edgesPreMid.flatMap (fun e => edgeNewF_UEC e ++ Shadow20.MergeCut.interiorBodyF false e.right)).flatten
      (interiorPrefixF_S false ++ edgesPreMid.flatMap (fun e => edgeNewF_S e ++ Shadow20.MergeCut.interiorBodyF false e.right)).flatten 25 0 := by
    simp only [List.flatten_append, flatten_flatMap]
    have hpre := refPS_flatMap edgesPreMid
      (fun e => (edgeNewF_UEC e).flatten ++ (Shadow20.MergeCut.interiorBodyF false e.right).flatten)
      (fun e => (edgeNewF_S e).flatten ++ (Shadow20.MergeCut.interiorBodyF false e.right).flatten)
      edgeSaveF (fun _ => 0)
      (fun e he => (interiorEdges_F_uec e (edgesPreMid_sub e he)).appR _)
    exact ((interiorPrefixF_UEC_ref false).app hpre).cast (by decide : _ = 25) (by decide : _ = 0)
  have hB : RefPS (rebindShadow7Mid24 (midSpan24RawF_UEC false)) (rebindShadow7Mid24 (midSpan24RawF_S false)) 60 0 :=
    refPS_rebindMany _ _ (midSpan24RawF_UEC_ref false)
  have hC : RefPS
      ([Shadow7.routed ⟨6, by decide⟩ 1 14] ++
        edgesPostMid24To425.flatMap (fun e => edgeNewF_UEC e ++ Shadow20.MergeCut.interiorBodyF false e.right) ++
        edge34P_newF_UEC ++ Shadow20.MergeCut.mid4F ++ edge45P_newF_UEC ++ Shadow20.MergeCut_h31.mid5F_h31 ++
        [leaveXE5_UEC, ParkEndpoint450.parkP450, Shadow20.MergeCut.portalInvM450]).flatten
      ([Shadow7.routed ⟨6, by decide⟩ 1 14] ++
        edgesPostMid24To425.flatMap (fun e => edgeNewF_S e ++ Shadow20.MergeCut.interiorBodyF false e.right) ++
        edge34P_newF_S ++ Shadow20.MergeCut.mid4F ++ edge45P_newF_S ++ Shadow20.MergeCut_h31.mid5F_h31 ++
        [leaveXE5_S, ParkEndpoint450.parkP450, Shadow20.MergeCut.portalInvM450]).flatten 262 0 := by
    simp only [List.flatten_append, flatten_flatMap, List.flatten_cons]
    have hpost := refPS_flatMap edgesPostMid24To425
      (fun e => (edgeNewF_UEC e).flatten ++ (Shadow20.MergeCut.interiorBodyF false e.right).flatten)
      (fun e => (edgeNewF_S e).flatten ++ (Shadow20.MergeCut.interiorBodyF false e.right).flatten)
      edgeSaveF (fun _ => 0)
      (fun e he => (interiorEdges_F_uec e (edgesPostMid24To425_sub e he)).appR _)
    exact (((((((RefPS.refl _).app hpost).app edge34P_newF_UEC_ref).app (RefPS.refl _)).app edge45P_newF_UEC_ref).app (RefPS.refl _)).app (leaveXE5_UEC_ref.appR _)).cast (by decide : _ = 262) (by decide : _ = 0)
  exact ((hA.app hB).app hC).cast (by omega) (by omega)

/-! ### Renamed Core Pieces (`phiSeg132'`, `phiSeg102'`, `TailB2.phiSeg87'`) - ZERO Barrel Wire Checks! -/

private def checkWiresPred (P : Program) (pred : Wire → Bool) : Bool :=
  P.all (fun i => (instrWiresList i).all pred)

private theorem wires_sub_of_pred {P : Program} {pred : Wire → Bool} {dom : List Wire}
    (hpred : ∀ w, pred w = true → w ∈ dom) (h : checkWiresPred P pred = true) :
    wires P ⊆ dom.toFinset := by
  intro w hw
  obtain ⟨i, hi, hwi⟩ := mem_wires_iff.mp hw
  have h1 := List.all_eq_true.mp h i hi
  have h2 := List.all_eq_true.mp h1 w (mem_instrWiresList_iff.mpr hwi)
  exact List.mem_toFinset.mpr (hpred w h2)

private def inDom132 (w : Wire) : Bool :=
  (395 ≤ w && w < 494) || (786 ≤ w && w < 919) || (1556 ≤ w && w < 1690)

private theorem inDom132_mem (w : Wire) (h : inDom132 w = true) : w ∈ coreDomList132 := by
  simp only [inDom132, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  unfold coreDomList132; simp only [List.mem_append, List.mem_range'_1]
  omega

private def inDom102 (w : Wire) : Bool :=
  (425 ≤ w && w < 529) || (786 ≤ w && w < 889) || (1556 ≤ w && w < 1660)

private theorem inDom102_mem (w : Wire) (h : inDom102 w = true) : w ∈ coreDomList102 := by
  have hall : (List.range 1700).all (fun q => !inDom102 q || coreDomList102.contains q) = true := by
    decide +kernel
  have hlt : w < 1700 := by
    simp only [inDom102, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with (⟨_, h1⟩ | ⟨_, h1⟩) | ⟨_, h1⟩ <;> exact Nat.lt_trans h1 (by decide)
  have hw := List.all_eq_true.mp hall w (List.mem_range.mpr hlt)
  simp only [h, Bool.not_true, Bool.false_or, List.contains_eq_mem, decide_eq_true_eq] at hw
  exact hw

private def inDom87 (w : Wire) : Bool :=
  (440 ≤ w && w < 530) || (786 ≤ w && w < 934) || (1556 ≤ w && w < 1645)

private theorem inDom87_mem (w : Wire) (h : inDom87 w = true) : w ∈ TailB2.coreDomList' := by
  have hall : (List.range 1700).all (fun q => !inDom87 q || TailB2.coreDomList'.contains q) = true := by
    decide +kernel
  have hlt : w < 1700 := by
    simp only [inDom87, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with (⟨_, h1⟩ | ⟨_, h1⟩) | ⟨_, h1⟩ <;> exact Nat.lt_trans h1 (by decide)
  have hw := List.all_eq_true.mp hall w (List.mem_range.mpr hlt)
  simp only [h, Bool.not_true, Bool.false_or, List.contains_eq_mem, decide_eq_true_eq] at hw
  exact hw

-- Fast `renameOn` helper for `phiSeg132'`, `phiSeg102'`, `TailB2.phiSeg87'` on small pieces!
private theorem refPS_phi132 {P Q : Program} {dT dS : Nat} (h : RefPS P Q dT dS)
    (hdom : wires Q ⊆ coreDomList132.toFinset) :
    RefPS (renameProgram phiSeg132' P) (renameProgram phiSeg132' Q) dT dS :=
  h.renameOn phiSeg132' (fun a ha b hb e => phiSeg132'_inj a (List.mem_toFinset.mp (hdom ha)) b (List.mem_toFinset.mp (hdom hb)) e)

private theorem refPS_phi102 {P Q : Program} {dT dS : Nat} (h : RefPS P Q dT dS)
    (hdom : wires Q ⊆ coreDomList102.toFinset) :
    RefPS (renameProgram phiSeg102' P) (renameProgram phiSeg102' Q) dT dS :=
  h.renameOn phiSeg102' (fun a ha b hb e => phiSeg102'_inj a (List.mem_toFinset.mp (hdom ha)) b (List.mem_toFinset.mp (hdom hb)) e)

private theorem refPS_phi87 {P Q : Program} {dT dS : Nat} (h : RefPS P Q dT dS)
    (hdom : wires Q ⊆ TailB2.coreDomList'.toFinset) :
    RefPS (renameProgram TailB2.phiSeg87' P) (renameProgram TailB2.phiSeg87' Q) dT dS :=
  h.renameOn TailB2.phiSeg87' (fun a ha b hb e => TailB2.phiSeg87'_inj a (List.mem_toFinset.mp (hdom ha)) b (List.mem_toFinset.mp (hdom hb)) e)

-- Barrel wire inclusions into `coreDomList132`, `coreDomList102`, `TailB2.coreDomList'` (ZERO barrel unfolding!)
private theorem barrel15E_sub_dom (j : Fin 5) (pred : Wire → Bool) (dom : List Wire)
    (hpred : ∀ w, pred w = true → w ∈ dom)
    (hchk : ((List.range (Shadow15End.wp15E (Shadow15End.start15E j) + 15)).all (fun i => pred (Shadow15End.bankW15E (Shadow15End.start15E j) i)) &&
             (List.range 10).all (fun k => pred (Shadow15End.poolW15E (Shadow15End.start15E j) (17 + k))) &&
             Partial.tagsP.all pred) = true) :
    wires (Shadow15End.barrel15E (Shadow15End.start15E j) true) ⊆ dom.toFinset := by
  simp only [Bool.and_eq_true, List.all_eq_true] at hchk
  intro q hq
  apply List.mem_toFinset.mpr
  rcases Shadow15End.barrel15E_wires j true q hq with ⟨i, hi, rfl⟩ | ⟨k, hk, rfl⟩ | ht
  · exact hpred _ (hchk.1.1 i (List.mem_range.mpr hi))
  · exact hpred _ (hchk.1.2 k (List.mem_range.mpr hk))
  · exact hpred _ (hchk.2 q ht)

private theorem barrelE5_sub_dom87 :
    wires (Shadow10End_h31.barrelE5 true) ⊆ TailB2.coreDomList'.toFinset := by
  have hchk : ((List.range Shadow10End_h31.liveWE5).all (fun i => inDom87 (Shadow10End_h31.bankWE5 i)) &&
               (List.range 10).all (fun k => inDom87 (Shadow10End_h31.poolWE5 (12 + k))) &&
               Shadow10End_h31.tagsE5.all inDom87) = true := by decide
  simp only [Bool.and_eq_true, List.all_eq_true] at hchk
  intro q hq
  apply List.mem_toFinset.mpr
  rcases Shadow10End_h31.barrelE5_wires true q hq with ⟨i, hi, rfl⟩ | ⟨k, hk, rfl⟩ | ht
  · exact inDom87_mem _ (hchk.1.1 i (List.mem_range.mpr hi))
  · exact inDom87_mem _ (hchk.1.2 k (List.mem_range.mpr hk))
  · exact inDom87_mem _ (hchk.2 q ht)

-- Fast `O(1)`-per-wire domain checks for the small renamed sub-slices (~1ms each!)
private theorem dom_fwd380 : checkWiresPred zb_fwd_end15_380 inDom132 = true := by decide +kernel
private theorem dom_fwd395 : checkWiresPred zb_fwd_end15_395 inDom132 = true := by decide +kernel
private theorem dom_fwd410 : checkWiresPred zb_fwd_end15_410 inDom102 = true := by decide +kernel
private theorem dom_fwd425 : checkWiresPred zb_fwd_end15_425 inDom87  = true := by decide +kernel
private theorem dom_fwde5  : checkWiresPred zb_fwd_e5        inDom87  = true := by decide +kernel
private theorem dom_rev380_h : checkWiresPred zb_rev_end15_380     inDom132 = true := by decide +kernel
private theorem dom_rev380_m : checkWiresPred zb_rev_end15_mid_380 inDom132 = true := by decide +kernel
private theorem dom_rev380_b : checkWiresPred zb_rev_end15_bef_380 inDom132 = true := by decide +kernel
private theorem dom_rev395_h : checkWiresPred zb_rev_end15_395     inDom132 = true := by decide +kernel
private theorem dom_rev395_m : checkWiresPred zb_rev_end15_mid_395 inDom132 = true := by decide +kernel
private theorem dom_rev395_b : checkWiresPred zb_rev_end15_bef_395 inDom132 = true := by decide +kernel
private theorem dom_rev410_h : checkWiresPred zb_rev_end15_410     inDom102 = true := by decide +kernel
private theorem dom_rev410_m : checkWiresPred zb_rev_end15_mid_410 inDom102 = true := by decide +kernel
private theorem dom_rev410_b : checkWiresPred zb_rev_end15_bef_410 inDom102 = true := by decide +kernel
private theorem dom_rev425_h : checkWiresPred zb_rev_e4_h31        inDom87  = true := by decide +kernel
private theorem dom_rev425_m : checkWiresPred zb_rev_e4_mid        inDom87  = true := by decide +kernel
private theorem dom_rev425_b : checkWiresPred zb_rev_end15_bef_425 inDom87  = true := by decide +kernel
private theorem dom_reve5_h  : checkWiresPred zb_rev_e5_head       inDom87  = true := by decide +kernel
private theorem dom_reve5_m  : checkWiresPred zb_rev_e5_mid        inDom87  = true := by decide +kernel
private theorem dom_reve5_b  : checkWiresPred zb_rev_e5_bef        inDom87  = true := by decide +kernel

private theorem wires_4_sub {A M B E : Program} {S : Finset Wire}
    (hA : wires A ⊆ S) (hM : wires M ⊆ S) (hB : wires B ⊆ S) (hE : wires E ⊆ S) :
    wires (A ++ (M ++ (B ++ E))) ⊆ S := by
  intro q hq
  simp only [wires_append, Finset.mem_union] at hq
  rcases hq with h | h | h | h
  · exact hA h
  · exact hM h
  · exact hB h
  · exact hE h

private theorem ren_edgeNewF_UEC_of (f : Wire → Wire) (e : Shadow20.MergeCut.InteriorEdge) {d : Nat}
    (h : RefPS (renameProgram f (edgeF0_UEC e))
               (renameProgram f (readoutSwapAt (edgeFPos e.left).1 (edgeFPos e.left).2
                 (mcFHeadW e ++ (mcFFusedW e ++ mcFCloseW e)))) d 0) :
    RefPS (renameProgram f (edgeNewF_UEC e).flatten) (renameProgram f (edgeNewF_S e).flatten) d 0 := by
  change RefPS (renameProgram f (edgeF0_UEC e ++ (e.right.enterF ++ (mcFOtherW e ++ mcFTailW e ++ []))))
    (renameProgram f (readoutSwapAt (edgeFPos e.left).1 (edgeFPos e.left).2
      (mcFHeadW e ++ (mcFFusedW e ++ mcFCloseW e)) ++ (e.right.enterF ++ (mcFOtherW e ++ mcFTailW e ++ [])))) d 0
  simp only [renameProgram, List.map_append]; exact h.appR _

private theorem ren_edgeNewR_UEC_of (f : Wire → Wire) (e : Shadow20.MergeCut.InteriorEdge) {d : Nat}
    (h : RefPS (renameProgram f (edgeR2_UEC e))
               (renameProgram f (readoutSwapAt (edgeRPos e.left).1 (edgeRPos e.left).2 (e.closeR ++ e.leaveTailR))) d 0) :
    RefPS (renameProgram f (edgeNewR_UEC e).flatten) (renameProgram f (edgeNewR_S e).flatten) d 0 := by
  change RefPS (renameProgram f ((e.routeHeadR ++ e.replacedR) ++ (e.right.enterR ++ (edgeR2_UEC e ++ []))))
    (renameProgram f ((e.routeHeadR ++ e.replacedR) ++ (e.right.enterR ++
      (readoutSwapAt (edgeRPos e.left).1 (edgeRPos e.left).2 (e.closeR ++ e.leaveTailR) ++ [])))) d 0
  simp only [renameProgram, List.map_append]; exact RefPS.appL _ (RefPS.appL _ (h.appR _))

private theorem edgeF0_UEC_end15 (j : Fin 5) (r : Shadow20.MergeCut.InteriorWindow) (first cnt : Nat) :
    let e : Shadow20.MergeCut.InteriorEdge := ⟨.end15 j, r, first, cnt⟩
    let s := Shadow15End.start15E j
    edgeF0_UEC e =
      GateMirror.forward (end15BefPre s) ++ optFwdOf (.end15 j) ++
      (GateMirror.forward (end15BefSuf s) ++ (mcFHeadW e ++ (mcFFusedW e ++ mcFCloseW e)).drop (Shadow15End.beforeRow15E s).length) := rfl

private theorem edgeR2_UEC_end15 (j : Fin 5) (r : Shadow20.MergeCut.InteriorWindow) (first cnt : Nat) :
    let e : Shadow20.MergeCut.InteriorEdge := ⟨.end15 j, r, first, cnt⟩
    let s := Shadow15End.start15E j
    edgeR2_UEC e = replRevEnd15 s (optRevOf (.end15 j)) e.closeR (Shadow15End.barrel15E s true) := rfl

-- Helper: lift `RefPS (A ++ mid' ++ B) (A ++ mid ++ B)` through `renameProgram f` using ONLY `wires mid ⊆ dom`!
private theorem refPS_rename_split3 (f : Wire → Wire) {P mid mid' A B : Program} {dT dS : Nat}
    (hEq : P = A ++ mid ++ B)
    (hR : RefPS (renameProgram f mid') (renameProgram f mid) dT dS) :
    RefPS (renameProgram f (A ++ mid' ++ B)) (renameProgram f P) dT dS := by
  rw [hEq]
  simp only [renameProgram, List.map_append]
  exact (((RefPS.refl _).app hR).app (RefPS.refl _)).cast (by omega) (by omega)

-- Renamed core definitions & `RefPS` proofs!
private def core380To410F_UEC : Program :=
  renameProgram phiSeg132'
    (([dropCtlW 395 (Shadow15End.EnterJ15E.enterP15E Shadow20.MixedWindow425.e1),
       Shadow15End.routed15E Shadow20.MixedWindow425.e1 0 1,
       Shadow15End.routed15E Shadow20.MixedWindow425.e1 1 14] ++
      edgeNewF_UEC edge12 ++
      Shadow20.MergeCut.interiorBodyF true (.end15 2) ++
      [leave15EC_e2_cut7_UEC,
       ParkEndpoint410.parkP410, lowOrientCut410Seg_51, parkFlags410Seg,
       Shadow20.MixedWindow.packW true 410 400, Shadow7.exitLoadP 410 true]).flatten)

private theorem ren_edge12F_uec :
    RefPS (renameProgram phiSeg132' (edgeNewF_UEC edge12).flatten)
          (renameProgram phiSeg132' (edgeNewF_S edge12).flatten) 12 0 := by
  apply ren_edgeNewF_UEC_of phiSeg132' edge12
  have ⟨hBef, hBefLen⟩ := end15Bef_split 380
  have hAftLen : (end15AftMidSuf 380).length ≤ (Shadow15End.afterRow15E 380).length := by rw [end15Aft_split 380, List.length_append]; omega
  have hb := end15AftMidSuf_len_ok (380, 497, 24) (by decide); dsimp only at hb
  have hc : c15ELen 380 + 6 + 24 ≤ 497 + 6 + 24 := by decide
  have hcl : (mcFCloseW edge12).length = c15ELen 380 := by
    change (GateMirror.forward edge12.left.close).length = c15ELen 380
    simp [edge12, Shadow20.MergeCut.InteriorWindow.close, Shadow15End.start15E, GateMirror.forward, c15E_len]
  have hK : Shadow20.MixedFredCut425.K15E 1 = c15ELen 380 := by
    simp [Shadow20.MixedFredCut425.K15E, Shadow15End.start15E, GateMirror.forward, c15E_len]
  have hs1 : Shadow15End.start15E 1 = 380 := rfl
  have hlf : edge12.left.leaveF =
      (GateMirror.forward (end15BefPre 380 ++ end15BefMid 380 ++ end15BefSuf 380) ++
        Shadow15End.barrel15E 380 false ++ GateMirror.forward (Shadow15End.afterRow15E 380)).take
          ((GateMirror.forward (end15BefPre 380 ++ end15BefMid 380 ++ end15BefSuf 380) ++
            Shadow15End.barrel15E 380 false ++ GateMirror.forward (Shadow15End.afterRow15E 380)).length - c15ELen 380 - 6) ++
      (GateMirror.forward (end15BefPre 380 ++ end15BefMid 380 ++ end15BefSuf 380) ++
        Shadow15End.barrel15E 380 false ++ GateMirror.forward (Shadow15End.afterRow15E 380)).drop
          ((GateMirror.forward (end15BefPre 380 ++ end15BefMid 380 ++ end15BefSuf 380) ++
            Shadow15End.barrel15E 380 false ++ GateMirror.forward (Shadow15End.afterRow15E 380)).length - c15ELen 380) := by
    dsimp only [edge12, Shadow20.MergeCut.InteriorWindow.leaveF]
    unfold Shadow20.MixedFredCut425.leave15EC Shadow15End.leaveP15E; rw [hK, hs1, hBef]
  have hfh : mcFHeadW edge12 = edge12.left.leaveF.take (edge12.left.leaveF.length - c15ELen 380 - 24) := by
    change edge12.left.leaveF.take (edge12.left.leaveF.length - (mcFCloseW edge12).length - 3 * 8) = _; rw [hcl]
  have hEq : readoutSwapAt (edgeFPos edge12.left).1 (edgeFPos edge12.left).2 (mcFHeadW edge12 ++ (mcFFusedW edge12 ++ mcFCloseW edge12)) =
      GateMirror.forward (end15BefPre 380) ++ zb_fwd_end15_380 ++
      (GateMirror.forward (end15BefSuf 380) ++ (mcFHeadW edge12 ++ (mcFFusedW edge12 ++ mcFCloseW edge12)).drop (Shadow15End.beforeRow15E 380).length) := by
    change readoutSwapAt 169 210 _ = _
    rw [hfh, hlf, hBef]
    exact fwd_leave_mid_readout_eq (end15BefPre 380) (end15BefMid 380) (end15BefSuf 380)
      (Shadow15End.afterRow15E 380) (Shadow15End.barrel15E 380 false) (mcFFusedW edge12 ++ mcFCloseW edge12)
      (c15ELen 380) (c15ELen 380) 24 55 169 210 hBefLen (by decide) (by decide) (end15BefMid_len_ok 380 (by decide))
      (by omega) (by omega)
  have hDef : edgeF0_UEC edge12 =
      GateMirror.forward (end15BefPre 380) ++ opt_fwd_end15_380 ++
      (GateMirror.forward (end15BefSuf 380) ++ (mcFHeadW edge12 ++ (mcFFusedW edge12 ++ mcFCloseW edge12)).drop (Shadow15End.beforeRow15E 380).length) :=
    edgeF0_UEC_end15 1 (.end15 2) 57 8
  rw [hDef]
  exact refPS_rename_split3 phiSeg132' hEq (refPS_phi132 ref_fwd_end15_380.toRefPS (wires_sub_of_pred inDom132_mem dom_fwd380))

private theorem ren_leave15EC_e2_uec :
    RefPS (renameProgram phiSeg132' leave15EC_e2_cut7_UEC)
          (renameProgram phiSeg132' leave15EC_e2_cut7_S) 12 0 := by
  have hAftLen : (end15AftMidSuf 395).length ≤ (Shadow15End.afterRow15E 395).length := by rw [end15Aft_split 395, List.length_append]; omega
  have hb := end15AftMidSuf_len_ok (395, 438, 21) (by decide); dsimp only at hb
  have hc : c15ELen 395 + 6 + 21 ≤ 438 + 6 + 21 := by decide
  have hK : Shadow20.MixedFredCut425.K15E Shadow20.MixedWindow425.e2 = c15ELen 395 := by
    simp [Shadow20.MixedFredCut425.K15E, Shadow20.MixedWindow425.e2, Shadow15End.start15E, GateMirror.forward, c15E_len]
  have hEq : leave15EC_e2_cut7_S =
      GateMirror.forward (end15BefPre 395) ++ zb_fwd_end15_395 ++
      (GateMirror.forward (end15BefSuf 395) ++ leave15EC_e2_cut7.drop (Shadow15End.beforeRow15E 395).length) :=
    named_end15_F_split Shadow20.MixedWindow425.e2 (Shadow15End.afterRow15E 395) _ (c15ELen 395) (c15ELen 395) 21 leave15EC_e2_cut7
      (by unfold leave15EC_e2_cut7 Shadow20.MixedFredCut425.leave15EC Shadow15End.leaveP15E; rw [hK]; rfl)
      (by omega) (by omega) (end15BefMid_len_ok 395 (by decide))
  unfold leave15EC_e2_cut7_UEC replFwd
  exact refPS_rename_split3 phiSeg132' hEq (refPS_phi132 ref_fwd_end15_395.toRefPS (wires_sub_of_pred inDom132_mem dom_fwd395))

private theorem core380To410F_UEC_ref : RefPS core380To410F_UEC core380To410F_S 24 0 := by
  unfold core380To410F_UEC core380To410F_S
  simp only [List.flatten_append, List.flatten_cons, renameProgram, List.map_append]
  exact ((((RefPS.refl _).app ren_edge12F_uec).app (RefPS.refl _)).app (ren_leave15EC_e2_uec.appR _)).cast (by decide : _ = 24) (by decide : _ = 0)

private def core410To425F_UEC : Program :=
  renameProgram phiSeg102'
    (([dropCtlW 425 (Shadow15End.EnterJ15E.enterP15E Shadow20.MixedWindow425.e3),
       Shadow15End.routed15E Shadow20.MixedWindow425.e3 0 1,
       Shadow15End.routed15E Shadow20.MixedWindow425.e3 1 14,
       leaveX_UEC,
       ParkEndpoint425.parkP425,
       lowOrientCut425Seg_43,
       parkFlags425Seg,
       packW425_415_PC,
       Shadow7.exitLoadP 425 true]).flatten)

private theorem ren_leaveX_uec :
    RefPS (renameProgram phiSeg102' leaveX_UEC) (renameProgram phiSeg102' leaveX_S) 12 0 := by
  have hAftLen : (end15AftMidSuf 410).length ≤ (Shadow15End.afterRow15E 410).length := by rw [end15Aft_split 410, List.length_append]; omega
  have hb := end15AftMidSuf_len_ok (410, 392, 24) (by decide); dsimp only at hb
  have hc : c15ELen 410 + 6 + 24 ≤ 392 + 6 + 24 := by decide
  have hK : Shadow20.MixedFredCut425.K15E Shadow20.MixedWindow425.e3 = c15ELen 410 := by
    simp [Shadow20.MixedFredCut425.K15E, Shadow20.MixedWindow425.e3, Shadow15End.start15E, GateMirror.forward, c15E_len]
  have hEq : leaveX_S =
      GateMirror.forward (end15BefPre 410) ++ zb_fwd_end15_410 ++
      (GateMirror.forward (end15BefSuf 410) ++ Shadow20.MergeCut.leaveX.drop (Shadow15End.beforeRow15E 410).length) :=
    named_end15_F_split Shadow20.MixedWindow425.e3 (Shadow15End.afterRow15E 410) Shadow20.MergeCut.leaveB (c15ELen 410) (c15ELen 410) 24 Shadow20.MergeCut.leaveX
      (by unfold Shadow20.MergeCut.leaveX Shadow20.MergeCut.leaveA Shadow20.MergeCut.leaveA_len Shadow20.MixedFredCut425.leave15EC Shadow15End.leaveP15E; rw [hK]; rfl)
      (by omega) (by omega) (end15BefMid_len_ok 410 (by decide))
  unfold leaveX_UEC replFwd
  exact refPS_rename_split3 phiSeg102' hEq (refPS_phi102 ref_fwd_end15_410.toRefPS (wires_sub_of_pred inDom102_mem dom_fwd410))

private theorem core410To425F_UEC_ref : RefPS core410To425F_UEC core410To425F_S 12 0 := by
  unfold core410To425F_UEC core410To425F_S
  simp only [List.flatten_cons, renameProgram, List.map_append]
  exact RefPS.appL _ (RefPS.appL _ (RefPS.appL _ (ren_leaveX_uec.appR _)))

private def preCore450Div_UEC : Program :=
  let mid : Program :=
    ((TailB3_h31.coreL450FY_h31.drop 2).take 2 ++ edge45P_newF_UEC ++ (TailB3_h31.coreL450FY_h31.drop 7).take 2).flatten
  let parkP : Program := TailB3_h31.coreL450FY_h31.getD 10 []
  dropCtlW 440 (Shadow15End.EnterJ15E.enterP15E Shadow20.MixedWindow425.e4) ++ mid ++ leaveXE5_UEC ++ parkP

private theorem ren_edge45P_F_uec :
    RefPS (renameProgram TailB2.phiSeg87' edge45P_newF_UEC.flatten)
          (renameProgram TailB2.phiSeg87' edge45P_newF_S.flatten) 12 0 := by
  unfold edge45P_newF_UEC edge45P_newF_S Shadow20.MergeCut.PEdge.newF
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
  have happ : ∀ a b : Program, renameProgram TailB2.phiSeg87' (a ++ b) =
      renameProgram TailB2.phiSeg87' a ++ renameProgram TailB2.phiSeg87' b := fun a b => List.map_append ..
  rw [happ (replFwd _ _ _ _ _), happ (readoutSwapAt _ _ _)]
  refine RefPS.appR _ ?_
  have hAftLen : e4AftMidSuf.length ≤ Shadow15End.E4_h31.afterRowE4.length := by rw [e4Aft_split, List.length_append]; omega
  have hb := e4AftMidSuf_len_ok
  have hK : Shadow15End.E4_h31.KE4 = 121 := by decide
  have hEq : readoutSwapAt 169 210 (Shadow20.MergeCut_h31.edge45P_h31.fHead ++ (Shadow20.MergeCut_h31.edge45P_h31.fFused ++ Shadow20.MergeCut_h31.edge45P_h31.fClose)) =
      GateMirror.forward (end15BefPre 425) ++ zb_fwd_end15_425 ++
      (GateMirror.forward (end15BefSuf 425) ++
        (Shadow20.MergeCut_h31.edge45P_h31.fHead ++ (Shadow20.MergeCut_h31.edge45P_h31.fFused ++ Shadow20.MergeCut_h31.edge45P_h31.fClose)).drop (Shadow15End.beforeRow15E 425).length) :=
    named_end15_F_split Shadow20.MixedWindow425.e4 Shadow15End.E4_h31.afterRowE4 _ Shadow15End.E4_h31.KE4 Shadow15End.E4_h31.KE4 15 _
      (by
        have hcl : Shadow20.MergeCut_h31.edge45P_h31.fClose.length = Shadow15End.E4_h31.KE4 := by
          simp [Shadow20.MergeCut.PEdge.fClose, Shadow20.MergeCut_h31.edge45P_h31, Shadow15End.E4_h31.KE4]
        simp only [Shadow20.MergeCut.PEdge.fHead, Shadow20.MergeCut.PEdge.fCut, hcl]
        change Shadow15End.E4_h31.leaveE4C_h31.take
            (Shadow15End.E4_h31.leaveE4C_h31.length - Shadow15End.E4_h31.KE4 - 15) ++ _ = _
        unfold Shadow15End.E4_h31.leaveE4C_h31 Shadow15End.E4_h31.leaveE4_h31; rfl)
      (by omega) (by omega) (end15BefMid_len_ok 425 (by decide))
  unfold replFwd
  exact refPS_rename_split3 TailB2.phiSeg87' hEq (refPS_phi87 ref_fwd_end15_425.toRefPS (wires_sub_of_pred inDom87_mem dom_fwd425))

private theorem ren_leaveXE5_uec :
    RefPS (renameProgram TailB2.phiSeg87' leaveXE5_UEC) (renameProgram TailB2.phiSeg87' leaveXE5_S) 8 0 := by
  have hEq : leaveXE5_S =
      GateMirror.forward e5BefPre ++ zb_fwd_e5 ++
      (ccxToCxAt 2299 false Shadow20.MergeCut_h31.leaveXE5_h31).drop Shadow10End_h31.beforeE5.length := by
    have ⟨hBef, hBefLen⟩ := e5Bef_split
    have hAftLen : e5AftMidSuf.length ≤ Shadow10End_h31.afterPartE5.length := by rw [e5Aft_split, List.length_append]; omega
    have hb := e5AftMidSuf_len_ok
    have hK : Shadow20.MixedWindow450_h31.KE5_h31 = 84 := by decide
    have hBefTotal : Shadow10End_h31.beforeE5.length = 376 := by
      have : e5BefMidSuf.length = 316 := by decide +kernel
      rw [hBef, List.length_append, hBefLen, this]
    have hPtake : Shadow20.MergeCut_h31.leaveXE5_h31.take Shadow10End_h31.beforeE5.length =
        GateMirror.forward Shadow10End_h31.beforeE5 := by
      set L := GateMirror.forward Shadow10End_h31.beforeE5 ++ Shadow10End_h31.barrelE5 false ++ GateMirror.forward Shadow10End_h31.afterPartE5
      have hLf : (GateMirror.forward Shadow10End_h31.beforeE5).length = 376 := by simp [GateMirror.forward, hBefTotal]
      have hLa : (GateMirror.forward Shadow10End_h31.afterPartE5).length = Shadow10End_h31.afterPartE5.length := by simp [GateMirror.forward]
      have hLlen : L.length = 376 + (Shadow10End_h31.barrelE5 false).length + Shadow10End_h31.afterPartE5.length := by
        simp [L, hLf, hLa, Nat.add_assoc]
      have hCeq : Shadow20.MixedWindow450_h31.leaveE5C_h31 =
          L.take (L.length - 84 - 6) ++ L.drop (L.length - 84) := by
        unfold Shadow20.MixedWindow450_h31.leaveE5C_h31 Shadow10End_h31.leaveE5; rw [hK]
      have hClen : Shadow20.MixedWindow450_h31.leaveE5C_h31.length = L.length - 6 := by
        rw [hCeq]; exact length_cut_mid L 84 6 (by omega)
      unfold Shadow20.MergeCut_h31.leaveXE5_h31 Shadow20.MergeCut_h31.leaveAE5_h31 Shadow20.MergeCut_h31.leaveA_lenE5_h31
      rw [hK, List.take_append_of_le_length (by rw [List.length_take]; omega),
          List.take_take, Nat.min_eq_left (by omega), hCeq,
          List.take_append_of_le_length (by rw [List.length_take]; omega),
          List.take_take, Nat.min_eq_left (by omega)]
      have hL2 : L = GateMirror.forward Shadow10End_h31.beforeE5 ++ (Shadow10End_h31.barrelE5 false ++ GateMirror.forward Shadow10End_h31.afterPartE5) := by
        simp [L, List.append_assoc]
      rw [hL2, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have hXeq : Shadow20.MergeCut_h31.leaveXE5_h31 =
        GateMirror.forward Shadow10End_h31.beforeE5 ++ Shadow20.MergeCut_h31.leaveXE5_h31.drop Shadow10End_h31.beforeE5.length := by
      rw [← hPtake, List.take_append_drop]
    have hCcx : ccxToCxAt 2299 false Shadow20.MergeCut_h31.leaveXE5_h31 =
        GateMirror.forward Shadow10End_h31.beforeE5 ++
        (ccxToCxAt 2299 false Shadow20.MergeCut_h31.leaveXE5_h31).drop Shadow10End_h31.beforeE5.length := by
      have h0 : ccxToCxAt 2299 false Shadow20.MergeCut_h31.leaveXE5_h31 =
          GateMirror.forward Shadow10End_h31.beforeE5 ++
          ccxToCxAt (2299 - (GateMirror.forward Shadow10End_h31.beforeE5).length) false
            (Shadow20.MergeCut_h31.leaveXE5_h31.drop Shadow10End_h31.beforeE5.length) := by
        conv_lhs => rw [hXeq]; exact ccxToCxAt_append_right (by simp [GateMirror.forward, hBefTotal])
      rw [h0]; congr 1; rw [List.drop_append_of_le_length (by simp [GateMirror.forward])]; simp [GateMirror.forward]
    unfold leaveXE5_S zb_fwd_e5; conv_lhs => rw [hCcx]
    have hf : GateMirror.forward Shadow10End_h31.beforeE5 = GateMirror.forward e5BefPre ++ GateMirror.forward e5BefMidSuf := by
      rw [hBef]; simp [GateMirror.forward, List.map_append]
    rw [hf, List.append_assoc, readoutSwapAt_append_right (by simp [GateMirror.forward, hBefLen]) (by decide)]
    have hPreLen : (GateMirror.forward e5BefPre).length = 60 := by simp [GateMirror.forward, hBefLen]
    rw [hPreLen, readoutSwapAt_append_left (by decide) (by have := e5BefMidSuf_len_ok; simp [GateMirror.forward]; omega), List.append_assoc]
  unfold leaveXE5_UEC
  exact refPS_rename_split3 TailB2.phiSeg87' hEq (refPS_phi87 ref_fwd_e5.toRefPS (wires_sub_of_pred inDom87_mem dom_fwde5))

private theorem preCore450Div_UEC_ref :
    RefPS (renameProgram TailB2.phiSeg87' preCore450Div_UEC)
          (renameProgram TailB2.phiSeg87' preCore450Div_S) 20 0 := by
  unfold preCore450Div_UEC preCore450Div_S
  dsimp only
  simp only [List.flatten_append, renameProgram, List.map_append]
  exact ((((RefPS.refl _).app (((RefPS.refl _).app ren_edge45P_F_uec).app (RefPS.refl _))).app ren_leaveXE5_uec).appR _).cast (by decide : _ = 20) (by decide : _ = 0)

-- Renamed reverse cores (`postCore450Mul`, `core410To425R`, `core380To410R`)!
private def postCore450Mul_UEC : Program :=
  let parkInvP : Program := TailB3_h31.coreL450RY_h31.getD 1 []
  let mid : Program :=
    ((TailB3_h31.coreL450RY_h31.drop 3).take 2 ++ edge45P_newR_UEC ++ (TailB3_h31.coreL450RY_h31.drop 8).take 2).flatten
  parkInvP ++ unleaveXE5_UEC ++ mid ++
    dropCtlW 440 (Shadow15End.EnterJ15E.enterInvP15E Shadow20.MixedWindow425.e4)

private theorem ren_unleaveXE5_uec :
    RefPS (renameProgram TailB2.phiSeg87' unleaveXE5_UEC)
          (renameProgram TailB2.phiSeg87' unleaveXE5_S) 9 1 := by
  have hStep1 : RefPS (opt_rev_e5_head ++ (zb_rev_e5_mid ++ (Shadow10End_h31.barrelE5 true ++ zb_rev_e5_bef)))
                      (zb_rev_e5_head ++ (zb_rev_e5_mid ++ (Shadow10End_h31.barrelE5 true ++ zb_rev_e5_bef))) 8 0 :=
    ref_full_rev_e5_head.toRefPS
  have hStep2 : RefPS (opt_rev_e5_head ++ (zb_rev_e5_mid ++ (Shadow10End_h31.barrelE5 true ++ opt_rev_e5_bef)))
                      (opt_rev_e5_head ++ (zb_rev_e5_mid ++ (Shadow10End_h31.barrelE5 true ++ zb_rev_e5_bef))) 1 1 :=
    RefPS.appL _ (RefPS.appL _ (RefPS.appL _ ref_rev_e5_bef))
  have hComb : RefPS (opt_rev_e5_head ++ (zb_rev_e5_mid ++ (Shadow10End_h31.barrelE5 true ++ opt_rev_e5_bef)))
                     (zb_rev_e5_head ++ (zb_rev_e5_mid ++ (Shadow10End_h31.barrelE5 true ++ zb_rev_e5_bef))) 9 1 :=
    (hStep2.trans hStep1).cast (by omega) (by omega)
  have hW : wires (zb_rev_e5_head ++ (zb_rev_e5_mid ++ (Shadow10End_h31.barrelE5 true ++ zb_rev_e5_bef))) ⊆ TailB2.coreDomList'.toFinset :=
    wires_4_sub (wires_sub_of_pred inDom87_mem dom_reve5_h) (wires_sub_of_pred inDom87_mem dom_reve5_m) barrelE5_sub_dom87 (wires_sub_of_pred inDom87_mem dom_reve5_b)
  have hRen := refPS_phi87 hComb hW
  have hSplit : unleaveXE5_S =
      [] ++ (zb_rev_e5_head ++ (zb_rev_e5_mid ++ (Shadow10End_h31.barrelE5 true ++ zb_rev_e5_bef))) ++
      GateMirror.inverse e5BefPre := by
    simp only [List.nil_append]; exact unleaveXE5_S_split
  unfold unleaveXE5_UEC
  have hDef : (opt_rev_e5_head ++ (zb_rev_e5_mid ++ (Shadow10End_h31.barrelE5 true ++ opt_rev_e5_bef))) ++ GateMirror.inverse e5BefPre =
      [] ++ (opt_rev_e5_head ++ (zb_rev_e5_mid ++ (Shadow10End_h31.barrelE5 true ++ opt_rev_e5_bef))) ++ GateMirror.inverse e5BefPre := rfl
  rw [hDef]
  exact refPS_rename_split3 TailB2.phiSeg87' hSplit hRen

private theorem ren_edge45P_R_uec :
    RefPS (renameProgram TailB2.phiSeg87' edge45P_newR_UEC.flatten)
          (renameProgram TailB2.phiSeg87' edge45P_newR_S.flatten) 5 0 := by
  unfold edge45P_newR_UEC edge45P_newR_S Shadow20.MergeCut.PEdge.newR
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
  have h3 : ∀ a b c : Program, renameProgram TailB2.phiSeg87' (a ++ (b ++ c)) =
      renameProgram TailB2.phiSeg87' a ++ (renameProgram TailB2.phiSeg87' b ++ renameProgram TailB2.phiSeg87' c) := by
    intro a b c; simp only [renameProgram, List.map_append]
  rw [h3, h3]
  refine RefPS.appL _ (RefPS.appL _ ?_)
  have hW : wires (zb_rev_e4_h31 ++ (zb_rev_e4_mid ++ (Shadow15End.barrel15E 425 true ++ zb_rev_end15_bef_425))) ⊆ TailB2.coreDomList'.toFinset :=
    wires_4_sub (wires_sub_of_pred inDom87_mem dom_rev425_h) (wires_sub_of_pred inDom87_mem dom_rev425_m)
      (barrel15E_sub_dom ⟨4, by decide⟩ inDom87 TailB2.coreDomList' inDom87_mem (by decide)) (wires_sub_of_pred inDom87_mem dom_rev425_b)
  have hcl : Shadow20.MergeCut_h31.edge45P_h31.closeR.length = Shadow15End.E4_h31.KE4 := by
    simp [Shadow20.MergeCut.PEdge.closeR, Shadow20.MergeCut_h31.edge45P_h31, Shadow15End.E4_h31.KE4, GateMirror.inverse, GateMirror.forward]
  have hK : Shadow15End.E4_h31.KE4 = 121 := by decide
  have hBefInv : GateMirror.inverse (Shadow15End.beforeRow15E 425) =
      zb_rev_end15_bef_425 ++ GateMirror.inverse (end15BefPre 425) := by
    rw [end15Bef_split2 425]; simp [zb_rev_end15_bef_425, GateMirror.inverse, List.reverse_append, List.map_append]
  have hU : Shadow15End.E4_h31.unleaveE4C_h31 =
      (GateMirror.inverse (e4AftPre ++ e4AftMidSuf) ++ Shadow15End.barrel15E 425 true ++ GateMirror.inverse (Shadow15End.beforeRow15E 425)).take Shadow20.MergeCut_h31.edge45P_h31.closeR.length ++
      (GateMirror.inverse (e4AftPre ++ e4AftMidSuf) ++ Shadow15End.barrel15E 425 true ++ GateMirror.inverse (Shadow15End.beforeRow15E 425)).drop (Shadow20.MergeCut_h31.edge45P_h31.closeR.length + 6) := by
    unfold Shadow15End.E4_h31.unleaveE4C_h31 Shadow15End.E4_h31.leaveInvE4_h31; rw [hcl, e4Aft_split]
  have hEq : readoutSwapAt 314 327 (Shadow20.MergeCut_h31.edge45P_h31.closeR ++ Shadow20.MergeCut_h31.edge45P_h31.leaveTailR) =
      Shadow20.MergeCut_h31.edge45P_h31.closeR ++
      (zb_rev_e4_h31 ++ (zb_rev_e4_mid ++ (Shadow15End.barrel15E 425 true ++ zb_rev_end15_bef_425))) ++
      GateMirror.inverse (end15BefPre 425) := by
    change readoutSwapAt 314 327 (Shadow20.MergeCut_h31.edge45P_h31.closeR ++ Shadow15End.E4_h31.unleaveE4C_h31.drop (Shadow20.MergeCut_h31.edge45P_h31.closeR.length + 15)) = _
    rw [hU]
    have h1 := rev_unleave_mid_readout_eq e4AftPre e4AftMidSuf (Shadow15End.beforeRow15E 425)
      (Shadow15End.barrel15E 425 true) Shadow20.MergeCut_h31.edge45P_h31.closeR Shadow20.MergeCut_h31.edge45P_h31.closeR.length
      15 314 327 (le_refl _) (by omega) (by decide) e4AftMidSuf_len_ok
    rw [hBefInv] at h1; rw [hcl] at h1 ⊢; rw [hBefInv]
    simpa only [zb_rev_e4_h31, zb_rev_e4_mid, List.append_assoc] using h1
  exact refPS_rename_split3 TailB2.phiSeg87' hEq (refPS_phi87 ref_full_rev_e4_h31.toRefPS hW)

private theorem postCore450Mul_UEC_ref :
    RefPS (renameProgram TailB2.phiSeg87' postCore450Mul_UEC)
          (renameProgram TailB2.phiSeg87' postCore450Mul_S) 14 1 := by
  unfold postCore450Mul_UEC postCore450Mul_S
  dsimp only
  simp only [List.flatten_append, renameProgram, List.map_append]
  exact ((((RefPS.refl _).app ren_unleaveXE5_uec).app (((RefPS.refl _).app ren_edge45P_R_uec).app (RefPS.refl _))).appR _).cast (by decide : _ = 14) (by decide : _ = 1)

private def core410To425R_UEC : Program :=
  renameProgram phiSeg102'
    (([Shadow7.exitRestoreP 425 true,
       unpackW425_415_PC,
       unparkFlags425Seg,
       lowOrientCut425Seg_43,
       ParkEndpoint425.parkInvP425,
       unleaveX_UEC,
       Shadow15End.TickCut15E.unrouted15EHigh Shadow20.MixedWindow425.e3 1 14,
       Shadow15End.unrouted15E Shadow20.MixedWindow425.e3 0 1,
       dropCtlW 425 (Shadow15End.EnterJ15E.enterInvP15E Shadow20.MixedWindow425.e3)]).flatten)

private theorem ren_unleaveX_uec :
    RefPS (renameProgram phiSeg102' unleaveX_UEC) (renameProgram phiSeg102' unleaveX_S) 8 0 := by
  have hW : wires (zb_rev_end15_410 ++ (zb_rev_end15_mid_410 ++ (Shadow15End.barrel15E 410 true ++ zb_rev_end15_bef_410))) ⊆ coreDomList102.toFinset :=
    wires_4_sub (wires_sub_of_pred inDom102_mem dom_rev410_h) (wires_sub_of_pred inDom102_mem dom_rev410_m)
      (barrel15E_sub_dom ⟨3, by decide⟩ inDom102 coreDomList102 inDom102_mem (by decide)) (wires_sub_of_pred inDom102_mem dom_rev410_b)
  have hK : Shadow20.MixedFredCut425.K15E Shadow20.MixedWindow425.e3 = (Shadow15End.leaveClose15E 410).length := by
    simp [Shadow20.MixedFredCut425.K15E, Shadow20.MixedWindow425.e3, Shadow15End.start15E, GateMirror.forward]
  have hAftLen : (end15AftMidSuf 410).length ≤ (Shadow15End.afterRow15E 410).length := by rw [end15Aft_split 410, List.length_append]; omega
  have hb := end15AftMidSuf_len_ok (410, 392, 24) (by decide); dsimp only at hb
  have hpreL : Shadow20.MergeCut.unA.length = (Shadow15End.leaveClose15E 410).length := by
    unfold Shadow20.MergeCut.unA Shadow20.MixedFredCut425.unleave15EC Shadow15End.leaveInvP15E
    have hs : Shadow15End.start15E Shadow20.MixedWindow425.e3 = 410 := rfl
    rw [hK, hs, List.length_take, List.length_append, List.length_take, List.length_append, List.length_append,
        GateMirror.inverse, List.length_reverse, List.length_map]
    have hc : (Shadow15End.leaveClose15E 410).length ≤ 373 := by rw [c15E_len]; decide
    omega
  have hBefInv : GateMirror.inverse (Shadow15End.beforeRow15E 410) = zb_rev_end15_bef_410 ++ GateMirror.inverse (end15BefPre 410) := by
    rw [end15Bef_split2 410]; simp [zb_rev_end15_bef_410, GateMirror.inverse, List.reverse_append, List.map_append]
  have hEq : unleaveX_S =
      Shadow20.MergeCut.unA ++
      (zb_rev_end15_410 ++ (zb_rev_end15_mid_410 ++ (Shadow15End.barrel15E 410 true ++ zb_rev_end15_bef_410))) ++
      GateMirror.inverse (end15BefPre 410) := by
    unfold unleaveX_S Shadow20.MergeCut.unleaveX Shadow20.MergeCut.unB
    have hU : Shadow20.MixedFredCut425.unleave15EC Shadow20.MixedWindow425.e3 =
        (GateMirror.inverse (end15AftPre 410 ++ end15AftMidSuf 410) ++ Shadow15End.barrel15E 410 true ++ GateMirror.inverse (Shadow15End.beforeRow15E 410)).take Shadow20.MergeCut.unA.length ++
        (GateMirror.inverse (end15AftPre 410 ++ end15AftMidSuf 410) ++ Shadow15End.barrel15E 410 true ++ GateMirror.inverse (Shadow15End.beforeRow15E 410)).drop (Shadow20.MergeCut.unA.length + 6) := by
      have hs : Shadow15End.start15E Shadow20.MixedWindow425.e3 = 410 := rfl
      unfold Shadow20.MixedFredCut425.unleave15EC Shadow15End.leaveInvP15E; rw [hK, ← hpreL, hs, end15Aft_split 410]
    rw [hK, ← hpreL, hU]
    have h1 := rev_unleave_mid_readout_eq (end15AftPre 410) (end15AftMidSuf 410) (Shadow15End.beforeRow15E 410)
      (Shadow15End.barrel15E 410 true) Shadow20.MergeCut.unA Shadow20.MergeCut.unA.length 24 373 392
      (le_refl _) (by rw [hpreL, c15E_len]; decide) (by decide) hb
    rw [hBefInv] at h1; rw [hpreL] at h1 ⊢; rw [hBefInv]
    simpa only [zb_rev_end15_410, zb_rev_end15_mid_410, List.append_assoc] using h1
  unfold unleaveX_UEC replRevEnd15
  exact refPS_rename_split3 phiSeg102' hEq (refPS_phi102 ref_full_rev_end15_410.toRefPS hW)

private theorem core410To425R_UEC_ref : RefPS core410To425R_UEC core410To425R_S 8 0 := by
  unfold core410To425R_UEC core410To425R_S
  simp only [List.flatten_cons, renameProgram, List.map_append]
  exact RefPS.appL _ (RefPS.appL _ (RefPS.appL _ (RefPS.appL _ (RefPS.appL _ (ren_unleaveX_uec.appR _)))))

private def core380To410R_UEC : Program :=
  renameProgram phiSeg132'
    (([Shadow7.exitRestoreP 410 true, Shadow20.MixedWindow.unpackW true 410 400,
       unparkFlags410Seg, lowOrientCut410Seg_51, ParkEndpoint410.parkInvP410,
       unleave15EC_e2_cut7_UEC] ++
      Shadow20.MergeCut.interiorBodyR true (.end15 2) ++
      edgeNewR_UEC edge12 ++
      [Shadow15End.TickCut15E.unrouted15EHigh Shadow20.MixedWindow425.e1 1 14,
       Shadow15End.unrouted15E Shadow20.MixedWindow425.e1 0 1,
       dropCtlW 395 (Shadow15End.EnterJ15E.enterInvP15E Shadow20.MixedWindow425.e1)]).flatten)

private theorem ren_unleave15EC_e2_uec :
    RefPS (renameProgram phiSeg132' unleave15EC_e2_cut7_UEC)
          (renameProgram phiSeg132' unleave15EC_e2_cut7_S) 7 0 := by
  have hW : wires (zb_rev_end15_395 ++ (zb_rev_end15_mid_395 ++ (Shadow15End.barrel15E 395 true ++ zb_rev_end15_bef_395))) ⊆ coreDomList132.toFinset :=
    wires_4_sub (wires_sub_of_pred inDom132_mem dom_rev395_h) (wires_sub_of_pred inDom132_mem dom_rev395_m)
      (barrel15E_sub_dom ⟨2, by decide⟩ inDom132 coreDomList132 inDom132_mem (by decide)) (wires_sub_of_pred inDom132_mem dom_rev395_b)
  have hK : Shadow20.MixedFredCut425.K15E Shadow20.MixedWindow425.e2 = (Shadow15End.leaveClose15E 395).length := by
    simp [Shadow20.MixedFredCut425.K15E, Shadow20.MixedWindow425.e2, Shadow15End.start15E, GateMirror.forward]
  have hAftLen : (end15AftMidSuf 395).length ≤ (Shadow15End.afterRow15E 395).length := by rw [end15Aft_split 395, List.length_append]; omega
  have hb := end15AftMidSuf_len_ok (395, 438, 21) (by decide); dsimp only at hb
  set pre := (Shadow20.MixedFredCut425.unleave15EC Shadow20.MixedWindow425.e2).take (Shadow20.MixedFredCut425.K15E Shadow20.MixedWindow425.e2)
  have hpreL : pre.length = (Shadow15End.leaveClose15E 395).length := by
    dsimp only [pre]; unfold Shadow20.MixedFredCut425.unleave15EC Shadow15End.leaveInvP15E
    have hs : Shadow15End.start15E Shadow20.MixedWindow425.e2 = 395 := rfl
    rw [hK, hs, List.length_take, List.length_append, List.length_take, List.length_append, List.length_append,
        GateMirror.inverse, List.length_reverse, List.length_map]
    have hc : (Shadow15End.leaveClose15E 395).length ≤ 421 := by rw [c15E_len]; decide
    omega
  have hBefInv : GateMirror.inverse (Shadow15End.beforeRow15E 395) = zb_rev_end15_bef_395 ++ GateMirror.inverse (end15BefPre 395) := by
    rw [end15Bef_split2 395]; simp [zb_rev_end15_bef_395, GateMirror.inverse, List.reverse_append, List.map_append]
  have hEq : unleave15EC_e2_cut7_S =
      pre ++
      (zb_rev_end15_395 ++ (zb_rev_end15_mid_395 ++ (Shadow15End.barrel15E 395 true ++ zb_rev_end15_bef_395))) ++
      GateMirror.inverse (end15BefPre 395) := by
    unfold unleave15EC_e2_cut7_S unleave15EC_e2_cut7; dsimp only
    have hU : Shadow20.MixedFredCut425.unleave15EC Shadow20.MixedWindow425.e2 =
        (GateMirror.inverse (end15AftPre 395 ++ end15AftMidSuf 395) ++ Shadow15End.barrel15E 395 true ++ GateMirror.inverse (Shadow15End.beforeRow15E 395)).take pre.length ++
        (GateMirror.inverse (end15AftPre 395 ++ end15AftMidSuf 395) ++ Shadow15End.barrel15E 395 true ++ GateMirror.inverse (Shadow15End.beforeRow15E 395)).drop (pre.length + 6) := by
      have hs : Shadow15End.start15E Shadow20.MixedWindow425.e2 = 395 := rfl
      unfold Shadow20.MixedFredCut425.unleave15EC Shadow15End.leaveInvP15E; rw [hK, ← hpreL, hs, end15Aft_split 395]
    change readoutSwapAt 421 438 (pre ++ (Shadow20.MixedFredCut425.unleave15EC Shadow20.MixedWindow425.e2).drop (Shadow20.MixedFredCut425.K15E Shadow20.MixedWindow425.e2 + 21)) = _
    rw [hK, ← hpreL, hU]
    have h1 := rev_unleave_mid_readout_eq (end15AftPre 395) (end15AftMidSuf 395) (Shadow15End.beforeRow15E 395)
      (Shadow15End.barrel15E 395 true) pre pre.length 21 421 438
      (le_refl _) (by rw [hpreL, c15E_len]; decide) (by decide) hb
    rw [hBefInv] at h1; rw [hpreL] at h1 ⊢; rw [hBefInv]
    simpa only [zb_rev_end15_395, zb_rev_end15_mid_395, List.append_assoc] using h1
  unfold unleave15EC_e2_cut7_UEC replRevEnd15
  exact refPS_rename_split3 phiSeg132' hEq (refPS_phi132 ref_full_rev_end15_395.toRefPS hW)

private theorem ren_edge12R_uec :
    RefPS (renameProgram phiSeg132' (edgeNewR_UEC edge12).flatten)
          (renameProgram phiSeg132' (edgeNewR_S edge12).flatten) 8 0 := by
  apply ren_edgeNewR_UEC_of phiSeg132' edge12
  have hW : wires (zb_rev_end15_380 ++ (zb_rev_end15_mid_380 ++ (Shadow15End.barrel15E 380 true ++ zb_rev_end15_bef_380))) ⊆ coreDomList132.toFinset :=
    wires_4_sub (wires_sub_of_pred inDom132_mem dom_rev380_h) (wires_sub_of_pred inDom132_mem dom_rev380_m)
      (barrel15E_sub_dom ⟨1, by decide⟩ inDom132 coreDomList132 inDom132_mem (by decide)) (wires_sub_of_pred inDom132_mem dom_rev380_b)
  have hcl : edge12.closeR.length = (Shadow15End.leaveClose15E 380).length := by
    change (GateMirror.inverse edge12.left.close).length = _; simp [edge12, Shadow20.MergeCut.InteriorWindow.close, Shadow15End.start15E, GateMirror.inverse]
  have hK : Shadow20.MixedFredCut425.K15E 1 = (Shadow15End.leaveClose15E 380).length := by
    simp [Shadow20.MixedFredCut425.K15E, Shadow15End.start15E, GateMirror.forward]
  have hs1 : Shadow15End.start15E 1 = 380 := rfl
  have hb := end15AftMidSuf_len_ok (380, 497, 24) (by decide); dsimp only at hb
  have hBefInv : GateMirror.inverse (Shadow15End.beforeRow15E 380) = zb_rev_end15_bef_380 ++ GateMirror.inverse (end15BefPre 380) := by
    rw [end15Bef_split2 380]; simp [zb_rev_end15_bef_380, GateMirror.inverse, List.reverse_append, List.map_append]
  have hEq : readoutSwapAt (edgeRPos edge12.left).1 (edgeRPos edge12.left).2 (edge12.closeR ++ edge12.leaveTailR) =
      edge12.closeR ++
      (zb_rev_end15_380 ++ (zb_rev_end15_mid_380 ++ (Shadow15End.barrel15E 380 true ++ zb_rev_end15_bef_380))) ++
      GateMirror.inverse (end15BefPre 380) := by
    have hU : edge12.left.leaveR =
        (GateMirror.inverse (end15AftPre 380 ++ end15AftMidSuf 380) ++ Shadow15End.barrel15E 380 true ++ GateMirror.inverse (Shadow15End.beforeRow15E 380)).take edge12.closeR.length ++
        (GateMirror.inverse (end15AftPre 380 ++ end15AftMidSuf 380) ++ Shadow15End.barrel15E 380 true ++ GateMirror.inverse (Shadow15End.beforeRow15E 380)).drop (edge12.closeR.length + 6) := by
      have hLeft : edge12.left = .end15 1 := rfl
      rw [hLeft]; dsimp only [Shadow20.MergeCut.InteriorWindow.leaveR]
      unfold Shadow20.MixedFredCut425.unleave15EC Shadow15End.leaveInvP15E; rw [hK, hs1, ← hcl, end15Aft_split 380]
    change readoutSwapAt 478 497 (edge12.closeR ++ edge12.left.leaveR.drop (edge12.closeR.length + 24)) = _
    rw [hU]
    have h1 := rev_unleave_mid_readout_eq (end15AftPre 380) (end15AftMidSuf 380) (Shadow15End.beforeRow15E 380)
      (Shadow15End.barrel15E 380 true) edge12.closeR edge12.closeR.length 24 478 497
      (le_refl _) (by rw [hcl, c15E_len]; decide) (by decide) hb
    rw [hBefInv] at h1; rw [hcl] at h1 ⊢; rw [hBefInv]
    simpa only [zb_rev_end15_380, zb_rev_end15_mid_380, List.append_assoc] using h1
  have hDef : edgeR2_UEC edge12 = replRevEnd15 380 opt_rev_end15_380 edge12.closeR (Shadow15End.barrel15E 380 true) :=
    edgeR2_UEC_end15 1 (.end15 2) 57 8
  rw [hDef]; unfold replRevEnd15
  exact refPS_rename_split3 phiSeg132' hEq (refPS_phi132 ref_full_rev_end15_380.toRefPS hW)

private theorem core380To410R_UEC_ref : RefPS core380To410R_UEC core380To410R_S 15 0 := by
  unfold core380To410R_UEC core380To410R_S
  simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, renameProgram, List.map_append]
  have h1 : RefPS
      (renameProgram phiSeg132' (Shadow7.exitRestoreP 410 true ++ (Shadow20.MixedWindow.unpackW true 410 400 ++
        (unparkFlags410Seg ++ (lowOrientCut410Seg_51 ++ (ParkEndpoint410.parkInvP410 ++ unleave15EC_e2_cut7_UEC))))))
      (renameProgram phiSeg132' (Shadow7.exitRestoreP 410 true ++ (Shadow20.MixedWindow.unpackW true 410 400 ++
        (unparkFlags410Seg ++ (lowOrientCut410Seg_51 ++ (ParkEndpoint410.parkInvP410 ++ unleave15EC_e2_cut7_S)))))) 7 0 := by
    simp only [renameProgram, List.map_append]
    exact RefPS.appL _ (RefPS.appL _ (RefPS.appL _ (RefPS.appL _ (RefPS.appL _ ren_unleave15EC_e2_uec))))
  exact (((h1.app (RefPS.refl _)).app ren_edge12R_uec).app (RefPS.refl _)).cast (by decide : _ = 15) (by decide : _ = 0)

/-! ## Section 7: Top-Level `divide_UEC`, `multiply_UEC`, `contractsUEC`, and `certificateUEC` -/

private def cutRow380Div_UEC : Program :=
  unpack380BodyG0_Z ++ moveF3_380_in ++ core380To410F_UEC ++ move132To102Full ++ pack410BodyG0_Z ++ row380PacketsDiv

private def cutRow410Div_UEC : Program :=
  unpack410BodyG0_Z ++ core410To425F_UEC ++ move102To87Full ++ pack425BodyG0_Z ++
    (signErasePay (signPayUpToOpen 84 82) ++
      hostedPacket24NoDp (hosts1518 87 false) (depth1518 87 false) 82 ++
      oten87_24 83 false ++ signBracketPay (signPayUpTo 84))

private def archiveSeg450Ext24Div_UEC : Program :=
  unpack425BodyG0_Z ++
    renameProgram (rowSwapPerm24 87) (renameProgram TailB2.phiSeg87' preCore450Div_UEC) ++
    newDiv450Core_Z ++ e138Placed450

private def entryTailPrefix_UEC : Program :=
  group75SignExt24 true ++ cutRow380Div_UEC ++ cutRow410Div_UEC ++
    (archiveSeg450Ext24Div_UEC ++ archivePacketsExt24F) ++
    cutRowHighDiv_PC 62 47 450 465 90 3 ++ cutRowHighDiv_PC 47 32 465 480 93 3 ++
    cutRowHighDiv_PC 32 22 480 490 96 2 ++ cutRowHighDiv_PC 22 12 490 500 98 2 ++
    forwardLastExt24_PC

private def entryFieldHosted_UEC : Program :=
  StairSchedule.fieldRename
    (firstPacketQ1518 true ++ FourScratchWindow.clearProgram ++
      renameProgram Prefix1590.borrow entryTailPrefix_UEC) ++
    setupOpen100 ++ StairSchedule.hostedX ++ WindowParityCaller.signWin ++
    StairSchedule.fieldRename entryLowSuffix_Stack ++
    StairSchedule.hostedX ++ WindowFieldParity.setup

private theorem entryFieldHosted_UEC_ref : RefPS entryFieldHosted_UEC entryFieldHosted_Z 56 0 := by
  have h380 : RefPS cutRow380Div_UEC cutRow380Div_Z 24 0 := by
    unfold cutRow380Div_UEC cutRow380Div_Z
    exact (((RefPS.appL _ core380To410F_UEC_ref).appR _).appR _).appR _
  have h410 : RefPS cutRow410Div_UEC cutRow410Div_Z 12 0 := by
    unfold cutRow410Div_UEC cutRow410Div_Z
    exact (((RefPS.appL _ core410To425F_UEC_ref).appR _).appR _).appR _
  have h450 : RefPS archiveSeg450Ext24Div_UEC archiveSeg450Ext24Div_Z 20 0 := by
    unfold archiveSeg450Ext24Div_UEC archiveSeg450Ext24Div_Z
    exact ((((RefPS.refl _).app (preCore450Div_UEC_ref.rename_inj _ (Equiv.injective _))).app (RefPS.refl _)).app (RefPS.refl _)).cast (by decide : _ = 20) (by decide : _ = 0)
  have hTail : RefPS entryTailPrefix_UEC entryTailPrefix_Z 56 0 := by
    unfold entryTailPrefix_UEC entryTailPrefix_Z archiveRow450Ext24Div_Z
    exact (((((((((RefPS.refl _).app h380).app h410).app (h450.appR _)).app (RefPS.refl _)).app (RefPS.refl _)).app (RefPS.refl _)).app (RefPS.refl _)).app (RefPS.refl _)).cast (by decide : _ = 56) (by decide : _ = 0)
  unfold entryFieldHosted_UEC entryFieldHosted_Z
  exact ((((((refPS_fieldRename (RefPS.appL _ (hTail.rename_inj _ (Equiv.injective _)))).appR _).appR _).appR _).appR _).appR _).appR _

private def archiveSeg450Ext24Mul_UEC : Program :=
  newMul450Core_Z ++
    renameProgram (rowSwapPerm24 87) (renameProgram TailB2.phiSeg87' postCore450Mul_UEC) ++
    pack425BodyG0_Z

private def cutRow410Mul_UEC : Program :=
  (signErasePay (signPayUpTo 84) ++ oten87_24 83 true ++
    hostedPacket24NoEp (hosts1518 87 false) (depth1518 87 false) 82 ++
    signBracketPay (signPayUpToOpen 84 82)) ++
    unpack425BodyG0_Z ++ move87To102Full ++ core410To425R_UEC ++ pack410BodyG0_Z

private def cutRow380Mul_UEC : Program :=
  row380PacketsMul ++ unpack410BodyG0_Z ++ move102To132Full ++
    core380To410R_UEC ++ moveF3_380_out ++ pack380BodyG0_Z

private def exitHeadSuffix_UEC : Program :=
  reverseLastExt24_PC ++
    cutRowHighMul_PC 22 12 490 500 98 2 ++ cutRowHighMul_PC 32 22 480 490 96 2 ++
    cutRowHighMul_PC 47 32 465 480 93 3 ++ cutRowHighMul_PC 62 47 450 465 90 3 ++
    (archivePacketsExt24R ++ archiveSeg450Ext24Mul_UEC) ++
    cutRow410Mul_UEC ++ cutRow380Mul_UEC ++ group75SignExt24 false

private def exitFieldHosted_UEC : Program :=
  WindowFieldParity.setup ++ StairSchedule.hostedX ++
    StairSchedule.fieldRename exitLowPrefix_Stack ++
    setupOpen100 ++ StairSchedule.hostedX ++ WindowParityCaller.signWin ++
    StairSchedule.fieldRename
      (renameProgram Prefix1590.borrow exitHeadSuffix_UEC ++
        FourScratchWindow.unprefix ++ firstPacketQ1518 false)

private theorem exitFieldHosted_UEC_ref : RefPS exitFieldHosted_UEC exitFieldHosted_Z 37 1 := by
  have h450 : RefPS archiveSeg450Ext24Mul_UEC archiveSeg450Ext24Mul_Z 14 1 := by
    unfold archiveSeg450Ext24Mul_UEC archiveSeg450Ext24Mul_Z
    exact (((RefPS.refl _).app (postCore450Mul_UEC_ref.rename_inj _ (Equiv.injective _))).app (RefPS.refl _)).cast (by decide : _ = 14) (by decide : _ = 1)
  have h410 : RefPS cutRow410Mul_UEC cutRow410Mul_Z 8 0 := by
    unfold cutRow410Mul_UEC cutRow410Mul_Z
    exact (((RefPS.refl _).app core410To425R_UEC_ref).app (RefPS.refl _)).cast (by decide : _ = 8) (by decide : _ = 0)
  have h380 : RefPS cutRow380Mul_UEC cutRow380Mul_Z 15 0 := by
    unfold cutRow380Mul_UEC cutRow380Mul_Z
    exact ((((RefPS.refl _).app core380To410R_UEC_ref).app (RefPS.refl _)).app (RefPS.refl _)).cast (by decide : _ = 15) (by decide : _ = 0)
  have hHead : RefPS exitHeadSuffix_UEC exitHeadSuffix_Z 37 1 := by
    unfold exitHeadSuffix_UEC exitHeadSuffix_Z archiveRow450Ext24Mul_Z
    exact (((((((((RefPS.refl _).app (RefPS.refl _)).app (RefPS.refl _)).app (RefPS.refl _)).app (RefPS.refl _)).app (RefPS.appL _ h450)).app h410).app h380).app (RefPS.refl _)).cast (by decide : _ = 37) (by decide : _ = 1)
  unfold exitFieldHosted_UEC exitFieldHosted_Z
  exact RefPS.appL _ (refPS_fieldRename (((hHead.rename_inj _ (Equiv.injective _)).appR _).appR _))

def divide_UEC : Program :=
  phasePlace walkTrue380F_UEC ++
    phasePlace firstPack380Tail_Z ++
    kernelPlace entryFieldHosted_UEC ++
    phasePlace reverseEnd ++
    phasePlace (walkFalse450Ext24R_UEC 55) ++
    phasePlace (renameProgram Stair44WalkMap.first (FrontierEntry1591NativeH.inverse base))

def mulBeforeExit_UEC : Program :=
  phasePlace (renameProgram Stair44WalkMap.first (Rolling1588TickGap.forward false 1 15)) ++
  phasePlace (renameProgram Stair44WalkMap.rest (Rolling1588TickGap.forward false 16 29)) ++
  phasePlace (renameProgram Stair44WalkMap.rest mulBeforeExit_mid_UEC)

def mulAfterExit_UEC (k : Nat) : Program :=
  phasePlace (renameProgram Stair44WalkMap.rest (Shadow7.exitLoadP 450 false ++ Rolling1588TickGap.forward false 451 54)) ++
  phasePlace forwardEnd ++
  kernelPlace exitFieldHosted_UEC ++
  phasePlace firstUnpack380Head_Z ++
  phasePlace walkTrue380R_UEC ++
  exitX1518 k

def multiply_UEC (k : Nat) : Program :=
  mulBeforeExit_UEC ++ KCutStack.tinyMulExit_cut ++ mulAfterExit_UEC k

-- Caller-domain wire inclusions (straight from `divSites_Z` and `mulSites_Z 0`, ZERO barrel unfolding!)
private theorem wires_sub_appL {A B : Program} {S : Finset Wire} (h : wires (A ++ B) ⊆ S) : wires A ⊆ S := by
  rw [wires_append] at h; exact (Finset.union_subset_iff.mp h).1

private theorem wires_sub_appR {A B : Program} {S : Finset Wire} (h : wires (A ++ B) ⊆ S) : wires B ⊆ S := by
  rw [wires_append] at h; exact (Finset.union_subset_iff.mp h).2

private theorem renameProgram_app_uec (f : Wire → Wire) (A B : Program) :
    renameProgram f (A ++ B) = renameProgram f A ++ renameProgram f B := List.map_append ..

private theorem div_caller_pieces :
    wires (renameProgram phaseHost walkTrue380F_S) ⊆ StairSemanticFinal.callerDomain ∧
    wires entryFieldHosted_Z ⊆ StairSemanticFinal.callerDomain ∧
    wires (renameProgram phaseHost (walkFalse450Ext24R_S 55)) ⊆ StairSemanticFinal.callerDomain := by
  have h := divSites_Z
  unfold divRaw_Z divHead_Z N1Skel.divTailS at h
  have hHead := wires_sub_appL h
  have hTail := wires_sub_appR h
  rw [renameProgram_app_uec, renameProgram_app_uec] at hHead
  rw [renameProgram_app_uec] at hTail
  exact ⟨wires_sub_appR (wires_sub_appL (wires_sub_appL (wires_sub_appL hHead))),
         wires_sub_appR (wires_sub_appL hHead),
         wires_sub_appL hTail⟩

private theorem mul_caller_pieces :
    wires (renameProgram phaseHost (renameProgram Stair44WalkMap.rest mulBeforeExit_mid_S)) ⊆ StairSemanticFinal.callerDomain ∧
    wires exitFieldHosted_Z ⊆ StairSemanticFinal.callerDomain ∧
    wires (renameProgram phaseHost walkTrue380R_S) ⊆ StairSemanticFinal.callerDomain := by
  have h := mulSites_Z 0
  unfold mulRaw_Z at h
  have h1 := wires_sub_appL (wires_sub_appL h)
  have h2 := wires_sub_appR (wires_sub_appL h)
  have h3 := wires_sub_appR h
  rw [renameProgram_app_uec, renameProgram_app_uec] at h1
  rw [renameProgram_app_uec, renameProgram_app_uec] at h3
  have hWalk := wires_sub_appR (wires_sub_appL h1)
  have hW : walkFalse450Ext24F_S 54 =
      renameProgram Stair44WalkMap.first (Rolling1588TickGap.forward false 1 15) ++
      renameProgram Stair44WalkMap.rest (Rolling1588TickGap.forward false 16 29 ++
        mulBeforeExit_mid_S ++
        (Shadow20.MergeCut_h31.tickWX450_h31 ++ Shadow7.exitLoadP 450 false ++ Rolling1588TickGap.forward false 451 54)) := by
    unfold walkFalse450Ext24F_S mixedFalse450Ext24F_S forwardSuffix450P_S exitNew450F_S mulBeforeExit_mid_S
    have hexit : ∀ a b c d e : Program,
        [a, b, c, d, e].flatten = [a, b, c].flatten ++ (d ++ e) := by
      intro a b c d e; simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
    simp only [List.flatten_append, hexit, List.append_assoc]
  rw [hW, renameProgram_app_uec, renameProgram_app_uec, renameProgram_app_uec,
      renameProgram_app_uec, renameProgram_app_uec] at hWalk
  exact ⟨wires_sub_appR (wires_sub_appL (wires_sub_appR hWalk)),
         h2,
         wires_sub_appR (wires_sub_appL h3)⟩

theorem divide_UEC_ref : RefPS divide_UEC divide_Stack_Z 553 1 := by
  have hdom := div_caller_pieces
  have h1 := refPS_phasePlace walkTrue380F_UEC_ref hdom.1
  have h2 := refPS_kernelPlace entryFieldHosted_UEC_ref hdom.2.1
  have h3 := refPS_phasePlace (walkFalse450Ext24R_UEC_ref 55) hdom.2.2
  unfold divide_UEC divide_Stack_Z
  exact (((((h1.app (RefPS.refl _)).app h2).app (RefPS.refl _)).app h3).app (RefPS.refl _)).cast (by decide : _ = 553) (by decide : _ = 1)

theorem multiply_UEC_ref (k : Nat) : RefPS (multiply_UEC k) (multiply_Stack_Z k) 533 1 := by
  have hdom := mul_caller_pieces
  have h1 : RefPS mulBeforeExit_UEC KCutStack.mulBeforeExit 347 0 := by
    unfold mulBeforeExit_UEC KCutStack.mulBeforeExit
    change RefPS (_ ++ _ ++ phasePlace (renameProgram Stair44WalkMap.rest mulBeforeExit_mid_UEC))
                 (_ ++ _ ++ phasePlace (renameProgram Stair44WalkMap.rest mulBeforeExit_mid_S)) 347 0
    exact RefPS.appL _ (refPS_phasePlace (mulBeforeExit_mid_UEC_ref.rename_inj _ (Equiv.injective _)) hdom.1)
  have h2 := refPS_kernelPlace exitFieldHosted_UEC_ref hdom.2.1
  have h3 := refPS_phasePlace walkTrue380R_UEC_ref hdom.2.2
  have hAft : RefPS (mulAfterExit_UEC k) (mulAfterExit_Z k) 186 1 := by
    unfold mulAfterExit_UEC mulAfterExit_Z
    exact ((((((RefPS.refl _).app (RefPS.refl _)).app h2).app (RefPS.refl _)).app h3).app (RefPS.refl _)).cast (by decide : _ = 186) (by decide : _ = 1)
  unfold multiply_UEC multiply_Stack_Z
  exact ((h1.app (RefPS.refl _)).app hAft).cast (by decide : _ = 533) (by decide : _ = 1)

/-! ### `ContractsP` Transfer Under `RefPS` (Exact Mirror of `KCutStack.contractsP_of_cutM`!) -/

private theorem pieceOK_of_wsub_uec {holes : List Wire} {f : Wire → Wire} {P Q : Program}
    (hsub : wires P ⊆ wires Q) (h : PieceOK holes f Q) : PieceOK holes f P :=
  ⟨fun x hx => h.1 x (hsub hx), fun x hx => h.2 x (hsub hx)⟩

private theorem refPS_programOfP {D' D : Program} {Mu' Mu : Nat → Program} {nD nM sD sM : Nat}
    (sqP : Fp → Program) (hD : RefPS D' D nD sD) (hM : ∀ k, RefPS (Mu' k) (Mu k) nM sM) (C : Point) :
    RefPS (N1Routed.programOfP D' Mu' sqP C) (N1Routed.programOfP D Mu sqP C)
      (match C with | .zero => 0 | .some _ => nD + nM)
      (match C with | .zero => 0 | .some _ => sD + sM) := by
  cases C with
  | zero => exact RefPS.refl []
  | @some cx cy hc =>
    have hG : RefPS (N1Routed.genericOfP D' Mu' sqP cx cy) (N1Routed.genericOfP D Mu sqP cx cy)
        (nD + nM) (sD + sM) :=
      ((((((RefPS.refl _).app (RefPS.refl _)).app hD).app (RefPS.refl _)).app (hM cx.val)).app (RefPS.refl _)).cast
        (by omega : 0 + 0 + nD + 0 + nM + 0 = nD + nM) (by omega : 0 + 0 + sD + 0 + sM + 0 = sD + sM)
    have hBG := (hG.rename_inj _ FlagTop.rho_injective).rename_inj _ (Equiv.swap layout.doubleSelect layout.control).injective
    have hF : RefPS (N1Routed.finiteOfP D' Mu' sqP (.some hc) cx cy)
        (N1Routed.finiteOfP D Mu sqP (.some hc) cx cy) (nD + nM) (sD + sM) :=
      (RefPS.appL _ hBG).appR _
    exact hF.rename_inj _ (Wrapper5.U layout).injective

theorem contractsP_of_refPS {D' D : Program} {Mu' Mu : Nat → Program} {sqP : Fp → Program}
    {dT dM dS nD nM sD sM : Nat} (hle : nD + nM ≤ dT)
    (hC : N1CertV1aT4.ContractsP D Mu sqP dT dM dS)
    (hD : RefPS D' D nD sD) (hM : ∀ k, RefPS (Mu' k) (Mu k) nM sM) :
    N1CertV1aT4.ContractsP D' Mu' sqP (dT - (nD + nM)) dM (dS + sD + sM) where
  div_pieceOK := pieceOK_of_wsub_uec hD.wsub hC.div_pieceOK
  mul_pieceOK k := pieceOK_of_wsub_uec (hM k).wsub (hC.mul_pieceOK k)
  div_physical := hD.phys hC.div_physical
  mul_physical k := (hM k).phys (hC.mul_physical k)
  div_mul_counts k := by
    obtain ⟨hT, hMc, hS⟩ := hC.div_mul_counts k
    have hDT := hD.tof; have hDM := hD.mle; have hDS := hD.slots
    have hMT := (hM k).tof; have hMM := (hM k).mle; have hMS := (hM k).slots
    exact ⟨by omega, by omega, by omega⟩
  semantic C b R := (refPS_programOfP sqP hD hM C).triple (hC.semantic C b R)

/-- Parameterized `ContractsP` for `divide_UEC` + `multiply_UEC` (`dT = 18,131`, `-1,085 T` net vs HEAD `Z2`)!
    Works with BOTH HEAD's `squareR34Super` AND `C-Full`'s upgraded square (`1`-line swap!). -/
theorem contractsUEC (sqP : Fp → Program) (hSq : ∀ k : Fp, SqOddContract.SquareOddNC (sqP k) k) :
    N1CertV1aT4.ContractsP divide_UEC multiply_UEC sqP 18131 22652 15446035 :=
  contractsP_of_refPS (by decide)
    (KCutStack.contractsP_of_cutM (by decide)
      (contractsSweepConstGe_raw
        ECDSAAdd.Entrant.W4_Q1518_ShadowCodec450Wire.divMainHooks
        ECDSAAdd.Entrant.W4_Q1518_SweepConstGeWire.dxStockSpec_Z_proved
        ECDSAAdd.Entrant.W4_Q1518_SweepConstGeWire.seg450DivSpec_Z_proved
        ECDSAAdd.Entrant.N1KDd.ren_unleaveXE5_sim
        ECDSAAdd.Entrant.N1KDd.ren_edge45P_R_sim
        sqP hSq)
      (ReadoutCut.CutM.refl divide_Stack_Z)
      multiply_Stack_Z_cut_spec)
    divide_UEC_ref multiply_UEC_ref

def entryUECCFull : Challenge.Entry :=
  N1CertV1aT4.entryOfP divide_UEC multiply_UEC OptSquareCFullWire.squareCFull

def boundsUECCFull : Challenge.Bounds := ⟨2018424, 1509772, 1518, 72000000⟩

theorem certificateUECCFull : Challenge.Certificate entryUECCFull boundsUECCFull :=
  N1CertV1aT4.certificateP_of divide_UEC multiply_UEC
    OptSquareCFullWire.squareCFull OptSquareCFullWire.sqCFull
    (contractsUEC OptSquareCFullWire.squareCFull OptSquareCFullWire.sqCFull.odd_ok)
    boundsUECCFull (by decide) (by decide) (by decide) (by decide)

end ECDSAAdd.Entrant.UECWire
end UEC_Wire_Inlined


