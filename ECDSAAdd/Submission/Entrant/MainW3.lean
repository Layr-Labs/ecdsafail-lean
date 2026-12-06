import ECDSAAdd.Challenge.Contract
import ECDSAAdd.Framework.Semantics
import ECDSAAdd.Framework.WireRename
import ECDSAAdd.Submission.Entrant.FullLogic
import ECDSAAdd.Submission.Entrant.BOptimizations
import ECDSAAdd.Submission.Entrant.StairSideA
import ECDSAAdd.Submission.Entrant.QTop
import ECDSAAdd.Submission.Entrant.Stair44Stock
import ECDSAAdd.Submission.Entrant.CRT
import ECDSAAdd.Submission.Entrant.MainP1
import ECDSAAdd.Submission.Entrant.Mixed20D
import ECDSAAdd.Submission.Entrant.OddField
import ECDSAAdd.Framework.RunAppendAgreement
import Mathlib.Tactic
import ECDSAAdd.Framework.WireRenamePool
import ECDSAAdd.Framework.RecordedPaths
import ECDSAAdd.Framework.MeasuredLocality
import ECDSAAdd.Submission.Entrant.MainM0
set_option linter.constructorNameAsVariable false

section
/-!
# Wave 3 Module 2 (`W3_Walk395`): Walk Remap & New Checkpoint Row at `t_0 = 395` (`B = 117`)

Zero edits to cached base modules `Prelude..MainA`.
Contains:
1. `Shadow7` `j = 2, 3, 4, 5` (`midSpan`, ticks `75..120`, packets `15..23`) 18-pair `rebindMany`
   onto clean already-archived holes `H(2..19)` (0 T, 0 M, 0 slots, zero `Omit18` hits).
2. `ParkEndpoint395` (`src = [1631, 1632, 1633]`, `dst = [904, 905, 906]`) and
   `Orient395` (`orient395Phys` / `orient395Field`, `B = 117`, `117 T, 0 M`).
3. `StairCodec117` on the verified 246-wire `phaseRelabel`-fixed pool `pool246` (zero `base 1797`,
   `S 116 = base 2409`, `C[0..43]` decoder reuse -> `230 T / 368 M` pack, `367 T / 231 M` unpack).
4. Exact collision-free 18-pair `rowSwapPairs B` for ALL 6 rows `B ∈ {87, 62, 47, 32, 22, 12}` plus
   0-T disjoint `move117To87` (`10` pairs) and `move9_87_62` (`9` pairs).
5. `ArchiveFieldScratchExt` (`H(30..47) -> H(112..129)`) and `fieldHookExt` (100% disjoint from
   all `packetSites(1..89)` and `Omit18`).
6. `SignLoan395`, `hosts1524`, `phiSeg117` (357-wire injective map), `core395To425F/R` (preserving
   `MergeCut` edge `e2 -> e3` and `forwardSuffixX true` / `interiorPrefixR true`), and
   `cutRow395Div` / `cutRow395Mul`.
-/

section
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W3_Walk395

open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open StairLoan StairPhysicalLayout StairSiteAvoidance W3_Roles


/-! ## 1. `Shadow7` `midSpan` (`ticks 75..120`) 18-Pair `rebindMany` -/

/-- The 18 pre-walk logical history-hole wires of ticks `75..119` (`H(30..47)` = `base 1105..1147`),
    which are the COMPLETE preimage of `omit18Phys` under `phasePlaceB ∘ Stair44WalkMap.rest`. -/
def omit18PreWalk : List Wire := omit18Base

/-- The 18 clean pre-walk target holes `H(2..19)` (packets `1..9`, ticks `5..49`),
    already archived and erased to `0` before tick `60 < 75` and untouched during ticks `[75..120]`. -/
def sh7Hosts18 : List Wire := (List.range' 2 18).map (fun k => base (Placement5.H k))

theorem sh7_rebind_len : omit18PreWalk.length = 18 ∧ sh7Hosts18.length = 18 := by decide +kernel

theorem sh7_rebind_nodup : (omit18PreWalk ++ sh7Hosts18).Nodup :=
  PeakNodup.nodup_of_mask _ (by decide +kernel)

/-- Every target in `sh7Hosts18` maps under `phasePlaceB ∘ Stair44WalkMap.rest` strictly into `good1524B`,
    and is strictly inside `WindowCovered.domainW`. -/
theorem sh7Hosts18_good1524 :
    sh7Hosts18.all (fun q =>
      StairPacket.WindowCovered.domainW q &&
      good1524B (StairPlaceFast.phasePlaceB (Stair44WalkMap.rest q))) = true := by
  decide +kernel

/-- Exact pre-walk bijection on `0..2999`: `omit18PreWalk` is the COMPLETE preimage of `omit18Phys`
    under `phasePlaceB ∘ Stair44WalkMap.rest`. -/
theorem omit18PreWalk_complete :
    (List.range 3000).all (fun q =>
      !(omit18B (StairPlaceFast.phasePlaceB (Stair44WalkMap.rest q))) ||
        decide (q ∈ omit18PreWalk)) = true := by
  decide +kernel

/-- Wrap the `midSpan` sub-walk (`j = 2, 3, 4` plus the `(j4, j5)` pack/archive transition) with
    the 18-pair clean hole rebind (`0 T`, `0 M`, `0` extra slots). -/
def rebindShadow7Mid (P : Program) : Program :=
  StairLoan.rebindMany omit18PreWalk sh7Hosts18 P

theorem rebindShadow7Mid_counts (P : Program) :
    toffoliCount (rebindShadow7Mid P) = toffoliCount P ∧
    measurementCount (rebindShadow7Mid P) = measurementCount P ∧
    Challenge.gateSlots (rebindShadow7Mid P) = Challenge.gateSlots P := by
  have rc := StairLoan.rebindMany_counts omit18PreWalk sh7Hosts18 P
  exact ⟨rc.1, rc.2, StairSlotsLib.rebindMany_slots omit18PreWalk sh7Hosts18 P⟩

theorem rebindShadow7Mid_physical (P : Program) (hp : GatePhysical P) :
    GatePhysical (rebindShadow7Mid P) :=
  StairLoan.rebindMany_physical omit18PreWalk sh7Hosts18 P hp

theorem rebindShadow7Mid_avoids_omit18 (P : Program)
    (hfree : ∀ h ∈ sh7Hosts18, h ∉ wires P) :
    ∀ r ∈ omit18PreWalk, r ∉ wires (rebindShadow7Mid P) :=
  StairLoan.rebindMany_roles_free omit18PreWalk sh7Hosts18 P
    (sh7_rebind_len.1.trans sh7_rebind_len.2.symm) sh7_rebind_nodup hfree

theorem rebindShadow7Mid_run (P : Program) (s : State) (m : List Bool)
    (hIn : ∀ q ∈ omit18PreWalk ++ sh7Hosts18, s.basis q = false)
    (hOut : ∀ q ∈ omit18PreWalk ++ sh7Hosts18, (run P m s).basis q = false) :
    run (rebindShadow7Mid P) m s = run P m s :=
  StairLoan.rebindMany_run omit18PreWalk sh7Hosts18 P s m hIn hOut

/-! ## 2. `ParkEndpoint395` at `t_0 = 395` (`B = 117`, `Shadow15E` Boundary `e1 -> e2`) -/

namespace ParkEndpoint395

open ECDSAAdd.Entrant.StairPacket
open ECDSAAdd.Entrant.StairPacket.Partial
open ECDSAAdd.Entrant.StairPacket.GateMirror
open ECDSAAdd.Entrant.StairPacket.ArchivePortAction

/-- At `t = 395`: `railP 395 = 118`, `sbP 395 = sb15E 395 = 51`, `wpP 395 = 52`,
    `bTopP 395 = 903`, `e0P 395 = 1625`. -/
theorem params395 :
    railP 395 = 118 ∧ Shadow7.sbP 395 = 51 ∧ Shadow15End.sb15E 395 = 51 ∧
    Shadow7.wpP 395 = 52 ∧ bTopP 395 = 903 ∧ Shadow7.e0P 395 = 1625 := by
  decide +kernel

def src : List Wire := [1631, 1632, 1633]
def dst : List Wire := [904, 905, 906]
def pairs : List (Wire × Wire) := [(904, 1631), (905, 1632), (906, 1633)]

def parkOps395 : List Gate := swapsG pairs
def parkP395 : Program := GateMirror.forward parkOps395
def parkInvP395 : Program := GateMirror.inverse parkOps395

theorem park395_counts :
    toffoliCount parkP395 = 0 ∧ toffoliCount parkInvP395 = 0 ∧
    measurementCount parkP395 = 0 ∧ measurementCount parkInvP395 = 0 ∧
    Challenge.gateSlots parkP395 = 9 ∧ Challenge.gateSlots parkInvP395 = 9 := by
  decide +kernel

theorem park395_phys : GatePhysical parkP395 ∧ GatePhysical parkInvP395 :=
  physical_of_proper parkOps395 (by decide)

theorem park395_cov :
    WindowCovered.CoveredW parkP395 ∧ WindowCovered.CoveredW parkInvP395 := by
  have hall : AllW (fun q => WindowCovered.domainW q = true) parkOps395 := fun g hg q hq =>
    List.all_eq_true.mp (List.all_eq_true.mp
      (by decide : parkOps395.all (fun g => g.wires.all WindowCovered.domainW) = true) g hg) q hq
  exact allW_programs hall

theorem park395_good1524 :
    (src ++ dst).all (fun q => good1524B (StairPlaceFast.phasePlaceB (Stair44WalkMap.rest q))) = true := by
  decide +kernel

def stash (payload : State) (s : State) : State :=
  ⟨s.phase, fun q => if q ∈ dst then payload.basis (backMap pairs q) else s.basis q⟩

theorem commutes (p : Program) (free : ∀ q ∈ dst, q ∉ wires p) (m : List Bool) (payload s : State) :
    run p m (stash payload s) = stash payload (run p m s) := by
  have agree : ∀ q ∈ wires p, (stash payload s).basis q = s.basis q := by
    intro q hq
    have hnd : q ∉ dst := fun hd => free q hd hq
    simp [stash, hnd]
  have eq := run_local_increment p (stash payload s) s m agree
  apply state_eq
  · have hp := eq.1
    change ((run p m (stash payload s)).phase ^^ s.phase) = ((run p m s).phase ^^ s.phase) at hp
    change (run p m (stash payload s)).phase = (run p m s).phase
    revert hp
    cases (run p m (stash payload s)).phase <;> cases (run p m s).phase <;> cases s.phase <;> decide
  · intro q
    by_cases hq : q ∈ wires p
    · have hnd : q ∉ dst := fun hd => free q hd hq
      simpa [stash, hnd] using eq.2 q hq
    · have p1 := run_preserves_outside p m (stash payload s) q hq
      have p2 := run_preserves_outside p m s q hq
      by_cases hd : q ∈ dst
      · simpa [stash, hd] using p1
      · simp only [stash, hd, ↓reduceIte] at p1 ⊢
        exact p1.trans p2.symm

theorem tag_address (s other : State) :
    (stash s other).basis 904 = s.basis 1631 ∧
    (stash s other).basis 905 = s.basis 1632 ∧
    (stash s other).basis 906 = s.basis 1633 := by
  simp [stash, dst, pairs, backMap]

end ParkEndpoint395

/-! ## 3. Exact Collision-Free 18-Pair `rowSwapPairs B` (`B ∈ {87, 62, 47, 32, 22, 12}`) -/

/-- The 18 omitted `bSite[14..22] ++ cSite[14..22]` wires in field-tail coordinates (= `omit18_H`). -/
def rowOmit18 : List Wire :=
  (List.range 9).map (fun i => bSite (14 + i)) ++ (List.range 9).map (fun i => cSite (14 + i))

/-- Verified collision-free 18-wire clean targets for each row `B ∈ {87, 62, 47, 32, 22, 12}`
    (first 9 replace `bSite[14..22]`, last 9 replace `cSite[14..22]`; 100% disjoint from
    `declaredSites B`, `bSite[0..B]`, `cSite[0..B-1]`, `restSites B`, `hosts1524 B`, `extraPool` used
    wires, and `holes62`; 100% fixed by `phaseRelabel`). -/
def rowTargets18 (B : Nat) : List Wire :=
  if B = 87 then
    [1046, 1048, 1605, 1602, 1600, 1597, 1595, 1592, 1590,
     1587, 1585, 1582, 1580, 1577, 1575, 1572, 1570, 1567]
  else if B = 62 then
    [1750, 1747, 1745, 1742, 1740, 1737, 1735, 1732, 1730,
     1046, 1048, 1727, 1725, 1722, 1720, 1717, 1715, 1712]
  else if B = 47 then
    [1046, 1048, 1288, 1293, 1298, 1810, 1805, 1800, 1795,
     1790, 1785, 1780, 1775, 1770, 1765, 1760, 1755, 1752]
  else if B = 32 then
    [1046, 1048, 1213, 1216, 1218, 1221, 1223, 1226, 1228,
     1231, 1233, 1236, 1238, 1241, 1243, 1246, 1248, 1251]
  else if B = 22 then
    [1046, 1048, 1166, 1168, 1171, 1173, 1176, 1178, 1181,
     1183, 1186, 1188, 1191, 1193, 1196, 1198, 1201, 1203]
  else
    [1046, 1048, 1113, 1118, 1166, 1168, 1171, 1173, 1176,
     1178, 1181, 1183, 1186, 1188, 1191, 1193, 1196, 1198]

def rowSwapPairs (B : Nat) : List (Wire × Wire) :=
  rowOmit18.zip (rowTargets18 B)

def rowSwapPerm (B : Nat) : Equiv.Perm Wire :=
  swapPerm (rowSwapPairs B)

def rowSwapB (B : Nat) (q : Wire) : Wire :=
  swapPermB (rowSwapPairs B) q

theorem rowSwapPerm_eqB (B : Nat) (q : Wire) : rowSwapPerm B q = rowSwapB B q :=
  swapPerm_eqB (rowSwapPairs B) q

/-- All 6 row swap target lists have length 18, are `Nodup` and disjoint from `rowOmit18`,
    lie strictly inside `good1524B`, and are 100% fixed by `phaseRelabel`. -/
theorem rowTargets18_valid :
    ([87, 62, 47, 32, 22, 12] : List Nat).all (fun B =>
      let ts := rowTargets18 B
      (ts.length == 18) &&
      StairLoan.nodupMask (rowOmit18 ++ ts) 0 &&
      ts.all (fun q => good1524B (StairPlaceFast.outerPlaceB q))) = true := by
  decide +kernel

/-! helper-m0 shared helper (insert ONCE in MainM0, namespace ECDSAAdd.Entrant.W3_Walk395, before the first
    theorem that uses it; the first user is `rowSites_swapped_good1524`). `good1524B` (four range/equality
    tests, ~0.8 ms of kernel time per call) becomes one GMP bit test of a 1,524-bit literal mask. -/

/-- `arenaB` is exactly membership in `arenaNat`. -/
private theorem arenaB_iff_m0 (v : Nat) :
    StairPhysicalLayout.arenaB v = true ↔ v ∈ StairPhysicalLayout.arenaNat := by
  constructor
  · exact W3_Roles.arenaB_sound v
  · intro h
    simp only [StairPhysicalLayout.arenaNat, List.mem_append, List.mem_cons, List.mem_range'_1,
      List.not_mem_nil, or_false] at h
    simp only [StairPhysicalLayout.arenaB, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    omega

/-- Bit `v` is set iff `good1524B v` (the 1,524 live wires of the `Q = 1,524` universe). -/
private def good1524Mask : Nat :=
  203412410476891800777657991470897068210757132013094485519723394319069734522067195854074438754537358593933614313583470707033085699306062726769165909062016343672550247558122882163036920003303787096762058012263180260679789726800195303550683493825153639327604330112134909825597318940401955432828588043901928950814453252314241899188495334690100092710750143167542658373385523561126904398704004582527422356170101507830188869052152535573741535095209544691684041446327557294940113677126680188733259014796825202338149943571215046196789799002249904838086713126676306973059353589447905943579414810839913940975947050772722049570136708658078181319275037317873100497948364640611138944889823966562514710003286850663434364388826738238487271225989777077440782027278701224996523725517757478368223253843639275993818604410034723371692238073995758251891595124683691337954308009291792890055720308710845887305978556433752712278891383327977119645159332306557917593936509350165194102795275262863370893725563250744382396873563165336898450884418517675373931609524282349413954141428448772292835593176263702205715625167097194492057020634268385320607538493791860151484086507217824765987634252253860007149301554420616224273309864544473622222412642929903310518849916101981326001588932043846953750909172780698694847492064936744080919215908077014195527062993039590132545658188715692232218874224566580571794871535060314952413430482581548791737014215787997916975915949018070742509149106916041533781731516156831852324260101994739606108263061158744325432887024166778447524381426689719212606805564915216792325205677767630855013234816646955945140515729345994172574875018165155085036779318338290999160836057977645724978527964547192754564666991028092774468557723069893793997879494446875547379840300853620137881667165752945576588231083463305139261676468314972703455325237701766853128693658765103818607250720693482218463564608030027176105052077781256635778085175295741927497150048365566260725947478835749107654345458240207466090936459334661963485096945683581740173396294494907821505378744077234869625805702024622402832842180316253483918990928208862799805337073491836668364146115973338253608960828245362396394711387498297358939213129731857126315575005761872600024075643204362261526603555082933240162503766108381002401973593541278479535477667907209942806198737788759943818176242738636999849564071770253800425337757907997663642341581346112868515792068004267883066384362913876068445003378023331236777511277890481194074785092950918464785316975780280243180767261987637793149588253589057015919786976425556038126148539639568246820670973920078810691442700770599800878963906871455501817511482505232623414711597686931707613248863325260862173083334969568080855764485524461331675735684561008968096113456571873149167747356479823944022267894199100474971006846778496855366350733208052516464639250219434499156526662179092067022649789263545220424054644051286028202983188965725173830357536334764242235582100824838373375

private theorem good1524B_eqM : good1524B = fun v => good1524Mask.testBit v := by
  have hm : good1524Mask = StairLoan.maskOf StairPhysicalLayout.arenaNat ^^^
      (StairLoan.maskOf StairPhysicalLayout.arenaNat &&& (StairLoan.maskOf StairPhysicalLayout.oldHolesNat |||
        StairLoan.maskOf StairPhysicalLayout.newHolesNat ||| StairLoan.maskOf W3_Roles.omit18Phys)) := by
    decide +kernel
  funext v
  have e1 := Bool.eq_iff_iff.mpr ((arenaB_iff_m0 v).trans decide_eq_true_iff.symm)
  have e2 := Bool.eq_iff_iff.mpr ((W3_Roles.oldB_iff v).trans decide_eq_true_iff.symm)
  have e3 := Bool.eq_iff_iff.mpr ((W3_Roles.newB_iff v).trans decide_eq_true_iff.symm)
  have e4 := Bool.eq_iff_iff.mpr ((W3_Roles.omit18B_iff v).trans decide_eq_true_iff.symm)
  rw [hm]
  simp only [W3_Roles.good1524B, e1, e2, e3, e4, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or,
    StairLoan.testBit_maskOf]
  cases decide (v ∈ StairPhysicalLayout.arenaNat) <;> cases decide (v ∈ StairPhysicalLayout.oldHolesNat) <;>
    cases decide (v ∈ StairPhysicalLayout.newHolesNat) <;> cases decide (v ∈ W3_Roles.omit18Phys) <;> rfl

/-- `W3_Roles.swapPermB` fixes every wire that occurs in none of its pairs. -/
private theorem swapPermB_fix : ∀ (ps : List (Nat × Nat)) (q : Nat),
    q ∉ ps.map Prod.fst → q ∉ ps.map Prod.snd → W3_Roles.swapPermB ps q = q
  | [], _, _, _ => rfl
  | (a, b) :: ps, q, h1, h2 => by
    simp only [List.map_cons, List.mem_cons, not_or] at h1 h2
    simp only [W3_Roles.swapPermB, swapPermB_fix ps q h1.2 h2.2, StairPlaceFast.swB_eq, StairPlaceFast.sw,
      if_neg h1.1, if_neg h2.1]

/-- Mask-guarded `rowSwapB`: the 18-step swap chain runs only for wires inside the swap support. -/
private def rowSwapG (B : Nat) (q : Wire) : Wire :=
  if (StairPacket.WindowBankCheck.maskOf
      ((rowSwapPairs B).map Prod.fst ++ (rowSwapPairs B).map Prod.snd)).testBit q
  then rowSwapB B q else q

private theorem rowSwapB_eqG : rowSwapB = rowSwapG := by
  funext B q
  unfold rowSwapG
  split
  · rfl
  · rename_i h
    rw [StairPacket.WindowBankCheck.maskOf_testBit, List.contains_append, Bool.or_eq_true, not_or,
      List.contains_iff_mem, List.contains_iff_mem] at h
    exact swapPermB_fix _ q h.1 h.2

/-- Verify that for each row `B ∈ {87, 62, 47, 32, 22, 12}`, `rowSwapPerm B` maps EVERY wire of
    `StairPhysicalLayout.rowSites B` strictly into `good1524B`! -/
theorem rowSites_swapped_good1524 :
    ([87, 62, 47, 32, 22, 12] : List Nat).all (fun B =>
      (StairPhysicalLayout.rowSites B).all (fun q =>
        good1524B (StairPlaceFast.outerPlaceB (rowSwapB B q)))) = true := by
  rw [rowSwapB_eqG, good1524B_eqM]
  decide +kernel

/-- 9-wire 0-T move transitioning `bSite[14..22]` from `rowSwap87` to `rowSwap62` right before `pack 62`
    (and exact reverse `move9_62_87` for multiplication right after `unpack 62`). -/
def move9Pairs87To62 : List (Wire × Wire) :=
  ((rowTargets18 87).take 9).zip ((rowTargets18 62).take 9)

def move9_87_62 : Program :=
  move9Pairs87To62.flatMap (fun p => StairPhysicalLayout.moveWire p.1 p.2)

def move9_62_87 : Program :=
  move9Pairs87To62.reverse.flatMap (fun p => StairPhysicalLayout.moveWire p.2 p.1)

theorem move9_counts :
    toffoliCount move9_87_62 = 0 ∧ measurementCount move9_87_62 = 0 ∧
    Challenge.gateSlots move9_87_62 = 18 ∧
    toffoliCount move9_62_87 = 0 ∧ measurementCount move9_62_87 = 0 ∧
    Challenge.gateSlots move9_62_87 = 18 := by
  decide +kernel

theorem move9_physical : GatePhysical move9_87_62 ∧ GatePhysical move9_62_87 :=
  ⟨gatePhysical_of_physBool (by decide +kernel), gatePhysical_of_physBool (by decide +kernel)⟩

theorem move9_good1524 :
    (move9Pairs87To62.flatMap (fun p => [p.1, p.2])).all
      (fun q => good1524B (StairPlaceFast.outerPlaceB q)) = true ∧
    StairLoan.nodupMask (move9Pairs87To62.flatMap (fun p => [p.1, p.2])) 0 = true := by
  exact ⟨by decide +kernel, by decide +kernel⟩

/-! ## 4. `StairCodec117`: Clean 246-Wire `phaseRelabel`-Fixed Pool & `C[0..43]` Decoder Reuse -/

/-- The 184 live C3 packet holes `H(2..203) \ Omit18` (strictly avoiding `H(0), H(1)` so usable
    BOTH before `clearProgram` in `walkTrue395F` AND inside `cutRow395Div`!). -/
def cleanH184 : List Wire :=
  ((List.range' 2 202).filter (fun k => !(decide (30 ≤ k ∧ k < 48)))).map
    (fun k => OB5.sig 511 (base (Placement5.H k)))

/-- The 62 free future `s`-payload wires at `t_0 = 395` (`payloadTick 395 (7..68)`). -/
def futS62_395 : List Wire :=
  (List.range 62).map (fun i => sLetter (payloadTick 395 (7 + i)))

/-- 246-wire clean pool at `t_0 = 395` (`100%` `phaseRelabel`-fixed, `100%` `good1524B`,
    zero `misc` wires, zero `base 1797`!). -/
def pool246 : List Wire := cleanH184 ++ futS62_395

/-- 223-wire subset of `pool246` strictly disjoint from `sLetter 395..424` (`1645..1674`),
    hence clean throughout `core395To425F/R` as well as at `t_0 = 395`! -/
def pool223 : List Wire :=
  pool246.filter (fun q => decide (q < 1645 ∨ 1674 < q))

theorem pool246_valid :
    pool246.length = 246 ∧ pool223.length = 223 ∧
    StairLoan.nodupMask pool246 0 = true ∧
    pool246.all (fun q => good1524B (StairPlaceFast.outerPlaceB q)) = true := by
  rw [good1524B_eqM]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Effective `bSite[0..87]` after `rowSwapPerm 87`. -/
def bSite87Eff (i : Nat) : Wire :=
  rowSwapB 87 (bSite i)

/-- Build `d117List` (118 wires inside `pool223`), aligning 78/88 entries directly with `bSite87Eff[0..87]`
    so only 10 disjoint `moveWire` pairs are needed between `d117List[0..87]` and `bSite87Eff[0..87]`! -/
private def filterInMask (m : Nat) (neg : Bool) (ls : List Wire) : List Wire :=
  ls.filter (fun w => if neg then !(m.testBit w) else m.testBit w)

private def d117AlignedUsed : List Wire :=
  filterInMask (StairLoan.maskOf pool223) false ((List.range 88).map bSite87Eff)

private def pool223Rem : List Wire :=
  filterInMask (StairLoan.maskOf d117AlignedUsed) true pool223

private def d117Go (pm : Nat) : List Nat → List Wire → List Wire
  | [], rem => rem.take 30
  | i :: is, rem =>
    let target := bSite87Eff i
    if pm.testBit target then target :: d117Go pm is rem
    else match rem with
      | [] => zeroWire :: d117Go pm is []
      | r :: rs => r :: d117Go pm is rs

def d117List : List Wire :=
  d117Go (StairLoan.maskOf pool223) (List.range 88) pool223Rem

/-- Remaining 105 clean wires of `pool223 \ d117List` for `phiSeg117` carry/scratch (`1556..1644`, 89 wires). -/
def c117Core : List Wire :=
  filterInMask (StairLoan.maskOf d117List) true pool223

/-- 115 clean wires of `pool246 \ d117List` for `StairCodec117` carry register `C[0..114]`. -/
def c117List : List Wire :=
  (filterInMask (StairLoan.maskOf d117List) true pool246).take 115

def dSite117 (i : Nat) : Wire := d117List.getD i zeroWire
def cSite117 (i : Nat) : Wire := c117List.getD i zeroWire

theorem d117_c117_valid :
    d117List.length = 118 ∧ c117Core.length = 105 ∧ c117List.length = 115 ∧
    StairLoan.nodupMask (d117List ++ c117List) 0 = true ∧
    StairLoan.nodupMask (d117List ++ c117Core) 0 = true := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

/-- 10-pair 0-T move aligning `d117List[0..87]` with `bSite87Eff[0..87]` right before `pack 87`. -/
def move117To87Pairs : List (Wire × Wire) :=
  ((List.range 88).filter (fun i => dSite117 i != bSite87Eff i)).map
    (fun i => (dSite117 i, bSite87Eff i))

def move117To87 : Program :=
  move117To87Pairs.flatMap (fun p => StairPhysicalLayout.moveWire p.1 p.2)

def move87To117 : Program :=
  move117To87Pairs.reverse.flatMap (fun p => StairPhysicalLayout.moveWire p.2 p.1)

theorem move117_counts :
    move117To87Pairs.length = 10 ∧
    toffoliCount move117To87 = 0 ∧ measurementCount move117To87 = 0 ∧
    Challenge.gateSlots move117To87 = 20 ∧
    toffoliCount move87To117 = 0 ∧ measurementCount move87To117 = 0 ∧
    Challenge.gateSlots move87To117 = 20 := by
  decide +kernel

theorem move117_physical : GatePhysical move117To87 ∧ GatePhysical move87To117 :=
  ⟨gatePhysical_of_physBool (by decide +kernel), gatePhysical_of_physBool (by decide +kernel)⟩

theorem move117_good1524 :
    (move117To87Pairs.flatMap (fun p => [p.1, p.2])).all
      (fun q => good1524B (StairPlaceFast.outerPlaceB q)) = true ∧
    StairLoan.nodupMask (move117To87Pairs.flatMap (fun p => [p.1, p.2])) 0 = true := by
  exact ⟨by decide +kernel, by decide +kernel⟩

/-- Virtual `StairCodec.Layout` at `B = 117` (`t_0 = 395`, `bitWidth 117 = 7`, `lo = 3`, `hi = 4`).
    CRITICAL: `S 116 = base 2409` (matching `segmentMap B 511 = base 2409`, whose `phaseRelabel`
    image is `base 511 = 527` and whose `outerPlaceB` image is `4626 ∈ live1524`!). -/
def layout117Virt : StairCodec.Layout where
  S i := if 395 + i = 511 then base 2409 else letterSite (395 + i)
  D i := dSite117 i
  A i := sLetter (payloadTick 395 i)
  C i := cSite117 i
  z := 9000
  t := 9001
  lowWork i := 9002 + i
  highWork i := 9015 + i

theorem bitWidth_117 : StairCodec.bitWidth 117 = 7 := by decide +kernel

theorem layout117Virt_nodup : layout117Virt.Nodup 117 :=
  PeakNodup.nodup_of_mask _ (by decide +kernel)

def decVirt117 : List Wire :=
  [layout117Virt.z, layout117Virt.t] ++
    (StairCodec.lowDecoder layout117Virt 117).sites ++
    (StairCodec.highDecoder layout117Virt 117).sites

def decHosts117 : List Wire := (StairCodec.reg layout117Virt.C 115).take 44

theorem dec117_lengths : decVirt117.length = 44 ∧ decHosts117.length = 44 := by decide +kernel

theorem dec117_nodup : (decVirt117 ++ decHosts117).Nodup :=
  PeakNodup.nodup_of_mask _ (by decide +kernel)

def realSites117 : List Wire :=
  StairCodec.reg layout117Virt.S 117 ++ StairCodec.reg layout117Virt.D 117 ++
    StairCodec.reg layout117Virt.A 7 ++ StairCodec.reg layout117Virt.C 115

theorem realSites117_nodup : realSites117.Nodup :=
  PeakNodup.nodup_of_mask _ (by decide +kernel)

theorem realSites117_good1524 :
    realSites117.all (fun q => good1524B (StairPlaceFast.outerPlaceB q)) = true := by
  rw [good1524B_eqM]
  decide +kernel

def pack117Add : Program := StairCodec.PackA.packArithmeticA layout117Virt 117

def pack117Dec : Program :=
  [.X layout117Virt.z] ++
    StairCodec.decoderInit (StairCodec.lowDecoder layout117Virt 117) (StairCodec.lowBits layout117Virt 117) ++
    StairCodec.decoderInit (StairCodec.highDecoder layout117Virt 117) (StairCodec.highBits layout117Virt 117) ++
    StairCodec.packFirstStep layout117Virt 117 ++
    (List.range 115).reverse.flatMap (StairCodec.packStep layout117Virt 117) ++
    StairCodec.PackA.packFinalizeA layout117Virt 117

theorem pack117_split :
    StairCodec.pack layout117Virt 117 = pack117Add ++ pack117Dec := by
  rw [StairCodec.PackA.pack_eq_init_first_finalizeA]
  simp only [StairCodec.PackA.packInitA, pack117Add, pack117Dec, List.append_assoc]

/-- Zero-loan `pack 117` circuit (`230 T, 368 M`). -/
def pack117Reuse : Program :=
  pack117Add ++ StairLoan.rebindMany decVirt117 decHosts117 pack117Dec

def unpack117Dec : Program :=
  StairCodec.unpackSweepPrefix layout117Virt 117 ++ StairCodec.unpackCleanup layout117Virt 117

def unpack117Add : Program :=
  StairCodec.unpackAdder layout117Virt 117 ++
    StairCodec.cxInto (layout117Virt.D 116) (StairCodec.reg layout117Virt.D 116)

theorem unpack117_split :
    StairCodec.unpack layout117Virt 117 = unpack117Dec ++ unpack117Add := by
  rw [StairCodec.unpack, StairCodec.highProgram_other layout117Virt 117
    (by decide) (by decide) (by decide) (by decide)]
  change StairCodec.unpackFull layout117Virt 117 = _
  rw [StairCodec.unpackFull_eq_stages]
  simp only [unpack117Dec, unpack117Add, List.append_assoc]

/-- Zero-loan `unpack 117` circuit (`367 T, 231 M`). -/
def unpack117Reuse : Program :=
  StairLoan.rebindMany decVirt117 decHosts117 unpack117Dec ++ unpack117Add

/-- Exact counts of `pack117Reuse` (`230 T, 363 M`) and `unpack117Reuse` (`362 T, 231 M`). -/
theorem codec117_counts :
    toffoliCount pack117Reuse = 230 ∧ measurementCount pack117Reuse = 363 ∧
    toffoliCount unpack117Reuse = 362 ∧ measurementCount unpack117Reuse = 231 := by
  have hp := StairCodec.pack_counts layout117Virt 117 (by decide)
  have hu := StairCodec.unpack_counts layout117Virt 117 (by decide)
  have rcp := StairLoan.rebindMany_counts decVirt117 decHosts117 pack117Dec
  have rcu := StairLoan.rebindMany_counts decVirt117 decHosts117 unpack117Dec
  have hdc : StairCodec.decoderCost (StairCodec.bitWidth 117) = 15 := by decide +kernel
  have hhs : StairCodec.highSaving 117 = 0 := by decide +kernel
  have huc : StairCodec.unpackCutCount 117 = 0 := by decide +kernel
  rw [hdc] at hp hu
  rw [hhs, huc] at hu
  rw [pack117_split, toffoliCount_append, measurementCount_append] at hp
  rw [unpack117_split, toffoliCount_append, measurementCount_append] at hu
  unfold pack117Reuse unpack117Reuse
  simp only [toffoliCount_append, measurementCount_append, rcp.1, rcp.2, rcu.1, rcu.2]
  exact ⟨by omega, by omega, by omega, by omega⟩

theorem codec117_slots_le :
    Challenge.gateSlots pack117Reuse ≤ 25000 ∧ Challenge.gateSlots unpack117Reuse ≤ 25000 := by
  have htabL : ∀ x, (StairCodec.decoderDelta (StairCodec.lowDecoder layout117Virt 117)
      (StairCodec.lowBits layout117Virt 117) x).length =
      ((List.range 8).map (StairSlotsPlan.k5dl layout117Virt 117)).getD x
        (StairSlotsPlan.k5dl layout117Virt 117 x) := fun x =>
    (StairSlotsPlan.k5_getD_tab (StairSlotsPlan.k5dl layout117Virt 117) 8 x).symm
  have htabH : ∀ x, (StairCodec.decoderDelta (StairCodec.highDecoder layout117Virt 117)
      (StairCodec.highBits layout117Virt 117) x).length =
      ((List.range 16).map (StairSlotsPlan.k5dh layout117Virt 117)).getD x
        (StairSlotsPlan.k5dh layout117Virt 117 x) := fun x =>
    (StairSlotsPlan.k5_getD_tab (StairSlotsPlan.k5dh layout117Virt 117) 16 x).symm
  have hcut0 : ∀ j, StairCodec.unpackCutSlot (StairCodec.unpackCutKind 117 j) = 0 := fun j => by
    simp [StairCodec.unpackCutKind, StairCodec.unpackCutTable, StairCodec.unpackCutSlot]
  have hp : Challenge.gateSlots (StairCodec.pack layout117Virt 117) ≤ 25000 := by
    simp only [StairCodec.pack, Challenge.gateSlots_append,
      StairSlotsPlan.k5_flatMap_slots, StairSlotsPlan.k5_packFirstStep_slots,
      StairSlotsPlan.k5_packStep_slots, htabL, htabH]
    decide +kernel
  have hu : Challenge.gateSlots (StairCodec.unpack layout117Virt 117) ≤ 25000 := by
    simp only [StairCodec.unpack, StairCodec.unpackWithHigh,
      StairCodec.highProgram_other layout117Virt 117 (by decide) (by decide) (by decide) (by decide),
      Challenge.gateSlots_append, StairSlotsPlan.k5_flatMap_slots,
      StairSlotsPlan.k5_unpackLastStep_slots, StairSlotsPlan.k5_unpackStepX_slots,
      StairSlotsPlan.k5_unpackStep_slots, hcut0, htabL, htabH]
    decide +kernel
  rw [pack117_split, Challenge.gateSlots_append] at hp
  rw [unpack117_split, Challenge.gateSlots_append] at hu
  unfold pack117Reuse unpack117Reuse
  simp only [Challenge.gateSlots_append, StairSlotsLib.rebindMany_slots]
  exact ⟨hp, hu⟩

theorem codec117_physical : GatePhysical pack117Reuse ∧ GatePhysical unpack117Reuse := by
  have hp := StairCodec.pack_physical layout117Virt 117 (by decide) layout117Virt_nodup
  have hu := StairCodec.unpack_physical layout117Virt 117 (by decide) layout117Virt_nodup
  rw [pack117_split, gatePhysical_append] at hp
  rw [unpack117_split, gatePhysical_append] at hu
  exact ⟨(gatePhysical_append _ _).mpr ⟨hp.1, StairLoan.rebindMany_physical _ _ _ hp.2⟩,
         (gatePhysical_append _ _).mpr ⟨StairLoan.rebindMany_physical _ _ _ hu.1, hu.2⟩⟩

theorem rebinder_fix : ∀ (rs hs : List Wire) (x : Wire), x ∉ rs → x ∉ hs →
    StairArchiveInactive.rebinder rs hs x = x
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, _, _ => rfl
  | r :: rs, h :: hs, x, hr, hh => by
    simp only [List.mem_cons, not_or] at hr hh
    simp only [StairArchiveInactive.rebinder, Equiv.trans_apply,
      rebinder_fix rs hs x hr.2 hh.2, Equiv.swap_apply_of_ne_of_ne hr.1 hh.1]

theorem rebinder_role_mem : ∀ (rs hs : List Wire), rs.length = hs.length → (rs ++ hs).Nodup →
    ∀ q ∈ rs, StairArchiveInactive.rebinder rs hs q ∈ hs
  | [], [], _, _, _, hq => by cases hq
  | r :: rs, h :: hs, hlen, hnd, q, hq => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    have hnd' : (rs ++ hs).Nodup :=
      hnd.sublist (List.Sublist.append (List.sublist_cons_self _ _) (List.sublist_cons_self _ _))
    have hdisj := List.nodup_append.mp hnd
    have hr_not_rs : r ∉ rs := (List.nodup_cons.mp hdisj.1).1
    have hh_not_hs : h ∉ hs := (List.nodup_cons.mp hdisj.2.1).1
    have hr_not_hs : r ∉ hs := fun hm => hdisj.2.2 r List.mem_cons_self r (List.mem_cons_of_mem _ hm) rfl
    have hh_not_rs : h ∉ rs := fun hm => hdisj.2.2 h (List.mem_cons_of_mem _ hm) h List.mem_cons_self rfl
    simp only [StairArchiveInactive.rebinder, Equiv.trans_apply]
    rcases List.mem_cons.mp hq with hqr | hq'
    · subst hqr
      rw [rebinder_fix rs hs q hr_not_rs hr_not_hs, Equiv.swap_apply_left]
      exact List.mem_cons_self
    · have ih := rebinder_role_mem rs hs hlen hnd' q hq'
      have hne_r : StairArchiveInactive.rebinder rs hs q ≠ r := fun heq => hr_not_hs (heq ▸ ih)
      have hne_h : StairArchiveInactive.rebinder rs hs q ≠ h := fun heq => hh_not_hs (heq ▸ ih)
      rw [Equiv.swap_apply_of_ne_of_ne hne_r hne_h]
      exact List.mem_cons_of_mem _ ih
  | [] , _ :: _, hlen, _, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _, _ => by simp at hlen

/-- Both `pack117Reuse` and `unpack117Reuse` stay 100% inside `realSites117` (all in `good1524B`!). -/
theorem codec117_wires_sub :
    wires pack117Reuse ⊆ realSites117.toFinset ∧ wires unpack117Reuse ⊆ realSites117.toFinset := by
  have hall_m : ∀ (m : Nat) (P : Program), allSites (fun q => m.testBit q) P = true →
      ∀ q ∈ wires P, m.testBit q = true := fun m P h q hq => allSites_sound h q hq
  have hnot_m : ∀ (m : Nat) (P : Program), allSites (fun q => !(m.testBit q)) P = true →
      ∀ q ∈ wires P, m.testBit q = false := fun m P h q hq => (Bool.not_eq_true' _).mp (allSites_sound h q hq)
  have hall_l : ∀ (m : Nat) (ls : List Wire), ls.all (fun q => m.testBit q) = true →
      ∀ q ∈ ls, m.testBit q = true := fun m ls h q hq => List.all_eq_true.mp h q hq
  have hnot_l : ∀ (m : Nat) (ls : List Wire), ls.all (fun q => !(m.testBit q)) = true →
      ∀ q ∈ ls, m.testBit q = false := fun m ls h q hq => (Bool.not_eq_true' _).mp (List.all_eq_true.mp h q hq)
  have haddP_sub : wires pack117Add ⊆ realSites117.toFinset := by
    have hchk : (fun m => allSites (fun q => m.testBit q) pack117Add) (StairLoan.maskOf realSites117) = true := by
      decide +kernel
    exact fun q hq => List.mem_toFinset.mpr (StairLoan.mem_of_maskOf (hall_m _ _ hchk q hq))
  have haddU_sub : wires unpack117Add ⊆ realSites117.toFinset := by
    have hchk : (fun m => allSites (fun q => m.testBit q) unpack117Add) (StairLoan.maskOf realSites117) = true := by
      decide +kernel
    exact fun q hq => List.mem_toFinset.mpr (StairLoan.mem_of_maskOf (hall_m _ _ hchk q hq))
  have hdecl_sub : (StairCodec.declaredSites layout117Virt 117).toFinset ⊆
      decVirt117.toFinset ∪ realSites117.toFinset := by
    have hchk : (fun m => (StairCodec.declaredSites layout117Virt 117).all (fun q => m.testBit q))
        (StairLoan.maskOf (decVirt117 ++ realSites117)) = true := by
      decide +kernel
    intro q hq
    have hm := StairLoan.mem_of_maskOf (hall_l _ _ hchk q (List.mem_toFinset.mp hq))
    rcases List.mem_append.mp hm with h1 | h2
    · exact Finset.mem_union_left _ (List.mem_toFinset.mpr h1)
    · exact Finset.mem_union_right _ (List.mem_toFinset.mpr h2)
  have hdecP_sub : wires pack117Dec ⊆ decVirt117.toFinset ∪ realSites117.toFinset := by
    intro q hq
    apply hdecl_sub
    apply StairCodec.pack_support layout117Virt 117 (by decide)
    rw [pack117_split, wires_append]
    exact Finset.mem_union_right _ hq
  have hdecU_sub : wires unpack117Dec ⊆ decVirt117.toFinset ∪ realSites117.toFinset := by
    intro q hq
    apply hdecl_sub
    apply StairCodec.unpack_support layout117Virt 117 (by decide)
    rw [unpack117_split, wires_append]
    exact Finset.mem_union_left _ hq
  have hdecP_free : ∀ h ∈ decHosts117, h ∉ wires pack117Dec := by
    have hdh_mask_cx : ∀ (t : Wire) (ls : List Wire),
        (StairLoan.maskOf decHosts117).testBit t = false →
        ls.all (fun w => !((StairLoan.maskOf decHosts117).testBit w)) = true →
        ∀ h ∈ decHosts117, h ∉ wires (StairCodec.cxInto t ls) := by
      intro t ls ht hls h hh hw
      induction ls with
      | nil => simp [StairCodec.cxInto, wires] at hw
      | cons x xs ih =>
        simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hls
        simp only [StairCodec.cxInto, List.map_cons, wires, Instr.wires, Finset.mem_union,
          Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with (hteq | hx) | hxs
        · rw [hteq] at hh
          exact Bool.false_ne_true (ht.symm.trans ((StairLoan.testBit_maskOf _ _).trans (decide_eq_true hh)))
        · rw [hx] at hh
          exact Bool.false_ne_true (hls.1.symm.trans ((StairLoan.testBit_maskOf _ _).trans (decide_eq_true hh)))
        · exact ih hls.2 hxs
    have hpack_all : (fun dhm =>
        !(dhm.testBit layout117Virt.t) &&
        !(dhm.testBit layout117Virt.z) &&
        (StairCodec.reg layout117Virt.A 7).all (fun w => !(dhm.testBit w)) &&
        (StairCodec.reg layout117Virt.D 117).all (fun w => !(dhm.testBit w)) &&
        (StairCodec.reg layout117Virt.S 117).all (fun w => !(dhm.testBit w)) &&
        decVirt117.all (fun w => !(dhm.testBit w)) &&
        (List.range 8).all (fun m =>
          (StairCodec.decoderDelta (StairCodec.lowDecoder layout117Virt 117) (StairCodec.lowBits layout117Virt 117) m).all
            (fun w => !(dhm.testBit w))) &&
        (List.range 16).all (fun m =>
          (StairCodec.decoderDelta (StairCodec.highDecoder layout117Virt 117) (StairCodec.highBits layout117Virt 117) m).all
            (fun w => !(dhm.testBit w))) &&
        allSites (fun q => !(dhm.testBit q))
          ([.X layout117Virt.z] ++
            StairCodec.decoderInit (StairCodec.lowDecoder layout117Virt 117) (StairCodec.lowBits layout117Virt 117) ++
            StairCodec.decoderInit (StairCodec.highDecoder layout117Virt 117) (StairCodec.highBits layout117Virt 117) ++
            StairCodec.PackA.packFinalizeA layout117Virt 117)) (StairLoan.maskOf decHosts117) = true := by
      decide +kernel
    simp only [Bool.and_eq_true] at hpack_all
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨ht_outB, hZ_outB⟩, hA_out⟩, hD_out⟩, hS_out⟩, hdv_out⟩, hdL_out⟩, hdH_out⟩, hsmall⟩ := hpack_all
    have ht_out : (StairLoan.maskOf decHosts117).testBit layout117Virt.t = false := (Bool.not_eq_true' _).mp ht_outB
    have hZ_out : (StairLoan.maskOf decHosts117).testBit layout117Virt.z = false := (Bool.not_eq_true' _).mp hZ_outB
    have hstep_free : ∀ j < 116, ∀ h ∈ decHosts117, h ∉ wires (StairCodec.packStep layout117Virt 117 j) := by
      intro j hj h hh hw
      have htb : (StairLoan.maskOf decHosts117).testBit h = true := (StairLoan.testBit_maskOf decHosts117 h).trans (decide_eq_true hh)
      have hnb : StairCodec.bitWidth 117 = 7 := bitWidth_117
      unfold StairCodec.packStep at hw
      simp only [hnb, wires_append, Finset.mem_union] at hw
      rcases hw with (((((h0 | h1) | h2) | h3) | h4) | h5) | h6
      · simp only [wires, Instr.wires, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          Finset.notMem_empty, or_false, or_assoc] at h0
        rcases h0 with heq | heq | heq
        · rw [heq] at htb; exact Bool.false_ne_true ((hnot_l _ _ hD_out _ (StairCodec.reg_mem _ 117 j (by omega))).symm.trans htb)
        · rw [heq] at htb; exact Bool.false_ne_true (hZ_out.symm.trans htb)
        · rw [heq] at htb; exact Bool.false_ne_true (ht_out.symm.trans htb)
      · exact hdh_mask_cx _ _ ht_out (List.all_eq_true.mpr (fun w hw => by
          obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hw
          exact List.all_eq_true.mp hA_out _ (StairCodec.reg_mem _ 7 b (List.mem_range.mp (List.mem_filter.mp hb).1)))) h hh h1
      · exact hdh_mask_cx _ _ ht_out (List.all_eq_true.mp hdL_out ((j + 1) % 2 ^ (7 / 2))
          (List.mem_range.mpr (Nat.mod_lt _ (by decide)))) h hh h2
      · exact hdh_mask_cx _ _ ht_out (List.all_eq_true.mp hdH_out ((j + 1) / 2 ^ (7 / 2))
          (List.mem_range.mpr (by omega))) h hh h3
      · simp only [wires, Instr.wires, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          Finset.notMem_empty, or_false, or_assoc] at h4
        rcases h4 with heq | heq
        · rw [heq] at htb; exact Bool.false_ne_true (ht_out.symm.trans htb)
        · rw [heq] at htb; exact Bool.false_ne_true ((hnot_l _ _ hD_out _ (StairCodec.reg_mem _ 117 j (by omega))).symm.trans htb)
      · split_ifs at h5 with hlt
        · simp only [wires, Instr.wires, correctionWires, Finset.mem_union, Finset.mem_insert,
            Finset.mem_singleton, Finset.notMem_empty, or_false, or_assoc] at h5
          rcases h5 with heq | heq | heq | heq | heq
          · rw [heq] at htb; exact Bool.false_ne_true ((hnot_l _ _ hS_out _ (StairCodec.reg_mem _ 117 (117 - 2 - j) (by omega))).symm.trans htb)
          · rw [heq] at htb; exact Bool.false_ne_true ((hnot_l _ _ hD_out _ (StairCodec.reg_mem _ 117 j (by omega))).symm.trans htb)
          · rw [heq] at htb; exact Bool.false_ne_true ((hnot_l _ _ hS_out _ (StairCodec.reg_mem _ 117 (117 - 2 - j) (by omega))).symm.trans htb)
          · rw [heq] at htb; exact Bool.false_ne_true ((hnot_l _ _ hD_out _ (StairCodec.reg_mem _ 117 j (by omega))).symm.trans htb)
          · rw [heq] at htb; exact Bool.false_ne_true (hZ_out.symm.trans htb)
        · simp [wires] at h5
      · simp only [wires, Instr.wires, correctionWires, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton, Finset.notMem_empty, or_false, or_assoc] at h6
        rcases h6 with heq | heq | heq | heq | heq
        · rw [heq] at htb; exact Bool.false_ne_true (ht_out.symm.trans htb)
        · rw [heq] at htb; exact Bool.false_ne_true (hZ_out.symm.trans htb)
        · rw [heq] at htb; exact Bool.false_ne_true (ht_out.symm.trans htb)
        · rw [heq] at htb
          have hho : StairCodec.outAt (StairCodec.highDecoder layout117Virt 117) ((j + 1) / 2 ^ (7 / 2)) layout117Virt.z ∈ decVirt117 := by
            have hc : (List.range 16).all (fun m => decVirt117.contains
                (StairCodec.outAt (StairCodec.highDecoder layout117Virt 117) m layout117Virt.z)) = true := by decide +kernel
            exact List.contains_iff_mem.mp (List.all_eq_true.mp hc _ (List.mem_range.mpr (by omega)))
          exact Bool.false_ne_true ((hnot_l _ _ hdv_out _ hho).symm.trans htb)
        · rw [heq] at htb
          have hlo : StairCodec.outAt (StairCodec.lowDecoder layout117Virt 117) ((j + 1) % 2 ^ (7 / 2)) layout117Virt.z ∈ decVirt117 := by
            have hc : (List.range 8).all (fun m => decVirt117.contains
                (StairCodec.outAt (StairCodec.lowDecoder layout117Virt 117) m layout117Virt.z)) = true := by decide +kernel
            exact List.contains_iff_mem.mp (List.all_eq_true.mp hc _ (List.mem_range.mpr (Nat.mod_lt _ (by decide))))
          exact Bool.false_ne_true ((hnot_l _ _ hdv_out _ hlo).symm.trans htb)
    intro h hh hw
    unfold pack117Dec at hw
    simp only [wires_append, Finset.mem_union] at hw
    rcases hw with ((((h0 | h1) | h2) | h3) | h4) | h5
    · exact Bool.false_ne_true ((hnot_m _ _ hsmall h (by simp only [wires_append, Finset.mem_union, h0, true_or, or_true])).symm.trans ((StairLoan.testBit_maskOf _ _).trans (decide_eq_true hh)))
    · exact Bool.false_ne_true ((hnot_m _ _ hsmall h (by simp only [wires_append, Finset.mem_union, h1, true_or, or_true])).symm.trans ((StairLoan.testBit_maskOf _ _).trans (decide_eq_true hh)))
    · exact Bool.false_ne_true ((hnot_m _ _ hsmall h (by simp only [wires_append, Finset.mem_union, h2, true_or, or_true])).symm.trans ((StairLoan.testBit_maskOf _ _).trans (decide_eq_true hh)))
    · exact hstep_free 115 (by decide) h hh (StairCodec.packFirstStep_support layout117Virt 117 h3)
    · rw [OddFullPass.mem_wires_iff_flatMap] at h4
      obtain ⟨ins, hins, hqi⟩ := List.mem_flatMap.mp h4
      obtain ⟨j, hj, hins_j⟩ := List.mem_flatMap.mp hins
      have hj' : j < 115 := List.mem_range.mp (List.mem_reverse.mp hj)
      exact hstep_free j (by omega) h hh ((OddFullPass.mem_wires_iff_flatMap _ h).mpr (List.mem_flatMap.mpr ⟨ins, hins_j, hqi⟩))
    · exact Bool.false_ne_true ((hnot_m _ _ hsmall h (by simp only [wires_append, Finset.mem_union, h5, true_or, or_true])).symm.trans ((StairLoan.testBit_maskOf _ _).trans (decide_eq_true hh)))
  have hdecU_free : ∀ h ∈ decHosts117, h ∉ wires unpack117Dec := by
    have hu_chk : (fun dhm =>
        (StairCodec.unpackSweepSites layout117Virt 117).all (fun q => !(dhm.testBit q)) &&
        allSites (fun q => !(dhm.testBit q)) (StairCodec.unpackCleanup layout117Virt 117))
        (StairLoan.maskOf decHosts117) = true := by decide +kernel
    simp only [Bool.and_eq_true] at hu_chk
    intro h hh hw
    unfold unpack117Dec at hw
    rw [wires_append, Finset.mem_union] at hw
    rcases hw with h1 | h2
    · have hm := List.mem_toFinset.mp (StairCodec.unpackSweepPrefix_support_active layout117Virt 117 (by decide) h1)
      exact Bool.false_ne_true ((hnot_l _ _ hu_chk.1 h hm).symm.trans ((StairLoan.testBit_maskOf _ _).trans (decide_eq_true hh)))
    · exact Bool.false_ne_true ((hnot_m _ _ hu_chk.2 h h2).symm.trans ((StairLoan.testBit_maskOf _ _).trans (decide_eq_true hh)))
  have hhs_sub : decHosts117.toFinset ⊆ realSites117.toFinset := by
    have hchk : (fun m => decHosts117.all (fun q => m.testBit q)) (StairLoan.maskOf realSites117) = true := by
      decide +kernel
    intro q hq
    exact List.mem_toFinset.mpr (StairLoan.mem_of_maskOf (hall_l _ _ hchk q (List.mem_toFinset.mp hq)))
  have hdisj : ∀ q ∈ decVirt117, q ∉ realSites117.toFinset := by
    have hchk : (fun m => decVirt117.all (fun q => !(m.testBit q))) (StairLoan.maskOf realSites117) = true := by
      decide +kernel
    intro q hq hr
    exact Bool.false_ne_true ((hnot_l _ _ hchk q hq).symm.trans ((StairLoan.testBit_maskOf _ _).trans (decide_eq_true (List.mem_toFinset.mp hr))))
  have hrb : ∀ P : Program, wires P ⊆ decVirt117.toFinset ∪ realSites117.toFinset →
      (∀ h ∈ decHosts117, h ∉ wires P) → wires (StairLoan.rebindMany decVirt117 decHosts117 P) ⊆ realSites117.toFinset := by
    intro P hP hfree w hw
    rw [StairArchiveInactive.hosts_eq, renameProgram_support] at hw
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hw
    rcases Finset.mem_union.mp (hP hq) with hr | hu
    · exact hhs_sub (List.mem_toFinset.mpr
        (rebinder_role_mem decVirt117 decHosts117 (dec117_lengths.1.trans dec117_lengths.2.symm)
          dec117_nodup q (List.mem_toFinset.mp hr)))
    · have hnr : q ∉ decVirt117 := fun hm => hdisj q hm hu
      have hnh : q ∉ decHosts117 := fun hm => hfree q hm hq
      rwa [rebinder_fix decVirt117 decHosts117 q hnr hnh]
  refine ⟨?_, ?_⟩
  · unfold pack117Reuse; rw [wires_append]
    exact Finset.union_subset haddP_sub (hrb pack117Dec hdecP_sub hdecP_free)
  · unfold unpack117Reuse; rw [wires_append]
    exact Finset.union_subset (hrb unpack117Dec hdecU_sub hdecU_free) haddU_sub

theorem codec117_pieceOK :
    PieceOK holes62 StairPlaceFast.outerPlaceB pack117Reuse ∧
    PieceOK holes62 StairPlaceFast.outerPlaceB unpack117Reuse := by
  refine ⟨pieceOK_of_good1524 (fun q hq => ?_), pieceOK_of_good1524 (fun q hq => ?_)⟩
  · exact List.all_eq_true.mp realSites117_good1524 q (List.mem_toFinset.mp (codec117_wires_sub.1 hq))
  · exact List.all_eq_true.mp realSites117_good1524 q (List.mem_toFinset.mp (codec117_wires_sub.2 hq))

/-- Relocation `relocate 117` / `unrelocate 117` moving the packed `B = 117` word between `D` and `S`. -/
def relocate117 : Program :=
  (List.range 115).flatMap (fun i => StairPhysicalLayout.moveWire (dSite117 i) (layout117Virt.S i)) ++
    StairPhysicalLayout.moveWire (dSite117 116) (layout117Virt.S 115)

def unrelocate117 : Program :=
  StairPhysicalLayout.moveWire (layout117Virt.S 115) (dSite117 116) ++
    (List.range 115).flatMap (fun i => StairPhysicalLayout.moveWire (layout117Virt.S i) (dSite117 i))

theorem relocate117_counts :
    toffoliCount relocate117 = 0 ∧ measurementCount relocate117 = 0 ∧
    Challenge.gateSlots relocate117 = 232 ∧
    toffoliCount unrelocate117 = 0 ∧ measurementCount unrelocate117 = 0 ∧
    Challenge.gateSlots unrelocate117 = 232 := by
  decide +kernel

theorem relocate117_physical : GatePhysical relocate117 ∧ GatePhysical unrelocate117 :=
  ⟨gatePhysical_of_physBool (by decide +kernel), gatePhysical_of_physBool (by decide +kernel)⟩

theorem relocate117_wires_sub :
    wires relocate117 ⊆ realSites117.toFinset ∧ wires unrelocate117 ⊆ realSites117.toFinset := by
  -- `List.contains` over the 1,000-wire `realSites117` -> one bit test of its mask (kernel 5.4 -> ~2.3 X925-s)
  have h1 : (relocate117.flatMap OddFullPass.instrWiresList).all (fun q => realSites117.contains q) = true := by
    simp only [← StairPacket.WindowBankCheck.maskOf_testBit]; decide +kernel
  have h2 : (unrelocate117.flatMap OddFullPass.instrWiresList).all (fun q => realSites117.contains q) = true := by
    simp only [← StairPacket.WindowBankCheck.maskOf_testBit]; decide +kernel
  refine ⟨fun q hq => List.mem_toFinset.mpr (List.contains_iff_mem.mp (List.all_eq_true.mp h1 q ((OddFullPass.mem_wires_iff_flatMap _ q).mp hq))),
          fun q hq => List.mem_toFinset.mpr (List.contains_iff_mem.mp (List.all_eq_true.mp h2 q ((OddFullPass.mem_wires_iff_flatMap _ q).mp hq)))⟩

/-- Sign-extension erasure/restoration at `B = 117` (`dSite117 116 -> dSite117 117`, `0 T, 0 M, 1 slot`),
    exact `B = 117` analogue of `StairPhysicalPrimitives.signExt B`! -/
def signExt117 : Program :=
  StairBridgeSign.signExtend (dSite117 116) (dSite117 117)

theorem signExt117_counts :
    toffoliCount signExt117 = 0 ∧ measurementCount signExt117 = 0 ∧
    Challenge.gateSlots signExt117 = 1 := by
  decide +kernel

theorem signExt117_physical : GatePhysical signExt117 :=
  gatePhysical_of_physBool (by decide +kernel)

theorem signExt117_wires_sub : wires signExt117 ⊆ d117List.toFinset := by
  have hchk : (signExt117.flatMap OddFullPass.instrWiresList).all (fun q => d117List.contains q) = true := by
    decide +kernel
  intro q hq
  exact List.mem_toFinset.mpr (List.contains_iff_mem.mp (List.all_eq_true.mp hchk q ((OddFullPass.mem_wires_iff_flatMap _ q).mp hq)))

/-- Complete `pack 117` primitive (`signExt117 ++ pack117Reuse ++ relocate117`) and exact mirror `unpack 117`. -/
def pack117Full : Program := signExt117 ++ pack117Reuse ++ relocate117
def unpack117Full : Program := unrelocate117 ++ unpack117Reuse ++ signExt117

/-! ## 5. `Orient395` & `phaseBMove117` (Walk & Field Frame, `117 T, 0 M`, Self-Inverse!) -/

/-- Full-rail `orientFlip` at tick `395` in **walk** (`phaseRelabel`) coordinates (`117 T, 0 M`).
    Swaps `(S[0..116] ++ [base 512]).map phaseRelabel` with `base(770..887)` controlled on `letterSite 394`! -/
def orient395WalkS : List Wire :=
  (StairCodec.reg layout117Virt.S 117 ++ [base 512]).map StairPhysicalLayout.phaseRelabel

def orient395WalkB : List Wire :=
  (List.range 118).map (fun k => base (770 + k))

def orient395Phys : Program :=
  FlipSwap.flipSwap (StairPhysicalLayout.phaseRelabel (letterSite 394)) orient395WalkS orient395WalkB

/-- Full-rail `orientFlip` at tick `395` in **field** coordinates (`117 T, 0 M`).
    Undoes orientation right after `unpack117Full` in `cutRow395Div` (and applies before `pack117Full`
    in `cutRow395Mul`) so `core395To425F/R` enters/exits `portalP 395` in EXACT canonical unoriented state! -/
def orient395Field : Program :=
  FlipSwap.flipSwap (letterSite 394) (StairCodec.reg layout117Virt.S 117 ++ [base 512]) d117List

theorem orient395_counts :
    toffoliCount orient395Phys = 117 ∧ measurementCount orient395Phys = 0 ∧
    Challenge.gateSlots orient395Phys = 354 ∧
    toffoliCount orient395Field = 117 ∧ measurementCount orient395Field = 0 ∧
    Challenge.gateSlots orient395Field = 354 := by
  decide +kernel

theorem orient395_physical : GatePhysical orient395Phys ∧ GatePhysical orient395Field :=
  ⟨gatePhysical_of_physBool (by decide +kernel), gatePhysical_of_physBool (by decide +kernel)⟩

theorem orient395_good1524 :
    (orient395Phys.flatMap OddFullPass.instrWiresList).all
      (fun q => good1524B (StairPlaceFast.phasePlaceB q)) = true ∧
    (orient395Field.flatMap OddFullPass.instrWiresList).all
      (fun q => good1524B (StairPlaceFast.outerPlaceB q)) = true := by
  rw [good1524B_eqM]
  exact ⟨by decide +kernel, by decide +kernel⟩

/-- Phase-B rail move at `t_0 = 395`: moves `base(770..887)` onto `d117List.map phaseRelabel`
    (`0 T, 0 M, 236 slots`), and exact inverse `phaseBReturn117`. -/
def phaseBMove117 : Program :=
  (List.range 118).flatMap (fun k =>
    StairPhysicalLayout.moveWire (base (770 + k)) (StairPhysicalLayout.phaseRelabel (dSite117 k)))

def phaseBReturn117 : Program :=
  (List.range 118).reverse.flatMap (fun k =>
    StairPhysicalLayout.moveWire (StairPhysicalLayout.phaseRelabel (dSite117 k)) (base (770 + k)))

theorem phaseBMove117_counts :
    toffoliCount phaseBMove117 = 0 ∧ measurementCount phaseBMove117 = 0 ∧
    Challenge.gateSlots phaseBMove117 = 236 ∧
    toffoliCount phaseBReturn117 = 0 ∧ measurementCount phaseBReturn117 = 0 ∧
    Challenge.gateSlots phaseBReturn117 = 236 := by
  decide +kernel

theorem phaseBMove117_physical : GatePhysical phaseBMove117 ∧ GatePhysical phaseBReturn117 :=
  ⟨gatePhysical_of_physBool (by decide +kernel), gatePhysical_of_physBool (by decide +kernel)⟩

theorem phaseBMove117_good1524 :
    (phaseBMove117.flatMap OddFullPass.instrWiresList).all
      (fun q => good1524B (StairPlaceFast.phasePlaceB q)) = true ∧
    (phaseBReturn117.flatMap OddFullPass.instrWiresList).all
      (fun q => good1524B (StairPlaceFast.phasePlaceB q)) = true := by
  rw [good1524B_eqM]
  exact ⟨by decide +kernel, by decide +kernel⟩

/-! ## 6. `ArchiveFieldScratchExt`: Remapping `H(30..47)` onto `H(112..129)` & `fieldHookExt` -/

def archiveIndicesExt : List Nat :=
  (List.range' 8 104).map (fun k => if 30 ≤ k ∧ k < 48 then 112 + (k - 30) else k)

def archiveScratchExt : List Wire := archiveIndicesExt.map ArchiveFieldScratch.hole
def archiveTransientPhysExt : List Wire := archiveIndicesExt.map ArchiveFieldScratch.phys

/-- 18-pair permutation swapping `ArchiveFieldScratch` holes `H(30..47)` with `H(112..129)`. -/
def archiveScratchSwapPairs : List (Wire × Wire) :=
  (List.range 18).map (fun i =>
    (ArchiveFieldScratch.hole (30 + i), ArchiveFieldScratch.hole (112 + i)))

def archiveScratchPerm : Equiv.Perm Wire := swapPerm archiveScratchSwapPairs

theorem archiveScratchExt_length : archiveIndicesExt.length = 104 := by decide +kernel

theorem archiveScratchExt_nodup_good1524 :
    (4835 :: archiveTransientPhysExt).Nodup ∧
    archiveTransientPhysExt.all good1524B = true := by
  exact ⟨PeakNodup.nodup_of_mask _ (by decide +kernel), by decide +kernel⟩

def archivePacketOKExt (j : Nat) : Bool :=
  let a := (ArchiveFieldScratch.packetSites j).map StairPlaceFast.outerPlaceB
  a.length == 16 && StairLoan.nodupMask a 0 &&
    a.all (fun q => good1524B q && !(archiveTransientPhysExt.contains q) && q != 4835)

/-- `archivePacketOKExt` with the 104-wire `archiveTransientPhysExt.contains` scan replaced by one
    bit test of a mask `m`, and `good1524B` by the shared `good1524Mask` (needs MainM0__SHARED_good1524Mask). -/
private def archivePacketOKExtM (m g : Nat) (j : Nat) : Bool :=
  let a := (ArchiveFieldScratch.packetSites j).map StairPlaceFast.outerPlaceB
  a.length == 16 && StairLoan.nodupMask a 0 &&
    a.all (fun q => g.testBit q && !(m.testBit q) && q != 4835)

private theorem archivePacketOKExt_eqM :
    archivePacketOKExt =
      archivePacketOKExtM (StairPacket.WindowBankCheck.maskOf archiveTransientPhysExt) good1524Mask := by
  funext j
  simp only [archivePacketOKExt, archivePacketOKExtM, StairPacket.WindowBankCheck.maskOf_testBit, good1524B_eqM]

theorem archivePacketsExt_exact : (List.range' 1 89).all archivePacketOKExt = true := by
  rw [archivePacketOKExt_eqM]
  decide +kernel

/-- Archive hook for ten-block `j` using `ArchiveFieldScratchExt` (`H(112..129)` instead of `Omit18`)
    and custom 1-bit clean archive tag `tag` (e.g. `signHost` at `B = 117`, `(rowFutHosts 87).head` at `B = 87`). -/
def fieldHookExt (tag : Wire) (j : Nat) (op : StairArchiveRelease.Stage) : Program :=
  renameProgram (Equiv.swap (base 720) tag)
    (renameProgram archiveScratchPerm (StairArchiveRelease.fieldHook j op))

theorem fieldHookExt_counts (tag : Wire) (j : Nat) (op : StairArchiveRelease.Stage) :
    toffoliCount (fieldHookExt tag j op) = toffoliCount (StairArchiveRelease.fieldHook j op) ∧
    measurementCount (fieldHookExt tag j op) = measurementCount (StairArchiveRelease.fieldHook j op) ∧
    Challenge.gateSlots (fieldHookExt tag j op) = Challenge.gateSlots (StairArchiveRelease.fieldHook j op) := by
  simp only [fieldHookExt, (renameProgram_counts _ _).1, (renameProgram_counts _ _).2,
    Baselines.rename_gateSlots, and_self]

theorem gatePhysical_rename_on (f : Wire → Wire) (S : Finset Wire)
    (hinj : ∀ a ∈ S, ∀ b ∈ S, f a = f b → a = b) (P : Program) (hsub : wires P ⊆ S)
    (hp : GatePhysical P) : GatePhysical (renameProgram f P) :=
  gatePhysical_rename_support f P (fun a ha b hb eq => hinj a (hsub ha) b (hsub hb) eq) hp

theorem fieldHookExt_physical (tag : Wire) (j : Nat) (hj : j ∈ List.range' 1 83)
    (op : StairArchiveRelease.Stage) :
    GatePhysical (fieldHookExt tag j op) := by
  have hprog : GatePhysical (StairArchiveRelease.program op) :=
    gatePhysical_of_physBool (by cases op <;> decide +kernel)
  have hfh : GatePhysical (StairArchiveRelease.fieldHook j op) :=
    gatePhysical_rename_on (StairArchiveRelease.fieldPort j) (Finset.range 121)
      (StairArchiveRelease.field_inj j hj) (StairArchiveRelease.program op)
      (StairArchiveRelease.sub op) hprog
  exact gatePhysical_rename _ (Equiv.injective _) _
    (gatePhysical_rename _ archiveScratchPerm.injective _ hfh)

/-! ## 7. `SignLoan395` Row Host Schedule, `phiSeg117`, and `cutRow395` (`395..425`) -/

def rowFutHosts (B : Nat) : List Wire :=
  let s := 512 - B
  let bw := StairCodec.bitWidth B
  (List.range (3 * ((510 - s) / 5) - bw)).map (fun i => sLetter (payloadTick s (bw + i)))

/-- Exact Q = 1,524 row host list with `SignLoan` (`signHost = base 510`):
    - `B = 117` (`t_0 = 395`): `62` future hosts (`d = 0` on all packets `0..78`!) + `signHost` clean for tag/carry!
    - `B = 87`  (`t = 425`):   `1 + 44 = 45` hosts (`d = 17` ordinary, `d = 18` archived `80, 83` reserving `(rowFutHosts 87).head`!)
    - `B = 62`  (`t = 450`):   `1 + 30 = 31` hosts (`d = 31`)
    - `B = 47`  (`t = 465`):   `1 + 21 = 22` hosts (`d = 40`)
    - `B = 32`  (`t = 480`):   `1 + 13 = 14` hosts (`d = 48`)
    - `B = 22`  (`t = 490`):   `1 + 7  =  8` hosts (`d = 54`)
    - `B = 12`  (`t = 500`):   `1 + 2  =  3` hosts (`d = 59`)
    - Tail (`100..101`):       `0` hosts (`d = 62`) -/
def hosts1524 (B : Nat) (archived : Bool) : List Wire :=
  if B = 117 then rowFutHosts 117
  else if archived then StairPacket.WindowFieldCosts.signHost :: (rowFutHosts B).tail
  else StairPacket.WindowFieldCosts.signHost :: rowFutHosts B

def depth1524 (B : Nat) (archived : Bool) : Nat :=
  if B = 117 then 0
  else if B = 87 then (if archived then 18 else 17)
  else if B = 62 then 31
  else if B = 47 then 40
  else if B = 32 then 48
  else if B = 22 then 54
  else if B = 12 then 59
  else 62

/-- Clean 1-bit archive tag at `B = 87` (`(rowFutHosts 87).head = sLetter 437`), disjoint from `hosts1524 87 true`
    and from `packetSites 80, 83` and `archiveScratchExt`! -/
def tagHost87 : Wire := (rowFutHosts 87).headD zeroWire

theorem tagHost87_valid :
    good1524B (StairPlaceFast.outerPlaceB tagHost87) = true ∧
    !(hosts1524 87 true).contains tagHost87 = true ∧
    !(archiveScratchExt.contains tagHost87) = true := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem hosts1524_valid :
    ([(117, false), (87, false), (87, true), (62, false),
      (47, false), (32, false), (22, false), (12, false)] : List (Nat × Bool)).all (fun r =>
      let hs := hosts1524 r.1 r.2
      let rs := exclusiveRoles62.drop (depth1524 r.1 r.2)
      (hs.length == rs.length) &&
      StairLoan.nodupMask (rs ++ hs) 0 &&
      hs.all (fun q => good1524B (StairPlaceFast.outerPlaceB q))) = true := by
  decide +kernel

/-- Generalized `SignLoan` payload wires of packet `k`:
    - `k ≤ 84`: archived/hosted via `WindowFieldCosts.pkSitesOf k`,
    - `k ≥ 85`: unarchived tail payload `OB5.sig 511 (History5.historyMap base (5 * k) (payloadPort i))`
      (matching `closedPay` in stock rows `85..99` and strictly avoiding `exclusiveRoles`!). -/
def signPkSitesOf (k : Nat) : List Wire :=
  if k ≤ 84 then StairPacket.WindowFieldCosts.pkSitesOf k
  else (List.finRange 8).map (fun i =>
    OB5.sig 511 (History5.historyMap base (5 * k) (NewHistory5.payloadPort i)))

/-- Generalized `SignLoan` payload list for packets `1..k` (for `k ∈ {78, 84, 89, 92, 95, 97, 99}`). -/
def signPayUpTo (k : Nat) : List Wire :=
  (List.range' 1 k).flatMap signPkSitesOf

def signErasePay (pay : List Wire) : Program :=
  StairPacket.WindowFieldCosts.xorIntoSign pay ++ StairPacket.WindowFieldCosts.placedPrefix true

def signBracketPay (pay : List Wire) : Program :=
  StairPacket.WindowFieldCosts.prefixParity ++ StairPacket.WindowFieldCosts.xorIntoSign pay

theorem signErase_counts (pay : List Wire) :
    toffoliCount (signErasePay pay) = 4 ∧ measurementCount (signErasePay pay) = 5 ∧
    Challenge.gateSlots (signErasePay pay) = pay.length + 120 := by
  have hp : toffoliCount (StairPacket.WindowFieldCosts.placedPrefix true) = 4 ∧
      measurementCount (StairPacket.WindowFieldCosts.placedPrefix true) = 5 ∧
      Challenge.gateSlots (StairPacket.WindowFieldCosts.placedPrefix true) = 120 := by decide +kernel
  have hx : toffoliCount (StairPacket.WindowFieldCosts.xorIntoSign pay) = 0 ∧
      measurementCount (StairPacket.WindowFieldCosts.xorIntoSign pay) = 0 ∧
      Challenge.gateSlots (StairPacket.WindowFieldCosts.xorIntoSign pay) = pay.length := by
    induction pay with
    | nil => exact ⟨rfl, rfl, rfl⟩
    | cons _ ps ih =>
      simp only [StairPacket.WindowFieldCosts.xorIntoSign, List.map_cons, toffoliCount,
        measurementCount, Challenge.gateSlots, List.sum_cons, Challenge.instructionSlots,
        List.length_cons] at ih ⊢
      exact ⟨ih.1, ih.2.1, by omega⟩
  simp only [signErasePay, toffoliCount_append, measurementCount_append, Challenge.gateSlots_append,
    hx.1, hx.2.1, hx.2.2, hp.1, hp.2.1, hp.2.2]
  exact ⟨trivial, trivial, trivial⟩

theorem signBracket_counts (pay : List Wire) :
    toffoliCount (signBracketPay pay) = 5 ∧ measurementCount (signBracketPay pay) = 4 ∧
    Challenge.gateSlots (signBracketPay pay) = pay.length + 119 := by
  have hp : toffoliCount StairPacket.WindowFieldCosts.prefixParity = 5 ∧
      measurementCount StairPacket.WindowFieldCosts.prefixParity = 4 ∧
      Challenge.gateSlots StairPacket.WindowFieldCosts.prefixParity = 119 := by decide +kernel
  have hx : toffoliCount (StairPacket.WindowFieldCosts.xorIntoSign pay) = 0 ∧
      measurementCount (StairPacket.WindowFieldCosts.xorIntoSign pay) = 0 ∧
      Challenge.gateSlots (StairPacket.WindowFieldCosts.xorIntoSign pay) = pay.length := by
    induction pay with
    | nil => exact ⟨rfl, rfl, rfl⟩
    | cons _ ps ih =>
      simp only [StairPacket.WindowFieldCosts.xorIntoSign, List.map_cons, toffoliCount,
        measurementCount, Challenge.gateSlots, List.sum_cons, Challenge.instructionSlots,
        List.length_cons] at ih ⊢
      exact ⟨ih.1, ih.2.1, by omega⟩
  simp only [signBracketPay, toffoliCount_append, measurementCount_append, Challenge.gateSlots_append,
    hx.1, hx.2.1, hx.2.2, hp.1, hp.2.1, hp.2.2]
  exact ⟨trivial, trivial, by omega⟩

/-- `StairArchiveInactive.rebinder` as a plain `Nat → Nat` chain of `swB`. -/
private def rebinderN : List Wire → List Wire → Nat → Nat
  | r :: rs, h :: hs, q => StairPlaceFast.swB r h (rebinderN rs hs q)
  | _, _, q => q

private theorem rebinder_eqN : ∀ (rs hs : List Wire) (q : Wire),
    StairArchiveInactive.rebinder rs hs q = rebinderN rs hs q
  | r :: rs, h :: hs, q => by
      simp only [StairArchiveInactive.rebinder, rebinderN, Equiv.trans_apply, rebinder_eqN rs hs q,
        StairPlaceFast.swap_eq_sw, StairPlaceFast.swB_eq]
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl

/-- Mask guard: the swap chain fixes every wire outside `rs ++ hs`, so the kernel walks the
    44-step chain only for the few wires inside it (one GMP bit test otherwise). -/
private theorem rebinder_eqG (rs hs : List Wire) (q : Wire) :
    StairArchiveInactive.rebinder rs hs q =
      if (StairPacket.WindowBankCheck.maskOf (rs ++ hs)).testBit q then rebinderN rs hs q else q := by
  split
  · exact rebinder_eqN rs hs q
  · rename_i h
    rw [StairPacket.WindowBankCheck.maskOf_testBit, List.contains_append, Bool.or_eq_true, not_or,
      List.contains_iff_mem, List.contains_iff_mem] at h
    exact rebinder_fix rs hs q h.1 h.2

private def signPkSitesOfG (k : Nat) : List Wire :=
  if k ≤ 84 then (List.finRange 8).map (fun i =>
    if (StairPacket.WindowBankCheck.maskOf (StairSchedule.exclusiveRoles ++ StairPhysicalLayout.hosts 87)).testBit
        (OB5.sig 511 (History5.historyMap base (5 * k) (NewHistory5.payloadPort i)))
    then rebinderN StairSchedule.exclusiveRoles (StairPhysicalLayout.hosts 87)
      (OB5.sig 511 (History5.historyMap base (5 * k) (NewHistory5.payloadPort i)))
    else OB5.sig 511 (History5.historyMap base (5 * k) (NewHistory5.payloadPort i)))
  else (List.finRange 8).map (fun i =>
    OB5.sig 511 (History5.historyMap base (5 * k) (NewHistory5.payloadPort i)))

private theorem signPkSitesOf_eqG : signPkSitesOf = signPkSitesOfG := by
  funext k
  simp only [signPkSitesOf, signPkSitesOfG, StairPacket.WindowFieldCosts.pkSitesOf,
    StairArchiveInactive.host, rebinder_eqG]

private theorem signPay99_ok :
    (signPayUpTo 99).all (fun q =>
      decide (q ≠ StairPacket.WindowFieldCosts.signHost) &&
      good1524B (StairPlaceFast.outerPlaceB q)) = true := by
  rw [signPayUpTo, signPkSitesOf_eqG, good1524B_eqM]
  decide +kernel

theorem signLoan_physical (k : Nat) (hk : k ≤ 99) :
    GatePhysical (signErasePay (signPayUpTo k)) ∧ GatePhysical (signBracketPay (signPayUpTo k)) := by
  have hne : ∀ q ∈ signPayUpTo k, q ≠ StairPacket.WindowFieldCosts.signHost := by
    intro q hq
    have hsub : q ∈ signPayUpTo 99 := by
      unfold signPayUpTo at hq ⊢
      obtain ⟨j, hj, hqj⟩ := List.mem_flatMap.mp hq
      exact List.mem_flatMap.mpr ⟨j, List.mem_range'_1.mpr ⟨(List.mem_range'_1.mp hj).1, by have := (List.mem_range'_1.mp hj).2; omega⟩, hqj⟩
    exact of_decide_eq_true (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp signPay99_ok q hsub)).1
  have hxor : GatePhysical (StairPacket.WindowFieldCosts.xorIntoSign (signPayUpTo k)) := by
    intro i hi
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hi
    simp [RecordedQuantum.PhysicalInstr, ProperGate, hne q hq]
  have hp1 : GatePhysical (StairPacket.WindowFieldCosts.placedPrefix true) :=
    gatePhysical_of_physBool (by decide +kernel)
  have hp2 : GatePhysical StairPacket.WindowFieldCosts.prefixParity :=
    gatePhysical_of_physBool (by decide +kernel)
  exact ⟨(gatePhysical_append _ _).mpr ⟨hxor, hp1⟩, (gatePhysical_append _ _).mpr ⟨hp2, hxor⟩⟩

theorem signLoan_good1524 (k : Nat) (hk : k ≤ 99) :
    (signPayUpTo k).all (fun q => good1524B (StairPlaceFast.outerPlaceB q)) = true ∧
    (StairPacket.WindowFieldCosts.placedPrefix true ++ StairPacket.WindowFieldCosts.prefixParity).all
      (fun i => (OddFullPass.instrWiresList i).all (fun q => good1524B (StairPlaceFast.outerPlaceB q))) = true := by
  refine ⟨List.all_eq_true.mpr (fun q hq => (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp signPay99_ok q (by
    unfold signPayUpTo at hq ⊢
    obtain ⟨j, hj, hqj⟩ := List.mem_flatMap.mp hq
    exact List.mem_flatMap.mpr ⟨j, List.mem_range'_1.mpr ⟨(List.mem_range'_1.mp hj).1,
      by have := (List.mem_range'_1.mp hj).2; omega⟩, hqj⟩))).2), by decide +kernel⟩

/-- Exact 357-wire injective map from phase-frame `Shadow15End` (`e2, e3`, ticks `395..425`) into
    the `B = 117` staircase kernel frame:
    - `410`: `StairPhysicalLayout.zeroWire` (`base 717 = 733`, clean `false` — since `orient395Phys` ALREADY oriented
      `(A[0..117], B[0..117])` conditioned on `g_394 = 410` before `exitLoadP 395 true` overwrote `410`, mapping
      `410 -> zeroWire` makes `portalP 395`, `enterP15E e2`, and `routed15E e2 0 1` bit-identical with ZERO `orient395Field`!),
    - `411..529`: `527 -> base 2409`, else identical (preserves `395..510, 512, 513`!),
    - `786..903`: `dSite117 (q - 786)` (all 118 B-rail wires inside `pool223`),
    - `1556..1644`: `c117Core.getD (q - 1556) 0` (all 89 carry/scratch wires inside `pool223 \ d117List`),
    - `1645..1674`: identical (`sLetter 395..424`)! -/
def phiSeg117 (q : Wire) : Wire :=
  if q = 410 then StairPhysicalLayout.zeroWire
  else if 411 ≤ q ∧ q ≤ 529 then (if q = 527 then base 2409 else q)
  else if 786 ≤ q ∧ q ≤ 903 then dSite117 (q - 786)
  else if 1556 ≤ q ∧ q ≤ 1644 then c117Core.getD (q - 1556) 0
  else q

def coreDomList117 : List Wire :=
  List.range' 410 120 ++ List.range' 786 118 ++ List.range' 1556 119

private def coreImg117 : List Wire :=
  [StairPhysicalLayout.zeroWire] ++
  (List.range' 411 119).map (fun q => if q = 527 then base 2409 else q) ++
  d117List ++
  c117Core.take 89 ++
  List.range' 1645 30

private theorem coreDom117_map_eq : coreDomList117.map phiSeg117 = coreImg117 := by
  have hr1 : List.range' 410 120 = [410] ++ List.range' 411 119 := by decide
  have hr3 : List.range' 1556 119 = List.range' 1556 89 ++ List.range' 1645 30 := by decide
  have hm1 : (List.range' 411 119).map phiSeg117 =
      (List.range' 411 119).map (fun q => if q = 527 then base 2409 else q) := by
    decide +kernel
  have hm2 : (List.range' 786 118).map phiSeg117 = d117List := by
    apply List.ext_getElem (by simp [d117_c117_valid.1])
    intro i hi1 hi2
    have hi : i < 118 := by simpa [d117_c117_valid.1] using hi2
    simp only [List.getElem_map, List.getElem_range', Nat.one_mul]
    unfold phiSeg117 dSite117
    rw [if_neg (show ¬ (786 + i = 410) by omega),
        if_neg (show ¬ (411 ≤ 786 + i ∧ 786 + i ≤ 529) by omega),
        if_pos (show 786 ≤ 786 + i ∧ 786 + i ≤ 903 by omega),
        show 786 + i - 786 = i by omega]
    exact List.getD_eq_getElem d117List zeroWire hi2
  have hm4 : (List.range' 1556 89).map phiSeg117 = c117Core.take 89 := by
    have hcLen : c117Core.length = 105 := d117_c117_valid.2.1
    apply List.ext_getElem (by simp [hcLen])
    intro i hi1 hi2
    have hi : i < 89 := by simpa using hi1
    simp only [List.getElem_map, List.getElem_range', List.getElem_take, Nat.one_mul]
    unfold phiSeg117
    rw [if_neg (show ¬ (1556 + i = 410) by omega),
        if_neg (show ¬ (411 ≤ 1556 + i ∧ 1556 + i ≤ 529) by omega),
        if_neg (show ¬ (786 ≤ 1556 + i ∧ 1556 + i ≤ 903) by omega),
        if_pos (show 1556 ≤ 1556 + i ∧ 1556 + i ≤ 1644 by omega),
        show 1556 + i - 1556 = i by omega]
    exact List.getD_eq_getElem c117Core 0 (by omega)
  have hm5 : (List.range' 1645 30).map phiSeg117 = List.range' 1645 30 := by
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    have hi : i < 30 := by simpa using hi2
    simp only [List.getElem_map, List.getElem_range', Nat.one_mul]
    unfold phiSeg117
    rw [if_neg (show ¬ (1645 + i = 410) by omega),
        if_neg (show ¬ (411 ≤ 1645 + i ∧ 1645 + i ≤ 529) by omega),
        if_neg (show ¬ (786 ≤ 1645 + i ∧ 1645 + i ≤ 903) by omega),
        if_neg (show ¬ (1556 ≤ 1645 + i ∧ 1645 + i ≤ 1644) by omega)]
  unfold coreDomList117 coreImg117
  rw [hr1, hr3]
  simp only [List.map_append, List.map_cons, List.map_nil, hm1, hm2, hm4, hm5, List.append_assoc]
  rfl

theorem phiSeg117_valid :
    StairLoan.nodupMask (coreDomList117.map phiSeg117) 0 = true ∧
    (coreDomList117.map phiSeg117).all (fun q => good1524B (StairPlaceFast.outerPlaceB q)) = true := by
  rw [coreDom117_map_eq, good1524B_eqM]
  exact ⟨by decide +kernel, by decide +kernel⟩

theorem phiSeg117_nodup : (coreDomList117.map phiSeg117).Nodup :=
  StairLoan.nodup_of_mask _ phiSeg117_valid.1

theorem phiSeg117_inj : ∀ a ∈ coreDomList117, ∀ b ∈ coreDomList117, phiSeg117 a = phiSeg117 b → a = b := by
  intro a ha b hb heq
  exact List.nodup_map_iff_inj_on (List.Nodup.of_map phiSeg117 phiSeg117_nodup) |>.mp phiSeg117_nodup a ha b hb heq

/-- The `e2 -> e3` interior MergeCut edge (`interiorEdges[20]`, saving `7 T` inside `core395To425F/R`!). -/
def edge23 : StairPacket.Shadow20.MergeCut.InteriorEdge :=
  ⟨.end15 2, .end15 3, 50, 7⟩

/-- Complete forward shadow segment `395..425` (`e2` + `edge23.newF` + `e3` + `forwardSuffixX true`,
    preserving BOTH `edge23` (`-7 T`) AND `exitT_rel` (`-90 T`), plus `packW true 425 415` & `exitLoadP 425 true`!). -/
def core395To425FL : List Program :=
  [StairPacket.Shadow7.portalP 395,
   StairPacket.Shadow15End.EnterJ15E.enterP15E StairPacket.Shadow20.MixedWindow425.e2,
   StairPacket.Shadow15End.routed15E StairPacket.Shadow20.MixedWindow425.e2 0 1,
   StairPacket.Shadow15End.routed15E StairPacket.Shadow20.MixedWindow425.e2 1 14] ++
  edge23.newF ++
  StairPacket.Shadow20.MergeCut.interiorBodyF true (.end15 3) ++
  StairPacket.Shadow20.MergeCut.forwardSuffixX true

def core395To425F : Program := core395To425FL.flatten

open private StairPacket.Shadow20.MergeCut.InteriorEdge.newR from ECDSAAdd.Submission.Entrant.MainM0 in
/-- Exact mirror reverse shadow segment `425..395` (`interiorPrefixR true` already ends with
    `unrouted15EHigh e3 ++ archiveRestoreP15E 2 ++ unpackW 410 400`, followed by `edge23.newR`
    + `e2` unwind + `portalInvP 395`). -/
def core395To425RL : List Program :=
  StairPacket.Shadow20.MergeCut.interiorPrefixR true ++
  StairPacket.Shadow20.MergeCut.InteriorEdge.newR edge23 ++
  [StairPacket.Shadow15End.TickCut15E.unrouted15EHigh StairPacket.Shadow20.MixedWindow425.e2 1 14,
   StairPacket.Shadow15End.unrouted15E StairPacket.Shadow20.MixedWindow425.e2 0 1,
   StairPacket.Shadow15End.EnterJ15E.enterInvP15E StairPacket.Shadow20.MixedWindow425.e2,
   StairPacket.Shadow7.portalInvP 395]

def core395To425R : Program := core395To425RL.flatten

/-- Forward cut row at `t_0 = 395` (`B = 117 -> 87`):
    1. `unpack117Full` (unpacks oriented `(u_395, v_395)` onto `S117 / d117List`)
    2. `renameProgram phiSeg117 core395To425F` (advances `395 -> 425` with `phiSeg117 410 = zeroWire`,
       archives banks `20, 21`, orients `425`)
    3. `move117To87` (10 disjoint `moveWire`s aligning `d117List[0..87]` to `rowSwap87(bSite[0..87])`)
    4. `renameProgram (rowSwapPerm 87) (StairPhysicalPrimitives.pack 87)`
    5. `row395FieldDiv` (packets `79..84` at `d = 17/18` with `SignLoan`). -/
def cutRow395Div (row395FieldDiv : Program) : Program :=
  unpack117Full ++
    renameProgram phiSeg117 core395To425F ++
    move117To87 ++
    renameProgram (rowSwapPerm 87) (StairPhysicalPrimitives.pack 87) ++
    row395FieldDiv

/-- Reverse cut row at `t_0 = 395` (`B = 87 -> 117`): exact mirror of `cutRow395Div`. -/
def cutRow395Mul (row395FieldMul : Program) : Program :=
  row395FieldMul ++
    renameProgram (rowSwapPerm 87) (StairPhysicalPrimitives.unpack 87) ++
    move87To117 ++
    renameProgram phiSeg117 core395To425R ++
    pack117Full

end ECDSAAdd.Entrant.W3_Walk395
end
end


section
-- W4_Q1518_SquareB
/-!
# Wave 4 (`W4_Q1518_SquareB`): Q = 1,518 (`Omit24`, `D = 68`) Odd-Word Square via 24-Wire Eviction & 0-T Swaps

Generalizes `W3_SquareB` (`Q = 1,524`, `Omit18`, `+54 T / +0 M`) to **`Q = 1,518`**
(avoiding all 83 holes `oldHolesNat (15) ++ newHolesNat (44) ++ omit24Phys (24)` = `oldHolesNat ++ holes68`),
at exact **`+72 T / +0 M`** vs `WindowParityCaller.squareNC` (`+18 T / +0 M` over `W3_SquareB`)!

## Architecture (zero edits to cached base modules `Prelude..MainA`, 100% kernel-verified)
- **Branch A (`brAo24_swapped`, `+24 T`, `0 M`, `≤ recBrA + 1,830,000` slots)**:
  Evicts 24 cached carries from `keepA` (`33 → 9`, `+24 T / 0 M`), routes `H24_A_pad6 = [4880..4885]` onto
  `[4662, 4663, 4501, 4502, 4503, 4504]` (`⊆ ReorderedAFixed.hs`) in `loopPairsA24`, folds `workTA ++ H24_A_work17`
  onto `K0.core.pad.take 49`, keeps `parkA8` (`keepBits = 120`) unchanged, filters `H24_A` from `cfgA24.cleanRem`,
  and wraps in the 0-T 20-swap bijection `permA24 : H24_A ↔ omit24Pre`.
- **Branch B (`brB24_swapped`, `+24 T`, `0 M`, `≤ recBrB + 1,830,000` slots)**:
  Evicts 17 cached carries from `keepB` (`20 → 3 = [4505, 4506, 4507]`, `+17 T / 0 M`) and raises `keepBits : 121 → 128`
  (`parkHostsB0 = []`, `+7 T / 0 M`), freeing ALL 7 `cfg128_zeros`-proven zero `E0` wires `parkHostsB7` to rebind
  `H7_B_pad7 = [4888, 4889, 4496..4500]` via `extraSwapB7`.
  Rebinds `H3_B_pad3 = [4885, 4886, 4887]` onto `[4757, 4758, 4759]` (`B95Research.prefix_zero`) inside `loopMidB3`
  (between `KnownBHeadResearch.output ++ clear` and `clear ++ B95Research.tail`, both 0 hits on `4885..4887`),
  reuses `loopPairsB18` for `hs ++ [4880..4884]`, widens `midSwapB24` to 19 pairs (`4728..4746 ⊆ efCheckB \ workTB`),
  keeps `fillSwapB` (29 pairs) unchanged, filters `H24_B` from `cfgB24.cleanRem`, and wraps in `permB24 : H24_B ↔ omit24Pre`.
- **Branch C (`brCo24_swapped`, `+24 T`, `0 M`, `≤ recBrC + 1,830,000` slots)**:
  Evicts 20 cached carries from `keepC` (`27 → 7`, `+20 T / 0 M`), routes `H20_C_pad4 = [4880..4883]` onto
  `[4501..4504]` in `loopPairsC24`, raises `keepBits : 124 → 128` (`parkHostsC1 = [E0[131]]`, `+4 T / 0 M`),
  freeing 4 `cfgC24_zeros`-proven zero `E0` wires `freedParkC4 = E0[132, 197, 232, 299]` to rebind
  `H4_C_pad4 = [4884..4887]` via `extraSwapC4`, filters `H24_C` from `cfgC24.cleanRem`, and wraps in `permC24 : H24_C ↔ omit24Pre`.
- **Routed Tail (`routed24`, `+0 T`, `0 M`, `+0` slots vs `StairEntryRehost.routed`)**:
  Leaves `comparePhase` untouched (0 hits on `omit24Phys`) and applies `tailSwap24 : omit24Phys ↔ [4378..4401]`
  (`pmapR L0 (base (263..286))`, 0 hits in `suffix`) ONLY to `hostRename moves (suffix k)`.
- **Public Exports**:
  `squareQ1518B`, `squareQ1518B_correct` (`SqOddContract.SquareOddNC`), `squareQ1518B_sites`
  (`StairSiteAvoidance.PieceOK holes68 StairSiteAvoidance.UG`), `squareQ1518B_physical`,
  `squareQ1518B_rc` (`1 ≤ Baselines.repeatedControls`), `squareQ1518B_counts` (`+72 T`, `+0 M`),
  `squareQ1518B_slots_le` (`≤ A161Generic.squareEntry L0 k + 5490550`).
-/

section
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false

namespace ECDSAAdd.Entrant.W4_Q1518_SquareB

open ECDSAAdd ECDSAAdd.Secp256k1 ECDSAAdd.Entrant ECDSAAdd.Arithmetic
open Arithmetic.CuccaroStreamedSquareWideLayout ControlledPointLayout
open StairSquareContract StairSquareAssembly StairSquareHolesCore StairSquareDirectFold
open PDSplitLeafSquare

open private hsA_fast hostsAFix_fast hostsA109_fast keepKA_fast workTAF workTBF workTCF
  from ECDSAAdd.Submission.Entrant.OddField
open private withSplitPark_correct cfg128_zeros withSplitPark_support_aux withSplitPark_physical
  dummies_slots move_slots dummies_wires move_wires move_counts
  parkHostsA8 parkHostsA8_length parkHostsA8_sub parkHostsB7 parkHostsB7_sub
  hosts10_length eU_zero_of_prod0 prod_eq_of_take256 state_eq_of_out swap_run_eq
  even_bit0_false hi_bit_false getD_take getD_drop mask_union_mem efCheckB efold_avoids_check
  from ECDSAAdd.Submission.Entrant.MainP1

/-! ## Section 1: `Omit24`, `holes68`, Closed-Form `good1518B`, and `swapPerm` Infrastructure -/

/-- The 24 omitted C3 physical wires (`H(30..53)`, phys `4964..5021`). -/
def omit24Phys : List Wire :=
  [4964, 4966, 4969, 4971, 4974, 4976, 4979, 4981, 4984, 4986, 4989, 4991,
   4994, 4996, 4999, 5001, 5004, 5006, 5009, 5011, 5014, 5016, 5019, 5021]

/-- The 24 pre-placement square wires mapped to `omit24Phys` by `UG ∘ placeFn`
    (`K0.core.work[202..254]` + `outHigh = 4758` + `cin = 4760`). -/
def omit24Pre : List Wire :=
  [4703, 4705, 4708, 4710, 4713, 4715, 4718, 4720, 4723, 4725, 4728, 4730,
   4733, 4735, 4738, 4740, 4743, 4745, 4748, 4750, 4753, 4755, 4758, 4760]

/-- The 68 omitted physical wires (`newHolesNat (44) ++ omit24Phys (24)`),
    definitionally identical to `W4_Q1518_Roles.holes68`. Together with `oldHolesNat (15)`, `Q = 1,518`. -/
def holes68 : List Wire := StairPhysicalLayout.newHolesNat ++ omit24Phys

/-- Closed-form membership predicate for `omit24Phys`. -/
def omit24B (v : Nat) : Bool :=
  decide (4964 ≤ v) && decide (v ≤ 5021) &&
    ((v - 4964) % 5 == 0 || (v - 4964) % 5 == 2)

theorem omit24B_iff (v : Nat) : omit24B v = true ↔ v ∈ omit24Phys := by
  constructor
  · intro h
    simp only [omit24B, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨⟨hlo, hhi⟩, hmod⟩
    have hv : v ∈ List.range' 4964 58 := by simp only [List.mem_range'_1]; omega
    have hchk : (List.range' 4964 58).all (fun x =>
        !((x - 4964) % 5 == 0 || (x - 4964) % 5 == 2) || decide (x ∈ omit24Phys)) = true := by
      decide +kernel
    have hx := List.all_eq_true.mp hchk v hv
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne,
      decide_eq_true_eq] at hx
    rcases hx with ⟨h0, h2⟩ | hm
    · rcases hmod with h0' | h2'
      · exact absurd h0' h0
      · exact absurd h2' h2
    · exact hm
  · intro hm
    have hchk : omit24Phys.all omit24B = true := by decide +kernel
    exact List.all_eq_true.mp hchk v hm

/-- Closed-form membership predicate for `oldHolesNat`. -/
def oldB (v : Nat) : Bool :=
  v == 5515 || v == 5915 || v == 4881 || v == 4880 || v == 4882 || v == 5655 ||
  v == 4885 || v == 5400 || v == 5401 || v == 4884 || v == 4883 || v == 4833 ||
  v == 4834 || v == 4875 || v == 9815

theorem oldB_iff (v : Nat) : oldB v = true ↔ v ∈ StairPhysicalLayout.oldHolesNat := by
  simp only [oldB, StairPhysicalLayout.oldHolesNat, Bool.or_eq_true, beq_iff_eq,
    List.mem_cons, List.not_mem_nil, or_false]
  tauto

/-- Closed-form live-wire predicate for the `Q = 1,518` universe (`arenaNat \ HoleList83`). -/
def good1518B (v : Nat) : Bool :=
  StairPhysicalLayout.arenaB v && !oldB v && !StairPhysicalLayout.newB v && !omit24B v

theorem arenaB_sound (v : Nat) (h : StairPhysicalLayout.arenaB v = true) :
    v ∈ StairPhysicalLayout.arenaNat := by
  simp only [StairPhysicalLayout.arenaB, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq, decide_eq_true_eq] at h
  simp only [StairPhysicalLayout.arenaNat, List.mem_append, List.mem_cons,
    List.mem_range'_1, List.not_mem_nil, or_false]
  omega

private theorem list_contains_eq_false {α : Type} [BEq α] [LawfulBEq α] {l : List α} {a : α} :
    l.contains a = false ↔ a ∉ l := by
  rw [← Bool.not_eq_true, List.contains_iff_mem]

theorem newB_iff (v : Nat) : StairPhysicalLayout.newB v = true ↔ v ∈ StairPhysicalLayout.newHolesNat := by
  simp only [StairPhysicalLayout.newB, StairPhysicalLayout.newHolesNat,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.mem_append, List.mem_range'_1]

theorem good1518B_sound (v : Nat) (h : good1518B v = true) :
    v ∈ StairHoleSupport.recordArena ∧ v ∉ StairHoleSupport.oldHoles ∧ v ∉ holes68 := by
  simp only [good1518B, Bool.and_eq_true, Bool.not_eq_true'] at h
  rcases h with ⟨⟨⟨ha, ho⟩, hn⟩, hom⟩
  rw [StairPhysicalLayout.recordArena_eq, StairPhysicalLayout.oldHoles_eq]
  refine ⟨arenaB_sound v ha, ?_, ?_⟩
  · intro hm; exact Bool.false_ne_true (ho.symm.trans ((oldB_iff v).mpr hm))
  · intro hm
    rcases List.mem_append.mp hm with h1 | h2
    · exact Bool.false_ne_true (hn.symm.trans ((newB_iff v).mpr h1))
    · exact Bool.false_ne_true (hom.symm.trans ((omit24B_iff v).mpr h2))

theorem pieceOK_of_good1518 {f : Wire → Wire} {P : Program}
    (h : ∀ x ∈ wires P, good1518B (f x) = true) :
    StairSiteAvoidance.PieceOK holes68 f P := by
  refine ⟨fun x hx => ?_, fun x hx hh => ?_⟩
  · have hg := good1518B_sound (f x) (h x hx)
    exact ⟨hg.1, hg.2.1⟩
  · exact (good1518B_sound (f x) (h x hx)).2.2 hh

private theorem UG_eq_ugB (q : Wire) : StairSiteAvoidance.UG q = StairPlaceFast.ugB q :=
  StairPlaceFast.ug_eqB q

/-- Every pre-placement wire in `allowedWires \ omit24Pre` lands strictly inside `good1518B`
    under `UG ∘ placeFn` (closed-form single kernel receipt). -/
private theorem omit24Pre_map_eq :
    omit24Pre.map (fun w => StairPlaceFast.ugB (StairSquareSites.LT48K.placeF w)) = omit24Phys := by
  decide +kernel

private theorem good1518B_of_tailGood {q : Nat}
    (hg : Stair44TailBounds.good q = true) (hno : q ∉ omit24Phys) :
    good1518B q = true := by
  have hg0 := hg
  simp only [Stair44TailBounds.good, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Nat.ble_eq, Nat.blt_eq, Nat.beq_eq] at hg
  rcases hg with ⟨hdom, _⟩
  have ha : StairPhysicalLayout.arenaB q = true := by
    simp only [StairPhysicalLayout.arenaB, Bool.or_eq_true, Bool.and_eq_true,
      beq_iff_eq, decide_eq_true_eq]
    rcases hdom with (((((h | h) | h) | h) | h) | h) <;> omega
  have ho : oldB q = false := by
    rw [Bool.eq_false_iff]; intro h
    simp only [oldB, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with (((((((((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl <;>
      exact absurd hg0 (by decide)
  have hn : StairPhysicalLayout.newB q = false := by
    rw [Bool.eq_false_iff]; intro h
    simp only [StairPhysicalLayout.newB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases hdom with (((((hd | hd) | hd) | hd) | hd) | hd) <;> omega
  have hom : omit24B q = false := by
    rw [Bool.eq_false_iff]; intro h
    exact hno ((omit24B_iff q).mp h)
  simp only [good1518B, ha, ho, hn, hom]; rfl

theorem allowedPlacedGood1518 :
    (allowedWires.filter (fun w => !omit24Pre.contains w)).all
      (fun w => good1518B (StairPlaceFast.ugB (StairSquareSites.LT48K.placeF w))) = true := by
  rw [List.all_eq_true]
  intro w hw
  rw [List.mem_filter] at hw
  have hg := List.all_eq_true.mp PDSplitLeafSquare.allowedPlacedGood w hw.1
  have hnw : w ∉ omit24Pre := by
    have h2 := hw.2
    simp only [Bool.not_eq_true', list_contains_eq_false] at h2
    exact h2
  apply good1518B_of_tailGood hg
  intro hmem
  rw [← omit24Pre_map_eq, List.mem_map] at hmem
  obtain ⟨u, hu, heq⟩ := hmem
  have hmap : ∀ x : Wire, StairSiteAvoidance.UG (placeFn x) = StairPlaceFast.ugB (StairSquareSites.LT48K.placeF x) := fun x => by
    rw [StairSquareSites.LT48K.placeFn_eq]; exact StairPlaceFast.ug_eqB _
  have h1 : StairSiteAvoidance.UG (placeFn u) = StairSiteAvoidance.UG (placeFn w) := by
    rw [hmap u, hmap w]; exact heq
  have huw : u = w := placeFn_inj (StairSquareSites.UG_inj h1)
  exact hnw (huw ▸ hu)

/-- Right-to-left composition of 2-cycles as an `Equiv.Perm Wire`. -/
def swapPerm : List (Wire × Wire) → Equiv.Perm Wire
  | [] => Equiv.refl Wire
  | (a, b) :: ps => (swapPerm ps).trans (Equiv.swap a b)

/-- Closed-form `Nat → Nat` evaluator for `swapPerm`. -/
def swapPermB : List (Wire × Wire) → Nat → Nat
  | [], q => q
  | (a, b) :: ps, q => StairPlaceFast.swB a b (swapPermB ps q)

theorem swapPerm_eqB (ps : List (Wire × Wire)) (q : Wire) :
    swapPerm ps q = swapPermB ps q := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨a, b⟩
    simp only [swapPerm, swapPermB, Equiv.trans_apply, ih,
      StairPlaceFast.swap_eq_sw, StairPlaceFast.swB_eq]

theorem swapPerm_run (ps : List (Wire × Wire)) (P : Program) (s : State) (m : List Bool)
    (hIn : ∀ p ∈ ps, s.basis p.1 = false ∧ s.basis p.2 = false)
    (hOut : ∀ p ∈ ps, (run P m s).basis p.1 = false ∧ (run P m s).basis p.2 = false) :
    run (renameProgram (swapPerm ps) P) m s = run P m s := by
  induction ps with
  | nil =>
    have hfix : renameProgram (swapPerm []) P = P :=
      SquareOdd.renameProgram_fix (swapPerm []) P (fun _ _ => rfl)
    rw [hfix]
  | cons p ps ih =>
    rcases p with ⟨a, b⟩
    have htail := ih (fun r hr => hIn r (List.mem_cons_of_mem _ hr))
      (fun r hr => hOut r (List.mem_cons_of_mem _ hr))
    have h1 := hIn (a, b) List.mem_cons_self
    have h2 := hOut (a, b) List.mem_cons_self
    have hcomp : renameProgram (swapPerm ((a, b) :: ps)) P =
        renameProgram (Equiv.swap a b) (renameProgram (swapPerm ps) P) := by
      simp only [swapPerm, renameProgram_comp]; rfl
    rw [hcomp]
    exact (swap_run_eq a b (renameProgram (swapPerm ps) P) s m
      (h1.1.trans h1.2.symm)
      (by rw [htail, h2.1, h2.2])).trans htail

theorem swapPerm_counts (ps : List (Wire × Wire)) (P : Program) :
    toffoliCount (renameProgram (swapPerm ps) P) = toffoliCount P ∧
    measurementCount (renameProgram (swapPerm ps) P) = measurementCount P :=
  renameProgram_counts (swapPerm ps) P

theorem swapPerm_slots (ps : List (Wire × Wire)) (P : Program) :
    Challenge.gateSlots (renameProgram (swapPerm ps) P) = Challenge.gateSlots P :=
  Baselines.rename_gateSlots (swapPerm ps) P

theorem swapPerm_physical (ps : List (Wire × Wire)) (P : Program) (h : GatePhysical P) :
    GatePhysical (renameProgram (swapPerm ps) P) :=
  gatePhysical_rename (swapPerm ps) (swapPerm ps).injective P h

theorem swapPerm_rc (ps : List (Wire × Wire)) (P : Program) :
    Baselines.repeatedControls P ≤ Baselines.repeatedControls (renameProgram (swapPerm ps) P) :=
  SquareOdd.rc_rename (swapPerm ps) P

section CoreHelpers
attribute [local irreducible] ECDSAAdd.run ECDSAAdd.wires ECDSAAdd.toffoliCount ECDSAAdd.measurementCount Challenge.gateSlots GatePhysical

private theorem foldPerm_eq_swap : LowZero18Square.foldPerm K0 E0 = Equiv.swap 4834 5093 := by
  ext x; rw [StairSquareSites.LT48K.foldPerm_eq, Equiv.swap_apply_def]; rfl

private theorem sqSwap_eq_swap : R2SqEp760.sqSwap K0 E0 = Equiv.swap 4875 5478 := by
  ext x; rw [StairSquareSites.LT48K.sqSwap_eq, Equiv.swap_apply_def]; rfl

/-- Generic wire-inclusion lemma for the `foldPerm ∘ sqSwap` body wrapper inside `withSplitPark`:
    if `body` uses only `insert D0 (G0 :: K0.wires)` and avoids `hs` and `E0`, then its wrapped
    image lies entirely inside `allowedWires`. -/
private theorem body_swap_allowed (body : Program)
    (hSup : wires body ⊆ insert D0 (G0 :: K0.wires).toFinset)
    (hHs : ∀ q ∈ hs, q ∉ wires body)
    (hE0 : ∀ q ∈ E0, q ∉ wires body)
    (h4761 : (4761 : Wire) ∉ wires body) :
    wires (renameProgram (LowZero18Square.foldPerm K0 E0) (R2SqEp760.bodySwap K0 E0 body)) ⊆
      allowedWires.toFinset := by
  have h5093_E0 : (5093 : Wire) ∈ E0 := by rw [E0_eq]; decide +kernel
  have h5478_E0 : (5478 : Wire) ∈ E0 := by rw [E0_eq]; decide +kernel
  have h5093_all : (5093 : Wire) ∈ allowedWires := by
    rw [allowedWires, List.mem_filter]
    exact ⟨List.mem_append_left _ (List.mem_append_right _ h5093_E0), by rw [hs_lit]; decide +kernel⟩
  have h5478_all : (5478 : Wire) ∈ allowedWires := by
    rw [allowedWires, List.mem_filter]
    exact ⟨List.mem_append_left _ (List.mem_append_right _ h5478_E0), by rw [hs_lit]; decide +kernel⟩
  intro q hq
  rw [R2SqEp760.bodySwap, foldPerm_eq_swap, sqSwap_eq_swap,
    renameProgram_support, renameProgram_support, Finset.mem_image] at hq
  obtain ⟨y, hy, rfl⟩ := hq
  rw [Finset.mem_image] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  have hx5093 : x ≠ 5093 := fun e => hE0 5093 h5093_E0 (e ▸ hx)
  have hx5478 : x ≠ 5478 := fun e => hE0 5478 h5478_E0 (e ▸ hx)
  have hx4761 : x ≠ 4761 := fun e => h4761 (e ▸ hx)
  by_cases h4875 : x = 4875
  · subst h4875
    have he : Equiv.swap (4834 : Wire) 5093 (Equiv.swap (4875 : Wire) 5478 4875) = 5478 := by decide
    rw [he]; exact List.mem_toFinset.mpr h5478_all
  · rw [Equiv.swap_apply_of_ne_of_ne h4875 hx5478]
    by_cases h4834 : x = 4834
    · subst h4834; rw [Equiv.swap_apply_left]; exact List.mem_toFinset.mpr h5093_all
    · rw [Equiv.swap_apply_of_ne_of_ne h4834 hx5093]
      rw [List.mem_toFinset, allowedWires, List.mem_filter]
      refine ⟨?_, ?_⟩
      · have hs' := hSup hx
        simp only [Finset.mem_insert, List.mem_toFinset, List.mem_cons] at hs'
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
        tauto
      · simp only [Bool.and_eq_true, Bool.not_eq_true', list_contains_eq_false, bne_iff_ne]
        exact ⟨⟨⟨fun hm => hHs x hm hx, hx4761⟩, h4834⟩, h4875⟩

private theorem arena_of_ss_avoids_4761 (A C : Program)
    (ac : wires A ⊆ insert D0 (G0 :: K0.wires).toFinset)
    (af : wires A ⊆ insert D0 (wires (InverseCarryDevelop.hostedADual K0 (LowZero18Square.foldPerm K0 E0) G0)))
    (cf : wires C ⊆ insert C163Low4Middle.d (wires (OwnDiagAll12Square.bodyCKTq C163Low4Middle.L C163Low4Middle.g))) :
    (4761 : Wire) ∉ wires A ∧ (4761 : Wire) ∉ wires C := by
  have h4761_old : StairSiteAvoidance.UG (placeFn 4761) ∈ StairHoleSupport.oldHoles := by
    have hmap : StairSiteAvoidance.UG (placeFn 4761) = StairPlaceFast.ugB (StairSquareSites.LT48K.placeF 4761) := by
      rw [StairSquareSites.LT48K.placeFn_eq]; exact StairPlaceFast.ug_eqB _
    rw [hmap, StairPhysicalLayout.oldHoles_eq]
    decide +kernel
  have hfix : LowZero18Square.foldPerm K0 E0 (R2SqEp760.sqSwap K0 E0 4761) = 4761 := by
    rw [foldPerm_eq_swap, sqSwap_eq_swap]; decide
  have h4761_swap : ∀ P : Program, (4761 : Wire) ∈ wires P →
      (4761 : Wire) ∈ wires (renameProgram (LowZero18Square.foldPerm K0 E0) (R2SqEp760.bodySwap K0 E0 P)) := by
    intro P hP
    rw [R2SqEp760.bodySwap, renameProgram_support, renameProgram_support]
    have h1 := Finset.mem_image_of_mem (R2SqEp760.sqSwap K0 E0) hP
    have h2 := Finset.mem_image_of_mem (LowZero18Square.foldPerm K0 E0) h1
    simpa only [hfix] using h2
  have hrec : ∀ z ∈ wires (SumSavedB95Square.fastCore L0 A C), z ≠ 4761 := by
    intro z hz ez
    subst ez
    have hy : placeFn 4761 ∈ wires (SumSavedB95Square.program L0 A C) := by
      rw [SumSavedB95Square.program, placed_wires]
      exact Finset.mem_image_of_mem _ hz
    exact (StairSquareSites.arena_of_ss A C ac af cf _ hy).2 h4761_old
  constructor
  · intro hA
    apply hrec 4761 _ rfl
    rw [SumSavedB95Square.fastCore, SumSavedB95Core.core, wires_append, Finset.mem_union]
    right
    rw [A161Low4Branch.branch, ParkCopy10.withLowK2P10]
    simp only [wires_append, Finset.mem_union]
    left; left; left; left; right
    exact h4761_swap A hA
  · intro hC
    apply hrec 4761 _ rfl
    rw [SumSavedB95Square.fastCore, SumSavedB95Core.core, wires_append, wires_append, Finset.mem_union, Finset.mem_union]
    left; left
    rw [SumSavedCBranch.branch, SumSavedPark.withLowK2S]
    simp only [wires_append, Finset.mem_union]
    left; right; left; left; left; left; right
    exact h4761_swap C hC

/-- Generic avoidance lemma for the `foldPerm ∘ sqSwap` wrapper when `H` is disjoint from
    `{4834, 5093, 4875, 5478}`. -/
private theorem body_swap_avoids (body : Program) (H : List Wire)
    (hBody : ∀ q ∈ H, q ∉ wires body)
    (hDisSw : ∀ q ∈ H, q ≠ 4834 ∧ q ≠ 5093 ∧ q ≠ 4875 ∧ q ≠ 5478) :
    ∀ q ∈ H, q ∉ wires (renameProgram (LowZero18Square.foldPerm K0 E0) (R2SqEp760.bodySwap K0 E0 body)) := by
  intro q hq hw
  rw [R2SqEp760.bodySwap, foldPerm_eq_swap, sqSwap_eq_swap,
    renameProgram_support, renameProgram_support, Finset.mem_image] at hw
  obtain ⟨y, hy, hyeq⟩ := hw
  rw [Finset.mem_image] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  have hd := hDisSw q hq
  have hy1 : Equiv.swap (4875 : Wire) 5478 x = q := by
    have h1 := congrArg (Equiv.swap (4834 : Wire) 5093) hyeq
    rw [Equiv.swap_apply_self, Equiv.swap_apply_of_ne_of_ne hd.1 hd.2.1] at h1
    exact h1
  have hx1 : x = q := by
    have h2 := congrArg (Equiv.swap (4875 : Wire) 5478) hy1
    rw [Equiv.swap_apply_self, Equiv.swap_apply_of_ne_of_ne hd.2.2.1 hd.2.2.2] at h2
    exact h2
  exact hBody q hq (hx1 ▸ hx)

/-- Generic `withSplitPark` wire-avoidance lemma: if `c.realAll`, `c.src`, `parkHosts`, `G0`, `cacheWire`,
    and the wrapped body all avoid `H`, then `withSplitPark` avoids `H`. -/
private theorem withSplitPark_avoids (c : SplitCfg) (v : CfgValid c) (keepBits : Nat)
    (parkHosts : List Wire) (body : Program) (H : List Wire)
    (hReal : ∀ q ∈ c.realAll, q ∉ H)
    (hSrc : ∀ q ∈ c.src, q ∉ H)
    (hPark : ∀ q ∈ parkHosts, q ∉ H)
    (hG0 : G0 ∉ H)
    (hCache : LowZero18Square.cacheWire K0 c.dst ∉ H)
    (hBody : ∀ q ∈ H, q ∉ wires (renameProgram (LowZero18Square.foldPerm K0 E0) (R2SqEp760.bodySwap K0 E0 body))) :
    ∀ q ∈ H, q ∉ wires (withSplitPark c keepBits parkHosts body) := by
  have hBank : ∀ q ∈ c.bank, q ∉ H := fun q hq => hReal q (by simp [SplitCfg.realAll, hq])
  have hcfg := cfg_support c v
  intro q hq hw
  simp only [withSplitPark, wires_append, Finset.mem_union] at hw
  rcases hw with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h
  · have w := copyRegister_wires_subset (some G0) c.src c.bank h
    simp only [Option.toList_some, List.singleton_append, List.cons_append, List.mem_toFinset,
      List.mem_cons, List.mem_append, List.not_mem_nil, false_or] at w
    rcases w with rfl | w | w
    · exact hG0 hq
    · exact hSrc q w hq
    · exact hBank q w hq
  · exact hReal q (List.mem_toFinset.mp (hcfg.1 h)) hq
  · have w := eraseMask_wires_subset G0 (c.src.take keepBits) (c.bank.take keepBits) h
    simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at w
    rcases w with rfl | w | w
    · exact hG0 hq
    · exact hSrc q (List.mem_of_mem_take w) hq
    · exact hBank q (List.mem_of_mem_take w) hq
  · exact hPark q (List.mem_toFinset.mp (dummies_wires _ h)) hq
  · have w := move_wires (c.bank.drop keepBits) parkHosts h
    simp only [List.mem_toFinset, List.mem_append] at w
    rcases w with w | w
    · exact hBank q (List.mem_of_mem_drop w) hq
    · exact hPark q w hq
  · exact hBody q hq h
  · have w := CachedSquareCopy.wires_subset G0 (LowZero18Square.cacheWire K0 c.dst)
      (c.src.take keepBits) (c.bank.take keepBits) h
    rcases Finset.mem_union.mp w with wc | hc
    · have w2 := copyRegister_wires_subset (some G0) (c.src.take keepBits) (c.bank.take keepBits) wc
      simp only [Option.toList_some, List.singleton_append, List.cons_append, List.mem_toFinset,
        List.mem_cons, List.mem_append, List.not_mem_nil, false_or] at w2
      rcases w2 with rfl | w2 | w2
      · exact hG0 hq
      · exact hSrc q (List.mem_of_mem_take w2) hq
      · exact hBank q (List.mem_of_mem_take w2) hq
    · exact hCache (Finset.mem_singleton.mp hc ▸ hq)
  · have w := move_wires parkHosts (c.bank.drop keepBits) h
    simp only [List.mem_toFinset, List.mem_append] at w
    rcases w with w | w
    · exact hPark q w hq
    · exact hBank q (List.mem_of_mem_drop w) hq
  · exact hReal q (List.mem_toFinset.mp (hcfg.2 h)) hq
  · have w := eraseMask_wires_subset G0 c.src c.bank h
    simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at w
    rcases w with rfl | w | w
    · exact hG0 hq
    · exact hSrc q w hq
    · exact hBank q w hq

private def swapPermFlat (ps : List (Wire × Wire)) : List Wire :=
  ps.flatMap (fun p => [p.1, p.2])

private theorem swapPerm_fix : ∀ (ps : List (Wire × Wire)) (x : Wire),
    x ∉ swapPermFlat ps → swapPerm ps x = x
  | [], _, _ => rfl
  | (a, b) :: ps, x, hx => by
    simp only [swapPermFlat, List.flatMap_cons, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false, not_or] at hx
    simp only [swapPerm, Equiv.trans_apply, swapPerm_fix ps x hx.2,
      Equiv.swap_apply_of_ne_of_ne hx.1.1 hx.1.2]

private theorem swapPerm_mem_flat : ∀ (ps : List (Wire × Wire)) (x : Wire),
    x ∈ swapPermFlat ps → swapPerm ps x ∈ swapPermFlat ps
  | [], _, hx => by simp [swapPermFlat] at hx
  | (a, b) :: ps, x, hx => by
    simp only [swapPermFlat, List.flatMap_cons, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hx ⊢
    simp only [swapPerm, Equiv.trans_apply]
    by_cases hps : x ∈ swapPermFlat ps
    · have ih := swapPerm_mem_flat ps x hps
      by_cases ha : swapPerm ps x = a
      · rw [ha, Equiv.swap_apply_left]; exact Or.inl (Or.inr rfl)
      · by_cases hb : swapPerm ps x = b
        · rw [hb, Equiv.swap_apply_right]; exact Or.inl (Or.inl rfl)
        · rw [Equiv.swap_apply_of_ne_of_ne ha hb]; exact Or.inr ih
    · rw [swapPerm_fix ps x hps]
      rcases hx with (rfl | rfl) | hmem
      · rw [Equiv.swap_apply_left]; exact Or.inl (Or.inr rfl)
      · rw [Equiv.swap_apply_right]; exact Or.inl (Or.inl rfl)
      · exact absurd hmem hps

/-- O(|ps| + |H_out|) fast wire-mapping lemma for `swapPerm`: checks only `swapPermFlat ps` and `H_out`
    instead of scanning all 1,542 wires of `allowedWires` in the kernel! -/
private theorem swapped_wires_fast (P : Program) (H_in H_out : List Wire) (ps : List (Wire × Wire))
    (hAll : ∀ q ∈ wires P, q ∈ allowedWires)
    (hAv : ∀ q ∈ H_in, q ∉ wires P)
    (hFlatAll : ∀ q ∈ swapPermFlat ps, q ∈ allowedWires)
    (hFlatImg : (swapPermFlat ps).all (fun x =>
      H_in.contains x || !H_out.contains (swapPermB ps x)) = true)
    (hOutCov : H_out.all (fun x => H_in.contains x || (swapPermFlat ps).contains x) = true) :
    ∀ q ∈ wires (renameProgram (swapPerm ps) P), q ∈ allowedWires ∧ q ∉ H_out := by
  intro q hq
  rw [renameProgram_support, Finset.mem_image] at hq
  obtain ⟨x, hx, rfl⟩ := hq
  by_cases hxf : x ∈ swapPermFlat ps
  · have hchk := List.all_eq_true.mp hFlatImg x hxf
    simp only [Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem, list_contains_eq_false] at hchk
    have hnotOut : swapPerm ps x ∉ H_out := by
      rw [swapPerm_eqB]; exact hchk.resolve_left (fun hm => hAv x hm hx)
    exact ⟨hFlatAll _ (swapPerm_mem_flat ps x hxf), hnotOut⟩
  · rw [swapPerm_fix ps x hxf]
    refine ⟨hAll x hx, fun hOut => ?_⟩
    have hc := List.all_eq_true.mp hOutCov x hOut
    simp only [Bool.or_eq_true, List.contains_iff_mem] at hc
    exact hc.elim (fun hm => hAv x hm hx) hxf

/-- Helper: if `wires P ⊆ allowedWires \ H` and `swapPerm ps` maps `allowedWires \ H` into
    `allowedWires \ omit24Pre`, then `wires (renameProgram (swapPerm ps) P) ⊆ allowedWires \ omit24Pre`. -/
private theorem swapped_wires_1518 (P : Program) (H : List Wire) (ps : List (Wire × Wire))
    (hAll : ∀ q ∈ wires P, q ∈ allowedWires)
    (hAv : ∀ q ∈ H, q ∉ wires P)
    (hFlatAll : ∀ q ∈ swapPermFlat ps, q ∈ allowedWires)
    (hFlatImg : (swapPermFlat ps).all (fun x =>
      H.contains x || !omit24Pre.contains (swapPermB ps x)) = true)
    (hOutCov : omit24Pre.all (fun x => H.contains x || (swapPermFlat ps).contains x) = true) :
    ∀ q ∈ wires (renameProgram (swapPerm ps) P), q ∈ allowedWires ∧ q ∉ omit24Pre :=
  swapped_wires_fast P H omit24Pre ps hAll hAv hFlatAll hFlatImg hOutCov

private theorem run_mid_congr (pre mid1 mid2 suf : Program) (m : List Bool) (s : State)
    (hmc : measurementCount mid1 = measurementCount mid2)
    (heq : run mid1 ((m.take (measurementCount pre + measurementCount mid2)).drop (measurementCount pre))
        (run pre ((m.take (measurementCount pre + measurementCount mid2)).take (measurementCount pre)) s) =
      run mid2 ((m.take (measurementCount pre + measurementCount mid2)).drop (measurementCount pre))
        (run pre ((m.take (measurementCount pre + measurementCount mid2)).take (measurementCount pre)) s)) :
    run ((pre ++ mid1) ++ suf) m s = run ((pre ++ mid2) ++ suf) m s := by
  rw [run_append, run_append (pre ++ mid2), measurementCount_append, measurementCount_append, hmc]
  exact congrArg (run suf (m.drop (measurementCount pre + measurementCount mid2))) (by
    rw [run_append, run_append pre]; exact heq)

private theorem run_mid_suffix (pre mid suf : Program) (m : List Bool) (s : State) :
    run suf (m.drop (measurementCount pre + measurementCount mid))
      (run mid ((m.take (measurementCount pre + measurementCount mid)).drop (measurementCount pre))
        (run pre ((m.take (measurementCount pre + measurementCount mid)).take (measurementCount pre)) s)) =
    run ((pre ++ mid) ++ suf) m s := by
  rw [run_append, measurementCount_append, run_append]

end CoreHelpers

/-! ## Section 2: Per-Branch Excluded 24-Wire Sets (`H24_A`, `H24_B`, `H24_C`) and Valid `SplitCfg`s -/

def H24_A_work17 : List Wire :=
  [4717, 4718, 4719, 4720, 4721, 4722, 4723, 4724, 4725, 4726, 4727, 4712, 4697, 4698, 4699, 4700, 4701]
def H24_A_pad6 : List Wire := [4880, 4881, 4882, 4883, 4884, 4885]
def H24_A : List Wire := H24_A_work17 ++ [5655] ++ H24_A_pad6

def H17_B_work9 : List Wire := [4699, 4700, 4701, 4702, 4703, 4704, 4705, 4706, 4707]
def H14_B_pad5  : List Wire := [4880, 4881, 4882, 4883, 4884]
def H3_B_pad3   : List Wire := [4885, 4886, 4887]
def H17_B_pad8  : List Wire := H14_B_pad5 ++ H3_B_pad3
def H7_B_pad7   : List Wire := [4888, 4889, 4496, 4497, 4498, 4499, 4500]
def H17_B : List Wire := H17_B_work9 ++ H17_B_pad8
def H24_B : List Wire := H17_B ++ H7_B_pad7

def H20_C_work15 : List Wire :=
  [4664, 4665, 4744, 4745, 4746, 4747, 4748, 4749, 4750, 4751, 4752, 4753, 4754, 4755, 4756]
def H20_C_pad4 : List Wire := [4880, 4881, 4882, 4883]
def H4_C_pad4  : List Wire := [4884, 4885, 4886, 4887]
def H20_C : List Wire := H20_C_work15 ++ [5655] ++ H20_C_pad4
def H24_C : List Wire := H20_C ++ H4_C_pad4

/-- Remaining clean scratch pool excluding both `wT` and the branch's 18 avoided wires `excl`. -/
def cleanRemExcl (n : Nat) (wT excl : List Wire) : List Wire :=
  let bad := wT ++ excl
  (K0.leafCarry.filter (fun q => !bad.contains q)) ++
  (if n = 128 && !bad.contains ((LowZero18LowK.ktmp K0).getD 65 0) then [(LowZero18LowK.ktmp K0).getD 65 0] else []) ++
  (if !bad.contains ((LowZero18LowK.ktmp K0).getD 66 0) then [(LowZero18LowK.ktmp K0).getD 66 0] else []) ++
  (((LowZero18LowK.ktmp K0).drop 113).take 10).filter (fun q => !bad.contains q)

private def cleanRemExclF (n : Nat) (wT excl : List Wire) : List Wire :=
  let bad := wT ++ excl
  (StairSquareBChecks.K4DQ.LBF.leafCarry.filter (fun q => !bad.contains q)) ++
  (if n = 128 && !bad.contains ((LowZero18LowK.ktmp StairSquareBChecks.K4DQ.LBF).getD 65 0)
    then [(LowZero18LowK.ktmp StairSquareBChecks.K4DQ.LBF).getD 65 0] else []) ++
  (if !bad.contains ((LowZero18LowK.ktmp StairSquareBChecks.K4DQ.LBF).getD 66 0)
    then [(LowZero18LowK.ktmp StairSquareBChecks.K4DQ.LBF).getD 66 0] else []) ++
  (((LowZero18LowK.ktmp StairSquareBChecks.K4DQ.LBF).drop 113).take 10).filter (fun q => !bad.contains q)

def cfgA24 : SplitCfg :=
  let rem := cleanRemExcl 128 workTA H24_A
  { n := 128, src := K0.core.low, dst := K0.core.product.take 256, workT := workTA,
    zReal4 := (rem.drop 193).take 4, zpad := rem.getD 197 0,
    zdst0 := rem.getD 198 0, zdst1 := rem.getD 199 0, carry := rem.take 193,
    T1 := (E0.drop 132).take 66, T2 := (E0.drop 232).take 66,
    T5 := [E0.getD 231 0] ++ (E0.drop 198).take 33 ++ workTA ++ [E0.getD 298 0, E0.getD 299 0] }

def cfgB24 : SplitCfg :=
  let rem := cleanRemExcl 128 workTB H24_B
  { n := 128, src := K0.core.high, dst := K0.core.product.take 256, workT := workTB,
    zReal4 := (rem.drop 193).take 4, zpad := rem.getD 197 0,
    zdst0 := rem.getD 198 0, zdst1 := rem.getD 199 0, carry := rem.take 193,
    T1 := (E0.drop 132).take 66, T2 := (E0.drop 232).take 66,
    T5 := [E0.getD 231 0] ++ (E0.drop 198).take 33 ++ workTB ++ [E0.getD 298 0, E0.getD 299 0] }

def cfgC24 : SplitCfg :=
  let rem := cleanRemExcl 129 workTC H24_C
  { n := 129, src := K0.core.sum, dst := K0.core.product, workT := workTC,
    zReal4 := (rem.drop 193).take 4, zpad := rem.getD 197 0,
    zdst0 := rem.getD 198 0, zdst1 := rem.getD 199 0, carry := rem.take 193,
    T1 := (E0.drop 132).take 66, T2 := (E0.drop 232).take 67 ++ [E0.getD 198 0],
    T5 := [E0.getD 299 0] ++ (E0.drop 199).take 33 ++ workTC }

private def remA24Lit : List Wire := [4630, 4631, 4632, 4633, 4634, 4635, 4636, 4637, 4638, 4639, 4640, 4641, 4642, 4643, 4644, 4645, 4646, 4647, 4648, 4649, 4650, 4651, 4652, 4653, 4654, 4655, 4656, 4657, 4658, 4659, 4660, 4661, 4662, 4663, 4664, 4665, 4666, 4667, 4668, 4669, 4670, 4671, 4672, 4673, 4674, 4675, 4676, 4677, 4678, 4679, 4680, 4681, 4682, 4683, 4684, 4685, 4686, 4687, 4688, 4689, 4690, 4691, 4692, 4693, 4694, 4695, 4696, 4728, 4729, 4730, 4731, 4732, 4733, 4734, 4735, 4736, 4737, 4756, 4374, 4375, 4376, 4377, 4378, 4379, 4380, 4381, 4382, 4383, 4384, 4385, 4386, 4387, 4388, 4389, 4390, 4391, 4392, 4393, 4394, 4395, 4396, 4397, 4398, 4399, 4400, 4401, 4402, 4403, 4404, 4405, 4406, 4407, 4408, 4409, 4410, 4411, 4412, 4413, 4414, 4415, 4416, 4417, 4418, 4419, 4420, 4421, 4422, 4423, 4424, 4425, 4426, 4427, 4428, 4429, 4430, 4431, 4432, 4433, 4434, 4435, 4436, 4437, 4438, 4439, 4440, 4441, 4442, 4443, 4444, 4445, 4446, 4447, 4448, 4449, 4450, 4451, 4452, 4453, 4454, 4455, 4456, 4457, 4458, 4459, 4460, 4461, 4462, 4463, 4464, 4465, 4466, 4467, 4468, 4469, 4470, 4471, 4472, 4473, 4474, 4475, 4476, 4477, 4478, 4479, 4480, 4481, 4482, 4483, 4484, 4485, 4486, 4487, 4488, 4489, 4490, 4491, 4492, 4493, 4494, 4495, 4496, 4497, 4498, 4499, 4500, 4764, 4765, 4766, 4832, 4833, 4886, 4887, 4888, 4889]
private def remB24Lit : List Wire := [4630, 4631, 4632, 4633, 4634, 4635, 4636, 4637, 4638, 4639, 4640, 4641, 4642, 4643, 4644, 4645, 4646, 4647, 4648, 4649, 4650, 4651, 4652, 4653, 4654, 4655, 4656, 4657, 4658, 4659, 4660, 4661, 4662, 4663, 4664, 4665, 4666, 4667, 4668, 4669, 4670, 4671, 4672, 4673, 4674, 4675, 4676, 4677, 4678, 4679, 4680, 4681, 4682, 4683, 4684, 4685, 4686, 4687, 4688, 4689, 4690, 4691, 4692, 4693, 4694, 4695, 4696, 4728, 4729, 4730, 4731, 4732, 4733, 4734, 4735, 4736, 4737, 4738, 4739, 4740, 4741, 4742, 4743, 4744, 4745, 4746, 4756, 4374, 4375, 4376, 4377, 4378, 4379, 4380, 4381, 4382, 4383, 4384, 4385, 4386, 4387, 4388, 4389, 4390, 4391, 4392, 4393, 4394, 4395, 4396, 4397, 4398, 4399, 4400, 4401, 4402, 4403, 4404, 4405, 4406, 4407, 4408, 4409, 4410, 4411, 4412, 4413, 4414, 4415, 4416, 4417, 4418, 4419, 4420, 4421, 4422, 4423, 4424, 4425, 4426, 4427, 4428, 4429, 4430, 4431, 4432, 4433, 4434, 4435, 4436, 4437, 4438, 4439, 4440, 4441, 4442, 4443, 4444, 4445, 4446, 4447, 4448, 4449, 4450, 4451, 4452, 4453, 4454, 4455, 4456, 4457, 4458, 4459, 4460, 4461, 4462, 4463, 4464, 4465, 4466, 4467, 4468, 4469, 4470, 4471, 4472, 4473, 4474, 4475, 4476, 4477, 4478, 4479, 4480, 4481, 4482, 4483, 4484, 4485, 4486, 4487, 4488, 4489, 4490, 4491, 4492, 4493, 4494, 4495, 4764, 4765, 4766, 4832, 4833]
private def remC24Lit : List Wire := [4630, 4631, 4632, 4633, 4634, 4635, 4636, 4637, 4638, 4639, 4640, 4641, 4642, 4643, 4644, 4645, 4646, 4647, 4648, 4649, 4650, 4651, 4652, 4653, 4654, 4655, 4656, 4657, 4658, 4659, 4660, 4661, 4662, 4663, 4666, 4667, 4668, 4669, 4670, 4671, 4672, 4673, 4674, 4675, 4676, 4677, 4678, 4679, 4680, 4681, 4682, 4683, 4684, 4685, 4686, 4687, 4688, 4689, 4690, 4691, 4692, 4693, 4694, 4695, 4696, 4697, 4698, 4699, 4700, 4701, 4702, 4703, 4704, 4705, 4706, 4707, 4708, 4709, 4374, 4375, 4376, 4377, 4378, 4379, 4380, 4381, 4382, 4383, 4384, 4385, 4386, 4387, 4388, 4389, 4390, 4391, 4392, 4393, 4394, 4395, 4396, 4397, 4398, 4399, 4400, 4401, 4402, 4403, 4404, 4405, 4406, 4407, 4408, 4409, 4410, 4411, 4412, 4413, 4414, 4415, 4416, 4417, 4418, 4419, 4420, 4421, 4422, 4423, 4424, 4425, 4426, 4427, 4428, 4429, 4430, 4431, 4432, 4433, 4434, 4435, 4436, 4437, 4438, 4439, 4440, 4441, 4442, 4443, 4444, 4445, 4446, 4447, 4448, 4449, 4450, 4451, 4452, 4453, 4454, 4455, 4456, 4457, 4458, 4459, 4460, 4461, 4462, 4463, 4464, 4465, 4466, 4467, 4468, 4469, 4470, 4471, 4472, 4473, 4474, 4475, 4476, 4477, 4478, 4479, 4480, 4481, 4482, 4483, 4484, 4485, 4486, 4487, 4488, 4489, 4490, 4491, 4492, 4493, 4494, 4495, 4496, 4497, 4498, 4499, 4500, 4764, 4765, 4766, 4833, 4888, 4889]

private theorem remA24_eq : cleanRemExclF 128 workTAF H24_A = remA24Lit := by decide +kernel
private theorem remB24_eq : cleanRemExclF 128 workTBF H24_B = remB24Lit := by decide +kernel
private theorem remC24_eq : cleanRemExclF 129 workTCF H24_C = remC24Lit := by decide +kernel

private def cfgA24F : SplitCfg :=
  let rem := remA24Lit
  { n := 128, src := StairSquareBChecks.K4DQ.LBF.core.low, dst := StairSquareBChecks.K4DQ.LBF.core.product.take 256, workT := workTAF,
    zReal4 := (rem.drop 193).take 4, zpad := rem.getD 197 0,
    zdst0 := rem.getD 198 0, zdst1 := rem.getD 199 0, carry := rem.take 193,
    T1 := (E0F.drop 132).take 66, T2 := (E0F.drop 232).take 66,
    T5 := [E0F.getD 231 0] ++ (E0F.drop 198).take 33 ++ workTAF ++ [E0F.getD 298 0, E0F.getD 299 0] }

private def cfgB24F : SplitCfg :=
  let rem := remB24Lit
  { n := 128, src := StairSquareBChecks.K4DQ.LBF.core.high, dst := StairSquareBChecks.K4DQ.LBF.core.product.take 256, workT := workTBF,
    zReal4 := (rem.drop 193).take 4, zpad := rem.getD 197 0,
    zdst0 := rem.getD 198 0, zdst1 := rem.getD 199 0, carry := rem.take 193,
    T1 := (E0F.drop 132).take 66, T2 := (E0F.drop 232).take 66,
    T5 := [E0F.getD 231 0] ++ (E0F.drop 198).take 33 ++ workTBF ++ [E0F.getD 298 0, E0F.getD 299 0] }

private def cfgC24F : SplitCfg :=
  let rem := remC24Lit
  { n := 129, src := StairSquareBChecks.K4DQ.LBF.core.sum, dst := StairSquareBChecks.K4DQ.LBF.core.product, workT := workTCF,
    zReal4 := (rem.drop 193).take 4, zpad := rem.getD 197 0,
    zdst0 := rem.getD 198 0, zdst1 := rem.getD 199 0, carry := rem.take 193,
    T1 := (E0F.drop 132).take 66, T2 := (E0F.drop 232).take 67 ++ [E0F.getD 198 0],
    T5 := [E0F.getD 299 0] ++ (E0F.drop 199).take 33 ++ workTCF }

private theorem cfgA24_fast : cfgA24 = cfgA24F := by
  have h : cleanRemExcl 128 workTA H24_A = remA24Lit := by
    rw [cleanRemExcl, workTA_lit, K0_eq]; exact remA24_eq
  dsimp only [cfgA24, cfgA24F]
  rw [h, workTA_lit, K0_eq, E0_eq]

private theorem cfgB24_fast : cfgB24 = cfgB24F := by
  have h : cleanRemExcl 128 workTB H24_B = remB24Lit := by
    rw [cleanRemExcl, workTB_lit, K0_eq]; exact remB24_eq
  dsimp only [cfgB24, cfgB24F]
  rw [h, workTB_lit, K0_eq, E0_eq]

private theorem cfgC24_fast : cfgC24 = cfgC24F := by
  have h : cleanRemExcl 129 workTC H24_C = remC24Lit := by
    rw [cleanRemExcl, workTC_lit, K0_eq]; exact remC24_eq
  dsimp only [cfgC24, cfgC24F]
  rw [h, workTC_lit, K0_eq, E0_eq]

/-! ### `CfgValid`, `H18` avoidance, and DI4 `-12 T` clear deltas for `cfgA24`, `cfgB24`, `cfgC24` -/

private theorem cfgA24_valid_hnd : cfgA24.realAll.Nodup :=
  PeakNodup.nodup_of_mask _ (by simp only [SplitCfg.realAll_fast, cfgA24_fast]; decide +kernel)

private theorem cfgA24_valid_hlt : ∀ q ∈ cfgA24.realAll, q < 20000 := fun q hq =>
  of_decide_eq_true (List.all_eq_true.mp (by simp only [SplitCfg.realAll_fast, cfgA24_fast]; decide +kernel :
    cfgA24.realAll.all (fun x => decide (x < 20000)) = true) q hq)

private theorem cfgA24_valid_hall : ∀ q ∈ cfgA24.realAll, q ∈ allowedWires :=
  sub_allowedWires _
    (StairSquareBChecks.LT48B.sub_of_maskL _ _ (by simp only [SplitCfg.realAll_fast, cfgA24_fast, K0_eq, E0_eq, G0_eq, D0_eq]; decide +kernel))
    (StairSquareBChecks.LT48B.disj_of_maskL _ _ (by simp only [SplitCfg.realAll_fast, cfgA24_fast, hs_lit]; decide +kernel))

theorem cfgA24_valid : CfgValid cfgA24 := by
  refine ⟨Or.inl rfl, cfgA24_valid_hnd, cfgA24_valid_hlt, cfgA24_valid_hall, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [cfgA24_fast, SplitCfg.bank_fast, SplitCfg.S_fast, SplitCfg.T_fast, K0_eq, E0_eq]; decide +kernel)

private theorem cfgB24_valid_hnd : cfgB24.realAll.Nodup :=
  PeakNodup.nodup_of_mask _ (by simp only [SplitCfg.realAll_fast, cfgB24_fast]; decide +kernel)

private theorem cfgB24_valid_hlt : ∀ q ∈ cfgB24.realAll, q < 20000 := fun q hq =>
  of_decide_eq_true (List.all_eq_true.mp (by simp only [SplitCfg.realAll_fast, cfgB24_fast]; decide +kernel :
    cfgB24.realAll.all (fun x => decide (x < 20000)) = true) q hq)

private theorem cfgB24_valid_hall : ∀ q ∈ cfgB24.realAll, q ∈ allowedWires :=
  sub_allowedWires _
    (StairSquareBChecks.LT48B.sub_of_maskL _ _ (by simp only [SplitCfg.realAll_fast, cfgB24_fast, K0_eq, E0_eq, G0_eq, D0_eq]; decide +kernel))
    (StairSquareBChecks.LT48B.disj_of_maskL _ _ (by simp only [SplitCfg.realAll_fast, cfgB24_fast, hs_lit]; decide +kernel))

theorem cfgB24_valid : CfgValid cfgB24 := by
  refine ⟨Or.inl rfl, cfgB24_valid_hnd, cfgB24_valid_hlt, cfgB24_valid_hall, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [cfgB24_fast, SplitCfg.bank_fast, SplitCfg.S_fast, SplitCfg.T_fast, K0_eq, E0_eq]; decide +kernel)

private theorem cfgC24_valid_hnd : cfgC24.realAll.Nodup :=
  PeakNodup.nodup_of_mask _ (by simp only [SplitCfg.realAll_fast, cfgC24_fast]; decide +kernel)

private theorem cfgC24_valid_hlt : ∀ q ∈ cfgC24.realAll, q < 20000 := fun q hq =>
  of_decide_eq_true (List.all_eq_true.mp (by simp only [SplitCfg.realAll_fast, cfgC24_fast]; decide +kernel :
    cfgC24.realAll.all (fun x => decide (x < 20000)) = true) q hq)

private theorem cfgC24_valid_hall : ∀ q ∈ cfgC24.realAll, q ∈ allowedWires :=
  sub_allowedWires _
    (StairSquareBChecks.LT48B.sub_of_maskL _ _ (by simp only [SplitCfg.realAll_fast, cfgC24_fast, K0_eq, E0_eq, G0_eq, D0_eq]; decide +kernel))
    (StairSquareBChecks.LT48B.disj_of_maskL _ _ (by simp only [SplitCfg.realAll_fast, cfgC24_fast, hs_lit]; decide +kernel))

theorem cfgC24_valid : CfgValid cfgC24 := by
  refine ⟨Or.inr rfl, cfgC24_valid_hnd, cfgC24_valid_hlt, cfgC24_valid_hall, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [cfgC24_fast, SplitCfg.bank_fast, SplitCfg.S_fast, SplitCfg.T_fast, K0_eq, E0_eq]; decide +kernel)

theorem cfgA24_avoids_H24A : ∀ q ∈ cfgA24.realAll, q ∉ H24_A :=
  StairSquareBChecks.LT48B.disj_of_maskL _ _ (by simp only [SplitCfg.realAll_fast, cfgA24_fast]; decide +kernel)

theorem cfgB24_avoids_H24B : ∀ q ∈ cfgB24.realAll, q ∉ H24_B :=
  StairSquareBChecks.LT48B.disj_of_maskL _ _ (by simp only [SplitCfg.realAll_fast, cfgB24_fast]; decide +kernel)

theorem cfgC24_avoids_H24C : ∀ q ∈ cfgC24.realAll, q ∉ H24_C :=
  StairSquareBChecks.LT48B.disj_of_maskL _ _ (by simp only [SplitCfg.realAll_fast, cfgC24_fast]; decide +kernel)

theorem cfgA24_Q1_c7_active : DI4LastCarry.Active cfgA24.Q1 :=
  DI4C7Fast.active_of_geometry cfgA24.Q1 (cfg_Q1_W cfgA24 cfgA24_valid).1 (cfg_nodups cfgA24 cfgA24_valid).2.2.1
    (by simp only [cfgA24_fast, SplitCfg.Q1_fast, DI4C7Fast.Geometry, DI4C7Fast.CoreData, DI4LastCarry.old, DI4LastCarry.tail, LowZero.addLowNCG, LowZero.addLowNC, SixCarryLoopAnchor.aip_flat]; decide +kernel)

theorem cfgA24_Q2_c7_active : DI4LastCarry.Active cfgA24.Q2 :=
  DI4C7Fast.active_of_geometry cfgA24.Q2 (cfg_Q2_W128 cfgA24 cfgA24_valid rfl).1 (cfg_nodups cfgA24 cfgA24_valid).2.2.2.1
    (by simp only [cfgA24_fast, SplitCfg.Q2_fast, DI4C7Fast.Geometry, DI4C7Fast.CoreData, DI4LastCarry.old, DI4LastCarry.tail, LowZero.addLowNCG, LowZero.addLowNC, SixCarryLoopAnchor.aip_flat]; decide +kernel)

theorem cfgA24_Q1_active : DI4Square.Active cfgA24.Q1 :=
  DI5DiagonalGeometry.active_of_W_core cfgA24.Q1 (cfg_Q1_W cfgA24 cfgA24_valid).1 (cfg_nodups cfgA24 cfgA24_valid).2.2.1
    (by simp only [cfgA24_fast, SplitCfg.Q1_fast, DI5DiagonalGeometry.CoreGeometry, DI4Square.diagB, DiagSq.dAddZ2, DiagSq.addHead1.eq_def, DiagSq.addHead0.eq_def, DiagSq.head1Post, PDSplitLeafSquare.mappedAdd_acc]; decide +kernel)
    (by simp only [cfgA24_fast, SplitCfg.Q1_fast, DI5DiagonalGeometry.CoreGeometry, DI4Square.diagB, DiagSq.dAddZ2, DiagSq.addHead1.eq_def, DiagSq.addHead0.eq_def, DiagSq.head1Post, PDSplitLeafSquare.mappedAdd_acc]; decide +kernel)

theorem cfgA24_Q2_active : DI4Square.Active cfgA24.Q2 :=
  DI5DiagonalGeometry.active_of_W_core cfgA24.Q2 (cfg_Q2_W128 cfgA24 cfgA24_valid rfl).1 (cfg_nodups cfgA24 cfgA24_valid).2.2.2.1
    (by simp only [cfgA24_fast, SplitCfg.Q2_fast, DI5DiagonalGeometry.CoreGeometry, DI4Square.diagB, DiagSq.dAddZ2, DiagSq.addHead1.eq_def, DiagSq.addHead0.eq_def, DiagSq.head1Post, PDSplitLeafSquare.mappedAdd_acc]; decide +kernel)
    (by simp only [cfgA24_fast, SplitCfg.Q2_fast, DI5DiagonalGeometry.CoreGeometry, DI4Square.diagB, DiagSq.dAddZ2, DiagSq.addHead1.eq_def, DiagSq.addHead0.eq_def, DiagSq.head1Post, PDSplitLeafSquare.mappedAdd_acc]; decide +kernel)

section ClearDelta
attribute [local irreducible] ECDSAAdd.run ECDSAAdd.wires ECDSAAdd.toffoliCount ECDSAAdd.measurementCount Challenge.gateSlots GatePhysical

theorem cfgA24_clear_delta :
    toffoliCount cfgA24.clear + 12 = toffoliCount cfgA24.clearRef ∧
    measurementCount cfgA24.clear = measurementCount cfgA24.clearRef := by
  have q1 := DI4Square.clearC_delta cfgA24.Q1 cfgA24_Q1_active
    (DI4Merge.active_of_W cfgA24.Q1 (cfg_Q1_W cfgA24 cfgA24_valid).1 (cfg_nodups cfgA24 cfgA24_valid).2.2.1) cfgA24_Q1_c7_active
  have q2 := DI4Square.clearC_delta cfgA24.Q2 cfgA24_Q2_active
    (DI4Merge.active_of_W cfgA24.Q2 (cfg_Q2_W128 cfgA24 cfgA24_valid rfl).1 (cfg_nodups cfgA24 cfgA24_valid).2.2.2.1) cfgA24_Q2_c7_active
  have cm := DI4Merge.safe_tc cfgA24.R8 (DI4Merge.active_of_W cfgA24.R8 (cfg_R8_W cfgA24 cfgA24_valid) (cfg_nodups cfgA24 cfgA24_valid).2.1)
  have cmm := (DI4Merge.safe_resources cfgA24.R8).2.2.1
  rw [DI4Merge.c8g_eq_c8z cfgA24.R8 (cfg_R8_W cfgA24 cfgA24_valid)] at cm cmm
  have m1 := DI4Square.clearC_measurements cfgA24.Q1
  have m2 := DI4Square.clearC_measurements cfgA24.Q2
  simp only [SplitCfg.clear, SplitCfg.clearRef, SplitCfg.leafQ2Clear, SplitCfg.leafQ2ClearRef,
    SplitCfg.leafQ5Clear, SplitCfg.leafQ5ClearRef, show cfgA24.n = 128 from rfl, if_true,
    toffoliCount_append, measurementCount_append]
  exact ⟨by omega, by omega⟩

theorem cfgB24_Q1_c7_active : DI4LastCarry.Active cfgB24.Q1 :=
  DI4C7Fast.active_of_geometry cfgB24.Q1 (cfg_Q1_W cfgB24 cfgB24_valid).1 (cfg_nodups cfgB24 cfgB24_valid).2.2.1
    (by simp only [cfgB24_fast, SplitCfg.Q1_fast, DI4C7Fast.Geometry, DI4C7Fast.CoreData, DI4LastCarry.old, DI4LastCarry.tail, LowZero.addLowNCG, LowZero.addLowNC, SixCarryLoopAnchor.aip_flat]; decide +kernel)

theorem cfgB24_Q2_c7_active : DI4LastCarry.Active cfgB24.Q2 :=
  DI4C7Fast.active_of_geometry cfgB24.Q2 (cfg_Q2_W128 cfgB24 cfgB24_valid rfl).1 (cfg_nodups cfgB24 cfgB24_valid).2.2.2.1
    (by simp only [cfgB24_fast, SplitCfg.Q2_fast, DI4C7Fast.Geometry, DI4C7Fast.CoreData, DI4LastCarry.old, DI4LastCarry.tail, LowZero.addLowNCG, LowZero.addLowNC, SixCarryLoopAnchor.aip_flat]; decide +kernel)

theorem cfgB24_Q1_active : DI4Square.Active cfgB24.Q1 :=
  DI5DiagonalGeometry.active_of_W_core cfgB24.Q1 (cfg_Q1_W cfgB24 cfgB24_valid).1 (cfg_nodups cfgB24 cfgB24_valid).2.2.1
    (by simp only [cfgB24_fast, SplitCfg.Q1_fast, DI5DiagonalGeometry.CoreGeometry, DI4Square.diagB, DiagSq.dAddZ2, DiagSq.addHead1.eq_def, DiagSq.addHead0.eq_def, DiagSq.head1Post, PDSplitLeafSquare.mappedAdd_acc]; decide +kernel)
    (by simp only [cfgB24_fast, SplitCfg.Q1_fast, DI5DiagonalGeometry.CoreGeometry, DI4Square.diagB, DiagSq.dAddZ2, DiagSq.addHead1.eq_def, DiagSq.addHead0.eq_def, DiagSq.head1Post, PDSplitLeafSquare.mappedAdd_acc]; decide +kernel)

theorem cfgB24_Q2_active : DI4Square.Active cfgB24.Q2 :=
  DI5DiagonalGeometry.active_of_W_core cfgB24.Q2 (cfg_Q2_W128 cfgB24 cfgB24_valid rfl).1 (cfg_nodups cfgB24 cfgB24_valid).2.2.2.1
    (by simp only [cfgB24_fast, SplitCfg.Q2_fast, DI5DiagonalGeometry.CoreGeometry, DI4Square.diagB, DiagSq.dAddZ2, DiagSq.addHead1.eq_def, DiagSq.addHead0.eq_def, DiagSq.head1Post, PDSplitLeafSquare.mappedAdd_acc]; decide +kernel)
    (by simp only [cfgB24_fast, SplitCfg.Q2_fast, DI5DiagonalGeometry.CoreGeometry, DI4Square.diagB, DiagSq.dAddZ2, DiagSq.addHead1.eq_def, DiagSq.addHead0.eq_def, DiagSq.head1Post, PDSplitLeafSquare.mappedAdd_acc]; decide +kernel)

theorem cfgB24_clear_delta :
    toffoliCount cfgB24.clear + 12 = toffoliCount cfgB24.clearRef ∧
    measurementCount cfgB24.clear = measurementCount cfgB24.clearRef := by
  have q1 := DI4Square.clearC_delta cfgB24.Q1 cfgB24_Q1_active
    (DI4Merge.active_of_W cfgB24.Q1 (cfg_Q1_W cfgB24 cfgB24_valid).1 (cfg_nodups cfgB24 cfgB24_valid).2.2.1) cfgB24_Q1_c7_active
  have q2 := DI4Square.clearC_delta cfgB24.Q2 cfgB24_Q2_active
    (DI4Merge.active_of_W cfgB24.Q2 (cfg_Q2_W128 cfgB24 cfgB24_valid rfl).1 (cfg_nodups cfgB24 cfgB24_valid).2.2.2.1) cfgB24_Q2_c7_active
  have cm := DI4Merge.safe_tc cfgB24.R8 (DI4Merge.active_of_W cfgB24.R8 (cfg_R8_W cfgB24 cfgB24_valid) (cfg_nodups cfgB24 cfgB24_valid).2.1)
  have cmm := (DI4Merge.safe_resources cfgB24.R8).2.2.1
  rw [DI4Merge.c8g_eq_c8z cfgB24.R8 (cfg_R8_W cfgB24 cfgB24_valid)] at cm cmm
  have m1 := DI4Square.clearC_measurements cfgB24.Q1
  have m2 := DI4Square.clearC_measurements cfgB24.Q2
  simp only [SplitCfg.clear, SplitCfg.clearRef, SplitCfg.leafQ2Clear, SplitCfg.leafQ2ClearRef,
    SplitCfg.leafQ5Clear, SplitCfg.leafQ5ClearRef, show cfgB24.n = 128 from rfl, if_true,
    toffoliCount_append, measurementCount_append]
  exact ⟨by omega, by omega⟩

theorem cfgC24_Q1_c7_active : DI4LastCarry.Active cfgC24.Q1 :=
  DI4C7Fast.active_of_geometry cfgC24.Q1 (cfg_Q1_W cfgC24 cfgC24_valid).1 (cfg_nodups cfgC24 cfgC24_valid).2.2.1
    (by simp only [cfgC24_fast, SplitCfg.Q1_fast, DI4C7Fast.Geometry, DI4C7Fast.CoreData, DI4LastCarry.old, DI4LastCarry.tail, LowZero.addLowNCG, LowZero.addLowNC, SixCarryLoopAnchor.aip_flat]; decide +kernel)

theorem cfgC24_Q5_c7_active : DI4LastCarry.Active cfgC24.Q5 :=
  DI4C7Fast.active_of_geometry cfgC24.Q5 (cfg_Q5_W129 cfgC24 cfgC24_valid rfl).1 (cfg_nodups cfgC24 cfgC24_valid).2.2.2.2
    (by simp only [cfgC24_fast, SplitCfg.Q5_fast, DI4C7Fast.Geometry, DI4C7Fast.CoreData, DI4LastCarry.old, DI4LastCarry.tail, LowZero.addLowNCG, LowZero.addLowNC, SixCarryLoopAnchor.aip_flat]; decide +kernel)

theorem cfgC24_Q1_active : DI4Square.Active cfgC24.Q1 :=
  DI5DiagonalGeometry.active_of_W_core cfgC24.Q1 (cfg_Q1_W cfgC24 cfgC24_valid).1 (cfg_nodups cfgC24 cfgC24_valid).2.2.1
    (by simp only [cfgC24_fast, SplitCfg.Q1_fast, DI5DiagonalGeometry.CoreGeometry, DI4Square.diagB, DiagSq.dAddZ2, DiagSq.addHead1.eq_def, DiagSq.addHead0.eq_def, DiagSq.head1Post, PDSplitLeafSquare.mappedAdd_acc]; decide +kernel)
    (by simp only [cfgC24_fast, SplitCfg.Q1_fast, DI5DiagonalGeometry.CoreGeometry, DI4Square.diagB, DiagSq.dAddZ2, DiagSq.addHead1.eq_def, DiagSq.addHead0.eq_def, DiagSq.head1Post, PDSplitLeafSquare.mappedAdd_acc]; decide +kernel)

theorem cfgC24_Q5_active : DI4Square.Active cfgC24.Q5 :=
  DI5DiagonalGeometry.active_of_W_core cfgC24.Q5 (cfg_Q5_W129 cfgC24 cfgC24_valid rfl).1 (cfg_nodups cfgC24 cfgC24_valid).2.2.2.2
    (by simp only [cfgC24_fast, SplitCfg.Q5_fast, DI5DiagonalGeometry.CoreGeometry, DI4Square.diagB, DiagSq.dAddZ2, DiagSq.addHead1.eq_def, DiagSq.addHead0.eq_def, DiagSq.head1Post, PDSplitLeafSquare.mappedAdd_acc]; decide +kernel)
    (by simp only [cfgC24_fast, SplitCfg.Q5_fast, DI5DiagonalGeometry.CoreGeometry, DI4Square.diagB, DiagSq.dAddZ2, DiagSq.addHead1.eq_def, DiagSq.addHead0.eq_def, DiagSq.head1Post, PDSplitLeafSquare.mappedAdd_acc]; decide +kernel)

theorem cfgC24_clear_delta :
    toffoliCount cfgC24.clear + 12 = toffoliCount cfgC24.clearRef ∧
    measurementCount cfgC24.clear = measurementCount cfgC24.clearRef := by
  have q1 := DI4Square.clearC_delta cfgC24.Q1 cfgC24_Q1_active
    (DI4Merge.active_of_W cfgC24.Q1 (cfg_Q1_W cfgC24 cfgC24_valid).1 (cfg_nodups cfgC24 cfgC24_valid).2.2.1) cfgC24_Q1_c7_active
  have q5 := DI4Square.clearC_delta cfgC24.Q5 cfgC24_Q5_active
    (DI4Merge.active_of_W cfgC24.Q5 (cfg_Q5_W129 cfgC24 cfgC24_valid rfl).1 (cfg_nodups cfgC24 cfgC24_valid).2.2.2.2) cfgC24_Q5_c7_active
  have cm := DI4Merge.safe_tc cfgC24.R8 (DI4Merge.active_of_W cfgC24.R8 (cfg_R8_W cfgC24 cfgC24_valid) (cfg_nodups cfgC24 cfgC24_valid).2.1)
  have cmm := (DI4Merge.safe_resources cfgC24.R8).2.2.1
  rw [DI4Merge.c8g_eq_c8z cfgC24.R8 (cfg_R8_W cfgC24 cfgC24_valid)] at cm cmm
  have m1 := DI4Square.clearC_measurements cfgC24.Q1
  have m5 := DI4Square.clearC_measurements cfgC24.Q5
  simp only [SplitCfg.clear, SplitCfg.clearRef, SplitCfg.leafQ2Clear, SplitCfg.leafQ2ClearRef,
    SplitCfg.leafQ5Clear, SplitCfg.leafQ5ClearRef, show cfgC24.n = 129 from rfl,
    show (129 : Nat) ≠ 128 from by decide, if_false,
    toffoliCount_append, measurementCount_append]
  exact ⟨by omega, by omega⟩

end ClearDelta

/-! ### Split geometry receipts for `cfgA24`, `cfgB24`, `cfgC24` and `cfgC24_zeros` -/

private theorem cfgA24_geom_hS :
    118 + (ParkCopy10.hosts10 E0 (ControlLoan1589BFFold.eU K0)).length = cfgA24.n ∧
    cfgA24.src.length = cfgA24.n ∧ (ParkCopy10.hosts10 E0 (ControlLoan1589BFFold.eU K0)).Nodup ∧
    (∀ h ∈ ParkCopy10.hosts10 E0 (ControlLoan1589BFFold.eU K0), h ∈ E0 ∨ h = ControlLoan1589BFFold.eU K0) ∧
    (∀ h ∈ ParkCopy10.hosts10 E0 (ControlLoan1589BFFold.eU K0), h ≠ 4834 ∧ h ≠ 5093 ∧ h ≠ 4875 ∧ h ≠ 5478) ∧
    G0 ∉ ParkCopy10.hosts10 E0 (ControlLoan1589BFFold.eU K0) ∧
    (G0 ∉ cfgA24.bank ∧ G0 ∉ cfgA24.dst ∧ G0 ∉ cfgA24.liveT ∧ G0 ∉ cfgA24.cleanScratch ∧ G0 ∉ K0.core.out) ∧
    LowZero18Square.cacheWire K0 cfgA24.dst = cfgA24.dst.headD 0 ∧
    (E0.getD 130 0 ∉ cfgA24.dst ∧ E0.getD 130 0 ∉ cfgA24.liveT ∧ E0.getD 131 0 ∉ cfgA24.dst ∧ E0.getD 131 0 ∉ cfgA24.liveT ∧
      ControlLoan1589BFFold.eU K0 ∉ cfgA24.dst ∧ ControlLoan1589BFFold.eU K0 ∉ cfgA24.liveT) ∧
    (cfgA24.T5.getD 0 0 = E0.getD 231 0 ∧ cfgA24.T5.getD 66 0 = E0.getD 298 0 ∧ cfgA24.T5.getD 67 0 = E0.getD 299 0) := by
  simp only [cfgA24_fast, SplitCfg.bank_fast, SplitCfg.S_fast, SplitCfg.T_fast, SplitCfg.liveT_fast,
    SplitCfg.cleanScratch_fast, K0_eq, E0_eq, G0_eq]; decide +kernel

private theorem cfgA24_geom_hnd : (G0 :: cfgA24.src ++ cfgA24.bank).Nodup :=
  PeakNodup.nodup_of_mask _ (by simp only [cfgA24_fast, SplitCfg.bank_fast, K0_eq, G0_eq]; decide +kernel)

private theorem cfgA24_geom :
    118 + (ParkCopy10.hosts10 E0 (ControlLoan1589BFFold.eU K0)).length = cfgA24.n ∧
    cfgA24.src.length = cfgA24.n ∧
    (ParkCopy10.hosts10 E0 (ControlLoan1589BFFold.eU K0)).Nodup ∧
    (∀ h ∈ ParkCopy10.hosts10 E0 (ControlLoan1589BFFold.eU K0), h ∈ E0 ∨ h = ControlLoan1589BFFold.eU K0) ∧
    (∀ h ∈ ParkCopy10.hosts10 E0 (ControlLoan1589BFFold.eU K0), h ∉ cfgA24.bank ∧ h ∉ cfgA24.src ∧ h ∉ cfgA24.dst ∧
      h ∉ K0.core.out ∧ h ≠ 4834 ∧ h ≠ 5093 ∧ h ≠ 4875 ∧ h ≠ 5478) ∧
    G0 ∉ ParkCopy10.hosts10 E0 (ControlLoan1589BFFold.eU K0) ∧
    (G0 :: cfgA24.src ++ cfgA24.bank).Nodup ∧
    (∀ q ∈ E0, q ∉ cfgA24.bank) ∧
    (∀ q ∈ cfgA24.workT, q ∈ K0.core.work) ∧
    (∀ q ∈ cfgA24.liveT, (q ∈ E0 ∨ q ∈ cfgA24.workT) ∧ q ∉ cfgA24.bank ∧ q ∉ cfgA24.src ∧ q ∉ K0.core.out) ∧
    (∀ q ∈ cfgA24.cleanScratch, (q ∈ K0.foldPad ∨ q ∈ K0.core.work) ∧ q ∉ cfgA24.bank ∧ q ∉ cfgA24.src ∧
      q ∉ K0.core.out ∧ q ∉ ParkCopy10.hosts10 E0 (ControlLoan1589BFFold.eU K0)) ∧
    (∀ q ∈ cfgA24.dst, q ∉ cfgA24.bank ∧ q ∉ cfgA24.src ∧ q ∉ K0.core.out) ∧
    (∀ q ∈ cfgA24.bank, q ∉ K0.core.out) ∧
    (∀ q ∈ cfgA24.src, q ∉ K0.core.out) ∧
    (G0 ∉ cfgA24.bank ∧ G0 ∉ cfgA24.dst ∧ G0 ∉ cfgA24.liveT ∧ G0 ∉ cfgA24.cleanScratch ∧ G0 ∉ K0.core.out) ∧
    LowZero18Square.cacheWire K0 cfgA24.dst = cfgA24.dst.headD 0 ∧
    (E0.getD 130 0 ∉ cfgA24.dst ∧ E0.getD 130 0 ∉ cfgA24.liveT ∧ E0.getD 131 0 ∉ cfgA24.dst ∧ E0.getD 131 0 ∉ cfgA24.liveT ∧
      ControlLoan1589BFFold.eU K0 ∉ cfgA24.dst ∧ ControlLoan1589BFFold.eU K0 ∉ cfgA24.liveT) ∧
    (cfgA24.T5.getD 0 0 = E0.getD 231 0 ∧ cfgA24.T5.getD 66 0 = E0.getD 298 0 ∧ cfgA24.T5.getD 67 0 = E0.getD 299 0) := by
  have hS := cfgA24_geom_hS
  have hPB : ∀ q ∈ ParkCopy10.hosts10 E0 (ControlLoan1589BFFold.eU K0), q ∉ cfgA24.bank :=
    StairSquareBChecks.LT48B.disj_of_maskL _ _ (by simp only [cfgA24_fast, SplitCfg.bank_fast, K0_eq, E0_eq]; decide +kernel)
  have hPS : ∀ q ∈ ParkCopy10.hosts10 E0 (ControlLoan1589BFFold.eU K0), q ∉ cfgA24.src :=
    StairSquareBChecks.LT48B.disj_of_maskL _ _ (by simp only [cfgA24_fast, K0_eq, E0_eq]; decide +kernel)
  have hPD : ∀ q ∈ ParkCopy10.hosts10 E0 (ControlLoan1589BFFold.eU K0), q ∉ cfgA24.dst :=
    StairSquareBChecks.LT48B.disj_of_maskL _ _ (by simp only [cfgA24_fast, K0_eq, E0_eq]; decide +kernel)
  have hPO : ∀ q ∈ ParkCopy10.hosts10 E0 (ControlLoan1589BFFold.eU K0), q ∉ K0.core.out :=
    StairSquareBChecks.LT48B.disj_of_maskL _ _ (by simp only [K0_eq, E0_eq]; decide +kernel)
  have hEB : ∀ q ∈ E0, q ∉ cfgA24.bank :=
    StairSquareBChecks.LT48B.disj_of_maskL _ _ (by simp only [cfgA24_fast, SplitCfg.bank_fast, E0_eq]; decide +kernel)
  have hWW : ∀ q ∈ cfgA24.workT, q ∈ K0.core.work :=
    StairSquareBChecks.LT48B.sub_of_maskL _ _ (by simp only [cfgA24_fast, K0_eq]; decide +kernel)
  have hLU : ∀ q ∈ cfgA24.liveT, q ∈ E0 ∨ q ∈ cfgA24.workT :=
    mask_union_mem _ _ _ (by simp only [cfgA24_fast, SplitCfg.liveT_fast, E0_eq]; decide +kernel)
  have hLB : ∀ q ∈ cfgA24.liveT, q ∉ cfgA24.bank :=
    StairSquareBChecks.LT48B.disj_of_maskL _ _ (by simp only [cfgA24_fast, SplitCfg.liveT_fast, SplitCfg.bank_fast]; decide +kernel)
  have hLS : ∀ q ∈ cfgA24.liveT, q ∉ cfgA24.src :=
    StairSquareBChecks.LT48B.disj_of_maskL _ _ (by simp only [cfgA24_fast, SplitCfg.liveT_fast]; decide +kernel)
  have hLO : ∀ q ∈ cfgA24.liveT, q ∉ K0.core.out :=
    StairSquareBChecks.LT48B.disj_of_maskL _ _ (by simp only [cfgA24_fast, SplitCfg.liveT_fast, K0_eq]; decide +kernel)
  have hSU : ∀ q ∈ cfgA24.cleanScratch, q ∈ K0.foldPad ∨ q ∈ K0.core.work :=
    mask_union_mem _ _ _ (by simp only [cfgA24_fast, SplitCfg.cleanScratch_fast, K0_eq]; decide +kernel)
  have hSB : ∀ q ∈ cfgA24.cleanScratch, q ∉ cfgA24.bank :=
    StairSquareBChecks.LT48B.disj_of_maskL _ _ (by simp only [cfgA24_fast, SplitCfg.cleanScratch_fast, SplitCfg.bank_fast]; decide +kernel)
  have hSS : ∀ q ∈ cfgA24.cleanScratch, q ∉ cfgA24.src :=
    StairSquareBChecks.LT48B.disj_of_maskL _ _ (by simp only [cfgA24_fast, SplitCfg.cleanScratch_fast]; decide +kernel)
  have hSO : ∀ q ∈ cfgA24.cleanScratch, q ∉ K0.core.out :=
    StairSquareBChecks.LT48B.disj_of_maskL _ _ (by simp only [cfgA24_fast, SplitCfg.cleanScratch_fast, K0_eq]; decide +kernel)
  have hSP : ∀ q ∈ cfgA24.cleanScratch, q ∉ ParkCopy10.hosts10 E0 (ControlLoan1589BFFold.eU K0) :=
    StairSquareBChecks.LT48B.disj_of_maskL _ _ (by simp only [cfgA24_fast, SplitCfg.cleanScratch_fast, K0_eq, E0_eq]; decide +kernel)
  have hDB : ∀ q ∈ cfgA24.dst, q ∉ cfgA24.bank :=
    StairSquareBChecks.LT48B.disj_of_maskL _ _ (by simp only [cfgA24_fast, SplitCfg.bank_fast]; decide +kernel)
  have hDS : ∀ q ∈ cfgA24.dst, q ∉ cfgA24.src :=
    StairSquareBChecks.LT48B.disj_of_maskL _ _ (by simp only [cfgA24_fast]; decide +kernel)
  have hDO : ∀ q ∈ cfgA24.dst, q ∉ K0.core.out :=
    StairSquareBChecks.LT48B.disj_of_maskL _ _ (by simp only [cfgA24_fast, K0_eq]; decide +kernel)
  have hBO : ∀ q ∈ cfgA24.bank, q ∉ K0.core.out :=
    StairSquareBChecks.LT48B.disj_of_maskL _ _ (by simp only [cfgA24_fast, SplitCfg.bank_fast, K0_eq]; decide +kernel)
  have hSrO : ∀ q ∈ cfgA24.src, q ∉ K0.core.out :=
    StairSquareBChecks.LT48B.disj_of_maskL _ _ (by simp only [cfgA24_fast, K0_eq]; decide +kernel)
  exact ⟨hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1,
    fun h hh => ⟨hPB h hh, hPS h hh, hPD h hh, hPO h hh, hS.2.2.2.2.1 h hh⟩,
    hS.2.2.2.2.2.1, cfgA24_geom_hnd, hEB, hWW,
    fun q hq => ⟨hLU q hq, hLB q hq, hLS q hq, hLO q hq⟩,
    fun q hq => ⟨hSU q hq, hSB q hq, hSS q hq, hSO q hq, hSP q hq⟩,
    fun q hq => ⟨hDB q hq, hDS q hq, hDO q hq⟩, hBO, hSrO,
    hS.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.2⟩

private theorem cfgB24_geom_hS :
    119 + (ParkCopy.hosts E0).length = cfgB24.n ∧
    cfgB24.src.length = cfgB24.n ∧ (ParkCopy.hosts E0).Nodup ∧
    (∀ h ∈ ParkCopy.hosts E0, h ∈ E0 ∨ h = ControlLoan1589BFFold.eU K0) ∧
    (∀ h ∈ ParkCopy.hosts E0, h ≠ 4834 ∧ h ≠ 5093 ∧ h ≠ 4875 ∧ h ≠ 5478) ∧
    G0 ∉ ParkCopy.hosts E0 ∧
    (G0 ∉ cfgB24.bank ∧ G0 ∉ cfgB24.dst ∧ G0 ∉ cfgB24.liveT ∧ G0 ∉ cfgB24.cleanScratch ∧ G0 ∉ K0.core.out) ∧
    LowZero18Square.cacheWire K0 cfgB24.dst = cfgB24.dst.headD 0 ∧
    (E0.getD 130 0 ∉ cfgB24.dst ∧ E0.getD 130 0 ∉ cfgB24.liveT ∧ E0.getD 131 0 ∉ cfgB24.dst ∧ E0.getD 131 0 ∉ cfgB24.liveT ∧
      ControlLoan1589BFFold.eU K0 ∉ cfgB24.dst ∧ ControlLoan1589BFFold.eU K0 ∉ cfgB24.liveT ∧
      ControlLoan1589BFFold.eU K0 ∉ ParkCopy.hosts E0) ∧
    (cfgB24.T5.getD 0 0 = E0.getD 231 0 ∧ cfgB24.T5.getD 66 0 = E0.getD 298 0 ∧ cfgB24.T5.getD 67 0 = E0.getD 299 0) := by
  simp only [cfgB24_fast, SplitCfg.bank_fast, SplitCfg.S_fast, SplitCfg.T_fast, SplitCfg.liveT_fast,
    SplitCfg.cleanScratch_fast, K0_eq, E0_eq, G0_eq]; decide +kernel

private theorem cfgB24_geom_hnd : (G0 :: cfgB24.src ++ cfgB24.bank).Nodup :=
  PeakNodup.nodup_of_mask _ (by simp only [cfgB24_fast, SplitCfg.bank_fast, K0_eq, G0_eq]; decide +kernel)

private theorem cfgB24_geom :
    119 + (ParkCopy.hosts E0).length = cfgB24.n ∧
    cfgB24.src.length = cfgB24.n ∧
    (ParkCopy.hosts E0).Nodup ∧
    (∀ h ∈ ParkCopy.hosts E0, h ∈ E0 ∨ h = ControlLoan1589BFFold.eU K0) ∧
    (∀ h ∈ ParkCopy.hosts E0, h ∉ cfgB24.bank ∧ h ∉ cfgB24.src ∧ h ∉ cfgB24.dst ∧
      h ∉ K0.core.out ∧ h ≠ 4834 ∧ h ≠ 5093 ∧ h ≠ 4875 ∧ h ≠ 5478) ∧
    G0 ∉ ParkCopy.hosts E0 ∧
    (G0 :: cfgB24.src ++ cfgB24.bank).Nodup ∧
    (∀ q ∈ E0, q ∉ cfgB24.bank) ∧
    (∀ q ∈ cfgB24.workT, q ∈ K0.core.work ∨ q = D0) ∧
    (∀ q ∈ cfgB24.liveT, (q ∈ E0 ∨ q ∈ cfgB24.workT) ∧ q ∉ cfgB24.bank ∧ q ∉ cfgB24.src ∧ q ∉ K0.core.out) ∧
    (∀ q ∈ cfgB24.cleanScratch, (q ∈ K0.foldPad ∨ q ∈ K0.core.work) ∧ q ∉ cfgB24.bank ∧ q ∉ cfgB24.src ∧
      q ∉ K0.core.out ∧ q ∉ ParkCopy.hosts E0) ∧
    (∀ q ∈ cfgB24.dst, q ∉ cfgB24.bank ∧ q ∉ cfgB24.src ∧ q ∉ K0.core.out) ∧
    (∀ q ∈ cfgB24.bank, q ∉ K0.core.out) ∧
    (∀ q ∈ cfgB24.src, q ∉ K0.core.out) ∧
    (G0 ∉ cfgB24.bank ∧ G0 ∉ cfgB24.dst ∧ G0 ∉ cfgB24.liveT ∧ G0 ∉ cfgB24.cleanScratch ∧ G0 ∉ K0.core.out) ∧
    LowZero18Square.cacheWire K0 cfgB24.dst = cfgB24.dst.headD 0 ∧
    (E0.getD 130 0 ∉ cfgB24.dst ∧ E0.getD 130 0 ∉ cfgB24.liveT ∧ E0.getD 131 0 ∉ cfgB24.dst ∧ E0.getD 131 0 ∉ cfgB24.liveT ∧
      ControlLoan1589BFFold.eU K0 ∉ cfgB24.dst ∧ ControlLoan1589BFFold.eU K0 ∉ cfgB24.liveT ∧
      ControlLoan1589BFFold.eU K0 ∉ ParkCopy.hosts E0) ∧
    (cfgB24.T5.getD 0 0 = E0.getD 231 0 ∧ cfgB24.T5.getD 66 0 = E0.getD 298 0 ∧ cfgB24.T5.getD 67 0 = E0.getD 299 0) := by
  have hS := cfgB24_geom_hS
  have hPB : ∀ q ∈ ParkCopy.hosts E0, q ∉ cfgB24.bank :=
    StairSquareBChecks.LT48B.disj_of_maskL _ _ (by simp only [cfgB24_fast, SplitCfg.bank_fast, E0_eq]; decide +kernel)
  have hPS : ∀ q ∈ ParkCopy.hosts E0, q ∉ cfgB24.src :=
    StairSquareBChecks.LT48B.disj_of_maskL _ _ (by simp only [cfgB24_fast, E0_eq]; decide +kernel)
  have hPD : ∀ q ∈ ParkCopy.hosts E0, q ∉ cfgB24.dst :=
    StairSquareBChecks.LT48B.disj_of_maskL _ _ (by simp only [cfgB24_fast, E0_eq]; decide +kernel)
  have hPO : ∀ q ∈ ParkCopy.hosts E0, q ∉ K0.core.out :=
    StairSquareBChecks.LT48B.disj_of_maskL _ _ (by simp only [K0_eq, E0_eq]; decide +kernel)
  have hEB : ∀ q ∈ E0, q ∉ cfgB24.bank :=
    StairSquareBChecks.LT48B.disj_of_maskL _ _ (by simp only [cfgB24_fast, SplitCfg.bank_fast, E0_eq]; decide +kernel)
  have hWW : ∀ q ∈ cfgB24.workT, q ∈ K0.core.work ∨ q = D0 := fun q hq => by
    have h := mask_union_mem cfgB24.workT K0.core.work [D0]
      (by simp only [cfgB24_fast, K0_eq, D0_eq]; decide +kernel) q hq
    exact h.elim Or.inl (fun hm => Or.inr (List.mem_singleton.mp hm))
  have hLU : ∀ q ∈ cfgB24.liveT, q ∈ E0 ∨ q ∈ cfgB24.workT :=
    mask_union_mem _ _ _ (by simp only [cfgB24_fast, SplitCfg.liveT_fast, E0_eq]; decide +kernel)
  have hLB : ∀ q ∈ cfgB24.liveT, q ∉ cfgB24.bank :=
    StairSquareBChecks.LT48B.disj_of_maskL _ _ (by simp only [cfgB24_fast, SplitCfg.liveT_fast, SplitCfg.bank_fast]; decide +kernel)
  have hLS : ∀ q ∈ cfgB24.liveT, q ∉ cfgB24.src :=
    StairSquareBChecks.LT48B.disj_of_maskL _ _ (by simp only [cfgB24_fast, SplitCfg.liveT_fast]; decide +kernel)
  have hLO : ∀ q ∈ cfgB24.liveT, q ∉ K0.core.out :=
    StairSquareBChecks.LT48B.disj_of_maskL _ _ (by simp only [cfgB24_fast, SplitCfg.liveT_fast, K0_eq]; decide +kernel)
  have hSU : ∀ q ∈ cfgB24.cleanScratch, q ∈ K0.foldPad ∨ q ∈ K0.core.work :=
    mask_union_mem _ _ _ (by simp only [cfgB24_fast, SplitCfg.cleanScratch_fast, K0_eq]; decide +kernel)
  have hSB : ∀ q ∈ cfgB24.cleanScratch, q ∉ cfgB24.bank :=
    StairSquareBChecks.LT48B.disj_of_maskL _ _ (by simp only [cfgB24_fast, SplitCfg.cleanScratch_fast, SplitCfg.bank_fast]; decide +kernel)
  have hSS : ∀ q ∈ cfgB24.cleanScratch, q ∉ cfgB24.src :=
    StairSquareBChecks.LT48B.disj_of_maskL _ _ (by simp only [cfgB24_fast, SplitCfg.cleanScratch_fast]; decide +kernel)
  have hSO : ∀ q ∈ cfgB24.cleanScratch, q ∉ K0.core.out :=
    StairSquareBChecks.LT48B.disj_of_maskL _ _ (by simp only [cfgB24_fast, SplitCfg.cleanScratch_fast, K0_eq]; decide +kernel)
  have hSP : ∀ q ∈ cfgB24.cleanScratch, q ∉ ParkCopy.hosts E0 :=
    StairSquareBChecks.LT48B.disj_of_maskL _ _ (by simp only [cfgB24_fast, SplitCfg.cleanScratch_fast, E0_eq]; decide +kernel)
  have hDB : ∀ q ∈ cfgB24.dst, q ∉ cfgB24.bank :=
    StairSquareBChecks.LT48B.disj_of_maskL _ _ (by simp only [cfgB24_fast, SplitCfg.bank_fast]; decide +kernel)
  have hDS : ∀ q ∈ cfgB24.dst, q ∉ cfgB24.src :=
    StairSquareBChecks.LT48B.disj_of_maskL _ _ (by simp only [cfgB24_fast]; decide +kernel)
  have hDO : ∀ q ∈ cfgB24.dst, q ∉ K0.core.out :=
    StairSquareBChecks.LT48B.disj_of_maskL _ _ (by simp only [cfgB24_fast, K0_eq]; decide +kernel)
  have hBO : ∀ q ∈ cfgB24.bank, q ∉ K0.core.out :=
    StairSquareBChecks.LT48B.disj_of_maskL _ _ (by simp only [cfgB24_fast, SplitCfg.bank_fast, K0_eq]; decide +kernel)
  have hSrO : ∀ q ∈ cfgB24.src, q ∉ K0.core.out :=
    StairSquareBChecks.LT48B.disj_of_maskL _ _ (by simp only [cfgB24_fast, K0_eq]; decide +kernel)
  exact ⟨hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1,
    fun h hh => ⟨hPB h hh, hPS h hh, hPD h hh, hPO h hh, hS.2.2.2.2.1 h hh⟩,
    hS.2.2.2.2.2.1, cfgB24_geom_hnd, hEB, hWW,
    fun q hq => ⟨hLU q hq, hLB q hq, hLS q hq, hLO q hq⟩,
    fun q hq => ⟨hSU q hq, hSB q hq, hSS q hq, hSO q hq, hSP q hq⟩,
    fun q hq => ⟨hDB q hq, hDS q hq, hDO q hq⟩, hBO, hSrO,
    hS.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.2⟩

private theorem cfgC24_geom_hS :
    124 + (ParkCopyS.hostsS E0).length = cfgC24.n ∧
    cfgC24.src.length = cfgC24.n ∧ (ParkCopyS.hostsS E0).Nodup ∧
    (∀ h ∈ ParkCopyS.hostsS E0, h ∈ E0 ∨ h = ControlLoan1589BFFold.eU K0) ∧
    (∀ h ∈ ParkCopyS.hostsS E0, h ≠ 4834 ∧ h ≠ 5093 ∧ h ≠ 4875 ∧ h ≠ 5478) ∧
    G0 ∉ ParkCopyS.hostsS E0 ∧
    (G0 ∉ cfgC24.bank ∧ G0 ∉ cfgC24.dst ∧ G0 ∉ cfgC24.liveT ∧ G0 ∉ cfgC24.cleanScratch ∧ G0 ∉ K0.core.out) ∧
    LowZero18Square.cacheWire K0 cfgC24.dst = cfgC24.dst.headD 0 ∧
    ControlLoan1589BFFold.eU K0 ∉ ParkCopyS.hostsS E0 := by
  simp only [cfgC24_fast, SplitCfg.bank_fast, SplitCfg.S_fast, SplitCfg.T_fast, SplitCfg.liveT_fast,
    SplitCfg.cleanScratch_fast, K0_eq, E0_eq, G0_eq]; decide +kernel

private theorem cfgC24_geom_hnd : (G0 :: cfgC24.src ++ cfgC24.bank).Nodup :=
  PeakNodup.nodup_of_mask _ (by simp only [cfgC24_fast, SplitCfg.bank_fast, K0_eq, G0_eq]; decide +kernel)

private theorem cfgC24_geom :
    124 + (ParkCopyS.hostsS E0).length = cfgC24.n ∧
    cfgC24.src.length = cfgC24.n ∧
    (ParkCopyS.hostsS E0).Nodup ∧
    (∀ h ∈ ParkCopyS.hostsS E0, h ∈ E0 ∨ h = ControlLoan1589BFFold.eU K0) ∧
    (∀ h ∈ ParkCopyS.hostsS E0, h ∉ cfgC24.bank ∧ h ∉ cfgC24.src ∧ h ∉ cfgC24.dst ∧
      h ∉ K0.core.out ∧ h ≠ 4834 ∧ h ≠ 5093 ∧ h ≠ 4875 ∧ h ≠ 5478) ∧
    G0 ∉ ParkCopyS.hostsS E0 ∧
    (G0 :: cfgC24.src ++ cfgC24.bank).Nodup ∧
    (∀ q ∈ E0, q ∉ cfgC24.bank) ∧
    (∀ q ∈ cfgC24.workT, q ∈ K0.core.work) ∧
    (∀ q ∈ cfgC24.liveT, (q ∈ E0 ∨ q ∈ cfgC24.workT) ∧ q ∉ cfgC24.bank ∧ q ∉ cfgC24.src ∧ q ∉ K0.core.out) ∧
    (∀ q ∈ cfgC24.cleanScratch, (q ∈ K0.foldPad ∨ q ∈ K0.core.work) ∧ q ∉ cfgC24.bank ∧ q ∉ cfgC24.src ∧
      q ∉ K0.core.out ∧ q ∉ ParkCopyS.hostsS E0) ∧
    (∀ q ∈ cfgC24.dst, q ∉ cfgC24.bank ∧ q ∉ cfgC24.src ∧ q ∉ K0.core.out) ∧
    (∀ q ∈ cfgC24.bank, q ∉ K0.core.out) ∧
    (∀ q ∈ cfgC24.src, q ∉ K0.core.out) ∧
    (G0 ∉ cfgC24.bank ∧ G0 ∉ cfgC24.dst ∧ G0 ∉ cfgC24.liveT ∧ G0 ∉ cfgC24.cleanScratch ∧ G0 ∉ K0.core.out) ∧
    LowZero18Square.cacheWire K0 cfgC24.dst = cfgC24.dst.headD 0 ∧
    ControlLoan1589BFFold.eU K0 ∉ ParkCopyS.hostsS E0 := by
  have hS := cfgC24_geom_hS
  have hPB : ∀ q ∈ ParkCopyS.hostsS E0, q ∉ cfgC24.bank :=
    StairSquareBChecks.LT48B.disj_of_maskL _ _ (by simp only [cfgC24_fast, SplitCfg.bank_fast, E0_eq]; decide +kernel)
  have hPS : ∀ q ∈ ParkCopyS.hostsS E0, q ∉ cfgC24.src :=
    StairSquareBChecks.LT48B.disj_of_maskL _ _ (by simp only [cfgC24_fast, E0_eq]; decide +kernel)
  have hPD : ∀ q ∈ ParkCopyS.hostsS E0, q ∉ cfgC24.dst :=
    StairSquareBChecks.LT48B.disj_of_maskL _ _ (by simp only [cfgC24_fast, E0_eq]; decide +kernel)
  have hPO : ∀ q ∈ ParkCopyS.hostsS E0, q ∉ K0.core.out :=
    StairSquareBChecks.LT48B.disj_of_maskL _ _ (by simp only [K0_eq, E0_eq]; decide +kernel)
  have hEB : ∀ q ∈ E0, q ∉ cfgC24.bank :=
    StairSquareBChecks.LT48B.disj_of_maskL _ _ (by simp only [cfgC24_fast, SplitCfg.bank_fast, E0_eq]; decide +kernel)
  have hWW : ∀ q ∈ cfgC24.workT, q ∈ K0.core.work :=
    StairSquareBChecks.LT48B.sub_of_maskL _ _ (by simp only [cfgC24_fast, K0_eq]; decide +kernel)
  have hLU : ∀ q ∈ cfgC24.liveT, q ∈ E0 ∨ q ∈ cfgC24.workT :=
    mask_union_mem _ _ _ (by simp only [cfgC24_fast, SplitCfg.liveT_fast, E0_eq]; decide +kernel)
  have hLB : ∀ q ∈ cfgC24.liveT, q ∉ cfgC24.bank :=
    StairSquareBChecks.LT48B.disj_of_maskL _ _ (by simp only [cfgC24_fast, SplitCfg.liveT_fast, SplitCfg.bank_fast]; decide +kernel)
  have hLS : ∀ q ∈ cfgC24.liveT, q ∉ cfgC24.src :=
    StairSquareBChecks.LT48B.disj_of_maskL _ _ (by simp only [cfgC24_fast, SplitCfg.liveT_fast]; decide +kernel)
  have hLO : ∀ q ∈ cfgC24.liveT, q ∉ K0.core.out :=
    StairSquareBChecks.LT48B.disj_of_maskL _ _ (by simp only [cfgC24_fast, SplitCfg.liveT_fast, K0_eq]; decide +kernel)
  have hSU : ∀ q ∈ cfgC24.cleanScratch, q ∈ K0.foldPad ∨ q ∈ K0.core.work :=
    mask_union_mem _ _ _ (by simp only [cfgC24_fast, SplitCfg.cleanScratch_fast, K0_eq]; decide +kernel)
  have hSB : ∀ q ∈ cfgC24.cleanScratch, q ∉ cfgC24.bank :=
    StairSquareBChecks.LT48B.disj_of_maskL _ _ (by simp only [cfgC24_fast, SplitCfg.cleanScratch_fast, SplitCfg.bank_fast]; decide +kernel)
  have hSS : ∀ q ∈ cfgC24.cleanScratch, q ∉ cfgC24.src :=
    StairSquareBChecks.LT48B.disj_of_maskL _ _ (by simp only [cfgC24_fast, SplitCfg.cleanScratch_fast]; decide +kernel)
  have hSO : ∀ q ∈ cfgC24.cleanScratch, q ∉ K0.core.out :=
    StairSquareBChecks.LT48B.disj_of_maskL _ _ (by simp only [cfgC24_fast, SplitCfg.cleanScratch_fast, K0_eq]; decide +kernel)
  have hSP : ∀ q ∈ cfgC24.cleanScratch, q ∉ ParkCopyS.hostsS E0 :=
    StairSquareBChecks.LT48B.disj_of_maskL _ _ (by simp only [cfgC24_fast, SplitCfg.cleanScratch_fast, E0_eq]; decide +kernel)
  have hDB : ∀ q ∈ cfgC24.dst, q ∉ cfgC24.bank :=
    StairSquareBChecks.LT48B.disj_of_maskL _ _ (by simp only [cfgC24_fast, SplitCfg.bank_fast]; decide +kernel)
  have hDS : ∀ q ∈ cfgC24.dst, q ∉ cfgC24.src :=
    StairSquareBChecks.LT48B.disj_of_maskL _ _ (by simp only [cfgC24_fast]; decide +kernel)
  have hDO : ∀ q ∈ cfgC24.dst, q ∉ K0.core.out :=
    StairSquareBChecks.LT48B.disj_of_maskL _ _ (by simp only [cfgC24_fast, K0_eq]; decide +kernel)
  have hBO : ∀ q ∈ cfgC24.bank, q ∉ K0.core.out :=
    StairSquareBChecks.LT48B.disj_of_maskL _ _ (by simp only [cfgC24_fast, SplitCfg.bank_fast, K0_eq]; decide +kernel)
  have hSrO : ∀ q ∈ cfgC24.src, q ∉ K0.core.out :=
    StairSquareBChecks.LT48B.disj_of_maskL _ _ (by simp only [cfgC24_fast, K0_eq]; decide +kernel)
  exact ⟨hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1,
    fun h hh => ⟨hPB h hh, hPS h hh, hPD h hh, hPO h hh, hS.2.2.2.2.1 h hh⟩,
    hS.2.2.2.2.2.1, cfgC24_geom_hnd, hEB, hWW,
    fun q hq => ⟨hLU q hq, hLB q hq, hLS q hq, hLO q hq⟩,
    fun q hq => ⟨hSU q hq, hSB q hq, hSS q hq, hSO q hq, hSP q hq⟩,
    fun q hq => ⟨hDB q hq, hDS q hq, hDO q hq⟩, hBO, hSrO,
    hS.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2⟩

section CfgC24Zeros
attribute [local irreducible] ECDSAAdd.run ECDSAAdd.wires ECDSAAdd.toffoliCount ECDSAAdd.measurementCount

private theorem cfgC24_zeros (s0 : State) (m0 : List Bool)
    (hd0 : regValue cfgC24.dst s0.basis = 0) (hT0 : regValue cfgC24.liveT s0.basis = 0)
    (hSc0 : regValue cfgC24.cleanScratch s0.basis = 0) (hi0 : s0.basis K0.core.cin = false)
    (_ : ControlLoan1589BFFold.eU K0 ∈ ParkCopyS.hostsS E0 → s0.basis (ControlLoan1589BFFold.eU K0) = false)
    (_ : ∀ q ∈ E0, s0.basis q = false) :
    (∀ h ∈ ParkCopyS.hostsS E0, (run cfgC24.make m0 s0).basis h = false) ∧
    (run cfgC24.make m0 s0).basis 5093 = false ∧ (run cfgC24.make m0 s0).basis 5478 = false := by
  have st := cfg_make_correct cfgC24 cfgC24_valid s0 m0 hd0 hT0 hSc0 hi0
  set u := run cfgC24.make m0 s0
  set a := regValue cfgC24.R.lo s0.basis
  set b := regValue cfgC24.R.hi s0.basis
  have hbl : cfgC24.bank.length = 129 := cfgC24_valid.bankLen
  have ht2 : cfgC24.T2.length = 68 := cfgC24_valid.t2Len
  have haLt : a < 2 ^ 64 := by
    have : cfgC24.R.lo.length = 64 := by simp only [KRegs.lo, SplitCfg.R, List.length_take, hbl]; decide
    simpa [this] using regValue_lt cfgC24.R.lo s0.basis
  have hbLt : b < 2 ^ 65 := by
    have : cfgC24.R.hi.length = 65 := by simp only [KRegs.hi, SplitCfg.R, List.length_drop, hbl]
    simpa [this] using regValue_lt cfgC24.R.hi s0.basis
  have hT_eq : cfgC24.T = E0.take 132 := by simp [SplitCfg.T, cfgC24]
  have hT1_eq : cfgC24.T1 = (E0.drop 132).take 66 := rfl
  have hT2_eq : cfgC24.T2 = (E0.drop 232).take 67 ++ [E0.getD 198 0] := rfl
  have hT5_eq : cfgC24.T5 = [E0.getD 299 0] ++ (E0.drop 199).take 33 ++ workTC := rfl
  have h5093 : E0.getD 0 0 = 5093 := by rw [E0_eq]; decide +kernel
  have h5478 : E0.getD 130 0 = 5478 := by rw [E0_eq]; decide +kernel
  have bT0 : u.basis (E0.getD 0 0) = false := by
    have e : cfgC24.T.getD 0 0 = E0.getD 0 0 := by rw [hT_eq, getD_take _ _ _ _ (by decide)]
    rw [← e]; exact even_bit0_false cfgC24.T u.basis (a * b) (by rw [cfgC24_valid.tLen]; decide) (by rw [st.2.2.1]; ring)
  have hT_lt : regValue cfgC24.T u.basis < 2 ^ 130 := by
    rw [st.2.2.1, Nat.mul_assoc]; have : a * b < 2 ^ 64 * 2 ^ 65 := Nat.mul_lt_mul'' haLt hbLt; omega
  have bT130 : u.basis (E0.getD 130 0) = false := by
    have e : cfgC24.T.getD 130 0 = E0.getD 130 0 := by rw [hT_eq, getD_take _ _ _ _ (by decide)]
    rw [← e]; exact hi_bit_false cfgC24.T u.basis 130 (by rw [cfgC24_valid.tLen]; decide) hT_lt
  have bT131 : u.basis (E0.getD 131 0) = false := by
    have e : cfgC24.T.getD 131 0 = E0.getD 131 0 := by rw [hT_eq, getD_take _ _ _ _ (by decide)]
    rw [← e]; exact hi_bit_false cfgC24.T u.basis 131 (by rw [cfgC24_valid.tLen]; decide) (by omega)
  have bT1_0 : u.basis (E0.getD 132 0) = false := by
    have e : cfgC24.T1.getD 0 0 = E0.getD 132 0 := by rw [hT1_eq, getD_take _ _ _ _ (by decide), getD_drop]
    rw [← e]; exact even_bit0_false cfgC24.T1 u.basis ((a % 2 ^ 32) * (a / 2 ^ 32)) (by rw [cfgC24_valid.t1Len]; decide) (by rw [st.2.2.2.1]; ring)
  have bT1_65 : u.basis (E0.getD 197 0) = false := by
    have e : cfgC24.T1.getD 65 0 = E0.getD 197 0 := by rw [hT1_eq, getD_take _ _ _ _ (by decide), getD_drop]
    rw [← e]; refine hi_bit_false cfgC24.T1 u.basis 65 (by rw [cfgC24_valid.t1Len]; decide) ?_
    rw [st.2.2.2.1, Nat.mul_assoc]
    have h1 : a % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    have h2 : a / 2 ^ 32 < 2 ^ 32 := Nat.div_lt_of_lt_mul (by omega)
    have : (a % 2 ^ 32) * (a / 2 ^ 32) < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul'' h1 h2; omega
  have bT2_0 : u.basis (E0.getD 232 0) = false := by
    have e : cfgC24.T2.getD 0 0 = E0.getD 232 0 := by
      have hlen : ((E0.drop 232).take 67).length = 67 := by
        have : E0.length = 300 := by rw [E0_eq]; simp [E0F]
        simp [this]
      rw [hT2_eq, RawClearCarryIntegration.getD_append_left _ _ 0 (by omega), getD_take _ _ _ _ (by decide), getD_drop]
    rw [← e]
    have hev := Diag65.invT65_even b
    exact even_bit0_false cfgC24.T2 u.basis (Diag65.invT65 b / 2)
      (by omega) (by rw [st.2.2.2.2.1]; simp only [cfgC24, show (129 : Nat) ≠ 128 by decide, if_false]; omega)
  have bT2_67 : u.basis (E0.getD 299 0) = false := by
    have e : cfgC24.T5.getD 0 0 = E0.getD 299 0 := by rw [hT5_eq]; rfl
    rw [← e]
    exact even_bit0_false cfgC24.T5 u.basis (((a + b) % 2 ^ 33) * ((a + b) / 2 ^ 33))
      (by rw [cfgC24_valid.t5Len]; decide)
      (by rw [st.2.2.2.2.2.1]; simp only [cfgC24, show (129 : Nat) ≠ 128 by decide, if_false]; ring)
  refine ⟨?_, by rwa [← h5093], by rwa [← h5478]⟩
  intro h hh
  simp only [ParkCopyS.hostsS, ParkCopyS.hostIdxS, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl
  exacts [bT131, bT1_0, bT1_65, bT2_0, bT2_67]

end CfgC24Zeros

/-! ## Section 3: Branch A (`brAo24` & `brAo24_swapped`, `+18 T`, `0 M`, `≤ recBrA + 1,830,000`) -/

section BranchA24
open ReorderedBPrefixResearch InverseCarryDevelop ThirdSavedCarryDevelop ManyACarryDevelop ControlledBorrowResearch
attribute [local irreducible] ECDSAAdd.run ECDSAAdd.wires ECDSAAdd.toffoliCount ECDSAAdd.measurementCount
  Challenge.gateSlots GatePhysical directFoldQTq

private theorem la_eq_K0 : ReorderedAFixed.L = K0 := rfl

def hostsA_pad6 : List Wire := [4662, 4663, 4501, 4502, 4503, 4504]
def evictA24 : List Wire := H24_A_work17 ++ [5655] ++ hostsA_pad6

def keepA9 : List Wire := A109Research.keepK.filter (fun q => !workTA.contains q && !evictA24.contains q)

theorem keepA9_geometry : keepA9.Nodup ∧ keepA9.length = 9 ∧
    (∀ q ∈ keepA9, q ∈ A109Research.hosts) ∧
    (∀ q ∈ workTA, q ∉ keepA9) ∧
    (∀ q ∈ evictA24, q ∉ keepA9) ∧
    (∀ i, i < 44 → ReorderedAFixed.hs.getD i 0 ∉ keepA9) ∧
    (∀ q ∈ keepA9, q ∈ allowedWires) := by
  have hall : ∀ q ∈ keepA9, q ∈ allowedWires :=
    sub_allowedWires _
      (StairSquareBChecks.LT48B.sub_of_maskL _ _ (by rw [keepA9, keepKA_fast, workTA_lit, K0_eq, E0_eq, G0_eq, D0_eq]; decide +kernel))
      (StairSquareBChecks.LT48B.disj_of_maskL _ _ (by rw [keepA9, keepKA_fast, workTA_lit, hs_lit]; decide +kernel))
  have hr : keepA9.Nodup ∧ keepA9.length = 9 ∧
      (∀ q ∈ keepA9, q ∈ A109Research.hosts) ∧
      (∀ q ∈ workTA, q ∉ keepA9) ∧
      (∀ q ∈ evictA24, q ∉ keepA9) ∧
      (∀ i, i < 44 → ReorderedAFixed.hs.getD i 0 ∉ keepA9) := by
    rw [keepA9, keepKA_fast, hostsA109_fast, hsA_fast, workTA_lit]; decide +kernel
  exact ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2, hall⟩

def rawFA9 : Program := ReorderedGenericCache.cachedAdd 9 A109Research.xs A109Research.ys A109Research.cs keepA9 ReorderedBPrefixResearch.cin
def newFA9 : Program := A109Research.head ++ A109LowEraseResearch.clear ++ rawFA9 ++ A109Research.top
def newIA9 : Program := A109Research.preInv ++ ReorderedConsumedSub.consumed 9 A109Research.xs A109Research.ys A109Research.cs keepA9 ReorderedBPrefixResearch.cin
def coreA9 : Program := (newFA9 ++ A109Research.M ++ newIA9) ++ (A109LowEraseResearch.clear ++ A109Research.tail)
def restA9 : Program := A109LowEraseResearch.clear ++ rawFA9 ++ A109Research.top ++ A109Research.M ++ newIA9 ++ A109LowEraseResearch.clear ++ A109Research.tail
def loopPCA9 : Program := SignAHead.head ++ restA9
def loopPairsA24 : List (Wire × Wire) := StairSqLoopA.pairs hs ++ H24_A_pad6.zip hostsA_pad6
def loopA24 : Program := hostRename loopPairsA24 loopPCA9
def foldPairsA24 : List (Wire × Wire) := (workTA ++ H24_A_work17).zip (K0.core.pad.take 49)
def dF1A24 : Program := hostRename foldPairsA24 (directFoldQTq K0 (negP K0))
def dF2A24 : Program := hostRename foldPairsA24 (directFoldQTq K0 (rot128F K0))
def bodyA24 : Program := (dF1A24 ++ (dF2A24 ++ loopA24)) ++ ReorderedRecordPadding.program 7 K0.core.cin
def bodyA24Plain : Program := A109SignResearch.directBody loopA24

theorem foldPairsA24_geom :
    (holesOf foldPairsA24 ++ hostsOf foldPairsA24).Nodup ∧
    holesOf foldPairsA24 = workTA ++ H24_A_work17 ∧
    hostsOf foldPairsA24 = K0.core.pad.take 49 ∧
    (∀ ab ∈ foldPairsA24, ab.1 ∈ K0.core.work ∧ ab.1 ∉ K0.core.out ∧ ab.2 ∈ K0.core.pad ∧ ab.2 ∉ K0.core.out ∧ ab.2 ∈ allowedWires) ∧
    (∀ q ∈ hostsOf foldPairsA24, q ∉ hs ∧ q ≠ ControlLoan1589BFFold.eU K0 ∧ q ∉ H24_A ∧ q ∈ K0.wires ∧ q ∈ allowedWires) := by
  have hall : ∀ q ∈ hostsOf foldPairsA24, q ∈ allowedWires :=
    sub_allowedWires _
      (StairSquareBChecks.LT48B.sub_of_maskL _ _ (by rw [foldPairsA24, workTA_lit, K0_eq, E0_eq, G0_eq, D0_eq]; decide +kernel))
      (StairSquareBChecks.LT48B.disj_of_maskL _ _ (by rw [foldPairsA24, workTA_lit, K0_eq, hs_lit]; decide +kernel))
  have hK : ∀ q ∈ hostsOf foldPairsA24, q ∈ K0.wires :=
    StairSquareBChecks.LT48B.sub_of_maskL _ _ (by rw [foldPairsA24, workTA_lit, K0_eq]; decide +kernel)
  have hnd : (holesOf foldPairsA24 ++ hostsOf foldPairsA24).Nodup :=
    PeakNodup.nodup_of_mask _ (by rw [foldPairsA24, workTA_lit, K0_eq]; decide +kernel)
  have hr : holesOf foldPairsA24 = workTA ++ H24_A_work17 ∧
      hostsOf foldPairsA24 = K0.core.pad.take 49 ∧
      (∀ ab ∈ foldPairsA24, ab.1 ∈ K0.core.work ∧ ab.1 ∉ K0.core.out ∧ ab.2 ∈ K0.core.pad ∧ ab.2 ∉ K0.core.out) ∧
      (∀ q ∈ hostsOf foldPairsA24, q ∉ hs ∧ q ≠ ControlLoan1589BFFold.eU K0 ∧ q ∉ H24_A) := by
    rw [foldPairsA24, workTA_lit, K0_eq, hs_lit]; decide +kernel
  refine ⟨hnd, hr.1, hr.2.1, ?_, ?_⟩
  · intro ab hab; have h := hr.2.2.1 ab hab
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, hall ab.2 (List.mem_map.mpr ⟨ab, hab, rfl⟩)⟩
  · intro q hq; have h := hr.2.2.2 q hq
    exact ⟨h.1, h.2.1, h.2.2, hK q hq, hall q hq⟩

private theorem keepA9_sub (q : Wire) (hq : q ∈ keepA9) : q ∈ A109Research.hosts := keepA9_geometry.2.2.1 q hq

-- Replacement for `core_plainA9` in MainW3 (L2 layout; was MainM0). Statement byte-identical.
-- Change: two lines after `have ready := ...` restate `ready` about `u`. Without them every use of `ready`
-- forces the kernel to unify `(run X.head m0 s).basis q` with `(run (ReorderedXHead.head ...) m0 s).basis q`
-- through the projection, which evaluates `run` symbolically (~5.4 s). `run X m0 s = u := rfl` is cheap.
private theorem core_plainA9 (s : State) (m : List Bool)
    (hz : ∀ q ∈ ReorderedBPrefixResearch.pad, s.basis q = false) (hb : ∀ q ∈ ReorderedBPrefixResearch.bank, s.basis q = false)
    (hi : s.basis ReorderedBPrefixResearch.cin = false) (ha : regValue ReorderedBPrefixResearch.acc s.basis = 0)
    (zero : ∀ q ∈ ReorderedAFixed.hosts, s.basis q = false)
    (after : WReady ReorderedBPrefixResearch.acc ReorderedBPrefixResearch.pad ReorderedBPrefixResearch.bank ReorderedBPrefixResearch.cin ReorderedBPrefixResearch.src
      (regValue ReorderedBPrefixResearch.src s.basis) (middleState A109Research.oldF A109Research.oldM s m))
    (flag : (run A109Research.oldF (m.take (measurementCount A109Research.oldF)) s).basis 4762 = false) :
    run coreA9 m s = run (A109Research.oldF ++ A109Research.oldM ++
      ReorderedAPlain.unbuild ReorderedBPrefixResearch.acc ReorderedBPrefixResearch.pad ReorderedBPrefixResearch.bank ReorderedBPrefixResearch.cin ReorderedBPrefixResearch.src) m s := by
  let H := regValue ReorderedBPrefixResearch.src s.basis
  let vs := ReorderedCacheBits.values 4 9 H (976 * H / 1024)
  have keepSubK (q : Wire) (hq : q ∈ keepA9) : q ∈ A109Research.keepK := (List.mem_filter.mp hq).1
  have fwdM : measurementCount newFA9 = measurementCount A109Research.F := by
    have h := (ReorderedGenericCache.count_balance 9 A109Research.xs A109Research.ys A109Research.cs keepA9 ReorderedBPrefixResearch.cin
      (by rw [A109Research.raw_lengths.1]; decide) (by rw [A109Research.raw_lengths.2.1]; decide)
      (by rw [A109Research.raw_lengths.2.2]; decide)).2.1
    simp only [newFA9, rawFA9, A109Research.F, A109Research.rawF, measurementCount_append]; rw [h]
  have invM : measurementCount newIA9 = measurementCount A109Research.I := by
    have h := ReorderedConsumedSub.measurement_eq 9 A109Research.xs A109Research.ys A109Research.cs keepA9 ReorderedBPrefixResearch.cin
      (by rw [A109Research.raw_lengths.1]; decide) (by rw [A109Research.raw_lengths.2.1]; decide)
      (by rw [A109Research.raw_lengths.2.2]; decide)
    simp only [newIA9, A109Research.I, A109Research.rawI, measurementCount_append]; rw [h]
  have fwdVal : (((A109Research.cs.drop 4).take 9).map (run (carryPrefix (4 + 9) A109Research.xs A109Research.ys A109Research.cs ReorderedBPrefixResearch.cin) []
      (run (A109Research.head ++ A109LowEraseResearch.clear)
        ((m.take (measurementCount A109Research.F)).take (measurementCount (A109Research.head ++ A109LowEraseResearch.clear))) s)).basis) = vs := by
    let m0 := (m.take (measurementCount A109Research.F)).take (measurementCount (A109Research.head ++ A109LowEraseResearch.clear))
    let u := run A109Research.head m0 s
    let t := run (A109Research.head ++ A109LowEraseResearch.clear) m0 s
    have te : t = A109LowEraseResearch.erase u := A109Research.prefix_erased s m0 hz hb hi ha
    have hH : H < 2 ^ 128 := by simpa only [H, ReorderedBPrefixResearch.source_length] using regValue_lt ReorderedBPrefixResearch.src s.basis
    have ready := ReorderedHeadArithmeticResearch.ready ReorderedBPrefixResearch.acc ReorderedBPrefixResearch.pad ReorderedBPrefixResearch.bank
      ReorderedBPrefixResearch.cin ReorderedBPrefixResearch.src ReorderedBPrefixResearch.acc_length ReorderedBPrefixResearch.source_length ReorderedBPrefixResearch.fits s m0 hz hb hi ha
    have hXu : run (ReorderedAHead.head ReorderedBPrefixResearch.acc ReorderedBPrefixResearch.pad ReorderedBPrefixResearch.bank ReorderedBPrefixResearch.cin ReorderedBPrefixResearch.src) m0 s = u := rfl
    rw [hXu] at ready
    have eb (q : Wire) (hq : q ∈ A109Research.domain) : t.basis q = u.basis q := by
      rw [te]; exact A109LowEraseResearch.bit_same _ q (A109Research.domain_away_low q hq)
    have er (r : List Wire) (sub : ∀ q ∈ r, q ∈ A109Research.domain) : regValue r t.basis = regValue r u.basis :=
      regValue_congr _ _ _ (fun q hq => eb q (sub q hq))
    exact ReorderedCacheBits.forward_values 4 9 H (((2 ^ 138 - 48 * H) % 2 ^ 138) / 1024) (976 * H / 1024)
      A109Research.xs A109Research.ys A109Research.cs ReorderedBPrefixResearch.cin t
      (by rw [A109Research.raw_lengths.1]; decide) (by rw [A109Research.raw_lengths.2.1]; decide)
      (by rw [A109Research.raw_lengths.2.2]; decide) A109Research.raw_nd
      (fun q hq => (eb q (A109Research.c_in q hq)).trans (ready.1 q hq))
      ((eb _ A109Research.cin_in).trans ready.2.1)
      ((er _ A109Research.x_in).trans ready.2.2.1)
      ((er _ A109Research.y_in).trans ready.2.2.2)
      (fun j hj => by simpa only [show 128 + 10 = 138 by decide] using ReorderedCacheArithmetic.high_add_low 128 (4 + j + 1) H (by omega) hH)
  have forward : run newFA9 (m.take (measurementCount A109Research.F)) s =
      scatterState keepA9 vs (run A109Research.F (m.take (measurementCount A109Research.F)) s) := by
    have h := CacheBetweenFrameResearch.forward (A109Research.head ++ A109LowEraseResearch.clear) A109Research.top
      9 A109Research.xs A109Research.ys A109Research.cs keepA9 ReorderedBPrefixResearch.cin
      (by rw [A109Research.raw_lengths.1]; decide) (by rw [A109Research.raw_lengths.2.1]; decide)
      (by rw [A109Research.raw_lengths.2.2]; decide) keepA9_geometry.1
      (fun q hq bad => A109Research.geometry.2.2 q (keepA9_sub q hq) (by clear * - bad; simp only [A109Research.domain, List.mem_cons, List.mem_append] at bad ⊢; tauto))
      (fun q hq => A109Research.rawF_off q (keepA9_sub q hq)) (fun q hq => A109Research.top_off q (keepA9_sub q hq))
      s (m.take (measurementCount A109Research.F))
      (fun q hq => A109Research.prefix_zeroK s _ hz hb hi ha zero q (keepSubK q hq))
    rw [fwdVal] at h; exact h
  have mid := A109Research.middle_erased s m hz hb hi ha after flag
  have cacheEq : run (newFA9 ++ A109Research.M ++ newIA9) m s = run (A109Research.F ++ A109Research.M ++ A109Research.I) m s := by
    apply CacheFromCleanForwardResearch.equivalent A109Research.F newFA9 A109Research.M A109Research.I newIA9 keepA9 vs
      fwdM (fun q hq => A109Research.middle_fresh q (keepA9_sub q hq))
      (fun q hq => A109Research.I_off q (keepA9_sub q hq)) keepA9_geometry.1 s m
      (fun q hq => A109Research.forward_zeroK s _ hz hb hi ha zero q (keepSubK q hq)) forward
    rw [mid]
    let ms := middleState A109Research.oldF A109Research.oldM s m
    let mr := m.drop (measurementCount A109Research.F + measurementCount A109Research.M)
    let t := scatterState keepA9 vs (A109LowEraseResearch.erase ms)
    have comm : run A109Research.preInv mr t = scatterState keepA9 vs (A109LowEraseResearch.erase (run A109Research.preInv mr ms)) := by
      rw [show t = scatterState keepA9 vs (A109LowEraseResearch.erase ms) from rfl,
        run_scatter A109Research.preInv keepA9 vs _ _ (fun q hq => A109Research.preInv_off q (keepA9_sub q hq)),
        A109LowEraseResearch.commute A109Research.preInv mr ms (fun q hq => A109Research.preInv_off q (A109Research.low_hosts q hq))]
    have bits (q : Wire) (hq : q ∈ A109Research.domain) : (run A109Research.preInv mr t).basis q = (run A109Research.preInv mr ms).basis q := by
      rw [comm, scatter_outside keepA9 vs _ q (fun bad => A109Research.geometry.2.2 q (keepA9_sub q bad) hq)]
      exact A109LowEraseResearch.bit_same _ q (A109Research.domain_away_low q hq)
    have regs (r : List Wire) (sub : ∀ q ∈ r, q ∈ A109Research.domain) :
        regValue r (run A109Research.preInv mr t).basis = regValue r (run A109Research.preInv mr ms).basis :=
      regValue_congr _ _ _ (fun q hq => bits q (sub q hq))
    have rr := A109Research.pre_raw_ready H ms mr after
    have saved : keepA9.map t.basis = vs := scatter_saved_map keepA9 vs _ keepA9_geometry.1
      (by simp only [vs, ReorderedCacheBits.values, List.length_map, keepA9_geometry.2.1, List.length_range])
    have same : keepA9.map (run A109Research.preInv mr t).basis = keepA9.map t.basis :=
      List.map_congr_left (fun q hq => run_preserves_outside A109Research.preInv mr t q (A109Research.preInv_off q (keepA9_sub q hq)))
    simp only [newIA9, A109Research.I, A109Research.rawI, ControlledBorrowResearch.run_cat]
    exact ReorderedConsumedSub.frame 9 A109Research.xs A109Research.ys A109Research.cs keepA9 ReorderedBPrefixResearch.cin
      (by rw [A109Research.raw_lengths.1]; decide) (by rw [A109Research.raw_lengths.2.1]; decide)
      (by rw [A109Research.raw_lengths.2.2]; decide)
      (by rw [A109Research.raw_lengths.1, A109Research.raw_lengths.2.1])
      (by rw [A109Research.raw_lengths.2.1, A109Research.raw_lengths.2.2])
      A109Research.raw_nd keepA9_geometry.1 keepA9_geometry.2.1 (fun q hq => A109Research.geometry.2.2 q (keepA9_sub q hq))
      (run A109Research.preInv mr t) _ (fun q hq => (bits q (A109Research.c_in q hq)).trans (rr.1 q hq))
      ((bits _ A109Research.cin_in).trans rr.2.1) H (976 * H / 1024)
      ((regs _ A109Research.x_in).trans rr.2.2.1) ((regs _ A109Research.y_in).trans rr.2.2.2) (same.trans saved)
  have eq := ClearContextResearch.append_at (newFA9 ++ A109Research.M ++ newIA9)
    (A109Research.F ++ A109Research.M ++ A109Research.I) (A109LowEraseResearch.clear ++ A109Research.tail) s m
    (by simp only [measurementCount_append, fwdM, invM]) cacheEq
  have shape : (A109Research.F ++ A109Research.M ++ A109Research.I) ++ (A109LowEraseResearch.clear ++ A109Research.tail) =
      A109Research.F ++ A109Research.M ++ (A109Research.I ++ A109LowEraseResearch.clear ++ A109Research.tail) := by
    have g (A B C D E : Program) : (A ++ B ++ C) ++ (D ++ E) = A ++ B ++ (C ++ D ++ E) := by simp only [List.append_assoc]
    exact g _ _ _ _ _
  exact eq.trans ((congrArg (fun P => run P m s) shape).trans (A109Research.plain_loop s m hz hb hi ha after flag))

private theorem coreA9_frame (base : BasisState) (hc : ReorderedAFixed.L.PairClean base)
    (hsum : base A161Low4FixedFold.q = false) (hV : base A161Low4FixedFold.r = false)
    (hP : base A161Low4FixedFold.p = false) (hd : base ReorderedAFixed.d = false)
    (O : Nat) (hO : O < SquareReduction.p) :
    Triple (SquareFrame ReorderedAFixed.L.core.out base O) coreA9
      (SquareFrame ReorderedAFixed.L.core.out base
        (((if base ReorderedAFixed.g then A161Low4Facts.Klow - 4294968272 * regValue ReorderedAFixed.src base
           else 4294968272 * regValue ReorderedAFixed.src base) + (SquareReduction.p - 1 - O)) % SquareReduction.p)) := by
  intro s m hf
  have clean := ReorderedAFixed.L.squareFrame_clean ReorderedAFixed.hn base s.basis O hf hc
  have hzFull : ∀ u ∈ accZ ReorderedAFixed.L, s.basis u = false := by
    intro u hu; rcases accZ_mem ReorderedAFixed.L u hu with hu | hu
    · exact (regValue_zero _ _).mp clean.pad u hu
    · exact (regValue_zero _ _).mp clean.work u (List.mem_of_mem_drop hu)
  have hz : ∀ u ∈ ReorderedAFixed.pad, s.basis u = false := fun u hu => hzFull u ((FullPadDevelop.pad_sublist ReorderedAFixed.L).subset hu)
  have hb : ∀ u ∈ ReorderedAFixed.bank, s.basis u = false := fun u hu => (regValue_zero _ _).mp clean.pad u (List.mem_of_mem_take hu)
  have ha : regValue ReorderedAFixed.acc s.basis = 0 := A161Low4Ghost.ghostAcc_zero ReorderedAFixed.L s.basis clean
  have zeroU : ∀ u ∈ ReorderedAFixed.hs, s.basis u = false := fun u hu =>
    (hf.2 u (A161Low4FixedFold.hostClean base hc hd u hu).1).trans (A161Low4FixedFold.hostClean base hc hd u hu).2
  have zeroOld : ∀ u ∈ ReorderedAFixed.hosts, s.basis u = false := by
    have qz : s.basis ReorderedAFixed.q = false := (hf.2 ReorderedAFixed.q (by decide)).trans hsum
    have rz : s.basis ReorderedAFixed.r = false := (hf.2 ReorderedAFixed.r (by decide)).trans hV
    have pz : s.basis ReorderedAFixed.p = false := (hf.2 ReorderedAFixed.p (by decide)).trans hP
    change ∀ u ∈ ReorderedAFixed.q :: ReorderedAFixed.r :: ReorderedAFixed.p :: ReorderedAFixed.hs, s.basis u = false
    rw [List.forall_mem_cons, List.forall_mem_cons, List.forall_mem_cons]
    exact ⟨qz, rz, pz, zeroU⟩
  have offHs : ∀ u ∈ ReorderedAFixed.hs, u ∉ wires (ReorderedAPlain.build ReorderedAFixed.acc ReorderedAFixed.pad ReorderedAFixed.bank ReorderedAFixed.L.core.cin ReorderedAFixed.src) :=
    fun u hu => (ReorderedAFixed.off_plain u (StairSqLoopA.hosts_of_hs u hu)).1
  have goodOriginal : WReady ReorderedAFixed.acc ReorderedAFixed.pad ReorderedAFixed.bank ReorderedAFixed.L.core.cin ReorderedAFixed.src
      (regValue ReorderedAFixed.src s.basis)
      (middleState (ReorderedAPlain.build ReorderedAFixed.acc ReorderedAFixed.pad ReorderedAFixed.bank ReorderedAFixed.L.core.cin ReorderedAFixed.src)
        (A161Low4Fold.aMiddle ReorderedAFixed.L ReorderedAFixed.g) s m) := by
    rw [ReorderedARetape.a_middle_eq ReorderedAFixed.acc ReorderedAFixed.pad ReorderedAFixed.bank ReorderedAFixed.L.core.cin ReorderedAFixed.src
      (A161Low4Fold.aMiddle ReorderedAFixed.L ReorderedAFixed.g) ReorderedAFixed.lengths.1 ReorderedAFixed.lengths.2.2.2 ReorderedAFixed.fits s m hz hb clean.cin ha]
    exact ReorderedAFixed.good_old base hc O hO s _ hf
  have middleEq := A161Low4FixedFold.cert100.middle_eq ReorderedAFixed.hs (A161Low4Fold.aMiddle ReorderedAFixed.L ReorderedAFixed.g)
    A161Low4FixedFold.checked.out (ReorderedAPlain.build ReorderedAFixed.acc ReorderedAFixed.pad ReorderedAFixed.bank ReorderedAFixed.L.core.cin ReorderedAFixed.src) s m zeroU offHs
  have knownEq := AKnownMiddleResearch.middle_eq s m hz hb clean.cin ha
  have goodKnown : WReady ReorderedAFixed.acc ReorderedAFixed.pad ReorderedAFixed.bank ReorderedAFixed.L.core.cin ReorderedAFixed.src
      (regValue ReorderedAFixed.src s.basis)
      (middleState (ReorderedAPlain.build ReorderedAFixed.acc ReorderedAFixed.pad ReorderedAFixed.bank ReorderedAFixed.L.core.cin ReorderedAFixed.src) KnownAMidStaged.body s m) := by
    rw [knownEq, middleEq]; exact goodOriginal
  have buildFrame := ReorderedAPlain.build_triple ReorderedAFixed.acc ReorderedAFixed.pad ReorderedAFixed.bank ReorderedAFixed.L.core.cin ReorderedAFixed.src
    ReorderedAFixed.lengths.1 ReorderedAFixed.lengths.2.2.2 ReorderedAFixed.fits s.basis hz hb clean.cin s
    (m.take (measurementCount (ReorderedAPlain.build ReorderedAFixed.acc ReorderedAFixed.pad ReorderedAFixed.bank ReorderedAFixed.L.core.cin ReorderedAFixed.src))) ⟨ha, fun _ _ => rfl⟩
  have flag : (run (ReorderedAPlain.build ReorderedAFixed.acc ReorderedAFixed.pad ReorderedAFixed.bank ReorderedAFixed.L.core.cin ReorderedAFixed.src)
      (m.take (measurementCount (ReorderedAPlain.build ReorderedAFixed.acc ReorderedAFixed.pad ReorderedAFixed.bank ReorderedAFixed.L.core.cin ReorderedAFixed.src))) s).basis 4762 = false :=
    (buildFrame.2.2 4762 (by decide +kernel)).trans clean.modFlag
  have plainNew := core_plainA9 s m hz hb clean.cin ha zeroOld goodKnown flag
  have midEq : run KnownAMidStaged.body (m.drop (measurementCount (ReorderedAPlain.build ReorderedAFixed.acc ReorderedAFixed.pad ReorderedAFixed.bank ReorderedAFixed.L.core.cin ReorderedAFixed.src)))
      (run (ReorderedAPlain.build ReorderedAFixed.acc ReorderedAFixed.pad ReorderedAFixed.bank ReorderedAFixed.L.core.cin ReorderedAFixed.src) m s) =
      run A161Low4FixedFold.checked.out (m.drop (measurementCount (ReorderedAPlain.build ReorderedAFixed.acc ReorderedAFixed.pad ReorderedAFixed.bank ReorderedAFixed.L.core.cin ReorderedAFixed.src)))
      (run (ReorderedAPlain.build ReorderedAFixed.acc ReorderedAFixed.pad ReorderedAFixed.bank ReorderedAFixed.L.core.cin ReorderedAFixed.src) m s) := by
    simpa only [middleState, run_take] using knownEq
  have ctxt := ReorderedKnownA.context_eq (ReorderedAPlain.build ReorderedAFixed.acc ReorderedAFixed.pad ReorderedAFixed.bank ReorderedAFixed.L.core.cin ReorderedAFixed.src)
    A161Low4FixedFold.checked.out KnownAMidStaged.body (ReorderedAPlain.unbuild ReorderedAFixed.acc ReorderedAFixed.pad ReorderedAFixed.bank ReorderedAFixed.L.core.cin ReorderedAFixed.src)
    s m AKnownMiddleResearch.measurements midEq
  have middleReplace := A161Low4FixedFold.cert100.surround_eq ReorderedAFixed.hs (A161Low4Fold.aMiddle ReorderedAFixed.L ReorderedAFixed.g)
    A161Low4FixedFold.checked.out (ReorderedAPlain.build ReorderedAFixed.acc ReorderedAFixed.pad ReorderedAFixed.bank ReorderedAFixed.L.core.cin ReorderedAFixed.src)
    (ReorderedAPlain.unbuild ReorderedAFixed.acc ReorderedAFixed.pad ReorderedAFixed.bank ReorderedAFixed.L.core.cin ReorderedAFixed.src) s m zeroU offHs
  exact ReorderedAFixed.transport _ s _ _ (plainNew.trans (ctxt.trans middleReplace)) (ReorderedAFixed.plain_frame base hc O hO s m hf)

private theorem keepA9_cached_wires : wires rawFA9 ⊆ A109Research.domain.toFinset ∪ keepA9.toFinset :=
  (ReorderedSupport.cached 9 A109Research.xs A109Research.ys A109Research.cs keepA9 ReorderedBPrefixResearch.cin
    (by rw [A109Research.raw_lengths.1]; decide) (by rw [A109Research.raw_lengths.2.1]; decide)
    (by rw [A109Research.raw_lengths.2.2]; decide)
    (by rw [A109Research.raw_lengths.1, A109Research.raw_lengths.2.1])
    (by rw [A109Research.raw_lengths.2.1, A109Research.raw_lengths.2.2])).1

private theorem keepA9_consumed_wires :
    wires (ReorderedConsumedSub.consumed 9 A109Research.xs A109Research.ys A109Research.cs keepA9 ReorderedBPrefixResearch.cin) ⊆
      A109Research.domain.toFinset ∪ keepA9.toFinset :=
  ReorderedSupport.consumed 9 A109Research.xs A109Research.ys A109Research.cs keepA9 ReorderedBPrefixResearch.cin
    (by rw [A109Research.raw_lengths.1]; decide) (by rw [A109Research.raw_lengths.2.1]; decide)
    (by rw [A109Research.raw_lengths.2.2]; decide)
    (by rw [A109Research.raw_lengths.1, A109Research.raw_lengths.2.1])
    (by rw [A109Research.raw_lengths.2.1, A109Research.raw_lengths.2.2])

theorem loopPCA9_off (h : Wire) (hh : h ∈ ReorderedAFixed.hosts) (hk : h ∉ keepA9) : h ∉ wires loopPCA9 := by
  have hA : h ∈ A109Research.hosts := List.mem_append.mpr (Or.inl hh)
  have hb : h ∉ wires (ReorderedAPlain.build ReorderedBPrefixResearch.acc ReorderedBPrefixResearch.pad
      ReorderedBPrefixResearch.bank ReorderedBPrefixResearch.cin ReorderedBPrefixResearch.src) := (ReorderedAFixed.off_plain h hh).1
  rw [A109Research.plain_split] at hb
  simp only [wires_append, Finset.mem_union, not_or] at hb
  have ht : h ∉ wires (ReorderedAPlain.unbuild ReorderedBPrefixResearch.acc ReorderedBPrefixResearch.pad
      ReorderedBPrefixResearch.bank ReorderedBPrefixResearch.cin ReorderedBPrefixResearch.src) := (ReorderedAFixed.off_plain h hh).2
  rw [A109Research.unbuild_split] at ht
  simp only [wires_append, Finset.mem_union, not_or] at ht
  have clearOff : h ∉ wires A109LowEraseResearch.clear := by
    rw [StairSqLoopA.clear_wires]; intro bad
    exact A109Research.old_away h hh ((by decide : ([4243, 4505, 4244, 4506, 4245, 4507] : List Wire) ⊆ A109Research.ports) (List.mem_toFinset.mp bad))
  have out : h ∉ A109Research.domain.toFinset ∪ keepA9.toFinset := by
    simp only [Finset.mem_union, List.mem_toFinset, not_or]; exact ⟨A109Research.geometry.2.2 h hA, hk⟩
  simp only [loopPCA9, restA9, newIA9, wires_append, Finset.mem_union, not_or, and_assoc]
  exact ⟨fun bad => hb.1 (SignAHeadSupport.support bad), clearOff, fun bad => out (keepA9_cached_wires bad),
    A109Research.top_off h hA, A109Research.middle_fresh h hA, A109Research.preInv_off h hA,
    fun bad => out (keepA9_consumed_wires bad), clearOff, ht.2⟩

theorem loopPCA9_support : wires loopPCA9 ⊆ A109Research.S := by
  have hh : wires SignAHead.head ⊆ A109Research.S := by
    apply Finset.Subset.trans ?_ A109Research.old_prefix_support
    rw [A109Research.oldPrefix, wires_append]
    exact Finset.subset_union_left
  have ks : A109Research.domain.toFinset ∪ keepA9.toFinset ⊆ A109Research.S := by
    intro q hq; apply A109Research.raw_domain_in
    simp only [Finset.mem_union, List.mem_toFinset] at hq ⊢
    rcases hq with h | h; exact Or.inl h; exact Or.inr (keepA9_sub q h)
  simp only [loopPCA9, restA9, newIA9, wires_append, Finset.union_subset_iff]
  exact ⟨hh,
    ⟨⟨⟨⟨⟨⟨A109Research.clear_support, keepA9_cached_wires.trans ks⟩, A109Research.endpoint_support.1⟩,
      A109Research.middle_support⟩, ⟨A109Research.endpoint_support.2.1, keepA9_consumed_wires.trans ks⟩⟩,
      A109Research.clear_support⟩, A109Research.endpoint_support.2.2⟩⟩

theorem loopPCA9_physical : GatePhysical loopPCA9 := by
  have f := ReorderedPhysical.cached 9 A109Research.xs A109Research.ys A109Research.cs keepA9 ReorderedBPrefixResearch.cin
    (by rw [A109Research.raw_lengths.1]; decide) (by rw [A109Research.raw_lengths.2.1]; decide)
    (by rw [A109Research.raw_lengths.2.2]; decide)
    A109Research.raw_nd (fun q hq bad => A109Research.geometry.2.2 q (keepA9_sub q hq) (A109Research.c_in q bad))
  have n := notRegister_physical A109Research.ys
  simp only [loopPCA9, restA9, newIA9, ReorderedConsumedSub.consumed, gatePhysical_append]
  exact ⟨SignAHeadResources.physical,
    ⟨⟨⟨⟨⟨⟨A109LowEraseResearch.physical, f.1⟩, A109Research.endpoint_physical.2.1⟩,
      AAliasesResearch.physical⟩, ⟨A109Research.endpoint_physical.2.2.1, ⟨⟨n, f.2⟩, n⟩⟩⟩,
      A109LowEraseResearch.physical⟩, A109Research.endpoint_physical.2.2.2⟩⟩

theorem loopPairsA24_geom :
    (holesOf loopPairsA24 ++ hostsOf loopPairsA24).Nodup ∧
    holesOf loopPairsA24 = hs ++ H24_A_pad6 ∧
    (∀ q ∈ holesOf loopPairsA24, q ∈ K0.foldPad ∧ q ∉ K0.core.out) ∧
    (∀ q ∈ hostsOf loopPairsA24, q ∈ ReorderedAFixed.hs ∧ q ∈ ReorderedAFixed.hosts ∧
      q ∉ keepA9 ∧ q ∉ workTA ∧ q ∉ H24_A) := by
  have hnd : (holesOf loopPairsA24 ++ hostsOf loopPairsA24).Nodup :=
    PeakNodup.nodup_of_mask _ (by
      simp only [loopPairsA24, StairSqLoopA.pairs, StairSqLoopA.hostOf,
        show StairSqLoopA.hostDomain = hs from rfl, hs_lit, hsA_fast]; decide +kernel)
  have hfst : holesOf loopPairsA24 = hs ++ H24_A_pad6 := by
    simp only [loopPairsA24, holesOf, List.map_append,
      show (StairSqLoopA.pairs hs).map Prod.fst = hs from StairSqLoopA.pairs_fst hs]
    congr 1
  have hho : ∀ q ∈ holesOf loopPairsA24, q ∈ K0.foldPad ∧ q ∉ K0.core.out := by
    rw [hfst]; intro q hq
    exact (by rw [hs_lit, K0_eq]; decide +kernel :
      ∀ x ∈ hs ++ H24_A_pad6, x ∈ K0.foldPad ∧ x ∉ K0.core.out) q hq
  have hhs : ∀ q ∈ hostsOf loopPairsA24, q ∈ ReorderedAFixed.hs ∧ q ∈ ReorderedAFixed.hosts ∧
      q ∉ keepA9 ∧ q ∉ workTA ∧ q ∉ H24_A := by
    simp only [loopPairsA24, StairSqLoopA.pairs, StairSqLoopA.hostOf,
      show StairSqLoopA.hostDomain = hs from rfl, hs_lit, hsA_fast, hostsAFix_fast,
      keepA9, keepKA_fast, workTA_lit]; decide +kernel
  exact ⟨hnd, hfst, hho, hhs⟩

theorem loopA24_pairs_free : ∀ ab ∈ loopPairsA24, ab.2 ∉ wires loopPCA9 := by
  intro ab hab
  have hm := loopPairsA24_geom.2.2.2 ab.2 (List.mem_map.mpr ⟨ab, hab, rfl⟩)
  exact loopPCA9_off ab.2 hm.2.1 hm.2.2.1

theorem loopA24_support : wires loopA24 ⊆ A109Research.S := by
  intro q hq
  have sub := hostRename_support loopPairsA24 loopPCA9 loopPairsA24_geom.1 loopA24_pairs_free hq
  rcases Finset.mem_union.mp sub with h | h
  · exact loopPCA9_support (Finset.mem_sdiff.mp h).1
  · have hm := (loopPairsA24_geom.2.2.2 q (List.mem_toFinset.mp h)).2.1
    exact A109Research.raw_domain_in (Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_append.mpr (Or.inl hm))))

theorem loopA24_avoids_hs : ∀ q ∈ hs, q ∉ wires loopA24 := by
  intro q hq
  have h := hostRename_avoids loopPairsA24 loopPCA9 loopPairsA24_geom.1 loopA24_pairs_free
  rw [loopPairsA24_geom.2.1] at h; exact h q (List.mem_append_left _ hq)

theorem loopA24_avoids_workTA : ∀ q ∈ workTA, q ∉ wires loopA24 := by
  intro q hq bad
  have sub := hostRename_support loopPairsA24 loopPCA9 loopPairsA24_geom.1 loopA24_pairs_free bad
  rcases Finset.mem_union.mp sub with h | h
  · have hm : ∀ x ∈ workTA, x ∈ ReorderedAFixed.hosts := by rw [workTA_lit, hostsAFix_fast]; decide +kernel
    exact loopPCA9_off q (hm q hq) (keepA9_geometry.2.2.2.1 q hq) (Finset.mem_sdiff.mp h).1
  · exact (loopPairsA24_geom.2.2.2 q (List.mem_toFinset.mp h)).2.2.2.1 hq

theorem loopA24_avoids_H24A : ∀ q ∈ H24_A, q ∉ wires loopA24 := by
  intro q hq bad
  rcases List.mem_append.mp hq with hwD | hp6
  · have sub := hostRename_support loopPairsA24 loopPCA9 loopPairsA24_geom.1 loopA24_pairs_free bad
    rcases Finset.mem_union.mp sub with h | h
    · have hm : ∀ x ∈ H24_A_work17 ++ [5655], x ∈ ReorderedAFixed.hosts ∧ x ∈ evictA24 := by
        rw [hostsAFix_fast]; decide +kernel
      exact loopPCA9_off q (hm q hwD).1 (keepA9_geometry.2.2.2.2.1 q (hm q hwD).2) (Finset.mem_sdiff.mp h).1
    · exact (loopPairsA24_geom.2.2.2 q (List.mem_toFinset.mp h)).2.2.2.2 hq
  · have h := hostRename_avoids loopPairsA24 loopPCA9 loopPairsA24_geom.1 loopA24_pairs_free
    rw [loopPairsA24_geom.2.1] at h
    exact h q (List.mem_append_right _ hp6) bad

theorem loopA24_counts :
    toffoliCount loopA24 = toffoliCount A109SignResearch.loop + 103 ∧
    measurementCount loopA24 = measurementCount A109SignResearch.loop := by
  have hr := hostRename_counts loopPairsA24 loopPCA9
  have rel : toffoliCount loopPCA9 + 9 = toffoliCount StairSqLoopA.loopNC ∧
      measurementCount loopPCA9 = measurementCount StairSqLoopA.loopNC := by
    have cb := ReorderedGenericCache.count_balance 9 A109Research.xs A109Research.ys A109Research.cs keepA9 ReorderedBPrefixResearch.cin
      (by rw [A109Research.raw_lengths.1]; decide) (by rw [A109Research.raw_lengths.2.1]; decide) (by rw [A109Research.raw_lengths.2.2]; decide)
    rw [loopPCA9, restA9, rawFA9, newIA9, StairSqLoopA.loopNC, StairSqLoopA.suffixNC,
      A109Research.I, A109Research.rawI, A109Research.rawF, ReorderedConsumedSub.consumed, ReorderedConsumedSub.plain]
    simp only [toffoliCount_append, measurementCount_append]
    exact ⟨by omega, by omega⟩
  have nc := StairSqLoopA.loopNC_counts
  rw [loopA24, hr.1, hr.2]
  exact ⟨by omega, by omega⟩

theorem loopA24_slots : Challenge.gateSlots loopA24 = Challenge.gateSlots A109SignResearch.loop + 303 := by
  have hr := hostRename_slots loopPairsA24 loopPCA9
  have rel : Challenge.gateSlots loopPCA9 + 27 = Challenge.gateSlots StairSqLoopA.loopNC := by
    have sc := ReorderedSlots.cache 9 A109Research.xs A109Research.ys A109Research.cs keepA9 ReorderedBPrefixResearch.cin
      (by rw [A109Research.raw_lengths.1]; decide) (by rw [A109Research.raw_lengths.2.1]; decide)
      (by rw [A109Research.raw_lengths.2.2]; decide) keepA9_geometry.2.1
    rw [loopPCA9, restA9, rawFA9, newIA9, StairSqLoopA.loopNC, StairSqLoopA.suffixNC,
      A109Research.I, A109Research.rawI, A109Research.rawF, ReorderedConsumedSub.consumed, ReorderedConsumedSub.plain]
    simp only [Challenge.gateSlots_append]
    omega
  have nc := StairSqLoopA.loopNC_slots
  rw [loopA24, hr]
  omega

theorem loopA24_frame : A109SignResearch.DirectLoopFrame loopA24 := by
  have pcFrame : A109SignResearch.DirectLoopFrame loopPCA9 := by
    intro base hc hsum hV hP hd O hO s m hf
    have clean := ReorderedAFixed.L.squareFrame_clean ReorderedAFixed.hn base s.basis O hf hc
    have hz : ∀ u ∈ ReorderedAFixed.pad, s.basis u = false := by
      intro u hu; rcases accZ_mem ReorderedAFixed.L u ((FullPadDevelop.pad_sublist ReorderedAFixed.L).subset hu) with hu' | hu'
      · exact (regValue_zero _ _).mp clean.pad u hu'
      · exact (regValue_zero _ _).mp clean.work u (List.mem_of_mem_drop hu')
    have hb : ∀ u ∈ ReorderedAFixed.bank, s.basis u = false := fun u hu => (regValue_zero _ _).mp clean.pad u (List.mem_of_mem_take hu)
    have ha : regValue ReorderedAFixed.acc s.basis = 0 := A161Low4Ghost.ghostAcc_zero ReorderedAFixed.L s.basis clean
    have hhead : ∀ a b : List Bool, run SignAHead.head a s = run (ReorderedAHead.head ReorderedAFixed.acc ReorderedAFixed.pad ReorderedAFixed.bank ReorderedAFixed.L.core.cin ReorderedAFixed.src) b s :=
      fun a b => ReorderedFrameUnique.program_eq ReorderedAFixed.acc s.basis 0 ((2 ^ 138 - 48 * regValue ReorderedAFixed.src s.basis) % 2 ^ 138) _ _
        (SignAHead.frame s.basis hz hb clean.cin)
        (ReorderedAHead.head_triple ReorderedAFixed.acc ReorderedAFixed.pad ReorderedAFixed.bank ReorderedAFixed.L.core.cin ReorderedAFixed.src ReorderedAFixed.lengths.1 ReorderedAFixed.lengths.2.2.2.le ReorderedAFixed.fits s.basis hz hb clean.cin)
        s a b ⟨ha, fun _ _ => rfl⟩
    have eq := SignRetape.replace SignAHead.head (ReorderedAHead.head ReorderedAFixed.acc ReorderedAFixed.pad ReorderedAFixed.bank ReorderedAFixed.L.core.cin ReorderedAFixed.src) restA9 s m hhead
    have hheadEq : A109Research.head = ReorderedAHead.head ReorderedAFixed.acc ReorderedAFixed.pad ReorderedAFixed.bank ReorderedAFixed.L.core.cin ReorderedAFixed.src := rfl
    have hcoreEq : coreA9 = ReorderedAHead.head ReorderedAFixed.acc ReorderedAFixed.pad ReorderedAFixed.bank ReorderedAFixed.L.core.cin ReorderedAFixed.src ++ restA9 := by
      rw [coreA9, newFA9, restA9, hheadEq]
      have g (A B C D E F G H : Program) : (((A ++ B ++ C ++ D) ++ E ++ F) ++ (G ++ H)) = A ++ (B ++ C ++ D ++ E ++ F ++ G ++ H) := by simp only [List.append_assoc]
      exact g _ _ _ _ _ _ _ _
    have eq' : run loopPCA9 m s = run coreA9 (SignRetape.tape SignAHead.head (ReorderedAHead.head ReorderedAFixed.acc ReorderedAFixed.pad ReorderedAFixed.bank ReorderedAFixed.L.core.cin ReorderedAFixed.src) m) s := by
      rw [loopPCA9, hcoreEq]; exact eq
    exact ReorderedAFixed.transport _ s _ _ eq' (coreA9_frame base hc hsum hV hP hd O hO s _ hf)
  intro base hc hsum hV hP hd O hO s m hf
  have r := pcFrame base hc hsum hV hP hd O hO s m hf
  have hEq : run loopA24 m s = run loopPCA9 m s := by
    apply hostRename_run_eq loopPairsA24 loopPCA9 s m
    · intro ab hab
      have hg := loopPairsA24_geom.2.2.1 ab.1 (List.mem_map.mpr ⟨ab, hab, rfl⟩)
      exact (hf.2 ab.1 hg.2).trans ((regValue_zero _ _).mp hc.pad ab.1 hg.1)
    · intro ab hab
      have hhs := (loopPairsA24_geom.2.2.2 ab.2 (List.mem_map.mpr ⟨ab, hab, rfl⟩)).1
      exact (hf.2 _ (A161Low4FixedFold.hostClean base hc hd _ hhs).1).trans
        (A161Low4FixedFold.hostClean base hc hd _ hhs).2
    · intro ab hab
      have hg := loopPairsA24_geom.2.2.1 ab.1 (List.mem_map.mpr ⟨ab, hab, rfl⟩)
      exact (r.2.2 ab.1 hg.2).trans ((regValue_zero _ _).mp hc.pad ab.1 hg.1)
    · exact loopA24_pairs_free
  rw [hEq]; exact r

theorem bodyA24_wires_plain : wires bodyA24 ⊆ wires bodyA24Plain ∪ (K0.core.pad.take 49).toFinset := by
  have sp1 := directFold_rename_support foldPairsA24 (negP K0) (negP_count K0) foldPairsA24_geom.1 (fun ab hab => (foldPairsA24_geom.2.2.2.1 ab hab).2.2.1)
  have sp2 := directFold_rename_support foldPairsA24 (rot128F K0) (rot128F_count K0) foldPairsA24_geom.1 (fun ab hab => (foldPairsA24_geom.2.2.2.1 ab hab).2.2.1)
  rw [foldPairsA24_geom.2.2.1] at sp1 sp2
  intro q hq
  simp only [bodyA24, wires_append, Finset.mem_union] at hq
  rcases hq with (b | b | b) | b
  · rcases Finset.mem_union.mp (sp1 b) with h | h
    · exact Finset.mem_union_left _ (by simp only [bodyA24Plain, A109SignResearch.directBody, A109SignResearch.directRawBody, wires_append, Finset.mem_union]; left; left; exact (Finset.mem_sdiff.mp h).1)
    · exact Finset.mem_union_right _ h
  · rcases Finset.mem_union.mp (sp2 b) with h | h
    · exact Finset.mem_union_left _ (by simp only [bodyA24Plain, A109SignResearch.directBody, A109SignResearch.directRawBody, wires_append, Finset.mem_union]; left; right; left; exact (Finset.mem_sdiff.mp h).1)
    · exact Finset.mem_union_right _ h
  · exact Finset.mem_union_left _ (by simp only [bodyA24Plain, A109SignResearch.directBody, A109SignResearch.directRawBody, wires_append, Finset.mem_union]; left; right; right; exact b)
  · exact Finset.mem_union_left _ (by simp only [bodyA24Plain, A109SignResearch.directBody, wires_append, Finset.mem_union]; right; exact b)

theorem bodyA24_ok : BodyAOK bodyA24 := by
  have s0 := A109SignResearch.direct_body_support_S loopA24 loopA24_support
  have e0 := A109SignResearch.direct_body_eU_free_S loopA24 loopA24_support
  refine ⟨?_, ?_, ?_⟩
  · intro q hq; rcases Finset.mem_union.mp (bodyA24_wires_plain hq) with h | h
    · exact s0 h
    · exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_cons_of_mem _ (foldPairsA24_geom.2.2.2.2 q (by rw [foldPairsA24_geom.2.2.1]; exact List.mem_toFinset.mp h)).2.2.2.1))
  · intro bad; rcases Finset.mem_union.mp (bodyA24_wires_plain bad) with h | h
    · exact e0 h
    · exact (foldPairsA24_geom.2.2.2.2 _ (by rw [foldPairsA24_geom.2.2.1]; exact List.mem_toFinset.mp h)).2.1 rfl
  · intro base M hM hP hc hsum O hO hg hd s m hf
    have rawRef := A109SignResearch.direct_body_frame loopA24 loopA24_frame base M hM hP hc hsum O hO hg hd s m hf
    have views := accA_views K0 hwK base M hM hP
    have hv1 : K0.MeasuredFoldView base (negP K0) := views (.inl (negP K0)) (by simp [accAMix])
    have hv2 : K0.MeasuredFoldView base (rot128F K0) := views (.inl (rot128F K0)) (by simp [accAMix])
    have mc1 : measurementCount dF1A24 = measurementCount (directFoldQTq K0 (negP K0)) := (hostRename_counts foldPairsA24 (directFoldQTq K0 (negP K0))).2
    have mc2 : measurementCount dF2A24 = measurementCount (directFoldQTq K0 (rot128F K0)) := (hostRename_counts foldPairsA24 (directFoldQTq K0 (rot128F K0))).2
    have eq1 : run dF1A24 m s = run (directFoldQTq K0 (negP K0)) m s :=
      directFold_rename_run foldPairsA24 (negP K0) (negP_count K0) (negP_length K0 hwK) rfl rfl
        (fun ab hab => ⟨(foldPairsA24_geom.2.2.2.1 ab hab).1, (foldPairsA24_geom.2.2.2.1 ab hab).2.1⟩)
        (fun ab hab => ⟨(foldPairsA24_geom.2.2.2.1 ab hab).2.2.1, (foldPairsA24_geom.2.2.2.1 ab hab).2.2.2.1⟩)
        base hv1 hc O hO s m hf
    have hn := (List.nodup_cons.mp controlND).2
    have f1 := directFoldQ_frameTq K0 hwK hn base (negP K0) hv1 rfl hc (negP_length K0 hwK) rfl O hO s m hf
    have eq2 : run dF2A24 (m.drop (measurementCount (directFoldQTq K0 (negP K0)))) (run (directFoldQTq K0 (negP K0)) m s) =
        run (directFoldQTq K0 (rot128F K0)) (m.drop (measurementCount (directFoldQTq K0 (negP K0)))) (run (directFoldQTq K0 (negP K0)) m s) :=
      directFold_rename_run foldPairsA24 (rot128F K0) (rot128F_count K0) (rot128F_length K0 hwK) rfl rfl
        (fun ab hab => ⟨(foldPairsA24_geom.2.2.2.1 ab hab).1, (foldPairsA24_geom.2.2.2.1 ab hab).2.1⟩)
        (fun ab hab => ⟨(foldPairsA24_geom.2.2.2.1 ab hab).2.2.1, (foldPairsA24_geom.2.2.2.1 ab hab).2.2.2.1⟩)
        base hv2 hc _ (Nat.mod_lt _ (by norm_num [SquareReduction.p, SquareReduction.B, SquareReduction.c])) _ _ f1.2
    have bodyEq : run bodyA24 m s = run bodyA24Plain m s := by
      simp only [bodyA24, bodyA24Plain, A109SignResearch.directBody, A109SignResearch.directRawBody, la_eq_K0,
        ControlledBorrowResearch.run_cat, measurementCount_append, mc1, mc2]
      rw [eq1, eq2]
    rw [bodyEq]; exact rawRef

theorem bodyA24_avoids_workTA : ∀ q ∈ workTA, q ∉ wires bodyA24 := by
  intro q hq bad
  have hn := (List.nodup_cons.mp controlND).2
  have a1 := hostRename_avoids foldPairsA24 (directFoldQTq K0 (negP K0)) foldPairsA24_geom.1
    (fun ab hab => directFoldQ_free K0 hn (negP K0) (negP_count K0) ab.2 (by simp [directFree, (foldPairsA24_geom.2.2.2.1 ab hab).2.2.1]))
  have a2 := hostRename_avoids foldPairsA24 (directFoldQTq K0 (rot128F K0)) foldPairsA24_geom.1
    (fun ab hab => directFoldQ_free K0 hn (rot128F K0) (rot128F_count K0) ab.2 (by simp [directFree, (foldPairsA24_geom.2.2.2.1 ab hab).2.2.1]))
  rw [foldPairsA24_geom.2.1] at a1 a2
  simp only [bodyA24, wires_append, Finset.mem_union] at bad
  rcases bad with (b | b | b) | b
  · exact a1 q (List.mem_append_left _ hq) b
  · exact a2 q (List.mem_append_left _ hq) b
  · exact loopA24_avoids_workTA q hq b
  · exact (by rw [workTA_lit, K0_eq]; decide +kernel : ∀ x ∈ workTA, x ≠ K0.core.cin) q hq (Finset.mem_singleton.mp (padding_wires 7 K0.core.cin b))

theorem bodyA24_avoids_H24A : ∀ q ∈ H24_A, q ∉ wires bodyA24 := by
  intro q hq bad
  have hn := (List.nodup_cons.mp controlND).2
  have a1 := hostRename_avoids foldPairsA24 (directFoldQTq K0 (negP K0)) foldPairsA24_geom.1
    (fun ab hab => directFoldQ_free K0 hn (negP K0) (negP_count K0) ab.2 (by simp [directFree, (foldPairsA24_geom.2.2.2.1 ab hab).2.2.1]))
  have a2 := hostRename_avoids foldPairsA24 (directFoldQTq K0 (rot128F K0)) foldPairsA24_geom.1
    (fun ab hab => directFoldQ_free K0 hn (rot128F K0) (rot128F_count K0) ab.2 (by simp [directFree, (foldPairsA24_geom.2.2.2.1 ab hab).2.2.1]))
  rw [foldPairsA24_geom.2.1] at a1 a2
  have sp1 := directFold_rename_support foldPairsA24 (negP K0) (negP_count K0) foldPairsA24_geom.1 (fun ab hab => (foldPairsA24_geom.2.2.2.1 ab hab).2.2.1)
  have sp2 := directFold_rename_support foldPairsA24 (rot128F K0) (rot128F_count K0) foldPairsA24_geom.1 (fun ab hab => (foldPairsA24_geom.2.2.2.1 ab hab).2.2.1)
  have dF_in_K0 (f : MeasuredSquareFold) (hc : ∀ x, f.src.count x ≤ K0.core.product.count x) :
      wires (directFoldQTq K0 f) ⊆ K0.wires.toFinset := by
    intro x hx
    have h1 := List.count_pos_iff.mpr (List.mem_toFinset.mp (directFoldQ_supportTq K0 f hx))
    have h2 := hc x
    simp only [directWires, List.count_append, List.count_cons, List.count_nil] at h1
    exact List.mem_toFinset.mpr (List.count_pos_iff.mp (by
      simp only [CuccaroStreamedSquareWideLayout.wires, CuccaroStreamedSquareLayout.wires,
        List.count_append, List.count_cons, List.count_nil]; omega))
  have hpad6_in : ∀ x ∈ H24_A_pad6, x ∈ K0.foldPad := by rw [K0_eq]; decide +kernel
  simp only [bodyA24, wires_append, Finset.mem_union] at bad
  rcases bad with (b | b | b) | b
  · rcases List.mem_append.mp hq with hwD | hp6
    · rcases List.mem_append.mp hwD with hw | hD
      · exact a1 q (List.mem_append_right _ hw) b
      · have hDeq : q = D0 := by rw [List.mem_singleton.mp hD, D0_eq]
        subst hDeq
        rcases Finset.mem_union.mp (sp1 b) with h | h
        · exact (B3CarryPort.pool1540_facts L0 hw0 hn0).1 (List.mem_cons_of_mem G0 (List.mem_toFinset.mp (dF_in_K0 (negP K0) (negP_count K0) (Finset.mem_sdiff.mp h).1)))
        · exact (foldPairsA24_geom.2.2.2.2 _ (List.mem_toFinset.mp h)).2.2.1 hq
    · rcases Finset.mem_union.mp (sp1 b) with h | h
      · exact directFoldQ_holes K0 hn (negP K0) (negP_count K0) H24_A_pad6 hpad6_in q hp6 (Finset.mem_sdiff.mp h).1
      · exact (foldPairsA24_geom.2.2.2.2 q (List.mem_toFinset.mp h)).2.2.1 hq
  · rcases List.mem_append.mp hq with hwD | hp6
    · rcases List.mem_append.mp hwD with hw | hD
      · exact a2 q (List.mem_append_right _ hw) b
      · have hDeq : q = D0 := by rw [List.mem_singleton.mp hD, D0_eq]
        subst hDeq
        rcases Finset.mem_union.mp (sp2 b) with h | h
        · exact (B3CarryPort.pool1540_facts L0 hw0 hn0).1 (List.mem_cons_of_mem G0 (List.mem_toFinset.mp (dF_in_K0 (rot128F K0) (rot128F_count K0) (Finset.mem_sdiff.mp h).1)))
        · exact (foldPairsA24_geom.2.2.2.2 _ (List.mem_toFinset.mp h)).2.2.1 hq
    · rcases Finset.mem_union.mp (sp2 b) with h | h
      · exact directFoldQ_holes K0 hn (rot128F K0) (rot128F_count K0) H24_A_pad6 hpad6_in q hp6 (Finset.mem_sdiff.mp h).1
      · exact (foldPairsA24_geom.2.2.2.2 q (List.mem_toFinset.mp h)).2.2.1 hq
  · exact loopA24_avoids_H24A q hq b
  · exact (by rw [K0_eq]; decide +kernel : ∀ x ∈ H24_A, x ≠ K0.core.cin) q hq (Finset.mem_singleton.mp (padding_wires 7 K0.core.cin b))

theorem bodyA24_avoids_hs : ∀ q ∈ hs, q ∉ wires bodyA24 := by
  intro q hq bad
  rcases Finset.mem_union.mp (bodyA24_wires_plain bad) with h | h
  · exact A109SignResearch.direct_body_holes loopA24 hs (fun x hx => (StairSqLoopA.holes_geometry44.2.1 x hx).1) loopA24_avoids_hs q hq h
  · exact (foldPairsA24_geom.2.2.2.2 q (by rw [foldPairsA24_geom.2.2.1]; exact List.mem_toFinset.mp h)).1 hq

private theorem e0_dis_bodyA24 : ∀ q ∈ E0, q ∉ wires bodyA24 := fun q hq hw => by
  have hs' := bodyA24_ok.support hw
  rcases Finset.mem_insert.mp hs' with rfl | hmem
  · exact (by rw [E0_eq, D0_eq]; decide +kernel : D0 ∉ E0) hq
  · exact hext.away q hq (List.mem_toFinset.mp hmem)

theorem bodyA24_physical : GatePhysical bodyA24 := by
  have p0 := A109SignResearch.direct_body_physical loopA24 (hostRename_physical _ _ loopPCA9_physical)
  simp only [A109SignResearch.directBody, A109SignResearch.directRawBody, gatePhysical_append] at p0
  simp only [bodyA24, dF1A24, dF2A24, gatePhysical_append]
  exact ⟨⟨hostRename_physical _ _ p0.1.1, ⟨hostRename_physical _ _ p0.1.2.1, p0.1.2.2⟩⟩, p0.2⟩

theorem bodyA24_counts :
    toffoliCount bodyA24 = toffoliCount A109SignResearch.body + 103 ∧
    measurementCount bodyA24 = measurementCount A109SignResearch.body := by
  have c0 := A109SignResearch.direct_body_counts loopA24
  have cl := loopA24_counts
  have r1 := hostRename_counts foldPairsA24 (directFoldQTq K0 (negP K0))
  have r2 := hostRename_counts foldPairsA24 (directFoldQTq K0 (rot128F K0))
  have eqT : toffoliCount bodyA24 = toffoliCount (A109SignResearch.directBody loopA24) := by
    simp only [bodyA24, dF1A24, dF2A24, A109SignResearch.directBody, A109SignResearch.directRawBody, la_eq_K0,
      toffoliCount_append, r1.1, r2.1]
  have eqM : measurementCount bodyA24 = measurementCount (A109SignResearch.directBody loopA24) := by
    simp only [bodyA24, dF1A24, dF2A24, A109SignResearch.directBody, A109SignResearch.directRawBody, la_eq_K0,
      measurementCount_append, r1.2, r2.2]
  rw [eqT, eqM]
  exact ⟨by omega, by omega⟩

theorem bodyA24_slots : Challenge.gateSlots bodyA24 + 721 = Challenge.gateSlots A109SignResearch.body := by
  have s0 := A109SignResearch.direct_body_slots loopA24
  have sl := loopA24_slots
  have r1 := hostRename_slots foldPairsA24 (directFoldQTq K0 (negP K0))
  have r2 := hostRename_slots foldPairsA24 (directFoldQTq K0 (rot128F K0))
  have eqS : Challenge.gateSlots bodyA24 = Challenge.gateSlots (A109SignResearch.directBody loopA24) := by
    simp only [bodyA24, dF1A24, dF2A24, A109SignResearch.directBody, A109SignResearch.directRawBody, la_eq_K0,
      Challenge.gateSlots_append, r1, r2]
  rw [eqS]
  omega

/-! ### Odd-word Branch A (`brAo24`) and 0-T swap onto `allowedWires \ omit24Pre` (`brAo24_swapped`) -/

def cfgAo24 : SplitCfg := { cfgA24 with src := SquareOdd.srcA }
def cfgAt24 : SplitCfg := { cfgA24 with src := SquareOdd.srcT }
def brA24 : Program := withSplitPark cfgA24 120 SquareOdd.parkA8 bodyA24
def brAt24 : Program := withSplitPark cfgAt24 120 SquareOdd.parkA8 bodyA24
def brAo24 : Program := withSplitPark cfgAo24 120 SquareOdd.parkA8 bodyA24

theorem cfgAt24_valid : CfgValid cfgAt24 :=
  ⟨cfgA24_valid.hn, cfgA24_valid.realNd, cfgA24_valid.realLt, cfgA24_valid.realAllowed, cfgA24_valid.bankLen,
    cfgA24_valid.dstLen, cfgA24_valid.sLen, cfgA24_valid.tLen, cfgA24_valid.z4Len, cfgA24_valid.carryLen,
    cfgA24_valid.padLen, cfgA24_valid.t1Len, cfgA24_valid.t2Len, cfgA24_valid.t5Len⟩

theorem cfgAo24_valid : CfgValid cfgAo24 :=
  ⟨cfgA24_valid.hn, cfgA24_valid.realNd, cfgA24_valid.realLt, cfgA24_valid.realAllowed, cfgA24_valid.bankLen,
    cfgA24_valid.dstLen, cfgA24_valid.sLen, cfgA24_valid.tLen, cfgA24_valid.z4Len, cfgA24_valid.carryLen,
    cfgA24_valid.padLen, cfgA24_valid.t1Len, cfgA24_valid.t2Len, cfgA24_valid.t5Len⟩

private theorem cfgA24_real_lt (q : Wire) (hq : q ∈ cfgA24.realAll) : q < 20000 := cfgA24_valid.realLt q hq
private theorem cfgA24_dst_real (q : Wire) (hq : q ∈ cfgA24.dst) : q ∈ cfgA24.realAll := by
  unfold SplitCfg.realAll; simp only [List.mem_cons, List.mem_append]; tauto
private theorem cfgA24_live_real (q : Wire) (hq : q ∈ cfgA24.liveT) : q ∈ cfgA24.realAll := by
  unfold SplitCfg.liveT at hq; unfold SplitCfg.realAll; simp only [List.mem_cons, List.mem_append] at hq ⊢; tauto
private theorem cfgA24_sc_real (q : Wire) (hq : q ∈ cfgA24.cleanScratch) : q ∈ cfgA24.realAll := by
  unfold SplitCfg.cleanScratch at hq; unfold SplitCfg.realAll
  simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hq ⊢; tauto

private theorem cfgAt24_geom :
    118 + (ParkCopy10.hosts10 E0 (ControlLoan1589BFFold.eU K0)).length = cfgAt24.n ∧
    cfgAt24.src.length = cfgAt24.n ∧
    (ParkCopy10.hosts10 E0 (ControlLoan1589BFFold.eU K0)).Nodup ∧
    (∀ h ∈ ParkCopy10.hosts10 E0 (ControlLoan1589BFFold.eU K0), h ∈ E0 ∨ h = ControlLoan1589BFFold.eU K0) ∧
    (∀ h ∈ ParkCopy10.hosts10 E0 (ControlLoan1589BFFold.eU K0), h ∉ cfgAt24.bank ∧ h ∉ cfgAt24.src ∧ h ∉ cfgAt24.dst ∧
      h ∉ K0.core.out ∧ h ≠ 4834 ∧ h ≠ 5093 ∧ h ≠ 4875 ∧ h ≠ 5478) ∧
    G0 ∉ ParkCopy10.hosts10 E0 (ControlLoan1589BFFold.eU K0) ∧
    (G0 :: cfgAt24.src ++ cfgAt24.bank).Nodup ∧
    (∀ q ∈ E0, q ∉ cfgAt24.bank) ∧
    (∀ q ∈ cfgAt24.workT, q ∈ K0.core.work) ∧
    (∀ q ∈ cfgAt24.liveT, (q ∈ E0 ∨ q ∈ cfgAt24.workT) ∧ q ∉ cfgAt24.bank ∧ q ∉ cfgAt24.src ∧ q ∉ K0.core.out) ∧
    (∀ q ∈ cfgAt24.cleanScratch, (q ∈ K0.foldPad ∨ q ∈ K0.core.work) ∧ q ∉ cfgAt24.bank ∧ q ∉ cfgAt24.src ∧
      q ∉ K0.core.out ∧ q ∉ ParkCopy10.hosts10 E0 (ControlLoan1589BFFold.eU K0)) ∧
    (∀ q ∈ cfgAt24.dst, q ∉ cfgAt24.bank ∧ q ∉ cfgAt24.src ∧ q ∉ K0.core.out) ∧
    (∀ q ∈ cfgAt24.bank, q ∉ K0.core.out) ∧
    (∀ q ∈ cfgAt24.src, q ∉ K0.core.out) ∧
    (G0 ∉ cfgAt24.bank ∧ G0 ∉ cfgAt24.dst ∧ G0 ∉ cfgAt24.liveT ∧ G0 ∉ cfgAt24.cleanScratch ∧ G0 ∉ K0.core.out) ∧
    LowZero18Square.cacheWire K0 cfgAt24.dst = cfgAt24.dst.headD 0 ∧
    (E0.getD 130 0 ∉ cfgAt24.dst ∧ E0.getD 130 0 ∉ cfgAt24.liveT ∧ E0.getD 131 0 ∉ cfgAt24.dst ∧ E0.getD 131 0 ∉ cfgAt24.liveT ∧
      ControlLoan1589BFFold.eU K0 ∉ cfgAt24.dst ∧ ControlLoan1589BFFold.eU K0 ∉ cfgAt24.liveT) ∧
    (cfgAt24.T5.getD 0 0 = E0.getD 231 0 ∧ cfgAt24.T5.getD 66 0 = E0.getD 298 0 ∧ cfgAt24.T5.getD 67 0 = E0.getD 299 0) := by
  have g := cfgA24_geom
  have srcSub : ∀ q ∈ cfgAt24.src, q = SquareOdd.tW ∨ q ∈ cfgA24.src := by
    intro q hq; rcases List.mem_cons.mp hq with h | h
    · exact Or.inl h
    · exact Or.inr (List.mem_of_mem_tail h)
  refine ⟨g.1, SquareOdd.srcT_len, g.2.2.1, g.2.2.2.1, ?_, g.2.2.2.2.2.1, ?_, g.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.1, ?_, ?_, ?_,
    g.2.2.2.2.2.2.2.2.2.2.2.2.1, ?_, g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  · intro h hh
    have a := g.2.2.2.2.1 h hh
    exact ⟨a.1, SquareOdd.notin_srcT h (SquareOdd.hosts10_lt h hh) a.2.1, a.2.2⟩
  · exact SquareOdd.cfgAt_geom.2.2.2.2.2.2.1
  · intro q hq
    have a := g.2.2.2.2.2.2.2.2.2.1 q hq
    exact ⟨a.1, a.2.1, SquareOdd.notin_srcT q (cfgA24_real_lt q (cfgA24_live_real q hq)) a.2.2.1, a.2.2.2⟩
  · intro q hq
    have a := g.2.2.2.2.2.2.2.2.2.2.1 q hq
    exact ⟨a.1, a.2.1, SquareOdd.notin_srcT q (cfgA24_real_lt q (cfgA24_sc_real q hq)) a.2.2.1, a.2.2.2⟩
  · intro q hq
    have a := g.2.2.2.2.2.2.2.2.2.2.2.1 q hq
    exact ⟨a.1, SquareOdd.notin_srcT q (cfgA24_real_lt q (cfgA24_dst_real q hq)) a.2.1, a.2.2⟩
  · intro q hq hout
    rcases srcSub q hq with rfl | h
    · exact SquareOdd.tW_ne_of_lt SquareOdd.tW (SquareOdd.out_lt SquareOdd.tW hout) rfl
    · exact g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 q h hout

theorem brAt24_frame (t : State) (m : List Bool) (pre : BranchPre t) :
    (run brAt24 m t).phase = t.phase ∧
    regValue K0.core.out (run brAt24 m t).basis =
      A161Low4Offsets.resAFlow ((if t.basis G0 then regValue SquareOdd.srcT t.basis else 0) ^ 2)
        (regValue K0.core.out t.basis) (t.basis G0) ∧
    ∀ q, q ∉ K0.core.out → (run brAt24 m t).basis q = t.basis q := by
  have g := cfgAt24_geom
  have h128 : regValue SquareOdd.srcT t.basis < 2 ^ 128 := by
    have := regValue_lt SquareOdd.srcT t.basis
    rwa [SquareOdd.srcT_len] at this
  let M := if t.basis G0 then regValue SquareOdd.srcT t.basis else 0
  let O := regValue K0.core.out t.basis
  let V := A161Low4Offsets.resAFlow (M ^ 2) O (t.basis G0)
  have hMlt : M < 2 ^ 128 := by dsimp only [M]; split_ifs <;> omega
  have hNew := withSplitPark_correct cfgAt24 cfgAt24_valid 120 parkHostsA8 bodyA24 V
    (by rw [parkHostsA8_length]; rfl) (by decide) g.2.1 (g.2.2.1.sublist parkHostsA8_sub)
    (fun h hh => g.2.2.2.1 h (parkHostsA8_sub.subset hh))
    (fun h hh => (g.2.2.2.2.1 h (parkHostsA8_sub.subset hh)).1) (fun h hh => (g.2.2.2.2.1 h (parkHostsA8_sub.subset hh)).2.1)
    (fun h hh => (g.2.2.2.2.1 h (parkHostsA8_sub.subset hh)).2.2.1) (fun h hh => (g.2.2.2.2.1 h (parkHostsA8_sub.subset hh)).2.2.2.1)
    (fun hh => g.2.2.2.2.2.1 (parkHostsA8_sub.subset hh)) (fun h hh => (g.2.2.2.2.1 h (parkHostsA8_sub.subset hh)).2.2.2.2) g.2.2.2.2.2.2.1 g.2.2.2.2.2.2.2.1
    (fun q hq => Or.inl (g.2.2.2.2.2.2.2.2.1 q hq)) e0_dis_bodyA24 bodyA24_avoids_workTA (fun _ => bodyA24_ok.eUfree)
    (fun q hq => (g.2.2.2.2.2.2.2.2.2.1 q hq).1) (fun q hq => (g.2.2.2.2.2.2.2.2.2.1 q hq).2.1)
    (fun q hq => (g.2.2.2.2.2.2.2.2.2.1 q hq).2.2.1) (fun q hq => (g.2.2.2.2.2.2.2.2.2.1 q hq).2.2.2)
    (fun q hq => (g.2.2.2.2.2.2.2.2.2.2.1 q hq).1) (fun q hq => (g.2.2.2.2.2.2.2.2.2.2.1 q hq).2.1)
    (fun q hq => (g.2.2.2.2.2.2.2.2.2.2.1 q hq).2.2.1) (fun q hq => (g.2.2.2.2.2.2.2.2.2.2.1 q hq).2.2.2.1)
    (fun q hq hp => (g.2.2.2.2.2.2.2.2.2.2.1 q hq).2.2.2.2 (parkHostsA8_sub.subset hp))
    (fun q hq => (g.2.2.2.2.2.2.2.2.2.2.2.1 q hq).1) (fun q hq => (g.2.2.2.2.2.2.2.2.2.2.2.1 q hq).2.1)
    (fun q hq => (g.2.2.2.2.2.2.2.2.2.2.2.1 q hq).2.2) g.2.2.2.2.2.2.2.2.2.2.2.2.1 g.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (fun s0 m0 hd0 hT0 hSc0 hi0 heu0 he0 =>
      cfg128_zeros cfgAt24 cfgAt24_valid rfl g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (by simp [SplitCfg.T, cfgAt24, cfgA24, List.take_take]) rfl rfl _
        (fun h hh => by simp only [parkHostsA8, List.mem_append, List.mem_singleton] at hh; exact hh)
        ⟨g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1, g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1⟩
        ⟨g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.1, g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1⟩
        ⟨g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2⟩
        s0 m0 hd0 hT0 hSc0 hi0 heu0 he0)
    t m pre.clean
    ((regValue_zero _ _).mpr (fun q hq => (regValue_zero _ _).mp pre.prod0 q (List.mem_of_mem_take hq)))
    pre.ext0 pre.d0 (fun _ => eU_zero_of_prod0 t.basis pre.prod0)
    (fun t' m' hdst hkeep => by
      have h256_dis : ∀ q ∈ K0.foldPad ++ K0.core.work ++ [K0.core.productHigh, K0.core.outHigh, K0.core.workHigh,
          K0.core.cin, K0.core.normFlag, K0.core.modFlag, K0.core.product.getD 256 0, K0.core.product.getD 257 0,
          K0.core.sumCarry, D0, G0], q ∉ cfgA24.dst :=
        StairSquareBChecks.LT48B.disj_of_maskL _ _ (by rw [cfgA24_fast, K0_eq, D0_eq, G0_eq]; decide +kernel)
      have h256_in : K0.core.product.getD 256 0 ∈ K0.core.product ∧ K0.core.product.getD 257 0 ∈ K0.core.product :=
        ⟨DiagSq.getD_in _ 256 (by rw [hwK.core.product]; decide), DiagSq.getD_in _ 257 (by rw [hwK.core.product]; decide)⟩
      have hprod : regValue K0.core.product t'.basis = M ^ 2 := by
        rw [prod_eq_of_take256 t'.basis
          ((hkeep _ (h256_dis _ (by simp))).trans ((regValue_zero _ _).mp pre.prod0 _ h256_in.1))
          ((hkeep _ (h256_dis _ (by simp))).trans ((regValue_zero _ _).mp pre.prod0 _ h256_in.2))]
        exact hdst
      have hpc : K0.PairClean t'.basis := ⟨
        (regValue_congr _ _ _ (fun q hq => hkeep q (h256_dis q (by simp [hq])))).trans pre.clean.pad,
        (regValue_congr _ _ _ (fun q hq => hkeep q (h256_dis q (by simp [hq])))).trans pre.clean.work,
        (hkeep _ (h256_dis _ (by simp))).trans pre.clean.productHigh,
        (hkeep _ (h256_dis _ (by simp))).trans pre.clean.outHigh,
        (hkeep _ (h256_dis _ (by simp))).trans pre.clean.workHigh,
        (hkeep _ (h256_dis _ (by simp))).trans pre.clean.cin,
        (hkeep _ (h256_dis _ (by simp))).trans pre.clean.normFlag,
        (hkeep _ (h256_dis _ (by simp))).trans pre.clean.modFlag⟩
      have hG : t'.basis G0 = t.basis G0 := hkeep G0 (h256_dis _ (by simp))
      have hout : regValue K0.core.out t'.basis = O :=
        regValue_congr _ _ _ (fun q hq => hkeep q (fun hd => (g.2.2.2.2.2.2.2.2.2.2.2.1 q hd).2.2 hq))
      have hfr := bodyA24_ok.frame t'.basis M hMlt hprod hpc ((hkeep _ (h256_dis _ (by simp))).trans pre.sum0) O pre.outLt
        (fun hg => by rw [hG] at hg; simp [M, hg]) ((hkeep _ (h256_dis _ (by simp))).trans pre.d0)
        t' m' ⟨hout, fun _ _ => rfl⟩
      rw [hG] at hfr
      exact ⟨hfr.1, hfr.2.1, hfr.2.2⟩)
  exact ⟨hNew.1, hNew.2.1, hNew.2.2⟩

theorem bodyA24_normFlag : (4761 : Wire) ∉ wires bodyA24 := by
  have hplain := (arena_of_ss_avoids_4761 bodyA24Plain bodyCPlain
    (A109SignResearch.direct_body_coarse_S loopA24 loopA24_support)
    (A109SignResearch.direct_body_fine_S loopA24 loopA24_support)
    bodyCPlain_fine).1
  have hpad : (4761 : Wire) ∉ K0.core.pad.take 49 := by rw [K0_eq]; decide +kernel
  intro bad
  rcases Finset.mem_union.mp (bodyA24_wires_plain bad) with h | h
  · exact hplain h
  · exact hpad (List.mem_toFinset.mp h)

theorem brAo24_wires : ∀ q ∈ wires brAo24, q ∈ allowedWires ∧ q ∉ H24_A := by
  have hBodyAll : wires (renameProgram (LowZero18Square.foldPerm K0 E0) (R2SqEp760.bodySwap K0 E0 bodyA24)) ⊆
      allowedWires.toFinset :=
    body_swap_allowed bodyA24 bodyA24_ok.support bodyA24_avoids_hs e0_dis_bodyA24 bodyA24_normFlag
  have hBodyAv : ∀ q ∈ H24_A, q ∉ wires (renameProgram (LowZero18Square.foldPerm K0 E0) (R2SqEp760.bodySwap K0 E0 bodyA24)) :=
    body_swap_avoids bodyA24 H24_A bodyA24_avoids_H24A (by decide +kernel)
  have hParkAll : ∀ q ∈ parkHostsA8, q ∈ allowedWires :=
    sub_allowedWires _
      (StairSquareBChecks.LT48B.sub_of_maskL _ _ (by simp only [parkHostsA8, parkHostsB7, K0_eq, E0_eq, G0_eq, D0_eq]; decide +kernel))
      (StairSquareBChecks.LT48B.disj_of_maskL _ _ (by simp only [parkHostsA8, parkHostsB7, K0_eq, E0_eq, hs_lit]; decide +kernel))
  have hCacheAll : LowZero18Square.cacheWire K0 cfgAo24.dst ∈ allowedWires :=
    sub_allowedWires [LowZero18Square.cacheWire K0 cfgAo24.dst]
      (StairSquareBChecks.LT48B.sub_of_maskL _ _ (by simp only [cfgAo24, cfgA24_fast, K0_eq, E0_eq, G0_eq, D0_eq]; decide +kernel))
      (StairSquareBChecks.LT48B.disj_of_maskL _ _ (by simp only [cfgAo24, cfgA24_fast, K0_eq, hs_lit]; decide +kernel))
      _ List.mem_cons_self
  have hAll : wires brAo24 ⊆ allowedWires.toFinset := by
    have hs' := withSplitPark_support_aux cfgAo24 cfgAo24_valid 120 parkHostsA8 bodyA24
      SquareOdd.srcA_allowed hParkAll hCacheAll
    exact hs'.trans (Finset.union_subset hBodyAll (Finset.Subset.refl _))
  have hAv : ∀ q ∈ H24_A, q ∉ wires brAo24 :=
    withSplitPark_avoids cfgAo24 cfgAo24_valid 120 parkHostsA8 bodyA24 H24_A
      cfgA24_avoids_H24A
      (by intro q hq; have hc : SquareOdd.srcA.all (fun x => !H24_A.contains x) = true := by
            rw [SquareOdd.srcA_lit, SquareOdd.G0_val]; decide +kernel
          have h := List.all_eq_true.mp hc q hq
          simpa using h)
      (by intro q hq; have hc : parkHostsA8.all (fun x => !H24_A.contains x) = true := by
            simp only [parkHostsA8, parkHostsB7, K0_eq, E0_eq]; decide +kernel
          have h := List.all_eq_true.mp hc q hq
          simpa using h)
      (by rw [SquareOdd.G0_val]; decide +kernel)
      (by rw [cfgAo24, cfgA24_fast, K0_eq]; decide +kernel)
      hBodyAv
  exact fun q hq => ⟨List.mem_toFinset.mp (hAll hq), fun hm => hAv q hm hq⟩

private def restA24W : Program :=
  ParkCopy.dummies parkHostsA8 ++ ParkCopy.move (cfgA24.bank.drop 120) parkHostsA8 ++
  renameProgram (LowZero18Square.foldPerm K0 E0) (R2SqEp760.bodySwap K0 E0 bodyA24) ++
  CachedSquareCopy.copy G0 (LowZero18Square.cacheWire K0 cfgA24.dst) (SquareOdd.srcA.take 120) (cfgA24.bank.take 120) ++
  ParkCopy.move parkHostsA8 (cfgA24.bank.drop 120) ++ cfgA24.clear

private theorem brAo24_split : brAo24 = (((SquareOdd.pAo ++ cfgA24.make) ++ SquareOdd.pE1o) ++ restA24W) ++ SquareOdd.pEo := by
  simp only [brAo24, withSplitPark, SquareOdd.pAo, SquareOdd.pE1o, SquareOdd.pEo, restA24W, SquareOdd.parkA8_eq, List.append_assoc]; rfl

private theorem brAt24_split : brAt24 = (((SquareOdd.pAt ++ cfgA24.make) ++ SquareOdd.pE1t) ++ restA24W) ++ SquareOdd.pEt := by
  have hc : CachedSquareCopy.copy G0 (LowZero18Square.cacheWire K0 cfgA24.dst) (SquareOdd.srcT.take 120) (cfgA24.bank.take 120) =
      CachedSquareCopy.copy G0 (LowZero18Square.cacheWire K0 cfgA24.dst) (SquareOdd.srcA.take 120) (cfgA24.bank.take 120) := by
    simp only [SquareOdd.srcT, SquareOdd.srcA, List.take_succ_cons]; exact SquareOdd.cached_head _ _ _ _ _ _
  simp only [brAt24, withSplitPark, SquareOdd.pAt, SquareOdd.pE1t, SquareOdd.pEt, restA24W, SquareOdd.parkA8_eq, List.append_assoc]
  rw [← hc]; rfl

private theorem brA24_split : brA24 =
    (((copyRegister (some G0) K0.core.low cfgA24.bank ++ cfgA24.make) ++
      eraseMask G0 (K0.core.low.take 120) (cfgA24.bank.take 120)) ++ restA24W) ++ eraseMask G0 K0.core.low cfgA24.bank := by
  have hc : CachedSquareCopy.copy G0 (LowZero18Square.cacheWire K0 cfgA24.dst) (K0.core.low.take 120) (cfgA24.bank.take 120) =
      CachedSquareCopy.copy G0 (LowZero18Square.cacheWire K0 cfgA24.dst) (SquareOdd.srcA.take 120) (cfgA24.bank.take 120) := by
    rw [SquareOdd.low_cons]; simp only [SquareOdd.srcA, SquareOdd.low_cons, List.tail_cons, List.take_succ_cons]
    exact SquareOdd.cached_head _ _ _ _ _ _
  simp only [brA24, withSplitPark, restA24W, SquareOdd.parkA8_eq, List.append_assoc]
  rw [← hc]; rfl

private theorem brAo24_lt : ∀ q ∈ wires brAo24, q < 20000 :=
  fun q hq => SquareOdd.allowed_lt q (brAo24_wires q hq).1

private theorem makeA24_free : SquareOdd.tW ∉ wires cfgA24.make ∧ G0 ∉ wires cfgA24.make := by
  have hs' := (cfg_support cfgA24 cfgA24_valid).1
  have hG0R : G0 ∉ cfgA24.realAll := by
    have g := cfgA24_geom.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    intro h
    rcases SquareOdd.real_split cfgA24 G0 h with h | h | h | h | h
    · exact SquareOdd.G0_ne_cin h
    · exact g.1 h
    · exact g.2.1 h
    · exact g.2.2.1 h
    · exact g.2.2.2.1 h
  exact ⟨fun h => SquareOdd.tW_ne_of_lt SquareOdd.tW (cfgA24_real_lt SquareOdd.tW (List.mem_toFinset.mp (hs' h))) rfl,
    fun h => hG0R (List.mem_toFinset.mp (hs' h))⟩

private theorem restA24W_tW : SquareOdd.tW ∉ wires restA24W := by
  intro h
  have hsub : wires restA24W ⊆ wires brAo24 := by
    rw [brAo24_split]; intro q hq; simp only [wires_append, Finset.mem_union]; tauto
  exact SquareOdd.tW_ne_of_lt SquareOdd.tW (brAo24_lt SquareOdd.tW (hsub h)) rfl

private theorem brAo24_sim (r : State) (m : List Bool) (pre : BranchPre r) :
    pullState SquareOdd.fA (run brAo24 m r) = run brAt24 m (pullState SquareOdd.fA r) := by
  have preU : BranchPre (pullState SquareOdd.fA r) :=
    SquareOdd.pre_congr r _ rfl (fun q hq => SquareOdd.pull_fA_basis r q (SquareOdd.tW_ne_of_lt q hq)) pre
  have fin := brAt24_frame (pullState SquareOdd.fA r) m preU
  have cA : measurementCount SquareOdd.pAo = measurementCount SquareOdd.pAt := by
    rw [SquareOdd.pAo_eq]; exact (renameProgram_counts _ _).2
  have cE1 : measurementCount SquareOdd.pE1o = measurementCount SquareOdd.pE1t := by
    rw [SquareOdd.pE1o_eq]; exact (renameProgram_counts _ _).2
  rw [brAo24_split, brAt24_split]
  rw [brAt24_split] at fin
  obtain ⟨x4, m5, e5o, e5t⟩ := SquareOdd.kseq2 (((SquareOdd.pAo ++ cfgA24.make) ++ SquareOdd.pE1o) ++ restA24W)
    (((SquareOdd.pAt ++ cfgA24.make) ++ SquareOdd.pE1t) ++ restA24W)
    SquareOdd.pEo SquareOdd.pEt (by simp only [measurementCount_append, cA, cE1]) m r (pullState SquareOdd.fA r)
  obtain ⟨x3, m4, e4o, e4t⟩ := SquareOdd.kseq2 ((SquareOdd.pAo ++ cfgA24.make) ++ SquareOdd.pE1o)
    ((SquareOdd.pAt ++ cfgA24.make) ++ SquareOdd.pE1t) restA24W restA24W
    (by simp only [measurementCount_append, cA, cE1]) x4 r (pullState SquareOdd.fA r)
  obtain ⟨x2, m3, e3o, e3t⟩ := SquareOdd.kseq2 (SquareOdd.pAo ++ cfgA24.make) (SquareOdd.pAt ++ cfgA24.make)
    SquareOdd.pE1o SquareOdd.pE1t (by simp only [measurementCount_append, cA]) x3 r (pullState SquareOdd.fA r)
  obtain ⟨m1, m2, e2o, e2t⟩ := SquareOdd.kseq2 SquareOdd.pAo SquareOdd.pAt cfgA24.make cfgA24.make cA x2 r (pullState SquareOdd.fA r)
  rw [e5o, e4o, e3o, e2o, e5t, e4t, e3t, e2t]
  rw [e5t, e4t, e3t, e2t] at fin
  have h1 : pullState SquareOdd.fA (run SquareOdd.pAo m1 r) = run SquareOdd.pAt m1 (pullState SquareOdd.fA r) := by
    rw [SquareOdd.pAo_eq]; exact SquareOdd.run_rename_at SquareOdd.fA SquareOdd.pAt SquareOdd.bank_fiber m1 r
  have h2 : pullState SquareOdd.fA (run cfgA24.make m2 (run SquareOdd.pAo m1 r)) = run cfgA24.make m2 (run SquareOdd.pAt m1 (pullState SquareOdd.fA r)) := by
    rw [← h1]; exact SquareOdd.pull_fA_free _ makeA24_free.1 makeA24_free.2 m2 _
  have h3 : pullState SquareOdd.fA (run SquareOdd.pE1o m3 (run cfgA24.make m2 (run SquareOdd.pAo m1 r))) =
      run SquareOdd.pE1t m3 (run cfgA24.make m2 (run SquareOdd.pAt m1 (pullState SquareOdd.fA r))) := by
    rw [SquareOdd.pE1o_eq, ← h2]
    exact SquareOdd.run_rename_at SquareOdd.fA SquareOdd.pE1t (SquareOdd.erase_fiber' _ _ (fun q hq => List.mem_of_mem_take hq)) m3 _
  have gr3 : (run SquareOdd.pE1o m3 (run cfgA24.make m2 (run SquareOdd.pAo m1 r))).basis G0 = r.basis G0 := by
    rw [SquareOdd.run_keeps_untargeted SquareOdd.pE1o m3 _ G0 (fun i hi e => SquareOdd.G0_notin_bank (e ▸
        List.mem_of_mem_take (SquareOdd.eraseMask_tgt G0 _ _ i hi))),
      run_preserves_outside _ _ _ G0 makeA24_free.2,
      SquareOdd.run_keeps_untargeted SquareOdd.pAo m1 r G0 (fun i hi e => SquareOdd.G0_notin_bank (e ▸ SquareOdd.copyRegister_tgt G0 _ _ i hi))]
  generalize hr3 : run SquareOdd.pE1o m3 (run cfgA24.make m2 (run SquareOdd.pAo m1 r)) = r3 at h3 gr3 ⊢
  generalize hu3 : run SquareOdd.pE1t m3 (run cfgA24.make m2 (run SquareOdd.pAt m1 (pullState SquareOdd.fA r))) = u3 at h3 fin ⊢
  have agree : (run restA24W m4 r3).phase = (run restA24W m4 u3).phase ∧
      ∀ q, q ≠ SquareOdd.tW → (run restA24W m4 r3).basis q = (run restA24W m4 u3).basis q := by
    have eq : ∀ w, w ≠ SquareOdd.tW → r3.basis w = u3.basis w := fun w hw => by
      rw [← h3, SquareOdd.pull_fA_basis _ _ hw]
    have loc := pool_run_agrees restA24W (wires restA24W) (Finset.Subset.refl _) m4 r3 u3 (by rw [← h3, SquareOdd.pullState_phase])
      (fun w hw => eq w (fun e => restA24W_tW (e ▸ hw)))
    refine ⟨loc.1, fun q hq => ?_⟩
    by_cases hw : q ∈ wires restA24W
    · exact loc.2 q hw
    · rw [run_preserves_outside _ _ _ _ hw, run_preserves_outside _ _ _ _ hw]; exact eq q hq
  have gu : (run restA24W m4 u3).basis G0 = (pullState SquareOdd.fA r).basis G0 := by
    rw [← fin.2.2 G0 SquareOdd.G0_notin_out]
    exact (SquareOdd.run_keeps_untargeted SquareOdd.pEt m5 _ G0 (fun i hi e => SquareOdd.G0_notin_bank (e ▸ SquareOdd.eraseMask_tgt G0 _ _ i hi))).symm
  have h4 : pullState SquareOdd.fA (run restA24W m4 r3) = run restA24W m4 u3 := by
    apply State.extensionality
    · rw [SquareOdd.pullState_phase]; exact agree.1
    · funext q
      by_cases hq : q = SquareOdd.tW
      · subst hq
        rw [SquareOdd.pullState_basis, SquareOdd.fA_tW, agree.2 G0 SquareOdd.G0_ne_tW, gu,
          SquareOdd.pull_fA_basis _ _ SquareOdd.G0_ne_tW, ← gr3,
          run_preserves_outside _ _ _ _ restA24W_tW, ← h3, SquareOdd.pullState_basis, SquareOdd.fA_tW]
      · rw [SquareOdd.pullState_basis, SquareOdd.fA_ne q hq]; exact agree.2 q hq
  rw [SquareOdd.pEo_eq, ← h4]
  exact SquareOdd.run_rename_at SquareOdd.fA SquareOdd.pEt (SquareOdd.erase_fiber' _ _ (fun q hq => hq)) m5 _

theorem brAo24_frame (r : State) (m : List Bool) (pre : BranchPre r) :
    (run brAo24 m r).phase = r.phase ∧
    regValue K0.core.out (run brAo24 m r).basis =
      A161Low4Offsets.resAFlow ((if r.basis G0 then regValue SquareOdd.srcA r.basis else 0) ^ 2)
        (regValue K0.core.out r.basis) (r.basis G0) ∧
    ∀ q, q ∉ K0.core.out → (run brAo24 m r).basis q = r.basis q := by
  have sim := brAo24_sim r m pre
  have preU : BranchPre (pullState SquareOdd.fA r) :=
    SquareOdd.pre_congr r _ rfl (fun q hq => SquareOdd.pull_fA_basis r q (SquareOdd.tW_ne_of_lt q hq)) pre
  have fin := brAt24_frame (pullState SquareOdd.fA r) m preU
  have outNe : ∀ q ∈ K0.core.out, q ≠ SquareOdd.tW := fun q hq => SquareOdd.tW_ne_of_lt q (SquareOdd.out_lt q hq)
  have hG : (pullState SquareOdd.fA r).basis G0 = r.basis G0 := SquareOdd.pull_fA_basis r G0 SquareOdd.G0_ne_tW
  have hO : regValue K0.core.out (pullState SquareOdd.fA r).basis = regValue K0.core.out r.basis :=
    regValue_congr _ _ _ (fun q hq => SquareOdd.pull_fA_basis r q (outNe q hq))
  have hS : regValue SquareOdd.srcT (pullState SquareOdd.fA r).basis = regValue SquareOdd.srcA r.basis := by
    rw [SquareOdd.regValue_pull, SquareOdd.srcT_map]
  have htW : SquareOdd.tW ∉ wires brAo24 := fun h => SquareOdd.tW_ne_of_lt SquareOdd.tW (brAo24_lt SquareOdd.tW h) rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [← SquareOdd.pullState_phase SquareOdd.fA (run brAo24 m r), sim, fin.1, SquareOdd.pullState_phase]
  · rw [← regValue_congr _ _ _ (fun q hq => SquareOdd.pull_fA_basis (run brAo24 m r) q (outNe q hq)), sim, fin.2.1, hG, hO, hS]
  · intro q hq
    by_cases ht : q = SquareOdd.tW
    · subst ht; exact run_preserves_outside _ _ _ _ htW
    · rw [← SquareOdd.pull_fA_basis (run brAo24 m r) q ht, sim, fin.2.2 q hq, SquareOdd.pull_fA_basis r q ht]

private theorem brA24_eq_gA : brA24 = renameProgram SquareOdd.gA brAt24 := by
  have hm : renameProgram SquareOdd.gA cfgA24.make = cfgA24.make :=
    SquareOdd.renameProgram_fix SquareOdd.gA _ (fun q hq => SquareOdd.gA_ne q (fun e => makeA24_free.1 (e ▸ hq)))
  have hr : renameProgram SquareOdd.gA restA24W = restA24W :=
    SquareOdd.renameProgram_fix SquareOdd.gA _ (fun q hq => SquareOdd.gA_ne q (fun e => restA24W_tW (e ▸ hq)))
  rw [brA24_split, brAt24_split]
  simp only [SquareOdd.renameProgram_append', hm, hr, SquareOdd.pAt, SquareOdd.pE1t, SquareOdd.pEt,
    SquareOdd.rename_copyRegister, SquareOdd.rename_eraseMask, SquareOdd.G0_gA, List.map_take,
    SquareOdd.srcT_map_gA, SquareOdd.bank_map_gA]
  rfl

private theorem brAo24_eq_fA : brAo24 = renameProgram SquareOdd.fA brAt24 := by
  have hm : renameProgram SquareOdd.fA cfgA24.make = cfgA24.make :=
    SquareOdd.renameProgram_fix SquareOdd.fA _ (fun q hq => SquareOdd.fA_ne q (fun e => makeA24_free.1 (e ▸ hq)))
  have hr : renameProgram SquareOdd.fA restA24W = restA24W :=
    SquareOdd.renameProgram_fix SquareOdd.fA _ (fun q hq => SquareOdd.fA_ne q (fun e => restA24W_tW (e ▸ hq)))
  rw [brAo24_split, brAt24_split]
  simp only [SquareOdd.renameProgram_append', hm, hr, ← SquareOdd.pAo_eq, ← SquareOdd.pE1o_eq, ← SquareOdd.pEo_eq]

theorem brAo24_counts_eq :
    toffoliCount brAo24 = toffoliCount brA24 ∧
    measurementCount brAo24 = measurementCount brA24 ∧
    Challenge.gateSlots brAo24 = Challenge.gateSlots brA24 := by
  rw [brAo24_eq_fA, brA24_eq_gA]
  exact ⟨by rw [(renameProgram_counts _ _).1, (renameProgram_counts _ _).1],
    by rw [(renameProgram_counts _ _).2, (renameProgram_counts _ _).2],
    by rw [Baselines.rename_gateSlots, Baselines.rename_gateSlots]⟩

theorem brA24_counts :
    toffoliCount brA24 + 343 = toffoliCount (recBrA A109SignResearch.body) ∧
    measurementCount brA24 + 272 = measurementCount (recBrA A109SignResearch.body) := by
  have hk0 := cfg_counts_H cfgA24 cfgA24_valid rfl K0.core.low (K0.core.product.take 256)
    (K0.core.low_length hwK.core) (by rw [List.length_take, hwK.core.product]; decide)
  have hdA := cfgA24_clear_delta
  have hk : toffoliCount cfgA24.make + toffoliCount cfgA24.clear + 450 =
      toffoliCount (LowZero18Square.make K0 (LowZero18LowK.kg K0 E0 K0.core.low (K0.core.product.take 256))) +
        toffoliCount (LowZero18Square.clear K0 (LowZero18LowK.kg K0 E0 K0.core.low (K0.core.product.take 256))) ∧
      measurementCount cfgA24.make + measurementCount cfgA24.clear + 272 =
      measurementCount (LowZero18Square.make K0 (LowZero18LowK.kg K0 E0 K0.core.low (K0.core.product.take 256))) +
        measurementCount (LowZero18Square.clear K0 (LowZero18LowK.kg K0 E0 K0.core.low (K0.core.product.take 256))) :=
    ⟨by omega, by omega⟩
  have hb := bodyA24_counts
  have hbl : K0.core.low.length = 128 := K0.core.low_length hwK.core
  have hbk : (K0.inputBank.take 128).length = 128 := by simp [(K0.measured_bank_widths hwK).1]
  have hc := InnerLinearCopy.copy_counts118 G0 (LowZero18Square.cacheWire K0 (K0.core.product.take 256))
    (E0.getD 198 0) (E0.getD 199 0) (E0.getD 233 0)
    (K0.core.low.take 118) ((K0.inputBank.take 128).take 118) (by simp [hbl]) (by simp [hbk])
  have hc118t := CachedSquareCopy.counts_nonempty G0 (LowZero18Square.cacheWire K0 (K0.core.product.take 256))
    (K0.core.low.take 118) ((K0.inputBank.take 128).take 118) (by simp [hbl]) (by simp [hbk])
  have hc118m := CachedSquareCopy.measurements G0 (LowZero18Square.cacheWire K0 (K0.core.product.take 256))
    (K0.core.low.take 118) ((K0.inputBank.take 128).take 118)
  have hc120t := CachedSquareCopy.counts_nonempty G0 (LowZero18Square.cacheWire K0 (K0.core.product.take 256))
    (K0.core.low.take 120) ((K0.inputBank.take 128).take 120) (by simp [hbl]) (by simp [hbk])
  have hc120m := CachedSquareCopy.measurements G0 (LowZero18Square.cacheWire K0 (K0.core.product.take 256))
    (K0.core.low.take 120) ((K0.inputBank.take 128).take 120)
  have cr118 := copyRegister_counts (some G0) (K0.core.low.take 118) ((K0.inputBank.take 128).take 118) (by simp [hbl, hbk])
  have cr120 := copyRegister_counts (some G0) (K0.core.low.take 120) ((K0.inputBank.take 128).take 120) (by simp [hbl, hbk])
  have em118 := eraseMask_counts G0 (K0.core.low.take 118) ((K0.inputBank.take 128).take 118) (by simp [hbl, hbk])
  have em120 := eraseMask_counts G0 (K0.core.low.take 120) ((K0.inputBank.take 128).take 120) (by simp [hbl, hbk])
  have dm10 := ParkCopy.dummies_counts (ParkCopy10.hosts10 E0 (ControlLoan1589BFFold.eU K0))
  have dm8 := ParkCopy.dummies_counts parkHostsA8
  have mv10 := move_counts ((K0.inputBank.take 128).drop 118) (ParkCopy10.hosts10 E0 (ControlLoan1589BFFold.eU K0)) (by simp [hbk, hosts10_length])
  have mv10b := move_counts (ParkCopy10.hosts10 E0 (ControlLoan1589BFFold.eU K0)) ((K0.inputBank.take 128).drop 118) (by simp [hbk, hosts10_length])
  have mv8 := move_counts ((K0.inputBank.take 128).drop 120) parkHostsA8 (by simp [hbk, parkHostsA8_length])
  have mv8b := move_counts parkHostsA8 ((K0.inputBank.take 128).drop 120) (by simp [hbk, parkHostsA8_length])
  simp only [Option.isSome_some, ite_true, List.length_take, hbl, hbk, hosts10_length, parkHostsA8_length] at cr118 cr120 em118 em120 dm10 dm8
  simp only [brA24, SquareOdd.parkA8_eq, withSplitPark, recBrA, A161Low4Branch.branch, ParkCopy10.withLowK2P10,
    ParkCopy10.pA, ParkCopy10.pM, ParkCopy10.pE1, ParkCopy10.pD, ParkCopy10.pMI, ParkCopy10.pB,
    ParkCopy10.pC1, ParkCopy10.pMO, ParkCopy10.pCL, ParkCopy10.pE, R2SqEp760.bodySwap,
    SplitCfg.bank, cfgA24, hbl, toffoliCount_append, measurementCount_append, renameProgram_counts] at hk hc ⊢
  exact ⟨by clear * - hk hb hc hc118t hc120t cr118 cr120 em118 em120 dm10 dm8 mv10 mv10b mv8 mv8b; omega,
    by clear * - hk hb hc hc118m hc120m cr118 cr120 em118 em120 dm10 dm8 mv10 mv10b mv8 mv8b; omega⟩

theorem brA24_slots_le :
    Challenge.gateSlots brA24 ≤ Challenge.gateSlots (recBrA A109SignResearch.body) + 1830000 := by
  have hk := cfg_slots_bound cfgA24 cfgA24_valid
  have hb := bodyA24_slots
  have hbl : K0.core.low.length = 128 := K0.core.low_length hwK.core
  have hbk : (K0.inputBank.take 128).length = 128 := by simp [(K0.measured_bank_widths hwK).1]
  have hc := InnerLinearCopy.copy_slots118 G0 (LowZero18Square.cacheWire K0 (K0.core.product.take 256))
    (E0.getD 198 0) (E0.getD 199 0) (E0.getD 233 0)
    (K0.core.low.take 118) ((K0.inputBank.take 128).take 118) (by simp [hbl]) (by simp [hbk])
  have hs118 := InnerLinearCopy.cached_slots_eq G0 (LowZero18Square.cacheWire K0 (K0.core.product.take 256))
    (K0.core.low.take 118) ((K0.inputBank.take 128).take 118)
  have hs120 := InnerLinearCopy.cached_slots_eq G0 (LowZero18Square.cacheWire K0 (K0.core.product.take 256))
    (K0.core.low.take 120) ((K0.inputBank.take 128).take 120)
  have em118 := Baselines.eraseMask_gateSlots G0 (K0.core.low.take 118) ((K0.inputBank.take 128).take 118)
  have em120 := Baselines.eraseMask_gateSlots G0 (K0.core.low.take 120) ((K0.inputBank.take 128).take 120)
  have dm10 := dummies_slots (ParkCopy10.hosts10 E0 (ControlLoan1589BFFold.eU K0))
  have dm8 := dummies_slots parkHostsA8
  have mv10 := move_slots ((K0.inputBank.take 128).drop 118) (ParkCopy10.hosts10 E0 (ControlLoan1589BFFold.eU K0))
  have mv10b := move_slots (ParkCopy10.hosts10 E0 (ControlLoan1589BFFold.eU K0)) ((K0.inputBank.take 128).drop 118)
  have mv8 := move_slots ((K0.inputBank.take 128).drop 120) parkHostsA8
  have mv8b := move_slots parkHostsA8 ((K0.inputBank.take 128).drop 120)
  simp only [Baselines.copyRegister_gateSlots, List.length_take, List.length_drop, hbl, hbk,
    hosts10_length, parkHostsA8_length] at hs118 hs120 em118 em120 dm10 dm8 mv10 mv10b mv8 mv8b
  simp only [brA24, SquareOdd.parkA8_eq, withSplitPark, recBrA, A161Low4Branch.branch, ParkCopy10.withLowK2P10,
    ParkCopy10.pA, ParkCopy10.pM, ParkCopy10.pE1, ParkCopy10.pD, ParkCopy10.pMI, ParkCopy10.pB,
    ParkCopy10.pC1, ParkCopy10.pMO, ParkCopy10.pCL, ParkCopy10.pE, R2SqEp760.bodySwap,
    SplitCfg.bank, cfgA24, hbl, Challenge.gateSlots_append, Baselines.rename_gateSlots] at hk hc ⊢
  clear * - hk hb hc hs118 hs120 em118 em120 dm10 dm8 mv10 mv10b mv8 mv8b; omega

theorem brA24_physical : GatePhysical brA24 :=
  withSplitPark_physical cfgA24 cfgA24_valid 120 parkHostsA8 bodyA24 bodyA24_physical
    (by simp [parkHostsA8_length, cfgA24]) (by decide) cfgA24_geom.2.1 (cfgA24_geom.2.2.1.sublist parkHostsA8_sub)
    (fun h hh => (cfgA24_geom.2.2.2.2.1 h (parkHostsA8_sub.subset hh)).1)
    cfgA24_geom.2.2.2.2.2.2.1 (by simp only [cfgA24_fast, SplitCfg.bank_fast, K0_eq]; decide +kernel)

theorem brAo24_physical : GatePhysical brAo24 := by
  have hA := brA24_physical
  rw [brA24_split, gatePhysical_append, gatePhysical_append, gatePhysical_append, gatePhysical_append] at hA
  rw [brAo24_split, gatePhysical_append, gatePhysical_append, gatePhysical_append, gatePhysical_append]
  refine ⟨⟨⟨⟨?_, hA.1.1.1.2⟩, eraseMask_physical _ _ _⟩, hA.1.2⟩, eraseMask_physical _ _ _⟩
  exact copyRegister_physical (some G0) SquareOdd.srcA cfgA24.bank SquareOdd.srcA_bank_nodup
    (fun c hc => by cases Option.some.inj hc; exact SquareOdd.G0_notin_bank)

/-- 20 disjoint 2-cycles mapping `allowedWires \ H24_A` bijectively onto `allowedWires \ omit24Pre`. -/
def permA24 : List (Wire × Wire) :=
  [(4717, 4703), (4719, 4705), (4721, 4708), (4722, 4710), (4724, 4713), (4726, 4715), (4727, 4728),
   (4712, 4730), (4697, 4733), (4698, 4735), (4699, 4738), (4700, 4740), (4701, 4743), (5655, 4745),
   (4880, 4748), (4881, 4750), (4882, 4753), (4883, 4755), (4884, 4758), (4885, 4760)]

def brAo24_swapped : Program := renameProgram (swapPerm permA24) brAo24

private theorem permA24_clean :
    ∀ p ∈ permA24, ((p.1 ∈ K0.core.work ∨ p.1 ∈ K0.foldPad ∨ p.1 = D0 ∨ p.1 = K0.core.outHigh ∨ p.1 = K0.core.cin) ∧ p.1 ∉ K0.core.out) ∧
                   ((p.2 ∈ K0.core.work ∨ p.2 ∈ K0.foldPad ∨ p.2 = D0 ∨ p.2 = K0.core.outHigh ∨ p.2 = K0.core.cin) ∧ p.2 ∉ K0.core.out) := by
  rw [K0_eq, D0_eq]; decide +kernel

theorem brAo24_swapped_frame (r : State) (m : List Bool) (pre : BranchPre r) :
    (run brAo24_swapped m r).phase = r.phase ∧
    regValue K0.core.out (run brAo24_swapped m r).basis =
      A161Low4Offsets.resAFlow ((if r.basis G0 then regValue SquareOdd.srcA r.basis else 0) ^ 2)
        (regValue K0.core.out r.basis) (r.basis G0) ∧
    ∀ q, q ∉ K0.core.out → (run brAo24_swapped m r).basis q = r.basis q := by
  have hfr := brAo24_frame r m pre
  have hzero : ∀ q, (q ∈ K0.core.work ∨ q ∈ K0.foldPad ∨ q = D0 ∨ q = K0.core.outHigh ∨ q = K0.core.cin) → r.basis q = false := by
    intro q hq
    rcases hq with hw | hp | rfl | rfl | rfl
    · exact (regValue_zero _ _).mp pre.clean.work q hw
    · exact (regValue_zero _ _).mp pre.clean.pad q hp
    · exact pre.d0
    · exact pre.clean.outHigh
    · exact pre.clean.cin
  have heq : run brAo24_swapped m r = run brAo24 m r := by
    apply swapPerm_run permA24 brAo24 r m
    · intro p hp; have hc := permA24_clean p hp
      exact ⟨hzero p.1 hc.1.1, hzero p.2 hc.2.1⟩
    · intro p hp; have hc := permA24_clean p hp
      exact ⟨(hfr.2.2 p.1 hc.1.2).trans (hzero p.1 hc.1.1), (hfr.2.2 p.2 hc.2.2).trans (hzero p.2 hc.2.1)⟩
  rw [heq]; exact hfr

theorem brAo24_swapped_wires : ∀ q ∈ wires brAo24_swapped, q ∈ allowedWires ∧ q ∉ omit24Pre :=
  swapped_wires_1518 brAo24 H24_A permA24
    (fun q hq => (brAo24_wires q hq).1)
    (fun q hq hw => (brAo24_wires q hw).2 hq)
    (sub_allowedWires _
      (StairSquareBChecks.LT48B.sub_of_maskL _ _ (by rw [K0_eq, E0_eq, G0_eq, D0_eq]; decide +kernel))
      (StairSquareBChecks.LT48B.disj_of_maskL _ _ (by rw [hs_lit]; decide +kernel)))
    (by decide +kernel) (by decide +kernel)

theorem brAo24_swapped_physical : GatePhysical brAo24_swapped :=
  swapPerm_physical permA24 brAo24 brAo24_physical

theorem brAo24_swapped_counts :
    toffoliCount brAo24_swapped + 343 = toffoliCount (recBrA A109SignResearch.body) ∧
    measurementCount brAo24_swapped + 272 = measurementCount (recBrA A109SignResearch.body) := by
  rw [brAo24_swapped]
  have h1 := swapPerm_counts permA24 brAo24
  have h2 := brAo24_counts_eq
  have h3 := brA24_counts
  exact ⟨by omega, by omega⟩

theorem brAo24_swapped_slots_le :
    Challenge.gateSlots brAo24_swapped ≤ Challenge.gateSlots (recBrA A109SignResearch.body) + 1830000 := by
  rw [brAo24_swapped, swapPerm_slots, brAo24_counts_eq.2.2]
  exact brA24_slots_le

theorem brAo24_swapped_rc : 1 ≤ Baselines.repeatedControls brAo24_swapped := by
  rw [brAo24_swapped]
  have h1 := SquareOdd.pAo_rc
  have h2 : Baselines.repeatedControls SquareOdd.pAo ≤ Baselines.repeatedControls brAo24 := by
    rw [brAo24_split, SquareOdd.rc_append, SquareOdd.rc_append, SquareOdd.rc_append, SquareOdd.rc_append]; omega
  have h3 := swapPerm_rc permA24 brAo24
  omega

end BranchA24

end ECDSAAdd.Entrant.W4_Q1518_SquareB
end

end


section
-- SquareB continuation after BranchA24
section
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false

namespace ECDSAAdd.Entrant.W4_Q1518_SquareB

open ECDSAAdd ECDSAAdd.Secp256k1 ECDSAAdd.Entrant ECDSAAdd.Arithmetic
open Arithmetic.CuccaroStreamedSquareWideLayout ControlledPointLayout
open StairSquareContract StairSquareAssembly StairSquareHolesCore StairSquareDirectFold
open PDSplitLeafSquare

open private hsA_fast hostsAFix_fast hostsA109_fast keepKA_fast workTAF workTBF workTCF
  from ECDSAAdd.Submission.Entrant.OddField
open private withSplitPark_correct cfg128_zeros withSplitPark_support_aux withSplitPark_physical
  dummies_slots move_slots dummies_wires move_wires move_counts
  parkHostsA8 parkHostsA8_length parkHostsA8_sub parkHostsB7 parkHostsB7_sub
  hosts10_length eU_zero_of_prod0 prod_eq_of_take256 state_eq_of_out swap_run_eq
  even_bit0_false hi_bit_false getD_take getD_drop mask_union_mem efCheckB efold_avoids_check
  from ECDSAAdd.Submission.Entrant.MainP1

-- (open private: names now local to this module)

/-! ## Section 4: Branch B (`brB24` & `brB24_swapped`, `+18 T`, `0 M`, `≤ recBrB + 1,829,997`) -/

section BranchB24
open ControlLoan1589BFFold ReorderedBPrefixResearch InverseCarryDevelop ThirdSavedCarryDevelop ManyACarryDevelop ControlledBorrowResearch
attribute [local irreducible] ECDSAAdd.run ECDSAAdd.wires ECDSAAdd.toffoliCount ECDSAAdd.measurementCount
  Challenge.gateSlots GatePhysical LocalRebuild.improved directFoldQTq

private theorem lb_eq_K0 : StairSqBodyB.LB = K0 := rfl
private theorem cb_eq_G0 : StairSqBodyB.cB = G0 := rfl
private theorem lbC_eq_K0 : StairSquareBChecks.LB = K0 := rfl
private theorem cbC_eq_G0 : StairSquareBChecks.cB = G0 := rfl

def evictB17 : List Wire := H17_B_work9 ++ [4763, 4501, 4502, 4503, 4504, 4757, 4758, 4759]

def keepB3 : List Wire := B95Research.keepK.filter (fun q => !workTB.contains q && !evictB17.contains q)

theorem keepB3_geometry : keepB3.Nodup ∧ keepB3.length = 3 ∧
    (∀ q ∈ keepB3, q ∈ B95Research.hosts) ∧
    (∀ q ∈ workTB, q ∉ keepB3) ∧
    (∀ q ∈ evictB17, q ∉ keepB3) ∧
    (∀ i, i < 44 → LowAccCarryDevelop.hosts88.getD i 0 ∉ keepB3) ∧
    (4761 : Wire) ∉ keepB3 ∧
    (∀ q ∈ keepB3, q ∈ allowedWires) := by
  have hall : ∀ q ∈ keepB3, q ∈ allowedWires :=
    sub_allowedWires _
      (StairSquareBChecks.LT48B.sub_of_maskL _ _ (by rw [keepB3, keepKB_fast, workTB_lit, K0_eq, E0_eq, G0_eq, D0_eq]; decide +kernel))
      (StairSquareBChecks.LT48B.disj_of_maskL _ _ (by rw [keepB3, keepKB_fast, workTB_lit, hs_lit]; decide +kernel))
  have hr : keepB3.Nodup ∧ keepB3.length = 3 ∧
      (∀ q ∈ keepB3, q ∈ B95Research.hosts) ∧
      (∀ q ∈ workTB, q ∉ keepB3) ∧
      (∀ q ∈ evictB17, q ∉ keepB3) ∧
      (∀ i, i < 44 → LowAccCarryDevelop.hosts88.getD i 0 ∉ keepB3) ∧
      (4761 : Wire) ∉ keepB3 := by
    rw [keepB3, keepKB_fast, hostsB95_fast, hosts88_fast, workTB_lit]; decide +kernel
  exact ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1, hr.2.2.2.2.2.2, hall⟩

def rawFB3 : Program := ReorderedGenericCache.cachedAdd 3 B95Research.xs B95Research.ys B95Research.cs keepB3 ReorderedBPrefixResearch.cin
def newFB3 : Program := B95Research.head ++ B95LowEraseResearch.clear ++ rawFB3 ++ B95Research.top
def newIB3 : Program := B95Research.preInv ++ ReorderedConsumedSub.consumed 3 B95Research.xs B95Research.ys B95Research.cs keepB3 ReorderedBPrefixResearch.cin
def coreB3 : Program := (newFB3 ++ B95Research.M ++ newIB3) ++ (B95LowEraseResearch.clear ++ B95Research.tail)
def restB3 : Program := B95LowEraseResearch.clear ++ rawFB3 ++ B95Research.top ++ B95Research.M ++ newIB3 ++ B95LowEraseResearch.clear ++ B95Research.tail
def loopPCB3 : Program := KnownBHeadResearch.output ++ restB3
def loopMidB3 : Program := rawFB3 ++ B95Research.top ++ B95Research.M ++ newIB3
def midPairsB3 : List (Wire × Wire) := [(4885, 4757), (4886, 4758), (4887, 4759)]
def loopPCB3' : Program :=
  KnownBHeadResearch.output ++ B95LowEraseResearch.clear ++ hostRename midPairsB3 loopMidB3 ++
    B95LowEraseResearch.clear ++ B95Research.tail
def loopPairsB18 : List (Wire × Wire) := StairSqLoopB.pairs hs ++ H14_B_pad5.zip [4763, 4501, 4502, 4503, 4504]
def loopB24 : Program := hostRename loopPairsB18 loopPCB3'
def foldPairsB24 : List (Wire × Wire) := (workTB.take 31 ++ H17_B_work9).zip (K0.core.pad.take 40)
def dF1B24 : Program := hostRename foldPairsB24 (directFoldQTq K0 (negP K0))
def dF2B24 : Program := hostRename foldPairsB24 (directFoldQTq K0 (rot128F K0))

def fillSwapB : List (Wire × Wire) := efSwapB ++ H17_B_work9.zip (List.range' 4796 9)
def midSwapB : List (Wire × Wire) := ([4697, 4698] ++ H17_B_work9 ++ H17_B_pad8).zip (List.range' 4728 19)

def accFoldB24 : Program :=
  hostRename fillSwapB (OwnDiagAll12Square.fillInK K0 (ControlLoan1589BFFold.eItem K0)) ++
  hostRename midSwapB (StairSquareBEFoldS.midBs K0) ++
  hostRename fillSwapB (SourceFourPrefix130Develop.fillOutKnown K0 (ControlLoan1589BFFold.eItem K0))

def efoldB24 : Program :=
  ControlLoan1589BFFold.eFlip K0 G0 ++ (accFoldB24 ++ ControlLoan1589BFFold.eFlip K0 G0)

def bodyB24 : Program :=
  StairSquareBBody.bodyG K0 dF1B24 dF2B24 loopB24 efoldB24 LocalRebuild.improved ++
    ReorderedRecordPadding.program 4 K0.core.cin

theorem loopPairsB18_geom :
    (holesOf loopPairsB18 ++ hostsOf loopPairsB18).Nodup ∧
    holesOf loopPairsB18 = hs ++ H14_B_pad5 ∧
    (∀ q ∈ holesOf loopPairsB18, q ∈ K0.foldPad ∧ q ∉ K0.core.out) ∧
    (∀ q ∈ hostsOf loopPairsB18, q ∈ ReorderedBSupportResearch.hosts ∧ q ∉ keepB3 ∧
      q ∉ workTB ∧ q ∉ H17_B ∧ q ≠ K0.core.normFlag) := by
  have hnd : (holesOf loopPairsB18 ++ hostsOf loopPairsB18).Nodup :=
    PeakNodup.nodup_of_mask _ (by
      simp only [loopPairsB18, StairSqLoopB.pairs, StairSqLoopB.hostOf,
        show StairSqLoopA.hostDomain = hs from rfl, hs_lit, hosts88_fast]; decide +kernel)
  have hfst : holesOf loopPairsB18 = hs ++ H14_B_pad5 := by
    simp only [loopPairsB18, StairSqLoopB.pairs, StairSqLoopB.hostOf,
      show StairSqLoopA.hostDomain = hs from rfl, hs_lit, hosts88_fast]; decide +kernel
  have hho : ∀ q ∈ holesOf loopPairsB18, q ∈ K0.foldPad ∧ q ∉ K0.core.out := by
    rw [hfst]; intro q hq
    exact (by rw [hs_lit, K0_eq]; decide +kernel :
      ∀ x ∈ hs ++ H14_B_pad5, x ∈ K0.foldPad ∧ x ∉ K0.core.out) q hq
  have hhs : ∀ q ∈ hostsOf loopPairsB18, q ∈ ReorderedBSupportResearch.hosts ∧ q ∉ keepB3 ∧
      q ∉ workTB ∧ q ∉ H17_B ∧ q ≠ K0.core.normFlag := by
    simp only [loopPairsB18, StairSqLoopB.pairs, StairSqLoopB.hostOf,
      show StairSqLoopA.hostDomain = hs from rfl, hs_lit, hosts88_fast, hostsBSup_fast,
      keepB3, keepKB_fast, workTB_lit, K0_eq]; decide +kernel
  exact ⟨hnd, hfst, hho, hhs⟩

theorem foldPairsB24_geom :
    (holesOf foldPairsB24 ++ hostsOf foldPairsB24).Nodup ∧
    holesOf foldPairsB24 = workTB.take 31 ++ H17_B_work9 ∧
    hostsOf foldPairsB24 = K0.core.pad.take 40 ∧
    (∀ ab ∈ foldPairsB24, ab.1 ∈ K0.core.work ∧ ab.1 ∉ K0.core.out ∧ ab.2 ∈ K0.core.pad ∧ ab.2 ∉ K0.core.out ∧ ab.2 ∈ allowedWires) ∧
    (∀ q ∈ hostsOf foldPairsB24, q ∉ hs ∧ q ≠ K0.core.normFlag ∧ q ∉ H17_B ∧ q ∈ K0.wires ∧ q ∈ allowedWires) := by
  have hall : ∀ q ∈ hostsOf foldPairsB24, q ∈ allowedWires :=
    sub_allowedWires _
      (StairSquareBChecks.LT48B.sub_of_maskL _ _ (by rw [foldPairsB24, workTB_lit, K0_eq, E0_eq, G0_eq, D0_eq]; decide +kernel))
      (StairSquareBChecks.LT48B.disj_of_maskL _ _ (by rw [foldPairsB24, workTB_lit, K0_eq, hs_lit]; decide +kernel))
  have hK : ∀ q ∈ hostsOf foldPairsB24, q ∈ K0.wires :=
    StairSquareBChecks.LT48B.sub_of_maskL _ _ (by rw [foldPairsB24, workTB_lit, K0_eq]; decide +kernel)
  have hnd : (holesOf foldPairsB24 ++ hostsOf foldPairsB24).Nodup :=
    PeakNodup.nodup_of_mask _ (by rw [foldPairsB24, workTB_lit, K0_eq]; decide +kernel)
  have hr : holesOf foldPairsB24 = workTB.take 31 ++ H17_B_work9 ∧
      hostsOf foldPairsB24 = K0.core.pad.take 40 ∧
      (∀ ab ∈ foldPairsB24, ab.1 ∈ K0.core.work ∧ ab.1 ∉ K0.core.out ∧ ab.2 ∈ K0.core.pad ∧ ab.2 ∉ K0.core.out) ∧
      (∀ q ∈ hostsOf foldPairsB24, q ∉ hs ∧ q ≠ K0.core.normFlag ∧ q ∉ H17_B) := by
    rw [foldPairsB24, workTB_lit, K0_eq, hs_lit]; decide +kernel
  refine ⟨hnd, hr.1, hr.2.1, ?_, ?_⟩
  · intro ab hab; have h := hr.2.2.1 ab hab
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, hall ab.2 (List.mem_map.mpr ⟨ab, hab, rfl⟩)⟩
  · intro q hq; have h := hr.2.2.2 q hq
    exact ⟨h.1, h.2.1, h.2.2, hK q hq, hall q hq⟩

private theorem keepB3_sub (q : Wire) (hq : q ∈ keepB3) : q ∈ B95Research.hosts := keepB3_geometry.2.2.1 q hq

-- Replacement for `core_plainB3` in MainW3 (L2 layout; was MainA). Statement byte-identical.
-- Change: two lines after `have ready := ...` restate `ready` about `u`. Without them every use of `ready`
-- forces the kernel to unify `(run X.head m0 s).basis q` with `(run (ReorderedXHead.head ...) m0 s).basis q`
-- through the projection, which evaluates `run` symbolically (~5.4 s). `run X m0 s = u := rfl` is cheap.
private theorem core_plainB3 (s : State) (m : List Bool)
    (hz : ∀ q ∈ ReorderedBPrefixResearch.pad, s.basis q = false) (hb : ∀ q ∈ ReorderedBPrefixResearch.bank, s.basis q = false)
    (hi : s.basis ReorderedBPrefixResearch.cin = false) (ha : regValue ReorderedBPrefixResearch.acc s.basis = 0)
    (zero : ∀ q ∈ ReorderedBSupportResearch.hosts, s.basis q = false)
    (after : WReady ReorderedBPrefixResearch.acc ReorderedBPrefixResearch.pad ReorderedBPrefixResearch.bank ReorderedBPrefixResearch.cin ReorderedBPrefixResearch.src
      (regValue ReorderedBPrefixResearch.src s.basis) (middleState B95Research.oldF B95Research.oldM s m))
    (flag : (run B95Research.oldF (m.take (measurementCount B95Research.oldF)) s).basis 4762 = false) :
    run coreB3 m s = run (B95Research.oldF ++ B95Research.oldM ++
      ReorderedAPlain.unbuild ReorderedBPrefixResearch.acc ReorderedBPrefixResearch.pad ReorderedBPrefixResearch.bank ReorderedBPrefixResearch.cin ReorderedBPrefixResearch.src) m s := by
  let H := regValue ReorderedBPrefixResearch.src s.basis
  let vs := ReorderedCacheBits.values 4 3 H (976 * H / 1024)
  have fwdM : measurementCount newFB3 = measurementCount B95Research.F := by
    have h := (ReorderedGenericCache.count_balance 3 B95Research.xs B95Research.ys B95Research.cs keepB3 ReorderedBPrefixResearch.cin
      (by rw [B95Research.raw_lengths.1]; decide) (by rw [B95Research.raw_lengths.2.1]; decide)
      (by rw [B95Research.raw_lengths.2.2]; decide)).2.1
    simp only [newFB3, rawFB3, B95Research.F, B95Research.rawF, measurementCount_append]; rw [h]
  have invM : measurementCount newIB3 = measurementCount B95Research.I := by
    have h := ReorderedConsumedSub.measurement_eq 3 B95Research.xs B95Research.ys B95Research.cs keepB3 ReorderedBPrefixResearch.cin
      (by rw [B95Research.raw_lengths.1]; decide) (by rw [B95Research.raw_lengths.2.1]; decide)
      (by rw [B95Research.raw_lengths.2.2]; decide)
    simp only [newIB3, B95Research.I, B95Research.rawI, measurementCount_append]; rw [h]
  have fwdVal : (((B95Research.cs.drop 4).take 3).map (run (carryPrefix (4 + 3) B95Research.xs B95Research.ys B95Research.cs ReorderedBPrefixResearch.cin) []
      (run (B95Research.head ++ B95LowEraseResearch.clear)
        ((m.take (measurementCount B95Research.F)).take (measurementCount (B95Research.head ++ B95LowEraseResearch.clear))) s)).basis) = vs := by
    let m0 := (m.take (measurementCount B95Research.F)).take (measurementCount (B95Research.head ++ B95LowEraseResearch.clear))
    let u := run B95Research.head m0 s
    let t := run (B95Research.head ++ B95LowEraseResearch.clear) m0 s
    have te : t = B95LowEraseResearch.erase u := B95Research.prefix_erased s m0 hz hb hi ha
    have hH : H < 2 ^ 128 := by simpa only [H, ReorderedBPrefixResearch.source_length] using regValue_lt ReorderedBPrefixResearch.src s.basis
    have ready := ReorderedHeadArithmeticResearch.ready ReorderedBPrefixResearch.acc ReorderedBPrefixResearch.pad ReorderedBPrefixResearch.bank
      ReorderedBPrefixResearch.cin ReorderedBPrefixResearch.src ReorderedBPrefixResearch.acc_length ReorderedBPrefixResearch.source_length ReorderedBPrefixResearch.fits s m0 hz hb hi ha
    have hXu : run (ReorderedAHead.head ReorderedBPrefixResearch.acc ReorderedBPrefixResearch.pad ReorderedBPrefixResearch.bank ReorderedBPrefixResearch.cin ReorderedBPrefixResearch.src) m0 s = u := rfl
    rw [hXu] at ready
    have eb (q : Wire) (hq : q ∈ B95Research.domain) : t.basis q = u.basis q := by
      rw [te]; exact B95LowEraseResearch.bit_same _ q (B95Research.domain_away_low q hq)
    have er (r : List Wire) (sub : ∀ q ∈ r, q ∈ B95Research.domain) : regValue r t.basis = regValue r u.basis :=
      regValue_congr _ _ _ (fun q hq => eb q (sub q hq))
    exact ReorderedCacheBits.forward_values 4 3 H (((2 ^ 138 - 48 * H) % 2 ^ 138) / 1024) (976 * H / 1024)
      B95Research.xs B95Research.ys B95Research.cs ReorderedBPrefixResearch.cin t
      (by rw [B95Research.raw_lengths.1]; decide) (by rw [B95Research.raw_lengths.2.1]; decide)
      (by rw [B95Research.raw_lengths.2.2]; decide) B95Research.raw_nd
      (fun q hq => (eb q (B95Research.c_in q hq)).trans (ready.1 q hq))
      ((eb _ B95Research.cin_in).trans ready.2.1)
      ((er _ B95Research.x_in).trans ready.2.2.1)
      ((er _ B95Research.y_in).trans ready.2.2.2)
      (fun j hj => by simpa only [show 128 + 10 = 138 by decide] using ReorderedCacheArithmetic.high_add_low 128 (4 + j + 1) H (by omega) hH)
  have forward : run newFB3 (m.take (measurementCount B95Research.F)) s =
      scatterState keepB3 vs (run B95Research.F (m.take (measurementCount B95Research.F)) s) := by
    have h := CacheBetweenFrameResearch.forward (B95Research.head ++ B95LowEraseResearch.clear) B95Research.top
      3 B95Research.xs B95Research.ys B95Research.cs keepB3 ReorderedBPrefixResearch.cin
      (by rw [B95Research.raw_lengths.1]; decide) (by rw [B95Research.raw_lengths.2.1]; decide)
      (by rw [B95Research.raw_lengths.2.2]; decide) keepB3_geometry.1
      (fun q hq bad => B95Research.geometry.2.2 q (keepB3_sub q hq) (by clear * - bad; simp only [B95Research.domain, List.mem_cons, List.mem_append] at bad ⊢; tauto))
      (fun q hq => B95Research.rawF_off q (keepB3_sub q hq)) (fun q hq => B95Research.top_off q (keepB3_sub q hq))
      s (m.take (measurementCount B95Research.F))
      (fun q hq => B95Research.prefix_zero s _ hz hb hi ha zero q (keepB3_sub q hq))
    rw [fwdVal] at h; exact h
  have mid := B95Research.middle_erased s m hz hb hi ha after flag
  have cacheEq : run (newFB3 ++ B95Research.M ++ newIB3) m s = run (B95Research.F ++ B95Research.M ++ B95Research.I) m s := by
    apply CacheFromCleanForwardResearch.equivalent B95Research.F newFB3 B95Research.M B95Research.I newIB3 keepB3 vs
      fwdM (fun q hq => B95Research.middle_fresh q (keepB3_sub q hq))
      (fun q hq => B95Research.I_off q (keepB3_sub q hq)) keepB3_geometry.1 s m
      (fun q hq => B95Research.forward_zero s _ hz hb hi ha zero q (keepB3_sub q hq)) forward
    rw [mid]
    let ms := middleState B95Research.oldF B95Research.oldM s m
    let mr := m.drop (measurementCount B95Research.F + measurementCount B95Research.M)
    let t := scatterState keepB3 vs (B95LowEraseResearch.erase ms)
    have comm : run B95Research.preInv mr t = scatterState keepB3 vs (B95LowEraseResearch.erase (run B95Research.preInv mr ms)) := by
      rw [show t = scatterState keepB3 vs (B95LowEraseResearch.erase ms) from rfl,
        run_scatter B95Research.preInv keepB3 vs _ _ (fun q hq => B95Research.preInv_off q (keepB3_sub q hq)),
        B95LowEraseResearch.commute B95Research.preInv mr ms (fun q hq => B95Research.preInv_off q (B95Research.low_hosts q hq))]
    have bits (q : Wire) (hq : q ∈ B95Research.domain) : (run B95Research.preInv mr t).basis q = (run B95Research.preInv mr ms).basis q := by
      rw [comm, scatter_outside keepB3 vs _ q (fun bad => B95Research.geometry.2.2 q (keepB3_sub q bad) hq)]
      exact B95LowEraseResearch.bit_same _ q (B95Research.domain_away_low q hq)
    have regs (r : List Wire) (sub : ∀ q ∈ r, q ∈ B95Research.domain) :
        regValue r (run B95Research.preInv mr t).basis = regValue r (run B95Research.preInv mr ms).basis :=
      regValue_congr _ _ _ (fun q hq => bits q (sub q hq))
    have rr := B95Research.pre_raw_ready H ms mr after
    have saved : keepB3.map t.basis = vs := scatter_saved_map keepB3 vs _ keepB3_geometry.1
      (by simp only [vs, ReorderedCacheBits.values, List.length_map, keepB3_geometry.2.1, List.length_range])
    have same : keepB3.map (run B95Research.preInv mr t).basis = keepB3.map t.basis :=
      List.map_congr_left (fun q hq => run_preserves_outside B95Research.preInv mr t q (B95Research.preInv_off q (keepB3_sub q hq)))
    simp only [newIB3, B95Research.I, B95Research.rawI, ControlledBorrowResearch.run_cat]
    exact ReorderedConsumedSub.frame 3 B95Research.xs B95Research.ys B95Research.cs keepB3 ReorderedBPrefixResearch.cin
      (by rw [B95Research.raw_lengths.1]; decide) (by rw [B95Research.raw_lengths.2.1]; decide)
      (by rw [B95Research.raw_lengths.2.2]; decide)
      (by rw [B95Research.raw_lengths.1, B95Research.raw_lengths.2.1])
      (by rw [B95Research.raw_lengths.2.1, B95Research.raw_lengths.2.2])
      B95Research.raw_nd keepB3_geometry.1 keepB3_geometry.2.1 (fun q hq => B95Research.geometry.2.2 q (keepB3_sub q hq))
      (run B95Research.preInv mr t) _ (fun q hq => (bits q (B95Research.c_in q hq)).trans (rr.1 q hq))
      ((bits _ B95Research.cin_in).trans rr.2.1) H (976 * H / 1024)
      ((regs _ B95Research.x_in).trans rr.2.2.1) ((regs _ B95Research.y_in).trans rr.2.2.2) (same.trans saved)
  have eq := ClearContextResearch.append_at (newFB3 ++ B95Research.M ++ newIB3)
    (B95Research.F ++ B95Research.M ++ B95Research.I) (B95LowEraseResearch.clear ++ B95Research.tail) s m
    (by simp only [measurementCount_append, fwdM, invM]) cacheEq
  have shape : (B95Research.F ++ B95Research.M ++ B95Research.I) ++ (B95LowEraseResearch.clear ++ B95Research.tail) =
      B95Research.F ++ B95Research.M ++ (B95Research.I ++ B95LowEraseResearch.clear ++ B95Research.tail) := by
    have g (A B C D E : Program) : (A ++ B ++ C) ++ (D ++ E) = A ++ B ++ (C ++ D ++ E) := by simp only [List.append_assoc]
    exact g _ _ _ _ _
  exact eq.trans ((congrArg (fun P => run P m s) shape).trans (B95Research.plain_loop s m hz hb hi ha after flag))

private theorem keepB3_cached_wires : wires rawFB3 ⊆ B95Research.domain.toFinset ∪ keepB3.toFinset :=
  (ReorderedSupport.cached 3 B95Research.xs B95Research.ys B95Research.cs keepB3 ReorderedBPrefixResearch.cin
    (by rw [B95Research.raw_lengths.1]; decide) (by rw [B95Research.raw_lengths.2.1]; decide)
    (by rw [B95Research.raw_lengths.2.2]; decide)
    (by rw [B95Research.raw_lengths.1, B95Research.raw_lengths.2.1])
    (by rw [B95Research.raw_lengths.2.1, B95Research.raw_lengths.2.2])).1

private theorem keepB3_consumed_wires :
    wires (ReorderedConsumedSub.consumed 3 B95Research.xs B95Research.ys B95Research.cs keepB3 ReorderedBPrefixResearch.cin) ⊆
      B95Research.domain.toFinset ∪ keepB3.toFinset :=
  ReorderedSupport.consumed 3 B95Research.xs B95Research.ys B95Research.cs keepB3 ReorderedBPrefixResearch.cin
    (by rw [B95Research.raw_lengths.1]; decide) (by rw [B95Research.raw_lengths.2.1]; decide)
    (by rw [B95Research.raw_lengths.2.2]; decide)
    (by rw [B95Research.raw_lengths.1, B95Research.raw_lengths.2.1])
    (by rw [B95Research.raw_lengths.2.1, B95Research.raw_lengths.2.2])

theorem loopPCB3_off (h : Wire) (hh : h ∈ ReorderedBSupportResearch.hosts) (hk : h ∉ keepB3) : h ∉ wires loopPCB3 := by
  have hA : h ∈ B95Research.hosts := List.mem_append.mpr (Or.inl hh)
  have hb : h ∉ wires (ReorderedAPlain.build ReorderedBPrefixResearch.acc ReorderedBPrefixResearch.pad
      ReorderedBPrefixResearch.bank ReorderedBPrefixResearch.cin ReorderedBPrefixResearch.src) := (ReorderedBSupportResearch.plain_free h hh).1
  rw [B95Research.plain_split] at hb
  simp only [wires_append, Finset.mem_union, not_or] at hb
  have ht : h ∉ wires (ReorderedAPlain.unbuild ReorderedBPrefixResearch.acc ReorderedBPrefixResearch.pad
      ReorderedBPrefixResearch.bank ReorderedBPrefixResearch.cin ReorderedBPrefixResearch.src) := (ReorderedBSupportResearch.plain_free h hh).2
  rw [B95Research.unbuild_split] at ht
  simp only [wires_append, Finset.mem_union, not_or] at ht
  have clearOff : h ∉ wires B95LowEraseResearch.clear := by
    rw [StairSqLoopB.clear_wires]; intro bad
    exact B95Research.old_away h hh ((by decide : ([4243, 4505, 4244, 4506, 4245, 4507] : List Wire) ⊆ B95Research.ports) (List.mem_toFinset.mp bad))
  have out : h ∉ B95Research.domain.toFinset ∪ keepB3.toFinset := by
    simp only [Finset.mem_union, List.mem_toFinset, not_or]; exact ⟨B95Research.geometry.2.2 h hA, hk⟩
  simp only [loopPCB3, restB3, newIB3, wires_append, Finset.mem_union, not_or, and_assoc]
  exact ⟨fun bad => hb.1 (KnownBHeadResearch.support bad), clearOff, fun bad => out (keepB3_cached_wires bad),
    B95Research.top_off h hA, B95Research.middle_fresh h hA, B95Research.preInv_off h hA,
    fun bad => out (keepB3_consumed_wires bad), clearOff, ht.2⟩

theorem loopPCB3_support : wires loopPCB3 ⊆ B95Research.S := by
  have ks : B95Research.domain.toFinset ∪ keepB3.toFinset ⊆ B95Research.S := by
    intro q hq; apply B95Research.raw_domain_in
    simp only [Finset.mem_union, List.mem_toFinset] at hq ⊢
    rcases hq with h | h; exact Or.inl h; exact Or.inr (keepB3_sub q h)
  simp only [loopPCB3, restB3, newIB3, wires_append, Finset.union_subset_iff]
  exact ⟨KnownBHeadResearch.support.trans B95Research.endpoint_support.1,
    ⟨⟨⟨⟨⟨⟨B95Research.clear_support, keepB3_cached_wires.trans ks⟩, B95Research.endpoint_support.2.1⟩,
      B95Research.middle_support⟩, ⟨B95Research.endpoint_support.2.2.1, keepB3_consumed_wires.trans ks⟩⟩,
      B95Research.clear_support⟩, B95Research.endpoint_support.2.2.2⟩⟩

theorem loopPCB3_physical : GatePhysical loopPCB3 := by
  have f := ReorderedPhysical.cached 3 B95Research.xs B95Research.ys B95Research.cs keepB3 ReorderedBPrefixResearch.cin
    (by rw [B95Research.raw_lengths.1]; decide) (by rw [B95Research.raw_lengths.2.1]; decide)
    (by rw [B95Research.raw_lengths.2.2]; decide)
    B95Research.raw_nd (fun q hq bad => B95Research.geometry.2.2 q (keepB3_sub q hq) (B95Research.c_in q bad))
  have n := notRegister_physical B95Research.ys
  simp only [loopPCB3, restB3, newIB3, ReorderedConsumedSub.consumed, gatePhysical_append]
  exact ⟨KnownBHeadResearch.physical B95Research.endpoint_physical.1,
    ⟨⟨⟨⟨⟨⟨B95LowEraseResearch.physical, f.1⟩, B95Research.endpoint_physical.2.1⟩,
      B95AliasesResearch.physical⟩, ⟨B95Research.endpoint_physical.2.2.1, ⟨⟨n, f.2⟩, n⟩⟩⟩,
      B95LowEraseResearch.physical⟩, B95Research.endpoint_physical.2.2.2⟩⟩

private theorem bHead_avoids_pad3 : StairSquareBChecks.touchedAny KnownBHeadResearch.output H3_B_pad3 = false :=
  -- `wires output ⊆ wires original` (`KnownBHeadResearch.support`): scan the uncompiled `original`
  -- instead of evaluating the known-bit compiler (`compile initial original`) in the kernel.
  StairSquareBChecks.touchedAny_of_free _ _ (fun q hq hw =>
    StairSquareBChecks.touchedAny_spec KnownBHeadResearch.original H3_B_pad3
      (StairSquareBChecks.K2Hit.touchedAny_of_mask _ _ (by decide +kernel)) q hq (KnownBHeadResearch.support hw))

private theorem bTail_avoids_pad3 : StairSquareBChecks.touchedAny B95Research.tail H3_B_pad3 = false :=
  StairSquareBChecks.K2Hit.touchedAny_of_mask _ _ (by decide +kernel)

private theorem midPairsB3_geom :
    (holesOf midPairsB3 ++ hostsOf midPairsB3).Nodup ∧
    holesOf midPairsB3 = H3_B_pad3 ∧
    hostsOf midPairsB3 = [4757, 4758, 4759] ∧
    (∀ q ∈ H3_B_pad3, q ∈ K0.foldPad ∧ q ∉ K0.core.out) ∧
    (∀ q ∈ ([4757, 4758, 4759] : List Wire), q ∈ B95Research.hosts ∧ q ∉ keepB3) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    by rw [K0_eq]; decide +kernel,
    by rw [hostsB95_fast, keepB3, keepKB_fast, workTB_lit]; decide +kernel⟩

private theorem midPairsB3_free : ∀ ab ∈ midPairsB3, ab.2 ∉ wires loopMidB3 := by
  intro ab hab bad
  have hm := midPairsB3_geom.2.2.2.2 ab.2 (by rw [← midPairsB3_geom.2.2.1]; exact List.mem_map.mpr ⟨ab, hab, rfl⟩)
  have out : ab.2 ∉ B95Research.domain.toFinset ∪ keepB3.toFinset := by
    simp only [Finset.mem_union, List.mem_toFinset, not_or]; exact ⟨B95Research.geometry.2.2 ab.2 hm.1, hm.2⟩
  simp only [loopMidB3, newIB3, wires_append, Finset.mem_union] at bad
  rcases bad with ((h | h) | h) | (h | h)
  · exact out (keepB3_cached_wires h)
  · exact B95Research.top_off ab.2 hm.1 h
  · exact B95Research.middle_fresh ab.2 hm.1 h
  · exact B95Research.preInv_off ab.2 hm.1 h
  · exact out (keepB3_consumed_wires h)

theorem loopPCB3'_off (h : Wire) (hh : h ∈ ReorderedBSupportResearch.hosts) (hk : h ∉ keepB3) : h ∉ wires loopPCB3' := by
  have hne : h ∉ hostsOf midPairsB3 := by
    rw [midPairsB3_geom.2.2.1]
    exact (by rw [hostsBSup_fast]; decide +kernel : ∀ x ∈ ReorderedBSupportResearch.hosts, x ∉ ([4757, 4758, 4759] : List Wire)) h hh
  have hoff := loopPCB3_off h hh hk
  simp only [loopPCB3, restB3, wires_append, Finset.mem_union, not_or] at hoff
  intro bad
  simp only [loopPCB3', wires_append, Finset.mem_union] at bad
  rcases bad with (((b | b) | b) | b) | b
  · exact hoff.1 b
  · exact hoff.2.1.1.1.1.1.1 b
  · rcases Finset.mem_union.mp (hostRename_support midPairsB3 loopMidB3 midPairsB3_geom.1 midPairsB3_free b) with hm | hm
    · have hw := (Finset.mem_sdiff.mp hm).1
      simp only [loopMidB3, wires_append, Finset.mem_union] at hw
      rcases hw with ((hw | hw) | hw) | hw
      · exact hoff.2.1.1.1.1.1.2 hw
      · exact hoff.2.1.1.1.1.2 hw
      · exact hoff.2.1.1.1.2 hw
      · exact hoff.2.1.1.2 hw
    · exact hne (List.mem_toFinset.mp hm)
  · exact hoff.2.1.2 b
  · exact hoff.2.2 b

theorem loopPCB3'_avoids_pad3 : ∀ q ∈ H3_B_pad3, q ∉ wires loopPCB3' := by
  have hcl : ∀ q ∈ H3_B_pad3, q ∉ wires B95LowEraseResearch.clear := by
    intro q hq bad; rw [StairSqLoopB.clear_wires] at bad
    exact (by decide +kernel : ∀ x ∈ H3_B_pad3, x ∉ ([4243, 4505, 4244, 4506, 4245, 4507] : List Wire)) q hq (List.mem_toFinset.mp bad)
  intro q hq bad
  simp only [loopPCB3', wires_append, Finset.mem_union] at bad
  rcases bad with (((b | b) | b) | b) | b
  · exact StairSquareBChecks.touchedAny_spec _ _ bHead_avoids_pad3 q hq b
  · exact hcl q hq b
  · have hav := hostRename_avoids midPairsB3 loopMidB3 midPairsB3_geom.1 midPairsB3_free
    rw [midPairsB3_geom.2.1] at hav; exact hav q hq b
  · exact hcl q hq b
  · exact StairSquareBChecks.touchedAny_spec _ _ bTail_avoids_pad3 q hq b

theorem loopPCB3'_support : wires loopPCB3' ⊆ B95Research.S := by
  have hs0 := loopPCB3_support
  simp only [loopPCB3, restB3, wires_append, Finset.union_subset_iff] at hs0
  have hmid : wires (hostRename midPairsB3 loopMidB3) ⊆ B95Research.S := by
    intro q hq
    rcases Finset.mem_union.mp (hostRename_support midPairsB3 loopMidB3 midPairsB3_geom.1 midPairsB3_free hq) with h | h
    · have hw := (Finset.mem_sdiff.mp h).1
      simp only [loopMidB3, wires_append, Finset.mem_union] at hw
      rcases hw with ((hw | hw) | hw) | hw
      · exact hs0.2.1.1.1.1.1.2 hw
      · exact hs0.2.1.1.1.1.2 hw
      · exact hs0.2.1.1.1.2 hw
      · exact hs0.2.1.1.2 hw
    · have hm := (midPairsB3_geom.2.2.2.2 q (by rw [← midPairsB3_geom.2.2.1]; exact List.mem_toFinset.mp h)).1
      exact B95Research.raw_domain_in (Finset.mem_union_right _ (List.mem_toFinset.mpr hm))
  simp only [loopPCB3', wires_append, Finset.union_subset_iff]
  exact ⟨⟨⟨⟨hs0.1, hs0.2.1.1.1.1.1.1⟩, hmid⟩, hs0.2.1.2⟩, hs0.2.2⟩

theorem loopPCB3'_physical : GatePhysical loopPCB3' := by
  have hp := loopPCB3_physical
  simp only [loopPCB3, restB3, gatePhysical_append] at hp
  simp only [loopPCB3', gatePhysical_append]
  have hmid : GatePhysical loopMidB3 := by
    simp only [loopMidB3, gatePhysical_append]
    exact ⟨⟨⟨hp.2.1.1.1.1.1.2, hp.2.1.1.1.1.2⟩, hp.2.1.1.1.2⟩, hp.2.1.1.2⟩
  exact ⟨⟨⟨⟨hp.1, hp.2.1.1.1.1.1.1⟩, hostRename_physical _ _ hmid⟩, hp.2.1.2⟩, hp.2.2⟩

theorem loopB24_pairs_free : ∀ ab ∈ loopPairsB18, ab.2 ∉ wires loopPCB3' := by
  intro ab hab
  have hm := loopPairsB18_geom.2.2.2 ab.2 (List.mem_map.mpr ⟨ab, hab, rfl⟩)
  exact loopPCB3'_off ab.2 hm.1 hm.2.1

theorem loopB24_support : wires loopB24 ⊆ B95Research.S := by
  intro q hq
  have sub := hostRename_support loopPairsB18 loopPCB3' loopPairsB18_geom.1 loopB24_pairs_free hq
  rcases Finset.mem_union.mp sub with h | h
  · exact loopPCB3'_support (Finset.mem_sdiff.mp h).1
  · have hm := (loopPairsB18_geom.2.2.2 q (List.mem_toFinset.mp h)).1
    exact B95Research.raw_domain_in (Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_append.mpr (Or.inl hm))))

theorem loopB24_avoids_hs : ∀ q ∈ hs, q ∉ wires loopB24 := by
  intro q hq
  have h := hostRename_avoids loopPairsB18 loopPCB3' loopPairsB18_geom.1 loopB24_pairs_free
  rw [loopPairsB18_geom.2.1] at h; exact h q (List.mem_append_left _ hq)

theorem loopB24_avoids_workTB : ∀ q ∈ workTB, q ∉ wires loopB24 := by
  intro q hq bad
  by_cases hD : q = D0
  · subst hD
    have park := ParkCarry10Develop.body_support StairSqBodyB.LB LowAccCarryDevelop.layout_widths LowAccCarryDevelop.layout_nodup StairSqBodyB.cB
    have hsup := park (FullB99OptTemp.actual_subset (loopB24_support bad))
    rw [lb_eq_K0, cb_eq_G0] at hsup
    exact (B3CarryPort.pool1540_facts L0 hw0 hn0).1 (List.mem_toFinset.mp hsup)
  · have sub := hostRename_support loopPairsB18 loopPCB3' loopPairsB18_geom.1 loopB24_pairs_free bad
    rcases Finset.mem_union.mp sub with h | h
    · have hm : ∀ x ∈ workTB, x ≠ D0 → x ∈ ReorderedBSupportResearch.hosts := by
        rw [workTB_lit, D0_eq, hostsBSup_fast]; decide +kernel
      exact loopPCB3'_off q (hm q hq hD) (keepB3_geometry.2.2.2.1 q hq) (Finset.mem_sdiff.mp h).1
    · exact (loopPairsB18_geom.2.2.2 q (List.mem_toFinset.mp h)).2.2.1 hq

theorem loopB24_avoids_H17B : ∀ q ∈ H17_B, q ∉ wires loopB24 := by
  intro q hq bad
  rcases List.mem_append.mp hq with hw | hp8
  · have sub := hostRename_support loopPairsB18 loopPCB3' loopPairsB18_geom.1 loopB24_pairs_free bad
    rcases Finset.mem_union.mp sub with h | h
    · have hm : ∀ x ∈ H17_B_work9, x ∈ ReorderedBSupportResearch.hosts := by rw [hostsBSup_fast]; decide +kernel
      exact loopPCB3'_off q (hm q hw) (keepB3_geometry.2.2.2.2.1 q (List.mem_append_left _ hw)) (Finset.mem_sdiff.mp h).1
    · exact (loopPairsB18_geom.2.2.2 q (List.mem_toFinset.mp h)).2.2.2.1 hq
  · rcases List.mem_append.mp hp8 with hp5 | hp3
    · have h := hostRename_avoids loopPairsB18 loopPCB3' loopPairsB18_geom.1 loopB24_pairs_free
      rw [loopPairsB18_geom.2.1] at h
      exact h q (List.mem_append_right _ hp5) bad
    · have sub := hostRename_support loopPairsB18 loopPCB3' loopPairsB18_geom.1 loopB24_pairs_free bad
      rcases Finset.mem_union.mp sub with h | h
      · exact loopPCB3'_avoids_pad3 q hp3 (Finset.mem_sdiff.mp h).1
      · exact (loopPairsB18_geom.2.2.2 q (List.mem_toFinset.mp h)).2.2.2.1 hq

theorem loopB24_normFlag : K0.core.normFlag ∉ wires loopB24 := by
  have hM := StairSquareBChecks.touchedAny_spec _ _ StairSqBodyB.middle_norm _ (List.mem_singleton_self _)
  have hb := StairSquareBChecks.touchedAny_spec _ _ StairSqBodyB.build_norm _ (List.mem_singleton_self _)
  have hu := StairSquareBChecks.touchedAny_spec _ _ StairSqBodyB.unbuild_norm _ (List.mem_singleton_self _)
  rw [B95Research.plain_split] at hb; rw [B95Research.unbuild_split] at hu
  simp only [wires_append, Finset.mem_union, not_or] at hb hu
  have clearOff : K0.core.normFlag ∉ wires B95LowEraseResearch.clear := by
    rw [StairSqLoopB.clear_wires]; intro h
    exact (by rw [K0_eq]; decide +kernel : K0.core.normFlag ∉ ([4243, 4505, 4244, 4506, 4245, 4507] : List Wire)) (List.mem_toFinset.mp h)
  have out : K0.core.normFlag ∉ B95Research.domain.toFinset ∪ keepB3.toFinset := by
    simp only [Finset.mem_union, List.mem_toFinset, not_or]
    exact ⟨fun h => hb.2.1 (by rw [B95Research.raw_wires]; exact List.mem_toFinset.mpr h), keepB3_geometry.2.2.2.2.2.2.1⟩
  have hnfMid : K0.core.normFlag ∉ wires loopMidB3 := by
    have hI := hu.1; simp only [B95Research.I, wires_append, Finset.mem_union, not_or] at hI
    simp only [loopMidB3, newIB3, wires_append, Finset.mem_union, not_or, and_assoc]
    exact ⟨fun h => out (keepB3_cached_wires h), hb.2.2, hM, hI.1, fun h => out (keepB3_consumed_wires h)⟩
  have pcNF : K0.core.normFlag ∉ wires loopPCB3' := by
    intro bad
    simp only [loopPCB3', wires_append, Finset.mem_union] at bad
    rcases bad with (((b | b) | b) | b) | b
    · exact hb.1 (KnownBHeadResearch.support b)
    · exact clearOff b
    · rcases Finset.mem_union.mp (hostRename_support midPairsB3 loopMidB3 midPairsB3_geom.1 midPairsB3_free b) with hm | hm
      · exact hnfMid (Finset.mem_sdiff.mp hm).1
      · exact (by rw [midPairsB3_geom.2.2.1, K0_eq]; decide +kernel : K0.core.normFlag ∉ hostsOf midPairsB3) (List.mem_toFinset.mp hm)
    · exact clearOff b
    · exact hu.2 b
  intro bad
  have sub := hostRename_support loopPairsB18 loopPCB3' loopPairsB18_geom.1 loopB24_pairs_free bad
  rcases Finset.mem_union.mp sub with h | h
  · exact pcNF (Finset.mem_sdiff.mp h).1
  · exact (loopPairsB18_geom.2.2.2 _ (List.mem_toFinset.mp h)).2.2.2.2 rfl

theorem loopB24_counts :
    toffoliCount loopB24 = toffoliCount B95Research.loop + 95 ∧
    measurementCount loopB24 = measurementCount B95Research.loop := by
  have hr := hostRename_counts loopPairsB18 loopPCB3'
  have hm := hostRename_counts midPairsB3 loopMidB3
  have eqPC : toffoliCount loopPCB3' = toffoliCount loopPCB3 ∧
      measurementCount loopPCB3' = measurementCount loopPCB3 := by
    simp only [loopPCB3', loopPCB3, restB3, toffoliCount_append, measurementCount_append, hm.1, hm.2]
    simp only [loopMidB3, toffoliCount_append, measurementCount_append]
    exact ⟨by omega, by omega⟩
  have rel : toffoliCount loopPCB3 + 3 = toffoliCount StairSqLoopB.loopNC ∧
      measurementCount loopPCB3 = measurementCount StairSqLoopB.loopNC := by
    have cb := ReorderedGenericCache.count_balance 3 B95Research.xs B95Research.ys B95Research.cs keepB3 ReorderedBPrefixResearch.cin
      (by rw [B95Research.raw_lengths.1]; decide) (by rw [B95Research.raw_lengths.2.1]; decide) (by rw [B95Research.raw_lengths.2.2]; decide)
    rw [loopPCB3, restB3, rawFB3, newIB3, StairSqLoopB.loopNC, StairSqLoopB.restNC,
      B95Research.I, B95Research.rawI, B95Research.rawF, ReorderedConsumedSub.consumed, ReorderedConsumedSub.plain]
    simp only [toffoliCount_append, measurementCount_append]
    exact ⟨by omega, by omega⟩
  have nc := StairSqLoopB.loopNC_counts
  rw [loopB24, hr.1, hr.2, eqPC.1, eqPC.2]
  exact ⟨by omega, by omega⟩

theorem loopB24_slots : Challenge.gateSlots loopB24 = Challenge.gateSlots B95Research.loop + 279 := by
  have hr := hostRename_slots loopPairsB18 loopPCB3'
  have hm := hostRename_slots midPairsB3 loopMidB3
  have eqPC : Challenge.gateSlots loopPCB3' = Challenge.gateSlots loopPCB3 := by
    simp only [loopPCB3', loopPCB3, restB3, Challenge.gateSlots_append, hm]
    simp only [loopMidB3, Challenge.gateSlots_append]; omega
  have rel : Challenge.gateSlots loopPCB3 + 9 = Challenge.gateSlots StairSqLoopB.loopNC := by
    have sc := ReorderedSlots.cache 3 B95Research.xs B95Research.ys B95Research.cs keepB3 ReorderedBPrefixResearch.cin
      (by rw [B95Research.raw_lengths.1]; decide) (by rw [B95Research.raw_lengths.2.1]; decide)
      (by rw [B95Research.raw_lengths.2.2]; decide) keepB3_geometry.2.1
    rw [loopPCB3, restB3, rawFB3, newIB3, StairSqLoopB.loopNC, StairSqLoopB.restNC,
      B95Research.I, B95Research.rawI, B95Research.rawF, ReorderedConsumedSub.consumed, ReorderedConsumedSub.plain]
    simp only [Challenge.gateSlots_append]
    omega
  have nc := StairSqLoopB.loopNC_slots
  rw [loopB24, hr, eqPC]
  omega

theorem loopB24_frame (base : BasisState) (clean : K0.PairClean base) (hsum : base K0.core.sumCarry = false)
    (O E O' : Nat) (hE : E < 2 ^ 129)
    (mid : Triple (BState K0 base O E (4294968272 * regValue (hiReg K0) base)) (FullBTemp.middle K0 G0)
      (BState K0 base O' E (4294968272 * regValue (hiReg K0) base))) :
    Triple (BState K0 base O E 0) loopB24 (BState K0 base O' E 0) := by
  have pcFrame : Triple (BState K0 base O E 0) loopPCB3 (BState K0 base O' E 0) := by
    intro s m hsB
    obtain ⟨hzFull, hb, hi, _, _⟩ := zero_regs K0 LowAccCarryDevelop.layout_nodup base clean O E 0 s.basis hsB
    have hz : ∀ q ∈ ReorderedBPrefixResearch.pad, s.basis q = false := fun q hq => hzFull q ((FullPadDevelop.pad_sublist K0).subset hq)
    have ha : regValue LowAccCarryDevelop.ga s.basis = 0 := LowAccCarryDevelop.ga_bstate_value base s.basis clean O E 0 hsB (by decide)
    have small : regValue ReorderedBPrefixResearch.acc s.basis = 0 := by
      rw [regValue_take_mod LowAccCarryDevelop.ga 161 (by rw [LowAccCarryDevelop.ga_length]; decide), ha]; rfl
    have headEq : run loopPCB3 m s = run coreB3 m s := by
      have cl : ∀ q ∈ KnownBHeadResearch.clean, s.basis q = false := by
        intro q hq; simp only [KnownBHeadResearch.clean, List.mem_append, List.mem_singleton] at hq
        rcases hq with ((hq | hq) | hq) | rfl
        · exact (regValue_zero _ _).mp small q hq
        · exact hz q hq
        · exact hb q hq
        · exact hi
      have hheadEq : B95Research.head = KnownBHeadResearch.original := rfl
      have shape : coreB3 = KnownBHeadResearch.original ++ restB3 := by
        rw [coreB3, newFB3, restB3, hheadEq]
        have g (A B C D E F G H : Program) : (((A ++ B ++ C ++ D) ++ E ++ F) ++ (G ++ H)) = A ++ (B ++ C ++ D ++ E ++ F ++ G ++ H) := by simp only [List.append_assoc]
        exact g _ _ _ _ _ _ _ _
      exact (ClearContextResearch.append_at KnownBHeadResearch.output KnownBHeadResearch.original restB3 s m
        KnownBHeadResearch.measurements (KnownBHeadResearch.run_eq s m cl)).trans (congrArg (fun P => run P m s) shape.symm)
    rw [headEq]
    have zero : ∀ q ∈ ReorderedBSupportResearch.hosts, s.basis q = false := by
      intro q hq; rcases List.mem_cons.mp hq with rfl | hq
      · have away := ParkCarryDevelop.sumCarry_off_regs K0 LowAccCarryDevelop.layout_nodup
        exact (hsB.2.2.2 _ away.1 away.2.1 away.2.2).trans hsum
      · exact LowAccCarryDevelop.initial_hosts_zero base s.basis clean O E hsB q hq
    have good := fun r => ReorderedBReadyResearch.original_ready base clean O E O' mid s r hsB
    have hc : ExtraCarryDomain.Clean s.basis := ⟨bstate_clean K0 LowAccCarryDevelop.layout_nodup base clean O E s.basis hsB, by change regValue (eReg K0) s.basis < 2 ^ 129; rw [hsB.2.1]; exact hE⟩
    have ready : WReady ReorderedBPrefixResearch.acc ReorderedBPrefixResearch.pad ReorderedBPrefixResearch.bank
        ReorderedBPrefixResearch.cin ReorderedBPrefixResearch.src (regValue ReorderedBPrefixResearch.src s.basis)
        (middleState B95Research.oldF B95Research.oldM s m) :=
      BRelocatedReadyResearch.patched_after s m hc hz hb hi ha zero good
    have f := ReorderedAPlain.build_triple ReorderedBPrefixResearch.acc ReorderedBPrefixResearch.pad
      ReorderedBPrefixResearch.bank ReorderedBPrefixResearch.cin ReorderedBPrefixResearch.src
      ReorderedBPrefixResearch.acc_length ReorderedBPrefixResearch.source_length ReorderedBPrefixResearch.fits s.basis hz hb hi s
      (m.take (measurementCount B95Research.oldF)) ⟨small, fun _ _ => rfl⟩
    have flag0 := (f.2.2 4762 (by simp only [ReorderedBPrefixResearch.acc, ReorderedBPrefixResearch.pad, ReorderedBPrefixResearch.bank, ReorderedBPrefixResearch.cin, ReorderedBPrefixResearch.src, ReorderedBPrefixResearch.ga, LowAccCarryDevelop.ga, LowAccCarryDevelop.L, FullBReady.L, show Baselines.layout.dialogStreamedSquareWide = K0 from rfl, K0_eq]; decide +kernel)).trans hc.1.modFlag
    have e : B95Research.oldF = ReorderedAPlain.build ReorderedBPrefixResearch.acc ReorderedBPrefixResearch.pad
        ReorderedBPrefixResearch.bank ReorderedBPrefixResearch.cin ReorderedBPrefixResearch.src := rfl
    have flag : (run B95Research.oldF (m.take (measurementCount B95Research.oldF)) s).basis 4762 = false :=
      (congrArg (fun P => (run P (m.take (measurementCount B95Research.oldF)) s).basis 4762 = false) e).mpr flag0
    have one := core_plainB3 s m hz hb hi small zero ready flag
    have two : run BPatchedLoopResearch.core m s =
        run (B95Research.oldF ++ B95Research.oldM ++ ReorderedAPlain.unbuild ReorderedBPrefixResearch.acc ReorderedBPrefixResearch.pad ReorderedBPrefixResearch.bank ReorderedBPrefixResearch.cin ReorderedBPrefixResearch.src) m s := by
      simpa only [BPatchedLoopResearch.core, B95Research.oldF, B95Research.oldM] using
        HighCachedLoopBResearch.loop_eq ReorderedBPrefixResearch.acc ReorderedBMiddlePatchesResearch.output
          ReorderedBPrefixResearch.acc_length ReorderedBPrefixResearch.fits rfl s m hz hb hi small
          ReorderedBSupportResearch.fresh (fun q hq => (ReorderedBSupportResearch.plain_free q hq).1)
          (fun q hq => (ReorderedBSupportResearch.plain_free q hq).2) ReorderedBMiddlePatchesResearch.fresh zero ready
    rw [one.trans two.symm]
    exact BPatchedLoopResearch.core_frame base clean hsum O E O' hE mid s m hsB
  intro s m hsB
  have r := pcFrame s m hsB
  obtain ⟨hzFull, hb, hi, zIn, _⟩ := zero_regs K0 LowAccCarryDevelop.layout_nodup base clean O E 0 s.basis hsB
  have hz : ∀ q ∈ ReorderedBPrefixResearch.pad, s.basis q = false := fun q hq => hzFull q ((FullPadDevelop.pad_sublist K0).subset hq)
  have ha : regValue LowAccCarryDevelop.ga s.basis = 0 := LowAccCarryDevelop.ga_bstate_value base s.basis clean O E 0 hsB (by decide)
  have small : regValue ReorderedBPrefixResearch.acc s.basis = 0 := by
    rw [regValue_take_mod LowAccCarryDevelop.ga 161 (by rw [LowAccCarryDevelop.ga_length]; decide), ha]; rfl
  have zOut := (zero_regs K0 LowAccCarryDevelop.layout_nodup base clean O' E 0 (run loopPCB3 m s).basis r.2).2.2.2.1
  have zero : ∀ q ∈ ReorderedBSupportResearch.hosts, s.basis q = false := by
    intro q hq; rcases List.mem_cons.mp hq with rfl | hq
    · have away := ParkCarryDevelop.sumCarry_off_regs K0 LowAccCarryDevelop.layout_nodup
      exact (hsB.2.2.2 _ away.1 away.2.1 away.2.2).trans hsum
    · exact LowAccCarryDevelop.initial_hosts_zero base s.basis clean O E hsB q hq
  have hPC3Eq : run loopPCB3' m s = run loopPCB3 m s := by
    let pre := KnownBHeadResearch.output ++ B95LowEraseResearch.clear
    let suf := B95LowEraseResearch.clear ++ B95Research.tail
    have hsp1 : loopPCB3' = (pre ++ hostRename midPairsB3 loopMidB3) ++ suf := by
      simp only [loopPCB3', pre, suf, List.append_assoc]
    have hsp2 : loopPCB3 = (pre ++ loopMidB3) ++ suf := by
      simp only [loopPCB3, restB3, loopMidB3, pre, suf, List.append_assoc]
    have hmcM : measurementCount (hostRename midPairsB3 loopMidB3) = measurementCount loopMidB3 :=
      (hostRename_counts midPairsB3 loopMidB3).2
    rw [hsp1, hsp2]
    apply run_mid_congr pre (hostRename midPairsB3 loopMidB3) loopMidB3 suf m s hmcM
    set m01 := m.take (measurementCount pre + measurementCount loopMidB3)
    set m0 := m01.take (measurementCount pre)
    set m1 := m01.drop (measurementCount pre)
    set u := run pre m0 s
    have hclB : ∀ q ∈ KnownBHeadResearch.clean, s.basis q = false := by
      intro q hq; simp only [KnownBHeadResearch.clean, List.mem_append, List.mem_singleton] at hq
      rcases hq with ((hq | hq) | hq) | rfl
      · exact (regValue_zero _ _).mp small q hq
      · exact hz q hq
      · exact hb q hq
      · exact hi
    have huHead : u = run (B95Research.head ++ B95LowEraseResearch.clear) m0 s := by
      have hheadEq : B95Research.head = KnownBHeadResearch.original := rfl
      rw [hheadEq]
      exact ClearContextResearch.append_at KnownBHeadResearch.output KnownBHeadResearch.original B95LowEraseResearch.clear s m0
        KnownBHeadResearch.measurements (KnownBHeadResearch.run_eq s m0 hclB)
    have hcl_pad3 : ∀ q ∈ H3_B_pad3, q ∉ wires B95LowEraseResearch.clear := by
      intro q hq bad; rw [StairSqLoopB.clear_wires] at bad
      exact (by decide +kernel : ∀ x ∈ H3_B_pad3, x ∉ ([4243, 4505, 4244, 4506, 4245, 4507] : List Wire)) q hq (List.mem_toFinset.mp bad)
    have hpre_pad3 : ∀ q ∈ H3_B_pad3, q ∉ wires pre := fun q hq bad => by
      simp only [pre, wires_append, Finset.mem_union] at bad
      exact bad.elim (StairSquareBChecks.touchedAny_spec _ _ bHead_avoids_pad3 q hq) (hcl_pad3 q hq)
    have hsuf_pad3 : ∀ q ∈ H3_B_pad3, q ∉ wires suf := fun q hq bad => by
      simp only [suf, wires_append, Finset.mem_union] at bad
      exact bad.elim (hcl_pad3 q hq) (StairSquareBChecks.touchedAny_spec _ _ bTail_avoids_pad3 q hq)
    have hEnd : run suf (m.drop (measurementCount pre + measurementCount loopMidB3)) (run loopMidB3 m1 u) = run loopPCB3 m s := by
      rw [hsp2]; exact run_mid_suffix pre loopMidB3 suf m s
    apply hostRename_run_eq midPairsB3 loopMidB3 u m1
    · intro ab hab
      have h1 : ab.1 ∈ H3_B_pad3 := by rw [← midPairsB3_geom.2.1]; exact List.mem_map.mpr ⟨ab, hab, rfl⟩
      exact (run_preserves_outside pre m0 s ab.1 (hpre_pad3 ab.1 h1)).trans (zIn ab.1 (midPairsB3_geom.2.2.2.1 ab.1 h1).1)
    · intro ab hab
      have h2 : ab.2 ∈ B95Research.hosts :=
        (midPairsB3_geom.2.2.2.2 ab.2 (by rw [← midPairsB3_geom.2.2.1]; exact List.mem_map.mpr ⟨ab, hab, rfl⟩)).1
      rw [huHead]
      exact B95Research.prefix_zero s m0 hz hb hi small zero ab.2 h2
    · intro ab hab
      have h1 : ab.1 ∈ H3_B_pad3 := by rw [← midPairsB3_geom.2.1]; exact List.mem_map.mpr ⟨ab, hab, rfl⟩
      have hpr := run_preserves_outside suf (m.drop (measurementCount pre + measurementCount loopMidB3)) (run loopMidB3 m1 u) ab.1 (hsuf_pad3 ab.1 h1)
      rw [hEnd] at hpr
      exact hpr.symm.trans (zOut ab.1 (midPairsB3_geom.2.2.2.1 ab.1 h1).1)
    · exact midPairsB3_free
  have hEq : run loopB24 m s = run loopPCB3' m s := by
    apply hostRename_run_eq loopPairsB18 loopPCB3' s m
    · intro ab hab; exact zIn ab.1 (loopPairsB18_geom.2.2.1 ab.1 (List.mem_map.mpr ⟨ab, hab, rfl⟩)).1
    · intro ab hab; exact zero ab.2 (loopPairsB18_geom.2.2.2 ab.2 (List.mem_map.mpr ⟨ab, hab, rfl⟩)).1
    · intro ab hab; rw [hPC3Eq]; exact zOut ab.1 (loopPairsB18_geom.2.2.1 ab.1 (List.mem_map.mpr ⟨ab, hab, rfl⟩)).1
    · exact loopB24_pairs_free
  rw [hEq, hPC3Eq]; exact r

/-! ### Split e-fold (`efoldB24`: 0 T / 0 M / 0 slots vs `efoldS`, avoids `workTB`, `H17_B`, `hs`, `normFlag`) -/

private theorem fillSwapB_geom :
    (holesOf fillSwapB ++ hostsOf fillSwapB).Nodup ∧
    (∀ ab ∈ fillSwapB, ab.1 ∈ K0.core.work.drop 163 ∧ ab.1 ∉ K0.core.out ∧
      (ab.2 ∈ K0.foldPad ∨ ab.2 ∈ K0.core.work.drop 163) ∧ ab.2 ∉ K0.core.out ∧
      ab.2 ∉ StairSquareBChecks.K2Fill.efillS K0) ∧
    (∀ q ∈ hostsOf fillSwapB, q ∈ K0.wires ∧ q ∉ hs ∧ q ∉ workTB ∧ q ∉ H17_B ∧ q ≠ K0.core.normFlag) := by
  have hnd : (holesOf fillSwapB ++ hostsOf fillSwapB).Nodup :=
    PeakNodup.nodup_of_mask _ (by rw [fillSwapB, efSwapB_lit]; decide +kernel)
  have hp : ∀ ab ∈ fillSwapB, ab.1 ∈ K0.core.work.drop 163 ∧ ab.1 ∉ K0.core.out ∧
      (ab.2 ∈ K0.foldPad ∨ ab.2 ∈ K0.core.work.drop 163) ∧ ab.2 ∉ K0.core.out := by
    rw [fillSwapB, efSwapB_lit, K0_eq]; decide +kernel
  have hfill : ∀ q ∈ hostsOf fillSwapB, q ∉ StairSquareBChecks.K2Fill.efillS K0 :=
    StairSquareBChecks.LT48B.disj_of_maskL _ _ (by rw [fillSwapB, efSwapB_lit, K0_eq]; decide +kernel)
  have hK : ∀ q ∈ hostsOf fillSwapB, q ∈ K0.wires :=
    StairSquareBChecks.LT48B.sub_of_maskL _ _ (by rw [fillSwapB, efSwapB_lit, K0_eq]; decide +kernel)
  have hrest : ∀ q ∈ hostsOf fillSwapB, q ∉ hs ∧ q ∉ workTB ∧ q ∉ H17_B ∧ q ≠ K0.core.normFlag := by
    rw [fillSwapB, efSwapB_lit, hs_lit, workTB_lit, K0_eq]; decide +kernel
  exact ⟨hnd,
    fun ab hab => ⟨(hp ab hab).1, (hp ab hab).2.1, (hp ab hab).2.2.1, (hp ab hab).2.2.2,
      hfill ab.2 (List.mem_map.mpr ⟨ab, hab, rfl⟩)⟩,
    fun q hq => ⟨hK q hq, (hrest q hq).1, (hrest q hq).2.1, (hrest q hq).2.2.1, (hrest q hq).2.2.2⟩⟩

private theorem midSwapB_geom :
    (holesOf midSwapB ++ hostsOf midSwapB).Nodup ∧
    (∀ ab ∈ midSwapB, (ab.1 ∈ K0.foldPad ∨ ab.1 ∈ K0.core.work.drop 163) ∧ ab.1 ∉ K0.core.out ∧
      ab.2 ∈ K0.core.work.drop 163 ∧ ab.2 ∉ K0.core.out ∧ ab.2 ∈ efCheckB) ∧
    (∀ q ∈ hostsOf midSwapB, q ∈ K0.wires ∧ q ∉ hs ∧ q ∉ workTB ∧ q ∉ H17_B ∧ q ≠ K0.core.normFlag) := by
  have hnd : (holesOf midSwapB ++ hostsOf midSwapB).Nodup :=
    PeakNodup.nodup_of_mask _ (by rw [midSwapB]; decide +kernel)
  have hp : ∀ ab ∈ midSwapB, (ab.1 ∈ K0.foldPad ∨ ab.1 ∈ K0.core.work.drop 163) ∧ ab.1 ∉ K0.core.out ∧
      ab.2 ∈ K0.core.work.drop 163 ∧ ab.2 ∉ K0.core.out ∧ ab.2 ∈ efCheckB := by
    rw [midSwapB, K0_eq]; decide +kernel
  have hK : ∀ q ∈ hostsOf midSwapB, q ∈ K0.wires :=
    StairSquareBChecks.LT48B.sub_of_maskL _ _ (by rw [midSwapB, K0_eq]; decide +kernel)
  have hrest : ∀ q ∈ hostsOf midSwapB, q ∉ hs ∧ q ∉ workTB ∧ q ∉ H17_B ∧ q ≠ K0.core.normFlag := by
    rw [midSwapB, hs_lit, workTB_lit, K0_eq]; decide +kernel
  exact ⟨hnd, hp,
    fun q hq => ⟨hK q hq, (hrest q hq).1, (hrest q hq).2.1, (hrest q hq).2.2.1, (hrest q hq).2.2.2⟩⟩

private theorem fillSwapB_hostFree :
    (∀ ab ∈ fillSwapB, ab.2 ∉ wires (OwnDiagAll12Square.fillInK K0 (ControlLoan1589BFFold.eItem K0))) ∧
    (∀ ab ∈ fillSwapB, ab.2 ∉ wires (SourceFourPrefix130Develop.fillOutKnown K0 (ControlLoan1589BFFold.eItem K0))) := by
  have hsup := StairSquareBChecks.K2Fill.efill_support K0 hwK LowAccCarryDevelop.layout_nodup
  exact ⟨fun ab hab hw => (fillSwapB_geom.2.1 ab hab).2.2.2.2 (List.mem_toFinset.mp (hsup.1 hw)),
         fun ab hab hw => (fillSwapB_geom.2.1 ab hab).2.2.2.2 (List.mem_toFinset.mp (hsup.2 hw))⟩

private theorem midSwapB_hostFree :
    ∀ ab ∈ midSwapB, ab.2 ∉ wires (StairSquareBEFoldS.midBs K0) := by
  intro ab hab hw
  have hmw := StairSquareBEFoldS.midBs_wires K0 hw
  have hef : ab.2 ∈ wires StairSquareBEFoldK.efold := by
    simp only [StairSquareBEFoldK.efold, StairSquareBEFold.eFoldB, StairSquareBEFold.accFoldB,
      lb_eq_K0, cb_eq_G0, lbC_eq_K0, cbC_eq_G0, wires_append, Finset.mem_union]
    exact Or.inr (Or.inl (Or.inl (Or.inr hmw)))
  exact efold_avoids_check ab.2 (midSwapB_geom.2.1 ab hab).2.2.2.2 hef

-- Replacement for `accFoldB24FillFrame` in MainW3 (L2 layout; was MainA). Statement byte-identical.
-- Change: the `change ... at eu` line becomes `have hu : run (fillInK K0 a) t s = u := rfl; rw [hu] at eu`,
-- so later uses of `eu` (keepU, final exact) mention the let `u` syntactically; otherwise the kernel unifies
-- `u.basis q` with `(run ... t s).basis q` through the projection and evaluates `run` symbolically.
private theorem accFoldB24FillFrame (base : BasisState) (hc : K0.PairClean base) (O : Nat) (hO : O < SquareReduction.p)
    (h16 : Acc.accVal base 0 (ControlLoan1589BFFold.eItem K0).spec % 16 = 0)
    (s : State) (hf : SquareFrame K0.core.out base O s.basis) (t : List Bool) :
    let u := run (OwnDiagAll12Square.fillInK K0 (ControlLoan1589BFFold.eItem K0)) t s
    run (hostRename fillSwapB (OwnDiagAll12Square.fillInK K0 (ControlLoan1589BFFold.eItem K0))) t s = u ∧ (u.phase = s.phase ∧
      SquareFrame (ECDSAAdd.Entrant.accReg K0) s.basis (Acc.accVal base 0 (ControlLoan1589BFFold.eItem K0).spec) u.basis) := by
  have hn := LowAccCarryDevelop.layout_nodup
  have hnB := StairSquareBChecks.coreB_nodup
  have hbB := StairSquareBChecks.bitsB_ok
  have clean := K0.squareFrame_clean hn base s.basis O hf hc
  let b0 := s.basis
  have prodOut := K0.product_out_disjoint hn
  have workZero : ∀ q ∈ K0.core.work, b0 q = false := (regValue_zero _ _).mp clean.work
  have padZero : ∀ q ∈ K0.foldPad, b0 q = false := (regValue_zero _ _).mp clean.pad
  have dropZero : ∀ q ∈ K0.core.work.drop 163, b0 q = false := fun q hq => workZero q (List.mem_of_mem_drop hq)
  have fpZero : ∀ q, (q ∈ K0.foldPad ∨ q ∈ K0.core.work.drop 163) → b0 q = false :=
    fun q hq => hq.elim (padZero q) (dropZero q)
  have hz : ∀ q ∈ accZ K0, b0 q = false := by
    intro q hq; rcases accZ_mem K0 q hq with h | h
    · exact padZero q h
    · exact workZero q (List.mem_of_mem_drop h)
  have hb : ∀ q ∈ accBank K0, b0 q = false := fun q hq => padZero q (List.mem_of_mem_take hq)
  have hW0 : ∀ q ∈ wTemp K0, b0 q = false := fun q hq => workZero q (wTemp_work K0 q hq)
  have prodNotOut (q : Wire) (hq : q ∈ K0.core.product) : q ∉ K0.core.out := fun ho => List.disjoint_left.mp prodOut hq ho
  have agree0 : ∀ q ∈ K0.core.product, b0 q = base q := fun q hq => hf.2 q (prodNotOut q hq)
  let a := ControlLoan1589BFFold.eItem K0
  have hv : AccView K0 base a := ControlLoan1589BFFold.eItem_view K0 hwK base
  let A := Acc.accVal base 0 a.spec
  have hA : A < 2 ^ 163 := Acc.accVal_lt base 163 a.spec 0 (by norm_num) hv.specValid
  have accZero : regValue (ECDSAAdd.Entrant.accReg K0) b0 = 0 :=
    (regValue_zero _ _).mpr (fun q hq => workZero q (accReg_work K0 q hq))
  have hbuild := OwnDiagAll12Square.fillInK_triple K0 hwK hn base a hv b0 agree0 hz hb clean.cin hW0
  let u := run (OwnDiagAll12Square.fillInK K0 a) t s
  have eu := hbuild s t ⟨accZero, fun _ _ => rfl⟩
  have hu : run (OwnDiagAll12Square.fillInK K0 a) t s = u := rfl
  rw [hu] at eu
  have keepU (q : Wire) (hq : q ∈ K0.foldPad ++ [K0.core.productHigh, K0.core.outHigh, K0.core.workHigh, K0.core.cin,
      K0.core.normFlag, K0.core.modFlag] ++ K0.core.out ++ K0.core.product ++ K0.core.work.drop 163) : u.basis q = b0 q :=
    eu.2.2 q (ECDSAAdd.Entrant.accReg_away K0 hn q hq)
  have u_fpZero (q : Wire) (hq : q ∈ K0.foldPad ∨ q ∈ K0.core.work.drop 163) : u.basis q = false :=
    (keepU q (by
      rcases hq with h | h
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h)))
      · exact List.mem_append_right _ h)).trans (fpZero q hq)
  have hStep1 : run (hostRename fillSwapB (OwnDiagAll12Square.fillInK K0 a)) t s = u :=
    hostRename_run_eq fillSwapB (OwnDiagAll12Square.fillInK K0 a) s t
      (fun ab hab => dropZero ab.1 (fillSwapB_geom.2.1 ab hab).1)
      (fun ab hab => fpZero ab.2 (fillSwapB_geom.2.1 ab hab).2.2.1)
      (fun ab hab => u_fpZero ab.1 (Or.inr (fillSwapB_geom.2.1 ab hab).1))
      fillSwapB_hostFree.1
  exact ⟨hStep1, eu⟩

section
open StairSquareBMapped

private theorem squareMiddlePreservesOutside
    (K : MeasuredCanonicalModLayout) (n c p : Nat) (hw : K.Widths n)
    (hn : K.wires.Nodup) (bits : List MappedBit) (hb : BitsOK K n bits)
    (hnpos : 0 < n) (hpc : p + c = 2 ^ n) (hcp : 0 < c) (h5 : 5 ≤ n)
    (u : State) (t : List Bool) (A O : Nat) (acc : mappedValue bits u.basis = A)
    (hA : A < p) (hO : O < p) (output : regValue K.out u.basis = O)
    (high : u.basis K.high = false) (flag : u.basis K.flag = false)
    (carry : ∀ q ∈ K.carry, u.basis q = false) (cin : u.basis K.cin = false)
    (low : ∀ b ∈ bits.take 4, StairSquareBEFoldS.ZeroRead u.basis b) :
    ∀ q ∉ K.out, (run (StairSquareBEFoldS.qprogMs2 K bits p) t u).basis q = u.basis q := by
  have eq := StairSquareBEFoldS.qprogMs2_run K n c p hw hn bits hb hnpos hpc hcp h5
    u.basis A O acc hA hO carry cin low u t ⟨output, high, flag, fun _ _ => rfl⟩
  rw [eq]
  exact (qprogM_correct K n c p hw hn bits hb hnpos hpc hcp A O hA hO u t
    acc output high flag carry cin).2.2

private structure SquareMiddleInputs (A O : Nat) (u : State) : Prop where
  acc : mappedValue (StairSquareBEFold.bitsB K0) u.basis = A
  bound : A < SquareReduction.p
  outVal : regValue K0.core.out u.basis = O
  high : u.basis K0.core.outHigh = false
  flag : u.basis K0.core.modFlag = false
  carry : ∀ q ∈ (StairSquareBEFold.coreB K0).carry, u.basis q = false
  cin : u.basis K0.core.cin = false
  low : ∀ b ∈ (StairSquareBEFold.bitsB K0).take 4, StairSquareBEFoldS.ZeroRead u.basis b
  clear : ∀ q, (q ∈ K0.foldPad ∨ q ∈ K0.core.work.drop 163) → u.basis q = false

private theorem squareMiddleInputs (base : BasisState) (hc : K0.PairClean base) (O : Nat) (hO : O < SquareReduction.p)
    (h16 : Acc.accVal base 0 (ControlLoan1589BFFold.eItem K0).spec % 16 = 0)
    (s : State) (hf : SquareFrame K0.core.out base O s.basis) (u : State)
    (eu : u.phase = s.phase ∧
      SquareFrame (ECDSAAdd.Entrant.accReg K0) s.basis (Acc.accVal base 0 (ControlLoan1589BFFold.eItem K0).spec) u.basis) :
    SquareMiddleInputs (Acc.accVal base 0 (ControlLoan1589BFFold.eItem K0).spec) O u := by
  have hn := LowAccCarryDevelop.layout_nodup
  have hnB := StairSquareBChecks.coreB_nodup
  have hbB := StairSquareBChecks.bitsB_ok
  have clean := K0.squareFrame_clean hn base s.basis O hf hc
  let b0 := s.basis
  have prodOut := K0.product_out_disjoint hn
  have workZero : ∀ q ∈ K0.core.work, b0 q = false := (regValue_zero _ _).mp clean.work
  have padZero : ∀ q ∈ K0.foldPad, b0 q = false := (regValue_zero _ _).mp clean.pad
  have dropZero : ∀ q ∈ K0.core.work.drop 163, b0 q = false := fun q hq => workZero q (List.mem_of_mem_drop hq)
  have fpZero : ∀ q, (q ∈ K0.foldPad ∨ q ∈ K0.core.work.drop 163) → b0 q = false :=
    fun q hq => hq.elim (padZero q) (dropZero q)
  have hz : ∀ q ∈ accZ K0, b0 q = false := by
    intro q hq; rcases accZ_mem K0 q hq with h | h
    · exact padZero q h
    · exact workZero q (List.mem_of_mem_drop h)
  have hb : ∀ q ∈ accBank K0, b0 q = false := fun q hq => padZero q (List.mem_of_mem_take hq)
  have hW0 : ∀ q ∈ wTemp K0, b0 q = false := fun q hq => workZero q (wTemp_work K0 q hq)
  have prodNotOut (q : Wire) (hq : q ∈ K0.core.product) : q ∉ K0.core.out := fun ho => List.disjoint_left.mp prodOut hq ho
  have agree0 : ∀ q ∈ K0.core.product, b0 q = base q := fun q hq => hf.2 q (prodNotOut q hq)
  let a := ControlLoan1589BFFold.eItem K0
  have hv : AccView K0 base a := ControlLoan1589BFFold.eItem_view K0 hwK base
  let A := Acc.accVal base 0 a.spec
  have hA : A < 2 ^ 163 := Acc.accVal_lt base 163 a.spec 0 (by norm_num) hv.specValid
  have keepU (q : Wire) (hq : q ∈ K0.foldPad ++ [K0.core.productHigh, K0.core.outHigh, K0.core.workHigh, K0.core.cin,
      K0.core.normFlag, K0.core.modFlag] ++ K0.core.out ++ K0.core.product ++ K0.core.work.drop 163) : u.basis q = b0 q :=
    eu.2.2 q (ECDSAAdd.Entrant.accReg_away K0 hn q hq)
  have u_fpZero (q : Wire) (hq : q ∈ K0.foldPad ∨ q ∈ K0.core.work.drop 163) : u.basis q = false :=
    (keepU q (by
      rcases hq with h | h
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h)))
      · exact List.mem_append_right _ h)).trans (fpZero q hq)
  have accU : mappedValue (StairSquareBEFold.bitsB K0) u.basis = A := by
    rw [StairSquareBEFold.bitsB_value]; exact eu.2.1
  have outU : regValue K0.core.out u.basis = O :=
    (regValue_congr _ _ _ (fun q hq => keepU q (by simp [hq]))).trans hf.1
  have hp : SquareReduction.p + SquareReduction.c = 2 ^ 256 := by
    norm_num [SquareReduction.p, SquareReduction.B, SquareReduction.c]
  have hAp : A < SquareReduction.p := lt_of_lt_of_le hA (by norm_num [SquareReduction.p, SquareReduction.B, SquareReduction.c])
  have carryU : ∀ q ∈ (StairSquareBEFold.coreB K0).carry, u.basis q = false := by
    intro q hq
    rcases StairSquareBEFold.carryB_mem K0 q hq with h | h | h | h
    · exact (keepU q (by simp [h])).trans (padZero q h)
    · exact (keepU q (by simp [h])).trans (workZero q (List.mem_of_mem_drop h))
    · subst h; exact (keepU _ (by simp)).trans clean.productHigh
    · subst h; exact (keepU _ (by simp)).trans clean.workHigh
  have hzU : ∀ b ∈ (StairSquareBEFold.bitsB K0).take 4, StairSquareBEFoldS.ZeroRead u.basis b := by
    intro bb hbb
    have hacc : (StairSquareBEFold.bitsB K0).take 4 = (mappedRead (ECDSAAdd.Entrant.accReg K0) false).take 4 := by
      have hlen : 4 ≤ (mappedRead (ECDSAAdd.Entrant.accReg K0) false).length := by
        simp [mappedRead, ECDSAAdd.Entrant.accReg, hwK.core.work]
      rw [StairSquareBEFold.bitsB, List.take_append_of_le_length hlen]
    rw [hacc, mappedRead, ← List.map_take] at hbb
    obtain ⟨w, hw4, rfl⟩ := List.mem_map.mp hbb
    exact ⟨w, rfl, StairSquareBEFoldS.regValue_low4 _ u.basis A eu.2.1 h16 w hw4⟩
  exact ⟨accU, hAp, outU, (keepU _ (by simp)).trans clean.outHigh,
    (keepU _ (by simp)).trans clean.modFlag, carryU, (keepU _ (by simp)).trans clean.cin,
    hzU, u_fpZero⟩
private theorem squareMiddleAtLayout (L : CuccaroStreamedSquareWideLayout)
    (w : (StairSquareBEFold.coreB L).Widths 256) (nd : (StairSquareBEFold.coreB L).wires.Nodup)
    (bitsOk : BitsOK (StairSquareBEFold.coreB L) 256 (StairSquareBEFold.bitsB L))
    (A O : Nat) (u : State) (t : List Bool)
    (acc : mappedValue (StairSquareBEFold.bitsB L) u.basis = A)
    (bound : A < SquareReduction.p) (hO : O < SquareReduction.p)
    (outVal : regValue L.core.out u.basis = O)
    (high : u.basis L.core.outHigh = false) (flag : u.basis L.core.modFlag = false)
    (carry : ∀ q ∈ (StairSquareBEFold.coreB L).carry, u.basis q = false)
    (cin : u.basis L.core.cin = false)
    (low : ∀ b ∈ (StairSquareBEFold.bitsB L).take 4, StairSquareBEFoldS.ZeroRead u.basis b) :
    ∀ q ∉ L.core.out, (run (StairSquareBEFoldS.midBs L) t u).basis q = u.basis q :=
  squareMiddlePreservesOutside (StairSquareBEFold.coreB L) 256 SquareReduction.c SquareReduction.p
    w nd (StairSquareBEFold.bitsB L) bitsOk (by decide)
    (by norm_num [SquareReduction.p, SquareReduction.B, SquareReduction.c])
    (by norm_num [SquareReduction.c]) (by norm_num) u t A O acc bound hO outVal high flag carry cin low

private theorem squareMiddleBasisAtK0 (A O : Nat) (u : State) (t : List Bool)
    (facts : SquareMiddleInputs A O u) (hO : O < SquareReduction.p) :
    ∀ q ∉ K0.core.out, (run (StairSquareBEFoldS.midBs K0) t u).basis q = u.basis q :=
  squareMiddleAtLayout K0 (StairSquareBEFold.coreB_widths K0 hwK) StairSquareBChecks.coreB_nodup
    StairSquareBChecks.bitsB_ok A O u t facts.acc facts.bound hO facts.outVal facts.high facts.flag
    facts.carry facts.cin facts.low

private theorem squareMiddleWithRelabel (pairs : List (Wire × Wire)) (P : Program)
    (out : List Wire) (u : State) (t : List Bool)
    (keep : ∀ q ∉ out, (run P t u).basis q = u.basis q)
    (holes : ∀ ab ∈ pairs, u.basis ab.1 = false) (hosts : ∀ ab ∈ pairs, u.basis ab.2 = false)
    (outside : ∀ ab ∈ pairs, ab.1 ∉ out) (untouched : ∀ ab ∈ pairs, ab.2 ∉ wires P) :
    let v := run P t u
    run (hostRename pairs P) t u = v ∧ ∀ q ∉ out, v.basis q = u.basis q := by
  exact ⟨hostRename_run_eq pairs P u t holes hosts
    (fun ab hit => (keep ab.1 (outside ab hit)).trans (holes ab hit)) untouched, keep⟩

private theorem accFoldB24MiddleFrame (base : BasisState) (hc : K0.PairClean base) (O : Nat) (hO : O < SquareReduction.p)
    (h16 : Acc.accVal base 0 (ControlLoan1589BFFold.eItem K0).spec % 16 = 0)
    (s : State) (hf : SquareFrame K0.core.out base O s.basis) (u : State)
    (eu : u.phase = s.phase ∧
      SquareFrame (ECDSAAdd.Entrant.accReg K0) s.basis (Acc.accVal base 0 (ControlLoan1589BFFold.eItem K0).spec) u.basis) (t : List Bool) :
    let v := run (StairSquareBEFoldS.midBs K0) t u
    run (hostRename midSwapB (StairSquareBEFoldS.midBs K0)) t u = v ∧
      ∀ q ∉ K0.core.out, v.basis q = u.basis q := by
  have facts := squareMiddleInputs base hc O hO h16 s hf u eu
  exact squareMiddleWithRelabel midSwapB (StairSquareBEFoldS.midBs K0) K0.core.out u t
    (squareMiddleBasisAtK0 _ O u t facts hO)
    (fun ab h => facts.clear ab.1 (midSwapB_geom.2.1 ab h).1)
    (fun ab h => facts.clear ab.2 (Or.inr (midSwapB_geom.2.1 ab h).2.2.1))
    (fun ab h => (midSwapB_geom.2.1 ab h).2.1) midSwapB_hostFree
end

private theorem accFoldB24RestoreFrame (base : BasisState) (hc : K0.PairClean base) (O : Nat) (hO : O < SquareReduction.p)
    (h16 : Acc.accVal base 0 (ControlLoan1589BFFold.eItem K0).spec % 16 = 0)
    (s : State) (hf : SquareFrame K0.core.out base O s.basis) (u : State)
    (eu : u.phase = s.phase ∧
      SquareFrame (ECDSAAdd.Entrant.accReg K0) s.basis (Acc.accVal base 0 (ControlLoan1589BFFold.eItem K0).spec) u.basis) (v : State) (v_keep : ∀ q ∉ K0.core.out, v.basis q = u.basis q)
    (t : List Bool) : run (hostRename fillSwapB (SourceFourPrefix130Develop.fillOutKnown K0 (ControlLoan1589BFFold.eItem K0))) t v = run (SourceFourPrefix130Develop.fillOutKnown K0 (ControlLoan1589BFFold.eItem K0)) t v := by
  have hn := LowAccCarryDevelop.layout_nodup
  have hnB := StairSquareBChecks.coreB_nodup
  have hbB := StairSquareBChecks.bitsB_ok
  have clean := K0.squareFrame_clean hn base s.basis O hf hc
  let b0 := s.basis
  have prodOut := K0.product_out_disjoint hn
  have workZero : ∀ q ∈ K0.core.work, b0 q = false := (regValue_zero _ _).mp clean.work
  have padZero : ∀ q ∈ K0.foldPad, b0 q = false := (regValue_zero _ _).mp clean.pad
  have dropZero : ∀ q ∈ K0.core.work.drop 163, b0 q = false := fun q hq => workZero q (List.mem_of_mem_drop hq)
  have fpZero : ∀ q, (q ∈ K0.foldPad ∨ q ∈ K0.core.work.drop 163) → b0 q = false :=
    fun q hq => hq.elim (padZero q) (dropZero q)
  have hz : ∀ q ∈ accZ K0, b0 q = false := by
    intro q hq; rcases accZ_mem K0 q hq with h | h
    · exact padZero q h
    · exact workZero q (List.mem_of_mem_drop h)
  have hb : ∀ q ∈ accBank K0, b0 q = false := fun q hq => padZero q (List.mem_of_mem_take hq)
  have hW0 : ∀ q ∈ wTemp K0, b0 q = false := fun q hq => workZero q (wTemp_work K0 q hq)
  have prodNotOut (q : Wire) (hq : q ∈ K0.core.product) : q ∉ K0.core.out := fun ho => List.disjoint_left.mp prodOut hq ho
  have agree0 : ∀ q ∈ K0.core.product, b0 q = base q := fun q hq => hf.2 q (prodNotOut q hq)
  let a := ControlLoan1589BFFold.eItem K0
  have hv : AccView K0 base a := ControlLoan1589BFFold.eItem_view K0 hwK base
  let A := Acc.accVal base 0 a.spec
  have hA : A < 2 ^ 163 := Acc.accVal_lt base 163 a.spec 0 (by norm_num) hv.specValid
  have keepU (q : Wire) (hq : q ∈ K0.foldPad ++ [K0.core.productHigh, K0.core.outHigh, K0.core.workHigh, K0.core.cin,
      K0.core.normFlag, K0.core.modFlag] ++ K0.core.out ++ K0.core.product ++ K0.core.work.drop 163) : u.basis q = b0 q :=
    eu.2.2 q (ECDSAAdd.Entrant.accReg_away K0 hn q hq)
  have u_fpZero (q : Wire) (hq : q ∈ K0.foldPad ∨ q ∈ K0.core.work.drop 163) : u.basis q = false :=
    (keepU q (by
      rcases hq with h | h
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h)))
      · exact List.mem_append_right _ h)).trans (fpZero q hq)
  let base2 : BasisState := fun q => if q ∈ K0.core.out then v.basis q else b0 q
  have b2off (q : Wire) (hq : q ∉ K0.core.out) : base2 q = b0 q := by simp [base2, hq]
  have auxAway (q : Wire) (hq : q ∈ K0.foldPad ++ K0.core.work ++ [K0.core.productHigh, K0.core.outHigh,
      K0.core.workHigh, K0.core.cin, K0.core.normFlag, K0.core.modFlag]) : q ∉ K0.core.out :=
    (K0.pairAuxAway hn q hq).2
  have accOut (q : Wire) (hq : q ∈ ECDSAAdd.Entrant.accReg K0) : q ∉ K0.core.out :=
    auxAway q (by simp [accReg_work K0 q hq])
  have frame2 : SquareFrame (ECDSAAdd.Entrant.accReg K0) base2 A v.basis := by
    refine ⟨(regValue_congr _ _ _ (fun q hq => v_keep q (accOut q hq))).trans eu.2.1, fun q hq => ?_⟩
    by_cases ho : q ∈ K0.core.out
    · simp [base2, ho]
    · rw [b2off q ho, v_keep q ho]; exact eu.2.2 q hq
  have hz2 : ∀ q ∈ accZ K0, base2 q = false := fun q hq => by
    have ho : q ∉ K0.core.out := by
      simp only [accZ, List.mem_append] at hq
      rcases hq with hq | hq
      · exact auxAway q (by simp [List.mem_of_mem_drop hq])
      · exact auxAway q (by simp [List.mem_of_mem_drop hq])
    rw [b2off q ho]; exact hz q hq
  have hb2 : ∀ q ∈ accBank K0, base2 q = false := fun q hq => by
    rw [b2off q (auxAway q (by simp [List.mem_of_mem_take hq]))]; exact hb q hq
  have hi2 : base2 K0.core.cin = false := by rw [b2off _ (auxAway _ (by simp))]; exact clean.cin
  have hW2 : ∀ q ∈ wTemp K0, base2 q = false := fun q hq => by
    rw [b2off q (auxAway q (by simp [wTemp_work K0 q hq]))]; exact hW0 q hq
  have agree2 : ∀ q ∈ K0.core.product, base2 q = base q := fun q hq => (b2off q (prodNotOut q hq)).trans (agree0 q hq)
  have eo := SourceFourPrefix130Develop.fillOutKnown_triple K0 hwK hn base a hv base2 agree2 hz2 hb2 hi2 hW2 v t frame2
  exact hostRename_run_eq fillSwapB (SourceFourPrefix130Develop.fillOutKnown K0 a) v t
    (fun ab hab => (v_keep ab.1 (fillSwapB_geom.2.1 ab hab).2.1).trans (u_fpZero ab.1 (Or.inr (fillSwapB_geom.2.1 ab hab).1)))
    (fun ab hab => (v_keep ab.2 (fillSwapB_geom.2.1 ab hab).2.2.2.1).trans (u_fpZero ab.2 (fillSwapB_geom.2.1 ab hab).2.2.1))
    (fun ab hab => by
      have na : ab.1 ∉ ECDSAAdd.Entrant.accReg K0 :=
        ECDSAAdd.Entrant.accReg_away K0 hn ab.1 (by simp [(fillSwapB_geom.2.1 ab hab).1])
      exact (eo.2.2 ab.1 na).trans ((b2off ab.1 (fillSwapB_geom.2.1 ab hab).2.1).trans (dropZero ab.1 (fillSwapB_geom.2.1 ab hab).1)))
    fillSwapB_hostFree.2

private theorem accFoldB24Compose (F K L F' K' L' : Program) (m : List Bool) (s : State)
    (countF : measurementCount F' = measurementCount F)
    (countK : measurementCount K' = measurementCount K)
    (first : run F' (m.take (measurementCount F)) s = run F (m.take (measurementCount F)) s)
    (middle : let u := run F (m.take (measurementCount F)) s
      let t := (m.drop (measurementCount F)).take (measurementCount K)
      run K' t u = run K t u)
    (last : let u := run F (m.take (measurementCount F)) s
      let t := (m.drop (measurementCount F)).take (measurementCount K)
      let v := run K t u
      let t' := (m.drop (measurementCount F)).drop (measurementCount K)
      run L' t' v = run L t' v) :
    run (F' ++ (K' ++ L')) m s = run (F ++ (K ++ L)) m s := by
  dsimp only at middle last
  simp only [run_append, countF, countK, first, middle, last]

private theorem squareFoldProgramShape :
    accFoldB24 = (hostRename fillSwapB (OwnDiagAll12Square.fillInK K0 (ControlLoan1589BFFold.eItem K0)) ++
      hostRename midSwapB (StairSquareBEFoldS.midBs K0)) ++
      hostRename fillSwapB (SourceFourPrefix130Develop.fillOutKnown K0 (ControlLoan1589BFFold.eItem K0)) := rfl

private theorem squareStockProgramShape :
    StairSquareBEFoldS.accFoldBs K0 (ControlLoan1589BFFold.eItem K0) =
      (OwnDiagAll12Square.fillInK K0 (ControlLoan1589BFFold.eItem K0) ++
       StairSquareBEFoldS.midBs K0) ++ SourceFourPrefix130Develop.fillOutKnown K0 (ControlLoan1589BFFold.eItem K0) := rfl

private theorem squareThreeFrames (F K L F' K' L' full full' : Program)
    (P : State → Prop) (Q : State → State → Prop) (s : State) (m : List Bool)
    (newShape : full' = (F' ++ K') ++ L') (oldShape : full = (F ++ K) ++ L)
    (nF : measurementCount F' = measurementCount F) (nK : measurementCount K' = measurementCount K)
    (fill : ∀ t, run F' t s = run F t s ∧ P (run F t s))
    (move : ∀ u, P u → ∀ t, run K' t u = run K t u ∧ Q u (run K t u))
    (undo : ∀ u, P u → ∀ v, Q u v → ∀ t, run L' t v = run L t v) :
    run full' m s = run full m s := by
  let tF := m.take (measurementCount F)
  let tK := (m.drop (measurementCount F)).take (measurementCount K)
  let tL := (m.drop (measurementCount F)).drop (measurementCount K)
  let u := run F tF s
  let v := run K tK u
  have first := fill tF
  have middle := move u first.2 tK
  have last := undo u first.2 v middle.2 tL
  rw [newShape, oldShape, List.append_assoc F' K' L', List.append_assoc F K L]
  exact accFoldB24Compose F K L F' K' L' m s nF nK first.1 middle.1 last

private theorem accFoldB24_run (base : BasisState) (hc : K0.PairClean base) (O : Nat) (hO : O < SquareReduction.p)
    (h16 : Acc.accVal base 0 (ControlLoan1589BFFold.eItem K0).spec % 16 = 0)
    (s : State) (m : List Bool) (hf : SquareFrame K0.core.out base O s.basis) :
    run accFoldB24 m s = run (StairSquareBEFoldS.accFoldBs K0 (ControlLoan1589BFFold.eItem K0)) m s := by
  let a := ControlLoan1589BFFold.eItem K0
  let F := OwnDiagAll12Square.fillInK K0 a
  let K := StairSquareBEFoldS.midBs K0
  let L := SourceFourPrefix130Develop.fillOutKnown K0 a
  let P := fun u : State => u.phase = s.phase ∧
    SquareFrame (ECDSAAdd.Entrant.accReg K0) s.basis (Acc.accVal base 0 a.spec) u.basis
  let Q := fun (u v : State) => ∀ q ∉ K0.core.out, v.basis q = u.basis q
  exact squareThreeFrames F K L (hostRename fillSwapB F) (hostRename midSwapB K)
    (hostRename fillSwapB L) (StairSquareBEFoldS.accFoldBs K0 a) accFoldB24 P Q s m
    squareFoldProgramShape squareStockProgramShape (hostRename_counts fillSwapB F).2
    (hostRename_counts midSwapB K).2
    (accFoldB24FillFrame base hc O hO h16 s hf)
    (accFoldB24MiddleFrame base hc O hO h16 s hf)
    (accFoldB24RestoreFrame base hc O hO h16 s hf)

theorem efoldB24_ok : StairSqBodyB.EFoldOK efoldB24 := by
  have baseOK := StairSquareBEFoldS.efoldS_ok
  have hbaseP := StairSquareBEFoldS.efoldS_physical
  simp only [StairSquareBEFoldS.efoldS, StairSquareBEFoldS.eFoldBs, StairSquareBEFoldS.accFoldBs,
    lb_eq_K0, cb_eq_G0, lbC_eq_K0, cbC_eq_G0, gatePhysical_append] at hbaseP
  have hPhys : GatePhysical efoldB24 := by
    simp only [efoldB24, accFoldB24, gatePhysical_append]
    exact ⟨hbaseP.1, ⟨⟨⟨hostRename_physical _ _ hbaseP.2.1.1.1,
      hostRename_physical _ _ hbaseP.2.1.1.2⟩,
      hostRename_physical _ _ hbaseP.2.1.2⟩, hbaseP.2.2⟩⟩
  have hFrame : StairSqBodyB.EFoldFrame efoldB24 := by
    intro b clean O E hO
    have f1 := ControlLoan1589BFFold.eFlip_step K0 hwK LowAccCarryDevelop.layout_nodup b G0 LowAccCarryDevelop.control_outside O E 0
    have f2 : Triple (BState K0 b O (ControlLoan1589BFFold.flipE (b G0) E) 0) accFoldB24
        (BState K0 b ((4294968272 * ControlLoan1589BFFold.flipE (b G0) E + (SquareReduction.p - 1 - O)) % SquareReduction.p)
          (ControlLoan1589BFFold.flipE (b G0) E) 0) := by
      apply ControlLoan1589BFFold.lift_out K0 LowAccCarryDevelop.layout_nodup b O (ControlLoan1589BFFold.flipE (b G0) E) 0 _ accFoldB24
      intro s m h
      have e : Acc.accVal s.basis 0 (ControlLoan1589BFFold.eItem K0).spec = 4294968272 * ControlLoan1589BFFold.flipE (b G0) E := by
        rw [show (ControlLoan1589BFFold.eItem K0).spec = ECDSAAdd.Entrant.earlyHTerms (ControlLoan1589BFFold.eReg K0) from rfl,
          ControlLoan1589BFFold.accVal_earlyH, h.2.1]
      have hEq := accFoldB24_run s.basis (ControlLoan1589BFFold.bstate_clean K0 LowAccCarryDevelop.layout_nodup b clean O _ s.basis h)
        O hO (by rw [e]; omega) s m ⟨h.1, fun _ _ => rfl⟩
      rw [hEq]
      have tr := StairSquareBEFoldS.accFoldBs_frame K0 hwK LowAccCarryDevelop.layout_nodup
        StairSquareBChecks.coreB_nodup StairSquareBChecks.bitsB_ok s.basis (ControlLoan1589BFFold.eItem K0)
        (ControlLoan1589BFFold.eItem_view K0 hwK s.basis)
        (ControlLoan1589BFFold.bstate_clean K0 LowAccCarryDevelop.layout_nodup b clean O _ s.basis h)
        O hO (by rw [e]; omega) s m ⟨h.1, fun _ _ => rfl⟩
      rw [e] at tr; exact ⟨tr.1, tr.2.1, tr.2.2⟩
    have f3 := ControlLoan1589BFFold.eFlip_step K0 hwK LowAccCarryDevelop.layout_nodup b G0 LowAccCarryDevelop.control_outside
      ((4294968272 * ControlLoan1589BFFold.flipE (b G0) E + (SquareReduction.p - 1 - O)) % SquareReduction.p)
      (ControlLoan1589BFFold.flipE (b G0) E) 0
    rw [ControlLoan1589BFFold.flipE_flipE] at f3
    exact f1.seq (f2.seq f3)
  have hSup : wires efoldB24 ⊆ (G0 :: K0.wires).toFinset := by
    have hS := baseOK.2.1
    simp only [StairSquareBEFoldS.efoldS, StairSquareBEFoldS.eFoldBs, StairSquareBEFoldS.accFoldBs,
      lb_eq_K0, cb_eq_G0, lbC_eq_K0, cbC_eq_G0, wires_append, Finset.union_subset_iff] at hS
    intro q hq
    simp only [efoldB24, accFoldB24, wires_append, Finset.mem_union] at hq
    rcases hq with h | (((h | h) | h) | h)
    · exact hS.1 h
    · rcases Finset.mem_union.mp (hostRename_support fillSwapB _ fillSwapB_geom.1 fillSwapB_hostFree.1 h) with h' | h'
      · exact hS.2.1.1.1 (Finset.mem_sdiff.mp h').1
      · exact List.mem_toFinset.mpr (List.mem_cons_of_mem G0 (fillSwapB_geom.2.2 q (List.mem_toFinset.mp h')).1)
    · rcases Finset.mem_union.mp (hostRename_support midSwapB _ midSwapB_geom.1 midSwapB_hostFree h) with h' | h'
      · exact hS.2.1.1.2 (Finset.mem_sdiff.mp h').1
      · exact List.mem_toFinset.mpr (List.mem_cons_of_mem G0 (midSwapB_geom.2.2 q (List.mem_toFinset.mp h')).1)
    · rcases Finset.mem_union.mp (hostRename_support fillSwapB _ fillSwapB_geom.1 fillSwapB_hostFree.2 h) with h' | h'
      · exact hS.2.1.2 (Finset.mem_sdiff.mp h').1
      · exact List.mem_toFinset.mpr (List.mem_cons_of_mem G0 (fillSwapB_geom.2.2 q (List.mem_toFinset.mp h')).1)
    · exact hS.2.2 h
  have hHoles : ∀ q ∈ StairSqLoopA.holes, q ∉ wires efoldB24 := by
    have hAv := baseOK.2.2.1
    simp only [StairSquareBEFoldS.efoldS, StairSquareBEFoldS.eFoldBs, StairSquareBEFoldS.accFoldBs,
      lb_eq_K0, cb_eq_G0, lbC_eq_K0, cbC_eq_G0, wires_append, Finset.mem_union, not_or] at hAv
    intro q hq bad
    have hqhs : q ∈ hs := List.mem_append_left _ hq
    simp only [efoldB24, accFoldB24, wires_append, Finset.mem_union] at bad
    rcases bad with h | (((h | h) | h) | h)
    · exact (hAv q hq).1 h
    · rcases Finset.mem_union.mp (hostRename_support fillSwapB _ fillSwapB_geom.1 fillSwapB_hostFree.1 h) with h' | h'
      · exact (hAv q hq).2.1.1.1 (Finset.mem_sdiff.mp h').1
      · exact (fillSwapB_geom.2.2 q (List.mem_toFinset.mp h')).2.1 hqhs
    · rcases Finset.mem_union.mp (hostRename_support midSwapB _ midSwapB_geom.1 midSwapB_hostFree h) with h' | h'
      · exact (hAv q hq).2.1.1.2 (Finset.mem_sdiff.mp h').1
      · exact (midSwapB_geom.2.2 q (List.mem_toFinset.mp h')).2.1 hqhs
    · rcases Finset.mem_union.mp (hostRename_support fillSwapB _ fillSwapB_geom.1 fillSwapB_hostFree.2 h) with h' | h'
      · exact (hAv q hq).2.1.2 (Finset.mem_sdiff.mp h').1
      · exact (fillSwapB_geom.2.2 q (List.mem_toFinset.mp h')).2.1 hqhs
    · exact (hAv q hq).2.2 h
  exact ⟨hFrame, hSup, hHoles, hPhys⟩

private theorem efoldB24_avoids_workTB_H17B :
    (∀ q ∈ workTB, q ∉ wires efoldB24) ∧ (∀ q ∈ H17_B, q ∉ wires efoldB24) := by
  have hflip : ∀ q ∈ workTB ++ H17_B, q ∉ wires (ControlLoan1589BFFold.eFlip K0 G0) :=
    StairSquareBChecks.touchedAny_spec _ _
      (StairSquareBChecks.K2Hit.touchedAny_of_mask _ _ (by rw [workTB_lit, K0_eq, G0_eq]; decide +kernel))
  have hsupF := StairSquareBChecks.K2Fill.efill_support K0 hwK LowAccCarryDevelop.layout_nodup
  have hF_rem : ∀ q ∈ workTB ++ H17_B, q ∉ holesOf fillSwapB → q ∉ StairSquareBChecks.K2Fill.efillS K0 := by
    intro q hq hnh
    exact (by rw [workTB_lit, fillSwapB, efSwapB_lit, K0_eq]; decide +kernel :
      ∀ x ∈ workTB ++ H17_B, x ∉ holesOf fillSwapB → x ∉ StairSquareBChecks.K2Fill.efillS K0) q hq hnh
  have hM_rem : ∀ q ∈ workTB ++ H17_B, q ∉ holesOf midSwapB →
      q ∉ (StairSquareBEFold.coreB K0).out ++ (StairSquareBEFold.coreB K0).carry ++
        [(StairSquareBEFold.coreB K0).high, (StairSquareBEFold.coreB K0).cin,
         (StairSquareBEFold.coreB K0).flag] ++ ECDSAAdd.Entrant.accReg K0 := by
    intro q hq hnh
    exact (by rw [workTB_lit, midSwapB, K0_eq]; decide +kernel :
      ∀ x ∈ workTB ++ H17_B, x ∉ holesOf midSwapB →
        x ∉ (StairSquareBEFold.coreB K0).out ++ (StairSquareBEFold.coreB K0).carry ++
          [(StairSquareBEFold.coreB K0).high, (StairSquareBEFold.coreB K0).cin,
           (StairSquareBEFold.coreB K0).flag] ++ ECDSAAdd.Entrant.accReg K0) q hq hnh
  have hboth : ∀ q ∈ workTB ++ H17_B, q ∉ wires efoldB24 := by
    intro q hq bad
    simp only [efoldB24, accFoldB24, wires_append, Finset.mem_union] at bad
    rcases bad with h | (((h | h) | h) | h)
    · exact hflip q hq h
    · by_cases hh : q ∈ holesOf fillSwapB
      · exact hostRename_avoids fillSwapB _ fillSwapB_geom.1 fillSwapB_hostFree.1 q hh h
      · rcases Finset.mem_union.mp (hostRename_support fillSwapB _ fillSwapB_geom.1 fillSwapB_hostFree.1 h) with h' | h'
        · exact hF_rem q hq hh (List.mem_toFinset.mp (hsupF.1 (Finset.mem_sdiff.mp h').1))
        · have hg := fillSwapB_geom.2.2 q (List.mem_toFinset.mp h')
          rcases List.mem_append.mp hq with hw | h14
          · exact hg.2.2.1 hw
          · exact hg.2.2.2.1 h14
    · by_cases hh : q ∈ holesOf midSwapB
      · exact hostRename_avoids midSwapB _ midSwapB_geom.1 midSwapB_hostFree q hh h
      · rcases Finset.mem_union.mp (hostRename_support midSwapB _ midSwapB_geom.1 midSwapB_hostFree h) with h' | h'
        · have hs' := StairSquareBMapped.qprogM_support (StairSquareBEFold.coreB K0)
            (StairSquareBEFold.bitsB K0) SquareReduction.p (StairSquareBEFoldS.midBs_wires K0 (Finset.mem_sdiff.mp h').1)
          rw [StairSquareBEFold.bitsB_wires] at hs'
          exact hM_rem q hq hh (List.mem_toFinset.mp hs')
        · have hg := midSwapB_geom.2.2 q (List.mem_toFinset.mp h')
          rcases List.mem_append.mp hq with hw | h14
          · exact hg.2.2.1 hw
          · exact hg.2.2.2.1 h14
    · by_cases hh : q ∈ holesOf fillSwapB
      · exact hostRename_avoids fillSwapB _ fillSwapB_geom.1 fillSwapB_hostFree.2 q hh h
      · rcases Finset.mem_union.mp (hostRename_support fillSwapB _ fillSwapB_geom.1 fillSwapB_hostFree.2 h) with h' | h'
        · exact hF_rem q hq hh (List.mem_toFinset.mp (hsupF.2 (Finset.mem_sdiff.mp h').1))
        · have hg := fillSwapB_geom.2.2 q (List.mem_toFinset.mp h')
          rcases List.mem_append.mp hq with hw | h14
          · exact hg.2.2.1 hw
          · exact hg.2.2.2.1 h14
    · exact hflip q hq h
  exact ⟨fun q hq => hboth q (List.mem_append_left _ hq), fun q hq => hboth q (List.mem_append_right _ hq)⟩

theorem efoldB24_avoids_hs : ∀ q ∈ hs, q ∉ wires efoldB24 := by
  intro q hq bad
  have h44 := StairSquareBEFoldK.efold_avoids q hq
  simp only [StairSquareBEFoldK.efold, StairSquareBEFold.eFoldB, StairSquareBEFold.accFoldB,
    lb_eq_K0, cb_eq_G0, lbC_eq_K0, cbC_eq_G0, wires_append, Finset.mem_union, not_or] at h44
  simp only [efoldB24, accFoldB24, wires_append, Finset.mem_union] at bad
  rcases bad with h | (((h | h) | h) | h)
  · exact h44.1 h
  · rcases Finset.mem_union.mp (hostRename_support fillSwapB _ fillSwapB_geom.1 fillSwapB_hostFree.1 h) with h' | h'
    · exact h44.2.1.1.1 (Finset.mem_sdiff.mp h').1
    · exact (fillSwapB_geom.2.2 q (List.mem_toFinset.mp h')).2.1 hq
  · rcases Finset.mem_union.mp (hostRename_support midSwapB _ midSwapB_geom.1 midSwapB_hostFree h) with h' | h'
    · exact h44.2.1.1.2 (StairSquareBEFoldS.midBs_wires K0 (Finset.mem_sdiff.mp h').1)
    · exact (midSwapB_geom.2.2 q (List.mem_toFinset.mp h')).2.1 hq
  · rcases Finset.mem_union.mp (hostRename_support fillSwapB _ fillSwapB_geom.1 fillSwapB_hostFree.2 h) with h' | h'
    · exact h44.2.1.2 (Finset.mem_sdiff.mp h').1
    · exact (fillSwapB_geom.2.2 q (List.mem_toFinset.mp h')).2.1 hq
  · exact h44.2.2 h

theorem efoldB24_normFlag : K0.core.normFlag ∉ wires efoldB24 := by
  have hnf := StairSquareBEFoldK.efold_normFlag
  simp only [StairSquareBEFoldK.efold, StairSquareBEFold.eFoldB, StairSquareBEFold.accFoldB,
    lb_eq_K0, cb_eq_G0, lbC_eq_K0, cbC_eq_G0, wires_append, Finset.mem_union, not_or] at hnf
  intro bad
  simp only [efoldB24, accFoldB24, wires_append, Finset.mem_union] at bad
  rcases bad with h | (((h | h) | h) | h)
  · exact hnf.1 h
  · rcases Finset.mem_union.mp (hostRename_support fillSwapB _ fillSwapB_geom.1 fillSwapB_hostFree.1 h) with h' | h'
    · exact hnf.2.1.1.1 (Finset.mem_sdiff.mp h').1
    · exact (fillSwapB_geom.2.2 _ (List.mem_toFinset.mp h')).2.2.2.2 rfl
  · rcases Finset.mem_union.mp (hostRename_support midSwapB _ midSwapB_geom.1 midSwapB_hostFree h) with h' | h'
    · exact hnf.2.1.1.2 (StairSquareBEFoldS.midBs_wires K0 (Finset.mem_sdiff.mp h').1)
    · exact (midSwapB_geom.2.2 _ (List.mem_toFinset.mp h')).2.2.2.2 rfl
  · rcases Finset.mem_union.mp (hostRename_support fillSwapB _ fillSwapB_geom.1 fillSwapB_hostFree.2 h) with h' | h'
    · exact hnf.2.1.2 (Finset.mem_sdiff.mp h').1
    · exact (fillSwapB_geom.2.2 _ (List.mem_toFinset.mp h')).2.2.2.2 rfl
  · exact hnf.2.2 h

theorem efoldB24_counts :
    toffoliCount efoldB24 = toffoliCount StairSquareBEFoldS.efoldS ∧
    measurementCount efoldB24 = measurementCount StairSquareBEFoldS.efoldS ∧
    Challenge.gateSlots efoldB24 = Challenge.gateSlots StairSquareBEFoldS.efoldS := by
  simp only [efoldB24, accFoldB24, StairSquareBEFoldS.efoldS, StairSquareBEFoldS.eFoldBs,
    StairSquareBEFoldS.accFoldBs, lb_eq_K0, cb_eq_G0, lbC_eq_K0, cbC_eq_G0, toffoliCount_append, measurementCount_append,
    Challenge.gateSlots_append, (hostRename_counts _ _).1, (hostRename_counts _ _).2, hostRename_slots]
  exact ⟨trivial, trivial, trivial⟩

/-! ### Branch B body (`bodyB24`) correctness, avoidance, physicality, counts, and slots -/

theorem bodyB24_ok : BodyBOK bodyB24 := by
  have hn := LowAccCarryDevelop.layout_nodup
  have sup : wires bodyB24 ⊆ (G0 :: K0.wires).toFinset := by
    have sp1 := directFold_rename_support foldPairsB24 (negP K0) (negP_count K0) foldPairsB24_geom.1 (fun ab hab => (foldPairsB24_geom.2.2.2.1 ab hab).2.2.1)
    have sp2 := directFold_rename_support foldPairsB24 (rot128F K0) (rot128F_count K0) foldPairsB24_geom.1 (fun ab hab => (foldPairsB24_geom.2.2.2.1 ab hab).2.2.1)
    have direct_in_K0 (f : MeasuredSquareFold) (hc : ∀ q, f.src.count q ≤ K0.core.product.count q) :
        wires (directFoldQTq K0 f) ⊆ K0.wires.toFinset := by
      intro q hq
      have h1 := List.count_pos_iff.mpr (List.mem_toFinset.mp (directFoldQ_supportTq K0 f hq))
      have h2 := hc q
      simp only [directWires, List.count_append, List.count_cons, List.count_nil] at h1
      exact List.mem_toFinset.mpr (List.count_pos_iff.mp (by
        simp only [CuccaroStreamedSquareWideLayout.wires, CuccaroStreamedSquareLayout.wires,
          List.count_append, List.count_cons, List.count_nil]; omega))
    have f1 : wires dF1B24 ⊆ (G0 :: K0.wires).toFinset := by
      intro q hq; rcases Finset.mem_union.mp (sp1 hq) with h | h
      · exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp (direct_in_K0 (negP K0) (negP_count K0) (Finset.mem_sdiff.mp h).1)))
      · exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (foldPairsB24_geom.2.2.2.2 q (List.mem_toFinset.mp h)).2.2.2.1)
    have f2 : wires dF2B24 ⊆ (G0 :: K0.wires).toFinset := by
      intro q hq; rcases Finset.mem_union.mp (sp2 hq) with h | h
      · exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp (direct_in_K0 (rot128F K0) (rot128F_count K0) (Finset.mem_sdiff.mp h).1)))
      · exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (foldPairsB24_geom.2.2.2.2 q (List.mem_toFinset.mp h)).2.2.2.1)
    have park := ParkCarry10Develop.body_support StairSqBodyB.LB LowAccCarryDevelop.layout_widths LowAccCarryDevelop.layout_nodup StairSqBodyB.cB
    have fl : wires loopB24 ⊆ (G0 :: K0.wires).toFinset := by
      rw [← lb_eq_K0, ← cb_eq_G0]
      exact loopB24_support.trans (fun q hq => park (FullB99OptTemp.actual_subset hq))
    have fpad : wires (ReorderedRecordPadding.program 4 K0.core.cin) ⊆ (G0 :: K0.wires).toFinset := by
      intro q hq; rw [Finset.mem_singleton.mp (padding_wires 4 K0.core.cin hq)]
      exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (by simp [CuccaroStreamedSquareWideLayout.wires, CuccaroStreamedSquareLayout.wires]))
    have r0 := StairSqBodyB.bodyB_support44 hs (List.Sublist.refl _)
    simp only [StairSqBodyB.bodyB, StairSqBodyB.bodyBG, StairSquareBBody.bodyG, LowAccCarryDevelop.foldFor,
      lb_eq_K0, cb_eq_G0, wires_append, Finset.union_subset_iff] at r0
    simp only [bodyB24, StairSquareBBody.bodyG, LowAccCarryDevelop.foldFor, wires_append, Finset.union_subset_iff]
    have heSup : wires efoldB24 ⊆ (G0 :: K0.wires).toFinset := by rw [← lb_eq_K0, ← cb_eq_G0]; exact efoldB24_ok.2.1
    exact ⟨⟨f1, f2, ⟨r0.1.2.2.1.1, fl, r0.1.2.2.1.2.2.1, r0.1.2.2.1.2.2.2⟩, heSup, r0.1.2.2.2.2⟩, fpad⟩
  refine ⟨sup, ?_⟩
  intro base M hM hP hc hsum O hO hg hSource
  have hb : M ^ 2 < 2 ^ 256 := by simpa using square_bound M 128 hM
  have views := accA_views K0 hwK base M hM hP
  have v1 : K0.MeasuredFoldView base (negP K0) := views (.inl (negP K0)) (by simp [accAMix])
  have v2 : K0.MeasuredFoldView base (rot128F K0) := views (.inl (rot128F K0)) (by simp [accAMix])
  have pay1 : measuredFoldPayload base (negP K0) = M ^ 2 := by
    simp only [measuredFoldPayload, negP, pow_zero, Nat.mul_one]
    rw [K0.product_take_value hwK base (M ^ 2) hP 256 (by omega), Nat.mod_eq_of_lt hb]
  have pay2 : measuredFoldPayload base (rot128F K0) = (M ^ 2 / 2 ^ 128) % 2 ^ 128 + 2 ^ 128 * (M ^ 2 % 2 ^ 128) := by
    simp only [measuredFoldPayload, rot128F, pow_zero, Nat.mul_one]
    exact K0.rotated128_value hwK base (M ^ 2) hP
  have f1 : ∀ O0, O0 < SquareReduction.p → Triple (SquareFrame K0.core.out base O0) dF1B24
      (SquareFrame K0.core.out base ((M ^ 2 + (SquareReduction.p - 1 - O0)) % SquareReduction.p)) := by
    intro O0 hO0 s m hf
    have eq1 := directFold_rename_run foldPairsB24 (negP K0) (negP_count K0) (negP_length K0 hwK) rfl rfl
      (fun ab hab => ⟨(foldPairsB24_geom.2.2.2.1 ab hab).1, (foldPairsB24_geom.2.2.2.1 ab hab).2.1⟩)
      (fun ab hab => ⟨(foldPairsB24_geom.2.2.2.1 ab hab).2.2.1, (foldPairsB24_geom.2.2.2.1 ab hab).2.2.2.1⟩)
      base v1 hc O0 hO0 s m hf
    rw [dF1B24, eq1]
    have h := directFoldQ_frameTq K0 hwK hn base (negP K0) v1 rfl hc (negP_length K0 hwK) rfl O0 hO0 s m hf
    rwa [pay1] at h
  have f2 : ∀ O0, O0 < SquareReduction.p → Triple (SquareFrame K0.core.out base O0) dF2B24
      (SquareFrame K0.core.out base
        (((M ^ 2 / 2 ^ 128) % 2 ^ 128 + 2 ^ 128 * (M ^ 2 % 2 ^ 128) + (SquareReduction.p - 1 - O0)) % SquareReduction.p)) := by
    intro O0 hO0 s m hf
    have eq2 := directFold_rename_run foldPairsB24 (rot128F K0) (rot128F_count K0) (rot128F_length K0 hwK) rfl rfl
      (fun ab hab => ⟨(foldPairsB24_geom.2.2.2.1 ab hab).1, (foldPairsB24_geom.2.2.2.1 ab hab).2.1⟩)
      (fun ab hab => ⟨(foldPairsB24_geom.2.2.2.1 ab hab).2.2.1, (foldPairsB24_geom.2.2.2.1 ab hab).2.2.2.1⟩)
      base v2 hc O0 hO0 s m hf
    rw [dF2B24, eq2]
    have h := directFoldQ_frameTq K0 hwK hn base (rot128F K0) v2 rfl hc (rot128F_length K0 hwK) rfl O0 hO0 s m hf
    rwa [pay2] at h
  have raw := StairSquareBBody.frameG StairSqBodyB.LB LowAccCarryDevelop.layout_widths hn StairSqBodyB.cB LowAccCarryDevelop.control_outside
    loopB24 (by rw [lb_eq_K0]; exact loopB24_frame)
    efoldB24 (fun b clean O0 E0 hO0 => efoldB24_ok.1 b clean O0 E0 hO0)
    LocalRebuild.improved
    (fun b outB clean O0 E0 B0 hb old => LocalRebuildLift.transfer b outB clean O0 E0 B0 hb old)
    base M hM (by rw [lb_eq_K0]; exact hP) (by rw [lb_eq_K0]; exact hc) (by rw [lb_eq_K0]; exact hsum) O hO
    (by rw [cb_eq_G0]; exact hg) (by rw [lb_eq_K0, cb_eq_G0]; exact hSource)
    dF1B24 dF2B24 (by rw [lb_eq_K0]; exact f1) (by rw [lb_eq_K0]; exact f2)
  rw [lb_eq_K0, cb_eq_G0] at raw
  show Triple _ (StairSquareBBody.bodyG K0 dF1B24 dF2B24 loopB24 efoldB24 LocalRebuild.improved ++
    ReorderedRecordPadding.program 4 K0.core.cin) _
  apply raw.seq
  intro t r ht
  have hz : t.basis K0.core.cin = false :=
    (ht.2 K0.core.cin (K0.pairAuxAway hn _ (by simp)).2).trans hc.cin
  rw [ReorderedRecordPadding.run_zero 4 K0.core.cin t r hz]
  exact ⟨rfl, ht⟩

/-! Per-chunk bitmask receipts for `LocalRebuild.chunk0..17` avoiding `workTB ++ H17_B`. -/
private theorem rebuild_chunk0_B24_free : StairSquareBChecks.touchedAny LocalRebuild.chunk0 (workTB ++ H17_B) = false :=
  StairSquareBChecks.K2Hit.touchedAny_of_mask _ _ (by rw [workTB_lit]; decide +kernel)
private theorem rebuild_chunk1_B24_free : StairSquareBChecks.touchedAny LocalRebuild.chunk1 (workTB ++ H17_B) = false :=
  StairSquareBChecks.K2Hit.touchedAny_of_mask _ _ (by rw [workTB_lit]; decide +kernel)
private theorem rebuild_chunk2_B24_free : StairSquareBChecks.touchedAny LocalRebuild.chunk2 (workTB ++ H17_B) = false :=
  StairSquareBChecks.K2Hit.touchedAny_of_mask _ _ (by rw [workTB_lit]; decide +kernel)
private theorem rebuild_chunk3_B24_free : StairSquareBChecks.touchedAny LocalRebuild.chunk3 (workTB ++ H17_B) = false :=
  StairSquareBChecks.K2Hit.touchedAny_of_mask _ _ (by rw [workTB_lit]; decide +kernel)
private theorem rebuild_chunk4_B24_free : StairSquareBChecks.touchedAny LocalRebuild.chunk4 (workTB ++ H17_B) = false :=
  StairSquareBChecks.K2Hit.touchedAny_of_mask _ _ (by rw [workTB_lit]; decide +kernel)
private theorem rebuild_chunk5_B24_free : StairSquareBChecks.touchedAny LocalRebuild.chunk5 (workTB ++ H17_B) = false :=
  StairSquareBChecks.K2Hit.touchedAny_of_mask _ _ (by rw [workTB_lit]; decide +kernel)
private theorem rebuild_chunk6_B24_free : StairSquareBChecks.touchedAny LocalRebuild.chunk6 (workTB ++ H17_B) = false :=
  StairSquareBChecks.K2Hit.touchedAny_of_mask _ _ (by rw [workTB_lit]; decide +kernel)
private theorem rebuild_chunk7_B24_free : StairSquareBChecks.touchedAny LocalRebuild.chunk7 (workTB ++ H17_B) = false :=
  StairSquareBChecks.K2Hit.touchedAny_of_mask _ _ (by rw [workTB_lit]; decide +kernel)
private theorem rebuild_chunk8_B24_free : StairSquareBChecks.touchedAny LocalRebuild.chunk8 (workTB ++ H17_B) = false :=
  StairSquareBChecks.K2Hit.touchedAny_of_mask _ _ (by rw [workTB_lit]; decide +kernel)
private theorem rebuild_chunk9_B24_free : StairSquareBChecks.touchedAny LocalRebuild.chunk9 (workTB ++ H17_B) = false :=
  StairSquareBChecks.K2Hit.touchedAny_of_mask _ _ (by rw [workTB_lit]; decide +kernel)
private theorem rebuild_chunk10_B24_free : StairSquareBChecks.touchedAny LocalRebuild.chunk10 (workTB ++ H17_B) = false :=
  StairSquareBChecks.K2Hit.touchedAny_of_mask _ _ (by rw [workTB_lit]; decide +kernel)
private theorem rebuild_chunk11_B24_free : StairSquareBChecks.touchedAny LocalRebuild.chunk11 (workTB ++ H17_B) = false :=
  StairSquareBChecks.K2Hit.touchedAny_of_mask _ _ (by rw [workTB_lit]; decide +kernel)
private theorem rebuild_chunk12_B24_free : StairSquareBChecks.touchedAny LocalRebuild.chunk12 (workTB ++ H17_B) = false :=
  StairSquareBChecks.K2Hit.touchedAny_of_mask _ _ (by rw [workTB_lit]; decide +kernel)
private theorem rebuild_chunk13_B24_free : StairSquareBChecks.touchedAny LocalRebuild.chunk13 (workTB ++ H17_B) = false :=
  StairSquareBChecks.K2Hit.touchedAny_of_mask _ _ (by rw [workTB_lit]; decide +kernel)
private theorem rebuild_chunk14_B24_free : StairSquareBChecks.touchedAny LocalRebuild.chunk14 (workTB ++ H17_B) = false :=
  StairSquareBChecks.K2Hit.touchedAny_of_mask _ _ (by rw [workTB_lit]; decide +kernel)
private theorem rebuild_chunk15_B24_free : StairSquareBChecks.touchedAny LocalRebuild.chunk15 (workTB ++ H17_B) = false :=
  StairSquareBChecks.K2Hit.touchedAny_of_mask _ _ (by rw [workTB_lit]; decide +kernel)
private theorem rebuild_chunk16_B24_free : StairSquareBChecks.touchedAny LocalRebuild.chunk16 (workTB ++ H17_B) = false :=
  StairSquareBChecks.K2Hit.touchedAny_of_mask _ _ (by rw [workTB_lit]; decide +kernel)
private theorem rebuild_chunk17_B24_free : StairSquareBChecks.touchedAny LocalRebuild.chunk17 (workTB ++ H17_B) = false :=
  StairSquareBChecks.K2Hit.touchedAny_of_mask _ _ (by rw [workTB_lit]; decide +kernel)

private theorem bodyB24_eAdd_free : StairSquareBChecks.touchedAny (ControlLoan1589BFFold.eAddLo K0) (workTB ++ H17_B) = false :=
  StairSquareBChecks.K2Hit.touchedAny_of_mask _ _ (by rw [workTB_lit, K0_eq]; decide +kernel)
private theorem bodyB24_park_free : StairSquareBChecks.touchedAny (ParkCarryDevelop.program (ControlLoan1589BFFold.eU K0) K0.core.sumCarry) (workTB ++ H17_B) = false :=
  StairSquareBChecks.K2Hit.touchedAny_of_mask _ _ (by rw [workTB_lit, K0_eq]; decide +kernel)

private theorem bodyB24_avoids_workTB_H17B :
    (∀ q ∈ workTB, q ∉ wires bodyB24) ∧ (∀ q ∈ H17_B, q ∉ wires bodyB24) := by
  have hn := LowAccCarryDevelop.layout_nodup
  have a1 := hostRename_avoids foldPairsB24 (directFoldQTq K0 (negP K0)) foldPairsB24_geom.1
    (fun ab hab => directFoldQ_free K0 hn (negP K0) (negP_count K0) ab.2 (by simp [directFree, (foldPairsB24_geom.2.2.2.1 ab hab).2.2.1]))
  have a2 := hostRename_avoids foldPairsB24 (directFoldQTq K0 (rot128F K0)) foldPairsB24_geom.1
    (fun ab hab => directFoldQ_free K0 hn (rot128F K0) (rot128F_count K0) ab.2 (by simp [directFree, (foldPairsB24_geom.2.2.2.1 ab hab).2.2.1]))
  rw [foldPairsB24_geom.2.1] at a1 a2
  have sp1 := directFold_rename_support foldPairsB24 (negP K0) (negP_count K0) foldPairsB24_geom.1 (fun ab hab => (foldPairsB24_geom.2.2.2.1 ab hab).2.2.1)
  have sp2 := directFold_rename_support foldPairsB24 (rot128F K0) (rot128F_count K0) foldPairsB24_geom.1 (fun ab hab => (foldPairsB24_geom.2.2.2.1 ab hab).2.2.1)
  have offEAdd := StairSquareBChecks.touchedAny_spec _ _ bodyB24_eAdd_free
  have offPark := StairSquareBChecks.touchedAny_spec _ _ bodyB24_park_free
  have offESub : ∀ x ∈ workTB ++ H17_B, x ∉ wires (ControlLoan1589BFFold.eSubK K0) := fun x hx hw =>
    StairSquareBChecks.LT48B.disj_of_maskL _ _
      (by rw [workTB_lit, show StairSquareBChecks.LB = K0 from rfl, K0_eq]; decide +kernel) x hx
      (List.mem_toFinset.mp (StairSquareBChecks.eSubK_support (by rw [show StairSquareBChecks.LB = K0 from rfl]; exact hw)))
  have offReb : ∀ x ∈ workTB ++ H17_B, x ∉ wires LocalRebuild.improved := by
    intro x hx hw
    have hact : x ∈ wires LocalRebuild.actual := LocalRebuildResources.support hw
    rw [LocalRebuild.literal, LocalRebuild.program] at hact
    simp only [wires_append, Finset.mem_union] at hact
    rcases hact with (((h | h) | (h | h)) | ((h | h) | (h | (h | h)))) | (((h | h) | (h | h)) | ((h | h) | (h | (h | h))))
    · exact StairSquareBChecks.touchedAny_spec _ _ rebuild_chunk0_B24_free x hx h
    · exact StairSquareBChecks.touchedAny_spec _ _ rebuild_chunk1_B24_free x hx h
    · exact StairSquareBChecks.touchedAny_spec _ _ rebuild_chunk2_B24_free x hx h
    · exact StairSquareBChecks.touchedAny_spec _ _ rebuild_chunk3_B24_free x hx h
    · exact StairSquareBChecks.touchedAny_spec _ _ rebuild_chunk4_B24_free x hx h
    · exact StairSquareBChecks.touchedAny_spec _ _ rebuild_chunk5_B24_free x hx h
    · exact StairSquareBChecks.touchedAny_spec _ _ rebuild_chunk6_B24_free x hx h
    · exact StairSquareBChecks.touchedAny_spec _ _ rebuild_chunk7_B24_free x hx h
    · exact StairSquareBChecks.touchedAny_spec _ _ rebuild_chunk8_B24_free x hx h
    · exact StairSquareBChecks.touchedAny_spec _ _ rebuild_chunk9_B24_free x hx h
    · exact StairSquareBChecks.touchedAny_spec _ _ rebuild_chunk10_B24_free x hx h
    · exact StairSquareBChecks.touchedAny_spec _ _ rebuild_chunk11_B24_free x hx h
    · exact StairSquareBChecks.touchedAny_spec _ _ rebuild_chunk12_B24_free x hx h
    · exact StairSquareBChecks.touchedAny_spec _ _ rebuild_chunk13_B24_free x hx h
    · exact StairSquareBChecks.touchedAny_spec _ _ rebuild_chunk14_B24_free x hx h
    · exact StairSquareBChecks.touchedAny_spec _ _ rebuild_chunk15_B24_free x hx h
    · exact StairSquareBChecks.touchedAny_spec _ _ rebuild_chunk16_B24_free x hx h
    · exact StairSquareBChecks.touchedAny_spec _ _ rebuild_chunk17_B24_free x hx h
  have hboth : ∀ q ∈ workTB ++ H17_B, q ∉ wires bodyB24 := by
    intro q hq bad
    by_cases hD : q = D0
    · subst hD
      exact (B3CarryPort.pool1540_facts L0 hw0 hn0).1 (List.mem_toFinset.mp (bodyB24_ok.support bad))
    have hpad8_in : ∀ x ∈ H17_B_pad8, x ∈ K0.foldPad := by rw [K0_eq]; decide +kernel
    have hcase : q ∈ workTB.take 31 ++ H17_B_work9 ∨ q ∈ H17_B_pad8 := by
      rcases List.mem_append.mp hq with hw | h17
      · exact Or.inl (List.mem_append_left _ ((by rw [workTB_lit, D0_eq]; decide +kernel :
          ∀ x ∈ workTB, x ≠ D0 → x ∈ workTB.take 31) q hw hD))
      · rcases List.mem_append.mp h17 with hw9 | hp8
        · exact Or.inl (List.mem_append_right _ hw9)
        · exact Or.inr hp8
    simp only [bodyB24, StairSquareBBody.bodyG, LowAccCarryDevelop.foldFor, wires_append, Finset.mem_union] at bad
    rcases bad with ((b | b | (b | b | b | b) | b | b) | b)
    · rcases hcase with hc | hp8
      · exact a1 q hc b
      · rcases Finset.mem_union.mp (sp1 b) with h | h
        · exact directFoldQ_holes K0 hn (negP K0) (negP_count K0) H17_B_pad8 hpad8_in q hp8 (Finset.mem_sdiff.mp h).1
        · exact (foldPairsB24_geom.2.2.2.2 q (List.mem_toFinset.mp h)).2.2.1 (List.mem_append_right _ hp8)
    · rcases hcase with hc | hp8
      · exact a2 q hc b
      · rcases Finset.mem_union.mp (sp2 b) with h | h
        · exact directFoldQ_holes K0 hn (rot128F K0) (rot128F_count K0) H17_B_pad8 hpad8_in q hp8 (Finset.mem_sdiff.mp h).1
        · exact (foldPairsB24_geom.2.2.2.2 q (List.mem_toFinset.mp h)).2.2.1 (List.mem_append_right _ hp8)
    · exact offEAdd q hq b
    · rcases List.mem_append.mp hq with hw | h14
      · exact loopB24_avoids_workTB q hw b
      · exact loopB24_avoids_H17B q h14 b
    · exact offPark q hq b
    · exact offESub q hq b
    · rcases List.mem_append.mp hq with hw | h14
      · exact efoldB24_avoids_workTB_H17B.1 q hw b
      · exact efoldB24_avoids_workTB_H17B.2 q h14 b
    · exact offReb q hq b
    · exact (by rw [workTB_lit, K0_eq]; decide +kernel : ∀ x ∈ workTB ++ H17_B, x ≠ K0.core.cin) q hq
        (Finset.mem_singleton.mp (padding_wires 4 K0.core.cin b))
  exact ⟨fun q hq => hboth q (List.mem_append_left _ hq), fun q hq => hboth q (List.mem_append_right _ hq)⟩

theorem bodyB24_avoids_workTB : ∀ q ∈ workTB, q ∉ wires bodyB24 := bodyB24_avoids_workTB_H17B.1
theorem bodyB24_avoids_H17B : ∀ q ∈ H17_B, q ∉ wires bodyB24 := bodyB24_avoids_workTB_H17B.2

theorem bodyB24_avoids_hs : ∀ q ∈ hs, q ∉ wires bodyB24 := by
  intro q hq bad
  have sp1 := directFold_rename_support foldPairsB24 (negP K0) (negP_count K0) foldPairsB24_geom.1 (fun ab hab => (foldPairsB24_geom.2.2.2.1 ab hab).2.2.1)
  have sp2 := directFold_rename_support foldPairsB24 (rot128F K0) (rot128F_count K0) foldPairsB24_geom.1 (fun ab hab => (foldPairsB24_geom.2.2.2.1 ab hab).2.2.1)
  have h44 := StairSqBodyB.bodyB_avoids44 hs (List.Sublist.refl _) q hq
  simp only [StairSqBodyB.bodyB, StairSqBodyB.bodyBG, StairSquareBBody.bodyG, LowAccCarryDevelop.foldFor,
    StairSqBodyB.dF1, StairSqBodyB.dF2, lb_eq_K0, wires_append, Finset.mem_union, not_or] at h44
  simp only [bodyB24, StairSquareBBody.bodyG, LowAccCarryDevelop.foldFor, wires_append, Finset.mem_union] at bad
  rcases bad with ((b | b | (b | b | b | b) | b | b) | b)
  · rcases Finset.mem_union.mp (sp1 b) with h | h
    · exact h44.1.1 (Finset.mem_sdiff.mp h).1
    · exact (foldPairsB24_geom.2.2.2.2 q (List.mem_toFinset.mp h)).1 hq
  · rcases Finset.mem_union.mp (sp2 b) with h | h
    · exact h44.1.2.1 (Finset.mem_sdiff.mp h).1
    · exact (foldPairsB24_geom.2.2.2.2 q (List.mem_toFinset.mp h)).1 hq
  · exact h44.1.2.2.1.1 b
  · exact loopB24_avoids_hs q hq b
  · exact h44.1.2.2.1.2.2.1 b
  · exact h44.1.2.2.1.2.2.2 b
  · exact efoldB24_avoids_hs q hq b
  · exact h44.1.2.2.2.2 b
  · exact h44.2 b

private theorem e0_dis_bodyB24 : ∀ q ∈ E0, q ∉ wires bodyB24 := fun q hq hw =>
  hext.away q hq (List.mem_toFinset.mp (bodyB24_ok.support hw))

theorem bodyB24_physical : GatePhysical bodyB24 := by
  have p0 := StairSqBodyB.bodyB_physical hs
  simp only [StairSqBodyB.bodyB, StairSqBodyB.bodyBG, StairSquareBBody.bodyG, LowAccCarryDevelop.foldFor,
    StairSqBodyB.dF1, StairSqBodyB.dF2, lb_eq_K0, gatePhysical_append] at p0
  simp only [bodyB24, dF1B24, dF2B24, StairSquareBBody.bodyG, LowAccCarryDevelop.foldFor, gatePhysical_append]
  exact ⟨⟨hostRename_physical _ _ p0.1.1, hostRename_physical _ _ p0.1.2.1,
    ⟨p0.1.2.2.1.1, hostRename_physical _ _ loopPCB3'_physical, p0.1.2.2.1.2.2.1, p0.1.2.2.1.2.2.2⟩,
    efoldB24_ok.2.2.2, p0.1.2.2.2.2⟩, p0.2⟩

theorem bodyB24_counts :
    toffoliCount bodyB24 = toffoliCount B95PaddedResearch.body + 97 ∧
    measurementCount bodyB24 = measurementCount B95PaddedResearch.body := by
  have c0 := StairSqBodyB.bodyB_counts hs
  have cl_old := StairSqLoopB.loopB_counts hs
  have cl_new := loopB24_counts
  have r1 := hostRename_counts foldPairsB24 (directFoldQTq K0 (negP K0))
  have r2 := hostRename_counts foldPairsB24 (directFoldQTq K0 (rot128F K0))
  have re := efoldB24_counts
  have es := StairSquareBEFoldS.efoldS_counts
  simp only [bodyB24, dF1B24, dF2B24, StairSqBodyB.bodyB, StairSqBodyB.bodyBG, StairSquareBBody.bodyG,
    LowAccCarryDevelop.foldFor, StairSqBodyB.dF1, StairSqBodyB.dF2, lb_eq_K0, toffoliCount_append, measurementCount_append,
    r1.1, r1.2, r2.1, r2.2, re.1, re.2.1] at c0 ⊢
  exact ⟨by linarith only [c0.1, cl_old.1, cl_new.1, es.1], by linarith only [c0.2, cl_old.2, cl_new.2, es.2]⟩

theorem bodyB24_slots : Challenge.gateSlots bodyB24 + 745 ≤ Challenge.gateSlots B95PaddedResearch.body := by
  have s0 := StairSqBodyB.bodyB_slots hs
  have sl_old := StairSqLoopB.loopB_slots hs
  have sl_new := loopB24_slots
  have r1 := hostRename_slots foldPairsB24 (directFoldQTq K0 (negP K0))
  have r2 := hostRename_slots foldPairsB24 (directFoldQTq K0 (rot128F K0))
  have re := efoldB24_counts.2.2
  have es := StairSquareBEFoldS.efoldS_slots
  simp only [bodyB24, dF1B24, dF2B24, StairSqBodyB.bodyB, StairSqBodyB.bodyBG, StairSquareBBody.bodyG,
    LowAccCarryDevelop.foldFor, StairSqBodyB.dF1, StairSqBodyB.dF2, lb_eq_K0, Challenge.gateSlots_append, r1, r2, re] at s0 ⊢
  linarith only [s0, sl_old, sl_new, es]

/-! ### `withSplitParkB7` (`keepBits = 128`, `parkHostsB0 = []`, `extraSwapB7`) & `brB24_swapped` -/

def parkHostsB0 : List Wire := []
def freedParkB7 : List Wire := parkHostsB7
def extraSwapB7Pairs : List (Wire × Wire) := H7_B_pad7.zip freedParkB7
def extraSwapB7 : Equiv.Perm Wire := swapPerm extraSwapB7Pairs

private theorem parkHostsB0_length : parkHostsB0.length = 0 := rfl
private theorem parkHostsB0_sub : parkHostsB0.Sublist (ParkCopy.hosts E0) := List.nil_sublist _
private theorem parkHostsB0_sub7 : parkHostsB0.Sublist parkHostsB7 := List.nil_sublist _

/-- Branch B with `keepBits = 128` (`+7 T / 0 M`, zero parked bits), borrowing all 7 freed `cfg128_zeros` `E0` wires
    `freedParkB7 = parkHostsB7` to avoid `H7_B_pad7 = [4888, 4889, 4496..4500]`. -/
def brB24 : Program :=
  copyRegister (some G0) cfgB24.src cfgB24.bank ++
  cfgB24.make ++
  eraseMask G0 (cfgB24.src.take 128) (cfgB24.bank.take 128) ++
  ParkCopy.dummies parkHostsB0 ++
  ParkCopy.move (cfgB24.bank.drop 128) parkHostsB0 ++
  renameProgram extraSwapB7 (renameProgram (LowZero18Square.foldPerm K0 E0) (R2SqEp760.bodySwap K0 E0 bodyB24)) ++
  CachedSquareCopy.copy G0 (LowZero18Square.cacheWire K0 cfgB24.dst) (cfgB24.src.take 128) (cfgB24.bank.take 128) ++
  ParkCopy.move parkHostsB0 (cfgB24.bank.drop 128) ++
  cfgB24.clear ++
  eraseMask G0 cfgB24.src cfgB24.bank

/-- `brB24` executes identically to `withSplitPark cfgB24 125 parkHostsB3 bodyB24` on every `BranchPre` state. -/
theorem brB24_eq_splitPark (t : State) (m : List Bool) (pre : BranchPre t) :
    run brB24 m t = run (withSplitPark cfgB24 128 parkHostsB0 bodyB24) m t := by
  have g := cfgB24_geom
  have v := cfgB24_valid
  let pA := copyRegister (some G0) cfgB24.src cfgB24.bank
  let pM := cfgB24.make
  let pE1 := eraseMask G0 (cfgB24.src.take 128) (cfgB24.bank.take 128)
  let pD := ParkCopy.dummies parkHostsB0
  let pMI := ParkCopy.move (cfgB24.bank.drop 128) parkHostsB0
  let pB := renameProgram (LowZero18Square.foldPerm K0 E0) (R2SqEp760.bodySwap K0 E0 bodyB24)
  let pB' := renameProgram extraSwapB7 pB
  let pre5 := pA ++ pM ++ pE1 ++ pD ++ pMI
  let post4 := CachedSquareCopy.copy G0 (LowZero18Square.cacheWire K0 cfgB24.dst) (cfgB24.src.take 128) (cfgB24.bank.take 128) ++
    ParkCopy.move parkHostsB0 (cfgB24.bank.drop 128) ++ cfgB24.clear ++ eraseMask G0 cfgB24.src cfgB24.bank
  have hbr : brB24 = (pre5 ++ pB') ++ post4 := by simp only [brB24, pre5, post4, pA, pM, pE1, pD, pMI, pB', pB, List.append_assoc]
  have hsp : withSplitPark cfgB24 128 parkHostsB0 bodyB24 = (pre5 ++ pB) ++ post4 := by
    simp only [withSplitPark, pre5, post4, pA, pM, pE1, pD, pMI, pB, List.append_assoc]
  have hmcB : measurementCount pB' = measurementCount pB := (renameProgram_counts extraSwapB7 pB).2
  rw [hbr, hsp]
  apply run_mid_congr pre5 pB' pB post4 m t hmcB
  set rPre := m.take (measurementCount pre5 + measurementCount pB)
  set mPre := rPre.take (measurementCount pre5)
  set mB := rPre.drop (measurementCount pre5)
  -- Trace the 5 prefix pieces to establish clean zeros on `extraSwapB7Pairs` and `sMI`
  obtain ⟨r4, mMI, eMI⟩ := kseq (pA ++ pM ++ pE1 ++ pD) pMI mPre t
  obtain ⟨r3, mD, eD⟩ := kseq (pA ++ pM ++ pE1) pD r4 t
  obtain ⟨r2, mE1, eE1⟩ := kseq (pA ++ pM) pE1 r3 t
  obtain ⟨mA, mM, eM⟩ := kseq pA pM r2 t
  have hpreRun : run pre5 mPre t = run pMI mMI (run pD mD (run pE1 mE1 (run pM mM (run pA mA t)))) := by
    change run (pA ++ pM ++ pE1 ++ pD ++ pMI) mPre t = _; rw [eMI, eD, eE1, eM]
  have hE0_all : ∀ q ∈ E0, t.basis q = false := (regValue_zero _ _).mp pre.ext0
  have hWork_all : ∀ q ∈ K0.core.work, t.basis q = false := (regValue_zero _ _).mp pre.clean.work
  have hPad_all : ∀ q ∈ K0.foldPad, t.basis q = false := (regValue_zero _ _).mp pre.clean.pad
  have hd0 : regValue cfgB24.dst t.basis = 0 :=
    (regValue_zero _ _).mpr (fun q hq => (regValue_zero _ _).mp pre.prod0 q (List.mem_of_mem_take hq))
  have hSc0 : regValue cfgB24.cleanScratch t.basis = 0 :=
    (regValue_zero _ _).mpr (fun q hq => (g.2.2.2.2.2.2.2.2.2.2.1 q hq).1.elim (hPad_all q) (hWork_all q))
  have hLive0 : regValue cfgB24.liveT t.basis = 0 :=
    (regValue_zero _ _).mpr (fun q hq => (g.2.2.2.2.2.2.2.2.2.1 q hq).1.elim (hE0_all q)
      (fun hw => (g.2.2.2.2.2.2.2.2.1 q hw).elim (hWork_all q) (fun h => h ▸ pre.d0)))
  have hndSB : (cfgB24.src ++ cfgB24.bank).Nodup := (List.nodup_cons.mp g.2.2.2.2.2.2.1).2
  have hG0B : ∀ x ∈ some G0, x ∉ cfgB24.bank := fun x hx => by cases Option.some.inj hx; exact g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  have hBank0 : regValue cfgB24.bank t.basis = 0 :=
    (regValue_zero _ _).mpr (fun q hq => hWork_all q (List.mem_of_mem_take (List.mem_of_mem_take hq)))
  have stA := copyRegister_correct (some G0) cfgB24.src cfgB24.bank (by rw [g.2.1, v.bankLen]) hndSB hG0B t mA
  generalize hsA : run pA mA t = sA at stA hpreRun ⊢
  let M := if t.basis G0 then regValue cfgB24.src t.basis else 0
  have sA_bank : regValue cfgB24.bank sA.basis = M := by
    have h := stA.2.2; rw [hBank0, Nat.zero_xor] at h; simpa [M] using h
  have sA_dst0 : regValue cfgB24.dst sA.basis = 0 :=
    (regValue_congr _ _ t.basis (fun q hq => stA.2.1 q (g.2.2.2.2.2.2.2.2.2.2.2.1 q hq).1)).trans hd0
  have sA_live0 : regValue cfgB24.liveT sA.basis = 0 :=
    (regValue_congr _ _ t.basis (fun q hq => stA.2.1 q (g.2.2.2.2.2.2.2.2.2.1 q hq).2.1)).trans hLive0
  have sA_sc0 : regValue cfgB24.cleanScratch sA.basis = 0 :=
    (regValue_congr _ _ t.basis (fun q hq => stA.2.1 q (g.2.2.2.2.2.2.2.2.2.2.1 q hq).2.1)).trans hSc0
  have sA_cin0 : sA.basis K0.core.cin = false :=
    (stA.2.1 _ (by simp only [cfgB24_fast, SplitCfg.bank_fast, K0_eq]; decide +kernel)).trans pre.clean.cin
  have stM := cfg_make_correct cfgB24 v sA mM sA_dst0 sA_live0 sA_sc0 sA_cin0
  have hZeros7 := cfg128_zeros cfgB24 v rfl g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (by simp [SplitCfg.T, cfgB24, List.take_take]) rfl rfl parkHostsB7 (fun _ hh => Or.inl hh)
    ⟨g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1, g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1⟩
    ⟨g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.1, g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1⟩
    ⟨g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1⟩
    sA mM sA_dst0 sA_live0 sA_sc0 sA_cin0
    (fun hm => absurd (parkHostsB7_sub.subset hm) g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2)
    (fun q hq => (stA.2.1 q (g.2.2.2.2.2.2.2.1 q hq)).trans (hE0_all q hq))
  generalize hsM : run pM mM sA = sM at stM hZeros7 hpreRun ⊢
  have hndMask : (G0 :: cfgB24.src.take 128 ++ cfgB24.bank.take 128).Nodup :=
    list_nodup_of_count_le g.2.2.2.2.2.2.1 (fun q => by
      have a := (List.take_sublist 128 cfgB24.src).count_le q
      have b := (List.take_sublist 128 cfgB24.bank).count_le q
      simp only [List.count_cons, List.count_append]; omega)
  have hTakeA : regValue (cfgB24.bank.take 128) sA.basis =
      if t.basis G0 = true then regValue (cfgB24.src.take 128) t.basis else 0 := by
    have eA := regValue_append (cfgB24.bank.take 128) (cfgB24.bank.drop 128) sA.basis
    rw [List.take_append_drop, sA_bank] at eA
    have eS := regValue_append (cfgB24.src.take 128) (cfgB24.src.drop 128) t.basis
    rw [List.take_append_drop] at eS
    have hlenT : (cfgB24.bank.take 128).length = 128 := by rw [List.length_take, v.bankLen]; decide
    have hlenS : (cfgB24.src.take 128).length = 128 := by rw [List.length_take, g.2.1]; decide
    have hltA : regValue (cfgB24.bank.take 128) sA.basis < 2 ^ 128 := by simpa [hlenT] using regValue_lt _ sA.basis
    have hltS : regValue (cfgB24.src.take 128) t.basis < 2 ^ 128 := by simpa [hlenS] using regValue_lt _ t.basis
    cases hg : t.basis G0
    · simp only [M, hg, Bool.false_eq_true, if_false] at eA ⊢; omega
    · simp only [M, hg, if_true] at eA ⊢; rw [hlenT] at eA; rw [hlenS] at eS
      have m1 : regValue (cfgB24.bank.take 128) sA.basis = regValue cfgB24.src t.basis % 2 ^ 128 := by
        rw [eA, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hltA]
      have m2 : regValue (cfgB24.src.take 128) t.basis = regValue cfgB24.src t.basis % 2 ^ 128 := by
        rw [eS, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hltS]
      exact m1.trans m2.symm
  have hSrcDisBank : ∀ q ∈ cfgB24.src, q ∉ cfgB24.bank := fun q hq hb => (List.nodup_append.mp hndSB).2.2 q hq q hb rfl
  have stE1 := eraseMask_correct G0 (cfgB24.src.take 128) (cfgB24.bank.take 128)
    (by simp [g.2.1, v.bankLen]) hndMask sM mE1 (by
      have e1 : regValue (cfgB24.bank.take 128) sM.basis = regValue (cfgB24.bank.take 128) sA.basis :=
        regValue_congr _ _ _ (fun q hq => stM.2.2.2.2.2.2 q
          (fun h => (g.2.2.2.2.2.2.2.2.2.2.2.1 q h).1 (List.mem_of_mem_take hq))
          (fun h => (g.2.2.2.2.2.2.2.2.2.1 q h).2.1 (List.mem_of_mem_take hq)))
      have e2 : sM.basis G0 = t.basis G0 :=
        (stM.2.2.2.2.2.2 _ g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.1).trans
          (stA.2.1 _ g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1)
      have e3 : regValue (cfgB24.src.take 128) sM.basis = regValue (cfgB24.src.take 128) t.basis :=
        regValue_congr _ _ _ (fun q hq =>
          (stM.2.2.2.2.2.2 q (fun h => (g.2.2.2.2.2.2.2.2.2.2.2.1 q h).2.1 (List.mem_of_mem_take hq))
            (fun h => (g.2.2.2.2.2.2.2.2.2.1 q h).2.2.1 (List.mem_of_mem_take hq))).trans
            (stA.2.1 q (hSrcDisBank _ (List.mem_of_mem_take hq))))
      rw [e1, e2, e3]; exact hTakeA)
  generalize hsE1 : run pE1 mE1 sM = sE1 at stE1 hpreRun ⊢
  have sE1_park0 : ∀ h ∈ parkHostsB0, sE1.basis h = false := fun h hh =>
    (stE1.2.1 h (fun hb => (g.2.2.2.2.1 h (parkHostsB0_sub.subset hh)).1 (List.mem_of_mem_take hb))).trans
      (hZeros7.1 h (parkHostsB0_sub7.subset hh))
  have stD : run pD mD sE1 = sE1 := ParkCopy.dummies_run parkHostsB0 sE1 mD sE1_park0
  rw [stD] at hpreRun
  have hndMP : (cfgB24.bank.drop 128 ++ parkHostsB0).Nodup :=
    List.nodup_append.mpr ⟨((List.nodup_append.mp hndSB).2.1).sublist (List.drop_sublist _ _),
      g.2.2.1.sublist parkHostsB0_sub,
      fun q hq r hr heq => (g.2.2.2.2.1 r (parkHostsB0_sub.subset hr)).1 (heq ▸ List.mem_of_mem_drop hq)⟩
  have stMI := ParkCopy.move_correct (cfgB24.bank.drop 128) parkHostsB0 (by rw [List.length_drop, v.bankLen, parkHostsB0_length]; rfl)
    hndMP sE1 mMI ((regValue_zero _ _).mpr sE1_park0)
  generalize hsMI : run pMI mMI sE1 = sMI at stMI hpreRun ⊢
  rw [hpreRun]
  have hBankZero_MI : regValue cfgB24.bank sMI.basis = 0 := by
    rw [← List.take_append_drop 128 cfgB24.bank, regValue_append]
    have h1 : regValue (cfgB24.bank.take 128) sMI.basis = 0 := by
      rw [regValue_congr _ _ sE1.basis (fun q hq => by
        have hnD : q ∉ cfgB24.bank.drop 128 := by
          have hnd := (List.nodup_append.mp hndSB).2.1
          rw [← List.take_append_drop 128 cfgB24.bank] at hnd
          exact fun hd => (List.nodup_append.mp hnd).2.2 q hq q hd rfl
        exact stMI.2.1 q hnD (fun hp => (g.2.2.2.2.1 q (parkHostsB0_sub.subset hp)).1 (List.mem_of_mem_take hq)))]
      exact stE1.2.2
    rw [h1, stMI.2.2.2]; simp
  have sMI_eq_t (q : Wire) (hd : q ∉ cfgB24.dst) (hl : q ∉ cfgB24.liveT) (hp : q ∉ parkHostsB0) :
      sMI.basis q = t.basis q := by
    by_cases hb : q ∈ cfgB24.bank
    · exact ((regValue_zero _ _).mp hBankZero_MI q hb).trans ((regValue_zero _ _).mp hBank0 q hb).symm
    · exact (stMI.2.1 q (fun h => hb (List.mem_of_mem_drop h)) hp).trans
        ((stE1.2.1 q (fun h => hb (List.mem_of_mem_take h))).trans
          ((stM.2.2.2.2.2.2 q hd hl).trans (stA.2.1 q hb)))
  have sMI_eq_sM_dst (q : Wire) (hd : q ∈ cfgB24.dst) : sMI.basis q = sM.basis q := by
    have hnb : q ∉ cfgB24.bank := fun hb => (g.2.2.2.2.2.2.2.2.2.2.2.1 q hd).1 hb
    have hnp : q ∉ parkHostsB0 := fun hp => (g.2.2.2.2.1 q (parkHostsB0_sub.subset hp)).2.2.1 hd
    exact (stMI.2.1 q (fun h => hnb (List.mem_of_mem_drop h)) hnp).trans
      (stE1.2.1 q (fun h => hnb (List.mem_of_mem_take h)))
  -- Entry zeros on `extraSwapB7Pairs` (`p.1 ∈ H7_B_pad7`, `p.2 ∈ freedParkB7`)
  have hExGeom : ∀ p ∈ extraSwapB7Pairs,
      (p.1 ∈ K0.foldPad ∧ p.1 ∉ cfgB24.dst ∧ p.1 ∉ cfgB24.liveT ∧ p.1 ∉ parkHostsB0 ∧ p.1 ∉ K0.core.out) ∧
      (p.2 ∈ freedParkB7 ∧ p.2 ∈ parkHostsB7 ∧ p.2 ∈ E0 ∧ p.2 ∉ cfgB24.bank ∧ p.2 ∉ parkHostsB0 ∧
       p.2 ≠ 5093 ∧ p.2 ≠ 5478 ∧ p.2 ∉ K0.core.out) := by
    simp only [extraSwapB7Pairs, freedParkB7, parkHostsB0, parkHostsB7, cfgB24_fast,
      SplitCfg.bank_fast, SplitCfg.liveT_fast, K0_eq, E0_eq]; decide +kernel
  have hInEx : ∀ p ∈ extraSwapB7Pairs, sMI.basis p.1 = false ∧ sMI.basis p.2 = false := by
    intro p hp
    have hg := hExGeom p hp
    refine ⟨(sMI_eq_t p.1 hg.1.2.1 hg.1.2.2.1 hg.1.2.2.2.1).trans (hPad_all p.1 hg.1.1), ?_⟩
    exact (stMI.2.1 p.2 (fun h => hg.2.2.2.2.1 (List.mem_of_mem_drop h)) hg.2.2.2.2.2.1).trans
      ((stE1.2.1 p.2 (fun h => hg.2.2.2.2.1 (List.mem_of_mem_take h))).trans (hZeros7.1 p.2 hg.2.2.1))
  -- Exit zeros on `extraSwapB7Pairs` after `pB`:
  --   1) `p.2 ∈ freedParkB7 ⊆ E0 \ {5093, 5478}` is untouched by `pB` (`run_preserves_outside`).
  --   2) `p.1 ∈ H7_B_pad7` is outside `K0.core.out`, preserved by `pB` (from `bodyB24_ok.frame` + locality + swaps).
  have hMlt : M < 2 ^ 128 := by
    have h128 : regValue cfgB24.src t.basis < 2 ^ 128 := by
      simpa [K0.core.high_length hwK.core] using regValue_lt K0.core.high t.basis
    dsimp only [M]; split_ifs <;> omega
  let ref : State := { phase := sMI.phase, basis := fun q => if q ∈ cfgB24.dst then sM.basis q else t.basis q }
  have sM_dst : regValue cfgB24.dst sM.basis = M ^ 2 := by rw [stM.2.1, sA_bank]
  have ref_dst : regValue cfgB24.dst ref.basis = M ^ 2 := by
    rw [regValue_congr cfgB24.dst ref.basis sM.basis (fun q hq => by simp [ref, hq]), sM_dst]
  have h256_dis : ∀ q ∈ K0.foldPad ++ K0.core.work ++ [K0.core.productHigh, K0.core.outHigh, K0.core.workHigh,
      K0.core.cin, K0.core.normFlag, K0.core.modFlag, K0.core.product.getD 256 0, K0.core.product.getD 257 0,
      K0.core.sumCarry, G0], q ∉ cfgB24.dst :=
    StairSquareBChecks.LT48B.disj_of_maskL _ _ (by rw [cfgB24_fast, K0_eq, G0_eq]; decide +kernel)
  have h256_in : K0.core.product.getD 256 0 ∈ K0.core.product ∧ K0.core.product.getD 257 0 ∈ K0.core.product :=
    ⟨DiagSq.getD_in _ 256 (by rw [hwK.core.product]; decide), DiagSq.getD_in _ 257 (by rw [hwK.core.product]; decide)⟩
  have ref_keep (q : Wire) (hq : q ∉ cfgB24.dst) : ref.basis q = t.basis q := by simp [ref, hq]
  have ref_prod : regValue K0.core.product ref.basis = M ^ 2 := by
    rw [prod_eq_of_take256 ref.basis
      ((ref_keep _ (h256_dis _ (by simp))).trans ((regValue_zero _ _).mp pre.prod0 _ h256_in.1))
      ((ref_keep _ (h256_dis _ (by simp))).trans ((regValue_zero _ _).mp pre.prod0 _ h256_in.2))]
    exact ref_dst
  have ref_pc : K0.PairClean ref.basis := ⟨
    (regValue_congr _ _ _ (fun q hq => ref_keep q (h256_dis q (by simp [hq])))).trans pre.clean.pad,
    (regValue_congr _ _ _ (fun q hq => ref_keep q (h256_dis q (by simp [hq])))).trans pre.clean.work,
    (ref_keep _ (h256_dis _ (by simp))).trans pre.clean.productHigh,
    (ref_keep _ (h256_dis _ (by simp))).trans pre.clean.outHigh,
    (ref_keep _ (h256_dis _ (by simp))).trans pre.clean.workHigh,
    (ref_keep _ (h256_dis _ (by simp))).trans pre.clean.cin,
    (ref_keep _ (h256_dis _ (by simp))).trans pre.clean.normFlag,
    (ref_keep _ (h256_dis _ (by simp))).trans pre.clean.modFlag⟩
  have ref_G : ref.basis G0 = t.basis G0 := ref_keep G0 (h256_dis _ (by simp))
  have ref_out : regValue K0.core.out ref.basis = regValue K0.core.out t.basis :=
    regValue_congr _ _ _ (fun q hq => ref_keep q (fun hd => (g.2.2.2.2.2.2.2.2.2.2.2.1 q hd).2.2 hq))
  have ref_hi : regValue K0.core.high ref.basis = regValue K0.core.high t.basis :=
    regValue_congr _ _ _ (fun q hq => ref_keep q (fun hd => (g.2.2.2.2.2.2.2.2.2.2.2.1 q hd).2.1 hq))
  have cb := bodyB24_ok.frame ref.basis M hMlt ref_prod ref_pc ((ref_keep _ (h256_dis _ (by simp))).trans pre.sum0)
    (regValue K0.core.out t.basis) pre.outLt (fun hg => by rw [ref_G] at hg; simp [M, hg])
    (by rw [ref_G, ref_hi]; rfl) ref mB ⟨ref_out, fun _ _ => rfl⟩
  have body_dis_live : ∀ q ∈ wires bodyB24, q ∉ cfgB24.liveT := fun q hq hl =>
    (g.2.2.2.2.2.2.2.2.2.1 q hl).1.elim (fun h => e0_dis_bodyB24 q h hq) (fun h => bodyB24_avoids_workTB q h hq)
  have body_dis_park : ∀ q ∈ wires bodyB24, q ∉ parkHostsB0 := fun q hq hp =>
    (g.2.2.2.1 q (parkHostsB0_sub.subset hp)).elim (fun h => e0_dis_bodyB24 q h hq)
      (fun h => absurd (parkHostsB0_sub.subset hp) (h ▸ g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2))
  have locB := ECDSAAdd.run_measured_locality bodyB24 (wires bodyB24) (Finset.Subset.refl _) sMI ref mB rfl
    (fun q hq => by
      by_cases hd : q ∈ cfgB24.dst
      · simp [ref, hd]; exact sMI_eq_sM_dst q hd
      · simp [ref, hd]; exact sMI_eq_t q hd (body_dis_live q hq) (body_dis_park q hq))
  have runBody_keep (q : Wire) (ho : q ∉ K0.core.out) : (run bodyB24 mB sMI).basis q = sMI.basis q := by
    by_cases hw : q ∈ wires bodyB24
    · rw [locB.2 q hw, cb.2.2 q ho]
      by_cases hd : q ∈ cfgB24.dst
      · simp [ref, hd]; exact (sMI_eq_sM_dst q hd).symm
      · simp [ref, hd]; exact (sMI_eq_t q hd (body_dis_live q hw) (body_dis_park q hw)).symm
    · exact run_preserves_outside bodyB24 mB sMI q hw
  have hSwB : (4834 : Wire) ∈ K0.foldPad ∧ (4875 : Wire) ∈ K0.foldPad ∧
      (4834 : Wire) ∉ K0.core.out ∧ (5093 : Wire) ∉ K0.core.out ∧
      (4875 : Wire) ∉ K0.core.out ∧ (5478 : Wire) ∉ K0.core.out ∧
      (4834 : Wire) ∉ cfgB24.dst ∧ (4834 : Wire) ∉ cfgB24.liveT ∧ (4834 : Wire) ∉ parkHostsB0 ∧
      (4875 : Wire) ∉ cfgB24.dst ∧ (4875 : Wire) ∉ cfgB24.liveT ∧ (4875 : Wire) ∉ parkHostsB0 ∧
      (5093 : Wire) ∉ cfgB24.bank ∧ (5093 : Wire) ∉ parkHostsB0 ∧
      (5478 : Wire) ∉ cfgB24.bank ∧ (5478 : Wire) ∉ parkHostsB0 := by
    simp only [cfgB24_fast, SplitCfg.bank_fast, SplitCfg.liveT_fast, parkHostsB0, K0_eq, E0_eq]; decide +kernel
  have sMI_4834 : sMI.basis 4834 = false := (sMI_eq_t 4834 hSwB.2.2.2.2.2.2.1 hSwB.2.2.2.2.2.2.2.1 hSwB.2.2.2.2.2.2.2.2.1).trans (hPad_all 4834 hSwB.1)
  have sMI_4875 : sMI.basis 4875 = false := (sMI_eq_t 4875 hSwB.2.2.2.2.2.2.2.2.2.1 hSwB.2.2.2.2.2.2.2.2.2.2.1 hSwB.2.2.2.2.2.2.2.2.2.2.2.1).trans (hPad_all 4875 hSwB.2.1)
  have sMI_5093 : sMI.basis 5093 = false :=
    ((stMI.2.1 5093 (fun h => hSwB.2.2.2.2.2.2.2.2.2.2.2.2.1 (List.mem_of_mem_drop h)) hSwB.2.2.2.2.2.2.2.2.2.2.2.2.2.1).trans
      (stE1.2.1 5093 (fun h => hSwB.2.2.2.2.2.2.2.2.2.2.2.2.1 (List.mem_of_mem_take h)))).trans hZeros7.2.1
  have sMI_5478 : sMI.basis 5478 = false :=
    ((stMI.2.1 5478 (fun h => hSwB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (List.mem_of_mem_drop h)) hSwB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2).trans
      (stE1.2.1 5478 (fun h => hSwB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (List.mem_of_mem_take h)))).trans hZeros7.2.2
  have eqSq : run (R2SqEp760.bodySwap K0 E0 bodyB24) mB sMI = run bodyB24 mB sMI := by
    rw [R2SqEp760.bodySwap, sqSwap_eq_swap]
    exact swap_run_eq 4875 5478 bodyB24 sMI mB (sMI_4875.trans sMI_5478.symm)
      ((runBody_keep 4875 hSwB.2.2.2.2.1).trans (sMI_4875.trans (sMI_5478.symm.trans (runBody_keep 5478 hSwB.2.2.2.2.2.1).symm)))
  have eqPB : run pB mB sMI = run bodyB24 mB sMI := by
    change run (renameProgram (LowZero18Square.foldPerm K0 E0) (R2SqEp760.bodySwap K0 E0 bodyB24)) mB sMI = _
    rw [foldPerm_eq_swap]
    refine (swap_run_eq 4834 5093 (R2SqEp760.bodySwap K0 E0 bodyB24) sMI mB
      (sMI_4834.trans sMI_5093.symm) ?_).trans eqSq
    rw [eqSq, runBody_keep 4834 hSwB.2.2.1, runBody_keep 5093 hSwB.2.2.2.1, sMI_4834, sMI_5093]
  have hOutEx : ∀ p ∈ extraSwapB7Pairs, (run pB mB sMI).basis p.1 = false ∧ (run pB mB sMI).basis p.2 = false := by
    intro p hp
    have hg := hExGeom p hp
    have hi := hInEx p hp
    rw [eqPB]
    exact ⟨(runBody_keep p.1 hg.1.2.2.2.2).trans hi.1, (runBody_keep p.2 hg.2.2.2.2.2.2.2.2).trans hi.2⟩
  exact swapPerm_run extraSwapB7Pairs pB sMI mB hInEx hOutEx

theorem brB24_run_eq (t : State) (m : List Bool) (pre : BranchPre t) :
    run brB24 m t = run (recBrB bodyB24) m t := by
  rw [brB24_eq_splitPark t m pre]
  have g := cfgB24_geom
  have h128 : regValue K0.core.high t.basis < 2 ^ 128 := by
    simpa [K0.core.high_length hwK.core] using regValue_lt K0.core.high t.basis
  let M := if t.basis G0 then regValue K0.core.high t.basis else 0
  let O := regValue K0.core.out t.basis
  let V := ControlLoan1589BFFold.resBF (M ^ 2) O (t.basis G0)
  have hMlt : M < 2 ^ 128 := by dsimp only [M]; split_ifs <;> omega
  have hRec := StairSquareAssembly.recBrB_correct bodyB24 bodyB24_ok (regValue K0.core.high t.basis) O
    pre.outLt t m rfl rfl pre.prod0 pre.clean pre.sum0 pre.ext0
  have hNew := withSplitPark_correct cfgB24 cfgB24_valid 128 parkHostsB0 bodyB24 V
    (by simp [parkHostsB0_length, cfgB24]) (by decide) g.2.1 (g.2.2.1.sublist parkHostsB0_sub)
    (fun h hh => g.2.2.2.1 h (parkHostsB0_sub.subset hh))
    (fun h hh => (g.2.2.2.2.1 h (parkHostsB0_sub.subset hh)).1) (fun h hh => (g.2.2.2.2.1 h (parkHostsB0_sub.subset hh)).2.1)
    (fun h hh => (g.2.2.2.2.1 h (parkHostsB0_sub.subset hh)).2.2.1) (fun h hh => (g.2.2.2.2.1 h (parkHostsB0_sub.subset hh)).2.2.2.1)
    (fun hh => g.2.2.2.2.2.1 (parkHostsB0_sub.subset hh)) (fun h hh => (g.2.2.2.2.1 h (parkHostsB0_sub.subset hh)).2.2.2.2) g.2.2.2.2.2.2.1 g.2.2.2.2.2.2.2.1
    g.2.2.2.2.2.2.2.2.1 e0_dis_bodyB24 bodyB24_avoids_workTB
    (fun hm => absurd (parkHostsB0_sub.subset hm) g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2)
    (fun q hq => (g.2.2.2.2.2.2.2.2.2.1 q hq).1) (fun q hq => (g.2.2.2.2.2.2.2.2.2.1 q hq).2.1)
    (fun q hq => (g.2.2.2.2.2.2.2.2.2.1 q hq).2.2.1) (fun q hq => (g.2.2.2.2.2.2.2.2.2.1 q hq).2.2.2)
    (fun q hq => (g.2.2.2.2.2.2.2.2.2.2.1 q hq).1) (fun q hq => (g.2.2.2.2.2.2.2.2.2.2.1 q hq).2.1)
    (fun q hq => (g.2.2.2.2.2.2.2.2.2.2.1 q hq).2.2.1) (fun q hq => (g.2.2.2.2.2.2.2.2.2.2.1 q hq).2.2.2.1)
    (fun q hq hp => (g.2.2.2.2.2.2.2.2.2.2.1 q hq).2.2.2.2 (parkHostsB0_sub.subset hp))
    (fun q hq => (g.2.2.2.2.2.2.2.2.2.2.2.1 q hq).1) (fun q hq => (g.2.2.2.2.2.2.2.2.2.2.2.1 q hq).2.1)
    (fun q hq => (g.2.2.2.2.2.2.2.2.2.2.2.1 q hq).2.2) g.2.2.2.2.2.2.2.2.2.2.2.2.1 g.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (fun s0 m0 hd0 hT0 hSc0 hi0 heu0 he0 =>
      cfg128_zeros cfgB24 cfgB24_valid rfl g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (by simp [SplitCfg.T, cfgB24, List.take_take]) rfl rfl parkHostsB0 (fun _ hh => Or.inl (parkHostsB0_sub7.subset hh))
        ⟨g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1, g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1⟩
        ⟨g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.1, g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1⟩
        ⟨g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1⟩
        s0 m0 hd0 hT0 hSc0 hi0 heu0 he0)
    t m pre.clean
    ((regValue_zero _ _).mpr (fun q hq => (regValue_zero _ _).mp pre.prod0 q (List.mem_of_mem_take hq)))
    pre.ext0 pre.d0 (fun hm => absurd (parkHostsB0_sub.subset hm) g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2)
    (fun t' m' hdst hkeep => by
      have h256_dis : ∀ q ∈ K0.foldPad ++ K0.core.work ++ [K0.core.productHigh, K0.core.outHigh, K0.core.workHigh,
          K0.core.cin, K0.core.normFlag, K0.core.modFlag, K0.core.product.getD 256 0, K0.core.product.getD 257 0,
          K0.core.sumCarry, G0], q ∉ cfgB24.dst :=
        StairSquareBChecks.LT48B.disj_of_maskL _ _ (by rw [cfgB24_fast, K0_eq, G0_eq]; decide +kernel)
      have h256_in : K0.core.product.getD 256 0 ∈ K0.core.product ∧ K0.core.product.getD 257 0 ∈ K0.core.product :=
        ⟨DiagSq.getD_in _ 256 (by rw [hwK.core.product]; decide), DiagSq.getD_in _ 257 (by rw [hwK.core.product]; decide)⟩
      have hprod : regValue K0.core.product t'.basis = M ^ 2 := by
        rw [prod_eq_of_take256 t'.basis
          ((hkeep _ (h256_dis _ (by simp))).trans ((regValue_zero _ _).mp pre.prod0 _ h256_in.1))
          ((hkeep _ (h256_dis _ (by simp))).trans ((regValue_zero _ _).mp pre.prod0 _ h256_in.2))]
        exact hdst
      have hpc : K0.PairClean t'.basis := ⟨
        (regValue_congr _ _ _ (fun q hq => hkeep q (h256_dis q (by simp [hq])))).trans pre.clean.pad,
        (regValue_congr _ _ _ (fun q hq => hkeep q (h256_dis q (by simp [hq])))).trans pre.clean.work,
        (hkeep _ (h256_dis _ (by simp))).trans pre.clean.productHigh,
        (hkeep _ (h256_dis _ (by simp))).trans pre.clean.outHigh,
        (hkeep _ (h256_dis _ (by simp))).trans pre.clean.workHigh,
        (hkeep _ (h256_dis _ (by simp))).trans pre.clean.cin,
        (hkeep _ (h256_dis _ (by simp))).trans pre.clean.normFlag,
        (hkeep _ (h256_dis _ (by simp))).trans pre.clean.modFlag⟩
      have hG : t'.basis G0 = t.basis G0 := hkeep G0 (h256_dis _ (by simp))
      have hout : regValue K0.core.out t'.basis = O :=
        regValue_congr _ _ _ (fun q hq => hkeep q (fun hd => (g.2.2.2.2.2.2.2.2.2.2.2.1 q hd).2.2 hq))
      have hhi : regValue K0.core.high t'.basis = regValue K0.core.high t.basis :=
        regValue_congr _ _ _ (fun q hq => hkeep q (fun hd => (g.2.2.2.2.2.2.2.2.2.2.2.1 q hd).2.1 hq))
      have hg0 : t'.basis G0 = false → M = 0 := fun hg => by rw [hG] at hg; simp [M, hg]
      have hfr := bodyB24_ok.frame t'.basis M hMlt hprod hpc ((hkeep _ (h256_dis _ (by simp))).trans pre.sum0) O pre.outLt
        hg0 (by rw [hG, hhi]) t' m' ⟨hout, fun _ _ => rfl⟩
      rw [ControlLoan1589BFFold.bO4_eq M O (t'.basis G0) hMlt hg0 pre.outLt, hG] at hfr
      exact ⟨hfr.1, hfr.2.1, hfr.2.2⟩)
  exact state_eq_of_out _ _ (hNew.1.trans hRec.1.symm)
    (by simpa [V, M, O] using hNew.2.1.trans hRec.2.1.symm)
    (fun q hq => (hNew.2.2 q hq).trans (hRec.2.2 q hq).symm)

theorem brB24_counts :
    toffoliCount brB24 + 342 = toffoliCount (recBrB B95PaddedResearch.body) ∧
    measurementCount brB24 + 272 = measurementCount (recBrB B95PaddedResearch.body) := by
  have hk0 := cfg_counts_H cfgB24 cfgB24_valid rfl K0.core.high (K0.core.product.take 256)
    (K0.core.high_length hwK.core) (by rw [List.length_take, hwK.core.product]; decide)
  have hdB := cfgB24_clear_delta
  have hk : toffoliCount cfgB24.make + toffoliCount cfgB24.clear + 450 =
      toffoliCount (LowZero18Square.make K0 (LowZero18LowK.kg K0 E0 K0.core.high (K0.core.product.take 256))) +
        toffoliCount (LowZero18Square.clear K0 (LowZero18LowK.kg K0 E0 K0.core.high (K0.core.product.take 256))) ∧
      measurementCount cfgB24.make + measurementCount cfgB24.clear + 272 =
      measurementCount (LowZero18Square.make K0 (LowZero18LowK.kg K0 E0 K0.core.high (K0.core.product.take 256))) +
        measurementCount (LowZero18Square.clear K0 (LowZero18LowK.kg K0 E0 K0.core.high (K0.core.product.take 256))) :=
    ⟨by omega, by omega⟩
  have hb := bodyB24_counts
  have hbl : K0.core.high.length = 128 := K0.core.high_length hwK.core
  have hbk : (K0.inputBank.take 128).length = 128 := by simp [(K0.measured_bank_widths hwK).1]
  have hc := InnerLinearCopy.copy_counts G0 (LowZero18Square.cacheWire K0 (K0.core.product.take 256))
    (E0.getD 198 0) (E0.getD 199 0) (E0.getD 233 0)
    (K0.core.high.take 119) ((K0.inputBank.take 128).take 119) (by simp [hbl]) (by simp [hbk])
  have hc119t := CachedSquareCopy.counts_nonempty G0 (LowZero18Square.cacheWire K0 (K0.core.product.take 256))
    (K0.core.high.take 119) ((K0.inputBank.take 128).take 119) (by simp [hbl]) (by simp [hbk])
  have hc119m := CachedSquareCopy.measurements G0 (LowZero18Square.cacheWire K0 (K0.core.product.take 256))
    (K0.core.high.take 119) ((K0.inputBank.take 128).take 119)
  have hc128t := CachedSquareCopy.counts_nonempty G0 (LowZero18Square.cacheWire K0 (K0.core.product.take 256))
    (K0.core.high.take 128) ((K0.inputBank.take 128).take 128) (by simp [hbl]) (by simp [hbk])
  have hc128m := CachedSquareCopy.measurements G0 (LowZero18Square.cacheWire K0 (K0.core.product.take 256))
    (K0.core.high.take 128) ((K0.inputBank.take 128).take 128)
  have cr119 := copyRegister_counts (some G0) (K0.core.high.take 119) ((K0.inputBank.take 128).take 119) (by simp [hbl, hbk])
  have cr128 := copyRegister_counts (some G0) (K0.core.high.take 128) ((K0.inputBank.take 128).take 128) (by simp [hbl, hbk])
  have em119 := eraseMask_counts G0 (K0.core.high.take 119) ((K0.inputBank.take 128).take 119) (by simp [hbl, hbk])
  have em128 := eraseMask_counts G0 (K0.core.high.take 128) ((K0.inputBank.take 128).take 128) (by simp [hbl, hbk])
  have dm9 := ParkCopy.dummies_counts (ParkCopy.hosts E0)
  have dm0 := ParkCopy.dummies_counts parkHostsB0
  have mv9 := move_counts ((K0.inputBank.take 128).drop 119) (ParkCopy.hosts E0) (by simp [hbk, ParkCopy.hosts_length])
  have mv9b := move_counts (ParkCopy.hosts E0) ((K0.inputBank.take 128).drop 119) (by simp [hbk, ParkCopy.hosts_length])
  have mv0 := move_counts ((K0.inputBank.take 128).drop 128) parkHostsB0 (by simp [hbk, parkHostsB0_length])
  have mv0b := move_counts parkHostsB0 ((K0.inputBank.take 128).drop 128) (by simp [hbk, parkHostsB0_length])
  simp only [Option.isSome_some, ite_true, List.length_take, hbl, hbk, parkHostsB0_length, ParkCopy.hosts_length] at cr119 cr128 em119 em128 dm9 dm0
  simp only [brB24, recBrB, ParkCopy.withLowK2P,
    ParkCopy.pA, ParkCopy.pM, ParkCopy.pE1, ParkCopy.pD, ParkCopy.pMI, ParkCopy.pB,
    ParkCopy.pC1, ParkCopy.pMO, ParkCopy.pCL, ParkCopy.pE, R2SqEp760.bodySwap,
    SplitCfg.bank, cfgB24, hbl, toffoliCount_append, measurementCount_append, renameProgram_counts] at hk hc ⊢
  exact ⟨by clear * - hk hb hc hc119t hc128t cr119 cr128 em119 em128 dm9 dm0 mv9 mv9b mv0 mv0b; omega,
    by clear * - hk hb hc hc119m hc128m cr119 cr128 em119 em128 dm9 dm0 mv9 mv9b mv0 mv0b; omega⟩

theorem brB24_slots_le :
    Challenge.gateSlots brB24 ≤ Challenge.gateSlots (recBrB B95PaddedResearch.body) + 1830010 := by
  have hk := cfg_slots_bound cfgB24 cfgB24_valid
  have hb := bodyB24_slots
  have hbl : K0.core.high.length = 128 := K0.core.high_length hwK.core
  have hbk : (K0.inputBank.take 128).length = 128 := by simp [(K0.measured_bank_widths hwK).1]
  have hc := InnerLinearCopy.copy_slots G0 (LowZero18Square.cacheWire K0 (K0.core.product.take 256))
    (E0.getD 198 0) (E0.getD 199 0) (E0.getD 233 0)
    (K0.core.high.take 119) ((K0.inputBank.take 128).take 119) (by simp [hbl]) (by simp [hbk])
  have hs119 := InnerLinearCopy.cached_slots_eq G0 (LowZero18Square.cacheWire K0 (K0.core.product.take 256))
    (K0.core.high.take 119) ((K0.inputBank.take 128).take 119)
  have hs128 := InnerLinearCopy.cached_slots_eq G0 (LowZero18Square.cacheWire K0 (K0.core.product.take 256))
    (K0.core.high.take 128) ((K0.inputBank.take 128).take 128)
  have em119 := Baselines.eraseMask_gateSlots G0 (K0.core.high.take 119) ((K0.inputBank.take 128).take 119)
  have em128 := Baselines.eraseMask_gateSlots G0 (K0.core.high.take 128) ((K0.inputBank.take 128).take 128)
  have dm9 := dummies_slots (ParkCopy.hosts E0)
  have dm0 := dummies_slots parkHostsB0
  have mv9 := move_slots ((K0.inputBank.take 128).drop 119) (ParkCopy.hosts E0)
  have mv9b := move_slots (ParkCopy.hosts E0) ((K0.inputBank.take 128).drop 119)
  have mv0 := move_slots ((K0.inputBank.take 128).drop 128) parkHostsB0
  have mv0b := move_slots parkHostsB0 ((K0.inputBank.take 128).drop 128)
  simp only [Baselines.copyRegister_gateSlots, List.length_take, List.length_drop, hbl, hbk,
    parkHostsB0_length, ParkCopy.hosts_length] at hs119 hs128 em119 em128 dm9 dm0 mv9 mv9b mv0 mv0b
  simp only [brB24, recBrB, ParkCopy.withLowK2P,
    ParkCopy.pA, ParkCopy.pM, ParkCopy.pE1, ParkCopy.pD, ParkCopy.pMI, ParkCopy.pB,
    ParkCopy.pC1, ParkCopy.pMO, ParkCopy.pCL, ParkCopy.pE, R2SqEp760.bodySwap,
    SplitCfg.bank, cfgB24, hbl, Challenge.gateSlots_append, Baselines.rename_gateSlots] at hk hc ⊢
  clear * - hk hb hc hs119 hs128 em119 em128 dm9 dm0 mv9 mv9b mv0 mv0b; omega

theorem brB24_physical : GatePhysical brB24 := by
  have hsp := withSplitPark_physical cfgB24 cfgB24_valid 128 parkHostsB0 bodyB24 bodyB24_physical
    (by simp [parkHostsB0_length, cfgB24]) (by decide) cfgB24_geom.2.1 (cfgB24_geom.2.2.1.sublist parkHostsB0_sub)
    (fun h hh => (cfgB24_geom.2.2.2.2.1 h (parkHostsB0_sub.subset hh)).1)
    cfgB24_geom.2.2.2.2.2.2.1 (by simp only [cfgB24_fast, SplitCfg.bank_fast, K0_eq]; decide +kernel)
  simp only [withSplitPark, gatePhysical_append] at hsp
  simp only [brB24, gatePhysical_append]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsp.1.1.1.1.1.1.1.1.1, hsp.1.1.1.1.1.1.1.1.2⟩, hsp.1.1.1.1.1.1.1.2⟩,
    hsp.1.1.1.1.1.1.2⟩, hsp.1.1.1.1.1.2⟩,
    gatePhysical_rename extraSwapB7 extraSwapB7.injective _ hsp.1.1.1.1.2⟩,
    hsp.1.1.1.2⟩, hsp.1.1.2⟩, hsp.1.2⟩, hsp.2⟩

theorem bodyB24_normFlag : K0.core.normFlag ∉ wires bodyB24 := by
  have sp1 := directFold_rename_support foldPairsB24 (negP K0) (negP_count K0) foldPairsB24_geom.1 (fun ab hab => (foldPairsB24_geom.2.2.2.1 ab hab).2.2.1)
  have sp2 := directFold_rename_support foldPairsB24 (rot128F K0) (rot128F_count K0) foldPairsB24_geom.1 (fun ab hab => (foldPairsB24_geom.2.2.2.1 ab hab).2.2.1)
  have hnf := StairSqBodyB.bodyB_normFlag44 hs (List.Sublist.refl _)
    (StairSquareBChecks.touchedAny_spec _ _ StairSqBodyB.middle_norm _ (List.mem_singleton_self _))
  simp only [StairSqBodyB.bodyB, StairSqBodyB.bodyBG, StairSquareBBody.bodyG, LowAccCarryDevelop.foldFor,
    StairSqBodyB.dF1, StairSqBodyB.dF2, lb_eq_K0, wires_append, Finset.mem_union, not_or] at hnf
  intro bad
  simp only [bodyB24, StairSquareBBody.bodyG, LowAccCarryDevelop.foldFor, wires_append, Finset.mem_union] at bad
  rcases bad with ((b | b | (b | b | b | b) | b | b) | b)
  · rcases Finset.mem_union.mp (sp1 b) with h | h
    · exact hnf.1.1 (Finset.mem_sdiff.mp h).1
    · exact (foldPairsB24_geom.2.2.2.2 _ (List.mem_toFinset.mp h)).2.1 rfl
  · rcases Finset.mem_union.mp (sp2 b) with h | h
    · exact hnf.1.2.1 (Finset.mem_sdiff.mp h).1
    · exact (foldPairsB24_geom.2.2.2.2 _ (List.mem_toFinset.mp h)).2.1 rfl
  · exact hnf.1.2.2.1.1 b
  · exact loopB24_normFlag b
  · exact hnf.1.2.2.1.2.2.1 b
  · exact hnf.1.2.2.1.2.2.2 b
  · exact efoldB24_normFlag b
  · exact hnf.1.2.2.2.2 b
  · exact hnf.2 b

theorem brB24_wires : ∀ q ∈ wires brB24, q ∈ allowedWires ∧ q ∉ H24_B := by
  have hBodyAll : wires (renameProgram (LowZero18Square.foldPerm K0 E0) (R2SqEp760.bodySwap K0 E0 bodyB24)) ⊆
      allowedWires.toFinset :=
    body_swap_allowed bodyB24 (bodyB24_ok.support.trans (Finset.subset_insert D0 _)) bodyB24_avoids_hs e0_dis_bodyB24
      (by have heq : (4761 : Wire) = K0.core.normFlag := by rw [K0_eq]; decide
          rw [heq]; exact bodyB24_normFlag)
  have hBodyAv14 : ∀ q ∈ H17_B, q ∉ wires (renameProgram (LowZero18Square.foldPerm K0 E0) (R2SqEp760.bodySwap K0 E0 bodyB24)) :=
    body_swap_avoids bodyB24 H17_B bodyB24_avoids_H17B (by decide +kernel)
  have hBodyAvF4 : ∀ q ∈ freedParkB7, q ∉ wires (renameProgram (LowZero18Square.foldPerm K0 E0) (R2SqEp760.bodySwap K0 E0 bodyB24)) :=
    body_swap_avoids bodyB24 freedParkB7
      (fun q hq => e0_dis_bodyB24 q ((by simp only [freedParkB7, parkHostsB7, E0_eq]; decide +kernel : ∀ x ∈ freedParkB7, x ∈ E0) q hq))
      (by simp only [freedParkB7, parkHostsB7, E0_eq]; decide +kernel)
  have hBodyEx : ∀ q ∈ wires (renameProgram extraSwapB7
      (renameProgram (LowZero18Square.foldPerm K0 E0) (R2SqEp760.bodySwap K0 E0 bodyB24))),
      q ∈ allowedWires ∧ q ∉ H24_B :=
    swapped_wires_fast _ (H17_B ++ freedParkB7) H24_B extraSwapB7Pairs
      (fun q hq => List.mem_toFinset.mp (hBodyAll hq))
      (fun q hq => (List.mem_append.mp hq).elim (hBodyAv14 q) (hBodyAvF4 q))
      (sub_allowedWires _
        (StairSquareBChecks.LT48B.sub_of_maskL _ _ (by simp only [swapPermFlat, extraSwapB7Pairs, freedParkB7, parkHostsB7, K0_eq, E0_eq, G0_eq, D0_eq]; decide +kernel))
        (StairSquareBChecks.LT48B.disj_of_maskL _ _ (by simp only [swapPermFlat, extraSwapB7Pairs, freedParkB7, parkHostsB7, E0_eq, hs_lit]; decide +kernel)))
      (by simp only [swapPermFlat, extraSwapB7Pairs, freedParkB7, parkHostsB7, E0_eq]; decide +kernel)
      (by simp only [swapPermFlat, extraSwapB7Pairs, freedParkB7, parkHostsB7, E0_eq]; decide +kernel)
  have hSrcAll : ∀ q ∈ cfgB24.src, q ∈ allowedWires :=
    sub_allowedWires _
      (StairSquareBChecks.LT48B.sub_of_maskL _ _ (by simp only [cfgB24_fast, K0_eq, E0_eq, G0_eq, D0_eq]; decide +kernel))
      (StairSquareBChecks.LT48B.disj_of_maskL _ _ (by simp only [cfgB24_fast, K0_eq, hs_lit]; decide +kernel))
  have hParkAll : ∀ q ∈ parkHostsB0, q ∈ allowedWires :=
    sub_allowedWires _
      (StairSquareBChecks.LT48B.sub_of_maskL _ _ (by simp only [parkHostsB0, K0_eq, E0_eq, G0_eq, D0_eq]; decide +kernel))
      (StairSquareBChecks.LT48B.disj_of_maskL _ _ (by simp only [parkHostsB0, E0_eq, hs_lit]; decide +kernel))
  have hCacheAll : LowZero18Square.cacheWire K0 cfgB24.dst ∈ allowedWires :=
    sub_allowedWires [LowZero18Square.cacheWire K0 cfgB24.dst]
      (StairSquareBChecks.LT48B.sub_of_maskL _ _ (by simp only [cfgB24_fast, K0_eq, E0_eq, G0_eq, D0_eq]; decide +kernel))
      (StairSquareBChecks.LT48B.disj_of_maskL _ _ (by simp only [cfgB24_fast, K0_eq, hs_lit]; decide +kernel))
      _ List.mem_cons_self
  have hBankAll : ∀ q ∈ cfgB24.bank, q ∈ allowedWires := fun q hq => cfgB24_valid.realAllowed q (by simp [SplitCfg.realAll, hq])
  have hBankAv : ∀ q ∈ cfgB24.bank, q ∉ H24_B := fun q hq => cfgB24_avoids_H24B q (by simp [SplitCfg.realAll, hq])
  have hSrcAv : ∀ q ∈ cfgB24.src, q ∉ H24_B :=
    StairSquareBChecks.LT48B.disj_of_maskL _ _ (by simp only [cfgB24_fast]; decide +kernel)
  have hParkAv : ∀ q ∈ parkHostsB0, q ∉ H24_B := by
    simp only [parkHostsB0, E0_eq]; decide +kernel
  have hG0Av : G0 ∉ H24_B := by rw [SquareOdd.G0_val]; decide +kernel
  have hCacheAv : LowZero18Square.cacheWire K0 cfgB24.dst ∉ H24_B := by
    rw [cfgB24_fast, K0_eq]; decide +kernel
  have hcfg := cfg_support cfgB24 cfgB24_valid
  intro q hq
  simp only [brB24, wires_append, Finset.mem_union] at hq
  rcases hq with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h
  · have w := copyRegister_wires_subset (some G0) cfgB24.src cfgB24.bank h
    simp only [Option.toList_some, List.singleton_append, List.cons_append, List.mem_toFinset,
      List.mem_cons, List.mem_append, List.not_mem_nil, false_or] at w
    rcases w with rfl | w | w
    · exact ⟨SquareOdd.G0_allowed, hG0Av⟩
    · exact ⟨hSrcAll q w, hSrcAv q w⟩
    · exact ⟨hBankAll q w, hBankAv q w⟩
  · have hr := List.mem_toFinset.mp (hcfg.1 h)
    exact ⟨cfgB24_valid.realAllowed q hr, cfgB24_avoids_H24B q hr⟩
  · have w := eraseMask_wires_subset G0 (cfgB24.src.take 128) (cfgB24.bank.take 128) h
    simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at w
    rcases w with rfl | w | w
    · exact ⟨SquareOdd.G0_allowed, hG0Av⟩
    · exact ⟨hSrcAll q (List.mem_of_mem_take w), hSrcAv q (List.mem_of_mem_take w)⟩
    · exact ⟨hBankAll q (List.mem_of_mem_take w), hBankAv q (List.mem_of_mem_take w)⟩
  · have w := List.mem_toFinset.mp (dummies_wires parkHostsB0 h)
    exact ⟨hParkAll q w, hParkAv q w⟩
  · have w := move_wires (cfgB24.bank.drop 128) parkHostsB0 h
    simp only [List.mem_toFinset, List.mem_append] at w
    rcases w with w | w
    · exact ⟨hBankAll q (List.mem_of_mem_drop w), hBankAv q (List.mem_of_mem_drop w)⟩
    · exact ⟨hParkAll q w, hParkAv q w⟩
  · exact hBodyEx q h
  · have w := CachedSquareCopy.wires_subset G0 (LowZero18Square.cacheWire K0 cfgB24.dst)
      (cfgB24.src.take 128) (cfgB24.bank.take 128) h
    rcases Finset.mem_union.mp w with wc | hc
    · have w2 := copyRegister_wires_subset (some G0) (cfgB24.src.take 128) (cfgB24.bank.take 128) wc
      simp only [Option.toList_some, List.singleton_append, List.cons_append, List.mem_toFinset,
        List.mem_cons, List.mem_append, List.not_mem_nil, false_or] at w2
      rcases w2 with rfl | w2 | w2
      · exact ⟨SquareOdd.G0_allowed, hG0Av⟩
      · exact ⟨hSrcAll q (List.mem_of_mem_take w2), hSrcAv q (List.mem_of_mem_take w2)⟩
      · exact ⟨hBankAll q (List.mem_of_mem_take w2), hBankAv q (List.mem_of_mem_take w2)⟩
    · rw [Finset.mem_singleton.mp hc]; exact ⟨hCacheAll, hCacheAv⟩
  · have w := move_wires parkHostsB0 (cfgB24.bank.drop 128) h
    simp only [List.mem_toFinset, List.mem_append] at w
    rcases w with w | w
    · exact ⟨hParkAll q w, hParkAv q w⟩
    · exact ⟨hBankAll q (List.mem_of_mem_drop w), hBankAv q (List.mem_of_mem_drop w)⟩
  · have hr := List.mem_toFinset.mp (hcfg.2 h)
    exact ⟨cfgB24_valid.realAllowed q hr, cfgB24_avoids_H24B q hr⟩
  · have w := eraseMask_wires_subset G0 cfgB24.src cfgB24.bank h
    simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at w
    rcases w with rfl | w | w
    · exact ⟨SquareOdd.G0_allowed, hG0Av⟩
    · exact ⟨hSrcAll q w, hSrcAv q w⟩
    · exact ⟨hBankAll q w, hBankAv q w⟩

/-- 22 disjoint 2-cycles mapping `allowedWires \ H24_B` bijectively onto `allowedWires \ omit24Pre`. -/
def permB24 : List (Wire × Wire) :=
  [(4699, 4708), (4700, 4710), (4701, 4713), (4702, 4715), (4704, 4718), (4706, 4720), (4707, 4723), (4880, 4725),
   (4881, 4728), (4882, 4730), (4883, 4733), (4884, 4735), (4885, 4738), (4886, 4740), (4887, 4743), (4888, 4745),
   (4889, 4748), (4496, 4750), (4497, 4753), (4498, 4755), (4499, 4758), (4500, 4760)]

def brB24_swapped : Program := renameProgram (swapPerm permB24) brB24

private theorem permB24_clean :
    ∀ p ∈ permB24, ((p.1 ∈ K0.core.work ∨ p.1 ∈ K0.foldPad ∨ p.1 = K0.core.outHigh ∨ p.1 = K0.core.cin) ∧ p.1 ∉ K0.core.out) ∧
                   ((p.2 ∈ K0.core.work ∨ p.2 ∈ K0.foldPad ∨ p.2 = K0.core.outHigh ∨ p.2 = K0.core.cin) ∧ p.2 ∉ K0.core.out) := by
  rw [K0_eq]; decide +kernel

theorem brB24_swapped_run_eq (t : State) (m : List Bool) (pre : BranchPre t) :
    run brB24_swapped m t = run (recBrB bodyB24) m t := by
  have hRec := StairSquareAssembly.recBrB_correct bodyB24 bodyB24_ok (regValue K0.core.high t.basis)
    (regValue K0.core.out t.basis) pre.outLt t m rfl rfl pre.prod0 pre.clean pre.sum0 pre.ext0
  have hB := brB24_run_eq t m pre
  have hzero : ∀ q, (q ∈ K0.core.work ∨ q ∈ K0.foldPad ∨ q = K0.core.outHigh ∨ q = K0.core.cin) → t.basis q = false := by
    intro q hq
    rcases hq with hw | hp | rfl | rfl
    · exact (regValue_zero _ _).mp pre.clean.work q hw
    · exact (regValue_zero _ _).mp pre.clean.pad q hp
    · exact pre.clean.outHigh
    · exact pre.clean.cin
  have heq : run brB24_swapped m t = run brB24 m t := by
    apply swapPerm_run permB24 brB24 t m
    · intro p hp; have hc := permB24_clean p hp
      exact ⟨hzero p.1 hc.1.1, hzero p.2 hc.2.1⟩
    · intro p hp; have hc := permB24_clean p hp
      rw [hB]
      exact ⟨(hRec.2.2 p.1 hc.1.2).trans (hzero p.1 hc.1.1), (hRec.2.2 p.2 hc.2.2).trans (hzero p.2 hc.2.1)⟩
  exact heq.trans hB

theorem brB24_swapped_wires : ∀ q ∈ wires brB24_swapped, q ∈ allowedWires ∧ q ∉ omit24Pre :=
  swapped_wires_1518 brB24 H24_B permB24
    (fun q hq => (brB24_wires q hq).1)
    (fun q hq hw => (brB24_wires q hw).2 hq)
    (sub_allowedWires _
      (StairSquareBChecks.LT48B.sub_of_maskL _ _ (by rw [K0_eq, E0_eq, G0_eq, D0_eq]; decide +kernel))
      (StairSquareBChecks.LT48B.disj_of_maskL _ _ (by rw [hs_lit]; decide +kernel)))
    (by decide +kernel) (by decide +kernel)

theorem brB24_swapped_physical : GatePhysical brB24_swapped :=
  swapPerm_physical permB24 brB24 brB24_physical

theorem brB24_swapped_counts :
    toffoliCount brB24_swapped + 342 = toffoliCount (recBrB B95PaddedResearch.body) ∧
    measurementCount brB24_swapped + 272 = measurementCount (recBrB B95PaddedResearch.body) := by
  rw [brB24_swapped]
  have h1 := swapPerm_counts permB24 brB24
  have h2 := brB24_counts
  exact ⟨by omega, by omega⟩

theorem brB24_swapped_slots_le :
    Challenge.gateSlots brB24_swapped ≤ Challenge.gateSlots (recBrB B95PaddedResearch.body) + 1830010 := by
  rw [brB24_swapped, swapPerm_slots]
  exact brB24_slots_le

end BranchB24


/-! ## Section 5: Branch C (`brCo24` & `brCo24_swapped`, `+18 T`, `0 M`, `≤ recBrC + 1,830,000`) -/

section BranchC24
open ReorderedBPrefixResearch InverseCarryDevelop ThirdSavedCarryDevelop ManyACarryDevelop ControlledBorrowResearch
attribute [local irreducible] ECDSAAdd.run ECDSAAdd.wires ECDSAAdd.toffoliCount ECDSAAdd.measurementCount
  Challenge.gateSlots GatePhysical directFoldQTq

private theorem lc_eq_K0 : C163Low4Middle.L = K0 := rfl

/-- The 18 carries evicted from `keepC` (`27 → 9`, `+18 T / 0 M`):
    15 work wires in `H20_C_work15`, `D0 = 5655`, plus `[4501, 4502]` (used as loop hosts for `H20_C_pad4 = [4880, 4881]`). -/
def evictC20 : List Wire := H20_C_work15 ++ [5655, 4501, 4502, 4503, 4504]

def keepC7 : List Wire := C105Research.keepK.filter (fun q => !workTC.contains q && !evictC20.contains q)

theorem keepC7_geometry : keepC7.Nodup ∧ keepC7.length = 7 ∧
    (∀ q ∈ keepC7, q ∈ C105Research.hosts) ∧
    (∀ q ∈ workTC, q ∉ keepC7) ∧
    (∀ q ∈ evictC20, q ∉ keepC7) ∧
    (∀ i, i < 44 → C163Low4Middle.hs.getD i 0 ∉ keepC7) ∧
    (∀ q ∈ keepC7, q ∈ allowedWires) := by
  have hall : ∀ q ∈ keepC7, q ∈ allowedWires :=
    sub_allowedWires _
      (StairSquareBChecks.LT48B.sub_of_maskL _ _ (by rw [keepC7, keepKC_fast, workTC_lit, K0_eq, E0_eq, G0_eq, D0_eq]; decide +kernel))
      (StairSquareBChecks.LT48B.disj_of_maskL _ _ (by rw [keepC7, keepKC_fast, workTC_lit, hs_lit]; decide +kernel))
  have hr : keepC7.Nodup ∧ keepC7.length = 7 ∧
      (∀ q ∈ keepC7, q ∈ C105Research.hosts) ∧
      (∀ q ∈ workTC, q ∉ keepC7) ∧
      (∀ q ∈ evictC20, q ∉ keepC7) ∧
      (∀ i, i < 44 → C163Low4Middle.hs.getD i 0 ∉ keepC7) := by
    rw [keepC7, keepKC_fast, hostsC105_fast, hsC_fast, workTC_lit]; decide +kernel
  exact ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2, hall⟩

def rawFC7 : Program := ReorderedGenericCache.cachedAdd 7 C105Research.xs C105Research.ys C105Research.cs keepC7 C105PrefixResearch.cin
def newFC7 : Program := C105Research.head ++ C105LowEraseResearch.clear ++ rawFC7 ++ C105Research.top
def newIC7 : Program := C105Research.preInv ++ ReorderedConsumedSub.consumed 7 C105Research.xs C105Research.ys C105Research.cs keepC7 C105PrefixResearch.cin
def coreC7 : Program := (newFC7 ++ C105Research.M ++ newIC7) ++ (C105LowEraseResearch.clear ++ C105Research.tail)
def restC7 : Program := C105LowEraseResearch.clear ++ rawFC7 ++ C105Research.top ++ C105Research.M ++ newIC7 ++ C105LowEraseResearch.clear ++ C105Research.tail
def loopPCC7 : Program := SignCHead.head ++ restC7
def loopPairsC24 : List (Wire × Wire) := StairSqLoopC.pairs hs ++ [(4880, 4501), (4881, 4502), (4882, 4503), (4883, 4504)]
def loopC24 : Program := hostRename loopPairsC24 loopPCC7
def foldPairsC24 : List (Wire × Wire) := (workTC ++ H20_C_work15).zip (K0.core.pad.take 49)
def dFC24 : Program := hostRename foldPairsC24 (directFoldQTq K0 (negRot K0))
def bodyC24 : Program := (dFC24 ++ loopC24) ++ ReorderedRecordPadding.program 7 K0.core.cin
def bodyC24Plain : Program := C105SignResearch.directBody loopC24

theorem loopPairsC24_geom :
    (holesOf loopPairsC24 ++ hostsOf loopPairsC24).Nodup ∧
    holesOf loopPairsC24 = hs ++ H20_C_pad4 ∧
    (∀ q ∈ holesOf loopPairsC24, q ∈ K0.foldPad ∧ q ∉ K0.core.out) ∧
    (∀ q ∈ hostsOf loopPairsC24, q ∈ C163Low4Middle.hs ∧ q ∈ ReorderedCFixed.hosts ∧
      q ∉ keepC7 ∧ q ∉ workTC ∧ q ∉ H20_C) := by
  have hnd : (holesOf loopPairsC24 ++ hostsOf loopPairsC24).Nodup :=
    PeakNodup.nodup_of_mask _ (by
      simp only [loopPairsC24, StairSqLoopC.pairs, StairSqLoopC.hostOf,
        show StairSqLoopA.hostDomain = hs from rfl, hs_lit, hsC_fast]; decide +kernel)
  have hfst : holesOf loopPairsC24 = hs ++ H20_C_pad4 := by
    simp only [loopPairsC24, holesOf, List.map_append, List.map_cons, List.map_nil,
      show (StairSqLoopC.pairs hs).map Prod.fst = hs from StairSqLoopC.pairs_fst hs, H20_C_pad4]
  have hho : ∀ q ∈ holesOf loopPairsC24, q ∈ K0.foldPad ∧ q ∉ K0.core.out := by
    rw [hfst]; intro q hq
    exact (by rw [hs_lit, K0_eq]; decide +kernel :
      ∀ x ∈ hs ++ H20_C_pad4, x ∈ K0.foldPad ∧ x ∉ K0.core.out) q hq
  have hhs : ∀ q ∈ hostsOf loopPairsC24, q ∈ C163Low4Middle.hs ∧ q ∈ ReorderedCFixed.hosts ∧
      q ∉ keepC7 ∧ q ∉ workTC ∧ q ∉ H20_C := by
    simp only [loopPairsC24, StairSqLoopC.pairs, StairSqLoopC.hostOf,
      show StairSqLoopA.hostDomain = hs from rfl, hs_lit, hsC_fast, hostsCFix_fast,
      keepC7, keepKC_fast, workTC_lit]; decide +kernel
  exact ⟨hnd, hfst, hho, hhs⟩

theorem foldPairsC24_geom :
    (holesOf foldPairsC24 ++ hostsOf foldPairsC24).Nodup ∧
    holesOf foldPairsC24 = workTC ++ H20_C_work15 ∧
    hostsOf foldPairsC24 = K0.core.pad.take 49 ∧
    (∀ ab ∈ foldPairsC24, ab.1 ∈ K0.core.work ∧ ab.1 ∉ K0.core.out ∧ ab.2 ∈ K0.core.pad ∧ ab.2 ∉ K0.core.out ∧ ab.2 ∈ allowedWires) ∧
    (∀ q ∈ hostsOf foldPairsC24, q ∉ hs ∧ q ∉ H20_C ∧ q ∈ K0.wires ∧ q ∈ allowedWires) := by
  have hall : ∀ q ∈ hostsOf foldPairsC24, q ∈ allowedWires :=
    sub_allowedWires _
      (StairSquareBChecks.LT48B.sub_of_maskL _ _ (by rw [foldPairsC24, workTC_lit, K0_eq, E0_eq, G0_eq, D0_eq]; decide +kernel))
      (StairSquareBChecks.LT48B.disj_of_maskL _ _ (by rw [foldPairsC24, workTC_lit, K0_eq, hs_lit]; decide +kernel))
  have hK : ∀ q ∈ hostsOf foldPairsC24, q ∈ K0.wires :=
    StairSquareBChecks.LT48B.sub_of_maskL _ _ (by rw [foldPairsC24, workTC_lit, K0_eq]; decide +kernel)
  have hnd : (holesOf foldPairsC24 ++ hostsOf foldPairsC24).Nodup :=
    PeakNodup.nodup_of_mask _ (by rw [foldPairsC24, workTC_lit, K0_eq]; decide +kernel)
  have hr : holesOf foldPairsC24 = workTC ++ H20_C_work15 ∧
      hostsOf foldPairsC24 = K0.core.pad.take 49 ∧
      (∀ ab ∈ foldPairsC24, ab.1 ∈ K0.core.work ∧ ab.1 ∉ K0.core.out ∧ ab.2 ∈ K0.core.pad ∧ ab.2 ∉ K0.core.out) ∧
      (∀ q ∈ hostsOf foldPairsC24, q ∉ hs ∧ q ∉ H20_C) := by
    rw [foldPairsC24, workTC_lit, K0_eq, hs_lit]; decide +kernel
  refine ⟨hnd, hr.1, hr.2.1, ?_, ?_⟩
  · intro ab hab; have h := hr.2.2.1 ab hab
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, hall ab.2 (List.mem_map.mpr ⟨ab, hab, rfl⟩)⟩
  · intro q hq; have h := hr.2.2.2 q hq
    exact ⟨h.1, h.2, hK q hq, hall q hq⟩

private theorem keepC7_sub (q : Wire) (hq : q ∈ keepC7) : q ∈ C105Research.hosts := keepC7_geometry.2.2.1 q hq

-- Replacement for `core_plainC7` in MainW3 (L2 layout; was MainA). Statement byte-identical.
-- Change: two lines after `have ready := ...` restate `ready` about `u`. Without them every use of `ready`
-- forces the kernel to unify `(run X.head m0 s).basis q` with `(run (ReorderedXHead.head ...) m0 s).basis q`
-- through the projection, which evaluates `run` symbolically (~5.4 s). `run X m0 s = u := rfl` is cheap.
private theorem core_plainC7 (s : State) (m : List Bool)
    (hz : ∀ q ∈ C105PrefixResearch.pad, s.basis q = false) (hb : ∀ q ∈ C105PrefixResearch.bank, s.basis q = false)
    (hi : s.basis C105PrefixResearch.cin = false) (ha : regValue C105PrefixResearch.acc s.basis = 0)
    (zero : ∀ q ∈ ReorderedCFixed.hosts, s.basis q = false)
    (after : WReady C105PrefixResearch.acc C105PrefixResearch.pad C105PrefixResearch.bank C105PrefixResearch.cin C105PrefixResearch.src
      (regValue C105PrefixResearch.src s.basis) (middleState C105Research.oldF C105Research.oldM s m))
    (flag : (run C105Research.oldF (m.take (measurementCount C105Research.oldF)) s).basis 4762 = false) :
    run coreC7 m s = run (C105Research.oldF ++ C105Research.oldM ++
      ReorderedCPlain.unbuild C105PrefixResearch.acc C105PrefixResearch.pad C105PrefixResearch.bank C105PrefixResearch.cin C105PrefixResearch.src) m s := by
  let H := regValue C105PrefixResearch.src s.basis
  let vs := ReorderedCacheBits.values 4 7 H (976 * H / 1024)
  have keepSubK (q : Wire) (hq : q ∈ keepC7) : q ∈ C105Research.keepK := (List.mem_filter.mp hq).1
  have fwdM : measurementCount newFC7 = measurementCount C105Research.F := by
    have h := (ReorderedGenericCache.count_balance 7 C105Research.xs C105Research.ys C105Research.cs keepC7 C105PrefixResearch.cin
      (by rw [C105Research.raw_lengths.1]; decide) (by rw [C105Research.raw_lengths.2.1]; decide)
      (by rw [C105Research.raw_lengths.2.2]; decide)).2.1
    simp only [newFC7, rawFC7, C105Research.F, C105Research.rawF, measurementCount_append]; rw [h]
  have invM : measurementCount newIC7 = measurementCount C105Research.I := by
    have h := ReorderedConsumedSub.measurement_eq 7 C105Research.xs C105Research.ys C105Research.cs keepC7 C105PrefixResearch.cin
      (by rw [C105Research.raw_lengths.1]; decide) (by rw [C105Research.raw_lengths.2.1]; decide)
      (by rw [C105Research.raw_lengths.2.2]; decide)
    simp only [newIC7, C105Research.I, C105Research.rawI, measurementCount_append]; rw [h]
  have fwdVal : (((C105Research.cs.drop 4).take 7).map (run (carryPrefix (4 + 7) C105Research.xs C105Research.ys C105Research.cs C105PrefixResearch.cin) []
      (run (C105Research.head ++ C105LowEraseResearch.clear)
        ((m.take (measurementCount C105Research.F)).take (measurementCount (C105Research.head ++ C105LowEraseResearch.clear))) s)).basis) = vs := by
    let m0 := (m.take (measurementCount C105Research.F)).take (measurementCount (C105Research.head ++ C105LowEraseResearch.clear))
    let u := run C105Research.head m0 s
    let t := run (C105Research.head ++ C105LowEraseResearch.clear) m0 s
    have te : t = C105LowEraseResearch.erase u := C105Research.prefix_erased s m0 hz hb hi ha
    have hH : H < 2 ^ 130 := by simpa only [H, C105PrefixResearch.source_length] using regValue_lt C105PrefixResearch.src s.basis
    have ready := CHeadArithmeticResearch.ready C105PrefixResearch.acc C105PrefixResearch.pad C105PrefixResearch.bank
      C105PrefixResearch.cin C105PrefixResearch.src C105PrefixResearch.acc_length C105PrefixResearch.source_length C105PrefixResearch.fits s m0 hz hb hi ha
    have hXu : run (ReorderedCHead.head C105PrefixResearch.acc C105PrefixResearch.pad C105PrefixResearch.bank C105PrefixResearch.cin C105PrefixResearch.src) m0 s = u := rfl
    rw [hXu] at ready
    have eb (q : Wire) (hq : q ∈ C105Research.domain) : t.basis q = u.basis q := by
      rw [te]; exact C105LowEraseResearch.bit_same _ q (C105Research.domain_away_low q hq)
    have er (r : List Wire) (sub : ∀ q ∈ r, q ∈ C105Research.domain) : regValue r t.basis = regValue r u.basis :=
      regValue_congr _ _ _ (fun q hq => eb q (sub q hq))
    exact ReorderedCacheBits.forward_values 4 7 H (((2 ^ 140 - 48 * H) % 2 ^ 140) / 1024) (976 * H / 1024)
      C105Research.xs C105Research.ys C105Research.cs C105PrefixResearch.cin t
      (by rw [C105Research.raw_lengths.1]; decide) (by rw [C105Research.raw_lengths.2.1]; decide)
      (by rw [C105Research.raw_lengths.2.2]; decide) C105Research.raw_nd
      (fun q hq => (eb q (C105Research.c_in q hq)).trans (ready.1 q hq))
      ((eb _ C105Research.cin_in).trans ready.2.1)
      ((er _ C105Research.x_in).trans ready.2.2.1)
      ((er _ C105Research.y_in).trans ready.2.2.2)
      (fun j hj => by simpa only [show 130 + 10 = 140 by decide] using ReorderedCacheArithmetic.high_add_low 130 (4 + j + 1) H (by omega) hH)
  have forward : run newFC7 (m.take (measurementCount C105Research.F)) s =
      scatterState keepC7 vs (run C105Research.F (m.take (measurementCount C105Research.F)) s) := by
    have h := CacheBetweenFrameResearch.forward (C105Research.head ++ C105LowEraseResearch.clear) C105Research.top
      7 C105Research.xs C105Research.ys C105Research.cs keepC7 C105PrefixResearch.cin
      (by rw [C105Research.raw_lengths.1]; decide) (by rw [C105Research.raw_lengths.2.1]; decide)
      (by rw [C105Research.raw_lengths.2.2]; decide) keepC7_geometry.1
      (fun q hq bad => C105Research.geometry.2.2 q (keepC7_sub q hq) (by clear * - bad; simp only [C105Research.domain, List.mem_cons, List.mem_append] at bad ⊢; tauto))
      (fun q hq => C105Research.rawF_off q (keepC7_sub q hq)) (fun q hq => C105Research.top_off q (keepC7_sub q hq))
      s (m.take (measurementCount C105Research.F))
      (fun q hq => C105Research.prefix_zeroK s _ hz hb hi ha zero q (keepSubK q hq))
    rw [fwdVal] at h; exact h
  have mid := C105Research.middle_erased s m hz hb hi ha after flag
  have cacheEq : run (newFC7 ++ C105Research.M ++ newIC7) m s = run (C105Research.F ++ C105Research.M ++ C105Research.I) m s := by
    apply CacheFromCleanForwardResearch.equivalent C105Research.F newFC7 C105Research.M C105Research.I newIC7 keepC7 vs
      fwdM (fun q hq => C105Research.middle_fresh q (keepC7_sub q hq))
      (fun q hq => C105Research.I_off q (keepC7_sub q hq)) keepC7_geometry.1 s m
      (fun q hq => C105Research.forward_zeroK s _ hz hb hi ha zero q (keepSubK q hq)) forward
    rw [mid]
    let ms := middleState C105Research.oldF C105Research.oldM s m
    let mr := m.drop (measurementCount C105Research.F + measurementCount C105Research.M)
    let t := scatterState keepC7 vs (C105LowEraseResearch.erase ms)
    have comm : run C105Research.preInv mr t = scatterState keepC7 vs (C105LowEraseResearch.erase (run C105Research.preInv mr ms)) := by
      rw [show t = scatterState keepC7 vs (C105LowEraseResearch.erase ms) from rfl,
        run_scatter C105Research.preInv keepC7 vs _ _ (fun q hq => C105Research.preInv_off q (keepC7_sub q hq)),
        C105LowEraseResearch.commute C105Research.preInv mr ms (fun q hq => C105Research.preInv_off q (C105Research.low_hosts q hq))]
    have bits (q : Wire) (hq : q ∈ C105Research.domain) : (run C105Research.preInv mr t).basis q = (run C105Research.preInv mr ms).basis q := by
      rw [comm, scatter_outside keepC7 vs _ q (fun bad => C105Research.geometry.2.2 q (keepC7_sub q bad) hq)]
      exact C105LowEraseResearch.bit_same _ q (C105Research.domain_away_low q hq)
    have regs (r : List Wire) (sub : ∀ q ∈ r, q ∈ C105Research.domain) :
        regValue r (run C105Research.preInv mr t).basis = regValue r (run C105Research.preInv mr ms).basis :=
      regValue_congr _ _ _ (fun q hq => bits q (sub q hq))
    have rr := C105Research.pre_raw_ready H ms mr after
    have saved : keepC7.map t.basis = vs := scatter_saved_map keepC7 vs _ keepC7_geometry.1
      (by simp only [vs, ReorderedCacheBits.values, List.length_map, keepC7_geometry.2.1, List.length_range])
    have same : keepC7.map (run C105Research.preInv mr t).basis = keepC7.map t.basis :=
      List.map_congr_left (fun q hq => run_preserves_outside C105Research.preInv mr t q (C105Research.preInv_off q (keepC7_sub q hq)))
    simp only [newIC7, C105Research.I, C105Research.rawI, ControlledBorrowResearch.run_cat]
    exact ReorderedConsumedSub.frame 7 C105Research.xs C105Research.ys C105Research.cs keepC7 C105PrefixResearch.cin
      (by rw [C105Research.raw_lengths.1]; decide) (by rw [C105Research.raw_lengths.2.1]; decide)
      (by rw [C105Research.raw_lengths.2.2]; decide)
      (by rw [C105Research.raw_lengths.1, C105Research.raw_lengths.2.1])
      (by rw [C105Research.raw_lengths.2.1, C105Research.raw_lengths.2.2])
      C105Research.raw_nd keepC7_geometry.1 keepC7_geometry.2.1 (fun q hq => C105Research.geometry.2.2 q (keepC7_sub q hq))
      (run C105Research.preInv mr t) _ (fun q hq => (bits q (C105Research.c_in q hq)).trans (rr.1 q hq))
      ((bits _ C105Research.cin_in).trans rr.2.1) H (976 * H / 1024)
      ((regs _ C105Research.x_in).trans rr.2.2.1) ((regs _ C105Research.y_in).trans rr.2.2.2) (same.trans saved)
  have eq := ClearContextResearch.append_at (newFC7 ++ C105Research.M ++ newIC7)
    (C105Research.F ++ C105Research.M ++ C105Research.I) (C105LowEraseResearch.clear ++ C105Research.tail) s m
    (by simp only [measurementCount_append, fwdM, invM]) cacheEq
  have shape : (C105Research.F ++ C105Research.M ++ C105Research.I) ++ (C105LowEraseResearch.clear ++ C105Research.tail) =
      C105Research.F ++ C105Research.M ++ (C105Research.I ++ C105LowEraseResearch.clear ++ C105Research.tail) := by
    have g (A B C D E : Program) : (A ++ B ++ C) ++ (D ++ E) = A ++ B ++ (C ++ D ++ E) := by simp only [List.append_assoc]
    exact g _ _ _ _ _
  exact eq.trans ((congrArg (fun P => run P m s) shape).trans (C105Research.plain_loop s m hz hb hi ha after flag))

private theorem coreC7_frame (base : BasisState) (hc : C163Low4Middle.L.PairClean base)
    (hp : base C163Low4Middle.p = false) (hd : base C163Low4Middle.d = false) (O : Nat) (hO : O < SquareReduction.p) :
    Triple (SquareFrame C163Low4Middle.L.core.out base O) coreC7
      (SquareFrame C163Low4Middle.L.core.out base
        (((if base C163Low4Middle.g then C163Low4Facts.Klow - C163Fold.payload C163Low4Middle.L base
           else C163Fold.payload C163Low4Middle.L base) + (SquareReduction.p - 1 - O)) % SquareReduction.p)) := by
  intro s m hf
  have len := C163Low4Middle.lengths; have fit := C163Low4Middle.fits
  have clean := C163Low4Middle.L.squareFrame_clean C163Low4Middle.hn base s.basis O hf hc
  have hz : ∀ u ∈ C163Low4Middle.pad, s.basis u = false := fun u hu => (regValue_zero _ _).mp clean.pad u (List.mem_of_mem_drop (List.mem_of_mem_take hu))
  have hb : ∀ u ∈ C163Low4Middle.bank, s.basis u = false := fun u hu => (regValue_zero _ _).mp clean.pad u (List.mem_of_mem_take hu)
  have ha : regValue C163Low4Middle.ga s.basis = 0 := C163Low4Ghost.ghostAcc_zero C163Low4Middle.L s.basis clean
  have zeroU : ∀ u ∈ C163Low4Middle.hs, s.basis u = false := StairSqLoopC.hs_zero base hc hd O s hf
  have zeroOld : ∀ u ∈ ReorderedCFixed.hosts, s.basis u = false := by
    have qz : s.basis C163Low4Middle.q = false := (regValue_zero _ _).mp clean.work C163Low4Middle.q (by decide)
    have rz : s.basis C163Low4Middle.r = false := (regValue_zero _ _).mp clean.work C163Low4Middle.r (by decide)
    have pz : s.basis C163Low4Middle.p = false := (hf.2 C163Low4Middle.p (by decide)).trans hp
    intro u hu; simp only [ReorderedCFixed.hosts, List.mem_cons] at hu
    rcases hu with rfl | rfl | rfl | hu; exact qz; exact rz; exact pz; exact zeroU u hu
  have offHs : ∀ u ∈ C163Low4Middle.hs, u ∉ wires (ReorderedCPlain.build C163Low4Middle.ga C163Low4Middle.pad C163Low4Middle.bank C163Low4Middle.L.core.cin C163Low4Middle.src) :=
    fun u hu => (ReorderedCFixed.off_plain u (StairSqLoopC.hosts_of_hs u hu)).1
  have goodOld := fun record => C163Low4Middle.good base hc O hO s record hf
  have goodSpecial : WReady C163Low4Middle.ga C163Low4Middle.pad C163Low4Middle.bank C163Low4Middle.L.core.cin C163Low4Middle.src
      (regValue C163Low4Middle.src s.basis)
      (middleState (ReorderedCPlain.build C163Low4Middle.ga C163Low4Middle.pad C163Low4Middle.bank C163Low4Middle.L.core.cin C163Low4Middle.src) C163Low4Middle.specialChecked.out s m) := by
    rw [ReorderedRetape.c_middle_eq C163Low4Middle.ga C163Low4Middle.pad C163Low4Middle.bank C163Low4Middle.L.core.cin C163Low4Middle.src
      C163Low4Middle.specialChecked.out len.1 len.2.2.2 fit s m hz hb clean.cin ha]
    exact goodOld _
  have middleEq := C163Low4Middle.bank_cert.middle_eq C163Low4Middle.hs C163Low4Middle.specialChecked.out C163Low4Middle.bankChecked.out
    (ReorderedCPlain.build C163Low4Middle.ga C163Low4Middle.pad C163Low4Middle.bank C163Low4Middle.L.core.cin C163Low4Middle.src) s m zeroU offHs
  have knownEq := CKKnownMiddleResearch.middle_eq s m hz hb clean.cin ha
  have goodKnown : WReady C163Low4Middle.ga C163Low4Middle.pad C163Low4Middle.bank C163Low4Middle.L.core.cin C163Low4Middle.src
      (regValue C163Low4Middle.src s.basis)
      (middleState (ReorderedCPlain.build C163Low4Middle.ga C163Low4Middle.pad C163Low4Middle.bank C163Low4Middle.L.core.cin C163Low4Middle.src) KnownCMidStaged.body s m) := by
    rw [knownEq, middleEq]; exact goodSpecial
  have buildFrame := ReorderedCPlain.build_triple C163Low4Middle.ga C163Low4Middle.pad C163Low4Middle.bank C163Low4Middle.L.core.cin C163Low4Middle.src
    len.1 len.2.2.2 fit s.basis hz hb clean.cin s
    (m.take (measurementCount (ReorderedCPlain.build C163Low4Middle.ga C163Low4Middle.pad C163Low4Middle.bank C163Low4Middle.L.core.cin C163Low4Middle.src))) ⟨ha, fun _ _ => rfl⟩
  have flag : (run (ReorderedCPlain.build C163Low4Middle.ga C163Low4Middle.pad C163Low4Middle.bank C163Low4Middle.L.core.cin C163Low4Middle.src)
      (m.take (measurementCount (ReorderedCPlain.build C163Low4Middle.ga C163Low4Middle.pad C163Low4Middle.bank C163Low4Middle.L.core.cin C163Low4Middle.src))) s).basis 4762 = false :=
    (buildFrame.2.2 4762 (by simp only [C163Low4Middle.ga, C163Low4Middle.pad, C163Low4Middle.bank, C163Low4Middle.src, C163Low4Middle.L, C163Middle.L, show Baselines.layout.dialogStreamedSquareWide = K0 from rfl, K0_eq]; decide +kernel)).trans clean.modFlag
  have plainNew := core_plainC7 s m hz hb clean.cin ha zeroOld goodKnown flag
  have midEq : run KnownCMidStaged.body (m.drop (measurementCount (ReorderedCPlain.build C163Low4Middle.ga C163Low4Middle.pad C163Low4Middle.bank C163Low4Middle.L.core.cin C163Low4Middle.src)))
      (run (ReorderedCPlain.build C163Low4Middle.ga C163Low4Middle.pad C163Low4Middle.bank C163Low4Middle.L.core.cin C163Low4Middle.src) m s) =
      run C163Low4Middle.bankChecked.out (m.drop (measurementCount (ReorderedCPlain.build C163Low4Middle.ga C163Low4Middle.pad C163Low4Middle.bank C163Low4Middle.L.core.cin C163Low4Middle.src)))
      (run (ReorderedCPlain.build C163Low4Middle.ga C163Low4Middle.pad C163Low4Middle.bank C163Low4Middle.L.core.cin C163Low4Middle.src) m s) := by
    simpa only [middleState, run_take] using knownEq
  have ctxt := ReorderedKnownA.context_eq (ReorderedCPlain.build C163Low4Middle.ga C163Low4Middle.pad C163Low4Middle.bank C163Low4Middle.L.core.cin C163Low4Middle.src)
    C163Low4Middle.bankChecked.out KnownCMidStaged.body (ReorderedCPlain.unbuild C163Low4Middle.ga C163Low4Middle.pad C163Low4Middle.bank C163Low4Middle.L.core.cin C163Low4Middle.src)
    s m CKKnownMiddleResearch.measurements midEq
  have middleReplace := C163Low4Middle.bank_cert.surround_eq C163Low4Middle.hs C163Low4Middle.specialChecked.out C163Low4Middle.bankChecked.out
    (ReorderedCPlain.build C163Low4Middle.ga C163Low4Middle.pad C163Low4Middle.bank C163Low4Middle.L.core.cin C163Low4Middle.src)
    (ReorderedCPlain.unbuild C163Low4Middle.ga C163Low4Middle.pad C163Low4Middle.bank C163Low4Middle.L.core.cin C163Low4Middle.src) s m zeroU offHs
  have plainEq := ReorderedRetape.c_loop_eq C163Low4Middle.ga C163Low4Middle.pad C163Low4Middle.bank C163Low4Middle.L.core.cin C163Low4Middle.src C163Low4Middle.specialChecked.out
    len.1 len.2.2.2 fit s m hz hb clean.cin ha goodOld
  let record := ReorderedRetape.tape (measurementCount (C163NarrowAcc.build8 C163Low4Middle.ga C163Low4Middle.pad C163Low4Middle.bank C163Low4Middle.L.core.cin C163Low4Middle.src))
    (measurementCount (ReorderedCPlain.build C163Low4Middle.ga C163Low4Middle.pad C163Low4Middle.bank C163Low4Middle.L.core.cin C163Low4Middle.src)) m
  have oldFrame := C163Low4Middle.frame base hc hp hd O hO s record hf
  rw [C163Low4Middle.eq_plain base hc hp hd O hO s record hf] at oldFrame
  exact ReorderedCFixed.transport _ s _ _ (plainNew.trans (ctxt.trans (middleReplace.trans plainEq))) oldFrame

private theorem keepC7_cached_wires : wires rawFC7 ⊆ C105Research.domain.toFinset ∪ keepC7.toFinset :=
  (ReorderedSupport.cached 7 C105Research.xs C105Research.ys C105Research.cs keepC7 C105PrefixResearch.cin
    (by rw [C105Research.raw_lengths.1]; decide) (by rw [C105Research.raw_lengths.2.1]; decide)
    (by rw [C105Research.raw_lengths.2.2]; decide)
    (by rw [C105Research.raw_lengths.1, C105Research.raw_lengths.2.1])
    (by rw [C105Research.raw_lengths.2.1, C105Research.raw_lengths.2.2])).1

private theorem keepC7_consumed_wires :
    wires (ReorderedConsumedSub.consumed 7 C105Research.xs C105Research.ys C105Research.cs keepC7 C105PrefixResearch.cin) ⊆
      C105Research.domain.toFinset ∪ keepC7.toFinset :=
  ReorderedSupport.consumed 7 C105Research.xs C105Research.ys C105Research.cs keepC7 C105PrefixResearch.cin
    (by rw [C105Research.raw_lengths.1]; decide) (by rw [C105Research.raw_lengths.2.1]; decide)
    (by rw [C105Research.raw_lengths.2.2]; decide)
    (by rw [C105Research.raw_lengths.1, C105Research.raw_lengths.2.1])
    (by rw [C105Research.raw_lengths.2.1, C105Research.raw_lengths.2.2])

theorem loopPCC7_off (h : Wire) (hh : h ∈ ReorderedCFixed.hosts) (hk : h ∉ keepC7) : h ∉ wires loopPCC7 := by
  have hA : h ∈ C105Research.hosts := List.mem_append.mpr (Or.inl hh)
  have hb : h ∉ wires (ReorderedCPlain.build C105PrefixResearch.acc C105PrefixResearch.pad
      C105PrefixResearch.bank C105PrefixResearch.cin C105PrefixResearch.src) := (ReorderedCFixed.off_plain h hh).1
  rw [C105Research.plain_split] at hb
  simp only [wires_append, Finset.mem_union, not_or] at hb
  have ht : h ∉ wires (ReorderedCPlain.unbuild C105PrefixResearch.acc C105PrefixResearch.pad
      C105PrefixResearch.bank C105PrefixResearch.cin C105PrefixResearch.src) := (ReorderedCFixed.off_plain h hh).2
  rw [C105Research.unbuild_split] at ht
  simp only [wires_append, Finset.mem_union, not_or] at ht
  have clearOff : h ∉ wires C105LowEraseResearch.clear := by
    rw [StairSqLoopC.clear_wires]; intro bad
    exact C105Research.old_away h hh ((by decide : ([4243, 4505, 4244, 4506, 4245, 4507] : List Wire) ⊆ C105Research.ports) (List.mem_toFinset.mp bad))
  have out : h ∉ C105Research.domain.toFinset ∪ keepC7.toFinset := by
    simp only [Finset.mem_union, List.mem_toFinset, not_or]; exact ⟨C105Research.geometry.2.2 h hA, hk⟩
  simp only [loopPCC7, restC7, newIC7, wires_append, Finset.mem_union, not_or, and_assoc]
  exact ⟨fun bad => hb.1 (SignCHeadSupport.support bad), clearOff, fun bad => out (keepC7_cached_wires bad),
    C105Research.top_off h hA, C105Research.middle_fresh h hA, C105Research.preInv_off h hA,
    fun bad => out (keepC7_consumed_wires bad), clearOff, ht.2⟩

theorem loopPCC7_support : wires loopPCC7 ⊆ C105Research.S := by
  have hh : wires SignCHead.head ⊆ C105Research.S := by
    apply Finset.Subset.trans ?_ C105Research.old_prefix_support
    rw [C105Research.oldPrefix, wires_append]
    exact Finset.subset_union_left
  have ks : C105Research.domain.toFinset ∪ keepC7.toFinset ⊆ C105Research.S := by
    intro q hq; apply C105Research.raw_domain_in
    simp only [Finset.mem_union, List.mem_toFinset] at hq ⊢
    rcases hq with h | h; exact Or.inl h; exact Or.inr (keepC7_sub q h)
  simp only [loopPCC7, restC7, newIC7, wires_append, Finset.union_subset_iff]
  exact ⟨hh,
    ⟨⟨⟨⟨⟨⟨C105Research.clear_support, keepC7_cached_wires.trans ks⟩, C105Research.endpoint_support.1⟩,
      C105Research.middle_support⟩, ⟨C105Research.endpoint_support.2.1, keepC7_consumed_wires.trans ks⟩⟩,
      C105Research.clear_support⟩, C105Research.endpoint_support.2.2⟩⟩

theorem loopPCC7_physical : GatePhysical loopPCC7 := by
  have f := ReorderedPhysical.cached 7 C105Research.xs C105Research.ys C105Research.cs keepC7 C105PrefixResearch.cin
    (by rw [C105Research.raw_lengths.1]; decide) (by rw [C105Research.raw_lengths.2.1]; decide)
    (by rw [C105Research.raw_lengths.2.2]; decide)
    C105Research.raw_nd (fun q hq bad => C105Research.geometry.2.2 q (keepC7_sub q hq) (C105Research.c_in q bad))
  have n := notRegister_physical C105Research.ys
  simp only [loopPCC7, restC7, newIC7, ReorderedConsumedSub.consumed, gatePhysical_append]
  exact ⟨SignCHeadResources.physical,
    ⟨⟨⟨⟨⟨⟨C105LowEraseResearch.physical, f.1⟩, C105Research.endpoint_physical.1⟩,
      CKAliasesResearch.physical⟩, ⟨C105Research.endpoint_physical.2.1, ⟨⟨n, f.2⟩, n⟩⟩⟩,
      C105LowEraseResearch.physical⟩, C105Research.endpoint_physical.2.2⟩⟩

theorem loopC24_pairs_free : ∀ ab ∈ loopPairsC24, ab.2 ∉ wires loopPCC7 := by
  intro ab hab
  have hm := loopPairsC24_geom.2.2.2 ab.2 (List.mem_map.mpr ⟨ab, hab, rfl⟩)
  exact loopPCC7_off ab.2 hm.2.1 hm.2.2.1

theorem loopC24_support : wires loopC24 ⊆ C105Research.S := by
  intro q hq
  have sub := hostRename_support loopPairsC24 loopPCC7 loopPairsC24_geom.1 loopC24_pairs_free hq
  rcases Finset.mem_union.mp sub with h | h
  · exact loopPCC7_support (Finset.mem_sdiff.mp h).1
  · have hm := (loopPairsC24_geom.2.2.2 q (List.mem_toFinset.mp h)).2.1
    exact C105Research.raw_domain_in (Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_append.mpr (Or.inl hm))))

theorem loopC24_avoids_hs : ∀ q ∈ hs, q ∉ wires loopC24 := by
  intro q hq
  have h := hostRename_avoids loopPairsC24 loopPCC7 loopPairsC24_geom.1 loopC24_pairs_free
  rw [loopPairsC24_geom.2.1] at h; exact h q (List.mem_append_left _ hq)

theorem loopC24_avoids_workTC : ∀ q ∈ workTC, q ∉ wires loopC24 := by
  intro q hq bad
  have sub := hostRename_support loopPairsC24 loopPCC7 loopPairsC24_geom.1 loopC24_pairs_free bad
  rcases Finset.mem_union.mp sub with h | h
  · have hm : ∀ x ∈ workTC, x ∈ ReorderedCFixed.hosts := by rw [workTC_lit, hostsCFix_fast]; decide +kernel
    exact loopPCC7_off q (hm q hq) (keepC7_geometry.2.2.2.1 q hq) (Finset.mem_sdiff.mp h).1
  · exact (loopPairsC24_geom.2.2.2 q (List.mem_toFinset.mp h)).2.2.2.1 hq

theorem loopC24_avoids_H20C : ∀ q ∈ H20_C, q ∉ wires loopC24 := by
  intro q hq bad
  rcases List.mem_append.mp hq with hwD | hp4
  · have sub := hostRename_support loopPairsC24 loopPCC7 loopPairsC24_geom.1 loopC24_pairs_free bad
    rcases Finset.mem_union.mp sub with h | h
    · have hm : ∀ x ∈ H20_C_work15 ++ [5655], x ∈ ReorderedCFixed.hosts ∧ x ∈ evictC20 := by
        rw [hostsCFix_fast]; decide +kernel
      exact loopPCC7_off q (hm q hwD).1 (keepC7_geometry.2.2.2.2.1 q (hm q hwD).2) (Finset.mem_sdiff.mp h).1
    · exact (loopPairsC24_geom.2.2.2 q (List.mem_toFinset.mp h)).2.2.2.2 hq
  · have h := hostRename_avoids loopPairsC24 loopPCC7 loopPairsC24_geom.1 loopC24_pairs_free
    rw [loopPairsC24_geom.2.1] at h
    exact h q (List.mem_append_right _ hp4) bad

theorem loopC24_counts :
    toffoliCount loopC24 = toffoliCount C105SignResearch.loop + 101 ∧
    measurementCount loopC24 = measurementCount C105SignResearch.loop := by
  have hr := hostRename_counts loopPairsC24 loopPCC7
  have rel : toffoliCount loopPCC7 + 7 = toffoliCount StairSqLoopC.loopNC ∧
      measurementCount loopPCC7 = measurementCount StairSqLoopC.loopNC := by
    have cb := ReorderedGenericCache.count_balance 7 C105Research.xs C105Research.ys C105Research.cs keepC7 C105PrefixResearch.cin
      (by rw [C105Research.raw_lengths.1]; decide) (by rw [C105Research.raw_lengths.2.1]; decide) (by rw [C105Research.raw_lengths.2.2]; decide)
    rw [loopPCC7, restC7, rawFC7, newIC7, StairSqLoopC.loopNC, StairSqLoopC.suffixNC,
      C105Research.I, C105Research.rawI, C105Research.rawF, ReorderedConsumedSub.consumed, ReorderedConsumedSub.plain]
    simp only [toffoliCount_append, measurementCount_append]
    exact ⟨by omega, by omega⟩
  have nc := StairSqLoopC.loopNC_counts
  rw [loopC24, hr.1, hr.2]
  exact ⟨by omega, by omega⟩

theorem loopC24_slots : Challenge.gateSlots loopC24 = Challenge.gateSlots C105SignResearch.loop + 297 := by
  have hr := hostRename_slots loopPairsC24 loopPCC7
  have rel : Challenge.gateSlots loopPCC7 + 21 = Challenge.gateSlots StairSqLoopC.loopNC := by
    have sc := ReorderedSlots.cache 7 C105Research.xs C105Research.ys C105Research.cs keepC7 C105PrefixResearch.cin
      (by rw [C105Research.raw_lengths.1]; decide) (by rw [C105Research.raw_lengths.2.1]; decide)
      (by rw [C105Research.raw_lengths.2.2]; decide) keepC7_geometry.2.1
    rw [loopPCC7, restC7, rawFC7, newIC7, StairSqLoopC.loopNC, StairSqLoopC.suffixNC,
      C105Research.I, C105Research.rawI, C105Research.rawF, ReorderedConsumedSub.consumed, ReorderedConsumedSub.plain]
    simp only [Challenge.gateSlots_append]
    omega
  have nc := StairSqLoopC.loopNC_slots
  rw [loopC24, hr]
  omega

theorem loopC24_frame : C105SignResearch.DirectLoopFrame loopC24 := by
  have pcFrame : C105SignResearch.DirectLoopFrame loopPCC7 := by
    intro base hc hp hd O hO s m hf
    have clean := C163Low4Middle.L.squareFrame_clean C163Low4Middle.hn base s.basis O hf hc
    have hz : ∀ u ∈ C163Low4Middle.pad, s.basis u = false := fun u hu => (regValue_zero _ _).mp clean.pad u (List.mem_of_mem_drop (List.mem_of_mem_take hu))
    have hb : ∀ u ∈ C163Low4Middle.bank, s.basis u = false := fun u hu => (regValue_zero _ _).mp clean.pad u (List.mem_of_mem_take hu)
    have ha : regValue C163Low4Middle.ga s.basis = 0 := C163Low4Ghost.ghostAcc_zero C163Low4Middle.L s.basis clean
    have hhead : ∀ a b : List Bool, run SignCHead.head a s = run (ReorderedCHead.head C163Low4Middle.ga C163Low4Middle.pad C163Low4Middle.bank C163Low4Middle.L.core.cin C163Low4Middle.src) b s :=
      fun a b => ReorderedFrameUnique.program_eq C163Low4Middle.ga s.basis 0 ((2 ^ 140 - 48 * regValue C163Low4Middle.src s.basis) % 2 ^ 140) _ _
        (SignCHead.frame s.basis hz hb clean.cin)
        (ReorderedCHead.head_triple C163Low4Middle.ga C163Low4Middle.pad C163Low4Middle.bank C163Low4Middle.L.core.cin C163Low4Middle.src C163Low4Middle.lengths.1 C163Low4Middle.lengths.2.2.2.le C163Low4Middle.fits s.basis hz hb clean.cin)
        s a b ⟨ha, fun _ _ => rfl⟩
    have eq := SignRetape.replace SignCHead.head (ReorderedCHead.head C163Low4Middle.ga C163Low4Middle.pad C163Low4Middle.bank C163Low4Middle.L.core.cin C163Low4Middle.src) restC7 s m hhead
    have hheadEq : C105Research.head = ReorderedCHead.head C163Low4Middle.ga C163Low4Middle.pad C163Low4Middle.bank C163Low4Middle.L.core.cin C163Low4Middle.src := rfl
    have hcoreEq : coreC7 = ReorderedCHead.head C163Low4Middle.ga C163Low4Middle.pad C163Low4Middle.bank C163Low4Middle.L.core.cin C163Low4Middle.src ++ restC7 := by
      rw [coreC7, newFC7, restC7, hheadEq]
      have g (A B C D E F G H : Program) : (((A ++ B ++ C ++ D) ++ E ++ F) ++ (G ++ H)) = A ++ (B ++ C ++ D ++ E ++ F ++ G ++ H) := by simp only [List.append_assoc]
      exact g _ _ _ _ _ _ _ _
    have eq' : run loopPCC7 m s = run coreC7 (SignRetape.tape SignCHead.head (ReorderedCHead.head C163Low4Middle.ga C163Low4Middle.pad C163Low4Middle.bank C163Low4Middle.L.core.cin C163Low4Middle.src) m) s := by
      rw [loopPCC7, hcoreEq]; exact eq
    exact ReorderedCFixed.transport _ s _ _ eq' (coreC7_frame base hc hp hd O hO s _ hf)
  intro base hc hp hd O hO s m hf
  have r := pcFrame base hc hp hd O hO s m hf
  have hEq : run loopC24 m s = run loopPCC7 m s := by
    apply hostRename_run_eq loopPairsC24 loopPCC7 s m
    · intro ab hab
      have hg := loopPairsC24_geom.2.2.1 ab.1 (List.mem_map.mpr ⟨ab, hab, rfl⟩)
      exact (hf.2 ab.1 hg.2).trans ((regValue_zero _ _).mp hc.pad ab.1 hg.1)
    · intro ab hab
      exact StairSqLoopC.hs_zero base hc hd O s hf ab.2 (loopPairsC24_geom.2.2.2 ab.2 (List.mem_map.mpr ⟨ab, hab, rfl⟩)).1
    · intro ab hab
      have hg := loopPairsC24_geom.2.2.1 ab.1 (List.mem_map.mpr ⟨ab, hab, rfl⟩)
      exact (r.2.2 ab.1 hg.2).trans ((regValue_zero _ _).mp hc.pad ab.1 hg.1)
    · exact loopC24_pairs_free
  rw [hEq]; exact r

theorem bodyC24_wires_plain : wires bodyC24 ⊆ wires bodyC24Plain ∪ (K0.core.pad.take 49).toFinset := by
  have sp := directFold_rename_support foldPairsC24 (negRot K0) (negRot_count K0) foldPairsC24_geom.1 (fun ab hab => (foldPairsC24_geom.2.2.2.1 ab hab).2.2.1)
  rw [foldPairsC24_geom.2.2.1] at sp
  intro q hq
  simp only [bodyC24, wires_append, Finset.mem_union] at hq
  rcases hq with (b | b) | b
  · rcases Finset.mem_union.mp (sp b) with h | h
    · exact Finset.mem_union_left _ (by simp only [bodyC24Plain, C105SignResearch.directBody, C105SignResearch.directRawBody, C163Low4Body.directBodyProgram, wires_append, Finset.mem_union]; left; left; exact (Finset.mem_sdiff.mp h).1)
    · exact Finset.mem_union_right _ h
  · exact Finset.mem_union_left _ (by simp only [bodyC24Plain, C105SignResearch.directBody, C105SignResearch.directRawBody, C163Low4Body.directBodyProgram, wires_append, Finset.mem_union]; left; right; exact b)
  · exact Finset.mem_union_left _ (by simp only [bodyC24Plain, C105SignResearch.directBody, wires_append, Finset.mem_union]; right; exact b)

theorem bodyC24_ok : BodyCOK bodyC24 := by
  have s0 : wires bodyC24Plain ⊆ insert D0 (G0 :: K0.wires).toFinset := by
    have h := C105SignResearch.direct_body_coarse_S loopC24 loopC24_support
    rw [lc_eq_K0] at h
    exact h
  refine ⟨?_, ?_⟩
  · intro q hq; rcases Finset.mem_union.mp (bodyC24_wires_plain hq) with h | h
    · exact s0 h
    · exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_cons_of_mem _ (foldPairsC24_geom.2.2.2.2 q (by rw [foldPairsC24_geom.2.2.1]; exact List.mem_toFinset.mp h)).2.2.1))
  · intro base M hP hc hg hd O hO s m hf
    have rawRef := C105SignResearch.direct_body_frame loopC24 loopC24_frame base M hP hc hg hd O hO s m hf
    have views := accC_views K0 hwK base M hP
    have hv : K0.MeasuredFoldView base (negRot K0) := views (.inl (negRot K0)) (by simp [accCMix])
    have mc : measurementCount dFC24 = measurementCount (directFoldQTq K0 (negRot K0)) := (hostRename_counts foldPairsC24 (directFoldQTq K0 (negRot K0))).2
    have eq1 : run dFC24 m s = run (directFoldQTq K0 (negRot K0)) m s :=
      directFold_rename_run foldPairsC24 (negRot K0) (negRot_count K0) (negRot_length K0 hwK) rfl rfl
        (fun ab hab => ⟨(foldPairsC24_geom.2.2.2.1 ab hab).1, (foldPairsC24_geom.2.2.2.1 ab hab).2.1⟩)
        (fun ab hab => ⟨(foldPairsC24_geom.2.2.2.1 ab hab).2.2.1, (foldPairsC24_geom.2.2.2.1 ab hab).2.2.2.1⟩)
        base hv hc O hO s m hf
    have bodyEq : run bodyC24 m s = run bodyC24Plain m s := by
      simp only [bodyC24, bodyC24Plain, C105SignResearch.directBody, C105SignResearch.directRawBody, C163Low4Body.directBodyProgram, lc_eq_K0,
        ControlledBorrowResearch.run_cat, measurementCount_append, mc]
      rw [eq1]
    rw [bodyEq]; exact rawRef

theorem bodyC24_avoids_workTC : ∀ q ∈ workTC, q ∉ wires bodyC24 := by
  intro q hq bad
  have hn := (List.nodup_cons.mp controlND).2
  have a1 := hostRename_avoids foldPairsC24 (directFoldQTq K0 (negRot K0)) foldPairsC24_geom.1
    (fun ab hab => directFoldQ_free K0 hn (negRot K0) (negRot_count K0) ab.2 (by simp [directFree, (foldPairsC24_geom.2.2.2.1 ab hab).2.2.1]))
  rw [foldPairsC24_geom.2.1] at a1
  simp only [bodyC24, wires_append, Finset.mem_union] at bad
  rcases bad with (b | b) | b
  · exact a1 q (List.mem_append_left _ hq) b
  · exact loopC24_avoids_workTC q hq b
  · exact (by rw [workTC_lit, K0_eq]; decide +kernel : ∀ x ∈ workTC, x ≠ K0.core.cin) q hq (Finset.mem_singleton.mp (padding_wires 7 K0.core.cin b))

theorem bodyC24_avoids_H20C : ∀ q ∈ H20_C, q ∉ wires bodyC24 := by
  intro q hq bad
  have hn := (List.nodup_cons.mp controlND).2
  have a1 := hostRename_avoids foldPairsC24 (directFoldQTq K0 (negRot K0)) foldPairsC24_geom.1
    (fun ab hab => directFoldQ_free K0 hn (negRot K0) (negRot_count K0) ab.2 (by simp [directFree, (foldPairsC24_geom.2.2.2.1 ab hab).2.2.1]))
  rw [foldPairsC24_geom.2.1] at a1
  have sp1 := directFold_rename_support foldPairsC24 (negRot K0) (negRot_count K0) foldPairsC24_geom.1 (fun ab hab => (foldPairsC24_geom.2.2.2.1 ab hab).2.2.1)
  have dF_in_K0 : wires (directFoldQTq K0 (negRot K0)) ⊆ K0.wires.toFinset := by
    intro x hx
    have h1 := List.count_pos_iff.mpr (List.mem_toFinset.mp (directFoldQ_supportTq K0 (negRot K0) hx))
    have h2 := negRot_count K0 x
    simp only [directWires, List.count_append, List.count_cons, List.count_nil] at h1
    exact List.mem_toFinset.mpr (List.count_pos_iff.mp (by
      simp only [CuccaroStreamedSquareWideLayout.wires, CuccaroStreamedSquareLayout.wires,
        List.count_append, List.count_cons, List.count_nil]; omega))
  have hpad4_in : ∀ x ∈ H20_C_pad4, x ∈ K0.foldPad := by rw [K0_eq]; decide +kernel
  simp only [bodyC24, wires_append, Finset.mem_union] at bad
  rcases bad with (b | b) | b
  · rcases List.mem_append.mp hq with hwD | hp4
    · rcases List.mem_append.mp hwD with hw15 | hD
      · exact a1 q (List.mem_append_right _ hw15) b
      · have hqD : q = D0 := by rw [D0_eq]; exact List.mem_singleton.mp hD
        subst hqD
        rcases Finset.mem_union.mp (sp1 b) with h | h
        · exact (B3CarryPort.pool1540_facts L0 hw0 hn0).1 (List.mem_cons_of_mem _ (List.mem_toFinset.mp (dF_in_K0 (Finset.mem_sdiff.mp h).1)))
        · exact (foldPairsC24_geom.2.2.2.2 D0 (List.mem_toFinset.mp h)).2.1 hq
    · rcases Finset.mem_union.mp (sp1 b) with h | h
      · exact directFoldQ_holes K0 hn (negRot K0) (negRot_count K0) H20_C_pad4 hpad4_in q hp4 (Finset.mem_sdiff.mp h).1
      · exact (foldPairsC24_geom.2.2.2.2 q (List.mem_toFinset.mp h)).2.1 hq
  · exact loopC24_avoids_H20C q hq b
  · exact (by rw [K0_eq]; decide +kernel : ∀ x ∈ H20_C, x ≠ K0.core.cin) q hq (Finset.mem_singleton.mp (padding_wires 7 K0.core.cin b))

theorem bodyC24_avoids_hs : ∀ q ∈ hs, q ∉ wires bodyC24 := by
  intro q hq bad
  rcases Finset.mem_union.mp (bodyC24_wires_plain bad) with h | h
  · exact C105SignResearch.direct_body_holes loopC24 hs (fun x hx => (StairSqLoopC.holes_geometry44.2.1 x hx).1) loopC24_avoids_hs q hq h
  · exact (foldPairsC24_geom.2.2.2.2 q (by rw [foldPairsC24_geom.2.2.1]; exact List.mem_toFinset.mp h)).1 hq

private theorem e0_dis_bodyC24 : ∀ q ∈ E0, q ∉ wires bodyC24 := fun q hq hw => by
  rcases Finset.mem_insert.mp (bodyC24_ok.support hw) with rfl | h
  · exact hext.away _ hq (List.mem_cons_of_mem _ (by
      have hD : D0 ∉ E0 := by rw [D0_eq, E0_eq]; decide +kernel
      exact absurd hq hD))
  · exact hext.away q hq (List.mem_toFinset.mp h)

theorem bodyC24_physical : GatePhysical bodyC24 := by
  have p0 := C105SignResearch.direct_body_physical loopC24 (hostRename_physical _ _ loopPCC7_physical)
  simp only [C105SignResearch.directBody, C105SignResearch.directRawBody, C163Low4Body.directBodyProgram, gatePhysical_append] at p0
  simp only [bodyC24, dFC24, gatePhysical_append]
  exact ⟨⟨hostRename_physical _ _ p0.1.1, p0.1.2⟩, p0.2⟩

theorem bodyC24_counts :
    toffoliCount bodyC24 = toffoliCount C105SignResearch.body + 101 ∧
    measurementCount bodyC24 = measurementCount C105SignResearch.body := by
  have c0 := C105SignResearch.direct_body_counts loopC24
  have cl := loopC24_counts
  have r1 := hostRename_counts foldPairsC24 (directFoldQTq K0 (negRot K0))
  have eqT : toffoliCount bodyC24 = toffoliCount (C105SignResearch.directBody loopC24) := by
    simp only [bodyC24, dFC24, C105SignResearch.directBody, C105SignResearch.directRawBody, C163Low4Body.directBodyProgram, lc_eq_K0,
      toffoliCount_append, r1.1]
  have eqM : measurementCount bodyC24 = measurementCount (C105SignResearch.directBody loopC24) := by
    simp only [bodyC24, dFC24, C105SignResearch.directBody, C105SignResearch.directRawBody, C163Low4Body.directBodyProgram, lc_eq_K0,
      measurementCount_append, r1.2]
  rw [eqT, eqM]
  exact ⟨by omega, by omega⟩

theorem bodyC24_slots : Challenge.gateSlots bodyC24 + 215 = Challenge.gateSlots C105SignResearch.body := by
  have s0 := C105SignResearch.direct_body_slots loopC24
  have sl := loopC24_slots
  have r1 := hostRename_slots foldPairsC24 (directFoldQTq K0 (negRot K0))
  have eqS : Challenge.gateSlots bodyC24 = Challenge.gateSlots (C105SignResearch.directBody loopC24) := by
    simp only [bodyC24, dFC24, C105SignResearch.directBody, C105SignResearch.directRawBody, C163Low4Body.directBodyProgram, lc_eq_K0,
      Challenge.gateSlots_append, r1]
  rw [eqS]
  omega

/-! ### `midC24` (`keepBits = 128`, `parkHostsC1`, `extraSwapC4`), `brC24`, `brCo24`, and `brCo24_swapped` -/

def parkHostsC1 : List Wire := (ParkCopyS.hostsS E0).take 1
def freedParkC4 : List Wire := (ParkCopyS.hostsS E0).drop 1
def extraSwapC4Pairs : List (Wire × Wire) := H4_C_pad4.zip freedParkC4
def extraSwapC4 : Equiv.Perm Wire := swapPerm extraSwapC4Pairs

private theorem parkHostsC1_length : parkHostsC1.length = 1 := by simp [parkHostsC1, ParkCopyS.hostsS, ParkCopyS.hostIdxS]
private theorem parkHostsC1_sub : parkHostsC1.Sublist (ParkCopyS.hostsS E0) := List.take_sublist 1 _

/-- Middle split-parked Branch C with `keepBits = 128` (`+4 T / 0 M`), borrowing the 4 freed `cfgC24_zeros` `E0` wires
    `freedParkC4 = E0[132, 197, 232, 299]` to avoid `H4_C_pad4 = [4884..4887]`. -/
def midC24 : Program :=
  copyRegister (some G0) cfgC24.src cfgC24.bank ++
  cfgC24.make ++
  eraseMask G0 (cfgC24.src.take 128) (cfgC24.bank.take 128) ++
  ParkCopy.dummies parkHostsC1 ++
  ParkCopy.move (cfgC24.bank.drop 128) parkHostsC1 ++
  renameProgram extraSwapC4 (renameProgram (LowZero18Square.foldPerm K0 E0) (R2SqEp760.bodySwap K0 E0 bodyC24)) ++
  CachedSquareCopy.copy G0 (LowZero18Square.cacheWire K0 cfgC24.dst) (cfgC24.src.take 128) (cfgC24.bank.take 128) ++
  ParkCopy.move parkHostsC1 (cfgC24.bank.drop 128) ++
  cfgC24.clear ++
  eraseMask G0 cfgC24.src cfgC24.bank

def brC24 : Program :=
  OwnDiagAll12Square.gPrep K0 ++ midC24 ++ OwnDiagAll12Square.gClear K0

def brCo24 : Program :=
  SquareOdd.gPrepO ++ midC24 ++ SquareOdd.gClearO

/-- `midC24` executes identically to `withSplitPark cfgC24 128 parkHostsC1 bodyC24` from any clean post-`gPrepO` state. -/
private theorem midC24_eq_splitPark (u : State) (m : List Bool)
    (hO : regValue K0.core.out u.basis < SquareReduction.p)
    (hprod0 : regValue K0.core.product u.basis = 0)
    (hclean : K0.PairClean u.basis)
    (hext0 : regValue E0 u.basis = 0)
    (hd0 : u.basis D0 = false) :
    run midC24 m u = run (withSplitPark cfgC24 128 parkHostsC1 bodyC24) m u := by
  have g := cfgC24_geom
  have v := cfgC24_valid
  let pA := copyRegister (some G0) cfgC24.src cfgC24.bank
  let pM := cfgC24.make
  let pE1 := eraseMask G0 (cfgC24.src.take 128) (cfgC24.bank.take 128)
  let pD := ParkCopy.dummies parkHostsC1
  let pMI := ParkCopy.move (cfgC24.bank.drop 128) parkHostsC1
  let pB := renameProgram (LowZero18Square.foldPerm K0 E0) (R2SqEp760.bodySwap K0 E0 bodyC24)
  let pB' := renameProgram extraSwapC4 pB
  let pre5 := pA ++ pM ++ pE1 ++ pD ++ pMI
  let post4 := CachedSquareCopy.copy G0 (LowZero18Square.cacheWire K0 cfgC24.dst) (cfgC24.src.take 128) (cfgC24.bank.take 128) ++
    ParkCopy.move parkHostsC1 (cfgC24.bank.drop 128) ++ cfgC24.clear ++ eraseMask G0 cfgC24.src cfgC24.bank
  have hbr : midC24 = (pre5 ++ pB') ++ post4 := by simp only [midC24, pre5, post4, pA, pM, pE1, pD, pMI, pB', pB, List.append_assoc]
  have hsp : withSplitPark cfgC24 128 parkHostsC1 bodyC24 = (pre5 ++ pB) ++ post4 := by
    simp only [withSplitPark, pre5, post4, pA, pM, pE1, pD, pMI, pB, List.append_assoc]
  have hmcB : measurementCount pB' = measurementCount pB := (renameProgram_counts extraSwapC4 pB).2
  rw [hbr, hsp]
  apply run_mid_congr pre5 pB' pB post4 m u hmcB
  set rPre := m.take (measurementCount pre5 + measurementCount pB)
  set mPre := rPre.take (measurementCount pre5)
  set mB := rPre.drop (measurementCount pre5)
  obtain ⟨r4, mMI, eMI⟩ := kseq (pA ++ pM ++ pE1 ++ pD) pMI mPre u
  obtain ⟨r3, mD, eD⟩ := kseq (pA ++ pM ++ pE1) pD r4 u
  obtain ⟨r2, mE1, eE1⟩ := kseq (pA ++ pM) pE1 r3 u
  obtain ⟨mA, mM, eM⟩ := kseq pA pM r2 u
  have hpreRun : run pre5 mPre u = run pMI mMI (run pD mD (run pE1 mE1 (run pM mM (run pA mA u)))) := by
    change run (pA ++ pM ++ pE1 ++ pD ++ pMI) mPre u = _; rw [eMI, eD, eE1, eM]
  have hE0_all : ∀ q ∈ E0, u.basis q = false := (regValue_zero _ _).mp hext0
  have hWork_all : ∀ q ∈ K0.core.work, u.basis q = false := (regValue_zero _ _).mp hclean.work
  have hPad_all : ∀ q ∈ K0.foldPad, u.basis q = false := (regValue_zero _ _).mp hclean.pad
  have hSc0 : regValue cfgC24.cleanScratch u.basis = 0 :=
    (regValue_zero _ _).mpr (fun q hq => (g.2.2.2.2.2.2.2.2.2.2.1 q hq).1.elim (hPad_all q) (hWork_all q))
  have hLive0 : regValue cfgC24.liveT u.basis = 0 :=
    (regValue_zero _ _).mpr (fun q hq => (g.2.2.2.2.2.2.2.2.2.1 q hq).1.elim (hE0_all q)
      (fun hw => hWork_all q (g.2.2.2.2.2.2.2.2.1 q hw)))
  have hndSB : (cfgC24.src ++ cfgC24.bank).Nodup := (List.nodup_cons.mp g.2.2.2.2.2.2.1).2
  have hG0B : ∀ x ∈ some G0, x ∉ cfgC24.bank := fun x hx => by cases Option.some.inj hx; exact g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  have hBank0 : regValue cfgC24.bank u.basis = 0 :=
    (regValue_zero _ _).mpr (fun q hq => hWork_all q (List.mem_of_mem_take (List.mem_of_mem_take hq)))
  have stA := copyRegister_correct (some G0) cfgC24.src cfgC24.bank (by rw [g.2.1, v.bankLen]) hndSB hG0B u mA
  generalize hsA : run pA mA u = sA at stA hpreRun ⊢
  let M := if u.basis G0 then regValue cfgC24.src u.basis else 0
  have sA_bank : regValue cfgC24.bank sA.basis = M := by
    have h := stA.2.2; rw [hBank0, Nat.zero_xor] at h; simpa [M] using h
  have sA_dst0 : regValue cfgC24.dst sA.basis = 0 :=
    (regValue_congr _ _ u.basis (fun q hq => stA.2.1 q (g.2.2.2.2.2.2.2.2.2.2.2.1 q hq).1)).trans hprod0
  have sA_live0 : regValue cfgC24.liveT sA.basis = 0 :=
    (regValue_congr _ _ u.basis (fun q hq => stA.2.1 q (g.2.2.2.2.2.2.2.2.2.1 q hq).2.1)).trans hLive0
  have sA_sc0 : regValue cfgC24.cleanScratch sA.basis = 0 :=
    (regValue_congr _ _ u.basis (fun q hq => stA.2.1 q (g.2.2.2.2.2.2.2.2.2.2.1 q hq).2.1)).trans hSc0
  have sA_cin0 : sA.basis K0.core.cin = false :=
    (stA.2.1 _ (by simp only [cfgC24_fast, SplitCfg.bank_fast, K0_eq]; decide +kernel)).trans hclean.cin
  have stM := cfg_make_correct cfgC24 v sA mM sA_dst0 sA_live0 sA_sc0 sA_cin0
  have hZeros5 := cfgC24_zeros sA mM sA_dst0 sA_live0 sA_sc0 sA_cin0
    (fun hm => absurd hm g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
    (fun q hq => (stA.2.1 q (g.2.2.2.2.2.2.2.1 q hq)).trans (hE0_all q hq))
  generalize hsM : run pM mM sA = sM at stM hZeros5 hpreRun ⊢
  have hndMask : (G0 :: cfgC24.src.take 128 ++ cfgC24.bank.take 128).Nodup :=
    list_nodup_of_count_le g.2.2.2.2.2.2.1 (fun q => by
      have a := (List.take_sublist 128 cfgC24.src).count_le q
      have b := (List.take_sublist 128 cfgC24.bank).count_le q
      simp only [List.count_cons, List.count_append]; omega)
  have hTakeA : regValue (cfgC24.bank.take 128) sA.basis =
      if u.basis G0 = true then regValue (cfgC24.src.take 128) u.basis else 0 := by
    have eA := regValue_append (cfgC24.bank.take 128) (cfgC24.bank.drop 128) sA.basis
    rw [List.take_append_drop, sA_bank] at eA
    have eS := regValue_append (cfgC24.src.take 128) (cfgC24.src.drop 128) u.basis
    rw [List.take_append_drop] at eS
    have hlenT : (cfgC24.bank.take 128).length = 128 := by rw [List.length_take, v.bankLen]; decide
    have hlenS : (cfgC24.src.take 128).length = 128 := by rw [List.length_take, g.2.1]; decide
    have hltA : regValue (cfgC24.bank.take 128) sA.basis < 2 ^ 128 := by simpa [hlenT] using regValue_lt _ sA.basis
    have hltS : regValue (cfgC24.src.take 128) u.basis < 2 ^ 128 := by simpa [hlenS] using regValue_lt _ u.basis
    cases hg : u.basis G0
    · simp only [M, hg, Bool.false_eq_true, if_false] at eA ⊢; omega
    · simp only [M, hg, if_true] at eA ⊢; rw [hlenT] at eA; rw [hlenS] at eS
      have m1 : regValue (cfgC24.bank.take 128) sA.basis = regValue cfgC24.src u.basis % 2 ^ 128 := by
        rw [eA, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hltA]
      have m2 : regValue (cfgC24.src.take 128) u.basis = regValue cfgC24.src u.basis % 2 ^ 128 := by
        rw [eS, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hltS]
      exact m1.trans m2.symm
  have hSrcDisBank : ∀ q ∈ cfgC24.src, q ∉ cfgC24.bank := fun q hq hb => (List.nodup_append.mp hndSB).2.2 q hq q hb rfl
  have stE1 := eraseMask_correct G0 (cfgC24.src.take 128) (cfgC24.bank.take 128)
    (by simp [g.2.1, v.bankLen]) hndMask sM mE1 (by
      have e1 : regValue (cfgC24.bank.take 128) sM.basis = regValue (cfgC24.bank.take 128) sA.basis :=
        regValue_congr _ _ _ (fun q hq => stM.2.2.2.2.2.2 q
          (fun h => (g.2.2.2.2.2.2.2.2.2.2.2.1 q h).1 (List.mem_of_mem_take hq))
          (fun h => (g.2.2.2.2.2.2.2.2.2.1 q h).2.1 (List.mem_of_mem_take hq)))
      have e2 : sM.basis G0 = u.basis G0 :=
        (stM.2.2.2.2.2.2 _ g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.1).trans
          (stA.2.1 _ g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1)
      have e3 : regValue (cfgC24.src.take 128) sM.basis = regValue (cfgC24.src.take 128) u.basis :=
        regValue_congr _ _ _ (fun q hq =>
          (stM.2.2.2.2.2.2 q (fun h => (g.2.2.2.2.2.2.2.2.2.2.2.1 q h).2.1 (List.mem_of_mem_take hq))
            (fun h => (g.2.2.2.2.2.2.2.2.2.1 q h).2.2.1 (List.mem_of_mem_take hq))).trans
            (stA.2.1 q (hSrcDisBank _ (List.mem_of_mem_take hq))))
      rw [e1, e2, e3]; exact hTakeA)
  generalize hsE1 : run pE1 mE1 sM = sE1 at stE1 hpreRun ⊢
  have sE1_park1 : ∀ h ∈ parkHostsC1, sE1.basis h = false := fun h hh =>
    (stE1.2.1 h (fun hb => (g.2.2.2.2.1 h (parkHostsC1_sub.subset hh)).1 (List.mem_of_mem_take hb))).trans
      (hZeros5.1 h (parkHostsC1_sub.subset hh))
  have stD : run pD mD sE1 = sE1 := ParkCopy.dummies_run parkHostsC1 sE1 mD sE1_park1
  rw [stD] at hpreRun
  have hndMP : (cfgC24.bank.drop 128 ++ parkHostsC1).Nodup :=
    List.nodup_append.mpr ⟨((List.nodup_append.mp hndSB).2.1).sublist (List.drop_sublist _ _),
      g.2.2.1.sublist parkHostsC1_sub,
      fun q hq r hr heq => (g.2.2.2.2.1 r (parkHostsC1_sub.subset hr)).1 (heq ▸ List.mem_of_mem_drop hq)⟩
  have stMI := ParkCopy.move_correct (cfgC24.bank.drop 128) parkHostsC1 (by rw [List.length_drop, v.bankLen, parkHostsC1_length]; decide)
    hndMP sE1 mMI ((regValue_zero _ _).mpr sE1_park1)
  generalize hsMI : run pMI mMI sE1 = sMI at stMI hpreRun ⊢
  rw [hpreRun]
  have hBankZero_MI : regValue cfgC24.bank sMI.basis = 0 := by
    rw [← List.take_append_drop 128 cfgC24.bank, regValue_append]
    have h1 : regValue (cfgC24.bank.take 128) sMI.basis = 0 := by
      rw [regValue_congr _ _ sE1.basis (fun q hq => by
        have hnD : q ∉ cfgC24.bank.drop 128 := by
          have hnd := (List.nodup_append.mp hndSB).2.1
          rw [← List.take_append_drop 128 cfgC24.bank] at hnd
          exact fun hd => (List.nodup_append.mp hnd).2.2 q hq q hd rfl
        exact stMI.2.1 q hnD (fun hp => (g.2.2.2.2.1 q (parkHostsC1_sub.subset hp)).1 (List.mem_of_mem_take hq)))]
      exact stE1.2.2
    rw [h1, stMI.2.2.2]; simp
  have sMI_eq_u (q : Wire) (hd : q ∉ cfgC24.dst) (hl : q ∉ cfgC24.liveT) (hp : q ∉ parkHostsC1) :
      sMI.basis q = u.basis q := by
    by_cases hb : q ∈ cfgC24.bank
    · exact ((regValue_zero _ _).mp hBankZero_MI q hb).trans ((regValue_zero _ _).mp hBank0 q hb).symm
    · exact (stMI.2.1 q (fun h => hb (List.mem_of_mem_drop h)) hp).trans
        ((stE1.2.1 q (fun h => hb (List.mem_of_mem_take h))).trans
          ((stM.2.2.2.2.2.2 q hd hl).trans (stA.2.1 q hb)))
  have sMI_eq_sM_dst (q : Wire) (hd : q ∈ cfgC24.dst) : sMI.basis q = sM.basis q := by
    have hnb : q ∉ cfgC24.bank := fun hb => (g.2.2.2.2.2.2.2.2.2.2.2.1 q hd).1 hb
    have hnp : q ∉ parkHostsC1 := fun hp => (g.2.2.2.2.1 q (parkHostsC1_sub.subset hp)).2.2.1 hd
    exact (stMI.2.1 q (fun h => hnb (List.mem_of_mem_drop h)) hnp).trans
      (stE1.2.1 q (fun h => hnb (List.mem_of_mem_take h)))
  have hExGeom : ∀ p ∈ extraSwapC4Pairs,
      (p.1 ∈ K0.foldPad ∧ p.1 ∉ cfgC24.dst ∧ p.1 ∉ cfgC24.liveT ∧ p.1 ∉ parkHostsC1 ∧ p.1 ∉ K0.core.out) ∧
      (p.2 ∈ freedParkC4 ∧ p.2 ∈ ParkCopyS.hostsS E0 ∧ p.2 ∈ E0 ∧ p.2 ∉ cfgC24.bank ∧ p.2 ∉ parkHostsC1 ∧
       p.2 ≠ 5093 ∧ p.2 ≠ 5478 ∧ p.2 ∉ K0.core.out) := by
    simp only [extraSwapC4Pairs, freedParkC4, parkHostsC1, cfgC24_fast,
      SplitCfg.bank_fast, SplitCfg.liveT_fast, K0_eq, E0_eq]; decide +kernel
  have hInEx : ∀ p ∈ extraSwapC4Pairs, sMI.basis p.1 = false ∧ sMI.basis p.2 = false := by
    intro p hp
    have hg := hExGeom p hp
    refine ⟨(sMI_eq_u p.1 hg.1.2.1 hg.1.2.2.1 hg.1.2.2.2.1).trans (hPad_all p.1 hg.1.1), ?_⟩
    exact (stMI.2.1 p.2 (fun h => hg.2.2.2.2.1 (List.mem_of_mem_drop h)) hg.2.2.2.2.2.1).trans
      ((stE1.2.1 p.2 (fun h => hg.2.2.2.2.1 (List.mem_of_mem_take h))).trans (hZeros5.1 p.2 hg.2.2.1))
  let ref : State := { phase := sMI.phase, basis := fun q => if q ∈ cfgC24.dst then sM.basis q else u.basis q }
  have sM_dst : regValue cfgC24.dst sM.basis = M ^ 2 := by rw [stM.2.1, sA_bank]
  have ref_dst : regValue cfgC24.dst ref.basis = M ^ 2 := by
    rw [regValue_congr cfgC24.dst ref.basis sM.basis (fun q hq => by simp [ref, hq]), sM_dst]
  have haux : ∀ q ∈ K0.foldPad ++ K0.core.work ++ [K0.core.productHigh, K0.core.outHigh, K0.core.workHigh,
        K0.core.cin, K0.core.normFlag, K0.core.modFlag, D0, G0], q ∉ cfgC24.dst :=
    StairSquareBChecks.LT48B.disj_of_maskL _ _ (by rw [cfgC24_fast, K0_eq, D0_eq, G0_eq]; decide +kernel)
  have ref_keep (q : Wire) (hq : q ∉ cfgC24.dst) : ref.basis q = u.basis q := by simp [ref, hq]
  have ref_pc : K0.PairClean ref.basis := ⟨
    (regValue_congr _ _ _ (fun q hq => ref_keep q (haux q (by simp [hq])))).trans hclean.pad,
    (regValue_congr _ _ _ (fun q hq => ref_keep q (haux q (by simp [hq])))).trans hclean.work,
    (ref_keep _ (haux _ (by simp))).trans hclean.productHigh,
    (ref_keep _ (haux _ (by simp))).trans hclean.outHigh,
    (ref_keep _ (haux _ (by simp))).trans hclean.workHigh,
    (ref_keep _ (haux _ (by simp))).trans hclean.cin,
    (ref_keep _ (haux _ (by simp))).trans hclean.normFlag,
    (ref_keep _ (haux _ (by simp))).trans hclean.modFlag⟩
  have ref_G : ref.basis G0 = u.basis G0 := ref_keep G0 (haux _ (by simp))
  have ref_out : regValue K0.core.out ref.basis = regValue K0.core.out u.basis :=
    regValue_congr _ _ _ (fun q hq => ref_keep q (fun hd => (g.2.2.2.2.2.2.2.2.2.2.2.1 q hd).2.2 hq))
  have cb := bodyC24_ok.frame ref.basis M ref_dst ref_pc (fun hg => by rw [ref_G] at hg; simp [M, hg])
    ((ref_keep _ (haux _ (by simp))).trans hd0) (regValue K0.core.out u.basis) hO ref mB ⟨ref_out, fun _ _ => rfl⟩
  have body_dis_live : ∀ q ∈ wires bodyC24, q ∉ cfgC24.liveT := fun q hq hl =>
    (g.2.2.2.2.2.2.2.2.2.1 q hl).1.elim (fun h => e0_dis_bodyC24 q h hq) (fun h => bodyC24_avoids_workTC q h hq)
  have body_dis_park : ∀ q ∈ wires bodyC24, q ∉ parkHostsC1 := fun q hq hp =>
    (g.2.2.2.1 q (parkHostsC1_sub.subset hp)).elim (fun h => e0_dis_bodyC24 q h hq)
      (fun h => absurd (parkHostsC1_sub.subset hp) (h ▸ g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2))
  have locB := ECDSAAdd.run_measured_locality bodyC24 (wires bodyC24) (Finset.Subset.refl _) sMI ref mB rfl
    (fun q hq => by
      by_cases hd : q ∈ cfgC24.dst
      · simp [ref, hd]; exact sMI_eq_sM_dst q hd
      · simp [ref, hd]; exact sMI_eq_u q hd (body_dis_live q hq) (body_dis_park q hq))
  have runBody_keep (q : Wire) (ho : q ∉ K0.core.out) : (run bodyC24 mB sMI).basis q = sMI.basis q := by
    by_cases hw : q ∈ wires bodyC24
    · rw [locB.2 q hw, cb.2.2 q ho]
      by_cases hd : q ∈ cfgC24.dst
      · simp [ref, hd]; exact (sMI_eq_sM_dst q hd).symm
      · simp [ref, hd]; exact (sMI_eq_u q hd (body_dis_live q hw) (body_dis_park q hw)).symm
    · exact run_preserves_outside bodyC24 mB sMI q hw
  have hSwC : (4834 : Wire) ∈ K0.foldPad ∧ (4875 : Wire) ∈ K0.foldPad ∧
      (4834 : Wire) ∉ K0.core.out ∧ (5093 : Wire) ∉ K0.core.out ∧
      (4875 : Wire) ∉ K0.core.out ∧ (5478 : Wire) ∉ K0.core.out ∧
      (4834 : Wire) ∉ cfgC24.dst ∧ (4834 : Wire) ∉ cfgC24.liveT ∧ (4834 : Wire) ∉ parkHostsC1 ∧
      (4875 : Wire) ∉ cfgC24.dst ∧ (4875 : Wire) ∉ cfgC24.liveT ∧ (4875 : Wire) ∉ parkHostsC1 ∧
      (5093 : Wire) ∉ cfgC24.bank ∧ (5093 : Wire) ∉ parkHostsC1 ∧
      (5478 : Wire) ∉ cfgC24.bank ∧ (5478 : Wire) ∉ parkHostsC1 := by
    simp only [cfgC24_fast, SplitCfg.bank_fast, SplitCfg.liveT_fast, parkHostsC1, K0_eq, E0_eq]; decide +kernel
  have sMI_4834 : sMI.basis 4834 = false := (sMI_eq_u 4834 hSwC.2.2.2.2.2.2.1 hSwC.2.2.2.2.2.2.2.1 hSwC.2.2.2.2.2.2.2.2.1).trans (hPad_all 4834 hSwC.1)
  have sMI_4875 : sMI.basis 4875 = false := (sMI_eq_u 4875 hSwC.2.2.2.2.2.2.2.2.2.1 hSwC.2.2.2.2.2.2.2.2.2.2.1 hSwC.2.2.2.2.2.2.2.2.2.2.2.1).trans (hPad_all 4875 hSwC.2.1)
  have sMI_5093 : sMI.basis 5093 = false :=
    ((stMI.2.1 5093 (fun h => hSwC.2.2.2.2.2.2.2.2.2.2.2.2.1 (List.mem_of_mem_drop h)) hSwC.2.2.2.2.2.2.2.2.2.2.2.2.2.1).trans
      (stE1.2.1 5093 (fun h => hSwC.2.2.2.2.2.2.2.2.2.2.2.2.1 (List.mem_of_mem_take h)))).trans hZeros5.2.1
  have sMI_5478 : sMI.basis 5478 = false :=
    ((stMI.2.1 5478 (fun h => hSwC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (List.mem_of_mem_drop h)) hSwC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2).trans
      (stE1.2.1 5478 (fun h => hSwC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (List.mem_of_mem_take h)))).trans hZeros5.2.2
  have eqSq : run (R2SqEp760.bodySwap K0 E0 bodyC24) mB sMI = run bodyC24 mB sMI := by
    rw [R2SqEp760.bodySwap, sqSwap_eq_swap]
    exact swap_run_eq 4875 5478 bodyC24 sMI mB (sMI_4875.trans sMI_5478.symm)
      ((runBody_keep 4875 hSwC.2.2.2.2.1).trans (sMI_4875.trans (sMI_5478.symm.trans (runBody_keep 5478 hSwC.2.2.2.2.2.1).symm)))
  have eqPB : run pB mB sMI = run bodyC24 mB sMI := by
    change run (renameProgram (LowZero18Square.foldPerm K0 E0) (R2SqEp760.bodySwap K0 E0 bodyC24)) mB sMI = _
    rw [foldPerm_eq_swap]
    refine (swap_run_eq 4834 5093 (R2SqEp760.bodySwap K0 E0 bodyC24) sMI mB
      (sMI_4834.trans sMI_5093.symm) ?_).trans eqSq
    rw [eqSq, runBody_keep 4834 hSwC.2.2.1, runBody_keep 5093 hSwC.2.2.2.1, sMI_4834, sMI_5093]
  have hOutEx : ∀ p ∈ extraSwapC4Pairs, (run pB mB sMI).basis p.1 = false ∧ (run pB mB sMI).basis p.2 = false := by
    intro p hp
    have hg := hExGeom p hp
    have hi := hInEx p hp
    rw [eqPB]
    exact ⟨(runBody_keep p.1 hg.1.2.2.2.2).trans hi.1, (runBody_keep p.2 hg.2.2.2.2.2.2.2.2).trans hi.2⟩
  exact swapPerm_run extraSwapC4Pairs pB sMI mB hInEx hOutEx

theorem brCo24_frame (t : State) (m : List Bool) (pre : BranchPre t) :
    (run brCo24 m t).phase = t.phase ∧
    regValue K0.core.out (run brCo24 m t).basis =
      C163Low4Offsets.resCFlow (t.basis G0)
        ((if t.basis G0 then regValue SquareOdd.srcA t.basis + regValue K0.core.sum t.basis else 0) ^ 2)
        (regValue K0.core.out t.basis) ∧
    ∀ q, q ∉ K0.core.out → (run brCo24 m t).basis q = t.basis q := by
  have g := cfgC24_geom
  have nd := (List.nodup_cons.mp controlND).2
  have dis := K0.measured_sum_disjoint nd
  have ctrlAway : G0 ∉ K0.core.sum := by
    intro bad
    have h := List.nodup_iff_count.mp controlND G0
    have pos := List.count_pos_iff.mpr bad
    have sumBound := K0.measured_sum_count G0
    simp only [CuccaroStreamedSquareWideLayout.wires, CuccaroStreamedSquareLayout.wires, List.count_append, List.count_cons,
      List.count_nil, beq_self_eq_true, if_true] at h sumBound
    omega
  set A := regValue SquareOdd.srcA t.basis
  set B := regValue K0.core.sum t.basis
  set O := regValue K0.core.out t.basis
  have hLowLt : A < 2 ^ 128 := by
    have h := regValue_lt SquareOdd.srcA t.basis
    rwa [SquareOdd.srcA_len] at h
  have hSumEq : B = regValue K0.core.high t.basis := by
    simp [B, CuccaroStreamedSquareLayout.sum, regValue_append, regValue, pre.sum0]
  have hHiLt : regValue K0.core.high t.basis < 2 ^ 128 := by
    simpa [K0.core.high_length hwK.core] using regValue_lt K0.core.high t.basis
  have hSumBd : A + B < 2 ^ 129 := by rw [hSumEq]; omega
  obtain ⟨r1, mC, eC⟩ := kseq (SquareOdd.gPrepO ++ midC24) SquareOdd.gClearO m t
  obtain ⟨mP, mM, eM⟩ := kseq SquareOdd.gPrepO midC24 r1 t
  have hbrC : run brCo24 m t = run SquareOdd.gClearO mC (run midC24 mM (run SquareOdd.gPrepO mP t)) := by
    change run ((SquareOdd.gPrepO ++ midC24) ++ SquareOdd.gClearO) m t = _
    rw [eC, eM]
  have hprep := SquareOdd.gPrepO_frame t.basis A B rfl hSumBd
    (PairClean.corePad K0 t.basis pre.clean) pre.clean.cin pre.clean.work t mP ⟨rfl, fun _ _ => rfl⟩
  generalize hu : run SquareOdd.gPrepO mP t = u at hbrC hprep ⊢
  have u_prod0 : regValue K0.core.product u.basis = 0 :=
    (regValue_congr _ _ _ (fun q hq => hprep.2.2 q (fun bad => List.disjoint_left.mp dis.1 bad hq))).trans pre.prod0
  have u_out : regValue K0.core.out u.basis = O :=
    regValue_congr _ _ _ (fun q hq => hprep.2.2 q (fun bad => List.disjoint_left.mp dis.2 bad hq))
  have u_ctrl : u.basis G0 = t.basis G0 := hprep.2.2 G0 ctrlAway
  have u_clean : K0.PairClean u.basis := by
    have keep (q : Wire) (hq : q ∈ K0.foldPad ++ K0.core.work ++ [K0.core.productHigh, K0.core.outHigh,
        K0.core.workHigh, K0.core.cin, K0.core.normFlag, K0.core.modFlag]) : u.basis q = t.basis q :=
      hprep.2.2 q (K0.measured_sum_aux_away nd q hq)
    exact ⟨(regValue_congr _ _ _ (fun q hq => keep q (by simp [hq]))).trans pre.clean.pad,
      (regValue_congr _ _ _ (fun q hq => keep q (by simp [hq]))).trans pre.clean.work,
      (keep _ (by simp)).trans pre.clean.productHigh, (keep _ (by simp)).trans pre.clean.outHigh,
      (keep _ (by simp)).trans pre.clean.workHigh, (keep _ (by simp)).trans pre.clean.cin,
      (keep _ (by simp)).trans pre.clean.normFlag, (keep _ (by simp)).trans pre.clean.modFlag⟩
  have u_ext0 : regValue E0 u.basis = 0 :=
    (regValue_congr _ _ _ (fun q hq => hprep.2.2 q (fun bad => hext.away q hq (OwnDiagAll12Square.sum_in K0 G0 q bad)))).trans pre.ext0
  have u_d0 : u.basis D0 = false :=
    (hprep.2.2 D0 (fun bad => (B3CarryPort.pool1540_facts L0 hw0 hn0).1 (OwnDiagAll12Square.sum_in K0 G0 D0 bad))).trans pre.d0
  let M := if t.basis G0 then A + B else 0
  let V := C163Low4Offsets.resCFlow (t.basis G0) (M ^ 2) O
  have hM_eq : (if u.basis G0 = true then regValue cfgC24.src u.basis else 0) = M := by
    change (if u.basis G0 = true then regValue K0.core.sum u.basis else 0) = M
    rw [u_ctrl, hprep.2.1]
  have hmidEq : run midC24 mM u = run (withSplitPark cfgC24 128 parkHostsC1 bodyC24) mM u :=
    midC24_eq_splitPark u mM (by rw [u_out]; exact pre.outLt) u_prod0 u_clean u_ext0 u_d0
  have used := withSplitPark_correct cfgC24 cfgC24_valid 128 parkHostsC1 bodyC24 V
    (by simp [parkHostsC1_length, cfgC24]) (by decide) g.2.1 (g.2.2.1.sublist parkHostsC1_sub)
    (fun h hh => g.2.2.2.1 h (parkHostsC1_sub.subset hh))
    (fun h hh => (g.2.2.2.2.1 h (parkHostsC1_sub.subset hh)).1) (fun h hh => (g.2.2.2.2.1 h (parkHostsC1_sub.subset hh)).2.1)
    (fun h hh => (g.2.2.2.2.1 h (parkHostsC1_sub.subset hh)).2.2.1) (fun h hh => (g.2.2.2.2.1 h (parkHostsC1_sub.subset hh)).2.2.2.1)
    (fun hh => g.2.2.2.2.2.1 (parkHostsC1_sub.subset hh)) (fun h hh => (g.2.2.2.2.1 h (parkHostsC1_sub.subset hh)).2.2.2.2) g.2.2.2.2.2.2.1 g.2.2.2.2.2.2.2.1
    (fun q hq => Or.inl (g.2.2.2.2.2.2.2.2.1 q hq)) e0_dis_bodyC24 bodyC24_avoids_workTC
    (fun hm => absurd (parkHostsC1_sub.subset hm) g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
    (fun q hq => (g.2.2.2.2.2.2.2.2.2.1 q hq).1) (fun q hq => (g.2.2.2.2.2.2.2.2.2.1 q hq).2.1)
    (fun q hq => (g.2.2.2.2.2.2.2.2.2.1 q hq).2.2.1) (fun q hq => (g.2.2.2.2.2.2.2.2.2.1 q hq).2.2.2)
    (fun q hq => (g.2.2.2.2.2.2.2.2.2.2.1 q hq).1) (fun q hq => (g.2.2.2.2.2.2.2.2.2.2.1 q hq).2.1)
    (fun q hq => (g.2.2.2.2.2.2.2.2.2.2.1 q hq).2.2.1) (fun q hq => (g.2.2.2.2.2.2.2.2.2.2.1 q hq).2.2.2.1)
    (fun q hq hp => (g.2.2.2.2.2.2.2.2.2.2.1 q hq).2.2.2.2 (parkHostsC1_sub.subset hp))
    (fun q hq => (g.2.2.2.2.2.2.2.2.2.2.2.1 q hq).1) (fun q hq => (g.2.2.2.2.2.2.2.2.2.2.2.1 q hq).2.1)
    (fun q hq => (g.2.2.2.2.2.2.2.2.2.2.2.1 q hq).2.2) g.2.2.2.2.2.2.2.2.2.2.2.2.1 g.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (fun s0 m0 hd0 hT0 hSc0 hi0 heu0 he0 =>
      let h5 := cfgC24_zeros s0 m0 hd0 hT0 hSc0 hi0 (fun hm => absurd hm g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2) he0
      ⟨fun h hh => h5.1 h (parkHostsC1_sub.subset hh), h5.2.1, h5.2.2⟩)
    u mM u_clean u_prod0 u_ext0 u_d0
    (fun hm => absurd (parkHostsC1_sub.subset hm) g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
    (fun t' m' hdst hkeep => by
      have haux : ∀ q ∈ K0.foldPad ++ K0.core.work ++ [K0.core.productHigh, K0.core.outHigh, K0.core.workHigh,
            K0.core.cin, K0.core.normFlag, K0.core.modFlag, D0, G0], q ∉ cfgC24.dst :=
        StairSquareBChecks.LT48B.disj_of_maskL _ _ (by rw [cfgC24_fast, K0_eq, D0_eq, G0_eq]; decide +kernel)
      have hpc : K0.PairClean t'.basis := ⟨
        (regValue_congr _ _ _ (fun q hq => hkeep q (haux q (by simp [hq])))).trans u_clean.pad,
        (regValue_congr _ _ _ (fun q hq => hkeep q (haux q (by simp [hq])))).trans u_clean.work,
        (hkeep _ (haux _ (by simp))).trans u_clean.productHigh,
        (hkeep _ (haux _ (by simp))).trans u_clean.outHigh,
        (hkeep _ (haux _ (by simp))).trans u_clean.workHigh,
        (hkeep _ (haux _ (by simp))).trans u_clean.cin,
        (hkeep _ (haux _ (by simp))).trans u_clean.normFlag,
        (hkeep _ (haux _ (by simp))).trans u_clean.modFlag⟩
      have hG : t'.basis G0 = t.basis G0 := (hkeep G0 (haux _ (by simp))).trans u_ctrl
      have hout : regValue K0.core.out t'.basis = O :=
        (regValue_congr _ _ _ (fun q hq => hkeep q (fun hd => (g.2.2.2.2.2.2.2.2.2.2.2.1 q hd).2.2 hq))).trans u_out
      have hdstM : regValue K0.core.product t'.basis = M ^ 2 := by rw [← hM_eq]; exact hdst
      have hfr := bodyC24_ok.frame t'.basis M hdstM hpc (fun hg => by rw [hG] at hg; simp [M, hg])
        ((hkeep _ (haux _ (by simp))).trans u_d0) O pre.outLt t' m' ⟨hout, fun _ _ => rfl⟩
      rw [hG] at hfr
      exact ⟨hfr.1, hfr.2.1, hfr.2.2⟩)
  rw [← hmidEq] at used
  generalize hv : run midC24 mM u = v at hbrC used ⊢
  let restoreBase : BasisState := fun q => if q ∈ K0.core.out then v.basis q else t.basis q
  have lowRestore : regValue SquareOdd.srcA restoreBase = A :=
    regValue_congr _ _ _ (fun q hq => by simp [restoreBase, SquareOdd.srcA_out q hq])
  have padRestore : regValue K0.core.pad restoreBase = 0 :=
    (regValue_congr _ _ _ (fun q hq => by
      have away := (K0.pairAuxAway nd q (by simp [CuccaroStreamedSquareWideLayout.foldPad, hq])).2
      simp [restoreBase, away])).trans (PairClean.corePad K0 t.basis pre.clean)
  have cinRestore : restoreBase K0.core.cin = false := by
    have away := (K0.pairAuxAway nd K0.core.cin (by simp)).2
    simp [restoreBase, away, pre.clean.cin]
  have workRestore : regValue K0.core.work restoreBase = 0 :=
    (regValue_congr _ _ _ (fun q hq => by
      have away := (K0.pairAuxAway nd q (by simp [hq])).2
      simp [restoreBase, away])).trans pre.clean.work
  have clearPre : SquareFrame K0.core.sum restoreBase (A + B) v.basis := by
    refine ⟨(regValue_congr _ _ _ (fun q hq => used.2.2 q (List.disjoint_left.mp dis.2 hq))).trans hprep.2.1, ?_⟩
    intro q hq
    by_cases outSite : q ∈ K0.core.out
    · simp [restoreBase, outSite]
    · simp only [restoreBase, if_neg outSite]
      exact (used.2.2 q outSite).trans (hprep.2.2 q hq)
  have cleared := SquareOdd.gClearO_frame restoreBase A B lowRestore hSumBd padRestore cinRestore workRestore v mC clearPre
  generalize hout : run SquareOdd.gClearO mC v = out at hbrC cleared ⊢
  have hNew : out.phase = t.phase ∧ regValue K0.core.out out.basis = V ∧ ∀ q, q ∉ K0.core.out → out.basis q = t.basis q := by
    refine ⟨cleared.1.trans (used.1.trans hprep.1), ?_, ?_⟩
    · exact (regValue_congr _ _ _ (fun q hq => by
        have same := cleared.2.2 q (fun bad => List.disjoint_left.mp dis.2 bad hq)
        simpa [restoreBase, hq] using same)).trans used.2.1
    · intro q hq
      by_cases sumSite : q ∈ K0.core.sum
      · exact (regValue_eq_iff K0.core.sum out.basis t.basis).mp cleared.2.1 q sumSite
      · have same := cleared.2.2 q sumSite
        simpa [restoreBase, hq] using same
  rw [hbrC]
  exact ⟨hNew.1, hNew.2.1, hNew.2.2⟩

theorem brC24_counts :
    toffoliCount brC24 + 341 = toffoliCount (recBrC C105SignResearch.body) ∧
    measurementCount brC24 + 270 = measurementCount (recBrC C105SignResearch.body) := by
  have hk0 := cfg_counts_S cfgC24 cfgC24_valid rfl K0.core.sum K0.core.product
    (K0.core.sum_length hwK.core) hwK.core.product
  have hdC := cfgC24_clear_delta
  have hk0' := cfg_counts_S cfgC cfgC_valid rfl K0.core.sum K0.core.product
    (K0.core.sum_length hwK.core) hwK.core.product
  have hdC' := cfgC_clear_delta
  have hk : toffoliCount cfgC24.make + toffoliCount cfgC24.clear =
        toffoliCount cfgC.make + toffoliCount cfgC.clear ∧
      measurementCount cfgC24.make + measurementCount cfgC24.clear =
        measurementCount cfgC.make + measurementCount cfgC.clear :=
    ⟨by omega, by omega⟩
  have hb := bodyC24_counts
  have hb' := bodyC_counts
  have hbrC := PDSplitLeafSquare.brC_counts
  have hbl : K0.core.sum.length = 129 := K0.core.sum_length hwK.core
  have hbk : (K0.inputBank.take 129).length = 129 := by simp [(K0.measured_bank_widths hwK).1]
  have hhsLen : (ParkCopyS.hostsS E0).length = 5 := by simp [ParkCopyS.hostsS, ParkCopyS.hostIdxS]
  have hc124t := CachedSquareCopy.counts_nonempty G0 (LowZero18Square.cacheWire K0 K0.core.product)
    (K0.core.sum.take 124) ((K0.inputBank.take 129).take 124) (by simp [hbl]) (by simp [hbk])
  have hc124m := CachedSquareCopy.measurements G0 (LowZero18Square.cacheWire K0 K0.core.product)
    (K0.core.sum.take 124) ((K0.inputBank.take 129).take 124)
  have hc128t := CachedSquareCopy.counts_nonempty G0 (LowZero18Square.cacheWire K0 K0.core.product)
    (K0.core.sum.take 128) ((K0.inputBank.take 129).take 128) (by simp [hbl]) (by simp [hbk])
  have hc128m := CachedSquareCopy.measurements G0 (LowZero18Square.cacheWire K0 K0.core.product)
    (K0.core.sum.take 128) ((K0.inputBank.take 129).take 128)
  have cr124 := copyRegister_counts (some G0) (K0.core.sum.take 124) ((K0.inputBank.take 129).take 124) (by simp [hbl, hbk])
  have cr128 := copyRegister_counts (some G0) (K0.core.sum.take 128) ((K0.inputBank.take 129).take 128) (by simp [hbl, hbk])
  have em124 := eraseMask_counts G0 (K0.core.sum.take 124) ((K0.inputBank.take 129).take 124) (by simp [hbl, hbk])
  have em128 := eraseMask_counts G0 (K0.core.sum.take 128) ((K0.inputBank.take 129).take 128) (by simp [hbl, hbk])
  have dm5 := ParkCopy.dummies_counts (ParkCopyS.hostsS E0)
  have dm1 := ParkCopy.dummies_counts parkHostsC1
  have mv5 := move_counts ((K0.inputBank.take 129).drop 124) (ParkCopyS.hostsS E0) (by simp [hbk, hhsLen])
  have mv5b := move_counts (ParkCopyS.hostsS E0) ((K0.inputBank.take 129).drop 124) (by simp [hbk, hhsLen])
  have mv1 := move_counts ((K0.inputBank.take 129).drop 128) parkHostsC1 (by simp [hbk, parkHostsC1_length])
  have mv1b := move_counts parkHostsC1 ((K0.inputBank.take 129).drop 128) (by simp [hbk, parkHostsC1_length])
  simp only [Option.isSome_some, ite_true, List.length_take, hbl, hbk, hhsLen, parkHostsC1_length] at cr124 cr128 em124 em128 dm5 dm1
  have hdiff : toffoliCount brC24 = toffoliCount PDSplitLeafSquare.brC + 24 ∧
      measurementCount brC24 = measurementCount PDSplitLeafSquare.brC := by
    simp only [brC24, midC24, PDSplitLeafSquare.brC, withSplitPark, R2SqEp760.bodySwap,
      SplitCfg.bank, cfgC24, cfgC, hbl, toffoliCount_append, measurementCount_append,
      renameProgram_counts] at hk ⊢
    exact ⟨by clear * - hk hb hb' hc124t hc128t cr124 cr128 em124 em128 dm5 dm1 mv5 mv5b mv1 mv1b; omega,
      by clear * - hk hb hb' hc124m hc128m cr124 cr128 em124 em128 dm5 dm1 mv5 mv5b mv1 mv1b; omega⟩
  exact ⟨by omega, by omega⟩

theorem brCo24_counts_eq :
    toffoliCount brCo24 = toffoliCount brC24 ∧
    measurementCount brCo24 = measurementCount brC24 ∧
    Challenge.gateSlots brCo24 = Challenge.gateSlots brC24 := by
  rw [brCo24, brC24]
  refine ⟨?_, ?_, ?_⟩
  · simp only [toffoliCount_append, SquareOdd.gPrep_counts.1, SquareOdd.gClear_counts.1]
  · simp only [measurementCount_append, SquareOdd.gPrep_counts.2.1, SquareOdd.gClear_counts.2.1]
  · simp only [Challenge.gateSlots_append, SquareOdd.gPrep_counts.2.2, SquareOdd.gClear_counts.2.2]

theorem brC24_slots_le :
    Challenge.gateSlots brC24 ≤ Challenge.gateSlots (recBrC C105SignResearch.body) + 1830000 := by
  have hk := cfg_slots_bound cfgC24 cfgC24_valid
  have hb := bodyC24_slots
  have hbl : K0.core.sum.length = 129 := K0.core.sum_length hwK.core
  have hbk : (K0.inputBank.take 129).length = 129 := by simp [(K0.measured_bank_widths hwK).1]
  have hhsLen : (ParkCopyS.hostsS E0).length = 5 := by simp [ParkCopyS.hostsS, ParkCopyS.hostIdxS]
  have hs124 := InnerLinearCopy.cached_slots_eq G0 (LowZero18Square.cacheWire K0 K0.core.product)
    (K0.core.sum.take 124) ((K0.inputBank.take 129).take 124)
  have hs128 := InnerLinearCopy.cached_slots_eq G0 (LowZero18Square.cacheWire K0 K0.core.product)
    (K0.core.sum.take 128) ((K0.inputBank.take 129).take 128)
  have em124 := Baselines.eraseMask_gateSlots G0 (K0.core.sum.take 124) ((K0.inputBank.take 129).take 124)
  have em128 := Baselines.eraseMask_gateSlots G0 (K0.core.sum.take 128) ((K0.inputBank.take 129).take 128)
  have dm5 := dummies_slots (ParkCopyS.hostsS E0)
  have dm1 := dummies_slots parkHostsC1
  have mv5 := move_slots ((K0.inputBank.take 129).drop 124) (ParkCopyS.hostsS E0)
  have mv5b := move_slots (ParkCopyS.hostsS E0) ((K0.inputBank.take 129).drop 124)
  have mv1 := move_slots ((K0.inputBank.take 129).drop 128) parkHostsC1
  have mv1b := move_slots parkHostsC1 ((K0.inputBank.take 129).drop 128)
  simp only [Baselines.copyRegister_gateSlots, List.length_take, List.length_drop, hbl, hbk,
    hhsLen, parkHostsC1_length] at hs124 hs128 em124 em128 dm5 dm1 mv5 mv5b mv1 mv1b
  simp only [brC24, midC24, recBrC, SumSavedCBranch.branch, SumSavedPark.withLowK2S, SumSavedPark.pCL,
    ParkCopyS.pA, ParkCopyS.pM, ParkCopyS.pE1, ParkCopyS.pD, ParkCopyS.pMI, ParkCopyS.pB,
    ParkCopyS.pC1, ParkCopyS.pMO, ParkCopyS.pE, R2SqEp760.bodySwap,
    SplitCfg.bank, cfgC24, hbl, Challenge.gateSlots_append, Baselines.rename_gateSlots] at hk ⊢
  clear * - hk hb hs124 hs128 em124 em128 dm5 dm1 mv5 mv5b mv1 mv1b; omega

theorem brCo24_physical : GatePhysical brCo24 := by
  have nd : (K0.core.cin :: SquareOdd.sumSrcO ++ K0.core.sum ++ OwnDiagAll12Square.sumBank K0).Nodup := by
    simpa [List.append_assoc] using SquareOdd.sumO_nodup
  have hsp := withSplitPark_physical cfgC24 cfgC24_valid 128 parkHostsC1 bodyC24 bodyC24_physical
    (by simp [parkHostsC1_length, cfgC24]) (by decide) cfgC24_geom.2.1 (cfgC24_geom.2.2.1.sublist parkHostsC1_sub)
    (fun h hh => (cfgC24_geom.2.2.2.2.1 h (parkHostsC1_sub.subset hh)).1)
    cfgC24_geom.2.2.2.2.2.2.1 (by simp only [cfgC24_fast, SplitCfg.bank_fast, K0_eq]; decide +kernel)
  simp only [withSplitPark, gatePhysical_append] at hsp
  have hmid : GatePhysical midC24 := by
    simp only [midC24, gatePhysical_append]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsp.1.1.1.1.1.1.1.1.1, hsp.1.1.1.1.1.1.1.1.2⟩, hsp.1.1.1.1.1.1.1.2⟩,
      hsp.1.1.1.1.1.1.2⟩, hsp.1.1.1.1.1.2⟩,
      gatePhysical_rename extraSwapC4 extraSwapC4.injective _ hsp.1.1.1.1.2⟩,
      hsp.1.1.1.2⟩, hsp.1.1.2⟩, hsp.1.2⟩, hsp.2⟩
  rw [brCo24, gatePhysical_append, gatePhysical_append]
  exact ⟨⟨addInPlace_physical _ _ _ _ nd, hmid⟩, subInPlace_physical _ _ _ _ nd⟩

theorem bodyC24_normFlag : (4761 : Wire) ∉ wires bodyC24 := by
  have hplain := (arena_of_ss_avoids_4761 bodyAPlain bodyC24Plain
    bodyAPlain_coarse bodyAPlain_fine
    (C105SignResearch.direct_body_fine_S loopC24 loopC24_support)).2
  have hpad : (4761 : Wire) ∉ K0.core.pad.take 49 := by rw [K0_eq]; decide +kernel
  intro bad
  rcases Finset.mem_union.mp (bodyC24_wires_plain bad) with h | h
  · exact hplain h
  · exact hpad (List.mem_toFinset.mp h)

theorem brCo24_wires : ∀ q ∈ wires brCo24, q ∈ allowedWires ∧ q ∉ H24_C := by
  have hBodyAll : wires (renameProgram (LowZero18Square.foldPerm K0 E0) (R2SqEp760.bodySwap K0 E0 bodyC24)) ⊆
      allowedWires.toFinset :=
    body_swap_allowed bodyC24 bodyC24_ok.support bodyC24_avoids_hs e0_dis_bodyC24 bodyC24_normFlag
  have hBodyAv20 : ∀ q ∈ H20_C, q ∉ wires (renameProgram (LowZero18Square.foldPerm K0 E0) (R2SqEp760.bodySwap K0 E0 bodyC24)) :=
    body_swap_avoids bodyC24 H20_C bodyC24_avoids_H20C (by decide +kernel)
  have hBodyAvF4 : ∀ q ∈ freedParkC4, q ∉ wires (renameProgram (LowZero18Square.foldPerm K0 E0) (R2SqEp760.bodySwap K0 E0 bodyC24)) :=
    body_swap_avoids bodyC24 freedParkC4
      (fun q hq => e0_dis_bodyC24 q ((by simp only [freedParkC4, E0_eq]; decide +kernel : ∀ x ∈ freedParkC4, x ∈ E0) q hq))
      (by simp only [freedParkC4, E0_eq]; decide +kernel)
  have hBodyEx : ∀ q ∈ wires (renameProgram extraSwapC4
      (renameProgram (LowZero18Square.foldPerm K0 E0) (R2SqEp760.bodySwap K0 E0 bodyC24))),
      q ∈ allowedWires ∧ q ∉ H24_C :=
    swapped_wires_fast _ (H20_C ++ freedParkC4) H24_C extraSwapC4Pairs
      (fun q hq => List.mem_toFinset.mp (hBodyAll hq))
      (fun q hq => (List.mem_append.mp hq).elim (hBodyAv20 q) (hBodyAvF4 q))
      (sub_allowedWires _
        (StairSquareBChecks.LT48B.sub_of_maskL _ _ (by simp only [swapPermFlat, extraSwapC4Pairs, freedParkC4, K0_eq, E0_eq, G0_eq, D0_eq]; decide +kernel))
        (StairSquareBChecks.LT48B.disj_of_maskL _ _ (by simp only [swapPermFlat, extraSwapC4Pairs, freedParkC4, E0_eq, hs_lit]; decide +kernel)))
      (by simp only [swapPermFlat, extraSwapC4Pairs, freedParkC4, E0_eq]; decide +kernel)
      (by simp only [swapPermFlat, extraSwapC4Pairs, freedParkC4, E0_eq]; decide +kernel)
  have hSrcAll : ∀ q ∈ cfgC24.src, q ∈ allowedWires :=
    sub_allowedWires _
      (StairSquareBChecks.LT48B.sub_of_maskL _ _ (by simp only [cfgC24_fast, K0_eq, E0_eq, G0_eq, D0_eq]; decide +kernel))
      (StairSquareBChecks.LT48B.disj_of_maskL _ _ (by simp only [cfgC24_fast, K0_eq, hs_lit]; decide +kernel))
  have hParkAll : ∀ q ∈ parkHostsC1, q ∈ allowedWires :=
    sub_allowedWires _
      (StairSquareBChecks.LT48B.sub_of_maskL _ _ (by simp only [parkHostsC1, K0_eq, E0_eq, G0_eq, D0_eq]; decide +kernel))
      (StairSquareBChecks.LT48B.disj_of_maskL _ _ (by simp only [parkHostsC1, E0_eq, hs_lit]; decide +kernel))
  have hCacheAll : LowZero18Square.cacheWire K0 cfgC24.dst ∈ allowedWires :=
    sub_allowedWires [LowZero18Square.cacheWire K0 cfgC24.dst]
      (StairSquareBChecks.LT48B.sub_of_maskL _ _ (by simp only [cfgC24_fast, K0_eq, E0_eq, G0_eq, D0_eq]; decide +kernel))
      (StairSquareBChecks.LT48B.disj_of_maskL _ _ (by simp only [cfgC24_fast, K0_eq, hs_lit]; decide +kernel))
      _ List.mem_cons_self
  have hBankAll : ∀ q ∈ cfgC24.bank, q ∈ allowedWires := fun q hq => cfgC24_valid.realAllowed q (by simp [SplitCfg.realAll, hq])
  have hBankAv : ∀ q ∈ cfgC24.bank, q ∉ H24_C := fun q hq => cfgC24_avoids_H24C q (by simp [SplitCfg.realAll, hq])
  have hSrcAv : ∀ q ∈ cfgC24.src, q ∉ H24_C :=
    StairSquareBChecks.LT48B.disj_of_maskL _ _ (by simp only [cfgC24_fast]; decide +kernel)
  have hParkAv : ∀ q ∈ parkHostsC1, q ∉ H24_C := by
    simp only [parkHostsC1, E0_eq]; decide +kernel
  have hG0Av : G0 ∉ H24_C := by rw [SquareOdd.G0_val]; decide +kernel
  have hCacheAv : LowZero18Square.cacheWire K0 cfgC24.dst ∉ H24_C := by
    rw [cfgC24_fast, K0_eq]; decide +kernel
  have hcfg := cfg_support cfgC24 cfgC24_valid
  have hMid : ∀ q ∈ wires midC24, q ∈ allowedWires ∧ q ∉ H24_C := by
    intro q hq
    simp only [midC24, wires_append, Finset.mem_union] at hq
    rcases hq with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h
    · have w := copyRegister_wires_subset (some G0) cfgC24.src cfgC24.bank h
      simp only [Option.toList_some, List.singleton_append, List.cons_append, List.mem_toFinset,
        List.mem_cons, List.mem_append, List.not_mem_nil, false_or] at w
      rcases w with rfl | w | w
      · exact ⟨SquareOdd.G0_allowed, hG0Av⟩
      · exact ⟨hSrcAll q w, hSrcAv q w⟩
      · exact ⟨hBankAll q w, hBankAv q w⟩
    · have hr := List.mem_toFinset.mp (hcfg.1 h)
      exact ⟨cfgC24_valid.realAllowed q hr, cfgC24_avoids_H24C q hr⟩
    · have w := eraseMask_wires_subset G0 (cfgC24.src.take 128) (cfgC24.bank.take 128) h
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at w
      rcases w with rfl | w | w
      · exact ⟨SquareOdd.G0_allowed, hG0Av⟩
      · exact ⟨hSrcAll q (List.mem_of_mem_take w), hSrcAv q (List.mem_of_mem_take w)⟩
      · exact ⟨hBankAll q (List.mem_of_mem_take w), hBankAv q (List.mem_of_mem_take w)⟩
    · have w := List.mem_toFinset.mp (dummies_wires parkHostsC1 h)
      exact ⟨hParkAll q w, hParkAv q w⟩
    · have w := move_wires (cfgC24.bank.drop 128) parkHostsC1 h
      simp only [List.mem_toFinset, List.mem_append] at w
      rcases w with w | w
      · exact ⟨hBankAll q (List.mem_of_mem_drop w), hBankAv q (List.mem_of_mem_drop w)⟩
      · exact ⟨hParkAll q w, hParkAv q w⟩
    · exact hBodyEx q h
    · have w := CachedSquareCopy.wires_subset G0 (LowZero18Square.cacheWire K0 cfgC24.dst)
        (cfgC24.src.take 128) (cfgC24.bank.take 128) h
      rcases Finset.mem_union.mp w with wc | hc
      · have w2 := copyRegister_wires_subset (some G0) (cfgC24.src.take 128) (cfgC24.bank.take 128) wc
        simp only [Option.toList_some, List.singleton_append, List.cons_append, List.mem_toFinset,
          List.mem_cons, List.mem_append, List.not_mem_nil, false_or] at w2
        rcases w2 with rfl | w2 | w2
        · exact ⟨SquareOdd.G0_allowed, hG0Av⟩
        · exact ⟨hSrcAll q (List.mem_of_mem_take w2), hSrcAv q (List.mem_of_mem_take w2)⟩
        · exact ⟨hBankAll q (List.mem_of_mem_take w2), hBankAv q (List.mem_of_mem_take w2)⟩
      · rw [Finset.mem_singleton.mp hc]; exact ⟨hCacheAll, hCacheAv⟩
    · have w := move_wires parkHostsC1 (cfgC24.bank.drop 128) h
      simp only [List.mem_toFinset, List.mem_append] at w
      rcases w with w | w
      · exact ⟨hParkAll q w, hParkAv q w⟩
      · exact ⟨hBankAll q (List.mem_of_mem_drop w), hBankAv q (List.mem_of_mem_drop w)⟩
    · have hr := List.mem_toFinset.mp (hcfg.2 h)
      exact ⟨cfgC24_valid.realAllowed q hr, cfgC24_avoids_H24C q hr⟩
    · have w := eraseMask_wires_subset G0 cfgC24.src cfgC24.bank h
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at w
      rcases w with rfl | w | w
      · exact ⟨SquareOdd.G0_allowed, hG0Av⟩
      · exact ⟨hSrcAll q w, hSrcAv q w⟩
      · exact ⟨hBankAll q w, hBankAv q w⟩
  have lens := OwnDiagAll12Square.sum_lengths K0 hwK
  have hx1 : SquareOdd.sumSrcO.length = K0.core.sum.length := SquareOdd.sumSrcO_len.trans lens.2.1.symm
  have hc : (OwnDiagAll12Square.sumBank K0).length + 1 = K0.core.sum.length := by rw [lens.2.2, lens.2.1]
  have hPrepList : ∀ x ∈ K0.core.cin :: (SquareOdd.sumSrcO ++ K0.core.sum ++ OwnDiagAll12Square.sumBank K0),
      x ∈ allowedWires ∧ x ∉ H24_C := by
    have hA : ∀ x ∈ K0.core.cin :: (SquareOdd.sumSrcO ++ K0.core.sum ++ OwnDiagAll12Square.sumBank K0),
        x ∈ allowedWires :=
      sub_allowedWires _
        (StairSquareBChecks.LT48B.sub_of_maskL _ _ (by
          simp only [SquareOdd.sumSrcO, SquareOdd.srcA_lit, OwnDiagAll12Square.sumBank, K0_eq, E0_eq, G0_eq, D0_eq]; decide +kernel))
        (StairSquareBChecks.LT48B.disj_of_maskL _ _ (by
          simp only [SquareOdd.sumSrcO, SquareOdd.srcA_lit, OwnDiagAll12Square.sumBank, K0_eq, G0_eq, hs_lit]; decide +kernel))
    have hH : ∀ x ∈ K0.core.cin :: (SquareOdd.sumSrcO ++ K0.core.sum ++ OwnDiagAll12Square.sumBank K0),
        x ∉ H24_C :=
      StairSquareBChecks.LT48B.disj_of_maskL _ _ (by
        simp only [SquareOdd.sumSrcO, SquareOdd.srcA_lit, OwnDiagAll12Square.sumBank, K0_eq, G0_eq]; decide +kernel)
    exact fun x hx => ⟨hA x hx, hH x hx⟩
  intro q hq
  rw [brCo24, wires_append, wires_append, Finset.mem_union, Finset.mem_union] at hq
  rcases hq with (h | h) | h
  · rw [SquareOdd.gPrepO, addInPlace_wires _ _ _ _ hx1 hc, List.mem_toFinset] at h
    exact hPrepList q h
  · exact hMid q h
  · rw [SquareOdd.gClearO, subInPlace_wires _ _ _ _ hx1 hc, List.mem_toFinset] at h
    exact hPrepList q h

/-- 19 disjoint 2-cycles mapping `allowedWires \ H24_C` bijectively onto `allowedWires \ omit24Pre`. -/
def permC24 : List (Wire × Wire) :=
  [(4664, 4703), (4665, 4705), (4744, 4708), (4746, 4710), (4747, 4713), (4749, 4715), (4751, 4718),
   (4752, 4720), (4754, 4723), (4756, 4725), (5655, 4728), (4880, 4730), (4881, 4733), (4882, 4735),
   (4883, 4738), (4884, 4740), (4885, 4743), (4886, 4758), (4887, 4760)]

def brCo24_swapped : Program := renameProgram (swapPerm permC24) brCo24

private theorem permC24_clean :
    ∀ p ∈ permC24, ((p.1 ∈ K0.core.work ∨ p.1 ∈ K0.foldPad ∨ p.1 = D0 ∨ p.1 = K0.core.outHigh ∨ p.1 = K0.core.cin) ∧ p.1 ∉ K0.core.out) ∧
                   ((p.2 ∈ K0.core.work ∨ p.2 ∈ K0.foldPad ∨ p.2 = D0 ∨ p.2 = K0.core.outHigh ∨ p.2 = K0.core.cin) ∧ p.2 ∉ K0.core.out) := by
  rw [K0_eq, D0_eq]; decide +kernel

theorem brCo24_swapped_frame (t : State) (m : List Bool) (pre : BranchPre t) :
    (run brCo24_swapped m t).phase = t.phase ∧
    regValue K0.core.out (run brCo24_swapped m t).basis =
      C163Low4Offsets.resCFlow (t.basis G0)
        ((if t.basis G0 then regValue SquareOdd.srcA t.basis + regValue K0.core.sum t.basis else 0) ^ 2)
        (regValue K0.core.out t.basis) ∧
    ∀ q, q ∉ K0.core.out → (run brCo24_swapped m t).basis q = t.basis q := by
  have hC := brCo24_frame t m pre
  have hzero : ∀ q, (q ∈ K0.core.work ∨ q ∈ K0.foldPad ∨ q = D0 ∨ q = K0.core.outHigh ∨ q = K0.core.cin) → t.basis q = false := by
    intro q hq
    rcases hq with hw | hp | rfl | rfl | rfl
    · exact (regValue_zero _ _).mp pre.clean.work q hw
    · exact (regValue_zero _ _).mp pre.clean.pad q hp
    · exact pre.d0
    · exact pre.clean.outHigh
    · exact pre.clean.cin
  have heq : run brCo24_swapped m t = run brCo24 m t := by
    apply swapPerm_run permC24 brCo24 t m
    · intro p hp; have hc := permC24_clean p hp
      exact ⟨hzero p.1 hc.1.1, hzero p.2 hc.2.1⟩
    · intro p hp; have hc := permC24_clean p hp
      exact ⟨(hC.2.2 p.1 hc.1.2).trans (hzero p.1 hc.1.1), (hC.2.2 p.2 hc.2.2).trans (hzero p.2 hc.2.1)⟩
  rw [heq]; exact hC

theorem brCo24_swapped_wires : ∀ q ∈ wires brCo24_swapped, q ∈ allowedWires ∧ q ∉ omit24Pre :=
  swapped_wires_1518 brCo24 H24_C permC24
    (fun q hq => (brCo24_wires q hq).1)
    (fun q hq hw => (brCo24_wires q hw).2 hq)
    (sub_allowedWires _
      (StairSquareBChecks.LT48B.sub_of_maskL _ _ (by rw [K0_eq, E0_eq, G0_eq, D0_eq]; decide +kernel))
      (StairSquareBChecks.LT48B.disj_of_maskL _ _ (by rw [hs_lit]; decide +kernel)))
    (by decide +kernel) (by decide +kernel)

theorem brCo24_swapped_physical : GatePhysical brCo24_swapped :=
  swapPerm_physical permC24 brCo24 brCo24_physical

theorem brCo24_swapped_counts :
    toffoliCount brCo24_swapped + 341 = toffoliCount (recBrC C105SignResearch.body) ∧
    measurementCount brCo24_swapped + 270 = measurementCount (recBrC C105SignResearch.body) := by
  rw [brCo24_swapped]
  have h1 := swapPerm_counts permC24 brCo24
  have h2 := brCo24_counts_eq
  have h3 := brC24_counts
  exact ⟨by omega, by omega⟩

theorem brCo24_swapped_slots_le :
    Challenge.gateSlots brCo24_swapped ≤ Challenge.gateSlots (recBrC C105SignResearch.body) + 1830000 := by
  rw [brCo24_swapped, swapPerm_slots, brCo24_counts_eq.2.2]
  exact brC24_slots_le

end BranchC24


/-! ## Section 6: Routed Tail (`routed24`, `+0 T`, `+0 M`, `+0` slots vs `StairEntryRehost.routed`) -/

section RoutedTail24
open MappedCompressed CompressedPointDialog CompressedAllocation CompressedFieldSupport
  DirectSkywalk E1QubitPlacement E1ReflectedPlacement

private def e1B24 (q : Nat) : Nat :=
  StairPlaceFast.swB 1558 736 (StairPlaceFast.swB 1557 738 (StairPlaceFast.swB 1042 737
    (StairPlaceFast.swB 1813 527 (StairPlaceFast.swB 738 740 (StairPlaceFast.swB 737 739
      (StairPlaceFast.swB 527 741 q))))))

private theorem e1B24_eq (q : Wire) : E1QubitPlacement.sig (E1QubitPlacement.rho q) = e1B24 q := by
  unfold E1QubitPlacement.sig E1QubitPlacement.phaseHost E1QubitPlacement.nativeSwap
    E1QubitPlacement.rho e1B24
  simp only [Equiv.trans_apply, StairPlaceFast.swap_eq_sw, StairPlaceFast.swB_eq]
  rfl

private def pmB24 (q : Nat) : Nat :=
  StairPlaceFast.pwB (StairPlaceFast.swB 785 1813 (e1B24 q) - 16)

private theorem pmapR_eq24 (q : Wire) : pmapR L0 q = pmB24 q := by
  show wireFn2 Baselines.layout (E1QubitPlacement.sig (E1QubitPlacement.rho q)) = _
  rw [StairPlaceFast.wireFn2_eqB, e1B24_eq]
  rfl

attribute [local irreducible] ECDSAAdd.run ECDSAAdd.wires ECDSAAdd.toffoliCount ECDSAAdd.measurementCount
  Challenge.gateSlots GatePhysical E1Reflected.merged E1Reflected.comparePart
  E1Reflected.Square31.afterCompare E1QubitPlacement.pmapR Baselines.layout

private def fastPrefix24 (x : Wire) : Nat := StairPlaceFast.swB 4840 4627 (pmB24 x)

private def fastSuffix24 (x : Wire) : Nat :=
  StairPlaceFast.swB 4835 4373 (StairPlaceFast.swB 4836 4374
    (StairPlaceFast.swB 4837 4375 (StairPlaceFast.swB 4838 4376
      (StairPlaceFast.swB 4839 4377 (pmB24 x)))))

private theorem prefix24_eq (x : Wire) : StairEntryRehost.compareWire x = fastPrefix24 x := by
  have eq : StairSquareEntryR.entryPairs = [(4840, 4627)] := by decide +kernel
  simp only [StairEntryRehost.compareWire, eq, permutation, Equiv.trans_apply, Equiv.refl_apply,
    fastPrefix24, StairPlaceFast.swB_eq, StairPlaceFast.swap_eq_sw, pmapR_eq24]

private theorem suffix24_eq (x : Wire) : StairEntryRehost.suffixWire x = fastSuffix24 x := by
  simp only [StairEntryRehost.suffixWire, StairEntryRehost.moves_eq, StairEntryRehost.physicalMoves,
    permutation, Equiv.trans_apply, Equiv.refl_apply, fastSuffix24,
    StairPlaceFast.swB_eq, StairPlaceFast.swap_eq_sw, pmapR_eq24]

private theorem permutation_eq_swapPerm (ps : List (Wire × Wire)) : permutation ps = swapPerm ps := by
  induction ps with
  | nil => rfl
  | cons ab ps ih => rcases ab with ⟨a, b⟩; simp only [permutation, swapPerm, ih]

/-- 18 clean `dialogPool` wires (`pmapR L0 (base (263..280))`) outside `suffix`, `point.x`, `point.y`,
    `G0`, `physicalMoves`, and landing carriers `{4374, 4629}`. -/
def tailDst24 : List Wire := List.range' 4378 24

/-- 18 disjoint swaps rehosting `omit24Phys` onto `tailDst24` inside the suffix of `StairEntryRehost.routed`. -/
def tailSwap24 : List (Wire × Wire) := omit24Phys.zip tailDst24

/-- Routed square tail for `Q = 1,518`: leaves `comparePhase` untouched (0 hits on `omit24Phys`)
    and rehosts `omit24Phys ↔ tailDst24` ONLY on `hostRename moves (suffix k)`. -/
def routed24 (k : Fp) : Program :=
  hostRename StairSquareEntryR.entryPairs (StairEntryRehost.comparePhase k) ++
  hostRename tailSwap24 (hostRename StairEntryRehost.moves (StairEntryRehost.suffix k)) ++
  swapBits 4374 4629

private def omit24Idx : List Nat :=
  [1105, 1107, 1110, 1112, 1115, 1117, 1120, 1122, 1125, 1127, 1130, 1132,
   1135, 1137, 1140, 1142, 1145, 1147, 1150, 1152, 1155, 1157, 1160, 1162]

private def tailDstIdx : List Nat := List.range' 263 24

private theorem tailSwap24_eq_map :
    tailSwap24 = (omit24Idx.zip tailDstIdx).map
      (fun ij => (pmB24 (base ij.1), pmB24 (base ij.2))) := by
  decide +kernel

private theorem tailSwap24_idx_props :
    (omit24Idx.zip tailDstIdx).all (fun ij =>
      decide (1029 ≤ ij.1 ∧ ij.1 < 1285 ∧ 256 ≤ ij.2 ∧ ij.2 < 514) &&
      (swapPermB StairEntryRehost.physicalMoves (pmB24 (base ij.1)) == pmB24 (base ij.1))) = true := by
  decide +kernel

private theorem suf_dis_tailDst24 :
    (E1Reflected.Square31.mS5 base (base 2400)).all
      (fun x => !tailDst24.contains (fastSuffix24 x)) = true := by
  -- 24-wire `List.contains` scan per wire -> one bit test of the mask of `tailDst24`
  simp only [← StairPacket.WindowBankCheck.maskOf_testBit]
  decide +kernel

private theorem cmp_good1524 :
    (StairEntryRehost.compareLabels base (base 2400)).all
      (fun x => good1518B (StairPlaceFast.ugB (fastPrefix24 x))) = true := by
  decide +kernel

/-- `swapPermB` fixes every wire that occurs in none of its pairs. -/
private theorem swapPermB_fix_sq : ∀ (ps : List (Nat × Nat)) (q : Nat),
    q ∉ ps.map Prod.fst → q ∉ ps.map Prod.snd → swapPermB ps q = q
  | [], _, _, _ => rfl
  | (a, b) :: ps, q, h1, h2 => by
    simp only [List.map_cons, List.mem_cons, not_or] at h1 h2
    simp only [swapPermB, swapPermB_fix_sq ps q h1.2 h2.2, StairPlaceFast.swB_eq, StairPlaceFast.sw,
      if_neg h1.1, if_neg h2.1]

/-- Mask-guarded `swapPermB tailSwap24`: the 24-step chain runs only for wires in its support. -/
private def tailSwap24G (x : Nat) : Nat :=
  if (StairLoan.maskOf (tailSwap24.map Prod.fst ++ tailSwap24.map Prod.snd)).testBit x
  then swapPermB tailSwap24 x else x

private theorem tailSwap24_eqG : swapPermB tailSwap24 = tailSwap24G := by
  funext x
  unfold tailSwap24G
  split
  · rfl
  · rename_i h
    simp only [StairLoan.testBit_maskOf, decide_eq_true_eq, List.mem_append, not_or] at h
    exact swapPermB_fix_sq _ x h.1 h.2

private theorem suf18_good1524 :
    (E1Reflected.Square31.mS5 base (base 2400)).all
      (fun x => good1518B (StairPlaceFast.ugB (swapPermB tailSwap24 (fastSuffix24 x)))) = true := by
  rw [tailSwap24_eqG]
  decide +kernel

theorem routed24_counts (k : Fp) :
    toffoliCount (routed24 k) = toffoliCount (StairEntryRehost.routed k) ∧
    measurementCount (routed24 k) = measurementCount (StairEntryRehost.routed k) ∧
    Challenge.gateSlots (routed24 k) = Challenge.gateSlots (StairEntryRehost.routed k) := by
  simp only [routed24, StairEntryRehost.routed, StairEntryRehost.candidate,
    toffoliCount_append, measurementCount_append, Challenge.gateSlots_append,
    (hostRename_counts tailSwap24 _).1, (hostRename_counts tailSwap24 _).2,
    hostRename_slots tailSwap24 _]
  exact ⟨trivial, trivial, trivial⟩

theorem routed24_physical (k : Fp) : GatePhysical (routed24 k) := by
  have p := entryR_physical L0 Baselines.layout_widths Baselines.layout_nodup k
  rw [StairEntryRehost.stock_split, gatePhysical_append] at p
  exact (gatePhysical_append _ _).mpr ⟨(gatePhysical_append _ _).mpr
    ⟨hostRename_physical _ _ p.1, hostRename_physical _ _ (hostRename_physical _ _ p.2)⟩,
    swapBits_physical _ _ (by decide)⟩

theorem routed24_pieceOK (k : Fp) :
    StairSiteAvoidance.PieceOK holes68 StairSiteAvoidance.UG (routed24 k) := by
  apply pieceOK_of_good1518
  intro q hq
  rw [UG_eq_ugB]
  simp only [routed24, StairEntryRehost.comparePhase, StairEntryRehost.suffix, StairEntryRehost.placed,
    fused, wires_append, renameProgram_support, Finset.mem_union, Finset.mem_image] at hq
  rcases hq with (⟨x, ⟨y, hy, rfl⟩, rfl⟩ | ⟨z, ⟨x, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩) | h
  · change good1518B (StairPlaceFast.ugB (StairEntryRehost.compareWire y)) = true
    rw [prefix24_eq]
    exact List.all_eq_true.mp cmp_good1524 y
      (List.mem_toFinset.mp (StairEntryRehost.compare_support_tight base (base 2400) k.val hy))
  · change good1518B (StairPlaceFast.ugB (permutation tailSwap24 (StairEntryRehost.suffixWire y))) = true
    rw [permutation_eq_swapPerm, swapPerm_eqB, suffix24_eq]
    exact List.all_eq_true.mp suf18_good1524 y
      (List.mem_toFinset.mp (E1Reflected.Square31.afterCompare_support base (base 2400) k.val hy))
  · have hsw : q = 4374 ∨ q = 4629 := by
      simpa [Arithmetic.swapBits, wires, Instr.wires, or_comm, or_left_comm, or_assoc] using h
    rcases hsw with rfl | rfl <;> decide +kernel

/-- Exact semantic equivalence: `routed24 k` executes identically to `StairEntryRehost.routed k`
    from any post-core state with `regValue L0.point.x s.basis = X < p` and clean `dialogPool`. -/
theorem routed24_run (k : Fp) (s : State) (m : List Bool) (X : Nat)
    (hx : regValue L0.point.x s.basis = X) (hX : X < p)
    (hc : regValue L0.dialogPool s.basis = 0) :
    run (routed24 k) m s = run (StairEntryRehost.routed k) m s := by
  have hmcS : measurementCount (hostRename tailSwap24 (hostRename StairEntryRehost.moves (StairEntryRehost.suffix k))) =
      measurementCount (hostRename StairEntryRehost.moves (StairEntryRehost.suffix k)) :=
    (hostRename_counts tailSwap24 _).2
  rw [routed24, StairEntryRehost.routed, StairEntryRehost.candidate]
  apply run_mid_congr
    (hostRename StairSquareEntryR.entryPairs (StairEntryRehost.comparePhase k))
    (hostRename tailSwap24 (hostRename StairEntryRehost.moves (StairEntryRehost.suffix k)))
    (hostRename StairEntryRehost.moves (StairEntryRehost.suffix k))
    (swapBits 4374 4629) m s hmcS
  set m1 := m.take (measurementCount (hostRename StairSquareEntryR.entryPairs (StairEntryRehost.comparePhase k)) +
    measurementCount (hostRename StairEntryRehost.moves (StairEntryRehost.suffix k)))
  set mc := measurementCount (hostRename StairSquareEntryR.entryPairs (StairEntryRehost.comparePhase k))
  have hcmp := StairEntryRehost.compareExact k s hc (m1.take mc)
  rw [hcmp]
  set u := run (StairEntryRehost.comparePhase k) (m1.take mc) s
  set m2 := m1.drop mc
  -- Exit zero on `E1Reflected.tR base` (`base 1029 .. base 1284`) after `entryR L0 k`
  have hEntryTR : ∀ i, 1029 ≤ i → i < 1285 →
      (run (entryR L0 k) m1 s).basis (pmapR L0 (base i)) = false := by
    intro i hi1 hi2
    let f := pmapR L0
    let t := pullState f s
    have cl (j : Nat) (hj : StairEntryRehost.cleanIndex j) : t.basis (base j) = false :=
      (regValue_zero _ _).mp hc _ (StairEntryRehost.atPool j hj)
    have blk (a n : Nat) (h : a + n ≤ 515 ∨ (1026 ≤ a ∧ a + n ≤ 1285) ∨ (1540 ≤ a ∧ a + n ≤ 1798)) :
        regValue (wireBlock base a n) t.basis = 0 := by
      apply (regValue_zero _ _).mpr
      intro q hq
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
      simp only [List.mem_range'_1] at hj
      exact cl j (by unfold StairEntryRehost.cleanIndex; omega)
    have xv : regValue (E1Reflected.xR base) t.basis = X := by
      change regValue (wireBlock base 770 256) (fun q => s.basis (f q)) = X
      rw [regValue_pull, pmap_x Baselines.layout Baselines.layout_widths Baselines.layout_nodup, hx]
    have kv : regValue (E1Reflected.kR base) t.basis = X := by
      rw [E1Reflected.kR_x base base_pool_nodup, xv, blk 1026 2 (by decide)]; simp
    have tri := E1Reflected.merged_triple base (base 2400) base_pool_nodup g2400 k.val k.isLt t.basis X hX
      (fun j a b => cl j (Or.inl (by omega))) (cl 513 (Or.inl (by decide)))
      ((regValue_zero _ _).mp (blk 1540 257 (by decide))) (cl 1797 (by decide)) t m1
      ⟨blk 0 258 (by decide), kv, blk 1029 256 (by decide), cl 1028 (by decide), cl 514 (by decide),
        cl 721 (by decide), cl 722 (by decide), fun _ _ => rfl⟩
    have isS : base i ∈ S := List.mem_toFinset.mpr (E1Merge.in_mSites base (base 2400) i (by omega))
    have mapped := run_rename_pool f S (pmap_inj _ Baselines.layout_widths Baselines.layout_nodup) _
      (mergedR_S k.val) m1 t s rfl (fun _ _ => rfl)
    rw [entryR, mapped.2 _ isS]
    obtain ⟨_, _, htR, _, _, _, _, _⟩ := tri.2
    exact (regValue_zero _ _).mp htR (base i)
      (List.mem_map.mpr ⟨i, by simp only [List.mem_range'_1]; omega, rfl⟩)
  -- `run (hostRename moves (suffix k)) m2 u = run (candidate k) m1 s`
  have hCand : run (hostRename StairEntryRehost.moves (StairEntryRehost.suffix k)) m2 u =
      run (StairEntryRehost.candidate k) m1 s := by
    rw [StairEntryRehost.candidate, run_append, hcmp]
  have hDec := StairEntryRehost.decoded k s hc m1
  apply hostRename_run_eq tailSwap24 (hostRename StairEntryRehost.moves (StairEntryRehost.suffix k)) u m2
  · intro ab hab
    rw [tailSwap24_eq_map, List.mem_map] at hab
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := hab
    have hpr := List.all_eq_true.mp tailSwap24_idx_props (i, j) hij
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpr
    change u.basis (pmB24 (base i)) = false
    rw [← pmapR_eq24]
    exact StairEntryRehost.compareZero k s (m1.take mc) hc i
      (Or.inr (Or.inl ⟨by omega, hpr.1.2.1⟩)) (by omega) (by omega)
  · intro ab hab
    rw [tailSwap24_eq_map, List.mem_map] at hab
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := hab
    have hpr := List.all_eq_true.mp tailSwap24_idx_props (i, j) hij
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpr
    change u.basis (pmB24 (base j)) = false
    rw [← pmapR_eq24]
    exact StairEntryRehost.compareZero k s (m1.take mc) hc j
      (Or.inl (by omega)) hpr.1.2.2.1 (by omega)
  · intro ab hab
    rw [tailSwap24_eq_map, List.mem_map] at hab
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := hab
    have hpr := List.all_eq_true.mp tailSwap24_idx_props (i, j) hij
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpr
    rw [hCand]
    have hfix : permutation StairEntryRehost.moves (pmB24 (base i)) = pmB24 (base i) := by
      rw [StairEntryRehost.moves_eq, permutation_eq_swapPerm, swapPerm_eqB]
      exact hpr.2
    have hval := congrArg (fun st : State => st.basis (pmB24 (base i))) hDec
    change (run (StairEntryRehost.candidate k) m1 s).basis (permutation StairEntryRehost.moves (pmB24 (base i))) =
      (run (entryR L0 k) m1 s).basis (pmB24 (base i)) at hval
    rw [hfix, ← pmapR_eq24] at hval
    change (run (StairEntryRehost.candidate k) m1 s).basis (pmB24 (base i)) = false
    rw [← pmapR_eq24]
    exact hval.trans (hEntryTR i hpr.1.1 hpr.1.2.1)
  · intro ab hab hw
    have hbDst : ab.2 ∈ tailDst24 := (List.of_mem_zip hab).2
    simp only [StairEntryRehost.suffix, StairEntryRehost.placed, fused,
      renameProgram_support, Finset.mem_image] at hw
    obtain ⟨x, ⟨y, hy, rfl⟩, hxy⟩ := hw
    have hym : y ∈ E1Reflected.Square31.mS5 base (base 2400) :=
      List.mem_toFinset.mp (E1Reflected.Square31.afterCompare_support base (base 2400) k.val hy)
    have hchk := List.all_eq_true.mp suf_dis_tailDst24 y hym
    simp only [Bool.not_eq_true', list_contains_eq_false] at hchk
    have hsw : fastSuffix24 y = ab.2 := by
      rw [← suffix24_eq]; exact hxy
    exact hchk (hsw ▸ hbDst)

end RoutedTail24

/-! ## Section 7: Top-Level `Q = 1,518` Odd-Word Square Assembly (`squareQ1518B`) -/

section Assembly24
open MappedCompressed CompressedPointDialog StairSquareContract StairSquareAssembly

private theorem fanY_gateSlots : Challenge.gateSlots SquareOdd.fanY = 255 := by
  show Challenge.gateSlots ((List.range' 258 255).map (fun q => Instr.CX 513 q)) = 255
  have h : ∀ l : List Wire, Challenge.gateSlots (l.map (fun q => Instr.CX 513 q)) = l.length := by
    intro l; induction l with
    | nil => simp [Baselines.gateSlots_nil]
    | cons a l ih => simp only [List.map_cons, Baselines.gateSlots_cons, Challenge.instructionSlots, ih,
        List.length_cons]; omega
  rw [h, List.length_range']

attribute [local irreducible] ECDSAAdd.run ECDSAAdd.wires ECDSAAdd.toffoliCount ECDSAAdd.measurementCount
  Challenge.gateSlots GatePhysical SquareOdd.fanY StairEntryRehost.routed routed24
  brAo24_swapped brB24_swapped brCo24_swapped PDSplitLeafSquare.brA PDSplitLeafSquare.brB PDSplitLeafSquare.brC
  SquareCarryLoan719BF.place coreN placedN

/-- The `Q = 1,518` odd-word square core (bit 0 of input on `G0`, every wire in `allowedWires \ omit24Pre`). -/
def coreO24 : Program := coreN brCo24_swapped brB24_swapped brAo24_swapped

theorem coreO24_correct (O : Nat) (hO : O < SquareReduction.p) (s : State) (records : List Bool)
    (ho : regValue K0.core.out s.basis = O)
    (hp0 : regValue K0.core.product s.basis = 0) (hs0 : s.basis K0.core.sumCarry = false)
    (hc : K0.PairClean s.basis) (hz : regValue E0 s.basis = 0) (hd0 : s.basis D0 = false) :
    (run coreO24 records s).phase = s.phase ∧
    regValue K0.core.out (run coreO24 records s).basis =
      SquareReduction.p - 1 -
        (((O + SquareReduction.p - (if s.basis G0 then
            (regValue SquareOdd.srcA s.basis + 2 ^ 128 * regValue K0.core.high s.basis) ^ 2 else 0) % SquareReduction.p) %
            SquareReduction.p +
          (if s.basis G0 then C163Low4Offsets.squareK else 0)) % SquareReduction.p) ∧
    ∀ q, q ∉ K0.core.out → (run coreO24 records s).basis q = s.basis q := by
  let Y := regValue SquareOdd.srcA s.basis + 2 ^ 128 * regValue K0.core.high s.basis
  have hw := hwK
  have hn := controlND
  have he := hext
  have nd := (List.nodup_cons.mp hn).2
  have disInput := K0.measured_input_out_disjoint nd
  have disProduct := K0.product_out_disjoint nd
  have ctrlAway : G0 ∉ K0.core.out := by
    intro bad
    exact (List.nodup_cons.mp hn).1 (by
      simp [CuccaroStreamedSquareWideLayout.wires, CuccaroStreamedSquareLayout.wires, bad])
  let A := regValue SquareOdd.srcA s.basis
  let B := regValue K0.core.high s.basis
  let enabled := s.basis G0
  let PA := (if enabled then A else 0) ^ 2
  let PB := (if enabled then B else 0) ^ 2
  let PC := (if enabled then A + B else 0) ^ 2
  let OC := C163Low4Offsets.resCFlow enabled PC O
  let OB := ControlLoan1589BFFold.resBF PB OC enabled
  let OA := A161Low4Offsets.resAFlow PA OB enabled
  have highAway (q : Wire) (hq : q ∈ K0.core.high) : q ∉ K0.core.out :=
    List.disjoint_left.mp disInput
      (List.mem_append_left _ (List.mem_of_mem_drop (List.mem_of_mem_take hq)))
  have sumAway (q : Wire) (hq : q ∈ K0.core.sum) : q ∉ K0.core.out :=
    List.disjoint_left.mp (K0.measured_sum_disjoint nd).2 hq
  have sumB : regValue K0.core.sum s.basis = B := by
    simp [CuccaroStreamedSquareLayout.sum, regValue_append, regValue, hs0, B]
  have low (X : Nat) (t : BasisState) (hf : SquareFrame K0.core.out s.basis X t) :
      regValue SquareOdd.srcA t = A := regValue_congr _ _ _ (fun q hq => hf.2 q (SquareOdd.srcA_out q hq))
  have high (X : Nat) (t : BasisState) (hf : SquareFrame K0.core.out s.basis X t) :
      regValue K0.core.high t = B := regValue_congr _ _ _ (fun q hq => hf.2 q (highAway q hq))
  have sum (X : Nat) (t : BasisState) (hf : SquareFrame K0.core.out s.basis X t) :
      regValue K0.core.sum t = B :=
    (regValue_congr _ _ _ (fun q hq => hf.2 q (sumAway q hq))).trans sumB
  have prod (X : Nat) (t : BasisState) (hf : SquareFrame K0.core.out s.basis X t) :
      regValue K0.core.product t = 0 :=
    (regValue_congr _ _ _ (fun q hq => hf.2 q (List.disjoint_left.mp disProduct hq))).trans hp0
  have extZ (X : Nat) (t : BasisState) (hf : SquareFrame K0.core.out s.basis X t) :
      regValue E0 t = 0 :=
    (regValue_congr _ _ _ (fun q hq => hf.2 q (ECDSAAdd.Entrant.ext_out K0 G0 E0 he q hq))).trans hz
  have dAway : D0 ∉ K0.core.out := fun bad => (B3CarryPort.pool1540_facts L0 hw0 hn0).1 (List.mem_cons_of_mem G0 (by
    simp [CuccaroStreamedSquareWideLayout.wires, CuccaroStreamedSquareLayout.wires, bad]))
  have sumOff : K0.core.sumCarry ∉ K0.core.out := (ParkCarryDevelop.sumCarry_off_regs K0 nd).1
  have dT (X : Nat) (t : BasisState) (hf : SquareFrame K0.core.out s.basis X t) : t D0 = false :=
    (hf.2 D0 dAway).trans hd0
  have pre (X : Nat) (hX : X < SquareReduction.p) (t : State)
      (hf : SquareFrame K0.core.out s.basis X t.basis) : BranchPre t :=
    ⟨by rw [hf.1]; exact hX, prod _ _ hf, K0.squareFrame_clean nd s.basis t.basis X hf hc,
      (hf.2 _ sumOff).trans hs0, extZ _ _ hf, dT _ _ hf⟩
  have stepC : Triple (SquareFrame K0.core.out s.basis O) brCo24_swapped (SquareFrame K0.core.out s.basis OC) := by
    intro t m hf
    have h := brCo24_swapped_frame t m (pre O hO t hf)
    rw [hf.2 G0 ctrlAway, low _ _ hf, sum _ _ hf, hf.1] at h
    exact ⟨h.1, h.2.1, fun q hq => (h.2.2 q hq).trans (hf.2 q hq)⟩
  have ocLt : OC < SquareReduction.p := by
    dsimp only [OC, C163Low4Offsets.resCFlow, C163Low4Body.resCFK]; exact ofCast_lt _ _
  have stepB : Triple (SquareFrame K0.core.out s.basis OC) brB24_swapped (SquareFrame K0.core.out s.basis OB) := by
    intro t m hf
    have e := brB24_swapped_run_eq t m (pre OC ocLt t hf)
    have h := StairSquareAssembly.recBrB_correct bodyB24 bodyB24_ok B OC ocLt t m (high _ _ hf) hf.1 (prod _ _ hf)
      (K0.squareFrame_clean nd s.basis t.basis OC hf hc) ((hf.2 _ sumOff).trans hs0) (extZ _ _ hf)
    rw [← e, hf.2 G0 ctrlAway] at h
    exact ⟨h.1, h.2.1, fun q hq => (h.2.2 q hq).trans (hf.2 q hq)⟩
  have obLt : OB < SquareReduction.p := ofCast_lt _ _
  have stepA : Triple (SquareFrame K0.core.out s.basis OB) brAo24_swapped (SquareFrame K0.core.out s.basis OA) := by
    intro t m hf
    have h := brAo24_swapped_frame t m (pre OB obLt t hf)
    rw [hf.2 G0 ctrlAway, low _ _ hf, hf.1] at h
    exact ⟨h.1, h.2.1, fun q hq => (h.2.2 q hq).trans (hf.2 q hq)⟩
  have all := (stepC.seq stepB).seq stepA
  have hcoreEq : coreO24 = (brCo24_swapped ++ brB24_swapped) ++ brAo24_swapped := by
    simp only [coreO24, coreN]
  rw [hcoreEq]
  obtain ⟨phase, value, frame⟩ := all s records ⟨ho, fun _ _ => rfl⟩
  have split : A + 2 ^ 128 * B = Y := rfl
  have exactResult := C163Low4Offsets.complete_exact enabled A B O
  rw [split] at exactResult
  unfold subModValue at exactResult
  have oaLt : OA < SquareReduction.p := ofCast_lt _ _
  have reflected : OA = SquareReduction.p - 1 -
      (((O + SquareReduction.p - (if s.basis G0 then Y ^ 2 else 0) % SquareReduction.p) %
          SquareReduction.p +
        (if s.basis G0 then C163Low4Offsets.squareK else 0)) % SquareReduction.p) := by
    change SquareReduction.p - 1 - OA =
      (((O + SquareReduction.p - (if s.basis G0 then Y ^ 2 else 0) % SquareReduction.p) %
          SquareReduction.p +
        (if s.basis G0 then C163Low4Offsets.squareK else 0)) % SquareReduction.p) at exactResult
    omega
  exact ⟨phase, value.trans reflected, frame⟩

theorem fastO24_correct (X : Nat) (Bc : Bool) (hX : X < p)
    (s : State) (m : List Bool) (hb : s.basis L0.core.generic = Bc)
    (hx : regValue L0.point.x s.basis = X)
    (hc : regValue L0.dialogPool s.basis = 0) :
    (run coreO24 m s).phase = s.phase ∧
    regValue L0.point.x (run coreO24 m s).basis =
      p - 1 - (((X + p - (if Bc then (regValue SquareOdd.srcA s.basis + 2 ^ 128 * regValue K0.core.high s.basis) *
          (regValue SquareOdd.srcA s.basis + 2 ^ 128 * regValue K0.core.high s.basis) else 0) % p) % p +
        (if Bc then C163Low4Offsets.squareK else 0)) % p) ∧
    ∀ q, q ∉ L0.point.x → (run coreO24 m s).basis q = s.basis q := by
  have pp := SquareOdd.pool_pre L0 hw0 hn0 s hc
  have hp : SquareReduction.p = p := by
    norm_num [SquareReduction.p, SquareReduction.B, SquareReduction.c, p]
  have kernel := coreO24_correct X (by simpa only [hp] using hX) s m hx pp.1 pp.2.1 pp.2.2.1 pp.2.2.2.1 pp.2.2.2.2
  simpa only [hb, hp, pow_two] using kernel

def placedO24 : Program := SquareCarryLoan719BF.place L0 coreO24

/-- **Wave 4 `Q = 1,518` Odd-Word Square (`squareQ1518B`)**:
    avoids all 83 holes (`oldHolesNat (15) ++ newHolesNat (44) ++ omit24Phys (24)`), matches `SqOddContract.SquareOddNC`,
    and costs only `+72 T / +0 M` over `WindowParityCaller.squareNC` (`+18 T / +0 M` over `W3_SquareB`). -/
def squareQ1518B (k : Fp) : Program :=
  SquareOdd.fanY ++ renameProgram SquareOdd.rotY placedO24 ++ SquareOdd.fanY ++
    routed24 (k - (C163Low4Offsets.delta : Fp))

theorem placedO24_mc_eq :
    measurementCount placedO24 =
      measurementCount (placedN PDSplitLeafSquare.brC PDSplitLeafSquare.brB PDSplitLeafSquare.brA) := by
  have cA := brAo24_swapped_counts
  have cB := brB24_swapped_counts
  have cC := brCo24_swapped_counts
  have oA := PDSplitLeafSquare.brA_counts
  have oB := PDSplitLeafSquare.brB_counts
  have oC := PDSplitLeafSquare.brC_counts
  have p1 := (SquareOdd.place_counts coreO24).2.1
  have p2 := (SquareOdd.place_counts (coreN PDSplitLeafSquare.brC PDSplitLeafSquare.brB PDSplitLeafSquare.brA)).2.1
  have h1 : placedO24 = SquareCarryLoan719BF.place L0 coreO24 := rfl
  have h2 : placedN PDSplitLeafSquare.brC PDSplitLeafSquare.brB PDSplitLeafSquare.brA =
      SquareCarryLoan719BF.place L0 (coreN PDSplitLeafSquare.brC PDSplitLeafSquare.brB PDSplitLeafSquare.brA) :=
    SquareOdd.placedN_def
  rw [h1, h2, p1, p2]
  have hc1 : coreO24 = brCo24_swapped ++ brB24_swapped ++ brAo24_swapped := by simp only [coreO24, coreN]
  have hc2 : coreN PDSplitLeafSquare.brC PDSplitLeafSquare.brB PDSplitLeafSquare.brA =
      PDSplitLeafSquare.brC ++ PDSplitLeafSquare.brB ++ PDSplitLeafSquare.brA := by simp only [coreN]
  rw [hc1, hc2]
  simp only [measurementCount_append]
  omega

/-- Exact odd-word square correctness (`SqOddContract.SquareOddNC`), directly matching `W3_OuterSquare.SquareStage.odd_ok`. -/
theorem squareQ1518B_correct (k : Fp) : SqOddContract.SquareOddNC (squareQ1518B k) k := by
  intro X Y G origin s t m v hph hag hy
  let k' := k - (C163Low4Offsets.delta : Fp)
  let T := StairEntryRehost.routed k'
  let T18 := routed24 k'
  let core := coreN PDSplitLeafSquare.brC PDSplitLeafSquare.brB PDSplitLeafSquare.brA
  let n := measurementCount placedO24
  have hn : measurementCount (SquareOdd.fanY ++ renameProgram SquareOdd.rotY placedO24 ++ SquareOdd.fanY) = n := by
    rw [measurementCount_append, measurementCount_append, SquareOdd.fanY_counts.2,
      (renameProgram_counts SquareOdd.rotY placedO24).2, Nat.zero_add, Nat.add_zero]
  have hold : Stair44Square.program k = placedN PDSplitLeafSquare.brC PDSplitLeafSquare.brB PDSplitLeafSquare.brA ++ T := rfl
  have hnew : squareQ1518B k = (SquareOdd.fanY ++ renameProgram SquareOdd.rotY placedO24 ++ SquareOdd.fanY) ++ T18 := rfl
  have hrunOld : run (placedN PDSplitLeafSquare.brC PDSplitLeafSquare.brB PDSplitLeafSquare.brA ++ T) m s =
      run T (m.drop n) (run (placedN PDSplitLeafSquare.brC PDSplitLeafSquare.brB PDSplitLeafSquare.brA) (m.take n) s) := by
    rw [run_append, ← placedO24_mc_eq]
  have hrunNew : run ((SquareOdd.fanY ++ renameProgram SquareOdd.rotY placedO24 ++ SquareOdd.fanY) ++ T18) m t =
      run T18 (m.drop n) (run (SquareOdd.fanY ++ renameProgram SquareOdd.rotY placedO24 ++ SquareOdd.fanY) (m.take n) t) := by
    rw [run_append, hn]
  rw [hold, hnew, hrunOld, hrunNew]
  let mt := m.take n
  have e1 : run (SquareOdd.fanY ++ renameProgram SquareOdd.rotY placedO24 ++ SquareOdd.fanY) mt t =
      run SquareOdd.fanY [] (run (renameProgram SquareOdd.rotY placedO24) mt (run SquareOdd.fanY [] t)) := by
    rw [run_append, SquareOdd.run_mc0 SquareOdd.fanY SquareOdd.fanY_counts.2 _ [],
      run_append, SquareOdd.run_mc0 SquareOdd.fanY SquareOdd.fanY_counts.2 _ [],
      SquareOdd.fanY_counts.2, List.drop_zero,
      SquareOdd.run_take' (renameProgram SquareOdd.rotY placedO24) mt _
        (measurementCount (SquareOdd.fanY ++ renameProgram SquareOdd.rotY placedO24))
        (by rw [measurementCount_append, SquareOdd.fanY_counts.2, Nat.zero_add]), List.take_zero]
  rw [e1]
  generalize ht1 : run SquareOdd.fanY [] t = t1
  have t1_off : ∀ q, q ∉ L0.point.y → t1.basis q = s.basis q := fun q hq => by
    rw [← ht1, SquareOdd.fanY_off _ _ _ hq, hag q hq]
  have t1_ph : t1.phase = s.phase := by rw [← ht1, SquareOdd.fanY_phase]; exact hph
  rw [SquareOdd.run_rotY]
  generalize hW : pullState SquareOdd.rotY t1 = w0
  have w0_off : ∀ q, q ∉ L0.point.y → w0.basis q = s.basis q := fun q hq => by
    rw [← hW, SquareOdd.pullState_basis, (SquareOdd.rot_off q hq).1, t1_off q hq]
  have w0_ph : w0.phase = s.phase := by rw [← hW, SquareOdd.pullState_phase, t1_ph]
  have w0_clean : regValue L0.dialogPool w0.basis = 0 :=
    (regValue_congr _ _ _ (fun q hq => w0_off q (SquareOdd.pool_off q hq).2)).trans v.clean
  have w0_x : regValue L0.point.x w0.basis = X.val :=
    (regValue_congr _ _ _ (fun q hq => w0_off q (SquareOdd.x_not_y q hq))).trans v.x
  have w0_g : w0.basis L0.core.generic = G := (w0_off _ SquareOdd.G0_off_y).trans v.generic
  have fN := fastO24_correct X.val G X.isLt w0 mt w0_g w0_x w0_clean
  have pN : run placedO24 mt w0 = run coreO24 mt w0 := by
    have hpd : placedO24 = SquareCarryLoan719BF.place L0 coreO24 := rfl
    rw [hpd]
    exact ReflectionE1Square.place_run_eq L0 hw0 coreO24 w0 mt w0_clean
      ((regValue_congr _ _ _ (fun q hq => fN.2.2 q (SquareOdd.pool_off q hq).1)).trans w0_clean)
  have fO := fastG_correct L0 hw0 hn0 core Stair44Square.coreOK X.val Y.val G X.isLt s mt v.generic v.x v.y v.clean
  have pO : run (placedN PDSplitLeafSquare.brC PDSplitLeafSquare.brB PDSplitLeafSquare.brA) mt s = run core mt s := by
    rw [SquareOdd.placedN_def]
    exact ReflectionE1Square.place_run_eq L0 hw0 core s mt v.clean
      ((regValue_congr _ _ _ (fun q hq => fO.2.2 q (SquareOdd.pool_off q hq).1)).trans v.clean)
  rw [pN, pO]
  have ax : regValue L0.point.x (run coreO24 mt w0).basis = regValue L0.point.x (run core mt s).basis := by
    rw [fN.2.1, fO.2.1]
    cases G
    · simp
    · simp only [if_true]
      have hv := SquareOdd.virtual_value t1
      rw [hW] at hv
      have hG1 : t1.basis G0 = true := (t1_off _ SquareOdd.G0_off_y).trans v.generic
      have hM := SquareOdd.fan_value [] t
      rw [ht1, hy] at hM
      have hsq : (regValue SquareOdd.srcA w0.basis + 2 ^ 128 * regValue K0.core.high w0.basis) *
          (regValue SquareOdd.srcA w0.basis + 2 ^ 128 * regValue K0.core.high w0.basis) % p = Y.val * Y.val % p := by
        rw [hv, hG1, hM, if_pos rfl, ← pow_two, ← pow_two]; exact SqOddContract.oddWord_square Y
      rw [hsq]
  have oN := fN.2.2
  have oO := fO.2.2
  have phN := fN.1
  have phO := fO.1
  have xO_lt : regValue L0.point.x (run core mt s).basis < p := by
    rw [fO.2.1]
    have hp0 : 0 < p := by norm_num [p]
    omega
  generalize hcN : run coreO24 mt w0 = cN at ax oN phN
  generalize hcO : run core mt s = cO at ax oO phO xO_lt
  have zA : (run SquareOdd.fanY [] (pullState SquareOdd.rotY.symm cN)).phase = cO.phase := by
    rw [SquareOdd.fanY_phase, SquareOdd.pullState_phase, phN, w0_ph, phO]
  have zB : ∀ q, q ∉ L0.point.y → (run SquareOdd.fanY [] (pullState SquareOdd.rotY.symm cN)).basis q = cO.basis q := by
    intro q hq
    rw [SquareOdd.fanY_off _ _ _ hq, SquareOdd.pullState_basis, (SquareOdd.rot_off q hq).2]
    by_cases hx : q ∈ L0.point.x
    · exact (regValue_eq_iff _ _ _).mp ax q hx
    · rw [oN q hx, oO q hx, w0_off q hq]
  have uY : ∀ q, q ∈ L0.point.y → (pullState SquareOdd.rotY.symm cN).basis q = t1.basis q := by
    intro q hq
    have hr := SquareOdd.rot_y q hq
    rw [SquareOdd.pullState_basis, oN _ (fun hx => SquareOdd.x_not_y _ hx hr),
      ← hW, SquareOdd.pullState_basis, Equiv.apply_symm_apply]
  have zC : ∀ q, q ∈ L0.point.y → (run SquareOdd.fanY [] (pullState SquareOdd.rotY.symm cN)).basis q = t.basis q := by
    intro q hq
    have h513 : (513 : Wire) ∈ L0.point.y := by rw [SquareOdd.y_eq, List.mem_range'_1]; omega
    have e : (run SquareOdd.fanY [] (pullState SquareOdd.rotY.symm cN)).basis q = (run SquareOdd.fanY [] t1).basis q := by
      rw [SquareOdd.fanY_basis, SquareOdd.fanY_basis, uY q hq, uY 513 h513]
    rw [e, ← ht1, SquareOdd.fanY_twice]
  generalize hz : run SquareOdd.fanY [] (pullState SquareOdd.rotY.symm cN) = z at zA zB zC
  have hz_clean : regValue L0.dialogPool z.basis = 0 :=
    (regValue_congr _ _ _ (fun q hq => (zB q (SquareOdd.pool_off q hq).2).trans (oO q (SquareOdd.pool_off q hq).1))).trans v.clean
  have hz_x_lt : regValue L0.point.x z.basis < p := by
    rwa [regValue_congr _ _ _ (fun q hq => zB q (SquareOdd.x_not_y q hq))]
  have hT18 : run T18 (m.drop n) z = run T (m.drop n) z :=
    routed24_run k' z (m.drop n) (regValue L0.point.x z.basis) rfl hz_x_lt hz_clean
  rw [hT18]
  have hTy := SqOddContract.routed_avoids_y k'
  have loc := pool_run_agrees T (wires T) (Finset.Subset.refl _) (m.drop n) z cO zA
    (fun w hw => zB w (hTy w hw))
  refine ⟨loc.1, ?_, ?_⟩
  · rw [regValue_congr L0.point.y _ t.basis (fun q hq => by
      rw [run_preserves_outside _ _ _ _ (fun hw => hTy q hw hq)]; exact zC q hq)]
    exact hy
  · intro q hq
    by_cases hw : q ∈ wires T
    · exact loc.2 q hw
    · rw [run_preserves_outside _ _ _ _ hw, run_preserves_outside _ _ _ _ hw]; exact zB q hq

/-- Every wire of `squareQ1518B k` sits inside the `Q = 1,518` live physical arena (avoiding all 77 holes). -/
theorem squareQ1518B_sites (k : Fp) :
    StairSiteAvoidance.PieceOK holes68 StairSiteAvoidance.UG (squareQ1518B k) := by
  have hyGood : ∀ q ∈ L0.point.y, good1518B (StairPlaceFast.ugB q) = true := by
    have h : (List.range' 258 256).all (fun q => good1518B (StairPlaceFast.ugB q)) = true := by decide +kernel
    intro q hq; rw [SquareOdd.y_eq] at hq; exact List.all_eq_true.mp h q hq
  have hFanOK : StairSiteAvoidance.PieceOK holes68 StairSiteAvoidance.UG SquareOdd.fanY :=
    pieceOK_of_good1518 (fun x hx => by rw [UG_eq_ugB]; exact hyGood x (SquareOdd.wires_fanY x hx))
  have hCoreWires : ∀ z ∈ wires coreO24, z ∈ allowedWires ∧ z ∉ omit24Pre := by
    intro z hz
    have hc : coreO24 = brCo24_swapped ++ brB24_swapped ++ brAo24_swapped := by simp only [coreO24, coreN]
    rw [hc, wires_append, wires_append, Finset.mem_union, Finset.mem_union] at hz
    rcases hz with (h | h) | h
    · exact brCo24_swapped_wires z h
    · exact brB24_swapped_wires z h
    · exact brAo24_swapped_wires z h
  have hRotPlacedOK : StairSiteAvoidance.PieceOK holes68 StairSiteAvoidance.UG
      (renameProgram SquareOdd.rotY placedO24) := by
    apply pieceOK_of_good1518
    intro x hx
    rw [UG_eq_ugB]
    rw [renameProgram_support, Finset.mem_image] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    by_cases hyy : y ∈ L0.point.y
    · apply hyGood
      rw [SquareOdd.rotY_apply]
      rw [SquareOdd.y_eq, List.mem_range'_1] at hyy ⊢
      unfold SquareOdd.rotF; split_ifs <;> omega
    · rw [(SquareOdd.rot_off y hyy).1]
      have hpl : placedO24 = SquareCarryLoan719BF.place L0 coreO24 := rfl
      rw [hpl, StairSquareAssembly.placed_wires, Finset.mem_image] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      have hzw := hCoreWires z hz
      have hzF : z ∈ allowedWires.filter (fun w => !omit24Pre.contains w) := by
        rw [List.mem_filter]
        exact ⟨hzw.1, by simp only [Bool.not_eq_true', list_contains_eq_false]; exact hzw.2⟩
      rw [StairSquareSites.LT48K.placeFn_eq]
      exact List.all_eq_true.mp allowedPlacedGood1518 z hzF
  exact ((hFanOK.append hRotPlacedOK).append hFanOK).append (routed24_pieceOK _)

theorem squareQ1518B_physical (k : Fp) : GatePhysical (squareQ1518B k) := by
  have hCore : GatePhysical coreO24 := by
    have hc : coreO24 = brCo24_swapped ++ brB24_swapped ++ brAo24_swapped := by simp only [coreO24, coreN]
    rw [hc, gatePhysical_append, gatePhysical_append]
    exact ⟨⟨brCo24_swapped_physical, brB24_swapped_physical⟩, brAo24_swapped_physical⟩
  have hPlaced : GatePhysical placedO24 := by
    have hpd : placedO24 = SquareCarryLoan719BF.place L0 coreO24 := rfl
    rw [hpd, R2SqEp760.place_physical_iff]
    exact hCore
  rw [squareQ1518B, gatePhysical_append, gatePhysical_append, gatePhysical_append]
  exact ⟨⟨⟨SquareOdd.fanY_physical, gatePhysical_rename _ SquareOdd.rotY.injective _ hPlaced⟩,
    SquareOdd.fanY_physical⟩, routed24_physical _⟩

theorem squareQ1518B_rc (k : Fp) : 1 ≤ Baselines.repeatedControls (squareQ1518B k) := by
  have hA := brAo24_swapped_rc
  have hC : Baselines.repeatedControls brAo24_swapped ≤ Baselines.repeatedControls coreO24 := by
    have hc : coreO24 = brCo24_swapped ++ brB24_swapped ++ brAo24_swapped := by simp only [coreO24, coreN]
    rw [hc, SquareOdd.rc_append, SquareOdd.rc_append]; omega
  have hP : Baselines.repeatedControls coreO24 ≤ Baselines.repeatedControls placedO24 := by
    have hpd : placedO24 = SquareCarryLoan719BF.place L0 coreO24 := rfl
    rw [hpd]; exact SquareOdd.rc_place L0 coreO24
  have hR := SquareOdd.rc_rename SquareOdd.rotY placedO24
  rw [squareQ1518B, SquareOdd.rc_append, SquareOdd.rc_append, SquareOdd.rc_append]
  omega

/-- Exact Toffoli and measurement counts of `squareQ1518B k`:
    **`+72 T`** and **`+0 M`** relative to `StairPacket.WindowParityCaller.squareNC k`
    (`+18 T / +0 M` over `W3_SquareB.squareQ1524B`). -/
theorem squareQ1518B_counts (k : Fp) :
    toffoliCount (squareQ1518B k) = toffoliCount (StairPacket.WindowParityCaller.squareNC k) + 72 ∧
    measurementCount (squareQ1518B k) = measurementCount (StairPacket.WindowParityCaller.squareNC k) := by
  have cA := brAo24_swapped_counts
  have cB := brB24_swapped_counts
  have cC := brCo24_swapped_counts
  have hrt := routed24_counts (k - (C163Low4Offsets.delta : Fp))
  have hrm := Stair44Square.routedMetrics (k - (C163Low4Offsets.delta : Fp))
  have hnc : toffoliCount (StairPacket.WindowParityCaller.squareNC k) = toffoliCount (Stair44Square.program k) ∧
      measurementCount (StairPacket.WindowParityCaller.squareNC k) = measurementCount (Stair44Square.program k) ∧
      Challenge.gateSlots (StairPacket.WindowParityCaller.squareNC k) = Challenge.gateSlots (Stair44Square.program k) + 510 := SquareOdd.program_counts k
  have h44 := Stair44Square.metrics k
  have hpl := SquareOdd.place_counts coreO24
  have hfan := SquareOdd.fanY_counts
  have hrec : toffoliCount (A161Generic.squareEntry L0 k) =
        toffoliCount (recBrC C105SignResearch.body) + toffoliCount (recBrB B95PaddedResearch.body) +
          toffoliCount (recBrA A109SignResearch.body) +
          toffoliCount (E1ReflectedPlacement.entryR L0 (k - (C163Low4Offsets.delta : Fp))) ∧
      measurementCount (A161Generic.squareEntry L0 k) =
        measurementCount (recBrC C105SignResearch.body) + measurementCount (recBrB B95PaddedResearch.body) +
          measurementCount (recBrA A109SignResearch.body) +
          measurementCount (E1ReflectedPlacement.entryR L0 (k - (C163Low4Offsets.delta : Fp))) := by
    have hplRec := SquareOdd.place_counts
      (recBrC C105SignResearch.body ++ recBrB B95PaddedResearch.body ++ recBrA A109SignResearch.body)
    rw [recordSquare_eq, SumSavedB95Square.program, StairSquareAssembly.fastCore_eq, StairSquareFinal.branchBF760_rec]
    simp only [toffoliCount_append, measurementCount_append, hplRec.1, hplRec.2.1]
    exact ⟨trivial, trivial⟩
  have hpd : placedO24 = SquareCarryLoan719BF.place L0 coreO24 := rfl
  have hcd : coreO24 = brCo24_swapped ++ brB24_swapped ++ brAo24_swapped := by simp only [coreO24, coreN]
  have hrot := renameProgram_counts SquareOdd.rotY placedO24
  rw [squareQ1518B]
  simp only [toffoliCount_append, measurementCount_append, hfan.1, hfan.2,
    hrot.1, hrot.2, hrt.1, hrt.2.1, hrm.1, hrm.2.1]
  rw [hpd, hpl.1, hpl.2.1, hcd]
  simp only [toffoliCount_append, measurementCount_append]
  exact ⟨by omega, by omega⟩

/-- Exact gate-slot bound of `squareQ1518B k`:
    `≤ Challenge.gateSlots (A161Generic.squareEntry L0 k) + 5,490,550`
    (`83` slots tighter than `WindowParityCaller.squareNC`'s proven `+5,490,633`). -/
theorem squareQ1518B_slots_le (k : Fp) :
    Challenge.gateSlots (squareQ1518B k) ≤ Challenge.gateSlots (A161Generic.squareEntry L0 k) + 5490550 := by
  have sA := brAo24_swapped_slots_le
  have sB := brB24_swapped_slots_le
  have sC := brCo24_swapped_slots_le
  have hrt := (routed24_counts (k - (C163Low4Offsets.delta : Fp))).2.2
  have hrm := (Stair44Square.routedMetrics (k - (C163Low4Offsets.delta : Fp))).2.2
  have hpl := (SquareOdd.place_counts coreO24).2.2
  have hrec : Challenge.gateSlots (A161Generic.squareEntry L0 k) =
      Challenge.gateSlots (recBrC C105SignResearch.body) + Challenge.gateSlots (recBrB B95PaddedResearch.body) +
        Challenge.gateSlots (recBrA A109SignResearch.body) +
        Challenge.gateSlots (E1ReflectedPlacement.entryR L0 (k - (C163Low4Offsets.delta : Fp))) := by
    rw [recordSquare_eq, SumSavedB95Square.program, StairSquareAssembly.fastCore_eq, StairSquareFinal.branchBF760_rec]
    simp only [Challenge.gateSlots_append, (SquareOdd.place_counts _).2.2]
  have hpd : placedO24 = SquareCarryLoan719BF.place L0 coreO24 := rfl
  have hcd : coreO24 = brCo24_swapped ++ brB24_swapped ++ brAo24_swapped := by simp only [coreO24, coreN]
  rw [squareQ1518B]
  simp only [Challenge.gateSlots_append, Baselines.rename_gateSlots, fanY_gateSlots, hpd, hpl, hrt, hrm]
  simp only [hcd, Challenge.gateSlots_append]
  rw [hrec]
  omega

end Assembly24

end ECDSAAdd.Entrant.W4_Q1518_SquareB

end

end

/-! ## Readout-moving cut (port of the parent lineage's `Sim`/`CutM` readout cut to the W3 walks)

The pattern `CCX a b u; CX u d; measureX u [] [CZ a b] ... measureX d [] [CZ f g]` (with `u = 0` before
and `d`, `f`, `g` untouched in between) is replaced by the single readout `measureX d [] [CZ f g, CZ a b]`
(`-1 T` per site). Sites are checked once per MergeCut interior edge (`newF` / `newR` do not depend on `d`). -/

section
/-! Generic simulation / readout-moving infrastructure (ported from the parent lineage's
`HeldAnd.Sim`, `PortalCut` affine pullback and `Readout` layers). -/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.ReadoutCut
open ECDSAAdd Challenge Baselines
open ECDSAAdd.RecordedQuantum (shiftPhase run_shift PhysicalInstr)
open ECDSAAdd.Arithmetic (GatePhysical gatePhysical_append gatePhysical_rename_support)

/-! ### Simulation -/

/-- `P2` simulates `P`: every run of `P2` on a record is a run of `P` on some record. -/
def Sim (P2 P : Program) : Prop := ∀ (s : State) (m : List Bool), ∃ m', run P2 m s = run P m' s

theorem Sim.refl (P : Program) : Sim P P := fun _ m => ⟨m, rfl⟩

theorem Sim.trans {P3 P2 P : Program} (h1 : Sim P3 P2) (h2 : Sim P2 P) : Sim P3 P := by
  intro s m
  obtain ⟨m2, e2⟩ := h1 s m
  obtain ⟨m1, e1⟩ := h2 s m2
  exact ⟨m1, e2.trans e1⟩

theorem Sim.append {A2 A B2 B : Program} (hA : Sim A2 A) (hB : Sim B2 B) : Sim (A2 ++ B2) (A ++ B) := by
  intro s m
  obtain ⟨mA, eA⟩ := hA s (m.take (measurementCount A2))
  obtain ⟨mB, eB⟩ := hB (run A2 (m.take (measurementCount A2)) s) (m.drop (measurementCount A2))
  let X : List Bool := mA.take (measurementCount A) ++ List.replicate (measurementCount A - mA.length) false
  have hlen : X.length = measurementCount A := by
    simp only [X, List.length_append, List.length_take, List.length_replicate]
    omega
  refine ⟨X ++ mB, ?_⟩
  rw [run_append, run_append, List.take_left' hlen, List.drop_left' hlen]
  have hX : run A X s = run A2 (m.take (measurementCount A2)) s := by
    simp only [X]
    rw [run_pad_false, run_take, ← eA]
  rw [hX, eB]

theorem Sim.renameOn {P2 P : Program} (f : Wire → Wire)
    (hf : ∀ a ∈ wires P, ∀ b ∈ wires P, f a = f b → a = b) (hw : wires P2 ⊆ wires P) (h : Sim P2 P) :
    Sim (renameProgram f P2) (renameProgram f P) := by
  intro s m
  obtain ⟨m', hm⟩ := h (pullState f s) m
  exact ⟨m', run_rename_eq_of_eq f (wires P) hf P2 P hw (Finset.Subset.refl _) m m'
    (pullState f s) s rfl (fun _ _ => rfl) hm⟩

theorem Sim.normalize {P2 P : Program} (h : Sim P2 P) : Sim (normalizeProgram P2) (normalizeProgram P) := by
  intro s m
  obtain ⟨m', e⟩ := h s m
  exact ⟨m', by rw [normalize_run, normalize_run, e]⟩

theorem Sim.triple {P2 P : Program} (h : Sim P2 P) {Pre Post : BasisState → Prop}
    (t : Triple Pre P Post) : Triple Pre P2 Post := by
  intro s m hp
  obtain ⟨m', e⟩ := h s m
  rw [e]
  exact t s m' hp

/-! ### Affine backward pullback -/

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

/-- Decide each gate's effect before returning the next form. -/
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

theorem pullP_append (P Q : Program) (e : Aff) :
    pullP (P ++ Q) e = (pullP Q e).bind (pullP P) := by
  induction P with
  | nil => simp only [List.nil_append]; cases pullP Q e <;> rfl
  | cons i P ih => simp only [List.cons_append, pullP, ih, Option.bind_assoc]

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

/-- `w` holds the constant `c` after `P`, from every start state (decidable certificate). -/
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

/-- A wire whose pull through `P` is itself is never changed by `P`. -/
theorem keep_of_pull {P : Program} {q : Wire} (h : pullP P (false,[q]) = some (false,[q]))
    (m : List Bool) (s : State) : (run P m s).basis q = s.basis q := by
  have := pullP_sound P (false,[q]) (false,[q]) h m s
  simpa [Aff.eval, parity] using this

/-! ### Cut relation with a measurement inequality -/

structure CutM (P Q : Program) (n : Nat) : Prop where
  sim : Sim P Q
  phys : GatePhysical Q → GatePhysical P
  wsub : wires P ⊆ wires Q
  tof : toffoliCount P + n = toffoliCount Q
  mle : measurementCount P ≤ measurementCount Q
  slots : gateSlots P ≤ gateSlots Q

theorem CutM.refl (P : Program) : CutM P P 0 :=
  ⟨Sim.refl P, id, Finset.Subset.refl _, by omega, le_refl _, le_refl _⟩

theorem CutM.app {A A' B B' : Program} {n1 n2 : Nat} (h1 : CutM A A' n1) (h2 : CutM B B' n2) :
    CutM (A ++ B) (A' ++ B') (n1 + n2) where
  sim := Sim.append h1.sim h2.sim
  phys hq := by
    rw [gatePhysical_append] at hq ⊢
    exact ⟨h1.phys hq.1, h2.phys hq.2⟩
  wsub := by rw [wires_append, wires_append]; exact Finset.union_subset_union h1.wsub h2.wsub
  tof := by have := h1.tof; have := h2.tof; simp only [toffoliCount_append]; omega
  mle := by have := h1.mle; have := h2.mle; simp only [measurementCount_append]; omega
  slots := by have := h1.slots; have := h2.slots; simp only [gateSlots_append]; omega

theorem CutM.trans {P Q R : Program} {n m : Nat} (h1 : CutM P Q n) (h2 : CutM Q R m) : CutM P R (n + m) where
  sim := Sim.trans h1.sim h2.sim
  phys hq := h1.phys (h2.phys hq)
  wsub := Finset.Subset.trans h1.wsub h2.wsub
  tof := by have := h1.tof; have := h2.tof; omega
  mle := le_trans h1.mle h2.mle
  slots := le_trans h1.slots h2.slots

theorem CutM.cast {P Q : Program} {n m : Nat} (h : CutM P Q n) (e : n = m) : CutM P Q m := e ▸ h

theorem unrename_physical' (f : Wire → Wire) (P : Program)
    (hp : GatePhysical (renameProgram f P)) : GatePhysical P := by
  intro i hi
  have h := hp (renameInstr f i) (List.mem_map.mpr ⟨i, hi, rfl⟩)
  cases i with
  | X _ => trivial
  | CX _ _ => exact fun e => h (congrArg f e)
  | CCX _ _ _ =>
      exact ⟨fun e => h.1 (congrArg f e),
        fun e => h.2 (congrArg f e)⟩
  | measureX _ _ _ => trivial

theorem mem_wires_of_mem {P : Program} {i : Instr} (hi : i ∈ P) : i.wires ⊆ wires P := by
  induction P with
  | nil => simp at hi
  | cons j P ih =>
    rcases List.mem_cons.mp hi with h | h
    · subst h; exact Finset.subset_union_left
    · exact Finset.Subset.trans (ih h) Finset.subset_union_right

/-- `CutM` survives a rename that is injective on the wires of the larger program. -/
theorem CutM.renameOn {P Q : Program} {n : Nat} (f : Wire → Wire) (h : CutM P Q n)
    (hf : ∀ a ∈ wires Q, ∀ b ∈ wires Q, f a = f b → a = b) :
    CutM (renameProgram f P) (renameProgram f Q) n where
  sim := Sim.renameOn f hf h.wsub h.sim
  phys hq := gatePhysical_rename_support f P (fun a ha b hb => hf a (h.wsub ha) b (h.wsub hb))
    (h.phys (unrename_physical' f Q hq))
  wsub := by
    rw [renameProgram_support, renameProgram_support]
    exact Finset.image_subset_image h.wsub
  tof := by rw [(renameProgram_counts f P).1, (renameProgram_counts f Q).1]; exact h.tof
  mle := by rw [(renameProgram_counts f P).2, (renameProgram_counts f Q).2]; exact h.mle
  slots := by rw [rename_gateSlots, rename_gateSlots]; exact h.slots

theorem CutM.rename {P Q : Program} {n : Nat} (f : Wire → Wire) (hf : Function.Injective f)
    (h : CutM P Q n) : CutM (renameProgram f P) (renameProgram f Q) n :=
  CutM.renameOn f h (fun _ _ _ _ e => hf e)

/-! ### Cheap wire-avoidance test -/

def corrHas (w : Wire) : List Correction → Bool
  | [] => false
  | .Z t :: cs => t == w || corrHas w cs
  | .CZ a b :: cs => a == w || b == w || corrHas w cs

def instrHas (w : Wire) : Instr → Bool
  | .X t => t == w
  | .CX c t => c == w || t == w
  | .CCX a b t => a == w || b == w || t == w
  | .measureX t c0 c1 => t == w || corrHas w c0 || corrHas w c1

def avoids (w : Wire) (P : Program) : Bool := P.all (fun i => !instrHas w i)

theorem not_mem_corr (w : Wire) : ∀ cs : List Correction, corrHas w cs = false → w ∉ correctionWires cs
  | [], _ => by simp [correctionWires]
  | .Z t :: cs, h => by
    simp only [corrHas, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
    simp only [correctionWires, Finset.mem_union, Finset.mem_singleton, not_or]
    exact ⟨fun e => h.1 e.symm, not_mem_corr w cs h.2⟩
  | .CZ a b :: cs, h => by
    simp only [corrHas, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
    simp only [correctionWires, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨⟨fun e => h.1.1 e.symm, fun e => h.1.2 e.symm⟩, not_mem_corr w cs h.2⟩

theorem not_mem_instr (w : Wire) (i : Instr) (h : instrHas w i = false) : w ∉ i.wires := by
  cases i with
  | X t =>
    simp only [instrHas, beq_eq_false_iff_ne] at h
    simp only [Instr.wires, Finset.mem_singleton]; exact fun e => h e.symm
  | CX c t =>
    simp only [instrHas, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
    simp only [Instr.wires, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun e => h.1 e.symm, fun e => h.2 e.symm⟩
  | CCX a b t =>
    simp only [instrHas, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
    simp only [Instr.wires, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun e => h.1.1 e.symm, fun e => h.1.2 e.symm, fun e => h.2 e.symm⟩
  | measureX t c0 c1 =>
    simp only [instrHas, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
    simp only [Instr.wires, Finset.mem_union, Finset.mem_singleton, not_or]
    exact ⟨⟨fun e => h.1.1 e.symm, not_mem_corr w c0 h.1.2⟩, not_mem_corr w c1 h.2⟩

theorem not_mem_of_avoids {w : Wire} : ∀ {P : Program}, avoids w P = true → w ∉ wires P
  | [], _ => by simp [wires]
  | i :: P, h => by
    simp only [avoids, List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
    simp only [wires, Finset.mem_union, not_or]
    exact ⟨not_mem_instr w i h.1, not_mem_of_avoids (P := P) h.2⟩

/-! ### Readout moving -/

def oldW (a b u d f g : Wire) (Mid : Program) : Program :=
  [.CCX a b u, .CX u d, .measureX u [] [.CZ a b]] ++ (Mid ++ [.measureX d [] [.CZ f g]])

def newW (a b d f g : Wire) (Mid : Program) : Program :=
  .measureX d [] [.CZ f g, .CZ a b] :: Mid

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

theorem pad_len (m : List Bool) (n : Nat) :
    (m.take n ++ List.replicate (n - m.length) false).length = n := by
  simp only [List.length_append, List.length_take, List.length_replicate]; omega

/-- simulation of a middle piece under a precondition established by the prefix -/
theorem sim_cond (A B2 B C : Program) (Pre : State → Prop) (hA : ∀ m s, Pre (run A m s))
    (hB : ∀ t, Pre t → ∀ m, ∃ m', run B2 m t = run B m' t) :
    Sim (A ++ (B2 ++ C)) (A ++ (B ++ C)) := by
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
  avoids d (midOf Y i j) &&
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
  replace hd := not_mem_of_avoids hd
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
  · intro hQ x hx
    by_cases hxn : x = .measureX d [] [.CZ f g, .CZ a b]
    · subst hxn; trivial
    · apply hQ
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

theorem midOf_take (Y : Program) (i j : Nat) : midOf (Y.take (j + 1)) i j = midOf Y i j := by
  unfold midOf
  rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]

/-- A site check only reads the first `j + 1` instructions. -/
theorem siteOK_of_take {Y : Program} {i j : Nat} {a b u d f g : Wire}
    (h : siteOK (Y.take (j + 1)) i j a b u d f g = true) : siteOK Y i j a b u d f g = true := by
  simp only [siteOK, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, hj⟩, hij⟩, hne⟩, hd⟩, hf⟩, hg⟩, hc⟩ := h
  have e0 : (Y.take (j + 1))[i]? = Y[i]? := List.getElem?_take_of_lt (by omega)
  have e1 : (Y.take (j + 1))[i + 1]? = Y[i + 1]? := List.getElem?_take_of_lt (by omega)
  have e2 : (Y.take (j + 1))[i + 2]? = Y[i + 2]? := List.getElem?_take_of_lt (by omega)
  have ej : (Y.take (j + 1))[j]? = Y[j]? := List.getElem?_take_of_lt (by omega)
  have et : (Y.take (j + 1)).take i = Y.take i := by rw [List.take_take, Nat.min_eq_left (by omega)]
  rw [e0] at h0
  rw [e1] at h1
  rw [e2] at h2
  rw [ej] at hj
  rw [midOf_take] at hd hf hg
  rw [et] at hc
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, hj⟩, hij⟩, hne⟩, hd⟩, hf⟩, hg⟩, hc⟩


/-! ### X variant: a NOT on the readout register in between -/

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
  avoids d (mid1Of Y i p) && avoids d (mid2Of Y p j) &&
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
  replace hd1 := not_mem_of_avoids hd1
  replace hd2 := not_mem_of_avoids hd2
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
  · intro hQ x hx
    by_cases hxn : x = .measureX d [] [.CZ f g, .CZ a b]
    · subst hxn; trivial
    · apply hQ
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

/-! ### Edit lists of pieces -/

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

/-! ### Sequential edits of a list of pieces (each checked on the current list) -/

inductive Ed where
  | p (s : Site)
  | x (s : SiteX)
  deriving DecidableEq, Repr, Inhabited

def Ed.k : Ed → Nat
  | .p s => s.k
  | .x s => s.k

def Ed.ok : Ed → Program → Bool
  | .p s, Y => s.ok Y
  | .x s, Y => s.ok Y

def Ed.edit : Ed → Program → Program
  | .p s, Y => s.edit Y
  | .x s, Y => s.edit Y

theorem Ed.cut (e : Ed) (Y : Program) (h : e.ok Y = true) : CutM (e.edit Y) Y 1 := by
  cases e with
  | p s => exact cutM_readout h
  | x s => exact cutM_readoutX h

def applyEd (L : List Program) (e : Ed) : List Program := L.set e.k (e.edit (L.getD e.k []))

def edits : List Program → List Ed → List Program
  | L, [] => L
  | L, e :: es => edits (applyEd L e) es

def editsOK : List Program → List Ed → Bool
  | _, [] => true
  | L, e :: es => decide (e.k < L.length) && e.ok (L.getD e.k []) && editsOK (applyEd L e) es

theorem edits_cut : ∀ (es : List Ed) (L : List Program), editsOK L es = true →
    CutM (edits L es).flatten L.flatten es.length
  | [], L, _ => CutM.refl _
  | e :: es, L, h => by
    simp only [editsOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hk, hok⟩, hrest⟩ := h
    have h1 : CutM (applyEd L e).flatten L.flatten 1 := cutM_set hk (Ed.cut e _ hok)
    have h2 := edits_cut es (applyEd L e) hrest
    exact (h2.trans h1).cast (by simp only [List.length_cons])

end ECDSAAdd.Entrant.ReadoutCut

end

section
/-! The block lists of the four W3 walks, stated with `MainM0` definitions only. -/

set_option autoImplicit false

open private ECDSAAdd.Entrant.StairPacket.Shadow20.MergeCut.InteriorEdge.newR
  from ECDSAAdd.Submission.Entrant.MainM0

namespace ECDSAAdd.Entrant.W3_Readout
open ECDSAAdd Arithmetic Challenge
open ECDSAAdd.Entrant.StairPacket
open ECDSAAdd.Entrant.StairPacket.Shadow20.MergeCut (InteriorEdge interiorEdges interiorPrefixF interiorBodyF
  interiorPrefixR interiorBodyR interiorSuffixR forwardSuffixX)

def ePre : List InteriorEdge := interiorEdges.take 1
def eMid : List InteriorEdge := (interiorEdges.drop 1).take 3
def e45 : InteriorEdge := ⟨.short 4, .short 5, 195, 7⟩
def e56 : InteriorEdge := ⟨.short 5, .short 6, 187, 8⟩
def eTo395 : List InteriorEdge := (interiorEdges.drop 5).take 14
def eTo395Tail : List InteriorEdge := (interiorEdges.drop 6).take 13
def eTo425 : List InteriorEdge := interiorEdges.drop 5
def eTo425Tail : List InteriorEdge := interiorEdges.drop 6

def t395F_L1 : List Program :=
  interiorPrefixF true ++ ePre.flatMap (fun e => e.newF ++ interiorBodyF true e.right)

def t395F_L2 : List Program :=
  [Shadow7.routed ⟨5, by decide⟩ 1 14] ++ eTo395.flatMap (fun e => e.newF ++ interiorBodyF true e.right)

def t395R_L1 : List Program :=
  interiorBodyR true (.end15 1) ++
    eTo395Tail.reverse.flatMap (fun e => e.newR ++ interiorBodyR true e.left) ++
    e56.newR ++ [TickCut.Hosted.unroutedHigh ⟨5, by decide⟩ 1 14]

def t395R_L2 : List Program :=
  interiorBodyR true (.short 1) ++ ePre.reverse.flatMap (fun e => e.newR ++ interiorBodyR true e.left) ++
    interiorSuffixR

def f425F_L1 : List Program :=
  interiorPrefixF false ++ ePre.flatMap (fun e => e.newF ++ interiorBodyF false e.right)

def f425F_L2 : List Program :=
  [Shadow7.routed ⟨5, by decide⟩ 1 14] ++ eTo425.flatMap (fun e => e.newF ++ interiorBodyF false e.right) ++
    forwardSuffixX false

def f425R_L1 : List Program :=
  interiorPrefixR false ++ eTo425Tail.reverse.flatMap (fun e => e.newR ++ interiorBodyR false e.left) ++
    e56.newR ++ [TickCut.Hosted.unroutedHigh ⟨5, by decide⟩ 1 14]

def f425R_L2 : List Program :=
  interiorBodyR false (.short 1) ++ ePre.reverse.flatMap (fun e => e.newR ++ interiorBodyR false e.left) ++
    interiorSuffixR

/-- the blocks of `midSpanRawF d` -/
def midF_L (d : Bool) : List Program :=
  eMid.flatMap (fun e => e.newF ++ interiorBodyF d e.right) ++ e45.newF ++
    [Shadow20.MixedWindow.packW d 120 110, Shadow7.archiveLoadP ⟨4, by decide⟩ d]

/-- the blocks of `midSpanRawR_exact d` -/
def midR_L (d : Bool) : List Program :=
  [Shadow7.archiveRestoreP ⟨4, by decide⟩ d, Shadow20.MixedWindow.unpackW d 120 110] ++
    e45.newR ++ interiorBodyR d (.short 4) ++
    (⟨.short 3, .short 4, 202, 8⟩ : InteriorEdge).newR ++ interiorBodyR d (.short 3) ++
    (⟨.short 2, .short 3, 210, 7⟩ : InteriorEdge).newR ++ interiorBodyR d (.short 2) ++
    (⟨.short 1, .short 2, 217, 8⟩ : InteriorEdge).newR

end ECDSAAdd.Entrant.W3_Readout

end

section
/-! Readout cuts in the W3 walks, checked once per interior edge (the edge pieces do not depend on `d`). -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

open private ECDSAAdd.Entrant.StairPacket.Shadow20.MergeCut.InteriorEdge.newR
  from ECDSAAdd.Submission.Entrant.MainM0

namespace ECDSAAdd.Entrant.StairPacket.Shadow20.MergeCut
open ECDSAAdd ECDSAAdd.Arithmetic ECDSAAdd.Challenge
open ECDSAAdd.Entrant ECDSAAdd.Entrant.StairPacket ECDSAAdd.Entrant.StairPacket.Shadow20
open ECDSAAdd.Entrant.StairPacket.Shadow15End ECDSAAdd.Entrant.StairPacket.Shadow15End.EnterJ15E
open ECDSAAdd.Entrant.StairPacket.Shadow20.MixedWindow425
open ECDSAAdd.Entrant.ReadoutCut
open private fPreCRT fPostCRT fDiscard fRawMatches fApplyCut fLowProgram fPostHasLow
  fLowCut fLowFacts fLowChecked fCut fHead fFused fClose from ECDSAAdd.Submission.Entrant.MainM0

/-- `fLowTransfer` with the CRT prefix of the cut head exposed. -/
theorem rcLowTransferPre (e : InteriorEdge) (h : fLowFacts e) :
    ∃ X : Program, e.left.leaveF = (fPreCRT e.left ++ X) ++ (fE e.c e.loPairs ++ fClose e) := by
  obtain ⟨ok, _, _, low⟩ := h
  obtain ⟨postPrefix, post⟩ := fPostHasLow e.left
  let p := fPreCRT e.left ++ (postPrefix ++ (fLowProgram e.left).take (fLowCut e))
  have lowSplit : fLowProgram e.left =
      (fLowProgram e.left).take (fLowCut e) ++ (fE e.c e.loPairs ++ fDiscard e.left) := by
    have cut := List.take_append_drop (fLowCut e) (fLowProgram e.left)
    rw [low] at cut
    exact cut.symm
  have before : fPreCRT e.left ++ fPostCRT e.left =
      (p ++ fE e.c e.loPairs) ++ (fDiscard e.left ++ fClose e) := by
    rw [post, lowSplit]
    simp only [p, fClose, List.append_assoc]
  have hRaw := (fRawMatches e.left ok).symm.trans before
  refine ⟨postPrefix ++ (fLowProgram e.left).take (fLowCut e),
    (fApplyCut e.left ok (p ++ fE e.c e.loPairs) hRaw).trans ?_⟩
  exact List.append_assoc p (fE e.c e.loPairs) (fClose e)

/-- Block `0` of `newF` starts with the CRT prefix of the left window's leave program. -/
theorem rcNewF_blk0 (e : InteriorEdge) (he : e ∈ interiorEdges) :
    ∃ X : Program, e.newF.getD 0 [] = fPreCRT e.left ++ X := by
  have facts : fLowFacts e := of_decide_eq_true (List.all_eq_true.mp fLowChecked e he)
  have keptLen := facts.2.1
  obtain ⟨X, shape⟩ := rcLowTransferPre e facts
  have cut : fCut e = (fPreCRT e.left ++ X).length := by
    simp only [fCut, shape, List.length_append, keptLen]
    omega
  have hHead : fHead e = fPreCRT e.left ++ X := by
    unfold fHead
    rw [cut, shape]
    exact List.take_left' rfl
  refine ⟨X ++ (fFused e ++ fClose e), ?_⟩
  show fHead e ++ (fFused e ++ fClose e) = _
  rw [hHead, List.append_assoc]

theorem rcNewF_blk0_take (e : InteriorEdge) (he : e ∈ interiorEdges) (n : Nat)
    (hn : ((fPreCRT e.left).take n).length = n) :
    (e.newF.getD 0 []).take n = (fPreCRT e.left).take n := by
  obtain ⟨X, hX⟩ := rcNewF_blk0 e he
  rw [hX]
  apply List.take_append_of_le_length
  rw [List.length_take] at hn
  omega

/-- The CRT prefix of the left window's leave program (a public name for the kernel checks). -/
def rcPreF (e : InteriorEdge) : Program := fPreCRT e.left

/-- The single readout site of `newF e` (block `0`), checked on the CRT prefix only. -/
theorem rcEditsOK_newF (e : InteriorEdge) (he : e ∈ interiorEdges) (s : Site) (hk : s.k = 0)
    (hlen : ((rcPreF e).take (s.j + 1)).length = s.j + 1)
    (hok : siteOK ((rcPreF e).take (s.j + 1)) s.i s.j s.a s.b s.u s.d s.f s.g = true) :
    editsOK e.newF [Ed.p s] = true := by
  have h0 : siteOK (e.newF.getD 0 []) s.i s.j s.a s.b s.u s.d s.f s.g = true := by
    apply siteOK_of_take
    rw [rcNewF_blk0_take e he _ hlen]
    exact hok
  simp only [editsOK, Ed.k, Ed.ok, Site.ok, hk, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨by simp [InteriorEdge.newF], h0⟩

end ECDSAAdd.Entrant.StairPacket.Shadow20.MergeCut

namespace ECDSAAdd.Entrant.W3_Readout
open ECDSAAdd Arithmetic Challenge
open ECDSAAdd.Entrant.StairPacket
open ECDSAAdd.Entrant.StairPacket.Shadow20.MergeCut (InteriorEdge interiorEdges interiorPrefixF interiorBodyF
  interiorPrefixR interiorBodyR interiorSuffixR forwardSuffixX)
open ECDSAAdd.Entrant.ReadoutCut

/-! ### Generic composition -/

theorem cutM_flatMap {α : Type} (f g : α → List Program) (n : α → Nat) :
    ∀ (xs : List α), (∀ x ∈ xs, CutM (f x).flatten (g x).flatten (n x)) →
      CutM (xs.flatMap f).flatten (xs.flatMap g).flatten (xs.map n).sum
  | [], _ => by simpa using CutM.refl ([] : Program)
  | x :: xs, h => by
    simp only [List.flatMap_cons, List.flatten_append, List.map_cons, List.sum_cons]
    exact (h x List.mem_cons_self).app (cutM_flatMap f g n xs (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem cutM_appL {A A' B B' : List Program} {n m : Nat} (h1 : CutM A.flatten A'.flatten n)
    (h2 : CutM B.flatten B'.flatten m) : CutM (A ++ B).flatten (A' ++ B').flatten (n + m) := by
  rw [List.flatten_append, List.flatten_append]
  exact h1.app h2

theorem cutM_reflL (A : List Program) : CutM A.flatten A.flatten 0 := CutM.refl _

/-! ### Site tables (block indices relative to the edge's piece list) -/

def tabF : List (InteriorEdge × List Ed) :=
  [((⟨.short 0, .short 1, 225, 7⟩ : InteriorEdge), [Ed.p ⟨0, 169, 210, 1025, 1570, 1571, 1026, 1556, 316⟩]),
   ((⟨.short 1, .short 2, 217, 8⟩ : InteriorEdge), [Ed.p ⟨0, 169, 210, 1017, 1570, 1571, 1018, 1556, 323⟩]),
   ((⟨.short 2, .short 3, 210, 7⟩ : InteriorEdge), [Ed.p ⟨0, 169, 210, 1010, 1570, 1571, 1011, 1556, 331⟩]),
   ((⟨.short 3, .short 4, 202, 8⟩ : InteriorEdge), [Ed.p ⟨0, 169, 210, 1002, 1570, 1571, 1003, 1556, 338⟩]),
   ((⟨.short 4, .short 5, 195, 7⟩ : InteriorEdge), [Ed.p ⟨0, 169, 210, 995, 1570, 1571, 996, 1556, 346⟩]),
   ((⟨.short 5, .short 6, 187, 8⟩ : InteriorEdge), [Ed.p ⟨0, 169, 210, 987, 1570, 1571, 988, 1556, 353⟩]),
   ((⟨.short 6, .short 7, 180, 7⟩ : InteriorEdge), [Ed.p ⟨0, 169, 210, 980, 1570, 1571, 981, 1556, 361⟩]),
   ((⟨.short 7, .wide 0, 172, 10⟩ : InteriorEdge), [Ed.p ⟨0, 169, 210, 972, 1570, 1571, 973, 1556, 368⟩]),
   ((⟨.wide 0, .wide 1, 162, 10⟩ : InteriorEdge), [Ed.p ⟨0, 219, 275, 967, 1575, 1576, 968, 1556, 383⟩]),
   ((⟨.wide 1, .wide 2, 152, 10⟩ : InteriorEdge), [Ed.p ⟨0, 219, 275, 957, 1575, 1576, 958, 1556, 393⟩]),
   ((⟨.wide 2, .wide 3, 142, 10⟩ : InteriorEdge), [Ed.p ⟨0, 219, 275, 947, 1575, 1576, 948, 1556, 403⟩]),
   ((⟨.wide 3, .wide 4, 132, 10⟩ : InteriorEdge), [Ed.p ⟨0, 219, 275, 937, 1575, 1576, 938, 1556, 413⟩]),
   ((⟨.wide 4, .wide 5, 122, 10⟩ : InteriorEdge), [Ed.p ⟨0, 219, 275, 927, 1575, 1576, 928, 1556, 423⟩]),
   ((⟨.wide 5, .wide 6, 112, 10⟩ : InteriorEdge), [Ed.p ⟨0, 219, 275, 917, 1575, 1576, 918, 1556, 433⟩]),
   ((⟨.wide 6, .wide 7, 102, 10⟩ : InteriorEdge), [Ed.p ⟨0, 219, 275, 907, 1575, 1576, 908, 1556, 443⟩]),
   ((⟨.wide 7, .wide 8, 92, 10⟩ : InteriorEdge), [Ed.p ⟨0, 219, 275, 897, 1575, 1576, 898, 1556, 453⟩]),
   ((⟨.wide 8, .wide 9, 82, 10⟩ : InteriorEdge), [Ed.p ⟨0, 219, 275, 887, 1575, 1576, 888, 1556, 463⟩]),
   ((⟨.wide 9, .end15 0, 72, 8⟩ : InteriorEdge), [Ed.p ⟨0, 219, 275, 877, 1575, 1576, 878, 1556, 473⟩]),
   ((⟨.end15 0, .end15 1, 65, 7⟩ : InteriorEdge), [Ed.p ⟨0, 169, 210, 865, 1570, 1571, 866, 1556, 476⟩]),
   ((⟨.end15 1, .end15 2, 57, 8⟩ : InteriorEdge), [Ed.p ⟨0, 169, 210, 857, 1570, 1571, 858, 1556, 483⟩]),
   ((⟨.end15 2, .end15 3, 50, 7⟩ : InteriorEdge), [Ed.p ⟨0, 169, 210, 850, 1570, 1571, 851, 1556, 491⟩])]
/-- sites in `interiorPrefixF d` (its block `0` is `portalC 45`, independent of `d`) -/
def sP : List Ed := [Ed.p ⟨0, 219, 263, 1042, 1569, 1570, 1043, 1804, 318⟩]

def sF (e : InteriorEdge) : List Ed := ((tabF.find? (fun p => p.1 == e)).map Prod.snd).getD []
def newFY (e : InteriorEdge) : List Program := edits e.newF (sF e)
theorem okF_0 : editsOK (⟨.short 0, .short 1, 225, 7⟩ : InteriorEdge).newF (sF ⟨.short 0, .short 1, 225, 7⟩) = true := by
  rw [show sF ⟨.short 0, .short 1, 225, 7⟩ = [Ed.p ⟨0, 169, 210, 1025, 1570, 1571, 1026, 1556, 316⟩] from rfl]
  exact Shadow20.MergeCut.rcEditsOK_newF _ (by decide) _ rfl (by decide +kernel) (by decide +kernel)
theorem okF_1 : editsOK (⟨.short 1, .short 2, 217, 8⟩ : InteriorEdge).newF (sF ⟨.short 1, .short 2, 217, 8⟩) = true := by
  rw [show sF ⟨.short 1, .short 2, 217, 8⟩ = [Ed.p ⟨0, 169, 210, 1017, 1570, 1571, 1018, 1556, 323⟩] from rfl]
  exact Shadow20.MergeCut.rcEditsOK_newF _ (by decide) _ rfl (by decide +kernel) (by decide +kernel)
theorem okF_2 : editsOK (⟨.short 2, .short 3, 210, 7⟩ : InteriorEdge).newF (sF ⟨.short 2, .short 3, 210, 7⟩) = true := by
  rw [show sF ⟨.short 2, .short 3, 210, 7⟩ = [Ed.p ⟨0, 169, 210, 1010, 1570, 1571, 1011, 1556, 331⟩] from rfl]
  exact Shadow20.MergeCut.rcEditsOK_newF _ (by decide) _ rfl (by decide +kernel) (by decide +kernel)
theorem okF_3 : editsOK (⟨.short 3, .short 4, 202, 8⟩ : InteriorEdge).newF (sF ⟨.short 3, .short 4, 202, 8⟩) = true := by
  rw [show sF ⟨.short 3, .short 4, 202, 8⟩ = [Ed.p ⟨0, 169, 210, 1002, 1570, 1571, 1003, 1556, 338⟩] from rfl]
  exact Shadow20.MergeCut.rcEditsOK_newF _ (by decide) _ rfl (by decide +kernel) (by decide +kernel)
theorem okF_4 : editsOK (⟨.short 4, .short 5, 195, 7⟩ : InteriorEdge).newF (sF ⟨.short 4, .short 5, 195, 7⟩) = true := by
  rw [show sF ⟨.short 4, .short 5, 195, 7⟩ = [Ed.p ⟨0, 169, 210, 995, 1570, 1571, 996, 1556, 346⟩] from rfl]
  exact Shadow20.MergeCut.rcEditsOK_newF _ (by decide) _ rfl (by decide +kernel) (by decide +kernel)
theorem okF_5 : editsOK (⟨.short 5, .short 6, 187, 8⟩ : InteriorEdge).newF (sF ⟨.short 5, .short 6, 187, 8⟩) = true := by
  rw [show sF ⟨.short 5, .short 6, 187, 8⟩ = [Ed.p ⟨0, 169, 210, 987, 1570, 1571, 988, 1556, 353⟩] from rfl]
  exact Shadow20.MergeCut.rcEditsOK_newF _ (by decide) _ rfl (by decide +kernel) (by decide +kernel)
theorem okF_6 : editsOK (⟨.short 6, .short 7, 180, 7⟩ : InteriorEdge).newF (sF ⟨.short 6, .short 7, 180, 7⟩) = true := by
  rw [show sF ⟨.short 6, .short 7, 180, 7⟩ = [Ed.p ⟨0, 169, 210, 980, 1570, 1571, 981, 1556, 361⟩] from rfl]
  exact Shadow20.MergeCut.rcEditsOK_newF _ (by decide) _ rfl (by decide +kernel) (by decide +kernel)
theorem okF_7 : editsOK (⟨.short 7, .wide 0, 172, 10⟩ : InteriorEdge).newF (sF ⟨.short 7, .wide 0, 172, 10⟩) = true := by
  rw [show sF ⟨.short 7, .wide 0, 172, 10⟩ = [Ed.p ⟨0, 169, 210, 972, 1570, 1571, 973, 1556, 368⟩] from rfl]
  exact Shadow20.MergeCut.rcEditsOK_newF _ (by decide) _ rfl (by decide +kernel) (by decide +kernel)
theorem okF_8 : editsOK (⟨.wide 0, .wide 1, 162, 10⟩ : InteriorEdge).newF (sF ⟨.wide 0, .wide 1, 162, 10⟩) = true := by
  rw [show sF ⟨.wide 0, .wide 1, 162, 10⟩ = [Ed.p ⟨0, 219, 275, 967, 1575, 1576, 968, 1556, 383⟩] from rfl]
  exact Shadow20.MergeCut.rcEditsOK_newF _ (by decide) _ rfl (by decide +kernel) (by decide +kernel)
theorem okF_9 : editsOK (⟨.wide 1, .wide 2, 152, 10⟩ : InteriorEdge).newF (sF ⟨.wide 1, .wide 2, 152, 10⟩) = true := by
  rw [show sF ⟨.wide 1, .wide 2, 152, 10⟩ = [Ed.p ⟨0, 219, 275, 957, 1575, 1576, 958, 1556, 393⟩] from rfl]
  exact Shadow20.MergeCut.rcEditsOK_newF _ (by decide) _ rfl (by decide +kernel) (by decide +kernel)
theorem okF_10 : editsOK (⟨.wide 2, .wide 3, 142, 10⟩ : InteriorEdge).newF (sF ⟨.wide 2, .wide 3, 142, 10⟩) = true := by
  rw [show sF ⟨.wide 2, .wide 3, 142, 10⟩ = [Ed.p ⟨0, 219, 275, 947, 1575, 1576, 948, 1556, 403⟩] from rfl]
  exact Shadow20.MergeCut.rcEditsOK_newF _ (by decide) _ rfl (by decide +kernel) (by decide +kernel)
theorem okF_11 : editsOK (⟨.wide 3, .wide 4, 132, 10⟩ : InteriorEdge).newF (sF ⟨.wide 3, .wide 4, 132, 10⟩) = true := by
  rw [show sF ⟨.wide 3, .wide 4, 132, 10⟩ = [Ed.p ⟨0, 219, 275, 937, 1575, 1576, 938, 1556, 413⟩] from rfl]
  exact Shadow20.MergeCut.rcEditsOK_newF _ (by decide) _ rfl (by decide +kernel) (by decide +kernel)
theorem okF_12 : editsOK (⟨.wide 4, .wide 5, 122, 10⟩ : InteriorEdge).newF (sF ⟨.wide 4, .wide 5, 122, 10⟩) = true := by
  rw [show sF ⟨.wide 4, .wide 5, 122, 10⟩ = [Ed.p ⟨0, 219, 275, 927, 1575, 1576, 928, 1556, 423⟩] from rfl]
  exact Shadow20.MergeCut.rcEditsOK_newF _ (by decide) _ rfl (by decide +kernel) (by decide +kernel)
theorem okF_13 : editsOK (⟨.wide 5, .wide 6, 112, 10⟩ : InteriorEdge).newF (sF ⟨.wide 5, .wide 6, 112, 10⟩) = true := by
  rw [show sF ⟨.wide 5, .wide 6, 112, 10⟩ = [Ed.p ⟨0, 219, 275, 917, 1575, 1576, 918, 1556, 433⟩] from rfl]
  exact Shadow20.MergeCut.rcEditsOK_newF _ (by decide) _ rfl (by decide +kernel) (by decide +kernel)
theorem okF_14 : editsOK (⟨.wide 6, .wide 7, 102, 10⟩ : InteriorEdge).newF (sF ⟨.wide 6, .wide 7, 102, 10⟩) = true := by
  rw [show sF ⟨.wide 6, .wide 7, 102, 10⟩ = [Ed.p ⟨0, 219, 275, 907, 1575, 1576, 908, 1556, 443⟩] from rfl]
  exact Shadow20.MergeCut.rcEditsOK_newF _ (by decide) _ rfl (by decide +kernel) (by decide +kernel)
theorem okF_15 : editsOK (⟨.wide 7, .wide 8, 92, 10⟩ : InteriorEdge).newF (sF ⟨.wide 7, .wide 8, 92, 10⟩) = true := by
  rw [show sF ⟨.wide 7, .wide 8, 92, 10⟩ = [Ed.p ⟨0, 219, 275, 897, 1575, 1576, 898, 1556, 453⟩] from rfl]
  exact Shadow20.MergeCut.rcEditsOK_newF _ (by decide) _ rfl (by decide +kernel) (by decide +kernel)
theorem okF_16 : editsOK (⟨.wide 8, .wide 9, 82, 10⟩ : InteriorEdge).newF (sF ⟨.wide 8, .wide 9, 82, 10⟩) = true := by
  rw [show sF ⟨.wide 8, .wide 9, 82, 10⟩ = [Ed.p ⟨0, 219, 275, 887, 1575, 1576, 888, 1556, 463⟩] from rfl]
  exact Shadow20.MergeCut.rcEditsOK_newF _ (by decide) _ rfl (by decide +kernel) (by decide +kernel)
theorem okF_17 : editsOK (⟨.wide 9, .end15 0, 72, 8⟩ : InteriorEdge).newF (sF ⟨.wide 9, .end15 0, 72, 8⟩) = true := by
  rw [show sF ⟨.wide 9, .end15 0, 72, 8⟩ = [Ed.p ⟨0, 219, 275, 877, 1575, 1576, 878, 1556, 473⟩] from rfl]
  exact Shadow20.MergeCut.rcEditsOK_newF _ (by decide) _ rfl (by decide +kernel) (by decide +kernel)
theorem okF_18 : editsOK (⟨.end15 0, .end15 1, 65, 7⟩ : InteriorEdge).newF (sF ⟨.end15 0, .end15 1, 65, 7⟩) = true := by
  rw [show sF ⟨.end15 0, .end15 1, 65, 7⟩ = [Ed.p ⟨0, 169, 210, 865, 1570, 1571, 866, 1556, 476⟩] from rfl]
  exact Shadow20.MergeCut.rcEditsOK_newF _ (by decide) _ rfl (by decide +kernel) (by decide +kernel)
theorem okF_19 : editsOK (⟨.end15 1, .end15 2, 57, 8⟩ : InteriorEdge).newF (sF ⟨.end15 1, .end15 2, 57, 8⟩) = true := by
  rw [show sF ⟨.end15 1, .end15 2, 57, 8⟩ = [Ed.p ⟨0, 169, 210, 857, 1570, 1571, 858, 1556, 483⟩] from rfl]
  exact Shadow20.MergeCut.rcEditsOK_newF _ (by decide) _ rfl (by decide +kernel) (by decide +kernel)
theorem okF_20 : editsOK (⟨.end15 2, .end15 3, 50, 7⟩ : InteriorEdge).newF (sF ⟨.end15 2, .end15 3, 50, 7⟩) = true := by
  rw [show sF ⟨.end15 2, .end15 3, 50, 7⟩ = [Ed.p ⟨0, 169, 210, 850, 1570, 1571, 851, 1556, 491⟩] from rfl]
  exact Shadow20.MergeCut.rcEditsOK_newF _ (by decide) _ rfl (by decide +kernel) (by decide +kernel)
theorem okF : ∀ e ∈ interiorEdges, editsOK e.newF (sF e) = true := by
  intro e he
  simp only [interiorEdges, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [okF_0, okF_1, okF_2, okF_3, okF_4, okF_5, okF_6, okF_7, okF_8, okF_9, okF_10, okF_11, okF_12, okF_13, okF_14, okF_15, okF_16, okF_17, okF_18, okF_19, okF_20]
theorem okP (d : Bool) : editsOK (interiorPrefixF d) sP = true := by cases d <;> decide +kernel

theorem newFY_cut (e : InteriorEdge) (he : e ∈ interiorEdges) :
    CutM (newFY e).flatten e.newF.flatten (sF e).length := edits_cut _ _ (okF e he)

def edgesFY (d : Bool) (es : List InteriorEdge) : List Program :=
  es.flatMap (fun e => newFY e ++ interiorBodyF d e.right)

def nF (es : List InteriorEdge) : Nat := (es.map (fun e => (sF e).length)).sum
theorem edgesFY_cut (d : Bool) (es : List InteriorEdge) (hs : ∀ e ∈ es, e ∈ interiorEdges) :
    CutM (edgesFY d es).flatten (es.flatMap (fun e => e.newF ++ interiorBodyF d e.right)).flatten (nF es) :=
  cutM_flatMap _ _ _ es (fun e he => ((cutM_appL (newFY_cut e (hs e he)) (cutM_reflL _))).cast (by omega))

/-! ### Membership of the walk edge lists -/

theorem mem_pre : ∀ e ∈ ePre, e ∈ interiorEdges := fun _ h => List.mem_of_mem_take h
theorem mem_mid : ∀ e ∈ eMid, e ∈ interiorEdges := fun _ h => List.mem_of_mem_drop (List.mem_of_mem_take h)
theorem mem_to395 : ∀ e ∈ eTo395, e ∈ interiorEdges :=
  fun _ h => List.mem_of_mem_drop (List.mem_of_mem_take h)
theorem mem_to395TailR : ∀ e ∈ eTo395Tail.reverse, e ∈ interiorEdges :=
  fun _ h => List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_reverse.mp h))
theorem mem_to425 : ∀ e ∈ eTo425, e ∈ interiorEdges := fun _ h => List.mem_of_mem_drop h
theorem mem_to425TailR : ∀ e ∈ eTo425Tail.reverse, e ∈ interiorEdges :=
  fun _ h => List.mem_of_mem_drop (List.mem_reverse.mp h)
theorem mem_preR : ∀ e ∈ ePre.reverse, e ∈ interiorEdges :=
  fun _ h => List.mem_of_mem_take (List.mem_reverse.mp h)
theorem mem_e45 : e45 ∈ interiorEdges := by decide
theorem mem_e56 : e56 ∈ interiorEdges := by decide
theorem mem_e34 : (⟨.short 3, .short 4, 202, 8⟩ : InteriorEdge) ∈ interiorEdges := by decide
theorem mem_e23 : (⟨.short 2, .short 3, 210, 7⟩ : InteriorEdge) ∈ interiorEdges := by decide
theorem mem_e12 : (⟨.short 1, .short 2, 217, 8⟩ : InteriorEdge) ∈ interiorEdges := by decide

/-! ### The edited walk block lists -/

def t395F_L1Y : List Program := edits (interiorPrefixF true) sP ++ edgesFY true ePre
def t395F_L2Y : List Program := [Shadow7.routed ⟨5, by decide⟩ 1 14] ++ edgesFY true eTo395
def f425F_L1Y : List Program := edits (interiorPrefixF false) sP ++ edgesFY false ePre
def f425F_L2Y : List Program :=
  [Shadow7.routed ⟨5, by decide⟩ 1 14] ++ edgesFY false eTo425 ++ forwardSuffixX false
def midF_LY (d : Bool) : List Program :=
  edgesFY d eMid ++ newFY e45 ++ [Shadow20.MixedWindow.packW d 120 110, Shadow7.archiveLoadP ⟨4, by decide⟩ d]

/-! ### Cuts of the edited lists -/

theorem t395F_L1Y_cut : CutM t395F_L1Y.flatten t395F_L1.flatten (sP.length + nF ePre) :=
  cutM_appL (edits_cut _ _ (okP true)) (edgesFY_cut true ePre mem_pre)

theorem t395F_L2Y_cut : CutM t395F_L2Y.flatten t395F_L2.flatten (0 + nF eTo395) :=
  cutM_appL (cutM_reflL _) (edgesFY_cut true eTo395 mem_to395)

theorem f425F_L1Y_cut : CutM f425F_L1Y.flatten f425F_L1.flatten (sP.length + nF ePre) :=
  cutM_appL (edits_cut _ _ (okP false)) (edgesFY_cut false ePre mem_pre)

theorem f425F_L2Y_cut : CutM f425F_L2Y.flatten f425F_L2.flatten (0 + nF eTo425 + 0) :=
  cutM_appL (cutM_appL (cutM_reflL _) (edgesFY_cut false eTo425 mem_to425)) (cutM_reflL _)

theorem midF_LY_cut (d : Bool) : CutM (midF_LY d).flatten (midF_L d).flatten (nF eMid + (sF e45).length + 0) :=
  cutM_appL (cutM_appL (edgesFY_cut d eMid mem_mid) (newFY_cut e45 mem_e45)) (cutM_reflL _)

end ECDSAAdd.Entrant.W3_Readout

end
