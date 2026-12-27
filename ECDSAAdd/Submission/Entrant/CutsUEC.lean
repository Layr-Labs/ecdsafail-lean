import ECDSAAdd.Submission.Entrant.MainCore

/-! # `CutsUEC`: readout-cut (`Sym6Opt`) windows on the UEC-refined multiply stack

Three `−1 T` symbolic cuts, re-derived on `UECWire.multiply_UEC` (the `−1,086 T` unified-erase-chain
refinement of `multiply_Stack_Z`):

* `win410` — the row-410 ten-block exit of `cutRow410Mul_UEC` (`CCX 441 …` → `CX`),
* `win380` — the row-380 ten-block exit of `cutRow380Mul_UEC` (`CCX 426 …` → `CX`),
* `winFP`  — the first-packet / reverse-walk site (`CCX 4494 2 4495` → `CX`).

Each window is a structural sub-program of the stack (`cutRow410Mul_U_split`, `cutRow380Mul_U_split`,
`mulAfterRows_split`), optimised by `Sym6Opt.optProg` and transferred through `ReadoutCut.CutM`
(`cutM_optProg`, `cutM_bkpZ`). The kernel chunk certificates (`optChainOK` runs) live in their own
modules `MulRow410CertU`, `MulRow380CertU` and `WalkCertU`, so that their replay runs in parallel. -/

set_option linter.constructorNameAsVariable false
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 12000000
set_option maxRecDepth 100000

namespace ECDSAAdd.Entrant.CutsUEC

open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open Baselines ControlledPointLayout CompressedPointDialog
open StairPhysicalLayout StairSiteAvoidance Stair44PointMap Stair44Outer StairConcreteAssembly StairPacket
open W4_Q1518_Walk380 W4_Q1518_OuterSquare W4_Q1518_LoanDefs W4_Q1518_ShadowBridge W4_Q1518_Assembly
open W4_Q1518_Late450 W4_Q1518_Late450_Stack Rolling1588Lifetime
open W4_Q1518_ShadowCodec450 W4_Q1518_ShadowCodec450Bridge W4_Q1518_ShadowCodec450Core W4_Q1518_ShadowCodec450Wire
open W4_Q1518_SweepConstGeWire
open ECDSAAdd.Entrant.UnifiedEraseChain
open ECDSAAdd.Entrant.UECWire

open private wires_ren_sub wires_fieldRename_sub wires_exitFieldHosted_Z wires_entryFieldHosted_Z
  from ECDSAAdd.Submission.Entrant.MainCoreB
open private cutRow410Mul_UEC cutRow380Mul_UEC exitHeadSuffix_UEC exitFieldHosted_UEC exitFieldHosted_UEC_ref
  core410To425R_UEC core380To410R_UEC walkTrue380R_UEC archiveSeg450Ext24Mul_UEC
  entryTailPrefix_UEC entryFieldHosted_UEC entryFieldHosted_UEC_ref
  from ECDSAAdd.Submission.Entrant.MainCore

/-! Keep the elaborator from evaluating the (very large) stack programs during unification
(same local irreducibility set as the frontier's `W4_Q1518_SweepConstGeWire` section). -/
attribute [local irreducible]
  ECDSAAdd.run ECDSAAdd.wires ECDSAAdd.toffoliCount ECDSAAdd.measurementCount
  Challenge.gateSlots GatePhysical
  pack380BodyG0 unpack380BodyG0_S pack410BodyG0 unpack410BodyG0_S
  pack425BodyG0 unpack425BodyG0 pack450BodyG0 unpack450BodyG0
  pack380BodyG0_Z unpack380BodyG0_Z pack410BodyG0_Z unpack410BodyG0_Z
  pack425BodyG0_Z unpack425BodyG0_Z pack450BodyG0_Z unpack450BodyG0_Z
  group75SignExt24 moveF3_380_in moveF3_380_out core380To410F_S core380To410R_S
  move132To102Full move102To132Full row380PacketsDiv row380PacketsMul
  core410To425F_S core410To425R_S move102To87Full move87To102Full
  preCore450Div_S postCore450Mul_S move87To62Full move62To87Full
  e138Placed450 archivePacketsExt24F archivePacketsExt24R
  cutRowHighDiv_PC cutRowHighMul_PC forwardLastExt24_PC reverseLastExt24_PC
  firstPacketQ1518 FourScratchWindow.clearProgram FourScratchWindow.unprefix
  setupOpen100 StairSchedule.hostedX WindowParityCaller.signWin
  entryLowSuffix_Stack exitLowPrefix_Stack WindowFieldParity.setup
  core410To425R_UEC core380To410R_UEC walkTrue380R_UEC archiveSeg450Ext24Mul_UEC
  exitHeadSuffix_UEC exitFieldHosted_UEC
  entryTailPrefix_UEC entryFieldHosted_UEC

private theorem renameProgram_app_z (f : Wire → Wire) (A B : Program) :
    renameProgram f (A ++ B) = renameProgram f A ++ renameProgram f B := List.map_append

private theorem fieldRename_app_z (A B : Program) :
    StairSchedule.fieldRename (A ++ B) = StairSchedule.fieldRename A ++ StairSchedule.fieldRename B := by
  simp only [StairSchedule.fieldRename, StairSchedule.parityRename, renameProgram, List.map_append]

private theorem kernelPlace_app_z (A B : Program) :
    kernelPlace (A ++ B) = kernelPlace A ++ kernelPlace B := by
  simp only [kernelPlace, renameProgram, List.map_append]

private theorem phasePlace_app_z (A B : Program) :
    phasePlace (A ++ B) = phasePlace A ++ phasePlace B := by
  simp only [phasePlace, kernelPlace, renameProgram, List.map_append]

def fkpZ (P : Program) : Program := kernelPlace (StairSchedule.fieldRename P)

private theorem cutM_fieldRename {P' P : Program} {n : Nat} (h : ReadoutCut.CutM P' P n) :
    ReadoutCut.CutM (StairSchedule.fieldRename P') (StairSchedule.fieldRename P) n := by
  unfold StairSchedule.fieldRename StairSchedule.parityRename
  exact (h.rename _ HostOB5.hostSwap_injective).rename _ (Equiv.injective _)

private theorem cutM_kernelPlace {P' P : Program} {n : Nat}
    (h : ReadoutCut.CutM P' P n)
    (hdom : wires P ⊆ StairSemanticFinal.callerDomain) :
    ReadoutCut.CutM (kernelPlace P') (kernelPlace P) n := by
  unfold kernelPlace
  have hinj := StairSemanticFinal.wireFn2_injOn_caller layout layout_widths layout_nodup
  exact h.renameOn _ (fun a ha b hb e => hinj a (hdom ha) b (hdom hb) e)

theorem cutM_bkpZ {P' P : Program} {n : Nat}
    (h : ReadoutCut.CutM P' P n)
    (hdom : wires (StairSchedule.fieldRename (renameProgram Prefix1590.borrow P)) ⊆ StairSemanticFinal.callerDomain) :
    ReadoutCut.CutM (bkpZ P') (bkpZ P) n :=
  cutM_kernelPlace (cutM_fieldRename (h.rename _ (Equiv.injective _))) hdom

theorem hdom_of_entryTail {P : Program} (hsub : wires P ⊆ wires entryTailPrefix_UEC) :
    wires (StairSchedule.fieldRename (renameProgram Prefix1590.borrow P)) ⊆ StairSemanticFinal.callerDomain := by
  intro q hq
  have h1 : q ∈ wires (StairSchedule.fieldRename (renameProgram Prefix1590.borrow entryTailPrefix_UEC)) :=
    wires_fieldRename_sub (wires_ren_sub _ hsub) hq
  have h2 : q ∈ wires entryFieldHosted_UEC := by
    unfold entryFieldHosted_UEC
    simp only [fieldRename_app_z, List.append_assoc, wires_append, Finset.mem_union]
    tauto
  have h3 : q ∈ wires entryFieldHosted_Codec450 := wires_entryFieldHosted_Z (entryFieldHosted_UEC_ref.wsub h2)
  have hds := divSites_Codec450
  unfold divRawCodec450 divHeadCodec450 N1Skel.divHeadOf at hds
  apply hds
  simp only [renameProgram_app_z, List.append_assoc, wires_append, Finset.mem_union]
  tauto

def optProg (trk : Wire → Bool) (M : Program) : Program :=
  ECDSAAdd.Entrant.Sym6Opt.optProg trk M [] 0

theorem cutM_optProg (trk : Wire → Bool) (M : Program) (n zC eS : Nat)
    (hm : ECDSAAdd.Entrant.Sym6Opt.optMeta trk M [] 0 0 0 0 = (n, zC, eS))
    (hsl : eS ≤ zC) :
    ReadoutCut.CutM (optProg trk M) M n := by
  have h := ECDSAAdd.Entrant.Sym6Opt.optFwd_props_of_meta trk (optProg trk M) M [] 0 n zC eS rfl hsl hm
  exact ⟨fun s m => ⟨m, h.2.2.2.2.2 (fun _ => false) s m (ECDSAAdd.Entrant.Sym6Opt.envValid_empty trk s.basis)⟩,
    h.2.2.2.2.1, h.2.2.2.1, h.1, le_of_eq h.2.1, h.2.2.1⟩


/-! ## Multiply rows 410 / 380 -/

private def ivLoan24 (d : Nat) : Program :=
  inverseLoan24 d (Q6EndpointCell.ports base (base 2409))

/-- Head of `cellExt24 false d j 3 2`, keeping the first `k` gates of its inverse loan. -/
private def cellHead32 (d j k : Nat) : Program :=
  SW.selW (Rolling1588.s j 3) (base 2409) FrontierSW1591.swapBody ++
  [.CX (Rolling1588.g j 3) (base 2409), .CX (base 2409) (Rolling1588.g j 3)] ++
  renameProgram (Equiv.swap (packetCarryExt24 j) (Rolling1588.g j 3))
    (renameProgram (Equiv.swap (base 719) (Rolling1588.s j 2)) ([.X (base 2409)] ++ (ivLoan24 d).take k))

/-- Tail of `cellExt24 false d j 3 2`: the remaining inverse loan, the loan close and the readout. -/
private def cellTail32 (d j k : Nat) : Program :=
  renameProgram (Equiv.swap (packetCarryExt24 j) (Rolling1588.g j 3))
    (renameProgram (Equiv.swap (base 719) (Rolling1588.s j 2)) ((ivLoan24 d).drop k ++ [.X (base 2409)])) ++
  [.CX (base 2409) (Rolling1588.g j 3), .measureX (base 2409) [] [.Z (Rolling1588.g j 3)]]

private theorem cellExt24_split32 (d j k : Nat) :
    cellExt24 false d j 3 2 = cellHead32 d j k ++ cellTail32 d j k := by
  have hiv : inverseLoan24 d (Q6EndpointCell.ports base (base 2409)) =
      (ivLoan24 d).take k ++ (ivLoan24 d).drop k :=
    (List.take_append_drop k (ivLoan24 d)).symm
  simp only [cellExt24, halfWindowExt24, ControlLoan1589.loanWindow, half760OddLoan24,
    cellHead32, cellTail32, Bool.false_eq_true, ↓reduceIte, renameProgram_app_z, List.append_assoc]
  rw [hiv]
  simp only [renameProgram_app_z, List.append_assoc]

-- Row 410: last packet `hostedPacket24NoEp (hosts1518 87 false) (depth1518 87 false) 82`.
private def pktHead410 : Program :=
  Rolling1588.onPacket 82 (Rolling1588.dp ++ ParityCodec5New.untwist) ++
    (cellExt24 false (depth1518 87 false) 82 4 2 ++ Rolling1588.onPacket 82 Rolling1588.bridge5 ++
      cellExt24 false (depth1518 87 false) 82 3 2 ++ cellExt24 false (depth1518 87 false) 82 4 2 ++
      Rolling1588.onPacket 82 Rolling1588.bridge7inv ++
      cellExt24 false (depth1518 87 false) 82 4 2 ++ cellHead32 (depth1518 87 false) 82 13095)

private def pktTail410 : Program :=
  cellTail32 (depth1518 87 false) 82 13095 ++ Rolling1588.onPacket 82 ParityCodec5New.twist

private theorem basePacket410_split :
    basePacketExt24NoEp (depth1518 87 false) 82 = pktHead410 ++ pktTail410 := by
  unfold basePacketExt24NoEp pktHead410 pktTail410
  rw [cellExt24_split32 (depth1518 87 false) 82 13095]
  simp only [List.append_assoc]

private def hpHead410 : Program :=
  StairLoan.rebindMany (exclusiveRoles68.drop (depth1518 87 false)) (hosts1518 87 false)
    (renameProgram (OB5.sig 511) (renameProgram (shifted (piExt24 82)) pktHead410))

private def hpTail410 : Program :=
  StairLoan.rebindMany (exclusiveRoles68.drop (depth1518 87 false)) (hosts1518 87 false)
    (renameProgram (OB5.sig 511) (renameProgram (shifted (piExt24 82)) pktTail410))

private theorem hp410_split :
    hostedPacket24NoEp (hosts1518 87 false) (depth1518 87 false) 82 = hpHead410 ++ hpTail410 := by
  unfold hostedPacket24NoEp hpHead410 hpTail410
  rw [basePacket410_split]
  simp only [renameProgram_app_z, ECDSAAdd.Entrant.OddStockLockstep.rebindMany_append]

private def pre410 : Program :=
  signErasePay (signPayUpTo 84) ++ oten87_24 83 true ++ hpHead410

def win410 : Program :=
  hpTail410 ++ signBracketPay (signPayUpToOpen 84 82) ++
    unpack425BodyG0_Z ++ move87To102Full ++ core410To425R_UEC.take 1395

private def post410 : Program :=
  core410To425R_UEC.drop 1395 ++ pack410BodyG0_Z

private theorem cutRow410Mul_U_split : cutRow410Mul_UEC = pre410 ++ win410 ++ post410 := by
  have hc : core410To425R_UEC = core410To425R_UEC.take 1395 ++ core410To425R_UEC.drop 1395 :=
    (List.take_append_drop 1395 core410To425R_UEC).symm
  unfold cutRow410Mul_UEC
  rw [hp410_split, hc]
  unfold pre410 win410 post410
  simp only [List.append_assoc]

-- Row 380: last packet group `rowGroupExt24 false 102 false 76 1`.
private def pktHead380 : Program :=
  Rolling1588.onPacket 76 (Rolling1588.dp ++ ParityCodec5New.untwist) ++
    (cellExt24 false (depth1518 102 false) 76 4 2 ++ Rolling1588.onPacket 76 Rolling1588.bridge5 ++
      cellExt24 false (depth1518 102 false) 76 3 2 ++ cellExt24 false (depth1518 102 false) 76 4 2 ++
      Rolling1588.onPacket 76 Rolling1588.bridge7inv ++
      cellExt24 false (depth1518 102 false) 76 4 2 ++ cellHead32 (depth1518 102 false) 76 12888)

private def pktTail380 : Program :=
  cellTail32 (depth1518 102 false) 76 12888 ++
    Rolling1588.onPacket 76 (ParityCodec5New.twist ++ Rolling1588.ep)

private theorem basePacket380_split :
    basePacketExt24 false (depth1518 102 false) 76 = pktHead380 ++ pktTail380 := by
  unfold basePacketExt24 pktHead380 pktTail380
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [cellExt24_split32 (depth1518 102 false) 76 12888]
  simp only [List.append_assoc]

private def rgHead380 : Program :=
  StairLoan.rebindMany (exclusiveRoles68.drop (depth1518 102 false)) (hosts1518 102 false)
    (renameProgram (OB5.sig 511) (renameProgram (shifted (piExt24 76)) pktHead380))

private def rgTail380 : Program :=
  StairLoan.rebindMany (exclusiveRoles68.drop (depth1518 102 false)) (hosts1518 102 false)
    (renameProgram (OB5.sig 511) (renameProgram (shifted (piExt24 76)) pktTail380))

private theorem rg380_split : rowGroupExt24 false 102 false 76 1 = rgHead380 ++ rgTail380 := by
  have hps : PacketSequence.program false (packetExt24 false (depth1518 102 false)) 76 1 =
      packetExt24 false (depth1518 102 false) 76 := rfl
  unfold rowGroupExt24 hostedGroupExt24 placedGroupsExt24 groupsExt24 rgHead380 rgTail380
  rw [hps]
  unfold packetExt24
  rw [basePacket380_split]
  simp only [renameProgram_app_z, ECDSAAdd.Entrant.OddStockLockstep.rebindMany_append]

private def pre380 : Program :=
  signErasePay (signPayUpTo 81) ++ oten102 80 true ++ rowGroupExt24 false 102 false 79 1 ++
    oten102 77 true ++ rgHead380

def win380 : Program :=
  rgTail380 ++ signBracketPay (signPayUpTo 81) ++
    unpack410BodyG0_Z ++ move102To132Full ++ core380To410R_UEC.take 1421

private def post380 : Program :=
  core380To410R_UEC.drop 1421 ++ moveF3_380_out ++ pack380BodyG0_Z

private theorem cutRow380Mul_U_split : cutRow380Mul_UEC = pre380 ++ win380 ++ post380 := by
  have hc : core380To410R_UEC = core380To410R_UEC.take 1421 ++ core380To410R_UEC.drop 1421 :=
    (List.take_append_drop 1421 core380To410R_UEC).symm
  unfold cutRow380Mul_UEC row380PacketsMul
  rw [rg380_split, hc]
  unfold pre380 win380 post380
  simp only [List.append_assoc]

def trkMul410 (w : Wire) : Bool := w == 441 || w == 1051 || w == 1765
def trkMul380 (w : Wire) : Bool := w == 426 || w == 1051 || w == 1570





private def cutRow410Mul_U3 : Program := pre410 ++ optProg trkMul410 win410 ++ post410
private def cutRow380Mul_U3 : Program := pre380 ++ optProg trkMul380 win380 ++ post380

attribute [local irreducible] pre410 win410 post410 optProg in
private theorem cutRow410Mul_Z3_cut (h410 : ECDSAAdd.Entrant.Sym6Opt.optMeta trkMul410 win410 [] 0 0 0 0 = (1, 0, 0)) :
    ReadoutCut.CutM cutRow410Mul_U3 cutRow410Mul_UEC 1 := by
  have hm := h410
  rw [cutRow410Mul_U_split]
  unfold cutRow410Mul_U3
  exact (((ReadoutCut.CutM.refl _).app (cutM_optProg _ _ 1 0 0 hm (by omega))).app
    (ReadoutCut.CutM.refl _)).cast (by omega)

attribute [local irreducible] pre380 win380 post380 optProg in
private theorem cutRow380Mul_Z3_cut (h380 : ECDSAAdd.Entrant.Sym6Opt.optMeta trkMul380 win380 [] 0 0 0 0 = (1, 0, 0)) :
    ReadoutCut.CutM cutRow380Mul_U3 cutRow380Mul_UEC 1 := by
  have hm := h380
  rw [cutRow380Mul_U_split]
  unfold cutRow380Mul_U3
  exact (((ReadoutCut.CutM.refl _).app (cutM_optProg _ _ 1 0 0 hm (by omega))).app
    (ReadoutCut.CutM.refl _)).cast (by omega)

private theorem wires_cutRow410Mul_sub : wires cutRow410Mul_UEC ⊆ wires exitHeadSuffix_UEC := by
  intro q hq
  unfold exitHeadSuffix_UEC
  simp only [List.append_assoc, wires_append, Finset.mem_union]
  tauto

private theorem wires_cutRow380Mul_sub : wires cutRow380Mul_UEC ⊆ wires exitHeadSuffix_UEC := by
  intro q hq
  unfold exitHeadSuffix_UEC
  simp only [List.append_assoc, wires_append, Finset.mem_union]
  tauto

private theorem hdom_of_exitHead {P : Program} (hsub : wires P ⊆ wires exitHeadSuffix_UEC) :
    wires (StairSchedule.fieldRename (renameProgram Prefix1590.borrow P)) ⊆ StairSemanticFinal.callerDomain := by
  intro q hq
  have h1 : q ∈ wires (StairSchedule.fieldRename (renameProgram Prefix1590.borrow exitHeadSuffix_UEC)) :=
    wires_fieldRename_sub (wires_ren_sub _ hsub) hq
  have h2 : q ∈ wires exitFieldHosted_UEC := by
    unfold exitFieldHosted_UEC
    simp only [fieldRename_app_z, List.append_assoc, wires_append, Finset.mem_union]
    tauto
  have h3 : q ∈ wires exitFieldHosted_Codec450 := wires_exitFieldHosted_Z (exitFieldHosted_UEC_ref.wsub h2)
  have hms := mulSites_Codec450 0
  unfold mulRawCodec450 at hms
  apply hms
  simp only [renameProgram_app_z, List.append_assoc, wires_append, Finset.mem_union]
  tauto

private def mulBeforeRows_UEC : Program :=
  mulBeforeExit_UEC ++ KCutStack.tinyMulExit_cut ++
  phasePlace (renameProgram Stair44WalkMap.rest (Shadow7.exitLoadP 450 false ++ Rolling1588TickGap.forward false 451 54)) ++
  phasePlace forwardEnd ++
  kernelPlace (WindowFieldParity.setup ++ StairSchedule.hostedX ++
    StairSchedule.fieldRename exitLowPrefix_Stack ++
    setupOpen100 ++ StairSchedule.hostedX ++ WindowParityCaller.signWin) ++
  bkpZ (reverseLastExt24_PC ++
    cutRowHighMul_PC 22 12 490 500 98 2 ++
    cutRowHighMul_PC 32 22 480 490 96 2 ++
    cutRowHighMul_PC 47 32 465 480 93 3 ++
    cutRowHighMul_PC 62 47 450 465 90 3 ++
    (archivePacketsExt24R ++ archiveSeg450Ext24Mul_UEC))

private def mulAfterRows_UEC (k : Nat) : Program :=
  bkpZ (group75SignExt24 false) ++
  fkpZ (FourScratchWindow.unprefix ++ firstPacketQ1518 false) ++
  phasePlace firstUnpack380Head_Z ++
  phasePlace walkTrue380R_UEC ++
  exitX1518 k

private theorem multiply_UEC_splitRows (k : Nat) :
    multiply_UEC k =
      mulBeforeRows_UEC ++ bkpZ cutRow410Mul_UEC ++ bkpZ cutRow380Mul_UEC ++ mulAfterRows_UEC k := by
  simp only [multiply_UEC, mulAfterExit_UEC, exitFieldHosted_UEC, exitHeadSuffix_UEC,
    mulBeforeRows_UEC, mulAfterRows_UEC, fkpZ, bkpZ,
    kernelPlace_app_z, fieldRename_app_z, renameProgram_app_z, List.append_assoc]

def multiply_U3 (k : Nat) : Program :=
  mulBeforeRows_UEC ++ bkpZ cutRow410Mul_U3 ++ bkpZ cutRow380Mul_U3 ++ mulAfterRows_UEC k

attribute [local irreducible] mulBeforeRows_UEC mulAfterRows_UEC cutRow410Mul_UEC cutRow380Mul_UEC
  cutRow410Mul_U3 cutRow380Mul_U3 bkpZ in
theorem multiply_U3_cut (h410 : ECDSAAdd.Entrant.Sym6Opt.optMeta trkMul410 win410 [] 0 0 0 0 = (1, 0, 0)) (h380 : ECDSAAdd.Entrant.Sym6Opt.optMeta trkMul380 win380 [] 0 0 0 0 = (1, 0, 0)) (k : Nat) :
    ReadoutCut.CutM (multiply_U3 k) (multiply_UEC k) 2 := by
  have h410 : ReadoutCut.CutM (bkpZ cutRow410Mul_U3) (bkpZ cutRow410Mul_UEC) 1 :=
    cutM_bkpZ (cutRow410Mul_Z3_cut h410) (hdom_of_exitHead wires_cutRow410Mul_sub)
  have h380 : ReadoutCut.CutM (bkpZ cutRow380Mul_U3) (bkpZ cutRow380Mul_UEC) 1 :=
    cutM_bkpZ (cutRow380Mul_Z3_cut h380) (hdom_of_exitHead wires_cutRow380Mul_sub)
  rw [multiply_UEC_splitRows]
  unfold multiply_U3
  exact ((((ReadoutCut.CutM.refl _).app h410).app h380).app (ReadoutCut.CutM.refl _)).cast (by omega)

/-! ## First-packet / reverse-walk window -/

def trkFP (w : Wire) : Bool := w == 2 || w == 4495 || w == 4894 || w == 5422

private def fpTailC : Program :=
  StairLoan.rebindMany exclusiveRoles68 (hosts1518 132 false)
    (renameProgram (OB5.sig 511) (renameProgram (shifted (piExt24 0))
      (renameProgram (Equiv.swap (base 768) (base 0))
         (JointOdd1588.paddedD_odd.drop 3396 ++ Rolling1588.triple 2 3 4 Rolling1588.d3) ++
       G0CarryLoan5.restore (base 1028) (base 0) ++ Prefix1590.firstEncode)))

private def fpHeadC : Program :=
  StairLoan.rebindMany exclusiveRoles68 (hosts1518 132 false)
    (renameProgram (OB5.sig 511) (renameProgram (shifted (piExt24 0))
      (Rolling1588.firstDecodeShort ++ G0CarryLoan5.expose (base 1028) (base 0) ++
       renameProgram (Equiv.swap (base 768) (base 0))
        (Rolling1588.triple 3 1 2 Rolling1588.e3short ++
         JointOdd1588.cellOdd false (StairPacket.WindowCallerCosts.oddFirstHalf false) 4 2 ++ Rolling1588.triple 3 1 2 Rolling1588.d3short ++
         Rolling1588.triple 4 1 2 Rolling1588.e3short ++ JointOdd1588.cellOdd false (StairPacket.WindowCallerCosts.oddFirstHalf false) 3 2 ++
         Rolling1588.triple 4 1 2 Rolling1588.d3 ++ Rolling1588.triple 1 3 4 Rolling1588.e3 ++
         JointOdd1588.cellOdd false (StairPacket.WindowCallerCosts.oddFirstHalf false) 2 4 ++ Rolling1588.triple 1 3 4 Rolling1588.d3short ++
         Rolling1588.triple 2 3 4 Rolling1588.e3short ++
         SW.selW (Rolling1588.s 0 1) (base 2409) FrontierSW1591.swapBody ++
         JointOdd1588.paddedD_odd.take 3396))))

def sFP_1 : Program := fkpZ fpTailC
def sFP_2 : Program := phasePlace firstUnpack380Head_Z
def sFP_3 : Program := (phasePlace walkTrue380R_UEC).take 1421
def winFP : Program := sFP_1 ++ (sFP_2 ++ sFP_3)

private theorem fp_split : firstPacketQ1518 false = fpHeadC ++ fpTailC := by
  unfold firstPacketQ1518 placedFirstPacketQ1518 JointOdd1588.firstCoreOdd G0CarryLoan5.program
    JointOdd1588.firstBodyShortOdd JointOdd1588.firstJointBackOdd fpHeadC fpTailC
  simp only [Bool.false_eq_true, ↓reduceIte]
  conv_lhs => rw [← List.take_append_drop 3396 JointOdd1588.paddedD_odd]
  simp only [renameProgram_app_z, ECDSAAdd.Entrant.OddStockLockstep.rebindMany_append, List.append_assoc]

private theorem mulAfterRows_split (k : Nat) :
    mulAfterRows_UEC k = bkpZ (group75SignExt24 false) ++ fkpZ (FourScratchWindow.unprefix ++ fpHeadC) ++
      winFP ++ (phasePlace walkTrue380R_UEC).drop 1421 ++ exitX1518 k := by
  unfold mulAfterRows_UEC winFP sFP_1 sFP_2 sFP_3 fkpZ
  rw [fp_split]
  conv_lhs => rw [← List.take_append_drop 1421 (phasePlace walkTrue380R_UEC)]
  simp only [kernelPlace_app_z, fieldRename_app_z, List.append_assoc]

-- engine combination
theorem optMetaFull_append_eq (trk : Wire → Bool) (A B : Program) (e : ECDSAAdd.Entrant.Sym6Opt.SymEnv)
    (n sT zC eS : Nat) (eA : ECDSAAdd.Entrant.Sym6Opt.SymEnv) (nA tA zA sA : Nat)
    (r : ECDSAAdd.Entrant.Sym6Opt.SymEnv × Nat × Nat × Nat × Nat)
    (hA : ECDSAAdd.Entrant.Sym6Opt.optMetaFull trk A e n sT zC eS = (eA, nA, tA, zA, sA))
    (hB : ECDSAAdd.Entrant.Sym6Opt.optMetaFull trk B eA nA tA zA sA = r) :
    ECDSAAdd.Entrant.Sym6Opt.optMetaFull trk (A ++ B) e n sT zC eS = r := by
  rw [ECDSAAdd.Entrant.Sym6Opt.optMetaFull_append, hA]; exact hB

private def mulAfterRows_U4 (k : Nat) : Program :=
  bkpZ (group75SignExt24 false) ++ fkpZ (FourScratchWindow.unprefix ++ fpHeadC) ++
  optProg trkFP winFP ++ (phasePlace walkTrue380R_UEC).drop 1421 ++ exitX1518 k

attribute [local irreducible] winFP optProg bkpZ fkpZ in
private theorem mulAfterRows_U4_cut (hC : ECDSAAdd.Entrant.Sym6Opt.optMeta trkFP winFP [] 0 0 0 0 = (1, 0, 0)) (k : Nat) :
    ReadoutCut.CutM (mulAfterRows_U4 k) (mulAfterRows_UEC k) 1 := by
  rw [mulAfterRows_split k]
  unfold mulAfterRows_U4
  exact (((((ReadoutCut.CutM.refl _).app (ReadoutCut.CutM.refl _)).app
    (cutM_optProg _ _ 1 0 0 hC (by omega))).app (ReadoutCut.CutM.refl _)).app
    (ReadoutCut.CutM.refl _)).cast (by omega)

def multiply_U4 (k : Nat) : Program :=
  mulBeforeRows_UEC ++ bkpZ cutRow410Mul_U3 ++ bkpZ cutRow380Mul_U3 ++ mulAfterRows_U4 k

attribute [local irreducible] mulBeforeRows_UEC mulAfterRows_UEC mulAfterRows_U4 cutRow410Mul_U3
  cutRow380Mul_U3 bkpZ in
theorem multiply_U4_cut_spec (h410 : ECDSAAdd.Entrant.Sym6Opt.optMeta trkMul410 win410 [] 0 0 0 0 = (1, 0, 0)) (h380 : ECDSAAdd.Entrant.Sym6Opt.optMeta trkMul380 win380 [] 0 0 0 0 = (1, 0, 0)) (hC : ECDSAAdd.Entrant.Sym6Opt.optMeta trkFP winFP [] 0 0 0 0 = (1, 0, 0)) (k : Nat) :
    ReadoutCut.CutM (multiply_U4 k) (multiply_UEC k) 3 := by
  have h1 : ReadoutCut.CutM (multiply_U4 k) (multiply_U3 k) 1 := by
    unfold multiply_U4 multiply_U3
    exact ((((ReadoutCut.CutM.refl _).app (ReadoutCut.CutM.refl _)).app (ReadoutCut.CutM.refl _)).app
      (mulAfterRows_U4_cut hC k)).cast (by omega)
  exact (h1.trans (multiply_U3_cut h410 h380 k)).cast (by omega)

end ECDSAAdd.Entrant.CutsUEC
