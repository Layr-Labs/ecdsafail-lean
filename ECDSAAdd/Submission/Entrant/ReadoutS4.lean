import ECDSAAdd.Submission.Entrant.ReadoutLib
open ECDSAAdd

/-! Kernel checks of four isolated readout sites: the `edge45P_h31` head inside `XDf_P4`, and the `mrg`
pieces `mrgKD` (W1), `mrg LBHp_h31` and `mrg LFp_h31` (both in `midGA_W2A`). -/

namespace ECDSAAdd.Entrant.StairPacket.Readout
open ECDSAAdd Arithmetic Challenge Baselines MappedCompressed Secp256k1 BalancedField DirectSkywalk OB5
open StairConcreteAssembly Stair44Resources StairHostsSchedule Stair44Outer
open ECDSAAdd.Entrant ECDSAAdd.Entrant.StairPacket
open WindowParityCaller WindowFieldCosts W2A_Peephole W2A_Cert SignLoanCore SignLoanCore_h31
open ECDSAAdd.Entrant.StairPacket.OneCtl (mrg)
open ECDSAAdd.Entrant.StairPacket.HeldAnd (Gk Go Gt Gk_app fr_app ren_app)
open PortalCut
set_option maxRecDepth 100000

def kdR : Program := readAt (mrg (KDp_h31.take 2429) 81 RKD_h31) 115 141 5089 4941 5094 4896 4605
def lfR : Program := readAt (mrg LFp_h31 81 RLF_h31) 115 141 41 5408 42 5399 4605
def lbR : Program := readAt (mrg LBHp_h31 5912 RLB_h31) 3364 3429 63 5419 64 5445 4627

theorem okKD : siteOK (mrg (KDp_h31.take 2429) 81 RKD_h31) 115 141 5089 4941 4946 5094 4896 4605 = true := by
  decide +kernel
theorem okLF : siteOK (mrg LFp_h31 81 RLF_h31) 115 141 41 5408 5409 42 5399 4605 = true := by
  decide +kernel
theorem okLB : siteOK (mrg LBHp_h31 5912 RLB_h31) 3364 3429 63 5419 5420 64 5445 4627 = true := by
  decide +kernel

theorem cutKD : CutM kdR (mrg (KDp_h31.take 2429) 81 RKD_h31) 1 := cutM_readout okKD
theorem cutLF : CutM lfR (mrg LFp_h31 81 RLF_h31) 1 := cutM_readout okLF
theorem cutLB : CutM lbR (mrg LBHp_h31 5912 RLB_h31) 1 := cutM_readout okLB

/-! ### The `edge45P_h31` head inside `XDf_P4` -/

def xP (X : Program) : Program :=
  Gk (StairSchedule.fieldRename (renameProgram Prefix1590.borrow (renameProgram TailB2.phiSeg87' X)))

def xH : Program := Shadow20.MergeCut_h31.newF45_h31.headD []

def xA : Program :=
  Gk (StairSchedule.fieldRename (StairLoan.rebindMany StairSchedule.exclusiveRoles (hostPlan.firstPacket true)
      (JointOdd1588.placedFirstPacketOdd WindowCallerCosts.oddFirstHalf true))) ++
    (Gk (StairSchedule.fieldRename FourScratchWindow.clearProgram) ++
      (Gk (StairSchedule.fieldRename (renameProgram Prefix1590.borrow (WindowFieldCosts.group84Sign true ++
        checkpointPrimitives.unpack 87))) ++
       xP (portalCut ++ [TailB3.dropCtl 440 (Shadow20.MixedFredCut425.enter15EC Shadow20.MixedWindow425.e4),
         Shadow15End.routed15E Shadow20.MixedWindow425.e4 0 1, Shadow15End.routed15E Shadow20.MixedWindow425.e4 1 14].flatten)))

def xB : Program :=
  xP ((Shadow20.MergeCut_h31.newF45_h31.tail ++
    [ArchiveE5_h31.archiveLoadE5 true, Shadow10End_h31.routedE5 1 9]).flatten)

theorem xP_app (a b : Program) : xP (a ++ b) = xP a ++ xP b := by
  simp only [xP, ren_app, fr_app, Gk_app]

theorem xdf_split : Gk XDf_P4 = xA ++ (xP xH ++ xB) := by
  have hn : Shadow20.MergeCut_h31.newF45_h31 = xH :: Shadow20.MergeCut_h31.newF45_h31.tail := rfl
  have e1 : coreFHeadOC_P4 = portalCut ++ ([TailB3.dropCtl 440 (Shadow20.MixedFredCut425.enter15EC Shadow20.MixedWindow425.e4),
         Shadow15End.routed15E Shadow20.MixedWindow425.e4 0 1, Shadow15End.routed15E Shadow20.MixedWindow425.e4 1 14].flatten ++
      (xH ++ (Shadow20.MergeCut_h31.newF45_h31.tail ++
    [ArchiveE5_h31.archiveLoadE5 true, Shadow10End_h31.routedE5 1 9]).flatten)) := by
    rw [coreFHeadOC_P4, coreRest]
    conv_lhs => rw [hn]
    simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.cons_append, List.append_assoc, List.nil_append, List.append_nil]
  rw [XDf_P4, e1]
  simp only [xA, xB, ← xP_app]
  simp only [xP, ren_app, fr_app, Gk_app, List.append_assoc]

def xdR : Program := readAt (xP xH) 169 210 5139 4966 0 4896 4605

theorem okXD : siteOK (xP xH) 169 210 5139 4966 4971 0 4896 4605 = true := by decide +kernel

theorem cutXD : CutM xdR (xP xH) 1 := cutM_readout okXD

end ECDSAAdd.Entrant.StairPacket.Readout
