import ECDSAAdd.Submission.Entrant.ReadoutLibX
import ECDSAAdd.Submission.Entrant.ReadoutS4
open ECDSAAdd

/-! Kernel checks of the X-readout sites in `mrgKM` (`mrg (KMHp_h31.drop 541) 2341 RKM_h31`) and in
`ktEdits`, both in `Z2`. -/

namespace ECDSAAdd.Entrant.StairPacket.Readout
open ECDSAAdd Arithmetic Challenge Baselines
open ECDSAAdd.Entrant ECDSAAdd.Entrant.StairPacket
open WindowParityCaller WindowFieldCosts W2A_Peephole W2A_Cert SignLoanCore SignLoanCore_h31
open ECDSAAdd.Entrant.StairPacket.OneCtl (mrg)
open PortalCut PortalCut.A2
set_option maxRecDepth 100000

def kmX : Program := readAtX (mrg (KMHp_h31.drop 541) 2341 RKM_h31) 180 190 199 5089 4941 5094 4896 4605
def ktX : Program := readAtX ktEdits 9499 9506 9512 5099 4926 5104 4896 4597

theorem okKMX : siteOKX (mrg (KMHp_h31.drop 541) 2341 RKM_h31) 180 190 199 5089 4941 4946 5094 4896 4605 = true := by
  decide +kernel
theorem okKTX : siteOKX ktEdits 9499 9506 9512 5099 4926 4931 5104 4896 4597 = true := by
  decide +kernel

theorem cutKMX : CutM kmX (mrg (KMHp_h31.drop 541) 2341 RKM_h31) 1 := cutM_readoutX okKMX
theorem cutKTX : CutM ktX ktEdits 1 := cutM_readoutX okKTX

end ECDSAAdd.Entrant.StairPacket.Readout
