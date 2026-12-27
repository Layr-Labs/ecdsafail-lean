import ECDSAAdd.Submission.Entrant.MainCore
import ECDSAAdd.Submission.Entrant.CutsUEC
import ECDSAAdd.Submission.Entrant.MulCertsU
import ECDSAAdd.Submission.Entrant.CutsUEC2
import ECDSAAdd.Submission.Entrant.DivCertsU

/-! Entrant entry point: the two-cut divide stack `CutsUEC2.divide_U4` (Arch450 and row-410 `Sym6Opt`
readout cuts on `UECWire.divide_UEC`) and the three-cut multiply stack `CutsUEC.multiply_U4`
(row-410, row-380 and first-packet cuts on `multiply_UEC`), with the `OptSquareCFull` squarer.
Toffoli bound `2018424 − 5 = 2018419`. -/

set_option linter.constructorNameAsVariable false
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 12000000

section
namespace ECDSAAdd.Entrant

open ECDSAAdd.Entrant.W4_Q1518_SweepConstGeWire

def entry : Challenge.Entry :=
  N1CertV1aT4.entryOfP CutsUEC2.divide_U4 CutsUEC.multiply_U4 OptSquareCFullWire.squareCFull

def bounds : Challenge.Bounds := ⟨2018419, 1509772, 1518, 72000000⟩

theorem certificate : Challenge.Certificate entry bounds :=
  N1CertV1aT4.certificateP_of CutsUEC2.divide_U4 CutsUEC.multiply_U4
    OptSquareCFullWire.squareCFull OptSquareCFullWire.sqCFull
    (KCutStack.contractsP_of_cutM (by decide)
      (UECWire.contractsUEC OptSquareCFullWire.squareCFull OptSquareCFullWire.sqCFull.odd_ok)
      (CutsUEC2.divide_U4_cut_spec ArchCertU.okArchU_sym6 DivRow410CertU.okD410u_sym6)
      (CutsUEC.multiply_U4_cut_spec MulRow410CertU.okMul410_sym6 MulRow380CertU.okMul380_sym6
        WalkCertU.okFP_sym6))
    bounds (by decide) (by decide) (by decide) (by decide)

end ECDSAAdd.Entrant
end
