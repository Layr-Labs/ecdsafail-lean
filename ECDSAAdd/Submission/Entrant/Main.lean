import ECDSAAdd.Submission.Entrant.MainW2A
open ECDSAAdd

/-! Entry module: the certificate is proved at the end of `MainW2A` (sections `PortalCut` and `PortalCut.A2`). -/

namespace ECDSAAdd.Entrant
def entry : Challenge.Entry := StairPacket.PortalCut.A2.entryP12
def bounds : Challenge.Bounds := StairPacket.PortalCut.A2.boundsP12
theorem certificate : Challenge.Certificate entry bounds := StairPacket.PortalCut.A2.certificateP12
end ECDSAAdd.Entrant
