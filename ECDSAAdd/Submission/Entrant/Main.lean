import ECDSAAdd.Submission.Entrant.CarryPortal
open ECDSAAdd

namespace ECDSAAdd.Entrant
def entry : Challenge.Entry := StairPacket.PortalCut.Readout.entry
def bounds : Challenge.Bounds := StairPacket.PortalCut.Readout.bounds
theorem certificate : Challenge.Certificate entry bounds := StairPacket.PortalCut.Readout.certificate
end ECDSAAdd.Entrant
