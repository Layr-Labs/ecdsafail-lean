import ECDSAAdd.Submission.Entrant.OptSquareR34Wire

section
-- Wave4Certificate + OptSquareR34 (negated-R3/R4 Toom-4 square: -88 T, -2323 M, 0 extra qubits)
namespace ECDSAAdd.Entrant

def entry : Challenge.Entry := ECDSAAdd.Entrant.OptSquareR34Wire.entryR34
def bounds : Challenge.Bounds := ECDSAAdd.Entrant.OptSquareR34Wire.boundsR34
theorem certificate : Challenge.Certificate entry bounds := ECDSAAdd.Entrant.OptSquareR34Wire.certificateR34_main

end ECDSAAdd.Entrant
end
