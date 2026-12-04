import ECDSAAdd.Submission.Entrant.ReadoutLib
open ECDSAAdd

/-! Kernel checks of the readout sites (part 2). -/

namespace ECDSAAdd.Entrant.StairPacket.Readout
open ECDSAAdd Challenge
set_option maxRecDepth 100000

theorem ok74 : Site.ok ⟨74, 219, 275, 153, 5418, 5419, 154, 5399, 4512⟩ (LP.getD 74 []) = true := by decide +kernel

theorem ok81 : Site.ok ⟨81, 219, 275, 143, 5418, 5419, 144, 5399, 4522⟩ (LP.getD 81 []) = true := by decide +kernel

theorem ok88 : Site.ok ⟨88, 219, 275, 133, 5418, 5419, 134, 5399, 4532⟩ (LP.getD 88 []) = true := by decide +kernel

theorem ok95 : Site.ok ⟨95, 219, 275, 123, 5418, 5419, 124, 5399, 4542⟩ (LP.getD 95 []) = true := by decide +kernel

theorem ok102 : Site.ok ⟨102, 219, 275, 113, 5418, 5419, 114, 5399, 4552⟩ (LP.getD 102 []) = true := by decide +kernel

theorem ok109 : Site.ok ⟨109, 219, 275, 103, 5418, 5419, 104, 5399, 4562⟩ (LP.getD 109 []) = true := by decide +kernel

theorem ok116 : Site.ok ⟨116, 219, 275, 93, 5418, 5419, 94, 5399, 4572⟩ (LP.getD 116 []) = true := by decide +kernel

theorem ok123 : Site.ok ⟨123, 169, 210, 81, 5413, 5414, 82, 5399, 4575⟩ (LP.getD 123 []) = true := by decide +kernel

theorem ok129 : Site.ok ⟨129, 169, 210, 73, 5413, 5414, 74, 5399, 4582⟩ (LP.getD 129 []) = true := by decide +kernel

theorem ok135 : Site.ok ⟨135, 169, 210, 66, 5413, 5414, 67, 5399, 4590⟩ (LP.getD 135 []) = true := by decide +kernel

theorem ok141 : Site.ok ⟨141, 169, 210, 58, 5413, 5414, 59, 5399, 4597⟩ (LP.getD 141 []) = true := by decide +kernel

end ECDSAAdd.Entrant.StairPacket.Readout
