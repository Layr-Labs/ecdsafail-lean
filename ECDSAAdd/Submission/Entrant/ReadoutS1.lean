import ECDSAAdd.Submission.Entrant.ReadoutLib
open ECDSAAdd

/-! Kernel checks of the readout sites (part 1). -/

namespace ECDSAAdd.Entrant.StairPacket.Readout
open ECDSAAdd Challenge
set_option maxRecDepth 100000

theorem ok0 : Site.ok ⟨0, 219, 263, 4629, 5412, 5413, 4886, 5647, 4417⟩ (LP.getD 0 []) = true := by decide +kernel

theorem ok5 : Site.ok ⟨5, 169, 210, 241, 5413, 5414, 242, 5399, 4415⟩ (LP.getD 5 []) = true := by decide +kernel

theorem ok11 : Site.ok ⟨11, 169, 210, 233, 5413, 5414, 234, 5399, 4422⟩ (LP.getD 11 []) = true := by decide +kernel

theorem ok17 : Site.ok ⟨17, 169, 210, 226, 5413, 5414, 227, 5399, 4430⟩ (LP.getD 17 []) = true := by decide +kernel

theorem ok23 : Site.ok ⟨23, 169, 210, 218, 5413, 5414, 219, 5399, 4437⟩ (LP.getD 23 []) = true := by decide +kernel

theorem ok29 : Site.ok ⟨29, 169, 210, 211, 5413, 5414, 212, 5399, 4445⟩ (LP.getD 29 []) = true := by decide +kernel

theorem ok35 : Site.ok ⟨35, 169, 210, 203, 5413, 5414, 204, 5399, 4452⟩ (LP.getD 35 []) = true := by decide +kernel

theorem ok41 : Site.ok ⟨41, 169, 210, 196, 5413, 5414, 197, 5399, 4460⟩ (LP.getD 41 []) = true := by decide +kernel

theorem ok47 : Site.ok ⟨47, 169, 210, 188, 5413, 5414, 189, 5399, 4467⟩ (LP.getD 47 []) = true := by decide +kernel

theorem ok53 : Site.ok ⟨53, 219, 275, 183, 5418, 5419, 184, 5399, 4482⟩ (LP.getD 53 []) = true := by decide +kernel

theorem ok60 : Site.ok ⟨60, 219, 275, 173, 5418, 5419, 174, 5399, 4492⟩ (LP.getD 60 []) = true := by decide +kernel

theorem ok67 : Site.ok ⟨67, 219, 275, 163, 5418, 5419, 164, 5399, 4502⟩ (LP.getD 67 []) = true := by decide +kernel

end ECDSAAdd.Entrant.StairPacket.Readout
