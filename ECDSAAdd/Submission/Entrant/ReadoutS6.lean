import ECDSAAdd.Submission.Entrant.ReadoutLibX
open ECDSAAdd

/-! Kernel checks of the X-readout sites of the backward walk of `postG` (`LR5`). -/

namespace ECDSAAdd.Entrant.StairPacket.Readout
open ECDSAAdd Challenge
set_option maxRecDepth 100000

theorem okR74 : SiteX.ok ⟨74, 869, 881, 892, 155, 5410, 5411, 156, 5399, 4494⟩ (LR5.getD 74 []) = true := by decide +kernel

theorem okR81 : SiteX.ok ⟨81, 806, 818, 829, 165, 5410, 5411, 166, 5399, 4484⟩ (LR5.getD 81 []) = true := by decide +kernel

theorem okR88 : SiteX.ok ⟨88, 736, 748, 759, 175, 5410, 5411, 176, 5399, 4474⟩ (LR5.getD 88 []) = true := by decide +kernel

theorem okR94 : SiteX.ok ⟨94, 651, 663, 674, 185, 5410, 5411, 186, 5399, 4464⟩ (LR5.getD 94 []) = true := by decide +kernel

theorem okR100 : SiteX.ok ⟨100, 592, 601, 609, 190, 5407, 5408, 191, 5399, 4454⟩ (LR5.getD 100 []) = true := by decide +kernel

theorem okR106 : SiteX.ok ⟨106, 544, 554, 563, 198, 5408, 5409, 199, 5399, 4447⟩ (LR5.getD 106 []) = true := by decide +kernel

theorem okR112 : SiteX.ok ⟨112, 487, 496, 504, 205, 5407, 5408, 206, 5399, 4439⟩ (LR5.getD 112 []) = true := by decide +kernel

theorem okR118 : SiteX.ok ⟨118, 439, 449, 458, 213, 5408, 5409, 214, 5399, 4432⟩ (LR5.getD 118 []) = true := by decide +kernel

theorem okR124 : SiteX.ok ⟨124, 382, 391, 399, 220, 5407, 5408, 221, 5399, 4424⟩ (LR5.getD 124 []) = true := by decide +kernel

theorem okR130 : SiteX.ok ⟨130, 334, 344, 353, 228, 5408, 5409, 229, 5399, 4417⟩ (LR5.getD 130 []) = true := by decide +kernel

theorem okR136 : SiteX.ok ⟨136, 277, 286, 294, 235, 5407, 5408, 236, 5399, 4409⟩ (LR5.getD 136 []) = true := by decide +kernel

end ECDSAAdd.Entrant.StairPacket.Readout
