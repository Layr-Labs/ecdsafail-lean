import ECDSAAdd.Submission.Entrant.ReadoutLibX
open ECDSAAdd

/-! Kernel checks of the X-readout sites of the backward walk of `postG` (`LR5`). -/

namespace ECDSAAdd.Entrant.StairPacket.Readout
open ECDSAAdd Challenge
set_option maxRecDepth 100000

theorem okR0 : SiteX.ok ⟨0, 373, 383, 392, 53, 5408, 5409, 54, 5399, 4592⟩ (LR5.getD 0 []) = true := by decide +kernel

theorem okR6 : SiteX.ok ⟨6, 421, 430, 438, 60, 5407, 5408, 61, 5399, 4584⟩ (LR5.getD 6 []) = true := by decide +kernel

theorem okR12 : SiteX.ok ⟨12, 478, 488, 497, 68, 5408, 5409, 69, 5399, 4577⟩ (LR5.getD 12 []) = true := by decide +kernel

theorem okR18 : SiteX.ok ⟨18, 526, 535, 543, 75, 5407, 5408, 76, 5399, 4569⟩ (LR5.getD 18 []) = true := by decide +kernel

theorem okR25 : SiteX.ok ⟨25, 594, 604, 613, 83, 5408, 5409, 84, 5399, 4562⟩ (LR5.getD 25 []) = true := by decide +kernel

theorem okR32 : SiteX.ok ⟨32, 666, 678, 689, 95, 5410, 5411, 96, 5399, 4554⟩ (LR5.getD 32 []) = true := by decide +kernel

theorem okR39 : SiteX.ok ⟨39, 736, 748, 759, 105, 5410, 5411, 106, 5399, 4544⟩ (LR5.getD 39 []) = true := by decide +kernel

theorem okR46 : SiteX.ok ⟨46, 806, 818, 829, 115, 5410, 5411, 116, 5399, 4534⟩ (LR5.getD 46 []) = true := by decide +kernel

theorem okR53 : SiteX.ok ⟨53, 872, 884, 895, 125, 5410, 5411, 126, 5399, 4524⟩ (LR5.getD 53 []) = true := by decide +kernel

theorem okR60 : SiteX.ok ⟨60, 942, 954, 965, 135, 5410, 5411, 136, 5399, 4514⟩ (LR5.getD 60 []) = true := by decide +kernel

theorem okR67 : SiteX.ok ⟨67, 939, 951, 962, 145, 5410, 5411, 146, 5399, 4504⟩ (LR5.getD 67 []) = true := by decide +kernel

end ECDSAAdd.Entrant.StairPacket.Readout
