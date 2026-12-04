import ECDSAAdd.Submission.Entrant.ReadoutLibX
import ECDSAAdd.Submission.Entrant.ReadoutS4
open ECDSAAdd

/-! Kernel checks of the X-readout sites of the backward walk before the square (`LRW`) and of the X-readout site in `unleaveXE5_h31` inside `lbR`. -/

namespace ECDSAAdd.Entrant.StairPacket.Readout
open ECDSAAdd Challenge
set_option maxRecDepth 100000

theorem okW5 : SiteX.ok ⟨5, 314, 321, 327, 43, 5405, 5406, 44, 5399, 4597⟩ (LRW.getD 5 []) = true := by decide +kernel

theorem okW11 : SiteX.ok ⟨11, 373, 383, 392, 53, 5408, 5409, 54, 5399, 4592⟩ (LRW.getD 11 []) = true := by decide +kernel

theorem okW17 : SiteX.ok ⟨17, 421, 430, 438, 60, 5407, 5408, 61, 5399, 4584⟩ (LRW.getD 17 []) = true := by decide +kernel

theorem okW23 : SiteX.ok ⟨23, 478, 488, 497, 68, 5408, 5409, 69, 5399, 4577⟩ (LRW.getD 23 []) = true := by decide +kernel

theorem okW29 : SiteX.ok ⟨29, 526, 535, 543, 75, 5407, 5408, 76, 5399, 4569⟩ (LRW.getD 29 []) = true := by decide +kernel

theorem okW36 : SiteX.ok ⟨36, 594, 604, 613, 83, 5408, 5409, 84, 5399, 4562⟩ (LRW.getD 36 []) = true := by decide +kernel

theorem okW43 : SiteX.ok ⟨43, 666, 678, 689, 95, 5410, 5411, 96, 5399, 4554⟩ (LRW.getD 43 []) = true := by decide +kernel

theorem okW50 : SiteX.ok ⟨50, 736, 748, 759, 105, 5410, 5411, 106, 5399, 4544⟩ (LRW.getD 50 []) = true := by decide +kernel

theorem okW57 : SiteX.ok ⟨57, 806, 818, 829, 115, 5410, 5411, 116, 5399, 4534⟩ (LRW.getD 57 []) = true := by decide +kernel

theorem okW64 : SiteX.ok ⟨64, 872, 884, 895, 125, 5410, 5411, 126, 5399, 4524⟩ (LRW.getD 64 []) = true := by decide +kernel

theorem okW71 : SiteX.ok ⟨71, 942, 954, 965, 135, 5410, 5411, 136, 5399, 4514⟩ (LRW.getD 71 []) = true := by decide +kernel

theorem okW78 : SiteX.ok ⟨78, 939, 951, 962, 145, 5410, 5411, 146, 5399, 4504⟩ (LRW.getD 78 []) = true := by decide +kernel

theorem okW85 : SiteX.ok ⟨85, 869, 881, 892, 155, 5410, 5411, 156, 5399, 4494⟩ (LRW.getD 85 []) = true := by decide +kernel

theorem okW92 : SiteX.ok ⟨92, 806, 818, 829, 165, 5410, 5411, 166, 5399, 4484⟩ (LRW.getD 92 []) = true := by decide +kernel

theorem okW99 : SiteX.ok ⟨99, 736, 748, 759, 175, 5410, 5411, 176, 5399, 4474⟩ (LRW.getD 99 []) = true := by decide +kernel

theorem okW105 : SiteX.ok ⟨105, 651, 663, 674, 185, 5410, 5411, 186, 5399, 4464⟩ (LRW.getD 105 []) = true := by decide +kernel

theorem okW111 : SiteX.ok ⟨111, 592, 601, 609, 190, 5407, 5408, 191, 5399, 4454⟩ (LRW.getD 111 []) = true := by decide +kernel

theorem okW117 : SiteX.ok ⟨117, 544, 554, 563, 198, 5408, 5409, 199, 5399, 4447⟩ (LRW.getD 117 []) = true := by decide +kernel

theorem okW123 : SiteX.ok ⟨123, 487, 496, 504, 205, 5407, 5408, 206, 5399, 4439⟩ (LRW.getD 123 []) = true := by decide +kernel

theorem okW129 : SiteX.ok ⟨129, 439, 449, 458, 213, 5408, 5409, 214, 5399, 4432⟩ (LRW.getD 129 []) = true := by decide +kernel

theorem okW135 : SiteX.ok ⟨135, 382, 391, 399, 220, 5407, 5408, 221, 5399, 4424⟩ (LRW.getD 135 []) = true := by decide +kernel

theorem okW141 : SiteX.ok ⟨141, 334, 344, 353, 228, 5408, 5409, 229, 5399, 4417⟩ (LRW.getD 141 []) = true := by decide +kernel

theorem okW147 : SiteX.ok ⟨147, 277, 286, 294, 235, 5407, 5408, 236, 5399, 4409⟩ (LRW.getD 147 []) = true := by decide +kernel

def lbX : Program := readAtX lbR 3748 3758 3767 41 5408 42 5399 4605

theorem okLBX : siteOKX lbR 3748 3758 3767 41 5408 5409 42 5399 4605 = true := by decide +kernel

theorem cutLBX : CutM lbX lbR 1 := cutM_readoutX okLBX

end ECDSAAdd.Entrant.StairPacket.Readout
