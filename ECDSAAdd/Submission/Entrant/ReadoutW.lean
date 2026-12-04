import ECDSAAdd.Submission.Entrant.Cut16

-- ===== (was ReadoutS2.lean) =====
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


-- ===== (was ReadoutS3.lean) =====
open ECDSAAdd

/-! Kernel checks of the readout sites of the second walk `LQ`.  The 21 edge heads are the same
placed pieces as in `LP`. -/

namespace ECDSAAdd.Entrant.StairPacket.Readout
open ECDSAAdd Challenge
set_option maxRecDepth 100000

theorem okQ0 : Site.ok ⟨0, 219, 263, 4629, 5412, 5413, 4886, 5647, 4417⟩ (LQ.getD 0 []) = true := by
  rw [show LQ.getD 0 [] = LP.getD 0 [] from rfl]; exact ok0

theorem okQ5 : Site.ok ⟨5, 169, 210, 241, 5413, 5414, 242, 5399, 4415⟩ (LQ.getD 5 []) = true := by
  rw [show LQ.getD 5 [] = LP.getD 5 [] from rfl]; exact ok5

theorem okQ11 : Site.ok ⟨11, 169, 210, 233, 5413, 5414, 234, 5399, 4422⟩ (LQ.getD 11 []) = true := by
  rw [show LQ.getD 11 [] = LP.getD 11 [] from rfl]; exact ok11

theorem okQ17 : Site.ok ⟨17, 169, 210, 226, 5413, 5414, 227, 5399, 4430⟩ (LQ.getD 17 []) = true := by
  rw [show LQ.getD 17 [] = LP.getD 17 [] from rfl]; exact ok17

theorem okQ23 : Site.ok ⟨23, 169, 210, 218, 5413, 5414, 219, 5399, 4437⟩ (LQ.getD 23 []) = true := by
  rw [show LQ.getD 23 [] = LP.getD 23 [] from rfl]; exact ok23

theorem okQ29 : Site.ok ⟨29, 169, 210, 211, 5413, 5414, 212, 5399, 4445⟩ (LQ.getD 29 []) = true := by
  rw [show LQ.getD 29 [] = LP.getD 29 [] from rfl]; exact ok29

theorem okQ35 : Site.ok ⟨35, 169, 210, 203, 5413, 5414, 204, 5399, 4452⟩ (LQ.getD 35 []) = true := by
  rw [show LQ.getD 35 [] = LP.getD 35 [] from rfl]; exact ok35

theorem okQ41 : Site.ok ⟨41, 169, 210, 196, 5413, 5414, 197, 5399, 4460⟩ (LQ.getD 41 []) = true := by
  rw [show LQ.getD 41 [] = LP.getD 41 [] from rfl]; exact ok41

theorem okQ47 : Site.ok ⟨47, 169, 210, 188, 5413, 5414, 189, 5399, 4467⟩ (LQ.getD 47 []) = true := by
  rw [show LQ.getD 47 [] = LP.getD 47 [] from rfl]; exact ok47

theorem okQ53 : Site.ok ⟨53, 219, 275, 183, 5418, 5419, 184, 5399, 4482⟩ (LQ.getD 53 []) = true := by
  rw [show LQ.getD 53 [] = LP.getD 53 [] from rfl]; exact ok53

theorem okQ60 : Site.ok ⟨60, 219, 275, 173, 5418, 5419, 174, 5399, 4492⟩ (LQ.getD 60 []) = true := by
  rw [show LQ.getD 60 [] = LP.getD 60 [] from rfl]; exact ok60

theorem okQ67 : Site.ok ⟨67, 219, 275, 163, 5418, 5419, 164, 5399, 4502⟩ (LQ.getD 67 []) = true := by
  rw [show LQ.getD 67 [] = LP.getD 67 [] from rfl]; exact ok67

theorem okQ74 : Site.ok ⟨74, 219, 275, 153, 5418, 5419, 154, 5399, 4512⟩ (LQ.getD 74 []) = true := by
  rw [show LQ.getD 74 [] = LP.getD 74 [] from rfl]; exact ok74

theorem okQ81 : Site.ok ⟨81, 219, 275, 143, 5418, 5419, 144, 5399, 4522⟩ (LQ.getD 81 []) = true := by
  rw [show LQ.getD 81 [] = LP.getD 81 [] from rfl]; exact ok81

theorem okQ88 : Site.ok ⟨88, 219, 275, 133, 5418, 5419, 134, 5399, 4532⟩ (LQ.getD 88 []) = true := by
  rw [show LQ.getD 88 [] = LP.getD 88 [] from rfl]; exact ok88

theorem okQ95 : Site.ok ⟨95, 219, 275, 123, 5418, 5419, 124, 5399, 4542⟩ (LQ.getD 95 []) = true := by
  rw [show LQ.getD 95 [] = LP.getD 95 [] from rfl]; exact ok95

theorem okQ102 : Site.ok ⟨102, 219, 275, 113, 5418, 5419, 114, 5399, 4552⟩ (LQ.getD 102 []) = true := by
  rw [show LQ.getD 102 [] = LP.getD 102 [] from rfl]; exact ok102

theorem okQ109 : Site.ok ⟨109, 219, 275, 103, 5418, 5419, 104, 5399, 4562⟩ (LQ.getD 109 []) = true := by
  rw [show LQ.getD 109 [] = LP.getD 109 [] from rfl]; exact ok109

theorem okQ116 : Site.ok ⟨116, 219, 275, 93, 5418, 5419, 94, 5399, 4572⟩ (LQ.getD 116 []) = true := by
  rw [show LQ.getD 116 [] = LP.getD 116 [] from rfl]; exact ok116

theorem okQ123 : Site.ok ⟨123, 169, 210, 81, 5413, 5414, 82, 5399, 4575⟩ (LQ.getD 123 []) = true := by
  rw [show LQ.getD 123 [] = LP.getD 123 [] from rfl]; exact ok123

theorem okQ129 : Site.ok ⟨129, 169, 210, 73, 5413, 5414, 74, 5399, 4582⟩ (LQ.getD 129 []) = true := by
  rw [show LQ.getD 129 [] = LP.getD 129 [] from rfl]; exact ok129

theorem okQ135 : Site.ok ⟨135, 169, 210, 66, 5413, 5414, 67, 5399, 4590⟩ (LQ.getD 135 []) = true := by
  rw [show LQ.getD 135 [] = LP.getD 135 [] from rfl]; exact ok135

theorem okQ141 : Site.ok ⟨141, 169, 210, 58, 5413, 5414, 59, 5399, 4597⟩ (LQ.getD 141 []) = true := by decide +kernel

theorem okQ147 : Site.ok ⟨147, 169, 210, 51, 5413, 5414, 52, 5399, 4605⟩ (LQ.getD 147 []) = true := by decide +kernel

end ECDSAAdd.Entrant.StairPacket.Readout


-- ===== (was ReadoutS5.lean) =====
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

