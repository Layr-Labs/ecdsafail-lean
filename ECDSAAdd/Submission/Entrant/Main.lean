import ECDSAAdd.Submission.Entrant.ReadoutW

-- ===== (was ReadoutS6.lean) =====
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


-- ===== (was ReadoutS7.lean) =====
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


-- ===== (was Main.lean) =====
open ECDSAAdd

/-! Entry module. 99 readout moves: 23 in the placed forward walk of `preG`, 24 in the forward walk
after the square (`W2_Final`), 22 X-readouts (`readout_localX`) in the backward walk of `postG`, 23 in
the backward walk before the square plus one in `unleaveXE5_h31`, two in `mrgKM`/`ktEdits`, and four isolated ones: the `edge45P_h31` head in `XDf_P4` and the `mrg` pieces `mrgKD`,
`mrg LBHp_h31`, `mrg LFp_h31`.  Library in `ReadoutLib`, kernel `ReadoutLibX`, checks in `ReadoutS1`..`ReadoutS7`,
on top of `PostCut.certificateP16` (module `Cut16`). -/

namespace ECDSAAdd.Entrant.StairPacket.Readout
open ECDSAAdd Arithmetic Challenge Baselines Secp256k1
open ECDSAAdd.Entrant ECDSAAdd.Entrant.StairPacket
open WindowParityCaller WindowFieldCosts W2A_Peephole W2A_Cert SignLoanCore SignLoanCore_h31
open ECDSAAdd.Entrant.StairPacket.HeldAnd (Gk Go Gt)
open PortalCut PortalCut.A2 PostCut
open ECDSAAdd.Entrant.StairPacket.OneCtl (mrg)
open MappedCompressed BalancedField DirectSkywalk OB5
open StairConcreteAssembly Stair44Resources StairHostsSchedule Stair44Outer
set_option maxRecDepth 100000

theorem lp_len : LP.length = 147 := by
  simp only [LP, List.length_map]; decide +kernel

theorem sites_ok : ∀ s ∈ sitesF, s.k < LP.length ∧ s.ok (LP.getD s.k []) = true := by
  have hl := lp_len
  intro s hs
  simp only [sitesF, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst h; exact ⟨by rw [hl]; decide, ok0⟩
  · subst h; exact ⟨by rw [hl]; decide, ok5⟩
  · subst h; exact ⟨by rw [hl]; decide, ok11⟩
  · subst h; exact ⟨by rw [hl]; decide, ok17⟩
  · subst h; exact ⟨by rw [hl]; decide, ok23⟩
  · subst h; exact ⟨by rw [hl]; decide, ok29⟩
  · subst h; exact ⟨by rw [hl]; decide, ok35⟩
  · subst h; exact ⟨by rw [hl]; decide, ok41⟩
  · subst h; exact ⟨by rw [hl]; decide, ok47⟩
  · subst h; exact ⟨by rw [hl]; decide, ok53⟩
  · subst h; exact ⟨by rw [hl]; decide, ok60⟩
  · subst h; exact ⟨by rw [hl]; decide, ok67⟩
  · subst h; exact ⟨by rw [hl]; decide, ok74⟩
  · subst h; exact ⟨by rw [hl]; decide, ok81⟩
  · subst h; exact ⟨by rw [hl]; decide, ok88⟩
  · subst h; exact ⟨by rw [hl]; decide, ok95⟩
  · subst h; exact ⟨by rw [hl]; decide, ok102⟩
  · subst h; exact ⟨by rw [hl]; decide, ok109⟩
  · subst h; exact ⟨by rw [hl]; decide, ok116⟩
  · subst h; exact ⟨by rw [hl]; decide, ok123⟩
  · subst h; exact ⟨by rw [hl]; decide, ok129⟩
  · subst h; exact ⟨by rw [hl]; decide, ok135⟩
  · subst h; exact ⟨by rw [hl]; decide, ok141⟩

theorem walk_cut : CutM (editAll LP sitesF).flatten LP.flatten 23 :=
  editAll_cut sitesF LP (by decide) sites_ok

theorem lq_len : LQ.length = 153 := by
  simp only [LQ, List.length_map]; decide +kernel

theorem sitesW_ok : ∀ s ∈ sitesW, s.k < LQ.length ∧ s.ok (LQ.getD s.k []) = true := by
  have hl := lq_len
  intro s hs
  simp only [sitesW, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst h; exact ⟨by rw [hl]; decide, okQ0⟩
  · subst h; exact ⟨by rw [hl]; decide, okQ5⟩
  · subst h; exact ⟨by rw [hl]; decide, okQ11⟩
  · subst h; exact ⟨by rw [hl]; decide, okQ17⟩
  · subst h; exact ⟨by rw [hl]; decide, okQ23⟩
  · subst h; exact ⟨by rw [hl]; decide, okQ29⟩
  · subst h; exact ⟨by rw [hl]; decide, okQ35⟩
  · subst h; exact ⟨by rw [hl]; decide, okQ41⟩
  · subst h; exact ⟨by rw [hl]; decide, okQ47⟩
  · subst h; exact ⟨by rw [hl]; decide, okQ53⟩
  · subst h; exact ⟨by rw [hl]; decide, okQ60⟩
  · subst h; exact ⟨by rw [hl]; decide, okQ67⟩
  · subst h; exact ⟨by rw [hl]; decide, okQ74⟩
  · subst h; exact ⟨by rw [hl]; decide, okQ81⟩
  · subst h; exact ⟨by rw [hl]; decide, okQ88⟩
  · subst h; exact ⟨by rw [hl]; decide, okQ95⟩
  · subst h; exact ⟨by rw [hl]; decide, okQ102⟩
  · subst h; exact ⟨by rw [hl]; decide, okQ109⟩
  · subst h; exact ⟨by rw [hl]; decide, okQ116⟩
  · subst h; exact ⟨by rw [hl]; decide, okQ123⟩
  · subst h; exact ⟨by rw [hl]; decide, okQ129⟩
  · subst h; exact ⟨by rw [hl]; decide, okQ135⟩
  · subst h; exact ⟨by rw [hl]; decide, okQ141⟩
  · subst h; exact ⟨by rw [hl]; decide, okQ147⟩

theorem walkW_cut : CutM (editAll LQ sitesW).flatten LQ.flatten 24 :=
  editAll_cut sitesW LQ (by decide) sitesW_ok

theorem lr5_len : LR5.length = 142 := by
  simp only [LR5, List.length_map, List.length_drop]; decide +kernel

def sitesR : List SiteX := [
  ⟨0, 373, 383, 392, 53, 5408, 5409, 54, 5399, 4592⟩,
  ⟨6, 421, 430, 438, 60, 5407, 5408, 61, 5399, 4584⟩,
  ⟨12, 478, 488, 497, 68, 5408, 5409, 69, 5399, 4577⟩,
  ⟨18, 526, 535, 543, 75, 5407, 5408, 76, 5399, 4569⟩,
  ⟨25, 594, 604, 613, 83, 5408, 5409, 84, 5399, 4562⟩,
  ⟨32, 666, 678, 689, 95, 5410, 5411, 96, 5399, 4554⟩,
  ⟨39, 736, 748, 759, 105, 5410, 5411, 106, 5399, 4544⟩,
  ⟨46, 806, 818, 829, 115, 5410, 5411, 116, 5399, 4534⟩,
  ⟨53, 872, 884, 895, 125, 5410, 5411, 126, 5399, 4524⟩,
  ⟨60, 942, 954, 965, 135, 5410, 5411, 136, 5399, 4514⟩,
  ⟨67, 939, 951, 962, 145, 5410, 5411, 146, 5399, 4504⟩,
  ⟨74, 869, 881, 892, 155, 5410, 5411, 156, 5399, 4494⟩,
  ⟨81, 806, 818, 829, 165, 5410, 5411, 166, 5399, 4484⟩,
  ⟨88, 736, 748, 759, 175, 5410, 5411, 176, 5399, 4474⟩,
  ⟨94, 651, 663, 674, 185, 5410, 5411, 186, 5399, 4464⟩,
  ⟨100, 592, 601, 609, 190, 5407, 5408, 191, 5399, 4454⟩,
  ⟨106, 544, 554, 563, 198, 5408, 5409, 199, 5399, 4447⟩,
  ⟨112, 487, 496, 504, 205, 5407, 5408, 206, 5399, 4439⟩,
  ⟨118, 439, 449, 458, 213, 5408, 5409, 214, 5399, 4432⟩,
  ⟨124, 382, 391, 399, 220, 5407, 5408, 221, 5399, 4424⟩,
  ⟨130, 334, 344, 353, 228, 5408, 5409, 229, 5399, 4417⟩,
  ⟨136, 277, 286, 294, 235, 5407, 5408, 236, 5399, 4409⟩]

theorem sitesR_ok : ∀ s ∈ sitesR, s.k < LR5.length ∧ s.ok (LR5.getD s.k []) = true := by
  have hl := lr5_len
  intro s hs
  simp only [sitesR, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst h; exact ⟨by rw [hl]; decide, okR0⟩
  · subst h; exact ⟨by rw [hl]; decide, okR6⟩
  · subst h; exact ⟨by rw [hl]; decide, okR12⟩
  · subst h; exact ⟨by rw [hl]; decide, okR18⟩
  · subst h; exact ⟨by rw [hl]; decide, okR25⟩
  · subst h; exact ⟨by rw [hl]; decide, okR32⟩
  · subst h; exact ⟨by rw [hl]; decide, okR39⟩
  · subst h; exact ⟨by rw [hl]; decide, okR46⟩
  · subst h; exact ⟨by rw [hl]; decide, okR53⟩
  · subst h; exact ⟨by rw [hl]; decide, okR60⟩
  · subst h; exact ⟨by rw [hl]; decide, okR67⟩
  · subst h; exact ⟨by rw [hl]; decide, okR74⟩
  · subst h; exact ⟨by rw [hl]; decide, okR81⟩
  · subst h; exact ⟨by rw [hl]; decide, okR88⟩
  · subst h; exact ⟨by rw [hl]; decide, okR94⟩
  · subst h; exact ⟨by rw [hl]; decide, okR100⟩
  · subst h; exact ⟨by rw [hl]; decide, okR106⟩
  · subst h; exact ⟨by rw [hl]; decide, okR112⟩
  · subst h; exact ⟨by rw [hl]; decide, okR118⟩
  · subst h; exact ⟨by rw [hl]; decide, okR124⟩
  · subst h; exact ⟨by rw [hl]; decide, okR130⟩
  · subst h; exact ⟨by rw [hl]; decide, okR136⟩

theorem walkR_cut : CutM (editAllX LR5 sitesR).flatten LR5.flatten 22 :=
  editAllX_cut sitesR LR5 (by decide) sitesR_ok

theorem lrw_len : LRW.length = 153 := by
  simp only [LRW, List.length_map, List.length_drop]; decide +kernel

def sitesRW : List SiteX := [
  ⟨5, 314, 321, 327, 43, 5405, 5406, 44, 5399, 4597⟩,
  ⟨11, 373, 383, 392, 53, 5408, 5409, 54, 5399, 4592⟩,
  ⟨17, 421, 430, 438, 60, 5407, 5408, 61, 5399, 4584⟩,
  ⟨23, 478, 488, 497, 68, 5408, 5409, 69, 5399, 4577⟩,
  ⟨29, 526, 535, 543, 75, 5407, 5408, 76, 5399, 4569⟩,
  ⟨36, 594, 604, 613, 83, 5408, 5409, 84, 5399, 4562⟩,
  ⟨43, 666, 678, 689, 95, 5410, 5411, 96, 5399, 4554⟩,
  ⟨50, 736, 748, 759, 105, 5410, 5411, 106, 5399, 4544⟩,
  ⟨57, 806, 818, 829, 115, 5410, 5411, 116, 5399, 4534⟩,
  ⟨64, 872, 884, 895, 125, 5410, 5411, 126, 5399, 4524⟩,
  ⟨71, 942, 954, 965, 135, 5410, 5411, 136, 5399, 4514⟩,
  ⟨78, 939, 951, 962, 145, 5410, 5411, 146, 5399, 4504⟩,
  ⟨85, 869, 881, 892, 155, 5410, 5411, 156, 5399, 4494⟩,
  ⟨92, 806, 818, 829, 165, 5410, 5411, 166, 5399, 4484⟩,
  ⟨99, 736, 748, 759, 175, 5410, 5411, 176, 5399, 4474⟩,
  ⟨105, 651, 663, 674, 185, 5410, 5411, 186, 5399, 4464⟩,
  ⟨111, 592, 601, 609, 190, 5407, 5408, 191, 5399, 4454⟩,
  ⟨117, 544, 554, 563, 198, 5408, 5409, 199, 5399, 4447⟩,
  ⟨123, 487, 496, 504, 205, 5407, 5408, 206, 5399, 4439⟩,
  ⟨129, 439, 449, 458, 213, 5408, 5409, 214, 5399, 4432⟩,
  ⟨135, 382, 391, 399, 220, 5407, 5408, 221, 5399, 4424⟩,
  ⟨141, 334, 344, 353, 228, 5408, 5409, 229, 5399, 4417⟩,
  ⟨147, 277, 286, 294, 235, 5407, 5408, 236, 5399, 4409⟩]

theorem sitesRW_ok : ∀ s ∈ sitesRW, s.k < LRW.length ∧ s.ok (LRW.getD s.k []) = true := by
  have hl := lrw_len
  intro s hs
  simp only [sitesRW, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst h; exact ⟨by rw [hl]; decide, okW5⟩
  · subst h; exact ⟨by rw [hl]; decide, okW11⟩
  · subst h; exact ⟨by rw [hl]; decide, okW17⟩
  · subst h; exact ⟨by rw [hl]; decide, okW23⟩
  · subst h; exact ⟨by rw [hl]; decide, okW29⟩
  · subst h; exact ⟨by rw [hl]; decide, okW36⟩
  · subst h; exact ⟨by rw [hl]; decide, okW43⟩
  · subst h; exact ⟨by rw [hl]; decide, okW50⟩
  · subst h; exact ⟨by rw [hl]; decide, okW57⟩
  · subst h; exact ⟨by rw [hl]; decide, okW64⟩
  · subst h; exact ⟨by rw [hl]; decide, okW71⟩
  · subst h; exact ⟨by rw [hl]; decide, okW78⟩
  · subst h; exact ⟨by rw [hl]; decide, okW85⟩
  · subst h; exact ⟨by rw [hl]; decide, okW92⟩
  · subst h; exact ⟨by rw [hl]; decide, okW99⟩
  · subst h; exact ⟨by rw [hl]; decide, okW105⟩
  · subst h; exact ⟨by rw [hl]; decide, okW111⟩
  · subst h; exact ⟨by rw [hl]; decide, okW117⟩
  · subst h; exact ⟨by rw [hl]; decide, okW123⟩
  · subst h; exact ⟨by rw [hl]; decide, okW129⟩
  · subst h; exact ⟨by rw [hl]; decide, okW135⟩
  · subst h; exact ⟨by rw [hl]; decide, okW141⟩
  · subst h; exact ⟨by rw [hl]; decide, okW147⟩

theorem walkRW_cut : CutM (editAllX LRW sitesRW).flatten LRW.flatten 23 :=
  editAllX_cut sitesRW LRW (by decide) sitesRW_ok

def Z2_R (C : Point) (cx cy : Fp) : Program :=
  HeldAnd.GR.drop (1194 + 1) ++
    (Gk XMf0_Sign ++ (smEdits SMn_h31 ++ (kmX ++ (ktX ++ Gk OneCtl.YMf)))) ++
    (pgEdits (UH ++ LRh.flatten) ++ ((editAllX LR5 sitesR).flatten ++ postT cx cy)) ++ Gt (HeldAnd.encB C)

theorem z2_cutR (C : Point) (cx cy : Fp) : CutM (Z2_R C cx cy) (Z2_P16 C cx cy) 24 := by
  have hp := pgEdits_append (A := UH ++ LRh.flatten) (B := LR5.flatten ++ postT cx cy) (by rw [lrh_len]; decide)
  rw [Z2_R, Z2_P16, postG_split, hp]
  exact ((((CutM.refl _).app ((CutM.refl _).app ((CutM.refl _).app (cutKMX.app (cutKTX.app (CutM.refl _)))))).app
    ((CutM.refl _).app (walkR_cut.app (CutM.refl _)))).app (CutM.refl _)).cast (by omega)

def FA_R : Program :=
  Go (Stair44Outer.phasePlace (renameProgram Stair44WalkMap.first (Rolling1588TickGap.forward false 1 15))) ++
    (OneCtl.GW (Rolling1588TickGap.forward false 16 29) ++ (editAll LQ sitesW).flatten)

theorem fa_cut : CutM FA_R FA_h31 24 := by
  rw [FA_R, FA_h31, fwdHead_eq]
  exact ((CutM.refl _).app ((CutM.refl _).app walkW_cut)).cast rfl

def midGA_R (cx : Fp) : Program :=
  Go (Stair44Outer.phasePlace Stair44Outer.reverseEnd) ++ (OneCtl.GW (Rolling1588.reverse false 451 55) ++
    (lbX ++ ((editAllX LRW sitesRW).flatten ++ OneCtl.RB))) ++
    Go (Stair44Outer.phasePlace (renameProgram Stair44WalkMap.first (FrontierEntry1591NativeH.inverse base))) ++
    Go (squareNC (ReflectionE1.correction cx)) ++ (FA_R ++ (lfR ++ FBa_h31)) ++
    Go (Stair44Outer.phasePlace Stair44Outer.forwardEnd)

theorem mid_cut (cx : Fp) : CutM (midGA_R cx) (midGA_W2A cx) 50 := by
  rw [midGA_R, midGA_W2A, rb_eq]
  exact ((((((CutM.refl _).app ((CutM.refl _).app ((cutLBX.trans cutLB).app (walkRW_cut.app (CutM.refl _))))).app
    (CutM.refl _)).app (CutM.refl _)).app (fa_cut.app (cutLF.app (CutM.refl _)))).app (CutM.refl _)).cast rfl

def W2_R (cx : Fp) : Program :=
  HeldAnd.Gs.drop (3 + 1) ++ Gk HeldAnd.tailD ++ midGA_R cx ++ Gk HeldAnd.headM ++ Gk HeldAnd.Am ++
    HeldAnd.GT.take (HeldAnd.GT.length - 4)

theorem w2_cut (cx : Fp) : CutM (W2_R cx) (W2_Final cx) 50 := by
  rw [W2_R, W2_Final]
  exact (((((CutM.refl _).app (CutM.refl _)).app (mid_cut cx)).app (CutM.refl _)).app (CutM.refl _)).app
    (CutM.refl _)

def W1_R (C : Point) (cx cy : Fp) : Program :=
  Gt (HeldAnd.encA C) ++ (preA cx cy ++ ((editAll LP sitesF).flatten ++ preB)) ++
    (xA ++ (xdR ++ xB) ++ (kdR ++ (sdEdits SDa_h31 ++ Gk YDfB_Sign))) ++
    HeldAnd.Gd.take 1921

theorem w1_cut (C : Point) (cx cy : Fp) : CutM (W1_R C cx cy) (W1_P12 C cx cy) 25 := by
  rw [W1_R, W1_P12, preG_split, xdf_split]
  exact ((((CutM.refl _).app ((CutM.refl _).app (walk_cut.app (CutM.refl _)))).app
    (((CutM.refl _).app (cutXD.app (CutM.refl _))).app (cutKD.app (CutM.refl _)))).app (CutM.refl _)).cast rfl

def entryR : Challenge.Entry := fun C => match C with
  | .zero => []
  | @WeierstrassCurve.Affine.Point.some _ _ _ cx cy hc =>
      W1_R (.some hc) cx cy ++ (HeldAnd.M1 ++ (W2_R cx ++ (HeldAnd.M2 ++ Z2_R (.some hc) cx cy)))

theorem entryR_cut {cx cy : Fp} (hc : curve.toAffine.Nonsingular cx cy) :
    CutM (entryR (.some hc)) (entryP16 (.some hc)) 99 :=
  ((w1_cut (.some hc) cx cy).app ((CutM.refl _).app ((w2_cut cx).app ((CutM.refl _).app
    (z2_cutR (.some hc) cx cy))))).cast rfl

def boundsR : Challenge.Bounds := ⟨2003723 - 99, 1444874, 1542, 72900000⟩

theorem certificateR : Challenge.Certificate entryR boundsR where
  correct C b R := by
    cases C with
    | zero => exact certificateP16.correct .zero b R
    | @some cx cy hc => exact HeldAnd.Sim.triple (entryR_cut hc).sim (certificateP16.correct _ b R)
  physical C i hi := by
    cases C with
    | zero => simp [entryR] at hi
    | @some cx cy hc =>
      rcases (entryR_cut hc).cov i hi with h | h
      · exact certificateP16.physical _ i h
      · exact h
  toffoli_le C := by
    cases C with
    | zero => change toffoliCount [] ≤ _; unfold toffoliCount; exact Nat.zero_le _
    | @some cx cy hc =>
      have h1 := (entryR_cut hc).tof
      have h2 := certificateP16.toffoli_le (.some hc)
      simp only [boundsP16] at h2
      show toffoliCount (entryR (.some hc)) ≤ 2003723 - 99
      omega
  measurements_le C := by
    cases C with
    | zero => change measurementCount [] ≤ _; unfold measurementCount; exact Nat.zero_le _
    | @some cx cy hc =>
      exact le_trans (entryR_cut hc).mle (certificateP16.measurements_le (.some hc))
  qubits_le C := by
    cases C with
    | zero => exact certificateP16.qubits_le .zero
    | @some cx cy hc =>
      have h2 := certificateP16.qubits_le (.some hc)
      exact le_trans (Finset.card_le_card (Finset.union_subset_union (Finset.Subset.refl _) (entryR_cut hc).wsub)) h2
  gateSlots_le C := by
    cases C with
    | zero => exact certificateP16.gateSlots_le .zero
    | @some cx cy hc =>
      exact le_trans (entryR_cut hc).slots (certificateP16.gateSlots_le (.some hc))

end ECDSAAdd.Entrant.StairPacket.Readout

namespace ECDSAAdd.Entrant
def entry : Challenge.Entry := StairPacket.Readout.entryR
def bounds : Challenge.Bounds := StairPacket.Readout.boundsR
theorem certificate : Challenge.Certificate entry bounds := StairPacket.Readout.certificateR
end ECDSAAdd.Entrant

