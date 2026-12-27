import ECDSAAdd.Submission.Entrant.CutsUEC

/-! Kernel chunk certificates of the three multiply-side `Sym6Opt` cuts (rows 410 / 380 and the first
packet), in one module so that their heavy window evaluations are replayed one after the other. -/

/-! Kernel chunk certificate for the multiply-row 410 `Sym6Opt` cut (`CutsUEC.win410`). -/

set_option autoImplicit false

namespace ECDSAAdd.Entrant.MulRow410CertU

open ECDSAAdd ECDSAAdd.Entrant.CutsUEC

def cs_Mul410 : List (Nat × Sym6Opt.SymEnv × Nat × Nat × Nat × Nat) :=
  [   (1000, [(1051, ⟨[], (.leaf false)⟩)], 0, 0, 0, 0),
   (1000, [(1051, ⟨[2], (.node (.leaf false) (.leaf true))⟩), (441, ⟨[], (.leaf false)⟩)], 3, 0, 0, 0),
   (1000, [(1051, ⟨[2], (.node (.leaf false) (.leaf true))⟩), (441, ⟨[], (.leaf false)⟩)], 3, 0, 0, 0),
   (1000, [(1051, ⟨[2, 3], (.node (.node (.leaf false) (.leaf true)) (.node (.leaf true) (.leaf false)))⟩), (441, ⟨[3, 2], (.node (.node (.leaf true) (.leaf false)) (.node (.leaf false) (.leaf true)))⟩), (1765, ⟨[4], (.node (.leaf false) (.leaf true))⟩)], 5, 0, 0, 0),
   (1000, [(1051, ⟨[2, 3], (.node (.node (.leaf false) (.leaf true)) (.node (.leaf true) (.leaf false)))⟩), (441, ⟨[3, 2], (.node (.node (.leaf true) (.leaf false)) (.node (.leaf false) (.leaf true)))⟩), (1765, ⟨[10], (.node (.leaf false) (.leaf true))⟩)], 11, 0, 0, 0)]

def fin_Mul410 : Sym6Opt.SymEnv × Nat × Nat × Nat × Nat :=
  ([(1051, ⟨[], (.leaf true)⟩), (441, ⟨[11], (.node (.leaf false) (.leaf true))⟩), (1765, ⟨[], (.leaf false)⟩)], 12, 1, 0, 0)
-- optMeta = (1, 0, 0) ; nF = 12 ; program length 5323 ; chunks 5
def trkMul380 (w : Wire) : Bool := w == 426 || w == 1051 || w == 1570

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem okMul410_chain :
    ECDSAAdd.Entrant.Sym6Opt.optChainOK trkMul410 win410 [] 0 0 0 0 cs_Mul410 fin_Mul410 = true := by
  decide +kernel

theorem okMul410_sym6 :
    ECDSAAdd.Entrant.Sym6Opt.optMeta trkMul410 win410 [] 0 0 0 0 = (1, 0, 0) :=
  ECDSAAdd.Entrant.Sym6Opt.optMeta_of_chainOK trkMul410 win410 [] 0 0 0 0
    cs_Mul410 fin_Mul410.1 12 1 0 0 okMul410_chain

end ECDSAAdd.Entrant.MulRow410CertU

/-! Kernel chunk certificate for the multiply-row 380 `Sym6Opt` cut (`CutsUEC.win380`). -/

set_option autoImplicit false

namespace ECDSAAdd.Entrant.MulRow380CertU

open ECDSAAdd ECDSAAdd.Entrant.CutsUEC

def cs_Mul380 : List (Nat × Sym6Opt.SymEnv × Nat × Nat × Nat × Nat) :=
  [   (1000, [(1051, ⟨[], (.leaf false)⟩)], 0, 0, 0, 0),
   (1000, [(1051, ⟨[2], (.node (.leaf false) (.leaf true))⟩), (426, ⟨[], (.leaf false)⟩)], 3, 0, 0, 0),
   (1000, [(1051, ⟨[2], (.node (.leaf false) (.leaf true))⟩), (426, ⟨[], (.leaf false)⟩)], 3, 0, 0, 0),
   (1000, [(1051, ⟨[2, 3], (.node (.node (.leaf false) (.leaf true)) (.node (.leaf true) (.leaf false)))⟩), (426, ⟨[3], (.node (.leaf true) (.leaf false))⟩), (1570, ⟨[3], (.node (.leaf false) (.leaf true))⟩)], 4, 0, 0, 0),
   (1000, [(1051, ⟨[2, 3], (.node (.node (.leaf false) (.leaf true)) (.node (.leaf true) (.leaf false)))⟩), (426, ⟨[3, 2], (.node (.node (.leaf true) (.leaf false)) (.node (.leaf false) (.leaf true)))⟩), (1570, ⟨[5], (.node (.leaf false) (.leaf true))⟩)], 6, 0, 0, 0)]

def fin_Mul380 : Sym6Opt.SymEnv × Nat × Nat × Nat × Nat :=
  ([(1051, ⟨[], (.leaf true)⟩), (426, ⟨[9], (.node (.leaf false) (.leaf true))⟩), (1570, ⟨[], (.leaf false)⟩)], 10, 1, 0, 0)
-- optMeta = (1, 0, 0) ; nF = 10 ; program length 5835 ; chunks 5

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem okMul380_chain :
    ECDSAAdd.Entrant.Sym6Opt.optChainOK trkMul380 win380 [] 0 0 0 0 cs_Mul380 fin_Mul380 = true := by
  decide +kernel

theorem okMul380_sym6 :
    ECDSAAdd.Entrant.Sym6Opt.optMeta trkMul380 win380 [] 0 0 0 0 = (1, 0, 0) :=
  ECDSAAdd.Entrant.Sym6Opt.optMeta_of_chainOK trkMul380 win380 [] 0 0 0 0
    cs_Mul380 fin_Mul380.1 10 1 0 0 okMul380_chain

end ECDSAAdd.Entrant.MulRow380CertU

/-! Kernel chunk certificates for the three slices of the multiply-side first-packet / reverse-walk window `winFP` of `MainCore` (`DivRowsCut`), and the combined certificate. -/

set_option autoImplicit false

namespace ECDSAAdd.Entrant.WalkCertU

open ECDSAAdd ECDSAAdd.Entrant.CutsUEC

def cs_FP_1 : List (Nat × Sym6Opt.SymEnv × Nat × Nat × Nat × Nat) :=
  [   (1000, [(4894, ⟨[], (.leaf false)⟩), (2, ⟨[], (.leaf false)⟩)], 0, 0, 0, 0)]

def fin_FP_1 : Sym6Opt.SymEnv × Nat × Nat × Nat × Nat :=
  ([(4894, ⟨[], (.leaf false)⟩), (2, ⟨[], (.leaf false)⟩)], 0, 0, 0, 0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem okFP_1 :
    ECDSAAdd.Entrant.Sym6Opt.optChainOK trkFP sFP_1 [] 0 0 0 0 cs_FP_1 fin_FP_1 = true := by
  decide +kernel

theorem fullFP_1 :
    ECDSAAdd.Entrant.Sym6Opt.optMetaFull trkFP sFP_1 [] 0 0 0 0 = fin_FP_1 :=
  ECDSAAdd.Entrant.Sym6Opt.optMetaFull_of_chainOK _ _ _ _ _ _ _ _ _ okFP_1

def cs_FP_2 : List (Nat × Sym6Opt.SymEnv × Nat × Nat × Nat × Nat) :=
  [   (1000, [(4894, ⟨[2], (.node (.leaf false) (.leaf true))⟩), (2, ⟨[], (.leaf false)⟩), (4495, ⟨[], (.leaf false)⟩)], 3, 0, 0, 0),
   (1000, [(4894, ⟨[2], (.node (.leaf false) (.leaf true))⟩), (2, ⟨[], (.leaf false)⟩), (4495, ⟨[], (.leaf false)⟩)], 3, 0, 0, 0),
   (1000, [(4894, ⟨[2], (.node (.leaf false) (.leaf true))⟩), (2, ⟨[], (.leaf false)⟩), (4495, ⟨[], (.leaf false)⟩), (5422, ⟨[3], (.node (.leaf false) (.leaf true))⟩)], 4, 0, 0, 0),
   (1000, [(4894, ⟨[2, 3], (.node (.node (.leaf false) (.leaf true)) (.node (.leaf true) (.leaf false)))⟩), (2, ⟨[], (.leaf false)⟩), (4495, ⟨[3, 2], (.node (.node (.leaf true) (.leaf false)) (.node (.leaf false) (.leaf true)))⟩), (5422, ⟨[4], (.node (.leaf false) (.leaf true))⟩)], 5, 0, 0, 0)]

def fin_FP_2 : Sym6Opt.SymEnv × Nat × Nat × Nat × Nat :=
  ([(4894, ⟨[], (.leaf false)⟩), (2, ⟨[2, 3], (.node (.node (.leaf false) (.leaf true)) (.node (.leaf true) (.leaf false)))⟩), (4495, ⟨[3, 2], (.node (.node (.leaf true) (.leaf false)) (.node (.leaf false) (.leaf true)))⟩), (5422, ⟨[4], (.node (.leaf false) (.leaf true))⟩)], 5, 0, 0, 0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem okFP_2 :
    ECDSAAdd.Entrant.Sym6Opt.optChainOK trkFP sFP_2 fin_FP_1.1 fin_FP_1.2.1 fin_FP_1.2.2.1 fin_FP_1.2.2.2.1 fin_FP_1.2.2.2.2 cs_FP_2 fin_FP_2 = true := by
  decide +kernel

theorem fullFP_2 :
    ECDSAAdd.Entrant.Sym6Opt.optMetaFull trkFP sFP_2 fin_FP_1.1 fin_FP_1.2.1 fin_FP_1.2.2.1 fin_FP_1.2.2.2.1 fin_FP_1.2.2.2.2 = fin_FP_2 :=
  ECDSAAdd.Entrant.Sym6Opt.optMetaFull_of_chainOK _ _ _ _ _ _ _ _ _ okFP_2

def cs_FP_3 : List (Nat × Sym6Opt.SymEnv × Nat × Nat × Nat × Nat) :=
  [   (1000, [(4894, ⟨[], (.leaf false)⟩), (2, ⟨[2, 3], (.node (.node (.leaf false) (.leaf true)) (.node (.leaf true) (.leaf false)))⟩), (4495, ⟨[3, 2], (.node (.node (.leaf true) (.leaf false)) (.node (.leaf false) (.leaf true)))⟩), (5422, ⟨[6], (.node (.leaf false) (.leaf true))⟩)], 7, 0, 0, 0)]

def fin_FP_3 : Sym6Opt.SymEnv × Nat × Nat × Nat × Nat :=
  ([(4894, ⟨[], (.leaf false)⟩), (2, ⟨[], (.leaf true)⟩), (4495, ⟨[8], (.node (.leaf false) (.leaf true))⟩), (5422, ⟨[], (.leaf false)⟩)], 9, 1, 0, 0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem okFP_3 :
    ECDSAAdd.Entrant.Sym6Opt.optChainOK trkFP sFP_3 fin_FP_2.1 fin_FP_2.2.1 fin_FP_2.2.2.1 fin_FP_2.2.2.2.1 fin_FP_2.2.2.2.2 cs_FP_3 fin_FP_3 = true := by
  decide +kernel

theorem fullFP_3 :
    ECDSAAdd.Entrant.Sym6Opt.optMetaFull trkFP sFP_3 fin_FP_2.1 fin_FP_2.2.1 fin_FP_2.2.2.1 fin_FP_2.2.2.2.1 fin_FP_2.2.2.2.2 = fin_FP_3 :=
  ECDSAAdd.Entrant.Sym6Opt.optMetaFull_of_chainOK _ _ _ _ _ _ _ _ _ okFP_3

theorem okFP_sym6 :
    ECDSAAdd.Entrant.Sym6Opt.optMeta trkFP winFP [] 0 0 0 0 = (1, 0, 0) := by
  have hall : ECDSAAdd.Entrant.Sym6Opt.optMetaFull trkFP winFP [] 0 0 0 0 = fin_FP_3 := by
    unfold winFP
    exact (optMetaFull_append_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ fullFP_1 (optMetaFull_append_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ fullFP_2 fullFP_3))
  rw [← ECDSAAdd.Entrant.Sym6Opt.optMetaFull_meta, hall]
  rfl

end ECDSAAdd.Entrant.WalkCertU
