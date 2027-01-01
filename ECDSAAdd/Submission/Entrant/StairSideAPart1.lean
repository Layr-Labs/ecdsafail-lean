import ECDSAAdd.Submission.Entrant.FullLogic
import ECDSAAdd.Submission.Entrant.Fold98
import ECDSAAdd.Arithmetic.Copy
import ECDSAAdd.Arithmetic.SignedWord
import ECDSAAdd.Arithmetic.SkywalkIntegerTick
import ECDSAAdd.Framework.GateInverse
import ECDSAAdd.Submission.Entrant.QTop
import ECDSAAdd.Arithmetic.SignedRecordProgram
import ECDSAAdd.Framework.Cost
import ECDSAAdd.Framework.MeasuredLocality
import ECDSAAdd.Math.SkywalkTrace
import ECDSAAdd.Framework.WireRename
import ECDSAAdd.Arithmetic.MeasuredArithmeticPhysical
import ECDSAAdd.Baselines.SlotMapped
import ECDSAAdd.Arithmetic.PairFrameUnique
import ECDSAAdd.Arithmetic.KnownOutputAdderPhysical
import ECDSAAdd.Arithmetic.NarrowSignedRecord
import ECDSAAdd.Arithmetic.Compare
import ECDSAAdd.Arithmetic.ExactBorrowErase
import ECDSAAdd.Arithmetic.MeasuredCanonicalMod
import ECDSAAdd.Arithmetic.DisjointPrograms
import ECDSAAdd.Challenge.Contract
import Mathlib.Tactic.FinCases
import ECDSAAdd.Arithmetic.CuccaroStreamedSquareProof
import ECDSAAdd.Framework.PacketSequenceFrame
import ECDSAAdd.Arithmetic.MappedCompressedAllocationSites
import ECDSAAdd.Arithmetic.SignedWordBits
import ECDSAAdd.Arithmetic.SignedHalf
import ECDSAAdd.Arithmetic.BalancedCoreLayoutProof
import ECDSAAdd.Math.SkywalkTerminationBudget
import ECDSAAdd.Arithmetic.RecordedRailRippleCertificate
import ECDSAAdd.Arithmetic.PointSquarePhysical
import ECDSAAdd.Arithmetic.SwapRegisters
import ECDSAAdd.Arithmetic.RecordedRailVentedProof
import ECDSAAdd.Framework.WireRenameEquivalence
import ECDSAAdd.Framework.WireRenameComposition
set_option linter.constructorNameAsVariable false

section
-- Replay rebalance: original body of this module wrapped in a section so that its top-level options/opens do not leak into the appended module.
section
section

section

namespace ECDSAAdd.Entrant.StairArchiveRaw
open CodecBitSliceVerify StairArchiveGates

def rawCol (q : Nat) := get integer_load0Trace0In q
def page (word base width : Nat) := (word >>> base) % 2^width
def pack (n : Nat) (f : Nat → Bool) := packBits ((List.range n).map f)
def trit (q rank : Nat) : Bool :=
  rank / 3^(4-q/2) % 3 == (if q%2=0 then 2 else 1)

def nearTile (q high : Nat) : Nat :=
  if q<10 then (if trit q high then 2^243-1 else 0)
  else if q<20 then pack 243 (trit (q-10)) else 0

def farBit (q group lo : Nat) : Bool :=
  let mask := (group%16)*64+lo
  let u := decide (32 ≤ group)
  let c := decide (group/16%2 = 1)
  if q<20 then
    let i := q/2
    if q%2=0 then !(mask.testBit i)
    else !u && mask.testBit i && (mask % 2^i == 0)
  else if q=20 then true else if q=21 then u else c

def checks (q : Nat) : Bool :=
  (List.range 243).all (fun high => page (rawCol q) (243*high) 243 == nearTile q high) &&
  (List.range 64).all (fun group => page (rawCol q) (59049+64*group) 64 == pack 64 (farBit q group))

theorem page_bit (word base width offset : Nat) (h : offset<width) :
    (page word base width).testBit offset = word.testBit (base+offset) := by
  simp only [page, Nat.testBit_mod_two_pow, decide_eq_true h, Bool.true_and, Nat.testBit_shiftRight]

theorem pack_bit (n : Nat) (f : Nat→Bool) (i : Nat) (h : i<n) : (pack n f).testBit i=f i := by
  rw [pack, pack_testBit]
  simp [h]

theorem near_bit (q hi lo : Nat) (hq : checks q = true) (hh : hi<243) (hl : lo<243) :
    (rawCol q).testBit (243*hi+lo) =
      (if q<10 then trit q hi else if q<20 then trit (q-10) lo else false) := by
  have c : page (rawCol q) (243*hi) 243 = nearTile q hi := by
    simp only [checks, Bool.and_eq_true] at hq
    exact beq_iff_eq.mp (List.all_eq_true.mp hq.1 _ (List.mem_range.mpr hh))
  rw [←page_bit _ _ _ _ hl, c]
  unfold nearTile
  split
  · cases b : trit q hi
    · exact Nat.zero_testBit lo
    · change (2^243-1 : Nat).testBit lo = true
      rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hl
  · split
    · exact pack_bit _ _ _ hl
    · exact Nat.zero_testBit lo

theorem far_bit (q group lo : Nat) (hq : checks q = true) (hg : group<64) (hl : lo<64) :
    (rawCol q).testBit (59049+64*group+lo) = farBit q group lo := by
  have c : page (rawCol q) (59049+64*group) 64 = pack 64 (farBit q group) := by
    simp only [checks, Bool.and_eq_true] at hq
    exact beq_iff_eq.mp (List.all_eq_true.mp hq.2 _ (List.mem_range.mpr hg))
  rw [←page_bit _ _ _ _ hl, c]
  exact pack_bit _ _ _ hl

end ECDSAAdd.Entrant.StairArchiveRaw

end

section

namespace ECDSAAdd.Entrant.Stair44FieldSites
open ECDSAAdd Arithmetic MappedCompressed Secp256k1 Baselines StairSiteAvoidance StairSiteEasy
  StairConcreteAssembly
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false











end ECDSAAdd.Entrant.Stair44FieldSites

end

section

namespace ECDSAAdd.Entrant.Stair44Groups
open ECDSAAdd Arithmetic RecordedQuantum Challenge
open MappedCompressed Secp256k1 BalancedField
open StairConcreteAssembly StairSiteAvoidance StairSiteEasy

set_option maxRecDepth 30000
set_option maxHeartbeats 16000000









end ECDSAAdd.Entrant.Stair44Groups

end

section

namespace ECDSAAdd.Entrant.Stair44OuterSites
open ECDSAAdd Arithmetic RecordedQuantum Challenge
open MappedCompressed Secp256k1 BalancedField Baselines
open StairConcreteAssembly StairSiteAvoidance StairSiteEasy Stair44PointMap
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000

def fit (q : Wire) := good39B q && decide (q∉retired)
private theorem extra : ∀q∈StairPhysicalInventory.physicalHoles,
    q∈StairCertificate.holes39 ∨ q∈retired := by
  rw [StairPhysicalLayout.physicalHoles_eq_nat,StairSquareEntryR.holes39_eq]
  decide +kernel

theorem fits {f : Wire → Wire} {P : Program} (h : ∀q∈wires P,fit (f q)=true) :
    PieceOK StairPhysicalInventory.physicalHoles f P := by
  have good (q : Wire) (hq : q∈wires P) : good39B (f q)=true ∧ f q∉retired := by
    simpa only [fit,Bool.and_eq_true,decide_eq_true_eq] using h q hq
  have old := ok39_of_good (fun q hq => good39_of_B (good q hq).1)
  exact ⟨old.1,fun q hq bad => (extra _ bad).elim (old.2 q hq) (good q hq).2⟩

theorem lifted (f : Wire → Wire) (c : Equiv.Perm Wire) (P : Program)
    (h : ∀q∈wires P,fit (f (c q))=true) : PieceOK StairPhysicalInventory.physicalHoles f (renameProgram c P) := by
  apply fits
  intro x hx
  rw [renameProgram_support] at hx
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hx
  exact h q hq

end ECDSAAdd.Entrant.Stair44OuterSites

end

section

namespace ECDSAAdd.Entrant.Stair44WalkMap
open Arithmetic MappedCompressed
set_option maxRecDepth 10000

def shared : Equiv.Perm Wire := Equiv.swap (base 1026) (base 514)
def first : Equiv.Perm Wire := (Equiv.swap (base 1542) (base 500)).trans
  ((Equiv.swap (base 1541) (base 501)).trans shared)
def rest : Equiv.Perm Wire := (Equiv.swap (base 1542) (base (Placement5.H 0))).trans
  ((Equiv.swap (base 1541) (base (Placement5.H 1))).trans shared)

private theorem pull_sw (f : Wire → Wire) (a b : Wire) (actual logical : State)
    (ha : logical.basis a = false) (hb : logical.basis b = false) :
    pullState (f ∘ Equiv.swap a b) actual = logical ↔ pullState f actual = logical := by
  constructor
  · intro h
    have twice : (Equiv.swap a b : Wire → Wire) ∘ Equiv.swap a b = id := by
      funext q; exact Equiv.swap_apply_self a b q
    have back := cleanWireRebind _ actual logical _ _ h ha hb
    simpa only [Function.comp_assoc,twice,Function.comp_id] using back
  · exact fun h => cleanWireRebind f actual logical a b h ha hb

def switchSites : List Wire :=
  [base 1542,base 1541,base 500,base 501,base (Placement5.H 0),base (Placement5.H 1)]

theorem switch_at (actual logical : State) (map : Wire → Wire)
    (clean : ∀ q ∈ switchSites, logical.basis q = false) :
    pullState (map ∘ first) actual = logical ↔ pullState (map ∘ rest) actual = logical := by
  let f := map ∘ shared
  change (pullState ((f ∘ Equiv.swap (base 1541) (base 501)) ∘ Equiv.swap (base 1542) (base 500)) actual = logical) ↔
    pullState ((f ∘ Equiv.swap (base 1541) (base (Placement5.H 1))) ∘ Equiv.swap (base 1542) (base (Placement5.H 0))) actual = logical
  rw [pull_sw _ _ _ _ _ (clean _ (by decide)) (clean _ (by decide)),
      pull_sw _ _ _ _ _ (clean _ (by decide)) (clean _ (by decide)),
      pull_sw _ _ _ _ _ (clean _ (by decide)) (clean _ (by decide)),
      pull_sw _ _ _ _ _ (clean _ (by decide)) (clean _ (by decide))]

theorem stage_clean (d : Bool) (x p : Nat) (hp0 : 0 < p) (hpo : p%2=1)
    (s : State) (hs : Rolling1588.Integer.Stage base d x p 16 s.basis) :
    ∀ q ∈ switchSites, (pullState (OB5.sig 15) s).basis q = false := by
  let logical := pullState (OB5.sig 15) s
  have e (i : Nat) (hi : i ∈ [500,501,1541,1542]) : logical.basis (base i) = false := by
    have mem : i ∈ [500,501,502,503,504,1541,1542] := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi ⊢
      tauto
    have fixed : OB5.sig 15 (base i) = base i := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with h|h|h|h <;> subst i <;> decide
    change s.basis (OB5.sig 15 (base i)) = false
    rw [fixed]
    exact Stair44WalkStage.early_ready d x p s hs i mem
  have h (i : Nat) (hi : i ∈ [0,1]) : logical.basis (base (Placement5.H i)) = false := by
    have small : i < 5 := by simp only [List.mem_cons,List.not_mem_nil,or_false] at hi; (clear * - hi; omega)
    have fixed : OB5.sig 15 (base (Placement5.H i)) = base (Placement5.H i) := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with h|h <;> subst i <;> decide
    change s.basis (OB5.sig 15 (base (Placement5.H i))) = false
    rw [fixed]
    exact Stair44WalkStage.park_ready base d base_pool_nodup x p hp0 hpo s hs i small
  intro q hq
  simp only [switchSites,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with hq|hq|hq|hq|hq|hq <;> subst q
  · exact e _ (by decide)
  · exact e _ (by decide)
  · exact e _ (by decide)
  · exact e _ (by decide)
  · exact h _ (by decide)
  · exact h _ (by decide)

theorem stage_switch (d : Bool) (x p : Nat) (hp0 : 0 < p) (hpo : p%2=1)
    (s actual : State) (map : Wire → Wire) (hs : Rolling1588.Integer.Stage base d x p 16 s.basis)
    (frame : pullState (map ∘ first) actual = pullState (OB5.sig 15) s) :
    pullState (map ∘ rest) actual = pullState (OB5.sig 15) s := by
  exact (switch_at actual _ map (stage_clean d x p hp0 hpo s hs)).mp frame

end ECDSAAdd.Entrant.Stair44WalkMap

end

section

namespace ECDSAAdd.Entrant.StairArchiveRaw
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
/-- replay relief (helper-m0): the 64-bit far-region words `pack 64 (farBit q group)` in closed form (literal
tables for the low bit positions), proved once for all `q`, so each `qN` evaluates 64 word compares instead of
4096 `farBit` calls. -/
def m0E : Nat → Nat
  | 0 => 0x5555555555555555
  | 1 => 0x3333333333333333
  | 2 => 0x0F0F0F0F0F0F0F0F
  | 3 => 0x00FF00FF00FF00FF
  | 4 => 0x0000FFFF0000FFFF
  | _ => 0x00000000FFFFFFFF

def m0O : Nat → Nat
  | 0 => 0xAAAAAAAAAAAAAAAA
  | 1 => 0x4444444444444444
  | 2 => 0x1010101010101010
  | 3 => 0x0100010001000100
  | 4 => 0x0001000000010000
  | _ => 0x0000000100000000

theorem m0E_bit : ∀ i < 6, ∀ j < 64, (m0E i).testBit j = !j.testBit i := by decide +kernel

theorem m0O_bit : ∀ i < 6, ∀ j < 64, (m0O i).testBit j = (j.testBit i && j % 2 ^ i == 0) := by
  decide +kernel

theorem m0all_bit : ∀ j < 64, Nat.testBit 0xFFFFFFFFFFFFFFFF j = true := by decide +kernel

def m0farPack (q group : Nat) : Nat :=
  if q < 20 then
    if q % 2 = 0 then
      (if q / 2 < 6 then m0E (q / 2) else if (group % 16).testBit (q / 2 - 6) then 0 else 0xFFFFFFFFFFFFFFFF)
    else if 32 ≤ group then 0
    else if q / 2 < 6 then m0O (q / 2)
    else if (group % 16).testBit (q / 2 - 6) && (group % 16 % 2 ^ (q / 2 - 6) == 0) then 1 else 0
  else if q = 20 then 0xFFFFFFFFFFFFFFFF
  else if q = 21 then (if 32 ≤ group then 0xFFFFFFFFFFFFFFFF else 0)
  else if group / 16 % 2 = 1 then 0xFFFFFFFFFFFFFFFF else 0

theorem m0far_bit (q group j : Nat) (hj : j < 64) :
    farBit q group j = (m0farPack q group).testBit j := by
  have hm : ∀ i, (group % 16 * 64 + j).testBit i =
      if i < 6 then j.testBit i else (group % 16).testBit (i - 6) := by
    intro i
    rw [show group % 16 * 64 + j = 2 ^ 6 * (group % 16) + j by (clear * -; omega),
      Nat.testBit_two_pow_mul_add _ (by omega)]
  have hmod : ∀ i, i < 10 → (group % 16 * 64 + j) % 2 ^ i =
      if i < 6 then j % 2 ^ i else j + 64 * (group % 16 % 2 ^ (i - 6)) := by
    intro i hi
    interval_cases i <;> simp only [Nat.reducePow, Nat.reduceLT, Nat.reduceSub, if_true, if_false] <;> omega
  have hq : ∀ q : Nat, q < 20 → q / 2 < 10 := fun q h => by (clear * - h; omega)
  have hall := m0all_bit j hj
  unfold farBit m0farPack
  by_cases h20 : q < 20
  · simp only [h20, if_true, hm, hmod (q / 2) (hq q h20)]
    have h10 := hq q h20
    by_cases h6 : q / 2 < 6
    · by_cases hg : 32 ≤ group <;> by_cases hp : q % 2 = 0 <;>
        simp [h6, hg, hp, m0E_bit _ h6 _ hj, m0O_bit _ h6 _ hj]
    · by_cases hp : q % 2 = 0
      · cases hb : (group % 16).testBit (q / 2 - 6)
        · simp [h6, hp, hall]
        · simp [h6, hp]
      · by_cases hg : 32 ≤ group
        · simp [hg, hp]
        · cases hb : (group % 16).testBit (q / 2 - 6)
          · simp [h6, hg, hp]
          · simp only [h6, hg, hp, if_false]
            generalize group % 16 % 2 ^ (q / 2 - 6) = t
            by_cases ht : t = 0
            · subst ht
              rcases j with _ | j <;> simp [Nat.testBit_succ]
            · simp [ht]
  · by_cases e20 : q = 20
    · subst e20
      simp [hall]
    · by_cases e21 : q = 21
      · subst e21
        by_cases hg : 32 ≤ group <;> simp [hg, hall]
      · by_cases hc : group / 16 % 2 = 1 <;> simp [h20, e20, e21, hc, hall]

theorem m0pack_congr (n : Nat) (f g : Nat → Bool) (h : ∀ j < n, f j = g j) : pack n f = pack n g := by
  unfold pack
  rw [List.map_congr_left (fun j hj => h j (List.mem_range.mp hj))]

theorem m0pack_bits (n L : Nat) : pack n (fun j => L.testBit j) = L % 2 ^ n := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [pack, CodecBitSliceVerify.pack_testBit, Nat.testBit_mod_two_pow]
  by_cases h : i < n <;> simp [h]

theorem m0far (q group : Nat) : pack 64 (farBit q group) = m0farPack q group % 2 ^ 64 := by
  rw [m0pack_congr 64 _ _ (fun j hj => m0far_bit q group j hj), m0pack_bits]

def m0checks (q : Nat) : Bool :=
  (List.range 243).all (fun high => page (rawCol q) (243*high) 243 == nearTile q high) &&
  (List.range 64).all (fun group => page (rawCol q) (59049+64*group) 64 == m0farPack q group % 2 ^ 64)

theorem m0checks_eq (q : Nat) : checks q = m0checks q := by
  simp only [checks, m0checks, m0far]

theorem q0 : checks 0 = true := by
  rw [m0checks_eq]
  decide +kernel

theorem q1 : checks 1 = true := by
  rw [m0checks_eq]
  decide +kernel

end ECDSAAdd.Entrant.StairArchiveRaw

end

section

namespace ECDSAAdd.Entrant.StairArchiveRaw
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
theorem q2 : checks 2 = true := by
  rw [m0checks_eq]
  decide +kernel

theorem q3 : checks 3 = true := by
  rw [m0checks_eq]
  decide +kernel

end ECDSAAdd.Entrant.StairArchiveRaw

end

section

namespace ECDSAAdd.Entrant.StairArchiveRaw
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
theorem q4 : checks 4 = true := by
  rw [m0checks_eq]
  decide +kernel

theorem q5 : checks 5 = true := by
  rw [m0checks_eq]
  decide +kernel

end ECDSAAdd.Entrant.StairArchiveRaw

end

section

namespace ECDSAAdd.Entrant.StairArchiveRaw
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
theorem q6 : checks 6 = true := by
  rw [m0checks_eq]
  decide +kernel

theorem q7 : checks 7 = true := by
  rw [m0checks_eq]
  decide +kernel

end ECDSAAdd.Entrant.StairArchiveRaw

end

section

namespace ECDSAAdd.Entrant.StairArchiveRaw
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
theorem q8 : checks 8 = true := by
  rw [m0checks_eq]
  decide +kernel

theorem q9 : checks 9 = true := by
  rw [m0checks_eq]
  decide +kernel

end ECDSAAdd.Entrant.StairArchiveRaw

end

section

namespace ECDSAAdd.Entrant.StairArchiveRaw
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
theorem q10 : checks 10 = true := by
  rw [m0checks_eq]
  decide +kernel

theorem q11 : checks 11 = true := by
  rw [m0checks_eq]
  decide +kernel

end ECDSAAdd.Entrant.StairArchiveRaw

end

section

namespace ECDSAAdd.Entrant.StairArchiveRaw
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
theorem q12 : checks 12 = true := by
  rw [m0checks_eq]
  decide +kernel

theorem q13 : checks 13 = true := by
  rw [m0checks_eq]
  decide +kernel

end ECDSAAdd.Entrant.StairArchiveRaw

end

section

namespace ECDSAAdd.Entrant.StairArchiveRaw
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
theorem q14 : checks 14 = true := by
  rw [m0checks_eq]
  decide +kernel

theorem q15 : checks 15 = true := by
  rw [m0checks_eq]
  decide +kernel

end ECDSAAdd.Entrant.StairArchiveRaw

end

section

namespace ECDSAAdd.Entrant.StairArchiveRaw
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
theorem q16 : checks 16 = true := by
  rw [m0checks_eq]
  decide +kernel

theorem q17 : checks 17 = true := by
  rw [m0checks_eq]
  decide +kernel

end ECDSAAdd.Entrant.StairArchiveRaw

end

section

namespace ECDSAAdd.Entrant.StairArchiveRaw
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
theorem q18 : checks 18 = true := by
  rw [m0checks_eq]
  decide +kernel

theorem q19 : checks 19 = true := by
  rw [m0checks_eq]
  decide +kernel

end ECDSAAdd.Entrant.StairArchiveRaw

end

section

namespace ECDSAAdd.Entrant.StairArchiveRaw
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
theorem q20 : checks 20 = true := by
  rw [m0checks_eq]
  decide +kernel

theorem q21 : checks 21 = true := by
  rw [m0checks_eq]
  decide +kernel

end ECDSAAdd.Entrant.StairArchiveRaw

end

section

namespace ECDSAAdd.Entrant.StairArchiveRaw
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
theorem q22 : checks 22 = true := by
  rw [m0checks_eq]
  decide +kernel
end ECDSAAdd.Entrant.StairArchiveRaw

end

section

namespace ECDSAAdd.Entrant.Stair44FirstRow
open ECDSAAdd Arithmetic RecordedQuantum Challenge
open MappedCompressed Secp256k1 BalancedField
open StairConcreteAssembly StairSiteAvoidance StairSiteEasy
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000







end ECDSAAdd.Entrant.Stair44FirstRow

end

section

namespace ECDSAAdd.Entrant.Stair44OuterSites
open ECDSAAdd Arithmetic RecordedQuantum Challenge
open MappedCompressed Secp256k1 BalancedField Baselines
open StairConcreteAssembly StairSiteAvoidance StairSiteEasy Stair44PointMap
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000

theorem ysFit : yList.all (fun r => fit (StairPlaceFast.ugB (duringY r)))=true := by decide +kernel






end ECDSAAdd.Entrant.Stair44OuterSites

end

section

namespace ECDSAAdd.Entrant.Stair44WalkExit
open Arithmetic MappedCompressed
set_option maxRecDepth 15000
set_option maxHeartbeats 1200000
attribute [local irreducible] run wires Rolling1588.Integer.encodePrefix Rolling1588.allEncode

private theorem prefix4 (d : Bool) (j : Nat) :
    Rolling1588.Integer.encodePrefix base d (5*j+5) = Rolling1588.allEncode base d j := by
  let n := 5*j
  have step (l : Nat) (out : l % 5 ≠ 0) :
      Rolling1588.Integer.encodePrefix base d (l+1) = Rolling1588.Integer.encodePrefix base d l := by
    rw [Rolling1588.Integer.encodePrefix, Rolling1588.Integer.packAfter,
      if_neg (fun h => out (History5.packDue_true l h).2), List.append_nil]
  change Rolling1588.Integer.encodePrefix base d (n+4+1) = _
  rw [step (n+4) (by dsimp [n]; omega),step (n+3) (by dsimp [n]; omega),
    step (n+2) (by dsimp [n]; omega),step (n+1) (by dsimp [n]; omega)]
  exact Rolling1588.Integer.encodePrefix_index base d j

private theorem stock_prefix (d : Bool) (i : Nat) (hi : i∈[425,505,506]) :
    Rolling1588.Integer.encodePrefix base d i = Rolling1588.allEncode base d ((i-1)/5) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with e|e|e <;> subst i
  · exact prefix4 d 84
  · exact prefix4 d 100
  · exact Rolling1588.Integer.encodePrefix_index base d 101

private theorem raw_away (d : Bool) (j : Nat) (n : Nat) (hn : n ∈ [1026,1541,1542])
    (bound : 5*j ≤ 512) : base n ∉ wires (Rolling1588.allEncode base d j) := by
  intro used
  have h := List.mem_toFinset.mp (Rolling1588.allEncode_history_support base d j bound used)
  rcases List.mem_append.mp h with a|a
  all_goals obtain ⟨t,ht,et⟩ := List.mem_map.mp a
  all_goals have ht' := List.mem_range'_1.mp ht
  all_goals have e := Nat.add_right_cancel et
  all_goals simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  all_goals (clear * - ht' e hn; omega)

def atExit : List Wire := [base 1542,base 1541,base 1026,base (Placement5.H 0), base (Placement5.H 1)]

theorem ready (d : Bool) (i x p : Nat) (hi : i∈[425,505,506])
    (hp0 : 0 < p) (hpo : p%2=1) (s : State) (stage : Rolling1588.Integer.Stage base d x p i s.basis) :
    ∀ q∈atExit, (pullState (OB5.sig (i-1)) s).basis q = false := by
  have range : 425 ≤ i ∧ i ≤ 506 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    (clear * - hi; omega)
  obtain ⟨raw,hraw,bits⟩ := stage
  let n := (i-1)/5
  have bound : 5*n ≤ i := by dsimp [n]; (clear * - range; omega)
  have labels : ∀q∈atExit, OB5.sig (i-1) q=q :=
    (by decide +kernel : ∀ i∈[425,505,506], ∀ q ∈ atExit, OB5.sig (i-1) q = q) i hi
  have bits' : s.basis = (run (Rolling1588.allEncode base d n) [] raw).basis := bits.trans (by rw [stock_prefix d i hi])
  have f := (W.compactSkywalkStage_fields_iff base _ i (by (clear * - range; omega)) base_pool_nodup raw.basis).mp hraw
  obtain ⟨_, _, _, _, _, carries, _, _, released⟩ := f
  have ca := (regValue_zero _ _).mp carries
  have high : base 1026 ∈ (W.compactSkywalkSignPoolB base i).released :=
    (by decide +kernel : ∀ i∈[425,505,506], base 1026 ∈ (W.compactSkywalkSignPoolB base i).released) i hi
  have old (a : Nat) (ha : a ∈ [1026,1541,1542]) :
      (run (Rolling1588.allEncode base d n) [] raw).basis (base a) = raw.basis (base a) :=
    run_preserves_outside _ [] raw _ (raw_away d n a ha (by (clear * - range bound; omega)))
  have legal : NewHistory5.RawLegal base n raw.basis := by
    intro j hj
    exact W.stage_group_legal base base_pool_nodup x p i (5*j) hp0 hpo (by (clear * - bound hj; omega)) (by (clear * - range; omega)) _ hraw
  have hole (j : Fin 10) (hj : j=5 ∨ j=9) :=
    Rolling1588.allEncode_hole base d base_pool_nodup n 0 (by (clear * - range bound; omega)) (by dsimp [n]; (clear * - range hj; omega)) raw [] legal j hj
  intro q hq
  change s.basis (OB5.sig (i-1) q) = false
  rw [labels q hq,congrFun bits']
  simp only [atExit,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with h|h|h|h|h <;> subst q
  · exact (old 1542 (by decide)).trans (ca _ (by decide))
  · exact (old 1541 (by decide)).trans (ca _ (by decide))
  · exact (old 1026 (by decide)).trans (released _ high)
  · exact hole 5 (Or.inl rfl)
  · exact hole 9 (Or.inr rfl)

def firstClean := [500,501,502,503,504,514,723,724,1541,1542]
theorem first_ready (d : Bool) (x p : Nat) (s : State)
    (stage : Rolling1588.Integer.Stage base d x p 1 s.basis) :
    ∀ i∈firstClean, s.basis (base i)=false := by
  obtain ⟨raw,hraw,bits⟩ := stage
  have tiny : Rolling1588.Integer.encodePrefix base d 1 = [] := by
    simp [Rolling1588.Integer.encodePrefix,Rolling1588.Integer.packAfter,History5.packDue]
  rw [tiny] at bits
  have f := (W.compactSkywalkStage_fields_iff base _ 1 (by decide) base_pool_nodup raw.basis).mp hraw
  obtain ⟨_, _, _, _, ext, carry, _, _, _⟩ := f
  have ex (j : Nat) (h1 : 1 ≤ j) (h2 : j < 512) := (ext j h1 h2).1
  have ca := (regValue_zero _ _).mp carry
  intro i hi
  rw [congrFun bits]
  simp only [run] 
  by_cases small : i ≤ 724
  · rw [show i=(i-258)+258 by simp [firstClean] at hi; (clear * - small hi; omega)]
    exact ex (i-258) (by simp [firstClean] at hi;(clear * - small hi; omega)) (by (clear * - small; omega))
  · have mem : i = 1541 ∨ i=1542 := by simp [firstClean] at hi; (clear * - small hi; omega)
    rcases mem with e|e <;> subst i <;> exact ca _ (by decide)

end ECDSAAdd.Entrant.Stair44WalkExit

end

section

namespace ECDSAAdd.Entrant.Stair44WalkRun
open Arithmetic MappedCompressed Secp256k1 Stair44WalkMap
set_option maxRecDepth 7000
set_option maxHeartbeats 1000000
attribute [local irreducible] run wires measurementCount Rolling1588TickGap.forward
  Rolling1588.Integer.regularForward

def forward (d : Bool) (after : Nat) : Program :=
  renameProgram first (Rolling1588TickGap.forward d 1 15) ++
  renameProgram rest (Rolling1588TickGap.forward d 16 after)

private theorem split (d : Bool) (i n m : Nat) :
    Rolling1588TickGap.forward d i (n+m) =
      Rolling1588TickGap.forward d i n ++ Rolling1588TickGap.forward d (i+n) m := by
  induction n generalizing i with
  | zero => simp [Rolling1588TickGap.forward]
  | succ n ih =>
    simp only [Nat.succ_add,Rolling1588TickGap.forward,List.append_assoc]
    rw [ih]
    congr 3; omega

theorem forward_run (d : Bool) (after x : Nat) (hx0 : 0 < x) (hx : x < p)
    (s actual : State) (m : List Bool)
    (hs : Rolling1588.Integer.Stage base d x p 1 s.basis)
    (input : pullState first actual = s) :
    pullState rest (run (forward d after) m actual) =
      run (Rolling1588TickGap.forward d 1 (15+after)) m s := by
  let a := Rolling1588TickGap.forward d 1 15
  let b := Rolling1588TickGap.forward d 16 after
  let ma := m.take (measurementCount a)
  let mid := run a ma s
  let actualMid := run (renameProgram first a) ma actual
  have ready : pullState first actualMid = mid := by
    change pullState first (run (renameProgram first a) ma actual) = run a ma s
    rw [run_rename _ first.injective, input]
  obtain ⟨hp0,hpo,hp,coprime⟩ := StackOB5.prime_facts x hx0 hx
  have gap : p + 2^32 ≤ 2^256 := by norm_num [p]
  let t := run (Rolling1588.Integer.regularForward base d 1 15) ma s
  have real : mid = pullState (OB5.sig 15) t := by
    have equal := Rolling1588TickGap.forward_gen d x hx0 hx 15 1 (by decide) (by decide) s ma hs
    have init : pullState (OB5.sig 0) s = s := by
      apply State.extensionality _ s
      · rfl
      · funext q; exact congrArg s.basis (OB5.sig_zero q)
    rw [init] at equal
    exact equal
  have stage : Rolling1588.Integer.Stage base d x p 16 t.basis :=
    (Rolling1588.Integer.regularForward_spec base d base_pool_nodup StackOB5.historyAbove x p
      1 15 hp0 hx0 hpo hp gap hx coprime (by decide) s ma hs).2
  have changed : pullState rest actualMid = mid := by
    rw [real]
    exact stage_switch d x p hp0 hpo t actualMid id stage (ready.trans real)
  rw [split d 1 15 after, forward, run_append, run_append, (renameProgram_counts first a).2]
  change pullState rest (run (renameProgram rest b) (m.drop (measurementCount a)) actualMid) =
    run b (m.drop (measurementCount a)) mid
  rw [run_rename _ rest.injective, changed]

def backward (d : Bool) (after : Nat) : Program :=
  renameProgram rest (Rolling1588.reverse d 16 after) ++
  renameProgram first (Rolling1588.reverse d 1 15)

private theorem rsplit (d : Bool) (i n m : Nat) :
    Rolling1588.reverse d i (n+m) =
      Rolling1588.reverse d (i+n) m ++ Rolling1588.reverse d i n := by
  induction n generalizing i with
  | zero => simp [Rolling1588.reverse]
  | succ n ih =>
    simp only [Nat.succ_add, Rolling1588.reverse, ih, List.append_assoc]
    congr 3

theorem backward_run (d : Bool) (after x : Nat) (bound : 16 + after ≤ 512)
    (hx0 : 0 < x) (hx : x < p) (s v actual : State) (enc m : List Bool)
    (hs : Rolling1588.Integer.Stage base d x p 16 s.basis)
    (agree : ∀q ∈ skywalkPoolWires base, v.basis q =
      (run (Rolling1588.Integer.regularForward base d 16 after) enc s).basis q)
    (input : pullState rest actual = pullState (OB5.sig (16 + after - 1)) v) :
    pullState first (run (backward d after) m actual) =
      run (Rolling1588.reverse d 1 (15+after)) m (pullState (OB5.sig (16 + after - 1)) v) := by
  let a := Rolling1588.reverse d 16 after
  let b := Rolling1588.reverse d 1 15
  let ma := m.take (measurementCount a)
  let t := run (Rolling1588.Integer.regularReverse base d 16 after) ma v
  let mid := run a ma (pullState (OB5.sig (16+after-1)) v)
  let actualMid := run (renameProgram rest a) ma actual
  have ready : pullState rest actualMid = mid := by
    change pullState rest (run (renameProgram rest a) ma actual) = _
    rw [run_rename _ rest.injective,input]
  have result := Rolling1588.Integer.reverse_gen d x hx0 hx after 16 (by decide) bound s enc v ma hs agree
  have mid_eq : mid = pullState (OB5.sig 15) t := by
    change run (Rolling1588.reverse d 16 after) _ _ = _
    rw [← Rolling1588.Integer.reverse_eq_packets]
    exact result.1
  obtain ⟨hp0,hpo,_,_⟩ := StackOB5.prime_facts x hx0 hx
  have pool : switchSites.all (fun q => decide (OB5.sig 15 q ∈ skywalkPoolWires base)) = true := by
    decide +kernel
  have clean : ∀q∈switchSites, mid.basis q = false := by
    intro q hq
    rw [mid_eq]
    change t.basis (OB5.sig 15 q) = false
    have member := of_decide_eq_true (List.all_eq_true.mp pool q hq)
    exact (result.2 _ member).trans (stage_clean d x p hp0 hpo s hs q hq)
  have changed : pullState first actualMid = mid := (switch_at actualMid mid id clean).mpr ready
  rw [rsplit d 1 15 after, backward, run_append, run_append, (renameProgram_counts rest a).2]
  change pullState first (run (renameProgram first b) (m.drop (measurementCount a)) actualMid) =
    run b (m.drop (measurementCount a)) mid
  rw [run_rename _ first.injective,changed]

theorem metrics (d : Bool) (n : Nat) :
    (toffoliCount (forward d n) = toffoliCount (Rolling1588TickGap.forward d 1 (15+n)) ∧
     measurementCount (forward d n) = measurementCount (Rolling1588TickGap.forward d 1 (15+n)) ∧
     Challenge.gateSlots (forward d n) = Challenge.gateSlots (Rolling1588TickGap.forward d 1 (15+n))) ∧
    (toffoliCount (backward d n) = toffoliCount (Rolling1588.reverse d 1 (15+n)) ∧
     measurementCount (backward d n) = measurementCount (Rolling1588.reverse d 1 (15+n)) ∧
     Challenge.gateSlots (backward d n) = Challenge.gateSlots (Rolling1588.reverse d 1 (15+n))) := by
  rw [split d 1 15 n,rsplit d 1 15 n]
  simp only [forward,backward,toffoliCount_append,measurementCount_append,Challenge.gateSlots_append,
    (renameProgram_counts _ _).1,(renameProgram_counts _ _).2,Baselines.rename_gateSlots, and_self]

end ECDSAAdd.Entrant.Stair44WalkRun

end

section

namespace ECDSAAdd.Entrant.ArchiveFieldScratch
open ECDSAAdd Arithmetic MappedCompressed
open StairPhysicalLayout StairOuterPlacement StairField2V3Delta StairField2V3Replay

def indices := List.range' 8 104
def hole (k : Nat) := OB5.sig 511 (base (Placement5.H k))
def phys (k : Nat) := StairPlaceFast.outerPlaceB (hole k)

set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

open StairField2V3RecScratch

def packetSites (j : Nat) : List Wire := (List.range 10).flatMap (fun i =>
  [letterSite (5*j+i)] ++ (if i%5=2 ∨ i%5=4 then [] else [sLetter (5*j+i)]))

def layout (j : Nat) := (packetSites j).map StairPlaceFast.outerPlaceB ++ 4835 :: indices.map phys

theorem tag_root : StairPlaceFast.outerPlaceB (base 720) = 4835 := by decide +kernel

def transientPhysical : List Wire := [4909, 4911, 4914, 4916, 4919, 4921, 4924, 4926, 4929, 4931, 4934, 4936, 4939, 4941, 4944, 4946, 4949, 4951, 4954, 4956, 4959, 4961, 4964, 4966, 4969, 4971, 4974, 4976, 4979, 4981, 4984, 4986, 4989, 4991, 4994, 4996, 4999, 5001, 5004, 5006, 5009, 5011, 5014, 5016, 5019, 5021, 5024, 5026, 5029, 5031, 5034, 5036, 5039, 5041, 5044, 5046, 5049, 5051, 5054, 5056, 5059, 5061, 5064, 5066, 5069, 5071, 5074, 5076, 5079, 5081, 5084, 5086, 5089, 5091, 5094, 5096, 5099, 5101, 5104, 5106, 5109, 5111, 5114, 5116, 5119, 5121, 5124, 5126, 5129, 5131, 5134, 5136, 5139, 5141, 0, 5653, 5650, 5648, 5645, 5643, 5640, 5638, 5635, 5633]

theorem transient_exact : indices.map phys = transientPhysical := by decide +kernel

theorem permanent_exact : (4835 :: transientPhysical).Nodup ∧
    transientPhysical.all Stair44OuterSites.fit = true := by decide +kernel

def packetOK (j : Nat) : Bool := Id.run do
  let a := (packetSites j).map StairPlaceFast.outerPlaceB
  return a.length == 16 && decide a.Nodup && a.all (fun q =>
    Stair44OuterSites.fit q && decide (q ∉ 4835 :: transientPhysical))

/-- replay relief (helper-m0): `q ∉ 4835 :: transientPhysical` as one bit test of a cached mask, instead of a
106-element list scan for every site of every packet. -/
theorem m0afs_nm (l : List Wire) (q : Wire) : decide (q ∉ l) = !(StairLoan.maskOf l).testBit q := by
  rw [decide_not, StairLoan.testBit_maskOf]

def m0pOK (j : Nat) : Bool :=
  let a := (packetSites j).map StairPlaceFast.outerPlaceB
  a.length == 16 && decide a.Nodup && a.all (fun q =>
    Stair44OuterSites.fit q && !(StairLoan.maskOf (4835 :: transientPhysical)).testBit q)

theorem m0pOK_eq : packetOK = m0pOK := by
  funext j
  simp only [packetOK, m0pOK, Id.run, m0afs_nm]
  rfl

private theorem p1 : ((List.range' 1 4).all packetOK) = true := by
  rw [m0pOK_eq]
  decide +kernel

private theorem p5 : ((List.range' 5 4).all packetOK) = true := by
  rw [m0pOK_eq]
  decide +kernel

private theorem p9 : ((List.range' 9 4).all packetOK) = true := by
  rw [m0pOK_eq]
  decide +kernel

private theorem p13 : ((List.range' 13 4).all packetOK) = true := by
  rw [m0pOK_eq]
  decide +kernel

private theorem p17 : ((List.range' 17 4).all packetOK) = true := by
  rw [m0pOK_eq]
  decide +kernel

private theorem p21 : ((List.range' 21 4).all packetOK) = true := by
  rw [m0pOK_eq]
  decide +kernel

private theorem p25 : ((List.range' 25 4).all packetOK) = true := by
  rw [m0pOK_eq]
  decide +kernel

private theorem p29 : ((List.range' 29 4).all packetOK) = true := by
  rw [m0pOK_eq]
  decide +kernel

private theorem p33 : ((List.range' 33 4).all packetOK) = true := by
  rw [m0pOK_eq]
  decide +kernel

private theorem p37 : ((List.range' 37 4).all packetOK) = true := by
  rw [m0pOK_eq]
  decide +kernel

private theorem p41 : ((List.range' 41 4).all packetOK) = true := by
  rw [m0pOK_eq]
  decide +kernel

private theorem p45 : ((List.range' 45 4).all packetOK) = true := by
  rw [m0pOK_eq]
  decide +kernel

private theorem p49 : ((List.range' 49 4).all packetOK) = true := by
  rw [m0pOK_eq]
  decide +kernel

private theorem p53 : ((List.range' 53 4).all packetOK) = true := by
  rw [m0pOK_eq]
  decide +kernel

private theorem p57 : ((List.range' 57 4).all packetOK) = true := by
  rw [m0pOK_eq]
  decide +kernel

private theorem p61 : ((List.range' 61 4).all packetOK) = true := by
  rw [m0pOK_eq]
  decide +kernel

private theorem p65 : ((List.range' 65 4).all packetOK) = true := by
  rw [m0pOK_eq]
  decide +kernel

private theorem p69 : ((List.range' 69 4).all packetOK) = true := by
  rw [m0pOK_eq]
  decide +kernel

private theorem p73 : ((List.range' 73 4).all packetOK) = true := by
  rw [m0pOK_eq]
  decide +kernel

private theorem p77 : ((List.range' 77 4).all packetOK) = true := by
  rw [m0pOK_eq]
  decide +kernel

private theorem p81 : ((List.range' 81 3).all packetOK) = true := by
  rw [m0pOK_eq]
  decide +kernel

theorem packets_exact : (List.range' 1 83).all packetOK = true := by
  change (List.range' 1 4 ++ List.range' 5 4 ++ List.range' 9 4 ++ List.range' 13 4 ++ List.range' 17 4 ++ List.range' 21 4 ++ List.range' 25 4 ++ List.range' 29 4 ++ List.range' 33 4 ++ List.range' 37 4 ++ List.range' 41 4 ++ List.range' 45 4 ++ List.range' 49 4 ++ List.range' 53 4 ++ List.range' 57 4 ++ List.range' 61 4 ++ List.range' 65 4 ++ List.range' 69 4 ++ List.range' 73 4 ++ List.range' 77 4 ++ List.range' 81 3).all packetOK = true
  simp only [List.all_append, p1, p5, p9, p13, p17, p21, p25, p29, p33, p37, p41, p45, p49, p53, p57, p61, p65, p69, p73, p77, p81, Bool.and_self]

end ECDSAAdd.Entrant.ArchiveFieldScratch

end

section

namespace ECDSAAdd.Entrant.StairArchiveRaw
open CodecBitSliceVerify StairArchiveGates
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

theorem checked (q : Nat) (h : q<23) : checks q = true := by
  interval_cases q
  · exact q0
  · exact q1
  · exact q2
  · exact q3
  · exact q4
  · exact q5
  · exact q6
  · exact q7
  · exact q8
  · exact q9
  · exact q10
  · exact q11
  · exact q12
  · exact q13
  · exact q14
  · exact q15
  · exact q16
  · exact q17
  · exact q18
  · exact q19
  · exact q20
  · exact q21
  · exact q22

def toDigit (p : Bool × Bool) : Fin 3 :=
  if p.1 then 2 else if p.2 then 1 else 0

def rank5 (a b c d e : Fin 3) : Nat := 81*a.val+27*b.val+9*c.val+3*d.val+e.val
def rankAt (cells : Nat → Bool × Bool) (k : Nat) := rank5
  (toDigit (cells k)) (toDigit (cells (k+1))) (toDigit (cells (k+2)))
  (toDigit (cells (k+3))) (toDigit (cells (k+4)))

private theorem radix : ∀ a b c d e : Fin 3, rank5 a b c d e < 243 ∧
    ∀ i : Fin 5, rank5 a b c d e / 3^(4-i.val) % 3 =
      ([a.val,b.val,c.val,d.val,e.val] : List Nat)[i.val]! := by decide +kernel

theorem rank_lt (cells : Nat → Bool × Bool) (k : Nat) : rankAt cells k < 243 :=
  (radix _ _ _ _ _).1

theorem digit_at (cells : Nat → Bool × Bool) (k i : Nat) (hi : i<5) :
    rankAt cells k / 3^(4-i) % 3 = (toDigit (cells (k+i))).val := by
  have h := (radix (toDigit (cells k)) (toDigit (cells (k+1))) (toDigit (cells (k+2)))
    (toDigit (cells (k+3))) (toDigit (cells (k+4)))).2 ⟨i,hi⟩
  interval_cases i <;> exact h

def letterBit (p : Bool × Bool) (q : Nat) := if q%2=0 then p.1 else p.2

theorem ranked_letter (cells : Nat → Bool × Bool) (k q : Nat) (hq : q<10)
    (ok : cells (k+q/2) ≠ (true,true)) :
    trit q (rankAt cells k) = letterBit (cells (k+q/2)) q := by
  unfold trit
  rw [digit_at cells k (q/2) (by omega)]
  generalize hh : cells (k+q/2)=p at *
  rcases p with ⟨a,b⟩
  cases a <;> cases b <;> by_cases t : q%2=0 <;> simp_all [toDigit,letterBit]

def rawBit (cells : Nat → Bool × Bool) (far u c : Bool) (q : Nat) : Bool :=
  if q<20 then letterBit (cells (q/2)) q
  else if q=20 then far else if q=21 then u else c

def nearRow (cells : Nat → Bool × Bool) := 243*rankAt cells 0 + rankAt cells 5

theorem near_member (cells : Nat → Bool × Bool) (ok : ∀ i<10, cells i ≠ (true,true)) :
    nearRow cells < 63145 ∧ ∀ q<23, (rawCol q).testBit (nearRow cells) =
      rawBit cells false false false q := by
  have hi := rank_lt cells 0
  have lo := rank_lt cells 5
  refine ⟨by unfold nearRow; omega, ?_⟩
  intro q hq
  rw [nearRow, near_bit q _ _ (checked q hq) hi lo]
  unfold rawBit
  by_cases h : q<10
  · rw [if_pos h, if_pos (by (clear * - hq h; omega) : q<20)]
    simpa only [Nat.zero_add] using ranked_letter cells 0 q h (by apply ok; (clear * - hq h; omega))
  · rw [if_neg h]
    by_cases t : q<20
    · rw [if_pos t, if_pos t]
      have div : 5+(q-10)/2=q/2 := by (clear * - hq h t; omega)
      have rem : (q-10)%2=q%2 := by (clear * - hq h t div; omega)
      rw [ranked_letter cells 5 (q-10) (by (clear * - hq h t div rem; omega)) (by apply ok; (clear * - hq h t div rem; omega)), div]
      unfold letterBit
      rw [rem]
    · simp [t]

def farCells (u : Bool) (mask i : Nat) : Bool × Bool :=
  (!(mask.testBit i), !u && mask.testBit i && (mask % 2^i == 0))

def farRow (u c : Bool) (mask : Nat) := 59049 + 1024*(2*u.toNat+c.toNat)+mask

theorem far_member (u c : Bool) (mask : Nat) (hm : mask<1024) :
    farRow u c mask < 63145 ∧ ∀ q<23, (rawCol q).testBit (farRow u c mask) =
      rawBit (farCells u mask) true u c q := by
  let group := 32*u.toNat+16*c.toNat+mask/64
  let lo := mask%64
  have split : farRow u c mask=59049+64*group+lo := by
    cases u <;> cases c <;> simp [farRow, group, lo] <;> omega
  have limit : group<64 := by cases u <;> cases c <;> simp [group] <;> omega
  have low : lo<64 := Nat.mod_lt _ (by decide)
  have packed : group%16*64+lo=mask := by cases u <;> cases c <;> simp [group,lo] <;> omega
  have utag : decide (32≤group)=u := by cases u <;> cases c <;> simp [group] <;> omega
  have ctag : decide (group/16%2=1)=c := by cases u <;> cases c <;> simp [group] <;> omega
  refine ⟨by omega, ?_⟩
  intro q hq
  rw [split, far_bit q group lo (checked q hq) limit low]
  simp only [farBit, packed, utag, ctag, rawBit, letterBit, farCells]

end ECDSAAdd.Entrant.StairArchiveRaw

end

section

namespace ECDSAAdd.Entrant.Stair44WalkSites
open Arithmetic MappedCompressed
set_option maxRecDepth 6000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

def retired : List Wire := [base 1542,base 1026,base 1541,base 723,base 724]
def blocked (i : Nat) : List Wire := if i < 16 then
  [base 500,base 514,base 501,base 723,base 724]
  else [base (Placement5.H 0),base 514,base (Placement5.H 1),base 723,base 724]

def interval (a b q : Nat) : Prop := base a ≤ q ∧ q ≤ base b

def permitted (i q : Nat) : Prop :=
  let n := W.compactSkywalkTickPreWidth i
  interval (i-1) (i+n) q ∨ q = base (1028+i) ∨ interval 770 (770+n-1) q ∨
  interval 1540 (1540+n-2) q ∨
  interval (i-5) (i-5+4) q ∨ interval (1028+(i-5)) (1028+(i-5)+4) q

private def inB (a b q : Nat) := Nat.ble (a+16) q && Nat.ble q (b+16)

private def allowed (i q : Nat) : Bool :=
  let n := W.compactSkywalkTickPreWidth i
  inB (i-1) (i+n) q || Nat.beq q (1028+i+16) || inB 770 (770+n-1) q ||
    inB 1540 (1540+n-2) q || inB (i-5) (i-5+4) q || inB (1028+(i-5)) (1028+(i-5)+4) q

private theorem allowed_spec (i q : Nat) : allowed i q = true ↔ permitted i q := by
  simp [allowed,permitted,inB,interval,base,Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq,
    Nat.beq_eq,or_assoc]

private theorem table : (List.range' 1 505).all (fun i => (blocked i).all
    (fun q => !allowed i (OB5.sig i q))) = true := by decide +kernel

private theorem no_label {i q : Nat} (hi : i ∈ List.range' 1 505) (hq : q ∈ blocked i) :
    ¬permitted i (OB5.sig i q) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp table i hi) q hq
  intro hp
  rw [(allowed_spec _ _).mpr hp] at h
  exact Bool.noConfusion h

private theorem block_range {a n q : Nat} (h : q ∈ wireBlock base a n) :
    base a ≤ q ∧ q < base (a+n) := by
  obtain ⟨i,mi,rfl⟩ := List.mem_map.mp h
  obtain ⟨lo,hi⟩ := List.mem_range'_1.mp mi
  change a+16 ≤ i+16 ∧ i+16 < a+n+16
  omega

private theorem tick_sites (i : Nat) (hpos : 0 < i) (hi : i < 512) (q : Wire)
    (hq : q ∈ (W.compactSkywalkTickLayout base i).wires) : permitted i q := by
  have n := (W.compactSkywalkTick_width_bounds i hi).1
  let k := W.compactSkywalkTickPreWidth i
  change 3 ≤ k at n
  change q ∈ _ :: _ :: _ :: _ :: _ :: ((_ ++ [_]) ++ (_ ++ [_]) ++ _) at hq
  simp only [List.mem_cons,List.mem_append,List.mem_singleton,List.not_mem_nil,or_false] at hq
  change (q = base (skywalkPoolPreviousId i) ∨ q = base (1028+i) ∨ q = base (i+k) ∨
    q = base i ∨ q = base 770 ∨ ((q ∈ wireBlock base (i+1) (k-2) ∨ q = base (i+k-1)) ∨
    (q ∈ wireBlock base 771 (k-2) ∨ q = base (770+k-1))) ∨ q ∈ wireBlock base 1540 (k-1)) at hq
  unfold permitted interval
  dsimp only [k] at hq n
  rcases hq with h|h|h|h|h|((h|h)|(h|h))|h
  · unfold skywalkPoolPreviousId at h
    rw [if_neg (by omega)] at h
    subst q
    left; constructor <;> simp only [base,Wire] <;> omega
  · exact Or.inr (Or.inl h)
  · subst q; left; constructor <;> simp only [base,Wire] <;> omega
  · subst q; left; constructor <;> simp only [base,Wire] <;> omega
  · subst q; right; right; left; constructor <;> simp only [base,Wire] <;> omega
  · obtain ⟨lo,hi'⟩ := block_range h
    left; constructor <;> simp only [base,Wire] at * <;> omega
  · subst q; left; constructor <;> simp only [base,Wire] <;> omega
  · obtain ⟨lo,hi'⟩ := block_range h
    right; right; left; constructor <;> simp only [base,Wire] at * <;> omega
  · subst q; right; right; left; constructor <;> simp only [base,Wire] <;> omega
  · obtain ⟨lo,hi'⟩ := block_range h
    right; right; right; left; constructor <;> simp only [base,Wire] at * <;> omega

private def packetWires (i : Nat) : Finset Wire :=
  Finset.univ.image (History5.historyMap base (i-5))

private theorem first_packet (d : Bool) :
    wires (Rolling1588.Integer.packFirst base d 5) ⊆ packetWires 5 ∧
    wires (Rolling1588.unpackAtTick d 5) ⊆ packetWires 5 := by cases d <;> decide +kernel

private theorem packet_sites (d : Bool) (i q : Nat)
    (hq : q ∈ wires (Rolling1588.Integer.packFirst base d i) ∨
      q ∈ wires (Rolling1588.unpackAtTick d i)) : permitted i q := by
  have site : ∃ j : Fin 10, q = History5.historyMap base (i-5) j := by
    by_cases first : i=5
    · subst i
      have hp : q ∈ packetWires 5 := hq.elim (fun h => (first_packet d).1 h) (fun h => (first_packet d).2 h)
      obtain ⟨j,_,e⟩ := Finset.mem_image.mp hp
      exact ⟨j,e.symm⟩
    · rcases hq with h|h
      · rw [Rolling1588.Integer.packFirst,if_neg first,Rolling1588.Integer.pack_support_eq] at h
        unfold History5.packAfter at h
        split at h
        · exact History5.history_gate_mem base (i-5) _ (Or.inl rfl) q h
        · simp [wires] at h
      · rw [← Rolling1588.Integer.unpackFirst_base,Rolling1588.Integer.unpackFirst,if_neg first,
          Rolling1588.Integer.decodeBefore_support_eq] at h
        unfold History5.decodeBefore at h
        split at h
        · exact History5.history_gate_mem base (i-5) _ (Or.inr rfl) q h
        · simp [wires] at h
  obtain ⟨j,rfl⟩ := site
  have lim := j.isLt
  unfold permitted interval History5.historyMap History5.historyId
  right; right; right; right
  split_ifs
  · left; constructor <;> simp only [base,Wire] <;> omega
  · right; constructor <;> simp only [base,Wire] <;> omega

private theorem step (d : Bool) (i q : Nat) (hi : i ∈ List.range' 1 505) (hb : q ∈ blocked i) :
    q ∉ wires (renameProgram (OB5.sig i)
      (TickRanges.tick base i ++ Rolling1588.Integer.packFirst base d i)) ∧
    q ∉ wires (renameProgram (OB5.sig i)
      (Rolling1588.unpackAtTick d i ++ W.ReverseCarry.compactReceiverTick base i)) := by
  obtain ⟨lo,up⟩ := List.mem_range'_1.mp hi
  have il : i < 512 := by omega
  have exclude (x : Wire) (eq : OB5.sig i x = q) (hp : permitted i x) : False := by
    have inv := congrArg (OB5.sig i) eq
    rw [OB5.sig_invol i (by omega)] at inv
    exact no_label hi hb (inv ▸ hp)
  constructor <;> intro used <;> rw [renameProgram_support] at used <;>
    obtain ⟨x,member,eq⟩ := Finset.mem_image.mp used <;> apply exclude x eq <;>
    rw [wires_append,Finset.mem_union] at member
  · rcases member with ht|hc
    · exact tick_sites i lo il x (List.mem_toFinset.mp
        (W.repairedTick_support base i il base_pool_nodup
          (TickRanges.tick_support base i il base_pool_nodup ht)))
    · exact packet_sites d i x (Or.inl hc)
  · rcases member with hc|ht
    · exact packet_sites d i x (Or.inr hc)
    · exact tick_sites i lo il x (List.mem_toFinset.mp
        (W.ReverseCarry.compactReceiverTick_support base i il base_pool_nodup ht))

private theorem windows (d : Bool) (q : Wire) (n i : Nat) (lo : 1 ≤ i) (up : i+n ≤ 506)
    (hb : ∀ j, i ≤ j → j < i+n → q ∈ blocked j) :
    q ∉ wires (Rolling1588TickGap.forward d i n) ∧ q ∉ wires (Rolling1588.reverse d i n) := by
  induction n generalizing i with
  | zero => simp [Rolling1588TickGap.forward,Rolling1588.reverse,wires]
  | succ n ih =>
    have a := step d i q (List.mem_range'_1.mpr ⟨lo,by omega⟩) (hb i (le_refl i) (by omega))
    have b := ih (i+1) (by omega) (by omega) (fun j l h => hb j (by omega) (by omega))
    simp only [Rolling1588TickGap.forward,Rolling1588.reverse,wires_append,Finset.mem_union,not_or]
    exact ⟨⟨a.1,b.1⟩,⟨b.2,a.2⟩⟩

theorem idle514 (d : Bool) (i n : Nat) (lo : 1 ≤ i) (hi : i+n ≤ 506) :
    base 514 ∉ wires (Rolling1588TickGap.forward d i n) ∧
    base 514 ∉ wires (Rolling1588.reverse d i n) :=
  windows d _ n i lo hi (fun j _ _ => by unfold blocked; split <;> simp)

private theorem early_map : ∀ z ∈ retired, ∀ y : Wire, Stair44WalkMap.first y=z →
    y ∈ blocked 1 := by
  intro z hz y eq
  have r := congrArg Stair44WalkMap.first.symm eq
  rw [Equiv.symm_apply_apply] at r
  rw [r]
  exact (by decide +kernel : ∀z∈retired, Stair44WalkMap.first.symm z ∈ blocked 1) z hz

private theorem late_map : ∀ z ∈ retired, ∀ y : Wire, Stair44WalkMap.rest y=z →
    y ∈ blocked 16 := by
  intro z hz y eq
  have r := congrArg Stair44WalkMap.rest.symm eq
  rw [Equiv.symm_apply_apply] at r
  rw [r]
  exact (by decide +kernel : ∀z∈retired, Stair44WalkMap.rest.symm z ∈ blocked 16) z hz

attribute [local irreducible] wires renameProgram Rolling1588.reverse Rolling1588TickGap.forward
theorem routed_free (d : Bool) (n : Nat) (le : 16+n ≤ 506) (q : Wire) (hq : q∈retired) :
    q ∉ wires (Stair44WalkRun.forward d n) ∧ q ∉ wires (Stair44WalkRun.backward d n) := by
  have a (w : Wire) (eq : Stair44WalkMap.first w=q) := windows d w 15 1 (by decide) (by decide)
    (fun j _ hj => by simpa [blocked,show j<16 by omega] using early_map q hq w eq)
  have b (w : Wire) (eq : Stair44WalkMap.rest w=q) := windows d w n 16 (by decide) le
    (fun j hj _ => by simpa [blocked,show ¬j<16 by omega] using late_map q hq w eq)
  unfold Stair44WalkRun.forward Stair44WalkRun.backward
  simp only [wires_append,Finset.mem_union,renameProgram_support,Finset.mem_image,not_or]
  exact ⟨⟨fun ⟨w,hw,e⟩ => (a w e).1 hw, fun ⟨w,hw,e⟩ => (b w e).1 hw⟩,
    ⟨fun ⟨w,hw,e⟩ => (b w e).2 hw,fun ⟨w,hw,e⟩ => (a w e).2 hw⟩⟩

end ECDSAAdd.Entrant.Stair44WalkSites

end

section

namespace ECDSAAdd.Entrant.StairArchiveInactive
open Arithmetic MappedCompressed ArchiveFieldScratch StairPhysicalLayout

set_option maxHeartbeats 900000
set_option maxRecDepth 22000

def rebinder : List Wire → List Wire → Equiv.Perm Wire
  | r::rs,h::hs => (rebinder rs hs).trans (Equiv.swap r h)
  | _, _ => Equiv.refl _

theorem hosts_eq (rs hs : List Wire) (p : Program) :
    StairLoan.rebindMany rs hs p = renameProgram (rebinder rs hs) p := by
  have hid : p = renameProgram id p := (StairField2V3Win.renameProgram_id' p).symm
  induction rs generalizing hs with
  | nil => exact hid
  | cons r rs ih =>
    cases hs with
    | nil => exact hid
    | cons h hs =>
      rw [StairLoan.rebindMany, ih, renameProgram_comp]
      rfl

def host := rebinder StairSchedule.exclusiveRoles (hosts 87)
def packet (d : Bool) (j : Nat) := StairLoan.rebindMany StairSchedule.exclusiveRoles (hosts 87)
  (renameProgram (OB5.sig 511) (StairGroups.packet d 0 j))

def preimage (j : Nat) (q : Wire) := (shifted (Placement5.pi j)).symm (OB5.sig 511 (host.symm q))
def savedSites (j : Nat) (second : Bool) := base 720 ::
  (if second then (packetSites j).take 8 else (packetSites j).drop 8)

def cover (j : Nat) := [base 2400,base 2409,base 2410] ++ Q6EndpointCell.ids.map base ++
  (List.finRange 10).map (History5.historyMap base (5*j))

theorem cover_read (j : Nat) {q : Wire} (used : q ∈ FrontierReplay1591.readSites (5*j)) :
    q ∈ cover j := by
  simp only [FrontierReplay1591.readSites, FrontierReplay1591.fieldSites,
    Finset.mem_union, List.mem_toFinset, Finset.mem_insert, Finset.mem_singleton,
    List.mem_cons] at used
  simp only [cover, List.mem_append, List.mem_cons]
  rcases used with ((h | h) | (h | h)) | h
  · tauto
  · tauto
  · tauto
  · tauto
  · have img := (ParityCodec5New.supportAt (History5.historyMap base (5*j))).1 h
    obtain ⟨i, _, eq⟩ := Finset.mem_image.mp img
    exact Or.inr (List.mem_map.mpr ⟨i, List.mem_finRange _, eq⟩)

attribute [local irreducible] wires renameProgram StairGroups.packet Rolling1588.basePacket StairLoan.rebindMany rebinder

theorem original (d : Bool) (j : Nat) (hj : j<102) {q : Wire} (used : q∈wires (packet d j)) :
    preimage j q ∈ cover j := by
  rw [packet, hosts_eq, renameProgram_support] at used
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp used
  rw [renameProgram_support] at hb
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
  rw [StairGroups.packet_zero, Rolling1588.packet, renameProgram_support] at ha
  obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp ha
  have back : preimage j (host (OB5.sig 511 (shifted (Placement5.pi j) r))) = r := by
    simp only [preimage, Equiv.symm_apply_apply, OB5.sig_invol 511 (by decide)]
  exact (back.symm ▸ cover_read j (Rolling1588.basePacket_readSites_support d j hj hr) : preimage j (host (OB5.sig 511 (shifted (Placement5.pi j) r))) ∈ cover j)

def safe (j : Nat) (second : Bool) := (savedSites j second).all (fun q =>
  decide (preimage (if second then j+1 else j) q ∉ cover (if second then j+1 else j)))

end ECDSAAdd.Entrant.StairArchiveInactive

end

section

namespace ECDSAAdd.Entrant.ArchiveFieldScratch
open Arithmetic
set_option maxHeartbeats 300000
set_option maxRecDepth 10000

def port (j q : Nat) : Wire := (layout j)[q]?.getD q

theorem layout_frame (j : Nat) (hj : j∈List.range' 1 83) :
    (layout j).Nodup ∧ (layout j).length=121 := by
  have h := List.all_eq_true.mp packets_exact j hj
  dsimp only [packetOK, Id.run, pure] at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  have eq : layout j = (packetSites j).map StairPlaceFast.outerPlaceB ++ 4835 :: transientPhysical := by
    exact congrArg (fun xs => (packetSites j).map StairPlaceFast.outerPlaceB ++ 4835 :: xs) transient_exact
  rw [eq]
  refine ⟨List.nodup_append'.mpr ⟨h.1.2, permanent_exact.1, ?_⟩, ?_⟩
  · apply List.disjoint_left.mpr
    intro q hq
    have val := List.all_eq_true.mp h.2 _ hq
    simp only [Bool.and_eq_true, decide_eq_true_eq] at val
    exact val.2
  · rw [List.length_append, h.1.1]
    rfl

theorem port_inj (j : Nat) (hj : j∈List.range' 1 83) :
    ∀ a∈Finset.range 121,∀ b∈Finset.range 121,port j a = port j b → a=b := by
  obtain ⟨hn, hl⟩ := layout_frame j hj
  intro a ha b hb e
  have al : a < (layout j).length := hl ▸ Finset.mem_range.mp ha
  have bl : b < (layout j).length := hl ▸ Finset.mem_range.mp hb
  simp only [port, List.getElem?_eq_getElem al, List.getElem?_eq_getElem bl, Option.getD_some] at e
  exact List.Nodup.getElem_inj_iff hn |>.mp e

def within (w : Nat) (i : Instr) := decide (∀ q∈i.wires, q<w)

theorem bounded {p : Program} (w : Nat) (h : p.all (within w)=true) :
    wires p ⊆ Finset.range w := by
  induction p with
  | nil => simp [wires]
  | cons i p ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    have a : ∀ q∈i.wires, q<w := of_decide_eq_true h.1
    rw [wires, Finset.union_subset_iff]
    exact ⟨fun q hq => Finset.mem_range.mpr (a q hq), ih h.2⟩

end ECDSAAdd.Entrant.ArchiveFieldScratch

end

section

namespace ECDSAAdd.Entrant.StairArchiveInactive
set_option maxRecDepth 20000
set_option maxHeartbeats 1500000

/-- replay relief (helper-m0): `q ∉ l` as one bit test of the mask of `l`, so `cover j` is evaluated once per
`safe` call instead of once per saved site. -/
theorem m0notmem_mask (l : List Wire) (q : Wire) : decide (q ∉ l) = !(StairLoan.maskOf l).testBit q := by
  rw [decide_not, StairLoan.testBit_maskOf]

theorem b0 : (safe 16 false && safe 16 true) = true := by
  simp only [safe, m0notmem_mask]
  decide +kernel

theorem b1 : (safe 19 false && safe 19 true) = true := by
  simp only [safe, m0notmem_mask]
  decide +kernel

theorem b2 : (safe 22 false && safe 22 true) = true := by
  simp only [safe, m0notmem_mask]
  decide +kernel

theorem b3 : (safe 25 false && safe 25 true) = true := by
  simp only [safe, m0notmem_mask]
  decide +kernel


end ECDSAAdd.Entrant.StairArchiveInactive

end

section

namespace ECDSAAdd.Entrant.StairArchiveInactive
set_option maxRecDepth 20000
set_option maxHeartbeats 1500000

theorem b4 : (safe 28 false && safe 28 true) = true := by
  simp only [safe, m0notmem_mask]
  decide +kernel

theorem b5 : (safe 31 false && safe 31 true) = true := by
  simp only [safe, m0notmem_mask]
  decide +kernel

theorem b6 : (safe 34 false && safe 34 true) = true := by
  simp only [safe, m0notmem_mask]
  decide +kernel

theorem b7 : (safe 37 false && safe 37 true) = true := by
  simp only [safe, m0notmem_mask]
  decide +kernel


end ECDSAAdd.Entrant.StairArchiveInactive

end

section

namespace ECDSAAdd.Entrant.StairArchiveInactive
set_option maxRecDepth 20000
set_option maxHeartbeats 1500000

theorem b8 : (safe 40 false && safe 40 true) = true := by
  simp only [safe, m0notmem_mask]
  decide +kernel

theorem b9 : (safe 43 false && safe 43 true) = true := by
  simp only [safe, m0notmem_mask]
  decide +kernel

theorem b10 : (safe 46 false && safe 46 true) = true := by
  simp only [safe, m0notmem_mask]
  decide +kernel

theorem b11 : (safe 49 false && safe 49 true) = true := by
  simp only [safe, m0notmem_mask]
  decide +kernel


end ECDSAAdd.Entrant.StairArchiveInactive

end

section

namespace ECDSAAdd.Entrant.StairArchiveInactive
set_option maxRecDepth 20000
set_option maxHeartbeats 1500000

theorem b12 : (safe 52 false && safe 52 true) = true := by
  simp only [safe, m0notmem_mask]
  decide +kernel

theorem b13 : (safe 55 false && safe 55 true) = true := by
  simp only [safe, m0notmem_mask]
  decide +kernel

theorem b14 : (safe 58 false && safe 58 true) = true := by
  simp only [safe, m0notmem_mask]
  decide +kernel

theorem b15 : (safe 61 false && safe 61 true) = true := by
  simp only [safe, m0notmem_mask]
  decide +kernel


end ECDSAAdd.Entrant.StairArchiveInactive

end

section

namespace ECDSAAdd.Entrant.StairArchiveInactive
set_option maxRecDepth 20000
set_option maxHeartbeats 1500000

theorem b16 : (safe 64 false && safe 64 true) = true := by
  simp only [safe, m0notmem_mask]
  decide +kernel

theorem b17 : (safe 67 false && safe 67 true) = true := by
  simp only [safe, m0notmem_mask]
  decide +kernel

theorem b18 : (safe 70 false && safe 70 true) = true := by
  simp only [safe, m0notmem_mask]
  decide +kernel

theorem b19 : (safe 73 false && safe 73 true) = true := by
  simp only [safe, m0notmem_mask]
  decide +kernel


end ECDSAAdd.Entrant.StairArchiveInactive

end

section

namespace ECDSAAdd.Entrant.StairArchiveInactive
set_option maxRecDepth 20000
set_option maxHeartbeats 1500000

theorem b20 : (safe 76 false && safe 76 true) = true := by
  simp only [safe, m0notmem_mask]
  decide +kernel

theorem b21 : (safe 79 false && safe 79 true) = true := by
  simp only [safe, m0notmem_mask]
  decide +kernel

theorem b22 : (safe 82 false && safe 82 true) = true := by
  simp only [safe, m0notmem_mask]
  decide +kernel

end ECDSAAdd.Entrant.StairArchiveInactive

end

section

namespace ECDSAAdd.Entrant.StairArchiveRelease
open Arithmetic CodecBitSliceVerify StairArchiveGates ArchiveFieldScratch

inductive Stage where
  | enter0
  | switch0
  | leave0
  | enter1
  | switch1
  | leave1

def program : Stage → Program
  | .enter0 => ReducedWindowArchives.enter0
  | .switch0 => ReducedWindowArchives.switch0
  | .leave0 => ReducedWindowArchives.leave0
  | .enter1 => ReducedWindowArchives.enter1
  | .switch1 => ReducedWindowArchives.switch1
  | .leave1 => ReducedWindowArchives.leave1

def inputCols : Stage → Cols
  | .enter0 => ReducedWindowArchives.enter0StoredIn
  | .switch0 => switch0Trace0In
  | .leave0 => leave0Trace0In
  | .enter1 => ReducedWindowArchives.enter1StoredIn
  | .switch1 => switch1Trace0In
  | .leave1 => leave1Trace0In

def outputCols : Stage → Cols
  | .enter0 => enter0Trace3Out
  | .switch0 => switch0Trace2Out
  | .leave0 => ReducedWindowArchives.leave0StoredOut
  | .enter1 => enter1Trace3Out
  | .switch1 => switch1Trace2Out
  | .leave1 => ReducedWindowArchives.leave1StoredOut

set_option maxRecDepth 20000
set_option exponentiation.threshold 100000
set_option maxHeartbeats 3000000

theorem sub (op : Stage) : wires (program op) ⊆ Finset.range 121 := by
  cases op with
  | enter0 =>
    exact fun _ h => Finset.mem_range.mpr (Nat.lt_trans (ReducedWindowArchives.enter0_scope _ h) (by decide))
  | switch0 =>
    exact fun _ h => Finset.mem_range.mpr (Nat.lt_trans (ReducedWindowArchives.switch0_scope _ h) (by decide))
  | leave0 =>
    exact fun _ h => Finset.mem_range.mpr (Nat.lt_trans (ReducedWindowArchives.leave0_scope _ h) (by decide))
  | enter1 =>
    exact fun _ h => Finset.mem_range.mpr (Nat.lt_trans (ReducedWindowArchives.enter1_scope _ h) (by decide))
  | switch1 =>
    exact fun _ h => Finset.mem_range.mpr (Nat.lt_trans (ReducedWindowArchives.switch1_scope _ h) (by decide))
  | leave1 =>
    exact fun _ h => Finset.mem_range.mpr (Nat.lt_trans (ReducedWindowArchives.leave1_scope _ h) (by decide))


end ECDSAAdd.Entrant.StairArchiveRelease

end

section

namespace ECDSAAdd.Entrant.StairArchiveRelease
open Arithmetic MappedCompressed ArchiveFieldScratch StairPlaceFast CodecBitSliceVerify
set_option maxHeartbeats 500000

attribute [local irreducible] ArchiveFieldScratch.indices hole outerPlaceB layout program packetSites port

def fieldSites (j : Nat) := packetSites j ++ (base 720 :: ArchiveFieldScratch.indices.map hole)
def fieldPort (j q : Nat) : Wire := (fieldSites j)[q]?.getD q
def fieldHook (j : Nat) (op : Stage) := renameProgram (fieldPort j) (program op)

theorem field_layout (j : Nat) : (fieldSites j).map outerPlaceB = layout j := by
  have mapped : (ArchiveFieldScratch.indices.map hole).map outerPlaceB = ArchiveFieldScratch.indices.map phys := by
    rw [List.map_map]
    rfl
  unfold layout
  simp only [fieldSites, List.map_append, List.map_cons, mapped, tag_root]

theorem placed_port (j : Nat) (hj : j∈List.range' 1 83) (q : Nat) (hq : q<121) :
    outerPlaceB (fieldPort j q) = port j q := by
  have size := (layout_frame j hj).2
  rw [←field_layout, List.length_map] at size
  have lt : q < (fieldSites j).length := by omega
  simp only [port, ←field_layout, fieldPort, List.getElem?_map, List.getElem?_eq_getElem lt,
    Option.map_some, Option.getD_some]

theorem field_inj (j : Nat) (hj : j∈List.range' 1 83) :
    ∀ a∈Finset.range 121,∀ b∈Finset.range 121,fieldPort j a = fieldPort j b → a=b := by
  intro a ha b hb h
  apply port_inj j hj a ha b hb
  rw [←placed_port j hj _ (Finset.mem_range.mp ha), ←placed_port j hj _ (Finset.mem_range.mp hb), h]

end ECDSAAdd.Entrant.StairArchiveRelease

end

section

namespace ECDSAAdd.Entrant.StairArchiveHandoff
open StairArchiveGates CodecBitSliceVerify
set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

/-- Equality of columns entails bit-for-bit equality for every legal record row. -/
theorem wires_eq (a b : Cols) (width : Nat) (matchWord : a.take width = b.take width)
    (q row : Nat) (hq : q<width) : (get a q).testBit row=(get b q).testBit row := by
  have same := congrArg (fun t : List Nat => t[q]?) matchWord
  simp only [List.getElem?_take, if_pos hq] at same
  exact congrArg (fun z : Option Nat => (z.getD 0).testBit row) same

/-- Eight cross-program joins certify identical chronological 16-bit boundary words.
    field enter0 starts in A and field leave0 ends in B. -/
theorem archive_edges :
    ReducedWindowArchives.load0StoredOut.take 16 = ReducedWindowArchives.enter0StoredIn.take 16 ∧
    ReducedWindowArchives.load1StoredOut.take 16 = ReducedWindowArchives.enter1StoredIn.take 16 ∧
    ReducedWindowArchives.leave0StoredOut.take 16 = ReducedWindowArchives.restore1StoredIn.take 16 ∧
    ReducedWindowArchives.leave1StoredOut.take 16 = ReducedWindowArchives.restore0StoredIn.take 16 ∧
    ReducedWindowArchives.enter0StoredIn.take 16 = ReducedWindowArchives.restore0StoredIn.take 16 ∧
    ReducedWindowArchives.enter1StoredIn.take 16 = ReducedWindowArchives.restore1StoredIn.take 16 ∧
    ReducedWindowArchives.leave0StoredOut.take 16 = ReducedWindowArchives.enter1StoredIn.take 16 ∧
    ReducedWindowArchives.leave1StoredOut.take 16 = ReducedWindowArchives.enter0StoredIn.take 16 := by decide +kernel

def value (cs : Cols) (row : Nat) := packBits (cs.map (fun x => x.testBit row))

theorem value_rel (cs : Cols) (row : Nat) : Rel cs (value cs row) row := by
  intro q
  rw [value, pack_testBit, List.getElem?_map]
  change (((cs[q]?).map (fun x => x.testBit row)).getD false) =
    ((cs[q]?).getD 0).testBit row
  cases h : cs[q]? <;> simp

end ECDSAAdd.Entrant.StairArchiveHandoff

end

section

namespace ECDSAAdd.Entrant.StairArchiveInactive

def both (j : Nat) := safe j false && safe j true
def starts : List Nat := [16, 19, 22, 25, 28, 31, 34, 37, 40, 43, 46, 49, 52, 55, 58, 61, 64, 67, 70, 73, 76, 79, 82]
theorem checks : starts.all both = true := by
  simp only [starts, both, List.all_cons, List.all_nil, b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, Bool.and_self]

attribute [local irreducible] packet wires preimage cover savedSites

theorem packet_avoids (j : Nat) (hj : j∈starts) (d second : Bool)
    (q : Wire) (save : q∈savedSites j second) :
    q∉wires (packet d (if second then j+1 else j)) := by
  intro used
  have limits : starts.all (fun i => decide (i+1<102)) = true := by decide +kernel
  have within : j+1<102 := of_decide_eq_true (List.all_eq_true.mp limits j hj)
  have pair := List.all_eq_true.mp checks j hj
  have pass : safe j second = true := by
    simp only [both, Bool.and_eq_true] at pair
    cases second
    · exact pair.1
    · exact pair.2
  let k := if second then j+1 else j
  have hk : k<102 := by dsimp only [k]; split <;> omega
  change (savedSites j second).all (fun z => decide (preimage k z ∉ cover k)) = true at pass
  have exc : preimage k q ∉ cover k := of_decide_eq_true (List.all_eq_true.mp pass q save)
  exact exc (original d k hk used)

end ECDSAAdd.Entrant.StairArchiveInactive

end

section

namespace ECDSAAdd.Entrant.StairArchiveAllPorts
open Arithmetic MeasuredCodec5 CodecBitSliceVerify StairArchiveGates ArchiveFieldScratch
open StairArchiveHandoff StairArchiveRelease
set_option maxRecDepth 20000
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 100000

theorem mapped (p : Program) (f : Wire → Wire) (width row : Nat) (m : List Bool)
    (actual : State) (source dest : Cols) (mask : Nat) (hm : mask.testBit row = true)
    (checked : eval mask p source = (true, dest))
    (bound : ∀ i ∈ p, target i < source.length)
    (subp : wires p ⊆ Finset.range width)
    (inject : ∀ a∈Finset.range width, ∀ b∈Finset.range width, f a=f b→a=b)
    (data : ∀ q∈Finset.range width, actual.basis (f q)=(get source q).testBit row) :
    (run (renameProgram f p) m actual).phase=actual.phase ∧
    (∀ q ∈ Finset.range width, (run (renameProgram f p) m actual).basis (f q)=
      (get dest q).testBit row) ∧
    (∀ q∉(Finset.range width).image f, (run (renameProgram f p) m actual).basis q=actual.basis q) := by
  let x := value source row
  have hr : Rel source x row := value_rel _ _
  have hEval : (eval mask p source).1 = true := by rw [checked]
  obtain ⟨safe, result⟩ := eval_sound mask row hm p source x bound hr hEval
  rw [checked] at result
  have ref := MeasuredCodec5.run_sim p m actual.phase x
  rw [sim_safe _ _ safe] at ref
  have phys := run_rename_pool f _ inject p subp m ⟨actual.phase,bitsOf x⟩ actual rfl
    (fun q hq => (hr q).trans (data q hq).symm)
  rw [ref] at phys
  exact ⟨phys.1, fun q hq => (phys.2 q hq).trans (result q),
    fun q hq => run_rename_pool_outside f _ p subp m actual q hq⟩

private theorem field_checked (op : Stage) :
    eval (2^63145-1) (program op) (inputCols op) = (true, outputCols op) := by
  cases op with
  | enter0 => exact ReducedWindowArchives.enter0_checked
  | switch0 => exact ReducedWindowArchives.switch0_checked
  | leave0 => exact ReducedWindowArchives.leave0_checked
  | enter1 => exact ReducedWindowArchives.enter1_checked
  | switch1 => exact ReducedWindowArchives.switch1_checked
  | leave1 => exact ReducedWindowArchives.leave1_checked

private theorem target_bound (op : Stage) : ∀ i∈program op, target i < (inputCols op).length := by
  cases op <;> decide +kernel

theorem field_run (j : Nat) (hj : j∈List.range' 1 83) (op : Stage)
    (row : Nat) (hr : row<63145) (m : List Bool) (s : State)
    (data : ∀ q∈Finset.range 121, s.basis (fieldPort j q) = (get (inputCols op) q).testBit row) :
    (run (fieldHook j op) m s).phase = s.phase ∧
    (∀ q∈Finset.range 121, (run (fieldHook j op) m s).basis (fieldPort j q)=
      (get (outputCols op) q).testBit row) ∧
    (∀ q∉(Finset.range 121).image (fieldPort j), (run (fieldHook j op) m s).basis q=s.basis q) := by
  have active : (2^63145-1 : Nat).testBit row = true := by
    rw [Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hr
  exact mapped _ _ 121 row m s _ _ _ active (field_checked op)
    (target_bound op) (sub op) (field_inj j hj) data

end ECDSAAdd.Entrant.StairArchiveAllPorts

end

section

namespace ECDSAAdd.Entrant.StairArchiveIntegerHook
open Arithmetic CodecBitSliceVerify StairArchiveGates ArchiveFieldScratch StairArchiveHandoff
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 100000

inductive Operation where
  | load0 | load1 | restore0 | restore1

def program : Operation → Program
  | .load0 => ReducedWindowArchives.load0
  | .load1 => ReducedWindowArchives.load1
  | .restore0 => ReducedWindowArchives.restore0
  | .restore1 => ReducedWindowArchives.restore1

def width : Operation → Nat
  | .load0 => 155
  | .load1 => 155
  | .restore0 => 150
  | .restore1 => 150

def input : Operation → Cols
  | .load0 => integer_load0Trace0In
  | .load1 => integer_load1Trace0In
  | .restore0 => ReducedWindowArchives.restore0StoredIn
  | .restore1 => ReducedWindowArchives.restore1StoredIn

def output : Operation → Cols
  | .load0 => ReducedWindowArchives.load0StoredOut
  | .load1 => ReducedWindowArchives.load1StoredOut
  | .restore0 => integer_restore0Trace6Out
  | .restore1 => integer_restore1Trace6Out

private theorem widenScope (p : Program) (n k : Nat)
    (small : ∀ w ∈ wires p, w < n) (bound : n ≤ k) : wires p ⊆ Finset.range k :=
  fun w hw => Finset.mem_range.mpr (Nat.lt_of_lt_of_le (small w hw) bound)

theorem sub (op : Operation) : wires (program op) ⊆ Finset.range (width op) := by
  cases op with
  | load0 => exact widenScope ReducedWindowArchives.load0 101 155 ReducedWindowArchives.load0_scope (by decide)
  | load1 => exact widenScope ReducedWindowArchives.load1 101 155 ReducedWindowArchives.load1_scope (by decide)
  | restore0 => exact widenScope ReducedWindowArchives.restore0 98 150 ReducedWindowArchives.restore0_scope (by decide)
  | restore1 => exact widenScope ReducedWindowArchives.restore1 98 150 ReducedWindowArchives.restore1_scope (by decide)

theorem word_run (op : Operation) (row : Nat) (hr : row < 63145)
    (m : List Bool) (s : State)
    (data : ∀ q ∈ wires (program op), s.basis q = (get (input op) q).testBit row) :
    (run (program op) m s).phase = s.phase ∧
    (∀ q ∈ wires (program op), (run (program op) m s).basis q = (get (output op) q).testBit row) ∧
    (∀ q ∉ wires (program op), (run (program op) m s).basis q = s.basis q) := by
  have active : (2^63145-1 : Nat).testBit row = true := by
    rw [Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hr
  let x := value (input op) row
  have rel : Rel (input op) x row := value_rel _ _
  have same : ∀ q ∈ wires (program op), s.basis q = x.testBit q :=
    fun q h => (data q h).trans (rel q).symm
  cases op with
  | load0 => exact ReducedWindowArchives.load0_run row _ m s active rel same
  | load1 => exact ReducedWindowArchives.load1_run row _ m s active rel same
  | restore0 => exact ReducedWindowArchives.restore0_run row _ m s active rel same
  | restore1 => exact ReducedWindowArchives.restore1_run row _ m s active rel same

def placed (f : Wire → Wire) (op : Operation) := renameProgram f (program op)

theorem placed_run (f : Wire → Wire) (op : Operation) (row : Nat) (hr : row < 63145)
    (inj : ∀ a∈Finset.range (width op), ∀ b∈Finset.range (width op), f a=f b → a=b)
    (m : List Bool) (s : State)
    (data : ∀ q ∈ wires (program op), s.basis (f q) = (get (input op) q).testBit row) :
    (run (placed f op) m s).phase = s.phase ∧
    (∀ q ∈ wires (program op), (run (placed f op) m s).basis (f q) = (get (output op) q).testBit row) ∧
    (∀ q ∉ wires (placed f op), (run (placed f op) m s).basis q = s.basis q) := by
  have logical := word_run op row hr m (pullState f s) data
  have phys := run_rename_pool f _ inj (program op) (sub op) m (pullState f s) s rfl (fun _ _ => rfl)
  exact ⟨phys.1.trans logical.1, fun q hq => (phys.2 q (sub op hq)).trans (logical.2.1 q hq),
    fun q hq => run_preserves_outside _ _ _ q hq⟩

end ECDSAAdd.Entrant.StairArchiveIntegerHook

end

section

namespace ECDSAAdd.Entrant.StairArchiveNativeRows
open CodecBitSliceVerify StairArchiveGates
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 100000

def ones : Nat := 2^63145-1
def byte (s : Cols) (high : Bool) : Cols := (s.drop (if high then 8 else 0)).take 8

/-- The five-cell codec leaves 5 and 9 zero; the remaining eight bits are stored. -/
def storage (b : Cols) : Cols :=
  [get b 0, get b 1, get b 2, get b 3, get b 4, 0, get b 5, get b 6, get b 7, 0]

def native (isA high : Bool) : Cols :=
  match isA, high with
  | true, false  => byte enter0Trace3Out false
  | true, true   => byte switch0Trace2Out true
  | false, false => byte switch1Trace2Out false
  | false, true  => byte enter1Trace3Out true

end ECDSAAdd.Entrant.StairArchiveNativeRows

end

section

namespace ECDSAAdd.Entrant.StairArchiveRaw
open CodecBitSliceVerify StairArchiveGates StairArchiveHandoff

def read (xs : List (Bool × Bool)) (i : Nat) := xs[i]?.getD (false,false)
def maskOf (xs : List (Bool × Bool)) := pack 10 (fun i => !(read xs i).1) % (2^10)

theorem mask_bit (xs : List (Bool × Bool)) (i : Nat) (hi : i<10) :
    (maskOf xs).testBit i = !(read xs i).1 := by
  simp only [maskOf, Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and, pack_bit _ _ _ hi]

theorem empty_prefix (v i : Nat) :
    v % 2^i = 0 ↔ ∀ k < i, v.testBit k = false := by
  constructor
  · intro h k hk
    have b := congrArg (fun x : Nat => x.testBit k) h
    simpa only [Nat.testBit_mod_two_pow, decide_eq_true hk, Bool.true_and, Nat.zero_testBit] using b
  · intro h
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hk : k < i <;> simp [Nat.testBit_mod_two_pow,hk,h]

theorem prefix_bits (xs : List (Bool × Bool)) (i : Nat) (hi : i<10) :
    (maskOf xs % 2^i == 0) = (List.range i).all (fun k => (read xs k).1) := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, empty_prefix, List.all_eq_true]
  constructor
  · intro h a ha
    have hq := List.mem_range.mp ha
    have hv := h a hq
    rw [mask_bit xs a (by omega)] at hv
    simpa using hv
  · intro h a ha
    rw [mask_bit xs a (by omega),h a (List.mem_range.mpr ha)]
    rfl

def firstOdd (xs : List (Bool × Bool)) (u : Bool) := ∀ i<10,
  (read xs i).2 = (!u && !(read xs i).1 && (List.range i).all (fun k => (read xs k).1))

theorem far_read (xs : List (Bool × Bool)) (u : Bool) (h : firstOdd xs u) (i : Nat) (hi : i<10) :
    farCells u (maskOf xs) i = read xs i := by
  apply Prod.ext
  · simp only [farCells, mask_bit xs i hi, Bool.not_not]
  · simpa only [farCells, mask_bit xs i hi, prefix_bits xs i hi] using (h i hi).symm

def legal (xs : List (Bool × Bool)) := ∀ cs∈xs, cs≠(true,true)

/-- A ten-tick recorded trace determines a valid row of the actual integer and field gate
tables. For Far only the signed first-odd law is needed. Near has no stored tags. -/
theorem list_member (xs : List (Bool × Bool)) (n : xs.length=10) (far u c : Bool)
    (near : far=false → legal xs ∧ u=false ∧ c=false)
    (farLaw : far=true → firstOdd xs u) :
    ∃ row<63145, ∀ q<23, (rawCol q).testBit row = rawBit (read xs) far u c q := by
  cases far with
  | false =>
    obtain ⟨trits, rfl, rfl⟩ := near rfl
    refine ⟨nearRow (read xs), near_member (read xs) ?_⟩
    intro i hi
    have h : i<xs.length := by omega
    simp only [read, List.getElem?_eq_getElem h, Option.getD_some]
    exact trits _ (List.getElem_mem h)
  | true =>
    let mask := maskOf xs
    have bound : mask<1024 := Nat.mod_lt _ (by decide)
    obtain ⟨lt,eqs⟩ := far_member u c mask bound
    refine ⟨farRow u c mask, lt, ?_⟩
    intro q hq
    rw [eqs q hq]
    unfold rawBit
    split
    · rw [show farCells u mask (q/2)=read xs (q/2) from far_read _ _ (farLaw rfl) _ (by (rename_i om_r0; clear * - hq om_r0; omega))]
    · rfl

end ECDSAAdd.Entrant.StairArchiveRaw

end

section

namespace ECDSAAdd.Entrant.StairArchiveSlots
open StairArchiveRelease ArchiveFieldScratch StairArchiveInactive
set_option maxRecDepth 14000
set_option maxHeartbeats 600000

def held (second : Bool) : List Nat := 16 :: (if second then List.range 8 else List.range' 8 8)

private theorem generic (xs : List Nat) (hx : xs.length = 16) (tag : Nat) (more : List Nat)
    (second : Bool) :
    tag :: (if second then xs.take 8 else xs.drop 8) =
      (held second).map (fun q => ((xs ++ tag :: more)[q]?).getD q) := by
  rcases xs with _ | ⟨a,xs⟩ <;> simp at hx
  rcases xs with _ | ⟨b,xs⟩ <;> simp at hx
  rcases xs with _ | ⟨c,xs⟩ <;> simp at hx
  rcases xs with _ | ⟨d,xs⟩ <;> simp at hx
  rcases xs with _ | ⟨e,xs⟩ <;> simp at hx
  rcases xs with _ | ⟨f,xs⟩ <;> simp at hx
  rcases xs with _ | ⟨g,xs⟩ <;> simp at hx
  rcases xs with _ | ⟨h,xs⟩ <;> simp at hx
  rcases xs with _ | ⟨i,xs⟩ <;> simp at hx
  rcases xs with _ | ⟨j,xs⟩ <;> simp at hx
  rcases xs with _ | ⟨k,xs⟩ <;> simp at hx
  rcases xs with _ | ⟨l,xs⟩ <;> simp at hx
  rcases xs with _ | ⟨m,xs⟩ <;> simp at hx
  rcases xs with _ | ⟨n,xs⟩ <;> simp at hx
  rcases xs with _ | ⟨o,xs⟩ <;> simp at hx
  rcases xs with _ | ⟨p,xs⟩ <;> simp at hx
  subst xs
  cases second <;> rfl

theorem held_eq (j : Nat) (hj : j∈List.range' 1 83) (second : Bool) :
    savedSites j second = (held second).map (fieldPort j) := by
  have h := List.all_eq_true.mp packets_exact j hj
  dsimp only [packetOK, Id.run, pure] at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.length_map] at h
  exact generic _ h.1.1 _ _ _

theorem held_bounded (second : Bool) {q : Nat} (hq : q∈held second) : q∈Finset.range 121 := by
  have h : (held second).all (fun i => decide (i<121)) = true := by cases second <;> decide +kernel
  exact Finset.mem_range.mpr (of_decide_eq_true (List.all_eq_true.mp h _ hq))

theorem held_at (j : Nat) (hj : j∈List.range' 1 83) (second : Bool)
    (q : Nat) (hq : q∈Finset.range 121) :
    fieldPort j q ∈ savedSites j second ↔ q∈held second := by
  rw [held_eq j hj second, List.mem_map]
  constructor
  · rintro ⟨p,hp,heq⟩
    exact field_inj j hj p (held_bounded second hp) q hq heq ▸ hp
  · exact fun h => ⟨q,h,rfl⟩

end ECDSAAdd.Entrant.StairArchiveSlots

end



section

namespace ECDSAAdd.Entrant.StairArchiveNativeCut
open Arithmetic CodecBitSliceVerify StairArchiveRelease StairArchiveSlots StairArchiveNativeRows
open StairArchiveInactive

def enter (rev : Bool) : Stage := if rev then .enter1 else .enter0
def shift (rev : Bool) : Stage := if rev then .switch1 else .switch0
def leave (rev : Bool) : Stage := if rev then .leave1 else .leave0
def fromStage (rev last : Bool) := if last then shift rev else enter rev
def toStage (rev last : Bool) := if last then leave rev else shift rev

def canonical (ls rs : Bool) : Cols := native ls false ++ native rs true
def middle := canonical false true
def before (rev last : Bool) := if last then middle else canonical (!rev) (!rev)
def after (rev last : Bool) := if last then canonical rev rev else middle

def agrees (second on : Bool) (a b : Cols) := (List.range 121).all
  (fun q => !(decide (q∈held second) == on) || get a q == get b q)

def checks (rev last : Bool) :=
  let active := rev ^^ last
  let fromC := outputCols (fromStage rev last)
  let toC := inputCols (toStage rev last)
  agrees active false fromC (before rev last) &&
    agrees active false toC (after rev last) && agrees active true fromC toC

set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

theorem all_checks (rev last : Bool) : checks rev last = true := by
  cases rev <;> cases last <;> decide +kernel

theorem column (active on : Bool) (a b : Cols) (ok : agrees active on a b = true)
    (q : Nat) (hq : q∈Finset.range 121) (incl : decide (q∈held active)=on) :
    get a q = get b q := by
  have h := List.all_eq_true.mp ok q (List.mem_range.mpr (Finset.mem_range.mp hq))
  simpa only [incl, beq_self_eq_true, Bool.not_true, Bool.false_or, beq_iff_eq] using h

def inside (j : Nat) := (Finset.range 121).image (fieldPort j)

def frame (j row : Nat) (cs : Cols) (s : State) := ∀ q∈Finset.range 121,
  s.basis (fieldPort j q) = (get cs q).testBit row
def exterior (j : Nat) (a b : State) := ∀ q∉inside j, a.basis q = b.basis q

attribute [local irreducible] run packet fieldHook fieldPort inputCols outputCols CodecBitSliceVerify.get savedSites

end ECDSAAdd.Entrant.StairArchiveNativeCut

end





section

namespace ECDSAAdd.Entrant.StairArchiveTen
open CodecBitSliceVerify StairArchiveRelease StairArchiveNativeCut StairArchiveInactive
open ArchiveFieldScratch

def first (j : Nat) (rev : Bool) := packet (!rev) (if rev then j+1 else j)
def second (j : Nat) (rev : Bool) := packet (!rev) (if rev then j else j+1)

def ten (j : Nat) (rev : Bool) :=
  fieldHook j (enter rev) ++ (first j rev ++ (fieldHook j (shift rev) ++
    (second j rev ++ fieldHook j (leave rev))))

/-- Segment-local observation times of the two real arithmetic calls. -/
def tapeA (j : Nat) (rev : Bool) (m : List Bool) := m.drop (measurementCount (fieldHook j (enter rev)))

set_option maxRecDepth 20000
set_option maxHeartbeats 800000

end ECDSAAdd.Entrant.StairArchiveTen

end
end
-- ==== end PrizeStair44PointMap486a9e3 ====

-- ==== begin PrizeHighBankJoin5ab3264 ====
section

section

namespace ECDSAAdd.Entrant.HighBankJoin
open Arithmetic RecordedQuantum

/-- Each output column retains either the shadow site (before take) or the
tube site (at and after take). The other site is available as a clean ancilla. -/
def pair (low : Bool) (active shadow tube : Wire) : Program :=
  if low then [.CX tube shadow,.CCX active shadow tube]
  else [.CX shadow tube,.CX tube shadow,.CCX active tube shadow]

-- assemble.py: dropped ECDSAAdd.Entrant.HighBankJoin.pair_run
-- assemble.py: dropped ECDSAAdd.Entrant.HighBankJoin.pair_counts
/-- The two literal CCX operations in each one-hot digit-clear row. -/
def clearDigit (hot cross d1 lo hi : Wire) : Program := [.CCX hot cross lo,.CCX hot d1 hi]

theorem clear_run (h c d a b : Wire) (distinct : [h,c,d,a,b].Nodup) (s : State) (m : List Bool) :
    let out := run (clearDigit h c d a b) m s
    out.phase=s.phase ∧
    out.basis a=(s.basis a ^^ (s.basis h && s.basis c)) ∧
    out.basis b=(s.basis b ^^ (s.basis h && s.basis d)) ∧
    ∀ q, q≠a → q≠b → out.basis q=s.basis q := by
  have dif : h≠a ∧ d≠a ∧ a≠b := by simp_all [List.nodup_cons]
  obtain ⟨ha,da,ab⟩ := dif
  simp [clearDigit,run,writeBit,Function.update,ha,da,ab,Ne.symm ab]
  intro q qa qb; simp [qa,qb]

/-- Clearing the two indicated digit positions produces exactly the low
remainder, including columns outside the stored two-bit digit. -/
theorem cleared_bits (X t j : Nat) (cross d1 : Bool)
    (digit : X/2^t = cross.toNat + 2*d1.toNat) :
    ((X.testBit j ^^ (decide (j=t) && cross)) ^^ (decide (j=t+1) && d1)) =
      (X%2^t).testBit j := by
  let r := X%2^t
  have hr : r<2^t := Nat.mod_lt _ (Nat.two_pow_pos _)
  have bits := Nat.testBit_two_pow_mul_add (X/2^t) hr j
  rw [show 2^t*(X/2^t)+r=X from Nat.div_add_mod _ _] at bits
  rw [bits]
  by_cases lt : j<t
  · simp [lt,show j≠t by (clear * - lt; omega),show j≠t+1 by (clear * - lt; omega),r]
  have zero := Nat.testBit_lt_two_pow (lt_of_lt_of_le hr (Nat.pow_le_pow_right (by decide) (show t≤j by (clear * - lt; omega))))
  change r.testBit j=false at zero
  change _=r.testBit j
  rw [zero,if_neg lt,digit]
  by_cases e : j=t
  · subst j; cases cross <;> cases d1 <;> simp
  by_cases e1 : j=t+1
  · subst j; cases cross <;> cases d1 <;> simp <;> decide
  have high : 2≤j-t := by (clear * - lt e e1; omega)
  have small : cross.toNat+2*d1.toNat<4 := by cases cross <;> cases d1 <;> decide
  have powBound : 2^2 ≤ 2^(j-t) := Nat.pow_le_pow_right (by decide) high
  have zero' := Nat.testBit_lt_two_pow (lt_of_lt_of_le small powBound)
  simp [e,e1,zero']

/-- At each column the shifted tube and the cleared shadow have disjoint
support. Their XOR is the matching bit of the reassembled positive word. -/
theorem merged_bits (X bank t j : Nat) :
    let a := (X%2^t).testBit j
    let b := (2^t*bank).testBit j
    (if t≤j then a=false else b=false) ∧
    (a ^^ b)=(2^t*bank+X%2^t).testBit j := by
  have hr := Nat.mod_lt X (Nat.two_pow_pos t)
  dsimp only
  rw [Nat.testBit_two_pow_mul_add bank hr j,Nat.testBit_two_pow_mul]
  by_cases h : t≤j
  · have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le hr (Nat.pow_le_pow_right (by decide) h))
    simp [h,Nat.not_lt.mpr h,z]
  · simp [h,Nat.lt_of_not_ge h]

end ECDSAAdd.Entrant.HighBankJoin

end

section

namespace ECDSAAdd.Entrant.HighBankShift
open Arithmetic

/-- Emitted CX a b, CCX c b a, CX a b moves a to b on the enabled branch. -/
def program (c : Wire) (w : Nat → Wire) (d : Nat) : Nat → Program
  | 0 => []
  | n+1 => cswap c (w (n+d)) (w n) ++ program c w d n

theorem counts (c : Wire) (w : Nat → Wire) (d n : Nat) :
    toffoliCount (program c w d n) = n ∧ measurementCount (program c w d n) = 0 := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    simp only [program,toffoliCount_append,measurementCount_append]
    change 1+_=_ ∧ 0+_=_
    omega

private theorem step (c : Wire) (w : Nat → Wire) (d n : Nat) (m : List Bool) (s : State) :
    run (program c w d (n+1)) m s =
    run (program c w d n) m (run (cswap c (w (n+d)) (w n)) m s) := by
  rw [program,run_append,run_take]
  rfl

structure Layout (c : Wire) (w : Nat → Wire) (len : Nat) : Prop where
  injective : ∀ i < len, ∀ j < len, w i = w j → i = j
  separate : ∀ i < len, c ≠ w i

private theorem Layout.prefix {c w a b} (L : Layout c w b) (h : a ≤ b) : Layout c w a :=
  ⟨fun i hi j hj => L.injective i (by (clear * - h hi; omega)) j (by (clear * - h hj; omega)), fun i hi => L.separate i (by omega)⟩

private theorem distinct {c w n d} (L : Layout c w (n+1+d)) (hd : 0<d) :
    [c,w (n+d),w n].Nodup := by
  have h : w (n+d) ≠ w n := fun eq => by
    have := L.injective (n+d) (by omega) n (by (clear * - hd; omega)) eq
    omega
  simp [L.separate (n+d) (by omega), L.separate n (by omega),h]

theorem frame {c w d n} (L : Layout c w (n+d)) (hd : 0<d) (s : State) (m : List Bool) :
    (run (program c w d n) m s).phase=s.phase ∧
    ∀ q, (∀ i<n+d, q≠w i) → (run (program c w d n) m s).basis q=s.basis q := by
  induction n generalizing s with
  | zero => exact ⟨rfl,fun _ _ => rfl⟩
  | succ n ih =>
    rw [step]
    obtain ⟨hp,he,_,_⟩ := cswap_correct _ _ _ (distinct L hd) s m
    obtain ⟨ip,ie⟩ := ih (L.prefix (by omega)) (run (cswap c (w (n+d)) (w n)) m s)
    exact ⟨ip.trans hp,fun q hout => (ie q (fun i hi => hout i (by omega))).trans
      (he q (hout (n+d) (by omega)) (hout n (by omega)))⟩

theorem disabled {c w d n} (L : Layout c w (n+d)) (hd : 0<d) (s : State) (m : List Bool)
    (hc : s.basis c = false) : run (program c w d n) m s = s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [step]
    obtain ⟨hp,he,ha,hb⟩ := cswap_correct _ _ _ (distinct L hd) s m
    have same : run (cswap c (w (n+d)) (w n)) m s = s := by
      apply congrArg₂ State.mk hp
      funext q
      by_cases hq : q=w (n+d)
      · subst q; simpa only [hc,Bool.false_eq_true,if_false] using ha
      by_cases hj : q=w n
      · subst q; simpa only [hc,Bool.false_eq_true,if_false] using hb
      exact he q hq hj
    rw [same]
    exact ih (L.prefix (by omega))

theorem enabled {c w d n} (L : Layout c w (n+d)) (hd : 0<d) (s : State) (m : List Bool)
    (hc : s.basis c = true) (clean : ∀ i : Nat, n ≤ i → i < n + d → s.basis (w i)=false) :
    ∀ j<n+d, (run (program c w d n) m s).basis (w j) =
      if j<d then false else s.basis (w (j-d)) := by
  induction n generalizing s with
  | zero =>
    intro j hj
    rw [if_pos (show j<d by (clear * - hj; omega))]
    exact clean j (by (clear * -; omega)) hj
  | succ n ih =>
    let t := run (cswap c (w (n+d)) (w n)) m s
    obtain ⟨_,he,ha,hb⟩ := cswap_correct _ _ _ (distinct L hd) s m
    have far : t.basis (w (n+d))=s.basis (w n) := by simpa only [hc,if_true] using ha
    have cleared : t.basis (w n)=false := by
      simpa only [hc,if_true,clean (n+d) (by (clear * - hd; omega)) (by omega)] using hb
    have keep (i : Nat) (hi : i<n+1+d) (h₁ : i≠n+d) (h₂ : i≠n) : t.basis (w i)=s.basis (w i) :=
      he (w i) (fun eq => h₁ (L.injective _ hi _ (by (clear * -; omega)) eq))
        (fun eq => h₂ (L.injective _ hi _ (by (clear * - hd; omega)) eq))
    have tc := (he c (L.separate _ (by omega)) (L.separate _ (by omega))).trans hc
    have smaller := L.prefix (show n+d≤n+1+d by omega)
    have lower := ih smaller t tc (by
      intro i lo hi
      by_cases h : i=n
      · simpa [h] using cleared
      exact (keep i (by omega) (by omega) h).trans (clean _ (by omega) (by omega)))
    intro j hj
    rw [step]
    change (run (program c w d n) m t).basis (w j) = _
    by_cases h : j<n+d
    · rw [lower j h]
      split_ifs with small
      · rfl
      exact keep (j-d) (by omega) (by omega) (by omega)
    have top : j=n+d := by omega
    subst j
    have untouched := (frame smaller hd t m).2 (w (n+d)) (fun i hi eq => by
      have := L.injective (n+d) (by omega) i (by omega) eq
      omega)
    simpa only [if_neg (show ¬ n+d<d by omega), Nat.add_sub_cancel] using untouched.trans far

end ECDSAAdd.Entrant.HighBankShift

end

section

namespace ECDSAAdd.Entrant.HighBankUnit
open Arithmetic

def zeros (width : Nat) : List MappedBit := List.replicate width ⟨none,false⟩

private theorem zeroFacts (n : Nat) (b : BasisState) :
    mappedWires (zeros n)=[] ∧ mappedValue (zeros n) b=0 := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    simpa [zeros,List.replicate_succ,mappedWires,mappedValue,MappedBit.value] using ih

def add (ys carry : List Wire) (cin : Wire) := mappedAdd (zeros ys.length) ys carry cin
def sub (ys carry : List Wire) (cin : Wire) := mappedSub (zeros ys.length) ys carry cin

theorem add_correct (ys carry : List Wire) (cin : Wire) (hn : (cin::(ys++carry)).Nodup)
    (hc : carry.length+1=ys.length) (s : State) (m : List Bool) (clean : ∀q∈carry,s.basis q=false) :
    (run (add ys carry cin) m s).phase=s.phase ∧
    (∀q,q∉ys → (run (add ys carry cin) m s).basis q=s.basis q) ∧
    regValue ys (run (add ys carry cin) m s).basis=
      (regValue ys s.basis+(s.basis cin).toNat)%2^ys.length := by
  obtain ⟨hw,hv⟩ := zeroFacts ys.length s.basis
  simpa only [add,hv,Nat.zero_add] using mappedAdd_correct (zeros ys.length) ys carry cin hn
    (by simp [hw]) (by simp [zeros]) hc s m clean

theorem complement_unit (b : Bool) (Y N : Nat) (h : Y<N) :
    N-1-((N-1-Y+b.toNat)%N)=(Y+N-b.toNat)%N := by
  cases b
  · simp only [Bool.toNat_false,Nat.add_zero,Nat.sub_zero,Nat.add_mod_right]
    rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (show N-1-Y<N by omega)]
    omega
  · simp only [Bool.toNat_true]
    by_cases hz : Y=0
    · subst Y
      rw [show N-1-0+1=N by omega,Nat.mod_self,Nat.mod_eq_of_lt (show 0+N-1<N by omega)]
      omega
    · rw [Nat.mod_eq_of_lt (show N-1-Y+1<N by omega),
        show Y+N-1=(Y-1)+N by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (show Y-1<N by (clear * - h; omega))]
      omega

theorem sub_correct (ys carry : List Wire) (cin : Wire) (hn : (cin::(ys++carry)).Nodup)
    (hc : carry.length+1=ys.length) (s : State) (m : List Bool) (clean : ∀q∈carry,s.basis q=false) :
    (run (sub ys carry cin) m s).phase=s.phase ∧
    (∀q,q∉ys → (run (sub ys carry cin) m s).basis q=s.basis q) ∧
    regValue ys (run (sub ys carry cin) m s).basis=
      (regValue ys s.basis+2^ys.length-(s.basis cin).toNat)%2^ys.length := by
  have nd := (List.nodup_append'.mp (List.nodup_cons.mp hn).2).1
  have away (q : Wire) (hq : q∈cin::carry) : q∉ys := by
    intro bad
    have count := List.nodup_iff_count.mp hn q
    have a := List.count_pos_iff.mpr hq
    have b := List.count_pos_iff.mpr bad
    simp only [List.count_cons,List.count_append] at count a
    (clear * - b count a; omega)
  let s1 : State := ⟨s.phase,fun q => if q∈ys then !s.basis q else s.basis q⟩
  have first (r : List Bool) : run (notRegister ys) r s=s1 := notRegister_correct ys nd s r
  have keep (q : Wire) (hq : q∉ys) : s1.basis q=s.basis q := by simp [s1,hq]
  have ci := keep cin (away cin (by simp))
  have inverted : regValue ys s1.basis=2^ys.length-1-regValue ys s.basis := by
    rw [regValue_congr ys s1.basis (fun q => !s.basis q) (by intro q hq; simp [s1,hq]),regValue_complement]
  obtain ⟨phase,same,value⟩ := add_correct ys carry cin hn hc s1 m
    (fun q hq => (keep q (away q (by simp [hq]))).trans (clean q hq))
  let t := run (mappedAdd (zeros ys.length) ys carry cin) m s1
  have flipValue : regValue ys (fun q => if q∈ys then !t.basis q else t.basis q)=
      2^ys.length-1-regValue ys t.basis := by
    rw [regValue_congr ys _ (fun q => !t.basis q) (by intro q hq; simp [hq]),regValue_complement]
  simp only [sub,mappedSub,List.append_assoc,run_append,run_take,(notRegister_counts ys).2,
    List.take_zero,List.drop_zero]
  rw [first]
  change (run (notRegister ys) _ t).phase=s.phase ∧ _
  rw [notRegister_correct ys nd]
  refine ⟨phase,fun q hq => ?_,?_⟩
  · simp only [hq,if_false]
    exact (same q hq).trans (keep q hq)
  · rw [flipValue,show regValue ys t.basis=_ from value,inverted,ci]
    exact complement_unit _ _ _ (regValue_lt ys s.basis)

end ECDSAAdd.Entrant.HighBankUnit

end

section

namespace ECDSAAdd.Entrant.IntegerHigh
set_option exponentiation.threshold 1024
open SkywalkNat

/-- A positive long word at r remaining ticks has an elementary uniform guard.
For any 0≤s, both (B/2) and ((B-s)/2) exceed the next guard. -/
def guardStep : Nat → Nat → Nat
  | 0, s => s+1
  | r+1, s => 2*guardStep r s+s

/-- margin 16: `guard r s` is what the long word needs for the letters of exactly r ticks; nothing is asked after
the last tick. `guard (r+1) s = guardStep r s` is the former guard of r. -/
def guard : Nat → Nat → Nat
  | 0, _ => 0
  | r+1, s => guardStep r s

-- assemble.py: dropped ECDSAAdd.Entrant.IntegerHigh.guard_zero
-- assemble.py: dropped ECDSAAdd.Entrant.IntegerHigh.guard_one
theorem guardStep_succ (r s : Nat) : guardStep (r+1) s = 2*guardStep r s+s := rfl
theorem guardStep_formula (r s : Nat) : guardStep r s+s = 2^r*(2*s+1) := by
  induction r with
  | zero => simp [guardStep]; omega
  | succ r ih => rw [guardStep_succ,pow_succ]; nlinarith
theorem guardStep_gt (r s : Nat) : s < guardStep r s := by
  induction r with
  | zero => simp [guardStep]
  | succ r ih => rw [guardStep_succ]; omega
theorem guardStep_mono (r : Nat) {a b : Nat} (h : a≤b) : guardStep r a ≤ guardStep r b := by
  induction r with
  | zero => simpa [guardStep] using h
  | succ r ih => simp only [guardStep_succ]; omega
theorem guard_formula (r s : Nat) : guard (r+1) s+s = 2^r*(2*s+1) := guardStep_formula r s
theorem guard_gt (r s : Nat) : s < guard (r+1) s := guardStep_gt r s

/-- One tick of the guard: the next guard on both halves, and the long word strictly above the short one. -/
theorem guard_step {r s B : Nat} (h : guard (r+1) s ≤ B) : 2*guard r s+s ≤ B ∧ s < B := by
  cases r with
  | zero =>
    have h1 : s+1 ≤ B := h
    have z : guard 0 s = 0 := rfl
    omega
  | succ r =>
    have h1 : 2*guardStep r s+s ≤ B := h
    have g := guardStep_gt r s
    have e : guard (r+1) s = guardStep r s := rfl
    omega

-- assemble.py: dropped ECDSAAdd.Entrant.IntegerHigh.guard_small
/-- Runs in which u is the long rail have identical odd/even letters and
retain a gap 2^r D at termination. The short rail is exact. -/
theorem long_u (r B s D : Nat) (h : guard r s ≤ B) :
    (step^[r] ⟨B+2^r*D,s⟩) =
      let t := step^[r] ⟨B,s⟩
      ⟨t.u+D,t.v⟩ := by
  induction r generalizing B with
  | zero => simp
  | succ r ih =>
    have hh : 2*guard r s+s ≤ B := (guard_step h).1
    have hg : s < B := (guard_step h).2
    have large : s ≤ B := by (clear * - hg; omega)
    have nz : B ≠ 0 := by omega
    let d := 2^r*D
    have fact : 2^(r+1)*D=2*d := by simp [d,pow_succ]; ring
    have parity : (B+2*d)%2=B%2 := by (clear * -; omega)
    simp only [Function.iterate_succ_apply,fact]
    by_cases isEven : B%2=0
    · have base : step ⟨B,s⟩=⟨B/2,s⟩ := by simp [step,nz,isEven]
      have big : step ⟨B+2*d,s⟩=⟨B/2+d,s⟩ := by
        have z : B+2*d≠0 := by (clear * - hg fact parity isEven; omega)
        simp only [step,if_neg z,parity,if_pos isEven]
        congr 1; (clear * - parity; omega)
      rw [base,big]
      exact ih _ (by (clear * - hh isEven; omega))
    · have base : step ⟨B,s⟩=⟨(B-s)/2,s⟩ := by simp [step,nz,isEven,large]
      have big : step ⟨B+2*d,s⟩=⟨(B-s)/2+d,s⟩ := by
        have z : B+2*d≠0 := by (clear * - hg fact parity; omega)
        have l : s≤B+2*d := by (clear * - hg fact parity; omega)
        simp only [step,if_neg z,parity,if_neg isEven,if_pos l]
        congr 1; (clear * - hg parity l; omega)
      rw [base,big]
      exact ih _ (by (clear * - hh hg; omega))


theorem guard_mono (r : Nat) {a b : Nat} (h : a≤b) : guard r a ≤ guard r b := by
  cases r with
  | zero => exact Nat.le_refl _
  | succ r => exact guardStep_mono r h

/-- Both states have the same short rail. The long rail differs by a
multiple of the upcoming packet denominator. -/
inductive Rel (r : Nat) : SkywalkNat.State → SkywalkNat.State → Prop where
  | left (B s D : Nat) (h : guard r s ≤ B) (far : s < D) :
      Rel r ⟨B+2^r*D,s⟩ ⟨B,s⟩
  | right (B s D : Nat) (h : guard r s ≤ B) (far : s < D) :
      Rel r ⟨s,B+2^r*D⟩ ⟨s,B⟩

def letter (z : SkywalkNat.State) : Nat :=
  if z.u%2=0 then 0 else if z.u<z.v then 2 else 1

theorem advance {r : Nat} {z t : SkywalkNat.State} (h : Rel (r+1) z t) :
    letter z = letter t ∧ Rel r (step z) (step t) := by
  cases h with
  | left B s D ready far =>
    have lo : s < B := (guard_step ready).2
    have hh : 2*guard r s+s ≤ B := (guard_step ready).1
    let d := 2^r*D
    have pow : 2^(r+1)*D=2*d := by simp [d,pow_succ]; ring
    rw [pow]
    have eqp : (B+2*d)%2=B%2 := by (clear * -; omega)
    have nb : B ≠ 0 := by omega
    have nn : B+2*d≠0 := by (clear * - lo pow eqp; omega)
    constructor
    · simp [letter,eqp,show ¬B+2*d<s by (clear * - lo pow eqp; linarith),show ¬B<s by (clear * - lo; omega)]
    · by_cases e : B%2=0
      · simp only [step,if_neg nn,if_neg nb,eqp,if_pos e]
        rw [show (B+2*d)/2=B/2+d by (clear * - eqp; omega)]
        exact .left _ _ D (by (clear * - hh e; omega)) (by omega)
      · simp only [step,if_neg nn,if_neg nb,eqp,if_neg e,if_pos (show s≤B+2*d by (clear * - lo pow eqp; linarith)),
          if_pos (show s≤B by (clear * - lo; omega))]
        rw [show (B+2*d-s)/2=(B-s)/2+d by (clear * - lo pow eqp; omega)]
        exact .left _ _ D (by (clear * - lo hh; omega)) (by omega)
  | right B s D ready far =>
    have lo : s < B := (guard_step ready).2
    have hh : 2*guard r s+s ≤ B := (guard_step ready).1
    let d := 2^r*D
    have pow : 2^(r+1)*D=2*d := by simp [d,pow_succ]; ring
    rw [pow]
    constructor
    · simp [letter,show s<B+2*d by (clear * - lo pow; linarith),show s<B by omega]
    · by_cases zero : s=0
      · subst s
        simp only [step]
        simpa [d,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using
          (Rel.right B 0 (2*D) (by (clear * - hh; omega)) (by (clear * - far; omega)) : Rel r _ _)
      · by_cases e : s%2=0
        · simp only [step,if_neg zero,if_pos e]
          have bound := guard_mono r (a:=s/2) (b:=s) (by (clear * - e; omega))
          simpa [d,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using
            (Rel.right B (s/2) (2*D) (by (clear * - hh e bound; linarith)) (by (clear * - far e; omega)) : Rel r _ _)
        · simp only [step,if_neg zero,if_neg e,if_neg (show ¬B+2*d≤s by (clear * - lo pow; linarith)),
            if_neg (show ¬B≤s by (clear * - lo; omega))]
          rw [show (B+2*d-s)/2=(B-s)/2+d by (clear * - lo pow; omega)]
          exact .left _ _ D (by (clear * - lo hh; omega)) (by omega)

def letters : Nat → SkywalkNat.State → List Nat
  | 0, _ => []
  | k+1, z => letter z :: letters k (step z)

theorem different {r : Nat} {z t : SkywalkNat.State} (h : Rel (r+1) z t) :
    z.u≠z.v ∧ t.u≠t.v := by
  cases h with
  | left B s D h far =>
    have := (guard_step h).2
    change B+2^(r+1)*D≠s ∧ B≠s
    (clear * - this; omega)
  | right B s D h far =>
    have := (guard_step h).2
    change s≠B+2^(r+1)*D ∧ s≠B
    (clear * - this; omega)

end ECDSAAdd.Entrant.IntegerHigh

end

section

namespace ECDSAAdd.Entrant.IntegerPacket
open Arithmetic


structure Shape where
  start : Nat
  length : Nat
  mid : Nat
  rangeEnd : start+length ≤ 510
  extent : start+length+mid+18 < 786
  midBound : mid ≤ 256

variable (p : Shape)

def ports (j : Nat) : SkywalkIntegerLayout :=
  let a := p.start+j+16
  {a0:=a,b0:=786,ext:=a+(p.mid+2),history:=a+1028,
   previous:=a-1,aSign:=a+(p.mid+1),bSign:=786+(p.mid+1),
   aMid:=List.range' (a+1) p.mid,bMid:=List.range' 787 p.mid,
   carry:=List.range' 1556 (p.mid+1)}

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem ok (j : Fin p.length) : (ports p j).Valid := by
  constructor
  · simp [ports,List.length_range']
  · simp [ports,SkywalkIntegerLayout.ah,List.length_range']
  · have hj := j.isLt
    have hr := p.rangeEnd
    have he := p.extent
    have hm := p.midBound
    have ranges (a n : Nat) : (List.range' a n).Nodup := List.nodup_range' 1 (by decide)
    simp only [ports,SkywalkIntegerLayout.wires,SkywalkIntegerLayout.ah,
      SkywalkIntegerLayout.bh,List.nodup_cons,List.nodup_append,ranges,
      List.nodup_nil,List.mem_append,List.mem_cons,
      List.mem_range'_1] 
    simp only [List.not_mem_nil,or_false,true_and,and_true]
    repeat' apply And.intro
    all_goals
      repeat' intro
      repeat' first | cases_type And | cases_type Or
      all_goals
        subst_vars
        try simp only [Wire] at *
        all_goals omega

def seq (i : Nat) : Nat → Program
  | 0 => []
  | n+1 => skywalkIntegerTick (ports p i) ++ seq (i+1) n

def back (i : Nat) : Nat → Program
  | 0 => []
  | n+1 => back (i+1) n ++ skywalkIntegerUntick (ports p i)

theorem executed (j : Fin p.length) (A B : Int) (G : Bool) (parity : (A+B)%2=1) :
    Triple (SkywalkIntegerInput (ports p j) A B G) (skywalkIntegerTick (ports p j))
      (SkywalkIntegerOutput (ports p j) A B G) :=
  skywalkIntegerTick_spec _ (ok p j) A B G parity

theorem metrics (i n : Nat) (hi : i+n≤p.length) :
    toffoliCount (seq p i n) = n*(2*(p.mid+1)) ∧ measurementCount (seq p i n) = n*(p.mid+1) ∧
    toffoliCount (back p i n) = n*(2*(p.mid+1)) ∧ measurementCount (back p i n) = n*(p.mid+1) := by
  induction n generalizing i with
  | zero => simp [seq,back,toffoliCount,measurementCount]
  | succ n ih =>
    have valid := ok p ⟨i,by omega⟩
    change (ports p i).Valid at valid
    obtain ⟨ft,fm,bt,bm⟩ := skywalkIntegerTick_counts _ valid
    obtain ⟨a,b,c,d⟩ := ih (i+1) (by omega)
    simp only [seq,back,toffoliCount_append,measurementCount_append,a,b,c,d]
    have eq : (ports p i).ah.length=p.mid+1 := by simp [ports,SkywalkIntegerLayout.ah]
    rw [eq] at ft fm bt bm
    simp [ft,fm,bt,bm,Nat.succ_mul,Nat.add_comm]


/-- Besides the current rails and history selector, all future extension and
event slots inside the ten-step segment start clean. -/
def ready (j : Nat) (z : SkywalkRails.State) (s : BasisState) : Prop :=
  signedRegValue (ports p j).a s=z.a ∧ signedRegValue (ports p j).b s=z.b ∧
  s (ports p j).previous=z.g ∧ regValue (ports p j).carry s=0 ∧
  ∀d,j≤d → d<p.length → s (ports p d).ext=false ∧ s (ports p d).history=false

private theorem connect (j : Fin p.length) :
    (ports p (j+1:Nat)).a=(ports p j).half ∧ (ports p (j+1:Nat)).previous=(ports p j).a0 := by
  have slide (a n : Nat) : List.range' a n ++ [a+n] = a::List.range' (a+1) n := by
    calc
      _ = List.range' a (n+1) := List.range'_append_1
      _ = _ := List.range'_succ
  have c := congrArg (fun l => l++[p.start+(j:Nat)+p.mid+18])
    (slide (p.start+(j:Nat)+17) p.mid)
  constructor
  · simpa [ports,SkywalkIntegerLayout.a,SkywalkIntegerLayout.ah,
      SkywalkIntegerLayout.half,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using c.symm
  · simp [ports]
    (clear * -; omega)

private theorem away {j d : Nat} (lt : j<d) (hd : d<p.length) :
    (ports p d).ext∉(ports p j).wires ∧ (ports p d).history∉(ports p j).wires := by
  have hr := p.rangeEnd
  have he := p.extent
  have hm := p.midBound
  simp only [ports,SkywalkIntegerLayout.wires,SkywalkIntegerLayout.ah,
    SkywalkIntegerLayout.bh,List.mem_append,List.mem_cons,List.mem_range'_1,List.not_mem_nil,or_false]
  constructor <;> intro bad
  all_goals
    repeat' first | cases_type And | cases_type Or
    all_goals
      try simp only [Wire] at *
      all_goals omega

theorem nextOdd (z : SkywalkRails.State) (h : (z.a+z.b)%2=1) :
    ((SkywalkTrace.next z).a+(SkywalkTrace.next z).b)%2=1 := by
  have odd : (SkywalkRails.route z.a z.b).2%2=1 := by
    unfold SkywalkRails.route SkywalkRails.odd
    split <;> simp_all
    all_goals omega
  change ((SkywalkRails.step z).h+(SkywalkRails.step z).k)%2=1
  simp only [SkywalkRails.step]
  split <;> (clear * - odd; omega)

attribute [local irreducible] run skywalkIntegerTick skywalkIntegerUntick signedRegValue regValue

theorem one {j : Nat} (hj : j<p.length) (z : SkywalkRails.State)
    (h : (z.a+z.b)%2=1) :
    Triple (ready p j z) (skywalkIntegerTick (ports p j)) (ready p (j+1) (SkywalkTrace.next z)) := by
  intro s m input
  obtain ⟨ha,hb,hprev,hcarry,clean⟩ := input
  obtain ⟨ext,hist⟩ := clean j (by (clear * -; omega)) hj
  obtain ⟨phase,a,b,g,_,_,carry⟩ :=
    executed p ⟨j,hj⟩ _ _ _ h s m ⟨ha,hb,hprev,ext,hist,hcarry⟩
  obtain ⟨nextA,previous⟩ := connect p ⟨j,hj⟩
  refine ⟨phase,?_,b,?_,carry,?_⟩
  · change signedRegValue (ports p (j+1)).a _=_
    rw [nextA]
    exact a
  · change (run (skywalkIntegerTick (ports p j)) m s).basis (ports p (j+1)).previous=(SkywalkRails.step z).g
    rw [previous]
    exact g
  · intro d jd hd
    obtain ⟨ex,hi⟩ := away p (j:=j) (d:=d) (by (clear * - hj jd; omega)) hd
    have support := (skywalkIntegerTick_wires_subset (ports p j) (ok p ⟨j,hj⟩)).1
    obtain ⟨e0,h0⟩ := clean d (by (clear * - hj jd; omega)) hd
    exact ⟨(run_preserves_outside _ m s _ (fun hm => ex (List.mem_toFinset.mp (support hm)))).trans e0,
      (run_preserves_outside _ m s _ (fun hm => hi (List.mem_toFinset.mp (support hm)))).trans h0⟩

theorem semantic (i n : Nat) (bound : i+n≤p.length) (z : SkywalkRails.State)
    (odd : (z.a+z.b)%2=1) :
    Triple (ready p i z) (seq p i n) (ready p (i+n) (SkywalkTrace.next^[n] z)) := by
  induction n generalizing i z with
  | zero =>
    intro s m h
    simpa [seq,run] using And.intro (rfl : s.phase=s.phase) h
  | succ n ih =>
    have a := one p (j:=i) (by (clear * - bound; omega)) z odd
    have b := ih (i+1) (by (clear * - bound; omega)) (SkywalkTrace.next z) (nextOdd z odd)
    simpa only [seq,Function.iterate_succ_apply,show i+(n+1)=i+1+n by omega] using a.seq b



end ECDSAAdd.Entrant.IntegerPacket

end

section

namespace ECDSAAdd.Entrant.StairPacket.Partial
set_option maxRecDepth 20000
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.enter225Part0
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.enter225
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.enter225InvPart0
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.enter225Inv
end ECDSAAdd.Entrant.StairPacket.Partial

end

section

namespace ECDSAAdd.Entrant.StairPacket.Partial
set_option maxRecDepth 20000
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.enter240Part0
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.enter240
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.enter240InvPart0
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.enter240Inv
end ECDSAAdd.Entrant.StairPacket.Partial

end

section

namespace ECDSAAdd.Entrant.StairPacket.Partial
set_option maxRecDepth 20000
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.enter255Part0
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.enter255
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.enter255InvPart0
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.enter255Inv
end ECDSAAdd.Entrant.StairPacket.Partial

end

section

namespace ECDSAAdd.Entrant.StairPacket.Partial
set_option maxRecDepth 20000
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave225InvPart0
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave225InvPart1
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave225InvPart2
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave225InvPart3
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave225InvPart4
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave225InvPart5
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave225InvPart6
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave225InvPart7
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave225InvPart8
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave225InvPart9
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave225InvPart10
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave225InvPart11
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave225InvPart12
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave225InvPart13
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave225InvPart14
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave225InvPart15
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave225InvPart16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave225InvPart17
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave225InvPart18
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave225InvPart19
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave225InvPart20
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave225InvPart21
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave225InvPart22
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave225InvPart23
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave225InvPart24
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave225InvPart25
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave225InvPart26
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave225InvPart27
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave225InvPart28
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave225InvPart29
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave225InvPart30
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave225InvPart31
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave225InvPart32
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave225InvPart33
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave225Inv
end ECDSAAdd.Entrant.StairPacket.Partial

end

section

namespace ECDSAAdd.Entrant.StairPacket.Partial
set_option maxRecDepth 20000
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave240InvPart0
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave240InvPart1
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave240InvPart2
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave240InvPart3
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave240InvPart4
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave240InvPart5
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave240InvPart6
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave240InvPart7
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave240InvPart8
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave240InvPart9
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave240InvPart10
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave240InvPart11
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave240InvPart12
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave240InvPart13
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave240InvPart14
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave240InvPart15
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave240InvPart16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave240InvPart17
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave240InvPart18
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave240InvPart19
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave240InvPart20
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave240InvPart21
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave240InvPart22
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave240InvPart23
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave240InvPart24
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave240InvPart25
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave240InvPart26
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave240InvPart27
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave240InvPart28
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave240InvPart29
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave240InvPart30
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave240InvPart31
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave240InvPart32
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave240InvPart33
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave240InvPart34
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave240InvPart35
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave240Inv
end ECDSAAdd.Entrant.StairPacket.Partial

end

section

namespace ECDSAAdd.Entrant.StairPacket.Partial
set_option maxRecDepth 20000
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave255InvPart0
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave255InvPart1
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave255InvPart2
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave255InvPart3
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave255InvPart4
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave255InvPart5
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave255InvPart6
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave255InvPart7
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave255InvPart8
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave255InvPart9
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave255InvPart10
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave255InvPart11
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave255InvPart12
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave255InvPart13
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave255InvPart14
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave255InvPart15
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave255InvPart16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave255InvPart17
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave255InvPart18
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave255InvPart19
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave255InvPart20
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave255InvPart21
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave255InvPart22
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave255InvPart23
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave255InvPart24
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave255InvPart25
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave255InvPart26
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave255InvPart27
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave255InvPart28
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave255InvPart29
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave255InvPart30
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave255InvPart31
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave255InvPart32
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave255InvPart33
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave255InvPart34
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave255InvPart35
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave255InvPart36
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leave255Inv
end ECDSAAdd.Entrant.StairPacket.Partial

end

section

namespace ECDSAAdd.Entrant.StairPacket.Partial
set_option maxRecDepth 20000
def moveLoad240Part0 : Program := [
    .CX 1276 249,
    .CX 249 1276,
    .CX 1276 249,
    .CX 1276 1277,
    .CX 1277 1276,
    .CX 1276 1277,
    .CX 1276 250,
    .CX 250 1276,
    .CX 1276 250,
    .CX 1276 251,
    .CX 251 1276,
    .CX 1276 251,
    .CX 1278 1279,
    .CX 1279 1278,
    .CX 1278 1279,
    .CX 1276 252,
    .CX 252 1276,
    .CX 1276 252,
    .CX 1278 1280,
    .CX 1280 1278,
    .CX 1278 1280,
    .CX 1276 253,
    .CX 253 1276,
    .CX 1276 253,
    .CX 1278 254,
    .CX 254 1278,
    .CX 1278 254,
    .CX 1276 1282,
    .CX 1282 1276,
    .CX 1276 1282,
    .CX 1281 255,
    .CX 255 1281,
    .CX 1281 255]
def moveLoad240 : Program := moveLoad240Part0
end ECDSAAdd.Entrant.StairPacket.Partial

end

section

namespace ECDSAAdd.Entrant.StairPacket.Partial
set_option maxRecDepth 20000
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.moveLoad255Part0
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.moveLoad255
end ECDSAAdd.Entrant.StairPacket.Partial

end

section

namespace ECDSAAdd.Entrant.StairPacket.Partial
set_option maxRecDepth 20000
end ECDSAAdd.Entrant.StairPacket.Partial

end

section

namespace ECDSAAdd.Entrant.StairPacket.Partial
set_option maxRecDepth 20000
def moveRestore240Part0 : Program := [
    .CX 249 1276,
    .CX 1276 249,
    .CX 249 1276,
    .CX 1277 249,
    .CX 249 1277,
    .CX 1277 249,
    .CX 250 1277,
    .CX 1277 250,
    .CX 250 1277,
    .CX 251 250,
    .CX 250 251,
    .CX 251 250,
    .CX 1279 1278,
    .CX 1278 1279,
    .CX 1279 1278,
    .CX 252 251,
    .CX 251 252,
    .CX 252 251,
    .CX 1280 1279,
    .CX 1279 1280,
    .CX 1280 1279,
    .CX 253 252,
    .CX 252 253,
    .CX 253 252,
    .CX 254 1280,
    .CX 1280 254,
    .CX 254 1280,
    .CX 1282 253,
    .CX 253 1282,
    .CX 1282 253,
    .CX 255 1281,
    .CX 1281 255,
    .CX 255 1281,
    .CX 1556 254,
    .CX 254 1556,
    .CX 1556 254,
    .CX 1557 1282,
    .CX 1282 1557,
    .CX 1557 1282,
    .CX 1558 255,
    .CX 255 1558,
    .CX 1558 255,
    .CX 1559 1283,
    .CX 1283 1559,
    .CX 1559 1283,
    .CX 1560 1716,
    .CX 1716 1560,
    .CX 1560 1716,
    .CX 1561 1717,
    .CX 1717 1561,
    .CX 1561 1717,
    .CX 1562 1718,
    .CX 1718 1562,
    .CX 1562 1718]
def moveRestore240 : Program := moveRestore240Part0
end ECDSAAdd.Entrant.StairPacket.Partial

end

section

namespace ECDSAAdd.Entrant.StairPacket.Partial
set_option maxRecDepth 20000
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.moveRestore255Part0
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.moveRestore255
end ECDSAAdd.Entrant.StairPacket.Partial

end

section

namespace ECDSAAdd.Entrant.StairPacket.Partial
set_option maxRecDepth 20000
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.moveRestore270Part0
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.moveRestore270
end ECDSAAdd.Entrant.StairPacket.Partial

end

section

namespace ECDSAAdd.Entrant.StairPacket.Partial
set_option maxRecDepth 20000
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.park270InvPart0
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.park270Inv
end ECDSAAdd.Entrant.StairPacket.Partial

end

section

namespace ECDSAAdd.Entrant.StairPacket.Partial
set_option maxRecDepth 20000
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.portal225Part0
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.portal225Part1
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.portal225Part2
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.portal225Part3
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.portal225Part4
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.portal225Part5
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.portal225Part6
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.portal225Part7
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.portal225Part8
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.portal225Part9
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.portal225Part10
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.portal225Part11
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.portal225Part12
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.portal225Part13
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.portal225Part14
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.portal225Part15
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.portal225Part16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.portal225Part17
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.portal225Part18
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.portal225
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.portal225InvPart0
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.portal225InvPart1
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.portal225InvPart2
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.portal225InvPart3
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.portal225InvPart4
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.portal225InvPart5
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.portal225InvPart6
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.portal225InvPart7
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.portal225InvPart8
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.portal225InvPart9
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.portal225InvPart10
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.portal225InvPart11
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.portal225InvPart12
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.portal225InvPart13
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.portal225InvPart14
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.portal225InvPart15
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.portal225InvPart16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.portal225InvPart17
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.portal225InvPart18
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.portal225Inv
end ECDSAAdd.Entrant.StairPacket.Partial

end

section

namespace ECDSAAdd.Entrant.StairPacket.Partial
set_option maxRecDepth 20000
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.portal270Part0
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.portal270Part1
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.portal270Part2
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.portal270Part3
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.portal270Part4
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.portal270Part5
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.portal270Part6
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.portal270Part7
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.portal270Part8
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.portal270Part9
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.portal270Part10
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.portal270Part11
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.portal270Part12
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.portal270Part13
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.portal270Part14
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.portal270Part15
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.portal270Part16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.portal270Part17
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.portal270Part18
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.portal270Part19
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.portal270
end ECDSAAdd.Entrant.StairPacket.Partial

end

section

namespace ECDSAAdd.Entrant.StairPacket.HighBankAdjust
open Arithmetic HighBankUnit

theorem bit_read (ys : List Wire) (i : Nat) (b : BasisState) (hi : i<ys.length) :
    b (ys.getD i 0) = (regValue ys b).testBit i := by
  have h := regValue_bit ys i 0 b hi
  cases hb : b (ys.getD i 0) <;> cases ht : (regValue ys b).testBit i <;>
    simp_all [Bool.toNat,Nat.testBit_eq_decide_div_mod_eq]

def adjust (ys cs : List Wire) (cin neg : Wire) : Program :=
  signComplement neg ys ++ (add ys cs cin ++ signComplement neg ys)

def adjusted (x width : Nat) (cin neg : Bool) :=
  if neg then (x+2^width-cin.toNat)%2^width else (x+cin.toNat)%2^width

theorem correct (ys cs : List Wire) (cin neg : Wire) (hn : (cin::(ys++cs)).Nodup)
    (negOut : neg∉ys) (size : cs.length+1=ys.length) (s : State) (m : List Bool)
    (clean : ∀q∈cs,s.basis q=false) :
    let r := run (adjust ys cs cin neg) m s
    r.phase=s.phase ∧ (∀ q ∉ ys, r.basis q=s.basis q) ∧
      regValue ys r.basis = adjusted (regValue ys s.basis) ys.length (s.basis cin) (s.basis neg) := by
  have nd := List.nodup_cons.mp hn
  have sep := List.nodup_append'.mp nd.2
  have co : cin ∉ ys := fun h => nd.1 (List.mem_append_left _ h)
  let u := run (signComplement neg ys) m s
  let v := run (add ys cs cin) m u
  have a := signComplement_correct neg ys sep.1 negOut s m
  have b := add_correct ys cs cin hn size u m (fun q h => (a.2.1 q
    (fun hq => (List.disjoint_left.mp sep.2.2 hq h))).trans (clean q h))
  have z := signComplement_correct neg ys sep.1 negOut v (m.drop (measurementCount (add ys cs cin)))
  dsimp only
  rw [adjust,run_append,run_take,(signComplement_counts neg ys).2,List.drop_zero,run_append,run_take]
  refine ⟨z.1.trans (b.1.trans a.1),fun q h => (z.2.1 q h).trans ((b.2.1 q h).trans (a.2.1 q h)),?_⟩
  change regValue ys (run (signComplement neg ys) _ v).basis = _
  rw [z.2.2,show v.basis neg=s.basis neg from (b.2.1 _ negOut).trans (a.2.1 _ negOut)]
  have val : regValue ys v.basis = (regValue ys u.basis+(s.basis cin).toNat)%2^ys.length := by
    simpa only [show u.basis cin=s.basis cin from a.2.1 _ co] using b.2.2
  rw [val,show regValue ys u.basis = _ from a.2.2]
  cases hs : s.basis neg
  · rfl
  · exact complement_unit _ _ _ (regValue_lt _ _)

end ECDSAAdd.Entrant.StairPacket.HighBankAdjust

end

section

namespace ECDSAAdd.Entrant.StairPacket.HighBankControl

def toggles (c : Wire) (xs : List Wire) : Program := xs.map (fun q => .CX q c)

def parity (read : BasisState) : List Wire → Bool
  | [] => false
  | q::qs => read q ^^ parity read qs

theorem toggle_run (c : Wire) (xs : List Wire) (read : BasisState) (s : State) (m : List Bool)
    (away : c ∉ xs) (same : ∀ q ∈ xs, s.basis q = read q) :
    run (toggles c xs) m s = ⟨s.phase,writeBit s.basis c (s.basis c ^^ parity read xs)⟩ := by
  induction xs generalizing s with
  | nil =>
    apply congrArg₂ State.mk rfl
    funext q
    by_cases h : q=c <;> simp [parity,writeBit,Function.update,h]
  | cons q qs ih =>
    have rest : c ∉ qs := fun h => away (by simp [h])
    let t : State := ⟨s.phase,writeBit s.basis c (s.basis c ^^ s.basis q)⟩
    change run (toggles c qs) m t = _
    have agree : ∀ a ∈ qs, t.basis a = read a := by
      intro a ha
      have h : a ≠ c := fun h => rest (h ▸ ha)
      simpa [t,writeBit,Function.update,h] using same a (List.mem_cons_of_mem _ ha)
    rw [ih t rest agree]
    apply congrArg₂ State.mk rfl
    funext a
    by_cases h : a=c
    · subst a
      simp [t,writeBit,parity,same q (by simp)]
    · simp [t,writeBit,Function.update,h]

theorem toggle_measures (c : Wire) (xs : List Wire) : measurementCount (toggles c xs) = 0 := by
  induction xs with
  | nil => rfl
  | cons q qs ih => exact ih

/-- Compute the stride selector, apply the controlled permutation and restore the selector. -/
theorem wrapped {c w d n} (L : HighBankShift.Layout c w (n+d)) (hd : 0<d)
    (xs : List Wire) (away : c ∉ xs) (outside : ∀ q ∈ xs, ∀ i<n+d, q ≠ w i)
    (s : State) (m : List Bool) :
    let u : State := ⟨s.phase,writeBit s.basis c (s.basis c ^^ parity s.basis xs)⟩
    let v := run (HighBankShift.program c w d n) m u
    run (toggles c xs ++ (HighBankShift.program c w d n ++ toggles c xs)) m s =
      ⟨v.phase,writeBit v.basis c (s.basis c)⟩ := by
  dsimp only
  rw [run_append,run_take,toggle_measures,List.drop_zero,run_append,run_take,
    (HighBankShift.counts c w d n).2,List.drop_zero,
    toggle_run c xs s.basis s m away (fun _ _ => rfl)]
  let u : State := ⟨s.phase,writeBit s.basis c (s.basis c ^^ parity s.basis xs)⟩
  let v := run (HighBankShift.program c w d n) m u
  change run (toggles c xs) m v = ⟨v.phase,writeBit v.basis c (s.basis c)⟩
  have frame := (HighBankShift.frame L hd u m).2
  have agree : ∀ q ∈ xs, v.basis q = s.basis q := by
    intro q h
    have ne : q ≠ c := fun eq => away (eq ▸ h)
    exact (frame q (outside q h)).trans (by simp [u,writeBit,Function.update,ne])
  have vc : v.basis c = (s.basis c ^^ parity s.basis xs) :=
    (frame c L.separate).trans (by simp [u,writeBit])
  rw [toggle_run c xs s.basis v m away agree,vc]
  simp

end ECDSAAdd.Entrant.StairPacket.HighBankControl

end

section

namespace ECDSAAdd.Entrant.HighBankJoin
open Arithmetic RecordedQuantum

def digits (hot bank : Nat → Wire) (c d start : Nat) : Nat → Program
  | 0 => []
  | n+1 => clearDigit (hot start) c d (bank start) (bank (start+1)) ++
      digits hot bank c d (start+1) n

structure DigitLayout (h b : Nat → Wire) (c d start n : Nat) : Prop where
  row : ∀ i : Nat, start ≤ i → i <start+n → [h i,c,d,b i,b (i+1)].Nodup
  separate : ∀ i : Nat, start ≤ i → i <start+n → ∀ j : Nat, start ≤ j → j ≤ start+n → h i≠b j

private theorem DigitLayout.next {h b c d p n} (L : DigitLayout h b c d p (n+1)) :
    DigitLayout h b c d (p+1) n :=
  ⟨fun i lo hi => L.row i (by (clear * - lo; omega)) (by omega),
   fun i lo hi j lj uj => L.separate i (by (clear * - lo; omega)) (by (clear * - hi; omega)) j (by (clear * - lj; omega)) (by (clear * - uj; omega))⟩

private theorem digit_step (h b : Nat → Wire) (c d p n : Nat) (s : State) (m : List Bool) :
    run (digits h b c d p (n+1)) m s =
    run (digits h b c d (p+1) n) m (run (clearDigit (h p) c d (b p) (b (p+1))) m s) := by
  rw [digits,run_append,run_take]
  rfl

theorem digit_quiet (h c d a b : Wire) (L : [h,c,d,a,b].Nodup) (s : State) (m : List Bool)
    (off : s.basis h=false) : run (clearDigit h c d a b) m s=s := by
  obtain ⟨ph,lo,hi,other⟩ := clear_run _ _ _ _ _ L s m
  apply congrArg₂ State.mk ph
  funext q
  change (run (clearDigit h c d a b) m s).basis q=s.basis q
  by_cases ea : q = a
  · subst q; simpa [off] using lo
  by_cases eb : q=b
  · subst q; simpa [off] using hi
  exact other q ea eb

theorem digits_quiet {h b c d p n} (L : DigitLayout h b c d p n) (s : State) (m : List Bool)
    (off : ∀ i : Nat, p ≤ i → i <p+n → s.basis (h i)=false) : run (digits h b c d p n) m s=s := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [digit_step,digit_quiet _ _ _ _ _ (L.row p (by omega) (by omega)) s m (off _ (by omega) (by omega))]
    exact ih L.next (fun i lo hi => off i (by (clear * - lo; omega)) (by omega))

theorem digits_selected {h b c d p n} (L : DigitLayout h b c d p n) (s : State) (m : List Bool)
    (t : Nat) (low : p ≤ t) (high : t<p+n)
    (control : ∀ i : Nat, p ≤ i → i <p+n → s.basis (h i)=decide (i=t)) :
    run (digits h b c d p n) m s=run (clearDigit (h t) c d (b t) (b (t+1))) m s := by
  induction n generalizing p with
  | zero => omega
  | succ n ih =>
    rw [digit_step]
    have row := L.row p (by (clear * -; omega)) (by (clear * -; omega))
    by_cases eq : p=t
    · subst p
      apply digits_quiet L.next
      intro i lo hi
      have a := L.separate i (by (clear * - lo; omega)) (by omega)
      have diff : i≠t := by (clear * - lo; omega)
      exact ((clear_run _ _ _ _ _ row s m).2.2.2 _ (a t (by omega) (by omega))
          (a (t+1) (by (clear * -; omega)) (by omega))).trans (by simpa [diff] using control i (by (clear * - lo; omega)) (by omega))
    · rw [digit_quiet _ _ _ _ _ row s m (by simpa [eq] using control p (by (clear * -; omega)) (by (clear * -; omega)))]
      exact ih L.next (by omega) (by omega) (fun i lo hi => control i (by (clear * - lo; omega)) (by (clear * - hi; omega)))

theorem digits_counts (h b : Nat → Wire) (c d p n : Nat) :
    toffoliCount (digits h b c d p n)=2*n ∧ measurementCount (digits h b c d p n)=0 := by
  induction n generalizing p with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    obtain ⟨tc,mc⟩ := ih (p+1)
    simp only [digits,toffoliCount_append,measurementCount_append,tc,mc]
    change 2+_=2*(n+1) ∧ 0+0=0
    (clear * -; omega)

/-- The entire emitted loop clears the high digit of X for every physical
bank column j, even when the two adjacent rows target the same address. -/
theorem digits_remainder {h b c d p n} (L : DigitLayout h b c d p n)
    (s : State) (m : List Bool) (t : Nat) (low : p ≤ t) (high : t < p+n)
    (control : ∀ i : Nat, p ≤ i → i < p+n → s.basis (h i)=decide (i=t))
    (X width : Nat) (bw : p+n < width) (sep : ∀ i < width, ∀ j < width, b i=b j → i=j)
    (bits : ∀ j < width, s.basis (b j)=X.testBit j)
    (digit : X/2^t=(s.basis c).toNat+2*(s.basis d).toNat) :
    let out := run (digits h b c d p n) m s
    out.phase=s.phase ∧ (∀ j < width, out.basis (b j)=(X%2^t).testBit j) ∧
    ∀ q, q≠b t → q≠b (t+1) → out.basis q=s.basis q := by
  dsimp only
  rw [digits_selected L s m t low high control]
  obtain ⟨ph,lo,hi,away⟩ := clear_run _ _ _ _ _ (L.row t low high) s m
  refine ⟨ph,?_,away⟩
  have on : s.basis (h t)=true := by simpa using control t low high
  intro j hj
  rw [←cleared_bits X t j _ _ digit]
  by_cases e : j=t
  · subst j; simpa [on,bits t hj] using lo
  by_cases e1 : j=t+1
  · subst j; simpa [on,bits (t+1) hj] using hi
  simpa [e,e1,bits j hj] using away (b j)
    (fun eq => e (sep j hj t (by omega) eq)) (fun eq => e1 (sep j hj (t+1) (by omega) eq))

end ECDSAAdd.Entrant.HighBankJoin

end

section

namespace ECDSAAdd.Entrant.IntegerHigh
open SkywalkNat

/-- Number of initial even ticks of the small u before it exchanges with the far v. -/
def wait : Nat → Nat → Nat
  | 0,_ => 0
  | k+1,s => if s%2=0 then (wait k (s/2))+1 else 0

theorem wait_le (k s : Nat) : wait k s ≤ k := by
  induction k generalizing s with
  | zero => simp [wait]
  | succ k ih => simp only [wait]; split <;> first | omega | exact Nat.succ_le_succ (ih _)

private theorem evenStep (s B : Nat) (e : s%2=0) :
    step ⟨s,B⟩=⟨s/2,B⟩ := by
  by_cases z : s=0
  · subst s; rfl
  · simp [step,z,e]

/-- For a far word in the second rail the retained high gap loses a factor of
two only on ticks that move the large rail. The final location and magnitude
are determined by the number of waits, including an all-even packet. -/
theorem long_v (k B s D : Nat) (ready : guard k s ≤ B) :
    let t := step^[k] ⟨s,B⟩
    let shift := wait k s
    let gap := 2^shift*D
    step^[k] ⟨s,B+2^k*D⟩ =
      if shift=k then ⟨t.u,t.v+gap⟩ else ⟨t.u+gap,t.v⟩ := by
  induction k generalizing s B D with
  | zero => simp [wait]
  | succ k ih =>
    have hh : 2*guard k s+s ≤ B := (guard_step ready).1
    have lo : s < B := (guard_step ready).2
    dsimp only
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply]
    by_cases e : s%2=0
    · rw [evenStep _ _ e,evenStep _ _ e]
      have hb := guard_mono k (a:=s/2) (b:=s) (by (clear * - e; omega))
      have h := ih B (s/2) (2*D) (by omega)
      simp only [wait,e,if_true,Nat.succ.injEq,pow_succ] at *
      simpa only [Nat.mul_assoc] using h
    · have hb : s<B := by omega
      have big : s<B+2^(k+1)*D := by (clear * - lo; omega)
      have nz : s≠0 := by (clear * - e; omega)
      simp only [step,if_neg nz,if_neg e,if_neg (Nat.not_le.mpr hb),if_neg (Nat.not_le.mpr big),
        wait,Nat.zero_ne_add_one,if_false,pow_zero,one_mul]
      have pow : 2^(k+1)*D=2*(2^k*D) := by rw [pow_succ]; ring
      rw [pow,show (B+2*(2^k*D)-s)/2=(B-s)/2+2^k*D by (clear * - lo big pow; omega)]
      exact long_u k ((B-s)/2) s D (by (clear * - hh lo; omega))

/-- The barrel selector is available from the recorded three-way letters alone. -/
theorem first_exchange (k B s : Nat) (ready : guard k s ≤ B) :
    (letters k ⟨s,B⟩).idxOf 2 = wait k s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    have hh : 2*guard k s+s ≤ B := (guard_step ready).1
    have lo : s < B := (guard_step ready).2
    by_cases e : s%2=0
    · have sm := guard_mono k (a:=s/2) (b:=s) (by (clear * - e; omega))
      have tail := ih (s/2) (by (clear * - hh e sm; linarith))
      simpa [letters,letter,wait,e,evenStep s B e,List.idxOf_cons] using congrArg Nat.succ tail
    · simp [letters,letter,wait,e,show s<B by omega]

theorem right_sum (k B s D : Nat) (ready : guard k s ≤ B) :
    let small := step^[k] ⟨s,B⟩
    let full := step^[k] ⟨s,B+2^k*D⟩
    full.u+full.v=small.u+small.v+2^(wait k s)*D := by
  dsimp only
  rw [long_v _ _ _ _ ready]
  split <;> dsimp only <;> (clear * -; omega)

end ECDSAAdd.Entrant.IntegerHigh

end

section

namespace ECDSAAdd.Entrant.StairPacket.HighBankLookup

end ECDSAAdd.Entrant.StairPacket.HighBankLookup

end

section

namespace ECDSAAdd.Entrant.HighBankShift
open Arithmetic

end ECDSAAdd.Entrant.HighBankShift

end

section

namespace ECDSAAdd.Entrant.HighBankJoin
open Arithmetic

structure Column where
  low : Bool
  hot : Option Wire
  shadow : Wire
  tube : Wire

def Column.keep (r : Column) := if r.low then r.shadow else r.tube
def Column.free (r : Column) := if r.low then r.tube else r.shadow
def toggle (a : Wire) : Option Wire → Program
  | none => []
  | some w => [.CX w a]
def control (b : BasisState) (h : Option Wire) := (h.map b).getD false

def word (a : Wire) : List Column → Program
  | [] => []
  | r::rs => toggle a r.hot ++ (pair r.low a r.shadow r.tube ++
      (word a rs ++ toggle a r.hot))

def nextBasis (r : Column) (b : BasisState) : BasisState :=
  writeBit (writeBit b r.keep (b r.shadow ^^ b r.tube)) r.free false

/-- The reference transformation writes only the two data sites in each row. -/
def joined : List Column → BasisState → BasisState
  | [],b => b
  | r::rs,b => joined rs (nextBasis r b)

def WellPlaced (a : Wire) (rs : List Column) :=
  (∀ r∈rs, [a,r.shadow,r.tube].Nodup) ∧
  ∀ r∈rs, ∀ h∈r.hot, h≠a ∧ ∀ v∈rs, h≠v.shadow ∧ h≠v.tube

/-- Check the clean branch at the running prefix XOR of the one-hot controls. -/
def Admissible (ref : BasisState) : Bool → List Column → BasisState → Prop
  | _,[],_ => True
  | active,r::rs,b =>
    let on := active ^^ control ref r.hot
    (if on then b r.shadow=false else b r.tube=false) ∧
      Admissible ref on rs (nextBasis r b)

-- assemble.py: dropped ECDSAAdd.Entrant.HighBankJoin.pushRun
-- assemble.py: dropped ECDSAAdd.Entrant.HighBankJoin.toggle_mc
-- assemble.py: dropped ECDSAAdd.Entrant.HighBankJoin.word_counts
-- assemble.py: dropped ECDSAAdd.Entrant.HighBankJoin.toggle_run
private theorem unaffected (r : Column) (b : BasisState) (q : Wire) (x : q≠r.shadow) (y : q≠r.tube) :
    nextBasis r b q=b q := by
  cases h : r.low <;> simp [nextBasis,Column.keep,Column.free,h,writeBit,Function.update,x,y]

theorem joined_frame (rs : List Column) (b : BasisState) (q : Wire)
    (h : ∀ r∈rs, q≠r.shadow ∧ q≠r.tube) : joined rs b q=b q := by
  induction rs generalizing b with
  | nil => rfl
  | cons r rs ih =>
    exact (ih _ (fun v hv => h v (by simp [hv]))).trans
      (unaffected r b q (h r (by simp)).1 (h r (by simp)).2)

-- assemble.py: dropped ECDSAAdd.Entrant.HighBankJoin.pair_basis
-- assemble.py: dropped ECDSAAdd.Entrant.HighBankJoin.commute
-- assemble.py: dropped ECDSAAdd.Entrant.HighBankJoin.read_eq
-- assemble.py: dropped ECDSAAdd.Entrant.HighBankJoin.retoggle
-- assemble.py: dropped ECDSAAdd.Entrant.HighBankJoin.word_run
def Apart (r v : Column) := r.shadow≠v.shadow ∧ r.shadow≠v.tube ∧
  r.tube≠v.shadow ∧ r.tube≠v.tube

theorem joined_at (rs : List Column) (b : BasisState) (dis : rs.Pairwise Apart)
    (distinct : ∀ r∈rs, r.shadow≠r.tube) (v : Column) (hv : v∈rs) :
    joined rs b v.keep=(b v.shadow ^^ b v.tube) ∧ joined rs b v.free=false := by
  induction rs generalizing b with
  | nil => cases hv
  | cons r rs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp dis
    rcases List.mem_cons.mp hv with eq|mem
    · subst v
      have keep := joined_frame rs (nextBasis r b) r.keep (fun c hc => by
        obtain ⟨ss,st,ts,tt⟩ := head c hc
        cases h : r.low <;> simp_all [Column.keep])
      have fr := joined_frame rs (nextBasis r b) r.free (fun c hc => by
        obtain ⟨ss,st,ts,tt⟩ := head c hc
        cases h : r.low <;> simp_all [Column.free])
      change joined rs (nextBasis r b) _=_ ∧ joined rs (nextBasis r b) _=_
      rw [keep,fr]
      have ne := distinct r (by simp)
      cases h : r.low <;> simp [nextBasis,Column.keep,Column.free,h,writeBit,Function.update,ne,Ne.symm ne]
    · obtain ⟨ss,st,ts,tt⟩ := head v mem
      have inner := ih (nextBasis r b) tail (fun c hc => distinct c (by simp [hc])) mem
      rw [unaffected r b v.shadow (Ne.symm ss) (Ne.symm ts),
          unaffected r b v.tube (Ne.symm st) (Ne.symm tt)] at inner
      exact inner

/-- Input-only precondition, read against a single immutable bank snapshot. -/
def CleanColumns (ref : BasisState) : Bool → List Column → BasisState → Prop
  | _,[],_ => True
  | active,r::rs,b =>
    let on := active ^^ control ref r.hot
    (if on then b r.shadow=false else b r.tube=false) ∧ CleanColumns ref on rs b

private theorem clean_congr (rs : List Column) (ref b f : BasisState) (active : Bool)
    (eq : ∀ r∈rs, b r.shadow=f r.shadow ∧ b r.tube=f r.tube) :
    CleanColumns ref active rs b ↔ CleanColumns ref active rs f := by
  induction rs generalizing active with
  | nil => rfl
  | cons r rs ih =>
    simp only [CleanColumns,(eq r (by simp)).1,(eq r (by simp)).2]
    rw [ih _ (fun v hv => eq v (by simp [hv]))]

theorem admissible (rs : List Column) (ref b : BasisState) (active : Bool)
    (dis : rs.Pairwise Apart) (h : CleanColumns ref active rs b) : Admissible ref active rs b := by
  induction rs generalizing active b with
  | nil => trivial
  | cons r rs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp dis
    exact ⟨h.1,ih _ _ tail ((clean_congr rs ref (nextBasis r b) b _ (fun v hv => by
      obtain ⟨ss,st,ts,tt⟩ := head v hv
      exact ⟨unaffected _ _ _ (Ne.symm ss) (Ne.symm ts),unaffected _ _ _ (Ne.symm st) (Ne.symm tt)⟩)).mpr h.2)⟩

end ECDSAAdd.Entrant.HighBankJoin

end

section

namespace ECDSAAdd.Entrant.IntegerHigh
open SkywalkNat SkywalkRails

/-- Off the tie, the unsigned three-way letter determines both actually
recorded bits independently of the incoming signs and orientation. -/
theorem recorded (z : SkywalkNat.State) (g s : Bool)
    (hv : 0<z.v) (ho : z.v%2=1) (neq : z.u≠z.v) :
    SkywalkTrace.code (encode g s z.u z.v) =
      (decide (letter z=0),decide (letter z=2)) := by
  have h := SkywalkTrace.code_classified g s z hv ho
  generalize hc : SkywalkTrace.code (encode g s z.u z.v)=c at h ⊢
  rcases c with ⟨a,b⟩
  dsimp only at h
  by_cases e : z.u%2=0
  · simp [letter,e,h.1,h.2.1 e]
  · by_cases lt : z.u<z.v
    · have hb : b=true := by
        cases b
        · have bad := h.2.2.2 e rfl; omega
        · rfl
      simp [letter,e,lt,h.1,hb]
    · have hb : b=false := by
        cases b
        · rfl
        · have bad := h.2.2.1 e rfl; omega
      simp [letter,e,lt,h.1,hb]

theorem trace_eq {k : Nat} {z t : SkywalkNat.State} (h : Rel k z t)
    (gz sz gt st : Bool) (zp : 0<z.v) (zo : z.v%2=1) (tp : 0<t.v) (to' : t.v%2=1) :
    SkywalkTrace.trace k (encode gz sz z.u z.v) = SkywalkTrace.trace k (encode gt st t.u t.v) := by
  induction k generalizing z t gz sz gt st with
  | zero => rfl
  | succ k ih =>
    obtain ⟨hz,ht⟩ := different h
    obtain ⟨l,tail⟩ := advance h
    obtain ⟨zp',zo'⟩ := step_v_odd_pos z zp zo
    obtain ⟨tp',to''⟩ := step_v_odd_pos t tp to'
    simp only [SkywalkTrace.trace,recorded z gz sz zp zo hz,recorded t gt st tp to' ht,l,
      SkywalkTrace.next,step_reencode gz sz z zp zo,step_reencode gt st t tp to']
    rw [ih tail _ _ _ _ zp' zo' tp' to'']


end ECDSAAdd.Entrant.IntegerHigh

end

section

namespace ECDSAAdd.Entrant.IntegerPacket
open Arithmetic
attribute [local irreducible] run seq back ports skywalkIntegerTick skywalkIntegerUntick measurementCount

def Restores (P : BasisState → Prop) (F R : Program) : Prop :=
  ∀s a b, P s.basis → run R b (run F a s)=s





private theorem compose {P Q : BasisState → Prop} {A B I J : Program}
    (stage : Triple P A Q) (left : Restores P A I) (right : Restores Q B J) :
    Restores P (A++B) (J++I) := by
  intro s enc dec p
  rw [run_append J I,run_append A B]
  rw [right _ _ _ (stage _ _ p).2]
  exact left _ _ _ p

private theorem single (p : Shape) (i : Fin p.length) (z : SkywalkRails.State) :
    Restores (ready p i z) (skywalkIntegerTick (ports p i)) (skywalkIntegerUntick (ports p i)) := by
  intro s a b h
  have clean := h.2.2.2.2 i (Nat.le_refl _) i.isLt
  exact skywalkIntegerTick_roundtrip (ports p i) (ok p i) s a b clean.2 h.2.2.2.1

theorem roundtrip (p : Shape) (i n : Nat) (bound : i+n≤p.length) (z : SkywalkRails.State)
    (odd : (z.a+z.b)%2=1) : Restores (ready p i z) (seq p i n) (back p i n) := by
  induction n generalizing i z with
  | zero =>
    intro s a b h
    simp [back,seq,run]
  | succ n ih =>
    rw [seq,back]
    apply compose (one p (j:=i) (by omega) z odd)
    · exact single p ⟨i,by omega⟩ z
    · exact ih (i+1) (by omega) (SkywalkTrace.next z) (nextOdd z odd)

end ECDSAAdd.Entrant.IntegerPacket

end

section

namespace ECDSAAdd.Entrant.StairPacket.HighBankBarrel
open HighBankControl HighBankShift

def stage (c : Wire) (w : Nat → Wire) (xs : List Wire) (d n : Nat) : Program :=
  toggles c xs ++ (program c w d n ++ toggles c xs)

def holds (w : Nat → Wire) (len x : Nat) (s : State) := ∀ i<len, s.basis (w i) = x.testBit i

def outside (w : Nat → Wire) (len q : Nat) := ∀ i<len, q ≠ w i

structure Result (w : Nat → Wire) (len x : Nat) (s t : State) : Prop where
  bits : holds w len x t
  phase : t.phase = s.phase
  frame : ∀ q, outside w len q → t.basis q = s.basis q

theorem number {c w d n len x} (L : Layout c w len) (hd : 0<d) (fits : n+d≤len)
    (xs : List Wire) (away : c ∉ xs) (sep : ∀ q ∈ xs, outside w len q)
    (s : State) (m : List Bool) (clean : s.basis c=false) (data : holds w len x s) (bound : x<2^n) :
    Result w len (if parity s.basis xs then x <<< d else x) s (run (stage c w xs d n) m s) := by
  let bit := parity s.basis xs
  let u : State := ⟨s.phase,writeBit s.basis c bit⟩
  let v := run (program c w d n) m u
  have sub : Layout c w (n+d) :=
    ⟨fun i hi j hj => L.injective i (by omega) j (by (clear * - fits hj; omega)),fun i hi => L.separate i (by (clear * - fits hi; omega))⟩
  have eq : run (stage c w xs d n) m s = ⟨v.phase,writeBit v.basis c (s.basis c)⟩ := by
    simpa [stage,u,v,bit,clean] using wrapped sub hd xs away
      (fun q h i hi => sep q h i (by (clear * - fits hi; omega))) s m
  have rd (i : Nat) (hi : i<len) : u.basis (w i) = x.testBit i := by
    simpa [u,writeBit,Function.update,Ne.symm (L.separate i hi)] using data i hi
  have f := frame sub hd u m
  rw [eq]
  constructor
  · intro i hi
    change writeBit v.basis c _ (w i) = _
    rw [writeBit,Function.update_of_ne (Ne.symm (L.separate i hi))]
    have keep (h : n + d ≤ i) : v.basis (w i) = x.testBit i := by
      exact (f.2 (w i) (fun j hj e => by have := L.injective i hi j (by (clear * - hi h hj; omega)) e; (clear * - h hj this; omega))).trans (rd i hi)
    by_cases b : bit
    · have uc : u.basis c=true := by simp [u,writeBit,b]
      have zero (j : Nat) (hj : n≤j) (hj' : j<n+d) : u.basis (w j)=false := by
        rw [rd j (by (clear * - fits hj'; omega))]
        exact Nat.testBit_lt_two_pow (bound.trans_le (Nat.pow_le_pow_right (by decide) hj))
      rw [if_pos b,Nat.testBit_shiftLeft]
      by_cases active : i<n+d
      · rw [show v.basis (w i) = _ from enabled sub hd u m uc zero i active]
        by_cases h : i<d
        · simp [h,show ¬(i ≥ d) by (clear * - h; omega)]
        · simp [h,show i≥d by (clear * - h; omega),rd (i-d) (by omega)]
      · have h₁ : x.testBit i=false := Nat.testBit_lt_two_pow (bound.trans_le (Nat.pow_le_pow_right (by decide) (by (clear * - hd active; omega))))
        have h₂ : x.testBit (i-d)=false := Nat.testBit_lt_two_pow (bound.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
        simp [keep (by (clear * - active; omega)),h₁,h₂]
    · have uc : u.basis c=false := by simpa [u,writeBit] using Bool.eq_false_iff.mpr b
      rw [if_neg b]
      exact (congrArg (fun t : State => t.basis (w i)) (disabled sub hd u m uc)).trans (rd i hi)
  · exact f.1
  · intro q h
    by_cases e : q=c
    · subst q; simp [writeBit]
    · change writeBit v.basis c _ q = _
      rw [writeBit,Function.update_of_ne e]
      exact (f.2 q (fun i hi => h i (by (clear * - fits hi; omega)))).trans (by simp [u,writeBit,Function.update,e])


theorem parity_congr {a b : BasisState} {xs : List Wire} (eq : ∀ q ∈ xs, a q = b q) :
    parity a xs = parity b xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [parity,parity,eq x (by simp),ih (fun q h => eq q (List.mem_cons_of_mem _ h))]

theorem start {w len x} {s : State} (data : holds w len x s) :
    ∀ m, Result w len (x <<< 0) s (run [] m s) := by
  intro m
  simpa using (show Result w len x s s from ⟨data,rfl,fun _ _ => rfl⟩)

theorem next {P w c n d len x amount target} {s : State} {xs : List Wire}
    (L : Layout c w len) (hd : 0<d) (fits : n+d≤len)
    (away : c ∉ xs) (sep : ∀ q ∈ xs, outside w len q)
    (clean : s.basis c=false) (room : x <<< amount < 2^n)
    (add : amount + (if parity s.basis xs then d else 0) = target)
    (prev : ∀ m, Result w len (x <<< amount) s (run P m s)) :
    ∀ m, Result w len (x <<< target) s (run (P ++ stage c w xs d n) m s) := by
  intro m
  rw [run_append,run_take]
  let t := run P m s
  have h := prev m
  have tc : t.basis c=false := (h.frame c L.separate).trans clean
  have eq : parity t.basis xs = parity s.basis xs := parity_congr (fun q hq => h.frame q (sep q hq))
  have v := number L hd fits xs away sep t (m.drop (measurementCount P)) tc h.bits room
  rw [eq] at v
  have amountEq : (if parity s.basis xs then (x <<< amount) <<< d else x <<< amount) = x <<< target := by
    rw [← add]
    cases parity s.basis xs <;> simp [Nat.shiftLeft_add]
  rw [amountEq] at v
  exact ⟨v.bits,v.phase.trans h.phase,fun q hq => (v.frame q hq).trans (h.frame q hq)⟩

theorem room {x width a n : Nat} (small : x < 2^width) (fit : width+a ≤ n) :
    x <<< a < 2^n := by
  rw [Nat.shiftLeft_eq]
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right small (by positivity : 0 < 2^a))
    ((Nat.pow_add 2 width a).ge.trans (Nat.pow_le_pow_right (by decide) fit))

end ECDSAAdd.Entrant.StairPacket.HighBankBarrel

end

section

namespace ECDSAAdd.Entrant.StairPacket.HighBankReassemble
open HighBankJoin

def schedule (ref : BasisState) (key : Nat) : Bool → Nat → List Column → Bool
  | _,_,[] => true
  | active,j,r::rs =>
    let next := active ^^ control ref r.hot
    (next == decide (key ≤ j)) && schedule ref key next (j+1) rs

def columnsRead (rs : List Column) (b : BasisState) (X H t start : Nat) :=
  ∀ (i : Nat) (hi : i<rs.length),
    b (rs[i].shadow) = (X%2^t).testBit (start+i) ∧
    b (rs[i].tube) = (2^t*H).testBit (start+i)

theorem clean {ref b X H t a start rs} (sch : schedule ref t a start rs = true)
    (inputs : columnsRead rs b X H t start) : CleanColumns ref a rs b := by
  induction rs generalizing a start with
  | nil => trivial
  | cons r rs ih =>
    have h := Bool.and_eq_true_iff.mp sch
    have head := inputs 0 (by simp)
    simp only [List.getElem_cons_zero,Nat.add_zero] at head
    have branches := (merged_bits X H t start).1
    have sw : (a ^^ control ref r.hot) = decide (t ≤ start) := by simpa using h.1
    constructor
    · dsimp only
      rw [sw,head.1,head.2]
      simpa using branches
    · apply ih h.2
      intro i hi
      have next := inputs (i+1) (by simp; omega)
      simpa only [List.getElem_cons_succ,show start+1+i=start+(i+1) by (clear * -; omega)] using next

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.HighBankReassemble.reassemble
end ECDSAAdd.Entrant.StairPacket.HighBankReassemble

end

section

namespace ECDSAAdd.Entrant.IntegerHigh
open SkywalkNat

/-- Little-endian oddness bits, read from the three-way chronological history. -/
def mask : List Nat → Nat
  | [] => 0
  | l::ls => (if l=0 then 0 else 1)+2*mask ls

theorem mask_lt (ls : List Nat) : mask ls < 2^ls.length := by
  induction ls with
  | nil => decide
  | cons a l ih =>
    simp only [mask,List.length_cons,pow_succ]
    split <;> omega

private theorem letters_length (k : Nat) (z : SkywalkNat.State) : (letters k z).length=k := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih => simp [letters,ih]

/-- Exact division numerator when u is long and the odd v is fixed. -/
theorem left_product (k B s : Nat) (ready : guard k s ≤ B) (odd : s%2=1) :
    let out := step^[k] ⟨B,s⟩
    out.v=s ∧ 2^k*out.u+mask (letters k ⟨B,s⟩)*s=B := by
  induction k generalizing B with
  | zero => simp [mask,letters]
  | succ k ih =>
    have hh : 2*guard k s+s ≤ B := (guard_step ready).1
    have lo : s < B := (guard_step ready).2
    have nz : B ≠ 0 := by (clear * - odd hh; omega)
    have le : s≤B := by omega
    dsimp only
    rw [Function.iterate_succ_apply]
    by_cases e : B%2=0
    · have st : step ⟨B,s⟩=⟨B/2,s⟩ := by simp [step,nz,e]
      obtain ⟨v,prod⟩ := ih (B/2) (by omega)
      simp only [letters,mask,letter,e,if_true,st,Nat.zero_add,pow_succ]
      exact ⟨v,by nlinarith only [prod,show 2*(B/2)=B by (clear * - e; omega)]⟩
    · have st : step ⟨B,s⟩=⟨(B-s)/2,s⟩ := by simp [step,nz,e,le]
      obtain ⟨v,prod⟩ := ih ((B-s)/2) (by omega)
      simp only [letters,mask,letter,e,if_false,not_lt.mpr le,Nat.one_ne_zero,st,pow_succ]
      exact ⟨v,by nlinarith only [prod,show 2*((B-s)/2)+s=B by (clear * - odd lo e; omega)]⟩

def remainder (k s : Nat) : Nat := match k with
  | 0 => s
  | k+1 => if s%2=0 then remainder k (s/2) else s

theorem waited (k s : Nat) : 2^(wait k s)*remainder k s=s := by
  induction k generalizing s with
  | zero => simp [wait,remainder]
  | succ k ih =>
    by_cases e : s%2=0
    · simp only [wait,remainder,e,if_true,pow_succ]
      nlinarith only [ih (s/2),show 2*(s/2)=s by omega]
    · simp [wait,remainder,e]

/-- Full signed displacement as a natural-number equality. Comparing the mask
plus 2^(2t) with 2^k therefore selects the direction whenever a crossing occurs. -/
theorem right_product (k B s : Nat) (ready : guard k s ≤ B) (odd : B%2=1) :
    let out := step^[k] ⟨s,B⟩
    let t := wait k s
    let small := remainder k s
    2^k*(out.u+out.v)+(mask (letters k ⟨s,B⟩)+2^(t+t))*small =
      2^t*(B+s)+2^k*small := by
  induction k generalizing s B with
  | zero => simp [wait,remainder,letters,mask,Nat.add_comm]
  | succ k ih =>
    have hh : 2*guard k s+s ≤ B := (guard_step ready).1
    have hg : s < B := (guard_step ready).2
    dsimp only
    rw [Function.iterate_succ_apply]
    by_cases e : s%2=0
    · have st : step ⟨s,B⟩=⟨s/2,B⟩ := by
        by_cases hz : s=0
        · subst s; rfl
        · simp [step,hz,e]
      have gm := guard_mono k (a:=s/2) (b:=s) (by (clear * - e; omega))
      have prev := ih B (s/2) (by (clear * - odd hh e gm; linarith)) odd
      have t := waited k (s/2)
      simp only [wait,remainder,e,if_true,letters,mask,letter,st,Nat.zero_add,
        show wait k (s/2)+1+(wait k (s/2)+1)=(wait k (s/2)+wait k (s/2))+1+1 by (clear * -; omega),pow_succ]
      dsimp only at prev
      rw [pow_add] at prev ⊢
      have w : 2^(wait k (s/2)) * (2^(wait k (s/2)) * remainder k (s/2)) =
          2^(wait k (s/2))*(s/2) := congrArg (fun x : Nat => 2^(wait k (s/2))*x) t
      have twice := congrArg (fun x : Nat => 2^(wait k (s/2))*x) (show s=2*(s/2) by (clear * - e; omega))
      dsimp only at twice
      nlinarith only [prev,w,twice]
    · have lt : s<B := by omega
      have nz : s≠0 := by (clear * - e; omega)
      have so : s%2=1 := by (clear * - e nz; omega)
      have st : step ⟨s,B⟩=⟨(B-s)/2,s⟩ := by simp [step,nz,e,Nat.not_le.mpr lt]
      obtain ⟨v,prod⟩ := left_product k ((B-s)/2) s (by omega) so
      simp only [wait,remainder,letters,mask,letter,e,if_false,lt,if_true,st,v,
        Nat.reduceEqDiff,Nat.zero_add,pow_zero,one_mul,pow_succ]
      nlinarith only [prod,show 2*((B-s)/2)+s=B by (clear * - odd hg so; omega)]


/-- Convert the scaled correction identity into the digit actually consumed by
the high-bank circuit. P=2^k, Q=2^wait, C is the outgoing bit boundary and U
the incoming one. The crossing bit distinguishes the centre from the sole
possible adjacent digit in the decoded direction. -/
theorem digit {P Q C U A S J x : Nat}
    (p : 0<P) (q : 0<Q) (c : 0<C) (scale : P*C=Q*U)
    (low : 2*U≤A) (high : A<3*U) (maskBound : J<P)
    (short : x<C) (smallInput : Q*x<U)
    (identity : P*S+(J+Q*Q)*x=Q*A+P*x) :
    (S/C=1 ∨ S/C=2 ∨ S/C=3) ∧
    (S/C≠2 → (if P<J+Q*Q then S/C=1 else S/C=3)) := by
  have low' := Nat.mul_le_mul_left Q low
  have high' := Nat.mul_lt_mul_of_pos_left high q
  have room := Nat.mul_lt_mul_of_pos_left short p
  have debt := Nat.mul_lt_mul_of_pos_left smallInput q
  have smallMask := Nat.mul_le_mul_right x (Nat.le_of_lt maskBound)
  have bot : C ≤ S := by
    by_contra! bad
    have bad' := Nat.mul_lt_mul_of_pos_left bad p
    nlinarith only [scale,low',debt,smallMask,identity,bad']
  have top : S < 4*C := by
    by_contra! bad
    have bad' := Nat.mul_le_mul_left P bad
    nlinarith only [scale,high',room,identity,bad',Nat.zero_le ((J+Q*Q)*x)]
  have bot' : 1≤S/C := (Nat.le_div_iff_mul_le c).mpr (by omega)
  have top' : S/C<4 := (Nat.div_lt_iff_lt_mul c).mpr top
  refine ⟨by omega,fun crossed => ?_⟩
  split
  next negative =>
    have neg := Nat.mul_le_mul_right x (Nat.le_of_lt negative)
    have cap : S < 3*C := by
      by_contra! bad
      have bad' := Nat.mul_le_mul_left P bad
      nlinarith only [identity,neg,scale,high',bad']
    have := (Nat.div_lt_iff_lt_mul c).mpr cap
    omega
  next positive =>
    have pos := Nat.mul_le_mul_right x (Nat.le_of_not_gt positive)
    have floor : 2*C ≤ S := by
      by_contra! bad
      have bad' := Nat.mul_lt_mul_of_pos_left bad p
      nlinarith only [identity,pos,scale,low',bad']
    have := (Nat.le_div_iff_mul_le c).mpr floor
    omega

/-- Margin 17 (`A ∈ [U,2U)`): the digit consumed by the high-bank circuit lies in {0,1,2}; off the centre 1 the
crossing bit selects 0 (negative) or 2. Same proof as `digit` with the window moved down by `U`. -/
theorem digit17 {P Q C U A S J x : Nat}
    (p : 0<P) (q : 0<Q) (c : 0<C) (scale : P*C=Q*U)
    (low : U≤A) (high : A<2*U) (_maskBound : J<P)
    (short : x<C) (_smallInput : Q*x<U)
    (identity : P*S+(J+Q*Q)*x=Q*A+P*x) :
    (S/C=0 ∨ S/C=1 ∨ S/C=2) ∧
    (S/C≠1 → (if P<J+Q*Q then S/C=0 else S/C=2)) := by
  have low' := Nat.mul_le_mul_left Q low
  have high' := Nat.mul_lt_mul_of_pos_left high q
  have room := Nat.mul_lt_mul_of_pos_left short p
  have top : S < 3*C := by
    by_contra! bad
    have bad' := Nat.mul_le_mul_left P bad
    nlinarith only [scale,high',room,identity,bad',Nat.zero_le ((J+Q*Q)*x)]
  have top' : S/C<3 := (Nat.div_lt_iff_lt_mul c).mpr top
  have bot' : 0≤S/C := Nat.zero_le _
  refine ⟨by (clear * - top' bot'; omega),fun crossed => ?_⟩
  split
  next negative =>
    have neg := Nat.mul_le_mul_right x (Nat.le_of_lt negative)
    have cap : S < 2*C := by
      by_contra! bad
      have bad' := Nat.mul_le_mul_left P bad
      nlinarith only [identity,neg,scale,high',bad']
    have := (Nat.div_lt_iff_lt_mul c).mpr cap
    (clear * - top' bot' crossed this; omega)
  next positive =>
    have pos := Nat.mul_le_mul_right x (Nat.le_of_not_gt positive)
    have floor : 1*C ≤ S := by
      by_contra! bad
      have bad' := Nat.mul_lt_mul_of_pos_left bad p
      nlinarith only [identity,pos,scale,low',bad']
    have := (Nat.le_div_iff_mul_le c).mpr floor
    (clear * - top' bot' crossed this; omega)

theorem right_digit17 (k B s V : Nat) (ready : guard k s ≤ B) (odd : B%2=1)
    (small : s<V) (low : 2^k*V≤B+s) (high : B+s<2*(2^k*V)) :
    let z : SkywalkNat.State := ⟨s,B⟩
    let o := step^[k] z
    let t := wait k s
    let d := (o.u+o.v)/(2^t*V)
    (d=0 ∨ d=1 ∨ d=2) ∧ (d≠1 → if 2^k<mask (letters k z)+2^(t+t) then d=0 else d=2) := by
  dsimp only
  have p := Nat.two_pow_pos k
  have q := Nat.two_pow_pos (wait k s)
  have c := Nat.mul_pos q (show 0<V by (clear * - small; omega))
  have w := waited k s
  have sx : remainder k s ≤ s := by
    calc remainder k s ≤ 2^(wait k s)*remainder k s := Nat.le_mul_of_pos_left _ q
         _ = s := w
  have hV := Nat.le_mul_of_pos_left V p
  have hvq := Nat.le_mul_of_pos_left V q
  have h := right_product k B s ready odd
  dsimp only at h
  rw [pow_add] at h ⊢
  exact digit17 p q c (by ring) low high (by simpa [letters_length] using mask_lt (letters k ⟨s,B⟩))
    (by (clear * - small w sx hvq; omega)) (by (clear * - small w hV; omega)) h

theorem left_digit17 (k B s V : Nat) (ready : guard k s ≤ B) (odd : s%2=1)
    (small : s<V) (low : 2^k*V≤B+s) (high : B+s<2*(2^k*V)) :
    let out := step^[k] ⟨B,s⟩
    (out.u+out.v)/V=1 ∨ (out.u+out.v)/V=2 := by
  dsimp only
  obtain ⟨v,prod⟩ := left_product k B s ready odd
  have mb : mask (letters k ⟨B,s⟩)<2^k := by simpa [letters_length] using mask_lt (letters k ⟨B,s⟩)
  have maskCost := Nat.mul_le_mul_right s (show mask (letters k ⟨B,s⟩)+1 ≤ 2^k by (clear * - mb; omega))
  have pos := Nat.two_pow_pos k
  have vpos : 0<V := by (clear * - odd small v; omega)
  have cap := Nat.mul_lt_mul_of_pos_left small pos
  rw [v]
  have lo : 1*V≤(step^[k] ⟨B,s⟩).u+s := by
    by_contra! h
    have hh := Nat.mul_lt_mul_of_pos_left h pos
    nlinarith only [hh,prod,low,maskCost]
  have hi : (step^[k] ⟨B,s⟩).u+s<3*V := by
    by_contra! h
    have hh := Nat.mul_le_mul_left (2^k) h
    nlinarith only [hh,prod,high,cap,Nat.zero_le (mask (letters k ⟨B,s⟩)*s),Nat.zero_le s]
  have := (Nat.le_div_iff_mul_le vpos).mpr lo
  have := (Nat.div_lt_iff_lt_mul vpos).mpr hi
  (rename_i om_r0; clear * - om_r0 this; omega)



theorem right_digit (k B s V : Nat) (ready : guard k s ≤ B) (odd : B%2=1)
    (small : s<V) (low : 2*(2^k*V)≤B+s) (high : B+s<3*(2^k*V)) :
    let z : SkywalkNat.State := ⟨s,B⟩
    let o := step^[k] z
    let t := wait k s
    let d := (o.u+o.v)/(2^t*V)
    (d=1 ∨ d=2 ∨ d=3) ∧ (d≠2 → if 2^k<mask (letters k z)+2^(t+t) then d=1 else d=3) := by
  dsimp only
  have p := Nat.two_pow_pos k
  have q := Nat.two_pow_pos (wait k s)
  have c := Nat.mul_pos q (show 0<V by omega)
  have w := waited k s
  have sx : remainder k s ≤ s := by
    calc remainder k s ≤ 2^(wait k s)*remainder k s := Nat.le_mul_of_pos_left _ q
         _ = s := w
  have hV := Nat.le_mul_of_pos_left V p
  have hvq := Nat.le_mul_of_pos_left V q
  have h := right_product k B s ready odd
  dsimp only at h
  rw [pow_add] at h ⊢
  exact digit p q c (by ring) low high (by simpa [letters_length] using mask_lt (letters k ⟨s,B⟩))
    (by omega) (by omega) h

theorem left_digit (k B s V : Nat) (ready : guard k s ≤ B) (odd : s%2=1)
    (small : s<V) (low : 2*(2^k*V)≤B+s) (high : B+s<3*(2^k*V)) :
    let out := step^[k] ⟨B,s⟩
    (out.u+out.v)/V=2 ∨ (out.u+out.v)/V=3 := by
  dsimp only
  obtain ⟨v,prod⟩ := left_product k B s ready odd
  have mb : mask (letters k ⟨B,s⟩)<2^k := by simpa [letters_length] using mask_lt (letters k ⟨B,s⟩)
  have maskCost := Nat.mul_le_mul_right s (show mask (letters k ⟨B,s⟩)+1 ≤ 2^k by omega)
  have pos := Nat.two_pow_pos k
  have vpos : 0<V := by omega
  have cap := Nat.mul_lt_mul_of_pos_left small pos
  rw [v]
  have lo : 2*V≤(step^[k] ⟨B,s⟩).u+s := by
    by_contra! h
    have hh := Nat.mul_lt_mul_of_pos_left h pos
    nlinarith only [hh,prod,low,maskCost]
  have hi : (step^[k] ⟨B,s⟩).u+s<4*V := by
    by_contra! h
    have hh := Nat.mul_le_mul_left (2^k) h
    nlinarith only [hh,prod,high,cap,Nat.zero_le (mask (letters k ⟨B,s⟩)*s),Nat.zero_le s]
  have := (Nat.le_div_iff_mul_le vpos).mpr lo
  have := (Nat.div_lt_iff_lt_mul vpos).mpr hi
  omega

end ECDSAAdd.Entrant.IntegerHigh

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave255Join
open HighBankJoin Partial
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000

end ECDSAAdd.Entrant.StairPacket.Leave255Join

end

section

namespace ECDSAAdd.Entrant.StairPacket

/-- In floor((M+j)/U), the one-bit carry can be read directly from the two
most significant *retained* low bits when 0≤j≤U/2. The integer host never
needs a comparison across the full low registers. -/
theorem half_limb_borrow (half M j : Nat) (pos : 0 < half) (gap : j ≤ half) :
    let U := 2*half
    let X := M+j
    X/U = M/U + (if half≤M%U ∧ X%U<half then 1 else 0) := by
  dsimp only
  let U:=2*half
  have up:0<U:=by dsimp [U];(clear * - pos; omega)
  have rm:M%U<U:=Nat.mod_lt _ up
  have eqn:=Nat.mod_add_div M U
  have decomp : M+j=(M%U+j)+U*(M/U) := by (clear * - eqn; omega)
  change (M+j)/U=M/U+(if half≤M%U ∧ (M+j)%U<half then 1 else 0)
  rw [decomp,Nat.add_mul_div_left _ _ up]
  rw [Nat.add_mul_mod_self_left]
  by_cases low:M%U+j<U
  · rw [Nat.mod_eq_of_lt low,Nat.div_eq_of_lt low]
    have impossible : ¬(half≤M%U ∧ M%U+j<half) := by omega
    simp [impossible]
  · have base : M%U+j= (M%U+j-U)+U*1 := by omega
    have high : M%U+j-U < U := by dsimp [U] at *;omega
    have sign : half≤M%U ∧ M%U+j-U<half := by dsimp [U] at *;omega
    conv_lhs => rw [base,Nat.add_mul_div_left _ _ up,Nat.div_eq_of_lt high]
    conv_rhs => rw [base,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt high]
    simp only [if_pos sign,Nat.zero_add]
    (clear * -; omega)

/-- The second signed rail has magnitude M=u−e, with e its sign bit. The
positive rail always holds u+v. A short u contributes no upper digit at all. -/
theorem companion_upper (half u v e : Nat) (hp:0<half) (en:e≤1) (eu:e≤u)
    (bound:min u v<half) :
    let M:=u-e
    let X:=u+v
    let U:=2*half
    let borrow:Nat:=if half≤M%U ∧ X%U<half then 1 else 0
    if half≤M then X/U=M/U+borrow else M/U=0 := by
  dsimp only
  split
  · rename_i h
    have hv:v<half:=by omega
    have eqn : u+v=(u-e)+(v+e) := by omega
    rw [eqn]
    exact half_limb_borrow _ _ _ hp (by (clear * - en hv eqn; linarith))
  · apply Nat.div_eq_of_lt
    (rename_i om_r0; clear * - hp om_r0; omega)


end ECDSAAdd.Entrant.StairPacket

end

section

namespace ECDSAAdd.Entrant.IntegerPacket
open Arithmetic

def cell (p : Shape) (j : Nat) (s : BasisState) : Bool × Bool :=
  (s (ports p j).a0,s (ports p j).history)

def readCells (p : Shape) (j : Nat) : Nat → BasisState → List (Bool × Bool)
  | 0,_ => []
  | n+1,s => cell p j s :: readCells p (j+1) n s

private theorem older {p : Shape} {d i : Nat} (hd : d < i) (hi : i < p.length) :
    (ports p d).history∉(ports p i).wires ∧
      ((ports p d).a0=(ports p i).previous ∨ (ports p d).a0∉(ports p i).wires) := by
  have a:=p.extent
  have b:=p.rangeEnd
  have c:=p.midBound
  simp only [ports,SkywalkIntegerLayout.wires,SkywalkIntegerLayout.ah,
    SkywalkIntegerLayout.bh,List.mem_append,List.mem_cons,List.mem_range'_1,List.not_mem_nil,or_false]
  constructor
  · intro bad
    repeat' first | cases_type And | cases_type Or
    all_goals try simp only [Wire] at *
    all_goals omega
  · by_cases last : d+1=i
    · left
      subst i
      change p.start+d+16=p.start+(d+1)+16-1
      omega
    · right; intro bad
      repeat' first | cases_type And | cases_type Or
      all_goals try simp only [Wire] at *
      all_goals omega

attribute [local irreducible] run skywalkIntegerTick skywalkIntegerUntick signedRegValue regValue

private theorem single_record (p : Shape) {i : Nat} (hi : i < p.length) (z : SkywalkRails.State)
    (odd : (z.a+z.b)%2=1) (s : State) (m : List Bool) (h : ready p i z s.basis) :
    cell p i (run (skywalkIntegerTick (ports p i)) m s).basis=SkywalkTrace.code z ∧
    ∀ d < i, cell p d (run (skywalkIntegerTick (ports p i)) m s).basis=cell p d s.basis := by
  obtain ⟨ha,hb,hg,hc,clean⟩:=h
  obtain ⟨he,hh⟩:=clean i (Nat.le_refl _) hi
  obtain ⟨_,_,_,g,sw,prev,_⟩:=executed p ⟨i,hi⟩ _ _ _ odd s m ⟨ha,hb,hg,he,hh,hc⟩
  constructor
  · exact Prod.ext g sw
  · intro d hd
    obtain ⟨away,either⟩:=older hd hi
    have sup:=(skywalkIntegerTick_wires_subset (ports p i) (ok p ⟨i,hi⟩)).1
    apply Prod.ext
    · rcases either with eq|ne
      · change (run _ _ _).basis _=s.basis _
        rw [eq,prev,hg]
      · exact run_preserves_outside _ m s _ (fun h=>ne (List.mem_toFinset.mp (sup h)))
    · exact run_preserves_outside _ m s _ (fun h=>away (List.mem_toFinset.mp (sup h)))

theorem records (p : Shape) (i n : Nat) (bound : i+n≤p.length) (z : SkywalkRails.State)
    (odd : (z.a+z.b)%2=1) (s : State) (m : List Bool) (h : ready p i z s.basis) :
    readCells p i n (run (seq p i n) m s).basis=SkywalkTrace.trace n z ∧
      ∀ d < i,cell p d (run (seq p i n) m s).basis=cell p d s.basis := by
  induction n generalizing i z s m with
  | zero => simp [seq,readCells,run,SkywalkTrace.trace]
  | succ n ih =>
    let L:=ports p i
    let preTape:=m.take (measurementCount (skywalkIntegerTick L))
    let t:=run (skywalkIntegerTick L) preTape s
    have hi:i < p.length:=by (clear * - bound; omega)
    have pre:ready p (i+1) (SkywalkTrace.next z) t.basis:=(one p hi z odd s preTape h).2
    have next:=ih (i+1) (by (clear * - bound; omega)) (SkywalkTrace.next z) (nextOdd z odd) t
      (m.drop (measurementCount (skywalkIntegerTick L))) pre
    obtain ⟨now,old⟩:=single_record p hi z odd s preTape h
    simp only [seq,run_append,readCells,SkywalkTrace.trace]
    exact ⟨congr (congrArg List.cons ((next.2 i (by (clear * -; omega))).trans now)) next.1,
      fun d hd=>(next.2 d (by (clear * - hd; omega))).trans (old d hd)⟩


end ECDSAAdd.Entrant.IntegerPacket

end

section

namespace ECDSAAdd.Entrant.StairPacket
open Arithmetic

def start (j : Fin 26) := 45+15*(j:Nat)
def smallBits (j : Fin 26) := (513-start j)/2

def shape (j : Fin 26) : IntegerPacket.Shape where
  start := start j
  length := 15
  mid := smallBits j+17
  rangeEnd := by have h:=j.isLt; simp [start]; omega
  extent := by have h:=j.isLt; simp [start,smallBits]; omega
  midBound := by simp [smallBits,start]; omega

def forward (j : Fin 26) := IntegerPacket.seq (shape j) 0 15






def reverse (j : Fin 26) := IntegerPacket.back (shape j) 0 15

theorem canonical (j : Fin 26) (z : SkywalkRails.State) (odd : (z.a+z.b)%2=1) :
    Triple (IntegerPacket.ready (shape j) 0 z) (forward j)
      (IntegerPacket.ready (shape j) 15 (SkywalkTrace.next^[15] z)) :=
  IntegerPacket.semantic (shape j) 0 15 (by rfl) z odd

theorem bounds (j : Fin 26) :
    toffoliCount (forward j)=15*(2*(smallBits j+18)) ∧
    measurementCount (forward j)=15*(smallBits j+18) ∧
    toffoliCount (reverse j)=15*(2*(smallBits j+18)) ∧
    measurementCount (reverse j)=15*(smallBits j+18) :=
  IntegerPacket.metrics (shape j) 0 15 (by rfl)

end ECDSAAdd.Entrant.StairPacket

end

section

namespace ECDSAAdd.Entrant.StairPacket.Companion
open Arithmetic

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Companion.erase
def restore (A M C : List Wire) (long borrow : Wire) :=
  copyRegister (some long) A M ++ HighBankUnit.sub M C borrow

structure Geometry (A M C : List Wire) (long borrow : Wire) : Prop where
  limbs : A.length=M.length
  carries : C.length+1=M.length
  ripple : (borrow::(M++C)).Nodup
  copy : (A++M).Nodup
  flag : long∉M
  cin : borrow∉M
  scratch : ∀q∈C,q∉M

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Companion.clear
theorem write (A M C : List Wire) (long borrow : Wire) (L : Geometry A M C long borrow)
    (s : State) (m : List Bool) (clean : ∀q∈C,s.basis q=false) (zero:regValue M s.basis=0) :
    (run (restore A M C long borrow) m s).phase=s.phase ∧
    (∀q,q∉M → (run (restore A M C long borrow) m s).basis q=s.basis q) ∧
    regValue M (run (restore A M C long borrow) m s).basis=
      (copyValue (some long) s.basis (regValue A s.basis)+2^M.length-(s.basis borrow).toNat)%2^M.length := by
  let t:=run (copyRegister (some long) A M) m s
  have cp:=copyRegister_correct (some long) A M L.limbs L.copy
    (by intro c hc; have eq : long=c := by simpa using hc
        exact eq ▸ L.flag) s m
  have keep (q : Wire) (hq:q∉M):t.basis q=s.basis q:=cp.2.1 q hq
  have v:regValue M t.basis=copyValue (some long) s.basis (regValue A s.basis):=by
    simpa only [zero,Nat.zero_xor] using cp.2.2
  have sub:=HighBankUnit.sub_correct M C borrow L.ripple L.carries t
    (m.drop (measurementCount (copyRegister (some long) A M)))
    (fun q hq=>(keep q (L.scratch q hq)).trans (clean q hq))
  simp only [restore,run_append,run_take]
  refine ⟨sub.1.trans cp.1,fun q hq=>(sub.2.1 q hq).trans (keep q hq),?_⟩
  rw [sub.2.2,v,keep borrow L.cin]



end ECDSAAdd.Entrant.StairPacket.Companion

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave255Shift
open Partial HighBankLookup
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

end ECDSAAdd.Entrant.StairPacket.Leave255Shift

end

section

namespace ECDSAAdd.Entrant.StairPacket
open Arithmetic

def net (j : Fin 26) (a : Nat) := OB5.sig (start j+a)
def windowNet (j : Fin 26) := net j 14


def routed (j : Fin 26) (a : Nat) : Nat → Program
  | 0 => []
  | n+1 => renameProgram (net j a) (skywalkIntegerTick (IntegerPacket.ports (shape j) a)) ++
    routed j (a+1) n

def unrouted (j : Fin 26) (a : Nat) : Nat → Program
  | 0 => []
  | n+1 => unrouted j (a+1) n ++
    renameProgram (net j a) (skywalkIntegerUntick (IntegerPacket.ports (shape j) a))



end ECDSAAdd.Entrant.StairPacket

end


section

namespace ECDSAAdd.Entrant.StairPacket.Partial
open Arithmetic
set_option maxRecDepth 20000

open MappedCompressed StairArchiveGates
private def archiveLoad240Ports : List Wire := [246, 1274, 247, 1275, 248, 1276, 249, 1277, 250, 1278, 251, 1279, 252, 1280, 253, 1281, 254, 1282, 255, 1283, 1716, 1717, 1718, 1556, 1557, 1558, 1559, 1560, 1561, 1562, 1563, 1564, 1565, 1566, 1567, 1568, 1569, 1570, 1571, 1572, 1573, 1574, 1575, 1576, 1577, 1578, 1579, 1580, 1581, 1582, 1583, 1584, 1585, 1586, 1587, 1588, 1589, 1590, 1591, 1592, 1593, 1594, 1595, 1596, 1597, 1598, 1599, 1600, 1601, 1602, 1603, 1604, 1605, 1606, 1607, 1608, 1609, 1610, 1611, 1612, 1613, 1614, 1615, 1616, 1617, 1618, 1619, 1620, 1621, 1622, 1623, 1624, 1625, 1626, 1627, 1628, 1629, 1630, 1631, 1632, 1633, 1634, 1635, 1636, 1637, 1638, 1639, 1640, 1641, 1642, 1643, 1644, 1645, 1646, 1647, 1648, 1649, 1650, 1651, 1652, 1653, 1654, 1655, 1656, 1657, 1658, 1659, 1660, 1661, 1662, 1663, 1664, 1665, 1666, 1667, 1668, 1669, 1670, 1671, 1672, 1673, 1674, 1675, 1676, 1677, 1678, 1679, 1680, 1681, 1682, 1683, 1684, 1685, 1686, 1687]
def archiveLoad240 (d:Bool) := renameProgram (fun q=>archiveLoad240Ports.getD q 0)
  (if d then ReducedWindowArchives.load0 else ReducedWindowArchives.load1) ++ moveLoad240
private def archiveRestore240Ports : List Wire := [246, 1274, 247, 1275, 248, 249, 1277, 250, 251, 1279, 252, 1280, 253, 254, 1282, 255, 1556, 1557, 1558, 1559, 1560, 1561, 1562, 1563, 1564, 1565, 1566, 1567, 1568, 1569, 1570, 1571, 1572, 1573, 1574, 1575, 1576, 1577, 1578, 1579, 1580, 1581, 1582, 1583, 1584, 1585, 1586, 1587, 1588, 1589, 1590, 1591, 1592, 1593, 1594, 1595, 1596, 1597, 1598, 1599, 1600, 1601, 1602, 1603, 1604, 1605, 1606, 1607, 1608, 1609, 1610, 1611, 1612, 1613, 1614, 1615, 1616, 1617, 1618, 1619, 1620, 1621, 1622, 1623, 1624, 1625, 1626, 1627, 1628, 1629, 1630, 1631, 1632, 1633, 1634, 1635, 1636, 1637, 1638, 1639, 1640, 1641, 1642, 1643, 1644, 1645, 1646, 1647, 1648, 1649, 1650, 1651, 1652, 1653, 1654, 1655, 1656, 1657, 1658, 1659, 1660, 1661, 1662, 1663, 1664, 1665, 1666, 1667, 1668, 1669, 1670, 1671, 1672, 1673, 1674, 1675, 1676, 1677, 1678, 1679, 1680, 1681, 1682, 1683, 1684, 1685, 1686, 1687, 1688, 1689]
def archiveRestore240 (d:Bool) := renameProgram (fun q=>archiveRestore240Ports.getD q 0)
  (if d then ReducedWindowArchives.restore0 else ReducedWindowArchives.restore1) ++ moveRestore240
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.archiveLoad255Ports
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.archiveLoad255
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.archiveRestore255Ports
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.archiveRestore255
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.archiveRestore270Ports
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.archiveRestore270
end ECDSAAdd.Entrant.StairPacket.Partial

end

section

namespace ECDSAAdd.Entrant.StairPacket
open Arithmetic IntegerPacket

def mappedBasis (j:Fin 26) (b:BasisState) : BasisState := fun q=>b (windowNet j q)
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.onRails
theorem netInjective (j:Fin 26) : Function.Injective (windowNet j) := by
  apply OB5.sig_injective
  have h:=j.isLt
  simp [start]
  omega

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.pull_routed
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.route_frame
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.route_records
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.route_undo
end ECDSAAdd.Entrant.StairPacket

end

section

namespace ECDSAAdd.Entrant.StairPacket.PartialCosts
open Arithmetic MappedCompressed Partial StairArchiveGates
set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

end ECDSAAdd.Entrant.StairPacket.PartialCosts

end

section

namespace ECDSAAdd.Entrant.StairPacket.PartialCosts
open Arithmetic MappedCompressed Partial StairArchiveGates
set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

theorem part9 : toffoliCount (archiveLoad240 false) = 35 ∧ measurementCount (archiveLoad240 false) = 42 := by
  have mv : toffoliCount moveLoad240 = 0 ∧ measurementCount moveLoad240 = 0 := by decide
  simpa (config := { implicitDefEqProofs := false }) only [archiveLoad240, toffoliCount_append, measurementCount_append,
    (renameProgram_counts _ _).1, (renameProgram_counts _ _).2, mv.1, mv.2, Nat.add_zero] using
    And.intro ReducedWindowArchives.load1_counts.2.1 ReducedWindowArchives.load1_counts.2.2.1

end ECDSAAdd.Entrant.StairPacket.PartialCosts

end

section

namespace ECDSAAdd.Entrant.StairPacket.PartialCosts
open Arithmetic MappedCompressed Partial StairArchiveGates
set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

end ECDSAAdd.Entrant.StairPacket.PartialCosts

end

section

namespace ECDSAAdd.Entrant.StairPacket.PartialCosts
open Arithmetic MappedCompressed Partial StairArchiveGates
set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

theorem part57 : toffoliCount (archiveRestore240 true) = 44 ∧ measurementCount (archiveRestore240 true) = 37 := by
  have mv : toffoliCount moveRestore240 = 0 ∧ measurementCount moveRestore240 = 0 := by decide
  simpa (config := { implicitDefEqProofs := false }) only [archiveRestore240, toffoliCount_append, measurementCount_append,
    (renameProgram_counts _ _).1, (renameProgram_counts _ _).2, mv.1, mv.2, Nat.add_zero] using
    And.intro ReducedWindowArchives.restore0_counts.2.1 ReducedWindowArchives.restore0_counts.2.2.1

end ECDSAAdd.Entrant.StairPacket.PartialCosts

end

section

namespace ECDSAAdd.Entrant.StairPacket.PartialCosts
open Arithmetic MappedCompressed Partial StairArchiveGates
set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

end ECDSAAdd.Entrant.StairPacket.PartialCosts

end

section

namespace ECDSAAdd.Entrant.StairPacket.PartialCosts
open Arithmetic MappedCompressed Partial StairArchiveGates
set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

end ECDSAAdd.Entrant.StairPacket.PartialCosts

end

section

namespace ECDSAAdd.Entrant.StairPacket.PartialCosts
open Arithmetic MappedCompressed Partial StairArchiveGates
set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

end ECDSAAdd.Entrant.StairPacket.PartialCosts

end

section

namespace ECDSAAdd.Entrant.StairPacket.PartialCosts
open Arithmetic MappedCompressed Partial StairArchiveGates
set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

theorem part25 : toffoliCount (archiveLoad240 true) = 36 ∧ measurementCount (archiveLoad240 true) = 43 := by
  have mv : toffoliCount moveLoad240 = 0 ∧ measurementCount moveLoad240 = 0 := by decide
  simpa (config := { implicitDefEqProofs := false }) only [archiveLoad240, toffoliCount_append, measurementCount_append,
    (renameProgram_counts _ _).1, (renameProgram_counts _ _).2, mv.1, mv.2, Nat.add_zero] using
    And.intro ReducedWindowArchives.load0_counts.2.1 ReducedWindowArchives.load0_counts.2.2.1

end ECDSAAdd.Entrant.StairPacket.PartialCosts

end

section

namespace ECDSAAdd.Entrant.StairPacket.PartialCosts
open Arithmetic MappedCompressed Partial StairArchiveGates
set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

end ECDSAAdd.Entrant.StairPacket.PartialCosts

end

section

namespace ECDSAAdd.Entrant.StairPacket.PartialCosts
open Arithmetic MappedCompressed Partial StairArchiveGates
set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

end ECDSAAdd.Entrant.StairPacket.PartialCosts

end

section

namespace ECDSAAdd.Entrant.StairPacket.PartialCosts
open Arithmetic MappedCompressed Partial StairArchiveGates
set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

theorem part43 : toffoliCount (archiveRestore240 false) = 44 ∧ measurementCount (archiveRestore240 false) = 37 := by
  have mv : toffoliCount moveRestore240 = 0 ∧ measurementCount moveRestore240 = 0 := by decide
  simpa (config := { implicitDefEqProofs := false }) only [archiveRestore240, toffoliCount_append, measurementCount_append,
    (renameProgram_counts _ _).1, (renameProgram_counts _ _).2, mv.1, mv.2, Nat.add_zero] using
    And.intro ReducedWindowArchives.restore1_counts.2.1 ReducedWindowArchives.restore1_counts.2.2.1

end ECDSAAdd.Entrant.StairPacket.PartialCosts

end

section

namespace ECDSAAdd.Entrant.StairPacket.PartialCosts
open Arithmetic MappedCompressed Partial StairArchiveGates
set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

end ECDSAAdd.Entrant.StairPacket.PartialCosts

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave255Control
open Partial HighBankControl Leave255Shift
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

end ECDSAAdd.Entrant.StairPacket.Leave255Control

end

section

namespace ECDSAAdd.Entrant.StairPacket.WindowSlots
open Arithmetic MappedCompressed Baselines Challenge
set_option maxHeartbeats 900000
theorem tick (p : IntegerPacket.Shape) (i : Nat) :
    gateSlots (skywalkIntegerTick (IntegerPacket.ports p i)) ≤ 5000 ∧
    gateSlots (skywalkIntegerUntick (IntegerPacket.ports p i)) ≤ 5000 := by
  let L := IntegerPacket.ports p i
  obtain ⟨f,r⟩ := signedRecord_gateSlots_le L.ext L.bSign L.history L.half L.b L.carry
  have ah : L.ah.length=p.mid+1 := by simp [L,IntegerPacket.ports,SkywalkIntegerLayout.ah]
  have bh : L.bh.length=p.mid+1 := by simp [L,IntegerPacket.ports,SkywalkIntegerLayout.bh]
  have a : L.half.length=p.mid+2 := by simp [SkywalkIntegerLayout.half,ah]
  have b : L.b.length=p.mid+2 := by simp [SkywalkIntegerLayout.b,bh]
  have w := p.midBound
  change gateSlots (skywalkIntegerTick L) ≤ 5000 ∧ gateSlots (skywalkIntegerUntick L) ≤ 5000
  simp only [skywalkIntegerTick,skywalkIntegerUntick,skywalkRoute,skywalkSignedHalf,
    gateSlots_append,swapRegisters_gateSlots,gateSlots_cons,gateSlots_nil,instructionSlots,ah,bh,
    Nat.min_self]
  rw [a,b] at r
  rw [a] at f
  exact ⟨by (clear * - f ah bh a b w; linarith),by (clear * - r ah bh a b w; linarith)⟩

end ECDSAAdd.Entrant.StairPacket.WindowSlots

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave255Barrel
open Partial Leave255Control Leave255Shift HighBankBarrel HighBankControl

set_option maxRecDepth 50000
set_option maxHeartbeats 3000000
end ECDSAAdd.Entrant.StairPacket.Leave255Barrel

end

section

namespace ECDSAAdd.Entrant.StairPacket.PartialCosts
open Arithmetic MappedCompressed Partial StairArchiveGates
set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

end ECDSAAdd.Entrant.StairPacket.PartialCosts

end

section

namespace ECDSAAdd.Entrant.StairPacket.WindowSlots
open Arithmetic MappedCompressed Partial StairArchiveGates Baselines Challenge
set_option maxRecDepth 180000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

end ECDSAAdd.Entrant.StairPacket.WindowSlots

end

section

namespace ECDSAAdd.Entrant.StairPacket.WindowSlots
open Arithmetic MappedCompressed Partial StairArchiveGates Baselines Challenge
set_option maxRecDepth 180000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

theorem part9 : gateSlots (archiveLoad240 false) ≤ 3833 := by
  have move : gateSlots moveLoad240 = 33 := by decide +kernel
  simp only [archiveLoad240,gateSlots_append,rename_gateSlots,Bool.false_eq_true,if_true,if_false,ReducedWindowArchives.load1_counts.2.2.2,move]
  decide
end ECDSAAdd.Entrant.StairPacket.WindowSlots

end

section

namespace ECDSAAdd.Entrant.StairPacket.WindowSlots
open Arithmetic MappedCompressed Partial StairArchiveGates Baselines Challenge
set_option maxRecDepth 180000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

end ECDSAAdd.Entrant.StairPacket.WindowSlots

end

section

namespace ECDSAAdd.Entrant.StairPacket.WindowSlots
open Arithmetic MappedCompressed Partial StairArchiveGates Baselines Challenge
set_option maxRecDepth 180000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

end ECDSAAdd.Entrant.StairPacket.WindowSlots

end

section

namespace ECDSAAdd.Entrant.StairPacket.WindowSlots
open Arithmetic MappedCompressed Partial StairArchiveGates Baselines Challenge
set_option maxRecDepth 180000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

end ECDSAAdd.Entrant.StairPacket.WindowSlots

end

section

namespace ECDSAAdd.Entrant.StairPacket.WindowSlots
open Arithmetic MappedCompressed Partial StairArchiveGates Baselines Challenge
set_option maxRecDepth 180000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

theorem part25 : gateSlots (archiveLoad240 true) ≤ 4533 := by
  have move : gateSlots moveLoad240 = 33 := by decide +kernel
  simp only [archiveLoad240,gateSlots_append,rename_gateSlots,Bool.false_eq_true,if_true,if_false,ReducedWindowArchives.load0_counts.2.2.2,move]
  decide

end ECDSAAdd.Entrant.StairPacket.WindowSlots

end

section

namespace ECDSAAdd.Entrant.StairPacket.WindowSlots
open Arithmetic MappedCompressed Partial StairArchiveGates Baselines Challenge
set_option maxRecDepth 180000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

theorem part32 : gateSlots (W.ReverseCarry.compactReceiverTick base 270) ≤ 6001 := by
  have h := W.ReverseCarry.compactReceiverTick_slots base 270 (by decide) base_pool_nodup
  simp only [show ¬W.highTick 270 by unfold W.highTick; omega,if_false] at h
  have c := (W.compactTick_gateSlots_le base 270 (by decide)).2
  omega

end ECDSAAdd.Entrant.StairPacket.WindowSlots

end

section

namespace ECDSAAdd.Entrant.StairPacket.WindowSlots
open Arithmetic MappedCompressed Partial StairArchiveGates Baselines Challenge
set_option maxRecDepth 180000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

end ECDSAAdd.Entrant.StairPacket.WindowSlots

end

section

namespace ECDSAAdd.Entrant.StairPacket.WindowSlots
open Arithmetic MappedCompressed Partial StairArchiveGates Baselines Challenge
set_option maxRecDepth 180000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

theorem part43 : gateSlots (archiveRestore240 false) ≤ 3673 := by
  have move : gateSlots moveRestore240 = 54 := by decide +kernel
  simp only [archiveRestore240,gateSlots_append,rename_gateSlots,Bool.false_eq_true,if_true,if_false,ReducedWindowArchives.restore1_counts.2.2.2,move]
  decide

end ECDSAAdd.Entrant.StairPacket.WindowSlots

end

section

namespace ECDSAAdd.Entrant.StairPacket.WindowSlots
open Arithmetic MappedCompressed Partial StairArchiveGates Baselines Challenge
set_option maxRecDepth 180000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

end ECDSAAdd.Entrant.StairPacket.WindowSlots

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave255High
open Partial Arithmetic HighBankAdjust HighBankBarrel Leave255Barrel
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

end ECDSAAdd.Entrant.StairPacket.Leave255High

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave255Word
open Partial Leave255Join Leave255Barrel HighBankJoin HighBankReassemble

set_option maxRecDepth 50000
set_option maxHeartbeats 3000000
end ECDSAAdd.Entrant.StairPacket.Leave255Word

end
end
-- ==== w4: GateMirror core and lemma blocks, moved verbatim from Window (record lines 8320..12146) ====
section

namespace ECDSAAdd.Entrant.StairPacket.GateMirror
open Arithmetic
inductive Gate where
  | x (t:Wire)
  | cx (a t:Wire)
  | ccx (a b t:Wire)
  | make (a b t:Wire)
  | pop (a b t:Wire)
  deriving DecidableEq

def erase (a b t:Wire):Instr := .measureX t [] [.CZ a b]
def front : Gate→Instr
  | .x t=>.X t
  | .cx a t=>.CX a t
  | .ccx a b t | .make a b t=>.CCX a b t
  | .pop a b t=>erase a b t
def back : Gate→Instr
  | .x t=>.X t
  | .cx a t=>.CX a t
  | .ccx a b t | .pop a b t=>.CCX a b t
  | .make a b t=>erase a b t
def proper : Gate→Bool
  | .x _=>true
  | .cx a t=>decide (a≠t)
  | .ccx a b t | .make a b t | .pop a b t=>decide (a≠t ∧ b≠t)
def ValueOK (s:State):Gate→Prop
  | .pop a b t=>s.basis t=(s.basis a && s.basis b)
  | _=>True
def Fresh (s:State):Gate→Prop
  | .make _ _ t=>s.basis t=false
  | _=>True
def forward (ops:List Gate):Program:=ops.map front
def inverse (ops:List Gate):Program:=(ops.map back).reverse
def transition (g:Gate) (s:State):State:=run [front g] [] s
def Prepared (s:State):List Gate→Prop
  | []=>True
  | g::gs=>ValueOK s g ∧ Prepared (transition g s) gs
theorem no_phase (ops:List Gate) (s:State):(run (forward ops) [] s).phase=s.phase:=by
  induction ops generalizing s with
  | nil=>rfl
  | cons g gs ih=>
    change (run ([front g]++forward gs) [] s).phase=_
    rw [run_append,run_take,List.drop_nil,ih]
    cases g <;> first | rfl | simp [front,erase,run,measureAndCorrect,ECDSAAdd.correct]
theorem head_default (g:Gate) (s:State) (correct:ValueOK s g) (phys:proper g=true) (m:List Bool):
    run [front g] m s=transition g s:=by
  cases g with
  | x|cx|ccx|make=>rfl
  | pop a b t=>
    have dist : a≠t ∧ b≠t := of_decide_eq_true phys
    change s.basis t=(s.basis a && s.basis b) at correct
    cases m with
    | nil=>rfl
    | cons v xs=>
      cases v
      · rfl
      · simp [front,erase,transition,run,measureAndCorrect,correct,ECDSAAdd.correct,writeBit,dist.1,dist.2]
theorem all_prepared (ops:List Gate) (s:State) (phys:∀g∈ops,proper g=true)
    (quiet:∀m,(run (forward ops) m s).phase=s.phase):Prepared s ops:=by
  induction ops generalizing s with
  | nil=>trivial
  | cons g gs ih=>
    have hp:=phys g (by simp)
    have root : ∀m,(run (forward gs) (m.drop (measurementCount [front g])) (run [front g] m s)).phase=s.phase:=by
      intro m
      have eq:=quiet m
      change (run ([front g]++forward gs) m s).phase=_ at eq
      rwa [run_append,run_take] at eq
    have val:ValueOK s g:=by
      cases g with
      | x|cx|ccx|make=>trivial
      | pop a b t=>
        have rel:=root [true]
        change (run (forward gs) [] _).phase=_ at rel
        rw [no_phase] at rel
        have dist : a≠t ∧ b≠t := of_decide_eq_true hp
        change s.basis t=(s.basis a && s.basis b)
        simp [front,erase,run,measureAndCorrect,ECDSAAdd.correct,writeBit,dist.1,dist.2] at rel
        revert rel;cases s.phase <;> cases s.basis t <;> cases s.basis a <;> cases s.basis b <;> decide
    refine ⟨val,ih _ (fun k h=>phys k (by simp [h])) ?_⟩
    intro m
    let tape:=(List.replicate (measurementCount [front g]) false)++m
    have drop:tape.drop (measurementCount [front g])=m:=by simp [tape]
    have rel:=root tape
    rw [drop,head_default g s val hp] at rel
    have base:(transition g s).phase=s.phase:=by cases g <;> first | rfl | simp [front,transition,erase,run,measureAndCorrect,ECDSAAdd.correct]
    exact rel.trans base.symm

end ECDSAAdd.Entrant.StairPacket.GateMirror

end

section

namespace ECDSAAdd.Entrant.StairPacket.GateMirror
open Arithmetic
private theorem reset (f:BasisState) (t:Wire) (b:Bool) :
    writeBit (writeBit f t b) t (f t)=f:=by
  funext q
  by_cases e:q=t <;> simp [writeBit,e]
private theorem restore (s:State) (t:Wire) (b:Bool) :
    (⟨s.phase,writeBit (writeBit s.basis t b) t (s.basis t)⟩:State)=s:=by rw [reset]
theorem undo (g:Gate) (s:State) (hp:proper g=true) (hv:ValueOK s g) (hf:Fresh s g) (m:List Bool):
    run [back g] m (transition g s)=s:=by
  cases g with
  | x t=>
    simp [transition,front,back,run,writeBit]
  | cx a t=>
    have ha:a≠t:=of_decide_eq_true hp
    simp [transition,front,back,run,writeBit,ha]
  | ccx a b t=>
    obtain ⟨ha,hb⟩ : a≠t ∧ b≠t :=of_decide_eq_true hp
    simp [transition,front,back,run,writeBit,ha,hb]
  | pop a b t=>
    obtain ⟨ha,hb⟩ : a≠t ∧ b≠t :=of_decide_eq_true hp
    change s.basis t=(s.basis a && s.basis b) at hv
    simpa [transition,front,back,erase,run,measureAndCorrect,ECDSAAdd.correct,writeBit,ha,hb,hv] using restore s t false
  | make a b t=>
    obtain ⟨ha,hb⟩ : a≠t ∧ b≠t :=of_decide_eq_true hp
    change s.basis t=false at hf
    have h:=restore s t (s.basis a && s.basis b)
    cases e:m.head?.getD false <;>
      simpa [transition,front,back,erase,run,measureAndCorrect,ECDSAAdd.correct,writeBit,ha,hb,hf,e] using h

def Ready (s:State):List Gate→Prop
  | []=>True
  | g::gs=>Fresh s g ∧ Ready (transition g s) gs

theorem invert (ops:List Gate) (s:State) (phys:∀g∈ops,proper g=true)
    (ok:Prepared s ops) (clean:Ready s ops) (m n:List Bool):
    run (inverse ops) n (run (forward ops) m s)=s:=by
  induction ops generalizing s m n with
  | nil=>rfl
  | cons g gs ih=>
    have hp:=phys g (by simp)
    change run ((back g::gs.map back).reverse) n (run ([front g]++forward gs) m s)=s
    rw [List.reverse_cons,run_append,run_append,run_take,run_take]
    rw [head_default g s ok.1 hp]
    rw [show (gs.map back).reverse=inverse gs from rfl,
      ih _ (fun k h=>phys k (by simp [h])) ok.2 clean.2]
    exact undo g s hp ok.1 clean.1 _

end ECDSAAdd.Entrant.StairPacket.GateMirror

end

section

namespace ECDSAAdd.Entrant.StairPacket.GateMirror
def target:Gate→Wire
  | .x t | .cx _ t | .ccx _ _ t | .make _ _ t | .pop _ _ t=>t
def WritesZero:Gate→Bool
  | .pop ..=>true
  | _=>false
def NeedsZero:Gate→Bool
  | .make ..=>true
  | _=>false
theorem ready_append (as bs:List Gate) (s:State) (ha:Ready s as)
    (hb:Ready (run (forward as) [] s) bs):Ready s (as++bs):=by
  induction as generalizing s with
  | nil=>exact hb
  | cons g gs ih=>
    refine ⟨ha.1,ih _ ha.2 ?_⟩
    change Ready (run ([front g]++forward gs) [] s) bs at hb
    rwa [run_append,run_take,List.drop_nil] at hb
end ECDSAAdd.Entrant.StairPacket.GateMirror

end

section

namespace ECDSAAdd.Entrant.StairPacket.GateMirror
def Masked (s:State) (mask:Nat):Prop:=∀q,mask.testBit q=true → s.basis q=false
def addBit (m q:Nat):Nat:=m ||| 2^q
def cutBit (m q:Nat):Nat:=if m.testBit q then m ^^^ 2^q else m
theorem add_bit (m t q:Nat):(addBit m t).testBit q=(decide (q=t) || m.testBit q):=by
  rw [addBit,Nat.testBit_or,Nat.testBit_two_pow]
  by_cases h:q=t
  · subst q;simp
  · simp [h,Ne.symm h]
theorem cut_bit (m t q:Nat):(cutBit m t).testBit q=(!decide (q=t) && m.testBit q):=by
  by_cases h:q=t
  · subst q
    cases b:m.testBit t <;> simp [cutBit,b,Nat.testBit_xor]
  · by_cases b:m.testBit t=true <;> simp [cutBit,b,h,Ne.symm h,Nat.testBit_xor]
def bitBefore (g:Gate) (m:Nat):Nat:=if NeedsZero g then addBit m (target g) else cutBit m (target g)
def bitSafe (g:Gate) (m:Nat):Bool:=proper g && (WritesZero g || !m.testBit (target g))
theorem bitStep (g:Gate) (ws:Nat) (s:State) (hg:bitSafe g ws=true)
    (h:Masked s (bitBefore g ws)):proper g=true ∧ Fresh s g ∧ Masked (transition g s) ws:=by
  have hh:=Bool.and_eq_true_iff.mp hg
  refine ⟨hh.1,?_,?_⟩
  · cases g <;> first | trivial | exact h _ (by simp [bitBefore,NeedsZero,target,add_bit])
  · intro q hq
    by_cases eq:q=target g
    · subst q
      have hz:WritesZero g=true:=by simpa [hq] using hh.2
      cases g <;> simp [WritesZero] at hz
      simp [transition,front,run,erase,measureAndCorrect,target,writeBit]
    · have hz:s.basis q=false:=by
        apply h
        cases hneeds:NeedsZero g <;> simp [bitBefore,hneeds,hq,eq,add_bit,cut_bit]
      cases g <;> simp [target] at eq <;>
        simp [transition,front,run,erase,measureAndCorrect,writeBit,eq,hz]
def bitCheck (gs:List Gate) (post:Nat):Option Nat:=
  match gs with
  | []=>some post
  | g::rest=>do
    let ws←bitCheck rest post
    if bitSafe g ws then some (bitBefore g ws) else none
theorem bit_sound (gs:List Gate) (s:State) (pre post:Nat)
    (hc:bitCheck gs post=some pre) (hi:Masked s pre):
    (∀g∈gs,proper g=true) ∧ Ready s gs ∧ Masked (run (forward gs) [] s) post:=by
  induction gs generalizing s pre with
  | nil=>
    simp [bitCheck] at hc
    exact ⟨by simp, trivial,hc ▸ hi⟩
  | cons g gs ih=>
    cases hx:bitCheck gs post with
    | none=>simp [bitCheck,hx] at hc
    | some ws=>
      by_cases hv:bitSafe g ws=true
      · simp [bitCheck,hx,hv] at hc
        subst pre
        obtain ⟨hp,hf,hz⟩:=bitStep g ws s hv hi
        obtain ⟨hps,hr,hend⟩:=ih (transition g s) ws hx hz
        refine ⟨fun k hk=>?_,⟨hf,hr⟩,?_⟩
        · rcases List.mem_cons.mp hk with rfl|hh
          · exact hp
          · exact hps k hh
        · change Masked (run ([front g]++forward gs) [] s) post
          rwa [run_append,run_take,List.drop_nil]
      · simp [bitCheck,hx,hv] at hc

def interval (lo width:Nat):Nat:=(2^width-1) <<< lo
def maskSites (ws:List Wire):Nat:=ws.foldr (fun q m=>addBit m q) 0
theorem fwAppend (a b:List Gate):forward (a++b)=forward a ++ forward b:=List.map_append
end ECDSAAdd.Entrant.StairPacket.GateMirror

end

-- ==== leave-move: c9cc6a76 R1 MoveChain (controlled-move bridge) and its GateMirror form, verbatim ====
section

namespace ECDSAAdd.Entrant.StairPacket.MoveChain

/-- (tag, cell). A hot tag moves its cell into the clean wire `c`. -/
abbrev Row := Wire × Wire

/-- Reference shape: one-hot mux into `c`. -/
def mux (c : Wire) (rs : List Row) : Program := rs.map (fun r => Instr.CCX r.1 r.2 c)
/-- Physical shape: one controlled swap (one Toffoli) per row. -/
def rows (c : Wire) : List Row → Program
  | [] => []
  | r :: rs => .CX r.2 c :: .CCX r.1 c r.2 :: .CX r.2 c :: rows c rs
/-- Reference digit pass: clear of row i followed by the kept gate i. -/
def weave (c : Wire) : List Row → Program → Program
  | r :: rs, k :: ks => .CCX r.1 c r.2 :: k :: weave c rs ks
  | _, _ => []

def clr (c : Wire) (r : Row) (s : State) : State :=
  ⟨s.phase, writeBit s.basis r.2 (s.basis r.2 ^^ (s.basis r.1 && s.basis c))⟩
def clrAll (c : Wire) (rs : List Row) (s : State) : State := rs.foldl (fun t r => clr c r t) s
def muxS (c : Wire) (r : Row) (s : State) : State :=
  ⟨s.phase, writeBit s.basis c (s.basis c ^^ (s.basis r.1 && s.basis r.2))⟩
def rowS (c : Wire) (r : Row) (s : State) : State :=
  run [.CX r.2 c, .CCX r.1 c r.2, .CX r.2 c] [] s

def corrFree (a : Wire) : List Correction → Bool
  | [] => true
  | .Z t :: cs => decide (t ≠ a) && corrFree a cs
  | .CZ x y :: cs => decide (x ≠ a) && (decide (y ≠ a) && corrFree a cs)
/-- A gate that commutes with the clear of row `r`: it never writes the tag or `c` and never reads the cell. -/
def quiet (c : Wire) (r : Row) : Instr → Bool
  | .X t => decide (t ≠ r.1) && decide (t ≠ c)
  | .CX a t => decide (t ≠ r.1) && (decide (t ≠ c) && decide (a ≠ r.2))
  | .CCX a b t => decide (t ≠ r.1) && (decide (t ≠ c) && (decide (a ≠ r.2) && decide (b ≠ r.2)))
  | .measureX t c0 c1 => decide (t ≠ r.1) && (decide (t ≠ c) && (decide (t ≠ r.2) && (corrFree r.2 c0 && corrFree r.2 c1)))
def woven (c : Wire) : List Row → Program → Bool
  | _ :: rs, k :: ks => rs.all (fun r => [k].all (quiet c r)) && woven c rs ks
  | [], [] => true
  | _, _ => false
/-- Tags, cells and `c` are pairwise different wires; tags are never cells. -/
def apart (c : Wire) (rs : List Row) : Bool :=
  rs.all (fun r => decide (r.1 ≠ c) && (decide (r.2 ≠ c) && (decide (r.1 ≠ r.2) && rs.all (fun r' => decide (r'.1 ≠ r.2)))))
def lone : List Row → Bool
  | [] => true
  | r :: rs => rs.all (fun r' => decide (r'.2 ≠ r.2)) && lone rs

theorem wb_same (b : BasisState) (w : Wire) (v : Bool) : writeBit b w v w = v := by simp [writeBit]
theorem wb_other (b : BasisState) (w q : Wire) (v : Bool) (h : q ≠ w) : writeBit b w v q = b q := by
  simp [writeBit, h]
theorem wb_keep (b : BasisState) (w : Wire) : writeBit b w (b w) = b := by
  funext q
  by_cases e : q = w
  · rw [e, wb_same]
  · rw [wb_other b w q _ e]

theorem rows_count (c : Wire) (rs : List Row) : measurementCount (rows c rs) = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => exact ih
theorem mux_count (c : Wire) (rs : List Row) : measurementCount (mux c rs) = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => exact ih
theorem weave_count (c : Wire) (rs : List Row) (ks : Program) (h : woven c rs ks = true) :
    measurementCount (weave c rs ks) = measurementCount ks := by
  induction rs generalizing ks with
  | nil =>
    cases ks with
    | nil => rfl
    | cons k ks => exact absurd h (by simp [woven])
  | cons r rs ih =>
    cases ks with
    | nil => exact absurd h (by simp [woven])
    | cons k ks =>
      have t : woven c rs ks = true := (Bool.and_eq_true_iff.mp h).2
      have e := ih ks t
      show measurementCount (k :: weave c rs ks) = measurementCount (k :: ks)
      cases k <;> simp only [measurementCount, e]

/-! Cold rows do nothing. -/
theorem clr_cold (c : Wire) (r : Row) (s : State) (off : s.basis r.1 = false) : clr c r s = s := by
  unfold clr
  rw [off, Bool.false_and, Bool.xor_false, wb_keep]
theorem muxS_cold (c : Wire) (r : Row) (s : State) (off : s.basis r.1 = false) : muxS c r s = s := by
  unfold muxS
  rw [off, Bool.false_and, Bool.xor_false, wb_keep]
theorem muxS_frame (c : Wire) (r : Row) (s : State) (q : Wire) (h : q ≠ c) : (muxS c r s).basis q = s.basis q :=
  wb_other _ _ _ _ h
theorem clr_frame (c : Wire) (r : Row) (s : State) (q : Wire) (h : q ≠ r.2) : (clr c r s).basis q = s.basis q :=
  wb_other _ _ _ _ h
theorem rowS_cold (c : Wire) (r : Row) (s : State) (off : s.basis r.1 = false) (tc : r.1 ≠ c) (ac : r.2 ≠ c) :
    rowS c r s = s := by
  have e1 : (writeBit s.basis c (s.basis c ^^ s.basis r.2)) r.1 = false := (wb_other _ _ _ _ tc).trans off
  have e2 : (writeBit s.basis c (s.basis c ^^ s.basis r.2)) r.2 = s.basis r.2 := wb_other _ _ _ _ ac
  show (⟨s.phase, writeBit (writeBit (writeBit s.basis c (s.basis c ^^ s.basis r.2)) r.2
      ((writeBit s.basis c (s.basis c ^^ s.basis r.2)) r.2 ^^
        ((writeBit s.basis c (s.basis c ^^ s.basis r.2)) r.1 && (writeBit s.basis c (s.basis c ^^ s.basis r.2)) c))) c
      ((writeBit (writeBit s.basis c (s.basis c ^^ s.basis r.2)) r.2
      ((writeBit s.basis c (s.basis c ^^ s.basis r.2)) r.2 ^^
        ((writeBit s.basis c (s.basis c ^^ s.basis r.2)) r.1 && (writeBit s.basis c (s.basis c ^^ s.basis r.2)) c))) c ^^
       (writeBit (writeBit s.basis c (s.basis c ^^ s.basis r.2)) r.2
      ((writeBit s.basis c (s.basis c ^^ s.basis r.2)) r.2 ^^
        ((writeBit s.basis c (s.basis c ^^ s.basis r.2)) r.1 && (writeBit s.basis c (s.basis c ^^ s.basis r.2)) c))) r.2)⟩ : State) = s
  rw [e1, Bool.false_and, Bool.xor_false, wb_keep, wb_same, e2]
  apply congrArg (State.mk s.phase)
  funext q
  by_cases e : q = c
  · rw [e, wb_same]
    cases s.basis c <;> cases s.basis r.2 <;> rfl
  · rw [wb_other _ _ _ _ e, wb_other _ _ _ _ e]
/-- A hot row with `c` clean is the mux step followed by the clear. -/
theorem rowS_hot (c : Wire) (r : Row) (s : State) (on : s.basis r.1 = true) (clean : s.basis c = false)
    (tc : r.1 ≠ c) (ac : r.2 ≠ c) (_ta : r.1 ≠ r.2) : rowS c r s = clr c r (muxS c r s) := by
  have ca : c ≠ r.2 := fun e => ac e.symm
  apply congrArg (State.mk s.phase)
  funext q
  show writeBit (writeBit (writeBit s.basis c (s.basis c ^^ s.basis r.2)) r.2
      ((writeBit s.basis c (s.basis c ^^ s.basis r.2)) r.2 ^^
        ((writeBit s.basis c (s.basis c ^^ s.basis r.2)) r.1 && (writeBit s.basis c (s.basis c ^^ s.basis r.2)) c))) c
      ((writeBit (writeBit s.basis c (s.basis c ^^ s.basis r.2)) r.2
      ((writeBit s.basis c (s.basis c ^^ s.basis r.2)) r.2 ^^
        ((writeBit s.basis c (s.basis c ^^ s.basis r.2)) r.1 && (writeBit s.basis c (s.basis c ^^ s.basis r.2)) c))) c ^^
       (writeBit (writeBit s.basis c (s.basis c ^^ s.basis r.2)) r.2
      ((writeBit s.basis c (s.basis c ^^ s.basis r.2)) r.2 ^^
        ((writeBit s.basis c (s.basis c ^^ s.basis r.2)) r.1 && (writeBit s.basis c (s.basis c ^^ s.basis r.2)) c))) r.2) q =
    writeBit (writeBit s.basis c (s.basis c ^^ (s.basis r.1 && s.basis r.2))) r.2
      ((writeBit s.basis c (s.basis c ^^ (s.basis r.1 && s.basis r.2))) r.2 ^^
        ((writeBit s.basis c (s.basis c ^^ (s.basis r.1 && s.basis r.2))) r.1 &&
          (writeBit s.basis c (s.basis c ^^ (s.basis r.1 && s.basis r.2))) c)) q
  rw [wb_other _ c r.1 _ tc, wb_other _ c r.1 _ tc, wb_other _ c r.2 _ ac, wb_other _ c r.2 _ ac,
    wb_same, wb_same, wb_same, wb_other _ r.2 c _ ca, wb_same, on, clean]
  by_cases e : q = c
  · rw [e, wb_same, wb_other _ r.2 c _ ca, wb_same]
    cases s.basis r.2 <;> rfl
  · rw [wb_other _ c q _ e]
    by_cases e2 : q = r.2
    · rw [e2, wb_same, wb_same]
      cases s.basis r.2 <;> rfl
    · rw [wb_other _ r.2 q _ e2, wb_other _ r.2 q _ e2, wb_other _ c q _ e, wb_other _ c q _ e]

theorem rows_cold (c : Wire) (rs : List Row) (m : List Bool) (s : State)
    (off : ∀ r ∈ rs, s.basis r.1 = false ∧ r.1 ≠ c ∧ r.2 ≠ c) : run (rows c rs) m s = s := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have h := off r (List.mem_cons_self ..)
    show run (rows c rs) m (rowS c r s) = s
    rw [rowS_cold c r s h.1 h.2.1 h.2.2]
    exact ih (fun x hx => off x (List.mem_cons_of_mem _ hx))
theorem mux_cold (c : Wire) (rs : List Row) (m : List Bool) (s : State)
    (off : ∀ r ∈ rs, s.basis r.1 = false) : run (mux c rs) m s = s := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    show run (mux c rs) m (muxS c r s) = s
    rw [muxS_cold c r s (off r (List.mem_cons_self ..))]
    exact ih (fun x hx => off x (List.mem_cons_of_mem _ hx))
theorem clrAll_cold (c : Wire) (rs : List Row) (s : State)
    (off : ∀ r ∈ rs, s.basis r.1 = false) : clrAll c rs s = s := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    show clrAll c rs (clr c r s) = s
    rw [clr_cold c r s (off r (List.mem_cons_self ..))]
    exact ih (fun x hx => off x (List.mem_cons_of_mem _ hx))
theorem mux_frame (c : Wire) (rs : List Row) (m : List Bool) (s : State) (q : Wire) (h : q ≠ c) :
    (run (mux c rs) m s).basis q = s.basis q := by
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih => exact (ih (muxS c r s)).trans (muxS_frame c r s q h)

/-- The move lemma: with `c` clean and every hot tag pointing at the same cell, the swap rows equal the mux
followed by all clears. -/
theorem move (c : Wire) (rs : List Row) (m : List Bool) (s : State) (a0 : Wire)
    (sep : ∀ r ∈ rs, r.1 ≠ c ∧ r.2 ≠ c ∧ r.1 ≠ r.2) (cross : ∀ r ∈ rs, ∀ r' ∈ rs, r'.1 ≠ r.2)
    (nd : lone rs = true) (clean : s.basis c = false)
    (sel : ∀ r ∈ rs, s.basis r.1 = true → r.2 = a0) :
    run (rows c rs) m s = clrAll c rs (run (mux c rs) m s) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have hr := sep r (List.mem_cons_self ..)
    have tailSep : ∀ x ∈ rs, x.1 ≠ c ∧ x.2 ≠ c ∧ x.1 ≠ x.2 := fun x hx => sep x (List.mem_cons_of_mem _ hx)
    have nd2 := Bool.and_eq_true_iff.mp nd
    show run (rows c rs) m (rowS c r s) = clrAll c rs (clr c r (run (mux c rs) m (muxS c r s)))
    cases on : s.basis r.1 with
    | false =>
      rw [rowS_cold c r s on hr.1 hr.2.1, muxS_cold c r s on,
        clr_cold c r _ ((mux_frame c rs m s r.1 hr.1).trans on)]
      exact ih tailSep (fun x hx y hy => cross x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))
        nd2.2 (fun x hx => sel x (List.mem_cons_of_mem _ hx))
    | true =>
      have here : r.2 = a0 := sel r (List.mem_cons_self ..) on
      have cold : ∀ x ∈ rs, s.basis x.1 = false := by
        intro x hx
        cases ox : s.basis x.1 with
        | false => rfl
        | true =>
          have there : x.2 = a0 := sel x (List.mem_cons_of_mem _ hx) ox
          exact absurd (there.trans here.symm) (of_decide_eq_true (List.all_eq_true.mp nd2.1 x hx))
      have coldMux : ∀ x ∈ rs, (muxS c r s).basis x.1 = false := fun x hx =>
        (muxS_frame c r s x.1 (tailSep x hx).1).trans (cold x hx)
      have coldEnd : ∀ x ∈ rs, (clr c r (muxS c r s)).basis x.1 = false := fun x hx =>
        (clr_frame c r _ x.1 (cross r (List.mem_cons_self ..) x (List.mem_cons_of_mem _ hx))).trans (coldMux x hx)
      rw [mux_cold c rs m _ coldMux, clrAll_cold c rs _ coldEnd, rowS_hot c r s on clean hr.1 hr.2.1 hr.2.2]
      exact rows_cold c rs m _ (fun x hx => ⟨coldEnd x hx, (tailSep x hx).1, (tailSep x hx).2.1⟩)

/-! Clears commute with every quiet gate, for every measurement record. -/
theorem corr_comm (c : Wire) (r : Row) (cs : List Correction) (h : corrFree r.2 cs = true) (s : State) :
    ECDSAAdd.correct cs (clr c r s) = clr c r (ECDSAAdd.correct cs s) := by
  induction cs generalizing s with
  | nil => rfl
  | cons x cs ih =>
    cases x with
    | Z t =>
      have hh := Bool.and_eq_true_iff.mp h
      have ta : t ≠ r.2 := of_decide_eq_true hh.1
      show ECDSAAdd.correct cs ⟨(clr c r s).phase ^^ (clr c r s).basis t, (clr c r s).basis⟩ =
        clr c r (ECDSAAdd.correct cs ⟨s.phase ^^ s.basis t, s.basis⟩)
      rw [← ih hh.2, clr_frame c r s t ta]
      rfl
    | CZ x y =>
      have hh := Bool.and_eq_true_iff.mp h
      have h2 := Bool.and_eq_true_iff.mp hh.2
      have xa : x ≠ r.2 := of_decide_eq_true hh.1
      have ya : y ≠ r.2 := of_decide_eq_true h2.1
      show ECDSAAdd.correct cs ⟨(clr c r s).phase ^^ ((clr c r s).basis x && (clr c r s).basis y), (clr c r s).basis⟩ =
        clr c r (ECDSAAdd.correct cs ⟨s.phase ^^ (s.basis x && s.basis y), s.basis⟩)
      rw [← ih h2.2, clr_frame c r s x xa, clr_frame c r s y ya]
      rfl

/-- Two xor-writes commute when neither value reads the other target. -/
theorem xor_comm (b : BasisState) (t u : Wire) (x y x' y' : Bool)
    (hx : x' = x) (hy : y' = y) :
    writeBit (writeBit b u (b u ^^ y)) t ((writeBit b u (b u ^^ y)) t ^^ x') =
      writeBit (writeBit b t (b t ^^ x)) u ((writeBit b t (b t ^^ x)) u ^^ y') := by
  subst hx; subst hy
  funext q
  by_cases e : q = t
  · by_cases f : q = u
    · have tu : t = u := e.symm.trans f
      subst tu
      rw [e, wb_same, wb_same, wb_same, wb_same]
      cases b t <;> cases x' <;> cases y' <;> rfl
    · have tu : t ≠ u := fun h => f (e.trans h)
      rw [e, wb_same, wb_other _ u t _ tu, wb_other _ u t _ tu, wb_same]
  · by_cases f : q = u
    · have ut : u ≠ t := fun h => e (f.trans h)
      rw [f, wb_other _ t u _ ut, wb_same, wb_same, wb_other _ t u _ ut]
    · rw [wb_other _ t q _ e, wb_other _ u q _ f, wb_other _ u q _ f, wb_other _ t q _ e]

theorem step_comm (c : Wire) (r : Row) (g : Instr) (h : quiet c r g = true) (m : List Bool) (s : State) :
    run [g] m (clr c r s) = clr c r (run [g] m s) := by
  cases g with
  | X t =>
    have hh := Bool.and_eq_true_iff.mp h
    have t1 : t ≠ r.1 := of_decide_eq_true hh.1
    have tc : t ≠ c := of_decide_eq_true hh.2
    apply congrArg (State.mk s.phase)
    show writeBit (writeBit s.basis r.2 (s.basis r.2 ^^ (s.basis r.1 && s.basis c))) t
        (!(writeBit s.basis r.2 (s.basis r.2 ^^ (s.basis r.1 && s.basis c))) t) =
      writeBit (writeBit s.basis t (!s.basis t)) r.2 ((writeBit s.basis t (!s.basis t)) r.2 ^^
        ((writeBit s.basis t (!s.basis t)) r.1 && (writeBit s.basis t (!s.basis t)) c))
    rw [wb_other _ t r.1 _ (fun e => t1 e.symm), wb_other _ t c _ (fun e => tc e.symm),
      ← Bool.xor_true, ← Bool.xor_true (s.basis t)]
    exact xor_comm s.basis t r.2 true _ true _ rfl rfl
  | CX a t =>
    have hh := Bool.and_eq_true_iff.mp h
    have h2 := Bool.and_eq_true_iff.mp hh.2
    have t1 : t ≠ r.1 := of_decide_eq_true hh.1
    have tc : t ≠ c := of_decide_eq_true h2.1
    have aa : a ≠ r.2 := of_decide_eq_true h2.2
    apply congrArg (State.mk s.phase)
    show writeBit (writeBit s.basis r.2 (s.basis r.2 ^^ (s.basis r.1 && s.basis c))) t
        ((writeBit s.basis r.2 (s.basis r.2 ^^ (s.basis r.1 && s.basis c))) t ^^
          (writeBit s.basis r.2 (s.basis r.2 ^^ (s.basis r.1 && s.basis c))) a) =
      writeBit (writeBit s.basis t (s.basis t ^^ s.basis a)) r.2 ((writeBit s.basis t (s.basis t ^^ s.basis a)) r.2 ^^
        ((writeBit s.basis t (s.basis t ^^ s.basis a)) r.1 && (writeBit s.basis t (s.basis t ^^ s.basis a)) c))
    rw [wb_other _ t r.1 _ (fun e => t1 e.symm), wb_other _ t c _ (fun e => tc e.symm), wb_other _ r.2 a _ aa]
    exact xor_comm s.basis t r.2 _ _ _ _ rfl rfl
  | CCX a b t =>
    have hh := Bool.and_eq_true_iff.mp h
    have h2 := Bool.and_eq_true_iff.mp hh.2
    have h3 := Bool.and_eq_true_iff.mp h2.2
    have t1 : t ≠ r.1 := of_decide_eq_true hh.1
    have tc : t ≠ c := of_decide_eq_true h2.1
    have aa : a ≠ r.2 := of_decide_eq_true h3.1
    have ba : b ≠ r.2 := of_decide_eq_true h3.2
    apply congrArg (State.mk s.phase)
    show writeBit (writeBit s.basis r.2 (s.basis r.2 ^^ (s.basis r.1 && s.basis c))) t
        ((writeBit s.basis r.2 (s.basis r.2 ^^ (s.basis r.1 && s.basis c))) t ^^
          ((writeBit s.basis r.2 (s.basis r.2 ^^ (s.basis r.1 && s.basis c))) a &&
            (writeBit s.basis r.2 (s.basis r.2 ^^ (s.basis r.1 && s.basis c))) b)) =
      writeBit (writeBit s.basis t (s.basis t ^^ (s.basis a && s.basis b))) r.2
        ((writeBit s.basis t (s.basis t ^^ (s.basis a && s.basis b))) r.2 ^^
        ((writeBit s.basis t (s.basis t ^^ (s.basis a && s.basis b))) r.1 &&
          (writeBit s.basis t (s.basis t ^^ (s.basis a && s.basis b))) c))
    rw [wb_other _ t r.1 _ (fun e => t1 e.symm), wb_other _ t c _ (fun e => tc e.symm), wb_other _ r.2 a _ aa,
      wb_other _ r.2 b _ ba]
    exact xor_comm s.basis t r.2 _ _ _ _ rfl rfl
  | measureX t c0 c1 =>
    have hh := Bool.and_eq_true_iff.mp h
    have h2 := Bool.and_eq_true_iff.mp hh.2
    have h3 := Bool.and_eq_true_iff.mp h2.2
    have h4 := Bool.and_eq_true_iff.mp h3.2
    have t1 : t ≠ r.1 := of_decide_eq_true hh.1
    have tc : t ≠ c := of_decide_eq_true h2.1
    have ta : t ≠ r.2 := of_decide_eq_true h3.1
    have free : corrFree r.2 (if m.headD false then c1 else c0) = true := by
      cases m.headD false
      · exact h4.1
      · exact h4.2
    show ECDSAAdd.correct (if m.headD false then c1 else c0)
        ⟨(clr c r s).phase ^^ (m.headD false && (clr c r s).basis t), writeBit (clr c r s).basis t false⟩ =
      clr c r (ECDSAAdd.correct (if m.headD false then c1 else c0)
        ⟨s.phase ^^ (m.headD false && s.basis t), writeBit s.basis t false⟩)
    rw [← corr_comm c r _ free, clr_frame c r s t ta]
    apply congrArg (ECDSAAdd.correct _)
    apply congrArg (State.mk _)
    show writeBit (writeBit s.basis r.2 (s.basis r.2 ^^ (s.basis r.1 && s.basis c))) t false =
      writeBit (writeBit s.basis t false) r.2 ((writeBit s.basis t false) r.2 ^^
        ((writeBit s.basis t false) r.1 && (writeBit s.basis t false) c))
    rw [wb_other _ t r.2 _ (fun e => ta e.symm), wb_other _ t r.1 _ (fun e => t1 e.symm),
      wb_other _ t c _ (fun e => tc e.symm)]
    funext q
    by_cases e : q = t
    · rw [e, wb_same, wb_other _ r.2 t _ ta, wb_same]
    · by_cases f : q = r.2
      · rw [wb_other _ t q _ e, f, wb_same, wb_same]
      · rw [wb_other _ t q _ e, wb_other _ r.2 q _ f, wb_other _ r.2 q _ f, wb_other _ t q _ e]

theorem comm (c : Wire) (r : Row) (P : Program) (h : P.all (quiet c r) = true) (m : List Bool) (s : State) :
    run P m (clr c r s) = clr c r (run P m s) := by
  induction P generalizing m s with
  | nil => rfl
  | cons g P ih =>
    have hh := Bool.and_eq_true_iff.mp (show (quiet c r g && P.all (quiet c r)) = true from h)
    have e (x : State) : run (g :: P) m x =
        run P (m.drop (measurementCount [g])) (run [g] (m.take (measurementCount [g])) x) := run_append [g] P m x
    rw [e, e, step_comm c r g hh.1, ih hh.2]
theorem commAll (c : Wire) (rs : List Row) (P : Program) (h : rs.all (fun r => P.all (quiet c r)) = true)
    (m : List Bool) (s : State) : run P m (clrAll c rs s) = clrAll c rs (run P m s) := by
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih =>
    have hh := Bool.and_eq_true_iff.mp (show (P.all (quiet c r) && rs.all (fun r => P.all (quiet c r))) = true from h)
    show run P m (clrAll c rs (clr c r s)) = clrAll c rs (clr c r (run P m s))
    rw [ih hh.2, comm c r P hh.1]

/-- The woven digit pass is the kept gates after all clears. -/
theorem weave_run (c : Wire) (rs : List Row) (ks : Program) (h : woven c rs ks = true) (m : List Bool) (s : State) :
    run (weave c rs ks) m s = run ks m (clrAll c rs s) := by
  induction rs generalizing ks m s with
  | nil =>
    cases ks with
    | nil => rfl
    | cons k ks => exact absurd h (by simp [woven])
  | cons r rs ih =>
    cases ks with
    | nil => exact absurd h (by simp [woven])
    | cons k ks =>
      have hh := Bool.and_eq_true_iff.mp (show (rs.all (fun x => [k].all (quiet c x)) && woven c rs ks) = true from h)
      have e (P : Program) (x : State) : run (k :: P) m x =
          run P (m.drop (measurementCount [k])) (run [k] (m.take (measurementCount [k])) x) := run_append [k] P m x
      show run (k :: weave c rs ks) m (clr c r s) = run (k :: ks) m (clrAll c rs (clr c r s))
      rw [e, e, ih ks hh.2, commAll c rs [k] hh.1]

theorem apart_sep (c : Wire) (rs : List Row) (geo : apart c rs = true) :
    ∀ r ∈ rs, r.1 ≠ c ∧ r.2 ≠ c ∧ r.1 ≠ r.2 := by
  intro r hr
  have a := Bool.and_eq_true_iff.mp (List.all_eq_true.mp geo r hr)
  have b := Bool.and_eq_true_iff.mp a.2
  have d := Bool.and_eq_true_iff.mp b.2
  exact ⟨of_decide_eq_true a.1, of_decide_eq_true b.1, of_decide_eq_true d.1⟩
theorem apart_cross (c : Wire) (rs : List Row) (geo : apart c rs = true) :
    ∀ r ∈ rs, ∀ r' ∈ rs, r'.1 ≠ r.2 := by
  intro r hr r' hr'
  have a := Bool.and_eq_true_iff.mp (List.all_eq_true.mp geo r hr)
  have b := Bool.and_eq_true_iff.mp a.2
  have d := Bool.and_eq_true_iff.mp b.2
  exact of_decide_eq_true (List.all_eq_true.mp d.2 r' hr')
/-- `move` with the wire geometry as one decidable check. -/
theorem moved (c : Wire) (rs : List Row) (m : List Bool) (s : State) (a0 : Wire)
    (geo : apart c rs = true) (nd : lone rs = true) (clean : s.basis c = false)
    (sel : ∀ r ∈ rs, s.basis r.1 = true → r.2 = a0) :
    run (rows c rs) m s = clrAll c rs (run (mux c rs) m s) :=
  move c rs m s a0 (apart_sep c rs geo) (apart_cross c rs geo) nd clean sel

/-- Bridge: the spliced program (rows at the mux, kept gates at the digit pass) runs exactly like the reference
(mux ... woven digit pass) from every state where `c` is clean and the hot tags select one cell before the mux. -/
theorem splice (c : Wire) (rs : List Row) (A B C ks : Program) (s : State) (m : List Bool) (a0 : Wire)
    (geo : apart c rs = true) (nd : lone rs = true)
    (still : rs.all (fun r => B.all (quiet c r)) = true) (wv : woven c rs ks = true)
    (clean : (run A m s).basis c = false)
    (sel : ∀ r ∈ rs, (run A m s).basis r.1 = true → r.2 = a0) :
    run (A ++ (rows c rs ++ (B ++ (ks ++ C)))) m s = run (A ++ (mux c rs ++ (B ++ (weave c rs ks ++ C)))) m s := by
  simp only [run_append, run_take, rows_count, mux_count, weave_count c rs ks wv, List.drop_zero]
  rw [moved c rs _ (run A m s) a0 geo nd clean sel, commAll c rs B still, weave_run c rs ks wv]
  rw [run_take]

end ECDSAAdd.Entrant.StairPacket.MoveChain

end

section

namespace ECDSAAdd.Entrant.StairPacket.GateMirror

/-- Gate form of `MoveChain.rows`. -/
def rowGates (c : Wire) : List MoveChain.Row → List Gate
  | [] => []
  | r :: rs => .cx r.2 c :: .ccx r.1 c r.2 :: .cx r.2 c :: rowGates c rs
/-- Gates that need no clean target. -/
def plainGate : Gate → Bool
  | .make _ _ _ => false
  | _ => true
/-- A gate whose step commutes with the clear of row `r` and whose freshness test does not read the cell. -/
def calmGate (c : Wire) (r : MoveChain.Row) (g : Gate) : Bool :=
  MoveChain.quiet c r (front g) && (plainGate g || decide (target g ≠ r.2))

theorem rowGates_forward (c : Wire) (rs : List MoveChain.Row) : forward (rowGates c rs) = MoveChain.rows c rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih => exact congrArg (fun p => Instr.CX r.2 c :: Instr.CCX r.1 c r.2 :: Instr.CX r.2 c :: p) ih
theorem ready_plain (gs : List Gate) (h : gs.all plainGate = true) (s : State) : Ready s gs := by
  induction gs generalizing s with
  | nil => trivial
  | cons g gs ih =>
    have hh := Bool.and_eq_true_iff.mp (show (plainGate g && gs.all plainGate) = true from h)
    refine ⟨?_, ih hh.2 _⟩
    cases g with
    | make a b t => exact absurd hh.1 (by simp [plainGate])
    | x t => trivial
    | cx a t => trivial
    | ccx a b t => trivial
    | pop a b t => trivial
theorem rowGates_plain (c : Wire) (rs : List MoveChain.Row) : (rowGates c rs).all plainGate = true := by
  induction rs with
  | nil => rfl
  | cons r rs ih => exact ih
theorem ready_split (as bs : List Gate) (s : State) (h : Ready s (as ++ bs)) :
    Ready s as ∧ Ready (run (forward as) [] s) bs := by
  induction as generalizing s with
  | nil => exact ⟨trivial, h⟩
  | cons g gs ih =>
    have h' : Fresh s g ∧ Ready (transition g s) (gs ++ bs) := h
    obtain ⟨a, b⟩ := ih (transition g s) h'.2
    refine ⟨⟨h'.1, a⟩, ?_⟩
    show Ready (run ([front g] ++ forward gs) [] s) bs
    rw [run_append, run_take, List.drop_nil]
    exact b
theorem ready_clr (c : Wire) (r : MoveChain.Row) (gs : List Gate) (h : gs.all (calmGate c r) = true)
    (s : State) (rd : Ready s gs) : Ready (MoveChain.clr c r s) gs := by
  induction gs generalizing s with
  | nil => trivial
  | cons g gs ih =>
    have hh := Bool.and_eq_true_iff.mp (show (calmGate c r g && gs.all (calmGate c r)) = true from h)
    have hg := Bool.and_eq_true_iff.mp (show (MoveChain.quiet c r (front g) && (plainGate g || decide (target g ≠ r.2))) = true from hh.1)
    have rd' : Fresh s g ∧ Ready (transition g s) gs := rd
    have step : transition g (MoveChain.clr c r s) = MoveChain.clr c r (transition g s) :=
      MoveChain.step_comm c r (front g) hg.1 [] s
    refine ⟨?_, ?_⟩
    · cases g with
      | make a b t =>
        have ne : t ≠ r.2 := of_decide_eq_true (show decide (t ≠ r.2) = true from hg.2)
        exact (MoveChain.clr_frame c r s t ne).trans rd'.1
      | x t => trivial
      | cx a t => trivial
      | ccx a b t => trivial
      | pop a b t => trivial
    · rw [step]
      exact ih hh.2 _ rd'.2
theorem ready_clrAll (c : Wire) (rs : List MoveChain.Row) (gs : List Gate)
    (h : rs.all (fun r => gs.all (calmGate c r)) = true) (s : State) (rd : Ready s gs) :
    Ready (MoveChain.clrAll c rs s) gs := by
  induction rs generalizing s with
  | nil => exact rd
  | cons r rs ih =>
    have hh := Bool.and_eq_true_iff.mp (show (gs.all (calmGate c r) && rs.all (fun r => gs.all (calmGate c r))) = true from h)
    exact ih hh.2 _ (ready_clr c r gs hh.1 s rd)

/-- Freshness of every `make` carries over from the reference gate list to the spliced one. -/
theorem ready_move (c : Wire) (rs : List MoveChain.Row) (A B C muxG digG keptG : List Gate) (s : State) (a0 : Wire)
    (hmux : forward muxG = MoveChain.mux c rs)
    (hdig : forward digG = MoveChain.weave c rs (forward keptG))
    (hk : keptG.all plainGate = true)
    (geo : MoveChain.apart c rs = true) (nd : MoveChain.lone rs = true)
    (still : rs.all (fun r => (forward B).all (MoveChain.quiet c r)) = true)
    (calmB : rs.all (fun r => B.all (calmGate c r)) = true)
    (wv : MoveChain.woven c rs (forward keptG) = true)
    (clean : (run (forward A) [] s).basis c = false)
    (sel : ∀ r ∈ rs, (run (forward A) [] s).basis r.1 = true → r.2 = a0)
    (rd : Ready s (A ++ (muxG ++ (B ++ (digG ++ C))))) :
    Ready s (A ++ (rowGates c rs ++ (B ++ (keptG ++ C)))) := by
  obtain ⟨rA, r1⟩ := ready_split _ _ _ rd
  obtain ⟨_, r2⟩ := ready_split _ _ _ r1
  rw [hmux] at r2
  obtain ⟨rB, r3⟩ := ready_split _ _ _ r2
  obtain ⟨_, rC⟩ := ready_split _ _ _ r3
  rw [hdig, MoveChain.weave_run c rs (forward keptG) wv, ← MoveChain.commAll c rs (forward B) still] at rC
  refine ready_append _ _ _ rA (ready_append _ _ _ (ready_plain _ (rowGates_plain c rs) _) ?_)
  rw [rowGates_forward, MoveChain.moved c rs [] _ a0 geo nd clean sel]
  exact ready_append _ _ _ (ready_clrAll c rs B calmB _ rB) (ready_append _ _ _ (ready_plain _ hk _) rC)

end ECDSAAdd.Entrant.StairPacket.GateMirror

end

-- ==== w4: par-b Partial section (c66d73e, HBJ appendix lines 40..1530) ====

section

namespace ECDSAAdd.Entrant.StairPacket.Partial
open Arithmetic GateMirror
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

/-! Parametric window programs (Job B of PARAMETRIC.md). Block `j : Fin 23` starts at tick
`s = start j = 75+15j`; its leave, enter, portal, park and archive pieces are functions of `s`.
Each leave/enter/portal/park is a `List GateMirror.Gate`: the forward program is `forward ops`
and the inverse is `inverse ops`, so the literal `*Inv` programs are mirrors by construction.
Wires: physical, except the history cells, which sit in the `OB5.sig (s+14)` frame (leave and
enter) or the `OB5.sig t` frame (archive at tick t). -/

/-- Route-rail width `R(s)` (= `W.narrowSkywalkRouteWidth s` for `s ≤ 510`). -/
def railP (s : Nat) : Nat := if s < 225 then 258 else if s < 257 then 257 else 513-s
/-- Small register bits `sb = (513-s)/2` (= `smallBits j` at `s = start j`). -/
def sbP (s : Nat) : Nat := (513-s)/2
/-- Bank width at the portal, `Wp = R-sb-16`; the leave works on `W = Wp+15` wires. -/
def wpP (s : Nat) : Nat := railP s - sbP s - 16
/-- First wire of the anchored ten-wire scratch block (`carryTop+1 = 1556+mid+1`). -/
def e0P (s : Nat) : Nat := 1574 + sbP s
/-- Top wire of the B rail (`785+R`). -/
def bTopP (s : Nat) : Nat := 785 + railP s

/-- Number of low columns of the join: 11 or 10. -/
def lowsP (s : Nat) : Nat := 18 + sbP (s+15) - sbP s

/-- First join column on the A side, `s+sb+32`. -/
def a0P (s : Nat) : Nat := s + sbP s + 32

/-- First low column on the B side, `787+sb`. -/
def b0P (s : Nat) : Nat := 787 + sbP s

/-- Carry pool of the StoreMapped chain: `1558..` skipping `1598..1612`. -/
def storeW (i : Nat) : Wire := if 1558 + i < 1598 then 1558 + i else 1573 + i

/-! Gate-level copies of dadon's gadgets (same recursion, so `forward` of each is the gadget). -/

/-- `signComplement q xs`. -/
def cxsG (q : Wire) (xs : List Wire) : List Gate := xs.map (fun x => .cx q x)
def xsG (xs : List Wire) : List Gate := xs.map .x
/-- `HighBankUnit.add ys carry cin` (= `mappedAdd (zeros ..)`): carries are made and popped. -/
def addG : List Wire → List Wire → Wire → List Gate
  | y::y'::ys, c::cs, cin => .make y cin c :: (addG (y'::ys) cs c ++ [.pop y cin c, .cx cin y])
  | [y], _, cin => [.cx cin y]
  | _, _, _ => []
/-- `HighBankAdjust.adjust ys cs cin neg`. -/
def adjustG (ys cs : List Wire) (cin neg : Wire) : List Gate :=
  cxsG neg ys ++ (addG ys cs cin ++ cxsG neg ys)
/-- `cswap c a b`. -/
def cswapG (c a b : Wire) : List Gate := [.cx b a, .ccx c a b, .cx b a]
/-- `HighBankShift.program c w d n`. -/
def shiftG (c : Wire) (w : Nat → Wire) (d : Nat) : Nat → List Gate
  | 0 => []
  | n+1 => cswapG c (w (n+d)) (w n) ++ shiftG c w d n
/-- `HighBankControl.toggles c xs`. -/
def togglesG (c : Wire) (xs : List Wire) : List Gate := xs.map (fun q => .cx q c)
/-- `HighBankBarrel.stage c w xs d n`. -/
def stageG (c : Wire) (w : Nat → Wire) (xs : List Wire) (d n : Nat) : List Gate :=
  togglesG c xs ++ (shiftG c w d n ++ togglesG c xs)
/-- `HighBankJoin.clearDigit`. -/
def clearG (hot cross d1 lo hi : Wire) : List Gate := [.ccx hot cross lo, .ccx hot d1 hi]
/-- `HighBankJoin.digits hot bank c d start n`. -/
def digitsG (hot bank : Nat → Wire) (c d start : Nat) : Nat → List Gate
  | 0 => []
  | n+1 => clearG (hot start) c d (bank start) (bank (start+1)) ++ digitsG hot bank c d (start+1) n
/-- `HighBankJoin.toggle`. -/
def toggleG (a : Wire) : Option Wire → List Gate
  | none => []
  | some w => [.cx w a]
/-- AND chain `c i ∧ seq i → c (i+1)` for `n` steps around `body`, popped in reverse. -/
def chainG (c seq : Nat → Wire) (body : List Gate) (i : Nat) : Nat → List Gate
  | 0 => body
  | n+1 => .make (c i) (seq i) (c (i+1)) :: (chainG c seq body (i+1) n ++ [.pop (c i) (seq i) (c (i+1))])
/-- Event chain of the close: each event bit gates the next flag, then the output is toggled. -/
def eventsG (a out : Wire) : List (Wire × Wire) → List Gate
  | [] => [.cx a out]
  | (x,t)::ps => [.x x, .make a x t] ++ (eventsG t out ps ++ [.pop a x t, .x x])
def swapG (p : Wire × Wire) : List Gate := [.cx p.1 p.2, .cx p.2 p.1, .cx p.1 p.2]
def swapsG (ps : List (Wire × Wire)) : List Gate := ps.flatMap swapG

/-! Leave: 17 segments (cut points `cutsP`). -/

def tagsP : List Wire := [1576, 1562, 1563, 1564, 1565, 1566, 1567, 1568, 1569, 1570, 1571, 1572, 1573, 1574, 1575, 1560]
def controlsP0 : List Wire := [1562, 1564, 1566, 1568, 1570, 1572, 1574, 1560]
def controlsP1 : List Wire := [1563, 1564, 1567, 1568, 1571, 1572, 1575, 1560]
def controlsP2 : List Wire := [1565, 1566, 1567, 1568, 1573, 1574, 1575, 1560]
def controlsP3 : List Wire := [1569, 1570, 1571, 1572, 1573, 1574, 1575, 1560]


-- generated by helpers/par-b/scripts/gen.py: fixed leave segments in (s, h = sb s), history wires in the OB5.sig (s+14) frame


def leaveFix1 (s h : Nat) : List Gate := [
  .x (s+16),
  .x (s+17),
  .x (s+18),
  .x (s+19),
  .x (s+20),
  .x (s+21),
  .x (s+22),
  .x (s+23),
  .x (s+24),
  .x (s+25),
  .x (s+26),
  .x (s+27),
  .x (s+28),
  .x (s+29),
  .x (s+30)]


def leaveFix3 (s h : Nat) : List Gate := [
  .make (h+1577) (h+1578) 1559,
  .cx (h+1577) 1560,
  .cx 1559 1560]

def leaveFix4 (s h : Nat) : List Gate := [
  .make 1560 (OB5.sig (s+14) (s+1044)) 1561,
  .cx 1561 1560,
  .make 1560 (OB5.sig (s+14) (s+1045)) 1562,
  .cx 1562 1560,
  .make 1560 (OB5.sig (s+14) (s+1046)) 1563,
  .cx 1563 1560,
  .make 1560 (OB5.sig (s+14) (s+1047)) 1564,
  .cx 1564 1560,
  .make 1560 (OB5.sig (s+14) (s+1048)) 1565,
  .cx 1565 1560,
  .make 1560 (OB5.sig (s+14) (s+1049)) 1566,
  .cx 1566 1560,
  .make 1560 (OB5.sig (s+14) (s+1050)) 1567,
  .cx 1567 1560,
  .make 1560 (OB5.sig (s+14) (s+1051)) 1568,
  .cx 1568 1560,
  .make 1560 (OB5.sig (s+14) (s+1052)) 1569,
  .cx 1569 1560,
  .make 1560 (OB5.sig (s+14) (s+1053)) 1570,
  .cx 1570 1560,
  .make 1560 (OB5.sig (s+14) (s+1054)) 1571,
  .cx 1571 1560,
  .make 1560 (OB5.sig (s+14) (s+1055)) 1572,
  .cx 1572 1560,
  .make 1560 (OB5.sig (s+14) (s+1056)) 1573,
  .cx 1573 1560,
  .make 1560 (OB5.sig (s+14) (s+1057)) 1574,
  .cx 1574 1560,
  .make 1560 (OB5.sig (s+14) (s+1058)) 1575,
  .cx 1575 1560]

def leaveFix5 (s h : Nat) : List Gate := [
  .cx 1559 (h+1581),
  .cx 1561 (h+1581),
  .cx 1562 (h+1581),
  .cx 1563 (h+1581),
  .cx 1564 (h+1581),
  .cx 1565 (h+1581),
  .cx 1559 1576,
  .cx 1561 1576,
  .make 1562 (s+18) 1577,
  .make 1577 (s+19) 1578,
  .cx 1563 1578,
  .make 1578 (s+20) 1579,
  .make 1579 (s+21) 1580,
  .cx 1564 1580,
  .make 1580 (s+22) 1581,
  .make 1581 (s+23) 1582,
  .cx 1565 1582,
  .make 1582 (s+24) 1583,
  .make 1583 (s+25) 1584,
  .cx 1566 1584,
  .make 1584 (s+26) 1585,
  .make 1585 (s+27) 1586,
  .cx 1567 1586,
  .make 1586 (s+28) 1587,
  .make 1587 (s+29) 1588,
  .cx 1568 1588,
  .make 1588 (s+30) 1589,
  .ccx 1576 (s+h+32) (h+1580),
  .ccx 1562 (s+h+33) (h+1580),
  .ccx 1563 (s+h+34) (h+1580),
  .ccx 1564 (s+h+35) (h+1580),
  .ccx 1565 (s+h+36) (h+1580),
  .ccx 1566 (s+h+37) (h+1580),
  .ccx 1567 (s+h+38) (h+1580),
  .ccx 1568 (s+h+39) (h+1580),
  .ccx 1569 (s+h+40) (h+1580),
  .ccx 1570 (s+h+41) (h+1580),
  .ccx 1571 (s+h+42) (h+1580),
  .ccx 1572 (s+h+43) (h+1580),
  .ccx 1573 (s+h+44) (h+1580),
  .ccx 1574 (s+h+45) (h+1580),
  .ccx 1575 (s+h+46) (h+1580),
  .ccx 1560 (s+h+47) (h+1580),
  .cx 1589 1596,
  .cx 1569 1596,
  .cx 1570 1596,
  .cx 1571 1596,
  .cx 1572 1596,
  .cx 1573 1596,
  .cx 1574 1596,
  .cx 1575 1596,
  .cx 1560 1596,
  .make (h+1580) 1596 1597]



def leaveFix11 (s h : Nat) : List Gate := [
  .pop (h+1580) 1596 1597,
  .cx 1589 1596,
  .cx 1569 1596,
  .cx 1570 1596,
  .cx 1571 1596,
  .cx 1572 1596,
  .cx 1573 1596,
  .cx 1574 1596,
  .cx 1575 1596,
  .cx 1560 1596,
  .pop 1588 (s+30) 1589,
  .cx 1568 1588,
  .pop 1587 (s+29) 1588,
  .pop 1586 (s+28) 1587,
  .cx 1567 1586,
  .pop 1585 (s+27) 1586,
  .pop 1584 (s+26) 1585,
  .cx 1566 1584,
  .pop 1583 (s+25) 1584,
  .pop 1582 (s+24) 1583,
  .cx 1565 1582,
  .pop 1581 (s+23) 1582,
  .pop 1580 (s+22) 1581,
  .cx 1564 1580,
  .pop 1579 (s+21) 1580,
  .pop 1578 (s+20) 1579,
  .cx 1563 1578,
  .pop 1577 (s+19) 1578,
  .pop 1562 (s+18) 1577,
  .cx 1559 1576,
  .cx 1561 1576]

def leaveFix12 (s h : Nat) : List Gate := [
  .cx 1575 1560,
  .pop 1560 (OB5.sig (s+14) (s+1058)) 1575,
  .cx 1574 1560,
  .pop 1560 (OB5.sig (s+14) (s+1057)) 1574,
  .cx 1573 1560,
  .pop 1560 (OB5.sig (s+14) (s+1056)) 1573,
  .cx 1572 1560,
  .pop 1560 (OB5.sig (s+14) (s+1055)) 1572,
  .cx 1571 1560,
  .pop 1560 (OB5.sig (s+14) (s+1054)) 1571,
  .cx 1570 1560,
  .pop 1560 (OB5.sig (s+14) (s+1053)) 1570,
  .cx 1569 1560,
  .pop 1560 (OB5.sig (s+14) (s+1052)) 1569,
  .cx 1568 1560,
  .pop 1560 (OB5.sig (s+14) (s+1051)) 1568,
  .cx 1567 1560,
  .pop 1560 (OB5.sig (s+14) (s+1050)) 1567,
  .cx 1566 1560,
  .pop 1560 (OB5.sig (s+14) (s+1049)) 1566,
  .cx 1565 1560,
  .pop 1560 (OB5.sig (s+14) (s+1048)) 1565,
  .cx 1564 1560,
  .pop 1560 (OB5.sig (s+14) (s+1047)) 1564,
  .cx 1563 1560,
  .pop 1560 (OB5.sig (s+14) (s+1046)) 1563,
  .cx 1562 1560,
  .pop 1560 (OB5.sig (s+14) (s+1045)) 1562,
  .cx 1561 1560,
  .pop 1560 (OB5.sig (s+14) (s+1044)) 1561]


-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.enterFix17
def moveLoadPairs (t : Nat) : List (Wire × Wire) := [
  ((OB5.sig t (t+1036)), (t+9)),
  ((OB5.sig t (t+1036)), (OB5.sig t (t+1037))),
  ((OB5.sig t (t+1036)), (t+10)),
  ((OB5.sig t (t+1036)), (t+11)),
  ((OB5.sig t (t+1038)), (OB5.sig t (t+1039))),
  ((OB5.sig t (t+1036)), (t+12)),
  ((OB5.sig t (t+1038)), (OB5.sig t (t+1040))),
  ((OB5.sig t (t+1036)), (t+13)),
  ((OB5.sig t (t+1038)), (t+14)),
  ((OB5.sig t (t+1036)), (OB5.sig t (t+1042))),
  ((OB5.sig t (t+1041)), (t+15))]

def moveRestorePairs (t f : Nat) : List (Wire × Wire) := [
  ((t+9), (OB5.sig t (t+1036))),
  ((OB5.sig t (t+1037)), (t+9)),
  ((t+10), (OB5.sig t (t+1037))),
  ((t+11), (t+10)),
  ((OB5.sig t (t+1039)), (OB5.sig t (t+1038))),
  ((t+12), (t+11)),
  ((OB5.sig t (t+1040)), (OB5.sig t (t+1039))),
  ((t+13), (t+12)),
  ((t+14), (OB5.sig t (t+1040))),
  ((OB5.sig t (t+1042)), (t+13)),
  ((t+15), (OB5.sig t (t+1041))),
  (1556, (t+14)),
  (1557, (OB5.sig t (t+1042))),
  (1558, (t+15)),
  (1559, (OB5.sig t (t+1043))),
  (1560, f),
  (1561, (f+1)),
  (1562, (f+2))]


def exchangeG (c : Wire) (ps : List (Wire × Wire)) : List Gate :=
  ps.flatMap (fun p => [.cx p.1 p.2, .ccx c p.2 p.1, .cx p.1 p.2])
def transferG (ps : List (Wire × Wire)) : List Gate := ps.flatMap (fun p => [.cx p.1 p.2, .cx p.2 p.1])
def targetG : Option Wire → Wire → Wire → List Gate
  | none, a, out => [.cx a out, .x out]
  | some e, a, out => [.cx e out, .ccx e a out]
def latchChainG (e : Option Wire) (out : Wire) : Wire → List (Wire × Wire) → List Gate
  | a, [] => targetG e a out
  | a, (x,t)::ps => .make a x t :: (latchChainG e out t ps ++ [.pop a x t])
def latchG (rev : Bool) (e : Option Wire) (out a : Wire) (ps : List (Wire × Wire)) : List Gate :=
  let ds := a :: ps.map Prod.fst
  xsG ds ++ (latchChainG e out a ps ++ xsG (if rev then ds.reverse else ds))




/-! The window interface (PARAMETRIC.md, agreed with design-window and par-d). -/

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leaveInvP

/-! Archives. Cells of ticks `t-10..t-1` (raw `t'+16`, `t'+1044`, frame `OB5.sig t`); flags at `f..f+2`:
window form `f = e0(t)+6` (written by the previous leave), stock form at the exit `f = bTop(e)+1` (park);
codec scratch `scratchS t k` (both forms). -/

def portalOps (t : Nat) : List Gate :=
  let w := wpP t; let aBot := a0P t; let bBot := 802 + sbP t
  let rA := (List.range w).map (aBot + ·); let rB := (List.range w).map (bBot + ·)
  let bA := (List.range (w-3)).map (aBot + 3 + ·); let bB := (List.range (w-3)).map (bBot + 3 + ·)
  let sgn := e0P t + 5; let G := t + 15; let f3 := e0P t + 3; let f4 := e0P t + 4
  [.cx (aBot + w - 1) sgn, .cx (bTopP t) sgn] ++ exchangeG G (rA.zip rB) ++ cxsG sgn rB ++
  [.make aBot (aBot+1) 1557] ++ latchG true none 1556 1557 ((List.range (w-2)).map (fun i => (aBot+2+i, 1558+i))) ++
  [.pop aBot (aBot+1) 1557, .cx 1556 f3, .cx f3 1556] ++
  latchG false (some f3) f4 bBot ((List.range (w-1)).map (fun i => (bBot+1+i, 1556+i))) ++
  [.x (aBot+2), .make (bBot+2) (aBot+2) 1556] ++ addG bB ((List.range (w-4)).map (1557 + ·)) 1556 ++
  (bA.zip bB).map (fun p => .ccx f4 p.1 p.2) ++ [.pop (bBot+2) (aBot+2) 1556, .x (aBot+2)] ++
  transferG (bA.zip bB) ++ cxsG sgn [bBot, bBot+1, bBot+2] ++
  exchangeG G [(aBot, bBot), (aBot+1, bBot+1), (aBot+2, bBot+2)]

/-- Park at the exit tick `e`: the last leave's flags `e0(e)+6..8` to the freed B-rail wires above `bTop(e)`. -/
def parkOps (e : Nat) : List Gate :=
  swapsG [(e0P e + 6, bTopP e + 1), (e0P e + 7, bTopP e + 2), (e0P e + 8, bTopP e + 3)]

def portalP (t : Nat) : Program := GateMirror.forward (portalOps t)

def parkP (e : Nat) : Program := GateMirror.forward (parkOps e)

def parkInvP (e : Nat) : Program := inverse (parkOps e)

/-! Archives. Cells of ticks `t-10..t-1` (raw `t'+16`, `t'+1044`, frame `OB5.sig t`); flags at `f..f+2`:
window form `f = e0(t)+6` (written by the previous leave), stock form at the exit `f = bTop(e)+1` (park);
codec scratch `scratchS t k` (both forms). -/

def cellsLoadP (t : Nat) : List Wire := (List.range 10).flatMap (fun k => [t+6+k, OB5.sig t (t+1034+k)])
def cellsRestoreP (t : Nat) : List Wire :=
  [t+6, OB5.sig t (t+1034), t+7, OB5.sig t (t+1035), t+8, t+9, OB5.sig t (t+1037), t+10, t+11,
   OB5.sig t (t+1039), t+12, OB5.sig t (t+1040), t+13, t+14, OB5.sig t (t+1042), t+15]
/-- Raw codec scratch: port `k` at `1556+k`, skipping the live anchored block `e0(t)..e0(t)+9` (as `poolW` does).
Equal to `1556+k` for every `t ≤ 281`. -/
def scratchW (t k : Nat) : Nat := if 1556 + k < e0P t then 1556 + k else 1566 + k

theorem bTopP_late (t : Nat) (lo : 257 ≤ t) (hi : t ≤ 512) : bTopP t = 1298 - t := by
  unfold bTopP railP
  rw [if_neg (by omega), if_neg (by omega)]
  omega
/-- Codec scratch of the window form: the raw port `scratchW t k` while it is a carry wire of the stock tick `t`
(`scratchW t k + t < 2068`); the ports beyond the carry sit on the released wires of the stock B rail above the three
park slots, `bTop(t)+4 ..` (= `scratchW t k - 766`; only for `t ≥ 369`). Equal to `scratchW t k` for `t ≤ 368`.
(The `OB5.sig t` image of a port beyond the carry is in `[1301, 1044+t]`, which has no phase site.) -/
def scratchS (t k : Nat) : Nat :=
  if scratchW t k + t < 2068 then scratchW t k else bTopP t + 4 + (scratchW t k + t - 2068)
def restorePortsWP (t : Nat) : List Wire := cellsRestoreP t ++ (List.range 134).map (scratchS t)
/-- Exit-form codec scratch. Up to tick 369 it is `scratchS e`. From tick 370 on the anchored block is clean again
after the exit tick, so the scratch is the plain carry prefix `1556+k` while that is a carry wire of the stock tick
`e` (`k + e < 512`: all 134 ports for `e ≤ 378`), and the released B-rail wire `790+k` (= `bTop(e)+4 ..`) beyond. -/
def scratchX (e k : Nat) : Nat :=
  if e ≤ 369 then scratchS e k else if 1556 + k + e < 2068 then 1556 + k else bTopP e + 4 + (1556 + k + e - 2068)
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.scratchX_low
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.loadPortsXP_low
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.restorePortsXP_low
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.scratchX_cases
def moveLoadP (t : Nat) : Program := GateMirror.forward (swapsG (moveLoadPairs t))
def moveRestoreP (t f : Nat) : Program := GateMirror.forward (swapsG (moveRestorePairs t f))

section
open MappedCompressed StairArchiveGates


end

end ECDSAAdd.Entrant.StairPacket.Partial

end

section

namespace ECDSAAdd.Entrant.StairPacket.Partial
open Arithmetic GateMirror Challenge
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

/-! Generic counts (no evaluation of wires): `Counts ops c m p n` = `c` plain Toffolis, `m` makes, `p` pops,
`n` gates. Then `toffoliCount (forward ops) = c+m`, `toffoliCount (inverse ops) = c+p`,
`measurementCount (forward ops) = p`, `measurementCount (inverse ops) = m`, slots `n+p` / `n+m`. -/

theorem forward_cons (g : Gate) (gs : List Gate) : GateMirror.forward (g :: gs) = front g :: GateMirror.forward gs := rfl
theorem forward_app (a b : List Gate) : GateMirror.forward (a ++ b) = GateMirror.forward a ++ GateMirror.forward b := List.map_append
def isCCX : Gate → Bool
  | .ccx _ _ _ => true
  | _ => false
def isMake : Gate → Bool
  | .make _ _ _ => true
  | _ => false
def isPop : Gate → Bool
  | .pop _ _ _ => true
  | _ => false

structure Counts (ops : List Gate) (c m p n : Nat) : Prop where
  ccx : ops.countP isCCX = c
  make : ops.countP isMake = m
  pop : ops.countP isPop = p
  len : ops.length = n

theorem Counts.app {a b : List Gate} {c m p n c' m' p' n' : Nat} (ha : Counts a c m p n) (hb : Counts b c' m' p' n') :
    Counts (a ++ b) (c+c') (m+m') (p+p') (n+n') := by
  obtain ⟨h1,h2,h3,h4⟩ := ha
  obtain ⟨k1,k2,k3,k4⟩ := hb
  exact ⟨by simp [List.countP_append, h1, k1], by simp [List.countP_append, h2, k2],
    by simp [List.countP_append, h3, k3], by simp [h4, k4]⟩
theorem Counts.congr {a : List Gate} {c m p n c' m' p' n' : Nat} (h : Counts a c m p n)
    (e1 : c = c') (e2 : m = m') (e3 : p = p') (e4 : n = n') : Counts a c' m' p' n' := by
  subst e1 e2 e3 e4; exact h
theorem Counts.nil : Counts [] 0 0 0 0 := ⟨rfl, rfl, rfl, rfl⟩
theorem Counts.cons {g : Gate} {gs : List Gate} {c m p n : Nat} (h : Counts gs c m p n) :
    Counts (g :: gs) (c + (isCCX g).toNat) (m + (isMake g).toNat) (p + (isPop g).toNat) (n+1) := by
  obtain ⟨h1,h2,h3,h4⟩ := h
  refine ⟨?_,?_,?_,?_⟩ <;> simp [List.countP_cons, h1, h2, h3, h4] <;> split <;> simp_all

theorem toffoli_forward (ops : List Gate) : toffoliCount (GateMirror.forward ops) = ops.countP isCCX + ops.countP isMake := by
  induction ops with
  | nil => rfl
  | cons g gs ih =>
    rw [forward_cons]
    cases g <;> simp only [front, erase, toffoliCount, List.countP_cons, isCCX, isMake, ih] <;> simp <;> (clear * -; omega)
theorem meas_forward (ops : List Gate) : measurementCount (GateMirror.forward ops) = ops.countP isPop := by
  induction ops with
  | nil => rfl
  | cons g gs ih =>
    rw [forward_cons]
    cases g <;> simp only [front, erase, measurementCount, List.countP_cons, isPop, ih] <;> simp <;> (clear * -; omega)
theorem slots_forward (ops : List Gate) : gateSlots (GateMirror.forward ops) = ops.length + ops.countP isPop := by
  induction ops with
  | nil => rfl
  | cons g gs ih =>
    rw [forward_cons]
    cases g <;> simp only [front, erase, gateSlots, List.map_cons, List.sum_cons, instructionSlots,
      List.countP_cons, isPop, List.length_cons] at ih ⊢ <;> simp at ih ⊢ <;> omega
private theorem toffoli_reverse (l : Program) : toffoliCount l.reverse = toffoliCount l := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.reverse_cons, toffoliCount_append, ih]; cases i <;> simp [toffoliCount] <;> (clear * -; omega)
private theorem meas_reverse (l : Program) : measurementCount l.reverse = measurementCount l := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.reverse_cons, measurementCount_append, ih]; cases i <;> simp [measurementCount] <;> (clear * -; omega)
private theorem slots_reverse (l : Program) : gateSlots l.reverse = gateSlots l := by
  simp [gateSlots, List.map_reverse, List.sum_reverse]
theorem toffoli_inverse (ops : List Gate) : toffoliCount (inverse ops) = ops.countP isCCX + ops.countP isPop := by
  rw [inverse, toffoli_reverse]
  induction ops with
  | nil => rfl
  | cons g gs ih =>
    rw [List.map_cons]
    cases g <;> simp only [back, erase, toffoliCount, List.countP_cons, isCCX, isPop, ih] <;> simp <;> (clear * -; omega)
theorem meas_inverse (ops : List Gate) : measurementCount (inverse ops) = ops.countP isMake := by
  rw [inverse, meas_reverse]
  induction ops with
  | nil => rfl
  | cons g gs ih =>
    rw [List.map_cons]
    cases g <;> simp only [back, erase, measurementCount, List.countP_cons, isMake, ih] <;> simp <;> omega
theorem slots_inverse (ops : List Gate) : gateSlots (inverse ops) = ops.length + ops.countP isMake := by
  rw [inverse, slots_reverse]
  induction ops with
  | nil => rfl
  | cons g gs ih =>
    cases g <;> simp only [back, erase, gateSlots, List.map_cons, List.sum_cons, instructionSlots,
      List.countP_cons, isMake, List.length_cons] at ih ⊢ <;> simp at ih ⊢ <;> omega
theorem Counts.programs {ops : List Gate} {c m p n : Nat} (h : Counts ops c m p n) :
    toffoliCount (GateMirror.forward ops) = c + m ∧ toffoliCount (inverse ops) = c + p ∧
    measurementCount (GateMirror.forward ops) = p ∧ measurementCount (inverse ops) = m ∧
    gateSlots (GateMirror.forward ops) = n + p ∧ gateSlots (inverse ops) = n + m := by
  obtain ⟨h1,h2,h3,h4⟩ := h
  rw [toffoli_forward, toffoli_inverse, meas_forward, meas_inverse, slots_forward, slots_inverse, h1, h2, h3, h4]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! Gadget counts. -/

theorem counts_cxsG (q : Wire) (xs : List Wire) : Counts (cxsG q xs) 0 0 0 xs.length := by
  induction xs with
  | nil => exact Counts.nil
  | cons x xs ih => exact (Counts.cons (g := .cx q x) ih).congr rfl rfl rfl (by simp)
theorem counts_xsG (xs : List Wire) : Counts (xsG xs) 0 0 0 xs.length := by
  induction xs with
  | nil => exact Counts.nil
  | cons x xs ih => exact (Counts.cons (g := .x x) ih).congr rfl rfl rfl (by simp)
theorem counts_togglesG (c : Wire) (xs : List Wire) : Counts (togglesG c xs) 0 0 0 xs.length := by
  induction xs with
  | nil => exact Counts.nil
  | cons x xs ih => exact (Counts.cons (g := .cx x c) ih).congr rfl rfl rfl (by simp)
theorem counts_addG : ∀ (cs ys : List Wire) (cin : Wire), ys.length = cs.length + 1 →
    Counts (addG ys cs cin) 0 cs.length cs.length (3*cs.length + 1)
  | [], [y], _, _ => ⟨rfl, rfl, rfl, rfl⟩
  | c::cs, y::y'::ys, cin, h => by
    have ih := counts_addG cs (y'::ys) c (by simpa using h)
    have e : addG (y::y'::ys) (c::cs) cin = [.make y cin c] ++ (addG (y'::ys) cs c ++ [.pop y cin c, .cx cin y]) := rfl
    rw [e]
    exact ((⟨rfl, rfl, rfl, rfl⟩ : Counts [.make y cin c] 0 1 0 1).app
      (ih.app (⟨rfl, rfl, rfl, rfl⟩ : Counts [.pop y cin c, .cx cin y] 0 0 1 2))).congr
      rfl (by first | omega | (simp <;> (clear * -; omega))) (by first | omega | (simp <;> omega)) (by first | omega | (simp <;> (clear * -; omega)))
  | [], [], _, h => by simp at h
  | [], _::_::_, _, h => by simp at h
  | _::_, [], _, h => by simp at h
  | _::_, [_], _, h => by simp at h
theorem counts_shiftG (c : Wire) (w : Nat → Wire) (d n : Nat) : Counts (shiftG c w d n) n 0 0 (3*n) := by
  induction n with
  | zero => exact Counts.nil
  | succ n ih =>
    exact ((⟨rfl, rfl, rfl, rfl⟩ : Counts (cswapG c (w (n+d)) (w n)) 1 0 0 3).app ih).congr (by omega) rfl rfl (by omega)
theorem counts_stageG (c : Wire) (w : Nat → Wire) (xs : List Wire) (d n : Nat) :
    Counts (stageG c w xs d n) n 0 0 (2*xs.length + 3*n) :=
  ((counts_togglesG c xs).app ((counts_shiftG c w d n).app (counts_togglesG c xs))).congr
    (by (clear * -; omega)) rfl rfl (by omega)
theorem counts_digitsG (hot bank : Nat → Wire) (c d start n : Nat) :
    Counts (digitsG hot bank c d start n) (2*n) 0 0 (2*n) := by
  induction n generalizing start with
  | zero => exact Counts.nil
  | succ n ih =>
    exact ((⟨rfl, rfl, rfl, rfl⟩ : Counts (clearG (hot start) c d (bank start) (bank (start+1))) 2 0 0 2).app
      (ih (start+1))).congr (by omega) rfl rfl (by omega)
theorem counts_chainG (c seq : Nat → Wire) {body : List Gate} {cb mb pb nb : Nat} (hb : Counts body cb mb pb nb) :
    ∀ (i n : Nat), Counts (chainG c seq body i n) cb (mb+n) (pb+n) (nb+2*n)
  | _, 0 => hb
  | i, n+1 => by
    have ih := counts_chainG c seq hb (i+1) n
    have e : chainG c seq body i (n+1) =
        [.make (c i) (seq i) (c (i+1))] ++ (chainG c seq body (i+1) n ++ [.pop (c i) (seq i) (c (i+1))]) := rfl
    rw [e]
    exact ((⟨rfl, rfl, rfl, rfl⟩ : Counts [.make (c i) (seq i) (c (i+1))] 0 1 0 1).app
      (ih.app (⟨rfl, rfl, rfl, rfl⟩ : Counts [.pop (c i) (seq i) (c (i+1))] 0 0 1 1))).congr
      (by omega) (by omega) (by omega) (by omega)
theorem counts_swapsG : ∀ ps : List (Wire × Wire), Counts (swapsG ps) 0 0 0 (3*ps.length)
  | [] => Counts.nil
  | p::ps => by
    have e : swapsG (p::ps) = swapG p ++ swapsG ps := List.flatMap_cons
    rw [e]
    exact ((⟨rfl, rfl, rfl, rfl⟩ : Counts (swapG p) 0 0 0 3).app (counts_swapsG ps)).congr rfl rfl rfl (by first | omega | (simp <;> (clear * -; omega)))
theorem counts_exchangeG (c : Wire) : ∀ ps : List (Wire × Wire), Counts (exchangeG c ps) ps.length 0 0 (3*ps.length)
  | [] => Counts.nil
  | p::ps => by
    have e : exchangeG c (p::ps) = [.cx p.1 p.2, .ccx c p.2 p.1, .cx p.1 p.2] ++ exchangeG c ps := List.flatMap_cons
    rw [e]
    exact ((⟨rfl, rfl, rfl, rfl⟩ : Counts [.cx p.1 p.2, .ccx c p.2 p.1, .cx p.1 p.2] 1 0 0 3).app
      (counts_exchangeG c ps)).congr (by first | omega | (simp <;> omega)) rfl rfl (by first | omega | (simp <;> omega))
theorem counts_transferG : ∀ ps : List (Wire × Wire), Counts (transferG ps) 0 0 0 (2*ps.length)
  | [] => Counts.nil
  | p::ps => by
    have e : transferG (p::ps) = [.cx p.1 p.2, .cx p.2 p.1] ++ transferG ps := List.flatMap_cons
    rw [e]
    exact ((⟨rfl, rfl, rfl, rfl⟩ : Counts [.cx p.1 p.2, .cx p.2 p.1] 0 0 0 2).app (counts_transferG ps)).congr
      rfl rfl rfl (by first | omega | (simp <;> omega))
theorem counts_mapG {α : Type} (l : List α) (f : α → Gate) (cc mk pp : Bool) (hc : ∀ x, isCCX (f x) = cc)
    (hm : ∀ x, isMake (f x) = mk) (hp : ∀ x, isPop (f x) = pp) :
    Counts (l.map f) (if cc then l.length else 0) (if mk then l.length else 0) (if pp then l.length else 0) l.length := by
  induction l with
  | nil => exact ⟨by cases cc <;> rfl, by cases mk <;> rfl, by cases pp <;> rfl, rfl⟩
  | cons x xs ih =>
    obtain ⟨h1,h2,h3,h4⟩ := ih
    refine ⟨?_,?_,?_,by simp⟩ <;> simp only [List.map_cons, List.countP_cons, h1, h2, h3, hc, hm, hp] <;>
      cases cc <;> cases mk <;> cases pp <;> simp <;> omega
theorem countP_range_lt (n L : Nat) : (List.range n).countP (fun i => decide (i < L)) = min n L := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.countP_append, ih]; simp; split <;> omega
theorem counts_flatCswap (n : Nat) (c : Wire) (f g : Nat → Wire) :
    Counts ((List.range n).flatMap (fun i => cswapG c (f i) (g i))) n 0 0 (3*n) := by
  induction n with
  | zero => exact Counts.nil
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    exact (ih.app (⟨rfl, rfl, rfl, rfl⟩ : Counts (cswapG c (f n) (g n)) 1 0 0 3)).congr rfl rfl rfl (by omega)

/-! Fixed templates (by evaluation of the gate kinds only). -/

theorem counts_leaveFix1 (s h : Nat) : Counts (leaveFix1 s h) 0 0 0 15 := ⟨rfl, rfl, rfl, rfl⟩
theorem counts_leaveFix3 (s h : Nat) : Counts (leaveFix3 s h) 0 1 0 3 := ⟨rfl, rfl, rfl, rfl⟩
theorem counts_leaveFix4 (s h : Nat) : Counts (leaveFix4 s h) 0 15 0 30 := ⟨rfl, rfl, rfl, rfl⟩
theorem counts_leaveFix11 (s h : Nat) : Counts (leaveFix11 s h) 0 0 14 31 := ⟨rfl, rfl, rfl, rfl⟩
theorem counts_leaveFix12 (s h : Nat) : Counts (leaveFix12 s h) 0 0 15 30 := ⟨rfl, rfl, rfl, rfl⟩
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.counts_enterFix17
/-! Segment counts. -/



theorem latch_counts (e : Option Wire) (out : Wire) : ∀ (a : Wire) (ps : List (Wire × Wire)),
    Counts (latchChainG e out a ps) (if e.isSome then 1 else 0) ps.length ps.length (2*ps.length + 2)
  | a, [] => by cases e <;> exact ⟨rfl, rfl, rfl, rfl⟩
  | a, (x,t)::ps => by
    have ih := latch_counts e out t ps
    have eq : latchChainG e out a ((x,t)::ps) = [.make a x t] ++ (latchChainG e out t ps ++ [.pop a x t]) := rfl
    rw [eq]
    exact ((⟨rfl, rfl, rfl, rfl⟩ : Counts [.make a x t] 0 1 0 1).app
      (ih.app (⟨rfl, rfl, rfl, rfl⟩ : Counts [.pop a x t] 0 0 1 1))).congr
      (by omega) (by first | omega | (simp <;> omega)) (by first | omega | (simp <;> omega)) (by first | omega | (simp <;> (clear * -; omega)))
theorem counts_latchG (rev : Bool) (e : Option Wire) (out a : Wire) (ps : List (Wire × Wire)) :
    Counts (latchG rev e out a ps) (if e.isSome then 1 else 0) ps.length ps.length (4*ps.length + 4) := by
  have x1 := counts_xsG (a :: ps.map Prod.fst)
  have x2 := counts_xsG (if rev then (a :: ps.map Prod.fst).reverse else a :: ps.map Prod.fst)
  have l : (if rev then (a :: ps.map Prod.fst).reverse else a :: ps.map Prod.fst).length = ps.length + 1 := by
    cases rev <;> simp
  rw [l] at x2
  exact (x1.app ((latch_counts e out a ps).app x2)).congr (by (clear * -; omega)) (by (clear * -; omega)) (by (clear * -; omega)) (by first | omega | (simp <;> (clear * -; omega)))



/-! Window statements (the interface par-d uses). `j ∈ [1,21]` covers blocks 90..390 (exit 405). -/


end ECDSAAdd.Entrant.StairPacket.Partial

end

/-! leave-move: c9cc6a76's leaveMove on the generic leave. The 16 selector-mux Toffolis into the crossing wire
`e0+6` (gates 27..42 of `leaveFix5`) become 16 controlled swaps (`rowGates`), and the 16 digit clears of the join's
digit pass (`digitsG`, the head of `leaveJoin`) are dropped (`keptG`): 16 Toffolis fewer per leave and per inverse. -/

section
namespace ECDSAAdd.Entrant.StairPacket.Partial
open Arithmetic GateMirror Challenge
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- `digitsG` without its clears (the kept half of the digit pass). -/
def keptG (hot bank : Nat → Wire) (d start : Nat) : Nat → List Gate
  | 0 => []
  | n+1 => .ccx (hot start) d (bank (start+1)) :: keptG hot bank d (start+1) n
/-- The rows the clears of `digitsG` read. -/
def rowsD (hot bank : Nat → Wire) (start : Nat) : Nat → List MoveChain.Row
  | 0 => []
  | n+1 => (hot start, bank start) :: rowsD hot bank (start+1) n




/-! Counts. -/


theorem counts_rowGates (c : Wire) : ∀ rs : List MoveChain.Row, Counts (rowGates c rs) rs.length 0 0 (3*rs.length)
  | [] => Counts.nil
  | r :: rs => by
    have ih := counts_rowGates c rs
    exact ((⟨rfl, rfl, rfl, rfl⟩ : Counts [.cx r.2 c, .ccx r.1 c r.2, .cx r.2 c] 1 0 0 3).app ih).congr
      (by simp; omega) rfl rfl (by simp; omega)

theorem counts_keptG (hot bank : Nat → Wire) (d : Nat) : ∀ start n, Counts (keptG hot bank d start n) n 0 0 n
  | _, 0 => Counts.nil
  | start, n+1 => by
    have ih := counts_keptG hot bank d (start+1) n
    exact ((⟨rfl, rfl, rfl, rfl⟩ : Counts [.ccx (hot start) d (bank (start+1))] 1 0 0 1).app ih).congr
      (by omega) rfl rfl (by omega)





/-! Shape: the reference leave and the move leave share every gate outside the mux and the digit pass. -/






theorem digits_weave (hot bank : Nat → Wire) (c d : Nat) : ∀ start n,
    GateMirror.forward (digitsG hot bank c d start n) =
      MoveChain.weave c (rowsD hot bank start n) (GateMirror.forward (keptG hot bank d start n))
  | _, 0 => rfl
  | start, n+1 => by
    have ih := digits_weave hot bank c d (start+1) n
    show Instr.CCX (hot start) c (bank start) :: Instr.CCX (hot start) d (bank (start+1)) ::
        GateMirror.forward (digitsG hot bank c d (start+1) n) = _
    rw [ih]; rfl



end ECDSAAdd.Entrant.StairPacket.Partial
end

section

namespace ECDSAAdd.Entrant.StairPacket.Partial
open Arithmetic GateMirror
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

/-! Bridges: `forward` of each Gate-level gadget is dadon's Instr-level gadget, so dadon's gadget
theorems apply to the parametric segments unchanged. -/

theorem forward_cxsG (q : Wire) (xs : List Wire) : GateMirror.forward (cxsG q xs) = signComplement q xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [cxsG, signComplement, List.map_cons] at ih ⊢; rw [forward_cons, ih]; rfl
theorem forward_addG : ∀ (ys cs : List Wire) (cin : Wire), GateMirror.forward (addG ys cs cin) = HighBankUnit.add ys cs cin
  | [], _, _ => rfl
  | [y], _, cin => by simp [addG, HighBankUnit.add, HighBankUnit.zeros, mappedAdd, mappedSum, GateMirror.forward, front]
  | _::_::_, [], _ => rfl
  | y::y'::ys, c::cs, cin => by
    have ih := forward_addG (y'::ys) cs c
    simp only [addG, HighBankUnit.add, HighBankUnit.zeros, List.length_cons, List.replicate_succ] at ih ⊢
    rw [forward_cons, forward_app, ih]
    simp [mappedAdd, mappedMajority, mappedEraseCarry, mappedSum, GateMirror.forward, front, erase]
theorem forward_adjustG (ys cs : List Wire) (cin neg : Wire) :
    GateMirror.forward (adjustG ys cs cin neg) = HighBankAdjust.adjust ys cs cin neg := by
  simp only [adjustG, HighBankAdjust.adjust, forward_app, forward_cxsG, forward_addG]
theorem forward_shiftG (c : Wire) (w : Nat → Wire) (d n : Nat) :
    GateMirror.forward (shiftG c w d n) = HighBankShift.program c w d n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [shiftG, HighBankShift.program, forward_app, ih]; rfl
theorem forward_togglesG (c : Wire) (xs : List Wire) : GateMirror.forward (togglesG c xs) = HighBankControl.toggles c xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [togglesG, HighBankControl.toggles, List.map_cons] at ih ⊢; rw [forward_cons, ih]; rfl
theorem forward_stageG (c : Wire) (w : Nat → Wire) (xs : List Wire) (d n : Nat) :
    GateMirror.forward (stageG c w xs d n) = HighBankBarrel.stage c w xs d n := by
  simp only [stageG, HighBankBarrel.stage, forward_app, forward_togglesG, forward_shiftG]
theorem forward_digitsG (hot bank : Nat → Wire) (c d start n : Nat) :
    GateMirror.forward (digitsG hot bank c d start n) = HighBankJoin.digits hot bank c d start n := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih => simp only [digitsG, HighBankJoin.digits, forward_app, ih]; rfl
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.forward_pairG
theorem forward_toggleG (a : Wire) (h : Option Wire) : GateMirror.forward (toggleG a h) = HighBankJoin.toggle a h := by
  cases h <;> rfl
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.forward_wordG
end ECDSAAdd.Entrant.StairPacket.Partial

end

section

namespace ECDSAAdd.Entrant.StairPacket.Partial
open Arithmetic GateMirror
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

/-! Window geometry and physical gates of enter/park (generic) and of the window's two portals (90, 405;
one small decide each). Leave physical: par-c1. -/

/-! Geometry facts on the window (ticks 90..405). -/

theorem physical_of_proper (ops : List Gate) (h : ∀ g ∈ ops, proper g = true) :
    GatePhysical (GateMirror.forward ops) ∧ GatePhysical (inverse ops) := by
  constructor <;> apply physicalGateCheck_correct <;> rw [List.all_eq_true] <;> intro i hi
  · simp only [GateMirror.forward, List.mem_map] at hi
    obtain ⟨g, hg, rfl⟩ := hi
    have hp := h g hg
    cases g <;> simp_all [front, erase, physicalGateCheck, proper]
  · simp only [inverse, List.mem_reverse, List.mem_map] at hi
    obtain ⟨g, hg, rfl⟩ := hi
    have hp := h g hg
    cases g <;> simp_all [back, erase, physicalGateCheck, proper]

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.park_proper
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.parkP_physical
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.portal_proper405
end ECDSAAdd.Entrant.StairPacket.Partial

end

section

namespace ECDSAAdd.Entrant.StairPacket.Partial
open Arithmetic GateMirror Challenge Baselines MappedCompressed StairArchiveGates
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

theorem moves_counts (t f : Nat) :
    toffoliCount (moveLoadP t) = 0 ∧ measurementCount (moveLoadP t) = 0 ∧ gateSlots (moveLoadP t) = 33 ∧
    toffoliCount (moveRestoreP t f) = 0 ∧ measurementCount (moveRestoreP t f) = 0 ∧
    gateSlots (moveRestoreP t f) = 54 := by
  obtain ⟨a1,-,a3,-,a5,-⟩ := (counts_swapsG (moveLoadPairs t)).programs
  obtain ⟨b1,-,b3,-,b5,-⟩ := (counts_swapsG (moveRestorePairs t f)).programs
  exact ⟨a1, a3, a5, b1, b3, b5⟩
theorem moves240_counts :
    toffoliCount moveLoad240 = 0 ∧ measurementCount moveLoad240 = 0 ∧ gateSlots moveLoad240 = 33 ∧
    toffoliCount moveRestore240 = 0 ∧ measurementCount moveRestore240 = 0 ∧ gateSlots moveRestore240 = 54 := by
  decide +kernel

end ECDSAAdd.Entrant.StairPacket.Partial

end

-- ==== w4: par-c1 HBJ appendix (a1dfeeb: generic Mirror, Foot, Fresh, Proper, Box, batch 1) ====

/-! par-c1 (Job C1): generic leave Mirror. Footprints (Gate.controls/wires, AllAT/AllW, NoMake), freshness by zero sets
(Safe), proper, the fixed-segment bitChecks over j in [1,21], and `Partial.leave_inverts` (replaces the per-block
`Leave{s}Mirror.inverts`). Sits after par-b's Partial sections; needs dadon's GateMirror lemma sections (moved from Roundtrip8ad0 to
PrizeHighBankJoin right after the GateMirror core). -/

section
namespace ECDSAAdd.Entrant.StairPacket.GateMirror
def Gate.wires : Gate → List Wire
  | .x t => [t] | .cx a t => [a,t] | .ccx a b t => [a,b,t] | .make a b t => [a,b,t] | .pop a b t => [a,b,t]
end ECDSAAdd.Entrant.StairPacket.GateMirror
end



/-! par-c1: gate footprints of the parametric leave. `AllAT A T gs`: every control of every gate satisfies
`A` and every target satisfies `T`; `AllW P` (all operands satisfy `P`) is `AllAT P P`. `NoMake gs`: no gate
of `gs` is a `make`. -/

section

namespace ECDSAAdd.Entrant.StairPacket.GateMirror
def Gate.controls : Gate → List Wire
  | .x _ => [] | .cx a _ => [a] | .ccx a b _ => [a,b] | .make a b _ => [a,b] | .pop a b _ => [a,b]
theorem Gate.wires_eq (g : Gate) : g.wires = g.controls ++ [target g] := by cases g <;> rfl
end ECDSAAdd.Entrant.StairPacket.GateMirror

namespace ECDSAAdd.Entrant.StairPacket.Partial
open GateMirror
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

def AllAT (A T : Wire → Prop) (gs : List Gate) : Prop := ∀ g ∈ gs, (∀ q ∈ g.controls, A q) ∧ T (target g)
/-- Every operand of every gate of `gs` satisfies `P`. -/
def AllW (P : Wire → Prop) (gs : List Gate) : Prop := ∀ g ∈ gs, ∀ q ∈ g.wires, P q
def NoMake (gs : List Gate) : Prop := ∀ g ∈ gs, NeedsZero g = false

theorem allW_of_allAT {P : Wire → Prop} {gs : List Gate} (h : AllAT P P gs) : AllW P gs := by
  intro g hg q hq
  rw [Gate.wires_eq, List.mem_append, List.mem_singleton] at hq
  rcases hq with hq|rfl
  exacts [(h g hg).1 q hq, (h g hg).2]

theorem allAT_nil {A T : Wire → Prop} : AllAT A T [] := by intro g hg; cases hg
theorem allAT_append {A T : Wire → Prop} {a b : List Gate} (ha : AllAT A T a) (hb : AllAT A T b) :
    AllAT A T (a ++ b) := by
  intro g hg; rcases List.mem_append.mp hg with h|h
  exacts [ha g h, hb g h]
theorem allAT_cons {A T : Wire → Prop} {g : Gate} {gs : List Gate} (hg : (∀ q ∈ g.controls, A q) ∧ T (target g))
    (hs : AllAT A T gs) : AllAT A T (g :: gs) := by
  intro k hk; rcases List.mem_cons.mp hk with rfl|h
  exacts [hg, hs k h]
theorem allAT_flatMap {α} {A T : Wire → Prop} (f : α → List Gate) (xs : List α) (h : ∀ x ∈ xs, AllAT A T (f x)) :
    AllAT A T (xs.flatMap f) := by
  intro g hg; obtain ⟨x, hx, hgx⟩ := List.mem_flatMap.mp hg; exact h x hx g hgx
theorem allAT_map {α} {A T : Wire → Prop} (f : α → Gate) (xs : List α)
    (h : ∀ x ∈ xs, (∀ q ∈ (f x).controls, A q) ∧ T (target (f x))) : AllAT A T (xs.map f) := by
  intro g hg; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hg; exact h x hx

theorem noMake_nil : NoMake [] := by intro g hg; cases hg
theorem noMake_append {a b : List Gate} (ha : NoMake a) (hb : NoMake b) : NoMake (a ++ b) := by
  intro g hg; rcases List.mem_append.mp hg with h|h
  exacts [ha g h, hb g h]
theorem noMake_flatMap {α} (f : α → List Gate) (xs : List α) (h : ∀ x ∈ xs, NoMake (f x)) : NoMake (xs.flatMap f) := by
  intro g hg; obtain ⟨x, hx, hgx⟩ := List.mem_flatMap.mp hg; exact h x hx g hgx
theorem noMake_map {α} (f : α → Gate) (xs : List α) (h : ∀ x ∈ xs, NeedsZero (f x) = false) : NoMake (xs.map f) := by
  intro g hg; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hg; exact h x hx


theorem ok_x {A T : Wire → Prop} {t : Wire} (ht : T t) : (∀ q ∈ (Gate.x t).controls, A q) ∧ T (target (.x t)) :=
  ⟨fun q hq => by simp [Gate.controls] at hq, ht⟩
theorem ok_cx {A T : Wire → Prop} {a t : Wire} (ha : A a) (ht : T t) :
    (∀ q ∈ (Gate.cx a t).controls, A q) ∧ T (target (.cx a t)) :=
  ⟨fun q hq => by simp only [Gate.controls, List.mem_singleton] at hq; exact hq ▸ ha, ht⟩
theorem ok_ccx {A T : Wire → Prop} {a b t : Wire} (ha : A a) (hb : A b) (ht : T t) :
    (∀ q ∈ (Gate.ccx a b t).controls, A q) ∧ T (target (.ccx a b t)) :=
  ⟨fun q hq => by simp only [Gate.controls, List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl <;> assumption, ht⟩
theorem ok_make {A T : Wire → Prop} {a b t : Wire} (ha : A a) (hb : A b) (ht : T t) :
    (∀ q ∈ (Gate.make a b t).controls, A q) ∧ T (target (.make a b t)) :=
  ⟨fun q hq => by simp only [Gate.controls, List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl <;> assumption, ht⟩
theorem ok_pop {A T : Wire → Prop} {a b t : Wire} (ha : A a) (hb : A b) (ht : T t) :
    (∀ q ∈ (Gate.pop a b t).controls, A q) ∧ T (target (.pop a b t)) :=
  ⟨fun q hq => by simp only [Gate.controls, List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl <;> assumption, ht⟩

/-! Gadgets. Hypothesis convention: a wire used only as a control needs `A`; a wire that is ever a target
needs `A q ∧ T q`. -/

theorem allAT_cxsG {A T : Wire → Prop} (q : Wire) (xs : List Wire) (hq : A q) (hx : ∀ x ∈ xs, T x) :
    AllAT A T (cxsG q xs) :=
  allAT_map _ _ (fun x h => ok_cx hq (hx x h))
theorem allAT_xsG {A T : Wire → Prop} (xs : List Wire) (hx : ∀ x ∈ xs, T x) : AllAT A T (xsG xs) :=
  allAT_map _ _ (fun x h => ok_x (hx x h))
theorem allAT_togglesG {A T : Wire → Prop} (c : Wire) (xs : List Wire) (hc : T c) (hx : ∀ x ∈ xs, A x) :
    AllAT A T (togglesG c xs) :=
  allAT_map _ _ (fun x h => ok_cx (hx x h) hc)

theorem allAT_addG {A T : Wire → Prop} : ∀ (ys cs : List Wire) (cin : Wire), (∀ y ∈ ys, A y ∧ T y) →
    (∀ c ∈ cs, A c ∧ T c) → A cin → AllAT A T (addG ys cs cin)
  | y::y'::ys, c::cs, cin, hy, hc, hi => by
    have hy0 := hy y (by simp); have hc0 := hc c (by simp)
    have rest := allAT_addG (y'::ys) cs c (fun q h => hy q (List.mem_cons_of_mem _ h)) (fun q h => hc q (List.mem_cons_of_mem _ h)) hc0.1
    exact allAT_cons (ok_make hy0.1 hi hc0.2) (allAT_append rest (allAT_cons (ok_pop hy0.1 hi hc0.2)
      (allAT_cons (ok_cx hi hy0.2) allAT_nil)))
  | [y], cs, cin, hy, hc, hi => by
    exact allAT_cons (ok_cx hi (hy y (by simp)).2) allAT_nil
  | [], _, _, _, _, _ => by simp only [addG]; exact allAT_nil
  | _::_::_, [], _, _, _, _ => by simp only [addG]; exact allAT_nil

theorem allAT_adjustG {A T : Wire → Prop} (ys cs : List Wire) (cin neg : Wire) (hy : ∀ y ∈ ys, A y ∧ T y)
    (hc : ∀ c ∈ cs, A c ∧ T c) (hi : A cin) (hn : A neg) : AllAT A T (adjustG ys cs cin neg) :=
  allAT_append (allAT_cxsG _ _ hn (fun y h => (hy y h).2))
    (allAT_append (allAT_addG _ _ _ hy hc hi) (allAT_cxsG _ _ hn (fun y h => (hy y h).2)))

theorem allAT_cswapG {A T : Wire → Prop} (c a b : Wire) (hc : A c) (ha : A a ∧ T a) (hb : A b ∧ T b) :
    AllAT A T (cswapG c a b) := by
  exact allAT_cons (ok_cx hb.1 ha.2) (allAT_cons (ok_ccx hc ha.1 hb.2) (allAT_cons (ok_cx hb.1 ha.2) allAT_nil))

theorem allAT_shiftG {A T : Wire → Prop} (c : Wire) (w : Nat → Wire) (d : Nat) (hc : A c) :
    ∀ n, (∀ i, i < n → (A (w i) ∧ T (w i)) ∧ (A (w (i+d)) ∧ T (w (i+d)))) → AllAT A T (shiftG c w d n)
  | 0, _ => allAT_nil
  | n+1, h => allAT_append (allAT_cswapG _ _ _ hc (h n (by omega)).2 (h n (by omega)).1)
      (allAT_shiftG c w d hc n (fun i hi => h i (by omega)))

theorem allAT_stageG {A T : Wire → Prop} (c : Wire) (w : Nat → Wire) (xs : List Wire) (d n : Nat) (hc : A c ∧ T c)
    (hx : ∀ x ∈ xs, A x) (hw : ∀ i, i < n → (A (w i) ∧ T (w i)) ∧ (A (w (i+d)) ∧ T (w (i+d)))) :
    AllAT A T (stageG c w xs d n) :=
  allAT_append (allAT_togglesG _ _ hc.2 hx) (allAT_append (allAT_shiftG _ _ _ hc.1 _ hw) (allAT_togglesG _ _ hc.2 hx))

theorem allAT_digitsG {A T : Wire → Prop} (hot bank : Nat → Wire) (c d : Nat) (hc : A c) (hd : A d) :
    ∀ start n, (∀ i, start ≤ i → i < start + n → A (hot i) ∧ T (bank i) ∧ T (bank (i+1))) →
      AllAT A T (digitsG hot bank c d start n)
  | _, 0, _ => allAT_nil
  | start, n+1, h => by
    have h0 := h start (Nat.le_refl _) (by omega)
    refine allAT_append ?_ (allAT_digitsG hot bank c d hc hd (start+1) n (fun i h1 h2 => h i (by (clear * - h1; omega)) (by omega)))
    exact allAT_cons (ok_ccx h0.1 hc h0.2.1) (allAT_cons (ok_ccx h0.1 hd h0.2.2) allAT_nil)


theorem allAT_toggleG {A T : Wire → Prop} (a : Wire) (o : Option Wire) (ha : T a) (ho : ∀ w, o = some w → A w) :
    AllAT A T (toggleG a o) := by
  cases o with
  | none => exact allAT_nil
  | some w =>
    exact allAT_cons (ok_cx (ho _ rfl) ha) allAT_nil


theorem allAT_chainG {A T : Wire → Prop} (c seq : Nat → Wire) (body : List Gate) (hb : AllAT A T body) :
    ∀ i n, (∀ k, i ≤ k → k ≤ i + n → A (c k) ∧ (i < k → T (c k))) → (∀ k, i ≤ k → k < i + n → A (seq k)) →
      AllAT A T (chainG c seq body i n)
  | _, 0, _, _ => hb
  | i, n+1, hc, hs => by
    have c0 := hc i (Nat.le_refl _) (by omega); have c1 := hc (i+1) (by omega) (by omega)
    have s0 := hs i (Nat.le_refl _) (by omega)
    have t1 := c1.2 (by omega)
    refine allAT_cons ?_ (allAT_append (allAT_chainG c seq body hb (i+1) n
      (fun k h1 h2 => ⟨(hc k (by (clear * - h1; omega)) (by omega)).1, fun _ => (hc k (by omega) (by omega)).2 (by (rename_i om_r0; clear * - om_r0; omega))⟩)
      (fun k h1 h2 => hs k (by (clear * - h1; omega)) (by omega))) (allAT_cons (ok_pop c0.1 s0 t1) allAT_nil))
    exact ok_make c0.1 s0 t1
termination_by _ n => n


theorem allAT_swapsG {A T : Wire → Prop} (ps : List (Wire × Wire)) (hp : ∀ p ∈ ps, (A p.1 ∧ T p.1) ∧ (A p.2 ∧ T p.2)) :
    AllAT A T (swapsG ps) := by
  refine allAT_flatMap _ _ (fun p h => ?_)
  obtain ⟨h1, h2⟩ := hp p h
  exact allAT_cons (ok_cx h1.1 h2.2) (allAT_cons (ok_cx h2.1 h1.2) (allAT_cons (ok_cx h1.1 h2.2) allAT_nil))

/-! The all-operand API `AllW` (used by par-b's footprints). -/

theorem allW_nil {P : Wire → Prop} : AllW P [] := by intro g hg; cases hg
theorem allW_append {P : Wire → Prop} {a b : List Gate} (ha : AllW P a) (hb : AllW P b) :
    AllW P (a ++ b) := by
  intro g hg; rcases List.mem_append.mp hg with h|h
  exacts [ha g h, hb g h]
theorem allW_cons {P : Wire → Prop} {g : Gate} {gs : List Gate} (hg : ∀ q ∈ g.wires, P q)
    (hs : AllW P gs) : AllW P (g :: gs) := by
  intro k hk; rcases List.mem_cons.mp hk with rfl|h
  exacts [hg, hs k h]
theorem allW_append_iff {P : Wire → Prop} {a b : List Gate} : AllW P (a ++ b) ↔ AllW P a ∧ AllW P b :=
  ⟨fun h => ⟨fun g hg => h g (List.mem_append_left _ hg), fun g hg => h g (List.mem_append_right _ hg)⟩,
   fun h => allW_append h.1 h.2⟩
theorem allW_flatMap {α} {P : Wire → Prop} (f : α → List Gate) (xs : List α) (h : ∀ x ∈ xs, AllW P (f x)) :
    AllW P (xs.flatMap f) := by
  intro g hg; obtain ⟨x, hx, hgx⟩ := List.mem_flatMap.mp hg; exact h x hx g hgx
theorem allW_map {α} {P : Wire → Prop} (f : α → Gate) (xs : List α) (h : ∀ x ∈ xs, ∀ q ∈ (f x).wires, P q) :
    AllW P (xs.map f) := by
  intro g hg; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hg; exact h x hx

theorem allW_cxsG {P : Wire → Prop} (q : Wire) (xs : List Wire) (hq : P q) (hx : ∀ x ∈ xs, P x) :
    AllW P (cxsG q xs) := allW_of_allAT (allAT_cxsG q xs hq hx)
theorem allW_xsG {P : Wire → Prop} (xs : List Wire) (hx : ∀ x ∈ xs, P x) : AllW P (xsG xs) :=
  allW_of_allAT (allAT_xsG xs hx)
theorem allW_addG {P : Wire → Prop} (ys cs : List Wire) (cin : Wire) (hy : ∀ y ∈ ys, P y) (hc : ∀ c ∈ cs, P c)
    (hi : P cin) : AllW P (addG ys cs cin) :=
  allW_of_allAT (allAT_addG ys cs cin (fun y h => ⟨hy y h, hy y h⟩) (fun c h => ⟨hc c h, hc c h⟩) hi)
theorem allW_adjustG {P : Wire → Prop} (ys cs : List Wire) (cin neg : Wire) (hy : ∀ y ∈ ys, P y)
    (hc : ∀ c ∈ cs, P c) (hi : P cin) (hn : P neg) : AllW P (adjustG ys cs cin neg) :=
  allW_of_allAT (allAT_adjustG ys cs cin neg (fun y h => ⟨hy y h, hy y h⟩) (fun c h => ⟨hc c h, hc c h⟩) hi hn)
theorem allW_cswapG {P : Wire → Prop} (c a b : Wire) (hc : P c) (ha : P a) (hb : P b) : AllW P (cswapG c a b) :=
  allW_of_allAT (allAT_cswapG c a b hc ⟨ha, ha⟩ ⟨hb, hb⟩)
theorem allW_stageG {P : Wire → Prop} (c : Wire) (w : Nat → Wire) (xs : List Wire) (d n : Nat) (hc : P c)
    (hx : ∀ x ∈ xs, P x) (hw : ∀ i, i < n → P (w i) ∧ P (w (i+d))) : AllW P (stageG c w xs d n) :=
  allW_of_allAT (allAT_stageG c w xs d n ⟨hc, hc⟩ hx (fun i hi => ⟨⟨(hw i hi).1, (hw i hi).1⟩, ⟨(hw i hi).2, (hw i hi).2⟩⟩))
theorem allW_digitsG {P : Wire → Prop} (hot bank : Nat → Wire) (c d : Nat) (hc : P c) (hd : P d) (start n : Nat)
    (h : ∀ i, start ≤ i → i < start + n → P (hot i) ∧ P (bank i) ∧ P (bank (i+1))) :
    AllW P (digitsG hot bank c d start n) :=
  allW_of_allAT (allAT_digitsG hot bank c d hc hd start n h)
theorem allW_chainG {P : Wire → Prop} (c seq : Nat → Wire) (body : List Gate) (hb : AllW P body) (i n : Nat)
    (hc : ∀ k, i ≤ k → k ≤ i + n → P (c k)) (hs : ∀ k, i ≤ k → k < i + n → P (seq k)) :
    AllW P (chainG c seq body i n) := by
  intro g hg
  have hb' : AllAT P P body := fun k hk => ⟨fun q hq => hb k hk q (by rw [Gate.wires_eq]; exact List.mem_append_left _ hq),
    hb k hk _ (by rw [Gate.wires_eq]; exact List.mem_append_right _ (List.mem_singleton_self _))⟩
  exact allW_of_allAT (allAT_chainG c seq body hb' i n (fun k h1 h2 => ⟨hc k h1 h2, fun _ => hc k h1 h2⟩) hs) g hg
theorem allW_swapsG {P : Wire → Prop} (ps : List (Wire × Wire)) (hp : ∀ p ∈ ps, P p.1 ∧ P p.2) :
    AllW P (swapsG ps) :=
  allW_of_allAT (allAT_swapsG ps (fun p h => ⟨⟨(hp p h).1, (hp p h).1⟩, ⟨(hp p h).2, (hp p h).2⟩⟩))

/-! No `make` in the frame gadgets. -/

theorem noMake_cxsG (q : Wire) (xs : List Wire) : NoMake (cxsG q xs) := noMake_map _ _ (fun _ _ => rfl)
theorem noMake_xsG (xs : List Wire) : NoMake (xsG xs) := noMake_map _ _ (fun _ _ => rfl)
theorem noMake_togglesG (c : Wire) (xs : List Wire) : NoMake (togglesG c xs) := noMake_map _ _ (fun _ _ => rfl)
theorem noMake_cswapG (c a b : Wire) : NoMake (cswapG c a b) := by
  intro g hg; simp only [cswapG, List.mem_cons, List.not_mem_nil, or_false] at hg; rcases hg with rfl|rfl|rfl <;> rfl
theorem noMake_shiftG (c : Wire) (w : Nat → Wire) (d : Nat) : ∀ n, NoMake (shiftG c w d n)
  | 0 => noMake_nil
  | n+1 => noMake_append (noMake_cswapG _ _ _) (noMake_shiftG c w d n)
theorem noMake_stageG (c : Wire) (w : Nat → Wire) (xs : List Wire) (d n : Nat) : NoMake (stageG c w xs d n) :=
  noMake_append (noMake_togglesG _ _) (noMake_append (noMake_shiftG _ _ _ _) (noMake_togglesG _ _))
theorem noMake_digitsG (hot bank : Nat → Wire) (c d : Nat) : ∀ start n, NoMake (digitsG hot bank c d start n)
  | _, 0 => noMake_nil
  | start, n+1 => noMake_append (by intro g hg; simp only [clearG, List.mem_cons, List.not_mem_nil, or_false] at hg; rcases hg with rfl|rfl <;> rfl)
      (noMake_digitsG hot bank c d (start+1) n)
theorem noMake_toggleG (a : Wire) (o : Option Wire) : NoMake (toggleG a o) := by
  cases o with
  | none => exact noMake_nil
  | some w => intro g hg; simp only [toggleG, List.mem_cons, List.not_mem_nil, or_false] at hg; subst hg; rfl
theorem noMake_swapsG (ps : List (Wire × Wire)) : NoMake (swapsG ps) :=
  noMake_flatMap _ _ (fun p _ => by intro g hg; simp only [swapG, List.mem_cons, List.not_mem_nil, or_false] at hg; rcases hg with rfl|rfl|rfl <;> rfl)

end ECDSAAdd.Entrant.StairPacket.Partial

end


/-! par-c1: freshness of `make` targets along a mirror-op list (the `Ready` premise of `GateMirror.invert`),
tracked through zero sets: `Safe gs Z Z'` says that from any state zero on `Z`, every `make` of `gs` finds its
target zero and the end state (run on the empty tape) is zero on `Z'`. -/

section

namespace ECDSAAdd.Entrant.StairPacket.Partial
open GateMirror
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

def ZeroOn (s : State) (Z : Wire → Prop) : Prop := ∀ q, Z q → s.basis q = false

def Safe (gs : List Gate) (Z Z' : Wire → Prop) : Prop :=
  ∀ s, ZeroOn s Z → Ready s gs ∧ ZeroOn (run (GateMirror.forward gs) [] s) Z'

theorem transition_basis (g : Gate) (s : State) : ∃ v, (transition g s).basis = writeBit s.basis (target g) v := by
  cases g with
  | x t => exact ⟨_, rfl⟩
  | cx a t => exact ⟨_, rfl⟩
  | ccx a b t => exact ⟨_, rfl⟩
  | make a b t => exact ⟨_, rfl⟩
  | pop a b t => exact ⟨false, rfl⟩

theorem transition_ne (g : Gate) (s : State) (q : Wire) (h : q ≠ target g) :
    (transition g s).basis q = s.basis q := by
  obtain ⟨v, hv⟩ := transition_basis g s
  rw [hv]; unfold writeBit Function.update; rw [dif_neg h]

theorem transition_pop (a b t : Wire) (s : State) : (transition (.pop a b t) s).basis t = false := by
  show writeBit s.basis t false t = false
  unfold writeBit Function.update; rw [dif_pos rfl]

theorem run_forward_cons (g : Gate) (gs : List Gate) (s : State) :
    run (GateMirror.forward (g::gs)) [] s = run (GateMirror.forward gs) [] (transition g s) := by
  change run ([front g] ++ GateMirror.forward gs) [] s = _
  rw [run_append]; simp only [List.drop_nil, List.take_nil]; rfl

theorem run_forward_append (a b : List Gate) (s : State) :
    run (GateMirror.forward (a++b)) [] s = run (GateMirror.forward b) [] (run (GateMirror.forward a) [] s) := by
  rw [fwAppend, run_append]; simp

theorem safe_nil {Z : Wire → Prop} : Safe [] Z Z := fun _ h => ⟨trivial, h⟩

theorem safe_mono {gs : List Gate} {Z Z' Y Y' : Wire → Prop} (h : Safe gs Z Z') (hy : ∀ q, Z q → Y q)
    (hy' : ∀ q, Y' q → Z' q) : Safe gs Y Y' :=
  fun s hs => let r := h s (fun q hq => hs q (hy q hq)); ⟨r.1, fun q hq => r.2 q (hy' q hq)⟩

theorem safe_append {a b : List Gate} {Z Z1 Z2 : Wire → Prop} (ha : Safe a Z Z1) (hb : Safe b Z1 Z2) :
    Safe (a++b) Z Z2 := by
  intro s hs
  obtain ⟨ra, za⟩ := ha s hs
  obtain ⟨rb, zb⟩ := hb _ za
  exact ⟨ready_append a b s ra rb, by rw [run_forward_append]; exact zb⟩

/-- Zero set after one gate: a `pop` zeroes its target, any other gate forgets it. -/
def stepZ (g : Gate) (Z : Wire → Prop) : Wire → Prop :=
  fun q => (WritesZero g = true ∧ q = target g) ∨ (q ≠ target g ∧ Z q)

theorem safe_cons {g : Gate} {gs : List Gate} {Z Z' : Wire → Prop} (hf : NeedsZero g = true → Z (target g))
    (hs : Safe gs (stepZ g Z) Z') : Safe (g::gs) Z Z' := by
  intro s hz
  have fr : Fresh s g := by
    cases g with
    | make a b t => exact hz _ (hf rfl)
    | _ => trivial
  have z1 : ZeroOn (transition g s) (stepZ g Z) := by
    intro q hq
    rcases hq with ⟨hw, rfl⟩ | ⟨hne, hq⟩
    · cases g <;> simp [WritesZero] at hw
      exact transition_pop _ _ _ _
    · rw [transition_ne g s q hne]; exact hz q hq
  obtain ⟨r, z⟩ := hs _ z1
  exact ⟨⟨fr, r⟩, by rw [run_forward_cons]; exact z⟩

/-- Frame: no `make`, and every target outside `Z` (or a `pop`). -/
theorem safe_frame {Z : Wire → Prop} : ∀ {gs : List Gate}, NoMake gs → (∀ g ∈ gs, WritesZero g = false → ¬ Z (target g)) →
    Safe gs Z Z
  | [], _, _ => safe_nil
  | g::gs, nm, ht => by
    refine safe_cons (fun h => by rw [nm g (by simp)] at h; cases h) (safe_mono (safe_frame (fun k hk => nm k (by simp [hk]))
      (fun k hk => ht k (by simp [hk]))) (fun q hq => ?_) (fun q h => h))
    by_cases hw : WritesZero g = true
    · by_cases e : q = target g
      · exact Or.inl ⟨hw, e⟩
      · exact Or.inr ⟨e, hq⟩
    · have hn := ht g (by simp) (by simpa using hw)
      exact Or.inr ⟨fun e => hn (e ▸ hq), hq⟩

theorem safe_frame' {Z : Wire → Prop} {gs : List Gate} (nm : NoMake gs) (ht : AllAT (fun _ => True) (fun q => ¬ Z q) gs) :
    Safe gs Z Z :=
  safe_frame nm (fun g hg _ => (ht g hg).2)

/-- One `make` whose target is in `Z`, then `Z` minus that target. -/
theorem safe_make {a b t : Wire} {Z : Wire → Prop} (h : Z t) : Safe [.make a b t] Z (fun q => q ≠ t ∧ Z q) :=
  safe_cons (fun _ => h) (safe_mono safe_nil (fun _ hq => hq) (fun _ hq => Or.inr hq))

theorem safe_pop {a b t : Wire} {Z : Wire → Prop} : Safe [.pop a b t] Z (fun q => q = t ∨ Z q) :=
  safe_cons (fun h => by cases h) (safe_mono safe_nil (fun q hq => hq) (fun q hq => by
    by_cases e : q = t
    · exact Or.inl ⟨rfl, e⟩
    · rcases hq with h'|h'
      · exact absurd h' e
      · exact Or.inr ⟨e, h'⟩))

theorem safe_single_frame {g : Gate} {Z : Wire → Prop} (hm : NeedsZero g = false) (ht : ¬ Z (target g)) : Safe [g] Z Z :=
  safe_frame (fun k hk => by simp at hk; subst hk; exact hm) (fun k hk _ => by simp at hk; subst hk; exact ht)

/-! Gadgets with `make`. -/

theorem safe_addG : ∀ (ys cs : List Wire) (cin : Wire) (Z : Wire → Prop),
    (∀ c ∈ cs, Z c) → cs.Nodup → (∀ y ∈ ys, ¬ Z y) → Safe (addG ys cs cin) Z Z
  | y::y'::ys, c::cs, cin, Z, hc, hn, hy => by
    have hcZ := hc c (by simp)
    have hc' : c ∉ cs := (List.nodup_cons.mp hn).1
    have inner := safe_addG (y'::ys) cs c (fun q => q ≠ c ∧ Z q)
      (fun q hq => ⟨fun e => hc' (e ▸ hq), hc q (by simp [hq])⟩) (List.nodup_cons.mp hn).2
      (fun q hq h => hy q (by simp [hq]) h.2)
    have hyZ := hy y (by simp)
    have hyc : y ≠ c := fun e => hyZ (e ▸ hcZ)
    show Safe ([.make y cin c] ++ (addG (y'::ys) cs c ++ ([.pop y cin c] ++ [.cx cin y]))) Z Z
    refine safe_append (safe_make hcZ) (safe_append inner (safe_append safe_pop
      (safe_mono (safe_single_frame rfl ?_) (fun q h => h) (fun q hq => ?_))))
    · rintro (h|h); exacts [hyc h, hyZ h.2]
    · by_cases e : q = c
      · exact Or.inl e
      · exact Or.inr ⟨e, hq⟩
  | [y], cs, cin, Z, _, _, hy => safe_single_frame rfl (hy y (by simp))
  | [], _, _, _, _, _, _ => by simp only [addG]; exact safe_nil
  | _::_::_, [], _, _, _, _, _ => by simp only [addG]; exact safe_nil

/-- The set left to the body of an AND chain: `Z` minus the chain carries `c (i+1) .. c (i+n)`. -/
def chainZ (c : Nat → Wire) (i n : Nat) (Z : Wire → Prop) : Wire → Prop :=
  fun q => Z q ∧ ∀ k, i < k → k ≤ i + n → q ≠ c k

theorem safe_chainG (c seq : Nat → Wire) (body : List Gate) : ∀ (i n : Nat) (Z : Wire → Prop),
    (∀ k, i < k → k ≤ i + n → Z (c k)) →
    (∀ k k', i < k → k ≤ i + n → i < k' → k' ≤ i + n → c k = c k' → k = k') →
    Safe body (chainZ c i n Z) (chainZ c i n Z) → Safe (chainG c seq body i n) Z Z
  | i, 0, Z, _, _, hb => safe_mono hb (fun q hq => hq.1) (fun q hq => ⟨hq, fun k h1 h2 => by omega⟩)
  | i, n+1, Z, hz, hinj, hb => by
    have h1 := hz (i+1) (by omega) (by omega)
    have inner := safe_chainG c seq body (i+1) n (fun q => q ≠ c (i+1) ∧ Z q)
      (fun k a b => ⟨fun e => by have := hinj k (i+1) (by (clear * - a; omega)) (by omega) (by (clear * -; omega)) (by (clear * -; omega)) e; omega,
        hz k (by (clear * - a; omega)) (by omega)⟩)
      (fun k k' a b a' b' e => hinj k k' (by (clear * - a; omega)) (by (clear * - b; omega)) (by (clear * - a'; omega)) (by (clear * - b'; omega)) e)
      (safe_mono hb (fun q hq => ⟨⟨hq.2 (i+1) (by omega) (by omega), hq.1⟩, fun k a b => hq.2 k (by (clear * - a; omega)) (by omega)⟩)
        (fun q hq => ⟨hq.1.2, fun k a b => by
          by_cases e : k = i+1
          · subst e; exact hq.1.1
          · exact hq.2 k (by omega) (by omega)⟩))
    show Safe ([.make (c i) (seq i) (c (i+1))] ++ (chainG c seq body (i+1) n ++ [.pop (c i) (seq i) (c (i+1))])) Z Z
    refine safe_append (safe_make h1) (safe_append inner (safe_mono safe_pop (fun q h => h) (fun q hq => ?_)))
    by_cases e : q = c (i+1)
    · exact Or.inl e
    · exact Or.inr ⟨e, hq⟩


end ECDSAAdd.Entrant.StairPacket.Partial

end


/-! par-c1: `proper` (no control equals its target) for every gate of the leave gadgets. -/

section

namespace ECDSAAdd.Entrant.StairPacket.Partial
open GateMirror
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

def Proper (gs : List Gate) : Prop := ∀ g ∈ gs, proper g = true

theorem proper_nil : Proper [] := by intro g hg; cases hg
theorem proper_append {a b : List Gate} (ha : Proper a) (hb : Proper b) : Proper (a ++ b) := by
  intro g hg; rcases List.mem_append.mp hg with h|h
  exacts [ha g h, hb g h]
theorem proper_cons {g : Gate} {gs : List Gate} (hg : proper g = true) (hs : Proper gs) : Proper (g :: gs) := by
  intro k hk; rcases List.mem_cons.mp hk with rfl|h
  exacts [hg, hs k h]
theorem proper_map {α} (f : α → Gate) (xs : List α) (h : ∀ x ∈ xs, proper (f x) = true) : Proper (xs.map f) := by
  intro g hg; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hg; exact h x hx
theorem proper_flatMap {α} (f : α → List Gate) (xs : List α) (h : ∀ x ∈ xs, Proper (f x)) : Proper (xs.flatMap f) := by
  intro g hg; obtain ⟨x, hx, hgx⟩ := List.mem_flatMap.mp hg; exact h x hx g hgx

theorem pr_cx {a t : Wire} (h : a ≠ t) : proper (.cx a t) = true := decide_eq_true h
theorem pr_ccx {a b t : Wire} (ha : a ≠ t) (hb : b ≠ t) : proper (.ccx a b t) = true := decide_eq_true ⟨ha, hb⟩
theorem pr_make {a b t : Wire} (ha : a ≠ t) (hb : b ≠ t) : proper (.make a b t) = true := decide_eq_true ⟨ha, hb⟩
theorem pr_pop {a b t : Wire} (ha : a ≠ t) (hb : b ≠ t) : proper (.pop a b t) = true := decide_eq_true ⟨ha, hb⟩

theorem proper_cxsG (q : Wire) (xs : List Wire) (h : ∀ x ∈ xs, q ≠ x) : Proper (cxsG q xs) :=
  proper_map _ _ (fun x hx => pr_cx (h x hx))
theorem proper_xsG (xs : List Wire) : Proper (xsG xs) := proper_map _ _ (fun _ _ => rfl)
theorem proper_togglesG (c : Wire) (xs : List Wire) (h : ∀ x ∈ xs, x ≠ c) : Proper (togglesG c xs) :=
  proper_map _ _ (fun x hx => pr_cx (h x hx))

theorem proper_addG : ∀ (ys cs : List Wire) (cin : Wire), (∀ y ∈ ys, y ∉ cs ∧ y ≠ cin) → cin ∉ cs → cs.Nodup →
    Proper (addG ys cs cin)
  | y::y'::ys, c::cs, cin, hy, hi, hn => by
    have hy0 := hy y (by simp)
    have hyc : y ≠ c := fun e => hy0.1 (by simp [e])
    have hic : cin ≠ c := fun e => hi (by simp [e])
    have inner := proper_addG (y'::ys) cs c (fun q hq => ⟨fun h => (hy q (by simp [hq])).1 (by simp [h]),
      fun e => (hy q (by simp [hq])).1 (by simp [e])⟩) (List.nodup_cons.mp hn).1 (List.nodup_cons.mp hn).2
    exact proper_cons (pr_make hyc hic) (proper_append inner (proper_cons (pr_pop hyc hic)
      (proper_cons (pr_cx (Ne.symm hy0.2)) proper_nil)))
  | [y], cs, cin, hy, _, _ => proper_cons (pr_cx (Ne.symm (hy y (by simp)).2)) proper_nil
  | [], _, _, _, _, _ => by simp only [addG]; exact proper_nil
  | _::_::_, [], _, _, _, _ => by simp only [addG]; exact proper_nil

theorem proper_adjustG (ys cs : List Wire) (cin neg : Wire) (hy : ∀ y ∈ ys, y ∉ cs ∧ y ≠ cin ∧ y ≠ neg)
    (hi : cin ∉ cs) (hn : cs.Nodup) : Proper (adjustG ys cs cin neg) :=
  proper_append (proper_cxsG _ _ (fun y h => Ne.symm (hy y h).2.2))
    (proper_append (proper_addG _ _ _ (fun y h => ⟨(hy y h).1, (hy y h).2.1⟩) hi hn)
      (proper_cxsG _ _ (fun y h => Ne.symm (hy y h).2.2)))

theorem proper_cswapG {c a b : Wire} (hab : a ≠ b) (hcb : c ≠ b) : Proper (cswapG c a b) :=
  proper_cons (pr_cx (Ne.symm hab)) (proper_cons (pr_ccx hcb hab) (proper_cons (pr_cx (Ne.symm hab)) proper_nil))

theorem proper_shiftG (c : Wire) (w : Nat → Wire) (d : Nat) :
    ∀ n, (∀ i, i < n → w (i+d) ≠ w i ∧ c ≠ w i) → Proper (shiftG c w d n)
  | 0, _ => proper_nil
  | n+1, h => proper_append (proper_cswapG (h n (by omega)).1 (h n (by omega)).2)
      (proper_shiftG c w d n (fun i hi => h i (by omega)))

theorem proper_stageG (c : Wire) (w : Nat → Wire) (xs : List Wire) (d n : Nat) (hx : ∀ x ∈ xs, x ≠ c)
    (hw : ∀ i, i < n → w (i+d) ≠ w i ∧ c ≠ w i) : Proper (stageG c w xs d n) :=
  proper_append (proper_togglesG _ _ hx) (proper_append (proper_shiftG _ _ _ _ hw) (proper_togglesG _ _ hx))

theorem proper_digitsG (hot bank : Nat → Wire) (c d : Nat) :
    ∀ start n, (∀ i, start ≤ i → i < start + n → hot i ≠ bank i ∧ c ≠ bank i ∧ hot i ≠ bank (i+1) ∧ d ≠ bank (i+1)) →
      Proper (digitsG hot bank c d start n)
  | _, 0, _ => proper_nil
  | start, n+1, h => by
    have h0 := h start (Nat.le_refl _) (by omega)
    exact proper_append (proper_cons (pr_ccx h0.1 h0.2.1) (proper_cons (pr_ccx h0.2.2.1 h0.2.2.2) proper_nil))
      (proper_digitsG hot bank c d (start+1) n (fun i h1 h2 => h i (by (clear * - h1; omega)) (by omega)))


theorem proper_toggleG (a : Wire) (o : Option Wire) (h : ∀ w, o = some w → w ≠ a) : Proper (toggleG a o) := by
  cases o with
  | none => exact proper_nil
  | some w => exact proper_cons (pr_cx (h w rfl)) proper_nil


theorem proper_chainG (c seq : Nat → Wire) (body : List Gate) (hb : Proper body) :
    ∀ i n, (∀ k, i ≤ k → k < i + n → c k ≠ c (k+1) ∧ seq k ≠ c (k+1)) → Proper (chainG c seq body i n)
  | _, 0, _ => hb
  | i, n+1, h => by
    have h0 := h i (Nat.le_refl _) (by omega)
    exact proper_cons (pr_make h0.1 h0.2) (proper_append (proper_chainG c seq body hb (i+1) n
      (fun k h1 h2 => h k (by (clear * - h1; omega)) (by omega))) (proper_cons (pr_pop h0.1 h0.2) proper_nil))
termination_by _ n => n


theorem proper_swapsG (ps : List (Wire × Wire)) (h : ∀ p ∈ ps, p.1 ≠ p.2) : Proper (swapsG ps) :=
  proper_flatMap _ _ (fun p hp => proper_cons (pr_cx (h p hp)) (proper_cons (pr_cx (Ne.symm (h p hp)))
    (proper_cons (pr_cx (h p hp)) proper_nil)))

end ECDSAAdd.Entrant.StairPacket.Partial

end


/-! par-c1: generic leave Mirror, part 1. The leave split at dadon's checkpoints and the zero masks of the
freshness chain. Fixed segments are checked by `bitCheck` (Fixed.lean); the far zero regions (scratch above 1597,
carry pool) are bits of the same masks. -/

section

namespace ECDSAAdd.Entrant.StairPacket.Partial
open GateMirror
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

/-! Splits. `leaveHeadOps` ends after the low store's sign close (dadon's `core` checkpoint, cut 27);
`leaveMidOps` runs to the close (dadon's `post` checkpoint, cut 33). -/




/-! Masks. `Zm m q`: bit `q` of `m` is set. -/

def Zm (m : Nat) (q : Nat) : Prop := m.testBit q = true

theorem testBit_interval (lo w q : Nat) : (interval lo w).testBit q = true ↔ lo ≤ q ∧ q < lo + w := by
  simp only [interval, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, Bool.and_eq_true, decide_eq_true_eq]
  ((try unfold Wire at *); omega)
theorem testBit_maskSites (ws : List Wire) (q : Nat) : (maskSites ws).testBit q = true ↔ q ∈ ws := by
  induction ws with
  | nil => simp [maskSites]
  | cons a as ih =>
    change (addBit (maskSites as) a).testBit q = true ↔ _
    rw [add_bit, Bool.or_eq_true, ih, decide_eq_true_iff, List.mem_cons]
theorem zm_or (a b : Nat) (q : Nat) : Zm (a ||| b) q ↔ Zm a q ∨ Zm b q := by
  unfold Zm; rw [Nat.testBit_or, Bool.or_eq_true]
theorem zm_sites (ws : List Wire) (q : Nat) : Zm (maskSites ws) q ↔ q ∈ ws := testBit_maskSites ws q



/-! Constant zero lists between the fixed segments (`checked` lists, identical at all blocks). -/

def cA : List Wire := List.range' 1561 15 ++ List.range' 1577 13 ++ [1597]
def cB : List Wire := List.range' 1577 13 ++ [1597]
def cC : List Wire := List.range' 1557 19 ++ List.range' 1577 13 ++ [1597]
def cK : List Wire := 1559 :: cA
/-- dadon's `core` wires at the head's end. -/
def coreW : List Wire := [1560, 1576, 1596, 1613, 1614]

theorem mem_cA (q : Nat) : q ∈ cA ↔ (1561 ≤ q ∧ q < 1576) ∨ (1577 ≤ q ∧ q < 1590) ∨ q = 1597 := by
  simp only [cA, List.mem_append, List.mem_range'_1, List.mem_singleton]
  ((try unfold Wire at *); omega)
theorem mem_cC (q : Nat) : q ∈ cC ↔ (1557 ≤ q ∧ q < 1576) ∨ (1577 ≤ q ∧ q < 1590) ∨ q = 1597 := by
  simp only [cC, List.mem_append, List.mem_range'_1, List.mem_singleton]
  ((try unfold Wire at *); omega)
theorem mem_cK (q : Nat) : q ∈ cK ↔ q = 1559 ∨ (1561 ≤ q ∧ q < 1576) ∨ (1577 ≤ q ∧ q < 1590) ∨ q = 1597 := by
  unfold cK; rw [List.mem_cons, mem_cA]
theorem mem_coreW (q : Nat) : q ∈ coreW ↔ q = 1560 ∨ q = 1576 ∨ q = 1596 ∨ q = 1613 ∨ q = 1614 := by
  simp only [coreW, List.mem_cons, List.not_mem_nil, or_false]

/-! From a `bitCheck` to `Safe` and `Proper`. -/

theorem safe_bit {gs : List Gate} {pre post : Nat} (hc : bitCheck gs post = some pre) :
    Safe gs (Zm pre) (Zm post) ∧ Proper gs :=
  ⟨fun s hs => let r := bit_sound gs s pre post hc hs; ⟨r.2.1, r.2.2⟩,
   fun g hg => (bit_sound gs ⟨false, fun _ => false⟩ pre post hc (fun _ _ => rfl)).1 g hg⟩

/-- A list without `make` is always fresh-ready (its end zero set can be dropped). -/
theorem safe_drop : ∀ {gs : List Gate} {Z : Wire → Prop}, NoMake gs → Safe gs Z (fun _ => False)
  | [], _, _ => fun s _ => ⟨trivial, fun _ h => h.elim⟩
  | g::gs, _, nm => safe_cons (fun h => by rw [nm g (by simp)] at h; cases h) (safe_drop (fun k hk => nm k (by simp [hk])))

/-- Linear facts about the rail of a window block (and the closed forms of its derived wires). -/
theorem rail_win {s : Nat} (h1 : 90 ≤ s) (h2 : s ≤ 390) :
    railP s ≤ 258 ∧ sbP s + 47 ≤ railP s ∧ railP s ≤ 2 * sbP s + 1 ∧ 61 ≤ sbP s ∧ sbP s ≤ 211 ∧
    sbP (s+15) + 7 ≤ sbP s ∧ sbP s ≤ sbP (s+15) + 8 ∧ railP (s+15) ≤ railP s ∧
    railP (s+15) ≤ 2 * sbP (s+15) + 1 ∧ sbP (s+15) + 50 ≤ railP (s+15) ∧
    wpP s + sbP s + 16 = railP s ∧ wpP (s+15) + sbP (s+15) + 16 = railP (s+15) ∧
    e0P s = 1574 + sbP s ∧ e0P (s+15) = 1574 + sbP (s+15) ∧ bTopP s = 785 + railP s ∧
    bTopP (s+15) = 785 + railP (s+15) ∧ a0P s = s + sbP s + 32 ∧ b0P s = 787 + sbP s ∧
    lowsP s = 18 + sbP (s+15) - sbP s ∧ 2 * sbP s + s ≤ 513 ∧ 512 ≤ 2 * sbP s + s := by
  unfold wpP e0P bTopP a0P b0P lowsP railP sbP
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (try split_ifs) <;> omega

end ECDSAAdd.Entrant.StairPacket.Partial

end


/-! par-c1: fixed leave segments: one `bitCheck` per segment over the window blocks `j ∈ [1,21]` (each evaluates
only its own segment, at most 150 gates, never a whole leave; ~1 s of kernel time for all 19 blocks of the largest). -/

section

namespace ECDSAAdd.Entrant.StairPacket.Partial
open GateMirror
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false


end ECDSAAdd.Entrant.StairPacket.Partial

end


/-! par-c1: generic leave Mirror, part 2. Layout facts of the window blocks (symbolic `s`, `90 ≤ s ≤ 390`),
freshness and `proper` for the variable segments of the head (adjust, barrel, join). -/

section

namespace ECDSAAdd.Entrant.StairPacket.Partial
open GateMirror
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false







theorem tags_range : ∀ i, i < 16 → 1556 ≤ tagsP.getD i 0 ∧ tagsP.getD i 0 ≤ 1576 := by decide

/-! Stage 1: the adjust (bank-wide sign fan-out and AND-chain add into the carry pool), on `far1M`. -/


/-! Stage 2: barrel, join (frames on `far2M`). -/




end ECDSAAdd.Entrant.StairPacket.Partial

end


/-! par-c1: generic leave Mirror, part 3. The head chain, the mid part (low store, StoreMapped, low close) and the
close, then the generic replacement of dadon's per-block `Leave{s}Mirror.inverts`. -/

section

namespace ECDSAAdd.Entrant.StairPacket.Partial
open GateMirror
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false



/-! The head: fixed segments by `bitCheck`, variable ones generic. -/


/-! The mid part runs on `midZ`: the carries `1559..1597` and the scratch `1613 .. e0-1`. -/



theorem safe_app (Z : Wire → Prop) {a b : List Gate} (ha : Safe a Z Z) (hb : Safe b Z Z) : Safe (a ++ b) Z Z :=
  safe_append ha hb

/-- A literal frame list: no `make`, every target outside `Z`. -/
theorem safe_lit {Z : Wire → Prop} {gs : List Gate} (nm : NoMake gs) (ht : ∀ g ∈ gs, ¬ Z (target g)) : Safe gs Z Z :=
  safe_frame nm (fun g hg _ => ht g hg)


end ECDSAAdd.Entrant.StairPacket.Partial

end


/-! par-c1: generic leave Mirror, part 4. StoreMapped, the low close, the close; then the generic
`leave_inverts` (replaces dadon's per-block `Leave{s}Mirror.inverts`, about 4.2k lines per block). -/

section

namespace ECDSAAdd.Entrant.StairPacket.Partial
open GateMirror
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

theorem safe_then {a b : List Gate} {Z : Wire → Prop} (M : Wire → Prop) (ha : Safe a Z M) (hb : Safe b M M) :
    Safe (a ++ b) Z M := safe_append ha hb




end ECDSAAdd.Entrant.StairPacket.Partial

end


/-! par-c1: generic leave Mirror, part 5. The close and the generic `leave_inverts`. -/

section

namespace ECDSAAdd.Entrant.StairPacket.Partial
open GateMirror
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false



/-! The generic Mirror. -/


attribute [local irreducible]
  GateMirror.Ready


end ECDSAAdd.Entrant.StairPacket.Partial

end

section
namespace ECDSAAdd.Entrant.StairPacket.Partial
open Arithmetic GateMirror Challenge
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

/-! The move bridge: generic in the block tick `s ∈ [90, 390]`. -/





theorem fix5_tail (s h : Nat) : (leaveFix5 s h).drop 43 =
    [.cx 1589 1596,
     .cx 1569 1596, .cx 1570 1596, .cx 1571 1596, .cx 1572 1596, .cx 1573 1596, .cx 1574 1596, .cx 1575 1596,
     .cx 1560 1596, .make (h+1580) 1596 1597] := rfl





theorem lone_of_nodup : ∀ rs : List MoveChain.Row, (rs.map Prod.snd).Nodup → MoveChain.lone rs = true
  | [] => fun _ => rfl
  | r :: rs => fun h => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at h
    simp only [MoveChain.lone, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    exact ⟨fun r' hr' e => h.1 r' hr' e, lone_of_nodup rs h.2⟩


theorem woven_of (c : Wire) : ∀ (rs : List MoveChain.Row) (ks : Program), rs.length = ks.length →
    (∀ k ∈ ks, ∀ r ∈ rs, MoveChain.quiet c r k = true) → MoveChain.woven c rs ks = true
  | [], [], _, _ => rfl
  | r :: rs, k :: ks, hl, h => by
    simp only [MoveChain.woven, Bool.and_eq_true, List.all_eq_true, List.mem_singleton, forall_eq]
    refine ⟨fun x hx => h k (by simp) x (by simp [hx]),
      woven_of c rs ks (by simpa using hl) (fun k' hk' x hx => h k' (by simp [hk']) x (by simp [hx]))⟩
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

theorem mem_keptG (hot bank : Nat → Wire) (d : Nat) : ∀ start n g, g ∈ keptG hot bank d start n →
    ∃ i, start ≤ i ∧ i < start + n ∧ g = .ccx (hot i) d (bank (i+1))
  | _, 0, g, h => by simp [keptG] at h
  | start, n+1, g, h => by
    simp only [keptG, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨start, le_refl _, by omega, rfl⟩
    · obtain ⟨i, a, b, e⟩ := mem_keptG hot bank d (start+1) n g h
      exact ⟨i, by (clear * - a; omega), by omega, e⟩

theorem keptG_length (hot bank : Nat → Wire) (d : Nat) : ∀ start n, (keptG hot bank d start n).length = n
  | _, 0 => rfl
  | start, n+1 => by simp [keptG, keptG_length hot bank d (start+1) n]


theorem kept_plain (hot bank : Nat → Wire) (d : Nat) : ∀ start n, (keptG hot bank d start n).all plainGate = true
  | _, 0 => rfl
  | start, n+1 => by
    show (plainGate (.ccx (hot start) d (bank (start+1))) && (keptG hot bank d (start+1) n).all plainGate) = true
    rw [kept_plain hot bank d (start+1) n]; rfl


theorem rowGates_proper (c : Wire) : ∀ (rs : List MoveChain.Row), (∀ r ∈ rs, r.1 ≠ c ∧ r.2 ≠ c ∧ r.1 ≠ r.2) →
    ∀ g ∈ rowGates c rs, proper g = true
  | [], _, g, hg => by simp [rowGates] at hg
  | r :: rs, sep, g, hg => by
    have hr := sep r (by simp)
    simp only [rowGates, List.mem_cons] at hg
    rcases hg with rfl | rfl | rfl | hg
    · simp only [proper, decide_eq_true_eq]; exact hr.2.1
    · simp only [proper, decide_eq_true_eq]; exact ⟨hr.2.2, fun e => hr.2.1 e.symm⟩
    · simp only [proper, decide_eq_true_eq]; exact hr.2.1
    · exact rowGates_proper c rs (fun x hx => sep x (List.mem_cons_of_mem _ hx)) g hg


/-! Footprint: every operand of the move leave is an operand of the reference leave. -/

def muxG (c : Wire) (rs : List MoveChain.Row) : List Gate := rs.map (fun r => Gate.ccx r.1 r.2 c)


theorem allW_rowGates {P : Wire → Prop} (c : Wire) (rs : List MoveChain.Row) (h : AllW P (muxG c rs)) :
    AllW P (rowGates c rs) := by
  induction rs with
  | nil => exact allW_nil
  | cons r rs ih =>
    have hr : ∀ q ∈ (Gate.ccx r.1 r.2 c).wires, P q := h _ (by simp [muxG])
    have a : P r.1 := hr _ (by simp [Gate.wires])
    have b : P r.2 := hr _ (by simp [Gate.wires])
    have d : P c := hr _ (by simp [Gate.wires])
    have rest : AllW P (muxG c rs) := fun g hg => h g (by simp only [muxG, List.map_cons, List.mem_cons]; exact Or.inr hg)
    refine allW_cons (by simp [Gate.wires]; exact ⟨b, d⟩) (allW_cons (by simp [Gate.wires]; exact ⟨a, d, b⟩)
      (allW_cons (by simp [Gate.wires]; exact ⟨b, d⟩) (ih rest)))

theorem allW_keptG {P : Wire → Prop} (hot bank : Nat → Wire) (c d : Nat) : ∀ start n,
    AllW P (digitsG hot bank c d start n) → AllW P (keptG hot bank d start n)
  | _, 0, _ => allW_nil
  | start, n+1, h => by
    have h' : AllW P (clearG (hot start) c d (bank start) (bank (start+1)) ++ digitsG hot bank c d (start+1) n) := h
    rw [allW_append_iff] at h'
    have g2 : ∀ q ∈ (Gate.ccx (hot start) d (bank (start+1))).wires, P q := h'.1 _ (by simp [clearG])
    exact allW_cons g2 (allW_keptG hot bank c d (start+1) n h'.2)


end ECDSAAdd.Entrant.StairPacket.Partial
end

section
namespace ECDSAAdd.Entrant.StairPacket.Partial
open Arithmetic GateMirror Challenge
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000


-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.leaveMove_inverts
end ECDSAAdd.Entrant.StairPacket.Partial
end


/-! par-c1: operand footprint of the leave (for par-c2's NativePack writes): every operand of every gate of
`leaveOps s` lies in `leaveBox s`, for the window blocks `j ∈ [1,21]`. -/

section

namespace ECDSAAdd.Entrant.StairPacket.Partial
open GateMirror
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

/-- The leave's wires: the A rail `s+15 .. min (s+288) 529`, the B rail `786..1043`, the scratch `1556..1812`, and the
history cells `s+1044 .. s+1058` (in the `OB5.sig (s+14)` frame the moved cells land in the scratch range). -/
def leaveBox (s q : Nat) : Prop :=
  (s+15 ≤ q ∧ q ≤ min (s+288) 529) ∨ (786 ≤ q ∧ q ≤ 1043) ∨ (1556 ≤ q ∧ q ≤ 1812) ∨ (1044+s ≤ q ∧ q < 1059+s ∧ q ≤ 1300)
def leaveBoxB (s q : Nat) : Bool :=
  (decide (s+15 ≤ q) && decide (q ≤ min (s+288) 529)) || (decide (786 ≤ q) && decide (q ≤ 1043)) ||
    (decide (1556 ≤ q) && decide (q ≤ 1812)) || (decide (1044+s ≤ q) && decide (q < 1059+s) && decide (q ≤ 1300))
theorem leaveBoxB_iff (s q : Nat) : leaveBoxB s q = true ↔ leaveBox s q := by
  unfold leaveBoxB leaveBox; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, or_assoc, and_assoc]

def segBox (s : Nat) (gs : List Gate) : Bool := gs.all (fun g => g.wires.all (leaveBoxB s))
theorem allW_of_segBox {s : Nat} {gs : List Gate} (h : segBox s gs = true) : AllW (leaveBox s) gs := by
  intro g hg q hq
  unfold segBox at h; rw [List.all_eq_true] at h
  have := h g hg; rw [List.all_eq_true] at this
  exact (leaveBoxB_iff s q).mp (this q hq)

theorem allW_iff_flat {P : Wire → Prop} {gs : List Gate} : AllW P gs ↔ ∀ q ∈ gs.flatMap Gate.wires, P q := by
  constructor
  · intro h q hq; obtain ⟨g, hg, hq⟩ := List.mem_flatMap.mp hq; exact h g hg q hq
  · intro h g hg q hq; exact h q (List.mem_flatMap.mpr ⟨g, hg, hq⟩)




end ECDSAAdd.Entrant.StairPacket.Partial

end

/-! par-c1: generic leave families, batch 1 (dadon's `Leave{s}Shift/Control/Barrel/High/Join/Word`), for every
window block `j ∈ [1,21]`, over par-b's segments: barrel = `leaveBarrel`, adjust = `leaveAdjust`, join = `leaveJoin`.
The bank wire function is `bankW s` (dadon's `bank3.getD · 0` / `wire`), its width `wpP s + 15`. -/

section

namespace ECDSAAdd.Entrant.StairPacket.LeaveJ
open Arithmetic Partial GateMirror HighBankJoin HighBankReassemble
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option maxHeartbeats 2000000

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.ys
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.carries
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.tags_mem
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.tags_range'
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.layout
/-! Control: the one-hot tag parity selects the key bits (constant lists, decided once). -/

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.selection0
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.selection1
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.selection2
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.selection3
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.controls_range
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.controls_out
/-! Barrel: four stages shift the bank by the key (dadon's `Leave{s}Barrel.value`). -/

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.barrel_shape
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.barrel_bits
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.controls_tags
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.ys_length
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.ys_getD
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.adjust_nodup
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.high_bits
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.high_result
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.nearHigh_result
/-! Join and Word: the digit pass and the word reassembly (dadon's `Leave{s}Join` / `Leave{s}Word.combine`). -/

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.hot
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.cols
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.cols_length
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.row
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.row_eq
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.schedule_hot
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.hots
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.schedule_ok
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.digitSites
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.colSites
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.disjoint
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.join_shape
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.combine
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.nearWord_combine
/-! Middle: adjust, barrel, sign bit, join (dadon's `Leave{s}Middle.result`; `middle` = cuts 8..24). -/

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.middleOps
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.fix8_forward
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.middle_result
end ECDSAAdd.Entrant.StairPacket.LeaveJ

end

-- ==== w4: step 9: par-b footprints ParB_foot2 + ParB_archfoot (build-w4b enabler BFoot) ====
/-! build-w4b ENABLER: par-b footprints helpers/par-b/ParB_foot2.lean + ParB_archfoot.lean (portal/enter/park/archive/exit wires), on the record. -/

section

namespace ECDSAAdd.Entrant.StairPacket.Partial
open Arithmetic GateMirror
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

/-! par-b on top of par-c1's `AllW` (Foot section): portal gadgets, programs, and the footprints of the portal,
enter and park, generic in the tick. `footP s q`: `q ∈ [s+15, s+15+R] ∪ [786, 785+R] ∪ [s+1044, 1300] ∪ [1556, 1812]`
with `R = railP s` (also holds for every leave wire, blocks 90..390, and portals 90..405, checked against the emitter). -/

def footP (s q : Nat) : Prop :=
  (s+15 ≤ q ∧ q ≤ s+15+railP s) ∨ (786 ≤ q ∧ q ≤ 785+railP s) ∨ (s+1044 ≤ q ∧ q ≤ 1300) ∨ (1556 ≤ q ∧ q ≤ 1812)

/-- Footprints of the ops are footprints of both programs. -/
theorem allW_programs {P : Wire → Prop} {ops : List Gate} (h : AllW P ops) :
    (∀ q ∈ wires (GateMirror.forward ops), P q) ∧ (∀ q ∈ wires (inverse ops), P q) := by
  constructor
  · induction ops with
    | nil => intro q hq; simp [GateMirror.forward, wires] at hq
    | cons g gs ih =>
      intro q hq
      rw [forward_cons] at hq
      simp only [wires, Finset.mem_union] at hq
      rcases hq with hq | hq
      · have hg := h g List.mem_cons_self
        cases g <;> simp [front, erase, Instr.wires, correctionWires, Gate.wires] at hq hg <;>
          rcases hq with h1 | h1 | h1 <;> simp_all
      · exact ih (fun g' hg' => h g' (List.mem_cons_of_mem _ hg')) q hq
  · rw [inverse, wires_reverse]
    induction ops with
    | nil => intro q hq; simp [wires] at hq
    | cons g gs ih =>
      intro q hq
      simp only [List.map_cons, wires, Finset.mem_union] at hq
      rcases hq with hq | hq
      · have hg := h g List.mem_cons_self
        cases g <;> simp [back, erase, Instr.wires, correctionWires, Gate.wires] at hq hg <;>
          rcases hq with h1 | h1 | h1 <;> simp_all
      · exact ih (fun g' hg' => h g' (List.mem_cons_of_mem _ hg')) q hq

theorem allW_exchangeG {P : Wire → Prop} (c : Wire) (ps : List (Wire × Wire)) (hc : P c)
    (h : ∀ p ∈ ps, P p.1 ∧ P p.2) : AllW P (exchangeG c ps) :=
  allW_flatMap _ ps (fun p hp g hg q hq => by
    obtain ⟨h1, h2⟩ := h p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hq <;>
      rcases hq with rfl | rfl | rfl <;> assumption)
theorem allW_transferG {P : Wire → Prop} (ps : List (Wire × Wire)) (h : ∀ p ∈ ps, P p.1 ∧ P p.2) :
    AllW P (transferG ps) :=
  allW_flatMap _ ps (fun p hp g hg q hq => by
    obtain ⟨h1, h2⟩ := h p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hq <;>
      rcases hq with rfl | rfl <;> assumption)
theorem allW_latchChainG {P : Wire → Prop} (e : Option Wire) (out : Wire) (he : ∀ w, e = some w → P w) (ho : P out) :
    ∀ (a : Wire) (ps : List (Wire × Wire)), P a → (∀ p ∈ ps, P p.1 ∧ P p.2) → AllW P (latchChainG e out a ps)
  | a, [], ha, _ => by
    cases e with
    | none =>
      intro g hg q hq
      simp only [latchChainG, targetG, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl <;> simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hq <;>
        rcases hq with rfl | rfl <;> assumption
    | some w =>
      have hw := he w rfl
      intro g hg q hq
      simp only [latchChainG, targetG, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl <;> simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hq <;>
        rcases hq with rfl | rfl | rfl <;> assumption
  | a, (x,t)::ps, ha, hp => by
    obtain ⟨hx, ht⟩ := hp (x,t) List.mem_cons_self
    have ih := allW_latchChainG e out he ho t ps ht (fun p h => hp p (List.mem_cons_of_mem _ h))
    have e1 : latchChainG e out a ((x,t)::ps) = .make a x t :: (latchChainG e out t ps ++ [.pop a x t]) := rfl
    rw [e1]
    refine allW_cons ?_ (allW_append ih (allW_cons ?_ allW_nil)) <;> intro q hq <;>
      simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hq <;> rcases hq with rfl | rfl | rfl <;>
      assumption
theorem allW_latchG {P : Wire → Prop} (rev : Bool) (e : Option Wire) (out a : Wire) (ps : List (Wire × Wire))
    (he : ∀ w, e = some w → P w) (ho : P out) (ha : P a) (hp : ∀ p ∈ ps, P p.1 ∧ P p.2) :
    AllW P (latchG rev e out a ps) := by
  have hds : ∀ x ∈ a :: ps.map Prod.fst, P x := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ha
    · obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hx; exact (hp p hp').1
  refine allW_append (allW_xsG _ hds) (allW_append (allW_latchChainG e out he ho a ps ha hp) (allW_xsG _ ?_))
  cases rev
  · exact hds
  · intro x hx; exact hds x (List.mem_reverse.mp hx)





end ECDSAAdd.Entrant.StairPacket.Partial

end


section

namespace ECDSAAdd.Entrant.StairPacket.Partial
open Arithmetic GateMirror MappedCompressed StairArchiveGates
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

/-! Archive footprints, generic in the archive tick `t`. The codec programs use ports `0..154` (load) and `0..149`
(restore) (one decide per codec program); renamed through the port lists they land in
`archFootP t f q`: `q ∈ [t+6, t+15] ∪ [t+1034, 1300] ∪ [1556, 1812] ∪ [f, f+2] ∪ [1302-t, 933]` (`f` = first flag
wire; the last interval holds the scratch ports beyond the stock carry, on released B-rail wires, from tick 369). -/

def corrWiresL : Correction → List Wire
  | .Z t => [t]
  | .CZ a b => [a, b]
def instrWiresL : Instr → List Wire
  | .X t => [t]
  | .CX a t => [a, t]
  | .CCX a b t => [a, b, t]
  | .measureX t c0 c1 => t :: ((c0 ++ c1).flatMap corrWiresL)

theorem mem_correctionWires {q : Wire} : ∀ {cs : List Correction}, q ∈ correctionWires cs → q ∈ cs.flatMap corrWiresL
  | [], h => by simp [correctionWires] at h
  | .Z t :: cs, h => by
    simp only [correctionWires, Finset.mem_union, Finset.mem_singleton] at h
    rcases h with rfl | h
    · simp [corrWiresL]
    · exact List.mem_append_right _ (mem_correctionWires h)
  | .CZ a b :: cs, h => by
    simp only [correctionWires, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with (rfl | rfl) | h
    · simp [corrWiresL]
    · simp [corrWiresL]
    · exact List.mem_append_right _ (mem_correctionWires h)
theorem mem_instrWires {q : Wire} {i : Instr} (h : q ∈ i.wires) : q ∈ instrWiresL i := by
  cases i with
  | X t => simpa [Instr.wires, instrWiresL] using h
  | CX a t => simpa [Instr.wires, instrWiresL] using h
  | CCX a b t => simpa [Instr.wires, instrWiresL] using h
  | measureX t c0 c1 =>
    simp only [Instr.wires, Finset.mem_union, Finset.mem_singleton] at h
    simp only [instrWiresL, List.mem_cons, List.flatMap_append, List.mem_append]
    rcases h with (rfl | h) | h
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (mem_correctionWires h))
    · exact Or.inr (Or.inr (mem_correctionWires h))
/-- A list check bounds every wire of a program. -/
theorem wires_lt_of_check (P : Program) (n : Nat) (h : P.all (fun i => (instrWiresL i).all (· < n)) = true) :
    ∀ q ∈ wires P, q < n := by
  induction P with
  | nil => intro q hq; simp [wires] at hq
  | cons i p ih =>
    intro q hq
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [wires, Finset.mem_union] at hq
    rcases hq with hq | hq
    · have := List.all_eq_true.mp h.1 q (mem_instrWires hq); simpa using this
    · exact ih h.2 q hq
theorem mem_wires_rename (f : Wire → Wire) {q : Wire} : ∀ {P : Program}, q ∈ wires (renameProgram f P) →
    ∃ p ∈ wires P, q = f p
  | [], h => by simp [renameProgram, wires] at h
  | i :: P, h => by
    simp only [renameProgram, List.map_cons, wires, Finset.mem_union] at h
    rcases h with h | h
    · have hi : ∀ q ∈ (renameInstr f i).wires, ∃ p ∈ i.wires, q = f p := by
        intro q hq
        cases i with
        | X t => simp [renameInstr, Instr.wires] at hq ⊢; exact hq
        | CX a t => simp [renameInstr, Instr.wires] at hq ⊢; rcases hq with rfl | rfl <;> simp
        | CCX a b t => simp [renameInstr, Instr.wires] at hq ⊢; rcases hq with rfl | rfl | rfl <;> simp
        | measureX t c0 c1 =>
          have hc : ∀ cs : List Correction, q ∈ correctionWires (cs.map (renameCorrection f)) →
              ∃ p ∈ correctionWires cs, q = f p := by
            intro cs
            induction cs with
            | nil => simp [correctionWires]
            | cons c cs ihc =>
              intro hq'
              cases c with
              | Z w =>
                simp only [List.map_cons, renameCorrection, correctionWires, Finset.mem_union,
                  Finset.mem_singleton] at hq' ⊢
                rcases hq' with rfl | hq'
                · exact ⟨w, Or.inl rfl, rfl⟩
                · obtain ⟨p, hp, rfl⟩ := ihc hq'; exact ⟨p, Or.inr hp, rfl⟩
              | CZ a b =>
                simp only [List.map_cons, renameCorrection, correctionWires, Finset.mem_union,
                  Finset.mem_insert, Finset.mem_singleton] at hq' ⊢
                rcases hq' with (rfl | rfl) | hq'
                · exact ⟨a, Or.inl (Or.inl rfl), rfl⟩
                · exact ⟨b, Or.inl (Or.inr rfl), rfl⟩
                · obtain ⟨p, hp, rfl⟩ := ihc hq'; exact ⟨p, Or.inr hp, rfl⟩
          simp only [renameInstr, Instr.wires, Finset.mem_union, Finset.mem_singleton] at hq ⊢
          rcases hq with (rfl | hq) | hq
          · exact ⟨t, Or.inl (Or.inl rfl), rfl⟩
          · obtain ⟨p, hp, rfl⟩ := hc c0 hq; exact ⟨p, Or.inl (Or.inr hp), rfl⟩
          · obtain ⟨p, hp, rfl⟩ := hc c1 hq; exact ⟨p, Or.inr hp, rfl⟩
      obtain ⟨p, hp, rfl⟩ := hi q h
      exact ⟨p, Finset.mem_union_left _ hp, rfl⟩
    · obtain ⟨p, hp, rfl⟩ := mem_wires_rename f h
      exact ⟨p, Finset.mem_union_right _ hp, rfl⟩

theorem load0_ports : ∀ q ∈ wires ReducedWindowArchives.load0, q < 155 :=
  wires_lt_of_check _ _ (by decide +kernel)
theorem load1_ports : ∀ q ∈ wires ReducedWindowArchives.load1, q < 155 :=
  wires_lt_of_check _ _ (by decide +kernel)
theorem restore0_ports : ∀ q ∈ wires ReducedWindowArchives.restore0, q < 150 :=
  wires_lt_of_check _ _ (by decide +kernel)
theorem restore1_ports : ∀ q ∈ wires ReducedWindowArchives.restore1, q < 150 :=
  wires_lt_of_check _ _ (by decide +kernel)

/-! Port lists stay in the footprint. -/

attribute [local irreducible] ReducedWindowArchives.load0 ReducedWindowArchives.load1 ReducedWindowArchives.restore0 ReducedWindowArchives.restore1
end ECDSAAdd.Entrant.StairPacket.Partial

end

-- ==== w4: step 9: build-w4b SA_BFootW (sharp archive footprints for t <= 369) ====
section
namespace ECDSAAdd.Entrant.StairPacket.Partial
open Arithmetic GateMirror MappedCompressed StairArchiveGates
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
attribute [local irreducible] ReducedWindowArchives.load0 ReducedWindowArchives.load1 ReducedWindowArchives.restore0 ReducedWindowArchives.restore1

/-- build-w4b's sharp footprint, now the same set as `archFootP`: cells, flags, the carry block and, from tick 369
on, the released B-rail wires `[1302-t, 933]` hosting the scratch beyond the stock carry. -/
def archFootW (t f q : Nat) : Prop :=
  (t+6 ≤ q ∧ q ≤ t+15) ∨ (t+1034 ≤ q ∧ q ≤ 1300) ∨ (1556 ≤ q ∧ q ≤ 1812) ∨ (f ≤ q ∧ q ≤ f+2) ∨
  (369 ≤ t ∧ 1302 ≤ q+t ∧ q ≤ 933)

theorem cell_footW (t f n : Nat) (h1 : t+1034 ≤ n) (h2 : n ≤ t+1043) (ht : t ≤ 512) : archFootW t f (OB5.sig t n) := by
  show archFootW t f (if (1301 ≤ n ∧ n ≤ 1044+t) ∨ (2069 ≤ n+t ∧ n ≤ 1812) then 3113-n else n)
  by_cases h : 1301 ≤ n
  · rw [if_pos (Or.inl ⟨h, by omega⟩)]; unfold archFootW; omega
  · rw [if_neg (by omega)]; unfold archFootW; omega
theorem cellsLoad_footW (t f q : Nat) (ht : t ≤ 512) (h : q ∈ cellsLoadP t) : archFootW t f q := by
  unfold cellsLoadP at h
  obtain ⟨k, hk, hq⟩ := List.mem_flatMap.mp h
  have hk' := List.mem_range.mp hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · unfold archFootW; omega
  · exact cell_footW t f _ (by omega) (by omega) ht
theorem cellsRestore_footW (t f : Nat) (ht : t ≤ 512) : ∀ q ∈ cellsRestoreP t, archFootW t f q := by
  unfold cellsRestoreP
  simp only [List.forall_mem_cons, List.forall_mem_nil]
  exact ⟨(by unfold archFootW; omega), (cell_footW t f _ (by omega) (by omega) ht), (by unfold archFootW; omega), (cell_footW t f _ (by omega) (by omega) ht), (by unfold archFootW; omega), (by unfold archFootW; omega), (cell_footW t f _ (by omega) (by omega) ht), (by unfold archFootW; omega), (by unfold archFootW; omega), (cell_footW t f _ (by omega) (by omega) ht), (by unfold archFootW; omega), (cell_footW t f _ (by omega) (by omega) ht), (by unfold archFootW; omega), (by unfold archFootW; omega), (cell_footW t f _ (by omega) (by omega) ht), (by unfold archFootW; omega), fun _ h => by cases h⟩

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.scratchX_footW
theorem moves_footW (t f : Nat) (ht : t ≤ 512) :
    AllW (archFootW t f) (swapsG (moveLoadPairs t)) ∧ AllW (archFootW t f) (swapsG (moveRestorePairs t f)) := by
  constructor <;> apply allW_swapsG
  · simp only [moveLoadPairs, List.forall_mem_cons, List.forall_mem_nil]
    exact ⟨⟨(cell_footW t f _ (by omega) (by omega) ht), (by unfold archFootW; omega)⟩, ⟨(cell_footW t f _ (by omega) (by omega) ht), (cell_footW t f _ (by omega) (by omega) ht)⟩, ⟨(cell_footW t f _ (by omega) (by omega) ht), (by unfold archFootW; omega)⟩, ⟨(cell_footW t f _ (by omega) (by omega) ht), (by unfold archFootW; omega)⟩, ⟨(cell_footW t f _ (by omega) (by omega) ht), (cell_footW t f _ (by omega) (by omega) ht)⟩, ⟨(cell_footW t f _ (by omega) (by omega) ht), (by unfold archFootW; omega)⟩, ⟨(cell_footW t f _ (by omega) (by omega) ht), (cell_footW t f _ (by omega) (by omega) ht)⟩, ⟨(cell_footW t f _ (by omega) (by omega) ht), (by unfold archFootW; omega)⟩, ⟨(cell_footW t f _ (by omega) (by omega) ht), (by unfold archFootW; omega)⟩, ⟨(cell_footW t f _ (by omega) (by omega) ht), (cell_footW t f _ (by omega) (by omega) ht)⟩, ⟨(cell_footW t f _ (by omega) (by omega) ht), (by unfold archFootW; omega)⟩, fun _ h => by cases h⟩
  · simp only [moveRestorePairs, List.forall_mem_cons, List.forall_mem_nil]
    exact ⟨⟨(by unfold archFootW; omega), (cell_footW t f _ (by omega) (by omega) ht)⟩, ⟨(cell_footW t f _ (by omega) (by omega) ht), (by unfold archFootW; omega)⟩, ⟨(by unfold archFootW; omega), (cell_footW t f _ (by omega) (by omega) ht)⟩, ⟨(by unfold archFootW; omega), (by unfold archFootW; omega)⟩, ⟨(cell_footW t f _ (by omega) (by omega) ht), (cell_footW t f _ (by omega) (by omega) ht)⟩, ⟨(by unfold archFootW; omega), (by unfold archFootW; omega)⟩, ⟨(cell_footW t f _ (by omega) (by omega) ht), (cell_footW t f _ (by omega) (by omega) ht)⟩, ⟨(by unfold archFootW; omega), (by unfold archFootW; omega)⟩, ⟨(by unfold archFootW; omega), (cell_footW t f _ (by omega) (by omega) ht)⟩, ⟨(cell_footW t f _ (by omega) (by omega) ht), (by unfold archFootW; omega)⟩, ⟨(by unfold archFootW; omega), (cell_footW t f _ (by omega) (by omega) ht)⟩, ⟨(by unfold archFootW; omega), (by unfold archFootW; omega)⟩, ⟨(by unfold archFootW; omega), (cell_footW t f _ (by omega) (by omega) ht)⟩, ⟨(by unfold archFootW; omega), (by unfold archFootW; omega)⟩, ⟨(by unfold archFootW; omega), (cell_footW t f _ (by omega) (by omega) ht)⟩, ⟨(by unfold archFootW; omega), (by unfold archFootW; omega)⟩, ⟨(by unfold archFootW; omega), (by unfold archFootW; omega)⟩, ⟨(by unfold archFootW; omega), (by unfold archFootW; omega)⟩, fun _ h => by cases h⟩

theorem renamed_footW (P : Program) (ports : List Wire) (n t f : Nat) (hP : ∀ q ∈ wires P, q < n)
    (hports : ∀ p < n, archFootW t f (ports.getD p 0)) :
    ∀ q ∈ wires (renameProgram (fun q => ports.getD q 0) P), archFootW t f q := by
  intro q hq
  obtain ⟨p, hp, rfl⟩ := mem_wires_rename _ hq
  exact hports p (hP p hp)

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.loadPortsXP_footW
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.restorePortsXP_footW
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.exitLoadP_wiresW
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.exitRestoreP_wiresW
end ECDSAAdd.Entrant.StairPacket.Partial
end

-- ==== w4: step 9: build-w4b drop-in SA_WindowFold (par-d2 WindowFold, additive measure, record lit) ====
-- BEGIN par-d WindowFold
section

namespace ECDSAAdd.Entrant.StairPacket.WindowFold
open Arithmetic MappedCompressed StairArchiveGates Baselines Challenge
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! The walk window as a fold over its block list (par-d, Job D).
Blocks are `j : Fin 23` with start `start j = 75+15j`, listed in order and consecutive. The first block opens the
window after the entry portal at its own start; every later block `k` loads, after its first tick, the window-form
archive of its predecessor `i` (`load i`); the window closes at `exitTick = start last+15` with park, exit portal, one
stock tick and the stock-form exit archive. `Pieces α` holds one value per piece, so the same fold gives the program
(`α = Program`) and any additive measure of it (`α = Nat`, via `Pieces.map`). -/

structure Pieces (α : Type) where
  enter : Fin 26 → α
  enterInv : Fin 26 → α
  leave : Fin 26 → α
  leaveInv : Fin 26 → α
  load : Fin 26 → Bool → α
  restore : Fin 26 → Bool → α
  portal : Nat → α
  portalInv : Nat → α
  park : Nat → α
  parkInv : Nat → α
  exitLoad : Nat → Bool → α
  exitRestore : Nat → Bool → α
  routed : Fin 26 → Nat → Nat → α
  unrouted : Fin 26 → Nat → Nat → α
  pack : Bool → Nat → Nat → α
  unpack : Bool → Nat → Nat → α
  tick : Nat → α
  receiver : Nat → α

def Pieces.map {α β : Type} (f : α → β) (P : Pieces α) : Pieces β where
  enter j := f (P.enter j)
  enterInv j := f (P.enterInv j)
  leave j := f (P.leave j)
  leaveInv j := f (P.leaveInv j)
  load j d := f (P.load j d)
  restore j d := f (P.restore j d)
  portal t := f (P.portal t)
  portalInv t := f (P.portalInv t)
  park t := f (P.park t)
  parkInv t := f (P.parkInv t)
  exitLoad t d := f (P.exitLoad t d)
  exitRestore t d := f (P.exitRestore t d)
  routed j a n := f (P.routed j a n)
  unrouted j a n := f (P.unrouted j a n)
  pack d s t := f (P.pack d s t)
  unpack d s t := f (P.unpack d s t)
  tick t := f (P.tick t)
  receiver t := f (P.receiver t)

section fold
variable {α : Type}

def firstF (P : Pieces α) (d : Bool) (j : Fin 26) : List α :=
  [P.enter j, P.routed j 0 1, P.pack d (start j) (start j), P.routed j 1 14, P.leave j]
def nextF (P : Pieces α) (d : Bool) (i j : Fin 26) : List α :=
  [P.enter j, P.routed j 0 1, P.pack d (start j) (start j-10), P.load i d, P.routed j 1 14, P.leave j]
def chainF (P : Pieces α) (d : Bool) : Fin 26 → List (Fin 26) → List α
  | _, [] => []
  | i, j :: js => nextF P d i j ++ chainF P d j js

def firstR (P : Pieces α) (d : Bool) (j : Fin 26) : List α :=
  [P.leaveInv j, P.unrouted j 1 14, P.unpack d (start j) (start j), P.unrouted j 0 1, P.enterInv j]
def nextR (P : Pieces α) (d : Bool) (i j : Fin 26) : List α :=
  [P.leaveInv j, P.unrouted j 1 14, P.restore i d, P.unpack d (start j) (start j-10), P.unrouted j 0 1, P.enterInv j]

end fold

section maps
variable {α β : Type} (f : α → β) (P : Pieces α) (d : Bool)

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.WindowFold.chainF_map
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.WindowFold.chainR_map
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.WindowFold.forwardL_map
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.WindowFold.reverseL_map
end maps


-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.WindowFold.measure_flatten
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.WindowFold.measure_forward
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.WindowFold.measure_reverse
/-- Program pieces from the block-keyed parts; ticks, codecs and routing are the stock ones. -/
def ofParts (enter enterInv leave leaveInv : Fin 26 → Program) (load restore : Fin 26 → Bool → Program)
    (portal portalInv park parkInv : Nat → Program) (exitLoad exitRestore : Nat → Bool → Program) :
    Pieces Program where
  enter := enter
  enterInv := enterInv
  leave := leave
  leaveInv := leaveInv
  load := load
  restore := restore
  portal := portal
  portalInv := portalInv
  park := park
  parkInv := parkInv
  exitLoad := exitLoad
  exitRestore := exitRestore
  routed := StairPacket.routed
  unrouted := StairPacket.unrouted
  pack d s t := renameProgram (OB5.sig s) (Rolling1588.packAtTick d t)
  unpack d s t := renameProgram (OB5.sig s) (Rolling1588.unpackAtTick d t)
  tick e := renameProgram (OB5.sig e) (TickRanges.tick base e)
  receiver e := renameProgram (OB5.sig e) (W.ReverseCarry.compactReceiverTick base e)

/-! Generic counts of the stock pieces. -/


theorem pack_counts (d : Bool) (s t : Nat) (five : t≠5) (due : History5.packDue t=true) :
    toffoliCount (renameProgram (OB5.sig s) (Rolling1588.packAtTick d t))=9 ∧
    measurementCount (renameProgram (OB5.sig s) (Rolling1588.packAtTick d t))=4 ∧
    toffoliCount (renameProgram (OB5.sig s) (Rolling1588.unpackAtTick d t))=11 ∧
    measurementCount (renameProgram (OB5.sig s) (Rolling1588.unpackAtTick d t))=2 := by
  have c := Rolling1588.code_counts d
  simp only [Rolling1588.packAtTick,Rolling1588.unpackAtTick,five,due,if_false,if_true,
    (renameProgram_counts _ _).1,(renameProgram_counts _ _).2]
  exact c

theorem pack_slots (d : Bool) (s t : Nat) (five : t≠5) (due : History5.packDue t=true) :
    gateSlots (renameProgram (OB5.sig s) (Rolling1588.packAtTick d t))=144+(if d then 24 else 12) ∧
    gateSlots (renameProgram (OB5.sig s) (Rolling1588.unpackAtTick d t))=142+(if d then 24 else 12) := by
  have c := Rolling1588.code_slots d
  simp only [Rolling1588.packAtTick,Rolling1588.unpackAtTick,five,due,if_false,if_true,
    Baselines.rename_gateSlots]
  exact c

end ECDSAAdd.Entrant.StairPacket.WindowFold

end

section

namespace ECDSAAdd.Entrant.StairPacket.WindowFold
open Arithmetic MappedCompressed StairArchiveGates Partial

/-! build-w4b K3: dadon's literal pieces on the RECORD (window 225..255, exit 270) as a `Pieces` instance.
par-d's own `lit` is the +210 tree's (block 9 = 210); the record has blocks 10..12 only. -/

attribute [local irreducible] archiveLoad240 archiveRestore240 StairPacket.routed StairPacket.unrouted Rolling1588.packAtTick Rolling1588.unpackAtTick
end ECDSAAdd.Entrant.StairPacket.WindowFold

end
-- END par-d WindowFold

-- BEGIN par-d WindowFold bounds
section

namespace ECDSAAdd.Entrant.StairPacket.WindowFold
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- Pointwise order on measured pieces. -/
structure Pieces.Le (P V : Pieces Nat) : Prop where
  enter : ∀ j, P.enter j ≤ V.enter j
  enterInv : ∀ j, P.enterInv j ≤ V.enterInv j
  leave : ∀ j, P.leave j ≤ V.leave j
  leaveInv : ∀ j, P.leaveInv j ≤ V.leaveInv j
  load : ∀ j d, P.load j d ≤ V.load j d
  restore : ∀ j d, P.restore j d ≤ V.restore j d
  portal : ∀ t, P.portal t ≤ V.portal t
  portalInv : ∀ t, P.portalInv t ≤ V.portalInv t
  park : ∀ t, P.park t ≤ V.park t
  parkInv : ∀ t, P.parkInv t ≤ V.parkInv t
  exitLoad : ∀ t d, P.exitLoad t d ≤ V.exitLoad t d
  exitRestore : ∀ t d, P.exitRestore t d ≤ V.exitRestore t d
  routed : ∀ j a n, P.routed j a n ≤ V.routed j a n
  unrouted : ∀ j a n, P.unrouted j a n ≤ V.unrouted j a n
  pack : ∀ d s t, P.pack d s t ≤ V.pack d s t
  unpack : ∀ d s t, P.unpack d s t ≤ V.unpack d s t
  tick : ∀ t, P.tick t ≤ V.tick t
  receiver : ∀ t, P.receiver t ≤ V.receiver t

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.WindowFold.sum_le_cons
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.WindowFold.sum_app'
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.WindowFold.sum_append_le
variable {P V : Pieces Nat} (h : P.Le V) (d : Bool)
include h

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.WindowFold.chainF_le
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.WindowFold.chainR_le
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.WindowFold.forwardL_le
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.WindowFold.reverseL_le
end ECDSAAdd.Entrant.StairPacket.WindowFold

end
-- END par-d WindowFold bounds

-- BEGIN par-d WindowFold On
section

namespace ECDSAAdd.Entrant.StairPacket.WindowFold
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- The blocks after `i` are `i+1, i+2, ...`. -/
def Consec : Fin 26 → List (Fin 26) → Prop
  | _, [] => True
  | i, j :: js => j.val=i.val+1 ∧ Consec j js

/-- Index of the window's last block. -/
def lastBlock : Fin 26 → List (Fin 26) → Fin 26
  | j, [] => j
  | _, j :: js => lastBlock j js


-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.WindowFold.consec_range
variable {α : Type} {Q : α → Prop} {P : Pieces α} {d : Bool} {lo hi : Nat}

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.WindowFold.flatten_of
end ECDSAAdd.Entrant.StairPacket.WindowFold

end
-- END par-d WindowFold On

-- ==== end PrizeHighBankJoin5ab3264 ====

-- ==== begin PrizeHighBankFirstHit91f0292 ====
section

-- kernel-replay helpers: bitmask set membership / duplicate-freeness for lists of naturals.
-- Used only via `open ECDSAAdd.Entrant.WSlimV3 in decide +kernel` inside proofs (scoped instances).
namespace ECDSAAdd.Entrant.WSlimV3

/-- bitmask of a list of naturals (kernel-fast: Nat.pow / Nat.lor on literals) -/
def bmask : List Nat → Nat
  | [] => 0
  | x :: xs => 2 ^ x ||| bmask xs

theorem bmask_testBit_of_mem : ∀ {l : List Nat} {x : Nat}, x ∈ l → (bmask l).testBit x = true
  | y :: ys, x, h => by
    rcases List.mem_cons.mp h with rfl | h
    · simp only [bmask, Nat.testBit_or, Nat.testBit_two_pow_self, Bool.true_or]
    · simp only [bmask, Nat.testBit_or, bmask_testBit_of_mem h, Bool.or_true]

theorem mem_of_bmask_testBit : ∀ {l : List Nat} {x : Nat}, (bmask l).testBit x = true → x ∈ l
  | [], x, h => by simp only [bmask, Nat.zero_testBit] at h; cases h
  | y :: ys, x, h => by
    simp only [bmask, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · rw [Nat.testBit_two_pow] at h
      exact List.mem_cons.mpr (Or.inl (of_decide_eq_true h).symm)
    · exact List.mem_cons_of_mem _ (mem_of_bmask_testBit h)

/-- membership in a list of naturals decided by one bitmask (the kernel caches the mask per list) -/
scoped instance (priority := high) decMemNat (x : Nat) (l : List Nat) : Decidable (x ∈ l) :=
  decidable_of_iff ((bmask l).testBit x = true) ⟨mem_of_bmask_testBit, bmask_testBit_of_mem⟩

/-- duplicate-free check in one pass with a bitmask accumulator -/
def nodupB : List Nat → Nat → Bool
  | [], _ => true
  | x :: xs, m => !(m.testBit x) && nodupB xs (m ||| 2 ^ x)

theorem nodupB_sound : ∀ (l : List Nat) (m : Nat), nodupB l m = true →
    (∀ y ∈ l, m.testBit y = false) ∧ l.Nodup
  | [], _, _ => ⟨fun _ h => (by cases h), List.nodup_nil⟩
  | x :: xs, m, h => by
    have h' : (!(m.testBit x)) = true ∧ nodupB xs (m ||| 2 ^ x) = true := by
      simpa only [nodupB, Bool.and_eq_true] using h
    have hx : m.testBit x = false := by
      cases hb : m.testBit x <;> simp_all
    obtain ⟨hall, hnd⟩ := nodupB_sound xs _ h'.2
    refine ⟨?_, List.nodup_cons.mpr ⟨?_, hnd⟩⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hx
      · have h2 := hall y hy
        rw [Nat.testBit_or] at h2
        cases hb : m.testBit y <;> simp_all
    · intro hmem
      have h2 := hall x hmem
      rw [Nat.testBit_or, Nat.testBit_two_pow_self, Bool.or_true] at h2
      cases h2

theorem nodupB_complete : ∀ (l : List Nat) (m : Nat), (∀ y ∈ l, m.testBit y = false) →
    l.Nodup → nodupB l m = true
  | [], _, _, _ => rfl
  | x :: xs, m, hm, hnd => by
    have hx : m.testBit x = false := hm x List.mem_cons_self
    have hnd' := List.nodup_cons.mp hnd
    have hrest : nodupB xs (m ||| 2 ^ x) = true := by
      apply nodupB_complete xs _ _ hnd'.2
      intro y hy
      rw [Nat.testBit_or, hm y (List.mem_cons_of_mem _ hy), Nat.testBit_two_pow, Bool.false_or]
      exact decide_eq_false (fun h => hnd'.1 (h ▸ hy))
    simp only [nodupB, hx, hrest, Bool.not_false, Bool.and_self]

theorem nodup_of_nodupB (l : List Nat) (h : nodupB l 0 = true) : l.Nodup := (nodupB_sound l 0 h).2

/-- duplicate-freeness of a list of naturals decided in one bitmask pass -/
scoped instance (priority := high) decNodupNat (l : List Nat) : Decidable l.Nodup :=
  decidable_of_iff (nodupB l 0 = true)
    ⟨nodup_of_nodupB l, fun h => nodupB_complete l 0 (fun y _ => Nat.zero_testBit y) h⟩

end ECDSAAdd.Entrant.WSlimV3

namespace ECDSAAdd.Entrant.WSlimV3

/-- mask of the first `k` values of a `Fin n`-indexed family (structural recursion, kernel-fast) -/
def famMaskAux (n : Nat) (f : Fin n → Nat) : (k : Nat) → k ≤ n → Nat
  | 0, _ => 0
  | k + 1, h => 2 ^ f ⟨k, h⟩ ||| famMaskAux n f k (Nat.le_of_succ_le h)

theorem famMaskAux_testBit (n : Nat) (f : Fin n → Nat) : ∀ (k : Nat) (h : k ≤ n) (q : Nat),
    (famMaskAux n f k h).testBit q = true ↔ ∃ i : Fin n, i.val < k ∧ f i = q
  | 0, _, q => by
    simp only [famMaskAux, Nat.zero_testBit, Bool.false_eq_true, false_iff, not_exists, not_and]
    intro i hi; exact absurd hi (Nat.not_lt_zero _)
  | k + 1, h, q => by
    rw [famMaskAux, Nat.testBit_or, Bool.or_eq_true, famMaskAux_testBit n f k _ q, Nat.testBit_two_pow]
    constructor
    · rintro (h1 | ⟨i, hi, e⟩)
      · exact ⟨⟨k, h⟩, Nat.lt_succ_self k, of_decide_eq_true h1⟩
      · exact ⟨i, Nat.lt_succ_of_lt hi, e⟩
    · rintro ⟨i, hi, e⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
      · exact Or.inr ⟨i, hi, e⟩
      · left
        apply decide_eq_true
        have hk : (⟨k, h⟩ : Fin n) = i := Fin.ext hi.symm
        rw [hk]; exact e

/-- `q` differs from every value of a `Fin n`-indexed family: one mask per family (cached by the kernel) -/
scoped instance (priority := high) decForallFinNe (n q : Nat) (f : Fin n → Nat) :
    Decidable (∀ i : Fin n, q ≠ f i) :=
  decidable_of_iff ((famMaskAux n f n (Nat.le_refl n)).testBit q = false) (by
    rw [← Bool.not_eq_true, famMaskAux_testBit]
    constructor
    · intro h i e; exact h ⟨i, i.isLt, e.symm⟩
    · rintro h ⟨i, _, e⟩; exact h i e.symm)

/-- `q` is a value of a `Fin n`-indexed family -/
scoped instance (priority := high) decExistsFinEq (n q : Nat) (f : Fin n → Nat) :
    Decidable (∃ i : Fin n, q = f i) :=
  decidable_of_iff ((famMaskAux n f n (Nat.le_refl n)).testBit q = true) (by
    rw [famMaskAux_testBit]
    constructor
    · rintro ⟨i, _, e⟩; exact ⟨i, e.symm⟩
    · rintro ⟨i, e⟩; exact ⟨i, i.isLt, e.symm⟩)

/-- `q` avoids two fields of every element of a list -/
scoped instance (priority := high) decForallMemNe2 {α : Type} (l : List α) (q : Nat) (g h : α → Nat) :
    Decidable (∀ r ∈ l, q ≠ g r ∧ q ≠ h r) :=
  decidable_of_iff (q ∉ l.map g ∧ q ∉ l.map h) (by
    constructor
    · intro ⟨h1, h2⟩ r hr
      exact ⟨fun e => h1 (List.mem_map.mpr ⟨r, hr, e.symm⟩), fun e => h2 (List.mem_map.mpr ⟨r, hr, e.symm⟩)⟩
    · intro hh
      refine ⟨fun hm => ?_, fun hm => ?_⟩
      · obtain ⟨r, hr, e⟩ := List.mem_map.mp hm; exact (hh r hr).1 e.symm
      · obtain ⟨r, hr, e⟩ := List.mem_map.mp hm; exact (hh r hr).2 e.symm)

end ECDSAAdd.Entrant.WSlimV3

namespace ECDSAAdd.Entrant.WSlimV3

/-- a list of naturals packed into one natural, `w` bits per entry -/
def tpack (w : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => x + 2 ^ w * tpack w xs

/-- entry `q` of a packed table (kernel-fast: Nat.div / Nat.mod / Nat.pow on literals) -/
def tget (w T q : Nat) : Nat := T / 2 ^ (w * q) % 2 ^ w

theorem tget_tpack (w : Nat) : ∀ (l : List Nat), (∀ x ∈ l, x < 2 ^ w) → ∀ q, tget w (tpack w l) q = l.getD q 0
  | [], _, q => by simp [tget, tpack]
  | x :: xs, h, 0 => by
    have hx : x < 2 ^ w := h x List.mem_cons_self
    simp only [tget, tpack, Nat.mul_zero, Nat.pow_zero, Nat.div_one, List.getD_cons_zero]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
  | x :: xs, h, q + 1 => by
    have hx : x < 2 ^ w := h x List.mem_cons_self
    have ih := tget_tpack w xs (fun y hy => h y (List.mem_cons_of_mem _ hy)) q
    simp only [List.getD_cons_succ]
    rw [← ih]
    simp only [tget, tpack]
    have hp : 2 ^ (w * (q + 1)) = 2 ^ w * 2 ^ (w * q) := by
      rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm]
    rw [hp, ← Nat.div_div_eq_div_mul]
    congr 2
    rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos w), Nat.div_eq_of_lt hx, Nat.zero_add]

theorem tget_tpack' (w : Nat) (l : List Nat) (h : (l.all fun x => decide (x < 2 ^ w)) = true) (q : Nat) :
    l.getD q 0 = tget w (tpack w l) q :=
  (tget_tpack w l (fun x hx => of_decide_eq_true (List.all_eq_true.mp h x hx)) q).symm

end ECDSAAdd.Entrant.WSlimV3

namespace ECDSAAdd.Entrant.WSlimV3
-- slice algebra on one base list: lets `simp` prove program-shape equalities without materializing programs

end ECDSAAdd.Entrant.WSlimV3

namespace ECDSAAdd.Entrant.WSlimV3

/-- `∃ j, f j = q` over a `Fin n`-indexed family (reversed orientation) -/
scoped instance (priority := high) decExistsFinEq' (n q : Nat) (f : Fin n → Nat) :
    Decidable (∃ i : Fin n, f i = q) :=
  decidable_of_iff ((famMaskAux n f n (Nat.le_refl n)).testBit q = true) (by
    rw [famMaskAux_testBit]
    constructor
    · rintro ⟨i, _, e⟩; exact ⟨i, e⟩
    · rintro ⟨i, e⟩; exact ⟨i, i.isLt, e⟩)

end ECDSAAdd.Entrant.WSlimV3

namespace ECDSAAdd.Entrant.WSlimV3
theorem fin_getD_val {n : Nat} (l : List (Fin n)) (i : Nat) (d : Fin n) :
    (l.getD i d).val = (l.map Fin.val).getD i d.val := by
  induction l generalizing i with
  | nil => simp
  | cons a as _ => cases i <;> simp
end ECDSAAdd.Entrant.WSlimV3

section

namespace ECDSAAdd.Entrant.HighBankFirstHit
open Arithmetic RecordedQuantum

def putHit (waiting swap hit : Wire) : Program := [.CCX waiting swap hit,.CX hit waiting]
def dropHit (waiting swap hit : Wire) : Program := [.CX hit waiting,.measureX hit [] [.CZ waiting swap]]

def putAll (w : Wire) (sw hit : Nat → Wire) (p : Nat) : Nat → Program
  | 0 => []
  | n+1 => putHit w (sw p) (hit p) ++ putAll w sw hit (p+1) n

def dropAll (w : Wire) (sw hit : Nat → Wire) (p : Nat) : Nat → Program
  | 0 => []
  | n+1 => dropAll w sw hit (p+1) n ++ dropHit w (sw p) (hit p)

structure Layout (w : Wire) (sw hit : Nat → Wire) (p n : Nat) : Prop where
  row : ∀ i : Nat, p ≤ i → i < p+n → [w,sw i,hit i].Nodup
  newHit : ∀ i : Nat, p ≤ i → i < p+n → ∀ j : Nat, i < j → j < p+n → hit j≠hit i ∧ sw j≠hit i

private theorem apart {w a h : Wire} (hn : [w,a,h].Nodup) : w≠a ∧ w≠h ∧ a≠h := by simpa [and_assoc] using hn

private theorem Layout.tail {w sw hit p n} (L : Layout w sw hit p (n+1)) :
    Layout w sw hit (p+1) n :=
  ⟨fun i a b => L.row i (by (clear * - a; omega)) (by omega),
   fun i a b j c d => L.newHit i (by (clear * - a; omega)) (by (clear * - b; omega)) j c (by (clear * - d; omega))⟩

theorem put_run (w a h : Wire) (hn : [w,a,h].Nodup) (s : State) (m : List Bool)
    (hz : s.basis h=false) :
    let t := run (putHit w a h) m s
    t.phase=s.phase ∧ t.basis h=(s.basis w && s.basis a) ∧ t.basis w=(s.basis w && !s.basis a) ∧
    ∀ q,q≠w → q≠h → t.basis q=s.basis q := by
  obtain ⟨wa,wh,ah⟩ : w≠a ∧ w≠h ∧ a≠h := by simpa [and_assoc] using hn
  cases hw : s.basis w <;> cases ha : s.basis a <;>
    simp [putHit,run,writeBit,Function.update,hz,wh,Ne.symm wh,hw,ha] <;>
    intro q qw qh <;> simp [qw,qh]

theorem undo_hit (w a h : Wire) (hn : [w,a,h].Nodup) (s : State) (m f : List Bool)
    (hz : s.basis h=false) : run (dropHit w a h) m (run (putHit w a h) f s)=s := by
  obtain ⟨wa,wh,ah⟩ : w≠a ∧ w≠h ∧ a≠h := by simpa [and_assoc] using hn
  have first : run ([.CX h w] : Program) m (run (putHit w a h) f s)=
      ⟨s.phase,writeBit s.basis h (s.basis w && s.basis a)⟩ := by
    apply congrArg₂ State.mk rfl
    funext q
    by_cases qw : q=w <;> by_cases qh : q=h <;>
      simp_all [putHit,run,writeBit,Function.update,Ne.symm wh]
  change run ([.measureX h [] [.CZ w a]] : Program) m
      (run ([.CX h w] : Program) m (run (putHit w a h) f s))=s
  rw [first]
  simp only [run]
  cases hm : m.headD false <;> simp [measureAndCorrect,correct,writeBit,Function.update,wh,ah] <;> apply congrArg₂ State.mk rfl <;> simpa using hz

private theorem front (w : Wire) (sw hit : Nat → Wire) (p n : Nat) (s : State) (m : List Bool) :
    run (putAll w sw hit p (n+1)) m s=
      run (putAll w sw hit (p+1) n) m (run (putHit w (sw p) (hit p)) m s) := by
  rw [putAll,run_append,run_take]
  rfl

theorem undo_all {w sw hit p n} (L : Layout w sw hit p n) (s : State) (m f : List Bool)
    (clean : ∀ i : Nat, p ≤ i → i < p+n → s.basis (hit i)=false) :
    run (dropAll w sw hit p n) m (run (putAll w sw hit p n) f s)=s := by
  induction n generalizing s p m with
  | zero => rfl
  | succ n ih =>
    have row := L.row p (by omega) (by omega)
    have hz := clean p (by omega) (by omega)
    rw [front,dropAll,run_append,run_take]
    rw [ih L.tail _ _ (fun j lo hi => by
      have r := L.row j (by (clear * - lo; omega)) (by omega)
      have wh : w≠hit j := by simp_all [List.nodup_cons]
      have dis := L.newHit p (by (clear * -; omega)) (by (clear * -; omega)) j (by omega) (by omega)
      exact ((put_run _ _ _ row s f hz).2.2.2 _ (Ne.symm wh) dis.1).trans (clean _ (by (clear * - lo; omega)) (by omega)))]
    exact undo_hit _ _ _ row s _ f hz

theorem put_frame {w sw hit p n} (L : Layout w sw hit p n) (s : State) (m : List Bool)
    (clean : ∀ i : Nat, p ≤ i → i < p+n → s.basis (hit i)=false) :
    let out := run (putAll w sw hit p n) m s
    out.phase=s.phase ∧ ∀ q, q≠w → (∀ i : Nat, p ≤ i → i < p+n → q≠hit i) → out.basis q=s.basis q := by
  induction n generalizing p s with
  | zero => exact ⟨rfl,fun _ _ _ => rfl⟩
  | succ n ih =>
    dsimp only
    rw [front]
    obtain ⟨hp,_,_,same⟩ := put_run _ _ _ (L.row p (by omega) (by omega)) s m (clean _ (by omega) (by omega))
    obtain ⟨tp,ts⟩ := ih L.tail _ (fun j lo hi => by
      have nd := L.row j (by (clear * - lo; omega)) (by omega)
      have nw : hit j≠w := Ne.symm (apart nd).2.1
      exact (same _ nw (L.newHit p (by (clear * -; omega)) (by (clear * -; omega)) j (by (clear * - lo; omega)) (by omega)).1).trans
          (clean _ (by (clear * - lo; omega)) (by omega)))
    exact ⟨tp.trans hp,fun q qw outside =>
      (ts q qw (fun i lo hi => outside i (by (clear * - lo; omega)) (by omega))).trans
      (same q qw (outside _ (by omega) (by omega)))⟩

/-- t is the first exchange, or the end sentinel. Later swap bits are arbitrary.
Every hit site is set to its own comparison with t; waiting survives precisely
when no exchange in the half-open interval consumed it. -/
theorem one_hot {w sw hit p n} (L : Layout w sw hit p n) (s : State) (m : List Bool)
    (t : Nat) (waiting : s.basis w=decide (p ≤ t))
    (clean : ∀ i : Nat, p ≤ i → i < p+n → s.basis (hit i)=false)
    (raw : ∀ i : Nat, p ≤ i → i < p+n → i ≤ t → s.basis (sw i)=decide (i=t)) :
    let out := run (putAll w sw hit p n) m s
    out.basis w=decide (p+n ≤ t) ∧
      ∀ i : Nat, p ≤ i → i < p+n → out.basis (hit i)=decide (i=t) := by
  induction n generalizing p s with
  | zero => exact ⟨by simpa using waiting,fun i lo hi => by (clear * - lo hi; omega)⟩
  | succ n ih =>
    dsimp only
    rw [front]
    let a := run (putHit w (sw p) (hit p)) m s
    have hr := L.row p (by omega) (by omega)
    obtain ⟨_,tag,flag,same⟩ := put_run _ _ _ hr s m (clean _ (by omega) (by omega))
    have hh : a.basis (hit p)=decide (p=t) ∧ a.basis w=decide (p+1 ≤ t) := by
      change _ = _ ∧ _ = _
      by_cases before : p ≤ t
      · have bit := raw p (by (clear * -; omega)) (by (clear * -; omega)) before
        by_cases eq : p=t
        · subst p; simp only [decide_true] at bit; simpa [a,waiting,bit] using And.intro tag flag
        · simpa [a,waiting,before,eq,bit,show p+1 ≤ t by omega] using And.intro tag flag
      · have eq : p≠t := by (clear * - before; omega)
        simpa [a,waiting,before,eq,show ¬p+1 ≤ t by omega] using And.intro tag flag
    have clean' (i : Nat) (lo : p+1 ≤ i) (hi : i < p+1+n) : a.basis (hit i)=false := by
      have nd := L.row i (by (clear * - lo; omega)) (by omega)
      have nw : hit i≠w := Ne.symm (apart nd).2.1
      exact (same _ nw (L.newHit p (by (clear * -; omega)) (by (clear * -; omega)) i (by (clear * - lo; omega)) (by omega)).1).trans
        (clean i (by (clear * - lo; omega)) (by omega))
    obtain ⟨wEnd,hits⟩ := ih L.tail a hh.2 clean' (fun i lo hi small => by
      have nd := L.row i (by (clear * - lo; omega)) (by (clear * - hi; omega))
      have nw : sw i≠w := Ne.symm (apart nd).1
      exact (same _ nw (L.newHit p (by (clear * -; omega)) (by (clear * -; omega)) i (by (clear * - lo; omega)) (by (clear * - hi; omega))).2).trans
        (raw i (by (clear * - lo; omega)) (by (clear * - hi; omega)) small))
    refine ⟨by simpa [Nat.add_assoc,Nat.add_comm 1] using wEnd,fun i lo hi => ?_⟩
    by_cases eq : i=p
    · subst i
      have nw : hit p≠w := Ne.symm (apart hr).2.1
      exact ((put_frame L.tail a m clean').2 _ nw (fun j lj uj =>
        Ne.symm (L.newHit p (by omega) (by omega) j (by (clear * - lj; omega)) (by omega)).1)).trans hh.1
    exact hits i (by (clear * - lo eq; omega)) (by omega)

theorem inactive {w sw hit p n} (L : Layout w sw hit p n) (s : State) (m : List Bool)
    (off : s.basis w=false) (clean : ∀ i : Nat, p ≤ i → i < p+n → s.basis (hit i)=false) :
    run (putAll w sw hit p n) m s=s := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [front]
    obtain ⟨ph,tag,flag,same⟩ := put_run _ _ _ (L.row p (by omega) (by omega)) s m
      (clean p (by omega) (by omega))
    have eq : run (putHit w (sw p) (hit p)) m s=s := by
      apply congrArg₂ State.mk ph
      funext q
      change (run (putHit w (sw p) (hit p)) m s).basis q=s.basis q
      by_cases qw : q=w
      · subst q; simpa [off] using flag
      by_cases qh : q=hit p
      · subst q; simpa [off,clean p (by omega) (by omega)] using tag
      exact same q qw qh
    rw [eq]
    exact ih L.tail (fun i lo hi => clean i (by (clear * - lo; omega)) (by omega))

end ECDSAAdd.Entrant.HighBankFirstHit

end

section

namespace ECDSAAdd.Entrant.StairPacket.PortalAnd
open Arithmetic RecordedQuantum

def target (inverted:Bool) (enable:Option Wire) (a out:Wire) : Program :=
  match enable with
  | none => if inverted then [.CX a out,.X out] else [.CX a out]
  | some e => if inverted then [.CX e out,.CCX e a out] else [.CCX e a out]

def active (enable:Option Wire) (b:BasisState) := enable.elim true b

def chain (inverted:Bool) (enable:Option Wire) (out a:Wire) : List (Wire×Wire) → Program
  | []=>target inverted enable a out
  | (x,t)::rest=>[.CCX a x t]++chain inverted enable out t rest++[.measureX t [] [.CZ a x]]

def cut (a:Wire) (pairs:List (Wire×Wire)) (b:BasisState) :=
  b a && pairs.all (fun p=>b p.1)

def sites (pairs:List (Wire×Wire)) := pairs.flatMap (fun p=>[p.1,p.2])

theorem run_chain (inverted:Bool) (e:Option Wire) (out a:Wire) (pairs:List (Wire×Wire))
    (hn : (out::a::sites pairs).Nodup) (he:∀c∈e,c∉out::a::sites pairs)
    (m:List Bool) (s:State) (hc:∀p∈pairs,s.basis p.2=false) :
    run (chain inverted e out a pairs) m s=
    ⟨s.phase,writeBit s.basis out (s.basis out ^^ (active e s.basis && (inverted ^^ cut a pairs s.basis)))⟩ := by
  induction pairs generalizing a s m with
  | nil =>
    cases e with
    | none =>
      cases inverted <;> simp [chain,target,active,cut,run,writeBit]
    | some c =>
      have co:c≠out:=by have h:=he c (by simp); simp_all
      have ao:a≠out:=Ne.symm (by simpa [sites] using hn)
      cases inverted <;> cases sc:s.basis c <;> cases sa:s.basis a <;>
        simp [chain,target,active,cut,run,writeBit,Function.update,co,ao,sc,sa]
  | cons p rest ih =>
    obtain ⟨x,t⟩:=p
    change (out::a::x::t::sites rest).Nodup at hn
    obtain ⟨oA,oX,oT,oR,aX,aT,aR,xT,xR,tR,ns⟩ :
        out≠a ∧ out≠x ∧ out≠t ∧ out∉sites rest ∧ a≠x ∧ a≠t ∧ a∉sites rest ∧
          x≠t ∧ x∉sites rest ∧ t∉sites rest ∧ (sites rest).Nodup := by simpa [and_assoc] using hn
    have ht:s.basis t=false:=hc (x,t) (by simp)
    let v:State:=⟨s.phase,writeBit s.basis t (s.basis a && s.basis x)⟩
    have enter:run ([.CCX a x t]:Program) m s=v:= by simp [run,ht,v]
    have v_get (q:Wire) (hq:q≠t):v.basis q=s.basis q:=by simp [v,writeBit,hq]
    have vt:v.basis t=(s.basis a && s.basis x):=by simp [v,writeBit]
    have tailSites (p:Wire×Wire) (hp:p∈rest):p.1∈sites rest ∧ p.2∈sites rest := by
      constructor <;> exact List.mem_flatMap.mpr ⟨p,hp,by simp⟩
    have ec (c:Wire) (hc:c∈e) : c≠out ∧ c≠a ∧ c≠x ∧ c≠t ∧ c∉sites rest := by
      have h:=he c hc
      change c∉out::a::x::t::sites rest at h
      simpa [and_assoc] using h
    have next:=ih t (by simp [oT,oR,tR,ns]) (fun c h=>by
      obtain ⟨h0,_,_,h3,h4⟩:=ec c h; simp [h0,h3,h4]) m v (fun p hp=>by
      rw [v_get p.2 (fun h=>tR (h ▸ (tailSites _ hp).2))]
      exact hc p (by simp [hp]))
    have ve:active e v.basis=active e s.basis := by
      cases e with
      | none => rfl
      | some c => exact v_get c (ec c (by simp)).2.2.2.1
    have bits:rest.all (fun p=>v.basis p.1)=rest.all (fun p=>s.basis p.1):=by
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true]
      constructor <;> intro h p hp
      · rw [←v_get p.1 (fun eq=>tR (eq ▸ (tailSites _ hp).1))]
        exact h p hp
      · rw [v_get p.1 (fun eq=>tR (eq ▸ (tailSites _ hp).1))]
        exact h p hp
    have answer:cut t rest v.basis=cut a ((x,t)::rest) s.basis:=by
      simp [cut,vt,bits,Bool.and_assoc]
    simp only [chain,run_append,run_take]
    rw [enter]
    change run ([.measureX t [] [.CZ a x]]:Program) _
      (run (chain inverted e out t rest) m v)=_
    rw [next,v_get out oT,ve,answer]
    generalize (s.basis out ^^ (active e s.basis && (inverted ^^ cut a ((x,t)::rest) s.basis)))=z
    simp only [run]
    generalize (List.drop _ m).headD false=measurementBit
    cases measurementBit <;> simp [v,correct,measureAndCorrect,writeBit,Function.update,oT.symm,
      oA.symm,oX.symm,aT,xT] <;>
      funext q <;> by_cases qt:q=t <;> by_cases qo:q=out <;>
        simp_all [Function.update,writeBit]
end ECDSAAdd.Entrant.StairPacket.PortalAnd

end

section

namespace ECDSAAdd.Entrant.StairPacket.PortalStatic

def good : Instr→Bool
  | .X _ => true
  | .CX c t => decide (c≠t)
  | .CCX a b t => decide (a≠t ∧ b≠t)
  | .measureX _ _ _ => false

theorem proper (p:Program) (h:p.all good=true):ProperProgram p:=by
  intro i hi
  have v:=List.all_eq_true.mp h i hi
  cases i <;> simp_all [good,ProperGate]

def inScan (neg:Wire) (i:Instr) := decide (∀q∈i.wires,q<1556 ∨ q=neg)

theorem separated (p:Program) (qs:List Wire) (neg:Wire) (h:p.all (inScan neg)=true)
    (g:∀q∈qs,1556≤q ∧ q≠neg) : ∀q∈qs,q∉wires p := by
  intro q hq
  have c:=g q hq
  induction p with
  | nil => simp [wires]
  | cons x p ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    simp only [wires,Finset.mem_union,not_or]
    have z:∀q∈x.wires,q<1556 ∨ q=neg:=of_decide_eq_true h.1
    exact ⟨fun member=>(z _ member).elim (fun l=>Nat.not_lt_of_ge c.1 l) c.2,ih h.2⟩
end ECDSAAdd.Entrant.StairPacket.PortalStatic

end

section

namespace ECDSAAdd.Entrant.StairPacket.RailPair
open Arithmetic

def sites (p : List (Wire×Wire)) := p.flatMap (fun t=>[t.1,t.2])
def exchange (c:Wire) (p : List (Wire×Wire)) := p.flatMap (fun t=>cswap c t.2 t.1)

private theorem inside {x : Wire×Wire} {p} (h:x∈p) : x.1∈sites p ∧ x.2∈sites p := by
  constructor
  · exact List.mem_flatMap.mpr ⟨x,h,by simp⟩
  · exact List.mem_flatMap.mpr ⟨x,h,by simp⟩

theorem exchange_run (c : Wire) (p : List (Wire×Wire)) (hn : (c::sites p).Nodup)
    (s : State) (m : List Bool) :
    (run (exchange c p) m s).phase=s.phase ∧
    (∀q,q∉sites p → (run (exchange c p) m s).basis q=s.basis q) ∧
    ∀t∈p, (run (exchange c p) m s).basis t.1=(if s.basis c then s.basis t.2 else s.basis t.1) ∧
          (run (exchange c p) m s).basis t.2=(if s.basis c then s.basis t.1 else s.basis t.2) := by
  induction p generalizing s m with
  | nil =>
    simp [exchange,sites,run]
  | cons pr rest ih =>
    obtain ⟨a,b⟩:=pr
    change (c::a::b::sites rest).Nodup at hn
    have p0:=List.nodup_cons.mp hn
    have p1:=List.nodup_cons.mp p0.2
    have p2:=List.nodup_cons.mp p1.2
    have split : c≠a ∧ c≠b ∧ c∉sites rest ∧ a≠b ∧ a∉sites rest ∧ b∉sites rest := by
      simpa [and_assoc] using And.intro p0.1 (And.intro p1.1 p2.1)
    obtain ⟨ca,cb,ct,ab,aa,bb⟩:=split
    have cw : [c,b,a].Nodup := by simp [ca,cb,ab.symm]
    let t:=run (cswap c b a) m s
    obtain ⟨ph,out,xb,xa⟩:=cswap_correct c b a cw s m
    have keep (q:Wire) (h:q∈sites rest):t.basis q=s.basis q := out q
      (fun e=>bb (e ▸ h)) (fun e=>aa (e ▸ h))
    have cc:t.basis c=s.basis c:=out _ cb ca
    obtain ⟨phase,save,active⟩:=ih (List.nodup_cons.mpr ⟨ct,p2.2⟩) t
      (m.drop (measurementCount (cswap c b a)))
    simp only [exchange,List.flatMap_cons,run_append,run_take]
    refine ⟨phase.trans ph,?_,?_⟩
    · intro q h
      change q∉a::b::sites rest at h
      simp only [List.mem_cons,not_or] at h
      exact (save _ h.2.2).trans (out _ h.2.1 h.1)
    · intro v hv
      rcases List.mem_cons.mp hv with rfl|tail
      · exact ⟨(save a aa).trans xa,(save b bb).trans xb⟩
      · obtain ⟨l,r⟩:=active _ tail
        obtain ⟨ql,qr⟩:=inside tail
        rw [cc,keep _ ql,keep _ qr] at l r
        exact ⟨l,r⟩


end ECDSAAdd.Entrant.StairPacket.RailPair

end

section

namespace ECDSAAdd.Entrant.HighBankFirstHit
open Arithmetic

/-- Postcondition for retiring history tags, preserving the caller's updated
data bank, phase and all other unrelated state. -/
noncomputable def retireBasis (w : Wire) (hit : Nat → Wire) (n : Nat) (initial : Bool)
    (b : BasisState) (q : Wire) : Bool := by
  classical
  exact if q=w then initial else if ∃ i<n, q=hit i then false else b q

private theorem retire_hit {w sw hit n} (L : Layout w sw hit 0 n) (b : BasisState)
    (initial : Bool) (i : Nat) (hi : i<n) : retireBasis w hit n initial b (hit i)=false := by
  obtain ⟨_,wh,_⟩ : w≠sw i ∧ w≠hit i ∧ sw i≠hit i := by
    simpa [and_assoc] using L.row i (by (clear * -; omega)) (by omega)
  simp [retireBasis,Ne.symm wh,show ∃ j<n, hit i=hit j from ⟨i,hi,rfl⟩]

theorem retire_selected {w sw hit n} (L : Layout w sw hit 0 n) (post : State) (m : List Bool)
    (source : ∀ i<n, ∀ j<n, sw i ≠ hit j) (t : Nat)
    (waiting : post.basis w=decide (n ≤ t))
    (tags : ∀ i<n, post.basis (hit i)=decide (i=t))
    (raw : ∀ i<n, i ≤ t → post.basis (sw i)=decide (i=t)) :
    run (dropAll w sw hit 0 n) m post=⟨post.phase,retireBasis w hit n true post.basis⟩ := by
  let before : State := ⟨post.phase,retireBasis w hit n true post.basis⟩
  have clean (i : Nat) (_ : 0 ≤ i) (hi : i<0+n) : before.basis (hit i)=false :=
    retire_hit L post.basis true i (by omega)
  have ready : before.basis w=decide (0 ≤ t) := by simp [before,retireBasis]
  have controls (i : Nat) (_ : 0 ≤ i) (hi : i<0+n) (it : i ≤ t) : before.basis (sw i)=decide (i=t) := by
    have row := L.row i (by omega) hi
    obtain ⟨wa,_,_⟩ : w≠sw i ∧ w≠hit i ∧ sw i≠hit i := by simpa [and_assoc] using row
    have aw := Ne.symm wa
    have outside : ¬∃ j<n, sw i=hit j := fun ⟨j,hj,eq⟩ => source i (by omega) j hj eq
    simpa [before,retireBasis,aw,outside] using raw i (by (clear * - hi; omega)) it
  obtain ⟨flag,rec⟩ := one_hot L before [] t ready clean controls
  obtain ⟨ph,frame⟩ := put_frame L before [] clean
  have exactState : run (putAll w sw hit 0 n) [] before=post := by
    apply congrArg₂ State.mk ph
    funext q
    change (run (putAll w sw hit 0 n) [] before).basis q=post.basis q
    by_cases qw : q=w
    · subst q; simpa [waiting] using flag
    by_cases tag : ∃ i<n, q=hit i
    · obtain ⟨i,hi,eq⟩ := tag; subst q
      exact (rec i (by (clear * -; omega)) (by omega)).trans (tags i hi).symm
    have h := frame q qw (fun i _ hi eq => tag ⟨i,by omega,eq⟩)
    simpa [before,retireBasis,qw,tag] using h
  have undone := undo_all L before m [] clean
  rw [exactState] at undone
  exact undone

theorem retire_inactive {w sw hit n} (L : Layout w sw hit 0 n) (post : State) (m : List Bool)
    (waiting : post.basis w=false) (tags : ∀ i<n, post.basis (hit i)=false) :
    run (dropAll w sw hit 0 n) m post=post := by
  have clean (i : Nat) (_ : 0 ≤ i) (hi : i<0+n) := tags i (by omega)
  have h := undo_all L post m [] clean
  rwa [inactive L post [] waiting clean] at h

end ECDSAAdd.Entrant.HighBankFirstHit

end

section

namespace ECDSAAdd.Entrant.StairPacket.RailPair
open Arithmetic

def transfer (inverse:Bool) (p:List (Wire×Wire)) : Program :=
  p.flatMap (fun ⟨a,b⟩=>if inverse then [.CX b a,.CX a b] else [.CX a b,.CX b a])

/-- The forward transfer clears a positive source after moving it onto
the already-cleared magnitude. The reverse transfer moves it back. -/
theorem transfer_run (inv:Bool) (p:List (Wire×Wire)) (hn:(sites p).Nodup)
    (m:List Bool) (s:State) (hc:∀w∈p,s.basis (if inv then w.1 else w.2)=false) :
    let t:=run (transfer inv p) m s
    t.phase=s.phase ∧ (∀q,q∉sites p → t.basis q=s.basis q) ∧
    ∀w∈p,t.basis w.1=s.basis w.2 ∧ t.basis w.2=s.basis w.1 := by
  induction p generalizing s m with
  | nil => simp [sites,transfer,run]
  | cons pr rest ih =>
    obtain ⟨a,b⟩:=pr
    change (a::b::sites rest).Nodup at hn
    have ⟨ab,ar,br,nt⟩:a≠b ∧ a∉sites rest ∧ b∉sites rest ∧ (sites rest).Nodup:=by simpa [and_assoc] using hn
    let v:State:=⟨s.phase,writeBit (writeBit s.basis a (s.basis b)) b (s.basis a)⟩
    have hv (q:Wire) (ha:q≠a) (hb:q≠b):v.basis q=s.basis q:=by simp [v,writeBit,ha,hb]
    have inside (x:Wire×Wire) (hx:x∈rest):x.1∈sites rest ∧ x.2∈sites rest:=by
      constructor <;> exact List.mem_flatMap.mpr ⟨x,hx,by simp⟩
    have vr (q:Wire) (hq:q∈sites rest):v.basis q=s.basis q:=hv q (fun eq=>ar (eq ▸ hq)) (fun eq=>br (eq ▸ hq))
    have head:=hc (a,b) (by simp)
    let first:Program:=if inv then [.CX b a,.CX a b] else [.CX a b,.CX b a]
    have action:run first m s=v:=by
      cases inv <;> simp only [Bool.false_eq_true,ite_false,ite_true] at head <;>
        simp [first,run,writeBit,Function.update,v,ab,ab.symm,head];
        funext q; by_cases q0:q=a <;> by_cases q1:q=b <;> simp_all [Function.update]
    have next:=ih nt (m.drop (measurementCount first)) v (fun w hw=>by
      rw [vr _ (by cases inv <;> simp [(inside w hw).1,(inside w hw).2])]
      exact hc w (List.mem_cons_of_mem _ hw))
    rw [show transfer inv ((a,b)::rest)=first++transfer inv rest from rfl]
    simp only [run_append,run_take,action]
    refine ⟨next.1,?_,?_⟩
    · intro q hq
      change q∉a::b::sites rest at hq
      simp only [List.mem_cons,not_or] at hq
      exact (next.2.1 q hq.2.2).trans (hv q hq.1 hq.2.1)
    · intro w hw
      rcases List.mem_cons.mp hw with rfl|hr
      · exact ⟨(next.2.1 _ ar).trans (by simp [v,writeBit,ab]),(next.2.1 _ br).trans (by simp [v,writeBit])⟩
      · obtain ⟨x,y⟩:=next.2.2 w hr
        exact ⟨x.trans (vr _ (inside _ hr).2),y.trans (vr _ (inside _ hr).1)⟩

end ECDSAAdd.Entrant.StairPacket.RailPair

end

section

namespace ECDSAAdd.Entrant.StairPacket.PortalAnd
open Arithmetic
open List

def digits (a:Wire) (ps:List (Wire×Wire)) := a::ps.map Prod.fst
def latch (reverseOrder:Bool) (e:Option Wire) (out a:Wire) (ps:List (Wire×Wire)) : Program :=
  let ds:=digits a ps
  notRegister ds ++ chain true e out a ps ++ notRegister (if reverseOrder then ds.reverse else ds)

private theorem items (ps:List (Wire×Wire)) : ps.map Prod.fst <+ sites ps ∧ ps.map Prod.snd <+ sites ps := by
  induction ps with
  | nil => exact ⟨.slnil,.slnil⟩
  | cons p rest ih =>
    change p.1 :: rest.map Prod.fst <+ p.1 :: p.2 :: sites rest ∧
      p.2 :: rest.map Prod.snd <+ p.1 :: p.2 :: sites rest
    exact ⟨(ih.1.cons _).cons₂ _,(ih.2.cons₂ _).cons _⟩

private theorem cross (ps:List (Wire×Wire)) (hn:(sites ps).Nodup) :
    ∀ p∈ps,p.2∉ps.map Prod.fst := by
  induction ps with
  | nil => simp
  | cons r rs ih =>
    change (r.1::r.2::sites rs).Nodup at hn
    have ⟨ab,ar,br,n⟩ : r.1≠r.2 ∧ r.1∉sites rs ∧ r.2∉sites rs ∧ (sites rs).Nodup := by simpa [and_assoc] using hn
    intro p hp
    rcases List.mem_cons.mp hp with rfl|hp
    · simpa using And.intro ab.symm (fun h=>br ((items rs).1.subset h))
    · have hm:p.2∈sites rs := (items rs).2.subset (List.mem_map.mpr ⟨p,hp,rfl⟩)
      simpa using And.intro (fun (e:p.2=r.1)=>ar (e ▸ hm)) (ih n p hp)

theorem run_latch (rev:Bool) (e:Option Wire) (out a:Wire) (ps:List (Wire×Wire))
    (hn:(out::a::sites ps).Nodup) (he:∀c∈e,c∉out::a::sites ps)
    (s:State) (m:List Bool) (clean:∀p∈ps,s.basis p.2=false) :
    run (latch rev e out a ps) m s=
      ⟨s.phase,writeBit s.basis out (s.basis out ^^ (active e s.basis && (digits a ps).any s.basis))⟩ := by
  have ds : digits a ps <+ a::sites ps := (items ps).1.cons₂ a
  have hp0:=List.nodup_cons.mp hn
  have ha:=List.nodup_cons.mp hp0.2
  have nd: (digits a ps).Nodup:=hp0.2.sublist ds
  have oo:out∉digits a ps:=fun h=>hp0.1 (ds.subset h)
  let b:BasisState:=fun q=>if q∈digits a ps then !s.basis q else s.basis q
  have tz (p:Wire×Wire) (hp:p∈ps) : b p.2=false := by
    have subset:p.2∈sites ps:=(items ps).2.subset (List.mem_map.mpr ⟨p,hp,rfl⟩)
    have no:p.2∉digits a ps := by
      simpa [digits] using And.intro (fun (eq:p.2=a)=>ha.1 (eq ▸ subset)) (cross _ ha.2 p hp)
    simp [b,no,clean p hp]
  have ac:active e b=active e s.basis:=by
    cases e with
    | none => rfl
    | some v =>
      have h:v∉digits a ps:=fun mem=>he v (by simp) (List.mem_cons_of_mem _ (ds.subset mem))
      simp [active,b,h]
  have orCut:(!cut a ps b)=(digits a ps).any s.basis := by
    simp only [cut,digits,List.any_cons,Bool.not_and]
    have head : b a= !s.basis a:=by simp [b,digits]
    rw [head,Bool.not_not]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',List.all_eq_false,List.any_eq_true,List.mem_map]
    constructor
    · rintro ⟨p,hp,h⟩
      have inc:p.1∈digits a ps:=List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p,hp,rfl⟩)
      exact ⟨_,⟨p,hp,rfl⟩,by simpa [b,inc] using h⟩
    · rintro ⟨q,⟨p,hp,rfl⟩,h⟩
      have inc:p.1∈digits a ps:=List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p,hp,rfl⟩)
      exact ⟨p,hp,by simp [b,inc,h]⟩
  let v:State:=⟨s.phase,b⟩
  have middle:=run_chain true e out a ps hn he (m.drop (measurementCount (notRegister (digits a ps)))) v tz
  have ends:(if rev then (digits a ps).reverse else digits a ps).Nodup:=by cases rev <;> simp [nd]
  simp only [latch,run_append,run_take]
  rw [notRegister_correct _ nd]
  change run (notRegister _) _ (run (chain true e out a ps) _ v)=_
  rw [middle,notRegister_correct _ ends]
  apply congrArg (State.mk s.phase)
  funext q
  have ord : q∈(if rev then (digits a ps).reverse else digits a ps) ↔ q∈digits a ps := by cases rev <;> simp
  change (if q∈_ then !_ else _) = _
  rw [if_congr ord rfl rfl]
  have outVal : v.basis out=s.basis out := by simp [v,b,oo]
  simp only [Bool.true_xor,orCut,show v.basis=b by rfl,ac] at *
  by_cases qm:q∈digits a ps <;> by_cases qo:q=out <;>
    simp_all [v,b,writeBit,Function.update]

end ECDSAAdd.Entrant.StairPacket.PortalAnd

end

section

namespace ECDSAAdd.Entrant.StairPacket.RailPair
open Arithmetic

theorem flip_run (c:Wire) (xs:List Wire) (outside:c∉xs) (nd:xs.Nodup) (s:State) (m:List Bool) :
    run (signComplement c xs) m s=⟨s.phase,fun q=>if q∈xs then s.basis q ^^ s.basis c else s.basis q⟩ := by
  induction xs generalizing s m with
  | nil => simp [signComplement,run]
  | cons a r ih =>
    have ar: a∉r:=(List.nodup_cons.mp nd).1
    have ⟨ca,cr⟩:c≠a ∧ c∉r:=by simpa using outside
    let t:State:=⟨s.phase,writeBit s.basis a (s.basis a ^^ s.basis c)⟩
    change run (signComplement c r) m t=_
    rw [ih cr (List.nodup_cons.mp nd).2]
    apply congrArg (State.mk s.phase)
    funext q
    by_cases qa:q=a <;> by_cases qr:q∈r <;> simp_all [t,writeBit,Function.update]

def scan (aTop bTop g neg:Wire) (pairs:List (Wire×Wire)) : Program :=
  [.CX aTop neg,.CX bTop neg]++exchange g pairs++signComplement neg (pairs.map Prod.snd)

structure ScanGeometry (a b g neg:Wire) (p:List (Wire×Wire)) : Prop where
  unique : (neg::g::sites p).Nodup
  highs : (a,b)∈p
  right : (p.map Prod.snd).Nodup
  split : ∀v∈p,v.1∉p.map Prod.snd

theorem scan_run (a b g n:Wire) (p:List (Wire×Wire)) (loc:ScanGeometry a b g n p)
    (s:State) (m:List Bool) (clean:s.basis n=false) :
    let t:=run (scan a b g n p) m s
    let neg:=s.basis a ^^ s.basis b
    t.phase=s.phase ∧ t.basis n=neg ∧
    (∀q,q≠n → q∉sites p → t.basis q=s.basis q) ∧
    ∀v∈p,t.basis v.1=(if s.basis g then s.basis v.2 else s.basis v.1) ∧
      t.basis v.2=((if s.basis g then s.basis v.1 else s.basis v.2) ^^ neg) := by
  have ins (v:Wire×Wire) (h:v∈p):v.1∈sites p ∧ v.2∈sites p:=by constructor <;> exact List.mem_flatMap.mpr ⟨v,h,by simp⟩
  have right_sites (q:Wire) (hq:q∈p.map Prod.snd):q∈sites p:=by
    obtain ⟨v,hv,rfl⟩:=List.mem_map.mp hq
    exact (ins _ hv).2
  obtain ⟨ng,ns,gp⟩ : n≠g ∧ n∉sites p ∧ (g::sites p).Nodup:=by
    have z:=List.nodup_cons.mp loc.unique
    simpa [and_assoc] using z
  have an:a≠n:=fun e=>ns (e ▸ (ins _ loc.highs).1)
  have bn:b≠n:=fun e=>ns (e ▸ (ins _ loc.highs).2)
  let flag:=s.basis a ^^ s.basis b
  let first:State:=⟨s.phase,writeBit s.basis n flag⟩
  have pre:run ([.CX a n,.CX b n]:Program) m s=first:=by
    simp [first,flag,run,writeBit,Function.update,bn,clean]
  have base (q:Wire) (h:q≠n):first.basis q=s.basis q:=by simp [first,writeBit,h]
  have fin (q:Wire) (h:q∈sites p):first.basis q=s.basis q:=base q (fun e=>ns (e ▸ h))
  let mid:=run (exchange g p) m first
  obtain ⟨ph,keep,xy⟩:=exchange_run g p gp first m
  have mn:mid.basis n=flag:=(keep n ns).trans (by simp [first,writeBit])
  have notR:n∉p.map Prod.snd:=fun h=>ns (right_sites _ h)
  have data (w:Wire×Wire) (hw:w∈p):mid.basis w.1=(if s.basis g then s.basis w.2 else s.basis w.1) ∧
      mid.basis w.2=(if s.basis g then s.basis w.1 else s.basis w.2):= by
    have h:=xy _ hw
    rw [base g ng.symm,fin _ (ins _ hw).1,fin _ (ins _ hw).2] at h
    exact h
  simp only [scan,run_append,run_take,pre]
  change _ ∧ _ ∧ _ ∧ _
  rw [show (run (exchange g p) (m.drop (measurementCount ([.CX a n,.CX b n]:Program))) first)=mid by rfl]
  rw [flip_run _ _ notR loc.right]
  refine ⟨ph,by simp [notR,mn,flag],?_,?_⟩
  · intro q qn hq
    have nr:q∉p.map Prod.snd:=fun h=>hq (right_sites _ h)
    simp only [if_neg nr]
    exact (keep _ hq).trans (base _ qn)
  · intro v hv
    have vr:v.2∈p.map Prod.snd:=List.mem_map.mpr ⟨v,hv,rfl⟩
    simp [loc.split v hv,vr,(data _ hv).1,(data _ hv).2,mn,flag]

end ECDSAAdd.Entrant.StairPacket.RailPair

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave225Hit
open Partial HighBankFirstHit
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000

end ECDSAAdd.Entrant.StairPacket.Leave225Hit

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave240Hit
open Partial HighBankFirstHit
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000

end ECDSAAdd.Entrant.StairPacket.Leave240Hit

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave255Hit
open Partial HighBankFirstHit
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000

end ECDSAAdd.Entrant.StairPacket.Leave255Hit

end

section

namespace ECDSAAdd.Entrant.StairPacket.Portal225Flag
open Arithmetic PortalAnd
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
end ECDSAAdd.Entrant.StairPacket.Portal225Flag

end

section

namespace ECDSAAdd.Entrant.StairPacket.Portal270Flag
open Arithmetic PortalAnd
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
end ECDSAAdd.Entrant.StairPacket.Portal270Flag

end

section

namespace ECDSAAdd.Entrant.StairPacket.PortalAnd
open Arithmetic

def backward (e:Option Wire) (out a:Wire) : List (Wire×Wire) → Program
  | []=>(target true e a out).reverse
  | (x,t)::rest=>[.CCX a x t]++backward e out t rest++[.measureX t [] [.CZ a x]]

private theorem target_swap (e:Option Wire) (out a:Wire) (a0:a≠out)
    (e0:∀c∈e,c≠out) (m:List Bool) (s:State) :
    run ((target true e a out).reverse) m s=run (target true e a out) m s:=by
  cases e with
  | none =>
    cases v:s.basis a <;> cases w:s.basis out <;> simp [target,run,writeBit,Function.update,a0,v,w]
  | some c =>
    have ca:c≠out:=e0 c (by simp)
    cases v:s.basis a <;> cases w:s.basis out <;> cases k:s.basis c <;>
      simp [target,run,writeBit,Function.update,a0,ca,v,w,k]

theorem back_count (e:Option Wire) (out a:Wire) (ps:List (Wire×Wire)):
    measurementCount (backward e out a ps)=measurementCount (chain true e out a ps):=by
  induction ps generalizing a with
  | nil => cases e <;> rfl
  | cons p rest ih =>
    cases p
    simp only [backward,chain,measurementCount_append,ih]

theorem back_is_chain (e:Option Wire) (out a:Wire) (ps:List (Wire×Wire))
    (out0:out≠a) (outs:out∉sites ps) (en:∀c∈e,c≠out) (m:List Bool) (s:State) :
    run (backward e out a ps) m s=run (chain true e out a ps) m s:=by
  induction ps generalizing a m s with
  | nil => exact target_swap e out a out0.symm en m s
  | cons p rest ih =>
    obtain ⟨v,t⟩:=p
    change out∉v::t::sites rest at outs
    simp only [List.mem_cons,not_or] at outs
    simp only [backward,chain,run_append,run_take,measurementCount_append,back_count]
    rw [ih t outs.2.1 outs.2.2]

def backwardLatch (rev:Bool) (e:Option Wire) (out a:Wire) (ps:List (Wire×Wire)) : Program :=
  let ds:=digits a ps
  notRegister (if rev then ds else ds.reverse) ++ backward e out a ps ++ notRegister ds.reverse

theorem backward_latch (rev:Bool) (e:Option Wire) (out a:Wire) (ps:List (Wire×Wire))
    (hn:(out::a::sites ps).Nodup) (he:∀c∈e,c∉out::a::sites ps)
    (s:State) (m:List Bool) (clean:∀p∈ps,s.basis p.2=false) :
    run (backwardLatch rev e out a ps) m s=
      ⟨s.phase,writeBit s.basis out (s.basis out ^^ (active e s.basis && (digits a ps).any s.basis))⟩ := by
  have hh:=run_latch true e out a ps hn he s m clean
  have ds:(digits a ps).Nodup := by
    have sub: (digits a ps).Sublist (a::sites ps):=by
      apply List.Sublist.cons₂
      clear hh clean he hn
      induction ps with
      | nil => exact .slnil
      | cons p r ih => exact (ih.cons _).cons₂ _
    exact (List.nodup_cons.mp hn).2.sublist sub
  have hnone:out≠a ∧ out∉sites ps:=by simpa using (List.nodup_cons.mp hn).1
  have en:∀c∈e,c≠out:=fun c h eq=>he c h (List.mem_cons.mpr (Or.inl eq))
  have swap (t:State) (tapeA tapeB:List Bool):run (notRegister (digits a ps).reverse) tapeA t=
      run (notRegister (digits a ps)) tapeB t:= by
    rw [notRegister_correct _ (by simpa using ds),notRegister_correct _ ds]
    simp only [List.mem_reverse]
  have quiet (xs:List Wire):measurementCount (notRegister xs)=0:=by
    induction xs with
    | nil => rfl
    | cons q r ih => exact ih
  cases rev <;> simp only [backwardLatch,latch,Bool.false_eq_true,ite_false,ite_true,run_append,run_take,
    measurementCount_append,quiet,Nat.zero_add,List.drop_zero,back_count] at hh ⊢
  · rw [back_is_chain _ _ _ _ hnone.1 hnone.2 en,swap s _ (List.take 0 (List.take (measurementCount (chain true e out a ps)) m)),run_take]
    exact hh
  · rw [back_is_chain _ _ _ _ hnone.1 hnone.2 en,run_take]
    exact hh

end ECDSAAdd.Entrant.StairPacket.PortalAnd

end

section

namespace ECDSAAdd.Entrant.StairPacket.RailPair
open Arithmetic

def store (g n:Wire) (lo hi:List (Wire×Wire)):Program :=
  transfer false hi ++ signComplement n (lo.map Prod.snd) ++ exchange g lo

structure StoreGeometry (g n:Wire) (lo hi:List (Wire×Wire)) : Prop where
  lo_ok : (g::sites lo).Nodup
  hi_ok : (sites hi).Nodup
  ng : n≠g
  nh : n∉sites hi
  nl : n∉sites lo
  gh : g∉sites hi
  split : ∀ q∈sites lo,q∉sites hi
  rights : (lo.map Prod.snd).Nodup
  lr : ∀p∈lo,p.1∉lo.map Prod.snd

theorem store_run (g n:Wire) (lo hi:List (Wire×Wire)) (L:StoreGeometry g n lo hi)
    (s:State) (m:List Bool) (clear:∀p∈hi,s.basis p.2=false) :
    let t:=run (store g n lo hi) m s
    t.phase=s.phase ∧
    (∀q,q∉sites lo → q∉sites hi → t.basis q=s.basis q) ∧
    (∀p∈hi,t.basis p.1=false ∧ t.basis p.2=s.basis p.1) ∧
    (∀p∈lo,t.basis p.1=(if s.basis g then s.basis p.2 ^^ s.basis n else s.basis p.1) ∧
      t.basis p.2=(if s.basis g then s.basis p.1 else s.basis p.2 ^^ s.basis n)) := by
  have inside (p:Wire×Wire) (ps:List (Wire×Wire)) (h:p∈ps):p.1∈sites ps ∧ p.2∈sites ps:=by
    constructor <;> exact List.mem_flatMap.mpr ⟨p,h,by simp⟩
  have subR (q:Wire) (hq:q∈lo.map Prod.snd):q∈sites lo:=by
    obtain ⟨p,h,rfl⟩:=List.mem_map.mp hq;exact (inside _ _ h).2
  let u:=run (transfer false hi) m s
  have src:=transfer_run false hi L.hi_ok m s clear
  have up:u.phase=s.phase:=src.1
  have un:u.basis n=s.basis n:=src.2.1 _ L.nh
  have ug:u.basis g=s.basis g:=src.2.1 _ L.gh
  let v:=run (signComplement n (lo.map Prod.snd)) (m.drop (measurementCount (transfer false hi))) u
  have flip:v=⟨u.phase,fun q=>if q∈lo.map Prod.snd then u.basis q ^^ u.basis n else u.basis q⟩:=
    flip_run _ _ (fun h=>L.nl (subR _ h)) L.rights _ _
  have stay (q:Wire) (h:q∉sites lo):v.basis q=u.basis q:=by rw [flip];exact if_neg (fun hq=>h (subR _ hq))
  have gl:g∉sites lo:=(List.nodup_cons.mp L.lo_ok).1
  have vg:v.basis g=s.basis g:=(stay _ gl).trans ug
  have pair (p:Wire×Wire) (hp:p∈lo):v.basis p.1=s.basis p.1 ∧ v.basis p.2=(s.basis p.2 ^^ s.basis n):=by
    have r:p.2∈lo.map Prod.snd:=List.mem_map.mpr ⟨p,hp,rfl⟩
    have h:=inside _ _ hp
    rw [flip]
    simp [r,L.lr _ hp,src.2.1 _ (L.split _ h.1),src.2.1 _ (L.split _ h.2),un,u]
  let ms:=m.drop (measurementCount (transfer false hi ++ signComplement n (lo.map Prod.snd)))
  have final:=exchange_run g lo L.lo_ok v ms
  simp only [store,run_append,run_take]
  change (run _ ms v).phase=s.phase ∧ _ ∧ _ ∧ _
  refine ⟨final.1.trans ((congrArg State.phase flip).trans up),?_,?_,?_⟩
  · intro q l h
    exact ((final.2.1 q l).trans (stay q l)).trans (src.2.1 q h)
  · intro p hp
    have ⟨x,y⟩:=inside _ _ hp
    have no (q:Wire) (h:q∈sites hi):q∉sites lo:=fun ql=>L.split _ ql h
    have h:=src.2.2 _ hp
    exact ⟨((final.2.1 _ (no _ x)).trans (stay _ (no _ x))).trans (h.1.trans (clear _ hp)),
      ((final.2.1 _ (no _ y)).trans (stay _ (no _ y))).trans h.2⟩
  · intro p hp
    have h:=final.2.2 _ hp
    rw [vg,(pair _ hp).1,(pair _ hp).2] at h
    exact h

end ECDSAAdd.Entrant.StairPacket.RailPair

end

section

namespace ECDSAAdd.Entrant.StairPacket.PortalAnd
open Arithmetic RecordedQuantum

theorem measure_and (a b t:Wire) (s:State) (m:List Bool)
    (aa:a≠t) (bb:b≠t) (h:s.basis t=(s.basis a && s.basis b)) :
    run [.measureX t [] [.CZ a b]] m s=⟨s.phase,writeBit s.basis t false⟩ := by
  simp only [run]
  cases m.headD false <;> simp [measureAndCorrect,correct,writeBit,aa,bb,h]


-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.PortalAnd.threshold_run
def threshold (a b t out:Wire) (rest:List (Wire×Wire)) : Program :=
  [.CCX a b t] ++ latch true none out t rest ++ [.measureX t [] [.CZ a b]]

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.PortalAnd.threshold_run

end ECDSAAdd.Entrant.StairPacket.PortalAnd

end

section

namespace ECDSAAdd.Entrant.StairPacket.PortalValues
open Arithmetic

theorem full (l:List Wire) (sign:Wire) (s:BasisState) (v:Int)
    (sv:signedRegValue (l++[sign]) s=v) :
    s sign=SkywalkRails.neg v ∧
    regValue (l++[sign]) (fun q=>s q ^^ s sign)=v.natAbs-(s sign).toNat := by
  refine ⟨(signedRegValue_sign _ _ _).trans (congrArg _ sv),?_⟩
  have val:=signedRegValue_msb l sign s
  rw [sv] at val
  have lim:=regValue_lt (l++[sign]) s
  simp only [List.length_append,List.length_singleton] at lim
  cases h:s sign with
  | false =>
    simp only [Bool.xor_false,Bool.toNat_false,Nat.sub_zero]
    rw [h] at val
    simp only [Bool.false_eq_true,ite_false,Int.sub_zero] at val
    rw [val,Int.natAbs_natCast]
  | true =>
    simp only [Bool.xor_true,Bool.toNat_true,regValue_complement,List.length_append,List.length_singleton]
    rw [h] at val
    simp only [ite_true] at val
    have neg:v<0:=by (clear * - lim val; omega)
    cases v with
    | ofNat k => omega
    | negSucc k =>
      change _=(k+1)-1
      change -((k: Int)+1)=(regValue (l++[sign]) s:Int)-((2^(l.length+1):Nat):Int) at val
      (clear * - val; omega)

theorem positive (l:List Wire) (sign:Wire) (s:BasisState) (v:Nat)
    (sv:signedRegValue (l++[sign]) s=v) : s sign=false ∧ regValue (l++[sign]) s=v := by
  obtain ⟨n,h⟩:=full l sign s _ sv
  have clear:s sign=false:=by simpa [SkywalkRails.neg] using n
  rw [clear] at h
  exact ⟨clear,by simpa using h⟩

theorem shiftedValue (r:List Wire) (k:Nat) (hk:k≤r.length) (s:BasisState) :
    regValue (r.drop k) s=regValue r s/2^k := by
  have split:=regValue_append (r.take k) (r.drop k) s
  rw [List.take_append_drop,List.length_take,Nat.min_eq_left hk] at split
  have lo:regValue (r.take k) s<2^k:=by simpa only [List.length_take,Nat.min_eq_left hk] using regValue_lt (r.take k) s
  rw [split,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt lo,Nat.zero_add]

end ECDSAAdd.Entrant.StairPacket.PortalValues

end

section

namespace ECDSAAdd.Entrant.IntegerHigh
open SkywalkNat

def valueBits : List Bool → Nat
  | [] => 0
  | b::bs => b.toNat + 2*valueBits bs

def lead : List Bool → Nat
  | [] => 0
  | false::bs => lead bs+1
  | true::_ => 0

theorem lead_le (bs : List Bool) : lead bs ≤ bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [lead]; omega

theorem value_lt (bs : List Bool) : valueBits bs < 2^bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih => cases b <;> simp [valueBits,pow_succ] <;> omega

theorem all_ones (bs : List Bool) :
    bs.all id=true ↔ valueBits bs+1=2^bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    cases b <;> simp [valueBits,pow_succ,ih] <;> omega

private theorem value_append (xs ys : List Bool) :
    valueBits (xs++ys)=valueBits xs+2^xs.length*valueBits ys := by
  induction xs with
  | nil => simp [valueBits]
  | cons b bs ih => simp only [List.cons_append,valueBits,List.length_cons,ih,pow_succ]; ring

private theorem low_positive (bs : List Bool) (n : Nat) (bound : lead bs < bs.length)
    (within : lead bs < n) : 0<valueBits (bs.take n) := by
  induction bs generalizing n with
  | nil => simp [lead] at bound
  | cons b bs ih =>
    cases n with
    | zero => (clear * - within; omega)
    | succ n =>
      cases b with
      | true => simp [valueBits]
      | false =>
        simp only [lead,List.length_cons] at bound within
        have := ih n (by (clear * - bound; omega)) (by omega)
        simp [valueBits]; omega

/-- The branch taken by the suffix AND of the recorded parity bits. -/
def negative (bs : List Bool) := decide (0<lead bs) && (bs.drop (lead bs+lead bs)).all id

theorem selector (bs : List Bool) (nonempty : bs.length>0) :
    negative bs=true ↔ 2^bs.length < valueBits bs+2^(lead bs+lead bs) := by
  by_cases z : lead bs=0
  · simp [negative,z]; have := value_lt bs; omega
  let n := lead bs+lead bs
  have le := lead_le bs
  have nz : 0<lead bs := by (clear * - z; omega)
  have early : lead bs<n := by dsimp [n]; (clear * - nz; omega)
  by_cases «over» : bs.length<n
  · have grow := Nat.pow_lt_pow_right (a:=2) (by decide : 1<2) «over»
    simp only [negative,decide_eq_true_eq.mpr nz,Bool.true_and]
    change (bs.drop n).all id=true ↔ _ < _+2^n
    rw [List.drop_eq_nil_of_le (Nat.le_of_lt «over»)]
    simp only [List.all_nil,true_iff]
    (clear * - grow; omega)
  have hn : n≤bs.length := by omega
  let lo := bs.take n
  let hi := bs.drop n
  have ll : lo.length=n := by simp [lo,List.length_take,Nat.min_eq_left hn]
  have lh : hi.length=bs.length-n := by simp [hi]
  have split : valueBits bs=valueBits lo+2^n*valueBits hi := by
    have h := value_append lo hi
    simpa [lo,hi,ll,List.length_take,Nat.min_eq_left hn] using h
  have low := low_positive bs n (by omega) early
  have cap : valueBits lo<2^n := by simpa [ll] using value_lt lo
  have hcap := value_lt hi
  have exponent : 2^bs.length=2^n*2^hi.length := by rw [←pow_add]; congr 1; omega
  simp only [negative,decide_eq_true_eq.mpr nz,Bool.true_and]
  change hi.all id=true ↔ _ < _+2^n
  rw [all_ones,exponent,split]
  constructor
  · intro eq
    rw [←eq]; dsimp only [lo] at *; nlinarith
  · intro cmp
    by_contra! h
    have bound : valueBits hi+2 ≤ 2^hi.length := by (clear * - hcap h; omega)
    have m := Nat.mul_le_mul_left (2^n) bound
    nlinarith

def oddBits (ls : List Nat) := ls.map (fun l => decide (l≠0))

theorem mask_bits (ls : List Nat) : valueBits (oddBits ls)=mask ls := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    by_cases z : l=0 <;> simp [oddBits,valueBits,mask,z,oddBits] at ih ⊢ <;> omega

theorem lead_wait (k B s : Nat) (ready : guard k s ≤ B) :
    lead (oddBits (letters k ⟨s,B⟩))=wait k s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    have hh : 2*guard k s+s ≤ B := (guard_step ready).1
    have lo : s < B := (guard_step ready).2
    by_cases e : s%2=0
    · have st : step ⟨s,B⟩=⟨s/2,B⟩ := by
        by_cases z : s=0
        · subst s; rfl
        · simp [step,z,e]
      have gm := guard_mono k (a:=s/2) (b:=s) (by (clear * - e; omega))
      have tail := ih (s/2) (by omega)
      simpa [letters,oddBits,letter,wait,e,st,lead] using congrArg Nat.succ tail
    · simp [letters,oddBits,letter,wait,e,show s<B by omega,lead]



theorem corrected_digit (k B s V : Nat) (hk : 0<k) (ready : guard k s ≤ B)
    (odd : B%2=1) (small : s<V) (low : 2*(2^k*V)≤B+s) (high : B+s<3*(2^k*V)) :
    let z : SkywalkNat.State := ⟨s,B⟩
    let out := step^[k] z
    let bits := oddBits (letters k z)
    let d := (out.u+out.v)/(2^(wait k s)*V)
    d = if d=2 then 2 else if negative bits then 1 else 3 := by
  dsimp only
  have len (n : Nat) (z : SkywalkNat.State) : (oddBits (letters n z)).length=n := by
    induction n generalizing z with
    | zero => rfl
    | succ n ih => simpa [oddBits,letters] using congrArg Nat.succ (ih (step z))
  have rule := selector (oddBits (letters k ⟨s,B⟩)) (by rwa [len])
  rw [len,mask_bits,lead_wait k B s ready] at rule
  obtain ⟨_,cross⟩ := right_digit k B s V ready odd small low high
  split
  next h => exact h
  next h =>
    specialize cross h
    split
    next neg => simpa only [if_pos (rule.mp neg)] using cross
    next pos => simpa only [if_neg (fun h => pos (rule.mpr h))] using cross

theorem corrected_digit17 (k B s V : Nat) (hk : 0<k) (ready : guard k s ≤ B)
    (odd : B%2=1) (small : s<V) (low : 2^k*V≤B+s) (high : B+s<2*(2^k*V)) :
    let z : SkywalkNat.State := ⟨s,B⟩
    let out := step^[k] z
    let bits := oddBits (letters k z)
    let d := (out.u+out.v)/(2^(wait k s)*V)
    d = if d=1 then 1 else if negative bits then 0 else 2 := by
  dsimp only
  have len (n : Nat) (z : SkywalkNat.State) : (oddBits (letters n z)).length=n := by
    induction n generalizing z with
    | zero => rfl
    | succ n ih => simpa [oddBits,letters] using congrArg Nat.succ (ih (step z))
  have rule := selector (oddBits (letters k ⟨s,B⟩)) (by rwa [len])
  rw [len,mask_bits,lead_wait k B s ready] at rule
  obtain ⟨_,cross⟩ := right_digit17 k B s V ready odd small low high
  split
  next h => exact h
  next h =>
    specialize cross h
    split
    next neg => simpa only [if_pos (rule.mp neg)] using cross
    next pos => simpa only [if_neg (fun h => pos (rule.mpr h))] using cross

end ECDSAAdd.Entrant.IntegerHigh

end

section

namespace ECDSAAdd.Entrant.StairPacket.PortalCut

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.PortalCut.orientation
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.PortalCut.clear_value
end ECDSAAdd.Entrant.StairPacket.PortalCut

end

section

namespace ECDSAAdd.Entrant.StairPacket.PortalAnd
open Arithmetic



-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.PortalAnd.flags_run
end ECDSAAdd.Entrant.StairPacket.PortalAnd

end

section

namespace ECDSAAdd.Entrant.StairPacket
open Arithmetic RailPair

structure PackedCut (lo hi:List (Wire×Wire)) (g n f u:Wire) (neg far long:Bool) (origin result:State) : Prop where
  phase : result.phase=origin.phase
  sign : result.basis n=neg
  mode : result.basis f=far
  orientation : result.basis u=long
  low : ∀p∈lo,result.basis p.1=origin.basis p.1 ∧ result.basis p.2=origin.basis p.2
  upper : ∀p∈hi,result.basis p.1=false ∧
    result.basis p.2=(if origin.basis g then origin.basis p.2 else origin.basis p.1)
  frame : ∀q,q≠n→q≠f→q≠u→q∉sites lo→q∉sites hi→ result.basis q=origin.basis q

structure CutLayout (lo hi:List (Wire×Wire)) (g n f u:Wire) : Prop where
  store : StoreGeometry g n lo hi
  disjoint : [g,n,f,u].Nodup
  flags : ∀q∈sites (lo++hi),q≠f ∧ q≠u

theorem packed (lo hi:List (Wire×Wire)) (g n f u:Wire) (neg far long:Bool)
    (origin v w x result:State) (L:CutLayout lo hi g n f u)
    (scanPhase:v.phase=origin.phase) (scanSign:v.basis n=neg)
    (scanOutside:∀q,q≠n→q∉sites (lo++hi)→v.basis q=origin.basis q)
    (scanWords:∀p∈lo++hi,v.basis p.1=(if origin.basis g then origin.basis p.2 else origin.basis p.1) ∧
       v.basis p.2=((if origin.basis g then origin.basis p.1 else origin.basis p.2) ^^ neg))
    (flags:w=⟨v.phase,writeBit (writeBit v.basis f far) u long⟩)
    (erase:x.phase=w.phase ∧ (∀q,q∉hi.map Prod.snd→x.basis q=w.basis q) ∧ regValue (hi.map Prod.snd) x.basis=0)
    (storePhase:result.phase=x.phase)
    (storeOutside:∀q,q∉sites lo→q∉sites hi→ result.basis q=x.basis q)
    (storeUpper:∀p∈hi,result.basis p.1=false ∧ result.basis p.2=x.basis p.1)
    (storeLow:∀p∈lo,result.basis p.1=(if x.basis g then x.basis p.2 ^^ x.basis n else x.basis p.1) ∧
       result.basis p.2=(if x.basis g then x.basis p.1 else x.basis p.2 ^^ x.basis n))
    (exclusive:∀p∈hi,p.1∉hi.map Prod.snd) :
    PackedCut lo hi g n f u neg far long origin result := by
  obtain ⟨gn,gf,gu,nf,nu,fu⟩:g≠n ∧ g≠f ∧ g≠u ∧ n≠f ∧ n≠u ∧ f≠u:=by simpa [and_assoc] using L.disjoint
  have inside (p:Wire×Wire) (ps:List (Wire×Wire)) (hp:p∈ps):p.1∈sites ps ∧ p.2∈sites ps:=by
    constructor <;> exact List.mem_flatMap.mpr ⟨p,hp,by simp⟩
  have sub (q:Wire) (hq:q∈hi.map Prod.snd):q∈sites hi:=by
    obtain ⟨p,hp,rfl⟩:=List.mem_map.mp hq;exact (inside _ _ hp).2
  have memb (q:Wire):q∈sites (lo++hi) ↔ q∈sites lo ∨ q∈sites hi:=by simp [sites]
  have stageW (q:Wire) (qf:q≠f) (qu:q≠u):w.basis q=v.basis q:=by simp [flags,writeBit,qf,qu]
  have wholeW (q:Wire) (hq:q∈sites (lo++hi)):w.basis q=v.basis q:=
    stageW _ (L.flags _ hq).1 (L.flags _ hq).2
  have stageX (q:Wire) (qh:q∉sites hi):x.basis q=w.basis q:=erase.2.1 q (fun h=>qh (sub _ h))
  have ns:x.basis n=neg:=((stageX n L.store.nh).trans (stageW _ nf nu)).trans scanSign
  have gl:g∉sites lo:=(List.nodup_cons.mp L.store.lo_ok).1
  have gs:x.basis g=origin.basis g:=((stageX g L.store.gh).trans (stageW _ gf gu)).trans
    (scanOutside g gn (fun h=>((memb _).mp h).elim gl L.store.gh))
  have fo:f∉sites (lo++hi):=fun h=>(L.flags f h).1 rfl
  have uo:u∉sites (lo++hi):=fun h=>(L.flags u h).2 rfl
  have projected (q:Wire) (out:q∉sites (lo++hi)):result.basis q=w.basis q:=by
    have l:q∉sites lo:=fun h=>out ((memb _).mpr (Or.inl h))
    have r:q∉sites hi:=fun h=>out ((memb _).mpr (Or.inr h))
    exact (storeOutside _ l r).trans (stageX _ r)
  refine ⟨storePhase.trans (erase.1.trans ((congrArg State.phase flags).trans scanPhase)),?_,?_,?_,?_,?_,?_⟩
  · exact (storeOutside _ L.store.nl L.store.nh).trans ns
  · rw [projected f fo,flags];simp [writeBit,fu]
  · rw [projected u uo,flags];simp [writeBit]
  · intro p hp
    have inc:=inside _ _ hp
    have ids (q:Wire) (inL:q∈sites lo):x.basis q=v.basis q:=
      (stageX q (L.store.split _ inL)).trans (wholeW _ ((memb _).mpr (Or.inl inL)))
    have h:=storeLow _ hp
    obtain ⟨va,vb⟩:=scanWords p (List.mem_append_left _ hp)
    rw [gs,ns,ids _ inc.1,ids _ inc.2,va,vb] at h
    cases hg:origin.basis g <;> simpa [hg] using h
  · intro p hp
    have h:=storeUpper _ hp
    obtain ⟨v0,_⟩:=scanWords _ (List.mem_append_right _ hp)
    exact ⟨h.1,h.2.trans ((erase.2.1 _ (exclusive _ hp)).trans ((wholeW _
      ((memb _).mpr (Or.inr (inside _ _ hp).1))).trans v0))⟩
  · intro q qn qf qu l h
    have out:q∉sites (lo++hi):=fun mem=>((memb _).mp mem).elim l h
    exact ((projected q out).trans (stageW _ qf qu)).trans (scanOutside q qn out)

end ECDSAAdd.Entrant.StairPacket

end

section

namespace ECDSAAdd.Entrant.StairPacket.PortalUnitInverse
open Arithmetic

def emit : List Wire → List Wire → Wire → Program
  | y::z::ys,t::ts,c => [.CX c y,.CCX y c t] ++ emit (z::ys) ts t ++ [.measureX t [] [.CZ y c]]
  | [y],_,c => [.CX c y]
  | _,_,_ => []

private theorem cx_twice (a b:Wire) (ne:a≠b) (s:State) (m n:List Bool) :
    run [.CX a b] n (run [.CX a b] m s)=s := by
  simp [run,writeBit,Function.update,ne]

private theorem resume (y c t:Wire) (h:[y,c,t].Nodup) (s:State) (m n:List Bool)
    (ht:s.basis t=(s.basis y && s.basis c)) :
    run [.CX c y,.CCX y c t] n (run [.measureX t [] [.CZ y c],.CX c y] m s)=s := by
  obtain ⟨yc,yt,ct⟩:y≠c ∧ y≠t ∧ c≠t:=by simpa [and_assoc] using h
  change run [.CX c y,.CCX y c t] n (run [.CX c y] (m.drop 1) (run [.measureX t [] [.CZ y c]] m s))=_
  rw [PortalAnd.measure_and _ _ _ _ _ yt ct ht]
  apply congrArg (State.mk s.phase)
  funext q
  by_cases qy:q=y <;> by_cases qt:q=t <;>
    simp_all [run,writeBit,Function.update,yc.symm,yt.symm]

private theorem start (y c t:Wire) (h:[y,c,t].Nodup) (s:State) (m n:List Bool) (zero:s.basis t=false) :
    run [.measureX t [] [.CZ y c]] n (run [.CCX y c t] m s)=s := by
  obtain ⟨yc,yt,ct⟩:y≠c ∧ y≠t ∧ c≠t:=by simpa [and_assoc] using h
  rw [PortalAnd.measure_and _ _ _ _ _ yt ct (by simp [run,writeBit,zero,yt,ct])]
  apply congrArg (State.mk s.phase)
  funext q
  by_cases eq:q=t <;> simp_all [run,writeBit,Function.update]

theorem undo (ys cs:List Wire) (c:Wire) (n:cs.length+1=ys.length) (nd:(c::(ys++cs)).Nodup)
    (s:State) (m tape:List Bool) (clean:∀q∈cs,s.basis q=false) :
    run (emit ys cs c) tape (run (HighBankUnit.add ys cs c) m s)=s := by
  induction ys generalizing cs c s m tape with
  | nil => simp at n
  | cons y rest ih =>
    cases rest with
    | nil =>
      exact cx_twice c y (fun h=>(List.nodup_cons.mp nd).1 (by simp [h])) s m tape
    | cons z ys =>
      cases cs with
      | nil => simp at n
      | cons t ts =>
        let rem:=z::ys
        have len:ts.length+1=rem.length:=by simp [rem] at *;omega
        have sub:(c::y::(rem++(t::ts))).Nodup:=nd
        have ⟨cy,cr,ct,cs',yr,yt,ys',rr⟩ : c≠y ∧ c∉rem ∧ c≠t ∧ c∉ts ∧
              y∉rem ∧ y≠t ∧ y∉ts ∧ (rem++t::ts).Nodup := by
          simpa [List.mem_append,and_assoc] using sub
        have h3:[y,c,t].Nodup:=by simp [cy.symm,yt,ct]
        have split:=List.nodup_append.mp rr
        have tr:t∉rem:=fun h=>split.2.2 _ h _ (by simp) rfl
        have nextND:(t::(rem++ts)).Nodup:=by
          have tt:=List.nodup_cons.mp split.2.1
          exact List.nodup_cons.mpr ⟨by simp [tr,tt.1],List.nodup_append.mpr
            ⟨split.1,tt.2,fun a ha b hb=>split.2.2 a ha b (List.mem_cons_of_mem _ hb)⟩⟩
        let v:=run ([.CCX y c t]:Program) m s
        have zero:=clean t (by simp)
        have ht:v.basis t=(s.basis y && s.basis c):=by simp [v,run,writeBit,zero]
        have keep (q:Wire) (h:q≠t):v.basis q=s.basis q:=by simp [v,run,writeBit,h]
        have fresh:∀q∈ts,v.basis q=false:=by
          intro q h; rw [keep _ (fun e=>(List.nodup_cons.mp split.2.1).1 (e ▸ h))]
          exact clean _ (List.mem_cons_of_mem _ h)
        let w:=run (HighBankUnit.add rem ts t) m v
        have mid:=HighBankUnit.add_correct rem ts t nextND len v m fresh
        have bit:w.basis t=(w.basis y && w.basis c):=by
          change _=(_ && _)
          rw [show w.basis t=v.basis t from mid.2.1 t tr,show w.basis y=v.basis y from mid.2.1 y yr,
            show w.basis c=v.basis c from mid.2.1 c cr,ht,keep _ yt,keep _ ct]
        have body:HighBankUnit.add (y::z::ys) (t::ts) c=
          [.CCX y c t]++HighBankUnit.add rem ts t++[.measureX t [] [.CZ y c],.CX c y]:=by
          simp [HighBankUnit.add,HighBankUnit.zeros,rem,List.replicate_succ,mappedAdd,mappedMajority,mappedEraseCarry,mappedSum,List.append_assoc]
        rw [body,emit]
        simp only [run_append,run_take]
        change run [.measureX t [] [.CZ y c]] _
          (run (emit rem ts t) _ (run [.CX c y,.CCX y c t] tape (run [.measureX t [] [.CZ y c],.CX c y] _ w)))=s
        rw [resume _ _ _ h3 w _ _ bit,ih ts t len nextND v m _ fresh]
        exact start _ _ _ h3 s m _ zero


end ECDSAAdd.Entrant.StairPacket.PortalUnitInverse

end

section

namespace ECDSAAdd.Entrant.StairPacket.LeaveSelector
open Arithmetic RecordedQuantum

/-- A retained AND is erased by an X-basis measurement with the same two controls. -/
inductive Op where
  | xor (control target : Wire)
  | mix (a b target : Wire)
  | save (a b target : Wire)
deriving DecidableEq, Repr

def Op.dst : Op → Wire
  | .xor _ t | .mix _ _ t | .save _ _ t => t

def Op.args : Op → List Wire
  | .xor a _ => [a]
  | .mix a b _ | .save a b _ => [a,b]

def Op.val (o : Op) (v : BasisState) : Bool :=
  match o with
  | .xor a _ => v a
  | .mix a b _ | .save a b _ => v a && v b

def Op.step (o : Op) (v : BasisState) := writeBit v o.dst (v o.dst ^^ o.val v)
def Op.enter : Op → Instr
  | .xor a t => .CX a t
  | .mix a b t | .save a b t => .CCX a b t
def Op.exit : Op → Instr
  | .save a b t => .measureX t [] [.CZ a b]
  | o => o.enter

def trace (ops : List Op) (v : BasisState) := ops.foldl (fun s o => o.step s) v

theorem enter_run (ops : List Op) (m : List Bool) (s : State) :
    run (ops.map Op.enter) m s=⟨s.phase,trace ops s.basis⟩ := by
  induction ops generalizing s with
  | nil => rfl
  | cons o ops ih =>
    cases o <;> exact ih _

def Op.safe (o : Op) (v : BasisState) : Prop :=
  o.dst ∉ o.args ∧ match o with
    | .save _ _ t => v t=false
    | _ => True

def Safe : List Op → BasisState → Prop
  | [], _ => True
  | o::os,v => o.safe v ∧ Safe os (o.step v)

theorem undo_op (o : Op) (s : State) (m : List Bool) (h : o.safe s.basis) :
    run [o.exit] m ⟨s.phase,o.step s.basis⟩=s := by
  cases o with
  | xor a t =>
    obtain ⟨at',_⟩ := h
    have at' : a≠t := Ne.symm (by simpa [Op.dst,Op.args] using at')
    simp [Op.exit,Op.enter,Op.step,Op.val,Op.dst,run,writeBit,Function.update,at']
  | mix a b t =>
    obtain ⟨abc,_⟩ := h
    obtain ⟨ta,tb⟩ : t≠a ∧ t≠b := by simpa [Op.dst,Op.args] using abc
    simp [Op.exit,Op.enter,Op.step,Op.val,Op.dst,run,writeBit,Function.update,ta.symm,tb.symm]
  | save a b t =>
    obtain ⟨abc,hz⟩ := h
    obtain ⟨ta,tb⟩ : t≠a ∧ t≠b := by simpa [Op.dst,Op.args] using abc
    change s.basis t=false at hz
    simp only [Op.exit,run]
    cases hm:m.headD false <;>
      simp [Op.step,Op.dst,Op.val,measureAndCorrect,correct,writeBit,Function.update,ta.symm,tb.symm,hz]
      <;> apply congrArg₂ State.mk rfl <;> simpa using hz

theorem exit_run (ops : List Op) (s : State) (m : List Bool) (h : Safe ops s.basis) :
    run (ops.reverse.map Op.exit) m ⟨s.phase,trace ops s.basis⟩=s := by
  induction ops generalizing s m with
  | nil => rfl
  | cons o os ih =>
    obtain ⟨ho,hos⟩ := h
    rw [List.reverse_cons,List.map_append,run_append,run_take]
    change run [o.exit] _ (run _ m ⟨s.phase,trace os (o.step s.basis)⟩)=s
    rw [ih ⟨s.phase,o.step s.basis⟩ m hos]
    exact undo_op _ _ _ ho

end ECDSAAdd.Entrant.StairPacket.LeaveSelector

end

section

namespace ECDSAAdd.Entrant.StairPacket.Portal225Flag
open Arithmetic PortalAnd
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
end ECDSAAdd.Entrant.StairPacket.Portal225Flag

end

section

namespace ECDSAAdd.Entrant.StairPacket.Portal270Flag
open Arithmetic PortalAnd
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
def railA : List Wire := [423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 443, 444, 445, 446, 447, 448, 449, 450, 451, 452, 453, 454, 455, 456, 457, 458, 459, 460, 461, 462, 463, 464, 465, 466, 467, 468, 469, 470, 471, 472, 473, 474, 475, 476, 477, 478, 479, 480, 481, 482, 483, 484, 485, 486, 487, 488, 489, 490, 491, 492, 493, 494, 495, 496, 497, 498, 499, 500, 501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511, 512, 513, 514, 515, 516, 517, 518, 519, 520, 521, 522, 523, 524, 525, 526, 527, 528]
def railB : List Wire := [923, 924, 925, 926, 927, 928, 929, 930, 931, 932, 933, 934, 935, 936, 937, 938, 939, 940, 941, 942, 943, 944, 945, 946, 947, 948, 949, 950, 951, 952, 953, 954, 955, 956, 957, 958, 959, 960, 961, 962, 963, 964, 965, 966, 967, 968, 969, 970, 971, 972, 973, 974, 975, 976, 977, 978, 979, 980, 981, 982, 983, 984, 985, 986, 987, 988, 989, 990, 991, 992, 993, 994, 995, 996, 997, 998, 999, 1000, 1001, 1002, 1003, 1004, 1005, 1006, 1007, 1008, 1009, 1010, 1011, 1012, 1013, 1014, 1015, 1016, 1017, 1018, 1019, 1020, 1021, 1022, 1023, 1024, 1025, 1026, 1027, 1028]
def bulkA := railA.drop 3
def bulkB := railB.drop 3
end ECDSAAdd.Entrant.StairPacket.Portal270Flag

end

section

namespace ECDSAAdd.Entrant.StairPacket.PortalBorrow
open Arithmetic

def wrap (a b t:Wire) (body:Program) : Program :=
  [.X a,.CCX b a t]++body++[.measureX t [] [.CZ b a],.X a]

def prep (a b t:Wire) (s:State) : State := ⟨s.phase,writeBit (writeBit s.basis a (!s.basis a)) t
  (s.basis b && !s.basis a)⟩

theorem outside {a b t:Wire} (s:State) (q:Wire) (qa:q≠a) (qt:q≠t) :
    (prep a b t s).basis q=s.basis q := by simp [prep,writeBit,qa,qt]

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.PortalBorrow.erase_run
end ECDSAAdd.Entrant.StairPacket.PortalBorrow

end

section

namespace ECDSAAdd.Entrant.StairPacket.PortalValues
open Arithmetic

theorem nonzero (xs:List Wire) (b:BasisState) : xs.any b=decide (0<regValue xs b) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (b x || xs.any b)=decide (0<(if b x then 1 else 0)+2*regValue xs b)
    rw [ih];cases b x <;> simp

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.PortalValues.atLeastThree
end ECDSAAdd.Entrant.StairPacket.PortalValues

end

section

namespace ECDSAAdd.Entrant.StairPacket.PortalAnd
open Arithmetic

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.PortalAnd.thresholdBack
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.PortalAnd.threshold_back
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.PortalAnd.flagsBack
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.PortalAnd.flags_undo
def flags (a b low temp far long mag : Wire) (as bs : List (Wire×Wire)) : Program :=
  threshold a b low temp as ++ [.CX temp far,.CX far temp] ++ latch false (some far) long mag bs

def high (a b:Wire) (as:List (Wire×Wire)) (s:BasisState) :=
  (s a && s b) || (as.map Prod.fst).any s

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.PortalAnd.flags_run

end ECDSAAdd.Entrant.StairPacket.PortalAnd

end

section

namespace ECDSAAdd.Entrant.StairPacket.Shadow
open SkywalkNat IntegerHigh

def limb (b k : Nat) := 2^(b+k)

/-- margin 16: the exact guard fits one limb: guard k s + s ≤ 2^(b+k) for s < 2^b. -/
theorem guard_limb (b k s : Nat) (hs : s < 2^b) : guard k s+s ≤ limb b k := by
  cases k with
  | zero =>
    have z : guard 0 s = 0 := rfl
    have e : limb b 0 = 2^b := rfl
    omega
  | succ r =>
    have a : 2*s+1 ≤ 2*2^b := by omega
    have mul := Nat.mul_le_mul_left (2^r) a
    have f := guard_formula r s
    have e : limb b (r+1) = 2^r*(2*2^b) := by
      change 2^(b+(r+1)) = _
      rw [show b+(r+1)=r+(b+1) by (clear * -; omega),pow_add,pow_succ]
      ring
    rw [f, e]
    exact mul
def high (b k : Nat) (z : SkywalkNat.State) := (z.u+z.v)/limb b k
def far (b k : Nat) (z : SkywalkNat.State) : Prop := 2≤high b k z
instance (b k : Nat) (z : SkywalkNat.State) : Decidable (far b k z) := inferInstanceAs (Decidable (2≤_))
def gap (b k : Nat) (z : SkywalkNat.State) := (high b k z-1)*limb b k
def reduced (b k : Nat) (z : SkywalkNat.State) : SkywalkNat.State :=
  if far b k z then
    if 2^b≤z.u then ⟨z.u-gap b k z,z.v⟩ else ⟨z.u,z.v-gap b k z⟩
  else z

theorem represented (b k : Nat) (z : SkywalkNat.State) (small : min z.u z.v < 2^b)
    (h : far b k z) :
    Rel k z (reduced b k z) ∧
    limb b k≤(reduced b k z).u+(reduced b k z).v ∧
    (reduced b k z).u+(reduced b k z).v<2*limb b k := by
  -- margin 17 (assembleA): far := 2 ≤ high, gap := (high-1)*limb, so the reduced sum is R+U ∈ [U,2U).
  -- The long word then only keeps U - small, and the guard needs exactly guard k s + s ≤ U, i.e. s < 2^b.
  let U:=limb b k
  let H:=high b k z
  let R:=(z.u+z.v)%U
  have hu:0<U:=by simp [U,limb]
  have hr:R<U:=Nat.mod_lt _ hu
  have decomp:z.u+z.v=R+U*H:=(Nat.mod_add_div _ _).symm
  have hh:2≤H:=h
  have remove : U*H=gap b k z+U := by
    change U*H=(H-1)*U+U
    rw [show (H-1)*U+U=(H-1+1)*U by ring,show H-1+1=H by (clear * - hh; omega),Nat.mul_comm]
  have bound:2^b≤U:=by
    dsimp [U,limb]
    apply Nat.pow_le_pow_right (by decide)
    (clear * -; omega)
  have tight (s : Nat) (hs : s < 2^b) : guard k s+s ≤ U := guard_limb b k s hs
  have form:gap b k z=2^k*((H-1)*2^b) := by
    change (H-1)*2^(b+k)=_
    rw [show b+k=k+b by (clear * -; omega),pow_add]
    ring
  have wide : 2^b ≤ (H-1)*2^b := Nat.le_mul_of_pos_left _ (by (clear * - hh; omega))
  rw [reduced,if_pos h]
  split
  · rename_i big
    have hv:z.v<2^b:=by omega
    have t:=tight z.v hv
    have gu:guard k z.v≤z.u-gap b k z:=by (clear * - decomp remove bound form hv t; omega)
    have eq:z.u=(z.u-gap b k z)+2^k*((H-1)*2^b):=by omega
    constructor
    · conv_lhs => rw [show z=⟨(z.u-gap b k z)+2^k*((H-1)*2^b),z.v⟩
                           from by cases z; exact congrArg₂ SkywalkNat.State.mk eq rfl]
      exact .left _ _ _ gu (by (clear * - wide hv; omega))
    · change U≤z.u-gap b k z+z.v ∧ z.u-gap b k z+z.v<2*U
      (clear * - hr decomp remove form eq; omega)
  · rename_i little
    have u:z.u<2^b:=by (clear * - little; omega)
    have t:=tight z.u u
    have gv:guard k z.u≤z.v-gap b k z:=by (clear * - decomp remove bound form little t; omega)
    have eq:z.v=(z.v-gap b k z)+2^k*((H-1)*2^b):=by (clear * - decomp remove bound form little; omega)
    constructor
    · conv_lhs => rw [show z=⟨z.u,(z.v-gap b k z)+2^k*((H-1)*2^b)⟩
                           from by cases z; exact congrArg₂ SkywalkNat.State.mk rfl eq]
      exact .right _ _ _ gv (by (clear * - wide little; omega))
    · change U≤z.u+(z.v-gap b k z) ∧ z.u+(z.v-gap b k z)<2*U
      (clear * - hr decomp remove form eq; omega)


end ECDSAAdd.Entrant.StairPacket.Shadow

end

section

namespace ECDSAAdd.Entrant.StairPacket.StockWindowCosts
open Arithmetic MappedCompressed
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
attribute [local irreducible] toffoliCount measurementCount
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.StockWindowCosts.due
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.StockWindowCosts.step
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.StockWindowCosts.total
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.StockWindowCosts.codecs
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.StockWindowCosts.walks
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.StockWindowCosts.stock405
end ECDSAAdd.Entrant.StairPacket.StockWindowCosts

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave225Selector
open Partial LeaveSelector HighBankFirstHit Leave225Hit
set_option maxRecDepth 50000

end ECDSAAdd.Entrant.StairPacket.Leave225Selector

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave240Selector
open Partial LeaveSelector HighBankFirstHit Leave240Hit
set_option maxRecDepth 50000

end ECDSAAdd.Entrant.StairPacket.Leave240Selector

end

section

namespace ECDSAAdd.Entrant.StairPacket.LeaveSelector
open Arithmetic RecordedQuantum

/-- Symbols refer to initial physical wires. Constant folding is justified pointwise. -/
inductive Expr where
  | bit (v : Bool)
  | wire (w : Wire)
  | both (a b : Expr)
  | xor (a b : Expr)
deriving DecidableEq

def Expr.read (v : BasisState) : Expr → Bool
  | .bit b => b
  | .wire w => v w
  | .both a b => a.read v && b.read v
  | .xor a b => a.read v ^^ b.read v

def conj : Expr → Expr → Expr
  | .bit true,b => b
  | .bit false,_ => .bit false
  | a,.bit true => a
  | _,.bit false => .bit false
  | a,b => .both a b

private def xor0 : Expr → Expr → Expr
  | .bit false,b => b
  | a,.bit false => a
  | .bit a,.bit b => .bit (a ^^ b)
  | a,b => .xor a b

def xor (a b : Expr) := if a=b then .bit false else xor0 a b

theorem read_conj (v : BasisState) (a b : Expr) :
    (conj a b).read v=(a.read v && b.read v) := by
  cases a <;> cases b <;> simp [conj,Expr.read] <;> split <;> simp_all [Expr.read]
theorem read_xor (v : BasisState) (a b : Expr) :
    (xor a b).read v=(a.read v ^^ b.read v) := by
  unfold xor; split
  · subst b; simp [Expr.read]
  · cases a <;> cases b <;> simp [xor0,Expr.read] <;> split <;> simp_all [Expr.read]

def Sym := Wire → Expr
def symbolic (o : Op) (g : Sym) : Sym := fun q =>
  if q=o.dst then xor (g q) (match o with
    | .xor a _ => g a
    | .mix a b _ | .save a b _ => conj (g a) (g b)) else g q
def sim (os : List Op) (g : Sym) := os.foldl (fun a o => symbolic o a) g

theorem interpreted (v : BasisState) (os : List Op) (g : Sym) :
    (fun q => (sim os g q).read v)=trace os (fun q => (g q).read v) := by
  induction os generalizing g with
  | nil => rfl
  | cons o os ih =>
    change (fun q => (sim os (symbolic o g) q).read v)=trace os (o.step (fun q => (g q).read v))
    rw [ih]; congr 1
    funext q
    by_cases h:q=o.dst
    · subst q; cases o <;> simp [symbolic,Op.step,writeBit,read_xor,read_conj,Op.val,Op.dst]
    · simp [symbolic,Op.step,writeBit,h]

end ECDSAAdd.Entrant.StairPacket.LeaveSelector

end

section

namespace ECDSAAdd.Entrant.StairPacket.PartialPhysical
open Arithmetic RecordedQuantum



end ECDSAAdd.Entrant.StairPacket.PartialPhysical

end

section

namespace ECDSAAdd.Entrant.StairPacket.PortalBorrow
open Arithmetic

def restore (xs ys cs:List Wire) (long t:Wire) :=
  (copyRegister (some long) xs ys).reverse ++ PortalUnitInverse.emit ys cs t

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.PortalBorrow.wrap_back
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.PortalBorrow.erase_undo
end ECDSAAdd.Entrant.StairPacket.PortalBorrow

end

section

namespace ECDSAAdd.Entrant.StairPacket
set_option exponentiation.threshold 1024
open Arithmetic MappedCompressed

private theorem input_congr (L:SkywalkIntegerLayout) (a b:Int) (g:Bool) (s t:BasisState)
    (eq:∀q∈L.wires,s q=t q) (input:SkywalkIntegerInput L a b g t) :
    SkywalkIntegerInput L a b g s := by
  have av : signedRegValue L.a s=signedRegValue L.a t := by
    unfold signedRegValue
    exact congrArg _ (regValue_congr _ _ _ (by
      intro q hq
      apply eq
      simp only [SkywalkIntegerLayout.a,List.mem_cons] at hq
      simp only [SkywalkIntegerLayout.wires,List.mem_cons,List.mem_append]; tauto))
  have bv : signedRegValue L.b s=signedRegValue L.b t := by
    unfold signedRegValue
    exact congrArg _ (regValue_congr _ _ _ (by
      intro q hq
      apply eq
      simp only [SkywalkIntegerLayout.b,List.mem_cons] at hq
      simp only [SkywalkIntegerLayout.wires,List.mem_cons,List.mem_append]; tauto))
  have cv : regValue L.carry s=regValue L.carry t := regValue_congr _ _ _ (by
    intro q hq; apply eq; simp [SkywalkIntegerLayout.wires,hq])
  obtain ⟨la,lb,prev,ext,hist,carry⟩:=input
  exact ⟨av.trans la,bv.trans lb,(eq _ (by simp [SkywalkIntegerLayout.wires])).trans prev,
    (eq _ (by simp [SkywalkIntegerLayout.wires])).trans ext,
    (eq _ (by simp [SkywalkIntegerLayout.wires])).trans hist,cv.trans carry⟩

/-- These physical *released-width* arithmetic registers are read in the genuine
stock rolling state, after all earlier ordinary transcript encodings. -/
theorem original_input (d : Bool) (x p i : Nat) (hp0:0<p) (hx0:0<x) (hpo:p%2=1)
    (hp:p<2^256) (hq:p+2^32≤2^256) (hx:x<p) (hc:x.Coprime p) (hi:i<512) (s:State)
    (stage:Rolling1588.Integer.Stage base d x p i s.basis) :
    let z:=SkywalkTrace.next^[i] (SkywalkRails.encode false false (x:Int) (p:Int))
    SkywalkIntegerInput (W.compactSkywalkTickLayout base i) z.a z.b z.g s.basis := by
  obtain ⟨raw,hraw,hs⟩:=stage
  apply input_congr _ _ _ _ _ raw.basis
  · intro q hq
    rw [hs]
    have dis:=Rolling1588.Integer.prefix_disjoint_layout base d base_pool_nodup i i (le_refl _) hi
    exact run_preserves_outside _ [] raw q (fun h=>Finset.disjoint_left.mp dis h (List.mem_toFinset.mpr hq))
  · exact W.compactSkywalkStage_local_input base base_pool_nodup x p i hp0 hx0 hpo hp hq hx hc hi raw hraw

end ECDSAAdd.Entrant.StairPacket

end

section

namespace ECDSAAdd.Entrant.StairPacket.LeaveSelector
open Arithmetic RecordedQuantum

structure Ports where
  g : Wire
  u : Wire
  crossing : Wire
  near : Wire

/-- 0 is inactive, 1 is the left rail, and 2+t is the right rail at wait t. -/
abbrev Mode := Fin 18
def right (k : Mode) := decide (2≤k.val)
def left (k : Mode) := decide (k.val=1)
def key (k : Mode) := k.val-2
def enabled (k : Mode) := decide (k.val≠0)
def hot (k : Mode) (i : Nat) := right k && decide (key k=i)

def crossing (p : Ports) (k : Mode) : Expr :=
  if enabled k then .wire (p.u+key k) else .bit false
def nearby (k : Mode) := enabled k && decide (key k<5)
def suffixExpr (p : Ports) (i : Nat) : Expr :=
  ((List.range 15).drop i).foldl (fun rest j => conj rest (.wire (p.g+j))) (.bit true)
def signExpr (p : Ports) (k : Mode) : Expr :=
  if right k && decide (0<key k) then suffixExpr p (key k+key k) else .bit false

def start (p : Ports) (inv : Bool) (k : Mode) (q : Wire) : Expr :=
  if q=1559 then .bit (left k)
  else if q=1560 then .bit (hot k 15)
  else if 1561≤q ∧ q≤1575 then .bit (hot k (q-1561))
  else if 1576≤q ∧ q≤1597 then .bit false
  else if q=p.crossing then if inv then crossing p k else .bit false
  else if q=p.near then .bit (inv && nearby k)
  else .wire q

def controls (p : Ports) (k : Mode) := [Expr.bit (nearby k),crossing p k,signExpr p k,conj (crossing p k) (signExpr p k)]

def reads (p : Ports) (g : Sym) := [g p.near,g p.crossing,g 1596,g 1597]

private theorem fold_suffix_aux (xs : List Nat) (p : Ports) (v : BasisState) (acc : Expr) :
    (xs.foldl (fun rest j => conj rest (.wire (p.g+j))) acc).read v =
      (acc.read v && xs.all (fun j => v (p.g+j))) := by
  induction xs generalizing acc with
  | nil => simp
  | cons i is ih => simp [List.foldl_cons, ih, read_conj, Expr.read, Bool.and_assoc]

private theorem fold_suffix (xs : List Nat) (p : Ports) (v : BasisState) :
    (xs.foldl (fun rest j => conj rest (.wire (p.g+j))) (.bit true)).read v =
      xs.all (fun j => v (p.g+j)) := by
  simpa [Expr.read] using fold_suffix_aux xs p v (.bit true)

def parityBits (p : Ports) (v : BasisState) := (List.range 15).map (fun j => v (p.g+j))
theorem sign_value (p : Ports) (k : Mode) (v : BasisState)
    (h : right k=true → IntegerHigh.lead (parityBits p v)=key k) :
    (signExpr p k).read v = (right k && IntegerHigh.negative (parityBits p v)) := by
  by_cases r : right k=true
  · simp only [signExpr,r,Bool.true_and,IntegerHigh.negative,h r]
    by_cases z : 0<key k
    · simp only [z,decide_true,if_true,Bool.true_and,suffixExpr,fold_suffix]
      unfold parityBits
      rw [←List.map_drop]
      rw [List.all_map]; rfl
    · simp [z,Expr.read]
  · simp_all [signExpr,Expr.read]

end ECDSAAdd.Entrant.StairPacket.LeaveSelector

end

section

namespace ECDSAAdd.Entrant.StairPacket.PartialPhysical
open Arithmetic MappedCompressed Partial
set_option maxRecDepth 50000
set_option maxHeartbeats 4000000

end ECDSAAdd.Entrant.StairPacket.PartialPhysical

end

section

namespace ECDSAAdd.Entrant.StairPacket.PartialPhysical
open Arithmetic MappedCompressed Partial
set_option maxRecDepth 50000
set_option maxHeartbeats 4000000

end ECDSAAdd.Entrant.StairPacket.PartialPhysical

end

section

namespace ECDSAAdd.Entrant.StairPacket.PartialPhysical
open Arithmetic MappedCompressed Partial
set_option maxRecDepth 50000
set_option maxHeartbeats 4000000

end ECDSAAdd.Entrant.StairPacket.PartialPhysical

end

section

namespace ECDSAAdd.Entrant.StairPacket.Portal225Flag
open Arithmetic
set_option maxRecDepth 30000
set_option maxHeartbeats 7000000
end ECDSAAdd.Entrant.StairPacket.Portal225Flag

end

section

namespace ECDSAAdd.Entrant.StairPacket.Portal270Flag
open Arithmetic
set_option maxRecDepth 30000
set_option maxHeartbeats 7000000
end ECDSAAdd.Entrant.StairPacket.Portal270Flag

end

section

namespace ECDSAAdd.Entrant.StairPacket.WindowSlots
open Arithmetic MappedCompressed Partial StairArchiveGates Baselines Challenge
set_option maxRecDepth 180000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

theorem part57 : gateSlots (archiveRestore240 true) ≤ 3982 := by
  have move : gateSlots moveRestore240 = 54 := by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
  simp only [archiveRestore240,gateSlots_append,rename_gateSlots,Bool.false_eq_true,if_true,if_false,ReducedWindowArchives.restore0_counts.2.2.2,move]
  decide

end ECDSAAdd.Entrant.StairPacket.WindowSlots

end

section

namespace ECDSAAdd.Entrant.StairPacket.WindowSlots
open Arithmetic MappedCompressed Partial StairArchiveGates Baselines Challenge
set_option maxRecDepth 180000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

theorem part20 : gateSlots (TickRanges.tick base 270) ≤ 6004 := by
  have h := TickRanges.tick_slots base 270 (by decide) base_pool_nodup
  have r := W.repairedTick_slots base 270 (by decide) base_pool_nodup
  have c := (W.compactTick_gateSlots_le base 270 (by decide)).1
  omega

end ECDSAAdd.Entrant.StairPacket.WindowSlots

end

section

namespace ECDSAAdd.Entrant.StairPacket.LeaveSelector
open Arithmetic RecordedQuantum

def checkExit (g : Sym) : Op → Bool
  | .save a b t => decide (t≠a ∧ t≠b ∧ g t=conj (g a) (g b))
  | _ => true

def erase (o : Op) (g : Sym) : Sym :=
  match o with
  | .save _ _ t => fun q => if q=t then .bit false else g q
  | _ => symbolic o g

def validExit : List Op → Sym → Bool
  | [],_ => true
  | o::os,g => checkExit g o && validExit os (erase o g)

def erased (os : List Op) (g : Sym) := os.foldl (fun s o => erase o s) g

theorem erase_one (v : BasisState) (g : Sym) (o : Op) (phase : Bool) (m : List Bool)
    (h : checkExit g o=true) :
    run [o.exit] m ⟨phase,fun q => (g q).read v⟩=⟨phase,fun q => (erase o g q).read v⟩ := by
  cases o with
  | save a b t =>
    obtain ⟨ta,tb,e⟩ : t≠a ∧ t≠b ∧ g t=conj (g a) (g b) := by simpa [checkExit] using h
    simp only [Op.exit,run]
    cases m.headD false <;> simp [measureAndCorrect,correct,writeBit,Function.update,ta.symm,tb.symm,e,read_conj]
      <;> funext q <;> by_cases eq:q=t <;> simp [erase,Function.update,eq,Expr.read]
  | xor a t =>
    change run ([(Op.xor a t)].map Op.enter) m _=_
    rw [enter_run]; congr 1
    exact (interpreted v [.xor a t] g).symm
  | mix a b t =>
    change run ([(Op.mix a b t)].map Op.enter) m _=_
    rw [enter_run]; congr 1
    exact (interpreted v [.mix a b t] g).symm

theorem retired_run (v : BasisState) (g : Sym) (ops : List Op) (phase : Bool) (m : List Bool)
    (h : validExit ops g=true) :
    run (ops.map Op.exit) m ⟨phase,fun q => (g q).read v⟩ =
      ⟨phase,fun q => (erased ops g q).read v⟩ := by
  induction ops generalizing g m with
  | nil => rfl
  | cons o os ih =>
    obtain ⟨hc,ht⟩ : checkExit g o=true ∧ validExit os (erase o g)=true := by simpa [validExit] using h
    change run ([o.exit] ++ os.map Op.exit) m _=_
    rw [run_append,run_take,erase_one _ _ _ _ _ hc]
    exact ih _ _ ht

/-- At forward retirement the word may have overwritten every u digit. Crossing
and the approach flag are independent stored bits at this boundary. -/
def post (p : Ports) (forward : List Op) (inv : Bool) (k : Mode) : Sym := fun q =>
  if !inv && decide (q=p.crossing ∨ q=p.near) then .wire q
  else if !inv && decide (q=1597) then conj (.wire p.crossing) (signExpr p k)
  else sim forward (start p false k) q

def restored (p : Ports) (inv : Bool) (k : Mode) : Sym := fun q =>
  if !inv && decide (q=p.crossing ∨ q=p.near) then .wire q
  else start p false k q

def affected (p : Ports) := (List.range' 1576 22) ++ [p.crossing,p.near]
def targetCert (p : Ports) (forward retiring : List Op) (inv : Bool) (k : Mode) :=
  let w := post p forward inv k
  validExit retiring w && (affected p).all (fun q => decide (erased retiring w q=restored p inv k q))

theorem unmodified (v : BasisState) (os : List Op) (g : Sym) (q : Wire)
    (h : ∀o∈os, q≠o.dst) : (erased os g q).read v=(g q).read v := by
  induction os generalizing g with
  | nil => rfl
  | cons o os ih =>
    have ho:=h o (by simp)
    change (erased os (erase o g) q).read v=_
    rw [ih _ (fun a ha => h a (by simp [ha]))]
    cases o <;> simp_all [erase,symbolic,Op.dst]


theorem sim_outside (os : List Op) (g : Sym) (q : Wire)
    (h : ∀o∈os, q≠o.dst) : sim os g q=g q := by
  induction os generalizing g with
  | nil => rfl
  | cons o os ih =>
    change sim os (symbolic o g) q=_
    rw [ih _ (fun a ha => h a (by simp [ha]))]
    simp [symbolic,h o (by simp)]

theorem cleanup (p : Ports) (forward retiring : List Op) (inv : Bool) (k : Mode)
    (s : State) (m : List Bool) (v : BasisState)
    (input : ∀q,s.basis q=(post p forward inv k q).read v)
    (cert : targetCert p forward retiring inv k=true)
    (foot : ∀o∈forward++retiring,o.dst∈affected p) :
    run (retiring.map Op.exit) m s=⟨s.phase,fun q => (restored p inv k q).read v⟩ := by
  obtain ⟨ok,targets⟩ := Bool.and_eq_true_iff.mp cert
  have initial : s=⟨s.phase,fun q => (post p forward inv k q).read v⟩ := congrArg₂ State.mk rfl (funext input)
  conv_lhs => rw [initial,retired_run v _ _ _ _ ok]
  apply congrArg₂ State.mk rfl; funext q
  by_cases owned:q∈affected p
  · exact congrArg (Expr.read v) (of_decide_eq_true (List.all_eq_true.mp targets q owned))
  · have dis (o : Op) (ho:o∈forward++retiring) : q≠o.dst := fun e=>owned (e ▸ foot o ho)
    rw [unmodified _ _ _ _ (fun o ho=>dis o (List.mem_append_right _ ho))]
    have tail : q≠1597 := fun e=>owned (e ▸ List.mem_append_left _ (by decide : 1597∈List.range' 1576 22))
    simp only [post,restored,tail,decide_false,Bool.and_false,Bool.false_eq_true,if_false]
    rw [sim_outside _ _ _ (fun o ho=>dis o (List.mem_append_left _ ho))]

end ECDSAAdd.Entrant.StairPacket.LeaveSelector

end

section

namespace ECDSAAdd.Entrant.StairPacket.LeaveSelector
open Arithmetic RecordedQuantum HighBankFirstHit

set_option maxRecDepth 8000

abbrev tags (i : Nat) : Wire := 1561+i
def before (p : Ports) (inv : Bool) (k : Mode) (q : Wire) :=
  if q=1560 then Expr.bit (right k)
  else if 1561≤q ∧ q≤1575 then Expr.bit false
  else start p inv k q

theorem hits_ready (p : Ports) (inv : Bool) (k : Mode) (sw : Nat → Wire)
    (layout : Layout 1560 sw tags 0 15) (s : State) (v : BasisState) (m : List Bool)
    (input : ∀q,s.basis q=(before p inv k q).read v)
    (exchange : right k=true → ∀i<15,i≤key k → s.basis (sw i)=decide (i=key k)) :
    let out := run (putAll 1560 sw tags 0 15) m s
    out.phase=s.phase ∧ ∀q,out.basis q=(start p inv k q).read v := by
  have clean (i : Nat) (_ : 0 ≤ i) (hi : i<0+15) : s.basis (tags i)=false := by
    rw [input]; simp [before,tags,show 1561+i≠1560 by (rename_i om_r0; clear * - om_r0 hi; omega),show 1561+i≤1575 by omega,Expr.read]
  obtain ⟨ph,side⟩ := put_frame layout s m clean
  refine ⟨ph,?_⟩
  have wk : s.basis 1560=right k := by rw [input]; simp [before,Expr.read]
  have cap : key k≤15 := by have h:=k.isLt; unfold key; omega
  by_cases live:right k=true
  · obtain ⟨w,h⟩ := one_hot layout s m (key k) (by simp [wk,live]) clean
        (fun i _ hi it => exchange live i hi it)
    intro q; change Nat at q
    by_cases we:q=1560
    · subst q; simpa [start,Expr.read,hot,live,show (15 ≤ key k) = (key k=15) by apply propext; omega] using w
    by_cases z:1561≤q ∧ q≤1575
    · have eq:tags (q-1561)=q:=by change 1561+(q-1561)=q; (clear * - z; omega)
      have hh:=h (q-1561) (by (clear * -; omega)) (by omega)
      rw [eq] at hh
      simp only [start,if_neg (show q≠1559 by (clear * - z; omega)),if_neg we,if_pos z,Expr.read,hot,live,Bool.true_and]; rw [hh]; exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; exact eq_comm)
    · rw [side _ we (fun i _ hi e => z (by change q=1561+i at e; omega))]
      simpa [before,we,z] using input q
  · have off:right k=false:=Bool.eq_false_iff.mpr live
    rw [inactive layout s m (wk.trans off) clean]
    intro q; change Nat at q; rw [input]; unfold before
    by_cases we:q=1560
    · subst q; simp [start,hot,off]
    by_cases z:1561≤q ∧ q≤1575
    · simp [we,z,start,show q≠1559 by (clear * - z; omega),hot,off]
    · simp [we,z]

theorem hits_retired (k : Mode) (sw : Nat → Wire) (layout : Layout 1560 sw tags 0 15)
    (dis : ∀i<15,∀j<15,sw i≠tags j) (s : State) (m : List Bool)
    (waiting : s.basis 1560=hot k 15) (hs : ∀i<15,s.basis (tags i)=hot k i)
    (exchange : right k=true → ∀i<15,i≤key k → s.basis (sw i)=decide (i=key k)) :
    run (dropAll 1560 sw tags 0 15) m s =
      if right k then ⟨s.phase,retireBasis 1560 tags 15 true s.basis⟩ else s := by
  by_cases live:right k=true
  · simp only [live,if_true]; apply retire_selected layout _ _ dis (key k)
    · have cap : key k≤15 := by have h:=k.isLt; unfold key; omega
      simpa [hot,live,show (key k=15) = (15 ≤ key k) by apply propext; omega] using waiting
    · intro i hi; simpa [hot,live,eq_comm] using hs i hi
    · exact exchange live
  · have off:right k=false:=Bool.eq_false_iff.mpr live
    simp only [off,Bool.false_eq_true,if_false]
    exact retire_inactive layout _ _ (by simpa [hot,off] using waiting)
      (fun i hi=>by simpa [hot,off] using hs i hi)

end ECDSAAdd.Entrant.StairPacket.LeaveSelector

end

section

namespace ECDSAAdd.Entrant.StairPacket.PartialPhysical
open Arithmetic MappedCompressed Partial

attribute [local irreducible] GatePhysical

end ECDSAAdd.Entrant.StairPacket.PartialPhysical

end

section

namespace ECDSAAdd.Entrant.StairPacket.Portal225Flag
open Arithmetic
set_option maxRecDepth 30000
set_option maxHeartbeats 7000000
end ECDSAAdd.Entrant.StairPacket.Portal225Flag

end

section

namespace ECDSAAdd.Entrant.StairPacket.Portal270Flag
open Arithmetic
set_option maxRecDepth 30000
set_option maxHeartbeats 7000000
end ECDSAAdd.Entrant.StairPacket.Portal270Flag

end

section

namespace ECDSAAdd.Entrant.StairPacket.WindowSlots
open Arithmetic MappedCompressed Partial StairArchiveGates Baselines Challenge
set_option maxRecDepth 180000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

end ECDSAAdd.Entrant.StairPacket.WindowSlots

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave225Selector
open LeaveSelector
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
end ECDSAAdd.Entrant.StairPacket.Leave225Selector

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave240Selector
open LeaveSelector
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
end ECDSAAdd.Entrant.StairPacket.Leave240Selector

end

section

namespace ECDSAAdd.Entrant.StairPacket.LeaveSelector
open Arithmetic RecordedQuantum

def ofFlags (far initialU : Bool) (w : Fin 16) : Mode :=
  if far then if initialU then 1 else ⟨2+w.val,by omega⟩ else 0

theorem mode_flags (far initialU : Bool) (w : Fin 16) :
    left (ofFlags far initialU w)=(far && initialU) ∧
    right (ofFlags far initialU w)=(far && !initialU) ∧
    (far && !initialU=true → key (ofFlags far initialU w)=w.val) := by
  cases far <;> cases initialU <;> simp [left,right,key,ofFlags]; omega

def flagOps (far u : Wire) (inv : Bool) : List Op :=
  [.save far u 1559] ++ (if inv then [.xor 1559 1560,.xor far 1560] else [.xor far 1560,.xor 1559 1560])

def flagUpdate (far u : Wire) (v : BasisState) : BasisState := fun q =>
  if q=1559 then v far && v u else if q=1560 then v far && !v u else v q

theorem flag_prepare (far u : Wire) (inv : Bool) (s : State) (m : List Bool)
    (fa : far≠1559) (fb : far≠1560)
    (a : s.basis 1559=false) (b : s.basis 1560=false) :
    run ((flagOps far u inv).map Op.enter) m s=⟨s.phase,flagUpdate far u s.basis⟩ := by
  apply congrArg₂ State.mk (by cases inv <;> rfl)
  funext q
  by_cases l : q=1559 <;> by_cases w : q=1560 <;> cases inv <;>
    cases f : s.basis far <;> cases z : s.basis u <;>
      simp_all [Op.enter,run,flagUpdate,writeBit,Function.update]

theorem flag_retire (far u : Wire) (inv : Bool) (s : State) (v : BasisState) (m : List Bool)
    (fa : far≠1559) (fb : far≠1560) (uA : u≠1559) 
    (a : v 1559=false) (b : v 1560=false)
    (input : s.basis=flagUpdate far u v) :
    run ((flagOps far u inv).reverse.map Op.exit) m s=⟨s.phase,v⟩ := by
  let base : State := ⟨s.phase,v⟩
  have h:=flag_prepare far u inv base [] fa fb a b
  rw [enter_run] at h
  have matchS : s=⟨base.phase,trace (flagOps far u inv) base.basis⟩ :=
    (congrArg₂ State.mk rfl input).trans h.symm
  conv_lhs => rw [matchS]
  apply exit_run
  cases inv <;> simp [base,Safe,Op.safe,Op.args,Op.dst,flagOps,a,Ne.symm fa,Ne.symm fb,Ne.symm uA]

end ECDSAAdd.Entrant.StairPacket.LeaveSelector

end

section

namespace ECDSAAdd.Entrant.StairPacket.LeaveSelector
open Arithmetic RecordedQuantum IntegerHigh SkywalkNat

private theorem raw_before_first (xs : List Nat) (i : Nat) (hi : i<xs.length) (early : i≤xs.idxOf 2) :
    decide (xs[i]=2)=decide (i=xs.idxOf 2) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    by_cases hit:x=2
    · subst x
      simp at early
      subst i; simp
    · cases i with
      | zero => simp [hit]
      | succ i =>
        simp [hit] at early ⊢
        have hh:=ih i (by simpa using hi) early
        simpa using hh

private theorem len (n : Nat) (z : SkywalkNat.State) : (letters n z).length=n := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih => simp [letters,ih]

/-- The physical swap tape may contain any later exchanges. Only the prefix
through the selected swap participates in the one-hot and retirement proofs. -/
theorem raw_exchange (B small : Nat) (ready : guard 15 small≤B)
    (v : BasisState) (sw : Nat→Wire)
    (records : ∀i : Fin 15, v (sw i)=decide ((letters 15 ⟨small,B⟩)[i.val]'(by rw [len]; exact i.isLt)=2)) :
    ∀i<15,i≤wait 15 small → v (sw i)=decide (i=wait 15 small) := by
  intro i hi early
  have h:=first_exchange 15 B small ready
  rw [←h] at early ⊢
  exact (records ⟨i,hi⟩).trans (raw_before_first _ _ (by simpa only [len] using hi) early)

end ECDSAAdd.Entrant.StairPacket.LeaveSelector

end

section

namespace ECDSAAdd.Entrant.StairPacket.LeaveSelector
open Arithmetic RecordedQuantum

end ECDSAAdd.Entrant.StairPacket.LeaveSelector

end

section

namespace ECDSAAdd.Entrant.StairPacket.LeaveSelector
open Arithmetic RecordedQuantum

def parityAt (q : Wire) : Program → Option Bool
  | [] => some false
  | .X t::is => if q=t then (parityAt q is).map Bool.not else parityAt q is
  | .CX _ t::is | .CCX _ _ t::is | .measureX t _ _::is => if q=t then none else parityAt q is

theorem polarity (q : Wire) (is : Program) (b : Bool) (h : parityAt q is=some b)
    (s : State) (m : List Bool) :
    (run is m s).basis q=(s.basis q ^^ b) := by
  induction is generalizing b s m with
  | nil => simp [parityAt] at h; subst b; simp [run]
  | cons g is ih =>
    cases g with
    | X t =>
      by_cases eq:q=t
      · subst q; simp only [parityAt,if_true] at h
        cases v:parityAt t is with
        | none => simp [v] at h
        | some x =>
          have bx : (!x)=b := by simpa [v] using h
          simp only [run]; rw [ih x v]; simp [writeBit,←bx]
      · simp only [parityAt,if_neg eq] at h
        simp only [run]; rw [ih _ h]; simp [writeBit,eq]
    | CX a t | CCX _ a t | measureX t _ _ =>
      by_cases eq:q=t
      · simp [parityAt,eq] at h
      · simp only [parityAt,if_neg eq] at h
        simp only [run]; rw [ih _ h]; simp [measureAndCorrect,writeBit,eq]

end ECDSAAdd.Entrant.StairPacket.LeaveSelector

end

-- one-pass parity masks for LeaveSelector.parityAt (scoped instance decParityAt)
namespace ECDSAAdd.Entrant.WSlimV3
-- one-pass parity masks: decide `parityAt q P = b` for many q with two masks of P (cached per program)

def xMask : Program → Nat
  | [] => 0
  | .X t :: is => 2 ^ t ^^^ xMask is
  | _ :: is => xMask is

def tMask : Program → Nat
  | [] => 0
  | .X _ :: is => tMask is
  | .CX _ t :: is => 2 ^ t ||| tMask is
  | .CCX _ _ t :: is => 2 ^ t ||| tMask is
  | .measureX t _ _ :: is => 2 ^ t ||| tMask is

theorem parityAt_masks (q : Nat) : ∀ P : Program,
    ECDSAAdd.Entrant.StairPacket.LeaveSelector.parityAt q P =
      if (tMask P).testBit q then none else some ((xMask P).testBit q)
  | [] => by simp [ECDSAAdd.Entrant.StairPacket.LeaveSelector.parityAt, tMask, xMask]
  | i :: is => by
    have ih := parityAt_masks q is
    cases i with
    | X t =>
      simp only [ECDSAAdd.Entrant.StairPacket.LeaveSelector.parityAt, tMask, xMask, Nat.testBit_xor,
        Nat.testBit_two_pow, ih]
      by_cases h : q = t
      · subst h; cases (tMask is).testBit q <;> simp
      · have h' : ¬ t = q := fun e => h e.symm
        simp [h, h']
    | CX a t =>
      simp only [ECDSAAdd.Entrant.StairPacket.LeaveSelector.parityAt, tMask, xMask, Nat.testBit_or,
        Nat.testBit_two_pow, ih]
      by_cases h : q = t
      · subst h; simp
      · have h' : ¬ t = q := fun e => h e.symm
        simp [h, h']
    | CCX a b t =>
      simp only [ECDSAAdd.Entrant.StairPacket.LeaveSelector.parityAt, tMask, xMask, Nat.testBit_or,
        Nat.testBit_two_pow, ih]
      by_cases h : q = t
      · subst h; simp
      · have h' : ¬ t = q := fun e => h e.symm
        simp [h, h']
    | measureX t c d =>
      simp only [ECDSAAdd.Entrant.StairPacket.LeaveSelector.parityAt, tMask, xMask, Nat.testBit_or,
        Nat.testBit_two_pow, ih]
      by_cases h : q = t
      · subst h; simp
      · have h' : ¬ t = q := fun e => h e.symm
        simp [h, h']

/-- `parityAt q P = b` decided from two masks of `P` -/
scoped instance (priority := high) decParityAt (q : Nat) (P : Program) (b : Option Bool) :
    Decidable (ECDSAAdd.Entrant.StairPacket.LeaveSelector.parityAt q P = b) :=
  decidable_of_iff ((if (tMask P).testBit q then none else some ((xMask P).testBit q)) = b)
    (by rw [parityAt_masks])

end ECDSAAdd.Entrant.WSlimV3

section

namespace ECDSAAdd.Entrant.StairPacket.ArchivePortAction
open Arithmetic CodecBitSliceVerify StairArchiveGates StairArchiveIntegerHook
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

def op (loading select : Bool) : Operation :=
  if loading then (if select then .load0 else .load1) else (if select then .restore0 else .restore1)

def raw : Cols := integer_load0Trace0In.take 23
def code (select : Bool) : Cols :=
  (if select then ReducedWindowArchives.load0StoredOut else ReducedWindowArchives.load1StoredOut).take 16
def startCols (loading select:Bool) := if loading then raw else code select
def endCols (loading select:Bool) := if loading then code select else raw

theorem io (loading select:Bool) (i:Fin 157) :
    get (input (op loading select)) i=get (startCols loading select) i ∧
    get (output (op loading select)) i=get (endCols loading select) i := by
  revert i
  cases loading <;> cases select <;> (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)

theorem blank (loading select:Bool) (i:Fin 157) (h : 23≤ i.val) :
    get (startCols loading select) i=0 ∧ get (endCols loading select) i=0 := by
  revert i
  cases loading <;> cases select <;> (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)

end ECDSAAdd.Entrant.StairPacket.ArchivePortAction

end

section

namespace ECDSAAdd.Entrant.StairArchiveTrace
open SkywalkNat SkywalkRails StairArchiveRaw

def chain : Bool → List (Bool × Bool) → Prop
  | _, [] => True
  | u, v::vs => v.2 = (!u && !v.1) ∧ chain (u || !v.1) vs

theorem orientation {k : Nat} {z t : SkywalkNat.State} (h : IntegerHigh.Rel (k+1) z t) :
    decide (IntegerHigh.letter z=2) =
      (!decide (z.v<z.u) && !decide (IntegerHigh.letter z=0)) ∧
    decide ((SkywalkNat.step z).v < (SkywalkNat.step z).u) =
      (decide (z.v<z.u) || !decide (IntegerHigh.letter z=0)) := by
  cases h with
  | left B s D large far =>
    have lb : s < B := (IntegerHigh.guard_step large).2
    have lim : 2*IntegerHigh.guard k s+s≤B := (IntegerHigh.guard_step large).1
    have wide : 2*D ≤ 2^(k+1)*D :=
      Nat.mul_le_mul_right D (by rw [pow_succ]; have := Nat.two_pow_pos k; (clear * - this; omega))
    generalize big : B+2^(k+1)*D = x
    have guard : 3*s+2≤x := by (clear * - far lb wide big; omega)
    by_cases even : x%2=0
    · simp [IntegerHigh.letter,SkywalkNat.step,show x≠0 by (clear * - guard even; linarith),even,show s<x by (clear * - lb big even; omega),
        show s<x/2 by (clear * - far wide big even; omega)]
    · simp [IntegerHigh.letter,SkywalkNat.step,show x≠0 by (clear * - guard; omega),even,show s<x by (clear * - lb big; omega),
        show ¬x<s by omega,show s≤x by (clear * - lb big; omega),show s<(x-s)/2 by omega]
  | right B s D large far =>
    have lb : s < B := (IntegerHigh.guard_step large).2
    have lim : 2*IntegerHigh.guard k s+s≤B := (IntegerHigh.guard_step large).1
    have wide : 2*D ≤ 2^(k+1)*D :=
      Nat.mul_le_mul_right D (by rw [pow_succ]; have := Nat.two_pow_pos k; (clear * - this; omega))
    generalize big : B+2^(k+1)*D = x
    have guard : 3*s+2≤x := by omega
    by_cases zero : s=0
    · subst s; simp [IntegerHigh.letter,SkywalkNat.step]
    · by_cases even : s%2=0
      · simp [IntegerHigh.letter,SkywalkNat.step,zero,even,show ¬x<s by (clear * - lb big even; omega),show ¬x<s/2 by (clear * - far lb wide big even; omega)]
      · simp [IntegerHigh.letter,SkywalkNat.step,zero,even,show ¬x<s by omega,show s<x by omega,
          show ¬x≤s by omega,show s<(x-s)/2 by omega]

theorem signed {k : Nat} {z t : SkywalkNat.State} (h : IntegerHigh.Rel k z t)
    (g sign : Bool) (pos : 0<z.v) (odd : z.v%2=1) :
    chain (decide (z.v<z.u)) (SkywalkTrace.trace k (encode g sign z.u z.v)) := by
  induction k generalizing z t g sign with
  | zero => trivial
  | succ n ih =>
    obtain ⟨neq,_⟩ := IntegerHigh.different h
    obtain ⟨_,tail⟩ := IntegerHigh.advance h
    obtain ⟨zp,zo⟩ := step_v_odd_pos z pos odd
    obtain ⟨record,orient⟩ := orientation h
    rw [SkywalkTrace.trace, IntegerHigh.recorded z g sign pos odd neq]
    simp only [chain,SkywalkTrace.next,step_reencode g sign z pos odd]
    exact ⟨record,orient ▸ ih tail _ _ zp zo⟩

def afterFlags (u : Bool) (xs : List (Bool × Bool)) := xs.foldl (fun v bit => v || !bit.1) u

theorem suffix (n : Nat) (xs : List (Bool × Bool)) (u : Bool) (valid : chain u xs) :
    chain (afterFlags u (xs.take n)) (xs.drop n) := by
  induction n generalizing xs u with
  | zero => exact valid
  | succ n ih =>
    cases xs with
    | nil => trivial
    | cons h t => exact ih t _ valid.2

theorem chain_bits (xs : List (Bool × Bool)) (u : Bool) (h : chain u xs) (i : Nat) (hi : i<xs.length) :
    (read xs i).2 = (!u && !(read xs i).1 && (List.range i).all (fun k => (read xs k).1)) := by
  induction xs generalizing u i with
  | nil => simp at hi
  | cons c xs ih =>
    cases i with
    | zero => simpa only [StairArchiveRaw.read,List.getElem?_cons_zero,Option.getD_some,List.range_zero,
        List.all_nil,Bool.and_true] using h.1
    | succ i =>
      have rest := ih (u || !c.1) h.2 i (by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using hi)
      rw [List.range_succ_eq_map, List.all_cons, List.all_map]
      change (read xs i).2 = (!u && !(read xs i).1 && (c.1 && (List.range i).all (fun k => (read xs k).1)))
      rw [rest]
      cases u <;> cases cc : c.1 <;> simp

theorem legal_signed (n : Nat) (z : SkywalkNat.State) (g sign : Bool) (pos : 0<z.v) (odd : z.v%2=1) :
    legal (SkywalkTrace.trace n (encode g sign z.u z.v)) := by
  induction n generalizing z g sign with
  | zero => simp [legal, SkywalkTrace.trace]
  | succ n ih =>
    obtain ⟨zp,zo⟩ := step_v_odd_pos z pos odd
    have current := SkywalkTrace.code_classified g sign z pos odd
    have first : SkywalkTrace.code (encode g sign z.u z.v) ≠ (true,true) := by
      intro bad
      rw [bad] at current
      have even : z.u%2=0 := of_decide_eq_true current.1.symm
      exact Bool.noConfusion (current.2.1 even)
    intro event mem
    rw [SkywalkTrace.trace, List.mem_cons] at mem
    rcases mem with rfl | mem
    · exact first
    · rw [SkywalkTrace.next, step_reencode g sign z pos odd] at mem
      exact (ih _ _ _ zp zo) event mem

theorem far_suffix (pre : Nat) {z t : SkywalkNat.State} (h : IntegerHigh.Rel (pre+10) z t)
    (g sign cross : Bool) (pos : 0<z.v) (odd : z.v%2=1) :
    let all := SkywalkTrace.trace (pre+10) (encode g sign z.u z.v)
    let xs := all.drop pre
    let u := afterFlags (decide (z.v<z.u)) (all.take pre)
    ∃ row<63145, ∀ q<23, (rawCol q).testBit row = rawBit (read xs) true u cross q := by
  let all := SkywalkTrace.trace (pre+10) (encode g sign z.u z.v)
  have len : (all.drop pre).length=10 := by
    simp only [all, List.length_drop, SkywalkTrace.trace_length]; (clear * -; omega)
  apply list_member _ len
  · simp
  · intro _ i hi
    exact chain_bits _ _ (suffix pre all _ (signed h g sign pos odd)) i (by (clear * - len hi; omega))

theorem near_suffix (pre : Nat) (z : SkywalkNat.State) (g sign : Bool) (pos : 0<z.v) (odd : z.v%2=1) :
    let all := SkywalkTrace.trace (pre+10) (encode g sign z.u z.v)
    let xs := all.drop pre
    ∃ row<63145, ∀ q<23, (rawCol q).testBit row = rawBit (read xs) false false false q := by
  let all := SkywalkTrace.trace (pre+10) (encode g sign z.u z.v)
  have len : (all.drop pre).length=10 := by
    simp only [all, List.length_drop, SkywalkTrace.trace_length]; (clear * -; omega)
  apply list_member _ len
  · intro _
    exact ⟨fun x hx => legal_signed (pre+10) z g sign pos odd x (List.mem_of_mem_drop hx), rfl, rfl⟩
  · simp

end ECDSAAdd.Entrant.StairArchiveTrace

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave225Selector
open Arithmetic RecordedQuantum LeaveSelector HighBankFirstHit Leave225Hit Partial
set_option maxRecDepth 50000
set_option maxHeartbeats 1500000

end ECDSAAdd.Entrant.StairPacket.Leave225Selector

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave240Selector
open Arithmetic RecordedQuantum LeaveSelector HighBankFirstHit Leave240Hit Partial
set_option maxRecDepth 50000
set_option maxHeartbeats 1500000

end ECDSAAdd.Entrant.StairPacket.Leave240Selector

end

section

namespace ECDSAAdd.Entrant.StairPacket.LeaveSelector
open Arithmetic RecordedQuantum IntegerHigh SkywalkNat

def farMode (far u : Bool) (s : Nat) : Mode := ofFlags far u ⟨wait 15 s,by have h:=wait_le 15 s; (clear * - h; omega)⟩

theorem initialized (p : Ports) (inv : Bool) (far u : Wire) (s : State) (v : BasisState) (m : List Bool)
    (small : Nat) (fa : far≠1559) (fb : far≠1560)
    (a : s.basis 1559=false) (b : s.basis 1560=false)
    (rest : ∀q,q≠1559 → q≠1560 → s.basis q=(before p inv (farMode (s.basis far) (s.basis u) small) q).read v) :
    let k:=farMode (s.basis far) (s.basis u) small
    let out:=run ((flagOps far u inv).map Op.enter) m s
    out.phase=s.phase ∧ ∀q,out.basis q=(before p inv k q).read v := by
  rw [flag_prepare _ _ _ _ _ fa fb a b]; dsimp only
  obtain ⟨l,r,_⟩:=mode_flags (s.basis far) (s.basis u) ⟨wait 15 small,by have h:=wait_le 15 small; omega⟩
  refine ⟨rfl,?_⟩; intro q
  by_cases ql:q=1559
  · subst q; simp [before,start,flagUpdate,Expr.read,farMode,l]
  by_cases qr:q=1560
  · subst q; simp [before,flagUpdate,Expr.read,farMode,r]
  · simpa [flagUpdate,ql,qr] using rest q ql qr

end ECDSAAdd.Entrant.StairPacket.LeaveSelector

end

section

namespace ECDSAAdd.Entrant.StairPacket.ArchivePortAction
open Arithmetic CodecBitSliceVerify StairArchiveGates StairArchiveIntegerHook
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

private theorem of_member {P:Program} {g:Instr} {q:Wire} (inP:g∈P) (hit:q∈g.wires) : q∈wires P := by
  induction P with
  | nil => simp at inP
  | cons h t ih =>
    rw [wires,Finset.mem_union]
    rcases List.mem_cons.mp inP with rfl|tail
    · exact Or.inl hit
    · exact Or.inr (ih tail)

private def marks : Bool → Bool → List Nat
  | false, false => [0, 0, 1, 2, 3, 81, 39, 67, 9, 14, 19, 6, 10, 121, 11, 12, 0, 1, 2, 3, 6, 9, 10]
  | false, true => [0, 7, 6, 2, 8, 108, 77, 38, 3, 9, 26, 3, 14, 128, 18, 19, 2, 3, 6, 7, 8, 13, 14]
  | true, false => [0, 7, 19, 8, 49, 1, 65, 9, 66, 10, 88, 11, 18, 12, 84, 13, 3, 14, 21, 15, 2, 16, 5]
  | true, true => [3, 4, 58, 5, 52, 0, 44, 6, 1, 7, 22, 16, 29, 17, 8, 34, 65, 18, 12, 20, 2, 37, 31]

private theorem marked (loading select:Bool) : ∀i:Fin 23,
    ((program (op loading select))[(marks loading select).getD i 0]?).any
      (fun g => decide (i.val ∈ g.wires))=true := by
  cases loading <;> cases select <;> (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)

theorem prefix_touched (loading select:Bool) : Finset.range 23 ⊆ wires (program (op loading select)) := by
  intro q hq
  have good:=marked loading select ⟨q,Finset.mem_range.mp hq⟩
  generalize eh : (program (op loading select))[(marks loading select).getD q 0]? = v at *
  cases v with
  | none => simp at good
  | some g =>
    exact of_member (List.mem_of_getElem? eh) (of_decide_eq_true good)

end ECDSAAdd.Entrant.StairPacket.ArchivePortAction

end

section

namespace ECDSAAdd.Entrant.StairArchiveTrace
open SkywalkRails StairArchiveRaw

end ECDSAAdd.Entrant.StairArchiveTrace

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave225Selector
open Arithmetic RecordedQuantum LeaveSelector Leave225Hit
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000
end ECDSAAdd.Entrant.StairPacket.Leave225Selector

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave240Selector
open Arithmetic RecordedQuantum LeaveSelector Leave240Hit
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000
end ECDSAAdd.Entrant.StairPacket.Leave240Selector

end

section

namespace ECDSAAdd.Entrant.StairPacket.LeaveSelector
open Arithmetic RecordedQuantum HighBankFirstHit IntegerHigh

def withHits (far u : Wire) (inv : Bool) (sw : Nat→Wire) (word : Program) : Program :=
  (flagOps far u inv).map Op.enter ++ (putAll 1560 sw tags 0 15 ++ word)

end ECDSAAdd.Entrant.StairPacket.LeaveSelector

end


section

namespace ECDSAAdd.Entrant.StairPacket.ArchivePortAction
open Arithmetic CodecBitSliceVerify StairArchiveGates StairArchiveIntegerHook
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

abbrev Ports := Fin 157 → Wire
def Frame (a : Ports) (cs:Cols) (row:Nat) (s:State) :=
  ∀ i, s.basis (a i)=(get cs i).testBit row

theorem piece (loading select:Bool) (ports:Ports) (f:Wire→Wire)
    (unique : Function.Injective ports)
    (placement : ∀ q, (h:q<width (op loading select)) → ∃ i:Fin 157, i.val=q ∧ f q=ports i)
    (row:Nat) (hr:row<63145) (s:State) (m:List Bool)
    (ready:Frame ports (startCols loading select) row s) :
    let t:=run (placed f (op loading select)) m s
    t.phase=s.phase ∧ Frame ports (endCols loading select) row t ∧
      ∀q,(∀i,ports i≠q) → t.basis q=s.basis q := by
  let o := op loading select
  have locate (q:Wire) (hq:q∈wires (program o)) := placement q (Finset.mem_range.mp (sub o hq))
  have inj : ∀ a∈Finset.range (width o), ∀ b∈Finset.range (width o), f a=f b → a=b := by
    intro a ha b hb eq
    obtain ⟨i,rfl,hi⟩:=placement a (Finset.mem_range.mp ha)
    obtain ⟨j,rfl,hj⟩:=placement b (Finset.mem_range.mp hb)
    exact congrArg Fin.val (unique (hi.symm.trans (eq.trans hj)))
  have ⟨phase,inside,outside⟩:=placed_run f o row hr inj m s (by
    intro q hq; obtain ⟨i,rfl,hi⟩:=locate q hq; rw [hi,ready,(io loading select i).1])
  have away (q:Wire) (no:∀j∈wires (program o), f j≠q) : q∉wires (placed f o) := by
    rw [placed, renameProgram_support]
    simpa only [Finset.mem_image,not_exists,not_and] using no
  refine ⟨phase,?_,fun q no => outside q (away q (by
    intro j hj
    obtain ⟨i,_,eq⟩:=locate j hj
    rw [eq]; exact no i))⟩
  intro i
  by_cases h : i.val∈wires (program o)
  · obtain ⟨j,eq,fj⟩:=locate i h
    have ji:j=i:=Fin.ext eq
    subst j
    rw [←fj,inside _ h,(io loading select i).2]
  · have large : 23≤ i.val:=by
      by_contra! bad; exact h (prefix_touched loading select (Finset.mem_range.mpr bad))
    have outsideQ:=away (ports i) (by
      intro q hq eq
      obtain ⟨j,reg,fj⟩:=locate q hq
      have ji:=unique (fj.symm.trans eq)
      exact h (by simpa only [←reg,ji] using hq))
    rw [outside _ outsideQ,ready,(blank loading select i large).1,(blank loading select i large).2]

def moves (ps:List (Wire×Wire)) : Program := ps.flatMap fun ⟨a,b⟩ => swapBits a b
def backMap : List (Wire×Wire) → Wire → Wire
  | [], q => q
  | (a,b)::ps, q =>
    let j:=backMap ps q
    if j=a then b else if j=b then a else j

theorem moves_run (ps:List (Wire×Wire)) (fresh:∀p∈ps,p.1≠p.2) (s:State) (m:List Bool) :
    run (moves ps) m s=⟨s.phase,fun q=>s.basis (backMap ps q)⟩ := by
  induction ps generalizing s m with
  | nil => rfl
  | cons ab ps ih =>
    obtain ⟨a,b⟩:=ab
    have ne:a≠b:=fresh (a,b) (by simp)
    have head:run (swapBits a b) m s=⟨s.phase,fun q=>s.basis (if q=a then b else if q=b then a else q)⟩:=by
      apply congrArg (State.mk s.phase); funext q
      by_cases qa:q=a <;> by_cases qb:q=b <;> cases ha:s.basis a <;> cases hb:s.basis b <;>
        simp_all [writeBit,Function.update,Ne.symm ne]
    rw [show moves ((a,b)::ps)=swapBits a b++moves ps from rfl,run_append,run_take,head,
      ih (fun p hp=>fresh p (List.mem_cons_of_mem _ hp))]
    rfl

end ECDSAAdd.Entrant.StairPacket.ArchivePortAction

end

section

namespace ECDSAAdd.Entrant.StairPacket.LeaveSelector
open Arithmetic RecordedQuantum HighBankFirstHit

def clearKey (v : BasisState) (q : Nat) := if 1559≤q ∧ q≤1575 then false else v q

private theorem isTag (q : Nat) : (∃i<15,q=tags i) ↔ 1561≤q ∧ q≤1575 := by
  change (∃i : Nat,i<15 ∧ q=1561+i) ↔ _
  constructor
  · rintro ⟨i,hi,eq⟩; change q=1561+i at eq; omega
  · intro h; exact ⟨q-1561,by omega,by omega⟩

theorem release_tags (far u : Nat) (inv : Bool) (k : Mode) (sw : Nat→Wire)
    (layout : Layout 1560 sw tags 0 15) (dis : ∀i<15,∀j<15,sw i≠tags j)
    (s : State) (m : List Bool) (f : 1575<far) (iU : 1575<u)
    (farLeft : s.basis 1559=(s.basis far && s.basis u))
    (farRight : right k=(s.basis far && !s.basis u))
    (waiting : s.basis 1560=hot k 15) (hs : ∀i<15,s.basis (tags i)=hot k i)
    (exchange : right k=true → ∀i<15,i≤key k → s.basis (sw i)=decide (i=key k)) :
    run (dropAll 1560 sw tags 0 15 ++ (flagOps far u inv).reverse.map Op.exit) m s =
      ⟨s.phase,clearKey s.basis⟩ := by
  rw [run_append,run_take,hits_retired _ _ layout dis _ _ waiting hs exchange]
  let base := clearKey s.basis
  have leftEq : s.basis 1559=(base far && base u) := by simpa [base,clearKey,show ¬far≤1575 by (clear * - f; omega),show ¬u≤1575 by (clear * - iU; omega)] using farLeft
  have rightEq : right k=(base far && ! base u) := by simpa [base,clearKey,show ¬far≤1575 by (clear * - f; omega),show ¬u≤1575 by (clear * - iU; omega)] using farRight
  have noL : ¬∃j<15,1559=tags j := by rw [isTag]; decide
  have fa : far≠(1559:Nat) := by (clear * - f; omega)
  have fb : far≠(1560:Nat) := by omega
  have ua : u≠(1559:Nat) := by (clear * - iU; omega)
  by_cases on:right k=true
  · simp only [on,if_true]
    apply flag_retire far u inv _ base _ fa fb ua (by rfl) (by rfl)
    funext q; change Nat at q
    by_cases l:q=1559
    · subst q; simp only [retireBasis,flagUpdate,if_neg (by decide : (1559:Nat)≠1560),if_neg noL,if_true,leftEq]
    by_cases w:q=1560
    · subst q; simp [retireBasis,flagUpdate,←rightEq,on]
    · simp only [retireBasis,if_neg w,flagUpdate,if_neg l,isTag,base,clearKey]
      by_cases h:1561≤q ∧ q≤1575
      · simp [h,show 1559≤q ∧ q≤1575 by (clear * - h; omega)]
      · simp [h,show ¬(1559≤q ∧ q≤1575) by (clear * - l w h; omega)]
  · have off:right k=false:=Bool.eq_false_iff.mpr on
    simp only [off,Bool.false_eq_true,if_false]
    apply flag_retire far u inv s base _ fa fb ua (by rfl) (by rfl)
    funext q; change Nat at q
    by_cases l:q=1559
    · subst q; simpa [flagUpdate] using leftEq
    by_cases w:q=1560
    · subst q; simpa [flagUpdate,←rightEq,hot,off] using waiting
    by_cases h:1561≤q ∧ q≤1575
    · obtain ⟨i,hi,e⟩:=(isTag q).2 h
      have z:=hs i hi; rw [←e] at z
      simpa [flagUpdate,l,w,base,clearKey,show 1559≤q ∧ q≤1575 by (clear * - h e; omega),hot,off] using z
    · simp [flagUpdate,l,w,base,clearKey,show ¬(1559≤q ∧ q≤1575) by (clear * - l w h; omega)]

end ECDSAAdd.Entrant.StairPacket.LeaveSelector

end

section

namespace ECDSAAdd.Entrant.StairPacket.ArchivePortAction
open CodecBitSliceVerify StairArchiveIntegerHook

theorem state_eq {s t:State} (phase:s.phase=t.phase) (basis:∀q,s.basis q=t.basis q) : s=t := by
  cases s; cases t; exact congrArg₂ State.mk phase (funext basis)

theorem injective_list (xs:List Wire) (len:xs.length=157) (hn:xs.Nodup) :
    Function.Injective (fun i:Fin 157 => xs.getD i 0) := by
  intro i j h
  change xs.getD i 0=xs.getD j 0 at h
  rw [List.getD_eq_getElem _ _ (by rw [len]; exact i.isLt),
    List.getD_eq_getElem _ _ (by rw [len]; exact j.isLt)] at h
  exact Fin.ext ((List.Nodup.getElem_inj_iff hn).mp h)

theorem end_blank (loading select:Bool) (i:Fin 157)
    (h:(if loading then 16 else 23) ≤ i.val) : get (endCols loading select) i=0 := by
  revert i
  cases loading <;> cases select <;> (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)

theorem backMap_outside (ps:List (Wire×Wire)) (q:Wire)
    (no:∀p∈ps,q≠p.1 ∧ q≠p.2) : backMap ps q=q := by
  induction ps with
  | nil => rfl
  | cons ab ps ih =>
    obtain ⟨a,b⟩:=ab
    have noPair:=no (a,b) (by simp)
    simp only [backMap,ih (fun p h=>no p (List.mem_cons_of_mem _ h)),
      if_neg noPair.1,if_neg noPair.2]

theorem packet (loading select:Bool) (src dst : Ports) (f:Wire→Wire) (ps:List (Wire×Wire))
    (perm:Fin 157→Fin 157) (uniq:Function.Injective src)
    (placement : ∀ q, (h:q<width (op loading select)) → ∃ i:Fin 157, i.val=q ∧ f q=src i)
    (proper:∀p∈ps,p.1≠p.2)
    (route:∀i,backMap ps (dst i)=src (perm i))
    (sort:∀i, perm i=i ∨ ((if loading then 16 else 23)≤ i.val ∧ (if loading then 16 else 23)≤ (perm i).val))
    (scope:∀p∈ps,(∃i,src i=p.1) ∧ (∃i,src i=p.2))
    (row:Nat) (hr:row<63145) (s:State) (m:List Bool) (ready:Frame src (startCols loading select) row s) :
    let t:=run (placed f (op loading select) ++ moves ps) m s
    t.phase=s.phase ∧ Frame dst (endCols loading select) row t ∧
      ∀q,(∀i,src i≠q) → t.basis q=s.basis q := by
  obtain ⟨phase,all,away⟩:=piece loading select src f uniq placement row hr s m ready
  simp only [run_append,run_take,moves_run ps proper]
  refine ⟨phase,?_,?_⟩
  · intro i
    change (run _ m s).basis (backMap ps (dst i)) = _
    rw [route,all]
    rcases sort i with eq|⟨i0,p0⟩
    · rw [eq]
    · rw [end_blank _ _ _ i0,end_blank _ _ _ p0]
  · intro q no
    rw [backMap_outside ps q (by
      intro p hp; obtain ⟨⟨i,ri⟩,⟨j,rj⟩⟩:=scope p hp
      exact ⟨fun eq=>no i (ri.trans eq.symm),fun eq=>no j (rj.trans eq.symm)⟩)]
    exact away _ no

end ECDSAAdd.Entrant.StairPacket.ArchivePortAction

end

section

namespace ECDSAAdd.Entrant.StairPacket.LeaveSelector
open Arithmetic RecordedQuantum HighBankFirstHit

def witnesses (far u : Wire) (sw : Nat→Wire) (k : Mode) (v : Sym) : Prop :=
  v far=Expr.wire far ∧ v u=Expr.wire u ∧ v 1559=Expr.bit (left k) ∧
  v 1560=Expr.bit (hot k 15) ∧ ∀i : Fin 15,v (tags i)=Expr.bit (hot k i) ∧ v (sw i)=Expr.wire (sw i)
instance (far u : Wire) (sw : Nat→Wire) (k : Mode) (v : Sym) : Decidable (witnesses far u sw k v) := by
  unfold witnesses; infer_instance

theorem full_release (far u : Nat) (sw : Nat→Wire) (layout : Layout 1560 sw tags 0 15)
    (dis : ∀i<15,∀j<15,sw i≠tags j) (f:1575<far) (iU:1575<u) (inv : Bool) (k : Mode)
    (s : State) (m : List Bool) (v : BasisState) (s0 : Sym) (after : Program)
    (first : run after m s=⟨s.phase,fun q=>(s0 q).read v⟩)
    (ports : witnesses far u sw k s0)
    (l : left k=(v far && v u)) (r : right k=(v far && !v u))
    (exchange : right k=true → ∀i<15,i≤key k → v (sw i)=decide (i=key k)) :
    run (after++(dropAll 1560 sw tags 0 15 ++ (flagOps far u inv).reverse.map Op.exit)) m s=
      ⟨s.phase,clearKey (fun q=>(s0 q).read v)⟩ := by
  obtain ⟨pF,pU,pL,pR,rows⟩:=ports
  rw [run_append,run_take,first]
  apply release_tags far u inv k sw layout dis _ _ f iU
  · simpa only [pL,pF,pU,Expr.read] using l
  · simpa only [pF,pU,Expr.read] using r
  · simp only [pR,Expr.read]
  · intro i hi; simp only [(rows ⟨i,hi⟩).1,Expr.read]
  · intro on i hi early; simpa only [(rows ⟨i,hi⟩).2,Expr.read] using exchange on i hi early

end ECDSAAdd.Entrant.StairPacket.LeaveSelector

end

section

namespace ECDSAAdd.Entrant.StairPacket.ArchiveBoundary240
open ArchivePortAction StairArchiveIntegerHook CodecBitSliceVerify
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.ArchiveBoundary240.rawPortsList
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.ArchiveBoundary240.rawPorts
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.ArchiveBoundary240.codePortsList
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.ArchiveBoundary240.codePorts
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.ArchiveBoundary240.loadMapList
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.ArchiveBoundary240.loadMap
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.ArchiveBoundary240.loadRouteList
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.ArchiveBoundary240.load_map
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.ArchiveBoundary240.restoreMapList
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.ArchiveBoundary240.restoreMap
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.ArchiveBoundary240.restore_map
end ECDSAAdd.Entrant.StairPacket.ArchiveBoundary240

end

section

namespace ECDSAAdd.Entrant.StairPacket.ArchiveBoundary255
open ArchivePortAction StairArchiveIntegerHook CodecBitSliceVerify
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
end ECDSAAdd.Entrant.StairPacket.ArchiveBoundary255

end

section

namespace ECDSAAdd.Entrant.StairPacket.ArchiveJ
open Arithmetic ArchivePortAction StairArchiveIntegerHook CodecBitSliceVerify Partial
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

/-! Generic window archive (par-c2). The archive of block `i` (cells of ticks `t-10..t-1`, `t = start i+15`,
flags `e0(t)+6..8` written by block `i`'s leave, codec scratch `scratchS t`) is loaded inside block `i+1` by
`archiveLoadP i`. dadon's `ArchiveBoundary{t}` is `ArchiveJ` at `i = (t-90)/15`. Port lists = a short head
(cells, flags; checked by `decide` over the blocks) and the 134-wire scratch block `scratchS t` (generic).
Window form for `i ≤ 20` (`t ≤ 390`). -/

def scratch (i : Fin 26) : List Wire := (List.range 134).map (scratchS (start i+15))
def codeTail (i : Fin 26) : List Wire :=
  [OB5.sig (start i+15) (start i+15+1036),OB5.sig (start i+15) (start i+15+1038),OB5.sig (start i+15) (start i+15+1041),
   OB5.sig (start i+15) (start i+15+1043),e0P (start i+15)+6,e0P (start i+15)+7,e0P (start i+15)+8]
def codePortsList (i : Fin 26) : List Wire := restorePortsWP (start i+15)++codeTail i
def codePorts (i : Fin 26) (q : Fin 157) : Wire := (codePortsList i).getD q 0
def loadMoves (i : Fin 26) : List (Wire×Wire) := (moveLoadPairs (start i+15)).map Prod.swap
def loadRouteList : List (Fin 157) := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,17,16,18,19,20,21,22]
def loadRoute (k : Fin 157) := loadRouteList.getD k 0
def restoreRouteList : List (Fin 157) := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,151,150,152,153,154,155,156,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149]
def restoreRoute (k : Fin 157) := restoreRouteList.getD k 0
/-- Wires the scratch block never takes: below 1556 off the hosts `[1302-t, 933]` (from tick 369), from 1700 on, or
in the live block `e0..e0+9`. -/
def Band (t q : Nat) : Prop :=
  (q<1301 ∧ (q+t<1302 ∨ 933<q ∨ t<369)) ∨ (1044+t<q ∧ q<1556) ∨ 2069≤q+t ∨ 1700≤q ∨ ∃c<10, q=e0P t+c
instance (t q : Nat) : Decidable (Band t q) := by unfold Band; infer_instance

theorem tick_lt (i : Fin 26) : start i+15<512 := by have:=i.isLt; simp only [start]; omega

theorem range_two (f : Nat → Nat) (n : Nat) : (List.range n).map f++[f n,f (n+1)]=(List.range (n+2)).map f := by
  rw [List.range_succ,List.range_succ,List.map_append,List.map_append]
  simp only [List.append_assoc,List.map_cons,List.map_nil,List.cons_append,List.nil_append]
theorem code_split (i : Fin 26) : codePortsList i=cellsRestoreP (start i+15)++scratch i++codeTail i := by
  simp only [codePortsList,restorePortsWP,scratch]

theorem routes_mid : ∀k:Fin 157, (16≤k.val → k.val<150 → (loadRoute k).val=k.val+7) ∧
    (30≤k.val → (restoreRoute k).val+7=k.val) := by decide +kernel
theorem load_sort : ∀ k, loadRoute k=k ∨ (16≤ k.val ∧ 16≤(loadRoute k).val) := by decide +kernel
theorem restore_sort : ∀ k, restoreRoute k=k ∨ (23≤ k.val ∧ 23≤(restoreRoute k).val) := by decide +kernel






end ECDSAAdd.Entrant.StairPacket.ArchiveJ

end

section

namespace ECDSAAdd.Entrant.StairPacket.ArchiveBoundary270
open ArchivePortAction StairArchiveIntegerHook CodecBitSliceVerify
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
end ECDSAAdd.Entrant.StairPacket.ArchiveBoundary270

end

section

namespace ECDSAAdd.Entrant.StairPacket.ArchivePortAction
open CodecBitSliceVerify StairArchiveGates StairArchiveRaw
theorem starting_frame (a:Ports) (s:State) (row:Nat) (data:Nat→Bool)
    (matchRow:∀q<23,(rawCol q).testBit row=data q)
    (rawBits:∀i:Fin 157,i.val<23 → s.basis (a i)=data i)
    (scratch:∀i:Fin 157,23≤ i.val → s.basis (a i)=false) :
    Frame a raw row s := by
  intro i
  by_cases low:i.val<23
  · rw [rawBits i low,←matchRow _ low]
    exact congrArg (fun x:Nat=>x.testBit row) (io true true i).1
  · have big:23≤ i.val:=by (clear * - low; omega)
    rw [scratch i big]
    rw [show get raw i=0 from (blank true true i big).1]
    simp

end ECDSAAdd.Entrant.StairPacket.ArchivePortAction
namespace ECDSAAdd.Entrant.StairPacket.ArchiveBoundary240
open ArchivePortAction CodecBitSliceVerify StairArchiveRaw StairArchiveGates
end ECDSAAdd.Entrant.StairPacket.ArchiveBoundary240
namespace ECDSAAdd.Entrant.StairPacket.ArchiveBoundary255
open ArchivePortAction CodecBitSliceVerify StairArchiveRaw StairArchiveGates
end ECDSAAdd.Entrant.StairPacket.ArchiveBoundary255
namespace ECDSAAdd.Entrant.StairPacket.ArchiveBoundary270
open ArchivePortAction CodecBitSliceVerify StairArchiveRaw StairArchiveGates
end ECDSAAdd.Entrant.StairPacket.ArchiveBoundary270

end
end
section

namespace ECDSAAdd.Entrant.StairPacket.ArchiveJ
open ArchivePortAction CodecBitSliceVerify StairArchiveRaw StairArchiveGates
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
end ECDSAAdd.Entrant.StairPacket.ArchiveJ

end

-- ==== w4: switch: WindowParams, WindowCovered, WindowPhysical moved from Window (FirstHit end) ====

-- BEGIN par-d WindowParams
-- Record (loan720b): after par-b's Partial section (which needs GateMirror, Window:8322) and par-d's WindowFold.
-- B2-a changes vs par-d's draft: additive measure_* (no Stair44Resources.tc/mc, which live in Main), portal_counts by
-- tick (par-b 452ff03), first-ship window 120..255 (exit 270), record cross-check at 225..255.
section

namespace ECDSAAdd.Entrant.StairPacket.WindowParams
open Arithmetic MappedCompressed Partial WindowFold Baselines Challenge StairArchiveGates
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
attribute [local irreducible] StairPacket.routed StairPacket.unrouted Rolling1588.packAtTick Rolling1588.unpackAtTick
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.WindowParams.params
/-- The window: blocks 0..24 (ticks 45..405), exit tick 420. -/
def first : Fin 26 := ⟨0,by decide⟩

/-! Closed forms. Every `Pieces Nat` below takes a closed form where par-b's (or the stock) count lemma applies and
falls back to the measured piece itself elsewhere, so it equals `params.map c` for every argument, and a `decide` on a
window sum only ever evaluates the closed forms (the window's arguments are all inside the ranges). -/

def inBlocks (j : Fin 26) : Bool := 0 ≤ j.val && j.val ≤ 24
def portalTick (t : Nat) : Bool := 45 ≤ t && t ≤ 405 && t%15==0
def dueTick (t : Nat) : Bool := t != 5 && History5.packDue t

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.WindowParams.tickT
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.WindowParams.tickM
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.WindowParams.recvT
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.WindowParams.recvM
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.WindowParams.tick_closed
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.WindowParams.due_of
end ECDSAAdd.Entrant.StairPacket.WindowParams

end
-- END par-d WindowParams

-- BEGIN build-w4b WindowCovered
-- Record (loan720b): after par-d's WindowFold (+On), par-b's Partial + footprints (ParB_foot2/archfoot, + build-w4b's
-- BFootW: sharp archive footprints for t ≤ 369) and par-c1's
-- leaveOps_box (with the history band capped at 1300). `domainW` is the K2 domain; in-tree it replaces the body of
-- `PartialSites.domain` (Main) and `CoveredW` is then `PartialSites.Covered`.
section

namespace ECDSAAdd.Entrant.StairPacket.WindowFold
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.WindowFold.Pieces.OnE
section onE
variable {α : Type} {Q : α → Prop} {P : Pieces α} {d : Bool} {lo hi : Nat}

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.WindowFold.chainF_onE
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.WindowFold.chainR_onE
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.WindowFold.exitTick_eq
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.WindowFold.forwardL_onE
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.WindowFold.reverseL_onE
end onE
end ECDSAAdd.Entrant.StairPacket.WindowFold

end

section

namespace ECDSAAdd.Entrant.StairPacket.WindowCovered
open Arithmetic MappedCompressed Partial WindowFold GateMirror
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-- K2's domain (kernel-checked phase-valid there): `[131,529] [786,1045] [1049,1300] [1556,1812]`. -/
def domainW (q : Nat) : Bool :=
  (56 ≤ q && q ≤ 529) || (786 ≤ q && q ≤ 1045) || (1049 ≤ q && q ≤ 1300) || (1556 ≤ q && q ≤ 1812)
def CoveredW (P : Program) : Prop := ∀ q ∈ wires P, domainW q = true

theorem dom_iff (q : Nat) : domainW q = true ↔
    (56 ≤ q ∧ q ≤ 529) ∨ (786 ≤ q ∧ q ≤ 1045) ∨ (1049 ≤ q ∧ q ≤ 1300) ∨ (1556 ≤ q ∧ q ≤ 1812) := by
  unfold domainW; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, or_assoc]
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.WindowCovered.nilW
theorem appW {a b : Program} (ha : CoveredW a) (hb : CoveredW b) : CoveredW (a++b) := by
  intro q h; rw [wires_append, Finset.mem_union] at h; exact h.elim (ha q) (hb q)

theorem rail_le (s : Nat) : railP s ≤ 258 := by unfold railP; split <;> (try split) <;> omega
theorem top_A (s : Nat) (h : s ≤ 512) : s+15+railP s ≤ 528 := by unfold railP; split <;> (try split) <;> omega
theorem start_lo (j : Fin 26) (h : 0 ≤ j.val) : 45 ≤ start j := by simp only [start]; omega
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.WindowCovered.start_hi
theorem footP_dom {s q : Nat} (lo : 45 ≤ s) (hi : s ≤ 405) (h : footP s q) : domainW q = true := by
  have a := top_A s (by omega); have b := rail_le s
  rw [dom_iff]; unfold footP at h; omega
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.WindowCovered.parkFoot_dom
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.WindowCovered.park_cov
/-- History cells of the pack codec at due tick `t` (ticks `t-5 .. t-1`). -/
theorem pack_cells (d : Bool) (t : Nat) (ten : 10 ≤ t) (due : History5.packDue t=true) :
    (∀ q ∈ wires (Rolling1588.packAtTick d t), ∃ r, t-5 ≤ r ∧ r ≤ t-1 ∧ (q=base r ∨ q=base (1028+r))) ∧
    (∀ q ∈ wires (Rolling1588.unpackAtTick d t), ∃ r, t-5 ≤ r ∧ r ≤ t-1 ∧ (q=base r ∨ q=base (1028+r))) := by
  constructor <;> intro q h <;>
    simp only [Rolling1588.packAtTick,Rolling1588.unpackAtTick,show t≠5 by omega,due,if_false,if_true] at h <;>
    rw [renameProgram_support] at h <;> obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
  · rw [(Rolling1588.code_support d).1,Finset.mem_range] at ha
    refine ⟨t-5+a/2,by omega,by omega,?_⟩
    simp only [MeasuredCodec5.label,ha,dif_pos,History5.historyMap,History5.historyId]
    split
    · left; rfl
    · right; congr 1; (clear * -; omega)
  · rw [(Rolling1588.code_support d).2,Finset.mem_range] at ha
    refine ⟨t-5+a/2,by omega,by omega,?_⟩
    simp only [MeasuredCodec5.label,ha,dif_pos,History5.historyMap,History5.historyId]
    split
    · left; rfl
    · right; congr 1; omega

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.WindowCovered.pack_cov
/-! The window 90..360 (blocks 1..19) with dadon's exit rendered at 375. Every per-block piece is generic; the
exit-tick pieces at 375 are one decide each (as the record's `site20/21/22/29/30/31/32/53/54`). -/
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.WindowCovered.exit_tick
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.WindowCovered.rest_eq
end ECDSAAdd.Entrant.StairPacket.WindowCovered

end
-- END build-w4b WindowCovered

-- BEGIN build-w4b WindowPhysical
-- Record (loan720b): after WindowCovered (uses its `rest_eq`/`consec`/`last`), par-b's Partial (physical_of_proper,
-- enterP/parkP_physical), par-c1's Proper/segment lemmas, par-c2's ArchiveJ head (rawNodup/codeNodup), the record's
-- `PartialPhysical.route`. Replaces the record's 60 `PartialPhysical.part#` decides of the literal window.
section

namespace ECDSAAdd.Entrant.StairPacket.WindowPhysicalW
open Arithmetic MappedCompressed Partial WindowFold GateMirror StairArchiveGates
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local irreducible] ReducedWindowArchives.load0 ReducedWindowArchives.load1 ReducedWindowArchives.restore0 ReducedWindowArchives.restore1

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.WindowPhysicalW.nilP
theorem appP {a b : Program} (ha : GatePhysical a) (hb : GatePhysical b) : GatePhysical (a++b) :=
  (gatePhysical_append _ _).2 ⟨ha,hb⟩



-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.WindowPhysicalW.leaveMove_phys
/-- Packs and unpacks at any due tick, in any `OB5.sig s` frame. -/
theorem pack_phys (d : Bool) (s t : Nat) (hs : s ≤ 511) (ten : 10 ≤ t) (hi : t ≤ 511)
    (due : History5.packDue t=true) :
    GatePhysical (renameProgram (OB5.sig s) (Rolling1588.packAtTick d t)) ∧
    GatePhysical (renameProgram (OB5.sig s) (Rolling1588.unpackAtTick d t)) := by
  have inj := History5.historyMap_injective base base_pool_nodup (t-5) (by (clear * - ten hi; omega))
  have lab : ∀ a ∈ Finset.range 10, ∀ b ∈ Finset.range 10,
      MeasuredCodec5.label (History5.historyMap base (t-5)) a = MeasuredCodec5.label (History5.historyMap base (t-5)) b →
      a = b := by
    intro a ha b hb e
    have ha' := Finset.mem_range.mp ha
    have hb' := Finset.mem_range.mp hb
    simp only [MeasuredCodec5.label, ha', hb', dif_pos] at e
    exact Fin.mk.inj (inj e)
  have c := Rolling1588.code_physical d
  have sp := Rolling1588.code_support d
  constructor <;> apply gatePhysical_rename _ (OB5.sig_injective s hs) <;>
    simp only [Rolling1588.packAtTick, Rolling1588.unpackAtTick, show t ≠ 5 by (clear * - ten hi; omega), due, if_false, if_true]
  · exact gatePhysical_rename_support _ _ (fun a ha b hb e => lab a (sp.1 ▸ ha) b (sp.1 ▸ hb) e) c.1
  · exact gatePhysical_rename_support _ _ (fun a ha b hb e => lab a (sp.2 ▸ ha) b (sp.2 ▸ hb) e) c.2

/-- The stock tick and its receiver at any tick below 511, in the `OB5.sig e` frame. -/
theorem tick_phys (e : Nat) (he : e < 511) :
    GatePhysical (renameProgram (OB5.sig e) (TickRanges.tick base e)) ∧
    GatePhysical (renameProgram (OB5.sig e) (W.ReverseCarry.compactReceiverTick base e)) :=
  ⟨gatePhysical_rename _ (OB5.sig_injective e (by omega)) _ (TickRanges.tick_physical base e (by omega) base_pool_nodup),
   gatePhysical_rename _ (OB5.sig_injective e (by omega)) _
     (W.ReverseCarry.compactReceiverTick_physical base e (by omega) base_pool_nodup)⟩

/-- A codec renamed through a duplicate-free port list is physical. -/
theorem codec_phys (ports : List Wire) (n : Nat) (P : Program) (nd : ports.Nodup) (len : n ≤ ports.length)
    (sup : ∀ q ∈ wires P, q < n) (hp : GatePhysical P) : GatePhysical (renameProgram (fun q => ports.getD q 0) P) := by
  apply gatePhysical_rename_support _ _ ?_ hp
  intro a ha b hb e
  have la : (a:Nat) < n := sup a ha
  have lb : (b:Nat) < n := sup b hb
  have ha' : a < ports.length := by simp only [Wire] at *; (clear * - len la; omega)
  have hb' : b < ports.length := by simp only [Wire] at *; (clear * - len lb; omega)
  rw [List.getD_eq_getElem _ _ ha', List.getD_eq_getElem _ _ hb'] at e
  exact (List.Nodup.getElem_inj_iff nd).mp e

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.WindowPhysicalW.moveLoad_phys
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.WindowPhysicalW.moveRestore_phys
theorem load_codec_phys (ports : List Wire) (nd : ports.Nodup) (len : 155 ≤ ports.length) (d : Bool) :
    GatePhysical (renameProgram (fun q => ports.getD q 0) (if d then ReducedWindowArchives.load0 else ReducedWindowArchives.load1)) := by
  cases d
  · exact codec_phys ports 155 _ nd len load1_ports ReducedWindowArchives.load1_counts.1
  · exact codec_phys ports 155 _ nd len load0_ports ReducedWindowArchives.load0_counts.1
theorem restore_codec_phys (ports : List Wire) (nd : ports.Nodup) (len : 150 ≤ ports.length) (d : Bool) :
    GatePhysical (renameProgram (fun q => ports.getD q 0) (if d then ReducedWindowArchives.restore0 else ReducedWindowArchives.restore1)) := by
  cases d
  · exact codec_phys ports 150 _ nd len restore1_ports ReducedWindowArchives.restore1_counts.1
  · exact codec_phys ports 150 _ nd len restore0_ports ReducedWindowArchives.restore0_counts.1

end ECDSAAdd.Entrant.StairPacket.WindowPhysicalW

-- The window program, generic over the piece list (blocks 1..19, ticks 90..360, exit 375).
namespace ECDSAAdd.Entrant.StairPacket.Partial
open ECDSAAdd.Entrant.StairPacket.WindowFold
end ECDSAAdd.Entrant.StairPacket.Partial

namespace ECDSAAdd.Entrant.StairPacket.WindowParams
open ECDSAAdd.Entrant.StairPacket.WindowFold ECDSAAdd.Challenge

end ECDSAAdd.Entrant.StairPacket.WindowParams

-- END build-w4b WindowPhysical

-- ==== end PrizeHighBankFirstHit91f0292 ====

end
end

-- Measured copy-out primitives for companion erase and join pairs.
section
namespace ECDSAAdd.Entrant.StairPacket.Companion
open Arithmetic
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

private theorem muCons (a : Wire) (r : List Wire) (f : BasisState) :
    regValue (a :: r) f = (if f a then 1 else 0) + 2 * regValue r f := rfl

private theorem muExt (r : List Wire) (f g : BasisState) (h : ∀ q ∈ r, f q = g q) :
    regValue r f = regValue r g := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    rw [muCons, muCons, h a (by simp), ih (fun q hq => h q (by simp [hq]))]

private theorem muZero (r : List Wire) (f : BasisState) (h : ∀ q ∈ r, f q = false) : regValue r f = 0 := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    rw [muCons, h a (by simp), ih (fun q hq => h q (by simp [hq]))]
    simp

private theorem muNe (f : BasisState) (t : Wire) (v : Bool) (q : Wire) (h : q ≠ t) : writeBit f t v q = f q := by
  unfold writeBit Function.update; rw [dif_neg h]

private theorem muSame (f : BasisState) (t : Wire) (v : Bool) : writeBit f t v t = v := by
  unfold writeBit Function.update; rw [dif_pos rfl]

private theorem muSplit (x y : Bool) (D S : Nat)
    (h : (if x then 1 else 0) + 2 * D = (if y then 1 else 0) + 2 * S) : x = y ∧ D = S := by
  cases x <;> cases y <;> simp at h ⊢ <;> omega

private theorem muBit (x : Bool) (D : Nat) (h : (if x then 1 else 0) + 2 * D = 0) : x = false ∧ D = 0 := by
  cases x <;> simp at h ⊢ <;> omega

/-- Measured copy-out: destination bit `b` is X-measured with a CZ fix-up on `(long, a)`; this is
`GateMirror.forward` of `.pop long a b` for each pair (`Partial.forward_popsG`). -/
def popRegister (long : Wire) : List Wire → List Wire → Program
  | a :: src, b :: dst => Instr.measureX b [] [.CZ long a] :: popRegister long src dst
  | _, _ => []

private theorem muStep (long a b : Wire) (hlb : long ≠ b) (hab : a ≠ b) (s : State) (v : Bool)
    (val : s.basis b = (s.basis long && s.basis a)) :
    measureAndCorrect b [] [Correction.CZ long a] v s = ⟨s.phase, writeBit s.basis b false⟩ := by
  have wl : writeBit s.basis b false long = s.basis long := muNe _ _ _ _ hlb
  have wa : writeBit s.basis b false a = s.basis a := muNe _ _ _ _ hab
  cases v
  · show (⟨s.phase ^^ (false && s.basis b), writeBit s.basis b false⟩ : State) = ⟨s.phase, writeBit s.basis b false⟩
    have e : (s.phase ^^ (false && s.basis b)) = s.phase := by cases s.phase <;> rfl
    rw [e]
  · show (⟨(s.phase ^^ (true && s.basis b)) ^^ (writeBit s.basis b false long && writeBit s.basis b false a),
        writeBit s.basis b false⟩ : State) = ⟨s.phase, writeBit s.basis b false⟩
    have e : ((s.phase ^^ (true && s.basis b)) ^^ (writeBit s.basis b false long && writeBit s.basis b false a)) = s.phase := by
      rw [wl, wa, val]
      cases s.phase <;> cases s.basis long <;> cases s.basis a <;> rfl
    rw [e]

/-- The measured copy-out clears a register that holds the controlled copy of its source: frame of
`copyRegister_correct`, no phase, every tape. -/
theorem popRegister_correct (long : Wire) : ∀ (src dst : List Wire) (s : State) (m : List Bool),
    src.length = dst.length → (src ++ dst).Nodup → long ∉ dst →
    regValue dst s.basis = (if s.basis long then regValue src s.basis else 0) →
    (run (popRegister long src dst) m s).phase = s.phase ∧
    (∀ w, w ∉ dst → (run (popRegister long src dst) m s).basis w = s.basis w) ∧
    (∀ w, w ∈ dst → (run (popRegister long src dst) m s).basis w = false) := by
  intro src
  induction src with
  | nil =>
    intro dst s m hlen _ _ _
    have hd : dst = [] := List.eq_nil_of_length_eq_zero hlen.symm
    subst hd
    exact ⟨rfl, fun _ _ => rfl, fun w hw => absurd hw (by simp)⟩
  | cons a src ih =>
    intro dst s m hlen hnd hlong value
    cases dst with
    | nil => simp at hlen
    | cons b dst =>
      have hlen' : src.length = dst.length := by simpa using hlen
      obtain ⟨hs, hd, hsd⟩ := List.nodup_append'.mp hnd
      have hbs : b ∉ src := by
        intro h; exact List.disjoint_left.mp hsd (List.mem_cons_of_mem a h) (by simp)
      have hbd : b ∉ dst := (List.nodup_cons.mp hd).1
      have hab : a ≠ b := by
        intro e
        have h1 : a ∈ a :: src := by simp
        have h2 : a ∈ b :: dst := by simp [e]
        exact List.disjoint_left.mp hsd h1 h2
      have hlb : long ≠ b := by
        intro e; exact hlong (by simp [e])
      have hlong' : long ∉ dst := by
        intro h; exact hlong (by simp [h])
      have ht : (src ++ dst).Nodup :=
        List.nodup_append'.mpr ⟨(List.nodup_cons.mp hs).2, (List.nodup_cons.mp hd).2,
          List.disjoint_left.mpr (fun _ h₁ h₂ => List.disjoint_left.mp hsd (List.mem_cons_of_mem a h₁) (List.mem_cons_of_mem b h₂))⟩
      have key : s.basis b = (s.basis long && s.basis a) ∧
          regValue dst s.basis = (if s.basis long then regValue src s.basis else 0) := by
        rw [muCons, muCons] at value
        by_cases hl : s.basis long = true
        · rw [if_pos hl] at value
          obtain ⟨e1, e2⟩ := muSplit _ _ _ _ value
          refine ⟨?_, ?_⟩
          · rw [e1, hl, Bool.true_and]
          · rw [if_pos hl]; exact e2
        · rw [if_neg hl] at value
          obtain ⟨e1, e2⟩ := muBit _ _ value
          have hl' : s.basis long = false := by simpa using hl
          refine ⟨?_, ?_⟩
          · rw [e1, hl', Bool.false_and]
          · rw [if_neg hl]; exact e2
      let s1 : State := ⟨s.phase, writeBit s.basis b false⟩
      have step : run (popRegister long (a :: src) (b :: dst)) m s = run (popRegister long src dst) m.tail s1 := by
        show run (popRegister long src dst) m.tail (measureAndCorrect b [] [Correction.CZ long a] (m.headD false) s) = _
        rw [muStep long a b hlb hab s _ key.1]
      have e1 : regValue dst s1.basis = regValue dst s.basis :=
        muExt _ _ _ (fun q hq => muNe _ _ _ _ (fun e => hbd (e ▸ hq)))
      have e2 : regValue src s1.basis = regValue src s.basis :=
        muExt _ _ _ (fun q hq => muNe _ _ _ _ (fun e => hbs (e ▸ hq)))
      have e3 : s1.basis long = s.basis long := muNe _ _ _ _ hlb
      have value' : regValue dst s1.basis = (if s1.basis long then regValue src s1.basis else 0) := by
        rw [e1, e2, e3]; exact key.2
      obtain ⟨p, fr, z⟩ := ih dst s1 m.tail hlen' ht hlong' value'
      rw [step]
      refine ⟨p, ?_, ?_⟩
      · intro w hw
        have hw' : w ≠ b ∧ w ∉ dst := by simpa only [List.mem_cons, not_or] using hw
        exact (fr w hw'.2).trans (muNe _ _ _ _ hw'.1)
      · intro w hw
        rcases List.mem_cons.mp hw with e | h
        · subst e
          exact (fr w hbd).trans (muSame _ _ _)
        · exact z w h

/-- The Toffoli re-copy undoes the measured copy-out on a register that held the controlled copy of its source
(the mirror of `popRegister_correct`; used by the portal's round trip). -/
theorem popRegister_undo (long : Wire) : ∀ (src dst : List Wire) (s : State) (m n : List Bool),
    src.length = dst.length → (src ++ dst).Nodup → long ∉ dst →
    regValue dst s.basis = (if s.basis long then regValue src s.basis else 0) →
    run (copyRegister (some long) src dst).reverse n (run (popRegister long src dst) m s) = s := by
  intro src
  induction src with
  | nil =>
    intro dst s m n hlen _ _ _
    have hd : dst = [] := List.eq_nil_of_length_eq_zero hlen.symm
    subst hd
    rfl
  | cons a src ih =>
    intro dst s m n hlen hnd hlong value
    cases dst with
    | nil => simp at hlen
    | cons b dst =>
      have hlen' : src.length = dst.length := by simpa using hlen
      obtain ⟨hs, hd, hsd⟩ := List.nodup_append'.mp hnd
      have hbs : b ∉ src := by
        intro h; exact List.disjoint_left.mp hsd (List.mem_cons_of_mem a h) (by simp)
      have hbd : b ∉ dst := (List.nodup_cons.mp hd).1
      have hab : a ≠ b := by
        intro e
        have h1 : a ∈ a :: src := by simp
        have h2 : a ∈ b :: dst := by simp [e]
        exact List.disjoint_left.mp hsd h1 h2
      have hlb : long ≠ b := by
        intro e; exact hlong (by simp [e])
      have hlong' : long ∉ dst := by
        intro h; exact hlong (by simp [h])
      have ht : (src ++ dst).Nodup :=
        List.nodup_append'.mpr ⟨(List.nodup_cons.mp hs).2, (List.nodup_cons.mp hd).2,
          List.disjoint_left.mpr (fun _ h₁ h₂ => List.disjoint_left.mp hsd (List.mem_cons_of_mem a h₁) (List.mem_cons_of_mem b h₂))⟩
      have key : s.basis b = (s.basis long && s.basis a) ∧
          regValue dst s.basis = (if s.basis long then regValue src s.basis else 0) := by
        rw [muCons, muCons] at value
        by_cases hl : s.basis long = true
        · rw [if_pos hl] at value
          obtain ⟨e1, e2⟩ := muSplit _ _ _ _ value
          refine ⟨?_, ?_⟩
          · rw [e1, hl, Bool.true_and]
          · rw [if_pos hl]; exact e2
        · rw [if_neg hl] at value
          obtain ⟨e1, e2⟩ := muBit _ _ value
          have hl' : s.basis long = false := by simpa using hl
          refine ⟨?_, ?_⟩
          · rw [e1, hl', Bool.false_and]
          · rw [if_neg hl]; exact e2
      let s1 : State := ⟨s.phase, writeBit s.basis b false⟩
      have step : run (popRegister long (a :: src) (b :: dst)) m s = run (popRegister long src dst) m.tail s1 := by
        show run (popRegister long src dst) m.tail (measureAndCorrect b [] [Correction.CZ long a] (m.headD false) s) = _
        rw [muStep long a b hlb hab s _ key.1]
      have e1 : regValue dst s1.basis = regValue dst s.basis :=
        muExt _ _ _ (fun q hq => muNe _ _ _ _ (fun e => hbd (e ▸ hq)))
      have e2 : regValue src s1.basis = regValue src s.basis :=
        muExt _ _ _ (fun q hq => muNe _ _ _ _ (fun e => hbs (e ▸ hq)))
      have e3 : s1.basis long = s.basis long := muNe _ _ _ _ hlb
      have value' : regValue dst s1.basis = (if s1.basis long then regValue src s1.basis else 0) := by
        rw [e1, e2, e3]; exact key.2
      have back : (copyRegister (some long) (a :: src) (b :: dst)).reverse =
          (copyRegister (some long) src dst).reverse ++ [Instr.CCX long a b] := by
        show ([copyGate (some long) a b] ++ copyRegister (some long) src dst).reverse = _
        exact List.reverse_append.trans rfl
      have wa : s1.basis a = s.basis a := muNe _ _ _ _ hab
      have wb : s1.basis b = false := muSame _ _ _
      have fix : writeBit (writeBit s.basis b false) b (s.basis b) = s.basis := by
        funext q
        by_cases e : q = b
        · rw [e, muSame]
        · rw [muNe _ _ _ _ e, muNe _ _ _ _ e]
      rw [step, back, run_append, run_take, ih dst s1 m.tail _ hlen' ht hlong' value']
      show (⟨s1.phase, writeBit s1.basis b (s1.basis b ^^ (s1.basis long && s1.basis a))⟩ : State) = s
      rw [e3, wa, wb, Bool.false_xor, ← key.1]
      show (⟨s.phase, writeBit (writeBit s.basis b false) b (s.basis b)⟩ : State) = s
      rw [fix]

/-- `Companion.erase` with the copy-out measured. -/
def eraseM (A M C : List Wire) (long borrow : Wire) : Program :=
  HighBankUnit.add M C borrow ++ popRegister long A M

/-- `Companion.clear`, verbatim, for the measured erase. -/
theorem clearM (A M C : List Wire) (long borrow : Wire) (L : Geometry A M C long borrow)
    (s : State) (m : List Bool) (clean : ∀q∈C,s.basis q=false)
    (value : (regValue M s.basis+(s.basis borrow).toNat)%2^M.length=
       copyValue (some long) s.basis (regValue A s.basis)) :
    (run (eraseM A M C long borrow) m s).phase=s.phase ∧
    (∀q,q∉M → (run (eraseM A M C long borrow) m s).basis q=s.basis q) ∧
    regValue M (run (eraseM A M C long borrow) m s).basis=0 := by
  let t:=run (HighBankUnit.add M C borrow) m s
  have ⟨phase,same,v⟩:=HighBankUnit.add_correct M C borrow L.ripple L.carries s m clean
  change t.phase=s.phase at phase
  change ∀q,q∉M → t.basis q=s.basis q at same
  change regValue M t.basis=_ at v
  have av:regValue A t.basis=regValue A s.basis:=
    muExt _ _ _ (fun q hq=>same q (fun hm=>(List.nodup_append.mp L.copy).2.2 q hq q hm rfl))
  have hl : t.basis long = s.basis long := same long L.flag
  have e : copyValue (some long) s.basis (regValue A s.basis) =
      (if s.basis long then regValue A s.basis else 0) := rfl
  have val : regValue M t.basis = (if t.basis long then regValue A t.basis else 0) := by
    rw [v, value, e, av, hl]
  have pr := popRegister_correct long A M t (m.drop (measurementCount (HighBankUnit.add M C borrow)))
    L.limbs L.copy L.flag val
  simp only [eraseM,run_append,run_take]
  exact ⟨pr.1.trans phase,fun q hq=>(pr.2.1 q hq).trans (same q hq),muZero _ _ pr.2.2⟩

end ECDSAAdd.Entrant.StairPacket.Companion
end

section
namespace ECDSAAdd.Entrant.HighBankJoin
open Arithmetic RecordedQuantum
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

/-- `pair` with the closing Toffoli measured (the `.pop` form, `Partial.forward_pairGM`). -/
def pairM (low : Bool) (active shadow tube : Wire) : Program :=
  if low then [.CX tube shadow, .measureX tube [] [.CZ active shadow]]
  else [.CX shadow tube, .CX tube shadow, .measureX shadow [] [.CZ active tube]]

/-- `pair_run`, verbatim, for the measured pair. -/
theorem pair_runM (low : Bool) (a s w : Wire) (distinct : [a,s,w].Nodup)
    (input : State) (m : List Bool)
    (clean : if input.basis a then input.basis s=false else input.basis w=false) :
    let out := run (pairM low a s w) m input
    out.phase=input.phase ∧
    out.basis (if low then s else w)=(input.basis s ^^ input.basis w) ∧
    out.basis (if low then w else s)=false ∧
    ∀ q, q≠s → q≠w → out.basis q=input.basis q := by
  obtain ⟨has,haw,hsw⟩ : a≠s ∧ a≠w ∧ s≠w := by simpa [and_assoc] using distinct
  dsimp only
  rcases m with _ | ⟨v, vs⟩
  · cases low <;> cases ha : input.basis a <;> cases hs : input.basis s <;> cases hw : input.basis w <;>
      simp_all [pairM,run,measureAndCorrect,correct,writeBit,Function.update,Ne.symm hsw]
  · cases v <;> cases low <;> cases ha : input.basis a <;> cases hs : input.basis s <;> cases hw : input.basis w <;>
      simp_all [pairM,run,measureAndCorrect,correct,writeBit,Function.update,Ne.symm hsw]

/-- `word` over measured pairs. -/
def wordM (a : Wire) : List Column → Program
  | [] => []
  | r::rs => toggle a r.hot ++ (pairM r.low a r.shadow r.tube ++ (wordM a rs ++ toggle a r.hot))

private theorem muPush (p q : Program) (h : measurementCount p=0) (s : State) (m : List Bool) :
    run (p++q) m s=run q m (run p m s) := by rw [run_append,run_take,h,List.drop_zero]

private theorem muToggleMc (a : Wire) (h : Option Wire) : measurementCount (toggle a h)=0 := by
  cases h <;> rfl

private theorem muToggleRun (a : Wire) (h : Option Wire) (s : State) (m : List Bool) :
    run (toggle a h) m s=⟨s.phase,writeBit s.basis a (s.basis a ^^ control s.basis h)⟩ := by
  cases h with
  | none =>
    apply congrArg₂ State.mk rfl
    funext q
    by_cases eq : q=a <;> simp [control,writeBit,Function.update,eq]
  | some w => rfl

private theorem muUnaffected (r : Column) (b : BasisState) (q : Wire) (x : q≠r.shadow) (y : q≠r.tube) :
    nextBasis r b q=b q := by
  cases h : r.low <;> simp [nextBasis,Column.keep,Column.free,h,writeBit,Function.update,x,y]

private theorem muPairBasis (r : Column) (a : Wire) (s : State) (m : List Bool)
    (hn : [a,r.shadow,r.tube].Nodup)
    (ok : if s.basis a then s.basis r.shadow=false else s.basis r.tube=false) :
    run (pairM r.low a r.shadow r.tube) m s=⟨s.phase,nextBasis r s.basis⟩ := by
  obtain ⟨ph,ke,fr,same⟩ := pair_runM r.low _ _ _ hn s m ok
  apply congrArg₂ State.mk ph
  funext q
  have neq : r.shadow≠r.tube := by simpa [and_assoc] using (List.nodup_cons.mp hn).2
  cases v : r.low <;> by_cases hs : q=r.shadow <;> by_cases ht : q=r.tube <;>
    simp_all [nextBasis,Column.keep,Column.free,writeBit,Function.update]

private theorem muCommute (r : Column) (b : BasisState) (a : Wire) (x : Bool)
    (has : a≠r.shadow) (hat : a≠r.tube) :
    nextBasis r (writeBit b a x)=writeBit (nextBasis r b) a x := by
  funext q
  by_cases eq : q=a
  · subst q; rw [muUnaffected _ _ _ has hat]; simp [writeBit]
  · cases h : r.low <;> simp [nextBasis,Column.keep,Column.free,h,writeBit,Function.update,
        eq,Ne.symm has,Ne.symm hat]

private theorem muReadEq {h : Option Wire} {b ref : BasisState}
    (eq : ∀ q∈h, b q=ref q) : control b h=control ref h := by
  cases h with
  | none => rfl
  | some w => exact eq w rfl

private theorem muRetoggle (a : Wire) (h : Option Wire) (ref b : BasisState)
    (ph active : Bool) (m : List Bool) (dis : ∀ w∈h, w≠a ∧ b w=ref w) :
    run (toggle a h) m ⟨ph,writeBit b a active⟩ =
      ⟨ph,writeBit b a (active ^^ control ref h)⟩ := by
  rw [muToggleRun]
  have ctrl := muReadEq (h:=h) (b:=writeBit b a active) (ref:=ref) (by
    intro w hw
    simpa [writeBit,Function.update,(dis w hw).1] using (dis w hw).2)
  rw [ctrl]
  apply congrArg₂ State.mk rfl
  funext q
  by_cases e : q=a <;> simp [e,writeBit,Function.update]

/-- `word_run`, verbatim, for the measured word. -/
theorem word_runM (a : Wire) (rs : List Column) (ref b : BasisState)
    (ph active : Bool) (m : List Bool) (layout : WellPlaced a rs)
    (ctrl : ∀ r∈rs, ∀ w∈r.hot, b w=ref w) (ok : Admissible ref active rs b) :
    run (wordM a rs) m ⟨ph,writeBit b a active⟩ =
      ⟨ph,writeBit (joined rs b) a active⟩ := by
  induction rs generalizing b active m with
  | nil => rfl
  | cons r rs ih =>
    let on := active ^^ control ref r.hot
    have nd := layout.1 r (by simp)
    obtain ⟨ns,nt,_⟩ : a≠r.shadow ∧ a≠r.tube ∧ r.shadow≠r.tube := by simpa [and_assoc] using nd
    have sub : WellPlaced a rs :=
      ⟨fun v hv => layout.1 v (by simp [hv]),fun v hv w hw => ⟨(layout.2 v (by simp [hv]) w hw).1,
         fun z hz => (layout.2 v (by simp [hv]) w hw).2 z (by simp [hz])⟩⟩
    obtain ⟨clean,rest⟩ := ok
    have update (t : List Bool) : run (pairM r.low a r.shadow r.tube) t ⟨ph,writeBit b a on⟩ =
        ⟨ph,writeBit (nextBasis r b) a on⟩ := by
      rw [muPairBasis _ _ _ _ nd (by simpa [writeBit,Function.update,Ne.symm ns,Ne.symm nt,on] using clean)]
      rw [muCommute _ _ _ _ ns nt]
    have outer (w : Wire) (hw : w∈r.hot) := layout.2 r (by simp) w hw
    have first := muRetoggle a r.hot ref b ph active m
      (fun w hw => ⟨(outer w hw).1,ctrl r (by simp) w hw⟩)
    have inner (t : List Bool) := ih (nextBasis r b) on t sub (fun z hz w hw => by
      have g := (layout.2 z (by simp [hz]) w hw).2 r (by simp)
      exact (muUnaffected r b w g.1 g.2).trans (ctrl z (by simp [hz]) w hw)) rest
    have last (t : List Bool) := muRetoggle a r.hot ref (joined (r::rs) b) ph on t (fun w hw =>
      ⟨(outer w hw).1,(joined_frame _ _ _ (outer w hw).2).trans (ctrl r (by simp) w hw)⟩)
    rw [wordM,muPush _ _ (muToggleMc _ _),first,run_append,update,run_append,inner]
    exact (last _).trans (by simp [on])

end ECDSAAdd.Entrant.HighBankJoin
end

section
namespace ECDSAAdd.Entrant.StairPacket.HighBankReassemble
open HighBankJoin
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

/-- `reassemble` over the measured word. -/
theorem reassembleM (a : Wire) (rs : List Column) (ref : BasisState) (s : State) (m : List Bool)
    (X H t : Nat) (layout : WellPlaced a rs) (dis : rs.Pairwise Apart)
    (ctrl : ∀ r∈rs, ∀ w∈r.hot, s.basis w=ref w) (zero : s.basis a=false)
    (sch : schedule ref t false 0 rs = true) (inputs : columnsRead rs s.basis X H t 0) :
    let out := run (wordM a rs) m s
    out.phase=s.phase ∧
      (∀ (i : Nat) (hi : i < rs.length),
        out.basis rs[i].keep=(2^t*H+X%2^t).testBit i ∧ out.basis rs[i].free=false) ∧
      ∀ q, (∀ r ∈ rs, q≠r.shadow ∧ q≠r.tube) → out.basis q=s.basis q := by
  have h := word_runM a rs ref s.basis s.phase false m layout ctrl (admissible _ _ _ _ dis (clean sch inputs))
  have initial : writeBit s.basis a false = s.basis := by
    funext q
    by_cases h : q=a <;> simp [writeBit,Function.update,h,zero]
  rw [initial] at h
  dsimp only
  rw [show s=⟨s.phase,s.basis⟩ from rfl,h]
  refine ⟨rfl,?_,?_⟩
  · intro i hi
    let r := rs[i]
    have mem : r∈rs := List.getElem_mem hi
    have nd (v : Column) (hv : v∈rs) : a≠v.shadow ∧ a≠v.tube ∧ v.shadow≠v.tube := by
      simpa [and_assoc] using layout.1 v hv
    have j := joined_at rs s.basis dis (fun v hv => (nd v hv).2.2) r mem
    have bits := inputs i hi
    simp only [Nat.zero_add] at bits
    have keep : r.keep ≠ a := by cases z : r.low <;> simp [Column.keep,z,(nd r mem).1.symm,(nd r mem).2.1.symm]
    have free : r.free ≠ a := by cases z : r.low <;> simp [Column.free,z,(nd r mem).1.symm,(nd r mem).2.1.symm]
    change writeBit _ a false r.keep = _ ∧ writeBit _ a false r.free = _
    rw [writeBit,Function.update_of_ne keep,Function.update_of_ne free,j.1,j.2]
    exact ⟨(congrArg₂ Bool.xor bits.1 bits.2).trans (merged_bits X H t i).2,rfl⟩
  · intro q hq
    by_cases e : q=a
    · subst q; simp [writeBit,zero]
    · change writeBit _ a false q = _
      rw [writeBit,Function.update_of_ne e]
      exact joined_frame _ _ _ hq

end ECDSAAdd.Entrant.StairPacket.HighBankReassemble
end

section
namespace ECDSAAdd.Entrant.StairPacket.PortalBorrow
open Arithmetic
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

/-- `erase_run` over the measured companion erase. -/
theorem erase_runM (a b t long:Wire) (xs ys cs:List Wire) (s:State) (m:List Bool)
    (L:Companion.Geometry xs ys cs long t) (distinct:[a,b,t,long].Nodup)
    (noA:a∉xs ∧ a∉ys ∧ a∉cs) (noB:b∉ys) (noT:t∉xs ∧ t∉ys ∧ t∉cs)
    (fresh:s.basis t=false) (clean:∀q∈cs,s.basis q=false)
    (value:(regValue ys s.basis+(s.basis b && !s.basis a).toNat)%2^ys.length=
      copyValue (some long) s.basis (regValue xs s.basis)) :
    let r:=run (wrap a b t (Companion.eraseM xs ys cs long t)) m s
    r.phase=s.phase ∧ (∀q,q∉ys → r.basis q=s.basis q) ∧ regValue ys r.basis=0 := by
  have ⟨ab,at0,al,bt,bl,tl⟩:a≠b ∧ a≠t ∧ a≠long ∧ b≠t ∧ b≠long ∧ t≠long := by simpa [and_assoc] using distinct
  let v:=prep a b t s
  have start:run ([.X a,.CCX b a t]:Program) m s=v:=by
    simp [v,prep,run,writeBit,ab.symm,at0.symm,fresh]
  have aa:v.basis a= !s.basis a:=by simp [v,prep,writeBit,at0]
  have bb:v.basis b=s.basis b:=outside s _ ab.symm bt
  have tt:v.basis t=(s.basis b && !s.basis a):=by simp [v,prep,writeBit]
  have gc:∀q∈cs,v.basis q=false:=fun q h=>(outside (a:=a) (b:=b) (t:=t) s q (fun e=>noA.2.2 (e ▸ h))
    (fun e=>noT.2.2 (e ▸ h))).trans (clean _ h)
  have rg (rs:List Wire) (ha:a∉rs) (ht:t∉rs):regValue rs v.basis=regValue rs s.basis:=
    regValue_congr _ _ _ (fun q h=>outside (a:=a) (b:=b) (t:=t) s q (fun e=>ha (e ▸ h)) (fun e=>ht (e ▸ h)))
  have vv:(regValue ys v.basis+(v.basis t).toNat)%2^ys.length=
      copyValue (some long) v.basis (regValue xs v.basis):=by
    rw [rg ys noA.2.1 noT.2.1,tt,rg xs noA.1 noT.1]
    change _=if v.basis long then _ else _
    rw [outside s long al.symm tl.symm]
    exact value
  let mid:=run (Companion.eraseM xs ys cs long t) m v
  obtain ⟨ph,stay,zero⟩:=Companion.clearM xs ys cs long t L v m gc vv
  have ta:mid.basis a= !s.basis a:=(stay _ noA.2.1).trans aa
  have tb:mid.basis b=s.basis b:=(stay _ noB).trans bb
  have tc:mid.basis t=(mid.basis b && mid.basis a):=by rw [ta,tb];exact (stay _ noT.2.1).trans tt
  have post (ms:List Bool):run ([.measureX t [] [.CZ b a],.X a]:Program) ms mid=
      ⟨mid.phase,writeBit (writeBit mid.basis t false) a (s.basis a)⟩:=by
    change run ([.X a]:Program) (ms.drop 1) (run ([.measureX t [] [.CZ b a]]:Program) ms mid)=_
    rw [PortalAnd.measure_and _ _ _ _ _ bt at0 tc]
    simp [run,writeBit,at0,ta]
  simp only [wrap,run_append,run_take,start]
  change (run _ _ mid).phase=_ ∧ (∀q,q∉ys → (run _ _ mid).basis q=_) ∧ regValue ys (run _ _ mid).basis=0
  rw [post]
  refine ⟨ph,?_,?_⟩
  · intro q h
    by_cases qa:q=a <;> by_cases qt:q=t
    · exact (at0 (qa.symm.trans qt)).elim
    · subst q; simp [writeBit]
    · subst q; simp [writeBit,at0.symm,fresh]
    · exact (show writeBit (writeBit mid.basis t false) a (s.basis a) q=mid.basis q by simp [writeBit,qa,qt]).trans
        ((stay q h).trans (outside s _ qa qt))
  · apply Eq.trans _ zero
    apply regValue_congr
    intro q h
    have ha:q≠a:=fun e=>noA.2.1 (e ▸ h)
    have ht:q≠t:=fun e=>noT.2.1 (e ▸ h)
    simp [writeBit,ha,ht,mid]

private theorem muWrapBack (a b t:Wire) (p r:Program) (s:State) (m tape:List Bool)
    (nd:[a,b,t].Nodup) (clean:s.basis t=false)
    (pres:∀ ms,(run p ms (prep a b t s)).basis t=
        ((run p ms (prep a b t s)).basis b && (run p ms (prep a b t s)).basis a))
    (undo:∀ x y,run r y (run p x (prep a b t s))=prep a b t s) :
    run (wrap a b t r) tape (run (wrap a b t p) m s)=s := by
  obtain ⟨ab,at0,bt⟩:a≠b ∧ a≠t ∧ b≠t:=by simpa [and_assoc] using nd
  let pre:Program:=[.X a,.CCX b a t]
  let post:Program:=[.measureX t [] [.CZ b a],.X a]
  have prepRun (x:List Bool):run pre x s=prep a b t s:=by
    simp [pre,prep,run,writeBit,ab.symm,at0.symm,clean]
  have decode (x y:List Bool) (v:State) (h:v.basis t=(v.basis b && v.basis a)):
      run pre y (run post x v)=v:=by
    change run [.X a,.CCX b a t] y (run [.X a] (x.drop 1) (run [.measureX t [] [.CZ b a]] x v))=_
    rw [PortalAnd.measure_and _ _ _ _ _ bt at0 h]
    apply congrArg (State.mk v.phase)
    funext q
    by_cases qa:q=a <;> by_cases qt:q=t <;> simp_all [run,writeBit,Function.update,ab.symm]
  have close (x:List Bool):run post x (prep a b t s)=s:=by
    change run [.X a] (x.drop 1) (run [.measureX t [] [.CZ b a]] x (prep a b t s))=_
    rw [PortalAnd.measure_and _ _ _ _ _ bt at0 (by simp [prep,writeBit,ab.symm,at0,bt])]
    apply congrArg (State.mk s.phase)
    funext q
    by_cases qa:q=a <;> by_cases qt:q=t <;> simp_all [prep,writeBit,Function.update]
  change run (pre++r++post) tape (run (pre++p++post) m s)=s
  simp only [run_append,run_take,prepRun]
  rw [decode _ _ _ (pres _),undo,close]

/-- `erase_undo` for the measured companion erase. The Toffoli restore undoes it on a state whose magnitude
register holds the borrowed controlled copy. -/
theorem erase_undoM (a b t long:Wire) (xs ys cs:List Wire) (s:State) (m tape:List Bool)
    (L:Companion.Geometry xs ys cs long t) (distinct:[a,b,t,long].Nodup)
    (noA:a∉xs ∧ a∉ys ∧ a∉cs) (noB:b∉ys) (noT:t∉xs ∧ t∉ys ∧ t∉cs)
    (fresh:s.basis t=false) (clean:∀q∈cs,s.basis q=false)
    (value:(regValue ys s.basis+(s.basis b && !s.basis a).toNat)%2^ys.length=
      copyValue (some long) s.basis (regValue xs s.basis)) :
    run (wrap a b t (restore xs ys cs long t)) tape (run (wrap a b t (Companion.eraseM xs ys cs long t)) m s)=s := by
  obtain ⟨ab,at0,al,bt,bl,tl⟩:a≠b ∧ a≠t ∧ a≠long ∧ b≠t ∧ b≠long ∧ t≠long := by simpa [and_assoc] using distinct
  have cv:∀q∈cs,(prep a b t s).basis q=false:=fun q h=>(outside (a:=a) (b:=b) (t:=t) s q (fun eq=>noA.2.2 (eq ▸ h))
    (fun eq=>noT.2.2 (eq ▸ h))).trans (clean _ h)
  have tt:(prep a b t s).basis t=(s.basis b && !s.basis a):=by simp [prep,writeBit]
  have rg (rs:List Wire) (ha:a∉rs) (ht:t∉rs):regValue rs (prep a b t s).basis=regValue rs s.basis:=
    regValue_congr _ _ _ (fun q h=>outside (a:=a) (b:=b) (t:=t) s q (fun e=>ha (e ▸ h)) (fun e=>ht (e ▸ h)))
  have vv:(regValue ys (prep a b t s).basis+((prep a b t s).basis t).toNat)%2^ys.length=
      copyValue (some long) (prep a b t s).basis (regValue xs (prep a b t s).basis):=by
    rw [rg ys noA.2.1 noT.2.1,tt,rg xs noA.1 noT.1]
    change _=if (prep a b t s).basis long then _ else _
    rw [outside s long al.symm tl.symm]
    exact value
  apply muWrapBack a b t _ _ s m tape (by simp [ab,at0,bt]) fresh
  · intro ms
    obtain ⟨_,stay,_⟩:=Companion.clearM xs ys cs long t L (prep a b t s) ms cv vv
    rw [stay t noT.2.1,stay b noB,stay a noA.2.1]
    simp [prep,writeBit,at0,ab.symm,bt]
  · intro x y
    have mid:=HighBankUnit.add_correct ys cs t L.ripple L.carries (prep a b t s) x cv
    have av:regValue xs (run (HighBankUnit.add ys cs t) x (prep a b t s)).basis=regValue xs (prep a b t s).basis:=
      regValue_congr _ _ _ (fun q hq=>mid.2.1 q (fun hm=>(List.nodup_append.mp L.copy).2.2 q hq q hm rfl))
    have hl:(run (HighBankUnit.add ys cs t) x (prep a b t s)).basis long=(prep a b t s).basis long:=mid.2.1 long L.flag
    have e:copyValue (some long) (prep a b t s).basis (regValue xs (prep a b t s).basis)=
        (if (prep a b t s).basis long then regValue xs (prep a b t s).basis else 0):=rfl
    have val:regValue ys (run (HighBankUnit.add ys cs t) x (prep a b t s)).basis=
        (if (run (HighBankUnit.add ys cs t) x (prep a b t s)).basis long then
          regValue xs (run (HighBankUnit.add ys cs t) x (prep a b t s)).basis else 0):=by
      rw [mid.2.2,vv,e,av,hl]
    simp only [Companion.eraseM,restore,run_append,run_take]
    rw [Companion.popRegister_undo long xs ys _ _ _ L.limbs L.copy L.flag val]
    exact PortalUnitInverse.undo ys cs t L.carries L.ripple _ _ _ cv

end ECDSAAdd.Entrant.StairPacket.PortalBorrow
end

section
namespace ECDSAAdd.Entrant.StairPacket.Partial
open Arithmetic GateMirror Challenge
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

/-- `pairG` with the closing Toffoli as `.pop`. -/
def pairGM (low : Bool) (a s t : Wire) : List Gate :=
  if low then [.cx t s, .pop a s t] else [.cx s t, .cx t s, .pop a t s]
/-- `wordG` over `.pop` pairs. -/
def wordGM (a : Wire) : List HighBankJoin.Column → List Gate
  | [] => []
  | r::rs => toggleG a r.hot ++ (pairGM r.low a r.shadow r.tube ++ (wordGM a rs ++ toggleG a r.hot))

theorem counts_wordGM (a : Wire) : ∀ rs : List HighBankJoin.Column,
    Counts (wordGM a rs) 0 0 rs.length (3*rs.length + 2*rs.countP (fun r => r.hot.isSome) - rs.countP (fun r => r.low))
  | [] => Counts.nil
  | r::rs => by
    have ih := counts_wordGM a rs
    have hp : Counts (pairGM r.low a r.shadow r.tube) 0 0 1 (if r.low then 2 else 3) := by
      cases r.low <;> exact ⟨rfl, rfl, rfl, rfl⟩
    have ht : Counts (toggleG a r.hot) 0 0 0 (if r.hot.isSome then 1 else 0) := by
      cases r.hot <;> exact ⟨rfl, rfl, rfl, rfl⟩
    have hl := List.countP_le_length (p := fun r : HighBankJoin.Column => r.low) (l := rs)
    exact (ht.app (hp.app (ih.app ht))).congr (by omega) (by (clear * -; omega)) (by simp only [List.length_cons]; omega) (by
      simp only [List.length_cons, List.countP_cons]
      cases r.low <;> cases r.hot.isSome <;> simp <;> omega)

theorem forward_pairGM (low : Bool) (a s t : Wire) :
    GateMirror.forward (pairGM low a s t) = HighBankJoin.pairM low a s t := by
  cases low <;> rfl
theorem forward_wordGM (a : Wire) (rs : List HighBankJoin.Column) :
    GateMirror.forward (wordGM a rs) = HighBankJoin.wordM a rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [wordGM, HighBankJoin.wordM, forward_app, forward_toggleG, forward_pairGM, ih]
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Partial.forward_popsG
theorem allAT_pairGM {A T : Wire → Prop} (low : Bool) (a s t : Wire) (ha : A a) (hs : A s ∧ T s) (ht : A t ∧ T t) :
    AllAT A T (pairGM low a s t) := by
  cases low
  · exact allAT_cons (ok_cx hs.1 ht.2) (allAT_cons (ok_cx ht.1 hs.2) (allAT_cons (ok_pop ha ht.1 hs.2) allAT_nil))
  · exact allAT_cons (ok_cx ht.1 hs.2) (allAT_cons (ok_pop ha hs.1 ht.2) allAT_nil)
theorem allAT_wordGM {A T : Wire → Prop} (a : Wire) (ha : A a ∧ T a) : ∀ rows : List HighBankJoin.Column,
    (∀ r ∈ rows, (∀ w, r.hot = some w → A w) ∧ (A r.shadow ∧ T r.shadow) ∧ (A r.tube ∧ T r.tube)) →
      AllAT A T (wordGM a rows)
  | [], _ => allAT_nil
  | r::rs, h => by
    have h0 := h r (by simp)
    exact allAT_append (allAT_toggleG _ _ ha.2 h0.1) (allAT_append (allAT_pairGM _ _ _ _ ha.1 h0.2.1 h0.2.2)
      (allAT_append (allAT_wordGM a ha rs (fun x hx => h x (List.mem_cons_of_mem _ hx))) (allAT_toggleG _ _ ha.2 h0.1)))
theorem allW_wordGM {P : Wire → Prop} (a : Wire) (ha : P a) (rows : List HighBankJoin.Column)
    (h : ∀ r ∈ rows, (∀ w, r.hot = some w → P w) ∧ P r.shadow ∧ P r.tube) : AllW P (wordGM a rows) :=
  allW_of_allAT (allAT_wordGM a ⟨ha, ha⟩ rows (fun r hr => ⟨(h r hr).1, ⟨(h r hr).2.1, (h r hr).2.1⟩, ⟨(h r hr).2.2, (h r hr).2.2⟩⟩))
theorem noMake_pairGM (low : Bool) (a s t : Wire) : NoMake (pairGM low a s t) := by
  intro g hg; cases low <;> simp only [pairGM, List.mem_cons, List.not_mem_nil, or_false, Bool.false_eq_true, if_false, if_true] at hg <;>
    rcases hg with rfl|rfl|rfl <;> rfl
theorem noMake_wordGM (a : Wire) : ∀ rows : List HighBankJoin.Column, NoMake (wordGM a rows)
  | [] => noMake_nil
  | _::rs => noMake_append (noMake_toggleG _ _) (noMake_append (noMake_pairGM _ _ _ _)
      (noMake_append (noMake_wordGM a rs) (noMake_toggleG _ _)))
theorem proper_pairGM (low : Bool) {a s t : Wire} (has : a ≠ s) (hat : a ≠ t) (hst : s ≠ t) :
    Proper (pairGM low a s t) := by
  cases low
  · exact proper_cons (pr_cx hst) (proper_cons (pr_cx (Ne.symm hst)) (proper_cons (pr_pop has (Ne.symm hst)) proper_nil))
  · exact proper_cons (pr_cx (Ne.symm hst)) (proper_cons (pr_pop hat hst) proper_nil)
theorem proper_wordGM (a : Wire) : ∀ rows : List HighBankJoin.Column,
    (∀ r ∈ rows, (∀ w, r.hot = some w → w ≠ a) ∧ a ≠ r.shadow ∧ a ≠ r.tube ∧ r.shadow ≠ r.tube) →
      Proper (wordGM a rows)
  | [], _ => proper_nil
  | r::rs, h => by
    have h0 := h r (by simp)
    exact proper_append (proper_toggleG _ _ h0.1) (proper_append (proper_pairGM _ h0.2.1 h0.2.2.1 h0.2.2.2)
      (proper_append (proper_wordGM a rs (fun x hx => h x (List.mem_cons_of_mem _ hx))) (proper_toggleG _ _ h0.1)))

/-- A run of `.make` gates on distinct targets inside the zero zone: the zone loses exactly those targets
(the low store's copy-in, `Shadow7.lowRest`). -/
theorem safe_makes (c : Wire) (f g : Nat → Wire) : ∀ (xs : List Nat) (Z : Wire → Prop),
    (xs.map g).Nodup → (∀ i ∈ xs, Z (g i)) →
    Safe (xs.map (fun i => Gate.make c (f i) (g i))) Z (fun q => q ∉ xs.map g ∧ Z q)
  | [], Z, _, _ => safe_mono safe_nil (fun _ h => h) (fun _ h => h.2)
  | x :: xs, Z, nd, hz => by
    have nd' : g x ∉ xs.map g ∧ (xs.map g).Nodup := List.nodup_cons.mp nd
    have hx : Z (g x) := hz x (by simp)
    have step : Safe [Gate.make c (f x) (g x)] Z (fun q => q ≠ g x ∧ Z q) := safe_make hx
    have rest := safe_makes c f g xs (fun q => q ≠ g x ∧ Z q) nd'.2
      (fun i hi => ⟨fun e => nd'.1 (by rw [← e]; exact List.mem_map.mpr ⟨i, hi, rfl⟩), hz i (List.mem_cons_of_mem x hi)⟩)
    show Safe ([Gate.make c (f x) (g x)] ++ xs.map (fun i => Gate.make c (f i) (g i))) Z
      (fun q => q ∉ (x :: xs).map g ∧ Z q)
    exact safe_mono (safe_append step rest) (fun _ h => h)
      (fun q hq => ⟨fun h => hq.1 (List.mem_cons_of_mem _ h), fun e => hq.1 (List.mem_cons.mpr (Or.inl e)), hq.2⟩)

end ECDSAAdd.Entrant.StairPacket.Partial
end

-- Replay rebalance: Window lines 12..17559 moved here verbatim.
section
-- ==== part Window ====
-- Window = PrizeLeave225Join2ee362a ++ PrizeTail46901f669 ++ PrizeTail227303371 ++ PrizeTail10d9efffc.a
-- ==== begin PrizeLeave225Join2ee362a ====
section

section

namespace ECDSAAdd.Entrant.StairPacket.Leave225Join
open HighBankJoin Partial
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000

end ECDSAAdd.Entrant.StairPacket.Leave225Join

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave240Join
open HighBankJoin Partial
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000

end ECDSAAdd.Entrant.StairPacket.Leave240Join

end

section

namespace ECDSAAdd.Entrant.StairPacket.EnterLimb

def guardWord (m h w : Nat) (far long : Bool) :=
  let a:=h%8
  let na:=if far then 2 else a
  (((((m%8+w)%8) ^^^ (if long then a else 0) ^^^ (if long then na else 0))+8-w)%8)

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterLimb.limbs
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterLimb.unchanged
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterLimb.guardWord17
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterLimb.limbs17
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterLimb.unchanged17
end ECDSAAdd.Entrant.StairPacket.EnterLimb

end


section

namespace ECDSAAdd.Entrant.StairPacket.Leave225Shift
open Partial HighBankLookup
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

end ECDSAAdd.Entrant.StairPacket.Leave225Shift

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave240Shift
open Partial HighBankLookup
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

end ECDSAAdd.Entrant.StairPacket.Leave240Shift

end

section

namespace ECDSAAdd.Entrant.StairPacket.PortalValues
open Arithmetic

def wordPos (L:SkywalkIntegerLayout) (g:Bool) := if g then L.b else L.a
def wordSigned (L:SkywalkIntegerLayout) (g:Bool) := if g then L.a else L.b
def negative (sg:Bool) (u:Nat) := sg && decide (0<u)

theorem mathematical (L:SkywalkIntegerLayout) (g sg:Bool) (u v:Nat) (s:BasisState)
    (h:SkywalkIntegerInput L (SkywalkRails.encode g sg u v).a (SkywalkRails.encode g sg u v).b g s) :
    let e:=negative sg u
    s L.previous=g ∧ (s L.aSign ^^ s L.bSign)=e ∧
    regValue (wordPos L g) s=u+v ∧
    regValue (wordSigned L g) (fun q=>s q ^^ e)=u-e.toNat := by
  obtain ⟨a,b,g0,_⟩:=h
  have orient (lo:List Wire) (sign:Wire) (signed:signedRegValue (lo++[sign]) s=SkywalkRails.signed sg u) :
      s sign=negative sg u ∧ regValue (lo++[sign]) (fun q=>s q ^^ negative sg u)=u-(negative sg u).toNat := by
    have h:=full lo sign s _ signed
    have n:SkywalkRails.neg (SkywalkRails.signed sg u)=negative sg u := by
      cases sg <;> simp [SkywalkRails.neg,SkywalkRails.signed,negative]
    have r:s sign=negative sg u:=h.1.trans n
    rw [r] at h
    have mag:(SkywalkRails.signed sg u).natAbs=u:=by cases sg <;> simp [SkywalkRails.signed]
    exact ⟨r,by simpa only [mag] using h.2⟩
  cases g with
  | false =>
    change signedRegValue ((L.a0::L.aMid)++[L.aSign]) s=(u:Int)+v at a
    change signedRegValue ((L.b0::L.bMid)++[L.bSign]) s=SkywalkRails.signed sg u at b
    obtain ⟨p0,pv⟩:=positive _ _ s (u+v) (by simpa only [Nat.cast_add] using a)
    obtain ⟨s0,sv⟩:=orient _ _ b
    exact ⟨g0,by rw [p0,s0,Bool.false_xor],pv,sv⟩
  | true =>
    change signedRegValue ((L.a0::L.aMid)++[L.aSign]) s=SkywalkRails.signed sg u at a
    change signedRegValue ((L.b0::L.bMid)++[L.bSign]) s=(u:Int)+v at b
    obtain ⟨p0,pv⟩:=positive _ _ s (u+v) (by simpa only [Nat.cast_add] using b)
    obtain ⟨s0,sv⟩:=orient _ _ a
    exact ⟨g0,by rw [s0,p0,Bool.xor_false],pv,sv⟩


end ECDSAAdd.Entrant.StairPacket.PortalValues

end












section

namespace ECDSAAdd.Entrant.StairPacket.PortalValues
open Arithmetic

theorem listMap (p:List α) (f g:α→Wire) (s u:BasisState) (same:∀x∈p,s (f x)=u (g x)) :
    regValue (p.map f) s=regValue (p.map g) u := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    change (if s (f x) then 1 else 0)+2*regValue (p.map f) s=(if u (g x) then 1 else 0)+2*regValue (p.map g) u
    rw [same _ (by simp),ih (fun q h=>same q (List.mem_cons_of_mem _ h))]

theorem scan_values (a b g n:Wire) (ps:List (Wire×Wire)) (loc:RailPair.ScanGeometry a b g n ps)
    (s:State) (m:List Bool) (fresh:s.basis n=false) :
    let t:=run (RailPair.scan a b g n ps) m s
    let e:=s.basis a ^^ s.basis b
    let l:=ps.map Prod.fst; let r:=ps.map Prod.snd
    regValue l t.basis=(if s.basis g then regValue r s.basis else regValue l s.basis) ∧
    regValue r t.basis=(if s.basis g then regValue l (fun q=>s.basis q ^^ e) else regValue r (fun q=>s.basis q ^^ e)) := by
  dsimp only
  have act:=RailPair.scan_run _ _ _ _ _ loc s m fresh
  cases eq:s.basis g <;> simp only [eq,ite_true,Bool.false_eq_true,ite_false] at *
  · exact ⟨listMap ps _ _ _ _ (fun x h=>by simpa [eq] using (act.2.2.2 x h).1),
      listMap ps _ _ _ _ (fun x h=>by simpa [eq] using (act.2.2.2 x h).2)⟩
  · exact ⟨listMap ps _ _ _ _ (fun x h=>by simpa [eq] using (act.2.2.2 x h).1),
      listMap ps _ _ _ _ (fun x h=>by simpa [eq] using (act.2.2.2 x h).2)⟩

theorem unroute (f:Wire→Wire) (rs:List Wire) (s:BasisState) :
    regValue (rs.map f) s=regValue rs (fun q=>s (f q)) := by
  simpa using listMap rs f id s (fun q=>s (f q)) (fun _ _=>rfl)

theorem upper (a b c:Wire) (rest:List Wire) (s:BasisState) (U W:Nat)
    (eq:regValue (a::b::c::rest) s=W/U) :
    regValue rest s=W/(8*U) := by
  have z:=shiftedValue (a::b::c::rest) 3 (by simp) s
  rw [eq,Nat.div_div_eq_div_mul,Nat.mul_comm U] at z
  exact z

end ECDSAAdd.Entrant.StairPacket.PortalValues

end

section

namespace ECDSAAdd.Entrant.StairPacket.Shadow
open SkywalkNat

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Shadow.reduced_values
end ECDSAAdd.Entrant.StairPacket.Shadow

end


section

namespace ECDSAAdd.Entrant.StairPacket.Leave225Control
open Partial HighBankControl Leave225Shift
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

end ECDSAAdd.Entrant.StairPacket.Leave225Control

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave240Control
open Partial HighBankControl Leave240Shift
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

end ECDSAAdd.Entrant.StairPacket.Leave240Control

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave255Selector
open Partial LeaveSelector HighBankFirstHit Leave255Hit
set_option maxRecDepth 50000

end ECDSAAdd.Entrant.StairPacket.Leave255Selector

end

section

namespace ECDSAAdd.Entrant.StairPacket.PortalValues
open Arithmetic

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.PortalValues.third
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.PortalValues.wideThird

end ECDSAAdd.Entrant.StairPacket.PortalValues

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave225Barrel
open Partial Leave225Control Leave225Shift HighBankBarrel HighBankControl

set_option maxRecDepth 50000
set_option maxHeartbeats 3000000
end ECDSAAdd.Entrant.StairPacket.Leave225Barrel

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave240Barrel
open Partial Leave240Control Leave240Shift HighBankBarrel HighBankControl

set_option maxRecDepth 50000
set_option maxHeartbeats 3000000
end ECDSAAdd.Entrant.StairPacket.Leave240Barrel

end

section

namespace ECDSAAdd.Entrant.StairPacket.LeaveCompanion225
open Arithmetic PortalAnd
set_option maxRecDepth 50000
set_option maxHeartbeats 4000000
end ECDSAAdd.Entrant.StairPacket.LeaveCompanion225

end

section

namespace ECDSAAdd.Entrant.StairPacket.LeaveCompanion240
open Arithmetic PortalAnd
set_option maxRecDepth 50000
set_option maxHeartbeats 4000000
end ECDSAAdd.Entrant.StairPacket.LeaveCompanion240

end

section

namespace ECDSAAdd.Entrant.StairPacket.LeaveCompanion255
open Arithmetic PortalAnd
set_option maxRecDepth 50000
set_option maxHeartbeats 4000000
end ECDSAAdd.Entrant.StairPacket.LeaveCompanion255

end

section

namespace ECDSAAdd.Entrant.StairPacket.LeaveCompanion
open Arithmetic

theorem mask_open (a b x t:Wire) (s:State) (m:List Bool) (nd:[a,b,x,t].Nodup)
    (hx:s.basis x=false) (ht:s.basis t=false) :
    run [.X x,.CX a x,.CCX b x t] m s =
      ⟨s.phase, writeBit (writeBit s.basis x (!s.basis a)) t (s.basis b && !s.basis a)⟩ := by
  obtain ⟨_,ax,_,bx,bt,xt⟩:a≠b ∧ a≠x ∧ a≠t ∧ b≠x ∧ b≠t ∧ x≠t := by simpa [and_assoc] using nd
  apply congrArg (State.mk s.phase)
  funext q
  by_cases qt:q=t <;> by_cases qx:q=x <;> simp_all [writeBit,Function.update]

theorem mask_close (a b x t:Wire) (s:State) (m:List Bool) (nd:[a,b,x,t].Nodup)
    (hx:s.basis x=(!s.basis a)) (ht:s.basis t=(s.basis b && s.basis x)) :
    run [.measureX t [] [.CZ b x],.CX a x,.X x] m s =
      ⟨s.phase, writeBit (writeBit s.basis x false) t false⟩ := by
  obtain ⟨_,ax,at0,_,bt,xt⟩:a≠b ∧ a≠x ∧ a≠t ∧ b≠x ∧ b≠t ∧ x≠t := by simpa [and_assoc] using nd
  change run [.CX a x,.X x] (m.drop 1) (run [.measureX t [] [.CZ b x]] m s)=_
  rw [PortalAnd.measure_and _ _ _ _ _ bt xt ht]
  apply congrArg (State.mk s.phase)
  funext q
  by_cases qt:q=t <;> by_cases qx:q=x <;> simp_all [writeBit,Function.update]

theorem any_positive (qs : List Wire) (s : BasisState) :
    qs.any s = decide (0 < regValue qs s) := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.any_cons, ih, regValue]
    cases h : s q <;> simp [h]

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveCompanion.high_three
end ECDSAAdd.Entrant.StairPacket.LeaveCompanion

end

section

namespace ECDSAAdd.Entrant.StairPacket.PortalValues
open Arithmetic MappedCompressed

structure Source (L:SkywalkIntegerLayout) (f:Wire→Wire) (k a b g:Nat) (pairs:List (Wire×Wire)) : Prop where
  left : (pairs.map Prod.fst).map f=L.a.drop k
  right : (pairs.map Prod.snd).map f=L.b.drop k
  aTop : f a=L.aSign
  bTop : f b=L.bSign
  previous : f g=L.previous
  aLength : k≤L.a.length
  bLength : k≤L.b.length

theorem scan_input (L:SkywalkIntegerLayout) (f:Wire→Wire) (k a b g n:Nat) (pairs:List (Wire×Wire))
    (src:Source L f k a b g pairs) (valid:RailPair.ScanGeometry a b g n pairs)
    (raw:State) (m:List Bool) (u v:Nat) (route sg:Bool)
    (input:SkywalkIntegerInput L (SkywalkRails.encode route sg u v).a (SkywalkRails.encode route sg u v).b route raw.basis)
    (clean:(pullState f raw).basis n=false) :
    let t:=run (RailPair.scan a b g n pairs) m (pullState f raw)
    let e:=negative sg u
    t.basis n=e ∧ t.basis g=route ∧ regValue (pairs.map Prod.fst) t.basis=(u+v)/2^k ∧
    regValue (pairs.map Prod.snd) t.basis=(u-e.toNat)/2^k := by
  let st:=pullState f raw
  have math:=mathematical L route sg u v raw.basis input
  have gg:st.basis g=route:=(congrArg raw.basis src.previous).trans math.1
  have ss:(st.basis a ^^ st.basis b)=negative sg u:=by
    change (raw.basis (f a) ^^ raw.basis (f b))=_
    rw [src.aTop,src.bTop];exact math.2.1
  have out:=RailPair.scan_run _ _ _ _ _ valid st m clean
  have values:=scan_values _ _ _ _ _ valid st m clean
  have nv:=List.nodup_cons.mp valid.unique
  have outside:g∉RailPair.sites pairs:=(List.nodup_cons.mp nv.2).1
  have gn:g≠n:=fun eq=>nv.1 (List.mem_cons.mpr (Or.inl eq.symm))
  have lift (rs:List Wire) (b:BasisState):regValue rs (fun q=>b (f q))=regValue (rs.map f) b:=(unroute f rs b).symm
  have L0:regValue (pairs.map Prod.fst) st.basis=regValue L.a raw.basis/2^k:=by
    rw [show st.basis=fun q=>raw.basis (f q) by rfl,lift,src.left,shiftedValue _ _ src.aLength]
  have R0:regValue (pairs.map Prod.snd) st.basis=regValue L.b raw.basis/2^k:=by
    rw [show st.basis=fun q=>raw.basis (f q) by rfl,lift,src.right,shiftedValue _ _ src.bLength]
  let e:=negative sg u
  have L1:regValue (pairs.map Prod.fst) (fun q=>st.basis q ^^ e)=regValue L.a (fun q=>raw.basis q ^^ e)/2^k:=by
    rw [show (fun q=>st.basis q ^^ e)=(fun q=>(fun t=>raw.basis t ^^ e) (f q)) by rfl,lift (pairs.map Prod.fst) (fun t=>raw.basis t ^^ e),src.left,shiftedValue _ _ src.aLength]
  have R1:regValue (pairs.map Prod.snd) (fun q=>st.basis q ^^ e)=regValue L.b (fun q=>raw.basis q ^^ e)/2^k:=by
    rw [show (fun q=>st.basis q ^^ e)=(fun q=>(fun t=>raw.basis t ^^ e) (f q)) by rfl,lift (pairs.map Prod.snd) (fun t=>raw.basis t ^^ e),src.right,shiftedValue _ _ src.bLength]
  refine ⟨out.2.1.trans ss,(out.2.2.1 g gn outside).trans gg,?_⟩
  obtain ⟨pos,mag⟩:=math.2.2
  dsimp only at values
  rw [gg,ss] at values
  cases route <;> simp only [wordPos,wordSigned,ite_true,Bool.false_eq_true,ite_false] at pos mag values
  · exact ⟨values.1.trans (L0.trans (congrArg (· /2^k) pos)),values.2.trans (R1.trans (congrArg (· /2^k) mag))⟩
  · exact ⟨values.1.trans (R0.trans (congrArg (· /2^k) pos)),values.2.trans (L1.trans (congrArg (· /2^k) mag))⟩

theorem real_input (d:Bool) (x p i:Nat) (hp0:0<p) (hx0:0<x) (hpo:p%2=1) (hp:p<2^256)
    (hq:p+2^32≤2^256) (hx:x<p) (hc:x.Coprime p) (hi:i<512) (s:State)
    (stage:Rolling1588.Integer.Stage base d x p i s.basis) :
    let z:=SkywalkNat.step^[i] (SkywalkNat.init x p)
    ∃ g sg:Bool, SkywalkIntegerInput (W.compactSkywalkTickLayout base i)
      (SkywalkRails.encode g sg z.u z.v).a (SkywalkRails.encode g sg z.u z.v).b g s.basis := by
  obtain ⟨g,sg,eq⟩:=SkywalkTrace.iter_encoded i false false (SkywalkNat.init x p) hp0 hpo
  have source:=original_input d x p i hp0 hx0 hpo hp hq hx hc hi s stage
  change SkywalkIntegerInput _ (SkywalkTrace.next^[i] (SkywalkRails.encode false false x p)).a
    (SkywalkTrace.next^[i] (SkywalkRails.encode false false x p)).b
    (SkywalkTrace.next^[i] (SkywalkRails.encode false false x p)).g _ at source
  change SkywalkTrace.next^[i] (SkywalkRails.encode false false x p)=_ at eq
  rw [eq] at source
  refine ⟨g,sg,?_⟩
  cases g <;> exact source



end ECDSAAdd.Entrant.StairPacket.PortalValues

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave225High
open Partial Arithmetic HighBankAdjust HighBankBarrel Leave225Barrel
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

end ECDSAAdd.Entrant.StairPacket.Leave225High

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave225Word
open Partial Leave225Join Leave225Barrel HighBankJoin HighBankReassemble

set_option maxRecDepth 50000
set_option maxHeartbeats 3000000
end ECDSAAdd.Entrant.StairPacket.Leave225Word

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave240High
open Partial Arithmetic HighBankAdjust HighBankBarrel Leave240Barrel
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

end ECDSAAdd.Entrant.StairPacket.Leave240High

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave240Word
open Partial Leave240Join Leave240Barrel HighBankJoin HighBankReassemble

set_option maxRecDepth 50000
set_option maxHeartbeats 3000000
end ECDSAAdd.Entrant.StairPacket.Leave240Word

end

section

open ECDSAAdd.Arithmetic
set_option maxRecDepth 32000
namespace ECDSAAdd.Entrant.StairPacket.LeaveCompanion225
end ECDSAAdd.Entrant.StairPacket.LeaveCompanion225
namespace ECDSAAdd.Entrant.StairPacket.LeaveCompanion240
end ECDSAAdd.Entrant.StairPacket.LeaveCompanion240
namespace ECDSAAdd.Entrant.StairPacket.LeaveCompanion255
end ECDSAAdd.Entrant.StairPacket.LeaveCompanion255

end



section

namespace ECDSAAdd.Entrant.StairPacket.Leave255Selector
open LeaveSelector
end ECDSAAdd.Entrant.StairPacket.Leave255Selector

end


section

namespace ECDSAAdd.Entrant.StairPacket.LeaveCompanion
open Arithmetic

/-- Compression keeps the top test of the unsigned magnitude unless the
    retained part wraps. That case is marked by the next far indicator. -/
theorem retain_flag (half bound mag : Nat) (far : Bool) (width : half ≤ bound)
    (near : far = false → mag < bound) :
    ((decide (half ≤ mag) && far) || decide (half ≤ mag % bound)) =
      decide (half ≤ mag) := by
  cases far with
  | false => simp [Nat.mod_eq_of_lt (near rfl)]
  | true =>
    by_cases h : half ≤ mag
    · simp [h]
    · have l : mag < bound := by (clear * - width h; omega)
      simp [h,Nat.mod_eq_of_lt l]

/-- Converting a post-merge magnitude to a physical lower limb and sign bit
    gives the exact threshold test even when the whole magnitude has wrapped. -/
theorem lower_nonzero (half limb mag : Nat) (hp : 0 < half)  :
    (decide (half ≤ mag % (2*half)) || decide (0 < (mag / (2*half)) % limb)) =
      decide (half ≤ mag % ((2*half)*limb)) := by
  let r := mag % ((2*half)*limb)
  have bottom : r % (2*half)=mag%(2*half) :=
    Nat.mod_mod_of_dvd mag (dvd_mul_right (2*half) limb)
  have top : r / (2*half)=(mag/(2*half))%limb := Nat.mod_mul_right_div_self _ _ _
  rw [←bottom,←top]
  change (_ || _) = decide (half ≤ r)
  by_cases h : r < 2*half
  · simp [Nat.div_eq_of_lt h,Nat.mod_eq_of_lt h]
  · have pos : 0 < r/(2*half) := Nat.div_pos (by (clear * - h; omega)) (by (clear * - hp; omega))
    simp [pos,show half ≤ r by omega]

def upperBorrow (half u v sign : Nat) : Nat :=
  if half ≤ (u-sign)%(2*half) ∧ (u+v)%(2*half)<half then 1 else 0

/-- Before the merge, adding the physical borrow to M cancels the
    enabled copy of A in the pre-merge register, modulo its actual width. -/
theorem upper_clear (half u v sign radix : Nat) (hp : 0<half)
    (se : sign≤1) (su : sign≤u) (small : min u v<half) :
    (((u-sign)/(2*half))%radix+upperBorrow half u v sign)%radix =
    (if half ≤ u-sign then ((u+v)/(2*half))%radix else 0) := by
  have hc := companion_upper half u v sign hp se su small
  dsimp only at hc
  by_cases h : half ≤ u-sign
  · simp only [if_pos h] at hc ⊢
    rw [hc, Nat.mod_add_mod]
    rfl
  · simp only [if_neg h] at hc ⊢
    have lt : u-sign<2*half := by (clear * - h; omega)
    simp [hc,upperBorrow,Nat.mod_eq_of_lt lt,h]

/-- After copying the corrected positive rail, subtraction of the same single
    borrow reconstructs precisely the retained magnitude, including wrap. -/
theorem upper_restore (half u v sign radix : Nat) (hp : 0<half)
    (se : sign≤1) (su : sign≤u) (small : min u v<half) (rp : 0<radix) :
    ((if half≤u-sign then ((u+v)/(2*half))%radix else 0)+radix-
        upperBorrow half u v sign)%radix = ((u-sign)/(2*half))%radix := by
  rw [←upper_clear half u v sign radix hp se su small]
  let y := ((u-sign)/(2*half))%radix
  let b := upperBorrow half u v sign
  have by1 : b≤1 := by dsimp [b,upperBorrow]; split <;> omega
  have yl : y<radix := Nat.mod_lt _ rp
  change ((y+b)%radix+radix-b)%radix=y
  rw [show (y+b)%radix+radix-b=(y+b)%radix+(radix-b) by (clear * - rp by1 yl; omega),
    Nat.mod_add_mod,show y+b+(radix-b)=y+radix by (clear * - by1 yl; omega),Nat.add_mod_right,
    Nat.mod_eq_of_lt yl]

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveCompanion.near_bound
end ECDSAAdd.Entrant.StairPacket.LeaveCompanion

end

section

namespace ECDSAAdd.Entrant.StairPacket
open Arithmetic MappedCompressed
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.select
end ECDSAAdd.Entrant.StairPacket

end


section

open ECDSAAdd.Arithmetic
set_option maxRecDepth 32000
namespace ECDSAAdd.Entrant.StairPacket.LeaveCompanion225
end ECDSAAdd.Entrant.StairPacket.LeaveCompanion225
namespace ECDSAAdd.Entrant.StairPacket.LeaveCompanion240
end ECDSAAdd.Entrant.StairPacket.LeaveCompanion240
namespace ECDSAAdd.Entrant.StairPacket.LeaveCompanion255
end ECDSAAdd.Entrant.StairPacket.LeaveCompanion255

end

section

namespace ECDSAAdd.Entrant.StairPacket.Portal225Flag
open Arithmetic MappedCompressed PortalValues
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
end ECDSAAdd.Entrant.StairPacket.Portal225Flag

end

section

namespace ECDSAAdd.Entrant.StairPacket.Portal270Flag
open Arithmetic MappedCompressed PortalValues
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
end ECDSAAdd.Entrant.StairPacket.Portal270Flag

end

section

namespace ECDSAAdd.Entrant.StairPacket.EnterProof
open Arithmetic CodecBitSliceVerify
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 8192
def input : Cols := [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc, 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00, 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000, 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000, 0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000, 0xffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]
def output : Cols := [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0x33333333cccccccc33333333cccccccc33333333cccccccc33333333cccccccc000000000000000000000000000000000000000000000000000000000000000033333333cccccccc33333333cccccccc33333333cccccccc33333333cccccccc0000000000000000000000000000000000000000000000000000000000000000cccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc0000000000000000000000000000000000000000000000000000000000000000cccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc0000000000000000000000000000000000000000000000000000000000000000cccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc, 0xf0f0a5a5f0f0f0f00f0f5a5a0f0f0f0ff0f0a5a5f0f0f0f00f0f5a5a0f0f0f0ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0f05a5af0f0f0f00f0fa5a50f0f0f0ff0f05a5af0f0f0f00f0fa5a50f0f0f0ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, 0xff41be00ff00ff00ff05fa00ff11eeff00be41ff00ff00ff00fa05ff00ee11000000000000000000000000000000000000000000000000000000000000000000ff827d00ff00ff00ffa05f00ff8877ff007d82ff00ff00ff005fa0ff0077880000000000000000000000000000000000000000000000000000000000000000ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff000000000000000000000000000000000000000000000000000000000000000000ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff000000000000000000000000000000000000000000000000000000000000000000ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00, 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000, 0x33333333cccccccc33333333cccccccc33333333cccccccc33333333cccccccc000000000000000000000000000000000000000000000000000000000000000033333333cccccccc33333333cccccccc33333333cccccccc33333333ccccccccffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff000000000000000000000000000000000000000000000000000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff000000000000000000000000000000000000000000000000000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000, 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0f0b4b4f0f0b4b40f0f4b4b0f0f4b4bf0f0b4b4f0f0b4b40f0f4b4b0f0f4b4bffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb4b4f0f0b4b4f0f04b4b0f0f4b4b0f0fb4b4f0f0b4b4f0f04b4b0f0f4b4b0f0fffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000, 0xff40bf00ff01fe00ff04fb00ff45baff00bf40ff00fe01ff00fb04ff00ba45000000000000000000000000000000000000000000000000000000000000000045ba00ff04fb00ff01fe00ff40bf00ffba45ff00fb04ff00fe01ff00bf40ff00ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000, 0xff00be41ff00ff00ff00fa05ff00ee1100ff41be00ff00ff00ff05fa00ff11eeff00bf40ff00fe01ff00fb04ff00ba4500ff40bf00ff01fe00ff04fb00ff45ba00ff827d00ff00ff00ffa05f00ff8877ff007d82ff00ff00ff005fa0ff00778845ba00ff04fb00ff01fe00ff40bf00ffba45ff00fb04ff00fe01ff00bf40ff00ff00ff00ff00ff00ff00ff00ff00ff0000ff00ff00ff00ff00ff00ff00ff00ffff00ff00ff00ff00ff00ff00ff00ff0000ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ffff00ff00ff00ff00ff00ff00ff00ff0000ff00ff00ff00ff00ff00ff00ff00ffff00ff00ff00ff00ff00ff00ff00ff0000ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00000000000000000000000000000000ffffffffffffffffffffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ffffffffffffffffffffffffffffffff00000000000000000000000000000000ff00ff00ff00ff00ff00ff00ff00ff0000ff00ff00ff00ff00ff00ff00ff00ffff00ff00ff00ff00ff00ff00ff00ff0000ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ffff00ff00ff00ff00ff00ff00ff00ff0000ff00ff00ff00ff00ff00ff00ff00ffff00ff00ff00ff00ff00ff00ff00ff00, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000cccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000cccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0xffffffffffffffffffffffffffffffff00000000000000000000000000000000ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ffffffffffffffffffffffffffffffff00000000000000000000000000000000ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ffffffffffffffffffffffffffffffff00000000000000000000000000000000ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.mask
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.forward_checked
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.backward_checked
def forward : Program := [.CX 0 4,
.CCX 8 4 17,
.CX 17 0,
.CX 0 4,
.CX 1 5,
.CCX 8 5 1,
.CX 1 5,
.CX 2 6,
.CCX 8 6 2,
.CX 2 6,
.CX 3 7,
.CCX 8 7 3,
.CX 3 7,
.CX 9 4,
.CX 9 5,
.CX 9 6,
.CX 9 7,
.X 15,
.CX 0 15,
.CCX 4 15 16,
.CCX 5 16 18,
.CCX 6 18 19,
.CX 19 7,
.measureX 19 [] [.CZ 6 18],
.CX 18 6,
.measureX 18 [] [.CZ 5 16],
.CX 16 5,
.CX 1 18,
.CCX 10 18 1,
.CX 1 18,
.CX 2 19,
.CCX 10 19 2,
.CX 2 19,
.CX 3 20,
.CCX 10 20 3,
.CX 3 20,
.CX 10 2,
.CCX 11 18 5,
.CX 10 19,
.CCX 11 19 6,
.CX 10 19,
.CCX 11 20 7,
.X 5,
.X 6,
.X 7,
.CCX 5 16 21,
.CCX 6 21 22,
.CX 22 7,
.measureX 22 [] [.CZ 6 21],
.CX 21 6,
.measureX 21 [] [.CZ 5 16],
.CX 16 5,
.X 5,
.X 6,
.X 7,
.measureX 16 [] [.CZ 4 15],
.CX 0 15,
.X 15,
.CX 9 4,
.CX 9 5,
.CX 9 6,
.CX 9 7,
.CX 0 4,
.CX 17 0,
.measureX 17 [] [.CZ 8 4],
.CX 0 4,
.CX 1 5,
.CCX 8 5 1,
.CX 1 5,
.CX 2 6,
.CCX 8 6 2,
.CX 2 6,
.CX 3 7,
.CCX 8 7 3,
.CX 3 7,
.CX 3 9,
.CX 7 9,
.CX 18 12,
.CX 12 18,
.CX 18 12,
.CX 19 13,
.CX 13 19,
.CX 19 13,
.CX 20 14,
.CX 14 20,
.CX 20 14]
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.forward_checked

def backward : Program := [.CX 20 14,
.CX 14 20,
.CX 20 14,
.CX 19 13,
.CX 13 19,
.CX 19 13,
.CX 18 12,
.CX 12 18,
.CX 18 12,
.CX 7 9,
.CX 3 9,
.CX 3 7,
.CCX 8 7 3,
.CX 3 7,
.CX 2 6,
.CCX 8 6 2,
.CX 2 6,
.CX 1 5,
.CCX 8 5 1,
.CX 1 5,
.CX 0 4,
.CCX 8 4 17,
.CX 17 0,
.CX 0 4,
.CX 9 7,
.CX 9 6,
.CX 9 5,
.CX 9 4,
.X 15,
.CX 0 15,
.CCX 4 15 16,
.X 7,
.X 6,
.X 5,
.CX 16 5,
.CCX 5 16 21,
.CX 21 6,
.CCX 6 21 22,
.CX 22 7,
.measureX 22 [] [.CZ 6 21],
.measureX 21 [] [.CZ 5 16],
.X 7,
.X 6,
.X 5,
.CCX 11 20 7,
.CX 10 19,
.CCX 11 19 6,
.CX 10 19,
.CCX 11 18 5,
.CX 10 2,
.CX 3 20,
.CCX 10 20 3,
.CX 3 20,
.CX 2 19,
.CCX 10 19 2,
.CX 2 19,
.CX 1 18,
.CCX 10 18 1,
.CX 1 18,
.CX 16 5,
.CCX 5 16 18,
.CX 18 6,
.CCX 6 18 19,
.CX 19 7,
.measureX 19 [] [.CZ 6 18],
.measureX 18 [] [.CZ 5 16],
.measureX 16 [] [.CZ 4 15],
.CX 0 15,
.X 15,
.CX 9 7,
.CX 9 6,
.CX 9 5,
.CX 9 4,
.CX 3 7,
.CCX 8 7 3,
.CX 3 7,
.CX 2 6,
.CCX 8 6 2,
.CX 2 6,
.CX 1 5,
.CCX 8 5 1,
.CX 1 5,
.CX 0 4,
.CX 17 0,
.measureX 17 [] [.CZ 8 4],
.CX 0 4]
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.backward_checked

def result (r : Nat) : Nat :=
  let ra:=r%16; let rb:=r/16%16; let g:=r.testBit 8; let neg:=r.testBit 9
  let f:=r.testBit 10; let u:=r.testBit 11
  let a:=if g then rb else ra; let m:=(if g then ra else rb) ^^^ (if neg then 15 else 0)
  let w:=if u && m.testBit 0 && !a.testBit 0 then 1 else 0
  let h:=a/2; let sh:=if f then 2 else h
  let sm:=((((m/2+w)%8) ^^^ (if u then h else 0) ^^^ (if u then sh else 0))+8-w)%8
  let x:=2*sh+a%2; let y:=(2*sm+m%2) ^^^ (if neg then 15 else 0)
  let l:=if g then y else x; let b:=if g then x else y
  l+16*b+256*g.toNat+512*(neg ^^ l.testBit 3 ^^ b.testBit 3).toNat+
    1024*f.toNat+2048*u.toNat+4096*f.toNat*h
def width : Nat := 23
end ECDSAAdd.Entrant.StairPacket.EnterProof

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave255Selector
open Arithmetic RecordedQuantum LeaveSelector HighBankFirstHit Leave255Hit Partial
set_option maxRecDepth 50000
set_option maxHeartbeats 1500000

end ECDSAAdd.Entrant.StairPacket.Leave255Selector

end

section

namespace ECDSAAdd.Entrant.StairPacket.Portal225Flag
open Arithmetic MappedCompressed PortalValues
set_option maxRecDepth 22000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 1024

end ECDSAAdd.Entrant.StairPacket.Portal225Flag

end

section

namespace ECDSAAdd.Entrant.StairPacket.Portal270Flag
open Arithmetic MappedCompressed PortalValues
set_option maxRecDepth 22000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 1024

end ECDSAAdd.Entrant.StairPacket.Portal270Flag

end

section

namespace ECDSAAdd.Entrant.StairPacket.EnterProof
open Arithmetic CodecBitSliceVerify
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 8192
end ECDSAAdd.Entrant.StairPacket.EnterProof

end

section

namespace ECDSAAdd.Entrant.StairPacket.EnterJ
open Arithmetic MappedCompressed Partial
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

/-! Generic enter piece of block `j` (par-c2, job C2 of PARAMETRIC.md). Tick `s = start j`, `h = sbP s`.
Every per-block number of dadon's `Enter{s}` / `EnterProof.ports{s}` is a function of `j` here; the
programs are par-b's `enterP j = forward (enterOps (start j))`. `EnterJ.ports 12 = EnterProof.ports255`. -/

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterJ.gate
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterJ.flagN
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterJ.flagF
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterJ.flagU
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterJ.lowerPairs
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterJ.upperPairs
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterJ.pending
def safe (j : Fin 26) (q : Wire) : Prop :=
  (q<start j+16 ∨ start j+sbP (start j)+31≤q) ∧ (q<786 ∨ sbP (start j)+801≤q)
instance (j : Fin 26) (q : Wire) : Decidable (safe j q) := by unfold safe; infer_instance
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterJ.pull
end ECDSAAdd.Entrant.StairPacket.EnterJ

end

section

namespace ECDSAAdd.Entrant.StairPacket.EnterProof
open Arithmetic CodecBitSliceVerify

def Formula (r : Nat) : Prop :=
  ∀ q:Fin width,(get input q).testBit r=r.testBit q ∧ (get output q).testBit r=(result r).testBit q
instance (r:Nat) : Decidable (Formula r) := inferInstanceAs (Decidable (∀_:Fin width,_))

def Interval (lo n : Nat) : Prop := ∀ j : Fin n, Formula (lo+j)
instance (lo n:Nat) : Decidable (Interval lo n) := inferInstanceAs (Decidable (∀_:Fin n,_))

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.combine
end ECDSAAdd.Entrant.StairPacket.EnterProof

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave255Selector
open Arithmetic RecordedQuantum LeaveSelector Leave255Hit
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000
end ECDSAAdd.Entrant.StairPacket.Leave255Selector

end

section

namespace ECDSAAdd.Entrant.StairPacket.Portal225Flag
open Arithmetic MappedCompressed PortalValues RailPair
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
end ECDSAAdd.Entrant.StairPacket.Portal225Flag

end

section

namespace ECDSAAdd.Entrant.StairPacket.Portal270Flag
open Arithmetic MappedCompressed PortalValues RailPair
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
def hiPairs := bulkA.zip bulkB
end ECDSAAdd.Entrant.StairPacket.Portal270Flag

end

section

namespace ECDSAAdd.Entrant.StairPacket.EnterProof
set_option maxRecDepth 8192
set_option maxHeartbeats 20000000
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part0_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part16_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part32_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part48_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part64_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part80_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part96_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part112_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part128_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part144_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part160_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part176_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part192_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part208_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part224_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part240_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part0_256
end ECDSAAdd.Entrant.StairPacket.EnterProof

end

section

namespace ECDSAAdd.Entrant.StairPacket.EnterProof
set_option maxRecDepth 8192
set_option maxHeartbeats 20000000
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part256_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part272_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part288_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part304_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part320_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part336_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part352_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part368_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part384_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part400_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part416_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part432_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part448_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part464_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part480_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part496_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part256_256
end ECDSAAdd.Entrant.StairPacket.EnterProof

end

section

namespace ECDSAAdd.Entrant.StairPacket.EnterProof
set_option maxRecDepth 8192
set_option maxHeartbeats 20000000
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part2560_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part2576_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part2592_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part2608_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part2624_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part2640_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part2656_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part2672_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part2688_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part2704_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part2720_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part2736_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part2752_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part2768_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part2784_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part2800_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part2560_256
end ECDSAAdd.Entrant.StairPacket.EnterProof

end

section

namespace ECDSAAdd.Entrant.StairPacket.EnterProof
set_option maxRecDepth 8192
set_option maxHeartbeats 20000000
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part2816_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part2832_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part2848_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part2864_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part2880_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part2896_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part2912_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part2928_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part2944_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part2960_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part2976_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part2992_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part3008_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part3024_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part3040_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part3056_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part2816_256
end ECDSAAdd.Entrant.StairPacket.EnterProof

end

section

namespace ECDSAAdd.Entrant.StairPacket.EnterProof
set_option maxRecDepth 8192
set_option maxHeartbeats 20000000
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part3072_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part3088_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part3104_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part3120_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part3136_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part3152_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part3168_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part3184_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part3200_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part3216_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part3232_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part3248_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part3264_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part3280_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part3296_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part3312_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part3072_256
end ECDSAAdd.Entrant.StairPacket.EnterProof

end

section

namespace ECDSAAdd.Entrant.StairPacket.EnterProof
set_option maxRecDepth 8192
set_option maxHeartbeats 20000000
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part3328_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part3344_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part3360_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part3376_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part3392_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part3408_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part3424_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part3440_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part3456_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part3472_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part3488_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part3504_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part3520_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part3536_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part3552_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part3568_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part3328_256
end ECDSAAdd.Entrant.StairPacket.EnterProof

end

section

namespace ECDSAAdd.Entrant.StairPacket.EnterProof
set_option maxRecDepth 8192
set_option maxHeartbeats 20000000
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part3584_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part3600_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part3616_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part3632_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part3648_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part3664_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part3680_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part3696_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part3712_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part3728_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part3744_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part3760_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part3776_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part3792_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part3808_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part3824_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part3584_256
end ECDSAAdd.Entrant.StairPacket.EnterProof

end

section

namespace ECDSAAdd.Entrant.StairPacket.EnterProof
set_option maxRecDepth 8192
set_option maxHeartbeats 20000000
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part3840_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part3856_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part3872_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part3888_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part3904_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part3920_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part3936_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part3952_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part3968_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part3984_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part4000_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part4016_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part4032_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part4048_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part4064_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part4080_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part3840_256
end ECDSAAdd.Entrant.StairPacket.EnterProof

end

section

namespace ECDSAAdd.Entrant.StairPacket.EnterProof
set_option maxRecDepth 8192
set_option maxHeartbeats 20000000
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part512_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part528_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part544_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part560_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part576_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part592_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part608_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part624_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part640_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part656_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part672_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part688_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part704_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part720_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part736_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part752_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part512_256
end ECDSAAdd.Entrant.StairPacket.EnterProof

end

section

namespace ECDSAAdd.Entrant.StairPacket.EnterProof
set_option maxRecDepth 8192
set_option maxHeartbeats 20000000
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part768_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part784_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part800_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part816_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part832_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part848_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part864_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part880_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part896_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part912_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part928_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part944_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part960_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part976_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part992_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part1008_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part768_256
end ECDSAAdd.Entrant.StairPacket.EnterProof

end

section

namespace ECDSAAdd.Entrant.StairPacket.EnterProof
set_option maxRecDepth 8192
set_option maxHeartbeats 20000000
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part1024_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part1040_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part1056_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part1072_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part1088_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part1104_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part1120_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part1136_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part1152_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part1168_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part1184_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part1200_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part1216_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part1232_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part1248_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part1264_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part1024_256
end ECDSAAdd.Entrant.StairPacket.EnterProof

end

section

namespace ECDSAAdd.Entrant.StairPacket.EnterProof
set_option maxRecDepth 8192
set_option maxHeartbeats 20000000
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part1280_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part1296_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part1312_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part1328_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part1344_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part1360_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part1376_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part1392_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part1408_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part1424_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part1440_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part1456_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part1472_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part1488_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part1504_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part1520_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part1280_256
end ECDSAAdd.Entrant.StairPacket.EnterProof

end

section

namespace ECDSAAdd.Entrant.StairPacket.EnterProof
set_option maxRecDepth 8192
set_option maxHeartbeats 20000000
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part1536_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part1552_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part1568_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part1584_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part1600_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part1616_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part1632_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part1648_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part1664_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part1680_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part1696_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part1712_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part1728_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part1744_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part1760_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part1776_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part1536_256
end ECDSAAdd.Entrant.StairPacket.EnterProof

end

section

namespace ECDSAAdd.Entrant.StairPacket.EnterProof
set_option maxRecDepth 8192
set_option maxHeartbeats 20000000
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part1792_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part1808_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part1824_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part1840_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part1856_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part1872_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part1888_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part1904_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part1920_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part1936_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part1952_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part1968_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part1984_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part2000_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part2016_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part2032_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part1792_256
end ECDSAAdd.Entrant.StairPacket.EnterProof

end

section

namespace ECDSAAdd.Entrant.StairPacket.EnterProof
set_option maxRecDepth 8192
set_option maxHeartbeats 20000000
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part2048_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part2064_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part2080_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part2096_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part2112_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part2128_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part2144_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part2160_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part2176_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part2192_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part2208_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part2224_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part2240_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part2256_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part2272_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part2288_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part2048_256
end ECDSAAdd.Entrant.StairPacket.EnterProof

end

section

namespace ECDSAAdd.Entrant.StairPacket.EnterProof
set_option maxRecDepth 8192
set_option maxHeartbeats 20000000
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part2304_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part2320_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part2336_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part2352_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part2368_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part2384_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part2400_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part2416_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part2432_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part2448_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part2464_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part2480_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part2496_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part2512_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part2528_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part2544_16
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.part2304_256
end ECDSAAdd.Entrant.StairPacket.EnterProof

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave225Selector
open Arithmetic RecordedQuantum HighBankFirstHit LeaveSelector Leave225Hit
set_option maxRecDepth 50000

end ECDSAAdd.Entrant.StairPacket.Leave225Selector

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave240Selector
open Arithmetic RecordedQuantum HighBankFirstHit LeaveSelector Leave240Hit
set_option maxRecDepth 50000

end ECDSAAdd.Entrant.StairPacket.Leave240Selector

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave255Selector
open Arithmetic RecordedQuantum HighBankFirstHit LeaveSelector Leave255Hit
set_option maxRecDepth 50000

end ECDSAAdd.Entrant.StairPacket.Leave255Selector

end


section

namespace ECDSAAdd.Entrant.StairPacket.Portal225Flag
open Arithmetic MappedCompressed PortalValues RailPair
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 1024

end ECDSAAdd.Entrant.StairPacket.Portal225Flag

end

section

namespace ECDSAAdd.Entrant.StairPacket.Portal270Flag
open Arithmetic MappedCompressed PortalValues RailPair
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 1024

end ECDSAAdd.Entrant.StairPacket.Portal270Flag

end

section

namespace ECDSAAdd.Entrant.StairPacket.EnterProof
set_option maxRecDepth 8192
set_option maxHeartbeats 20000000
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.allRows
end ECDSAAdd.Entrant.StairPacket.EnterProof

end

section

namespace ECDSAAdd.Entrant.StairPacket.EnterProof
open Arithmetic CodecBitSliceVerify ArchiveFieldScratch StairArchiveHandoff
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 8192

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.source
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.destination
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.finalValue
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.width_bound
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.lookup
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.apply_guard
end ECDSAAdd.Entrant.StairPacket.EnterProof

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave225Selector
open Arithmetic RecordedQuantum LeaveSelector HighBankFirstHit Leave225Hit
set_option maxRecDepth 50000

end ECDSAAdd.Entrant.StairPacket.Leave225Selector

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave240Selector
open Arithmetic RecordedQuantum LeaveSelector HighBankFirstHit Leave240Hit
set_option maxRecDepth 50000

end ECDSAAdd.Entrant.StairPacket.Leave240Selector

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave255Selector
open Arithmetic RecordedQuantum LeaveSelector HighBankFirstHit Leave255Hit
set_option maxRecDepth 50000

end ECDSAAdd.Entrant.StairPacket.Leave255Selector

end

section

namespace ECDSAAdd.Entrant.StairPacket.EnterProof

def step (inv:Bool) := if inv then backward else forward
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.source
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.destination

/-- A nibble of the signed rail is encoded by the one's complement of its
magnitude whenever the full signed rail is negative. -/
def signedNibble (n:Bool) (m:Nat) := m ^^^ (if n then 15 else 0)

def encodedPair (g neg:Bool) (a m:Nat) := if g then signedNibble neg m+16*a else a+16*signedNibble neg m

def rowOf (a m:Nat) (g neg f u:Bool) :=
  encodedPair g neg a m + 256*g.toNat+512*neg.toNat+1024*f.toNat+2048*u.toNat

def borrow (a m:Nat) (u:Bool) := (u && m.testBit 0 && !a.testBit 0).toNat
def updateA (a:Nat) (f:Bool) := 2*(if f then 2 else a/2)+a%2
def updateM (a m:Nat) (f u:Bool) := 2*EnterLimb.guardWord (m/2) (a/2) (borrow a m u) f u+m%2
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.updateA17
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.updateM17
def expected (a m:Nat) (g neg f u:Bool) :=
  let x:=updateA a f;let y:=updateM a m f u
  let sg:=neg ^^ x.testBit 3 ^^ (signedNibble neg y).testBit 3
  encodedPair g neg x y+256*g.toNat+512*sg.toNat+1024*f.toNat+2048*u.toNat+(if f then 4096*(a/2) else 0)

def RowSpec (x:Nat) : Prop :=
  ∀ y:Fin 16,∀g n f u:Bool,rowOf x y g n f u<4096 ∧ result (rowOf x y g n f u)=expected x y g n f u
instance (x:Nat):Decidable (RowSpec x):=inferInstanceAs (Decidable (∀_:Fin 16,∀ _ _ _ _:Bool,_))

def nibble (W V:Nat):Nat:=(W/V)%16

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.digit

theorem bit (W V:Nat) (pos:0<V): (nibble W V).testBit 0=true ↔ V≤W%(2*V) := by
  rw [←Nat.mod_two_eq_one_iff_testBit_zero,Nat.mul_comm 2 V,Nat.mod_mul]
  have rem:=Nat.mod_lt W pos
  change (W/V%16)%2=1 ↔ _
  by_cases b:W/V%2=1
  · rw [b,Nat.mul_one];omega
  · have z:W/V%2=0:=by omega
    rw [z,Nat.mul_zero];omega

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.frac
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.digit_join
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.borrowed
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.short_digits
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.short_other
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.near_digits
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.short_digits17
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.short_other17
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.near_digits17

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
end ECDSAAdd.Entrant.StairPacket.EnterProof

end




section

namespace ECDSAAdd.Entrant.StairPacket.EnterProof
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.row0
end ECDSAAdd.Entrant.StairPacket.EnterProof

end

section

namespace ECDSAAdd.Entrant.StairPacket.EnterProof
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.row1
end ECDSAAdd.Entrant.StairPacket.EnterProof

end

section

namespace ECDSAAdd.Entrant.StairPacket.EnterProof
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.row10
end ECDSAAdd.Entrant.StairPacket.EnterProof

end

section

namespace ECDSAAdd.Entrant.StairPacket.EnterProof
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.row11
end ECDSAAdd.Entrant.StairPacket.EnterProof

end

section

namespace ECDSAAdd.Entrant.StairPacket.EnterProof
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.row12
end ECDSAAdd.Entrant.StairPacket.EnterProof

end

section

namespace ECDSAAdd.Entrant.StairPacket.EnterProof
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.row13
end ECDSAAdd.Entrant.StairPacket.EnterProof

end

section

namespace ECDSAAdd.Entrant.StairPacket.EnterProof
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.row14
end ECDSAAdd.Entrant.StairPacket.EnterProof

end

section

namespace ECDSAAdd.Entrant.StairPacket.EnterProof
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.row15
end ECDSAAdd.Entrant.StairPacket.EnterProof

end

section

namespace ECDSAAdd.Entrant.StairPacket.EnterProof
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.row2
end ECDSAAdd.Entrant.StairPacket.EnterProof

end

section

namespace ECDSAAdd.Entrant.StairPacket.EnterProof
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.row3
end ECDSAAdd.Entrant.StairPacket.EnterProof

end

section

namespace ECDSAAdd.Entrant.StairPacket.EnterProof
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.row4
end ECDSAAdd.Entrant.StairPacket.EnterProof

end

section

namespace ECDSAAdd.Entrant.StairPacket.EnterProof
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.row5
end ECDSAAdd.Entrant.StairPacket.EnterProof

end

section

namespace ECDSAAdd.Entrant.StairPacket.EnterProof
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.row6
end ECDSAAdd.Entrant.StairPacket.EnterProof

end

section

namespace ECDSAAdd.Entrant.StairPacket.EnterProof
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.row7
end ECDSAAdd.Entrant.StairPacket.EnterProof

end

section

namespace ECDSAAdd.Entrant.StairPacket.EnterProof
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.row8
end ECDSAAdd.Entrant.StairPacket.EnterProof

end

section

namespace ECDSAAdd.Entrant.StairPacket.EnterProof
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.row9
end ECDSAAdd.Entrant.StairPacket.EnterProof

end

section

namespace ECDSAAdd.Entrant.StairPacket.EnterProof


-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.digit

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.frac
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.digit_join
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.borrowed
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.short_digits
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.short_other
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.near_digits
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.short_digits17
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.short_other17
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.near_digits17
end ECDSAAdd.Entrant.StairPacket.EnterProof

end

section

namespace ECDSAAdd.Entrant.StairPacket.EnterProof
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.shape
end ECDSAAdd.Entrant.StairPacket.EnterProof

end

section

namespace ECDSAAdd.Entrant.StairPacket.EnterProof


end ECDSAAdd.Entrant.StairPacket.EnterProof

end

section

namespace ECDSAAdd.Entrant.StairPacket.EnterProof

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.initialRow

end ECDSAAdd.Entrant.StairPacket.EnterProof

end

section

namespace ECDSAAdd.Entrant.StairPacket.Shadow
open EnterProof

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Shadow.actual_residue
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Shadow.actual_residue_limb
end ECDSAAdd.Entrant.StairPacket.Shadow

end

section

namespace ECDSAAdd.Entrant.StairPacket.EnterProof
set_option maxRecDepth 10000

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.rowBefore
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.rowAfter
end ECDSAAdd.Entrant.StairPacket.EnterProof

end

section

namespace ECDSAAdd.Entrant.StairPacket.EnterProof
open Arithmetic

theorem bitAt (r:List Wire) (s:BasisState) (i:Nat) (h:i<r.length):
    s (r.getD i 0)=(regValue r s).testBit i := by
  have v:=regValue_bit r i 0 s h
  rw [Nat.testBit_eq_decide_div_mod_eq]
  cases b:s (r.getD i 0) <;> simp only [b,Bool.toNat_false,Bool.toNat_true] at v ⊢ <;> simp [←v]

theorem takeValue (r:List Wire) (n:Nat) (bound:n≤r.length) (s:BasisState) :
    regValue (r.take n) s=regValue r s%2^n := by
  have h:=regValue_append (r.take n) (r.drop n) s
  rw [List.take_append_drop,List.length_take,Nat.min_eq_left bound] at h
  rw [h,Nat.add_mul_mod_self_left]
  exact (Nat.mod_eq_of_lt (by simpa only [List.length_take,Nat.min_eq_left bound] using regValue_lt (r.take n) s)).symm

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.slice_value
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.nibble_inverse
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.sign_digits

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.read_ports
structure Ports (A B:List Wire) (g n f u:Wire) (rs:List Wire) where
  a : A.length=4
  b : B.length=4
  clear : List Wire
  list : rs=A++B++[g,n,f,u]++clear

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.read_ports

end ECDSAAdd.Entrant.StairPacket.EnterProof

end

section

namespace ECDSAAdd.Entrant.StairPacket.EnterProof
open Arithmetic
set_option maxRecDepth 16000

theorem value_of_bits (r:List Wire) (s:BasisState) (W:Nat)
    (h:∀i<r.length,s (r.getD i 0)=W.testBit i):regValue r s=W%2^r.length := by
  apply Nat.eq_of_testBit_eq; intro i
  by_cases low:i<r.length
  · rw [←bitAt r s i low,h i low,Nat.testBit_mod_two_pow]
    simp [low]
  · rw [Nat.testBit_mod_two_pow,Nat.testBit_lt_two_pow (lt_of_lt_of_le (regValue_lt r s)
      (Nat.pow_le_pow_right (by decide) (by omega)))]
    simp [low]

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.forward_all
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.leftWord
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.rightWord
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.signedSmall
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.projected
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.output_values
end ECDSAAdd.Entrant.StairPacket.EnterProof

end

section

namespace ECDSAAdd.Entrant.StairPacket
open Arithmetic RailPair

theorem PackedCut.unchanged {lo hi g n f u neg far long orig result}
    (P:PackedCut lo hi g n f u neg far long orig result) (q:Wire) (qn:q≠n) (qf:q≠f) (qu:q≠u)
    (qh:q∉sites hi) : result.basis q=orig.basis q:=by
  by_cases l:q∈sites lo
  · obtain ⟨p,hp,e⟩:=List.mem_flatMap.mp l
    rcases List.mem_cons.mp e with rfl|tail
    · exact (P.low p hp).1
    · obtain rfl:=List.mem_singleton.mp tail
      exact (P.low p hp).2
  · exact P.frame q qn qf qu l qh

namespace EnterProof
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.Aperture
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.read_packed
end EnterProof
end ECDSAAdd.Entrant.StairPacket

end

section

namespace ECDSAAdd.Entrant.StairPacket.EnterProof
open Arithmetic

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.join
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.norm_nibble
theorem ordinary (rs:List Wire) (bit:Nat) (length:rs.length=bit+1) (s:BasisState) (N:Nat)
    (low:N<2^bit) (value:regValue rs s=N) : signedRegValue rs s=N:=by
  simp [signedRegValue,signedDecode,length,value,low]

theorem signed (rs:List Wire) (bit:Nat) (length:rs.length=bit+1) (s:BasisState) (u:Nat) (sg:Bool)
    (small:u<2^bit)
    (value:regValue rs (fun q=>s q ^^ PortalValues.negative sg u)=u-(PortalValues.negative sg u).toNat) :
    signedRegValue rs s=SkywalkRails.signed sg u:=by
  have lim:=regValue_lt rs s
  rw [length,pow_succ] at lim
  by_cases neg:PortalValues.negative sg u
  · have su:sg=true ∧ 0<u:=by simpa [PortalValues.negative] using neg
    rw [neg] at value
    simp only [Bool.xor_true,regValue_complement,length,pow_succ,Bool.toNat_true] at value
    unfold signedRegValue signedDecode
    simp only [length,Nat.add_sub_cancel,show ¬regValue rs s<2^bit by omega,ite_false,pow_succ,
      SkywalkRails.signed,su.1,ite_true]
    (clear * - lim su value; omega)
  · have no:PortalValues.negative sg u=false:=by simpa using neg
    simp only [no,Bool.xor_false,Bool.toNat_false,Nat.sub_zero] at value
    rw [ordinary rs bit length _ u small value]
    cases sg
    · rfl
    · have zu:u=0:=by simp [PortalValues.negative] at no;omega
      simp [zu,SkywalkRails.signed]

end ECDSAAdd.Entrant.StairPacket.EnterProof

end

section

namespace ECDSAAdd.Entrant.StairPacket.EnterProof
open Arithmetic
set_option maxRecDepth 12000


-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.actual_tags
end ECDSAAdd.Entrant.StairPacket.EnterProof

end

section

namespace ECDSAAdd.Entrant.StairPacket.EnterProof
open Arithmetic RailPair
set_option maxRecDepth 12000

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.EnterProof.WordPlacement
end ECDSAAdd.Entrant.StairPacket.EnterProof

end

section

namespace ECDSAAdd.Entrant.StairPacket.EnterProof
open Arithmetic MappedCompressed RailPair IntegerPacket
set_option maxRecDepth 16000

end ECDSAAdd.Entrant.StairPacket.EnterProof

end
end
-- ==== w4: par-c1 batch 2 (a1dfeeb, Leave225Join appendix) ====

/-! par-c1: generic leave families, batch 2: the companion pieces (dadon's `LeaveCompanion{s}`). The pieces that live
inside par-b's fixed segment `leaveFix2` (long latch, mask, companion erase) are identified with dadon's gadgets by
one small decide over the window blocks (fixed segment only); the low-store restore is generic. -/

section

namespace ECDSAAdd.Entrant.StairPacket.LeaveJ
open Arithmetic Partial GateMirror PortalAnd
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option maxHeartbeats 2000000

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.longPairs
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.fullA
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.fullM
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.fullC
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.smallA
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.smallM
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.smallC
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.maskP
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.fix2_parts
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.long_layout
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.full_geometry
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.long_run
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.erase_run
/-! The low-store restore (generic): `lowRest` = companion restore ++ release mask. -/

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.releaseMaskP
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.forward_xsG'
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.copy_map
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.lowRest_parts
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.small_geometry
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.restore_run
end ECDSAAdd.Entrant.StairPacket.LeaveJ

end

-- ==== end PrizeLeave225Join2ee362a ====

-- ==== begin PrizeTail46901f669 ====
section

section

-- proof-only helper block
section
namespace ECDSAAdd.Entrant.WSlimMain
open ECDSAAdd
/-! Generic single-pass lemmas. Proof-only helpers: they let a
`decide +kernel` run ONE Bool pass over a concrete program instead of building the program-wide
`Finset` of `wires` (quadratic `Finset.union`, deep non-tail recursion). -/

/-- Wires of a correction list, as a list. -/
def corrList : List Correction → List Wire
  | [] => []
  | .Z t :: cs => t :: corrList cs
  | .CZ a b :: cs => a :: b :: corrList cs

/-- Wires of an instruction, as a list (same members as `Instr.wires`). -/
def instrList : Instr → List Wire
  | .X t => [t]
  | .CX c t => [c, t]
  | .CCX a b t => [a, b, t]
  | .measureX t c₀ c₁ => t :: (corrList c₀ ++ corrList c₁)

theorem mem_correctionWires_iff (q : Wire) (cs : List Correction) :
    q ∈ correctionWires cs ↔ q ∈ corrList cs := by
  induction cs with
  | nil => simp [correctionWires, corrList]
  | cons c cs ih => cases c <;> simp [correctionWires, corrList, ih]

theorem mem_instr_wires_iff (q : Wire) (i : Instr) : q ∈ i.wires ↔ q ∈ instrList i := by
  cases i <;> simp [Instr.wires, instrList, mem_correctionWires_iff]

/-- `∀ q ∈ wires P, p q` from one Bool pass over `P`. -/
theorem forall_mem_wires_of_all {P : Program} {p : Wire → Bool}
    (h : P.all (fun i => (instrList i).all p) = true) : ∀ q ∈ wires P, p q = true := by
  intro q hq
  induction P with
  | nil => simp [wires] at hq
  | cons i P ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [wires, Finset.mem_union] at hq
    rcases hq with hq | hq
    · exact List.all_eq_true.mp h.1 q ((mem_instr_wires_iff q i).mp hq)
    · exact ih h.2 hq

/-- `wires P ⊆ Finset.range n` from one Bool pass over `P` (no list membership). -/
theorem wires_subset_range_of_all {P : Program} {n : Nat}
    (h : P.all (fun i => (instrList i).all (fun q => decide (q < n))) = true) : wires P ⊆ Finset.range n := by
  intro q hq
  simpa using forall_mem_wires_of_all h q hq

end ECDSAAdd.Entrant.WSlimMain
end

namespace ECDSAAdd.Entrant.StairPacket.Enter225
open Arithmetic MappedCompressed EnterProof
set_option maxRecDepth 30000
set_option maxHeartbeats 7000000
end ECDSAAdd.Entrant.StairPacket.Enter225

end

section

namespace ECDSAAdd.Entrant.StairPacket.Enter240
open Arithmetic MappedCompressed EnterProof
set_option maxRecDepth 30000
set_option maxHeartbeats 7000000
end ECDSAAdd.Entrant.StairPacket.Enter240

end

section

namespace ECDSAAdd.Entrant.StairPacket.Enter255
open Arithmetic MappedCompressed EnterProof
set_option maxRecDepth 30000
set_option maxHeartbeats 7000000
end ECDSAAdd.Entrant.StairPacket.Enter255

end

section

namespace ECDSAAdd.Entrant.StairPacket.EnterJ
open Arithmetic MappedCompressed Partial EnterProof
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

/-! Geometry of the enter piece of block `j`, once for all `j : Fin 23`: interval lemmas (omega) where a
fact ranges over a long list, one `decide +kernel` over the 23 blocks where it only reads short lists. -/

/-- Arithmetic frame of block `j`: `s = 75+15j`, `2h+s ∈ {512,513}`, `3 < Wp`, `Wp+h ≤ 242`. -/
theorem frame (j : Fin 26) : start j=45+15*j.val ∧ j.val<26 ∧ 2*sbP (start j)+start j≤513 ∧
    512≤2*sbP (start j)+start j ∧ 3<wpP (start j) ∧ wpP (start j)+sbP (start j)≤242 := by
  have hj:=j.isLt
  refine ⟨rfl,hj,?_,?_,?_,?_⟩ <;> simp only [start,wpP,railP,sbP] <;> (try split_ifs) <;> omega

end ECDSAAdd.Entrant.StairPacket.EnterJ
end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave225BarrelBits
open Partial Leave225Barrel Leave225Control Leave225Shift HighBankBarrel HighBankControl
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000
end ECDSAAdd.Entrant.StairPacket.Leave225BarrelBits

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave225Middle
open Arithmetic Partial Leave225Barrel Leave225High Leave225Word Leave225Join HighBankBarrel HighBankAdjust

set_option maxRecDepth 50000
set_option maxHeartbeats 4000000

end ECDSAAdd.Entrant.StairPacket.Leave225Middle

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave225NearWord
open Partial Leave225Join Leave225Barrel Leave225Word HighBankJoin HighBankReassemble
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

end ECDSAAdd.Entrant.StairPacket.Leave225NearWord

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave240BarrelBits
open Partial Leave240Barrel Leave240Control Leave240Shift HighBankBarrel HighBankControl
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000
end ECDSAAdd.Entrant.StairPacket.Leave240BarrelBits

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave240Middle
open Arithmetic Partial Leave240Barrel Leave240High Leave240Word Leave240Join HighBankBarrel HighBankAdjust

set_option maxRecDepth 50000
set_option maxHeartbeats 4000000

end ECDSAAdd.Entrant.StairPacket.Leave240Middle

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave240NearWord
open Partial Leave240Join Leave240Barrel Leave240Word HighBankJoin HighBankReassemble
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

end ECDSAAdd.Entrant.StairPacket.Leave240NearWord

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave255BarrelBits
open Partial Leave255Barrel Leave255Control Leave255Shift HighBankBarrel HighBankControl
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000
end ECDSAAdd.Entrant.StairPacket.Leave255BarrelBits

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave255Middle
open Arithmetic Partial Leave255Barrel Leave255High Leave255Word Leave255Join HighBankBarrel HighBankAdjust

set_option maxRecDepth 50000
set_option maxHeartbeats 4000000

end ECDSAAdd.Entrant.StairPacket.Leave255Middle

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave255NearWord
open Partial Leave255Join Leave255Barrel Leave255Word HighBankJoin HighBankReassemble
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

end ECDSAAdd.Entrant.StairPacket.Leave255NearWord

end

section

namespace ECDSAAdd.Entrant.StairPacket
open Arithmetic IntegerPacket
attribute [local irreducible] run
set_option maxHeartbeats 2000000

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.split_run
end ECDSAAdd.Entrant.StairPacket

end

section

namespace ECDSAAdd.Entrant.StairPacket
open Arithmetic MappedCompressed

/-- Every future raw S position is clean; prior history may already be byte-encoded. -/
theorem stock_history (d:Bool) (x p i:Nat) (s:State) (stage:Rolling1588.Integer.Stage base d x p i s.basis)
    (j:Nat) (after:i≤j) (limit:j<512) : s.basis (base (1028+j))=false:=by
  obtain ⟨raw,hraw,hs⟩:=stage
  have f:=(W.compactSkywalkStage_fields_iff base _ i (by omega) base_pool_nodup raw.basis).mp hraw
  have mem:base (1028+j)∈(W.compactSkywalkTickLayout base j).wires:=by
    change (W.compactSkywalkTickLayout base j).history∈_
    simp [SkywalkIntegerLayout.wires]
  rw [hs]
  have dis:=Rolling1588.Integer.prefix_disjoint_layout base d base_pool_nodup i j after limit
  exact (run_preserves_outside _ [] raw _ (fun h=>Finset.disjoint_left.mp dis h (List.mem_toFinset.mpr mem))).trans
    (f.2.2.2.2.1 j after limit).2

end ECDSAAdd.Entrant.StairPacket

end

section

namespace ECDSAAdd.Entrant.StairPacket.Enter225
open Arithmetic MappedCompressed EnterProof RailPair
set_option maxRecDepth 30000
set_option maxHeartbeats 9000000
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Enter225.idx
end ECDSAAdd.Entrant.StairPacket.Enter225

end

section

namespace ECDSAAdd.Entrant.StairPacket.Enter240
open Arithmetic MappedCompressed EnterProof RailPair
set_option maxRecDepth 30000
set_option maxHeartbeats 9000000
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Enter240.idx
end ECDSAAdd.Entrant.StairPacket.Enter240

end

section

namespace ECDSAAdd.Entrant.StairPacket.Enter255
open Arithmetic MappedCompressed EnterProof RailPair
set_option maxRecDepth 30000
set_option maxHeartbeats 9000000
end ECDSAAdd.Entrant.StairPacket.Enter255

end

section
namespace ECDSAAdd.Entrant.StairPacket.EnterJ
open Arithmetic MappedCompressed Partial EnterProof RailPair
set_option maxRecDepth 30000
set_option maxHeartbeats 9000000
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

end ECDSAAdd.Entrant.StairPacket.EnterJ
end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave225NearHigh
open Arithmetic Partial Leave225Barrel Leave225High HighBankControl HighBankAdjust HighBankBarrel
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

end ECDSAAdd.Entrant.StairPacket.Leave225NearHigh

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave240NearHigh
open Arithmetic Partial Leave240Barrel Leave240High HighBankControl HighBankAdjust HighBankBarrel
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

end ECDSAAdd.Entrant.StairPacket.Leave240NearHigh

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave255NearHigh
open Arithmetic Partial Leave255Barrel Leave255High HighBankControl HighBankAdjust HighBankBarrel
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

end ECDSAAdd.Entrant.StairPacket.Leave255NearHigh

end

section

namespace ECDSAAdd.Entrant.StairPacket
open Arithmetic IntegerPacket SkywalkRails StairArchiveTrace StairArchiveRaw

theorem shadow_odd (b:Nat) (z:SkywalkNat.State) (small:min z.u z.v<2^b) (odd:z.v%2=1) :
    (Shadow.reduced b 15 z).v%2=1 := by
  by_cases f:Shadow.far b 15 z
  · have h:IntegerHigh.Rel 15 z (Shadow.reduced b 15 z):=(Shadow.represented _ _ _ small f).1
    suffices ∀x y:SkywalkNat.State,IntegerHigh.Rel 15 x y → x.v%2=1 → y.v%2=1 from this _ _ h odd
    intro x y rel
    cases rel with
    | left => exact id
    | right B s D _ =>
      change (B+32768*D)%2=1 → B%2=1
      (clear * -; omega)
  · simpa [Shadow.reduced,f] using odd

theorem true_records (b:Nat) (z:SkywalkNat.State) (small:min z.u z.v<2^b) (odd:z.v%2=1) (G S:Bool) :
    let T:=Shadow.reduced b 15 z
    SkywalkTrace.trace 15 (encode G S T.u T.v)=SkywalkTrace.trace 15 (encode G S z.u z.v) := by
  by_cases f:Shadow.far b 15 z
  · have h:=(Shadow.represented _ _ _ small f).1
    have o:=shadow_odd b z small odd
    exact (IntegerHigh.trace_eq h G S G S (by (clear * - odd; omega)) odd (by (clear * - o; omega)) o).symm
  · simp [Shadow.reduced,f]

end ECDSAAdd.Entrant.StairPacket

end

section

namespace ECDSAAdd.Entrant.StairPacket
open Arithmetic IntegerPacket SkywalkRails StairArchiveTrace StairArchiveRaw ArchivePortAction

theorem read_cells (p:Shape) (start count index:Nat) (b:BasisState) (h:index<count) :
    read (readCells p start count b) index=cell p (start+index) b := by
  induction count generalizing start index with
  | zero => omega
  | succ count ih =>
    cases index with
    | zero => simp [StairArchiveRaw.read,readCells]
    | succ index =>
      change read (readCells p (start+1) count b) index=_
      simpa only [Nat.add_assoc,Nat.add_comm 1 index] using ih (start+1) index (by omega)

def nativeRawPort (j:Fin 26) (q:Nat) :=
  let p:=ports (shape j) (5+q/2)
  windowNet j (if q%2=0 then p.a0 else p.history)

theorem native_raw_read (j:Fin 26) (s:State) (q:Nat) (h:q<20) :
    let cells:=readCells (shape j) 0 15 (mappedBasis j s.basis)
    s.basis (nativeRawPort j q)=letterBit (read (cells.drop 5) (q/2)) q := by
  have head : ∀xs:List (Bool×Bool), read (xs.drop 5) (q/2)=read xs (5+q/2):=by
    intro xs
    simp only [StairArchiveRaw.read,List.getElem?_drop]
  dsimp only
  rw [head,read_cells _ 0 15 _ _ (by omega),Nat.zero_add]
  unfold nativeRawPort letterBit cell mappedBasis
  split <;> rfl

namespace ArchiveBoundary240
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.ArchiveBoundary240.sourceIdx
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.ArchiveBoundary240.chronological
end ArchiveBoundary240

namespace ArchiveBoundary255
end ArchiveBoundary255

namespace ArchiveJ
open Partial
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
end ArchiveJ

namespace ArchiveBoundary270
end ArchiveBoundary270


end ECDSAAdd.Entrant.StairPacket

end

section

namespace ECDSAAdd.Entrant.StairPacket.Enter225
open Arithmetic MappedCompressed EnterProof RailPair
set_option maxRecDepth 30000
set_option maxHeartbeats 9000000
end ECDSAAdd.Entrant.StairPacket.Enter225

end

section

namespace ECDSAAdd.Entrant.StairPacket.Enter240
open Arithmetic MappedCompressed EnterProof RailPair
set_option maxRecDepth 30000
set_option maxHeartbeats 9000000
end ECDSAAdd.Entrant.StairPacket.Enter240

end

section

namespace ECDSAAdd.Entrant.StairPacket.Enter255
open Arithmetic MappedCompressed EnterProof RailPair
set_option maxRecDepth 30000
set_option maxHeartbeats 9000000
end ECDSAAdd.Entrant.StairPacket.Enter255

end

section
namespace ECDSAAdd.Entrant.StairPacket.EnterJ
open Arithmetic MappedCompressed Partial EnterProof RailPair
set_option maxRecDepth 30000
set_option maxHeartbeats 9000000
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

end ECDSAAdd.Entrant.StairPacket.EnterJ
end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave225NearMiddle
open Arithmetic Partial Leave225Barrel Leave225High Leave225Word Leave225Join HighBankBarrel HighBankAdjust

set_option maxRecDepth 50000
set_option maxHeartbeats 4000000

end ECDSAAdd.Entrant.StairPacket.Leave225NearMiddle

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave240NearMiddle
open Arithmetic Partial Leave240Barrel Leave240High Leave240Word Leave240Join HighBankBarrel HighBankAdjust

set_option maxRecDepth 50000
set_option maxHeartbeats 4000000

end ECDSAAdd.Entrant.StairPacket.Leave240NearMiddle

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave255NearMiddle
open Arithmetic Partial Leave255Barrel Leave255High Leave255Word Leave255Join HighBankBarrel HighBankAdjust

set_option maxRecDepth 50000
set_option maxHeartbeats 4000000

end ECDSAAdd.Entrant.StairPacket.Leave255NearMiddle

end

section

namespace ECDSAAdd.Entrant.StairPacket.Enter225
open Arithmetic MappedCompressed EnterProof RailPair
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
end ECDSAAdd.Entrant.StairPacket.Enter225

end

section

namespace ECDSAAdd.Entrant.StairPacket.Enter240
open Arithmetic MappedCompressed EnterProof RailPair
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
end ECDSAAdd.Entrant.StairPacket.Enter240

end

section

namespace ECDSAAdd.Entrant.StairPacket.Enter255
open Arithmetic MappedCompressed EnterProof RailPair
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
end ECDSAAdd.Entrant.StairPacket.Enter255

end

section
namespace ECDSAAdd.Entrant.StairPacket.EnterJ
open Arithmetic MappedCompressed Partial EnterProof RailPair
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

end ECDSAAdd.Entrant.StairPacket.EnterJ

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave225OutputPorts
open Arithmetic Leave225Word Leave225Barrel LeaveCompanion225
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

end ECDSAAdd.Entrant.StairPacket.Leave225OutputPorts

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave240OutputPorts
open Arithmetic Leave240Word Leave240Barrel LeaveCompanion240
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

end ECDSAAdd.Entrant.StairPacket.Leave240OutputPorts

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave255OutputPorts
open Arithmetic Leave255Word Leave255Barrel LeaveCompanion255
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

end ECDSAAdd.Entrant.StairPacket.Leave255OutputPorts

end

section

namespace ECDSAAdd.Entrant.StairPacket
open Arithmetic MappedCompressed IntegerPacket
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.watch
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.watch_congr
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
namespace NativePack225
end NativePack225
namespace NativePack240
end NativePack240
namespace NativePack255
end NativePack255

end ECDSAAdd.Entrant.StairPacket

end

section

namespace ECDSAAdd.Entrant.StairPacket.NativeJ
open Arithmetic MappedCompressed
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

/-! Generic native pack of block `j` (par-c2): the stock pack at tick `s-10` (`s = start j`) in the `OB5.sig s`
frame, then the window archive of block `j-1` (`archiveLoadP (prev j)`). dadon's `NativePack{s}` is
`NativeJ` at `j = (s-75)/15`. Valid for `2 ≤ j` (the pack is due: `s-10 ≥ 95`, `s-10 ≡ 0 mod 5`). -/

end ECDSAAdd.Entrant.StairPacket.NativeJ

end

section

namespace ECDSAAdd.Entrant.StairPacket.NativeFirstJ
open Arithmetic MappedCompressed
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

/-! Generic first-form native pack (par-c2): the window's first block `j` (`s = start j`) packs the five
pre-window letters at tick `s` (group `s-5`) in the `OB5.sig s` frame; no archive. dadon's `NativePack225`
(first block of 225..270) is `NativeFirstJ 10`. -/

end ECDSAAdd.Entrant.StairPacket.NativeFirstJ

section

namespace ECDSAAdd.Entrant.StairPacket
open Arithmetic MappedCompressed IntegerPacket CodecBitSliceVerify ArchivePortAction
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem archive_blank (d:Bool) (i:Fin 157) (h:16≤ i.val) : get (code d) i=0 := by
  by_cases low:i.val<23
  · have table:∀j:Fin 23,16≤ j.val → get (code d) j=0 := by cases d <;> decide +kernel
    exact table ⟨i,low⟩ h
  · exact (blank true d i (by (clear * - h low; omega))).2

attribute [local irreducible] run unrouted
def body (j:Fin 26) (admin:Program) := routed j 0 1 ++ (admin ++ routed j 1 14)
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.unbody
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.AdminResult
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.body_run

namespace ArchiveBoundary240
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.ArchiveBoundary240.nextIdx
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.ArchiveBoundary240.past_only
end ArchiveBoundary240

namespace ArchiveBoundary255
end ArchiveBoundary255

namespace ArchiveJ
open Partial
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
end ArchiveJ


end ECDSAAdd.Entrant.StairPacket

end

section

namespace ECDSAAdd.Entrant.StairPacket.EnterProof
open Arithmetic MappedCompressed
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

end ECDSAAdd.Entrant.StairPacket.EnterProof

end

section

namespace ECDSAAdd.Entrant.StairPacket
open Arithmetic MappedCompressed IntegerPacket ArchivePortAction
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000
attribute [local irreducible] run unrouted
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.unbody
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.AdminResult
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.body_run
namespace NativePack225
end NativePack225

namespace NativePack240
end NativePack240

namespace NativePack255
end NativePack255

namespace NativePack270
end NativePack270
namespace NativePack270
end NativePack270


end ECDSAAdd.Entrant.StairPacket

end

section

namespace ECDSAAdd.Entrant.StairPacket
open Arithmetic MappedCompressed IntegerPacket ArchivePortAction
set_option maxRecDepth 30000
set_option maxHeartbeats 3500000
attribute [local irreducible] run unrouted
namespace NativePack225
end NativePack225

namespace NativePack240
open ArchiveBoundary240
end NativePack240

namespace NativePack255
open ArchiveBoundary255
end NativePack255

namespace NativeJ
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
end NativeJ


end ECDSAAdd.Entrant.StairPacket

end

section

namespace ECDSAAdd.Entrant.StairPacket
open Arithmetic MappedCompressed IntegerPacket ArchivePortAction
set_option maxRecDepth 30000
set_option maxHeartbeats 2500000
attribute [local irreducible] run unrouted
namespace NativePack225
end NativePack225
namespace NativePack240
end NativePack240
namespace NativePack255
end NativePack255

namespace NativeJ
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
end NativeJ

end ECDSAAdd.Entrant.StairPacket

end


section

namespace ECDSAAdd.Entrant.StairPacket.NativeFirstJ
open Arithmetic MappedCompressed IntegerPacket
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
end ECDSAAdd.Entrant.StairPacket.NativeFirstJ

end

section

namespace ECDSAAdd.Entrant.StairPacket
open Arithmetic IntegerPacket MappedCompressed
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
attribute [local irreducible] run SkywalkIntegerLayout.wires

def firstUnchanged (j:Fin 26) (q:Wire) : Prop :=
  let r:=windowNet j q
  r=(ports (shape j) 0).previous ∨ r∉(ports (shape j) 0).wires
instance (j:Fin 26) (q:Wire) : Decidable (firstUnchanged j q) := by unfold firstUnchanged;infer_instance

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.first_preserves
end ECDSAAdd.Entrant.StairPacket

end

section

namespace ECDSAAdd.Entrant.StairPacket
open Arithmetic MappedCompressed IntegerPacket RailPair
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

theorem preserve_readonly (P:Program) (q:Wire) (unused:∀i∈P,CodecBitSliceVerify.target i≠q)
    (s:State) (m:List Bool) : (run P m s).basis q=s.basis q := by
  induction P generalizing s m with
  | nil=>rfl
  | cons i rest ih=>
    change (run ([i]++rest) m s).basis q=s.basis q
    rw [run_append,ih (fun j h=>unused _ (List.mem_cons_of_mem _ h))]
    have neq:=unused i (by simp)
    cases i <;> simp only [CodecBitSliceVerify.target] at neq <;> simp [run,measureAndCorrect,writeBit,Ne.symm neq]

theorem legal_congr {a b:Fin 10→Wire} {s t:BasisState}
    (same:∀i,s (a i)=t (b i)) (ok:MeasuredCodec5.legalAt b t) : MeasuredCodec5.legalAt a s := by
  apply (MeasuredCodec5.legalAt_iff _ _).mpr
  intro i
  simp only [same]
  exact (MeasuredCodec5.legalAt_iff _ _).mp ok i

namespace NativePack225
end NativePack225
end ECDSAAdd.Entrant.StairPacket

end

section

namespace ECDSAAdd.Entrant.StairPacket.NativePack225
open Arithmetic MappedCompressed IntegerPacket SkywalkRails EnterProof
set_option maxRecDepth 30000
set_option maxHeartbeats 7000000
set_option exponentiation.threshold 1024
attribute [local irreducible] run unrouted
end ECDSAAdd.Entrant.StairPacket.NativePack225

end
end
-- ==== end PrizeTail46901f669 ====

-- ==== begin PrizeTail227303371 ====
section

section

namespace ECDSAAdd.Entrant.StairPacket
open Arithmetic MappedCompressed RailPair

theorem PackedCut.unique {lo hi g n f u neg far long origin a b}
    (x:PackedCut lo hi g n f u neg far long origin a) (y:PackedCut lo hi g n f u neg far long origin b) : a=b:=by
  have phase:=x.phase.trans y.phase.symm
  have basis:a.basis=b.basis:=by
    funext q
    by_cases hn:q=n
    · subst q;exact x.sign.trans y.sign.symm
    by_cases hf:q=f
    · subst q;exact x.mode.trans y.mode.symm
    by_cases hu:q=u
    · subst q;exact x.orientation.trans y.orientation.symm
    by_cases hh:q∈sites hi
    · obtain ⟨p,hp,hit⟩:=List.mem_flatMap.mp hh
      rcases List.mem_cons.mp hit with rfl|tail
      · exact (x.upper _ hp).1.trans (y.upper _ hp).1.symm
      · obtain rfl:=List.mem_singleton.mp tail
        exact (x.upper _ hp).2.trans (y.upper _ hp).2.symm
    · exact (x.unchanged _ hn hf hu hh).trans (y.unchanged _ hn hf hu hh).symm
  cases a;cases b;congr
namespace Portal270Flag
set_option exponentiation.threshold 1024
end Portal270Flag
end ECDSAAdd.Entrant.StairPacket

end

section

namespace ECDSAAdd.Entrant.StairPacket.HighBankSum
open HighBankAdjust

/-- Convert the signed high-bank update into the correction to the saved quotient. -/
theorem corrected (H w d : Nat) (c neg : Bool) (far : 2 ≤ H)
    (room : H-2+d < 2^w) (legal : neg=true → c=true)
    (digit : d=c.toNat+2*(!neg).toNat) : adjusted H w c neg=H-2+d := by
  cases c <;> cases neg <;> simp_all [adjusted,Bool.toNat]
  all_goals first
    | omega
    | exact Nat.mod_eq_of_lt (by omega)
    | rw [Nat.mod_eq_of_lt (by omega)] <;> (clear * - far; omega)
    | rw [show H+2^w-1 = H-1+2^w by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)] ; omega


/-- The restored word begins at bit E of the actual integer sum. -/
theorem value (F S H w E t : Nat) (c neg : Bool)
    (gap : F=S+2^t*(2^E*(H-2))) (far : 2 ≤ H)
    (room : H-2+S/2^E/2^t < 2^w) (legal : neg=true → c=true)
    (digit : S/2^E/2^t=c.toNat+2*(!neg).toNat) :
    F/2^E = 2^t*adjusted H w c neg + S/2^E%2^t := by
  have h := corrected H w _ c neg far room legal digit
  rw [h,gap,show 2^t*(2^E*(H-2))=2^E*(2^t*(H-2)) by ring,
      Nat.add_mul_div_left _ _ (by positivity),Nat.mul_add]
  have decomposition := Nat.mod_add_div (S/2^E) (2^t)
  omega

end ECDSAAdd.Entrant.StairPacket.HighBankSum

end

section

namespace ECDSAAdd.Entrant.StairPacket.LeaveRelocation

def one (a b : Wire) : Program := [.CX a b,.CX b a,.CX a b]
def flip (a b q : Wire) := if q=a then b else if q=b then a else q
def program (xs : List (Wire×Wire)) := xs.flatMap (fun p=>one p.1 p.2)
def source (xs : List (Wire×Wire)) (q : Wire) := xs.foldr (fun p i=>flip p.1 p.2 i) q

theorem oneRun (a b : Wire) (diff : a≠b) (s : State) (m : List Bool) :
    run (one a b) m s=⟨s.phase,fun q=>s.basis (flip a b q)⟩ := by
  apply congrArg (State.mk s.phase)
  funext q
  by_cases x : q=a <;> by_cases y : q=b <;> simp_all [flip,writeBit,Function.update,Bool.xor_comm,Bool.xor_left_comm]

theorem actual (xs : List (Wire×Wire)) (diff : ∀p∈xs,p.1≠p.2) (s : State) (m : List Bool) :
    run (program xs) m s=⟨s.phase,fun q=>s.basis (source xs q)⟩ := by
  induction xs generalizing s m with
  | nil => rfl
  | cons p rest ih =>
    change run (one p.1 p.2 ++ program rest) m s=_
    rw [run_append,run_take]
    rw [oneRun _ _ (diff p (by simp)),ih (fun t ht=>diff t (List.mem_cons_of_mem _ ht))]
    rfl


theorem outside (xs : List (Wire×Wire)) (q : Wire) (away : ∀p∈xs,q≠p.1 ∧ q≠p.2) : source xs q=q := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    change flip p.1 p.2 (source ps q)=q
    rw [ih (fun r h=>away r (List.mem_cons_of_mem _ h))]
    simp [flip,(away p (by simp)).1,(away p (by simp)).2]

theorem append (xs ys : List (Wire×Wire)) (q : Wire) : source (xs++ys) q=source xs (source ys q) := by
  simp [source,List.foldr_append]

end ECDSAAdd.Entrant.StairPacket.LeaveRelocation

end

-- proof-only (single-pass lemmas)
section
namespace ECDSAAdd.Entrant.WSlimMain

end ECDSAAdd.Entrant.WSlimMain
end


section

namespace ECDSAAdd.Entrant.StairPacket
open Arithmetic IntegerPacket MappedCompressed

def eraseSites (sites:List Wire) (s:State) : State :=
  ⟨s.phase,fun q=>if q∈sites then false else s.basis q⟩

theorem erase_run (sites:List Wire) (P:Program) (avoid:∀q∈sites,q∉wires P) (m:List Bool) (s:State) :
    run P m (eraseSites sites s)=eraseSites sites (run P m s) := by
  have locality:=run_measured_locality P (wires P) (Finset.Subset.refl _) (eraseSites sites s) s m rfl
    (fun q mem=>by simp [eraseSites,show q∉sites from fun hit=>avoid _ hit mem])
  apply congrArg₂ State.mk locality.1
  funext q
  by_cases used:q∈wires P
  · have outside:q∉sites:=fun hit=>avoid _ hit used
    simpa [eraseSites,outside] using locality.2 q used
  · rw [run_preserves_outside _ m (eraseSites sites s) _ used]
    simp only [eraseSites,run_preserves_outside _ m s _ used]


-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.zero_congr
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
namespace Enter240
end Enter240
namespace Enter255
end Enter255

namespace EnterJ
open Partial
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

end EnterJ

end ECDSAAdd.Entrant.StairPacket

end

section

namespace ECDSAAdd.Entrant.StairPacket.HighBankSum
open IntegerHigh SkywalkNat

def total (z : SkywalkNat.State) := z.u+z.v





/-! Margin 17: the reduced far sum lies in [U,2U), the far digit in {0,1,2}; `d+1` obeys the old law. -/

def cross (d : Nat) := decide (d≠2)

theorem decode (d : Nat) (n : Bool) (h : d=if d=2 then 2 else if n then 1 else 3) :
    d=(cross d).toNat + 2*(!(cross d && n)).toNat := by
  by_cases e : d=2
  · simp [e,cross]
  · rw [if_neg e] at h
    cases n <;> simp only [Bool.false_eq_true,ite_false,ite_true] at h <;> subst d <;> decide

theorem right (k B s H w E : Nat) (hk : 0<k) (ready : guard k s ≤ B)
    (odd : B%2=1) (small : s<2^E) (low : 2*(2^k*2^E)≤B+s) (high : B+s<3*(2^k*2^E))
    (far : 2≤H) :
    let z : SkywalkNat.State := ⟨s,B⟩
    let S := total (step^[k] z)
    let F := total (step^[k] ⟨s,B+2^k*(2^E*(H-2))⟩)
    let t := wait k s
    let d := S/2^E/2^t
    let neg := cross d && negative (oddBits (letters k z))
    H-2+d<2^w →
      d=(cross d).toNat+2*(!neg).toNat ∧ F/2^E=2^t*HighBankAdjust.adjusted H w (cross d) neg+S/2^E%2^t := by
  dsimp only
  intro room
  have q := corrected_digit k B s (2^E) hk ready odd small low high
  dsimp only at q
  rw [Nat.mul_comm (2^_) (2^E),←Nat.div_div_eq_div_mul] at q
  have digit := decode _ _ q
  exact ⟨digit,value _ _ _ _ _ _ _ _ (right_sum k B s _ ready) far room (fun hn => (Bool.and_eq_true_iff.mp hn).1) digit⟩

theorem left (k B s H w E : Nat) (ready : guard k s ≤ B)
    (odd : s%2=1) (small : s<2^E) (low : 2*(2^k*2^E)≤B+s) (high : B+s<3*(2^k*2^E))
    (far : 2≤H) :
    let S := total (step^[k] ⟨B,s⟩)
    let F := total (step^[k] ⟨B+2^k*(2^E*(H-2)),s⟩)
    let d := S/2^E
    H-2+d<2^w →
      d=(cross d).toNat+2 ∧ F/2^E=HighBankAdjust.adjusted H w (cross d) false := by
  dsimp only
  intro room
  have h := left_digit k B s (2^E) ready odd small low high
  dsimp only at h
  have digit : total (step^[k] ⟨B,s⟩)/2^E=(cross (total (step^[k] ⟨B,s⟩)/2^E)).toNat+2 := by
    rcases h with h|h <;> simp [total,h,cross]
  have gap : total (step^[k] ⟨B+2^k*(2^E*(H-2)),s⟩) =
      total (step^[k] ⟨B,s⟩)+2^E*(H-2) := by
    rw [long_u k B s _ ready]
    dsimp [total]
    omega
  have actual := value _ _ H w E 0 _ false (by simpa only [pow_zero,one_mul] using gap)
    far (by simpa only [pow_zero,Nat.div_one] using room) (by simp)
    (by simpa only [pow_zero,Nat.div_one,Bool.not_false,Bool.toNat_true,Nat.mul_one] using digit)
  exact ⟨digit,by simpa only [pow_zero,one_mul,Nat.mod_one,Nat.add_zero] using actual⟩


/-! Margin 17: the reduced far sum lies in [U,2U), the far digit in {0,1,2}; `d+1` obeys the old law. -/

def cross17 (d : Nat) := decide (d≠1)

theorem decode17 (d : Nat) (n : Bool) (h : d=if d=1 then 1 else if n then 0 else 2) :
    d+1=(cross17 d).toNat + 2*(!(cross17 d && n)).toNat := by
  by_cases e : d=1
  · simp [e,cross17]
  · rw [if_neg e] at h
    cases n <;> simp only [Bool.false_eq_true,ite_false,ite_true] at h <;> subst d <;> decide

theorem value17 (F S H w E t : Nat) (c neg : Bool)
    (gap : F=S+2^t*(2^E*(H-1))) (far : 2 ≤ H)
    (room : H-1+S/2^E/2^t < 2^w) (legal : neg=true → c=true)
    (digit : S/2^E/2^t+1=c.toNat+2*(!neg).toNat) :
    F/2^E = 2^t*HighBankAdjust.adjusted H w c neg + S/2^E%2^t := by
  have h := corrected H w _ c neg far (by (clear * - far room digit; omega)) legal digit
  have h' : HighBankAdjust.adjusted H w c neg = H-1+S/2^E/2^t := by (clear * - far digit h; omega)
  rw [h',gap,show 2^t*(2^E*(H-1))=2^E*(2^t*(H-1)) by ring,
      Nat.add_mul_div_left _ _ (by positivity),Nat.mul_add]
  have decomposition := Nat.mod_add_div (S/2^E) (2^t)
  (clear * - decomposition; omega)

theorem right17 (k B s H w E : Nat) (hk : 0<k) (ready : guard k s ≤ B)
    (odd : B%2=1) (small : s<2^E) (low : 2^k*2^E≤B+s) (high : B+s<2*(2^k*2^E))
    (far : 2≤H) :
    let z : SkywalkNat.State := ⟨s,B⟩
    let S := total (step^[k] z)
    let F := total (step^[k] ⟨s,B+2^k*(2^E*(H-1))⟩)
    let t := wait k s
    let d := S/2^E/2^t
    let neg := cross17 d && negative (oddBits (letters k z))
    H-1+d<2^w →
      d+1=(cross17 d).toNat+2*(!neg).toNat ∧ F/2^E=2^t*HighBankAdjust.adjusted H w (cross17 d) neg+S/2^E%2^t := by
  dsimp only
  intro room
  have q := corrected_digit17 k B s (2^E) hk ready odd small low high
  dsimp only at q
  rw [Nat.mul_comm (2^_) (2^E),←Nat.div_div_eq_div_mul] at q
  have digit := decode17 _ _ q
  exact ⟨digit,value17 _ _ _ _ _ _ _ _ (right_sum k B s _ ready) far room (fun hn => (Bool.and_eq_true_iff.mp hn).1) digit⟩

theorem left17 (k B s H w E : Nat) (ready : guard k s ≤ B)
    (odd : s%2=1) (small : s<2^E) (low : 2^k*2^E≤B+s) (high : B+s<2*(2^k*2^E))
    (far : 2≤H) :
    let S := total (step^[k] ⟨B,s⟩)
    let F := total (step^[k] ⟨B+2^k*(2^E*(H-1)),s⟩)
    let d := S/2^E
    H-1+d<2^w →
      d+1=(cross17 d).toNat+2 ∧ F/2^E=HighBankAdjust.adjusted H w (cross17 d) false := by
  dsimp only
  intro room
  have h := left_digit17 k B s (2^E) ready odd small low high
  dsimp only at h
  have digit : total (step^[k] ⟨B,s⟩)/2^E+1=(cross17 (total (step^[k] ⟨B,s⟩)/2^E)).toNat+2 := by
    rcases h with h|h <;> simp [total,h,cross17]
  have gap : total (step^[k] ⟨B+2^k*(2^E*(H-1)),s⟩) =
      total (step^[k] ⟨B,s⟩)+2^E*(H-1) := by
    rw [long_u k B s _ ready]
    dsimp [total]
    (clear * -; omega)
  have actual := value17 _ _ H w E 0 _ false (by simpa only [pow_zero,one_mul] using gap)
    far (by simpa only [pow_zero,Nat.div_one] using room) (by simp)
    (by simpa only [pow_zero,Nat.div_one,Bool.not_false,Bool.toNat_true,Nat.mul_one] using digit)
  exact ⟨digit,by simpa only [pow_zero,one_mul,Nat.mod_one,Nat.add_zero] using actual⟩

/-- With carry-in 0 the adjust ignores its sign wire. -/
theorem adjusted_idle (x w : Nat) (n : Bool) (h : x<2^w) : HighBankAdjust.adjusted x w false n=x := by
  cases n <;> simp [HighBankAdjust.adjusted,Nat.mod_eq_of_lt h]

/-- The physical crossing wire `e0+6` at margin 17: bit 0 of the far digit d ∈ {0,1,2} (this is the bit the archive stores). -/
def crossBit (d : Nat) : Bool := !cross17 d

/-- The sign wire may be read without the crossing gate: it only matters when the carry-in is set. -/
theorem adjusted_gate (x w : Nat) (c n : Bool) (h : x<2^w) : HighBankAdjust.adjusted x w c (c && n)=HighBankAdjust.adjusted x w c n := by
  cases c
  · rw [Bool.false_and,adjusted_idle x w false h,adjusted_idle x w n h]
  · rw [Bool.true_and]

end ECDSAAdd.Entrant.StairPacket.HighBankSum

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave225Relocated
open Partial LeaveRelocation Leave225OutputPorts
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

end ECDSAAdd.Entrant.StairPacket.Leave225Relocated

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave240Relocated
open Partial LeaveRelocation Leave240OutputPorts
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

end ECDSAAdd.Entrant.StairPacket.Leave240Relocated

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave255Relocated
open Partial LeaveRelocation Leave255OutputPorts
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

end ECDSAAdd.Entrant.StairPacket.Leave255Relocated

end

section

namespace ECDSAAdd.Entrant.StairPacket
open Arithmetic IntegerPacket MappedCompressed StairArchiveRaw StairArchiveTrace SkywalkRails ArchivePortAction
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
attribute [local irreducible] run
theorem member_cell (p:Shape) (n i r:Nat) (b:BasisState) (hr:r<n) :
    cell p (i+r) b∈readCells p i n b := by
  induction n generalizing i r with
  | zero=>omega
  | succ n ih=>
    cases r with
    | zero=>simp [readCells]
    | succ r=>
      apply List.mem_cons_of_mem
      simpa only [Nat.add_assoc,Nat.add_comm 1 r] using ih (i+1) r (by omega)

theorem not_both {a b:Bool} (h:(a,b)≠(true,true)) : (a&&b)=false:=by
  cases a <;> cases b <;> simp_all
namespace NativePack240
open ArchiveBoundary240
end NativePack240
namespace NativePack255
open ArchiveBoundary255
end NativePack255
namespace NativePack270
open ArchiveBoundary270
end NativePack270

end ECDSAAdd.Entrant.StairPacket

end

section

namespace ECDSAAdd.Entrant.StairPacket.ParkEndpoint
open Arithmetic ArchivePortAction
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
set_option exponentiation.threshold 1024
def src : List Wire := [1701,1702,1703]
def dst : List Wire := [1029,1030,1031]
end ECDSAAdd.Entrant.StairPacket.ParkEndpoint

end

section

namespace ECDSAAdd.Entrant.StairPacket.LeaveShadowRails
open SkywalkNat IntegerHigh Shadow

theorem scale (b : Nat) : limb b 15=2^15*2^b := by
  rw [limb,show b+15=15+b by omega,pow_add]

/-- margin 17 (T1): the exact guard bound. The reduced long word only keeps U - short, and
guard 15 s + s = 2^15 (2s+1) ≤ U holds exactly for s < 2^b. -/
theorem guard_tight (b s : Nat) (hs : s<2^b) : guard 15 s+s≤limb b 15 := guard_limb b 15 s hs

theorem rail (b : Nat) (z : SkywalkNat.State) (small : min z.u z.v<2^b) (far : Shadow.far b 15 z) :
    let r := reduced b 15 z
    let D := 2^b*(high b 15 z-1)
    (2^b≤z.u → r.v=z.v ∧ z.u=r.u+2^15*D ∧ guard 15 r.v≤r.u) ∧
    (z.u<2^b → r.u=z.u ∧ z.v=r.v+2^15*D ∧ guard 15 r.u≤r.v) := by
  dsimp only
  have hr := (represented b 15 z small far).2.1
  have amount : gap b 15 z=2^15*(2^b*(high b 15 z-1)) := by rw [gap,scale];ring
  have base : 2^b≤limb b 15 := Nat.pow_le_pow_right (by decide) (by (clear * -; omega))
  constructor
  · intro h
    have sh : z.v<2^b := by omega
    rw [reduced,if_pos far,if_pos h] at hr ⊢
    dsimp only at hr ⊢
    exact ⟨rfl,by omega,(by have t:=guard_tight b z.v sh; (clear * - hr t; omega))⟩
  · intro h
    rw [reduced,if_pos far,if_neg (Nat.not_le.mpr h)] at hr ⊢
    dsimp only at hr ⊢
    exact ⟨rfl,by (clear * - hr amount base h; omega),(by have t:=guard_tight b z.u h; (clear * - hr t; omega))⟩


open HighBankSum

/-- With the short integer input and actual saved high quotient, the physical
    crossing decoder and shifted high correction give the true endpoint. -/
theorem far_result (b w : Nat) (z : SkywalkNat.State) (small : min z.u z.v<2^b)
    (far : Shadow.far b 15 z) (odd : z.v%2=1) (enough : high b 15 z+1<2^w) :
    let r:=reduced b 15 z
    let S:=total (step^[15] r)
    let F:=total (step^[15] z)
    let t:=if 2^b≤z.u then 0 else wait 15 z.u
    let d:=S/2^b/2^t
    let neg:=cross17 d && (!(decide (2^b≤z.u)) && negative (oddBits (letters 15 r)))
    d+1=(cross17 d).toNat+2*(!neg).toNat ∧
      F/2^b=2^t*HighBankAdjust.adjusted (high b 15 z) w (cross17 d) neg+S/2^b%2^t := by
  let r:=reduced b 15 z
  let H:=high b 15 z
  let V:=2^b
  let D:=V*(H-1)
  have sides:=rail b z small far
  have bounds := (represented b 15 z small far).2
  rw [scale] at bounds
  have hH : 2≤H := far
  have pos : 2^b≤V := Nat.le_refl _
  dsimp only
  by_cases h : 2^b≤z.u
  · obtain ⟨eqV,eqU,guarded⟩:=sides.1 h
    have shape : z=⟨r.u+2^15*D,r.v⟩:=SkywalkNat.State.ext eqU eqV.symm
    have short : r.v<V := by dsimp [r];omega
    have rodd : r.v%2=1 := eqV ▸ odd
    have dcap := left_digit17 15 r.u r.v V guarded rodd short bounds.1 bounds.2
    change total (step^[15] r)/V=1 ∨ total (step^[15] r)/V=2 at dcap
    have room : H-1+total (step^[15] r)/V<2^w := by change H+1<2^w at enough;(clear * - hH dcap enough; omega)
    have outcome:=HighBankSum.left17 15 r.u r.v H w b guarded rodd short bounds.1 bounds.2 hH room
    rw [←shape] at outcome
    simpa only [if_pos h,decide_eq_true h,Bool.not_true,Bool.false_and,Bool.and_false,Bool.not_false,Bool.toNat_true,Nat.mul_one,pow_zero,Nat.div_one,one_mul,Nat.mod_one,Nat.add_zero] using outcome
  · obtain ⟨eqU,eqV,guarded⟩:=sides.2 (Nat.lt_of_not_ge h)
    have shape : z=⟨r.u,r.v+2^15*D⟩:=SkywalkNat.State.ext eqU.symm eqV
    have short : r.u<V := by dsimp [r];(clear * - h eqU; omega)
    have rodd : r.v%2=1 := by change z.v=r.v+32768*D at eqV;(clear * - odd eqV; omega)
    have dcap := (right_digit17 15 r.v r.u V guarded rodd short (by simpa only [Nat.add_comm r.v r.u] using bounds.1) (by simpa only [Nat.add_comm r.v r.u] using bounds.2)).1
    change total (step^[15] r)/(2^(wait 15 r.u)*V)=0 ∨ total (step^[15] r)/(2^(wait 15 r.u)*V)=1 ∨ total (step^[15] r)/(2^(wait 15 r.u)*V)=2 at dcap
    rw [Nat.mul_comm (2^_) V,←Nat.div_div_eq_div_mul] at dcap
    have room : H-1+total (step^[15] r)/V/2^(wait 15 r.u)<2^w := by change H+1<2^w at enough;(clear * - hH dcap enough; omega)
    have outcome:=HighBankSum.right17 15 r.v r.u H w b (by decide) guarded rodd short (by simpa only [Nat.add_comm r.v r.u] using bounds.1) (by simpa only [Nat.add_comm r.v r.u] using bounds.2) hH room
    rw [←shape] at outcome
    have waits : wait 15 z.u=wait 15 r.u := congrArg (wait 15) eqU.symm
    simpa only [if_neg h,decide_eq_false h,Bool.not_false,Bool.true_and,waits] using outcome


theorem near_result (b : Nat) (z : SkywalkNat.State) (close : ¬ Shadow.far b 15 z) :
    reduced b 15 z=z ∧ total (step^[15] z)/2^b<2^17 := by
  refine ⟨by simp [reduced,close],?_⟩
  have lt : (z.u+z.v)/limb b 15<2 := Nat.lt_of_not_ge close
  have lim := (Nat.div_lt_iff_lt_mul (by unfold limb;positivity)).mp lt
  rw [scale] at lim
  have noninc := iter_sum_nonincrease 15 z
  apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
  dsimp only [total]
  (clear * - lim noninc; omega)

end ECDSAAdd.Entrant.StairPacket.LeaveShadowRails

end

section

namespace ECDSAAdd.Entrant.StairPacket
open Arithmetic MappedCompressed IntegerPacket ArchivePortAction StairArchiveRaw StairArchiveTrace SkywalkRails Partial
set_option maxRecDepth 30000
set_option maxHeartbeats 3500000
set_option exponentiation.threshold 1024
attribute [local irreducible] run

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.ready_after_head
def physicalCells (j:Fin 26) (s:State) := readCells (shape j) 0 15 (mappedBasis j s.basis)

/-- The previous fifteen native records plus the three real flags written by Leave.
The codec row is derived from these fields. -/
structure PastFacts (j:Fin 26) (rawPorts:ArchivePortAction.Ports) (b:Nat) (z:SkywalkNat.State)
    (g sign cross:Bool) (s:State) : Prop where
  records : physicalCells j s=SkywalkTrace.trace 15 (encode g sign z.u z.v)
  far : s.basis (rawPorts 20)=decide (Shadow.far b 15 z)
  suffix : s.basis (rawPorts 21)=(decide (Shadow.far b 15 z) && afterFlags (decide (z.v<z.u)) ((physicalCells j s).take 5))
  crossed : s.basis (rawPorts 22)=(decide (Shadow.far b 15 z) && cross)

namespace NativePack240
open ArchiveBoundary240
end NativePack240
namespace NativePack255
open ArchiveBoundary255
end NativePack255

namespace NativeJ
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
/-! The head of block `j`'s window (`2 ≤ j ≤ 19`): enter, the routed first tick, the pack, then the archive
of block `j-1` read from `j-1`'s records. The archive scratch must be clean after the pack (`scratch`); for
`j ≤ 13` this follows from the rails (`scratch_rails`), later blocks need D2's invariant. -/

/-- Interval form of `firstUnchanged`: the window wire is the previous-tick wire or off tick 0's ports. -/
def FirstFree (j : Fin 26) (r : Wire) : Prop :=
  r=start j+15 ∨ ¬(r=start j+1044 ∨ (start j+16≤r ∧ r≤start j+sbP (start j)+35) ∨ (786≤r ∧ r≤sbP (start j)+804) ∨
    (1556≤r ∧ r≤sbP (start j)+1573))
instance (j : Fin 26) (r : Wire) : Decidable (FirstFree j r) := by unfold FirstFree; infer_instance
end NativeJ

end ECDSAAdd.Entrant.StairPacket

end

section

namespace ECDSAAdd.Entrant.StairPacket.ParkEndpoint
open Arithmetic MappedCompressed Portal270Flag
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 1024
end ECDSAAdd.Entrant.StairPacket.ParkEndpoint

end

section

namespace ECDSAAdd.Entrant.StairPacket.LeaveSelector
open IntegerHigh SkywalkNat Shadow HighBankSum

def actualMode (b : Nat) (z : SkywalkNat.State) := farMode (decide (far b 15 z)) (decide (2^b≤z.u)) z.u
def place (b : Nat) (z : SkywalkNat.State) := if 2^b≤z.u then 0 else wait 15 z.u

theorem modeKey (b : Nat) (z : SkywalkNat.State) (f : far b 15 z) :
    key (actualMode b z)=place b z ∧ right (actualMode b z)= !decide (2^b≤z.u) ∧ enabled (actualMode b z)=true := by
  by_cases h : 2^b≤z.u <;> simp [actualMode,farMode,ofFlags,key,place,right,enabled,f,h]

end ECDSAAdd.Entrant.StairPacket.LeaveSelector

end

section

namespace ECDSAAdd.Entrant.StairPacket
open Arithmetic MappedCompressed IntegerPacket SkywalkRails EnterProof Partial
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 1024
attribute [local irreducible] run unrouted
theorem unmask (P Q:Program) (tags:List Wire) (a:∀q∈tags,q∉wires P) (b:∀q∈tags,q∉wires Q)
    (s:State) (m n:List Bool) (undo:run Q n (run P m (eraseSites tags s))=eraseSites tags s) :
    run Q n (run P m s)=s := by
  rw [erase_run _ P a,erase_run _ Q b] at undo
  apply congrArg₂ State.mk (congrArg State.phase undo)
  funext q
  by_cases h:q∈tags
  · exact (run_preserves_outside Q n _ _ (b _ h)).trans (run_preserves_outside P m s _ (a _ h))
  · simpa [eraseSites,h] using congrArg (fun x:State=>x.basis q) undo
namespace NativePack240
open ArchiveBoundary240
end NativePack240
namespace NativePack255
open ArchiveBoundary255
end NativePack255

namespace NativeJ
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
end NativeJ

namespace NativeFirstJ
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
/-! First-form head (par-c2): the first block's five pre-window letters are legal from the stock stage, and its
window runs from the portal's cut (dadon's `NativePack225.original_legal/history_from_stock`). -/
end NativeFirstJ

end ECDSAAdd.Entrant.StairPacket

end

section

namespace ECDSAAdd.Entrant.StairPacket.ParkEndpoint
open Arithmetic MappedCompressed
set_option maxRecDepth 30000
set_option maxHeartbeats 2500000
end ECDSAAdd.Entrant.StairPacket.ParkEndpoint

end

section

namespace ECDSAAdd.Entrant.StairPacket.LeavePendingHistory
open StairArchiveTrace LeaveSelector IntegerHigh

theorem traceFlags (u : Bool) (xs : List (Bool×Bool)) (n : Nat) (ok : chain u xs) :
    afterFlags u (xs.take n)=(u || (xs.take n).any Prod.snd) := by
  induction n generalizing u xs with
  | zero => simp [afterFlags]
  | succ n ih =>
    cases xs with
    | nil => simp [afterFlags]
    | cons x xs =>
      change afterFlags (u || !x.1) (xs.take n)=_
      rw [ih _ _ ok.2]
      simp only [List.take_succ_cons,List.any_cons,ok.1]
      cases u <;> cases x.1 <;> simp

theorem initialTrue (xs : List (Bool×Bool)) (ok : chain true xs) (n : Nat) :
    (xs.take n).any Prod.snd=false := by
  induction n generalizing xs with
  | zero => simp
  | succ n ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      simp only [List.take_succ_cons,List.any_cons,ok.1,Bool.not_true,Bool.false_and,Bool.false_or]
      exact ih _ (by simpa only [Bool.true_or] using ok.2)

theorem firstBits (xs : List Bool) (n : Nat) (hn : n≤xs.length) :
    (xs.take n).any id=decide (xs.idxOf true<n) := by
  induction n generalizing xs with
  | zero => simp
  | succ n ih =>
    cases xs with
    | nil => simp at hn
    | cons x xs =>
      cases x <;> simp [ih xs (by simpa using hn)]

/-- In far mode the pending suffix flag records the orientation after five
    events. Erasing the previous orientation uses precisely the same event bits. -/
theorem flags (u : Bool) (xs : List (Bool×Bool)) (ok : chain u xs) (len : 5≤xs.length)
    (w : Fin 16) (index : u=false → (xs.map Prod.snd).idxOf true=w.val) :
    let k:=ofFlags true u w
    nearby k=afterFlags u (xs.take 5) ∧ (u ^^ (nearby k && !((xs.take 5).any Prod.snd)))=false := by
  have word:=firstBits (xs.map Prod.snd) 5 (by simpa using len)
  rw [←List.map_take,List.any_map] at word
  change (xs.take 5).any Prod.snd=decide ((xs.map Prod.snd).idxOf true<5) at word
  cases u with
  | true =>
    simp only [traceFlags true xs 5 ok,initialTrue xs ok 5]
    simp [ofFlags,nearby,enabled,key]
  | false =>
    rw [index rfl] at word
    simp only [traceFlags false xs 5 ok,word]
    simp [ofFlags,nearby,enabled,key]


theorem firstExchangeIndex (xs : List (Bool×Bool)) (k : Nat) (bound : k≤xs.length)
    (read : ∀i (h:i<xs.length),i≤k → xs[i].2=decide (i=k)) :
    (xs.map Prod.snd).idxOf true=k := by
  induction xs generalizing k with
  | nil => simp at bound; simp [bound]
  | cons p ps ih =>
    cases k with
    | zero =>
      have first:=read 0 (by simp) (by (clear * -; omega))
      have on:p.2=true:=by simpa using first
      simp [on]
    | succ k =>
      have first:p.2=false:=by simpa using read 0 (by simp) (by (clear * -; omega))
      have rest:=ih k (by simpa using bound) (fun i h early=>by
        simpa only [List.getElem_cons_succ,Nat.succ.injEq] using read (i+1) (by simpa using h) (by (clear * - early; omega)))
      simp [first,rest]


theorem pending (f u : Bool) (xs : List (Bool×Bool)) (w : Fin 16) (len : xs.length=15)
    (ok : f=true → chain u xs)
    (read : f=true → u=false → ∀i (h:i<xs.length),i≤w.val → xs[i].2=decide (i=w.val)) :
    let n:=nearby (ofFlags f u w)
    n=(f && afterFlags u (xs.take 5)) ∧
      ((f && u) ^^ (n && !(xs.take 5).any Prod.snd))=false := by
  cases f with
  | false => simp [nearby,ofFlags,enabled]
  | true =>
    have b : w.val≤xs.length := by rw [len];have h:=w.isLt;(clear * - h; omega)
    exact flags u xs (ok rfl) (by omega) w (fun off => firstExchangeIndex xs w.val b (read rfl off))

end ECDSAAdd.Entrant.StairPacket.LeavePendingHistory

end

section

namespace ECDSAAdd.Entrant.StairPacket.ParkEndpoint
open Arithmetic MappedCompressed
set_option maxRecDepth 30000
set_option maxHeartbeats 2500000
attribute [local irreducible] run
theorem dormant (i:Nat) (d:Bool) (seed p:Nat) (raw:State) (q:Wire)
    (stage:Rolling1588.Integer.Stage base d seed p i raw.basis)
    (outside:q∉wires (Rolling1588.Integer.encodePrefix base d i))
    (inHigh:q∈(W.compactSkywalkSignPoolB base i).released) : raw.basis q=false := by
  obtain ⟨s,hs,eq⟩:=stage
  have clean:(W.compactSkywalkSignPoolB base i).Clean s.basis:=hs.2.2
  rw [eq,run_preserves_outside _ _ s q outside]
  exact clean q inHigh
theorem above_history (i:Nat) (lim:i≤512) (d:Bool) (q:Nat)
    (q0:i+16<q) (q1:q<1044) : q∉wires (Rolling1588.Integer.encodePrefix base d i):=by
  rw [Rolling1588.Integer.prefix_support_eq]
  intro mem
  obtain ⟨j,where',side⟩:=StackOB5Base.encodePrefix_mem i lim _ mem
  change q=j+16 at where'
  omega
/-- window390: the released wires of the stock B rail at tick `i` are exactly `bTop(i)+1 .. 1043`. -/
theorem released_mem (i q : Nat) (lo : 257 ≤ i) (hi : i ≤ 509) (ql : 1299 - i ≤ q) (qh : q ≤ 1043) :
    q ∈ (W.compactSkywalkSignPoolB base i).released := by
  have hw : W.narrowSkywalkRouteWidth i = 513 - i := by unfold W.narrowSkywalkRouteWidth; (clear * - lo hi; omega)
  show q ∈ (wireBlock base 770 258).drop (W.narrowSkywalkRouteWidth i)
  rw [hw, W.wireBlock_drop]
  unfold wireBlock
  exact List.mem_map.mpr ⟨q - 16, List.mem_range'_1.mpr ⟨by omega, by omega⟩, by show q - 16 + 16 = q; (clear * - lo hi ql qh; omega)⟩
/-- window390, generic `clear_dest`: every B-rail wire above the rail top is clean in the stock stage at tick `i`. -/
theorem clear_above (i : Nat) (lo : 257 ≤ i) (hi : i ≤ 509) (d : Bool) (seed p : Nat) (raw : State)
    (stage : Rolling1588.Integer.Stage base d seed p i raw.basis) (q : Nat) (ql : 1299 - i ≤ q) (qh : q ≤ 1043) :
    raw.basis q = false :=
  dormant i d seed p raw q stage (above_history i (by (clear * - lo hi; omega)) d q (by (clear * - lo hi ql; omega)) (by (clear * - qh; omega))) (released_mem i q lo hi ql qh)

end ECDSAAdd.Entrant.StairPacket.ParkEndpoint

end

section

namespace ECDSAAdd.Entrant.StairPacket.EndTick
open Arithmetic MappedCompressed Secp256k1
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
def L:=W.compactSkywalkTickLayout base 270
end ECDSAAdd.Entrant.StairPacket.EndTick

end

section

namespace ECDSAAdd.Entrant.StairPacket
open Arithmetic
end ECDSAAdd.Entrant.StairPacket

end

section

namespace ECDSAAdd.Entrant.StairPacket.EndTick
open Arithmetic Secp256k1 MappedCompressed
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
attribute [local irreducible] run
end ECDSAAdd.Entrant.StairPacket.EndTick

end

section

namespace ECDSAAdd.Entrant.StairPacket.EndTick
open Arithmetic Secp256k1 MappedCompressed
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 1024
attribute [local irreducible] run
end ECDSAAdd.Entrant.StairPacket.EndTick

end

section

namespace ECDSAAdd.Entrant.StairPacket.EndTick
open Arithmetic MappedCompressed Secp256k1
attribute [local irreducible] run
set_option maxRecDepth 30000
set_option maxHeartbeats 3500000
end ECDSAAdd.Entrant.StairPacket.EndTick

end
end
-- ==== end PrizeTail227303371 ====

-- ==== begin PrizeTail10d9efffc.a ====
section

section

namespace ECDSAAdd.Entrant.StairPacket
open Arithmetic ArchivePortAction StairArchiveIntegerHook
set_option maxRecDepth 20000
set_option maxHeartbeats 2500000
namespace ArchiveBoundary240
end ArchiveBoundary240
namespace ArchiveBoundary255
end ArchiveBoundary255
namespace ArchiveBoundary270
end ArchiveBoundary270

namespace ArchiveJ
open Partial
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
end ArchiveJ

end ECDSAAdd.Entrant.StairPacket

end

section

namespace ECDSAAdd.Entrant.StairPacket.EndTick
open Arithmetic MappedCompressed IntegerPacket
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000
attribute [local irreducible] run
def readOnly (q:Wire) := OB5.sig 270 q∉L.wires ∨ q=285
instance (q:Wire) : Decidable (readOnly q) := by unfold readOnly;infer_instance
end ECDSAAdd.Entrant.StairPacket.EndTick

end

section

namespace ECDSAAdd.Entrant.StairPacket.FlipAudit
open Arithmetic
end ECDSAAdd.Entrant.StairPacket.FlipAudit

end

section

namespace ECDSAAdd.Entrant.StairPacket.LeaveBankEnvelope
open SkywalkNat

/-- After the first tick the true sum fits within one and a half input rails.
    This gives the signed high-bank increment room for the possible increment. -/
theorem after_first (x y B : Nat) (hx : x≤B) (hy : y≤B) (k : Nat) :
    let z := step^[k+1] (init x y)
    z.u+z.v ≤ B+B/2 := by
  dsimp only
  rw [Function.iterate_succ_apply]
  apply (iter_sum_nonincrease _ _).trans
  unfold step init
  split_ifs <;> dsimp only at * <;> omega

end ECDSAAdd.Entrant.StairPacket.LeaveBankEnvelope

end

section

namespace ECDSAAdd.Entrant.StairPacket.LeaveCompanion
open Arithmetic

theorem thresholdBit (x h : Nat) (positive:0<h) :
    (x/h).testBit 0=decide (h≤x%(2*h)) := by
  have d : (x%(2*h))/h=(x/h)%2 := by
    rw [Nat.mul_comm 2 h,Nat.mod_mul_right_div_self]
  have limited := Nat.mod_lt (x/h) (by decide : 0<2)
  have one : ((x/h)%2=1) ↔ h≤x%(2*h) := by
    rw [←d]
    have iff : 1≤(x%(2*h))/h ↔ 1*h≤x%(2*h) := Nat.le_div_iff_mul_le positive
    simp only [one_mul] at iff
    omega
  simp [Nat.testBit_eq_decide_div_mod_eq,one]

theorem borrowBit (half u v sign : Nat) (pos:0<half) :
    (((u-sign)/half).testBit 0 && !((u+v)/half).testBit 0).toNat =
      upperBorrow half u v sign := by
  rw [thresholdBit _ _ pos,thresholdBit _ _ pos]
  unfold upperBorrow
  split_ifs with h <;> simp_all

end ECDSAAdd.Entrant.StairPacket.LeaveCompanion

end

section

namespace ECDSAAdd.Entrant.StairPacket.LeaveNoSwap
open Arithmetic PortalAnd

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveNoSwap.block
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveNoSwap.action
end ECDSAAdd.Entrant.StairPacket.LeaveNoSwap

end

section

namespace ECDSAAdd.Entrant.StairPacket.LeaveReadoutFrame

def destination : Instr → Wire
  | .X q | .CX _ q | .CCX _ _ q | .measureX q _ _ => q

theorem preserved (p : Program) (s : State) (m : List Bool) (q : Wire)
    (safe : q∉p.map destination) : (run p m s).basis q=s.basis q := by
  induction p generalizing s m with
  | nil => rfl
  | cons i p ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at safe
    obtain ⟨ne,unwritten⟩:=safe
    cases i <;> simp only [run] <;> rw [ih _ _ unwritten] <;>
      simp only [destination] at ne <;> simp [measureAndCorrect,writeBit,ne]

end ECDSAAdd.Entrant.StairPacket.LeaveReadoutFrame

end

section

namespace ECDSAAdd.Entrant.StairPacket.PortalValues
open Arithmetic
theorem signedWords (L:SkywalkIntegerLayout) (g sg:Bool) (u v:Nat) (s:BasisState)
    (a:signedRegValue L.a s=(SkywalkRails.encode g sg u v).a)
    (b:signedRegValue L.b s=(SkywalkRails.encode g sg u v).b) (g0:s L.previous=g) :
    let e:=negative sg u
    s L.previous=g ∧ (s L.aSign ^^ s L.bSign)=e ∧
    regValue (wordPos L g) s=u+v ∧
    regValue (wordSigned L g) (fun q=>s q ^^ e)=u-e.toNat := by
  have orient (lo:List Wire) (sign:Wire) (signed:signedRegValue (lo++[sign]) s=SkywalkRails.signed sg u) :
      s sign=negative sg u ∧ regValue (lo++[sign]) (fun q=>s q ^^ negative sg u)=u-(negative sg u).toNat := by
    have h:=full lo sign s _ signed
    have n:SkywalkRails.neg (SkywalkRails.signed sg u)=negative sg u := by
      cases sg <;> simp [SkywalkRails.neg,SkywalkRails.signed,negative]
    have r:s sign=negative sg u:=h.1.trans n
    rw [r] at h
    have mag:(SkywalkRails.signed sg u).natAbs=u:=by cases sg <;> simp [SkywalkRails.signed]
    exact ⟨r,by simpa only [mag] using h.2⟩
  cases g with
  | false =>
    change signedRegValue ((L.a0::L.aMid)++[L.aSign]) s=(u:Int)+v at a
    change signedRegValue ((L.b0::L.bMid)++[L.bSign]) s=SkywalkRails.signed sg u at b
    obtain ⟨p0,pv⟩:=positive _ _ s (u+v) (by simpa only [Nat.cast_add] using a)
    obtain ⟨s0,sv⟩:=orient _ _ b
    exact ⟨g0,by rw [p0,s0,Bool.false_xor],pv,sv⟩
  | true =>
    change signedRegValue ((L.a0::L.aMid)++[L.aSign]) s=SkywalkRails.signed sg u at a
    change signedRegValue ((L.b0::L.bMid)++[L.bSign]) s=(u:Int)+v at b
    obtain ⟨p0,pv⟩:=positive _ _ s (u+v) (by simpa only [Nat.cast_add] using b)
    obtain ⟨s0,sv⟩:=orient _ _ a
    exact ⟨g0,by rw [s0,p0,Bool.xor_false],pv,sv⟩


-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.PortalValues.scanRouted
end ECDSAAdd.Entrant.StairPacket.PortalValues

end

section

namespace ECDSAAdd.Entrant.StairPacket.LeaveSelector
open Arithmetic

def refs : Expr → List Wire
  | .bit _ => []
  | .wire w => [w]
  | .both a b | .xor a b => refs a++refs b

theorem readAgree (e:Expr) (u v:BasisState) (agree:∀q∈refs e,u q=v q) : e.read u=e.read v := by
  induction e with
  | bit => rfl
  | wire w => exact agree _ (by simp [refs])
  | both a b ih jh =>
    exact congrArg₂ Bool.and (ih (fun q h=>agree q (List.mem_append_left _ h))) (jh (fun q h=>agree q (List.mem_append_right _ h)))
  | xor a b ih jh =>
    exact congrArg₂ Bool.xor (ih (fun q h=>agree q (List.mem_append_left _ h))) (jh (fun q h=>agree q (List.mem_append_right _ h)))

theorem simOutside (os:List Op) (v:Sym) (q:Nat) (off:q∉os.map Op.dst) : sim os v q=v q := by
  induction os generalizing v with
  | nil => rfl
  | cons o os ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at off
    change sim os (symbolic o v) q=_
    rw [ih _ off.2]
    simp [symbolic,off.1]

theorem postOutside (p:Ports) (os:List Op) (k:Mode) (q:Nat)
    (free:q<1559 ∨ 1597<q) (off:q≠p.crossing → q≠p.near → q∉os.map Op.dst) :
    post p os false k q=.wire q := by
  by_cases flags : q=p.crossing ∨ q=p.near
  · simp [post,flags]
  · have both := not_or.mp flags
    have h0:q≠1559:=by omega
    have h1:q≠1560:=by omega
    have h2:¬(1561≤q ∧ q≤1575):=by (clear * - free off flags both h0 h1; omega)
    have h3:¬(1576≤q ∧ q≤1597):=by omega
    simp [post,show q≠1597 by omega,simOutside _ _ _ (off both.1 both.2),start,h0,h1,h2,h3,both.1,both.2]

def cleared (v:BasisState) (q:Nat) := if 1559≤q ∧ q≤1597 then false else v q

theorem retiredBasis (p:Ports) (k:Mode) (v:BasisState)
    (far1:1597<p.crossing) (far2:1597<p.near) :
    clearKey (fun q=>(restored p false k q).read v)=cleared v := by
  funext q
  change Nat at q
  by_cases lo : 1559≤q ∧ q≤1575
  · simp [cleared,clearKey,lo,show 1559≤q ∧ q≤1597 by omega]
  by_cases hi : 1576≤q ∧ q≤1597
  · simp [cleared,clearKey,restored,start,hi,show 1559≤q ∧ q≤1597 by (clear * - hi; omega),
      show q≠1559 by omega,show q≠1560 by omega,show ¬(1561≤q ∧ q≤1575) by (clear * - hi; omega),
      (Nat.lt_of_le_of_lt hi.2 far1).ne,(Nat.lt_of_le_of_lt hi.2 far2).ne,Expr.read]
  · by_cases flags:q=p.crossing ∨ q=p.near
    · simp [cleared,clearKey,lo,restored,flags,show ¬(1559≤q ∧ q≤1597) by omega,Expr.read]
    · have both:=not_or.mp flags
      simp [cleared,clearKey,lo,restored,start,hi,show ¬(1559≤q ∧ q≤1597) by omega,
        show q≠1559 by omega,show q≠1560 by omega,show ¬(1561≤q ∧ q≤1575) by omega,both.1,both.2,Expr.read]

end ECDSAAdd.Entrant.StairPacket.LeaveSelector

end

section

namespace ECDSAAdd.Entrant.StairPacket.LeaveSelector
open Arithmetic RecordedQuantum HighBankFirstHit IntegerHigh

set_option maxHeartbeats 1500000

theorem allSites (p : Ports) (far u : Wire) (inv : Bool) (ops : List Op) (sw : Nat→Wire)
    (layout : Layout 1560 sw tags 0 15) (apart : ∀i<15,sw i≠1559 ∧ sw i≠1560)
    (s : State) (m : List Bool) (v : BasisState) (small : Nat)
    (fa : far≠1559) (fb : far≠1560) (a : s.basis 1559=false) (b : s.basis 1560=false)
    (k : Mode) (mode : k=farMode (s.basis far) (s.basis u) small)
    (input : ∀q,q≠1559 → q≠1560 → s.basis q=(before p inv k q).read v)
    (exchanges : right k=true → ∀i<15,i≤key k → s.basis (sw i)=decide (i=key k))
    :
    run (withHits far u inv sw (ops.map Op.enter)) m s=
      ⟨s.phase,fun q=>(sim ops (start p inv k) q).read v⟩ := by
  let fp := (flagOps far u inv).map Op.enter
  let hp := putAll 1560 sw tags 0 15
  let t := run fp m s
  let m' := m.drop (measurementCount fp)
  let r := run hp m' t
  let m'' := m'.drop (measurementCount hp)
  have init := initialized p inv far u s v m small fa fb a b (mode ▸ input)
  change t.phase=s.phase ∧ ∀q,t.basis q=(before p inv (farMode _ _ _) q).read v at init
  rw [←mode] at init
  have ex (on : right k=true) (i : Nat) (hi : i<15) (early : i≤key k) :
      t.basis (sw i)=decide (i=key k) := by
    obtain ⟨l,w⟩:=apart i hi
    dsimp only [t,fp]
    rw [flag_prepare _ _ _ _ _ fa fb a b]
    simpa [flagUpdate,l,w] using exchanges on i hi early
  have hh:=hits_ready p inv k sw layout t v m' init.2 ex
  have words := interpreted v ops (start p inv k)
  have bases : (fun q => (start p inv k q).read v)=r.basis := (funext hh.2).symm
  rw [bases] at words
  simp only [withHits,run_append,run_take]
  change run (ops.map Op.enter) m'' r=_
  rw [enter_run]
  exact congrArg₂ State.mk (hh.1.trans init.1) words.symm

end ECDSAAdd.Entrant.StairPacket.LeaveSelector

end

section

namespace ECDSAAdd.Entrant.StairPacket.LeaveShadowRails
open SkywalkNat Shadow HighBankSum

theorem min_step (z : SkywalkNat.State) : min (step z).u (step z).v≤min z.u z.v := by
  unfold step
  split_ifs <;> (try dsimp only) <;> omega

theorem min_iter (k : Nat) (z : SkywalkNat.State) : min (step^[k] z).u (step^[k] z).v≤min z.u z.v := by
  induction k with
  | zero => exact le_refl _
  | succ k ih => rw [Function.iterate_succ_apply'];exact (min_step _).trans ih

theorem inputFit (b : Nat) (z : SkywalkNat.State) (small : min z.u z.v<2^b) :
    let a:=step^[15] (reduced b 15 z)
    min a.u a.v<2^b ∧ (a.u+a.v)/2^b<2^18 := by
  let r:=reduced b 15 z
  have rsmall : min r.u r.v<2^b := by
    unfold r reduced
    split_ifs <;> (try dsimp only) <;> omega
  have upper : r.u+r.v<2*limb b 15 := by
    by_cases f : far b 15 z
    · exact (represented b 15 z small f).2.2
    · have low : (z.u+z.v)/limb b 15<2 := Nat.lt_of_not_ge f
      simpa only [r,reduced,if_neg f] using (Nat.div_lt_iff_lt_mul (by unfold limb;positivity)).mp low
  dsimp only
  refine ⟨lt_of_le_of_lt (min_iter 15 r) rsmall,?_⟩
  have noninc:=iter_sum_nonincrease 15 r
  apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos b)).mpr
  change (step^[15] r).u+(step^[15] r).v<_
  rw [scale,pow_succ] at upper
  (clear * - upper noninc; omega)

end ECDSAAdd.Entrant.StairPacket.LeaveShadowRails

end

section

namespace ECDSAAdd.Entrant.StairPacket.LeaveTraceHistory
open SkywalkNat SkywalkRails IntegerHigh LeaveSelector StairArchiveTrace

theorem flags (b : Nat) (z : SkywalkNat.State) : actualMode b z =
    farMode (decide (Shadow.far b 15 z)) (decide (Shadow.far b 15 z) && decide (2^b≤z.u)) z.u := by
  by_cases f : Shadow.far b 15 z <;> simp [actualMode,farMode,ofFlags,f]

theorem orient (b : Nat) (z : SkywalkNat.State) (small : min z.u z.v < 2^b) (far : Shadow.far b 15 z) :
    decide (2^b≤z.u)=decide (z.v<z.u) := by
  have rail:=LeaveShadowRails.rail b z small far
  by_cases lhs : 2^b≤z.u
  · have hv : z.v<2^b := by (clear * - small rail lhs; omega)
    simp [lhs,show z.v<z.u by omega]
  · obtain ⟨u,v,guarded⟩:=rail.2 (by omega)
    have g : (Shadow.reduced b 15 z).u < guard 15 (Shadow.reduced b 15 z).u := guard_gt 14 _
    simp [lhs,show ¬z.v<z.u by omega]

theorem certifiedChain (b : Nat) (z : SkywalkNat.State) (g s : Bool)
    (small : min z.u z.v < 2^b) (odd : z.v%2=1) (far : Shadow.far b 15 z) :
    chain (decide (2^b≤z.u)) (SkywalkTrace.trace 15 (encode g s z.u z.v)) := by
  rw [orient b z small far]
  exact signed (Shadow.represented b 15 z small far).1 g s (by (clear * - odd; omega)) odd

theorem swapLetters {k : Nat} {z t : SkywalkNat.State} (h : Rel k z t)
    (g s : Bool) (odd : z.v%2=1) :
    (SkywalkTrace.trace k (encode g s z.u z.v)).map Prod.snd =
      (letters k t).map (fun a => decide (a=2)) := by
  induction k generalizing z t g s with
  | zero => rfl
  | succ k ih =>
    have pos : 0<z.v := by omega
    obtain ⟨eq,tail⟩:=advance h
    simp only [SkywalkTrace.trace,letters,List.map_cons,recorded z g s pos odd (different h).1,eq,
      SkywalkTrace.next,step_reencode g s z pos odd]
    exact congrArg (_ :: ·) (ih tail _ _ (step_v_odd_pos z pos odd).2)

theorem firstSwap (b : Nat) (z : SkywalkNat.State) (g s : Bool)
    (small : min z.u z.v < 2^b) (odd : z.v%2=1) (far : Shadow.far b 15 z)
    (side : decide (2^b≤z.u)=false) :
    let xs:=SkywalkTrace.trace 15 (encode g s z.u z.v)
    ∀ i (hi : i<xs.length), i≤wait 15 z.u → xs[i].2=decide (i=wait 15 z.u) := by
  let xs:=SkywalkTrace.trace 15 (encode g s z.u z.v)
  let r:=Shadow.reduced b 15 z
  have h:= (LeaveShadowRails.rail b z small far).2 (Nat.lt_of_not_ge (of_decide_eq_false side))
  have eq : r=⟨z.u,r.v⟩:=SkywalkNat.State.ext h.1 rfl
  have guard : IntegerHigh.guard 15 z.u≤r.v:=h.1 ▸ h.2.2
  have tape:=swapLetters (Shadow.represented b 15 z small far).1 g s odd
  change xs.map Prod.snd=(letters 15 r).map _ at tape
  rw [eq] at tape
  let v : BasisState:=fun q => (xs[q]?.getD (false,false)).2
  have raw:=raw_exchange r.v z.u guard v id (by
    intro i
    have hi : i.val<xs.length := by simpa only [xs,SkywalkTrace.trace_length] using i.isLt
    have bit:=congrArg (fun a : List Bool => a[i.val]?) tape
    have len := congrArg List.length tape
    simp only [List.length_map] at len
    have hi2 : i.val < (letters 15 ⟨z.u,r.v⟩).length := len ▸ hi
    simpa [v, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi2] using bit)
  dsimp only
  intro i hi early
  change i<xs.length at hi
  have idx : i<15 := by simpa only [xs,SkywalkTrace.trace_length] using hi
  simpa only [v,id_eq,List.getElem?_eq_getElem hi,Option.getD_some] using raw i idx early

end ECDSAAdd.Entrant.StairPacket.LeaveTraceHistory

end

section

namespace ECDSAAdd.Entrant.StairPacket.LeaveTraceLetters
open IntegerHigh SkywalkNat SkywalkRails

theorem parity (k : Nat) (z : SkywalkNat.State) (g s : Bool) (odd : z.v % 2 = 1) :
    (SkywalkTrace.trace k (encode g s z.u z.v)).map (fun pair => !pair.1) =
      oddBits (letters k z) := by
  induction k generalizing z g s with
  | zero => rfl
  | succ k ih =>
    have pos : 0 < z.v := by omega
    have bit := (SkywalkTrace.code_classified g s z pos odd).1
    have tail := (step_v_odd_pos z pos odd).2
    simp only [SkywalkTrace.trace, List.map_cons, letters, oddBits]
    rw [bit, SkywalkTrace.next, step_reencode g s z pos odd]
    congr 1
    · by_cases even : z.u%2=0 <;> by_cases lt : z.u<z.v <;> simp [letter,even,lt]
    · exact ih _ _ _ tail

end ECDSAAdd.Entrant.StairPacket.LeaveTraceLetters

end

section

namespace ECDSAAdd.Entrant.StairPacket
open Arithmetic MappedCompressed IntegerPacket ArchivePortAction
attribute [local irreducible] run skywalkIntegerTick skywalkIntegerUntick
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.tickSites
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.spanSites
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.route_sites
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.route_outside
def oldRange (t q:Nat) : Prop := (16≤q ∧ q+2≤16+t) ∨ (1044≤q ∧ q+2≤1044+t)
instance (t q:Nat) : Decidable (oldRange t q):=by unfold oldRange;infer_instance
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.old_clear
end ECDSAAdd.Entrant.StairPacket

end

section

namespace ECDSAAdd.Entrant.StairPacket.SavedHigh
open Arithmetic MappedCompressed EnterProof PortalValues
set_option maxRecDepth 14000
set_option maxHeartbeats 2500000
theorem mapped (ps:List (Wire×Wire)) (a b:Wire×Wire→Wire) (s t:BasisState) (eq:∀p∈ps,s (a p)=t (b p)) :
    regValue (ps.map a) s=regValue (ps.map b) t:=by
  induction ps with
  | nil=>rfl
  | cons p ps ih=>
    have head:=eq p (by simp)
    have tail:=ih (fun v h=>eq v (by simp [h]))
    change (if s (a p) then 1 else 0)+2*regValue _ s=(if t (b p) then 1 else 0)+2*regValue _ t
    rw [head,tail]
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.SavedHigh.stored
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.SavedHigh.three
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.SavedHigh.assemble
end ECDSAAdd.Entrant.StairPacket.SavedHigh

end

section

namespace ECDSAAdd.Entrant.StairPacket.SharedSigned
open SkywalkRails IntegerHigh
set_option maxHeartbeats 2500000
theorem step_flags (g s:Bool) (z:SkywalkNat.State) (odd:z.v%2=1) :
    let c:=SkywalkTrace.code (encode g s z.u z.v)
    SkywalkTrace.next (encode g s z.u z.v)=
      encode c.1 (s ^^ c.2) (SkywalkNat.step z).u (SkywalkNat.step z).v:=by
  have hv:0<(z.v:Int):=by omega
  have vo:(z.v:Int)%2=1:=by omega
  rcases z with ⟨a,b⟩
  change 0<(b:Int) at hv
  change (b:Int)%2=1 at vo
  by_cases ev:a%2=0
  · have sh:=step_encode_even g s (a:Int) (b:Int) (by (clear * - ev; linarith)) hv vo (by (clear * - ev; omega))
    simp only [SkywalkTrace.next,SkywalkTrace.code,sh,railsOf,Bool.xor_false]
    by_cases za:a=0
    · subst a;simp [encode,SkywalkNat.step,signed]
    · simp [encode,SkywalkNat.step,za,ev]
  · have sh:=step_encode_odd g s (a:Int) (b:Int) (by (clear * -; omega)) hv vo (by (clear * - ev; omega))
    simp only [SkywalkTrace.next,SkywalkTrace.code,sh,railsOf]
    have nz:a≠0:=by (clear * - ev; omega)
    cases s <;> by_cases ab:b≤a <;> by_cases eq:a=b <;>
      simp_all [SkywalkNat.step,encode,signed] <;> (try split_ifs) <;> (try omega)
    all_goals dsimp only
    all_goals omega

def flags (g s:Bool) : List (Bool×Bool)→Bool×Bool
  | []=>(g,s)
  | c::cs=>flags c.1 (s ^^ c.2) cs
theorem lift (n:Nat) (g s:Bool) (z:SkywalkNat.State) (odd:z.v%2=1) :
    let out:=flags g s (SkywalkTrace.trace n (encode g s z.u z.v))
    SkywalkTrace.next^[n] (encode g s z.u z.v)=
      encode out.1 out.2 (SkywalkNat.step^[n] z).u (SkywalkNat.step^[n] z).v := by
  induction n generalizing z g s with
  | zero=>rfl
  | succ n ih=>
    simp only [Function.iterate_succ_apply,SkywalkTrace.trace,flags,step_flags g s z odd]
    exact ih _ _ _ (SkywalkNat.step_v_odd_pos z (by omega) odd).2
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.SharedSigned.same
end ECDSAAdd.Entrant.StairPacket.SharedSigned

end

section

namespace ECDSAAdd.Entrant.StairPacket
open Arithmetic MappedCompressed

end ECDSAAdd.Entrant.StairPacket

end

section

namespace ECDSAAdd.Entrant.StairPacket.WideReference
open Arithmetic MappedCompressed
/-- The ordinary full-width native steps, before inserting any history encoder. -/
def span (i:Nat) : Nat→Program
  | 0=>[]
  | n+1=>W.compactSkywalkTick base i ++ span (i+1) n
/-- The window's first block: its old cells are the last 5 stock ticks before it, every later block's are the
15 ticks of the block before. Set per tree (dadon 225, +210 bundle 210, full window 90). -/
def firstBlock : Nat := StairPacket.start WindowParams.first
def oldStart (i:Nat) := if i=firstBlock then i-5 else i-15
def oldCount (i:Nat) := if i=firstBlock then 5 else 15
theorem oldStart_first : oldStart firstBlock=firstBlock-5 := if_pos rfl
theorem oldCount_first : oldCount firstBlock=5 := if_pos rfl
theorem oldStart_interior {i:Nat} (h:i≠firstBlock) : oldStart i=i-15 := if_neg h
theorem oldCount_interior {i:Nat} (h:i≠firstBlock) : oldCount i=15 := if_neg h
/-- The logical history cells of the ticks before the block. -/
def oldSites (i:Nat) := (List.range' (oldStart i) (oldCount i)).flatMap fun r=>[base r,base (1028+r)]
/-- The same cells at their physical places in the block's `OB5.sig (i+14)` frame. They equal `oldSites i`
up to order while those cells are fixed (blocks before 270); from 270 on the stock layout has moved the
history cells of ticks 257 and later to `3113-q`. -/
def sites (i:Nat) := (oldSites i).map (OB5.sig (i+14))
/-- The history snapshot comes from this window after its real pack/archive writes. -/
def overlay (i:Nat) (wide history:State) : State :=
  ⟨wide.phase,fun q=>if q∈sites i then history.basis q else wide.basis q⟩
def origin (i:Nat) (raw history:State) : State :=
  overlay i (pullState (OB5.sig (i+14)) (run (span i 15) [] raw)) history
def endRaw (i:Nat) (raw history:State) : State := pullState (OB5.sig (i+14)) (origin i raw history)
theorem endpoint (i:Nat) (limit:i+14≤511) (raw history:State) :
    pullState (OB5.sig (i+14)) (endRaw i raw history)=origin i raw history :=
  OB5.pull_invol _ limit _
theorem outside (i:Nat) (raw history:State) (q:Wire) (h:q∉sites i) :
    (origin i raw history).basis q=(run (span i 15) [] raw).basis (OB5.sig (i+14) q) := by
  simp [origin,overlay,h,pullState]
theorem inside (i:Nat) (raw history:State) (q:Wire) (h:q∈sites i) :
    (origin i raw history).basis q=history.basis q := by simp [origin,overlay,h]
theorem old_cell {i q:Nat} (member:q∈oldSites i) :
    ∃r,oldStart i≤r ∧ r<oldStart i+oldCount i ∧ (q=r+16 ∨ q=r+1044) := by
  obtain ⟨r,hr,he⟩:=List.mem_flatMap.mp member
  have lim:=List.mem_range'_1.mp hr
  refine ⟨r,lim.1,lim.2,?_⟩
  rcases List.mem_cons.mp he with h|h
  · exact Or.inl h
  · right
    have h':=List.mem_singleton.mp h
    change q=1028+r+16 at h'
    (clear * - h'; omega)
theorem old_bound (i:Nat) : oldStart i+oldCount i≤ i+15 := by
  unfold oldStart oldCount
  split_ifs <;> omega
theorem old_window {i:Nat} (lo:15≤ i) : i-15≤oldStart i ∧ oldStart i+oldCount i=i := by
  unfold oldStart oldCount
  split_ifs <;> omega
theorem mem_sites {i:Nat} (bound:i+14≤511) (q:Wire) : q∈sites i ↔ OB5.sig (i+14) q∈oldSites i := by
  unfold sites
  constructor
  · intro h
    obtain ⟨c,hc,e⟩:=List.mem_map.mp h
    rw [←e,OB5.sig_invol _ bound]
    exact hc
  · intro h
    exact List.mem_map.mpr ⟨_,h,OB5.sig_invol _ bound q⟩
/-- Logical old cells come from the snapshot, read through the block's placement (no `Fixed` needed). -/
theorem endRaw_inside_gen (i:Nat) (bound:i+14≤511) (raw history:State) (q:Wire) (member:q∈oldSites i) :
    (endRaw i raw history).basis q=history.basis (OB5.sig (i+14) q) := by
  change (origin i raw history).basis (OB5.sig (i+14) q)=_
  apply inside
  rw [mem_sites bound,OB5.sig_invol _ bound]
  exact member
/-- Every other logical wire is the full-width reference run (no `Fixed` needed). -/
theorem endRaw_outside_gen (i:Nat) (bound:i+14≤511) (raw history:State) (q:Wire) (off:q∉oldSites i) :
    (endRaw i raw history).basis q=(run (span i 15) [] raw).basis q := by
  have invol:=OB5.sig_invol (i+14) bound q
  have out:OB5.sig (i+14) q∉sites i:=by
    rw [mem_sites bound,invol]
    exact off
  change (origin i raw history).basis (OB5.sig (i+14) q)=_
  rw [outside i raw history _ out,invol]
def Earlier (i:Nat) (q:Wire) := ∃r:Nat,r+2≤ i ∧ (q=base r ∨ q=base (1028+r))
def Coherent (i:Nat) (actual reference:State) :=
  actual.phase=reference.phase ∧ ∀q,¬Earlier i q → actual.basis q=reference.basis q
theorem earlier_mono {i j q} (le:i≤j) (h:Earlier i q) : Earlier j q := by
  obtain ⟨r,h,e⟩:=h;exact ⟨r,Nat.le_trans h le,e⟩
theorem away {i q} (hi:i<512) (h:Earlier i q) : q∉(W.compactSkywalkTickLayout base i).wires := by
  obtain ⟨r,lt,e|e⟩:=h
  all_goals subst q;have pos:i≠0:=by omega
  all_goals have width:=W.compactSkywalkTick_width_bounds i hi
  all_goals apply W.compactSkywalkStage_tick_away base i hi base_pool_nodup
  all_goals try simp [skywalkPoolPreviousId,pos]
  all_goals omega
end ECDSAAdd.Entrant.StairPacket.WideReference

end


section

namespace ECDSAAdd.Entrant.StairPacket.EndTick
open Arithmetic MappedCompressed Secp256k1
set_option maxHeartbeats 3500000
set_option maxRecDepth 18000
set_option exponentiation.threshold 1024
attribute [local irreducible] run

end ECDSAAdd.Entrant.StairPacket.EndTick

end

section

namespace ECDSAAdd.Entrant.StairPacket
open Arithmetic MappedCompressed IntegerPacket ArchivePortAction CodecBitSliceVerify
set_option maxRecDepth 30000
set_option maxHeartbeats 4500000
attribute [local irreducible] run
def Kept (ps:Ports) (d:Bool) (row:Nat) (s:State) := ∀i:Fin 16,s.basis (ps ⟨i.val,by (clear * -; omega)⟩)=(get (code d) i.val).testBit row
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.body_keeps
namespace NativePack240
open ArchiveBoundary240
end NativePack240
namespace NativePack255
open ArchiveBoundary255
end NativePack255


end ECDSAAdd.Entrant.StairPacket

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave225Close
open Arithmetic Partial RailPair Leave225Relocated
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

end ECDSAAdd.Entrant.StairPacket.Leave225Close

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave225InputScan
open Partial Arithmetic RailPair PortalValues LeaveReadoutFrame
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
end ECDSAAdd.Entrant.StairPacket.Leave225InputScan

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave225MaskThrough
open Arithmetic Partial LeaveCompanion LeaveCompanion225 LeaveReadoutFrame
set_option maxRecDepth 50000
set_option maxHeartbeats 1000000

end ECDSAAdd.Entrant.StairPacket.Leave225MaskThrough

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave225Selector
open Arithmetic RecordedQuantum HighBankFirstHit LeaveSelector Leave225Hit
set_option maxRecDepth 50000
set_option maxHeartbeats 8000000

end ECDSAAdd.Entrant.StairPacket.Leave225Selector

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave225Readout
open Arithmetic Partial LeaveCompanion225 Leave225OutputPorts LeaveReadoutFrame
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

end ECDSAAdd.Entrant.StairPacket.Leave225Readout

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave225Records
open FlipAudit Arithmetic
set_option maxRecDepth 30000
set_option maxHeartbeats 7000000
end ECDSAAdd.Entrant.StairPacket.Leave225Records

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave225TrueMiddle
open Arithmetic SkywalkNat IntegerHigh Shadow HighBankSum HighBankBarrel
open Leave225Join Leave225Word Leave225High Leave225Barrel Leave225OutputPorts
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

end ECDSAAdd.Entrant.StairPacket.Leave225TrueMiddle

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave240Close
open Arithmetic Partial RailPair Leave240Relocated
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

end ECDSAAdd.Entrant.StairPacket.Leave240Close

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave240InputScan
open Partial Arithmetic RailPair PortalValues LeaveReadoutFrame
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
end ECDSAAdd.Entrant.StairPacket.Leave240InputScan

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave240MaskThrough
open Arithmetic Partial LeaveCompanion LeaveCompanion240 LeaveReadoutFrame
set_option maxRecDepth 50000
set_option maxHeartbeats 1000000

end ECDSAAdd.Entrant.StairPacket.Leave240MaskThrough

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave240Selector
open Arithmetic RecordedQuantum HighBankFirstHit LeaveSelector Leave240Hit
set_option maxRecDepth 50000
set_option maxHeartbeats 8000000

end ECDSAAdd.Entrant.StairPacket.Leave240Selector

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave240Readout
open Arithmetic Partial LeaveCompanion240 Leave240OutputPorts LeaveReadoutFrame
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

end ECDSAAdd.Entrant.StairPacket.Leave240Readout

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave240Records
open FlipAudit Arithmetic
set_option maxRecDepth 30000
set_option maxHeartbeats 7000000
end ECDSAAdd.Entrant.StairPacket.Leave240Records

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave240TrueMiddle
open Arithmetic SkywalkNat IntegerHigh Shadow HighBankSum HighBankBarrel
open Leave240Join Leave240Word Leave240High Leave240Barrel Leave240OutputPorts
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

end ECDSAAdd.Entrant.StairPacket.Leave240TrueMiddle

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave255Close
open Arithmetic Partial RailPair Leave255Relocated
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

end ECDSAAdd.Entrant.StairPacket.Leave255Close

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave255InputScan
open Partial Arithmetic RailPair PortalValues LeaveReadoutFrame
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
end ECDSAAdd.Entrant.StairPacket.Leave255InputScan

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave255MaskThrough
open Arithmetic Partial LeaveCompanion LeaveCompanion255 LeaveReadoutFrame
set_option maxRecDepth 50000
set_option maxHeartbeats 1000000

end ECDSAAdd.Entrant.StairPacket.Leave255MaskThrough

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave255Selector
open Arithmetic RecordedQuantum HighBankFirstHit LeaveSelector Leave255Hit
set_option maxRecDepth 50000
set_option maxHeartbeats 8000000

end ECDSAAdd.Entrant.StairPacket.Leave255Selector

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave255Readout
open Arithmetic Partial LeaveCompanion255 Leave255OutputPorts LeaveReadoutFrame
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

end ECDSAAdd.Entrant.StairPacket.Leave255Readout

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave255Records
open FlipAudit Arithmetic
set_option maxRecDepth 30000
set_option maxHeartbeats 7000000
end ECDSAAdd.Entrant.StairPacket.Leave255Records

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave255TrueMiddle
open Arithmetic SkywalkNat IntegerHigh Shadow HighBankSum HighBankBarrel
open Leave255Join Leave255Word Leave255High Leave255Barrel Leave255OutputPorts
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

end ECDSAAdd.Entrant.StairPacket.Leave255TrueMiddle

end

section

namespace ECDSAAdd.Entrant.StairPacket.LeaveSelector
open Arithmetic RecordedQuantum

theorem beforeFresh (p : Ports) (k : Mode) (v : BasisState)
    (scratch : ∀q:Nat, 1561≤q → q≤1597 → v q=false)
    (cross : v p.crossing=false) (nearbyClean : v p.near=false)
    (q : Wire) (a : q≠1559) (b : q≠1560) :
    v q=(before p false k q).read v := by
  by_cases low : 1561≤q ∧ q≤1575
  · simpa [before,b,low,Expr.read] using scratch q low.1 (Nat.le_trans low.2 (by decide))
  by_cases high : 1576≤q ∧ q≤1597
  · simpa [before,start,a,b,low,high,Expr.read] using scratch q (Nat.le_trans (by decide : 1561≤1576) high.1) high.2
  by_cases c : q=p.crossing
  · subst q
    simpa [before,start,a,b,low,high,Expr.read] using cross
  by_cases n : q=p.near
  · subst q
    simpa [before,start,a,b,low,high,c,Expr.read] using nearbyClean
  simp [before,start,a,b,low,high,c,n,Expr.read]

end ECDSAAdd.Entrant.StairPacket.LeaveSelector

end

section

namespace ECDSAAdd.Entrant.StairPacket.LeaveShadowRails
open SkywalkNat IntegerHigh Shadow HighBankSum

theorem sumFloor (z : SkywalkNat.State) : (z.u+z.v)/2≤total (step z) := by
  unfold total step
  split_ifs <;> (try dsimp only) <;> omega

theorem sumLower (k A : Nat) (z : SkywalkNat.State) (bound : 2^k*A≤total z) :
    A≤total (step^[k] z) := by
  induction k generalizing z with
  | zero => simpa using bound
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    apply ih
    have floor:=sumFloor z
    rw [pow_succ] at bound
    change 2^k*2*A≤z.u+z.v at bound
    rw [show 2^k*2*A=2*(2^k*A) by ring] at bound
    omega

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveShadowRails.terminalRel
/-- The farKey the leave reads: 0 when u is long at the start, else the number of even ticks of the short u. -/
def farKey (b : Nat) (z : SkywalkNat.State) : Nat := if 2^b ≤ z.u then 0 else wait 15 z.u

/-- End states of a far block: the reduced walk plus the shifted gap on the rail that ends long. -/
theorem gapShape (b : Nat) (z : SkywalkNat.State) (small : min z.u z.v < 2^b) (f : far b 15 z) :
    (farKey b z = 15 → (step^[15] z).u = (step^[15] (reduced b 15 z)).u ∧
        (step^[15] z).v = (step^[15] (reduced b 15 z)).v + 2^15*(2^b*(high b 15 z-1))) ∧
    (farKey b z < 15 → (step^[15] z).u = (step^[15] (reduced b 15 z)).u + 2^(farKey b z)*(2^b*(high b 15 z-1)) ∧
        (step^[15] z).v = (step^[15] (reduced b 15 z)).v) := by
  have side := rail b z small f
  by_cases long : 2^b ≤ z.u
  · obtain ⟨rv, fullU, valid⟩ := side.1 long
    have shape : z = ⟨(reduced b 15 z).u+2^15*(2^b*(high b 15 z-1)), (reduced b 15 z).v⟩ :=
      SkywalkNat.State.ext fullU rv.symm
    have result := long_u 15 (reduced b 15 z).u (reduced b 15 z).v (2^b*(high b 15 z-1)) valid
    rw [← shape, show (⟨(reduced b 15 z).u, (reduced b 15 z).v⟩ : SkywalkNat.State) = reduced b 15 z from rfl] at result
    have k0 : farKey b z = 0 := by rw [farKey, if_pos long]
    rw [k0, pow_zero, one_mul]
    exact ⟨fun h => absurd h (by decide), fun _ => ⟨by rw [result], by rw [result]⟩⟩
  · obtain ⟨ru, fullV, valid⟩ := side.2 (Nat.lt_of_not_ge long)
    have shape : z = ⟨(reduced b 15 z).u, (reduced b 15 z).v+2^15*(2^b*(high b 15 z-1))⟩ :=
      SkywalkNat.State.ext ru.symm fullV
    have result := long_v 15 (reduced b 15 z).v (reduced b 15 z).u (2^b*(high b 15 z-1)) valid
    rw [← shape, show (⟨(reduced b 15 z).u, (reduced b 15 z).v⟩ : SkywalkNat.State) = reduced b 15 z from rfl] at result
    have result' : step^[15] z = (if wait 15 (reduced b 15 z).u = 15 then
        (⟨(step^[15] (reduced b 15 z)).u,
          (step^[15] (reduced b 15 z)).v + 2^(wait 15 (reduced b 15 z).u)*(2^b*(high b 15 z-1))⟩ : SkywalkNat.State)
      else ⟨(step^[15] (reduced b 15 z)).u + 2^(wait 15 (reduced b 15 z).u)*(2^b*(high b 15 z-1)),
          (step^[15] (reduced b 15 z)).v⟩) := result
    have kw : farKey b z = wait 15 (reduced b 15 z).u := by rw [farKey, if_neg long, ru]
    rw [kw]
    constructor
    · intro h
      rw [result']
      simp only [h, ite_true, and_self]
    · intro h
      have hc : (wait 15 (reduced b 15 z).u = 15) = False := eq_false (Nat.ne_of_lt h)
      rw [result']
      simp only [hc, ite_false, and_self]

/-- Unit 2^b: both rails keep their low b bits (replaces `limbGaps` at 2^(b+1)). -/
theorem limbGaps16 (b : Nat) (z : SkywalkNat.State) (small : min z.u z.v < 2^b) :
    let F := step^[15] z
    let r := step^[15] (reduced b 15 z)
    ∃ a c : Nat, F.u = r.u + 2^b*a ∧ F.v = r.v + 2^b*c := by
  by_cases f : far b 15 z
  · obtain ⟨last, early⟩ := gapShape b z small f
    try dsimp only at last early ⊢
    by_cases h : farKey b z = 15
    · obtain ⟨hu, hv⟩ := last h
      exact ⟨0, 2^15*(high b 15 z-1), by rw [hu]; simp, by rw [hv]; ring⟩
    · have lt : farKey b z < 15 := by
        have le : farKey b z ≤ 15 := by
          unfold farKey; split
          · omega
          · exact wait_le 15 z.u
        omega
      obtain ⟨hu, hv⟩ := early lt
      exact ⟨2^(farKey b z)*(high b 15 z-1), 0, by rw [hu]; ring, by rw [hv]; simp⟩
  · refine ⟨0, 0, ?_, ?_⟩ <;> simp [reduced, f]

/-- Claim A, gap part: for farKey >= 1 the gap is a multiple of 2^(b+1), as at margin 17. -/
theorem evenGap (b : Nat) (z : SkywalkNat.State) (small : min z.u z.v < 2^b) (f : far b 15 z)
    (k1 : 1 ≤ farKey b z) :
    let F := step^[15] z
    let r := step^[15] (reduced b 15 z)
    ∃ a c : Nat, F.u = r.u + 2^(b+1)*a ∧ F.v = r.v + 2^(b+1)*c := by
  obtain ⟨last, early⟩ := gapShape b z small f
  try dsimp only at last early ⊢
  by_cases h : farKey b z = 15
  · obtain ⟨hu, hv⟩ := last h
    refine ⟨0, 2^14*(high b 15 z-1), by rw [hu]; simp, ?_⟩
    rw [hv]
    ring
  · have le : farKey b z ≤ 15 := by
      unfold farKey; split
      · (clear * -; omega)
      · exact wait_le 15 z.u
    obtain ⟨hu, hv⟩ := early (by (clear * - k1 h le; omega))
    obtain ⟨m, hm⟩ : ∃ m, farKey b z = m+1 := ⟨farKey b z - 1, by (clear * - k1 le; omega)⟩
    refine ⟨2^m*(high b 15 z-1), 0, ?_, by rw [hv]; simp⟩
    rw [hu, hm]
    ring

/-- Claim B, shape: at farKey 0 the gap G = 2^b (H-1) sits on the u rail, unshifted. -/
theorem key0Shape (b : Nat) (z : SkywalkNat.State) (small : min z.u z.v < 2^b) (f : far b 15 z)
    (k0 : farKey b z = 0) :
    let F := step^[15] z
    let r := step^[15] (reduced b 15 z)
    F.u = r.u + 2^b*(high b 15 z-1) ∧ F.v = r.v := by
  obtain ⟨_, early⟩ := gapShape b z small f
  try dsimp only at early ⊢
  have h := early (by (clear * - k0; omega))
  rw [k0, pow_zero, one_mul] at h
  exact h

/-- Claim B, latch: at farKey 0 the true u rail is long whatever the reduced one is (H >= 2, e <= r.u). -/
theorem key0Latch (b : Nat) (z : SkywalkNat.State) (small : min z.u z.v < 2^b) (f : far b 15 z)
    (k0 : farKey b z = 0) (e : Nat) (he : e ≤ (step^[15] (reduced b 15 z)).u) :
    2^b ≤ (step^[15] z).u - e := by
  obtain ⟨hu, _⟩ := key0Shape b z small f k0
  try dsimp only at hu
  have hH : 2 ≤ high b 15 z := f
  have big : 2^b ≤ 2^b*(high b 15 z-1) := Nat.le_mul_of_pos_right _ (by (clear * - hH; omega))
  (clear * - he hu big; omega)

/-- Bit `b` of `x + 2^b * g` is bit `b` of `x`, flipped when `g` is odd. -/
theorem bit_add (b x g : Nat) : (x + 2^b*g)/2^b % 2 = (x/2^b + g) % 2 := by
  rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos b)]

/-- Claim B, bit rule: at farKey 0 bit b of (u - e) and of the total flip together with G0 = (H-1) mod 2. -/
theorem key0Bits (b : Nat) (z : SkywalkNat.State) (small : min z.u z.v < 2^b) (f : far b 15 z)
    (k0 : farKey b z = 0) (e : Nat) (he : e ≤ (step^[15] (reduced b 15 z)).u) :
    let F := step^[15] z
    let r := step^[15] (reduced b 15 z)
    let g := high b 15 z - 1
    (F.u - e)/2^b % 2 = ((r.u - e)/2^b + g) % 2 ∧ (F.u + F.v)/2^b % 2 = ((r.u + r.v)/2^b + g) % 2 := by
  obtain ⟨hu, hv⟩ := key0Shape b z small f k0
  try dsimp only at hu hv ⊢
  constructor
  · rw [hu, show (step^[15] (reduced b 15 z)).u + 2^b*(high b 15 z-1) - e =
      ((step^[15] (reduced b 15 z)).u - e) + 2^b*(high b 15 z-1) by (clear * - he hu; omega)]
    exact bit_add _ _ _
  · rw [hu, hv, show (step^[15] (reduced b 15 z)).u + 2^b*(high b 15 z-1) + (step^[15] (reduced b 15 z)).v =
      ((step^[15] (reduced b 15 z)).u + (step^[15] (reduced b 15 z)).v) + 2^b*(high b 15 z-1) by (clear * -; omega)]
    exact bit_add _ _ _

/-- Reduced sum of a far block: one limb at the start, so at least 2^b after the 15 ticks. -/
theorem endSum (b : Nat) (z : SkywalkNat.State) (small : min z.u z.v < 2^b) (f : far b 15 z) :
    2^b ≤ (step^[15] (reduced b 15 z)).u + (step^[15] (reduced b 15 z)).v := by
  have lo := (represented b 15 z small f).2.1
  rw [scale] at lo
  exact LeaveShadowRails.sumLower 15 (2^b) (reduced b 15 z) lo

/-- Claim B, sign: at farKey 0 the reduced u rail ends positive (it ends at least 2^b minus the short word). -/
theorem key0Positive (b : Nat) (z : SkywalkNat.State) (small : min z.u z.v < 2^b) (f : far b 15 z)
    (k0 : farKey b z = 0) : 0 < (step^[15] (reduced b 15 z)).u := by
  obtain ⟨hu, hv⟩ := key0Shape b z small f k0
  try dsimp only at hu hv
  have hH : 2 ≤ high b 15 z := f
  have big : 2^b ≤ 2^b*(high b 15 z-1) := Nat.le_mul_of_pos_right _ (by omega)
  have mi := LeaveShadowRails.min_iter 15 z
  have sum := endSum b z small f
  omega

/-- Claim A, threshold: for 1 <= farKey < 15 the reduced u rail ends above 2^b (first tick halves the short word;
`sumLower` over the other 14 ticks). -/
theorem midKeyLong (b : Nat) (z : SkywalkNat.State) (small : min z.u z.v < 2^b) (f : far b 15 z)
    (k1 : 1 ≤ farKey b z) (k15 : farKey b z < 15) : 2^b + 1 ≤ (step^[15] (reduced b 15 z)).u := by
  have short : z.u < 2^b := by
    by_contra h
    have : farKey b z = 0 := by rw [farKey, if_pos (Nat.le_of_not_gt h)]
    (clear * - k1 k15 this; omega)
  have kw : farKey b z = wait 15 z.u := by rw [farKey, if_neg (Nat.not_le.mpr short)]
  have even : z.u % 2 = 0 := by
    by_contra odd
    have : wait 15 z.u = 0 := by
      show (if z.u % 2 = 0 then wait 14 (z.u/2) + 1 else 0) = 0
      rw [if_neg odd]
    (clear * - k1 k15 kw this; omega)
  have side := (rail b z small f).2 short
  obtain ⟨ru, fullV, valid⟩ := side
  have lo := (represented b 15 z small f).2.1
  rw [scale] at lo
  -- first tick of both walks: the short u halves
  let r0 := reduced b 15 z
  have r0u : r0.u = z.u := ru
  have stepR : step r0 = ⟨z.u/2, r0.v⟩ := by
    by_cases zero : z.u = 0
    · have : wait 15 z.u = 15 := by rw [zero]; decide
      (clear * - k1 k15 kw this; omega)
    · have e : r0 = ⟨z.u, r0.v⟩ := SkywalkNat.State.ext r0u rfl
      rw [e]; simp [step, zero, even]
  have stepZ : step z = ⟨z.u/2, z.v⟩ := by
    by_cases zero : z.u = 0
    · have : wait 15 z.u = 15 := by rw [zero]; decide
      omega
    · have e : z = ⟨z.u, z.v⟩ := rfl
      rw [e]; simp [step, zero, even]
  have sum14 : 2^b + 1 + z.u/2 ≤ (step^[15] r0).u + (step^[15] r0).v := by
    have h := LeaveShadowRails.sumLower 14 (2^b + 1 + z.u/2) (step r0) (by
      rw [stepR]
      change 2^14*(2^b+1+z.u/2) ≤ z.u/2 + r0.v
      have tot : 2^15*2^b ≤ z.u + r0.v := by rw [← r0u]; exact lo
      have e15 : (2:Nat)^15 = 32768 := by norm_num
      have e14 : (2:Nat)^14 = 16384 := by norm_num
      have pos := Nat.two_pow_pos b
      rw [e15] at tot
      rw [e14]
      omega)
    rw [Function.iterate_succ_apply]
    exact h
  -- the true walk: its short word ends at most z.u / 2 and sits in v
  obtain ⟨_, early⟩ := gapShape b z small f
  try dsimp only at early
  obtain ⟨hu, hv⟩ := early k15
  have mi : min (step^[15] z).u (step^[15] z).v ≤ z.u/2 := by
    have m := LeaveShadowRails.min_iter 14 (step z)
    rw [stepZ] at m
    rw [Function.iterate_succ_apply, stepZ]
    exact le_trans m (Nat.min_le_left _ _)
  have hH : 2 ≤ high b 15 z := f
  have gbig : 2^b ≤ 2^(farKey b z)*(2^b*(high b 15 z-1)) := by
    have one : 1 ≤ 2^(farKey b z) := Nat.one_le_two_pow
    have g : 2^b ≤ 2^b*(high b 15 z-1) := Nat.le_mul_of_pos_right _ (by omega)
    calc 2^b ≤ 2^b*(high b 15 z-1) := g
      _ = 1*(2^b*(high b 15 z-1)) := (Nat.one_mul _).symm
      _ ≤ 2^(farKey b z)*(2^b*(high b 15 z-1)) := Nat.mul_le_mul_right _ one
  change 2^b + 1 + z.u/2 ≤ (step^[15] (reduced b 15 z)).u + (step^[15] (reduced b 15 z)).v at sum14
  (clear * - short even hu hv mi gbig sum14; omega)

/-- Replaces `afterThreshold`: the sign test always agrees; the latch agrees except in far blocks with farKey 0. -/
theorem afterThreshold16 (b : Nat) (z : SkywalkNat.State) (small : min z.u z.v < 2^b) (e : Nat) (en : e ≤ 1) :
    let F := step^[15] z
    let r := step^[15] (reduced b 15 z)
    (0 < F.u ↔ 0 < r.u) ∧ (¬(far b 15 z ∧ farKey b z = 0) → (2^b ≤ F.u-e ↔ 2^b ≤ r.u-e)) := by
  dsimp only
  by_cases f : far b 15 z
  · obtain ⟨last, early⟩ := gapShape b z small f
    try dsimp only at last early
    have le : farKey b z ≤ 15 := by
      unfold farKey; split
      · (clear * -; omega)
      · exact wait_le 15 z.u
    by_cases h15 : farKey b z = 15
    · obtain ⟨hu, _⟩ := last h15
      rw [hu]
      exact ⟨Iff.rfl, fun _ => Iff.rfl⟩
    · obtain ⟨hu, _⟩ := early (by (clear * - le h15; omega))
      by_cases h0 : farKey b z = 0
      · have pos := key0Positive b z small f h0
        exact ⟨⟨fun _ => pos, fun _ => by (clear * - hu pos; omega)⟩, fun n => absurd ⟨f, h0⟩ n⟩
      · have long := midKeyLong b z small f (by (clear * - le h0; omega)) (by (clear * - le h15 h0; omega))
        exact ⟨⟨fun _ => by omega, fun _ => by (rename_i om_r0; clear * - hu om_r0; omega)⟩, fun _ => ⟨fun _ => by (clear * - en long; omega), fun _ => by (clear * - en hu long; omega)⟩⟩
  · have same : reduced b 15 z = z := by simp [reduced, f]
    rw [same]
    exact ⟨Iff.rfl, fun _ => Iff.rfl⟩

/-- Retained low part for any unit V dividing both gaps (the sign needs `0 < F.u ↔ 0 < r.u`). -/
theorem retained_of_gaps (V : Nat) (F r : SkywalkNat.State) (sg : Bool) (same : 0 < F.u ↔ 0 < r.u)
    (a c : Nat) (hu : F.u = r.u + V*a) (hv : F.v = r.v + V*c) :
    let e := PortalValues.negative sg r.u
    PortalValues.negative sg F.u = e ∧ (F.u+F.v) % V = (r.u+r.v) % V ∧
      (F.u-e.toNat) % V = (r.u-e.toNat) % V := by
  dsimp only
  have se : (PortalValues.negative sg r.u).toNat ≤ r.u := by
    by_cases p : 0 < r.u
    · have le : (PortalValues.negative sg r.u).toNat ≤ 1 := by
        cases PortalValues.negative sg r.u <;> decide
      (clear * - p le; omega)
    · simp [PortalValues.negative, p]
  refine ⟨by simp only [PortalValues.negative, same], ?_, ?_⟩
  · rw [hu, hv, show r.u + V*a + (r.v + V*c) = r.u + r.v + V*(a+c) by ring, Nat.add_mul_mod_self_left]
  · rw [hu, show r.u + V*a - (PortalValues.negative sg r.u).toNat =
      (r.u - (PortalValues.negative sg r.u).toNat) + V*a by (clear * - se; omega), Nat.add_mul_mod_self_left]

/-- Replaces `retainedLow`: the sign and the low b bits of the total and of u - e are those of the reduced walk. -/
theorem retainedLow16 (b : Nat) (z : SkywalkNat.State) (small : min z.u z.v < 2^b) (sg : Bool) :
    let F := step^[15] z
    let r := step^[15] (reduced b 15 z)
    let e := PortalValues.negative sg r.u
    PortalValues.negative sg F.u = e ∧ (F.u+F.v) % 2^b = (r.u+r.v) % 2^b ∧
      (F.u-e.toNat) % 2^b = (r.u-e.toNat) % 2^b := by
  obtain ⟨a, c, ahu, chv⟩ := limbGaps16 b z small
  have at16 := afterThreshold16 b z small 0 (by decide)
  try dsimp only at at16 ahu chv
  exact retained_of_gaps (2^b) _ _ sg at16.1 a c ahu chv

/-- Claim A, low part: outside far blocks with farKey 0 the margin-17 statement (mod 2^(b+1)) still holds. -/
theorem retainedLow17 (b : Nat) (z : SkywalkNat.State) (small : min z.u z.v < 2^b) (sg : Bool)
    (plain : ¬(far b 15 z ∧ farKey b z = 0)) :
    let F := step^[15] z
    let r := step^[15] (reduced b 15 z)
    let e := PortalValues.negative sg r.u
    PortalValues.negative sg F.u = e ∧ (F.u+F.v) % 2^(b+1) = (r.u+r.v) % 2^(b+1) ∧
      (F.u-e.toNat) % 2^(b+1) = (r.u-e.toNat) % 2^(b+1) := by
  have at16 := afterThreshold16 b z small 0 (by decide)
  try dsimp only at at16
  have same := at16.1
  by_cases f : far b 15 z
  · have k1 : 1 ≤ farKey b z := by
      by_contra h
      exact plain ⟨f, by (clear * - h; omega)⟩
    obtain ⟨a, c, ahu, chv⟩ := evenGap b z small f k1
    try dsimp only at ahu chv
    exact retained_of_gaps (2^(b+1)) _ _ sg same a c ahu chv
  · have eq : reduced b 15 z = z := by simp [reduced, f]
    rw [eq] at same ⊢
    exact retained_of_gaps (2^(b+1)) _ _ sg same 0 0 (by simp) (by simp)

/-- The borrow reads one bit of each rail: bit `half` of u - sign set and bit `half` of the total clear. -/
theorem mod_split (h x : Nat) : x % (2*h) = x % h + h*(x/h % 2) := by
  rw [Nat.mul_comm 2 h]
  exact Nat.mod_mul

theorem half_le_mod_iff (h x : Nat) (hp : 0 < h) : h ≤ x % (2*h) ↔ x/h % 2 = 1 := by
  have e := mod_split h x
  have a := Nat.mod_lt x hp
  rcases Nat.mod_two_eq_zero_or_one (x/h) with c | c <;> rw [c] at e <;> rw [c] <;>
    simp only [Nat.mul_zero, Nat.mul_one, Nat.add_zero] at e <;> constructor <;> intro hh <;> omega

theorem mod_lt_half_iff (h x : Nat) (hp : 0 < h) : x % (2*h) < h ↔ x/h % 2 = 0 := by
  have e := mod_split h x
  have a := Nat.mod_lt x hp
  rcases Nat.mod_two_eq_zero_or_one (x/h) with c | c <;> rw [c] at e <;> rw [c] <;>
    simp only [Nat.mul_zero, Nat.mul_one, Nat.add_zero] at e <;> constructor <;> intro hh <;> omega

/-- The borrow reads one bit of each rail: bit `half` of u - sign set and bit `half` of the total clear. -/
theorem borrow_bits (half u v sign : Nat) (hp : 0 < half) :
    LeaveCompanion.upperBorrow half u v sign =
      if (u-sign)/half % 2 = 1 ∧ (u+v)/half % 2 = 0 then 1 else 0 := by
  unfold LeaveCompanion.upperBorrow
  simp only [half_le_mod_iff half (u-sign) hp, mod_lt_half_iff half (u+v) hp]

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveShadowRails.key0Borrow
/-- Key 0: the short word of the far block ends in v, below 2^b, on both walks. -/
theorem key0ShortV (b : Nat) (z : SkywalkNat.State) (small : min z.u z.v < 2^b) (f : far b 15 z)
    (k0 : farKey b z = 0) : (step^[15] (reduced b 15 z)).v < 2^b := by
  obtain ⟨hu, hv⟩ := key0Shape b z small f k0
  try dsimp only at hu hv
  have hH : 2 ≤ high b 15 z := f
  have big : 2^b ≤ 2^b*(high b 15 z-1) := Nat.le_mul_of_pos_right _ (by omega)
  have mi := LeaveShadowRails.min_iter 15 z
  (clear * - small hu hv big mi; omega)

/-- G2 (latch), erase side: when the reduced u rail of a farKey-0 far block ends below the cutoff, the reduced total is
below 2^(b+1), so the rows the companion erase ANDs with the latch are all zero. -/
theorem key0EraseBound (b : Nat) (z : SkywalkNat.State) (small : min z.u z.v < 2^b) (f : far b 15 z)
    (k0 : farKey b z = 0) (e : Nat) (en : e ≤ 1) (low : ¬ 2^b ≤ (step^[15] (reduced b 15 z)).u - e) :
    (step^[15] (reduced b 15 z)).u + (step^[15] (reduced b 15 z)).v < 2*2^b := by
  have sv := key0ShortV b z small f k0
  (clear * - en low sv; omega)

/-- `LeaveCompanion.upper_clear` with a latch that may also be set by a side condition `K`, as long as `K` without
the plain latch forces a total below one unit. -/
theorem upper_clear_or (half u v sign radix : Nat) (hp : 0 < half) (se : sign ≤ 1) (su : sign ≤ u)
    (small : min u v < half) (K : Prop) [Decidable K] (hK : K → ¬ half ≤ u - sign → u + v < 2*half) :
    (((u-sign)/(2*half)) % radix + LeaveCompanion.upperBorrow half u v sign) % radix =
      (if half ≤ u - sign ∨ K then ((u+v)/(2*half)) % radix else 0) := by
  have base := LeaveCompanion.upper_clear half u v sign radix hp se su small
  by_cases h : half ≤ u - sign
  · rw [if_pos (Or.inl h)]
    rw [if_pos h] at base
    exact base
  · rw [if_neg h] at base
    by_cases k : K
    · rw [if_pos (Or.inr k), base, Nat.div_eq_of_lt (hK k h), Nat.zero_mod]
    · rw [if_neg (fun hk => hk.elim h k)]
      exact base

/-- The latch the margin-16 leave computes (G2): reduced latch OR (far and farKey 0) is the TRUE latch. -/
theorem latch16 (b : Nat) (z : SkywalkNat.State) (small : min z.u z.v < 2^b) (e : Nat) (en : e ≤ 1)
    (he : e ≤ (step^[15] (reduced b 15 z)).u) :
    (2^b ≤ (step^[15] (reduced b 15 z)).u - e ∨ (far b 15 z ∧ farKey b z = 0)) ↔ 2^b ≤ (step^[15] z).u - e := by
  have at16 := afterThreshold16 b z small e en
  try dsimp only at at16
  by_cases k : far b 15 z ∧ farKey b z = 0
  · have t := key0Latch b z small k.1 k.2 e he
    exact ⟨fun _ => t, fun _ => Or.inr k⟩
  · have same := at16.2 k
    exact ⟨fun h => h.elim same.mpr (fun hk => absurd hk k), fun h => Or.inl (same.mp h)⟩

/-- Margin-16 row bound (the cell16 argument one unit lower): the reduced end total is below 2^(b+16). -/
theorem inputTight16 (b : Nat) (z : SkywalkNat.State) (small : far b 15 z → min z.u z.v < 2^b) :
    ((step^[15] (reduced b 15 z)).u + (step^[15] (reduced b 15 z)).v)/2^b < 2^16 := by
  have upper : (reduced b 15 z).u + (reduced b 15 z).v < 2*limb b 15 := by
    by_cases f : far b 15 z
    · exact (represented b 15 z (small f) f).2.2
    · have low : (z.u+z.v)/limb b 15 < 2 := Nat.lt_of_not_ge f
      simpa only [reduced, if_neg f] using (Nat.div_lt_iff_lt_mul (by unfold limb; positivity)).mp low
  have noninc := iter_sum_nonincrease 15 (reduced b 15 z)
  apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos b)).mpr
  rw [scale] at upper
  have e15 : (2:Nat)^15 = 32768 := by norm_num
  have e16 : (2:Nat)^16 = 65536 := by norm_num
  rw [e15] at upper
  rw [e16]
  (clear * - upper noninc; omega)

/-- One step's new `u` is at most half the old sum (copy of Stair44Stock's `step_u_half`, which sits downstream). -/
theorem step_u_half' (z : SkywalkNat.State) : (step z).u ≤ (z.u + z.v)/2 := by
  unfold step; split_ifs <;> (try dsimp only) <;> omega

/-- Companion row 14 (margin-16 form of `inputRow15`): the reduced sum is below `2^16*2^b`, so after the block
`a.u < 2^15*2^b`; and if `a.u ≥ 2^b` while `min a.u a.v < 2^b`, then `a.u+a.v < 2^15*2^b`. -/
theorem inputRow14 (b : Nat) (z : SkywalkNat.State) (small : far b 15 z → min z.u z.v < 2^b) :
    let a := step^[15] (reduced b 15 z)
    a.u < 2^15*2^b ∧ (min a.u a.v < 2^b → 2^b ≤ a.u → a.u+a.v < 2^15*2^b) := by
  have hb := Nat.two_pow_pos b
  have hS : (reduced b 15 z).u + (reduced b 15 z).v < 2^16*2^b := by
    by_cases f : far b 15 z
    · have upper := (represented b 15 z (small f) f).2.2
      rw [scale] at upper
      (clear * - upper; omega)
    · simp only [reduced, if_neg f]
      have upper := (Nat.div_lt_iff_lt_mul (by unfold limb; positivity)).mp (Nat.lt_of_not_ge f)
      rw [scale] at upper
      omega
  dsimp only
  rw [show (15:Nat) = 13+1+1 from rfl, Function.iterate_succ_apply', Function.iterate_succ_apply']
  have hc0 := iter_sum_nonincrease 13 (reduced b 15 z)
  generalize step^[13] (reduced b 15 z) = c at hc0 ⊢
  have h1 := step_u_half' c
  have h2 := step_sum_nonincrease c
  generalize step c = d at h1 h2 ⊢
  have h3 := step_u_half' d
  refine ⟨by (clear * - hS hc0 h2 h3; omega), fun hmin hlong => ?_⟩
  unfold step at hmin hlong ⊢
  split_ifs at hmin hlong ⊢ <;> (try dsimp only at hmin hlong ⊢) <;> omega

/-- G2, flag side: in a far block "u long at the start" xor "the first tick's swap record" is exactly farKey 0.
(The circuit reads `side = far && long` on e0P+4 and the first swap record cell.) -/
theorem key0Flag (b : Nat) (z : SkywalkNat.State) (g s : Bool) (small : min z.u z.v < 2^b) (odd : z.v%2=1)
    (f : far b 15 z) :
    (decide (2^b ≤ z.u) ^^
      ((SkywalkTrace.trace 15 (SkywalkRails.encode g s z.u z.v))[0]?.getD (false,false)).2) =
      decide (farKey b z = 0) := by
  by_cases long : 2^b ≤ z.u
  · have ch := LeaveTraceHistory.certifiedChain b z g s small odd f
    have k0 : farKey b z = 0 := by rw [farKey, if_pos long]
    rw [k0, decide_eq_true long]
    generalize SkywalkTrace.trace 15 (SkywalkRails.encode g s z.u z.v) = xs at ch ⊢
    cases xs with
    | nil => simp
    | cons v vs =>
      have hv : v.2 = false := by
        have h1 := ch.1
        simpa [long] using h1
      simp [hv]
  · have fs := LeaveTraceHistory.firstSwap b z g s small odd f (decide_eq_false long)
    try dsimp only at fs
    have hi : 0 < (SkywalkTrace.trace 15 (SkywalkRails.encode g s z.u z.v)).length := by
      rw [SkywalkTrace.trace_length]; decide
    have h0 := fs 0 hi (Nat.zero_le _)
    have kw : farKey b z = wait 15 z.u := by rw [farKey, if_neg long]
    rw [List.getElem?_eq_getElem hi, Option.getD_some, h0, kw, decide_eq_false long]
    by_cases w : wait 15 z.u = 0
    · simp [w]
    · have w' : ¬ 0 = wait 15 z.u := fun h => w h.symm
      simp [w, w']

/-- Replaces `LeaveRestoreTruth.truth`: sign, TRUE latch from the G2 latch, and the retained low b bits. -/
theorem truth16 (b : Nat) (z : SkywalkNat.State) (small : min z.u z.v < 2^b) (sg : Bool) :
    let F := step^[15] z
    let r := step^[15] (reduced b 15 z)
    let e := (PortalValues.negative sg r.u).toNat
    PortalValues.negative sg F.u = PortalValues.negative sg r.u ∧
      (decide (2^b ≤ r.u-e) || decide (far b 15 z ∧ farKey b z = 0)) = decide (2^b ≤ F.u-e) ∧
      (F.u-e) % 2^b = (r.u-e) % 2^b ∧ (F.u+F.v) % 2^b = (r.u+r.v) % 2^b := by
  have low := retainedLow16 b z small sg
  try dsimp only at low ⊢
  have e1 : (PortalValues.negative sg (step^[15] (reduced b 15 z)).u).toNat ≤ 1 := by
    cases PortalValues.negative sg (step^[15] (reduced b 15 z)).u <;> decide
  have eu : (PortalValues.negative sg (step^[15] (reduced b 15 z)).u).toNat ≤ (step^[15] (reduced b 15 z)).u := by
    by_cases p : 0 < (step^[15] (reduced b 15 z)).u
    · (clear * - e1 p; omega)
    · have n0 : PortalValues.negative sg (step^[15] (reduced b 15 z)).u = false := by
        simp only [PortalValues.negative, decide_eq_false p, Bool.and_false]
      rw [n0]; exact Nat.zero_le _
  have lt := latch16 b z small _ e1 eu
  refine ⟨low.1, ?_, low.2.2, low.2.1⟩
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  exact lt

/-- Replaces `LeaveRestoreTruth.restored`: the restore runs on TRUE values (true latch, true borrow), so it is
`upper_restore` on the end state itself. -/
theorem restored16 (b k : Nat) (z : SkywalkNat.State) (endSmall : min (step^[15] z).u (step^[15] z).v < 2^b)
    (sg : Bool) :
    let F := step^[15] z
    let e := (PortalValues.negative sg F.u).toNat
    ((if 2^b ≤ F.u-e then ((F.u+F.v)/2^(b+1)) % 2^k else 0) + 2^k -
        LeaveCompanion.upperBorrow (2^b) F.u F.v e) % 2^k = ((F.u-e)/2^(b+1)) % 2^k := by
  dsimp only
  have le : (PortalValues.negative sg (step^[15] z).u).toNat ≤ 1 := by
    cases PortalValues.negative sg (step^[15] z).u <;> decide
  have eu : (PortalValues.negative sg (step^[15] z).u).toNat ≤ (step^[15] z).u := by
    by_cases p : 0 < (step^[15] z).u
    · (clear * - le p; omega)
    · have n0 : PortalValues.negative sg (step^[15] z).u = false := by
        simp only [PortalValues.negative, decide_eq_false p, Bool.and_false]
      rw [n0]; exact Nat.zero_le _
  have out := LeaveCompanion.upper_restore (2^b) (step^[15] z).u (step^[15] z).v
    (PortalValues.negative sg (step^[15] z).u).toNat (2^k) (Nat.two_pow_pos _) le eu endSmall (Nat.two_pow_pos _)
  have two : 2*2^b = 2^(b+1) := (Nat.mul_comm _ _).trans (pow_succ 2 b).symm
  simpa only [two] using out

end ECDSAAdd.Entrant.StairPacket.LeaveShadowRails

end

section

namespace ECDSAAdd.Entrant.StairPacket.LeaveSignedCoordinates
open Arithmetic PortalValues

theorem pair (L:SkywalkIntegerLayout) (g sg:Bool) (u v i:Nat) (s:BasisState)
    (a:signedRegValue L.a s=(SkywalkRails.encode g sg u v).a)
    (b:signedRegValue L.b s=(SkywalkRails.encode g sg u v).b)
    (prev:s L.previous=g) (la:i<L.a.length) (lb:i<L.b.length) :
    let e:=negative sg u
    let p:=(u+v).testBit i
    let n:=(u-e.toNat).testBit i ^^ e
    s (L.a.getD i 0)=(if g then n else p) ∧ s (L.b.getD i 0)=(if g then p else n) := by
  obtain ⟨_,_,pos,mag⟩:=signedWords L g sg u v s a b prev
  let e:=negative sg u
  have signedBit (x:List Wire) (hx:i<x.length) (hm:regValue x (fun q=>s q ^^ e)=u-e.toNat) :
      s (x.getD i 0)=((u-e.toNat).testBit i ^^ e) := by
    have read:=HighBankAdjust.bit_read x i (fun q=>s q ^^ e) hx
    rw [hm] at read
    change (s (x.getD i 0) ^^ e)=_ at read
    rw [←read];cases e <;> simp
  cases g
  · exact ⟨(HighBankAdjust.bit_read _ _ _ la).trans (congrArg (Nat.testBit · i) pos),signedBit _ lb mag⟩
  · exact ⟨signedBit _ la mag,(HighBankAdjust.bit_read _ _ _ lb).trans (congrArg (Nat.testBit · i) pos)⟩

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveSignedCoordinates.sharedDigit
end ECDSAAdd.Entrant.StairPacket.LeaveSignedCoordinates

end

section

namespace ECDSAAdd.Entrant.StairPacket
open Arithmetic IntegerPacket
def MayTouch (j:Fin 26) (w:Wire) : Prop :=
  (start j+15≤w ∧ w≤start j+14+16+(shape j).mid+2) ∨ (786≤w ∧ w≤787+(shape j).mid) ∨
  (1556≤w ∧ w≤1556+(shape j).mid) ∨ (1044+start j≤w ∧ w<1044+start j+15)
instance (j:Fin 26) (w:Wire) : Decidable (MayTouch j w):=by unfold MayTouch;infer_instance
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.named_range
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.through_body
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.body_cover
theorem keep_values (a b c:Wire) (saved:List Wire) (s t:State) (H:Nat) (f u:Bool)
    (agree:∀q∈[a,b,c]++saved,t.basis q=s.basis q) (h:regValue saved s.basis=H)
    (sa:s.basis a=false) (sb:s.basis b=f) (sc:s.basis c=u) :
    regValue saved t.basis=H ∧ t.basis a=false ∧ t.basis b=f ∧ t.basis c=u:=
  ⟨(regValue_congr _ _ _ (fun q m=>agree _ (List.mem_append_right _ m))).trans h,
    (agree a (by simp)).trans sa,(agree b (by simp)).trans sb,(agree c (by simp)).trans sc⟩

end ECDSAAdd.Entrant.StairPacket

end

section

namespace ECDSAAdd.Entrant.StairPacket.Enter225
open Arithmetic MappedCompressed EnterProof PortalValues
set_option maxRecDepth 25000
set_option maxHeartbeats 4000000
attribute [local irreducible] run
end ECDSAAdd.Entrant.StairPacket.Enter225

end

section

namespace ECDSAAdd.Entrant.StairPacket.Enter240
open Arithmetic MappedCompressed EnterProof PortalValues
set_option maxRecDepth 25000
set_option maxHeartbeats 4000000
attribute [local irreducible] run
end ECDSAAdd.Entrant.StairPacket.Enter240

end

section

namespace ECDSAAdd.Entrant.StairPacket.Enter255
open Arithmetic MappedCompressed EnterProof PortalValues
set_option maxRecDepth 25000
set_option maxHeartbeats 4000000
attribute [local irreducible] run
end ECDSAAdd.Entrant.StairPacket.Enter255

end

section

namespace ECDSAAdd.Entrant.StairPacket.EnterJ
open Arithmetic MappedCompressed EnterProof PortalValues Partial
set_option maxRecDepth 25000
set_option maxHeartbeats 4000000
attribute [local irreducible] run
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

end ECDSAAdd.Entrant.StairPacket.EnterJ

end

section

namespace ECDSAAdd.Entrant.StairPacket.WideReference
open Arithmetic MappedCompressed
attribute [local irreducible] run
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
theorem coherent_step {i:Nat} (hi:i<512) {a b:State} (same:Coherent i a b) (m:List Bool) :
    Coherent (i+1) (run (W.compactSkywalkTick base i) m a) (run (W.compactSkywalkTick base i) m b) := by
  let P:=W.compactSkywalkTick base i
  have sub:=W.compactSkywalkTick_support base i hi base_pool_nodup
  have on:∀q∈wires P,a.basis q=b.basis q:=fun q mem=>same.2 q (fun old=>away hi old (List.mem_toFinset.mp (sub mem)))
  have ste:=run_measured_locality P (wires P) (Finset.Subset.refl _) a b m same.1 on
  refine ⟨ste.1,?_⟩
  intro q outside
  by_cases inside:q∈wires P
  · exact ste.2 q inside
  · exact (run_preserves_outside _ m a _ inside).trans ((same.2 _ (fun e=>outside (earlier_mono (by omega) e))).trans
      (run_preserves_outside _ m b _ inside).symm)
theorem coherent_span (i n:Nat) (bound:i+n≤512) (a b:State) (same:Coherent i a b) (m:List Bool) :
    Coherent (i+n) (run (span i n) m a) (run (span i n) m b):=by
  induction n generalizing i a b m with
  | zero=>simpa [span,run] using same
  | succ n ih=>
    simp only [span,run_append,run_take]
    simpa only [Nat.add_assoc,Nat.add_comm 1 n] using ih (i+1) (by omega) _ _ (coherent_step (by omega) same m) (m.drop _)

theorem past_slot (i q:Nat) (lo:15≤ i) (member:q∈oldSites i) : Earlier (i+15) q:=by
  obtain ⟨r,_,lt,h|h⟩:=old_cell member
  · have w:=old_window lo
    exact ⟨r,by (clear * - lt h w; omega),Or.inl h⟩
  · have w:=old_window lo
    exact ⟨r,by (clear * - lt h w; omega),Or.inr (by change q=1028+r+16;(clear * - h; omega))⟩
theorem after_coherent_gen (i:Nat) (lo:15≤ i) (hi:i+15≤512) (raw history ref:State)
    (same:Coherent i raw ref) :
    Coherent (i+15) (endRaw i raw history) (run (span i 15) [] ref) := by
  have c:=coherent_span i 15 hi raw ref same []
  refine ⟨c.1,?_⟩
  intro q off
  have invol:=OB5.sig_invol (i+14) (by omega) q
  have out:OB5.sig (i+14) q∉sites i:=by
    rw [mem_sites (by omega),invol]
    exact fun hit=>off (past_slot i q lo hit)
  change (origin i raw history).basis (OB5.sig (i+14) q)=_
  rw [outside i raw history _ out,invol,c.2 q off]
def Domain (i x p:Nat) (s:State) := ∃ref:State,Coherent i s ref ∧
  W.CompactSkywalkStage base (SkywalkRails.encode false false (x:Int) (p:Int)) i ref.basis

theorem full_span (i n x p:Nat) (hi:i+n≤512) (hp0:0<p) (hx0:0<x) (odd:p%2=1) (hp:p<2^256)
    (gap:p+2^32≤2^256) (hx:x<p) (cop:x.Coprime p) (s:State) (m:List Bool)
    (invariant:W.CompactSkywalkStage base (SkywalkRails.encode false false (x:Int) (p:Int)) i s.basis) :
    W.CompactSkywalkStage base (SkywalkRails.encode false false (x:Int) (p:Int)) (i+n) (run (span i n) m s).basis := by
  induction n generalizing i s m with
  | zero=>simpa [span,run] using invariant
  | succ n ih=>
    simp only [span,run_append,run_take]
    have tick:=(W.compactSkywalkStageStep base base_pool_nodup x p i hp0 hx0 odd hp gap hx cop (by (clear * - hi; omega)) s m invariant).2
    simpa only [Nat.add_assoc,Nat.add_comm 1 n] using ih (i+1) (by (clear * - hi; omega)) _ (m.drop _) tick

theorem advance_gen (i x p:Nat) (lo:15≤ i) (hi:i+15≤512) (hp0:0<p) (hx0:0<x) (odd:p%2=1) (hp:p<2^256)
    (gap:p+2^32≤2^256) (hx:x<p) (cop:x.Coprime p) (raw history:State) (dom:Domain i x p raw) :
    Domain (i+15) x p (endRaw i raw history) := by
  obtain ⟨ref,same,valid⟩:=dom
  exact ⟨_,after_coherent_gen i lo hi raw history ref same,
    full_span i 15 x p hi hp0 hx0 odd hp gap hx cop ref [] valid⟩
end ECDSAAdd.Entrant.StairPacket.WideReference

end



section

namespace ECDSAAdd.Entrant.StairPacket
open Arithmetic IntegerPacket
set_option maxRecDepth 30000
attribute [local irreducible] run

namespace Leave225Records
open ArchiveBoundary240
end Leave225Records
namespace Leave240Records
open ArchiveBoundary255
end Leave240Records
namespace Leave255Records
open ArchiveBoundary270
end Leave255Records
end ECDSAAdd.Entrant.StairPacket

end

section

namespace ECDSAAdd.Entrant.StairPacket.EndTick
open Arithmetic MappedCompressed Secp256k1
set_option maxHeartbeats 3000000
set_option maxRecDepth 15000
attribute [local irreducible] run
end ECDSAAdd.Entrant.StairPacket.EndTick

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave225CompanionInput
open Arithmetic PortalAnd LeaveCompanion LeaveCompanion225
set_option maxRecDepth 50000

end ECDSAAdd.Entrant.StairPacket.Leave225CompanionInput

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave225NextFlagTruth
open Arithmetic SkywalkNat LeaveCompanion LeaveCompanion225 Leave225OutputPorts
open Leave225Readout
attribute [local irreducible] SkywalkNat.step

end ECDSAAdd.Entrant.StairPacket.Leave225NextFlagTruth

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave225Posted
open Leave225Close Leave225Relocated LeaveSelector StairArchiveTrace
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

end ECDSAAdd.Entrant.StairPacket.Leave225Posted

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave225RetireActual
open Arithmetic LeaveSelector Leave225Selector Leave225Hit
set_option maxRecDepth 50000
set_option maxHeartbeats 4000000

end ECDSAAdd.Entrant.StairPacket.Leave225RetireActual

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave225SignClose
open Arithmetic Partial Leave225Middle Leave225High Leave225Barrel HighBankBarrel LeaveReadoutFrame
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

end ECDSAAdd.Entrant.StairPacket.Leave225SignClose

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave225WideWords
open Arithmetic MappedCompressed PortalValues LeaveSignedCoordinates
set_option maxRecDepth 60000
set_option maxHeartbeats 2000000

end ECDSAAdd.Entrant.StairPacket.Leave225WideWords

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave240CompanionInput
open Arithmetic PortalAnd LeaveCompanion LeaveCompanion240
set_option maxRecDepth 50000

end ECDSAAdd.Entrant.StairPacket.Leave240CompanionInput

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave240NextFlagTruth
open Arithmetic SkywalkNat LeaveCompanion LeaveCompanion240 Leave240OutputPorts
open Leave240Readout
attribute [local irreducible] SkywalkNat.step

end ECDSAAdd.Entrant.StairPacket.Leave240NextFlagTruth

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave240Posted
open Leave240Close Leave240Relocated LeaveSelector StairArchiveTrace
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

end ECDSAAdd.Entrant.StairPacket.Leave240Posted

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave240RetireActual
open Arithmetic LeaveSelector Leave240Selector Leave240Hit
set_option maxRecDepth 50000
set_option maxHeartbeats 4000000

end ECDSAAdd.Entrant.StairPacket.Leave240RetireActual

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave240SignClose
open Arithmetic Partial Leave240Middle Leave240High Leave240Barrel HighBankBarrel LeaveReadoutFrame
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

end ECDSAAdd.Entrant.StairPacket.Leave240SignClose

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave240WideWords
open Arithmetic MappedCompressed PortalValues LeaveSignedCoordinates
set_option maxRecDepth 60000
set_option maxHeartbeats 2000000

end ECDSAAdd.Entrant.StairPacket.Leave240WideWords

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave255CompanionInput
open Arithmetic PortalAnd LeaveCompanion LeaveCompanion255
set_option maxRecDepth 50000

end ECDSAAdd.Entrant.StairPacket.Leave255CompanionInput

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave255NextFlagTruth
open Arithmetic SkywalkNat LeaveCompanion LeaveCompanion255 Leave255OutputPorts
open Leave255Readout
attribute [local irreducible] SkywalkNat.step

end ECDSAAdd.Entrant.StairPacket.Leave255NextFlagTruth

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave255Posted
open Leave255Close Leave255Relocated LeaveSelector StairArchiveTrace
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

end ECDSAAdd.Entrant.StairPacket.Leave255Posted

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave255RetireActual
open Arithmetic LeaveSelector Leave255Selector Leave255Hit
set_option maxRecDepth 50000
set_option maxHeartbeats 4000000

end ECDSAAdd.Entrant.StairPacket.Leave255RetireActual

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave255SignClose
open Arithmetic Partial Leave255Middle Leave255High Leave255Barrel HighBankBarrel LeaveReadoutFrame
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

end ECDSAAdd.Entrant.StairPacket.Leave255SignClose

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave255WideWords
open Arithmetic MappedCompressed PortalValues LeaveSignedCoordinates
set_option maxRecDepth 60000
set_option maxHeartbeats 2000000

end ECDSAAdd.Entrant.StairPacket.Leave255WideWords

end

section

namespace ECDSAAdd.Entrant.StairPacket.LeaveRestoreTruth
open SkywalkNat Shadow LeaveCompanion PortalValues
set_option maxHeartbeats 1500000
attribute [local irreducible] SkywalkNat.step



end ECDSAAdd.Entrant.StairPacket.LeaveRestoreTruth

end

section

namespace ECDSAAdd.Entrant.StairPacket.LeaveTerminalBound
open SkywalkNat HighBankSum

end ECDSAAdd.Entrant.StairPacket.LeaveTerminalBound

end

section

namespace ECDSAAdd.Entrant.StairPacket.NativePack225
open Arithmetic MappedCompressed IntegerPacket EnterProof PortalValues
attribute [local irreducible] run unrouted
set_option maxRecDepth 18000
set_option maxHeartbeats 3200000
end ECDSAAdd.Entrant.StairPacket.NativePack225

end

section

namespace ECDSAAdd.Entrant.StairPacket.NativePack240
open Arithmetic MappedCompressed IntegerPacket EnterProof PortalValues
attribute [local irreducible] run unrouted
set_option maxRecDepth 18000
set_option maxHeartbeats 3200000
end ECDSAAdd.Entrant.StairPacket.NativePack240

end

section

namespace ECDSAAdd.Entrant.StairPacket.NativePack255
open Arithmetic MappedCompressed IntegerPacket EnterProof PortalValues
attribute [local irreducible] run unrouted
set_option maxRecDepth 18000
set_option maxHeartbeats 3200000
end ECDSAAdd.Entrant.StairPacket.NativePack255

end

section

namespace ECDSAAdd.Entrant.StairPacket.WideReference
open Arithmetic MappedCompressed
set_option maxRecDepth 18000
set_option maxHeartbeats 3500000
attribute [local irreducible] run
theorem history_only (i:Nat) (hi:i≤512) (d:Bool) (q:Wire)
    (mem:q∈wires (Rolling1588.Integer.encodePrefix base d i)) : Earlier i q:=by
  rw [Rolling1588.Integer.prefix_support_eq] at mem
  obtain ⟨j,rfl,h|⟨low,high⟩⟩:=StackOB5Base.encodePrefix_mem i hi _ mem
  · exact ⟨j,h,Or.inl rfl⟩
  · exact ⟨j-1028,by omega,Or.inr (congrArg base (by (clear * - low; omega)))⟩

theorem initial (i x p:Nat) (hi:i≤512) (d:Bool) (s:State)
    (stage:Rolling1588.Integer.Stage base d x p i s.basis) : Domain i x p s:=by
  obtain ⟨raw,good,bits⟩:=stage
  refine ⟨⟨s.phase,raw.basis⟩,⟨rfl,?_⟩,good⟩
  intro q out
  change s.basis q=raw.basis q
  rw [bits];exact run_preserves_outside _ [] raw _ (fun mem=>out (history_only i hi d q mem))

theorem leaves_reference (i x p:Nat) (hi:i≤512) (d:Bool) (s:State) (dom:Domain i x p s) :
    ∃original:State,Rolling1588.Integer.Stage base d x p i original.basis ∧ Coherent i s original := by
  obtain ⟨ref,match',good⟩:=dom
  let original:State:=⟨s.phase,(run (Rolling1588.Integer.encodePrefix base d i) [] ref).basis⟩
  refine ⟨original,⟨ref,good,rfl⟩,rfl,?_⟩
  intro q off
  exact (match'.2 q off).trans (run_preserves_outside _ [] ref _ (fun mem=>off (history_only i hi d q mem))).symm

theorem reads_now {i:Nat} (hi:i<512) {s ref:State} (same:Coherent i s ref) :
    ∀q∈(W.compactSkywalkTickLayout base i).wires.toFinset,s.basis q=ref.basis q :=
  fun q hit=>same.2 q (fun earlier=>away hi earlier (List.mem_toFinset.mp hit))

theorem match_input (L:SkywalkIntegerLayout) (A B:Int) (G:Bool) (a b:BasisState)
    (eq:∀q∈L.wires.toFinset,a q=b q) (input:SkywalkIntegerInput L A B G b) : SkywalkIntegerInput L A B G a := by
  have bits (q:Wire) (h:q∈L.a ∨ q∈L.b ∨ q=L.previous ∨ q=L.ext ∨ q=L.history ∨ q∈L.carry) : a q=b q:=by
    apply eq q <| List.mem_toFinset.mpr ?_
    simp only [SkywalkIntegerLayout.wires,SkywalkIntegerLayout.a,SkywalkIntegerLayout.b,List.mem_cons,List.mem_append] at *
    tauto
  have aw:=(signedRegValue_eq_iff _ a b).mpr (fun q h=>bits q (Or.inl h))
  have bw:=(signedRegValue_eq_iff _ a b).mpr (fun q h=>bits q (Or.inr (Or.inl h)))
  have cw:=regValue_congr L.carry a b (fun q h=>bits q (by simp [h]))
  obtain ⟨va,vb,g,e,h,c⟩:=input
  exact ⟨aw.trans va,bw.trans vb,(bits _ (by simp)).trans g,(bits _ (by simp)).trans e,(bits _ (by simp)).trans h,cw.trans c⟩

end ECDSAAdd.Entrant.StairPacket.WideReference

end





section

namespace ECDSAAdd.Entrant.StairPacket.EndTick
open Arithmetic MappedCompressed Secp256k1 ArchiveBoundary270 ParkEndpoint
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
attribute [local irreducible] run
end ECDSAAdd.Entrant.StairPacket.EndTick

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave225Core
open Arithmetic Partial Leave225SignClose Leave225Selector LeaveSelector Leave225Barrel Leave225High Leave225Word Leave225Join
open HighBankBarrel Leave225RetireActual Leave225OutputPorts
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

end ECDSAAdd.Entrant.StairPacket.Leave225Core

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave225EraseActual
open Arithmetic Partial PortalAnd LeaveCompanion LeaveCompanion225
set_option maxRecDepth 60000
set_option maxHeartbeats 3000000

end ECDSAAdd.Entrant.StairPacket.Leave225EraseActual

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave225Loaded
open Arithmetic LeaveSelector Leave225Selector Leave225RetireActual SkywalkNat IntegerHigh
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000

end ECDSAAdd.Entrant.StairPacket.Leave225Loaded

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave225Restored
open Arithmetic SkywalkNat Shadow PortalValues LeaveCompanion LeaveCompanion225
set_option maxHeartbeats 1500000
attribute [local irreducible] SkywalkNat.step

end ECDSAAdd.Entrant.StairPacket.Leave225Restored

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave225TailFlags
open Arithmetic Partial LeaveCompanion LeaveCompanion225 Leave225OutputPorts
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000

end ECDSAAdd.Entrant.StairPacket.Leave225TailFlags

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave240Core
open Arithmetic Partial Leave240SignClose Leave240Selector LeaveSelector Leave240Barrel Leave240High Leave240Word Leave240Join
open HighBankBarrel Leave240RetireActual Leave240OutputPorts
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

end ECDSAAdd.Entrant.StairPacket.Leave240Core

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave240EraseActual
open Arithmetic Partial PortalAnd LeaveCompanion LeaveCompanion240
set_option maxRecDepth 60000
set_option maxHeartbeats 3000000

end ECDSAAdd.Entrant.StairPacket.Leave240EraseActual

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave240Loaded
open Arithmetic LeaveSelector Leave240Selector Leave240RetireActual SkywalkNat IntegerHigh
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000

end ECDSAAdd.Entrant.StairPacket.Leave240Loaded

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave240Restored
open Arithmetic SkywalkNat Shadow PortalValues LeaveCompanion LeaveCompanion240
set_option maxHeartbeats 1500000
attribute [local irreducible] SkywalkNat.step

end ECDSAAdd.Entrant.StairPacket.Leave240Restored

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave240TailFlags
open Arithmetic Partial LeaveCompanion LeaveCompanion240 Leave240OutputPorts
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000

end ECDSAAdd.Entrant.StairPacket.Leave240TailFlags

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave255Core
open Arithmetic Partial Leave255SignClose Leave255Selector LeaveSelector Leave255Barrel Leave255High Leave255Word Leave255Join
open HighBankBarrel Leave255RetireActual Leave255OutputPorts
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

end ECDSAAdd.Entrant.StairPacket.Leave255Core

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave255EraseActual
open Arithmetic Partial PortalAnd LeaveCompanion LeaveCompanion255
set_option maxRecDepth 60000
set_option maxHeartbeats 3000000

end ECDSAAdd.Entrant.StairPacket.Leave255EraseActual

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave255Loaded
open Arithmetic LeaveSelector Leave255Selector Leave255RetireActual SkywalkNat IntegerHigh
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000

end ECDSAAdd.Entrant.StairPacket.Leave255Loaded

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave255Restored
open Arithmetic SkywalkNat Shadow PortalValues LeaveCompanion LeaveCompanion255
set_option maxHeartbeats 1500000
attribute [local irreducible] SkywalkNat.step

end ECDSAAdd.Entrant.StairPacket.Leave255Restored

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave255TailFlags
open Arithmetic Partial LeaveCompanion LeaveCompanion255 Leave255OutputPorts
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000

end ECDSAAdd.Entrant.StairPacket.Leave255TailFlags

end

section

namespace ECDSAAdd.Entrant.StairPacket
open Arithmetic MappedCompressed IntegerPacket EnterProof PortalValues
set_option maxRecDepth 18000
set_option maxHeartbeats 2500000
attribute [local irreducible] run
theorem masked_body (P Q:Program) (qs tags:List Wire) (s:State) (m t:List Bool)
    (blank:∀q∈tags,q∉wires P) (away:∀q∈qs,q∉tags)
    (steady:∀s:State,∀q∈qs,(run Q t s).basis q=s.basis q) :
    ∀q∈qs,(run Q t (run P m s)).basis q=(run Q t (run P m (eraseSites tags s))).basis q:=by
  intro q h
  rw [steady _ q h,steady _ q h,erase_run tags P blank]
  simp [eraseSites,away _ h]
namespace NativePack240
end NativePack240
namespace NativePack255
end NativePack255

end ECDSAAdd.Entrant.StairPacket

end

section

namespace ECDSAAdd.Entrant.StairPacket.ParkEndpoint
open Arithmetic MappedCompressed IntegerPacket RailPair Portal270Flag ArchiveBoundary270
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def ordinary (q:Wire) : Prop := q∉src ∧ q∉dst ∧ q≠1700 ∧ q≠1698 ∧ q≠1699 ∧ q∉sites hiPairs
instance (q:Wire) : Decidable (ordinary q):=by unfold ordinary;infer_instance
end ECDSAAdd.Entrant.StairPacket.ParkEndpoint

end

section

namespace ECDSAAdd.Entrant.StairPacket.WideReference
open Arithmetic MappedCompressed SkywalkRails
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
def canonical (i x p:Nat) := SkywalkTrace.next^[i] (encode false false x p)
def unsigned (i x p:Nat) := SkywalkNat.step^[i] (SkywalkNat.init x p)
structure Bounds (x p:Nat) : Prop where
  positive : 0<p
  nonzero : 0<x
  odd : p%2=1
  cap : p<2^256
  gap : p+2^32≤2^256
  small : x<p
  coprime : x.Coprime p
def InputAt (i:Nat) (z:SkywalkRails.State) (s:State):=SkywalkIntegerInput (W.compactSkywalkTickLayout base i) z.a z.b z.g s.basis
theorem fixed_input (i x p:Nat) (hi:i<512) (good:Bounds x p) (s:State) (dom:Domain i x p s):
    InputAt i (canonical i x p) s:=by
  obtain ⟨ref,stage,match'⟩:=leaves_reference i x p (by omega) true s dom
  exact match_input _ _ _ _ _ _ (reads_now hi match')
    (original_input true x p i good.positive good.nonzero good.odd good.cap good.gap good.small good.coprime hi ref stage)
theorem unique_input {i:Nat} {s:State} {a b:SkywalkRails.State} (left:InputAt i a s) (right:InputAt i b s):a=b:=
  SkywalkRails.State.ext (left.1.symm.trans right.1) (left.2.1.symm.trans right.2.1) (left.2.2.1.symm.trans right.2.2.1)
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.WideReference.advance_signed_gen
end ECDSAAdd.Entrant.StairPacket.WideReference

end



section

namespace ECDSAAdd.Entrant.StairPacket.Leave225Front
open Arithmetic Partial PortalValues LeaveCompanion LeaveCompanion225 Leave225InputScan LeaveReadoutFrame
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

end ECDSAAdd.Entrant.StairPacket.Leave225Front

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave225Mirror
open GateMirror
set_option maxRecDepth 45000
set_option maxHeartbeats 9000000
end ECDSAAdd.Entrant.StairPacket.Leave225Mirror

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave225Routed
open Arithmetic Partial IntegerHigh LeaveSelector Leave225Selector Leave225RetireActual Leave225Barrel Leave225High Leave225Word Leave225Join
open LeaveReadoutFrame Leave225OutputPorts HighBankBarrel
set_option maxRecDepth 50000
set_option maxHeartbeats 2500000

end ECDSAAdd.Entrant.StairPacket.Leave225Routed

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave240Front
open Arithmetic Partial PortalValues LeaveCompanion LeaveCompanion240 Leave240InputScan LeaveReadoutFrame
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

end ECDSAAdd.Entrant.StairPacket.Leave240Front

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave240Mirror
open GateMirror
set_option maxRecDepth 45000
set_option maxHeartbeats 9000000
end ECDSAAdd.Entrant.StairPacket.Leave240Mirror

end
end
-- ==== w4: step 5: par-c1 Fam3/Fam4, K1 (Fam5 by renaming), Fam5 downstream, Fam6 ====
-- ---- w4 step 5: ParC1/Fam3.lean ----

/-! par-c1: generic leave families, batch 3: the entry of the leave (dadon's `Leave{s}InputScan`,
`Leave{s}CompanionInput`, `Leave{s}EraseActual`). The scan is par-b's fixed segment `leaveFix0`, identified with
dadon's `RailPair.scan` and the stock packet's ports by small decides over the window blocks. -/

-- stack-split: close scopes open at original line 17641
end
end
end
