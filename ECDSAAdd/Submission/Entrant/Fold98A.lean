import ECDSAAdd.Submission.Entrant.QTop
import ECDSAAdd.Framework.WireRenamePool
import ECDSAAdd.Framework.FiniteUnitary
import ECDSAAdd.Challenge.Contract
import ECDSAAdd.Arithmetic.MeasuredArithmeticPhysical
import ECDSAAdd.Arithmetic.SignedWord
import ECDSAAdd.Math.SkywalkTerminationBudget
import ECDSAAdd.Math.SkywalkTrace
import ECDSAAdd.Framework.MeasuredLocality
import ECDSAAdd.Arithmetic.RecordedRailRippleCertificate
import ECDSAAdd.Arithmetic.SignedWordBits
import ECDSAAdd.Arithmetic.SignedHalf
import ECDSAAdd.Arithmetic.BalancedCoreLayoutProof
import ECDSAAdd.Arithmetic.RecordedRailVentedProof
import ECDSAAdd.Framework.WireRename
import ECDSAAdd.Framework.Cost
import ECDSAAdd.Framework.PacketSequenceFrame
import ECDSAAdd.Arithmetic.MappedCompressedAllocationSites
import ECDSAAdd.Arithmetic.SwapRegisters
import ECDSAAdd.Arithmetic.DisjointPrograms
import ECDSAAdd.Arithmetic.PointSquarePhysical
import ECDSAAdd.Framework.WireRenameComposition
import ECDSAAdd.Framework.WireRenameEquivalence
import ECDSAAdd.Submission.Entrant.FullLogic
import ECDSAAdd.Framework.CleanWireRebind
import ECDSAAdd.Arithmetic.Copy
import ECDSAAdd.Arithmetic.MappedSubtract
import ECDSAAdd.Arithmetic.SkywalkIntegerTick
import ECDSAAdd.Arithmetic.ValueBodyPhysical
import ECDSAAdd.Baselines.SlotSignedInteger
import ECDSAAdd.Math.SkywalkNat
import ECDSAAdd.Submission.Entrant.Prelude
import ECDSAAdd.Arithmetic.CompactWalkPhysical
import ECDSAAdd.Arithmetic.Reduction
import ECDSAAdd.Arithmetic.Registers
import ECDSAAdd.Arithmetic.Rotate
import ECDSAAdd.Arithmetic.Shift
import ECDSAAdd.Framework.GateInverse
import ECDSAAdd.Framework.Syntax
import Mathlib.Tactic.Sat.FromLRAT

section
section

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairDivLoanEp3_at_StairSideA` -/
section Merge_StairDivLoanEp3_at_StairSideA

/-!
# Division-endpoint loan: lift of `cellDecoderLoan_run_eq` through the endpoint wrappers

`endPacket760DivLoan` and `R2SqEp760.endPacket760 true` differ only in the decoder inside
`renameProgram (swap 760 717) ∘ renameProgram (shifted pi0) ∘ ControlLoan1589.loanWindow 510 2409 719`.
The lift follows the record's route (`endHalf_run_eq`, `rawEnd_run_eq`, `rawEnd_frame`,
`endPacket_frame`, `endPacket760_run_eq`) with same-record equalities at every layer, and uses
record independence of `endPacket760 true` (phase from `endPacket760_frame`) at the end.
-/

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.Rolling1588Lifetime

open Arithmetic MappedCompressed DirectSkywalk Secp256k1 BalancedField OffsetBorrowedCanonical
attribute [local irreducible] run wires

/-! ## Copies of private record lemmas (`QTop.lean`, same statements) -/

theorem work_away' (q : Wire) (hq : q∈Q6EndpointCell.workIds.map base) :
    q∉(balancedSharedPorts base (base 2409)).r ∧
      q∉(balancedSharedPorts base (base 2409)).y := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hq
  simp only [Q6EndpointCell.workIds,List.mem_append,List.mem_cons,List.not_mem_nil,
    List.mem_range'_1,or_false] at hi
  rw [balancedSharedPorts_r,balancedSharedPorts_y]
  exact ⟨OwnPlusHost.not_block i 2056 256 (by omega),
    OwnPlusHost.not_block i 770 256 (by omega)⟩

theorem raw_work_clean' (origin : BasisState) (ctx : FrontierReplay1591.Context origin)
    (X Y : Fp) (s : State)
    (input : PairFrame (balancedSharedPorts base (base 2409)).r
      (balancedSharedPorts base (base 2409)).y origin (centerWord X) (centerWord Y) s.basis) :
    Q6EndpointCell.Clean base s.basis := by
  have clean := Q6EndpointCell.clean_of_env base origin ctx.env ctx.parity
  intro q hq
  have away := half_work_away q hq
  exact (input.2.2 q away.1 away.2).trans (clean q hq)

theorem endRaw_selected' (divide : Bool) :
    SW.Sel (base 2400) 1 (FrontierSW1591.rawEndS divide) (FrontierReplay1591.rawEnd divide) := by
  have nd : [base 2400,base 510,base 2409].Nodup := by decide
  exact ((SW.Sel.refl _ _ (FrontierSW1591.selHalfE_away divide)).window
    (base 510) (base 2409) (mixedTranscriptUnitTrace.getD 510 (false,false)).1 nd).cast
      (by norm_num) rfl rfl

theorem endRaw_disjoint' (isA divide : Bool) (origin : BasisState)
    (ctx : FrontierReplay1591.Context origin) :
    Disjoint (wires (Rolling1588.allEncode base isA 102)) (wires (rawEnd divide)) := by
  have old := FrontierReplay1591.rawEnd_disjoint divide ctx.hn ctx.hp
  apply Finset.disjoint_left.mpr
  intro q hq used
  have encoded : q∈wires (NewHistory5.allEncode base 102) := by
    rw [Rolling1588.allEncode_support_eq] at hq
    exact hq
  exact Finset.disjoint_left.mp old encoded
    ((endRaw_selected' divide).sub.wires_sub (Finset.mem_of_mem_erase (rawEnd_support divide used)))

theorem allEncode_far' (isA : Bool) (q : Nat) (low : 512≤q) (high : q<1028 ∨ 1540≤q) :
    base q∉wires (Rolling1588.allEncode base isA 102) := by
  have support := Rolling1588.allEncode_history_support base isA 102 (by decide)
  intro used
  have member := support used
  simp only [List.mem_toFinset,List.mem_append] at member
  rcases member with member|member
  · exact OwnPlusHost.not_block q 0 512 (by omega) member
  · exact OwnPlusHost.not_block q 1028 512 (by omega) member

/-! ## Layer 1: the half -/

theorem endHalfLoan_run_eq (X Y : Fp) (t : State) (m : List Bool)
    (clean : Q6EndpointCell.Clean base t.basis)
    (self : PairFrame (Q6EndpointCell.ports base (base 2409)).r
      (Q6EndpointCell.ports base (base 2409)).y t.basis (centerWord X) (centerWord Y) t.basis)
    (hend : (X+(if t.basis (base 2409) then Y else -Y))/2=Y) :
    run endHalfLoan m t = run (endHalf true) m t := by
  have k : measurementCount (CompareDecoder.cellDecoderNext)=514 := decoder_counts_actual.2
  have dec := CompareDecoder.cellDecoderNext_frame t.basis
    (TerminalGraphEndpoint.clean_decoder base (base 2409) t.basis clean) X Y
    hend t (m.take 514) self
  change (run (CompareDecoder.cellDecoderNext) (m.take 514) t).phase=t.phase ∧ _ at dec
  have m512 : base 512∈Q6EndpointCell.workIds.map base :=
    List.mem_map.mpr ⟨512,by simp [Q6EndpointCell.workIds,List.mem_range'_1],rfl⟩
  have away : base 512∉(Q6EndpointCell.ports base (base 2409)).r ∧
      base 512∉(Q6EndpointCell.ports base (base 2409)).y := by
    rw [Q6EndpointCell.ports_r,Q6EndpointCell.ports_y]
    exact ⟨OwnPlusHost.not_block 512 2056 256 (by omega),OwnPlusHost.not_block 512 770 256 (by omega)⟩
  have z512 : (run (CompareDecoder.cellDecoderNext) (m.take 514) t).basis (base 512)=false :=
    (dec.2.2.2 _ away.1 away.2).trans (clean _ m512)
  have eqDec := CompareDecoder.BoundaryLoan.cellDecoderLoan_run_eq_frame t.basis
    (TerminalGraphEndpoint.clean_decoder base (base 2409) t.basis clean) X Y hend t self
    (m.take (measurementCount CompareDecoder.BoundaryLoan.cellDecoderLoan)) (m.take 514)
  rw [endHalfLoan, run_append, eqDec, InverseEndpointWires.pad_run 507 (base 512) _ _ z512,
    endHalf_true, run_append, k, InverseEndpointWires.pad_run 507 (base 512) _ _ z512]

end ECDSAAdd.Entrant.Rolling1588Lifetime
end Merge_StairDivLoanEp3_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairDivLoanEp4_at_StairSideA` -/
section Merge_StairDivLoanEp4_at_StairSideA

/-!
# Division-endpoint loan: lift of `cellDecoderLoan_run_eq` through the endpoint wrappers

`endPacket760DivLoan` and `R2SqEp760.endPacket760 true` differ only in the decoder inside
`renameProgram (swap 760 717) ∘ renameProgram (shifted pi0) ∘ ControlLoan1589.loanWindow 510 2409 719`.
The lift follows the record's route (`endHalf_run_eq`, `rawEnd_run_eq`, `rawEnd_frame`,
`endPacket_frame`, `endPacket760_run_eq`) with same-record equalities at every layer, and uses
record independence of `endPacket760 true` (phase from `endPacket760_frame`) at the end.
-/

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.Rolling1588Lifetime

open Arithmetic MappedCompressed DirectSkywalk Secp256k1 BalancedField OffsetBorrowedCanonical
attribute [local irreducible] run wires

/-! ## Layer 2: the loan window -/

theorem rawEndLoan_run_eq (X Y : Fp) (s : State) (m : List Bool)
    (clean : Q6EndpointCell.Clean base s.basis) (flagIn : s.basis (base 2409)=false)
    (rValue : regValue (balancedSharedPorts base (base 2409)).r s.basis=centerWord X)
    (yValue : regValue (balancedSharedPorts base (base 2409)).y s.basis=centerWord Y)
    (hend : (X+(if s.basis (base 510) then Y else -Y))/2=Y) :
    run rawEndLoan m s=run (rawEnd true) m s := by
  let copied := run [.CX (base 510) (base 2409)] [] s
  have flagAway : base 2409∉(balancedSharedPorts base (base 2409)).r ∧
      base 2409∉(balancedSharedPorts base (base 2409)).y := by
    rw [balancedSharedPorts_r,balancedSharedPorts_y]
    exact ⟨OwnPlusHost.not_block 2409 2056 256 (by omega),
      OwnPlusHost.not_block 2409 770 256 (by omega)⟩
  have copiedSame (q : Wire) (away : q≠base 2409) : copied.basis q=s.basis q := by
    simp only [copied,run,writeBit,Function.update_of_ne away]
  have copiedClean : Q6EndpointCell.Clean base copied.basis := by
    intro q hq
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hq
    rw [copiedSame _ (HostOB5.host_ne i 2409 (by have b:=Q6EndpointCell.work_bound i hi;omega))]
    exact clean _ (List.mem_map.mpr ⟨i,hi,rfl⟩)
  have self : PairFrame (Q6EndpointCell.ports base (base 2409)).r
      (Q6EndpointCell.ports base (base 2409)).y copied.basis
      (centerWord X) (centerWord Y) copied.basis := by
    refine ⟨?_,?_,fun _ _ _ => rfl⟩
    · rw [Q6EndpointCell.ports_r]
      exact (regValue_congr _ _ _ (fun q hq => copiedSame q
        (fun eq => flagAway.1 (eq ▸ hq)))).trans rValue
    · rw [Q6EndpointCell.ports_y]
      exact (regValue_congr _ _ _ (fun q hq => copiedSame q
        (fun eq => flagAway.2 (eq ▸ hq)))).trans yValue
  have hn := Q6EndpointCell.ports_nodup_injective base (base 2409) base_injective (by
    intro member
    obtain ⟨i,hi,eq⟩ := List.mem_map.mp member
    have same := base_injective eq
    have bound := Q6EndpointCell.ids_bound i hi
    omega)
  have selected : copied.basis (base 2409)=s.basis (base 510) := by
    simp only [copied,run,writeBit,Function.update_self,flagIn,Bool.false_xor]
  have half := Q6EndpointCell.halfE_frame true base (base 2409) hn copied.basis
    copiedClean X Y (by rw [selected];exact fun _ => hend) copied m self
  have carryMember : base 719∈Q6EndpointCell.workIds.map base :=
    List.mem_map.mpr ⟨719,by simp [Q6EndpointCell.workIds,List.mem_range'_1],rfl⟩
  have carryAway := work_away' _ carryMember
  have keep : (run (Q6EndpointCell.halfE true base (base 2409)) m copied).basis (base 2409)=
      copied.basis (base 2409) := by
    exact half.2.2.2 _ (by simpa only [Q6EndpointCell.ports_r] using flagAway.1)
      (by simpa only [Q6EndpointCell.ports_y] using flagAway.2)
  have carryOut : (run (Q6EndpointCell.halfE true base (base 2409)) m copied).basis
      (base 719)=false := by
    exact (half.2.2.2 _ (by simpa only [Q6EndpointCell.ports_r] using carryAway.1)
      (by simpa only [Q6EndpointCell.ports_y] using carryAway.2)).trans
      (copiedClean _ carryMember)
  have same (r : List Bool) : run (endHalf true) r (run [.CX (base 510) (base 2409)] [] s)=
      run (Q6EndpointCell.halfE true base (base 2409)) r (run [.CX (base 510) (base 2409)] [] s) :=
    endHalf_run_eq true X Y copied r copiedClean self (by rw [selected];exact fun _ => hend)
      (fun h => by cases h)
  have keep' : (run (endHalf true) m copied).basis (base 2409)=copied.basis (base 2409) :=
    (congrArg (fun st : State => st.basis (base 2409)) (same m)).trans keep
  have carryOut' : (run (endHalf true) m copied).basis (base 719)=false :=
    (congrArg (fun st : State => st.basis (base 719)) (same m)).trans carryOut
  have sameL (r : List Bool) : run endHalfLoan r (run [.CX (base 510) (base 2409)] [] s)=
      run (endHalf true) r (run [.CX (base 510) (base 2409)] [] s) :=
    endHalfLoan_run_eq X Y copied r copiedClean self (by rw [selected];exact hend)
  have keepL : (run endHalfLoan m copied).basis (base 2409)=copied.basis (base 2409) :=
    (congrArg (fun st : State => st.basis (base 2409)) (sameL m)).trans keep'
  have carryOutL : (run endHalfLoan m copied).basis (base 719)=false :=
    (congrArg (fun st : State => st.basis (base 719)) (sameL m)).trans carryOut'
  have loanR := ControlLoan1589.loanWindow_eq _ _ _ _ s m
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    endHalfTrue_free flagIn (clean _ carryMember) keep' carryOut'
  have loanL := ControlLoan1589.loanWindow_eq _ _ _ _ s m
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    endHalfLoan_free flagIn (clean _ carryMember) keepL carryOutL
  have ne : base 2409 ≠ base 510 := by decide +kernel
  have agree : (run (endHalf true) m copied).basis (base 2409) =
      (run (endHalf true) m copied).basis (base 510) := by
    rw [keep', selected, run_preserves_outside _ _ _ _ endHalfTrue_free,
      copiedSame _ (Ne.symm ne)]
  rw [rawEndLoan, loanL, rawEnd, loanR, selW_run, selW_run, sameL m,
    meas_sel _ _ ne _ agree, meas_sel _ _ ne _ agree]

end ECDSAAdd.Entrant.Rolling1588Lifetime
end Merge_StairDivLoanEp4_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairDivLoanEndpoint_at_StairSideA` -/
section Merge_StairDivLoanEndpoint_at_StairSideA

/-!
# Division-endpoint loan: lift of `cellDecoderLoan_run_eq` through the endpoint wrappers

`endPacket760DivLoan` and `R2SqEp760.endPacket760 true` differ only in the decoder inside
`renameProgram (swap 760 717) ∘ renameProgram (shifted pi0) ∘ ControlLoan1589.loanWindow 510 2409 719`.
The lift follows the record's route (`endHalf_run_eq`, `rawEnd_run_eq`, `rawEnd_frame`,
`endPacket_frame`, `endPacket760_run_eq`) with same-record equalities at every layer, and uses
record independence of `endPacket760 true` (phase from `endPacket760_frame`) at the end.
-/

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.Rolling1588Lifetime

open Arithmetic MappedCompressed DirectSkywalk Secp256k1 BalancedField OffsetBorrowedCanonical
attribute [local irreducible] run wires

/-! ## Layer 3: the encoded frame -/

theorem rawEndLoan_far_or (q : Wire) (used : q ∈ wires rawEndLoan) :
    q ∈ wires (rawEnd true) ∨ (528 ≤ q ∧ (q < 1044 ∨ 1556 ≤ q)) := by
  simp only [rawEndLoan, ControlLoan1589.loanWindow, wires_append, Finset.mem_union,
    renameProgram_support, Finset.mem_image] at used
  rcases used with (h | ⟨w, hw, rfl⟩) | h
  · left
    simp only [rawEnd, ControlLoan1589.loanWindow, wires_append, Finset.mem_union]
    exact Or.inl (Or.inl h)
  · have far := endHalfLoan_far w hw
    by_cases e : w = base 719
    · left
      subst e
      rw [Equiv.swap_apply_left]
      simp only [rawEnd, ControlLoan1589.loanWindow, wires_append, Finset.mem_union]
      exact Or.inl (Or.inl (by simp [wires, Instr.wires]))
    · right
      have ne510 : w ≠ base 510 := by
        intro h
        have lo := far.1
        rw [h] at lo
        exact absurd lo (by decide)
      rw [Equiv.swap_apply_of_ne_of_ne e ne510]
      exact far
  · left
    simp only [rawEnd, ControlLoan1589.loanWindow, wires_append, Finset.mem_union]
    exact Or.inr h

theorem rawEndLoan_disjoint (isA : Bool) (origin : BasisState)
    (ctx : FrontierReplay1591.Context origin) :
    Disjoint (wires (Rolling1588.allEncode base isA 102)) (wires rawEndLoan) := by
  have old := endRaw_disjoint' isA true origin ctx
  apply Finset.disjoint_left.mpr
  intro q hq used
  rcases rawEndLoan_far_or q used with inR | far
  · exact Finset.disjoint_left.mp old hq inR
  · have f1 : (528 : Nat) ≤ (q : Nat) := far.1
    have f2 : (q : Nat) < 1044 ∨ (1556 : Nat) ≤ (q : Nat) := far.2
    have e : q = base (q - 16) :=
      (Nat.sub_add_cancel (Nat.le_trans (by decide : (16 : Nat) ≤ 528) f1)).symm
    have high : q - 16 < 1028 ∨ 1540 ≤ q - 16 := by
      rcases f2 with h | h
      · exact Or.inl (Nat.sub_lt_left_of_lt_add (Nat.le_trans (by decide : (16 : Nat) ≤ 528) f1) h)
      · exact Or.inr (Nat.le_sub_of_add_le h)
    rw [e] at hq
    exact allEncode_far' isA (q - 16) (Nat.le_sub_of_add_le f1) high hq

theorem rawEndLoan_encoded (isA : Bool) (origin : BasisState)
    (ctx : FrontierReplay1591.Context origin) (enabled : origin (base 2400)=true)
    (X Y : Fp) (hend : (Replay5.endPayload true origin (X,Y)).1=Y) (s : State) (m : List Bool)
    (input : Rolling1588.EncodedFieldFrame5 base (base 2409) isA origin X Y s) :
    run rawEndLoan m s = run (rawEnd true) m s := by
  obtain ⟨raw,_,frame,encoded⟩ := input
  have outside (q : Nat) (hq : q=510 ∨ q=2400 ∨ q=2409) :
      raw.basis (base q)=origin (base q) := by
    apply frame.2.2
    · rw [balancedSharedPorts_r]
      exact OwnPlusHost.not_block q 2056 256 (by omega)
    · rw [balancedSharedPorts_y]
      exact OwnPlusHost.not_block q 770 256 (by omega)
  have directEnd : (X+(if raw.basis (base 510) then Y else -Y))/2=Y := by
    simpa only [Replay5.endPayload,mixedTranscriptBit,enabled,if_true,
      outside 510 (by simp)] using hend
  have loan := rawEndLoan_run_eq X Y raw m (raw_work_clean' origin ctx X Y raw frame)
    ((outside 2409 (by simp)).trans ctx.hg0) frame.1 frame.2.1 directEnd
  rw [encoded,
    ← run_disjoint_commute (Rolling1588.allEncode base isA 102) rawEndLoan
      (rawEndLoan_disjoint isA origin ctx) [] m raw,
    ← run_disjoint_commute (Rolling1588.allEncode base isA 102) (rawEnd true)
      (endRaw_disjoint' isA true origin ctx) [] m raw,
    loan]

/-! ## Layers 4–5: the two renamings -/

theorem endPacketLoan_run_eq (isA : Bool) (origin : BasisState)
    (ctx : FrontierReplay1591.Context origin) (enabled : origin (base 2400)=true)
    (X Y : Fp) (hend : (Replay5.endPayload true origin (X,Y)).1=Y) (s : State) (m : List Bool)
    (input : Rolling1588.EncodedFieldFrame5 base (base 2409) isA origin X Y s) :
    run (renameProgram (shifted Placement5.pi0) rawEndLoan) m s =
      run (renameProgram (shifted Placement5.pi0) (rawEnd true)) m s := by
  have zeroIn := Rolling1588.encoded_zero_region base (base 2409) isA ctx.hn (ctx.hp _ (by simp))
    origin ctx.env ctx.legal X Y s input
  have fixS : pullState (shifted Placement5.pi0) s = s :=
    Placement5.shifted_zero_boundary Placement5.pi0 Placement5.pi0_outside s zeroIn
  apply pullState_perm_injective (shifted Placement5.pi0)
  rw [ECDSAAdd.run_rename _ (shifted Placement5.pi0).injective,
    ECDSAAdd.run_rename _ (shifted Placement5.pi0).injective, fixS]
  exact rawEndLoan_encoded isA origin ctx enabled X Y hend s m input

theorem endPacket760DivLoan_same_record (isA : Bool) (origin : BasisState)
    (ctx : FrontierReplay1591.Context origin) (enabled : origin (base 2400)=true)
    (X Y : Fp) (hend : (Replay5.endPayload true origin (X,Y)).1=Y) (s : State) (m : List Bool)
    (input : Rolling1588.EncodedFieldFrame5 base (base 2409) isA origin X Y s) :
    run CompareDecoder.BoundaryLoan.endPacket760DivLoan m s =
      run (R2SqEp760.endPacket760 true) m s := by
  have fixS : pullState (Equiv.swap (base 760) (base 717)) s = s :=
    pullState_zero_swap (base 760) (base 717) s
      (R2SqEp760.encoded5_760 origin ctx X Y s input) (R2SqEp760.encoded5_717 origin ctx X Y s input)
  rw [endPacket760DivLoan_shape, endPacket760_true_shape]
  apply pullState_perm_injective (Equiv.swap (base 760) (base 717))
  rw [ECDSAAdd.run_rename _ (Equiv.swap (base 760) (base 717)).injective,
    ECDSAAdd.run_rename _ (Equiv.swap (base 760) (base 717)).injective, fixS]
  exact endPacketLoan_run_eq isA origin ctx enabled X Y hend s m input

end ECDSAAdd.Entrant.Rolling1588Lifetime

namespace ECDSAAdd.Entrant.CompareDecoder.BoundaryLoan

open Arithmetic MappedCompressed BalancedField

/-- The loaned division endpoint runs as the record's division endpoint
(hypotheses as `R2SqEp760.endPacket760_run_eq` with `divide = true`). -/
theorem endPacket760DivLoan_run_eq (isA : Bool) (origin : BasisState)
    (ctx : FrontierReplay1591.Context origin) (enabled : origin (base 2400) = true)
    (X Y : Fp) (hend : (Replay5.endPayload true origin (X, Y)).1 = Y)
    (s : State) (m n : List Bool)
    (input : Rolling1588.EncodedFieldFrame5 base (base 2409) isA origin X Y s) :
    run endPacket760DivLoan m s = run (R2SqEp760.endPacket760 true) n s := by
  have phase : ∀ r, (run (R2SqEp760.endPacket760 true) r s).phase = s.phase := fun r =>
    (R2SqEp760.endPacket760_frame isA true origin ctx enabled X Y (fun _ => hend)
      (fun h => by cases h) s r input).1
  exact (Rolling1588Lifetime.endPacket760DivLoan_same_record isA origin ctx enabled X Y hend s m
    input).trans (StairDivLoanTop.tapeFree_of_phase _ s phase m n)

end ECDSAAdd.Entrant.CompareDecoder.BoundaryLoan
end Merge_StairDivLoanEndpoint_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairBridgeDomain_at_StairSideA` -/
section Merge_StairBridgeDomain_at_StairSideA

/-!
# Real-walk checkpoint domain and width bridge

This file derives the codec and moved-tick arithmetic premises from the
record's actual 256-bit Skywalk hypotheses.  No checkpoint state, domain, or
fit predicate is assumed as a field of a primitive-provider structure.
-/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

namespace ECDSAAdd.Entrant.StairBridgeDomain

open ECDSAAdd Arithmetic





/-- The canonical sign agrees with the encoded sign away from zero and is
forced to `false` at zero. -/
theorem checkpointSign_encode (G S : Bool) (u v : Nat) :
    checkpointSign
        (SkywalkRails.encode G S (u : Int) (v : Int)) =
      if u = 0 then false else S := by
  cases G <;> cases S <;> by_cases hu : u = 0 <;>
    simp [checkpointSign, SkywalkRails.encode, SkywalkRails.signed,
      SkywalkRails.neg, hu] <;> omega



/-- Iterated protected exponent budget, including terminal padding.  The
terminal branch uses coprimality to derive `(u,v)=(0,1)` and therefore needs
only one remaining exponent bit. -/
theorem iter_exponent_budget : ∀ (i a b : Nat) (z : SkywalkNat.State),
    0 < z.v → z.v % 2 = 1 → z.u.Coprime z.v →
      z.u < 2 ^ a → z.v < 2 ^ b → i < a + b →
      ∃ a' b', a' + b' ≤ a + b - i ∧
        (SkywalkNat.step^[i] z).u < 2 ^ a' ∧
        (SkywalkNat.step^[i] z).v < 2 ^ b' := by
  intro i
  induction i with
  | zero =>
      intro a b z hv hodd hcop hu hvb hi
      exact ⟨a, b, by simp, hu, hvb⟩
  | succ i ih =>
      intro a b z hv hodd hcop hu hvb hi
      by_cases hz : z.u = 0
      · have hvone : z.v = 1 := by
          have hgcd : z.u.gcd z.v = 1 := hcop
          rwa [hz, Nat.gcd_zero_left] at hgcd
        rw [SkywalkNat.iter_fixed_of_u_zero z (i + 1) hz, hz, hvone]
        exact ⟨0, 1, by omega, by norm_num, by norm_num⟩
      · obtain ⟨a₁, b₁, hsum, hu₁, hv₁⟩ :=
          SkywalkNat.step_exponent_budget z a b
            (Nat.pos_of_ne_zero hz) hv hu hvb
        have valid := SkywalkNat.step_v_odd_pos z hv hodd
        have cop := SkywalkNat.step_coprime z hodd hcop
        obtain ⟨a₂, b₂, hsum₂, hu₂, hv₂⟩ :=
          ih a₁ b₁ (SkywalkNat.step z) valid.1 valid.2 cop hu₁ hv₁ (by omega)
        rw [Function.iterate_succ_apply]
        exact ⟨a₂, b₂, by omega, hu₂, hv₂⟩


/-- The actual walk state at every stair checkpoint is in the codec domain.
The strict sum bound and bit-length-sum bound both come from the protected
exponent budget; the zero clause also proves sign normalization. -/
theorem real_codecDomain (x p i : Nat)
    (hp0 : 0 < p) (hx0 : 0 < x) (hodd : p % 2 = 1)
    (hp : p < 2 ^ 256) (hx : x < p) (hcop : x.Coprime p)
    (hi : i ≤ 509) :
    StairCodec.CodecDomain (512 - i)
      (realNatState x p i).u (realNatState x p i).v
      (realSign x p i) := by
  let z := realNatState x p i
  have valid := SkywalkNat.iter_valid i (SkywalkNat.init x p) hp0 hodd
  have zcop : z.u.Coprime z.v := by
    change (SkywalkNat.step^[i] (SkywalkNat.init x p)).u.Coprime
      (SkywalkNat.step^[i] (SkywalkNat.init x p)).v
    exact valid.2.2.trans hcop
  obtain ⟨a, b, hab, hua, hvb⟩ :=
    iter_exponent_budget i 256 256 (SkywalkNat.init x p)
      hp0 hodd hcop (hx.trans hp) hp (by omega)
  change z.u < 2 ^ a at hua
  change z.v < 2 ^ b at hvb
  have hbu := natBitLength_le_of_lt_pow z.u a hua
  have hbv := natBitLength_le_of_lt_pow z.v b hvb
  have hsum := W.iter_sum_width x p i hp0 hx0 hodd hp hx hcop (by omega)
  change z.u + z.v ≤ 2 ^ (511 - i) at hsum
  have hpow : 2 ^ (511 - i) < 2 ^ (512 - i) := by
    have he : 512 - i = (511 - i) + 1 := by omega
    rw [he, pow_succ]
    have hpos : 0 < 2 ^ (511 - i) := by positivity
    omega
  have hbits :
      StairCodec.natBitLength (realNatState x p i).u +
        StairCodec.natBitLength (realNatState x p i).v ≤ 512 - i := by
    change StairCodec.natBitLength z.u + StairCodec.natBitLength z.v ≤ 512 - i
    omega
  refine ⟨by omega, valid.1, valid.2.1, lt_of_le_of_lt hsum hpow,
    hbits, ?_⟩
  intro hzero
  have vone : z.v = 1 := by
    have hgcd : z.u.gcd z.v = 1 := zcop
    rwa [hzero, Nat.gcd_zero_left] at hgcd
  refine ⟨vone, ?_⟩
  obtain ⟨G, S, encoded⟩ :=
    SkywalkTrace.iter_encoded i false false (SkywalkNat.init x p) hp0 hodd
  change realRails x p i =
    SkywalkRails.encode G S (z.u : Int) (z.v : Int) at encoded
  rw [realSign, encoded, checkpointSign_encode, hzero]
  rfl







end ECDSAAdd.Entrant.StairBridgeDomain
end Merge_StairBridgeDomain_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairFirstTickV3_at_StairSideA` -/
section Merge_StairFirstTickV3_at_StairSideA

/-!
# First moved tick on the decoded, oriented checkpoint (LT30)

At each checkpoint row `B` (start `s = startFor B` ∈ {425, 450, 465, 480, 490, 500})
the first moved tick `tickForward s = TickRanges.tick (segmentMap B) s` runs on the
decoded, ORIENTED checkpoint: the previous letter sits on the clean spare 717, and
the two rails are `orientRails (realRails x p s)`, not the record's canonical
stage.  This file proves, for every row:

* `tick_trip` — `tickReverse s ∘ tickForward s = id` on such a checkpoint
  (exit side: LT24 `rowPieces_chain.tick`, `termPieces` link `tick 500`);
* `tick_forward` — the tick advances the re-rooted local stage to `s + 1`;
* `virtual_stage` (naturality) — a local stage at `s + 1` yields a VIRTUAL state
  that agrees with the physical one outside the virtual sites (images under
  `midSegmentMap B` of the past ids `< s`, `1028 + j (j < s)` and `1797`) and
  satisfies the record's `Rolling1588.Integer.Stage (midSegmentMap B) … (s + 1)`;
* `middle_virtual` — the exact `virtual` premise of LT24's `middle_trip_local`
  / `terminal_middle_trip` (agreement on the moved middle programs' wires).

A genuine `Integer.Stage` on the moved map cannot hold physically (the moved
map puts the old letters on clean shadow labels), so the stage is stated on a
virtual state, generically in the row (`virtual_generic`).
-/

section

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

namespace ECDSAAdd.Entrant.StairFirstTickV3

open ECDSAAdd Arithmetic
open MappedCompressed StairPhysicalLayout

/-! ## Orientation is invisible after one tick (LT14 `StairScheduleRepair`) -/






/-! ## Record hypotheses and the decoded checkpoint -/






/-! ## `Decoded` from the codec output -/


/-- **`Decoded` from the codec interface.**  After `unpack B` (codec unpack and
the sign copy onto `bSite B`) the state is the decoded oriented checkpoint as
soon as `CodecInput`'s two register values hold for the real checkpoint triple,
the sum extension `base 512` and the spare `base 717` are clean, the sign copy
holds the sign, and the future words / future `s` letters / carry bank of the
tick map are clean. -/
theorem decoded_of_codec (B : Nat) (hB : B ∈ budgets) (x p : Nat) (h : RealHyp x p)
    (y : BasisState)
    (hS : regValue (StairCodec.reg (physicalLayout B).S B) y =
      (StairBridgeDomain.realNatState x p (startFor B)).u +
        (StairBridgeDomain.realNatState x p (startFor B)).v)
    (hD : regValue (StairCodec.reg (physicalLayout B).D B) y =
      StairCodec.signedWord B (StairBridgeDomain.realNatState x p (startFor B)).u
        (StairBridgeDomain.realSign x p (startFor B)))
    (h512 : y (base 512) = false)
    (hext : y (bSite B) = StairBridgeDomain.realSign x p (startFor B))
    (h717 : y zeroWire = false)
    (hfA : ∀ j, startFor B + W.compactSkywalkTickPreWidth (startFor B) ≤ j → j < 770 →
      y (segmentMap B j) = false)
    (hfB : ∀ j, 770 + W.compactSkywalkTickPreWidth (startFor B) ≤ j → j < 1028 →
      y (segmentMap B j) = false)
    (hfS : ∀ j, startFor B ≤ j → j < 512 → y (segmentMap B (1028 + j)) = false)
    (hcarry : regValue (wireBlock (segmentMap B) 1540 257) y = 0) :
    Decoded B x p y := by
  obtain ⟨h0, h1, _, hsub, _, _⟩ := budget_range B hB
  have domain := StairBridgeDomain.real_codecDomain x p (startFor B) h.p0 h.x0 h.odd h.lt
    h.xlt h.cop (by omega)
  rw [hsub] at domain
  have vals := canonical_values (physicalLayout B) B _ _ _ (base 512) (bSite B) domain y
    hS hD h512 hext
  unfold Decoded
  rw [StairBridgeDomain.orient_realRails x p _ h.p0 h.odd]
  refine ⟨le_rfl, ?_, ?_, ?_, ?_, hfA, hfB, hfS, hcarry⟩
  · rw [Nat.sub_self, physicalLayout_aWord B hB]
    exact vals.1
  · rw [Nat.sub_self, physicalLayout_bWord B hB]
    exact vals.2
  · rw [Nat.sub_self, segmentMap_previous B hB]
    exact h717
  · intro j h1 h2
    exact absurd h2 (by omega)

/-! ## The first moved tick: round trip and forward step -/



/-! ## Virtual sites and the virtual raw state -/












/-! ## Naturality: the local stage at `l + 1` is a record stage on a virtual state -/

/-! K4-D (replay budget): the non-virtual-id facts used by `raw_stage`, as standalone lemmas (an `omega` inside
`raw_stage` works over its whole context). -/
namespace K4DF
end K4DF




/-! ## Moved middle programs avoid the virtual sites -/





/-! ## The six rows -/








end ECDSAAdd.Entrant.StairFirstTickV3

end
end Merge_StairFirstTickV3_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairReplay_at_StairSideA` -/
section Merge_StairReplay_at_StairSideA

/-!
Replay handoff for the staircase schedule.

The moved arithmetic tick is concrete: it is the one-step specialization of
`StairSegment.forward`/`reverse`.  The codec predicates below deliberately keep
the placed layout abstract, since placement is chosen by the integration layer.
The final two fields of `LoanSpec` are the schedule-level composition facts that
remain after the local codec, segment, and carry-loan results have been applied.
-/

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

namespace ECDSAAdd.Entrant.StairReplay

open ECDSAAdd Arithmetic RecordedQuantum Challenge
open MappedCompressed Secp256k1 BalancedField

-- (LT27 cp_split: `StairReplay` decl moved to StairEarlyCore)

-- (LT27 cp_split: `StairReplay` decl moved to StairEarlyCore)

/-- Placed codec programs and their run-level interface.  `Expanded` and
`Compact` are the placed versions of LT1's codec predicates. -/
structure CodecSpec where
  pack : Nat → Program
  unpack : Nat → Program
  orient : Nat → Program
  walkMap : Nat → Wire
  Domain : Nat → Nat → Nat → Bool → Prop
  LayoutValid : Nat → Prop
  Expanded : Nat → Nat → Nat → Bool → BasisState → Prop
  Compact : Nat → Nat → Nat → Bool → BasisState → Prop
  pack_spec : ∀ B u v sign, Domain B u v sign → LayoutValid B →
    ∀ s m, Expanded B u v sign s.basis →
      (run (pack B) m s).phase = s.phase ∧
        Compact B u v sign (run (pack B) m s).basis
  unpack_spec : ∀ B u v sign, Domain B u v sign → LayoutValid B →
    ∀ s m, Compact B u v sign s.basis →
      (run (unpack B) m s).phase = s.phase ∧
        Expanded B u v sign (run (unpack B) m s).basis
  OrientInput : Nat → State → Prop
  OrientOutput : Nat → State → Prop
  orient_spec : ∀ i s m, OrientInput i s →
    (run (orient i) m s).phase = s.phase ∧ OrientOutput i (run (orient i) m s)







/-! ## Rich checkpoint placement

`StairSchedule.StairPrimitives` intentionally contains programs only.  The
following wrapper retains the data needed by the semantic composition: the
budget-indexed codec layout, the moved walk map, the checkpoint state and sign,
and the exact relation between LT1's expanded rails and LT2's local stage. -/












/-- One row of the exact eight-checkpoint plan.  The terminal row stops at
tick 510; the selected six-tick/receiver splice remains the record block. -/
structure SegmentPlan where
  start : Nat
  finish : Nat
  budget : Nat
  deficit : Nat
  start_ok : 385 ≤ start
  nonempty : start < finish
  finish_ok : finish ≤ 510

def plan385 : SegmentPlan :=
  ⟨385, 410, 127, 15, by omega, by omega, by omega⟩
def plan410 : SegmentPlan :=
  ⟨410, 430, 102, 27, by omega, by omega, by omega⟩
def plan430 : SegmentPlan :=
  ⟨430, 450, 82, 38, by omega, by omega, by omega⟩
def plan450 : SegmentPlan :=
  ⟨450, 465, 62, 47, by omega, by omega, by omega⟩
def plan465 : SegmentPlan :=
  ⟨465, 480, 47, 55, by omega, by omega, by omega⟩
def plan480 : SegmentPlan :=
  ⟨480, 490, 32, 61, by omega, by omega, by omega⟩
def plan490 : SegmentPlan :=
  ⟨490, 500, 22, 66, by omega, by omega, by omega⟩
def plan500 : SegmentPlan :=
  ⟨500, 510, 12, 68, by omega, by omega, by omega⟩

def segmentPlans : List SegmentPlan :=
  [plan385, plan410, plan430, plan450, plan465, plan480, plan490, plan500]

@[simp] theorem segmentPlans_length : segmentPlans.length = 8 := by
  decide +kernel



/-! ## Carry-loan boundary

This is the exact interface promised by LT4 for the still-unpublished
`half760Loan`: the same `PairFrame` and clean-work precondition as the record
half, exact `4*d` resource deltas, omission of the retired logical roles, and
physicality. -/



/-! ## The four record rename layers -/









/-! ## Exact selected-prefix equality -/















end ECDSAAdd.Entrant.StairReplay
end Merge_StairReplay_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairLoanAdapter_at_StairSideA` -/
section Merge_StairLoanAdapter_at_StairSideA

/-! Concrete adapter for the LT4 half circuit at the LT6 argument order. -/

set_option autoImplicit false
set_option maxRecDepth 20000

namespace ECDSAAdd.Entrant.StairLoanAdapter

open ECDSAAdd Arithmetic
open MappedCompressed Secp256k1 BalancedField

-- (LT27 cp_split: `StairLoanAdapter` decl moved to StairEarlyCore)

theorem concreteHalf760Loan_counts (divide : Bool) (d : Nat) (hd : d ≤ 68) :
    toffoliCount (concreteHalf760Loan divide d) =
        toffoliCount (R2Life760.half760 divide) + 4 * d ∧
      measurementCount (concreteHalf760Loan divide d) =
        measurementCount (R2Life760.half760 divide) + 4 * d := by
  exact StairLoan.half760Loan_counts d divide hd



end ECDSAAdd.Entrant.StairLoanAdapter
end Merge_StairLoanAdapter_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairGroups_at_StairSideA` -/
section Merge_StairGroups_at_StairSideA

/-!
Loan-aware packet groups for the staircase field schedule.

This is the `Rolling1588.groups` program with only its five per-packet
`R2Life760.half760` calls replaced by LT4's parametric half.  At deficit zero
the programs are definitionally the record groups.  The exact `20*d*n`
resource delta follows from five halves per packet and `4*d` per half.
-/

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.StairGroups

open ECDSAAdd Arithmetic RecordedQuantum Challenge
open MappedCompressed Secp256k1 BalancedField

-- (LT27 cp_split: `StairGroups` decl moved to StairEarlyCore)

-- (LT27 cp_split: `StairGroups` decl moved to StairEarlyCore)

-- (LT27 cp_split: `StairGroups` decl moved to StairEarlyCore)

-- (LT27 cp_split: `StairGroups` decl moved to StairEarlyCore)








private theorem halfWindow_counts (divide : Bool) (d j active hole : Nat)
    (hd : d ≤ 68) :
    toffoliCount (halfWindow divide d j active hole) =
        toffoliCount (Rolling1588.halfWindow divide j active hole) + 4 * d ∧
      measurementCount (halfWindow divide d j active hole) =
        measurementCount (Rolling1588.halfWindow divide j active hole) + 4 * d := by
  have h := StairLoanAdapter.concreteHalf760Loan_counts divide d hd
  simp only [halfWindow, Rolling1588.halfWindow, ControlLoan1589.loanWindow,
    toffoliCount_append, measurementCount_append, renameProgram_counts,
    StairLoanAdapter.concreteHalf760Loan, toffoliCount, measurementCount] at h ⊢
  omega

private theorem cell_counts (divide : Bool) (d j active hole : Nat)
    (hd : d ≤ 68) :
    toffoliCount (cell divide d j active hole) =
        toffoliCount (Rolling1588.cell divide j active hole) + 4 * d ∧
      measurementCount (cell divide d j active hole) =
        measurementCount (Rolling1588.cell divide j active hole) + 4 * d := by
  have h := halfWindow_counts divide d j active hole hd
  cases divide <;>
    simp only [cell, Rolling1588.cell, Bool.false_eq_true, if_false, if_true,
      toffoliCount_append, measurementCount_append] at h ⊢ <;> omega

theorem basePacket_counts (divide : Bool) (d j : Nat) (hd : d ≤ 68) :
    toffoliCount (basePacket divide d j) =
        toffoliCount (Rolling1588.basePacket divide j) + 20 * d ∧
      measurementCount (basePacket divide d j) =
        measurementCount (Rolling1588.basePacket divide j) + 20 * d := by
  have h32 := cell_counts divide d j 3 2 hd
  have h42 := cell_counts divide d j 4 2 hd
  cases divide <;>
    simp only [basePacket, Rolling1588.basePacket, Bool.false_eq_true, if_false,
      if_true, toffoliCount_append, measurementCount_append] at h32 h42 ⊢ <;>
    omega

theorem packet_counts (divide : Bool) (d j : Nat) (hd : d ≤ 68) :
    toffoliCount (packet divide d j) =
        toffoliCount (Rolling1588.packet divide j) + 20 * d ∧
      measurementCount (packet divide d j) =
        measurementCount (Rolling1588.packet divide j) + 20 * d := by
  simpa only [packet, Rolling1588.packet, renameProgram_counts] using
    basePacket_counts divide d j hd

private theorem program_counts_delta (divide : Bool) (P Q : Nat → Program)
    (extra first count : Nat)
    (step : ∀ j,
      toffoliCount (P j) = toffoliCount (Q j) + extra ∧
      measurementCount (P j) = measurementCount (Q j) + extra) :
    toffoliCount (PacketSequence.program divide P first count) =
        toffoliCount (PacketSequence.program divide Q first count) + extra * count ∧
      measurementCount (PacketSequence.program divide P first count) =
        measurementCount (PacketSequence.program divide Q first count) + extra * count := by
  induction count generalizing first with
  | zero => simp [PacketSequence.program, toffoliCount, measurementCount]
  | succ count ih =>
      have head := step first
      have rest := ih (first + 1)
      cases divide <;>
        simp only [PacketSequence.program, Bool.false_eq_true, if_false, if_true,
          toffoliCount_append, measurementCount_append, Nat.mul_succ] at head rest ⊢ <;>
        omega

theorem groups_counts (divide : Bool) (d first count : Nat) (hd : d ≤ 68) :
    toffoliCount (groups divide d first count) =
        toffoliCount (Rolling1588.groups divide first count) + 20 * d * count ∧
      measurementCount (groups divide d first count) =
        measurementCount (Rolling1588.groups divide first count) + 20 * d * count := by
  simpa only [groups, Rolling1588.groups] using
    program_counts_delta divide (packet divide d) (Rolling1588.packet divide)
      (20 * d) first count (fun j => packet_counts divide d j hd)


end ECDSAAdd.Entrant.StairGroups
end Merge_StairGroups_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairConcrete_at_StairSideA` -/
section Merge_StairConcrete_at_StairSideA

/-!
# Concrete loan provider for the best staircase schedule

Regular packet groups use their requested deficit.  The only nonzero endpoint
deficit in the schedule is the multiplication endpoint call `endPacket false 68`
(the slot; the number 68 is only the call tag).  Its value is LT19's 44-site
loan `StairEndpointLoan44.endPacket760Loan44 false` (three 44-deep loans,
+132 T / +132 M against the record endpoint).  The division endpoint is the
separate `divEndpoint` slot; zero-deficit calls retain the record endpoint.
-/

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace ECDSAAdd.Entrant.StairConcrete

open Arithmetic




theorem endPacket_counts (divide : Bool) (deficit : Nat) :
    toffoliCount (endPacket divide deficit)=
        toffoliCount (R2SqEp760.endPacket760 divide)+
          (if divide then 0 else if deficit=68 then 132 else 0) ∧
    measurementCount (endPacket divide deficit)=
        measurementCount (R2SqEp760.endPacket760 divide)+
          (if divide then 0 else if deficit=68 then 132 else 0) := by
  cases divide
  · by_cases h : deficit=68
    · simp only [endPacket,Bool.false_eq_true,if_false,h,if_true]
      simpa only [Bool.false_eq_true,if_false] using
        StairEndpointLoan44.endPacket760Loan44_false_counts
    · simp only [endPacket,Bool.false_eq_true,if_false,h]
      exact ⟨(Nat.add_zero _).symm,(Nat.add_zero _).symm⟩
  · simp only [endPacket,if_true]
    exact ⟨(Nat.add_zero _).symm,(Nat.add_zero _).symm⟩

theorem bestLoans_canon : bestLoans.canon = StairBoundaryLoan.canon760Loan := rfl

theorem bestLoans_center : bestLoans.center = StairBoundaryLoan.center760Loan := rfl

theorem bestLoans_divEndpoint :
    bestLoans.divEndpoint = CompareDecoder.BoundaryLoan.endPacket760DivLoan := rfl






theorem placedGroups_counts (divide : Bool) (deficit first count : Nat)
    (hd : deficit≤68) :
    toffoliCount (StairSchedule.placedGroups bestLoans divide deficit first count)=
        toffoliCount
          (StairSchedule.placedGroups StairSchedule.recordLoans divide deficit first count)+
          20*deficit*count ∧
    measurementCount
        (StairSchedule.placedGroups bestLoans divide deficit first count)=
        measurementCount
          (StairSchedule.placedGroups StairSchedule.recordLoans divide deficit first count)+
          20*deficit*count := by
  simpa only [StairSchedule.placedGroups,bestLoans,StairSchedule.recordLoans,
    renameProgram_counts] using
    StairGroups.groups_counts divide deficit first count hd

theorem placedEndPacket_counts (divide : Bool) (deficit : Nat) :
    toffoliCount (StairSchedule.placedEndPacket bestLoans divide deficit)=
        toffoliCount
          (StairSchedule.placedEndPacket StairSchedule.recordLoans divide deficit)+
          (if divide then 0 else if deficit=68 then 132 else 0) ∧
    measurementCount
        (StairSchedule.placedEndPacket bestLoans divide deficit)=
        measurementCount
          (StairSchedule.placedEndPacket StairSchedule.recordLoans divide deficit)+
          (if divide then 0 else if deficit=68 then 132 else 0) := by
  simpa only [StairSchedule.placedEndPacket,bestLoans,StairSchedule.recordLoans,
    renameProgram_counts] using endPacket_counts divide deficit







end ECDSAAdd.Entrant.StairConcrete
end Merge_StairConcrete_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairHoleSupport_at_StairSideA` -/
section Merge_StairHoleSupport_at_StairSideA

/-!
# Support and inventory boundary for the staircase

This module separates local circuit support from the final outer placement.
LT1 and LT2 already prove that codecs and moved arithmetic live in declared
pools.  A placement maps those pools, and the local retired sites, into the
record inventory.  The positive-depth half and the fully wrapped endpoint are
kept at the exact interfaces currently exported by the integration modules.
-/

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.StairHoleSupport

open Arithmetic Challenge MappedCompressed

-- (LT27 cp_split: `StairHoleSupport` decl moved to StairEarlyCore)





/-! ## LT1 codec support -/







/-! ## LT2 moved-walk support -/










/-! ## Carry-loan and endpoint boundaries -/




/-! ## Record-style final omission inventory -/

-- (LT27 cp_split: `StairHoleSupport` decl moved to StairEarlyCore)

-- (LT27 cp_split: `StairHoleSupport` decl moved to StairEarlyCore)

theorem oldHoles_nodup : oldHoles.Nodup := by decide +kernel

-- (LT27 cp_split: `StairHoleSupport` decl moved to StairEarlyCore)

-- (LT27 cp_split: `StairHoleSupport` decl moved to StairEarlyCore)
















end ECDSAAdd.Entrant.StairHoleSupport
end Merge_StairHoleSupport_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairHostsSchedule_at_StairSideA` -/
section Merge_StairHostsSchedule_at_StairSideA

/-!
# Stair schedule using the hosted pieces (CANON v3: k = 44 table)

v3: packet groups and both first packets are hosted (exclusive roles rebound;
first packets on LT13 `hosts 87`); endpoints, canon and center are the loan
provider's programs (LT8 loans); `x1N` is the record program (OPEN: LT13 item 5).

This module writes down the actual replacement kernels.  Host selection is a
separate static input because the canonical snapshot does not yet contain the
concrete codec layouts whose unused window sites determine these lists.
No shared checkpoint, loan-provider, or primitive-provider object is
redefined.
-/

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.StairHostsSchedule

open ECDSAAdd Arithmetic Challenge
open MappedCompressed

/-- Host choices at every syntactic lifetime boundary.  Lists may be reused
across fields because the corresponding components are sequential. -/
structure HostPlan where
  group : Bool → Nat → Nat → Nat → List Wire
  endpoint : Bool → Nat → List Wire
  copy : Bool → List Wire
  canon : List Wire
  center : List Wire
  firstPacket : Bool → List Wire
  x1 : Nat → List Wire

/-- v3 group hosting: the exclusive roles not yet loaned at deficit `d`
(`exclusiveRoles.drop d`, `44 - d` of them) are rebound onto the plan's
hosts.  The exclusive roles are their own physical sites, so no retirement
swap is applied. -/
def hostedGroup (h : HostPlan) (divide : Bool)
    (deficit first count : Nat) : Program :=
  StairLoan.rebindMany (StairSchedule.exclusiveRoles.drop deficit)
    (h.group divide deficit first count)
    (StairSchedule.placedGroups StairConcrete.bestLoans divide deficit first count)

/-- v3: the boundary endpoint is the loan provider's endpoint (no hosting).
OPEN (LT13 finding B): the boundary components need carry loans or physical
hosts for the 44 exclusive roles. -/
def hostedEndpoint (_h : HostPlan) (divide : Bool) (deficit : Nat) : Program :=
  StairSchedule.placedEndPacket StairConcrete.bestLoans divide deficit


/-- v3: copy/canon (record programs; OPEN: loans or hosts, LT13 finding B). -/
def entryTailSuffix (h : HostPlan) : Program :=
  hostedGroup h true 43 100 2 ++
    renameProgram (OB5.sig 511) StairConcrete.bestLoans.divEndpoint ++
    HalfFieldOB5.copyN ++ StairConcrete.bestLoans.canon

def exitHeadPrefix (h : HostPlan) : Program :=
  StairConcrete.bestLoans.center ++ HalfFieldOB5.copyN ++
    hostedEndpoint h false 68 ++ hostedGroup h false 43 100 2



/-- LT47 (defect 2): complete scratch windows on both sides of the moved setup/X. -/
def entryLowSuffix (h : HostPlan) : Program :=
  FourScratchWindow.clearProgram ++
    renameProgram Prefix1590.borrow (entryTailSuffix h) ++
    FourScratchWindow.unprefix

def exitLowPrefix (h : HostPlan) : Program :=
  FourScratchWindow.clearProgram ++
    renameProgram Prefix1590.borrow (exitHeadPrefix h) ++
    FourScratchWindow.unprefix







end ECDSAAdd.Entrant.StairHostsSchedule
end Merge_StairHostsSchedule_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairCertificate_at_StairSideA` -/
section Merge_StairCertificate_at_StairSideA

/-!
# Final staircase certificate boundary

This module keeps the final outer program as data because the record wrapper
has not yet selected the new kernels.  Every circuit-local fact has its own
named field, while the outer wrapper composition remains a separate premise.
The certificate proof itself uses the checked staircase ledgers, omission
inventory, and normalizer theorems.
-/

section

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.StairCertificate

open ECDSAAdd Arithmetic Challenge
open MappedCompressed Secp256k1 BalancedField Baselines



-- assemble.py: dropped ECDSAAdd.Entrant.StairCertificate.v3Bounds
/-- One direction of the positive-depth half replay theorem. -/
def PositiveHalfRunSpec (divide : Bool) : Prop :=
  ∀ d, 0 < d → d ≤ 68 → ∀ origin,
    Q6EndpointCell.Clean base origin → ∀ X Y s fresh old,
    PairFrame (Q6EndpointCell.ports base (base 2409)).r
      (Q6EndpointCell.ports base (base 2409)).y origin
      (centerWord X) (centerWord Y) s.basis →
    run (StairLoan.half760Loan d divide) fresh s =
      run (Q6EndpointCell.half divide base (base 2409)) old s

/-- The whole-half omission theorem still required from the support worker. -/
def WholeHalfSupport : Prop :=
  ∀ divide d, d ≤ 68 →
    wires (StairLoan.half760Loan d divide) ⊆
      wires (Q6EndpointCell.half divide base (base 2409)) \
        (StairLoan.retiredRoles.take d).toFinset


/-! ## Qubit bound, parametric in the proved hole list

`HoleList holes` are static facts about a concrete list of omitted arena
sites (decidable); `HolePlacement holes P` says the program avoids the 15
record omissions and every listed hole.  The bound is
`qubits P ≤ 1601 − 15 − holes.length`, so a partial field 12 (fewer holes
proved free) still yields a valid, smaller improvement; the full v3 placement
is `holes = StairPhysicalInventory.physicalHoles` (44 holes, Q = 1,542, see
`StairCertificateV3`). -/

structure HoleList (holes : List Wire) : Prop where
  nodup : holes.Nodup
  inside : ∀ q ∈ holes, q ∈ StairHoleSupport.recordArena
  ioFree : ∀ q ∈ holes, q ∉ ioWires
  disjoint : StairHoleSupport.oldHoles.Disjoint holes

structure HolePlacement (holes : List Wire) (P : Program) : Prop where
  insideArena : ioWires ∪ wires P ⊆ StairHoleSupport.recordArena.toFinset
  oldFree : ∀ q ∈ StairHoleSupport.oldHoles, q ∉ wires P
  holesFree : ∀ q ∈ holes, q ∉ wires P

theorem qubits_le_holes (holes : List Wire) (hl : HoleList holes) (P : Program)
    (h : HolePlacement holes P) :
    qubits P ≤ 1586 - holes.length := by
  have nd : (StairHoleSupport.oldHoles ++ holes).Nodup :=
    List.nodup_append'.mpr ⟨StairHoleSupport.oldHoles_nodup, hl.nodup, hl.disjoint⟩
  have bound := StairInventory.qubits_with_omissions P
    (StairHoleSupport.oldHoles ++ holes) h.insideArena ?free ?inside nd
  · rw [List.length_append, StairHoleSupport.oldHoles_length] at bound
    omega
  · intro q hq used
    rcases List.mem_append.mp hq with old | new
    · rcases Finset.mem_union.mp used with io | program
      · exact StairHoleSupport.oldHoles_io_free q old io
      · exact h.oldFree q old program
    · rcases Finset.mem_union.mp used with io | program
      · exact hl.ioFree q new io
      · exact h.holesFree q new program
  · intro q hq
    rcases List.mem_append.mp hq with old | new
    · exact StairHoleSupport.oldHoles_inside q old
    · exact hl.inside q new










end ECDSAAdd.Entrant.StairCertificate

end
end Merge_StairCertificate_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairField2V3Replay_at_StairSideA` -/
section Merge_StairField2V3Replay_at_StairSideA

/-!
# LT21: generic replay composition for field 2 (CANON v3)

The generic part of `StairCheckpointReplay` (from `RunEqOn` to
`checkpoint_composition`, verbatim) — that module's old eight-row section no
longer builds on v3 (`row_budget_mem` names the old budgets) — together with
LT14's placement-independent tape algebra (`StairChainAlgebra`) and
relational steps (`StairChainSteps`), in one namespace.
-/

section

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.StairField2V3Replay

open ECDSAAdd Arithmetic RecordedQuantum Challenge
open MappedCompressed Secp256k1 BalancedField

def RunEqOn (pre : State → Prop) (selected reference : Program) : Prop :=
  ∀ s, pre s → ∀ fresh old,
    run selected fresh s = run reference old s

structure ReplayStep (pre post : State → Prop)
    (selected reference : Program) : Prop where
  run_eq : RunEqOn pre selected reference
  reference_post : ∀ s, pre s → ∀ records, post (run reference records s)

inductive ReplayChain : (State → Prop) → (State → Prop) →
    List Program → List Program → Prop where
  | nil (pre : State → Prop) : ReplayChain pre pre [] []
  | cons {pre middle post : State → Prop}
      {selected reference : Program} {selectedRest referenceRest : List Program}
      (step : ReplayStep pre middle selected reference)
      (rest : ReplayChain middle post selectedRest referenceRest) :
      ReplayChain pre post (selected :: selectedRest)
        (reference :: referenceRest)

def concatPrograms : List Program → Program
  | [] => []
  | P :: Ps => P ++ concatPrograms Ps

theorem replayChain_run_eq {pre post : State → Prop}
    {selected reference : List Program}
    (chain : ReplayChain pre post selected reference) :
    RunEqOn pre (concatPrograms selected) (concatPrograms reference) := by
  induction chain with
  | nil pred =>
      intro s _ fresh old
      rfl
  | @cons before middle after P Q Ps Qs step rest ih =>
      intro s hs fresh old
      simp only [concatPrograms, run_append]
      have first := step.run_eq s hs
        (fresh.take (measurementCount P))
        (old.take (measurementCount Q))
      have middleState : middle
          (run Q (old.take (measurementCount Q)) s) :=
        step.reference_post s hs (old.take (measurementCount Q))
      rw [first]
      exact ih (run Q (old.take (measurementCount Q)) s) middleState
        (fresh.drop (measurementCount P)) (old.drop (measurementCount Q))
















/-! ## Measurement tapes -/






/-- Tape independence of one program on one state. -/
def TapeFree (P : Program) (s : State) : Prop :=
  ∀ m n, run P m s = run P n s

theorem tapeFree_of_phase (P : Program) (s : State)
    (phase : ∀ m, (run P m s).phase = s.phase) : TapeFree P s := by
  intro m n
  apply State.extensionality
  · exact (phase m).trans (phase n).symm
  · exact ECDSAAdd.Arithmetic.run_basis_records P s s m n rfl

/-- Nested runs of the two halves of a tape-free concatenation do not depend
on either tape. -/
theorem nested_tapeFree (P Q : Program) (s : State)
    (free : TapeFree (P ++ Q) s) (m n m' n' : List Bool) :
    run Q n (run P m s) = run Q n' (run P m' s) := by
  rw [nested_run_eq_append, nested_run_eq_append]
  exact free _ _








end ECDSAAdd.Entrant.StairField2V3Replay

end
end Merge_StairField2V3Replay_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairField2V3Couple_at_StairSideA` -/
section Merge_StairField2V3Couple_at_StairSideA

/-!
# LT21: coupled simulation chains (generic, placement independent)

A *coupled* step relates a selected run with **some** reference run:
`CRel pre post P Q := ∀ s t, pre s t → ∀ fresh, ∃ old, post (run P fresh s) (run Q old t)`.
Because the reference kernels are tape-free on their inputs, an existential
reference tape is enough (`runEqOn_of_coupled`).

The point of the existential tape: a program shared by both sides can be run
with the *same* tape on both, so it preserves agreement outside a difference
set `Δ` by pure locality (`shared_step`) — no phase lemma about the record
state is needed, only that the program avoids `Δ`.
-/

section

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

namespace ECDSAAdd.Entrant.StairField2V3Couple

open ECDSAAdd Arithmetic RecordedQuantum Challenge
open StairField2V3Replay


theorem crel_append {A B C : State → State → Prop} {P Q P' Q' : Program}
    (h1 : CRel A B P Q) (h2 : CRel B C P' Q') : CRel A C (P ++ P') (Q ++ Q') := by
  intro s t hst fresh
  obtain ⟨o1, h1'⟩ := h1 s t hst (fresh.take (measurementCount P))
  obtain ⟨o2, h2'⟩ := h2 _ _ h1' (fresh.drop (measurementCount P))
  refine ⟨padTape (measurementCount Q) o1 ++ o2, ?_⟩
  rw [run_append, ← nested_run_eq_append]
  exact h2'





/-- From a coupled chain ending in equality and a tape-free reference, the
run equality for independent tapes. -/
theorem runEqOn_of_coupled {pre : State → Prop} {P Q : Program}
    (chain : CRel (fun s t => pre s ∧ s = t) Eq P Q)
    (refFree : ∀ s, pre s → TapeFree Q s) :
    RunEqOn pre P Q := by
  intro s hs fresh old
  obtain ⟨o, ho⟩ := chain s s ⟨hs, rfl⟩ fresh
  rw [ho]
  exact refFree s hs o old

/-! ## Agreement outside a difference set -/







/-! ## Reachability of the reference state -/






end ECDSAAdd.Entrant.StairField2V3Couple

end
end Merge_StairField2V3Couple_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairHalfSupportField_at_StairSideA` -/
section Merge_StairHalfSupportField_at_StairSideA

/-!
# Field 5 of the staircase certificate

`StairCertificate.StairOpen.half_support` asks for `StairCertificate.WholeHalfSupport`:
every loaned lifetime half, in both directions and at every depth `d ≤ 68`, touches
only wires of the original endpoint half, minus the first `d` retired carry roles.
The statement below is that definition itself, so the certificate can consume it
without any restatement.
-/

set_option autoImplicit false

namespace ECDSAAdd.Entrant.StairHalfSupportField

open ECDSAAdd Arithmetic Challenge
open MappedCompressed Secp256k1 BalancedField Baselines

/-- `StairOpen` field 5 (`half_support`), exactly as `StairCertificate` states it. -/
theorem half_support : StairCertificate.WholeHalfSupport :=
  StairLoanSupport.wholeHalfSupport

end ECDSAAdd.Entrant.StairHalfSupportField
end Merge_StairHalfSupportField_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairLoanGroupSupport_at_StairSideA` -/
section Merge_StairLoanGroupSupport_at_StairSideA

/-!
# Loaned packet groups stay inside the record groups

`StairGroups.groups divide d j n` (= `bestLoans.groups`) differs from the record
`Rolling1588.groups divide j n` only in its five per-packet halves
`StairLoan.half760Loan d divide`, and `StairLoanSupport.half760Loan_support760`
already bounds a loaned half by the record half (`half760Loan 0`).  Every
wrapper between the half and the group (`loanWindow`, the history renames, the
cells, the packet, `PacketSequence.program`) is monotone in its inner program,
so for every `d ≤ 68`, both directions and every packet range:

* `groups_sub : wires (StairGroups.groups divide d j n) ⊆ wires (Rolling1588.groups divide j n)`
* `placedGroups_sub` / `liftedGroups_sub`: the same after the staircase
  placement `OB5.sig 511` and after LT21's `liftF` (`fieldRename ∘ borrow`);
* `liftedGroups_avoid`: a difference region that avoids LT21's record `grp j n`
  avoids the loaned group as well.

No hypothesis: the only loan fact used is the proved field-5 support lemma.
Everything is stated with variable programs; no concrete program is unfolded.
-/

section

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.StairLoanGroupSupport

open ECDSAAdd Arithmetic RecordedQuantum Challenge
open MappedCompressed Secp256k1 BalancedField

attribute [local irreducible] wires StairLoan.half760Loan StairGroups.halfWindow StairGroups.cell Rolling1588.onPacket

/-! ## Monotone wrappers (variable programs) -/





/-- LT21's `liftF` is monotone. -/
theorem lift_sub (P Q : Program) (sub : wires P ⊆ wires Q) :
    wires (StairSchedule.fieldRename (renameProgram Prefix1590.borrow P)) ⊆
      wires (StairSchedule.fieldRename (renameProgram Prefix1590.borrow Q)) := by
  unfold StairSchedule.fieldRename StairSchedule.parityRename
  exact rename_sub _ _ _ (rename_sub _ _ _ (rename_sub _ _ _ sub))

/-! ## From the half to the group -/







/-! ## Provider, placed and lifted forms -/



/-- In LT21's coordinates: `liftF (placedGroups bestLoans …)` inside
`liftF (renameProgram (OB5.sig 511) (Rolling1588.groups …))` (LT21's `grp j n`
for `divide = true`). -/
theorem liftedGroups_sub (divide : Bool) (d : Nat) (hd : d ≤ 68) (j n : Nat) :
    wires (StairSchedule.fieldRename (renameProgram Prefix1590.borrow
        (StairSchedule.placedGroups StairConcrete.bestLoans divide d j n))) ⊆
      wires (StairSchedule.fieldRename (renameProgram Prefix1590.borrow
        (renameProgram (OB5.sig 511) (Rolling1588.groups divide j n)))) :=
  lift_sub _ _ (placedGroups_sub divide d hd j n)






end ECDSAAdd.Entrant.StairLoanGroupSupport

end
end Merge_StairLoanGroupSupport_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairLoanInverseCert_at_StairSideA` -/
section Merge_StairLoanInverseCert_at_StairSideA

/-!
# Field 4 `loan_inverse` in the exact `StairOpen` statement form
-/

namespace ECDSAAdd.Entrant.StairLoanInverse

/-- `StairCertificate.StairOpen.loan_inverse`. -/
theorem loan_inverse : StairCertificate.PositiveHalfRunSpec false :=
  positiveHalfRunSpec_false

end ECDSAAdd.Entrant.StairLoanInverse
end Merge_StairLoanInverseCert_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairLoanReplay_at_StairSideA` -/
section Merge_StairLoanReplay_at_StairSideA

/-!
# Loan replay through the regular packet boundary

This module starts the field-7 composition at its first nontrivial wrapper.
The directional half theorem is supplied only through the official compiled
`Half760LoanHypothesis`.  The theorem below transports that equality through
the packet-local `719 ↔ s[j,hole]` rebind, retaining independent measurement
tapes.  No checkpoint or whole-kernel equality is assumed.
-/

section

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.StairLoanReplay

open ECDSAAdd Arithmetic RecordedQuantum Challenge
open MappedCompressed Secp256k1 BalancedField
















attribute [local irreducible] wires























/-- Field 6 supplies exactly the nonzero multiplication endpoint equality
used by the best schedule. -/
theorem multiplicationEndPacket_run_eq
    (endpoint : StairEndpointLoan44.MultiplicationRunSpec44)
    (isA : Bool) (origin : BasisState)
    (ctx : FrontierReplay1591.Context origin)
    (enabled : origin (base 2400) = true) (X Y : Fp) (equal : X = Y)
    (s : State) (fresh old : List Bool)
    (input : Rolling1588.EncodedFieldFrame5 base (base 2409) isA
      origin X Y s) :
    run (StairConcrete.bestLoans.endPacket false 68) fresh s =
      run (StairSchedule.recordLoans.endPacket false 68) old s := by
  exact endpoint isA origin ctx enabled X Y equal s fresh old input


end ECDSAAdd.Entrant.StairLoanReplay

end
end Merge_StairLoanReplay_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairCertificateV3_at_StairSideA` -/
section Merge_StairCertificateV3_at_StairSideA

/-!
# v3 certificate instances of the parametric hole list

`StairCertificate.certificate_of` is parametric in the list of holes proved
free (`qubits ≤ 1586 − holes.length`).  Coordinator decision (RV6 G2/G3): the
v3 entry omits the 40 exclusive pool sites other than 720, 721, 722 (phase
hosts) and 724 (the record's parked x-flag, read by the caller), i.e.
Q = 1,546 with the literal bounds `StairCertificate.stairBounds`.
The full 44-site placement (`physicalHoles`, Q = 1,542) is kept as
`certificate_1542`.
-/

section

set_option autoImplicit false

namespace ECDSAAdd.Entrant.StairCertificate

open ECDSAAdd Arithmetic Challenge

/-! ## 40 holes: exclusive pool sites minus 720, 721, 722, 724 -/









/-! ## Any sub-list of the 44 physical holes (LT6) -/

/-- Every duplicate-free sub-list of `physicalHoles` is a valid hole list. -/
theorem holeList_of_physical_sub (hs : List Wire) (hn : hs.Nodup)
    (hsub : ∀ q ∈ hs, q ∈ StairPhysicalInventory.physicalHoles) : HoleList hs :=
  ⟨hn,
    fun q hq => StairPhysicalInventory.physicalHoles_inside q (hsub q hq),
    fun q hq => StairPhysicalInventory.physicalHoles_io_free q (hsub q hq),
    by
      intro a h1 h2
      exact StairPhysicalInventory.oldHoles_physicalHoles_disjoint h1 (hsub a h2)⟩

/-! ## 39 holes: exclusive pool sites minus 720 … 724 (Q = 1,547)

LT1 (18:36 touch map): the record caller also uses pool 723 (`borrowOut`,
`FlagEntry.entryXNew`), so 723 cannot be a hole of the unmodified caller.  This
is the fallback list if 723 is not re-hosted. -/









/-! ## 44 holes (`physicalHoles`, Q = 1,542) -/




end ECDSAAdd.Entrant.StairCertificate

end
end Merge_StairCertificateV3_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairLoanRecordShape_at_StairSideA` -/
section Merge_StairLoanRecordShape_at_StairSideA

/-!
# Loan replay on the record's own field frames (placement independent)

Field 7 compares the staircase kernel with `bestLoans` against the same kernel
with `recordLoans`.  Under the commutation plan for field 2 both staircase
kernels are related to a *record-shaped* kernel whose 101 packet groups are
cut into the nine staircase slices, each slice and the endpoint taken from
the loan provider.  This module proves the loan-side replay at the record's
logical field boundary, where the record's own cut frames are available:

* `forward_slices_run_eq` / `backward_slices_run_eq`: a chain of loaned slices
  equals the chain of record slices on any cut frame (independent tapes), by
  `StairLoanReplay.groups_run_eq` and the record's `groups_cut_frame`;
* `forward_slices_record` / `backward_slices_record`: the record-loan slices
  are literally `Rolling1588.groups true/false 1 101`;
* `entryLogical_run_eq`: the loaned division field tail (nine slices and the
  loaned endpoint) equals the record's `groups true 1 101 ++ endPacket760
  true` on the record's own input frame (same premises as the record's
  `logical_entry_tail_frame`);
* `exitLogical_run_eq`: the multiplication analogue (premises of
  `logical_exit_head_frame`).

No staircase checkpoint, placement or host plan is involved.
-/

section

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.StairLoanRecordShape

open ECDSAAdd Arithmetic RecordedQuantum Challenge
open MappedCompressed Secp256k1 BalancedField


/-! ## The staircase slices -/


/-- Multiplication slices in schedule order (packets descend). -/
def exitSliceList : List (Nat × Nat × Nat) :=
  [(43, 100, 2), (41, 98, 2), (36, 96, 2), (30, 93, 3), (22, 90, 3),
   (13, 85, 5), (0, 1, 84)]






theorem exitSliceList_chain : BackwardChain 102 1 exitSliceList := by
  simp [BackwardChain, exitSliceList]



/-! ## Splitting the record packet sequence -/







theorem exitSlices_record :
    slices StairSchedule.recordLoans false exitSliceList =
      Rolling1588.groups false 1 101 :=
  backward_slices_record exitSliceList 1 101 exitSliceList_chain

/-! ## Loaned slices equal record slices on cut frames -/



/-! ## The logical field boundaries -/

/-- Division: the loaned field tail (nine slices and the loaned endpoint)
against the record's `groups true 1 101 ++ endPacket760 true`, on the input
frame of the record's `logical_entry_tail_frame`. -/
theorem entryLogical_run_eq (half : HalfReplayHypothesis)
    (origin : BasisState) (ctx : FrontierReplay1591.Context origin)
    (enabled : origin (base 2400) = true) (x : Nat) (hx0 : 0 < x)
    (hx : x < p)
    (trace : skywalkTapeControls origin (skywalkSharedTape base) =
      SkywalkTrace.trace 512 (SkywalkRails.encode false false (x : Int)
        (p : Int)))
    (Y : Fp) (s : State)
    (input : Rolling1588.EncodedFieldFrame5 base (base 2409) true origin
      (Replay5.firstPayload true origin (Y, 0)).1
      (Replay5.firstPayload true origin (Y, 0)).2 s)
    (fresh old : List Bool) :
    run (slices StairConcrete.bestLoans true entrySliceList ++
        StairConcrete.bestLoans.divEndpoint) fresh s =
      run (Rolling1588.groups true 1 101 ++ R2SqEp760.endPacket760 true)
        old s := by
  rw [run_append, run_append]
  have cut := (Rolling1588.cutFrame_one origin _ _ s).mpr input
  have e : run (slices StairConcrete.bestLoans true entrySliceList)
      (fresh.take (measurementCount
        (slices StairConcrete.bestLoans true entrySliceList))) s =
    run (Rolling1588.groups true 1 101)
      (old.take (measurementCount (Rolling1588.groups true 1 101))) s := by
    rw [← entrySlices_record]
    exact forward_slices_run_eq half entrySliceList 1 entrySliceList_chain
      origin ctx enabled _ _ s cut _ _
  rw [e]
  have group := Rolling1588.allGroups_frame true origin ctx enabled _ _ s
    (old.take (measurementCount (Rolling1588.groups true 1 101))) input
  have payload := Replay5.forward_payload origin x Y hx0 hx trace
  exact CompareDecoder.BoundaryLoan.endPacket760DivLoan_run_eq false origin ctx enabled _ _
    (by
      rw [Prod.mk.eta, payload]
      exact (congrArg Prod.snd payload).symm.trans
        (by simp only [Replay5.endPayload]))
    _ _ _ group.2

/-- Multiplication: the loaned endpoint followed by the nine loaned slices
against the record's `endPacket760 false ++ groups false 1 101`, on the input
frame of the record's `logical_exit_head_frame`. -/
theorem exitLogical_run_eq (half : HalfReplayHypothesis)
    (endpoint : StairEndpointLoan44.MultiplicationRunSpec44)
    (origin : BasisState) (ctx : FrontierReplay1591.Context origin)
    (enabled : origin (base 2400) = true) (X Y : Fp) (hXY : X = Y)
    (s : State)
    (input : Rolling1588.EncodedFieldFrame5 base (base 2409) false origin X Y
      s)
    (fresh old : List Bool) :
    run (StairConcrete.bestLoans.endPacket false 68 ++
        slices StairConcrete.bestLoans false exitSliceList) fresh s =
      run (R2SqEp760.endPacket760 false ++ Rolling1588.groups false 1 101)
        old s := by
  rw [run_append, run_append]
  have e : run (StairConcrete.bestLoans.endPacket false 68)
      (fresh.take (measurementCount
        (StairConcrete.bestLoans.endPacket false 68))) s =
    run (R2SqEp760.endPacket760 false)
      (old.take (measurementCount (R2SqEp760.endPacket760 false))) s :=
    StairLoanReplay.multiplicationEndPacket_run_eq endpoint false origin ctx
      enabled X Y hXY s _ _ input
  rw [e]
  have ending := R2SqEp760.endPacket760_frame false false origin ctx enabled X Y
    (fun bad => absurd bad (by decide)) (fun _ => hXY) s
    (old.take (measurementCount (R2SqEp760.endPacket760 false))) input
  have cut := (Rolling1588.cutFrame_end origin _ _ _).mpr ending.2
  rw [← exitSlices_record]
  exact backward_slices_run_eq half exitSliceList 102 1 exitSliceList_chain
    origin ctx enabled _ _ _ cut _ _

/-! ## Generic congruence for sequential compositions

Programs are variables here, so no concrete program is unfolded. -/




/-- Replace the body of `H ++ X`: the common head is tape-free on `s` and the
bodies agree on every reached state for independent tapes. -/
theorem tail_replace (H X X' : Program) (s : State)
    (head : ∀ a b, run H a s = run H b s)
    (body : ∀ b a c, run X' a (run H b s) = run X c (run H b s))
    (fresh old : List Bool) :
    run (H ++ X') fresh s = run (H ++ X) old s := by
  rw [run_append, run_append,
    head (fresh.take (measurementCount H)) (old.take (measurementCount H))]
  exact body _ _ _

/-! ## Level 1: the placed division tail `Rolling1588.entryTail` -/

/-- Copy of the record's private `logical_entry_tail_frame`. -/
theorem logicalTail_frame (origin : BasisState)
    (ctx : FrontierReplay1591.Context origin)
    (enabled : origin (base 2400) = true) (x : Nat) (hx0 : 0 < x)
    (hx : x < p)
    (trace : skywalkTapeControls origin (skywalkSharedTape base) =
      SkywalkTrace.trace 512 (SkywalkRails.encode false false (x : Int)
        (p : Int)))
    (Y : Fp) :
    Rolling1588.StateTriple
      (Rolling1588.EncodedFieldFrame5 base (base 2409) true origin
        (Replay5.firstPayload true origin (Y, 0)).1
        (Replay5.firstPayload true origin (Y, 0)).2)
      (Rolling1588.groups true 1 101 ++ R2SqEp760.endPacket760 true)
      (Rolling1588.EncodedFieldFrame5 base (base 2409) false origin
        (Y / (x : Fp)) (Y / (x : Fp))) := by
  intro state records input
  have group := Rolling1588.allGroups_frame true origin ctx enabled _ _ state
    (records.take (measurementCount (Rolling1588.groups true 1 101))) input
  have payload := Replay5.forward_payload origin x Y hx0 hx trace
  have ending := R2SqEp760.endPacket760_frame false true origin ctx enabled _ _
    (fun _ => by
      rw [Prod.mk.eta, payload]
      exact (congrArg Prod.snd payload).symm.trans
        (by simp only [Replay5.endPayload]))
    (fun bad => absurd bad (by decide))
    (run (Rolling1588.groups true 1 101)
      (records.take (measurementCount (Rolling1588.groups true 1 101))) state)
    (records.drop (measurementCount (Rolling1588.groups true 1 101))) group.2
  rw [run_append]
  refine ⟨ending.1.trans group.1, ?_⟩
  simpa only [Prod.mk.eta, payload, enabled, if_true] using ending.2

/-- Copy of the record's private `placed_transfer`. -/
theorem placedTransfer (before after : Bool) (P : Program)
    (origin : BasisState) (X Y A B : Fp)
    (correct : Rolling1588.StateTriple
      (Rolling1588.EncodedFieldFrame5 base (base 2409) before origin X Y) P
      (Rolling1588.EncodedFieldFrame5 base (base 2409) after origin A B)) :
    Rolling1588.StateTriple (Rolling1588Frame.EncodedFieldFrame before origin X Y)
      (renameProgram (OB5.sig 511) P)
      (Rolling1588Frame.EncodedFieldFrame after origin A B) := by
  intro state records input
  have result := correct (pullState (OB5.sig 511) state) records input
  have renamed := ECDSAAdd.run_rename (OB5.sig 511)
    (OB5.sig_injective 511 (by decide)) P records state
  rw [← renamed] at result
  exact result



theorem entryTail_run_eq (half : HalfReplayHypothesis)
    (origin : BasisState) (ctx : FrontierReplay1591.Context origin)
    (enabled : origin (base 2400) = true) (x : Nat) (hx0 : 0 < x)
    (hx : x < p)
    (trace : skywalkTapeControls origin (skywalkSharedTape base) =
      SkywalkTrace.trace 512 (SkywalkRails.encode false false (x : Int)
        (p : Int)))
    (Y : Fp) (st : State)
    (input : Rolling1588Frame.EncodedFieldFrame true origin
      (Replay5.firstPayload true origin (Y, 0)).1
      (Replay5.firstPayload true origin (Y, 0)).2 st)
    (fresh old : List Bool) :
    run (entryTailShape StairConcrete.bestLoans) fresh st =
      run Rolling1588.entryTail old st := by
  have placedEq : ∀ a b,
      run (renameProgram (OB5.sig 511)
          (slices StairConcrete.bestLoans true entrySliceList ++
            StairConcrete.bestLoans.divEndpoint)) a st =
        run (renameProgram (OB5.sig 511)
          (Rolling1588.groups true 1 101 ++ R2SqEp760.endPacket760 true)) b st := by
    intro a b
    rw [StairRename.rename_run_conjugate (OB5.sig 511)
        (OB5.sig_injective 511 (by omega)) (OB5.sig_invol 511 (by omega)),
      StairRename.rename_run_conjugate (OB5.sig 511)
        (OB5.sig_injective 511 (by omega)) (OB5.sig_invol 511 (by omega)),
      entryLogical_run_eq half origin ctx enabled x hx0 hx trace Y
        (pullState (OB5.sig 511) st) input a b]
  have placedFrame := placedTransfer true false
    (Rolling1588.groups true 1 101 ++ R2SqEp760.endPacket760 true) origin _ _ _ _
    (logicalTail_frame origin ctx enabled x hx0 hx trace Y)
  have copyFree : ∀ b a c,
      run HalfFieldOB5.copyN a (run (renameProgram (OB5.sig 511)
          (Rolling1588.groups true 1 101 ++ R2SqEp760.endPacket760 true)) b st) =
        run HalfFieldOB5.copyN c (run (renameProgram (OB5.sig 511)
          (Rolling1588.groups true 1 101 ++ R2SqEp760.endPacket760 true)) b st) := by
    intro b a c
    have w := (placedFrame st b input).2
    exact run_eq_of_phase _ _ a c
      (Rolling1588HalfFieldOB5.copy_clear ctx.hn origin _ _ a w).1
      (Rolling1588HalfFieldOB5.copy_clear ctx.hn origin _ _ c w).1
  have canonEq : ∀ b a c,
      run StairConcrete.bestLoans.canon a (run (renameProgram (OB5.sig 511)
          (Rolling1588.groups true 1 101 ++ R2SqEp760.endPacket760 true) ++
            HalfFieldOB5.copyN) b st) =
        run R2SqEp760.canon760 c (run (renameProgram (OB5.sig 511)
          (Rolling1588.groups true 1 101 ++ R2SqEp760.endPacket760 true) ++
            HalfFieldOB5.copyN) b st) := by
    intro b a c
    rw [run_append]
    have w := (placedFrame st (b.take (measurementCount (renameProgram
      (OB5.sig 511) (Rolling1588.groups true 1 101 ++
        R2SqEp760.endPacket760 true)))) input).2
    have v := (Rolling1588HalfFieldOB5.copy_clear ctx.hn origin _ _
      (b.drop (measurementCount (renameProgram (OB5.sig 511)
        (Rolling1588.groups true 1 101 ++ R2SqEp760.endPacket760 true)))) w).2
    exact StairBoundaryLoan.canon760Loan_run_eq origin ctx _ _ a c v
  have inner : ∀ a b,
      run (renameProgram (OB5.sig 511)
          (slices StairConcrete.bestLoans true entrySliceList ++
            StairConcrete.bestLoans.divEndpoint) ++ HalfFieldOB5.copyN) a st =
        run (renameProgram (OB5.sig 511)
          (Rolling1588.groups true 1 101 ++ R2SqEp760.endPacket760 true) ++
            HalfFieldOB5.copyN) b st :=
    fun a b => head_replace _ _ _ st placedEq copyFree a b
  exact both_replace _ _ _ _ st inner canonEq fresh old

/-! ## Payload freeness of the loaned slices

Copies of the record's private helpers (`QTop.lean`, `Rolling1588` field
support section), then the loaned versions via `basePacket_readSites_support`. -/

private def payloadId (i : Fin 8) : Nat :=
  History5.historyId 0 (NewHistory5.payloadPort i)

private theorem payload_region (i : Fin 8) :
    (payloadId i < 5 ∨ 1028 ≤ payloadId i ∧ payloadId i < 1033) ∧
      payloadId i ≠ 1030 ∧ payloadId i ≠ 1032 := by
  fin_cases i <;> decide

private theorem payload_field_free (i : Fin 8) :
    Prefix1590.payload0 i ∉ FrontierReplay1591.fieldSites := by
  intro used
  simp only [FrontierReplay1591.fieldSites, List.mem_toFinset, List.mem_cons,
    List.mem_map] at used
  have region := payload_region i
  rcases used with eq | ⟨q, hq, eq⟩
  · have same := base_injective eq
    change payloadId i = 2409 at same
    omega
  · have same := base_injective eq
    change q = payloadId i at same
    simp only [Q6EndpointCell.ids, List.mem_append, List.mem_cons,
      List.not_mem_nil, List.mem_range'_1, or_false] at hq
    omega

private theorem payload_not (i : Fin 8) (q : Nat)
    (outside : q < 1028 ∧ 5 ≤ q ∨ 1033 ≤ q) : Prefix1590.payload0 i ≠ base q := by
  intro eq
  have same := base_injective eq
  change payloadId i = q at same
  have region := payload_region i
  omega

private theorem payload_read_free (j : Nat) (first : 1 ≤ j) (hj : j < 102)
    (i : Fin 8) :
    Prefix1590.payload0 i ∉ FrontierReplay1591.readSites (5 * j) := by
  intro used
  simp only [FrontierReplay1591.readSites, Finset.mem_union] at used
  rcases used with (field | flags) | history
  · exact payload_field_free i field
  · simp only [Finset.mem_insert, Finset.mem_singleton] at flags
    exact flags.elim (payload_not i 2400 (Or.inr (by decide)))
      (payload_not i 2410 (Or.inr (by decide)))
  · obtain ⟨port, eq⟩ := NewHistory5.history_gate_mem base (5 * j) _
      (Or.inl rfl) _ history
    have same := base_injective eq
    have region := payload_region i
    have bound := port.isLt
    change payloadId i = History5.historyId (5 * j) port at same
    unfold History5.historyId at same
    split_ifs at same <;> omega

private theorem fixed_rename_free (f : Wire → Wire)
    (injective : Function.Injective f) (P : Program) (q : Wire)
    (fixed : f q = q) (free : q ∉ wires P) : q ∉ wires (renameProgram f P) := by
  rw [renameProgram_support]
  intro used
  obtain ⟨a, ha, eq⟩ := Finset.mem_image.mp used
  exact free (injective (eq.trans fixed.symm) ▸ ha)

private theorem payload_pi_fixed (j : Nat) (hj : j < 102) (i : Fin 8) :
    shifted (Placement5.pi j) (Prefix1590.payload0 i) = Prefix1590.payload0 i := by
  change shifted (Placement5.pi j) (base (payloadId i)) = base (payloadId i)
  rw [shifted_base, Placement5.pi_outside j _ hj]
  have region := payload_region i
  unfold Placement5.zeroRegion Placement5.workRegion Placement5.holeRegion
  omega

theorem basePacket_readSites_support (half : HalfReplayHypothesis)
    (divide : Bool) (d j : Nat) (hd : d ≤ 68) (hj : j < 102) :
    wires (StairGroups.basePacket divide d j) ⊆
      FrontierReplay1591.readSites (5 * j) := by
  let W := FrontierReplay1591.readSites (5 * j)
  have join {P Q : Program} (left : wires P ⊆ W) (right : wires Q ⊆ W) :
      wires (P ++ Q) ⊆ W := by
    rw [wires_append, Finset.union_subset_iff]
    exact ⟨left, right⟩
  have opening := Rolling1588.onPacket_read_support j Rolling1588.stageOpen
    Rolling1588.stageOpen_support
  have closing := Rolling1588.onPacket_read_support j Rolling1588.stageClose
    Rolling1588.stageClose_support
  have transfer (direction : Bool) (k : Nat) (hk : k < 2) :=
    Rolling1588.onPacket_read_support j
      (Rolling1588.stageTransition direction k)
      (Rolling1588.stageTransition_support direction k hk)
  have cellAt (direction : Bool) (active : Nat) (ha : active < 5) :=
    StairLoanReplay.cell_read_support half direction d j active 2 hd hj ha
      (by decide)
  cases divide
  · simp only [StairGroups.basePacket, Bool.false_eq_true, if_false]
    exact join (join opening
      (join (join (join (join (join (join
        (cellAt false 4 (by decide)) (transfer false 0 (by decide)))
        (cellAt false 3 (by decide))) (cellAt false 4 (by decide)))
        (transfer false 1 (by decide))) (cellAt false 4 (by decide)))
        (cellAt false 3 (by decide)))) closing
  · simp only [StairGroups.basePacket, if_true]
    exact join (join opening
      (join (join (join (join (join (join
        (cellAt true 3 (by decide)) (cellAt true 4 (by decide)))
        (transfer true 0 (by decide))) (cellAt true 4 (by decide)))
        (cellAt true 3 (by decide))) (transfer true 1 (by decide)))
        (cellAt true 4 (by decide)))) closing

theorem loanPacket_payload_free (half : HalfReplayHypothesis)
    (divide : Bool) (d j : Nat) (hd : d ≤ 68) (first : 1 ≤ j) (hj : j < 102)
    (i : Fin 8) : Prefix1590.payload0 i ∉ wires (StairGroups.packet divide d j) :=
  fixed_rename_free _ (shifted (Placement5.pi j)).injective _ _
    (payload_pi_fixed j hj i)
    (fun used => payload_read_free j first hj i
      (basePacket_readSites_support half divide d j hd hj used))

theorem loanGroups_payload_free (half : HalfReplayHypothesis)
    (divide : Bool) (d : Nat) (hd : d ≤ 68) :
    ∀ (j n : Nat), 1 ≤ j → j + n ≤ 102 → ∀ (i : Fin 8),
      Prefix1590.payload0 i ∉ wires (StairGroups.groups divide d j n)
  | _, 0, _, _, _ => by simp [StairGroups.groups, PacketSequence.program, wires]
  | j, n + 1, first, bound, i => by
      have head := loanPacket_payload_free half divide d j hd first (by omega) i
      have tail := loanGroups_payload_free half divide d hd (j + 1) n (by omega)
        (by omega) i
      cases divide <;> simp only [StairGroups.groups, PacketSequence.program,
        Bool.false_eq_true, if_false, if_true, wires_append, Finset.mem_union,
        not_or] at tail ⊢
      · exact ⟨tail, head⟩
      · exact ⟨head, tail⟩

theorem slices_payload_free (half : HalfReplayHypothesis) :
    ∀ (L : List (Nat × Nat × Nat)) (c : Nat), ForwardChain c L → ∀ (i : Fin 8),
      Prefix1590.payload0 i ∉ wires (slices StairConcrete.bestLoans true L)
  | [], _, _, _ => by simp [slices, wires]
  | (d, j, n) :: rest, c, chain, i => by
      obtain ⟨_, hd, first, bound, hr⟩ := chain
      have head := loanGroups_payload_free half true d hd j n first bound i
      have tail := slices_payload_free half rest (j + n) hr i
      simp only [slices, wires_append, Finset.mem_union, not_or]
      exact ⟨head, tail⟩

/-- Generic transfer (variable programs): a placed tail whose slice part is
replaced by a payload-free one and whose endpoint is unchanged stays
payload free. -/
theorem tailShape_payload_free_of (A A' E E' C D D' : Program) (i : Fin 8)
    (recordFree : Prefix1590.payload0 i ∉
      wires (renameProgram (OB5.sig 511) (A ++ E) ++ C ++ D))
    (sliceFree : Prefix1590.payload0 i ∉ wires A')
    (endSub : wires E' ⊆ wires E)
    (canonSub : wires D' ⊆ wires D) :
    Prefix1590.payload0 i ∉
      wires (renameProgram (OB5.sig 511) (A' ++ E') ++ C ++ D') := by
  have placed := fixed_rename_free _ (OB5.sig_injective 511 (by decide)) _ _
    (Prefix1590.firstSig_history (NewHistory5.payloadPort i)) sliceFree
  have placedE : wires (renameProgram (OB5.sig 511) E') ⊆
      wires (renameProgram (OB5.sig 511) E) := by
    rw [renameProgram_support, renameProgram_support]
    exact Finset.image_mono _ endSub
  have endIn : wires (renameProgram (OB5.sig 511) E) ⊆
      wires (renameProgram (OB5.sig 511) (A ++ E) ++ C ++ D) := by
    intro q hq
    simp only [renameProgram, List.map_append, wires_append, Finset.mem_union] at hq ⊢
    tauto
  have endFree : Prefix1590.payload0 i ∉ wires (renameProgram (OB5.sig 511) E') :=
    fun h => recordFree (endIn (placedE h))
  simp only [renameProgram, List.map_append, wires_append, Finset.mem_union,
    not_or] at recordFree placed endFree ⊢
  exact ⟨⟨⟨placed, endFree⟩, recordFree.1.2⟩, fun h => recordFree.2 (canonSub h)⟩

theorem entryTailShape_payload_free (half : HalfReplayHypothesis) (i : Fin 8) :
    Prefix1590.payload0 i ∉ wires (entryTailShape StairConcrete.bestLoans) := by
  have recordFree := Rolling1588.entryTail_payload_free i
  rw [← entryTailShape_record] at recordFree
  exact tailShape_payload_free_of _ _ _ _ _ _ _ i recordFree
    (slices_payload_free half entrySliceList 1 entrySliceList_chain i)
    CompareDecoder.BoundaryLoan.Inclusion.endPacket760DivLoan_sub
    StairLoanConverterSupport.bestCanon_sub

/-! ## Level 2: the division field `Rolling1588.entryField` (scratch window) -/



theorem entryField_run_eq (half : HalfReplayHypothesis)
    (origin : BasisState) (ctx : FrontierReplay1591.Context origin)
    (ha : regValue (skywalkSharedField base).a origin = 0)
    (enabled : origin (base 2400) = true) (x : Nat) (hx0 : 0 < x)
    (hx : x < p)
    (trace : skywalkTapeControls origin (skywalkSharedTape base) =
      SkywalkTrace.trace 512 (SkywalkRails.encode false false (x : Int)
        (p : Int)))
    (Y : Fp) (state : State)
    (input : Rolling1588Frame.EncodedFieldFrame true origin Y 0 state)
    (fresh old : List Bool) :
    run (entryFieldShape StairConcrete.bestLoans) fresh state =
      run Rolling1588.entryField old state := by
  have shapeB : entryFieldShape StairConcrete.bestLoans =
      Rolling1588.placedFirstPacket true ++
        (FourScratchWindow.clearProgram ++
          (renameProgram Prefix1590.borrow
              (entryTailShape StairConcrete.bestLoans) ++
            FourScratchWindow.unprefix)) := by
    simp only [entryFieldShape, List.append_assoc]
  have shapeR : Rolling1588.entryField =
      Rolling1588.placedFirstPacket true ++
        (FourScratchWindow.clearProgram ++
          (renameProgram Prefix1590.borrow Rolling1588.entryTail ++
            FourScratchWindow.unprefix)) := by
    simp only [Rolling1588.entryField, List.append_assoc]
  rw [shapeB, shapeR]
  have firstAt (b : List Bool) :=
    Rolling1588.placedFirstPacket_frame true true origin ctx enabled x hx trace
      Y 0 ⟨fun bad => absurd bad (by decide), fun _ => rfl⟩ state b input
  apply tail_replace _ _ _ state
  · intro a b
    exact run_eq_of_phase _ _ a b (firstAt a).1 (firstAt b).1
  · intro b a c
    have first := firstAt b
    have tailEq := entryTail_run_eq half origin ctx enabled x hx0 hx trace Y
      _ first.2 (a.drop 6) (c.drop 6)
    have tail := Rolling1588.entryTail_frame origin ctx ha enabled x hx0 hx
      trace Y _ (c.drop 6) first.2
    have before := Rolling1588.field_prefix_codes origin ctx _ _ _ first.2 x
      hx0 hx trace
    have after := Rolling1588.canonical_prefix_codes origin ctx _ _ _ tail.2 x
      hx0 hx trace
    have recordClean := FourScratchWindow.canonical_clean origin ctx ha _ _
      tail.2 after.1 after.2.1
    have record768 := Rolling1588.canonical_768_zero origin ctx _ _ _ tail.2
    have windowB := FourScratchWindow.window_run_eq
      (entryTailShape StairConcrete.bestLoans) _ rfl
      (entryTailShape_payload_free half) _ a
      (FourScratchWindow.field_clean origin ctx _ _ _ first.2 before.1
        before.2.1)
      (by rw [tailEq]; exact recordClean)
      (Rolling1588.field_768_zero origin ctx _ _ _ first.2)
      (by rw [tailEq]; exact record768) before.2.2
    have windowR := FourScratchWindow.window_run_eq Rolling1588.entryTail _ rfl
      Rolling1588.entryTail_payload_free _ c
      (FourScratchWindow.field_clean origin ctx _ _ _ first.2 before.1
        before.2.1)
      recordClean
      (Rolling1588.field_768_zero origin ctx _ _ _ first.2)
      record768 before.2.2
    rw [windowB, windowR]
    exact tailEq

end ECDSAAdd.Entrant.StairLoanRecordShape

end
end Merge_StairLoanRecordShape_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairLoanRecordSupport_at_StairSideA` -/
section Merge_StairLoanRecordSupport_at_StairSideA

/-!
# Support of the record-shaped loaned field (`ControlLoan1589` old support)

The record proves every single-wire freeness fact of its hosted field from
`wires entryField ⊆ wires ControlLoan1589.entryField` (`entryField_old_support`).
This module proves the same inclusion for the loaned field
`StairLoanRecordShape.entryFieldShape bestLoans`, from the official half
support (`Half760LoanHypothesis.support`), and then transfers the record's
host, control, logical-omission and work-site facts.

The small record helpers used on the way are private in `QTop.lean`; they
are copied verbatim below.  `wires` and `run` are locally irreducible as in
the record section, so no concrete program is ever unfolded.
-/

section

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.StairLoanRecordSupport

open ECDSAAdd Arithmetic RecordedQuantum Challenge
open MappedCompressed Secp256k1 BalancedField
open StairLoanRecordShape

attribute [local irreducible] wires run

/-! ## Copies of private record helpers -/

private theorem append_sub (P Q P0 Q0 : Program)
    (hp : wires P ⊆ wires P0) (hq : wires Q ⊆ wires Q0) :
    wires (P ++ Q) ⊆ wires (P0 ++ Q0) := by
  rw [wires_append, wires_append]
  exact Finset.union_subset_union hp hq

private theorem rename_sub (f : Wire → Wire) (P Q : Program)
    (sub : wires P ⊆ wires Q) :
    wires (renameProgram f P) ⊆ wires (renameProgram f Q) := by
  rw [renameProgram_support, renameProgram_support]
  exact Finset.image_mono f sub

private theorem append_extra (P Q P0 Q0 : Program) (extra : Wire)
    (hp : wires P ⊆ wires P0 ∪ {extra}) (hq : wires Q ⊆ wires Q0 ∪ {extra}) :
    wires (P ++ Q) ⊆ wires (P0 ++ Q0) ∪ {extra} := by
  simp only [wires_append] at hp hq ⊢
  intro q used
  rcases Finset.mem_union.mp used with used | used
  · rcases Finset.mem_union.mp (hp used) with old | fresh
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ old)
    · exact Finset.mem_union_right _ fresh
  · rcases Finset.mem_union.mp (hq used) with old | fresh
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ old)
    · exact Finset.mem_union_right _ fresh

private theorem rename_extra (f : Wire → Wire) (P Q : Program) (extra : Wire)
    (fixed : f extra = extra) (sub : wires P ⊆ wires Q ∪ {extra}) :
    wires (renameProgram f P) ⊆ wires (renameProgram f Q) ∪ {extra} := by
  rw [renameProgram_support, renameProgram_support]
  intro q used
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp used
  rcases Finset.mem_union.mp (sub ha) with old | fresh
  · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a, old, rfl⟩)
  · have eq := Finset.mem_singleton.mp fresh
    subst a
    exact Finset.mem_union_right _ (Finset.mem_singleton.mpr fixed)

private theorem rebind_support (a b : Wire) (P : Program) (off : b ∉ wires P) :
    wires (renameProgram (Equiv.swap a b) P) ⊆ wires P ∪ {b} := by
  rw [renameProgram_support]
  intro q used
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp used
  by_cases left : i = a
  · subst i
    exact Finset.mem_union_right _ (by simp)
  have right : i ≠ b := fun eq => off (eq ▸ hi)
  rw [Equiv.swap_apply_of_ne_of_ne left right]
  exact Finset.mem_union_left _ hi

private theorem old_cell_parts (divide : Bool) (j active : Nat) (W : Finset Wire)
    (sub : wires (ControlLoan1589.cell divide j (Rolling1588.g j active)
      (Rolling1588.s j active)) ⊆ W) :
    wires (ControlLoan1589.halfWindow divide j (Rolling1588.g j active)) ⊆ W ∧
      wires (SW.selW (Rolling1588.s j active) (base 2409)
        FrontierSW1591.swapBody) ⊆ W := by
  cases divide <;> simp only [ControlLoan1589.cell, Bool.false_eq_true,
    if_false, if_true, wires_append, Finset.union_subset_iff] at sub ⊢
  · exact sub.symm
  · exact sub

private theorem history_controls (j k : Nat) (hk : k < 5) :
    Rolling1588.g j k ∈ wires (NewHistory5.encode base (5 * j)) ∧
      Rolling1588.s j k ∈ wires (NewHistory5.encode base (5 * j)) := by
  simpa only [Rolling1588.g, Rolling1588.s, NewHistory5.encode_support_eq]
    using Replay5.history_controls (5 * j) k hk

private theorem rawReplay_member (divide : Bool) (j : Nat)
    (letters : List MixedTranscriptLetter) (l : MixedTranscriptLetter)
    (member : l ∈ letters) :
    wires (ControlLoan1589.cell divide j l.1.1 l.1.2) ⊆
      wires (ControlLoan1589.rawReplay divide j letters) := by
  induction letters with
  | nil => simp at member
  | cons head rest ih =>
    cases divide <;> simp only [ControlLoan1589.rawReplay, Bool.false_eq_true,
      if_false, if_true, wires_append]
    all_goals rcases List.mem_cons.mp member with rfl | member
    · exact Finset.subset_union_right
    · exact (ih member).trans Finset.subset_union_left
    · exact Finset.subset_union_left
    · exact (ih member).trans Finset.subset_union_right

private theorem rawReplay_cell_at (divide : Bool) (j active : Nat)
    (hj : j < 102) (ha : active < 5) (letters : List MixedTranscriptLetter)
    (member : tapeLetter (5 * j + active) ∈ letters) :
    wires (ControlLoan1589.cell divide j (Rolling1588.g j active)
      (Rolling1588.s j active)) ⊆
      wires (ControlLoan1589.rawReplay divide j letters) := by
  have sub := rawReplay_member divide j letters _ member
  have tape := mixedTape_base_getD (5 * j + active) (by omega)
  simpa only [tapeLetter, tape, Rolling1588.g, Rolling1588.s,
    Nat.add_assoc] using sub

private theorem onPacket_support_into (j : Nat) (P : Program)
    (support : wires P ⊆ Finset.range 10) (W : Finset Wire)
    (history : wires (NewHistory5.encode base (5 * j)) ⊆ W) :
    wires (Rolling1588.onPacket j P) ⊆ W := by
  rw [Rolling1588.onPacket, renameProgram_support]
  intro q used
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp used
  have bound := Finset.mem_range.mp (support hi)
  simpa only [MeasuredCodec5.label, dif_pos bound] using
    history (NewHistory5.history_site_mem base (5 * j) ⟨i, bound⟩)

private theorem raw_free_extra (P Q : Program)
    (sub : wires P ⊆ wires Q ∪ {base 2409})
    (q : Wire) (away : q ≠ base 2409) (off : q ∉ wires Q) : q ∉ wires P := by
  intro used
  rcases Finset.mem_union.mp (sub used) with old | extra
  · exact off old
  · exact away (Finset.mem_singleton.mp extra)

private theorem hosted_sub (P Q : Program) (sub : wires P ⊆ wires Q) :
    wires (FrontierEntry1591Field.hosted P) ⊆
      wires (FrontierEntry1591Field.hosted Q) :=
  append_sub _ _ _ _ (Finset.Subset.refl _)
    (append_sub _ _ _ _ (rename_sub _ _ _ sub) (Finset.Subset.refl _))

private theorem parity_sub (P Q : Program) (sub : wires P ⊆ wires Q) :
    wires (ParityField1591.program FrontierEntry1591Field.controls
      FrontierEntry1591Field.work FrontierEntry1591Field.host P) ⊆
    wires (ParityField1591.program FrontierEntry1591Field.controls
      FrontierEntry1591Field.work FrontierEntry1591Field.host Q) := by
  unfold ParityField1591.program ParityHostTransport5.program
  exact append_sub _ _ _ _ (append_sub _ _ _ _ (Finset.Subset.refl _)
    (rename_sub _ _ _ sub)) (Finset.Subset.refl _)

/-! ## Loaned cells inside the old cells -/

theorem loanHalfWindow_extra (half : HalfReplayHypothesis)
    (divide : Bool) (d j active hole : Nat) (hd : d ≤ 68)
    (hj : j < 102) (ha : active < 5) (hh : hole < 5) :
    wires (StairGroups.halfWindow divide d j active hole) ⊆
      wires (ControlLoan1589.halfWindow divide j (Rolling1588.g j active)) ∪
        {Rolling1588.s j hole} := by
  let P := Q6EndpointCell.half divide base (base 2409)
  let F := StairLoanAdapter.concreteHalf760Loan divide d
  have sub : wires F ⊆ wires P := fun q used =>
    (Finset.mem_sdiff.mp (half.support divide d hd used)).1
  have off : Rolling1588.s j hole ∉ wires F := fun used =>
    Rolling1588.half_history_free divide _ (Or.inr ⟨by omega, by omega⟩)
      (sub used)
  have fixed : Equiv.swap (Rolling1588.packetCarry j) (Rolling1588.g j active)
      (Rolling1588.s j hole) = Rolling1588.s j hole :=
    Equiv.swap_apply_of_ne_of_ne (HostOB5.host_ne _ _ (by omega))
      (HostOB5.host_ne _ _ (by omega))
  have mid := rename_extra
    (Equiv.swap (Rolling1588.packetCarry j) (Rolling1588.g j active))
    (renameProgram (Equiv.swap (base 719) (Rolling1588.s j hole)) F) P
    (Rolling1588.s j hole) fixed
    ((rebind_support (base 719) (Rolling1588.s j hole) F off).trans
      (Finset.union_subset_union sub (Finset.Subset.refl _)))
  have first := append_extra
    [.CX (Rolling1588.g j active) (base 2409),
      .CX (base 2409) (Rolling1588.g j active)] _
    [.CX (Rolling1588.g j active) (base 2409),
      .CX (base 2409) (Rolling1588.g j active)] _ (Rolling1588.s j hole)
    Finset.subset_union_left mid
  have all := append_extra _ [.CX (base 2409) (Rolling1588.g j active),
      .measureX (base 2409) [] [.Z (Rolling1588.g j active)]]
    _ [.CX (base 2409) (Rolling1588.g j active),
      .measureX (base 2409) [] [.Z (Rolling1588.g j active)]]
    (Rolling1588.s j hole) first Finset.subset_union_left
  simpa only [StairGroups.halfWindow, ControlLoan1589.halfWindow,
    ControlLoan1589.loanWindow, ControlLoan1589.packetCarry,
    Rolling1588.packetCarry, P, F] using all

theorem loanCell_support_into (half : HalfReplayHypothesis)
    (divide : Bool) (d j active hole : Nat) (hd : d ≤ 68)
    (hj : j < 102) (ha : active < 5) (hh : hole < 5) (W : Finset Wire)
    (old : wires (ControlLoan1589.cell divide j (Rolling1588.g j active)
      (Rolling1588.s j active)) ⊆ W)
    (history : wires (NewHistory5.encode base (5 * j)) ⊆ W) :
    wires (StairGroups.cell divide d j active hole) ⊆ W := by
  have parts := old_cell_parts divide j active W old
  have halfIn : wires (StairGroups.halfWindow divide d j active hole) ⊆ W := by
    intro q used
    rcases Finset.mem_union.mp
        (loanHalfWindow_extra half divide d j active hole hd hj ha hh used)
      with old | fresh
    · exact parts.1 old
    · have eq := Finset.mem_singleton.mp fresh
      subst q
      exact history (history_controls j hole hh).2
  cases divide <;> simp only [StairGroups.cell, Bool.false_eq_true, if_false,
    if_true, wires_append, Finset.union_subset_iff]
  · exact ⟨parts.2, halfIn⟩
  · exact ⟨halfIn, parts.2⟩

theorem loanBasePacket_old_support (half : HalfReplayHypothesis)
    (divide : Bool) (d j : Nat) (hd : d ≤ 68) (hj : j < 102) :
    wires (StairGroups.basePacket divide d j) ⊆
      wires (ControlLoan1589.basePacket divide j) := by
  let W := wires (ControlLoan1589.basePacket divide j)
  have history : wires (NewHistory5.encode base (5 * j)) ⊆ W := by
    simp only [W, ControlLoan1589.basePacket, wires_append]
    exact Finset.subset_union_right
  have old (active : Nat) (ha : active < 5) :
      wires (ControlLoan1589.cell divide j (Rolling1588.g j active)
        (Rolling1588.s j active)) ⊆ W := by
    have member : tapeLetter (5 * j + active) ∈ Replay5.letters j :=
      List.mem_map.mpr ⟨active, List.mem_range.mpr ha, rfl⟩
    have sub := rawReplay_cell_at divide j active hj ha _ member
    exact sub.trans (by
      simp only [W, ControlLoan1589.basePacket, wires_append]
      exact Finset.subset_union_right.trans Finset.subset_union_left)
  have cellAt (active : Nat) (ha : active < 5) :=
    loanCell_support_into half divide d j active 2 hd hj ha (by decide) W
      (old active ha) history
  have opening := onPacket_support_into j Rolling1588.stageOpen
    Rolling1588.stageOpen_support W history
  have closing := onPacket_support_into j Rolling1588.stageClose
    Rolling1588.stageClose_support W history
  have transfer (dir : Bool) (k : Nat) (hk : k < 2) :=
    onPacket_support_into j (Rolling1588.stageTransition dir k)
      (Rolling1588.stageTransition_support dir k hk) W history
  cases divide <;> simp only [StairGroups.basePacket, Bool.false_eq_true,
    if_false, if_true, wires_append, Finset.union_subset_iff]
  all_goals repeat' apply And.intro
  all_goals first
    | exact opening
    | exact closing
    | exact transfer false 0 (by decide)
    | exact transfer false 1 (by decide)
    | exact transfer true 0 (by decide)
    | exact transfer true 1 (by decide)
    | exact cellAt 3 (by decide)
    | exact cellAt 4 (by decide)

theorem loanPacket_old_support (half : HalfReplayHypothesis)
    (divide : Bool) (d j : Nat) (hd : d ≤ 68) (hj : j < 102) :
    wires (StairGroups.packet divide d j) ⊆
      wires (ControlLoan1589.packet divide j) :=
  rename_sub _ _ _ (loanBasePacket_old_support half divide d j hd hj)

theorem loanGroups_old_support (half : HalfReplayHypothesis)
    (divide : Bool) (d : Nat) (hd : d ≤ 68) :
    ∀ (j n : Nat), j + n ≤ 102 →
      wires (StairGroups.groups divide d j n) ⊆
        wires (ControlLoan1589.groups divide j n)
  | _, 0, _ => by
      simp [StairGroups.groups, ControlLoan1589.groups, PacketSequence.program,
        wires]
  | j, n + 1, bound => by
      have head := loanPacket_old_support half divide d j hd (by omega)
      have rest := loanGroups_old_support half divide d hd (j + 1) n (by omega)
      cases divide <;> simp only [StairGroups.groups, ControlLoan1589.groups,
        PacketSequence.program, Bool.false_eq_true, if_false, if_true,
        wires_append, Finset.union_subset_iff] at rest ⊢
      · exact ⟨rest.trans Finset.subset_union_left,
          head.trans Finset.subset_union_right⟩
      · exact ⟨head.trans Finset.subset_union_left,
          rest.trans Finset.subset_union_right⟩

theorem loanSlices_old_support (half : HalfReplayHypothesis) :
    ∀ (L : List (Nat × Nat × Nat)) (c : Nat), ForwardChain c L →
      wires (slices StairConcrete.bestLoans true L) ⊆
        wires (ControlLoan1589.groups true c (sliceCount L))
  | [], _, _ => by
      simp [slices, sliceCount, ControlLoan1589.groups, PacketSequence.program,
        wires]
  | (d, j, n) :: rest, c, chain => by
      obtain ⟨hj, hd, _, bound, hr⟩ := chain
      subst hj
      have head := loanGroups_old_support half true d hd j n bound
      have tail := loanSlices_old_support half rest (j + n) hr
      have split : ControlLoan1589.groups true j (n + sliceCount rest) =
          ControlLoan1589.groups true j n ++
            ControlLoan1589.groups true (j + n) (sliceCount rest) := by
        simp only [ControlLoan1589.groups]
        exact program_true_add _ n (sliceCount rest) j
      simp only [slices, sliceCount, split, wires_append,
        Finset.union_subset_iff]
      exact ⟨head.trans Finset.subset_union_left,
        tail.trans Finset.subset_union_right⟩

theorem entrySlices_old_support (half : HalfReplayHypothesis) :
    wires (slices StairConcrete.bestLoans true entrySliceList) ⊆
      wires (ControlLoan1589.groups true 1 101) := by
  have h := loanSlices_old_support half entrySliceList 1 entrySliceList_chain
  rw [entrySliceList_count] at h
  exact h

/-! ## The loaned division field inside `ControlLoan1589.entryField` -/

/-- Structural union bound, with variable programs. -/
theorem field_shape_union (Pf Cl U A A' E E' C D D' : Program)
    (endSub : wires E' ⊆ wires E) (canonSub : wires D' ⊆ wires D) :
    wires (Pf ++ Cl ++ renameProgram Prefix1590.borrow
        (renameProgram (OB5.sig 511) (A' ++ E') ++ C ++ D') ++ U) ⊆
      wires (Pf ++ Cl ++ renameProgram Prefix1590.borrow
        (renameProgram (OB5.sig 511) (A ++ E) ++ C ++ D) ++ U) ∪
        wires (renameProgram Prefix1590.borrow
          (renameProgram (OB5.sig 511) A')) := by
  have hD : (wires D').image Prefix1590.borrow ⊆
      (wires D).image Prefix1590.borrow :=
    Finset.image_subset_image canonSub
  have hE : ((wires E').image (OB5.sig 511)).image Prefix1590.borrow ⊆
      ((wires E).image (OB5.sig 511)).image Prefix1590.borrow :=
    Finset.image_subset_image (Finset.image_subset_image endSub)
  simp only [wires_append, renameProgram_support, Finset.image_union]
  intro q used
  have hD' := fun h => hD (a := q) h
  have hE' := fun h => hE (a := q) h
  simp only [Finset.mem_union] at used ⊢
  tauto

/-- Structural inclusion of the placed groups in an old-style field, with
variable programs. -/
theorem old_field_groups (Pf Pp Up G E C D : Program) :
    wires (renameProgram Prefix1590.borrow (renameProgram (OB5.sig 511) G)) ⊆
      wires (Pf ++ (Pp ++ (renameProgram Prefix1590.borrow
        (renameProgram (OB5.sig 511) (G ++ E) ++ (C ++ D)) ++ Up))) := by
  simp only [renameProgram, List.map_append, wires_append]
  intro q used
  simp only [Finset.mem_union] at used ⊢
  tauto

theorem entryFieldShape_old_support (half : HalfReplayHypothesis) :
    wires (entryFieldShape StairConcrete.bestLoans) ⊆
      wires ControlLoan1589.entryField := by
  have shapeB : entryFieldShape StairConcrete.bestLoans =
      Rolling1588.placedFirstPacket true ++ FourScratchWindow.clearProgram ++
        renameProgram Prefix1590.borrow
          (renameProgram (OB5.sig 511)
              (slices StairConcrete.bestLoans true entrySliceList ++
                StairConcrete.bestLoans.divEndpoint) ++
            HalfFieldOB5.copyN ++ StairConcrete.bestLoans.canon) ++
        FourScratchWindow.unprefix := by
    unfold entryFieldShape entryTailShape
    rfl
  have shapeR : Rolling1588.entryField =
      Rolling1588.placedFirstPacket true ++ FourScratchWindow.clearProgram ++
        renameProgram Prefix1590.borrow
          (renameProgram (OB5.sig 511)
              (slices StairSchedule.recordLoans true entrySliceList ++
                StairSchedule.recordLoans.divEndpoint) ++
            HalfFieldOB5.copyN ++ R2SqEp760.canon760) ++
        FourScratchWindow.unprefix := by
    rw [← entryFieldShape_record]
    rfl
  have union := field_shape_union (Rolling1588.placedFirstPacket true)
    FourScratchWindow.clearProgram FourScratchWindow.unprefix
    (slices StairSchedule.recordLoans true entrySliceList)
    (slices StairConcrete.bestLoans true entrySliceList)
    StairSchedule.recordLoans.divEndpoint StairConcrete.bestLoans.divEndpoint
    HalfFieldOB5.copyN R2SqEp760.canon760 StairConcrete.bestLoans.canon
    CompareDecoder.BoundaryLoan.Inclusion.endPacket760DivLoan_sub
    StairLoanConverterSupport.canon760Loan_sub
  rw [← shapeB, ← shapeR] at union
  have placed : wires (renameProgram Prefix1590.borrow
      (renameProgram (OB5.sig 511)
        (slices StairConcrete.bestLoans true entrySliceList))) ⊆
      wires ControlLoan1589.entryField :=
    (rename_sub _ _ _ (rename_sub _ _ _ (entrySlices_old_support half))).trans
      (old_field_groups (ControlLoan1589.placedFirstPacket true)
        Prefix1590.prefixProgram Prefix1590.unprefix
        (ControlLoan1589.groups true 1 101) (FrontierSW1591.endPacketS true)
        HalfFieldOB5.copyN ControlLoan1589.canon)
  intro q used
  rcases Finset.mem_union.mp (union used) with old | fresh
  · exact Rolling1588.entryField_old_support old
  · exact placed fresh

/-! ## The loaned hosted field and its single-wire facts -/



theorem entryFieldHostedShape_old_support (half : HalfReplayHypothesis) :
    wires (entryFieldHostedShape StairConcrete.bestLoans) ⊆
      wires ControlLoan1589.entryFieldHosted :=
  parity_sub _ _ (hosted_sub _ _ (entryFieldShape_old_support half))

theorem entryFieldShape_hosts_free (half : HalfReplayHypothesis) :
    base 511 ∉ wires (entryFieldShape StairConcrete.bestLoans) ∧
      base 1542 ∉ wires (entryFieldShape StairConcrete.bestLoans) := by
  have sub := (entryFieldShape_old_support half).trans
    ControlLoan1589.entryField_support
  exact ⟨raw_free_extra _ _ sub _ (by decide)
      (fun used => FrontierEntry1591Field.entryField_host_free.1
        (Prefix1590.entryField_subset used)),
    raw_free_extra _ _ sub _ (by decide)
      (fun used => FrontierEntry1591Field.entryField_host_free.2
        (Prefix1590.entryField_subset used))⟩

theorem entryHostedShape_avoids_host (half : HalfReplayHypothesis) :
    FrontierEntry1591Field.host ∉ wires (FrontierEntry1591Field.hosted
      (entryFieldShape StairConcrete.bestLoans)) := by
  intro used
  have sub := (hosted_sub _ _ (entryFieldShape_old_support half)).trans
    ControlLoan1589.entryHosted_support
  exact FrontierEntry1591Field.entryHosted_avoids_host
    (Prefix1590.entryHosted_subset (sub used))

theorem entryHostedShape_control_free (half : HalfReplayHypothesis) :
    base 2400 ∉ wires (entryFieldHostedShape StairConcrete.bestLoans) := by
  intro used
  exact FrontierEntry1591Field.entry_control_away
    (Prefix1590.entry_subset (ControlLoan1589.entryFieldHosted_support
      (entryFieldHostedShape_old_support half used)))

theorem entryHostedShape_free (half : HalfReplayHypothesis) (i : Nat)
    (hi : i ∈ FrontierEntry1591Callers.logicalOmissions) :
    base i ∉ wires (entryFieldHostedShape StairConcrete.bestLoans) :=
  fun used => ControlLoan1589.entryFieldHosted_free i hi
    (entryFieldHostedShape_old_support half used)

theorem entryHostedShape_work_free (half : HalfReplayHypothesis) :
    ∀ q ∈ FrontierEntry1591Native.workSites,
      q ∉ wires (entryFieldHostedShape StairConcrete.bestLoans) := by
  intro q member
  simp only [FrontierEntry1591Native.workSites, List.mem_toFinset,
    List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  all_goals exact entryHostedShape_free half _ (by simp [FrontierEntry1591Callers.logicalOmissions])

end ECDSAAdd.Entrant.StairLoanRecordSupport

end
end Merge_StairLoanRecordSupport_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairLoanRecordExit_at_StairSideA` -/
section Merge_StairLoanRecordExit_at_StairSideA

/-!
# Multiplication side of the record-level loan replay (Levels 1–2 and support)

Mirror of `StairLoanRecordShape` / `StairLoanRecordSupport` for the record's
multiplication field: the loaned head `exitHeadShape bestLoans` (record
`center760`, `copyN`, then the loaned 68-deficit endpoint and the nine loaned
slices under `OB5.sig 511`) and the loaned field `exitFieldShape bestLoans`
(scratch window and the unchanged final first packet).

* `exitHead_run_eq`, `exitField_run_eq`: equal to the record's `exitHead` /
  `exitField` on the record's own input frames, independent tapes;
* `exitHeadShape_payload_free`: payload freeness (record facts plus the loaned
  slices; the loaned endpoint sits inside the record endpoint,
  `StairLoanExitSupport.bestExitEndpoint_sub`);
* `exitFieldShape_old_support`: `wires (exitFieldShape bestLoans) ⊆
  wires ControlLoan1589.exitField`, and the hosted single-wire facts.
-/

section

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.StairLoanRecordExit

open ECDSAAdd Arithmetic RecordedQuantum Challenge
open MappedCompressed Secp256k1 BalancedField
open StairLoanRecordShape StairLoanRecordSupport StairLoanExitSupport

attribute [local irreducible] wires run

/-! ## Copies of private record helpers -/

private theorem append_sub (P Q P0 Q0 : Program)
    (hp : wires P ⊆ wires P0) (hq : wires Q ⊆ wires Q0) :
    wires (P ++ Q) ⊆ wires (P0 ++ Q0) := by
  rw [wires_append, wires_append]
  exact Finset.union_subset_union hp hq

private theorem rename_sub (f : Wire → Wire) (P Q : Program)
    (sub : wires P ⊆ wires Q) :
    wires (renameProgram f P) ⊆ wires (renameProgram f Q) := by
  rw [renameProgram_support, renameProgram_support]
  exact Finset.image_mono f sub

private theorem fixed_rename_free (f : Wire → Wire)
    (injective : Function.Injective f) (P : Program) (q : Wire)
    (fixed : f q = q) (free : q ∉ wires P) : q ∉ wires (renameProgram f P) := by
  rw [renameProgram_support]
  intro used
  obtain ⟨a, ha, eq⟩ := Finset.mem_image.mp used
  exact free (injective (eq.trans fixed.symm) ▸ ha)

private theorem raw_free_extra (P Q : Program)
    (sub : wires P ⊆ wires Q ∪ {base 2409})
    (q : Wire) (away : q ≠ base 2409) (off : q ∉ wires Q) : q ∉ wires P := by
  intro used
  rcases Finset.mem_union.mp (sub used) with old | extra
  · exact off old
  · exact away (Finset.mem_singleton.mp extra)

private theorem hosted_sub (P Q : Program) (sub : wires P ⊆ wires Q) :
    wires (FrontierEntry1591Field.hosted P) ⊆
      wires (FrontierEntry1591Field.hosted Q) :=
  append_sub _ _ _ _ (Finset.Subset.refl _)
    (append_sub _ _ _ _ (rename_sub _ _ _ sub) (Finset.Subset.refl _))

private theorem parity_sub (P Q : Program) (sub : wires P ⊆ wires Q) :
    wires (ParityField1591.program FrontierEntry1591Field.controls
      FrontierEntry1591Field.work FrontierEntry1591Field.host P) ⊆
    wires (ParityField1591.program FrontierEntry1591Field.controls
      FrontierEntry1591Field.work FrontierEntry1591Field.host Q) := by
  unfold ParityField1591.program ParityHostTransport5.program
  exact append_sub _ _ _ _ (append_sub _ _ _ _ (Finset.Subset.refl _)
    (rename_sub _ _ _ sub)) (Finset.Subset.refl _)

/-! ## Level 1: the placed multiplication head `Rolling1588.exitHead` -/

def exitHeadShape (loans : StairSchedule.StairLoans) : Program :=
  loans.center ++ HalfFieldOB5.copyN ++
    renameProgram (OB5.sig 511)
      (loans.endPacket false 68 ++ slices loans false exitSliceList)

theorem exitHeadShape_record :
    exitHeadShape StairSchedule.recordLoans = Rolling1588.exitHead := by
  unfold exitHeadShape
  rw [exitSlices_record]
  rfl

theorem exitHead_run_eq (half : HalfReplayHypothesis)
    (endpoint : StairEndpointLoan44.MultiplicationRunSpec44)
    (origin : BasisState) (ctx : FrontierReplay1591.Context origin)
    (ha : regValue (skywalkSharedField base).a origin = 0)
    (enabled : origin (base 2400) = true) (Y : Fp) (state : State)
    (input : Rolling1588Frame.EncodedCanonicalFrame false origin Y 0 state)
    (fresh old : List Bool) :
    run (exitHeadShape StairConcrete.bestLoans) fresh state =
      run Rolling1588.exitHead old state := by
  have centerAt (b : List Bool) :=
    R2SqEp760.center760_frame origin ctx ha Y state b input
  have headEq : ∀ a b,
      run (StairConcrete.bestLoans.center ++ HalfFieldOB5.copyN) a state =
        run (R2SqEp760.center760 ++ HalfFieldOB5.copyN) b state := by
    intro a b
    apply head_replace _ _ _ state
    · intro a b
      exact StairBoundaryLoan.center760Loan_run_eq origin ctx ha Y state a b input
    · intro b a c
      have v := (centerAt b).2
      exact run_eq_of_phase _ _ a c
        (Rolling1588HalfFieldOB5.copy_fill ctx.hn origin _ _ a v).1
        (Rolling1588HalfFieldOB5.copy_fill ctx.hn origin _ _ c v).1
  have wAll : ∀ b, Rolling1588Frame.EncodedFieldFrame false origin (Y / 2)
      (Y / 2) (run (R2SqEp760.center760 ++ HalfFieldOB5.copyN) b state) := by
    intro b
    rw [run_append]
    exact (Rolling1588HalfFieldOB5.copy_fill ctx.hn origin _ _ _ (centerAt _).2).2
  show run (StairConcrete.bestLoans.center ++ HalfFieldOB5.copyN ++
      renameProgram (OB5.sig 511) (StairConcrete.bestLoans.endPacket false 68 ++
        slices StairConcrete.bestLoans false exitSliceList)) fresh state =
    run (R2SqEp760.center760 ++ HalfFieldOB5.copyN ++
      renameProgram (OB5.sig 511) (R2SqEp760.endPacket760 false ++
        Rolling1588.groups false 1 101)) old state
  apply both_replace _ _ _ _ state headEq
  intro b a c
  have w := wAll b
  rw [StairRename.rename_run_conjugate (OB5.sig 511)
      (OB5.sig_injective 511 (by omega)) (OB5.sig_invol 511 (by omega)),
    StairRename.rename_run_conjugate (OB5.sig 511)
      (OB5.sig_injective 511 (by omega)) (OB5.sig_invol 511 (by omega)),
    exitLogical_run_eq half endpoint origin ctx enabled (Y / 2) (Y / 2) rfl _ w
      a c]

/-! ## Payload freeness of the loaned head -/

theorem backward_slices_payload_free (half : HalfReplayHypothesis) :
    ∀ (L : List (Nat × Nat × Nat)) (c low : Nat), BackwardChain c low L →
      ∀ (i : Fin 8),
        Prefix1590.payload0 i ∉ wires (slices StairConcrete.bestLoans false L)
  | [], _, _, _, _ => by simp [slices, wires]
  | (d, j, n) :: rest, c, low, chain, i => by
      obtain ⟨_, hd, first, bound, hr⟩ := chain
      have head := loanGroups_payload_free half false d hd j n first bound i
      have tail := backward_slices_payload_free half rest j low hr i
      simp only [slices, wires_append, Finset.mem_union, not_or]
      exact ⟨head, tail⟩

theorem exitShape_payload_free_of (C C' D E E' A A' : Program) (i : Fin 8)
    (recordFree : Prefix1590.payload0 i ∉
      wires (C ++ D ++ renameProgram (OB5.sig 511) (E ++ A)))
    (centerSub : wires C' ⊆ wires C)
    (endSub : wires E' ⊆ wires E)
    (sliceFree : Prefix1590.payload0 i ∉ wires A') :
    Prefix1590.payload0 i ∉
      wires (C' ++ D ++ renameProgram (OB5.sig 511) (E' ++ A')) := by
  have split (P Q : Program) : renameProgram (OB5.sig 511) (P ++ Q) =
      renameProgram (OB5.sig 511) P ++ renameProgram (OB5.sig 511) Q := by
    simp [renameProgram]
  have placedA := fixed_rename_free _ (OB5.sig_injective 511 (by decide)) _ _
    (Prefix1590.firstSig_history (NewHistory5.payloadPort i)) sliceFree
  have placedE : wires (renameProgram (OB5.sig 511) E') ⊆
      wires (renameProgram (OB5.sig 511) E) := rename_sub _ _ _ endSub
  rw [split] at recordFree ⊢
  simp only [wires_append, Finset.mem_union, not_or] at recordFree ⊢
  exact ⟨⟨fun h => recordFree.1.1 (centerSub h), recordFree.1.2⟩,
    fun h => recordFree.2.1 (placedE h), placedA⟩

theorem exitHeadShape_payload_free (half : HalfReplayHypothesis) (i : Fin 8) :
    Prefix1590.payload0 i ∉ wires (exitHeadShape StairConcrete.bestLoans) := by
  have recordFree := Rolling1588.exitHead_payload_free i
  rw [← exitHeadShape_record] at recordFree
  exact exitShape_payload_free_of _ _ _ _ _ _ _ i recordFree
    StairLoanConverterSupport.bestCenter_sub bestExitEndpoint_sub
    (backward_slices_payload_free half exitSliceList 102 1 exitSliceList_chain i)

/-! ## Level 2: the multiplication field `Rolling1588.exitField` -/

def exitFieldShape (loans : StairSchedule.StairLoans) : Program :=
  FourScratchWindow.clearProgram ++
    renameProgram Prefix1590.borrow (exitHeadShape loans) ++
    FourScratchWindow.unprefix ++ Rolling1588.placedFirstPacket false

theorem exitFieldShape_record :
    exitFieldShape StairSchedule.recordLoans = Rolling1588.exitField := by
  unfold exitFieldShape
  rw [exitHeadShape_record]
  rfl

theorem exitField_run_eq (half : HalfReplayHypothesis)
    (endpoint : StairEndpointLoan44.MultiplicationRunSpec44)
    (origin : BasisState) (ctx : FrontierReplay1591.Context origin)
    (ha : regValue (skywalkSharedField base).a origin = 0)
    (x : Nat) (hx0 : 0 < x) (hx : x < p)
    (trace : skywalkTapeControls origin (skywalkSharedTape base) =
      SkywalkTrace.trace 512 (SkywalkRails.encode false false (x : Int)
        (p : Int)))
    (enabled : origin (base 2400) = true) (Y : Fp) (state : State)
    (input : Rolling1588Frame.EncodedCanonicalFrame false origin Y 0 state)
    (fresh old : List Bool) :
    run (exitFieldShape StairConcrete.bestLoans) fresh state =
      run Rolling1588.exitField old state := by
  have shapeB : exitFieldShape StairConcrete.bestLoans =
      (FourScratchWindow.clearProgram ++
        (renameProgram Prefix1590.borrow
            (exitHeadShape StairConcrete.bestLoans) ++
          FourScratchWindow.unprefix)) ++ Rolling1588.placedFirstPacket false := by
    simp only [exitFieldShape, List.append_assoc]
  have shapeR : Rolling1588.exitField =
      (FourScratchWindow.clearProgram ++
        (renameProgram Prefix1590.borrow Rolling1588.exitHead ++
          FourScratchWindow.unprefix)) ++ Rolling1588.placedFirstPacket false := by
    simp only [Rolling1588.exitField, List.append_assoc]
  rw [shapeB, shapeR]
  have before := Rolling1588.canonical_prefix_codes origin ctx Y 0 state input x
    hx0 hx trace
  have headAt (r : List Bool) :=
    Rolling1588.exitHead_frame origin ctx ha enabled Y state r input
  have windowR (r : List Bool) :
      run (FourScratchWindow.clearProgram ++
          (renameProgram Prefix1590.borrow Rolling1588.exitHead ++
            FourScratchWindow.unprefix)) r state =
        run Rolling1588.exitHead (r.drop 6) state := by
    have after := Rolling1588.field_prefix_codes origin ctx _ _ _
      (headAt (r.drop 6)).2 x hx0 hx trace
    exact FourScratchWindow.window_run_eq Rolling1588.exitHead _ rfl
      Rolling1588.exitHead_payload_free state r
      (FourScratchWindow.canonical_clean origin ctx ha Y state input before.1
        before.2.1)
      (FourScratchWindow.field_clean origin ctx _ _ _ (headAt (r.drop 6)).2
        after.1 after.2.1)
      (Rolling1588.canonical_768_zero origin ctx Y 0 state input)
      (Rolling1588.field_768_zero origin ctx _ _ _ (headAt (r.drop 6)).2)
      before.2.2
  apply head_replace _ _ _ state
  · intro a b
    have headEq := exitHead_run_eq half endpoint origin ctx ha enabled Y state
      input (a.drop 6) (b.drop 6)
    have after := Rolling1588.field_prefix_codes origin ctx _ _ _
      (headAt (b.drop 6)).2 x hx0 hx trace
    have windowB := FourScratchWindow.window_run_eq
      (exitHeadShape StairConcrete.bestLoans) _ rfl
      (exitHeadShape_payload_free half) state a
      (FourScratchWindow.canonical_clean origin ctx ha Y state input before.1
        before.2.1)
      (by rw [headEq]; exact FourScratchWindow.field_clean origin ctx _ _ _ (headAt (b.drop 6)).2 after.1 after.2.1)
      (Rolling1588.canonical_768_zero origin ctx Y 0 state input)
      (by rw [headEq]; exact Rolling1588.field_768_zero origin ctx _ _ _ (headAt (b.drop 6)).2)
      before.2.2
    rw [windowB, windowR b]
    exact headEq
  · intro b a c
    rw [windowR b]
    have head := headAt (b.drop 6)
    have zero : (Replay5.firstPayload false origin
        ((Rolling1588.exitHeadPayload origin Y).1,
          (Rolling1588.exitHeadPayload origin Y).2)).2 = 0 := by
      simpa only [Prod.mk.eta] using
        Rolling1588.exitHead_first_zero origin x Y hx0 hx trace
    have firstAt (r : List Bool) :=
      Rolling1588.placedFirstPacket_frame false true origin ctx enabled x hx
        trace _ _ ⟨fun _ => zero, fun bad => absurd bad (by decide)⟩ _ r head.2
    exact run_eq_of_phase _ _ a c (firstAt a).1 (firstAt c).1

/-! ## The loaned multiplication field inside `ControlLoan1589.exitField` -/

theorem loanSlicesBack_old_support (half : HalfReplayHypothesis) :
    ∀ (L : List (Nat × Nat × Nat)) (low k : Nat),
      BackwardChain (low + k) low L →
      wires (slices StairConcrete.bestLoans false L) ⊆
        wires (ControlLoan1589.groups false low k)
  | [], low, k, chain => by
      simp only [BackwardChain] at chain
      have hk : k = 0 := by omega
      subst hk
      simp [slices, ControlLoan1589.groups, PacketSequence.program, wires]
  | (d, j, n) :: rest, low, k, chain => by
      obtain ⟨hc, hd, _, bound, hr⟩ := chain
      have hlow := backward_chain_low rest j low hr
      obtain ⟨k', hk'⟩ : ∃ k', j = low + k' := ⟨j - low, by omega⟩
      subst hk'
      have hk : k = k' + n := by omega
      subst hk
      have head := loanGroups_old_support half false d hd (low + k') n bound
      have tail := loanSlicesBack_old_support half rest low k' hr
      have split : ControlLoan1589.groups false low (k' + n) =
          ControlLoan1589.groups false (low + k') n ++
            ControlLoan1589.groups false low k' := by
        simp only [ControlLoan1589.groups]
        exact program_false_add _ k' n low
      simp only [slices, split, wires_append, Finset.union_subset_iff]
      exact ⟨head.trans Finset.subset_union_left,
        tail.trans Finset.subset_union_right⟩

theorem exitSlices_old_support (half : HalfReplayHypothesis) :
    wires (slices StairConcrete.bestLoans false exitSliceList) ⊆
      wires (ControlLoan1589.groups false 1 101) :=
  loanSlicesBack_old_support half exitSliceList 1 101 exitSliceList_chain

theorem exit_field_shape_union (Cl U Pf Cc Cc' Cp E E' A A' : Program)
    (centerSub : wires Cc' ⊆ wires Cc)
    (endSub : wires E' ⊆ wires E) :
    wires (Cl ++ renameProgram Prefix1590.borrow
        (Cc' ++ Cp ++ renameProgram (OB5.sig 511) (E' ++ A')) ++ U ++ Pf) ⊆
      wires (Cl ++ renameProgram Prefix1590.borrow
        (Cc ++ Cp ++ renameProgram (OB5.sig 511) (E ++ A)) ++ U ++ Pf) ∪
        wires (renameProgram Prefix1590.borrow
          (renameProgram (OB5.sig 511) A')) := by
  have hE : ((wires E').image (OB5.sig 511)).image Prefix1590.borrow ⊆
      ((wires E).image (OB5.sig 511)).image Prefix1590.borrow :=
    Finset.image_subset_image (Finset.image_subset_image endSub)
  have hC : (wires Cc').image Prefix1590.borrow ⊆
      (wires Cc).image Prefix1590.borrow :=
    Finset.image_subset_image centerSub
  simp only [wires_append, renameProgram_support, Finset.image_union]
  intro q used
  have hE' := fun h => hE (a := q) h
  have hC' := fun h => hC (a := q) h
  simp only [Finset.mem_union] at used ⊢
  tauto

theorem old_exit_field_groups (Pp Up Pf Cc Cp G E : Program) :
    wires (renameProgram Prefix1590.borrow (renameProgram (OB5.sig 511) G)) ⊆
      wires (Pp ++ (renameProgram Prefix1590.borrow
        (Cc ++ (Cp ++ renameProgram (OB5.sig 511) (E ++ G))) ++ (Up ++ Pf))) := by
  simp only [renameProgram, List.map_append, wires_append]
  intro q used
  simp only [Finset.mem_union] at used ⊢
  tauto

theorem exitFieldShape_old_support (half : HalfReplayHypothesis) :
    wires (exitFieldShape StairConcrete.bestLoans) ⊆
      wires ControlLoan1589.exitField := by
  have union := exit_field_shape_union FourScratchWindow.clearProgram
    FourScratchWindow.unprefix (Rolling1588.placedFirstPacket false)
    R2SqEp760.center760 StairConcrete.bestLoans.center HalfFieldOB5.copyN
    (StairSchedule.recordLoans.endPacket false 68)
    (StairConcrete.bestLoans.endPacket false 68)
    (slices StairSchedule.recordLoans false exitSliceList)
    (slices StairConcrete.bestLoans false exitSliceList)
    StairLoanConverterSupport.center760Loan_sub bestExitEndpoint_sub
  have shapeR : Rolling1588.exitField =
      FourScratchWindow.clearProgram ++ renameProgram Prefix1590.borrow
        (R2SqEp760.center760 ++ HalfFieldOB5.copyN ++
          renameProgram (OB5.sig 511)
            (StairSchedule.recordLoans.endPacket false 68 ++
              slices StairSchedule.recordLoans false exitSliceList)) ++
        FourScratchWindow.unprefix ++ Rolling1588.placedFirstPacket false := by
    rw [← exitFieldShape_record]
    rfl
  have shapeB : exitFieldShape StairConcrete.bestLoans =
      FourScratchWindow.clearProgram ++ renameProgram Prefix1590.borrow
        (StairConcrete.bestLoans.center ++ HalfFieldOB5.copyN ++
          renameProgram (OB5.sig 511)
            (StairConcrete.bestLoans.endPacket false 68 ++
              slices StairConcrete.bestLoans false exitSliceList)) ++
        FourScratchWindow.unprefix ++ Rolling1588.placedFirstPacket false := rfl
  rw [← shapeB, ← shapeR] at union
  have placed : wires (renameProgram Prefix1590.borrow
      (renameProgram (OB5.sig 511)
        (slices StairConcrete.bestLoans false exitSliceList))) ⊆
      wires ControlLoan1589.exitField :=
    (rename_sub _ _ _ (rename_sub _ _ _ (exitSlices_old_support half))).trans
      (old_exit_field_groups Prefix1590.prefixProgram Prefix1590.unprefix
        (ControlLoan1589.placedFirstPacket false) ControlLoan1589.center
        HalfFieldOB5.copyN (ControlLoan1589.groups false 1 101)
        (FrontierSW1591.endPacketS false))
  intro q used
  rcases Finset.mem_union.mp (union used) with old | fresh
  · exact Rolling1588.exitField_old_support old
  · exact placed fresh

/-! ## The loaned hosted multiplication field and its single-wire facts -/

def exitFieldHostedShape (loans : StairSchedule.StairLoans) : Program :=
  ParityField1591.program FrontierEntry1591Field.controls
    FrontierEntry1591Field.work FrontierEntry1591Field.host
    (FrontierEntry1591Field.hosted (exitFieldShape loans))

theorem exitFieldHostedShape_record :
    exitFieldHostedShape StairSchedule.recordLoans =
      Rolling1588.exitFieldHosted := by
  unfold exitFieldHostedShape
  rw [exitFieldShape_record]
  rfl

theorem exitFieldHostedShape_old_support (half : HalfReplayHypothesis) :
    wires (exitFieldHostedShape StairConcrete.bestLoans) ⊆
      wires ControlLoan1589.exitFieldHosted :=
  parity_sub _ _ (hosted_sub _ _ (exitFieldShape_old_support half))

theorem exitFieldShape_hosts_free (half : HalfReplayHypothesis) :
    base 511 ∉ wires (exitFieldShape StairConcrete.bestLoans) ∧
      base 1542 ∉ wires (exitFieldShape StairConcrete.bestLoans) := by
  have sub := (exitFieldShape_old_support half).trans
    ControlLoan1589.exitField_support
  exact ⟨raw_free_extra _ _ sub _ (by decide)
      (fun used => FrontierEntry1591Field.exitField_host_free.1
        (Prefix1590.exitField_subset used)),
    raw_free_extra _ _ sub _ (by decide)
      (fun used => FrontierEntry1591Field.exitField_host_free.2
        (Prefix1590.exitField_subset used))⟩

theorem exitHostedShape_avoids_host (half : HalfReplayHypothesis) :
    FrontierEntry1591Field.host ∉ wires (FrontierEntry1591Field.hosted
      (exitFieldShape StairConcrete.bestLoans)) := by
  intro used
  have sub := (hosted_sub _ _ (exitFieldShape_old_support half)).trans
    ControlLoan1589.exitHosted_support
  exact FrontierEntry1591Field.exitHosted_avoids_host
    (Prefix1590.exitHosted_subset (sub used))

theorem exitHostedShape_control_free (half : HalfReplayHypothesis) :
    base 2400 ∉ wires (exitFieldHostedShape StairConcrete.bestLoans) := by
  intro used
  exact Prefix1590.exit_control_away
    (ControlLoan1589.exitFieldHosted_support
      (exitFieldHostedShape_old_support half used))

theorem exitHostedShape_free (half : HalfReplayHypothesis) (i : Nat)
    (hi : i ∈ FrontierEntry1591Callers.logicalOmissions) :
    base i ∉ wires (exitFieldHostedShape StairConcrete.bestLoans) :=
  fun used => ControlLoan1589.exitFieldHosted_free i hi
    (exitFieldHostedShape_old_support half used)

theorem exitHostedShape_work_free (half : HalfReplayHypothesis) :
    ∀ q ∈ FrontierEntry1591Native.workSites,
      q ∉ wires (exitFieldHostedShape StairConcrete.bestLoans) := by
  intro q member
  simp only [FrontierEntry1591Native.workSites, List.mem_toFinset,
    List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  all_goals exact exitHostedShape_free half _ (by simp [FrontierEntry1591Callers.logicalOmissions])

end ECDSAAdd.Entrant.StairLoanRecordExit

end
end Merge_StairLoanRecordExit_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairRestSupportBase_at_StairSideA` -/
section Merge_StairRestSupportBase_at_StairSideA

/-!
# Support of the hosted rests, part 1: the label domain and its maps

`InDom q` says that `q` is one of the 2,326 raw labels on which the record
placement `wireFn2` is injective (`StairPlacedDomain.placedDomain`).  Every
rename that occurs inside the hosted rests maps this domain into itself, so
support is propagated compositionally; raw pieces are checked once.
-/

section

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.StairRestSupport

open ECDSAAdd Arithmetic RecordedQuantum Challenge
open MappedCompressed Secp256k1 BalancedField






theorem indom_base (i : Nat) (h : i < 2314) : InDom (base i) := by
  simp only [InDom, InDomN, MappedCompressed.base]
  omega

theorem placed_of_indom {q : Wire} (h : InDom q) :
    q ∈ StairPlacedDomain.placedDomain := by
  show q ∈ (MappedCompressed.pointIndexSites.map base).toFinset
  apply List.mem_toFinset.mpr
  apply List.mem_map.mpr
  refine ⟨q - 16, ?_, ?_⟩
  · simp only [MappedCompressed.pointIndexSites, List.mem_append, List.mem_range'_1]
    simp only [InDom, InDomN] at h
    omega
  · have key : ∀ n : Nat, InDomN n → n - 16 + 16 = n := by
      intro n hn
      unfold InDomN at hn
      omega
    exact key q h

theorem placed_of_good {P : Program} (h : Good P) :
    wires P ⊆ StairPlacedDomain.placedDomain :=
  fun q hq => placed_of_indom (h q hq)

theorem good_append {P Q : Program} : Good (P ++ Q) ↔ Good P ∧ Good Q := by
  simp only [Good, wires_append, Finset.mem_union]
  constructor
  · intro h
    exact ⟨fun q hq => h q (Or.inl hq), fun q hq => h q (Or.inr hq)⟩
  · rintro ⟨h1, h2⟩ q (hq | hq)
    · exact h1 q hq
    · exact h2 q hq

theorem good_nil : Good ([] : Program) := by
  intro q hq
  simp [wires] at hq

theorem good_rename (f : Wire → Wire) (hf : ∀ q, InDom q → InDom (f q))
    {P : Program} (hP : Good P) : Good (renameProgram f P) := by
  intro q hq
  rw [renameProgram_support] at hq
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hq
  exact hf a (hP a ha)

theorem good_unrename (f : Wire → Wire) (hf : ∀ q, InDom (f q) → InDom q)
    {P : Program} (h : Good (renameProgram f P)) : Good P := by
  intro q hq
  apply hf
  apply h
  rw [renameProgram_support]
  exact Finset.mem_image.mpr ⟨q, hq, rfl⟩

theorem good_of_logical {P : Program} (h : wires P ⊆ OB5Support.logicalSites) :
    Good P := by
  intro q hq
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (h hq))
  simp only [OB5Support.logicalIndices, List.mem_append, List.mem_range'_1,
    List.mem_cons, List.not_mem_nil, or_false] at hi
  simp only [InDom, InDomN, MappedCompressed.base]
  omega

theorem good_of_subset {P Q : Program} (h : wires P ⊆ wires Q) (hQ : Good Q) :
    Good P :=
  fun q hq => hQ q (h hq)


/-! ## Domain-preserving maps -/

theorem indom_swap (a b : Wire) (ha : InDom a) (hb : InDom b) :
    ∀ q, InDom q → InDom (Equiv.swap a b q) := by
  intro q hq
  rw [Equiv.swap_apply_def]
  split_ifs
  · exact hb
  · exact ha
  · exact hq

theorem indom_swap_inv (a b : Wire) (ha : InDom a) (hb : InDom b) :
    ∀ q, InDom (Equiv.swap a b q) → InDom q := by
  intro q hq
  have h := indom_swap a b ha hb _ hq
  rwa [Equiv.swap_apply_self] at h

theorem good_swap (a b : Wire) (ha : InDom a) (hb : InDom b) {P : Program}
    (hP : Good P) : Good (renameProgram (Equiv.swap a b) P) :=
  good_rename _ (indom_swap a b ha hb) hP


theorem indom_phaseHost : ∀ q, InDom q → InDom (Rolling1588Lifetime.phaseHost q) := by
  intro q hq
  simp only [Rolling1588Lifetime.phaseHost, Equiv.trans_apply]
  exact indom_swap (base 1542) (base 720) (by decide) (by decide) _
    (indom_swap (base 1541) (base 722) (by decide) (by decide) _
      (indom_swap (base 1026) (base 721) (by decide) (by decide) q hq))

theorem indom_phaseHost_inv : ∀ q, InDom (Rolling1588Lifetime.phaseHost q) → InDom q := by
  intro q hq
  simp only [Rolling1588Lifetime.phaseHost, Equiv.trans_apply] at hq
  exact indom_swap_inv (base 1026) (base 721) (by decide) (by decide) q
    (indom_swap_inv (base 1541) (base 722) (by decide) (by decide) _
      (indom_swap_inv (base 1542) (base 720) (by decide) (by decide) _ hq))

theorem indom_borrow : ∀ q, InDom q → InDom (Prefix1590.borrow q) := by
  intro q hq
  exact indom_swap (base 768) (base 0) (by decide) (by decide) q hq

theorem indom_borrow_inv : ∀ q, InDom (Prefix1590.borrow q) → InDom q := by
  intro q hq
  exact indom_swap_inv (base 768) (base 0) (by decide) (by decide) q hq

theorem indom_hostSwap : ∀ q, InDom q → InDom (HostOB5.hostSwap q) := by
  intro q hq
  unfold HostOB5.hostSwap
  split_ifs
  all_goals first | exact hq | decide

theorem indom_hostSwap_inv : ∀ q, InDom (HostOB5.hostSwap q) → InDom q := by
  intro q hq
  have h := indom_hostSwap _ hq
  rwa [HostOB5.hostSwap_invol] at h

theorem indom_parity : ∀ q, InDom q →
    InDom (Equiv.swap FrontierEntry1591Field.work FrontierEntry1591Field.host q) :=
  indom_swap FrontierEntry1591Field.work FrontierEntry1591Field.host
    (by decide) (by decide)

theorem indom_parity_inv : ∀ q,
    InDom (Equiv.swap FrontierEntry1591Field.work FrontierEntry1591Field.host q) →
      InDom q :=
  indom_swap_inv FrontierEntry1591Field.work FrontierEntry1591Field.host
    (by decide) (by decide)

theorem good_fieldRename {P : Program} (hP : Good P) :
    Good (StairSchedule.fieldRename P) :=
  good_rename _ indom_parity (good_rename _ indom_hostSwap hP)


private theorem sigN (i n : Nat) (hi : i ≤ 1000) (hn : InDomN n) :
    InDomN (if (1301 ≤ n ∧ n ≤ 1044 + i) ∨ (2069 ≤ n + i ∧ n ≤ 1812)
      then 3113 - n else n) := by
  unfold InDomN at hn ⊢
  split_ifs <;> omega

private theorem sigN_inv (i n : Nat) (hi : i ≤ 1000)
    (hn : InDomN (if (1301 ≤ n ∧ n ≤ 1044 + i) ∨ (2069 ≤ n + i ∧ n ≤ 1812)
      then 3113 - n else n)) : InDomN n := by
  unfold InDomN at hn ⊢
  split_ifs at hn <;> omega

theorem indom_sig (i : Nat) (hi : i ≤ 1000) : ∀ q, InDom q → InDom (OB5.sig i q) :=
  fun q hq => sigN i q hi hq

theorem indom_sig_inv (i : Nat) (hi : i ≤ 1000) : ∀ q, InDom (OB5.sig i q) → InDom q :=
  fun q hq => sigN_inv i q hi hq

private theorem swap_low (a b : Nat) (ha : a < 2314) (hb : b < 2314) (x : Nat) :
    (x < 2314 → Equiv.swap a b x < 2314) ∧ (2314 ≤ x → Equiv.swap a b x = x) := by
  rw [Equiv.swap_apply_def]
  constructor
  · intro hx
    split_ifs <;> omega
  · intro hx
    split_ifs <;> omega

private theorem pi0_low (x : Nat) :
    (x < 2314 → Placement5.pi0 x < 2314) ∧ (2314 ≤ x → Placement5.pi0 x = x) := by
  by_cases hz : Placement5.zeroRegion x
  · rcases hz with hw | hh
    · have hk : x - 515 < 204 := by unfold Placement5.workRegion at hw; omega
      have hx : x = Placement5.W (x - 515) := by
        unfold Placement5.workRegion at hw; unfold Placement5.W; omega
      have hb := Placement5.H_bound (x - 515) hk
      have hwx : x ≤ 718 := by unfold Placement5.workRegion at hw; omega
      constructor
      · intro _
        rw [hx, Placement5.pi0_W _ hk]
        omega
      · intro h2
        omega
    · have hrec := Placement5.hole_recover x hh
      have hb := Placement5.W_bound _ hrec.1
      have hx1 : x ≤ 1537 := by unfold Placement5.holeRegion at hh; omega
      constructor
      · intro _
        rw [← hrec.2, Placement5.pi0_H _ hrec.1]
        omega
      · intro h2
        omega
  · have e := Placement5.pi0_outside x hz
    rw [e]
    exact ⟨id, fun _ => rfl⟩

theorem pi_low (j : Nat) (hj : j < 102) (x : Nat) :
    (x < 2314 → Placement5.pi j x < 2314) ∧
      (2314 ≤ x → Placement5.pi j x = x) := by
  have w0 : Placement5.W (2 * j) < 2314 := by unfold Placement5.W; omega
  have w1 : Placement5.W (2 * j + 1) < 2314 := by unfold Placement5.W; omega
  have h0 : Placement5.H (2 * j) < 2314 := by unfold Placement5.H; omega
  have h1 : Placement5.H (2 * j + 1) < 2314 := by unfold Placement5.H; omega
  have h2 : Placement5.H 202 < 2314 := by unfold Placement5.H; omega
  have h3 : Placement5.H 203 < 2314 := by unfold Placement5.H; omega
  simp only [Placement5.pi, Equiv.trans_apply]
  have s1 := swap_low _ _ w0 h0 x
  have s2 := swap_low _ _ w1 h1 (Equiv.swap (Placement5.W (2 * j)) (Placement5.H (2 * j)) x)
  have s3 := swap_low _ _ h0 h2
    (Equiv.swap (Placement5.W (2 * j + 1)) (Placement5.H (2 * j + 1))
      (Equiv.swap (Placement5.W (2 * j)) (Placement5.H (2 * j)) x))
  have s4 := swap_low _ _ h1 h3
    (Equiv.swap (Placement5.H (2 * j)) (Placement5.H 202)
      (Equiv.swap (Placement5.W (2 * j + 1)) (Placement5.H (2 * j + 1))
        (Equiv.swap (Placement5.W (2 * j)) (Placement5.H (2 * j)) x)))
  have s5 := pi0_low
    (Equiv.swap (Placement5.H (2 * j + 1)) (Placement5.H 203)
      (Equiv.swap (Placement5.H (2 * j)) (Placement5.H 202)
        (Equiv.swap (Placement5.W (2 * j + 1)) (Placement5.H (2 * j + 1))
          (Equiv.swap (Placement5.W (2 * j)) (Placement5.H (2 * j)) x))))
  constructor
  · intro hx
    exact s5.1 (s4.1 (s3.1 (s2.1 (s1.1 hx))))
  · intro hx
    rw [(swap_low _ _ w0 h0 x).2 hx, (swap_low _ _ w1 h1 x).2 hx,
      (swap_low _ _ h0 h2 x).2 hx, (swap_low _ _ h1 h3 x).2 hx]
    exact (pi0_low x).2 hx

private theorem shifted_low (e : Equiv.Perm Nat)
    (he : ∀ x, (x < 2314 → e x < 2314) ∧ (2314 ≤ x → e x = x)) :
    ∀ q, InDom q → InDom (shifted e q) := by
  intro q hq
  show InDom (shiftedFn e q)
  unfold shiftedFn
  simp only [InDom, InDomN] at hq ⊢
  have h := he (q - 16)
  split_ifs with hs
  · omega
  · rcases hq with hq | hq
    · have := h.1 (by omega)
      omega
    · have := h.2 (by omega)
      omega

private theorem shifted_low_inv (e : Equiv.Perm Nat)
    (he : ∀ x, (x < 2314 → e x < 2314) ∧ (2314 ≤ x → e x = x)) :
    ∀ q, InDom (shifted e q) → InDom q := by
  intro q hq
  change InDom (shiftedFn e q) at hq
  unfold shiftedFn at hq
  simp only [InDom, InDomN] at hq ⊢
  have h := he (q - 16)
  split_ifs at hq with hs
  · omega
  · by_cases big : 2314 ≤ q - 16
    · have := h.2 big
      omega
    · omega

theorem indom_shifted_pi (j : Nat) (hj : j < 102) :
    ∀ q, InDom q → InDom (shifted (Placement5.pi j) q) :=
  shifted_low _ (pi_low j hj)

theorem indom_shifted_pi_inv (j : Nat) (hj : j < 102) :
    ∀ q, InDom (shifted (Placement5.pi j) q) → InDom q :=
  shifted_low_inv _ (pi_low j hj)




theorem good_rebindMany (roles : List Wire) :
    ∀ (hosts : List Wire) (P : Program), (∀ r ∈ roles, InDom r) →
      (∀ h ∈ hosts, InDom h) → Good P → Good (StairLoan.rebindMany roles hosts P) := by
  induction roles with
  | nil =>
    intro hosts P _ _ hP
    cases hosts <;> exact hP
  | cons r rs ih =>
    intro hosts P hr hh hP
    cases hosts with
    | nil => exact hP
    | cons h hs =>
      exact good_swap r h (hr r (by simp)) (hh h (by simp))
        (ih hs P (fun x hx => hr x (by simp [hx])) (fun x hx => hh x (by simp [hx])) hP)





/-! ## Moved first-tick map -/







/-- History-letter labels of the packet coded at tick `i`. -/
theorem history_indom (w : Nat → Wire) (start : Nat)
    (hw : ∀ x, (x ≤ 513 ∨ (1028 ≤ x ∧ x < 1540)) → InDom (w x))
    (hs : start + 5 ≤ 512) (p : Program)
    (hp : p = History5.encode w start ∨ p = History5.decode w start) : Good p := by
  intro q hq
  obtain ⟨j, rfl⟩ := History5.history_gate_mem w start p hp q hq
  have hj := j.isLt
  apply hw
  unfold History5.historyId
  split_ifs <;> omega

theorem good_packFirst (w : Nat → Wire) (i : Nat) (h5 : 5 < i) (hi : i < 512)
    (hw : ∀ x, (x ≤ 513 ∨ (1028 ≤ x ∧ x < 1540)) → InDom (w x)) :
    Good (Rolling1588.Integer.packFirst w true i) := by
  have hne : i ≠ 5 := by omega
  intro q hq
  simp only [Rolling1588.Integer.packFirst, if_neg hne] at hq
  rw [Rolling1588.Integer.pack_support_eq] at hq
  unfold History5.packAfter at hq
  split_ifs at hq with due
  · exact history_indom w (i - 5) hw (by omega) _ (Or.inl rfl) q hq
  · simp [wires] at hq

theorem good_unpackFirst (w : Nat → Wire) (i : Nat) (h5 : 5 < i) (hi : i < 512)
    (hw : ∀ x, (x ≤ 513 ∨ (1028 ≤ x ∧ x < 1540)) → InDom (w x)) :
    Good (Rolling1588.Integer.unpackFirst w true i) := by
  have hne : i ≠ 5 := by omega
  intro q hq
  simp only [Rolling1588.Integer.unpackFirst, if_neg hne] at hq
  rw [Rolling1588.Integer.decodeBefore_support_eq] at hq
  unfold History5.decodeBefore at hq
  split_ifs at hq with due
  · exact history_indom w (i - 5) hw (by omega) _ (Or.inr rfl) q hq
  · simp [wires] at hq


theorem base_history_indom :
    ∀ x, (x ≤ 513 ∨ (1028 ≤ x ∧ x < 1540)) → InDom (base x) := by
  intro x hx
  exact indom_base x (by omega)



/-! ## Extraction from record walks and packet sequences -/


theorem reverse_append (isA : Bool) (n : Nat) :
    ∀ i m, Rolling1588.reverse isA i (n + m) =
      Rolling1588.reverse isA (i + n) m ++ Rolling1588.reverse isA i n := by
  induction n with
  | zero =>
    intro i m
    simp [Rolling1588.reverse]
  | succ n ih =>
    intro i m
    rw [show n + 1 + m = (n + m) + 1 by omega]
    simp only [Rolling1588.reverse, ih (i + 1) m, List.append_assoc]
    all_goals rw [show i + 1 + n = i + (n + 1) by omega]

theorem good_program_parts (fw : Bool) (p : Nat → Program) (n : Nat) :
    ∀ j, Good (PacketSequence.program fw p j n) →
      ∀ i, j ≤ i → i < j + n → Good (p i) := by
  induction n with
  | zero =>
    intro j _ i h1 h2
    omega
  | succ n ih =>
    intro j h i h1 h2
    have e : PacketSequence.program fw p j (n + 1) =
        if fw then p j ++ PacketSequence.program fw p (j + 1) n
        else PacketSequence.program fw p (j + 1) n ++ p j := rfl
    rw [e] at h
    have hh : Good (p j) ∧ Good (PacketSequence.program fw p (j + 1) n) := by
      cases fw
      · simp only [Bool.false_eq_true, if_false, good_append] at h
        exact ⟨h.2, h.1⟩
      · simp only [if_true, good_append] at h
        exact h
    by_cases hij : i = j
    · subst hij
      exact hh.1
    · exact ih (j + 1) hh.2 i (by omega) (by omega)

theorem good_program_of_parts (fw : Bool) (p : Nat → Program) (n : Nat) :
    ∀ j, (∀ i, j ≤ i → i < j + n → Good (p i)) →
      Good (PacketSequence.program fw p j n) := by
  induction n with
  | zero =>
    intro j _
    exact good_nil
  | succ n ih =>
    intro j h
    have e : PacketSequence.program fw p j (n + 1) =
        if fw then p j ++ PacketSequence.program fw p (j + 1) n
        else PacketSequence.program fw p (j + 1) n ++ p j := rfl
    rw [e]
    have a := h j (by omega) (by omega)
    have b := ih (j + 1) (fun i h1 h2 => h i (by omega) (by omega))
    cases fw
    · simp only [Bool.false_eq_true, if_false, good_append]
      exact ⟨b, a⟩
    · simp only [if_true, good_append]
      exact ⟨a, b⟩

end ECDSAAdd.Entrant.StairRestSupport

end
end Merge_StairRestSupportBase_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairRestSupportCheck_at_StairSideA` -/
section Merge_StairRestSupportCheck_at_StairSideA

/-!
# Support of the hosted rests: a kernel-checkable domain test

`goodCheck P` tests, instruction by instruction, that every operand of `P`
(including measurement-correction targets) lies in `InDom`.  It is a plain
`List`/`Bool` computation, so `decide +kernel` can evaluate it on a concrete
program without building `Finset`s; `good_of_check` turns a successful check
into `Good P`.
-/

section

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

namespace ECDSAAdd.Entrant.StairRestSupport

open ECDSAAdd Arithmetic RecordedQuantum Challenge
open MappedCompressed

/-- Operands of a correction list, as a list. -/
def corrList : List Correction → List Wire
  | [] => []
  | .Z t :: cs => t :: corrList cs
  | .CZ a b :: cs => a :: b :: corrList cs

/-- Operands of one instruction, as a list. -/
def instrList : Instr → List Wire
  | .X t => [t]
  | .CX c t => [c, t]
  | .CCX a b t => [a, b, t]
  | .measureX t c₀ c₁ => t :: (corrList c₀ ++ corrList c₁)

theorem mem_corrList (q : Wire) :
    ∀ cs : List Correction, q ∈ correctionWires cs → q ∈ corrList cs
  | [], h => by simp [correctionWires] at h
  | .Z t :: cs, h => by
      simp only [correctionWires, Finset.mem_union, Finset.mem_singleton] at h
      simp only [corrList, List.mem_cons]
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (mem_corrList q cs h)
  | .CZ a b :: cs, h => by
      simp only [correctionWires, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton] at h
      simp only [corrList, List.mem_cons]
      rcases h with (h | h) | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (mem_corrList q cs h))

theorem mem_instrList (q : Wire) (i : Instr) (h : q ∈ Instr.wires i) :
    q ∈ instrList i := by
  cases i with
  | X t =>
      simp only [Instr.wires, Finset.mem_singleton] at h
      simp only [instrList, List.mem_singleton]
      exact h
  | CX c t =>
      simp only [Instr.wires, Finset.mem_insert, Finset.mem_singleton] at h
      simp only [instrList, List.mem_cons, List.not_mem_nil, or_false]
      exact h
  | CCX a b t =>
      simp only [Instr.wires, Finset.mem_insert, Finset.mem_singleton] at h
      simp only [instrList, List.mem_cons, List.not_mem_nil, or_false]
      exact h
  | measureX t c₀ c₁ =>
      simp only [Instr.wires, Finset.mem_union, Finset.mem_singleton] at h
      simp only [instrList, List.mem_cons, List.mem_append]
      rcases h with (h | h) | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (mem_corrList q c₀ h))
      · exact Or.inr (Or.inr (mem_corrList q c₁ h))

/-- Kernel-evaluable domain test. -/
def goodCheck (P : Program) : Bool :=
  P.all (fun i => (instrList i).all (fun q => decide (InDom q)))

theorem good_of_check (P : Program) (h : goodCheck P = true) : Good P := by
  induction P with
  | nil => exact good_nil
  | cons i P ih =>
      have hc : (instrList i).all (fun q => decide (InDom q)) = true ∧
          goodCheck P = true := by
        simpa only [goodCheck, List.all_cons, Bool.and_eq_true] using h
      intro q hq
      rw [wires, Finset.mem_union] at hq
      rcases hq with hq | hq
      · exact of_decide_eq_true (List.all_eq_true.mp hc.1 q (mem_instrList q i hq))
      · exact ih hc.2 q hq


end ECDSAAdd.Entrant.StairRestSupport

end
end Merge_StairRestSupportCheck_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairRestSupportRecord_at_StairSideA` -/
section Merge_StairRestSupportRecord_at_StairSideA

/-!
# Support of the hosted rests, part 2: record pieces

Every component that the hosted rests share with the record arithmetic
kernels is extracted, in raw coordinates, from the record's own support
theorems `InverseFiveEntry23.entry_support530` and
`ParityXExitInverse23Kernel.kernelXN_support`.  The extraction follows the
literal append structure of the record definitions and removes the record's
domain-preserving outer renames.
-/

section

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.StairRestSupport

open ECDSAAdd Arithmetic RecordedQuantum Challenge
open MappedCompressed Secp256k1 BalancedField

theorem good_left {P Q : Program} (h : Good (P ++ Q)) : Good P := (good_append.mp h).1
theorem good_right {P Q : Program} (h : Good (P ++ Q)) : Good Q := (good_append.mp h).2

/-! ## Division kernel -/
























theorem rec_hostedX : Good StairSchedule.hostedX := by
  intro q hq
  simp [StairSchedule.hostedX, wires, Instr.wires] at hq
  subst hq
  decide

/-! ## Multiplication kernel -/























/-! ## Record packets -/



end ECDSAAdd.Entrant.StairRestSupport

end
end Merge_StairRestSupportRecord_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairRestSupportLoans_at_StairSideA` -/
section Merge_StairRestSupportLoans_at_StairSideA

/-!
# Support of the hosted rests, part 3b: loaned packets

The codec, moved-walk, loaned-packet, endpoint and host pieces are shown to
use only labels in `InDom`; together with the record pieces this gives
`StairPhysical.HostedRestSupport`, and field 9 follows with field 1 as its
only input.
-/

section

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.StairRestSupport

open ECDSAAdd Arithmetic RecordedQuantum Challenge
open MappedCompressed Secp256k1 BalancedField


/-! ## Loaned packets -/

theorem q6_sites_indom :
    ∀ q ∈ base 2409 :: Q6EndpointCell.ids.map base, InDom q := by
  decide +kernel

theorem good_half (H : StairReplay.Half760LoanHypothesis
      (fun divide d => StairLoan.half760Loan d divide))
    (divide : Bool) (d : Nat) (hd : d ≤ 68) :
    Good (StairLoan.half760Loan d divide) := by
  have sub := (H.support divide d hd).trans Finset.sdiff_subset
  have q6 := Q6EndpointCell.half_support divide base (base 2409)
    ((base 2409 :: Q6EndpointCell.ids.map base).toFinset) (Finset.Subset.refl _)
  exact good_of_list _ (sub.trans q6) q6_sites_indom

theorem good_pair (a b : Wire) (ha : InDom a) (hb : InDom b) (P : Program)
    (hP : ∀ q ∈ wires P, q = a ∨ q = b) : Good P := by
  intro q hq
  rcases hP q hq with rfl | rfl
  · exact ha
  · exact hb

theorem good_loanWindow (g flag c : Wire) (hg : InDom g) (hf : InDom flag)
    (hc : InDom c) {P : Program} (hP : Good P) :
    Good (ControlLoan1589.loanWindow g flag c P) := by
  unfold ControlLoan1589.loanWindow
  refine good_append.mpr ⟨good_append.mpr ⟨?_, good_swap c g hc hg hP⟩, ?_⟩
  · apply good_pair g flag hg hf
    intro q hq
    simp [wires, Instr.wires] at hq
    tauto
  · apply good_pair g flag hg hf
    intro q hq
    simp [wires, Instr.wires, correctionWires] at hq
    tauto

theorem good_halfWindow (H : StairReplay.Half760LoanHypothesis
      (fun divide d => StairLoan.half760Loan d divide))
    (divide : Bool) (d j a h : Nat) (hd : d ≤ 68) (hj : j ≤ 101)
    (ha : a < 5) (hh : h < 5) :
    Good (StairGroups.halfWindow divide d j a h) := by
  unfold StairGroups.halfWindow
  apply good_loanWindow
  · simp only [Rolling1588.g]
    exact indom_base _ (by omega)
  · decide
  · simp only [Rolling1588.packetCarry]
    exact indom_base _ (by omega)
  · apply good_swap (base 719) (Rolling1588.s j h) (by decide)
      (by simp only [Rolling1588.s]; exact indom_base _ (by omega))
    exact good_half H divide d hd

theorem good_cell_true (H : StairReplay.Half760LoanHypothesis
      (fun divide d => StairLoan.half760Loan d divide))
    (d j a h : Nat) (hd : d ≤ 68) (hj : j ≤ 101) (ha : a < 5) (hh : h < 5)
    (R : Good (Rolling1588.cell true j a h)) :
    Good (StairGroups.cell true d j a h) := by
  have sel := good_right R
  exact good_append.mpr ⟨good_halfWindow H true d j a h hd hj ha hh, sel⟩

theorem good_cell_false (H : StairReplay.Half760LoanHypothesis
      (fun divide d => StairLoan.half760Loan d divide))
    (d j a h : Nat) (hd : d ≤ 68) (hj : j ≤ 101) (ha : a < 5) (hh : h < 5)
    (R : Good (Rolling1588.cell false j a h)) :
    Good (StairGroups.cell false d j a h) := by
  have sel := good_left R
  exact good_append.mpr ⟨sel, good_halfWindow H false d j a h hd hj ha hh⟩



end ECDSAAdd.Entrant.StairRestSupport

end
end Merge_StairRestSupportLoans_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairSlotsLib_at_StairSideA` -/
section Merge_StairSlotsLib_at_StairSideA

/-!
# Plan-independent gate-slot lemmas

The reusable part of the field-11 slot ledger (`StairSlots`), separated from
the eight-row schedule so that it survives re-plans of the checkpoint table:
loan and group slot bounds, the endpoint loan, wire-blind tick and moved-walk
slot equalities, and additivity of the record walks and packet groups.
Every statement is about generic programs or record programs; nothing here
refers to a checkpoint table, a host plan, or a concrete assembly.
-/

section

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.StairSlotsLib

open ECDSAAdd Arithmetic Challenge
open MappedCompressed Secp256k1 BalancedField Baselines

attribute [local irreducible] Rolling1588Lifetime.endHalf Rolling1588Lifetime.rawEnd Rolling1588Lifetime.endPacket R2SqEp760.endPacket760
theorem rebindMany_slots (roles hosts : List Wire) (P : Program) :
    gateSlots (StairLoan.rebindMany roles hosts P) = gateSlots P := by
  induction roles generalizing hosts with
  | nil => rfl
  | cons r roles ih =>
      cases hosts with
      | nil => rfl
      | cons h hosts =>
          simp only [StairLoan.rebindMany, rename_gateSlots, ih]

def SlotUnit (l : StairLoan.CarryLayer) : Prop :=
  gateSlots l.up <= 8 ∧ gateSlots l.erase <= 6

def SlotUnit10 (l : StairLoan.CarryLayer) : Prop :=
  gateSlots l.up <= 6 ∧ gateSlots l.erase <= 4

theorem emitUps_slots_le (ls : List StairLoan.CarryLayer)
    (h : ∀ l ∈ ls, SlotUnit l) :
    gateSlots (StairLoan.emitUps ls) <= 8 * ls.length := by
  induction ls with
  | nil => simp [StairLoan.emitUps, gateSlots]
  | cons l ls ih =>
      have head := (h l (by simp)).1
      have tail := ih (by
        intro x hx
        exact h x (by simp [hx]))
      simp only [StairLoan.emitUps, gateSlots_append, List.length_cons]
      omega

theorem emitErases_slots_le (ls : List StairLoan.CarryLayer)
    (h : ∀ l ∈ ls, SlotUnit l) :
    gateSlots (StairLoan.emitErases ls) <= 6 * ls.length := by
  induction ls with
  | nil => simp [StairLoan.emitErases, gateSlots]
  | cons l ls ih =>
      have head := (h l (by simp)).2
      have tail := ih (by
        intro x hx
        exact h x (by simp [hx]))
      simp only [StairLoan.emitErases, gateSlots_append, List.length_cons]
      omega

theorem emitLoan_slots_le (d : Nat) (roles : List Wire)
    (ls : List StairLoan.CarryLayer) (top : Program)
    (hd : d <= ls.length) (h : ∀ l ∈ ls, SlotUnit l) :
    gateSlots (StairLoan.emitLoan d roles ls top) <=
      gateSlots (StairLoan.emitSweep ls top) + 14 * d := by
  have borrowed : ∀ l ∈ ls.take d, SlotUnit l := by
    intro l hl
    exact h l (List.mem_of_mem_take hl)
  have up := emitUps_slots_le (ls.take d) borrowed
  have erase := emitErases_slots_le (ls.take d) borrowed
  have len : (ls.take d).length = d := by
    simp [List.length_take, Nat.min_eq_left hd]
  rw [StairLoan.emitSweep_split (d + 1)]
  simp only [StairLoan.emitLoan, gateSlots_append, rebindMany_slots]
  rw [len] at up erase
  omega

theorem emitUps_slots_le6 (ls : List StairLoan.CarryLayer)
    (h : ∀ l ∈ ls, SlotUnit10 l) :
    gateSlots (StairLoan.emitUps ls) <= 6 * ls.length := by
  induction ls with
  | nil => simp [StairLoan.emitUps, gateSlots]
  | cons l ls ih =>
      have head := (h l (by simp)).1
      have tail := ih (by
        intro x hx
        exact h x (by simp [hx]))
      simp only [StairLoan.emitUps, gateSlots_append, List.length_cons]
      omega

theorem emitErases_slots_le4 (ls : List StairLoan.CarryLayer)
    (h : ∀ l ∈ ls, SlotUnit10 l) :
    gateSlots (StairLoan.emitErases ls) <= 4 * ls.length := by
  induction ls with
  | nil => simp [StairLoan.emitErases, gateSlots]
  | cons l ls ih =>
      have head := (h l (by simp)).2
      have tail := ih (by
        intro x hx
        exact h x (by simp [hx]))
      simp only [StairLoan.emitErases, gateSlots_append, List.length_cons]
      omega

theorem emitLoan_slots_le10 (d : Nat) (roles : List Wire)
    (ls : List StairLoan.CarryLayer) (top : Program)
    (hd : d <= ls.length) (h : ∀ l ∈ ls, SlotUnit10 l) :
    gateSlots (StairLoan.emitLoan d roles ls top) <=
      gateSlots (StairLoan.emitSweep ls top) + 10 * d := by
  have borrowed : ∀ l ∈ ls.take d, SlotUnit10 l := by
    intro l hl
    exact h l (List.mem_of_mem_take hl)
  have up := emitUps_slots_le6 (ls.take d) borrowed
  have erase := emitErases_slots_le4 (ls.take d) borrowed
  have len : (ls.take d).length = d := by
    simp [List.length_take, Nat.min_eq_left hd]
  rw [StairLoan.emitSweep_split (d + 1)]
  simp only [StairLoan.emitLoan, gateSlots_append, rebindMany_slots]
  rw [len] at up erase
  omega

theorem majority_slots_le (a b cin c : Wire) :
    gateSlots (majority a b cin c) <= 8 := by
  simp [majority, gateSlots, instructionSlots]

theorem eraseCarry_slots_le (a b cin c : Wire) :
    gateSlots (eraseCarry a b cin c) <= 6 := by
  simp [eraseCarry, gateSlots, instructionSlots]

theorem mappedLayers_slotUnit (bits : List MappedBit) (ys cs : List Wire)
    (cin : Wire) :
    ∀ l ∈ StairLoan.mappedLayers bits ys cs cin, SlotUnit l := by
  induction bits generalizing ys cs cin with
  | nil => simp [StairLoan.mappedLayers]
  | cons b bits ih =>
      cases bits with
      | nil => simp [StairLoan.mappedLayers]
      | cons b' bits =>
          cases ys with
          | nil => simp [StairLoan.mappedLayers]
          | cons y ys =>
              cases ys with
              | nil => simp [StairLoan.mappedLayers]
              | cons y' ys =>
                  cases cs with
                  | nil => simp [StairLoan.mappedLayers]
                  | cons c cs =>
                      intro l hl
                      simp only [StairLoan.mappedLayers, List.mem_cons] at hl
                      rcases hl with rfl | hl
                      · exact ⟨StairLoan.mappedMajority_slots_le b y cin c,
                          StairLoan.mappedEraseCarry_slots_le b y cin c⟩
                      · exact ih (y' :: ys) cs c l hl

def MappedUnit10 (b : MappedBit) : Prop :=
  ∀ y cin target,
    gateSlots (mappedMajority b y cin target) <= 6 ∧
      gateSlots (mappedEraseCarry b y cin target) <= 4

theorem mappedConstantBit_some_unit10 (q : Wire) (value : Bool) :
    MappedUnit10 (mappedConstantBit (some q) value) := by
  intro y cin target
  cases value <;>
    simp [MappedUnit10, mappedConstantBit, mappedMajority,
      mappedEraseCarry, majority, eraseCarry, gateSlots, instructionSlots]

theorem mappedConstant_some_units10 (q : Wire) (n k : Nat) :
    ∀ b ∈ mappedConstant (some q) n k, MappedUnit10 b := by
  induction n generalizing k with
  | zero => simp [mappedConstant]
  | succ n ih =>
      intro b hb
      simp only [mappedConstant, List.mem_cons] at hb
      rcases hb with rfl | hb
      · exact mappedConstantBit_some_unit10 q _
      · exact ih (k / 2) b hb

theorem mappedLayers_slotUnit10 (bits : List MappedBit)
    (ys cs : List Wire) (cin : Wire)
    (hbits : ∀ b ∈ bits, MappedUnit10 b) :
    ∀ l ∈ StairLoan.mappedLayers bits ys cs cin, SlotUnit10 l := by
  induction bits generalizing ys cs cin with
  | nil => simp [StairLoan.mappedLayers]
  | cons b bits ih =>
      cases bits with
      | nil => simp [StairLoan.mappedLayers]
      | cons b' bits =>
          cases ys with
          | nil => simp [StairLoan.mappedLayers]
          | cons y ys =>
              cases ys with
              | nil => simp [StairLoan.mappedLayers]
              | cons y' ys =>
                  cases cs with
                  | nil => simp [StairLoan.mappedLayers]
                  | cons c cs =>
                      intro l hl
                      simp only [StairLoan.mappedLayers, List.mem_cons] at hl
                      rcases hl with rfl | hl
                      · exact hbits b (by simp) y cin c
                      · apply ih (y' :: ys) cs c
                        · intro x hx
                          exact hbits x (by simp [hx])
                        · exact hl

theorem prefixLayers_slotUnit (xs ys carry : List Wire)
    (a t z cin : Wire) :
    ∀ l ∈ StairLoan.prefixLayers xs ys carry a t z cin, SlotUnit l := by
  induction xs generalizing ys carry cin with
  | nil => simp [StairLoan.prefixLayers]
  | cons x xs ih =>
      cases ys with
      | nil => simp [StairLoan.prefixLayers]
      | cons y ys =>
          cases carry with
          | nil => simp [StairLoan.prefixLayers]
          | cons c cs =>
              intro l hl
              simp only [StairLoan.prefixLayers, List.mem_cons] at hl
              rcases hl with rfl | hl
              · exact ⟨majority_slots_le x y cin c,
                  eraseCarry_slots_le x y cin c⟩
              · exact ih ys cs c l hl

theorem compareLayers_slotUnit (forward : Bool) (as bs cs : List Wire)
    (cin target : Wire) :
    ∀ l ∈ StairLoan.compareLayers forward as bs cs cin target, SlotUnit l := by
  induction as generalizing bs cs cin with
  | nil => simp [StairLoan.compareLayers]
  | cons a as ih =>
      cases as with
      | nil => simp [StairLoan.compareLayers]
      | cons a' as =>
          cases bs with
          | nil => simp [StairLoan.compareLayers]
          | cons b bs =>
              cases bs with
              | nil => simp [StairLoan.compareLayers]
              | cons b' bs =>
                  cases cs with
                  | nil => simp [StairLoan.compareLayers]
                  | cons c cs =>
                      intro l hl
                      simp only [StairLoan.compareLayers, List.mem_cons] at hl
                      rcases hl with rfl | hl
                      · exact ⟨majority_slots_le a b cin c,
                          eraseCarry_slots_le a b cin c⟩
                      · exact ih (b' :: bs) cs c l hl

theorem addTopLayers_slotUnit (as bs cs : List Wire) (cin : Wire) :
    ∀ l ∈ StairLoan.addTopLayers as bs cs cin, SlotUnit l := by
  induction as generalizing bs cs cin with
  | nil => simp [StairLoan.addTopLayers]
  | cons a as ih =>
      cases as with
      | nil => simp [StairLoan.addTopLayers]
      | cons a' as =>
          cases bs with
          | nil => simp [StairLoan.addTopLayers]
          | cons b bs =>
              cases bs with
              | nil => simp [StairLoan.addTopLayers]
              | cons b' bs =>
                  cases as with
                  | nil =>
                      cases bs with
                      | nil => simp [StairLoan.addTopLayers]
                      | cons b'' bs =>
                          cases cs with
                          | nil => simp [StairLoan.addTopLayers]
                          | cons c cs =>
                              intro l hl
                              simp only [StairLoan.addTopLayers, List.mem_cons] at hl
                              rcases hl with rfl | hl
                              · exact ⟨majority_slots_le a b cin c,
                                  eraseCarry_slots_le a b cin c⟩
                              · exact ih (b' :: b'' :: bs) cs c l hl
                  | cons a'' as =>
                      cases cs with
                      | nil => simp [StairLoan.addTopLayers]
                      | cons c cs =>
                          intro l hl
                          simp only [StairLoan.addTopLayers, List.mem_cons] at hl
                          rcases hl with rfl | hl
                          · exact ⟨majority_slots_le a b cin c,
                              eraseCarry_slots_le a b cin c⟩
                          · exact ih (b' :: bs) cs c l hl

theorem mappedAddLoan_slots_le (d : Nat) (roles : List Wire)
    (bits : List MappedBit) (ys cs : List Wire) (cin : Wire)
    (hb : bits.length = ys.length) (hc : cs.length + 1 = ys.length)
    (hd : d <= cs.length) :
    gateSlots (StairLoan.mappedAddLoan d roles bits ys cs cin) <=
      gateSlots (mappedAdd bits ys cs cin) + 14 * d := by
  have len := StairLoan.mappedLayers_length bits ys cs cin hb hc
  have bound := emitLoan_slots_le d roles
    (StairLoan.mappedLayers bits ys cs cin)
    (StairLoan.mappedTop bits ys cs cin) (by omega)
    (mappedLayers_slotUnit bits ys cs cin)
  rw [← StairLoan.mappedAdd_as_sweep] at bound
  simpa only [StairLoan.mappedAddLoan] using bound

theorem mappedSubLoan_slots_le (d : Nat) (roles : List Wire)
    (bits : List MappedBit) (ys cs : List Wire) (cin : Wire)
    (hb : bits.length = ys.length) (hc : cs.length + 1 = ys.length)
    (hd : d <= cs.length) :
    gateSlots (StairLoan.mappedSubLoan d roles bits ys cs cin) <=
      gateSlots (mappedSub bits ys cs cin) + 14 * d := by
  have h := mappedAddLoan_slots_le d roles bits ys cs cin hb hc hd
  simp only [StairLoan.mappedSubLoan, mappedSub, gateSlots_append] at h ⊢
  omega

theorem mappedAddLoan_some_slots_le (d : Nat) (roles : List Wire)
    (q : Wire) (n k : Nat) (ys cs : List Wire) (cin : Wire)
    (hb : (mappedConstant (some q) n k).length = ys.length)
    (hc : cs.length + 1 = ys.length) (hd : d <= cs.length) :
    gateSlots (StairLoan.mappedAddLoan d roles
        (mappedConstant (some q) n k) ys cs cin) <=
      gateSlots (mappedAdd (mappedConstant (some q) n k) ys cs cin) +
        10 * d := by
  have len := StairLoan.mappedLayers_length
    (mappedConstant (some q) n k) ys cs cin hb hc
  have bound := emitLoan_slots_le10 d roles
    (StairLoan.mappedLayers (mappedConstant (some q) n k) ys cs cin)
    (StairLoan.mappedTop (mappedConstant (some q) n k) ys cs cin)
    (by omega)
    (mappedLayers_slotUnit10 (mappedConstant (some q) n k) ys cs cin
      (mappedConstant_some_units10 q n k))
  rw [← StairLoan.mappedAdd_as_sweep] at bound
  simpa only [StairLoan.mappedAddLoan] using bound

theorem mappedSubLoan_some_slots_le (d : Nat) (roles : List Wire)
    (q : Wire) (n k : Nat) (ys cs : List Wire) (cin : Wire)
    (hb : (mappedConstant (some q) n k).length = ys.length)
    (hc : cs.length + 1 = ys.length) (hd : d <= cs.length) :
    gateSlots (StairLoan.mappedSubLoan d roles
        (mappedConstant (some q) n k) ys cs cin) <=
      gateSlots (mappedSub (mappedConstant (some q) n k) ys cs cin) +
        10 * d := by
  have h := mappedAddLoan_some_slots_le d roles q n k ys cs cin hb hc hd
  simp only [StairLoan.mappedSubLoan, mappedSub, gateSlots_append] at h ⊢
  omega

/-- The mapped encoding selected by a positive literal loan is no more
expensive than the record's specialized literal cells. -/
theorem mappedConstant_add_slots_le (xs carry : List Wire)
    (cin one : Wire) (k : Nat) :
    gateSlots (mappedAdd (mappedConstant none xs.length k) xs carry cin) <=
      gateSlots (literalConstAdd xs carry cin one k) := by
  induction xs generalizing carry cin k with
  | nil => simp [mappedConstant, mappedAdd, literalConstAdd, gateSlots]
  | cons x xs ih =>
      cases xs with
      | nil =>
          by_cases bit : k % 2 = 1 <;>
            simp [mappedConstant, mappedConstantBit, mappedAdd, literalConstAdd,
              mappedSum, literalConstSum, gateSlots, instructionSlots, bit]
      | cons x' xs =>
          cases carry with
          | nil => simp [mappedConstant, mappedAdd, literalConstAdd, gateSlots]
          | cons c cs =>
              have rest := ih cs c (k / 2)
              by_cases bit : k % 2 = 1
              · simp [mappedConstant, mappedConstantBit, mappedAdd,
                  literalConstAdd, mappedMajority, mappedEraseCarry,
                  mappedSum, literalConstStep, literalConstSum,
                  literalConstCarry, literalConstErase, bit,
                  gateSlots_append, gateSlots, instructionSlots] at rest ⊢
                omega
              · simp [mappedConstant, mappedConstantBit, mappedAdd,
                  literalConstAdd, mappedMajority, mappedEraseCarry,
                  mappedSum, literalConstStep, literalConstSum,
                  literalConstCarry, literalConstErase, bit,
                  gateSlots_append, gateSlots, instructionSlots] at rest ⊢
                omega

theorem literalConstAddLoan_slots_le (d : Nat) (roles xs carry : List Wire)
    (cin one : Wire) (k : Nat) (hc : carry.length + 1 = xs.length)
    (hd : d <= carry.length) :
    gateSlots (StairLoan.literalConstAddLoan d roles xs carry cin one k) <=
      gateSlots (literalConstAdd xs carry cin one k) + 14 * d := by
  cases d with
  | zero => simp [StairLoan.literalConstAddLoan]
  | succ d =>
      have bits : (mappedConstant none xs.length k).length = xs.length :=
        mappedConstant_length none xs.length k
      have loan := mappedAddLoan_slots_le (d + 1) roles
        (mappedConstant none xs.length k) xs carry cin bits hc hd
      have mapped := mappedConstant_add_slots_le xs carry cin one k
      simp only [StairLoan.literalConstAddLoan, Nat.succ_ne_zero, if_false]
      omega

theorem addPrefixLoan_slots_le (d : Nat) (roles xs ys carry : List Wire)
    (a t z cin : Wire) (hy : ys.length = xs.length)
    (hc : carry.length = xs.length) (hd : d <= carry.length) :
    gateSlots (StairLoan.addPrefixLoan d roles xs ys carry a t z cin) <=
      gateSlots (CoherentTail.addPrefix xs ys carry a t z cin) + 14 * d := by
  have len := StairLoan.prefixLayers_length xs ys carry a t z cin hy hc
  have bound := emitLoan_slots_le d roles
    (StairLoan.prefixLayers xs ys carry a t z cin)
    (StairLoan.prefixTop xs ys carry a t z cin) (by omega)
    (prefixLayers_slotUnit xs ys carry a t z cin)
  rw [← StairLoan.addPrefix_as_sweep] at bound
  simpa only [StairLoan.addPrefixLoan] using bound

theorem compareLoan_slots_le (d : Nat) (roles : List Wire) (forward : Bool)
    (as bs cs : List Wire) (cin target : Wire)
    (hab : as.length = bs.length) (hc : cs.length + 1 = as.length)
    (hd : d <= cs.length) :
    gateSlots (StairLoan.compareLoan d roles forward as bs cs cin target) <=
      gateSlots (Q6LifetimeResearch.compareChain forward as bs cs cin target) +
        14 * d := by
  have len := StairLoan.compareLayers_length forward as bs cs cin target hab hc
  have bound := emitLoan_slots_le d roles
    (StairLoan.compareLayers forward as bs cs cin target)
    (StairLoan.compareTop forward as bs cs cin target) (by omega)
    (compareLayers_slotUnit forward as bs cs cin target)
  rw [← StairLoan.compareChain_as_sweep] at bound
  simpa only [StairLoan.compareLoan] using bound

theorem addTopLoan_slots_le (d : Nat) (roles as bs cs : List Wire)
    (cin : Wire) (hab : as.length = bs.length)
    (hc : cs.length + 2 = as.length) (hd : d <= cs.length) :
    gateSlots (StairLoan.addTopLoan d roles as bs cs cin) <=
      gateSlots (Q6LifetimeResearch.addTop as bs cs cin) + 14 * d := by
  have len := StairLoan.addTopLayers_length as bs cs cin hab hc (by omega)
  have bound := emitLoan_slots_le d roles
    (StairLoan.addTopLayers as bs cs cin)
    (StairLoan.addTopTop as bs cs cin) (by omega)
    (addTopLayers_slotUnit as bs cs cin)
  rw [← StairLoan.addTop_as_sweep] at bound
  simpa only [StairLoan.addTopLoan] using bound

theorem slots_reverse (P : Program) : gateSlots P.reverse = gateSlots P := by
  simp [gateSlots, List.map_reverse, List.sum_reverse]

/-! ## The four loaned tops in each balanced half -/

theorem rawAddLoan_slots_le (d : Nat) (L : BalancedCircuit.Layout)
    (hw : L.Widths) (hd : d <= 68) :
    gateSlots (StairLoan.rawAddLoan d L) <=
      gateSlots (Q6LifetimeResearch.rawAdd (base 760) L) + 14 * d := by
  have w := BalancedCleanup.widths L.toLayout hw
  have ql : (Q6Structural.q6Carry L).length = 256 :=
    (Q6StructuralCell.carry_widths L hw).2.2
  have yl : L.ylow.length = 255 := hw.2.1
  have rl : L.low.length = 255 := w.1
  have cl : ((Q6Structural.q6Carry L).take 255).length = 255 := by
    simp [List.length_take, ql]
  have add := addPrefixLoan_slots_le d StairLoan.retiredRoles
    (L.ylow.drop 1) (L.low.drop 1)
    (((Q6Structural.q6Carry L).take 255).drop 1)
    L.ymsb L.rmsb L.one (((Q6Structural.q6Carry L).take 255).getD 0 0)
    (by simp [yl, rl]) (by simp [yl, cl]) (by simp [cl]; omega)
  simp only [StairLoan.rawAddLoan, Q6LifetimeResearch.rawAdd,
    Q6LifetimeResearch.move, gateSlots_append, slots_reverse,
    rename_gateSlots] at add ⊢
  omega

theorem foldLoan_slots_le (d : Nat) (L : BalancedCircuit.Layout)
    (hw : L.Widths) (hd : d <= 68) :
    gateSlots (StairLoan.foldLoan d L) <=
      gateSlots (Q6LifetimeResearch.fold (base 760) L) + 14 * d := by
  have w := BalancedCleanup.widths L.toLayout hw
  have bl : (ShortBiasedFold.lowBits L).length = 255 :=
    ShortBiasedFold.lowBits_length L
  have ll : L.low.length = 255 := w.1
  have cl : (L.carry.take 254).length = 254 := by
    simp [List.length_take, hw.2.2]
  have add := mappedAddLoan_slots_le d StairLoan.retiredRoles
    (ShortBiasedFold.lowBits L) L.low (L.carry.take 254) L.one
    (by omega) (by omega) (by omega)
  simp only [StairLoan.foldLoan, Q6LifetimeResearch.fold,
    Q6LifetimeResearch.move, gateSlots_append, rename_gateSlots] at add ⊢
  omega

theorem unfoldLoan_slots_le (d : Nat) (L : BalancedCircuit.Layout)
    (hw : L.Widths) (hd : d <= 68) :
    gateSlots (StairLoan.unfoldLoan d L) <=
      gateSlots (Q6LifetimeResearch.unfoldStep (base 760) L) + 14 * d := by
  have w := BalancedCleanup.widths L.toLayout hw
  have bl : (ShortBiasedFold.lowBits L).length = 255 :=
    ShortBiasedFold.lowBits_length L
  have ll : L.low.length = 255 := w.1
  have cl : (L.carry.take 254).length = 254 := by
    simp [List.length_take, hw.2.2]
  have add := mappedSubLoan_slots_le d StairLoan.retiredRoles
    (ShortBiasedFold.lowBits L) L.low (L.carry.take 254) L.one
    (by omega) (by omega) (by omega)
  simp only [StairLoan.unfoldLoan, Q6LifetimeResearch.unfoldStep,
    Q6LifetimeResearch.move, gateSlots_append, rename_gateSlots] at add ⊢
  omega

theorem compareBlockLoan_slots_le (d : Nat) (forward : Bool)
    (L : BalancedCircuit.Layout) (hw : L.Widths) (hd : d <= 68) :
    gateSlots (StairLoan.compareBlockLoan d forward L) <=
      gateSlots (Q6LifetimeResearch.compare (base 760) forward L) + 14 * d := by
  have w := BalancedCleanup.widths L.toLayout hw
  have ql : (Q6Structural.q6Carry L).length = 256 :=
    (Q6StructuralCell.carry_widths L hw).2.2
  have al : L.y.length = 256 := w.2.2.1
  have bl : L.r.length = 256 := w.2.1
  have cl : ((Q6Structural.q6Carry L).take 255).length = 255 := by
    simp [List.length_take, ql]
  have add := compareLoan_slots_le d StairLoan.retiredRoles forward
    (L.y.drop 1) (L.r.drop 1)
    (((Q6Structural.q6Carry L).take 255).drop 1)
    (((Q6Structural.q6Carry L).take 255).getD 0 0) L.parity
    (by simp [al, bl]) (by simp [al, cl]) (by simp [cl]; omega)
  simp only [StairLoan.compareBlockLoan, Q6LifetimeResearch.compare,
    Q6LifetimeResearch.move, gateSlots_append, rename_gateSlots] at add ⊢
  omega

theorem normalizeLoan_slots_le (d : Nat) (L : BalancedCircuit.Layout)
    (hw : L.Widths) (hd : d <= 68) :
    gateSlots (StairLoan.normalizeLoan d L) <=
      gateSlots (Q6LifetimeResearch.normalize (base 760) L) + 14 * d := by
  have w := BalancedCleanup.widths L.toLayout hw
  have ll : L.low.length = 255 := w.1
  have cl : (L.carry.take 254).length = 254 := by
    simp [List.length_take, hw.2.2]
  have add := literalConstAddLoan_slots_le d StairLoan.retiredRoles L.low
    (L.carry.take 254) L.lower L.one BalancedCleanup.negativeLiteral
    (by omega) (by omega)
  simp only [StairLoan.normalizeLoan, Q6LifetimeResearch.normalize,
    Q6LifetimeResearch.move, BalancedCleanup.normalize,
    rename_gateSlots] at add ⊢
  exact add

theorem unnormalizeLoan_slots_le (d : Nat) (L : BalancedCircuit.Layout)
    (hw : L.Widths) (hd : d <= 68) :
    gateSlots (StairLoan.unnormalizeLoan d L) <=
      gateSlots (Q6LifetimeResearch.unnormalize (base 760) false L) + 14 * d := by
  have w := BalancedCleanup.widths L.toLayout hw
  have ll : L.low.length = 255 := w.1
  have cl : (L.carry.take 254).length = 254 := by
    simp [List.length_take, hw.2.2]
  have add := literalConstAddLoan_slots_le d StairLoan.retiredRoles L.low
    (L.carry.take 254) L.lower L.one BalancedCleanup.positiveLiteral
    (by omega) (by omega)
  simp only [StairLoan.unnormalizeLoan, Q6LifetimeResearch.unnormalize,
    Q6LifetimeResearch.move, Bool.false_eq_true, if_false,
    BalancedCleanup.unnormalize, gateSlots_append, rename_gateSlots] at add ⊢
  omega

theorem rawSubTailLoan_slots_le (d : Nat) (L : BalancedCircuit.Layout)
    (hw : L.Widths) (hd : d <= 68) :
    gateSlots (StairLoan.rawSubTailLoan d L) <=
      gateSlots (Q6LifetimeResearch.rawSubTail (base 760) L) + 14 * d := by
  have w := BalancedCleanup.widths L.toLayout hw
  have ql : (Q6Structural.q6Carry L).length = 256 :=
    (Q6StructuralCell.carry_widths L hw).2.2
  have al : (GuardCompression.source L).length = 257 := by
    simp [GuardCompression.source, w.2.2.1]
  have bl : (BalancedCircuit.rawTarget L).length = 257 := by
    simp [BalancedCircuit.rawTarget, w.2.1]
  have cl : ((Q6Structural.q6Carry L).take 255).length = 255 := by
    simp [List.length_take, ql]
  have add := addTopLoan_slots_le d StairLoan.retiredRoles
    ((GuardCompression.source L).drop 1)
    ((BalancedCircuit.rawTarget L).drop 1)
    (((Q6Structural.q6Carry L).take 255).drop 1)
    (((Q6Structural.q6Carry L).take 255).getD 0 0)
    (by simp [al, bl]) (by simp [al, cl]) (by simp [cl]; omega)
  simp only [StairLoan.rawSubTailLoan, Q6LifetimeResearch.rawSubTail,
    Q6LifetimeResearch.move, gateSlots_append, slots_reverse,
    rename_gateSlots] at add ⊢
  omega

theorem half760Loan_slots_le (d : Nat) (divide : Bool) (hd : d <= 68) :
    gateSlots (StairLoan.half760Loan d divide) <=
      gateSlots (R2Life760.half760 divide) + 56 * d := by
  let L := Q6EndpointCell.ports base (base 2409)
  have hw := Q6EndpointCell.ports_widths base (base 2409)
  cases divide
  · have no := normalizeLoan_slots_le d L hw hd
    have cm := compareBlockLoan_slots_le d false L hw hd
    have uf := unfoldLoan_slots_le d L hw hd
    have rs := rawSubTailLoan_slots_le d L hw hd
    dsimp only [L] at no cm uf rs
    simp only [StairLoan.half760Loan, R2Life760.half760,
      Q6LifetimeResearch.half, StairLoan.inverseLoan,
      Q6LifetimeResearch.inverse, Bool.false_eq_true, if_false,
      gateSlots_append, slots_reverse] at no cm uf rs ⊢
    omega
  · have ra := rawAddLoan_slots_le d L hw hd
    have fo := foldLoan_slots_le d L hw hd
    have cm := compareBlockLoan_slots_le d true L hw hd
    have un := unnormalizeLoan_slots_le d L hw hd
    dsimp only [L] at ra fo cm un
    simp only [StairLoan.half760Loan, R2Life760.half760,
      Q6LifetimeResearch.half, StairLoan.forwardLoan,
      Q6LifetimeResearch.forward, if_true, List.append_nil,
      gateSlots_append, slots_reverse] at ra fo cm un ⊢
    omega

/-! ## Packet groups and the multiplication endpoint -/

theorem groupHalfWindow_slots_le (divide : Bool) (d j active hole : Nat)
    (hd : d <= 68) :
    gateSlots (StairGroups.halfWindow divide d j active hole) <=
      gateSlots (Rolling1588.halfWindow divide j active hole) + 56 * d := by
  have half := half760Loan_slots_le d divide hd
  simp only [StairGroups.halfWindow, Rolling1588.halfWindow,
    StairLoanAdapter.concreteHalf760Loan, ControlLoan1589.loanWindow,
    SW.selW, gateSlots_append, rename_gateSlots] at half ⊢
  omega

theorem groupCell_slots_le (divide : Bool) (d j active hole : Nat)
    (hd : d <= 68) :
    gateSlots (StairGroups.cell divide d j active hole) <=
      gateSlots (Rolling1588.cell divide j active hole) + 56 * d := by
  have h := groupHalfWindow_slots_le divide d j active hole hd
  cases divide <;>
    simp only [StairGroups.cell, Rolling1588.cell, Bool.false_eq_true,
      if_false, if_true, gateSlots_append] at h ⊢ <;> omega

theorem groupBasePacket_slots_le (divide : Bool) (d j : Nat)
    (hd : d <= 68) :
    gateSlots (StairGroups.basePacket divide d j) <=
      gateSlots (Rolling1588.basePacket divide j) + 280 * d := by
  have h32 := groupCell_slots_le divide d j 3 2 hd
  have h42 := groupCell_slots_le divide d j 4 2 hd
  cases divide <;>
    simp only [StairGroups.basePacket, Rolling1588.basePacket,
      Bool.false_eq_true, if_false, if_true, gateSlots_append] at h32 h42 ⊢ <;>
    omega

theorem groupPacket_slots_le (divide : Bool) (d j : Nat) (hd : d <= 68) :
    gateSlots (StairGroups.packet divide d j) <=
      gateSlots (Rolling1588.packet divide j) + 280 * d := by
  simpa only [StairGroups.packet, Rolling1588.packet, rename_gateSlots] using
    groupBasePacket_slots_le divide d j hd

theorem packetSequence_slots_le (divide : Bool) (P Q : Nat → Program)
    (extra first count : Nat)
    (step : ∀ j, gateSlots (P j) <= gateSlots (Q j) + extra) :
    gateSlots (PacketSequence.program divide P first count) <=
      gateSlots (PacketSequence.program divide Q first count) + extra * count := by
  induction count generalizing first with
  | zero => simp [PacketSequence.program, gateSlots]
  | succ count ih =>
      have head := step first
      have rest := ih (first + 1)
      cases divide <;>
        simp only [PacketSequence.program, Bool.false_eq_true, if_false,
          if_true, gateSlots_append, Nat.mul_succ] at head rest ⊢ <;>
        omega

theorem groups_slots_le (divide : Bool) (d first count : Nat) (hd : d <= 68) :
    gateSlots (StairGroups.groups divide d first count) <=
      gateSlots (Rolling1588.groups divide first count) + 280 * d * count := by
  simpa only [StairGroups.groups, Rolling1588.groups] using
    packetSequence_slots_le divide (StairGroups.packet divide d)
      (Rolling1588.packet divide) (280 * d) first count
      (fun j => groupPacket_slots_le divide d j hd)


























theorem reverse_slots_add (i n m : Nat) :
    gateSlots (Rolling1588.reverse true i (n + m)) =
      gateSlots (Rolling1588.reverse true i n) +
        gateSlots (Rolling1588.reverse true (i + n) m) := by
  induction n generalizing i with
  | zero => simp [Rolling1588.reverse, gateSlots]
  | succ n ih =>
      simp only [Nat.succ_add, Nat.add_one, Rolling1588.reverse,
        gateSlots_append, ih]
      rw [show (i + n).succ = i + n.succ by omega]
      omega



theorem packetSequence_slots_add (divide : Bool) (P : Nat → Program)
    (first n m : Nat) :
    gateSlots (PacketSequence.program divide P first (n + m)) =
      gateSlots (PacketSequence.program divide P first n) +
        gateSlots (PacketSequence.program divide P (first + n) m) := by
  induction n generalizing first with
  | zero => simp [PacketSequence.program, gateSlots]
  | succ n ih =>
      cases divide <;>
        simp only [Nat.succ_add, Nat.add_one, PacketSequence.program,
          Bool.false_eq_true, if_false, if_true, gateSlots_append, ih] <;>
        rw [show (first + n).succ = first + n.succ by omega] <;>
        omega

theorem groups_slots_add (divide : Bool) (first n m : Nat) :
    gateSlots (Rolling1588.groups divide first (n + m)) =
      gateSlots (Rolling1588.groups divide first n) +
        gateSlots (Rolling1588.groups divide (first + n) m) := by
  simpa only [Rolling1588.groups] using
    packetSequence_slots_add divide (Rolling1588.packet divide) first n m

end ECDSAAdd.Entrant.StairSlotsLib

end
end Merge_StairSlotsLib_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairSlotsLedger_at_StairSideA` -/
section Merge_StairSlotsLedger_at_StairSideA

/-!
# Plan-parametric gate-slot ledger (field 11)

A `Plan` is a checkpoint table `rows = [(letter, budget)]` and the loaned
packet-group runs `groups = [(deficit, first, count)]` of one half.  `Costs`
are the per-budget checkpoint slot costs (pack + unpack including sign
extension and rest relocation, orientation), the first-row b-rail move and
return, terminal-block deltas and the per-role per-packet loan slot cost;
`Boundary` holds the four boundary loan deltas.  `Plan.slotDelta` is the total
overhead of both kernels over the record program.  Pure arithmetic: no program
is mentioned here.
-/

section

set_option autoImplicit false

namespace ECDSAAdd.Entrant.StairSlotsPlan

/-! ## 1. The abstract ledger -/

/-- A checkpoint table: rows `(letter, budget)` and loaned group runs
`(deficit, first, count)` of one half. -/
structure Plan where
  rows : List (Nat × Nat)
  groups : List (Nat × Nat × Nat)
  /-- LT47 (defect-2 fix): slots of the extra `unprefix ++ clearProgram` per kernel. -/
  window : Nat := 0

/-- Plan-dependent checkpoint and loan slot costs. -/
structure Costs where
  /-- `gateSlots (pack B) + gateSlots (unpack B)` of the concrete codec,
  including sign extension and rest relocation. -/
  codecPair : Nat → Nat
  /-- Slots of the orientation at a row of budget `B`. -/
  orient : Nat → Nat
  /-- Extra slots of the first-row pack beyond orientation, packet write and
  `pack` (division forward pass: b-rail move). -/
  firstMove : Nat
  /-- Extra slots of the first-row unpack (multiplication: b-rail return). -/
  firstReturn : Nat
  /-- Terminal division block over the record terminal blocks. -/
  forwardTerminal : Nat
  /-- Terminal multiplication block over the record terminal blocks. -/
  reverseTerminal : Nat
  /-- Slots per loaned role per packet (`14 * 20` for the generic loan). -/
  groupRole : Nat

/-- Boundary loan deltas over the record boundary programs. -/
structure Boundary where
  divEnd : Nat
  canon : Nat
  multEnd : Nat
  center : Nat

def Plan.checkpointSlots (P : Plan) (c : Costs) : Nat :=
  (P.rows.map fun r => c.codecPair r.2 + c.orient r.2).sum

def Plan.loanUnits (P : Plan) : Nat :=
  (P.groups.map fun g => g.1 * g.2.2).sum

def Plan.entryDelta (P : Plan) (c : Costs) (b : Boundary) : Nat :=
  P.checkpointSlots c + c.firstMove + c.forwardTerminal +
    c.groupRole * P.loanUnits + b.divEnd + b.canon + P.window

def Plan.exitDelta (P : Plan) (c : Costs) (b : Boundary) : Nat :=
  P.checkpointSlots c + c.firstReturn + c.reverseTerminal +
    c.groupRole * P.loanUnits + b.multEnd + b.center + P.window


/-- Total slot overhead of both kernels over the record program. -/
def Plan.slotDelta (P : Plan) (c : Costs) (b : Boundary) : Nat :=
  P.entryDelta c b + P.exitDelta c b


/-! ### The k = 44 re-plan (coordinator 15:40, PK2 exact point `p1 = 17`) -/

def v3Plan : Plan where
  rows := [(425, 87), (450, 62), (465, 47), (480, 32), (490, 22), (500, 12)]
  groups := [(0, 1, 84), (13, 85, 5), (22, 90, 3), (30, 93, 3), (36, 96, 2),
    (41, 98, 2), (43, 100, 2)]
  window := 767

theorem v3Plan_loanUnits : v3Plan.loanUnits = 461 := by decide

/-- Exact checkpoint slot costs on LT13's `physicalLayout`: generated-codec
pack+unpack totals (`5410, 3656, 2725, 1757, 1173, 582`) plus two sign
extensions and `4 * (B - 1)` relocation CX gates (proved in `StairSlotsV3`). -/
def v3CodecPair (B : Nat) : Nat :=
  if B = 87 then 5744 else if B = 62 then 3907 else if B = 47 then 2908
  else if B = 32 then 1886 else if B = 22 then 1257 else if B = 12 then 628
  else 0

/-- CANON v3 costs: repaired `B + 1`-bit orientation (`3 (B + 1)` slots),
88-move b-rail relocation in both first-row phases, terminal blocks renamed
only, generic 14-slot loans for 20 roles per packet. -/
def v3Costs : Costs where
  codecPair := v3CodecPair
  orient := fun B => 3 * (B + 1)
  firstMove := 176
  firstReturn := 176
  forwardTerminal := 0
  reverseTerminal := 0
  groupRole := 280










/-- LT6 (Entrant_1806+): the multiplication-endpoint slot holds LT19's 44-site
loan `StairEndpointLoan44.endPacket760Loan44 false` (three 44-deep loans), bounded
loosely by `+30,000` (kernel evaluation, `mult44_slots_le`). -/
def v3Boundary1806 : Boundary where
  divEnd := 10000
  canon := 430
  multEnd := 30000
  center := 430

theorem v3_slotDelta_1806 : v3Plan.slotDelta v3Costs v3Boundary1806 = 335174 := by
  decide

/-! ### Cross-check: the superseded eight-row plan reproduces 639,954 -/






end ECDSAAdd.Entrant.StairSlotsPlan

end
end Merge_StairSlotsLedger_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairSlotsShape_at_StairSideA` -/
section Merge_StairSlotsShape_at_StairSideA

/-!
# Slot facts and walk arithmetic, generic in the primitive provider

`WalkFacts p c` lists the slot facts a `StairSchedule.StairPrimitives`
provider must satisfy for the ledger `c`; the walk theorems themselves are in
`StairSlotsWalk`.  Every numeric index relation is passed as an explicit
hypothesis (no definitional arithmetic in statements), and `gateSlots` is
locally irreducible.
-/

section

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.StairSlotsPlan

open ECDSAAdd Arithmetic RecordedQuantum Challenge
open MappedCompressed DirectSkywalk Secp256k1 BalancedField Baselines

attribute [local irreducible] gateSlots


/-! ## Record-walk arithmetic -/


theorem reverse_succ (s n t m : Nat) (ht : t = s + 1) (hm : m = n + 1) :
    gateSlots (Rolling1588.reverse true s m) =
      gateSlots (Rolling1588.reverse true t n) +
        gateSlots (Rolling1588.unpackAtTick true s) +
        gateSlots (W.ReverseCarry.compactReceiverTick base s) := by
  subst ht
  subst hm
  simp only [Rolling1588.reverse, gateSlots_append, rename_gateSlots]
  omega


theorem reverse_add (i n m j k : Nat) (hj : j = i + n) (hk : k = n + m) :
    gateSlots (Rolling1588.reverse true i k) =
      gateSlots (Rolling1588.reverse true i n) +
        gateSlots (Rolling1588.reverse true j m) := by
  subst hj
  subst hk
  exact StairSlotsLib.reverse_slots_add i n m

theorem groups_add (divide : Bool) (i n m j k : Nat) (hj : j = i + n) (hk : k = n + m) :
    gateSlots (Rolling1588.groups divide i k) =
      gateSlots (Rolling1588.groups divide i n) +
        gateSlots (Rolling1588.groups divide j m) := by
  subst hj
  subst hk
  exact StairSlotsLib.groups_slots_add divide i n m

/-- The record packet groups `1 .. 101` split along the v3 group runs. -/
theorem recordGroups_v3 (divide : Bool) :
    gateSlots (Rolling1588.groups divide 1 101) =
      gateSlots (Rolling1588.groups divide 1 84) +
      gateSlots (Rolling1588.groups divide 85 5) +
      gateSlots (Rolling1588.groups divide 90 3) +
      gateSlots (Rolling1588.groups divide 93 3) +
      gateSlots (Rolling1588.groups divide 96 2) +
      gateSlots (Rolling1588.groups divide 98 2) +
      gateSlots (Rolling1588.groups divide 100 2) := by
  have g1 := groups_add divide 1 84 17 85 101 (by norm_num) (by norm_num)
  have g2 := groups_add divide 85 5 12 90 17 (by norm_num) (by norm_num)
  have g3 := groups_add divide 90 3 9 93 12 (by norm_num) (by norm_num)
  have g4 := groups_add divide 93 3 6 96 9 (by norm_num) (by norm_num)
  have g5 := groups_add divide 96 2 4 98 6 (by norm_num) (by norm_num)
  have g6 := groups_add divide 98 2 2 100 4 (by norm_num) (by norm_num)
  omega

/-! ## Segment shapes -/



theorem v3_checkpointSlots_unfold (c : Costs) :
    v3Plan.checkpointSlots c =
      c.codecPair 87 + c.orient 87 + (c.codecPair 62 + c.orient 62 +
        (c.codecPair 47 + c.orient 47 + (c.codecPair 32 + c.orient 32 +
          (c.codecPair 22 + c.orient 22 + (c.codecPair 12 + c.orient 12 + 0))))) := by
  simp only [Plan.checkpointSlots, v3Plan, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil]

end ECDSAAdd.Entrant.StairSlotsPlan

end
end Merge_StairSlotsShape_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairSlotsV3Codec_at_StairSideA` -/
section Merge_StairSlotsV3Codec_at_StairSideA

/-!
# Exact codec and phase-move slot costs on LT13's `physicalLayout`

`StairPhysicalPrimitives.pack B` is sign extension, the generated codec
`StairCodec.pack (physicalLayout B) B` and the rest relocation
(`2 (B - 1)` CX); `unpack B` mirrors it.  The six pair totals are checked by
kernel evaluation.  They equal the generated-codec totals
`5410, 3656, 2725, 1757, 1173, 582` plus `2 + 4 (B - 1)`.
-/

section

set_option autoImplicit false
set_option maxRecDepth 30000

namespace ECDSAAdd.Entrant.StairSlotsPlan

open ECDSAAdd Arithmetic Challenge
open MappedCompressed Baselines
open StairPhysicalLayout StairPhysicalPhase

/-! ## K5 (replay budget): codec slots with each decoder delta evaluated once

`StairCodec.pack` / `unpack` evaluate `decoderDelta` (a run of the one-hot decoder) twice per
step, `2 (B - 1)` times per codec.  The step slot counts are linear in the delta lengths
(`k5_packStep_slots`, `k5_unpackStep_slots`, for every layout); the delta lengths are then read
from one lazily evaluated table per decoder (`k5_dl`, `k5_dh`), so each of the at most
`2 ^ ⌈w/2⌉ + 2 ^ ⌊w/2⌋` distinct deltas is evaluated once per pair (pack and unpack share). -/

















theorem codecPair12 :
    gateSlots (StairPhysicalPrimitives.pack 12) +
      gateSlots (StairPhysicalPrimitives.unpack 12) = 628 := by
  decide +kernel

/-- The loaned division endpoint costs at most 10,000 slots more than the
record endpoint (loose bound). -/
theorem divLoan_slots_le :
    gateSlots CompareDecoder.BoundaryLoan.endPacket760DivLoan ≤
      gateSlots (R2SqEp760.endPacket760 true) + 10000 :=
  -- K5 (replay budget): structural, one pass over the unrebound decoder (no endpoint pass).
  CompareDecoder.BoundaryLoan.k5_divLoan_slots_le

/-! ## LT44: the 44-site multiplication endpoint, structurally -/

section Mult44Structural

open Secp256k1 BalancedField StairLoan StairEndpointLoan44

private theorem ctlLayers_slotUnit (as bs cs : List Wire) (cin : Wire) :
    ∀ l ∈ ctlLayers as bs cs cin, StairSlotsLib.SlotUnit l := by
  induction as generalizing bs cs cin with
  | nil => simp [ctlLayers]
  | cons a as ih =>
      cases bs with
      | nil => simp [ctlLayers]
      | cons b bs =>
          cases cs with
          | nil => simp [ctlLayers]
          | cons c cs =>
              intro l hl
              simp only [ctlLayers, List.mem_cons] at hl
              rcases hl with rfl | hl
              · exact ⟨StairSlotsLib.majority_slots_le a b cin c,
                  StairSlotsLib.eraseCarry_slots_le a b cin c⟩
              · exact ih bs cs c l hl

private theorem tailProgramLoan44_slots_le (L : BalancedCircuit.Layout) (hw : L.Widths) :
    gateSlots (tailProgramLoan44 L) ≤ gateSlots (InverseTailC.program L) + 1672 := by
  have w := BalancedCleanup.widths L.toLayout hw
  have len := ctlLayers_length L.ylow L.low (L.carry.take 255) L.one
    (hw.2.1.trans w.1.symm) (by simp [List.length_take, hw.2.2, w.1])
  have ctl := StairSlotsLib.emitLoan_slots_le 44 roles44
    (ctlLayers L.ylow L.low (L.carry.take 255) L.one)
    (ctlTop (some L.sign) L.parity L.ylow L.low (L.carry.take 255) L.one)
    (by rw [len]; simp [List.length_take, hw.2.2])
    (ctlLayers_slotUnit _ _ _ _)
  rw [← compareChain_as_ctlSweep] at ctl
  have add := StairSlotsLib.mappedAddLoan_slots_le 44 roles44 (mappedRead L.y false) L.r
    (L.carry.take 255) L.sign (by simp [mappedRead_length, w.2.2.1, w.2.1])
    (by simp [List.length_take, hw.2.2, w.2.1]) (by simp [List.length_take, hw.2.2])
  have sub := StairSlotsLib.mappedSubLoan_some_slots_le 44 roles44 L.parity 256 p L.r
    (L.carry.take 255) L.one (by simp [mappedConstant_length, w.2.1])
    (by simp [List.length_take, hw.2.2, w.2.1]) (by simp [List.length_take, hw.2.2])
  simp only [tailProgramLoan44, decisionLoan44, compareLtLoan44, rawLoan44, signedAddLoan44,
    correctionLoan44, ctlLoan, InverseTailC.program, InverseTailC.decision, InverseTailC.raw,
    InverseTailC.correction, compareLt, signedAdd, addInPlace_eq_mapped,
    gateSlots_append] at ctl add sub ⊢
  omega

private theorem endHalfLoan44_false_slots_le :
    gateSlots (endHalfLoan44 false) ≤ gateSlots (Rolling1588Lifetime.endHalf false) + 1672 := by
  have tail := tailProgramLoan44_slots_le (Q6EndpointCell.ports base (base 2409))
    (Q6EndpointCell.ports_widths base (base 2409))
  simp only [endHalfLoan44, paddedLoan44, halfLoan44, tailBorrowedLoan44,
    Rolling1588Lifetime.endHalf, InverseEndpointWires.padded, InverseEndpointC.half,
    InverseTailC.borrowed, Bool.false_eq_true, if_false, gateSlots_append,
    rename_gateSlots] at tail ⊢
  omega

private theorem rawEndLoan44_false_slots_le :
    gateSlots (rawEndLoan44 false) ≤ gateSlots (Rolling1588Lifetime.rawEnd false) + 1672 := by
  have half := endHalfLoan44_false_slots_le
  rw [rawEndLoan44, ControlLoan1589.loanWindow_slots, SW.selW_slots,
    Rolling1588Lifetime.rawEnd, ControlLoan1589.loanWindow_slots, SW.selW_slots]
  omega

/-- LT6: LT19's 44-site multiplication endpoint costs at most 30,000 slots more
than the record endpoint (loose bound).  LT44 (replay budget): proved structurally
(three depth-44 loans, `14 + 14 + 10` slots per loaned layer) instead of evaluating
both programs in the kernel (133 s → < 1 s). -/
theorem mult44_slots_le :
    gateSlots (StairEndpointLoan44.endPacket760Loan44 false) ≤
      gateSlots (R2SqEp760.endPacket760 false) + 30000 := by
  have raw := rawEndLoan44_false_slots_le
  have fin : gateSlots (endPacket760Loan44 false) ≤
      gateSlots (R2SqEp760.endPacket760 false) + 1672 := by
    simpa only [endPacket760Loan44, endPacketLoan44, R2SqEp760.endPacket760,
      Rolling1588Lifetime.endPacket, rename_gateSlots] using raw
  omega

end Mult44Structural

theorem phaseBMove_slots : gateSlots phaseBMove = 176 := by
  decide +kernel

theorem phaseBReturn_slots : gateSlots phaseBReturn = 176 := by
  decide +kernel

end ECDSAAdd.Entrant.StairSlotsPlan

end
end Merge_StairSlotsV3Codec_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairSlotsRest_at_StairSideA` -/
section Merge_StairSlotsRest_at_StairSideA

/-!
# The two hosted kernel rests of CANON v3, generic in primitives and hosts

`entryRestOf p h` / `exitRestOf p h` are the bodies of
`StairConcreteAssembly.hostedEntryRest` / `hostedExitRest` (CANON 1719, v3.1:
the terminal clear lives in the terminal blocks) with the primitive
provider `p` and the host plan `h` as parameters.  Given `WalkFacts p c`,
`GroupFacts h c` and `BoundaryFacts h b`, their slot counts exceed the record
rests by at most `v3Plan.entryDelta c b` / `v3Plan.exitDelta c b`.
-/

section

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.StairSlotsPlan

open ECDSAAdd Arithmetic RecordedQuantum Challenge
open MappedCompressed DirectSkywalk Secp256k1 BalancedField Baselines

attribute [local irreducible] gateSlots

/-! ## Slot facts of groups and boundary programs -/

structure GroupFacts (h : StairHostsSchedule.HostPlan) (c : Costs) : Prop where
  group : ∀ (divide : Bool) (d first count : Nat), (d, first, count) ∈ v3Plan.groups →
    gateSlots (StairHostsSchedule.hostedGroup h divide d first count) ≤
      gateSlots (Rolling1588.groups divide first count) + c.groupRole * (d * count)

structure BoundaryFacts (h : StairHostsSchedule.HostPlan) (b : Boundary) : Prop where
  divEnd : gateSlots StairConcrete.bestLoans.divEndpoint ≤
    gateSlots (R2SqEp760.endPacket760 true) + b.divEnd
  multEnd : gateSlots (StairHostsSchedule.hostedEndpoint h false 68) ≤
    gateSlots (R2SqEp760.endPacket760 false) + b.multEnd
  canon : gateSlots StairConcrete.bestLoans.canon ≤
    gateSlots R2SqEp760.canon760 + b.canon
  center : gateSlots StairConcrete.bestLoans.center ≤
    gateSlots R2SqEp760.center760 + b.center

/-! ## The rests with parameters -/



/-! ## Shapes (each one rewrite, then the append/rename laws) -/





theorem entryFieldRecord_slots :
    gateSlots Rolling1588.entryFieldHosted =
      gateSlots StairSchedule.paritySetup + gateSlots StairSchedule.hostedX +
        gateSlots (Rolling1588.placedFirstPacket true) +
        gateSlots FourScratchWindow.clearProgram +
        gateSlots (Rolling1588.groups true 1 101) +
        gateSlots (R2SqEp760.endPacket760 true) + gateSlots HalfFieldOB5.copyN +
        gateSlots R2SqEp760.canon760 + gateSlots FourScratchWindow.unprefix +
        gateSlots StairSchedule.hostedX + gateSlots StairSchedule.paritySetup := by
  rw [Rolling1588.entryFieldHosted, ParityField1591.program,
    ParityHostTransport5.program, FrontierEntry1591Field.hosted,
    Rolling1588.entryField, Rolling1588.entryTail, StairSchedule.paritySetup,
    StairSchedule.hostedX]
  simp only [gateSlots_append, rename_gateSlots]
  omega

theorem exitFieldRecord_slots :
    gateSlots Rolling1588.exitFieldHosted =
      gateSlots StairSchedule.paritySetup + gateSlots StairSchedule.hostedX +
        gateSlots FourScratchWindow.clearProgram + gateSlots R2SqEp760.center760 +
        gateSlots HalfFieldOB5.copyN + gateSlots (R2SqEp760.endPacket760 false) +
        gateSlots (Rolling1588.groups false 1 101) +
        gateSlots FourScratchWindow.unprefix +
        gateSlots (Rolling1588.placedFirstPacket false) +
        gateSlots StairSchedule.hostedX + gateSlots StairSchedule.paritySetup := by
  rw [Rolling1588.exitFieldHosted, ParityField1591.program,
    ParityHostTransport5.program, FrontierEntry1591Field.hosted,
    Rolling1588.exitField, Rolling1588.exitHead, StairSchedule.paritySetup,
    StairSchedule.hostedX]
  simp only [gateSlots_append, rename_gateSlots]
  omega




theorem entryTailSuffix_slots (h : StairHostsSchedule.HostPlan) :
    gateSlots (StairHostsSchedule.entryTailSuffix h) =
      gateSlots (StairHostsSchedule.hostedGroup h true 43 100 2) +
        gateSlots StairConcrete.bestLoans.divEndpoint +
        gateSlots HalfFieldOB5.copyN + gateSlots StairConcrete.bestLoans.canon := by
  rw [StairHostsSchedule.entryTailSuffix]
  simp only [gateSlots_append, rename_gateSlots]

theorem exitHeadPrefix_slots (h : StairHostsSchedule.HostPlan) :
    gateSlots (StairHostsSchedule.exitHeadPrefix h) =
      gateSlots StairConcrete.bestLoans.center + gateSlots HalfFieldOB5.copyN +
        gateSlots (StairHostsSchedule.hostedEndpoint h false 68) +
        gateSlots (StairHostsSchedule.hostedGroup h false 43 100 2) := by
  rw [StairHostsSchedule.exitHeadPrefix]
  simp only [gateSlots_append]


/-! ## The two rest bounds -/

/-- LT47: slots of the two extra scratch-window programs of one kernel. -/
theorem window_slots :
    gateSlots FourScratchWindow.unprefix + gateSlots FourScratchWindow.clearProgram = 767 := by
  decide +kernel



end ECDSAAdd.Entrant.StairSlotsPlan

end
end Merge_StairSlotsRest_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairSqLoopB_at_StairSideA` -/
section Merge_StairSqLoopB_at_StairSideA

/-! # LT38 / U2b: hole-free B95 loop

Same construction as `StairSqLoopA` for the B loop `B95Research.loop`: the record's non-cached B loop
(`B95Research.plain_loop`) never touches the 89 hosts `ReorderedBSupportResearch.hosts`; the hole sites are renamed
onto the first 39 of `LowAccCarryDevelop.hosts88` for the whole loop.  The frame is the record's B-state frame
(`B95Research.frame`).  Cost: +98 Toffoli (= 95 + 3), same measurements. -/

section
open ECDSAAdd ECDSAAdd.Entrant ECDSAAdd.Arithmetic
namespace ECDSAAdd.Entrant.StairSqLoopB
open Arithmetic.CuccaroStreamedSquareWideLayout ControlLoan1589BFFold
 ReorderedBPrefixResearch InverseCarryDevelop ThirdSavedCarryDevelop ManyACarryDevelop
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] ECDSAAdd.run ECDSAAdd.wires









end ECDSAAdd.Entrant.StairSqLoopB

end

-- The non-cached loop never touches the 89 hosts.
section
open ECDSAAdd ECDSAAdd.Entrant ECDSAAdd.Arithmetic
namespace ECDSAAdd.Entrant.StairSqLoopB
open ReorderedBPrefixResearch
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] ECDSAAdd.wires



end ECDSAAdd.Entrant.StairSqLoopB

end

-- Counts, slots, physical, support of the non-cached loop.
section
open ECDSAAdd ECDSAAdd.Entrant ECDSAAdd.Arithmetic
namespace ECDSAAdd.Entrant.StairSqLoopB
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

section counts
attribute [local irreducible] ECDSAAdd.toffoliCount ECDSAAdd.measurementCount Challenge.gateSlots



end counts

section physical
attribute [local irreducible] GatePhysical ECDSAAdd.wires




end physical

section support
attribute [local irreducible] ECDSAAdd.wires



end support

end ECDSAAdd.Entrant.StairSqLoopB

end

-- Hole -> host assignment and the renamed loop.
section
open ECDSAAdd ECDSAAdd.Entrant ECDSAAdd.Arithmetic
namespace ECDSAAdd.Entrant.StairSqLoopB
open Arithmetic.CuccaroStreamedSquareWideLayout ControlLoan1589BFFold
 ReorderedBPrefixResearch InverseCarryDevelop ThirdSavedCarryDevelop ManyACarryDevelop
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] ECDSAAdd.run ECDSAAdd.wires





/-! K4-D (replay budget): the 39 holes as explicit intervals (no `poolWire` walks), the fold-pad facts
and host membership by symbolic lemmas, and one linear bit-mask duplicate scan for the `Nodup` part. -/
namespace K4DB





-- assemble.py: dropped ECDSAAdd.Entrant.StairSqLoopB.K4DB.holes_len
-- assemble.py: dropped ECDSAAdd.Entrant.StairSqLoopB.K4DB.nodupMask
-- assemble.py: dropped ECDSAAdd.Entrant.StairSqLoopB.K4DB.nodupMask_sound
end K4DB













end ECDSAAdd.Entrant.StairSqLoopB

end
end Merge_StairSqLoopB_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairSquareAssembly_at_StairSideA` -/
section Merge_StairSquareAssembly_at_StairSideA

/-! # LT40 U6: the hole-free square, assembled from new branches

The new square core is `coreN brC brB brA = brC ++ brB ++ brA`, where each new branch is run-equal at every
branch boundary (`BranchPre`) to the record's branch wrapper around a new body (`recBrC C'`, `recBrB B'`,
`recBrA A'`), and the new bodies satisfy the record's body contracts (`BodyCOK`, `BodyBOK`, `BodyAOK`).
From these named hypotheses:
* `coreN_correct` / `fastCoreN_correct`: the same conclusion as `SumSavedB95Core.core_correct` /
  `SumSavedB95Square.fastCore_correct`;
* `squareN_base`: the conclusion of `A161Generic.squareEntry_base` for the new square
  `squareN = place L0 (coreN …) ++ entryRH (k - delta)`, and `squareN_run_eq` (run-equal to the record square);
* `recBrB_correct`: the record's B wrapper is correct for every body satisfying `BodyBOK`.
-/

section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.StairSquareAssembly

open ECDSAAdd Arithmetic Arithmetic.CuccaroStreamedSquareWideLayout ControlledPointLayout Secp256k1
  ControlLoan1589BFFold CompressedPointDialog R2SqEp760 StairSquareContract

attribute [local irreducible] ECDSAAdd.run ECDSAAdd.wires





/-! ## The record's B wrapper is correct for every `BodyBOK` body -/



/-! ## The new core -/




private instance instFactLtNatOfNatP : Fact (1 < p) := ⟨by norm_num [p]⟩


/-! ## Generic (variable-layout) square chain

Everything heavy is proved for a variable `L`, exactly as in the record, and only instantiated at `L0`. -/








section Core






end Core

/-! ## Counts and physicality -/










/-! ## Field 12: hole freedom of the placed new core -/

/-- The wire map of `SquareCarryLoan719BF.place L0`. -/
def placeFn (x : Wire) : Wire :=
  ControlLoan1589Square.swap L0 (Prefix1590Square.swap L0 (PrefixFrontierSquare1591.swap L0
    (OwnDiagAll12PlacedQ7.swap L0 (OwnDiagAll12PlacedQ6.swap L0 (OwnQ5Square.swap L0
      (OwnQ4Square.swap L0 (OwnGuardSquare.swap L0 (OwnPlusSquare.swap L0
        (Square5Placement.blockPerm L0 202 x)))))))))

theorem placed_wires (P : Program) :
    wires (SquareCarryLoan719BF.place L0 P) = (wires P).image placeFn := by
  simp only [SquareCarryLoan719BF.place, renameProgram_support, Finset.image_image]
  rfl

theorem placeFn_inj : Function.Injective placeFn := by
  intro a b h
  unfold placeFn at h
  replace h := (ControlLoan1589Square.swap L0).injective h
  replace h := (Prefix1590Square.swap L0).injective h
  replace h := (PrefixFrontierSquare1591.swap L0).injective h
  replace h := (OwnDiagAll12PlacedQ7.swap L0).injective h
  replace h := (OwnDiagAll12PlacedQ6.swap L0).injective h
  replace h := (OwnQ5Square.swap L0).injective h
  replace h := (OwnQ4Square.swap L0).injective h
  replace h := (OwnGuardSquare.swap L0).injective h
  replace h := (OwnPlusSquare.swap L0).injective h
  exact (Square5Placement.blockPerm L0 202).injective h

theorem coreN_avoids (hs : List Wire) (brC brB brA : Program) (hC : ∀ q ∈ hs, q ∉ wires brC)
    (hB : ∀ q ∈ hs, q ∉ wires brB) (hA : ∀ q ∈ hs, q ∉ wires brA) :
    ∀ q ∈ hs, q ∉ wires (coreN brC brB brA) := by
  intro q hq hw
  simp only [coreN, wires_append, Finset.mem_union] at hw
  rcases hw with (h | h) | h
  · exact hC q hq h
  · exact hB q hq h
  · exact hA q hq h

/-! ## Layout selector (drop-in for `A161Generic.squareEntry L k` in generic-`L` statements) -/

def pointRegEqH : DecidableEq PointReg := by
  intro a b
  cases a
  cases b
  rename_i a0 a1 a2 b0 b1 b2
  exact decidable_of_iff (a0 = b0 ∧ a1 = b1 ∧ a2 = b2) (by simp only [PointReg.mk.injEq])

def pointAddEqH : DecidableEq PointAddLayout := by
  letI := pointRegEqH
  intro a b
  cases a
  cases b
  rename_i a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 b0 b1 b2 b3 b4 b5
    b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20
  exact decidable_of_iff (a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 ∧ a4 = b4 ∧ a5 = b5 ∧ a6 = b6 ∧ a7 = b7 ∧
    a8 = b8 ∧ a9 = b9 ∧ a10 = b10 ∧ a11 = b11 ∧ a12 = b12 ∧ a13 = b13 ∧ a14 = b14 ∧ a15 = b15 ∧
    a16 = b16 ∧ a17 = b17 ∧ a18 = b18 ∧ a19 = b19 ∧ a20 = b20) (by simp only [PointAddLayout.mk.injEq])

def layoutEqH : DecidableEq ControlledPointLayout := by
  letI := pointAddEqH
  intro a b
  cases a
  cases b
  rename_i a0 a1 a2 a3 a4 b0 b1 b2 b3 b4
  exact decidable_of_iff (a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 ∧ a4 = b4)
    (by simp only [ControlledPointLayout.mk.injEq])



section Select



end Select

end ECDSAAdd.Entrant.StairSquareAssembly

end
end Merge_StairSquareAssembly_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairSquareKernel26Square_at_StairSideA` -/
section Merge_StairSquareKernel26Square_at_StairSideA

/-! # LT39 K1–K3: branch-level run equalities for the kernel hosting (A, B, C branches of the record square)

* K1 `branchA_run_eq`  : `run (branchA2 ps L ext c B) = run (A161Low4Branch.branch L ext c B)`
* K2 `branchB_run_eq_of_frame` : `run (branchB2 ps L ext c B) = run (branchB L ext c B)` where
  `branchB L ext c B = ParkCopy.withLowK2P L ext c high (product.take 256) (bodySwap L ext B)`
  (the record's `B95PortResearch.branchBF760 L ext c` is `branchB` with `B := hostedSelectedBody …`, `branchBF760_eq`)
* K3 `branchC_run_eq`  : `run (branchC2 ps L ext c B) = run (SumSavedCBranch.branch L ext c B)`
The only new hypothesis is that the body avoids the hosted holes: `hB : ∀ ab ∈ ps, ab.1 ∉ wires B`.
Each comes with an `_of_frame` form (exit frame as hypothesis) and avoidance / counts / physicality / support. -/

open ECDSAAdd ECDSAAdd.Entrant ECDSAAdd.Arithmetic

namespace ECDSAAdd.Entrant.StairSquareKernel26
open Arithmetic.CuccaroStreamedSquareWideLayout StairSquareHolesCore

set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false






/-! ## layout facts -/

section Facts
variable (L : CuccaroStreamedSquareWideLayout) (hw : L.Widths)



theorem sum_count (q : Wire) : L.core.sum.count q≤(L.core.y++[L.core.sumCarry]).count q := by
  have h := (List.take_sublist 128 (L.core.y.drop 128)).count_le q
  have d := (List.drop_sublist 128 L.core.y).count_le q
  simp only [CuccaroStreamedSquareLayout.sum,CuccaroStreamedSquareLayout.high,List.count_append] at h ⊢
  omega






end Facts

section Branch

/-! ### K1: A branch -/







/-! ### K2: B branch -/






/-! ### K3: C branch -/







end Branch

end ECDSAAdd.Entrant.StairSquareKernel26
end Merge_StairSquareKernel26Square_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairSquareKernel26Contract_at_StairSideA` -/
section Merge_StairSquareKernel26Contract_at_StairSideA

/-! # LT39 → LT40 (U6): K1–K3 in the shapes of `StairSquareContract`

For a hole list `hs ⊆ holes39`, `psOf hs` are the kernel pairs (hole `ktmp[73..98]` = pool 725..750 ↦ host
`ktmp[2..27]` = pool 654..679) whose hole is in `hs`. The new branches `newBrC/newBrB/newBrA hs body` are the record
branch wrappers `recBrC/recBrB/recBrA body` with the kernel blocks `Q1`, `Q1c` renamed by `psOf hs`.

* `kC_run_eq`, `kA_run_eq` — exactly the contract shape (`BodyXOK body`, body avoids `hs`, `BranchPre t`).
* `kB_run_eq_of_frame` — the B branch needs the exit frame of `recBrB body` (the generic-body B correctness is U6's;
  the frame is its third component).
* `kX_avoids` — every member of `hs` (kernel holes AND the ktmp-tail holes 751..759, 761..764) is avoided.
* `kX_counts` (T, M and gate slots equal), `kX_physical`, `kX_support` (⊆ record wrapper ∪ `hostsK`). -/

open ECDSAAdd ECDSAAdd.Entrant ECDSAAdd.Arithmetic

namespace ECDSAAdd.Entrant.StairSquareKernel26C
open Arithmetic.CuccaroStreamedSquareWideLayout ControlledPointLayout StairSquareHolesCore StairSquareKernel26
  StairSquareContract

set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
attribute [local irreducible] ECDSAAdd.run ECDSAAdd.wires Baselines.layout

/-! ## generic facts (variable layout), instantiated below for the square -/

theorem sum_high (L : CuccaroStreamedSquareWideLayout) (s : State) (h : s.basis L.core.sumCarry=false) :
    regValue L.core.sum s.basis=regValue L.core.high s.basis := by
  simp [CuccaroStreamedSquareLayout.sum,regValue_append,regValue,h]

theorem low_sum_bound (L : CuccaroStreamedSquareWideLayout) (hw : L.Widths) (s : State)
    (h : s.basis L.core.sumCarry=false) : regValue L.core.low s.basis+regValue L.core.sum s.basis<2^129 := by
  have ab : regValue L.core.low s.basis<2^128 := by
    simpa [L.core.low_length hw.core] using regValue_lt L.core.low s.basis
  have bb : regValue L.core.high s.basis<2^128 := by
    simpa [L.core.high_length hw.core] using regValue_lt L.core.high s.basis
  rw [sum_high L s h]
  norm_num at ab bb ⊢
  omega







/-! ## the square instance -/














/-! ## run equalities (proofs first rewrite to the generic programs, so all unification is syntactic) -/




/-! ## avoidance (all of `hs`, kernel holes and tail holes) -/




/-! ## counts, physicality, support -/











end ECDSAAdd.Entrant.StairSquareKernel26C
end Merge_StairSquareKernel26Contract_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairSquareFinalControl_at_StairSideA` -/
section Merge_StairSquareFinalControl_at_StairSideA

/-! # LT40 U6: the new square never touches the control wire

`square_control` replaces the square conjunct of the record's `ControlSupportDevelop.genericN_control`
for the hosted program.  Program-side file: no field-12 site machinery is imported. -/

section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.StairSquareFinal

open ECDSAAdd Arithmetic ControlledPointLayout Secp256k1 CompressedPointDialog
  StairSquareContract StairSquareAssembly

attribute [local irreducible] ECDSAAdd.run ECDSAAdd.wires

/-! ## The control wire against pool wires, the placement and the body maps -/



theorem placeFn_control : placeFn L0.control = L0.control := by
  -- LT50 (replay budget): structural — every exchange of the placement is between pool wires, which
  -- avoid the control wire (`pool_ne_control`); `decide` walked the pool ≈ 420 times (18.7 s)
  have sw : ∀ a b : Nat, a < 2613 → b < 2613 →
      Equiv.swap (L0.core.poolWire a) (L0.core.poolWire b) L0.control = L0.control :=
    fun a b ha hb => Equiv.swap_apply_of_ne_of_ne (pool_ne_control a ha).symm (pool_ne_control b hb).symm
  have hb : ∀ n, n ≤ 202 → Square5Placement.blockPerm L0 n L0.control = L0.control := by
    intro n hn
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Square5Placement.blockPerm, Equiv.trans_apply, ih (by omega)]
      exact sw _ _ (by omega) (by omega)
  rw [placeFn, hb 202 (le_refl _),
    OwnPlusSquare.swap, sw 766 1530 (by norm_num) (by norm_num),
    OwnGuardSquare.swap, sw 765 1531 (by norm_num) (by norm_num),
    OwnQ4Square.swap, sw 767 1532 (by norm_num) (by norm_num),
    OwnQ5Square.swap, sw 770 1536 (by norm_num) (by norm_num),
    OwnDiagAll12PlacedQ6.swap, sw 1285 1537 (by norm_num) (by norm_num),
    OwnDiagAll12PlacedQ7.swap, sw 1286 1538 (by norm_num) (by norm_num),
    PrefixFrontierSquare1591.swap, sw 769 1539 (by norm_num) (by norm_num),
    Prefix1590Square.swap, sw 768 775 (by norm_num) (by norm_num),
    ControlLoan1589Square.swap, sw 718 907 (by norm_num) (by norm_num)]






/-! ## Record wrappers: wires = wrapper wires + the mapped body -/




/-! ## The record square's own branches (from the record's control lemma) -/



/-! ## The new square -/





end ECDSAAdd.Entrant.StairSquareFinal

end
end Merge_StairSquareFinalControl_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairTerminalV3_at_StairSideA` -/
section Merge_StairTerminalV3_at_StairSideA

/-!
# CANON v3 terminal blocks (LT14 audit defects D, E, F)

In the record, the terminal integer blocks run in the phase context
(`Rolling1588Lifetime.phaseHost`) on the record walk rails:

* division, end of `Six505.stackForward6 true`:
  `Six505.merged6 ++ Six505.packP true ++ ForwardSixPlacement.after true`,
  followed (in `firstPhase`) by `skywalkArithmeticClear base`;
* multiplication, start of `lastXN`: `skywalkArithmeticClear base`, then the
  head of `InverseFive23.stackReverse15 true`:
  `renameProgram (OB5.sig 511) tickR ++
   renameProgram (OB5.sig 510) (Rolling1588.unpackAtTick true 510 ++ InverseFive23.candidate15)`.

In the staircase they run inside the borrowed field tail, right after the moved
ticks `500 .. 504` (division) and right before the moved unticks `505 .. 500`
(multiplication).  `terminalPerm` is the one relabelling that makes them correct
there.  It is a product of 22 disjoint exchanges:

* the record rail-`b` bits `base (770 + k)`, `k < 20`, go to the moved rail-`b`
  sites `StairPhysicalLayout.bSite k` (= `segMap 500 505 (770 + k)`, defect D);
* letter `g 511` (`base 511`) goes to its field-tail label `base 2409`, whose
  kernel image is `base 511`, the record's wire (defect E);
* history `s 510` (`base 1543` after `OB5.sig 510`) goes to the raw field-tail
  label `base 1797`, whose kernel image is `base 1543` (field-tail `base 1543`
  would be the old omission pool 769);
* every other wire (letters `500 .. 510`, the a-word bits `512`, `513`, the
  bank bit `514`, the sig-placed histories `s 500 .. s 509`) keeps its label:
  for them the field-tail label already has the record's kernel image and is
  the moved walk's own site.

The terminal rail clear (defect F) is part of the relabelled blocks: it runs at
the end of `forwardTerminalV3` (after `SegLast`) and at the start of
`reverseTerminalV3` (before `RSegLast`), in moved coordinates; the copies in
`StairSchedule.firstPhase`, `StairSchedule.lastXN`,
`StairHostsSchedule.lastXN` and `StairConcreteAssembly.hostedEntryRest` must be
deleted.  The record's own phases (`Rolling1588TickGap.firstPhase false`,
`InverseFive23.lastPhase15 false`) are unchanged.
-/

section

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.StairTerminalV3

open ECDSAAdd Arithmetic MappedCompressed

/-! ## The relabelling -/




/-! ## Record blocks and the v3 programs -/









/-! ## Helpers -/

theorem renameProgram_append' (f : Wire → Wire) (a b : Program) :
    renameProgram f (a ++ b) = renameProgram f a ++ renameProgram f b := by
  simp only [renameProgram, List.map_append]





/-! ## Exact counts (δT = 0, δM = 0 against the record terminal blocks) -/
















/-! ## Physicality -/





/-! ## Exact supports of the two large record blocks (block by block) -/

/-! ## K4-D (replay budget): one linear pass over the instructions

`decide` on `wires P ⊆ S` / `∀ x ∈ wires P, …` evaluates the `Finset` unions of `wires P` (quadratic);
`K4DT.allK c P` checks `c` on every wire of every instruction once, and `allK_sound` turns it into the
`wires P` statement for a variable program. -/
theorem mem_wires_flatten {q : Wire} :
    ∀ (Ps : List Program), q ∈ wires Ps.flatten → ∃ P ∈ Ps, q ∈ wires P
  | [], h => by simp [wires] at h
  | P :: Ps, h => by
      rw [List.flatten_cons, wires_append, Finset.mem_union] at h
      rcases h with h | h
      · exact ⟨P, by simp, h⟩
      · obtain ⟨Q, hQ, hq⟩ := mem_wires_flatten Ps h
        exact ⟨Q, by simp [hQ], hq⟩




/-! ## Exact counts (δT = 0, δM = 0 against the record terminal blocks) -/
















/-! ## Physicality -/





/-! ## Exact supports of the two large record blocks (block by block) -/



/- Record labels of `InverseFive23.candidate15` (before `OB5.sig 510`). -/
namespace K4DT








end K4DT





/-- Record labels of `InverseFive23.candidate15` (before `OB5.sig 510`). -/
def cand15Sites : List Wire :=
  (List.range' 505 10).map base ++ (List.range' 770 20).map base ++
    (List.range' 1534 5).map base

-- assemble.py: dropped ECDSAAdd.Entrant.StairTerminalV3.K4DT.c15B
-- assemble.py: dropped ECDSAAdd.Entrant.StairTerminalV3.K4DT.c15_mem
/-! ## Support and avoidance -/






/-! ## LT50 (replay budget): kernel-fast form of `TermOK`

`decide` on `TermOK` walked the pool for every placement and scanned the 2,318-element caller list
and the 1,600-element arena (≈ 0.3 s per wire).  `termOKB` uses the closed-form placements of
`StairPlaceFast`, interval tests and literal exchanges; `termOK_of_B` is its soundness. -/




















/-! ## Placement of the relabelling -/





/-! ## Run-level transport (the replay form for the field-2 chain) -/






end ECDSAAdd.Entrant.StairTerminalV3

end
end Merge_StairTerminalV3_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairField2V3ExitTermRecord_at_StairSideA` -/
section Merge_StairField2V3ExitTermRecord_at_StairSideA

/-!
# Terminal round trip in record coordinates (LT24, field 2 exit, obligation 3(b))

The record terminal blocks, with the record terminal clear on both sides
(`StairTerminalV3.forwardRecord` / `reverseRecord`), followed by the record
untick `505` (`step505`), undo each other on every state of the record
trajectory at tick 505:

`run (reverseRecord ++ step505) a (run forwardRecord c ρ) = ρ`,
`ρ = run (Rolling1588TickGap.forward true 1 504) m s1`, `s1` a stage-1 state.

Forward side: the record's whole-walk `stackForward = regularForward 1 511`.
Reverse side: the record's head-level replacements are chained
(`TerminalFive` → `InverseFour15` → `tickMR8` → regular unticks), then
`reverse_gen 505 7` and `regularReverse_roundtrip`.  No program run is
evaluated; every state is a variable.
-/

section

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.StairExitLT24Term

open ECDSAAdd Arithmetic MappedCompressed Secp256k1 OB5
open Rolling1588.Integer

attribute [local irreducible] run wires toffoliCount measurementCount Challenge.gateSlots Rolling1588.forward Rolling1588.reverse Rolling1588.Integer.forward

/-! ## Generic helpers -/

theorem run_congr_append (A A' B : Program) (s : State)
    (h : ∀ r, run A r s = run A' r s) (hc : measurementCount A = measurementCount A')
    (r : List Bool) : run (A ++ B) r s = run (A' ++ B) r s := by
  rw [run_append, run_append, hc, h]


theorem regularForward_add (w : Nat → Wire) (isA : Bool) :
    ∀ (n k i : Nat), regularForward w isA i (n + k) =
      regularForward w isA i n ++ regularForward w isA (i + n) k
  | 0, k, i => by simp [regularForward]
  | n + 1, k, i => by
      rw [show n + 1 + k = (n + k) + 1 by omega]
      simp only [regularForward]
      rw [regularForward_add w isA n k (i + 1), show i + 1 + n = i + (n + 1) by omega]
      simp only [List.append_assoc]

/-! ## Forward side -/






/-! ## Reverse side: program shapes and counts -/



abbrev Q2 : Program := renameProgram (sig 506) (W.ReverseCarry.compactReceiverTick base 506)



theorem PE3 : Rolling1588.Integer.reverse true 505 6 = ((Y ++ Z2) ++ Q2) ++ step505 := by
  -- K4-A (replay budget): definitional unfolding (the `decide` compared every gate, 0.9 s)
  rfl

/-! K4-A (replay budget): the three count equations share their blocks; each block is
counted once, and the two terminal candidates come from their recorded resources. -/


theorem mcZ1_k4a : measurementCount Z1 = 9 := by
  decide +kernel


-- assemble.py: dropped ECDSAAdd.Entrant.StairExitLT24Term.mcQ2_k4a
theorem cZ : measurementCount Z1 = measurementCount Y := by
  rw [mcZ1_k4a, mcY_k4a]



/-! ## Reverse side: the `tickMR8` block (copied from the record's
`Rolling1588.Integer.stackReverse510_run`, head part `key`) -/

theorem key510 (x : Nat) (hx0 : 0 < x) (hx : x < p) (a u : State)
    (stage : Rolling1588.Integer.Stage base true x p 508 a.basis) (r2 : List Bool)
    (hu : ∀ q ∈ skywalkPoolWires base, u.basis q =
      (run (((W.repairedTick base 508 ++ W.repairedTick base 509) ++ W.repairedTick base 510) ++
        Rolling1588.Integer.packAfter base true 510) r2 a).basis q)
    (r : List Bool) :
    run Z1 r (pullState (sig 510) u) = run Y r (pullState (sig 510) u) := by
  obtain ⟨hp0,hpo,hp,cop⟩ := StackOB5.prime_facts x hx0 hx
  have hgap : p+2^32 ≤ 2^256 := by norm_num [p]
  have pool : ∀ q∈sitesT8,q∈(skywalkPoolWires base).toFinset :=
    fun q hq => List.mem_toFinset.mpr (sitesT8_pool q hq)
  have dec : wires (Rolling1588.Integer.decodeBefore base true 510)⊆(skywalkPoolWires base).toFinset := by
    have d := (History5.pack_support5 base 510 (by omega)).2.trans (History5.integerSites5_pool base)
    rw [←Rolling1588.Integer.decodeBefore_support_eq base true 510] at d
    exact d
  have hB : wires (Rolling1588.Integer.decodeBefore base true 510 ++ tickMR8)⊆(skywalkPoolWires base).toFinset := by
    rw [wires_append,Finset.union_subset_iff]
    exact ⟨dec,fun q hq => pool q (List.mem_toFinset.mp (tickMR8_wires hq))⟩
  have u10 := Rolling1588.Integer.untick_pool base true base_pool_nodup 510 (by omega)
  have u9 := Rolling1588.Integer.untick_pool base true base_pool_nodup 509 (by omega)
  rw [Rolling1588.Integer.decode509 true,List.nil_append] at u9
  have u8 := Rolling1588.Integer.untick_pool base true base_pool_nodup 508 (by omega)
  rw [Rolling1588.Integer.decode508 true,List.nil_append] at u8
  have hO : wires (Rolling1588.Integer.decodeBefore base true 510 ++ ((W.ReverseCarry.compactReceiverTick base 510 ++
      W.ReverseCarry.compactReceiverTick base 509) ++
      W.ReverseCarry.compactReceiverTick base 508))⊆(skywalkPoolWires base).toFinset := by
    rw [←List.append_assoc,←List.append_assoc,wires_append,wires_append,Finset.union_subset_iff,
      Finset.union_subset_iff]
    exact ⟨⟨u10,u9⟩,u8⟩
  have inner (r : List Bool) :
      run (Rolling1588.Integer.decodeBefore base true 510 ++ tickMR8) r u=
        run (Rolling1588.Integer.decodeBefore base true 510 ++ ((W.ReverseCarry.compactReceiverTick base 510 ++
          W.ReverseCarry.compactReceiverTick base 509) ++
          W.ReverseCarry.compactReceiverTick base 508)) r u :=
    Stack5.local_replace _ _ _ hB hO u _ r r
      (fun q hq => hu q (List.mem_toFinset.mp hq))
      (Rolling1588.Integer.blockN_eq_new true x hx0 hx a stage r2 r)
  have s9 := (Rolling1588.Integer.step_spec base true base_pool_nodup StackOB5.historyAbove x p 508 hp0 hx0 hpo hp hgap hx
    cop (by omega) a [] stage).2
  simp only [Rolling1588.Integer.pack508 true,List.append_nil] at s9
  obtain ⟨b8,hb8⟩ : ∃ b8 : State,run (W.repairedTick base 508) [] a=b8 := ⟨_,rfl⟩
  rw [hb8] at s9
  have s10 := (Rolling1588.Integer.step_spec base true base_pool_nodup StackOB5.historyAbove x p 509 hp0 hx0 hpo hp hgap hx
    cop (by omega) b8 [] s9).2
  simp only [Rolling1588.Integer.pack509 true,List.append_nil] at s10
  obtain ⟨b9,hb9⟩ : ∃ b9 : State,run (W.repairedTick base 509) [] b8=b9 := ⟨_,rfl⟩
  rw [hb9] at s10
  have rawE : run (((W.repairedTick base 508 ++ W.repairedTick base 509) ++ W.repairedTick base 510) ++
      Rolling1588.Integer.packAfter base true 510) [] a=
        run (W.repairedTick base 510 ++ Rolling1588.Integer.packAfter base true 510) [] b9 := by
    rw [←hb9,←hb8]
    simp only [List.append_assoc,run_append,List.take_nil,List.drop_nil]
  have hu' : ∀ q∈skywalkPoolWires base,
      u.basis q=(run (W.repairedTick base 510 ++ Rolling1588.Integer.packAfter base true 510) [] b9).basis q := by
    intro q hq
    rw [hu q hq,←rawE]
    exact congrFun (run_basis_records _ a a r2 [] rfl) q
  have z10 := Rolling1588.Integer.stage_zero true x 510 (by omega) b9.basis s10
  have z9 := Rolling1588.Integer.stage_zero true x 509 (by omega) b8.basis s9
  have c9 := Rolling1588.Integer.stage_zero_gen true x 508 509 (by omega) (by omega) a.basis stage
  have c10 := Rolling1588.Integer.stage_zero_gen true x 508 510 (by omega) (by omega) a.basis stage
  have rt10 (r1 : List Bool) := Rolling1588.Integer.oneStep_roundtrip base true base_pool_nodup x p 510 hp0 hx0 hpo hp hgap hx
    cop (by omega) b9 s10 [] r1
  have rt9 (r1 : List Bool) := Rolling1588.Integer.oneStep_roundtrip base true base_pool_nodup x p 509 hp0 hx0 hpo hp hgap hx
    cop (by omega) b8 s9 [] r1
  simp only [Rolling1588.Integer.decode509 true,Rolling1588.Integer.pack509 true,List.nil_append,List.append_nil,hb9] at rt9
  have rt8 (r1 : List Bool) := Rolling1588.Integer.oneStep_roundtrip base true base_pool_nodup x p 508 hp0 hx0 hpo hp hgap hx
    cop (by omega) a stage [] r1
  simp only [Rolling1588.Integer.decode508 true,Rolling1588.Integer.pack508 true,List.nil_append,List.append_nil,hb8] at rt8
  have rn10 := (renameProgram_counts (sig 510)
    (Rolling1588.Integer.decodeBefore base true 510 ++ W.ReverseCarry.compactReceiverTick base 510)).2
  have rn9 := (renameProgram_counts (sig 509) (W.ReverseCarry.compactReceiverTick base 509)).2
  show run (renameProgram (sig 510) (Rolling1588.Integer.decodeBefore base true 510 ++ tickMR8)) r (pullState (sig 510) u)=
        run ((renameProgram (sig 510) (Rolling1588.Integer.decodeBefore base true 510 ++
            W.ReverseCarry.compactReceiverTick base 510) ++
          renameProgram (sig 509) (W.ReverseCarry.compactReceiverTick base 509)) ++
          renameProgram (sig 508) (W.ReverseCarry.compactReceiverTick base 508)) r
          (pullState (sig 510) u)
  rw [OB5.run_rename 510 (by omega),inner r]
  have e : Rolling1588.Integer.decodeBefore base true 510 ++ ((W.ReverseCarry.compactReceiverTick base 510 ++
      W.ReverseCarry.compactReceiverTick base 509) ++ W.ReverseCarry.compactReceiverTick base 508)=
      ((Rolling1588.Integer.decodeBefore base true 510 ++ W.ReverseCarry.compactReceiverTick base 510) ++
        W.ReverseCarry.compactReceiverTick base 509) ++ W.ReverseCarry.compactReceiverTick base 508 := by
    simp only [List.append_assoc]
  rw [e,Rolling1588.Integer.run_append3,Rolling1588.Integer.run_append3,rn10,rn9]
  obtain ⟨r1,hr1⟩ : ∃ r1 : List Bool,r.take (measurementCount (Rolling1588.Integer.decodeBefore base true 510 ++
    W.ReverseCarry.compactReceiverTick base 510))=r1 := ⟨_,rfl⟩
  obtain ⟨r3,hr3⟩ : ∃ r3 : List Bool,(r.drop (measurementCount (Rolling1588.Integer.decodeBefore base true 510 ++
    W.ReverseCarry.compactReceiverTick base 510))).take
      (measurementCount (W.ReverseCarry.compactReceiverTick base 509))=r3 := ⟨_,rfl⟩
  obtain ⟨r5,hr5⟩ : ∃ r5 : List Bool,r.drop (measurementCount (Rolling1588.Integer.decodeBefore base true 510 ++
    W.ReverseCarry.compactReceiverTick base 510)+
      measurementCount (W.ReverseCarry.compactReceiverTick base 509))=r5 := ⟨_,rfl⟩
  rw [hr1,hr3,hr5,OB5.run_rename 510 (by omega)]
  have a1 := OB5.pool_agree _ u10 r1 u _ hu'
  rw [rt10 r1] at a1
  have a2 := OB5.pool_agree _ u9 r3 _ _ a1
  rw [rt9 r3] at a2
  have a3 := OB5.pool_agree _ u8 r5 _ _ a2
  rw [rt8 r5] at a3
  have v1c : (run (Rolling1588.Integer.decodeBefore base true 510 ++ W.ReverseCarry.compactReceiverTick base 510) r1 u).basis
      (base (1028+510))=false :=
    (a1 _ (OB5.base_pool _ (by omega))).trans z10.1
  have v1d : 257 ≤ 510 → (run (Rolling1588.Integer.decodeBefore base true 510 ++ W.ReverseCarry.compactReceiverTick base 510) r1 u).basis
      (base (2053-510))=false :=
    fun big => (a1 _ (OB5.base_pool _ (by omega))).trans (z10.2 big)
  rw [←OB5.pull_step 510 (by omega) _ v1c v1d,OB5.run_rename 509 (by omega)]
  have v2c : (run (W.ReverseCarry.compactReceiverTick base 509) r3
      (run (Rolling1588.Integer.decodeBefore base true 510 ++ W.ReverseCarry.compactReceiverTick base 510) r1 u)).basis
      (base (1028+509))=false :=
    (a2 _ (OB5.base_pool _ (by omega))).trans z9.1
  have v2d : 257 ≤ 509 → (run (W.ReverseCarry.compactReceiverTick base 509) r3
      (run (Rolling1588.Integer.decodeBefore base true 510 ++ W.ReverseCarry.compactReceiverTick base 510) r1 u)).basis
      (base (2053-509))=false :=
    fun big => (a2 _ (OB5.base_pool _ (by omega))).trans (z9.2 big)
  rw [←OB5.pull_step 509 (by omega) _ v2c v2d,OB5.run_rename 508 (by omega)]
  have p9 := OB5.pull_step 509 (by omega) _
    ((a3 _ (OB5.base_pool _ (by omega))).trans c9.1)
    (fun big => (a3 _ (OB5.base_pool _ (by omega))).trans (c9.2 big))
  have p10 := OB5.pull_step 510 (by omega) _
    ((a3 _ (OB5.base_pool _ (by omega))).trans c10.1)
    (fun big => (a3 _ (OB5.base_pool _ (by omega))).trans (c10.2 big))
  exact (p9.trans p10).symm

/-! ## Reverse side: the regular forward split at 505 / 506 / 507 -/



theorem split508 : Rolling1588.Integer.regularForward base true 1 510 =
    Rolling1588.Integer.regularForward base true 1 507 ++
      (((W.repairedTick base 508 ++ W.repairedTick base 509) ++ W.repairedTick base 510) ++
        Rolling1588.Integer.packAfter base true 510) := by
  rw [Rolling1588.Integer.regularForward_snoc base true 1 509,show (1:Nat)+509=510 from rfl,
    Rolling1588.Integer.regularForward_snoc base true 1 508,show (1:Nat)+508=509 from rfl,
    Rolling1588.Integer.regularForward_snoc base true 1 507,show (1:Nat)+507=508 from rfl,
    Rolling1588.Integer.pack508 true,Rolling1588.Integer.pack509 true]
  simp only [List.append_assoc,List.append_nil]


theorem agree_split (u s1 : State) (M : List Bool) (A B : Program)
    (h : Rolling1588.Integer.regularForward base true 1 510 = A ++ B)
    (hu : ∀ q ∈ skywalkPoolWires base,
      u.basis q = (run (Rolling1588.Integer.regularForward base true 1 510) M s1).basis q) :
    ∀ q ∈ skywalkPoolWires base, u.basis q =
      (run B (M.drop (measurementCount A)) (run A (M.take (measurementCount A)) s1)).basis q := by
  intro q hq
  rw [hu q hq, h, run_append]

/-! ## Reverse side: the head chain -/


/-! ## Reverse side: assembly -/


/-! ## The record terminal round trip -/

theorem clear_count : measurementCount (skywalkArithmeticClear base) = 0 := by
  decide +kernel



/-! ## From any tick `i ≤ 505` (the record part of `closeRef ∘ refJ0 = id`) -/





end ECDSAAdd.Entrant.StairExitLT24Term

end
end Merge_StairField2V3ExitTermRecord_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairField2V3ExitTermCarryB_at_StairSideA` -/
section Merge_StairField2V3ExitTermCarryB_at_StairSideA

/-!
# Carry cleanliness on the record trajectory around tick 505 (LT24)

The moved untick 505 of the terminal row keeps its carry ancillas on the moved
c-rail (`cSite 0 .. 4`), while the record blocks relabelled by `terminalPerm` keep
theirs at the record carry bits `base 1540 .. 1544`.  The two programs agree
because both sets of carries are clean at the junction.  Record side: the
record `Stage` has a zero carry block (`regValue (wireBlock base 1540 257) = 0`),
both at tick 505 (`ρ`) and after the record reverse terminal blocks (stage 506).
-/

section

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.StairExitLT24Term

open ECDSAAdd Arithmetic MappedCompressed Secp256k1 OB5
open Rolling1588.Integer

attribute [local irreducible] run wires toffoliCount measurementCount Challenge.gateSlots Rolling1588.forward Rolling1588.reverse Rolling1588.Integer.forward


theorem PE4 : (Y ++ Z2) ++ Q2 = Rolling1588.Integer.reverse true 506 5 := by
  decide +kernel

end ECDSAAdd.Entrant.StairExitLT24Term

end
end Merge_StairField2V3ExitTermCarryB_at_StairSideA

/-! ### FlipSwap: the controlled register swap when the two low bits differ -/
section Merge_FlipSwap_at_StairSideA0

set_option autoImplicit false
set_option linter.unusedSimpArgs false


namespace ECDSAAdd.Entrant.FlipSwap

open ECDSAAdd Arithmetic RecordedQuantum Challenge

theorem run_app0 (P Q : Program) (h : measurementCount P = 0) (s : State) :
    run (P ++ Q) [] s = run Q [] (run P [] s) := by
  rw [run_append, h]
  rfl

/-- Controlled swap of two registers whose low bits differ: after the first copy the low source
bit is one, so the low pair's Toffoli is a CX from the control. -/
def flipSwap (c : Wire) (a b : List Wire) : Program :=
  copyRegister none b a ++ (b.take 1).map (fun t => Instr.CX c t) ++
    copyRegister (some c) (a.drop 1) (b.drop 1) ++ copyRegister none b a

theorem flipSwap_cons (c x y : Wire) (a b : List Wire) :
    flipSwap c (x :: a) (y :: b) =
      ([Instr.CX y x] ++ copyRegister none b a) ++ ([Instr.CX c y] ++
        (copyRegister (some c) a b ++ ([Instr.CX y x] ++ copyRegister none b a))) := by
  simp [flipSwap, copyRegister, copyGate, List.append_assoc]

theorem swap_cons (c x y : Wire) (a b : List Wire) :
    swapRegisters c (x :: a) (y :: b) =
      ([Instr.CX y x] ++ copyRegister none b a) ++ ([Instr.CCX c x y] ++
        (copyRegister (some c) a b ++ ([Instr.CX y x] ++ copyRegister none b a))) := by
  simp [swapRegisters, copyRegister, copyGate, List.append_assoc]

theorem copy_meas (ctl : Option Wire) :
    ∀ (a b : List Wire), measurementCount (copyRegister ctl a b) = 0
  | [], _ => by simp [copyRegister, measurementCount]
  | _ :: _, [] => by simp [copyRegister, measurementCount]
  | x :: a, y :: b => by
      cases ctl <;> simp [copyRegister, copyGate, measurementCount, copy_meas _ a b]

theorem flipSwap_meas (c : Wire) (a b : List Wire) : measurementCount (flipSwap c a b) = 0 := by
  cases b <;> simp [flipSwap, measurementCount, copy_meas]

theorem copy_frame (ctl : Option Wire) (w : Wire) :
    ∀ (a b : List Wire), w ∉ b → ∀ (m : List Bool) (s : State),
      (run (copyRegister ctl a b) m s).basis w = s.basis w
  | [], _, _, m, s => by simp [copyRegister, run]
  | _ :: _, [], _, m, s => by simp [copyRegister, run]
  | x :: a, y :: b, hw, m, s => by
      have hy : w ≠ y := fun e => hw (by simp [e])
      have hb : w ∉ b := fun h => hw (List.mem_cons_of_mem _ h)
      cases ctl <;> simp only [copyRegister, copyGate, List.cons_append, List.nil_append, run] <;>
        rw [copy_frame _ w a b hb] <;> simp [writeBit, Function.update, hy]

/-- On complementary low bits the CX form runs as the controlled swap. -/
theorem flipSwap_run (c x y : Wire) (a b : List Wire) (hxa : x ∉ a) (s : State)
    (hne : s.basis x ≠ s.basis y) :
    run (flipSwap c (x :: a) (y :: b)) [] s = run (swapRegisters c (x :: a) (y :: b)) [] s := by
  have h0 : measurementCount ([Instr.CX y x] ++ copyRegister none b a) = 0 := by
    simp [measurementCount, copy_meas]
  rw [flipSwap_cons, swap_cons, run_app0 _ _ h0, run_app0 _ _ h0]
  have htx : (run ([Instr.CX y x] ++ copyRegister none b a) [] s).basis x = true := by
    rw [run_app0 _ _ (by simp [measurementCount]), copy_frame none x b a hxa]
    simp only [run, writeBit, Function.update_self]
    revert hne
    cases s.basis x <;> cases s.basis y <;> simp
  generalize run ([Instr.CX y x] ++ copyRegister none b a) [] s = t at htx ⊢
  simp only [List.singleton_append, run, htx, Bool.and_true]

theorem flipSwap_toffoli (c x y : Wire) (a b : List Wire) (hlen : a.length = b.length) :
    toffoliCount (flipSwap c (x :: a) (y :: b)) = a.length := by
  have h1 := (copyRegister_counts none b a hlen.symm).1
  have h2 := (copyRegister_counts (some c) a b hlen).1
  rw [flipSwap_cons]
  simp only [toffoliCount_append, h1, h2]
  simp [toffoliCount]

theorem flipSwap_slots (c x y : Wire) (a b : List Wire) :
    gateSlots (flipSwap c (x :: a) (y :: b)) = gateSlots (swapRegisters c (x :: a) (y :: b)) := by
  rw [flipSwap_cons, swap_cons]
  simp [gateSlots, instructionSlots]

theorem flipSwap_wires (c x y : Wire) (a b : List Wire) :
    wires (flipSwap c (x :: a) (y :: b)) ⊆ wires (swapRegisters c (x :: a) (y :: b)) := by
  rw [flipSwap_cons, swap_cons]
  intro q hq
  simp only [wires_append, Finset.mem_union] at hq ⊢
  simp [wires, Instr.wires] at hq ⊢
  tauto

theorem flipSwap_physical (c x y : Wire) (a b : List Wire)
    (h : GatePhysical (swapRegisters c (x :: a) (y :: b))) :
    GatePhysical (flipSwap c (x :: a) (y :: b)) := by
  rw [swap_cons] at h
  rw [flipSwap_cons]
  simp only [gatePhysical_append] at h ⊢
  refine ⟨h.1, ?_, h.2.2⟩
  have hc : c ≠ y := (h.2.1 _ (List.mem_singleton_self _)).1
  intro i hi
  rw [List.mem_singleton] at hi
  subst hi
  exact hc

/-- The controlled swap keeps two complementary low bits complementary. -/
theorem swap_low_ne (c x y : Wire) (a b : List Wire) (hlen : a.length = b.length)
    (hnd : (c :: ((x :: a) ++ (y :: b))).Nodup) (s : State) (hne : s.basis x ≠ s.basis y) :
    (run (swapRegisters c (x :: a) (y :: b)) [] s).basis x ≠
      (run (swapRegisters c (x :: a) (y :: b)) [] s).basis y := by
  have h := swapRegisters_correct c (x :: a) (y :: b) (by simp [hlen]) hnd s []
  have e1 := congrArg (· % 2) h.2.2.1
  have e2 := congrArg (· % 2) h.2.2.2
  simp only [regValue, List.foldr_cons] at e1 e2
  revert e1 e2 hne
  cases (run (swapRegisters c (x :: a) (y :: b)) [] s).basis x <;>
    cases (run (swapRegisters c (x :: a) (y :: b)) [] s).basis y <;>
    cases s.basis c <;> cases s.basis x <;> cases s.basis y <;> simp

/-- A program without measurements ignores the record. -/
theorem run_noMeas (P : Program) (h : measurementCount P = 0) (m : List Bool) (s : State) :
    run P m s = run P [] s := by
  rw [← run_take P m s, h, List.take_zero]

/-- Low bits of two signed words whose values have odd sum differ. -/
theorem low_ne (x y : Wire) (a b : List Wire) (s : BasisState) (A B : Int)
    (ha : signedRegValue (x :: a) s = A) (hb : signedRegValue (y :: b) s = B)
    (hodd : (A + B) % 2 = 1) : s x ≠ s y := by
  have ex := signedRegValue_even_iff x a s
  have ey := signedRegValue_even_iff y b s
  rw [ha] at ex
  rw [hb] at ey
  intro e
  cases hx : s x
  · have h1 := ex.mpr hx
    have h2 := ey.mpr (e ▸ hx)
    omega
  · have hy : s y = true := e ▸ hx
    have h1 : ¬ A % 2 = 0 := fun h => by simp [ex.mp h] at hx
    have h2 : ¬ B % 2 = 0 := fun h => by simp [ey.mp h] at hy
    omega

theorem realRails_odd (x p i : Nat) (hp0 : 0 < p) (hodd : p % 2 = 1) :
    ((StairBridgeDomain.realRails x p i).a + (StairBridgeDomain.realRails x p i).b) % 2 = 1 := by
  obtain ⟨G, S, encoded⟩ :=
    SkywalkTrace.iter_encoded i false false (SkywalkNat.init x p) hp0 hodd
  change StairBridgeDomain.realRails x p i =
    SkywalkRails.encode G S ((StairBridgeDomain.realNatState x p i).u : Int)
      ((StairBridgeDomain.realNatState x p i).v : Int) at encoded
  have hv := (SkywalkNat.iter_valid i (SkywalkNat.init x p) hp0 hodd).2.1
  change (StairBridgeDomain.realNatState x p i).v % 2 = 1 at hv
  rw [encoded]
  exact SkywalkRails.encode_odd_sum G S _ _ (by omega)

theorem reg_cons (f : Nat → Wire) (n : Nat) :
    StairCodec.reg f (n + 1) = f 0 :: StairCodec.reg (fun k => f (k + 1)) n := by
  simp [StairCodec.reg, List.range_succ_eq_map, List.map_map, Function.comp_def]

theorem reg_cons' (f : Nat → Wire) (B : Nat) (hB : 0 < B) :
    StairCodec.reg f B = f 0 :: StairCodec.reg (fun k => f (k + 1)) (B - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, B = n + 1 := ⟨B - 1, by omega⟩
  simpa using reg_cons f n

theorem flipSwap_slots_eq (c : Wire) (a b : List Wire) (hlen : a.length = b.length) :
    gateSlots (flipSwap c a b) = gateSlots (swapRegisters c a b) := by
  cases a with
  | nil => cases b with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons x a => cases b with
    | nil => simp at hlen
    | cons y b => exact flipSwap_slots c x y a b

theorem flipSwap_wires_sub (c : Wire) (a b : List Wire) (hlen : a.length = b.length) :
    wires (flipSwap c a b) ⊆ wires (swapRegisters c a b) := by
  cases a with
  | nil => cases b with
    | nil => exact fun _ h => h
    | cons _ _ => simp at hlen
  | cons x a => cases b with
    | nil => simp at hlen
    | cons y b => exact flipSwap_wires c x y a b

theorem flipSwap_physical' (c : Wire) (a b : List Wire) (hlen : a.length = b.length)
    (h : GatePhysical (swapRegisters c a b)) : GatePhysical (flipSwap c a b) := by
  cases a with
  | nil => cases b with
    | nil => exact h
    | cons _ _ => simp at hlen
  | cons x a => cases b with
    | nil => simp at hlen
    | cons y b => exact flipSwap_physical c x y a b h

theorem flipSwap_toffoli' (c : Wire) (a b : List Wire) (hlen : a.length = b.length) :
    toffoliCount (flipSwap c a b) = a.length - 1 := by
  cases a with
  | nil => cases b with
    | nil => simp [flipSwap, copyRegister, toffoliCount]
    | cons _ _ => simp at hlen
  | cons x a => cases b with
    | nil => simp at hlen
    | cons y b =>
      rw [flipSwap_toffoli c x y a b (by simpa using hlen)]
      simp


/-- The three low gates of `flipSwap` toggle both low wires exactly when the control is set. -/
theorem low3_run (c x y : Wire) (hxy : x ≠ y) (hcx : c ≠ x) (hcy : c ≠ y) (s : State) :
    run [Instr.CX y x, Instr.CX c y, Instr.CX y x] [] s =
      if s.basis c then run [Instr.X x, Instr.X y] [] s else s := by
  apply State.extensionality
  · cases s.basis c <;> simp [run]
  · funext q
    have hyx := Ne.symm hxy
    by_cases hqx : q = x
    · subst hqx
      cases hc : s.basis c <;> cases hx : s.basis q <;> cases hy : s.basis y <;>
        simp [run, writeBit, Function.update, hxy, hyx, hcx, hcy, Ne.symm hcx, Ne.symm hcy, hc, hx, hy]
    · by_cases hqy : q = y
      · subst hqy
        cases hc : s.basis c <;> cases hx : s.basis x <;> cases hy : s.basis q <;>
          simp [run, writeBit, Function.update, hxy, hyx, hcx, hcy, Ne.symm hcx, Ne.symm hcy, hc, hx, hy]
      · cases hc : s.basis c <;>
          simp [run, writeBit, Function.update, hqx, hqy, hc]

/-- `flipSwap` runs as its three low gates followed by the swap of the tails. -/
theorem flipSwap_split (c x y : Wire) (a b : List Wire)
    (hnd : (c :: ((x :: a) ++ (y :: b))).Nodup) (m : List Bool) (s : State) :
    run (flipSwap c (x :: a) (y :: b)) m s =
      run (swapRegisters c a b) [] (run [Instr.CX y x, Instr.CX c y, Instr.CX y x] [] s) := by
  have hc := List.nodup_cons.mp hnd
  have hcx : c ∉ x :: a := fun h => hc.1 (List.mem_append_left _ h)
  have hcy : c ∉ y :: b := fun h => hc.1 (List.mem_append_right _ h)
  have h2 := List.nodup_append.mp hc.2
  have hxa : x ∉ a := (List.nodup_cons.mp h2.1).1
  have hyb : y ∉ b := (List.nodup_cons.mp h2.2.1).1
  have hxyb : x ∉ y :: b := fun h => h2.2.2 x (List.mem_cons_self) x h rfl
  have hyxa : y ∉ x :: a := fun h => h2.2.2 y h y (List.mem_cons_self) rfl
  have hca : c ∉ a := fun h => hcx (List.mem_cons_of_mem _ h)
  have hcb : c ∉ b := fun h => hcy (List.mem_cons_of_mem _ h)
  have hxb : x ∉ b := fun h => hxyb (List.mem_cons_of_mem _ h)
  have hya : y ∉ a := fun h => hyxa (List.mem_cons_of_mem _ h)
  have wN : wires (copyRegister none b a) ⊆ (b ++ a).toFinset := by
    have := copyRegister_wires_subset none b a
    simpa using this
  have wS : wires (copyRegister (some c) a b) ⊆ (c :: (a ++ b)).toFinset := by
    have := copyRegister_wires_subset (some c) a b
    simpa using this
  have dis : ∀ (P : Program) (L : List Wire), wires P ⊆ L.toFinset → ∀ (u v : Wire),
      u ∉ L → v ∉ L → Disjoint (wires [Instr.CX u v]) (wires P) := by
    intro P L hP u v hu hv
    rw [Finset.disjoint_left]
    intro q hq hq'
    have hm := List.mem_toFinset.mp (hP hq')
    simp [wires, Instr.wires] at hq
    rcases hq with rfl | rfl
    · exact hu hm
    · exact hv hm
  have hcx' : c ≠ x := fun e => hcx (e ▸ List.mem_cons_self)
  have hcy' : c ≠ y := fun e => hcy (e ▸ List.mem_cons_self)
  have d1 : Disjoint (wires [Instr.CX c y]) (wires (copyRegister none b a)) :=
    dis _ _ wN c y (by simp [hcb, hca]) (by simp [hyb, hya])
  have d2 : Disjoint (wires [Instr.CX y x]) (wires (copyRegister (some c) a b)) :=
    dis _ _ wS y x (by simp only [List.mem_cons, List.mem_append, not_or]; exact ⟨Ne.symm hcy', hya, hyb⟩)
      (by simp only [List.mem_cons, List.mem_append, not_or]; exact ⟨Ne.symm hcx', hxa, hxb⟩)
  have d3 : Disjoint (wires [Instr.CX y x]) (wires (copyRegister none b a)) :=
    dis _ _ wN y x (by simp [hyb, hya]) (by simp [hxb, hxa])
  have mN := copy_meas none b a
  have mS := copy_meas (some c) a b
  have m1 : measurementCount ([Instr.CX y x] ++ copyRegister none b a) = 0 := by
    simp [measurementCount, mN]
  have mg : ∀ u v : Wire, measurementCount [Instr.CX u v] = 0 := fun u v => rfl
  rw [run_noMeas _ (flipSwap_meas _ _ _) m, flipSwap_cons, run_app0 _ _ m1, run_app0 _ _ (mg c y),
    run_app0 _ _ mS, run_app0 _ _ (mg y x), swapRegisters,
    run_app0 (copyRegister none b a ++ copyRegister (some c) a b) (copyRegister none b a) (by simp [mN, mS]),
    run_app0 (copyRegister none b a) (copyRegister (some c) a b) mN,
    run_app0 [Instr.CX y x] (copyRegister none b a) (mg y x) s]
  rw [run_disjoint_commute _ _ d1 [] [] _, run_disjoint_commute _ _ d2 [] [] _,
    run_disjoint_commute _ _ d3 [] [] _]
  rfl

theorem xx_invol (x y : Wire) (hxy : x ≠ y) (s : State) :
    run [Instr.X x, Instr.X y] [] (run [Instr.X x, Instr.X y] [] s) = s := by
  apply State.extensionality
  · rfl
  · funext q
    by_cases hqx : q = x <;> by_cases hqy : q = y <;>
      simp [run, writeBit, Function.update, hqx, hqy, hxy, Ne.symm hxy]

/-- `flipSwap` is an involution (no condition on the low pair). -/
theorem flipSwap_invol (c x y : Wire) (a b : List Wire) (hlen : a.length = b.length)
    (hnd : (c :: ((x :: a) ++ (y :: b))).Nodup) (m n : List Bool) (s : State) :
    run (flipSwap c (x :: a) (y :: b)) m (run (flipSwap c (x :: a) (y :: b)) n s) = s := by
  have hc := List.nodup_cons.mp hnd
  have hcx : c ∉ x :: a := fun h => hc.1 (List.mem_append_left _ h)
  have hcy : c ∉ y :: b := fun h => hc.1 (List.mem_append_right _ h)
  have h2 := List.nodup_append.mp hc.2
  have hxa : x ∉ a := (List.nodup_cons.mp h2.1).1
  have hyb : y ∉ b := (List.nodup_cons.mp h2.2.1).1
  have hxyb : x ∉ y :: b := fun h => h2.2.2 x (List.mem_cons_self) x h rfl
  have hyxa : y ∉ x :: a := fun h => h2.2.2 y h y (List.mem_cons_self) rfl
  have hxy : x ≠ y := fun e => hxyb (e ▸ List.mem_cons_self)
  have hcx' : c ≠ x := fun e => hcx (e ▸ List.mem_cons_self)
  have hcy' : c ≠ y := fun e => hcy (e ▸ List.mem_cons_self)
  have hca : c ∉ a := fun h => hcx (List.mem_cons_of_mem _ h)
  have hcb : c ∉ b := fun h => hcy (List.mem_cons_of_mem _ h)
  have hxb : x ∉ b := fun h => hxyb (List.mem_cons_of_mem _ h)
  have hya : y ∉ a := fun h => hyxa (List.mem_cons_of_mem _ h)
  have hab : ∀ u ∈ a, ∀ v ∈ b, u ≠ v := fun u hu v hv e =>
    h2.2.2 u (List.mem_cons_of_mem _ hu) u (e ▸ List.mem_cons_of_mem _ hv) rfl
  have nda : a.Nodup := (List.nodup_cons.mp h2.1).2
  have ndb : b.Nodup := (List.nodup_cons.mp h2.2.1).2
  have ndT : (c :: (a ++ b)).Nodup := by
    refine List.nodup_cons.mpr ⟨by simp [hca, hcb], List.nodup_append.mpr ⟨nda, ndb, ?_⟩⟩
    intro u hu v hv e
    exact hab u hu v hv e
  have cT : ∀ t, (run (swapRegisters c a b) [] t).basis c = t.basis c :=
    fun t => (swapRegisters_correct c a b hlen ndT t []).2.1 c hca hcb
  have dXT : Disjoint (wires [Instr.X x, Instr.X y]) (wires (swapRegisters c a b)) := by
    rw [Finset.disjoint_left]
    intro q hq hq'
    have hm := List.mem_toFinset.mp (swapRegisters_wires c a b hlen hq')
    simp [wires, Instr.wires] at hq
    simp only [List.mem_cons, List.mem_append] at hm
    rcases hq with rfl | rfl <;> rcases hm with h | h | h
    · exact hcx' h.symm
    · exact hxa h
    · exact hxb h
    · exact hcy' h.symm
    · exact hya h
    · exact hyb h
  have cXX : ∀ t, (run [Instr.X x, Instr.X y] [] t).basis c = t.basis c := by
    intro t
    simp [run, writeBit, Function.update, hcx', hcy']
  have Linv := low3_run c x y hxy hcx' hcy'
  rw [flipSwap_split c x y a b hnd n s, flipSwap_split c x y a b hnd m, Linv, Linv]
  cases hs : s.basis c
  · simp only [Bool.false_eq_true, ↓reduceIte, cT, hs]
    exact StairField2V3ExitGates.swapRegisters_involution c a b hab hcb nda ndb s [] []
  · simp only [↓reduceIte, cT, cXX, hs]
    rw [run_disjoint_commute _ _ dXT [] [] _, xx_invol x y hxy]
    exact StairField2V3ExitGates.swapRegisters_involution c a b hab hcb nda ndb s [] []

theorem rename_wires_sub (f : Wire → Wire) (P Q : Program) (h : wires P ⊆ wires Q) :
    wires (renameProgram f P) ⊆ wires (renameProgram f Q) := by
  rw [renameProgram_support, renameProgram_support]
  exact Finset.image_subset_image h

theorem zt_rename_flip (f : Wire → Wire) (w : Wire) (bb : Bool) (c x y : Wire) (a b : List Wire) :
    StairField13V3Clean.zt w bb (renameProgram f (flipSwap c (x :: a) (y :: b))) =
      StairField13V3Clean.zt w bb (renameProgram f (swapRegisters c (x :: a) (y :: b))) := by
  rw [flipSwap_cons, swap_cons]
  simp only [renameProgram, List.map_append, StairField13V3Clean.zt_append]
  simp [renameInstr, StairField13V3Clean.zt, StairField13V3Clean.tgt, StairField13V3Clean.isMeas]

theorem flipSwap_physical_rename (f : Wire → Wire) (c x y : Wire) (a b : List Wire)
    (h : GatePhysical (renameProgram f (swapRegisters c (x :: a) (y :: b)))) :
    GatePhysical (renameProgram f (flipSwap c (x :: a) (y :: b))) := by
  rw [swap_cons] at h
  rw [flipSwap_cons]
  simp only [renameProgram, List.map_append, List.map_cons, List.map_nil, gatePhysical_append] at h ⊢
  refine ⟨h.1, ?_, h.2.2⟩
  have hc : f c ≠ f y := (h.2.1 _ (List.mem_singleton_self _)).1
  intro i hi
  rw [List.mem_singleton] at hi
  subst hi
  exact hc

theorem zt_rename_flip' (f : Wire → Wire) (w : Wire) (bb : Bool) (c : Wire) (a b : List Wire)
    (hlen : a.length = b.length) :
    StairField13V3Clean.zt w bb (renameProgram f (flipSwap c a b)) =
      StairField13V3Clean.zt w bb (renameProgram f (swapRegisters c a b)) := by
  cases a with
  | nil => cases b with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons x a => cases b with
    | nil => simp at hlen
    | cons y b => exact zt_rename_flip f w bb c x y a b

theorem flipSwap_physical_rename' (f : Wire → Wire) (c : Wire) (a b : List Wire)
    (hlen : a.length = b.length) (h : GatePhysical (renameProgram f (swapRegisters c a b))) :
    GatePhysical (renameProgram f (flipSwap c a b)) := by
  cases a with
  | nil => cases b with
    | nil => exact h
    | cons _ _ => simp at hlen
  | cons x a => cases b with
    | nil => simp at hlen
    | cons y b => exact flipSwap_physical_rename f c x y a b h

end ECDSAAdd.Entrant.FlipSwap

end Merge_FlipSwap_at_StairSideA0

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairV3Primitives_at_StairSideA` -/
section Merge_StairV3Primitives_at_StairSideA

/-!
# CANON v3 primitive provider and host plan (LT6 integrator)

Coordinator decision 15:40: the k = 44 re-plan (rows 425/450/465/480/490/500,
budgets 87/62/47/32/22/12, deficits 0/14/23/31/37/42, terminal 44) on LT13's
physical layout, with LT14's junction repairs.

* codec, ticks, moved segments: LT13 `StairPhysicalPrimitives` on
  `physicalLayout` / `segmentMap` (pack includes `relocate`, unpack
  `unrelocate`); reverse middle segments on LT1's
  `StairPhysicalPrimitivesFix505.middleReverseFix` (s505 on its real wire);
* orientation: LT14's `orientFull` (defect G), i.e. the full `B + 1`-bit
  rails `S ++ [base 512]` and `D ++ [bSite B]` of LT13's layout
  (`physicalLayout_aWord`, `physicalLayout_bWord`);
* first row (phase context): LT13's `phasePackTail` / `phaseUnpackHead`
  (b-rail relocation `phaseBMove` / `phaseBReturn`, defect C) with the
  repaired orientation;
* terminal blocks: LT1's `StairTerminalV3` (defects D/E/F: the record blocks
  relabelled by `terminalPerm`, with the terminal clear as the last piece of
  `SegLast` and the first piece of `RSegLast`; δT = δM = 0).
-/

section

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

namespace ECDSAAdd.Entrant.StairV3Primitives

open ECDSAAdd Arithmetic RecordedQuantum Challenge
open MappedCompressed
open StairPhysicalLayout StairPhysicalPhase

/-- LT14's `StairSegmentBoundary.orientFull` (same body): orientation of both
full rails, controlled by the raw letter. -/
def orientFull (letter : Wire) (L : StairCodec.Layout) (B : Nat)
    (sumExt diffExt : Wire) : Program :=
  swapRegisters letter (StairCodec.reg L.S B ++ [sumExt])
    (StairCodec.reg L.D B ++ [diffExt])

/-- Repaired orientation at checkpoint letter `i` (budget `512 - i`). -/
def orient (i : Nat) : Program :=
  orientFull (letterSite (i - 1)) (physicalLayout (512 - i)) (512 - i)
    (base 512) (bSite (512 - i))

/-- Reverse/first-row orientation: the full-rail swap with the low pair's Toffoli as a CX. -/
def orientFullFlip (letter : Wire) (L : StairCodec.Layout) (B : Nat) (sumExt diffExt : Wire) : Program :=
  FlipSwap.flipSwap letter (StairCodec.reg L.S B ++ [sumExt]) (StairCodec.reg L.D B ++ [diffExt])

/-- `orientFullFlip` at checkpoint letter `i` (budget `512 - i`). -/
def orientFlip (i : Nat) : Program :=
  orientFullFlip (letterSite (i - 1)) (physicalLayout (512 - i)) (512 - i) (base 512) (bSite (512 - i))

theorem orientFlip_wires (i : Nat) : wires (orientFlip i) ⊆ wires (orient i) := by
  unfold orientFlip orientFullFlip orient orientFull
  exact FlipSwap.flipSwap_wires_sub _ _ _ (by simp [StairCodec.reg])

theorem orientFlip425_invol (s : State) (m n : List Bool) :
    run (orientFlip 425) m (run (orientFlip 425) n s) = s := by
  have hnd := (StairLoan.nodupMask_sound (letterSite 424 ::
    ((StairCodec.reg (physicalLayout 87).S 87 ++ [base 512]) ++
      (StairCodec.reg (physicalLayout 87).D 87 ++ [bSite 87]))) 0 (by decide +kernel)).1
  show run (FlipSwap.flipSwap (letterSite 424) (StairCodec.reg (physicalLayout 87).S 87 ++ [base 512])
      (StairCodec.reg (physicalLayout 87).D 87 ++ [bSite 87])) m
    (run (FlipSwap.flipSwap (letterSite 424) (StairCodec.reg (physicalLayout 87).S 87 ++ [base 512])
      (StairCodec.reg (physicalLayout 87).D 87 ++ [bSite 87])) n s) = s
  rw [FlipSwap.reg_cons' _ 87 (by omega), FlipSwap.reg_cons' _ 87 (by omega)] at hnd ⊢
  simp only [List.cons_append] at hnd ⊢
  exact FlipSwap.flipSwap_invol _ _ _ _ _ (by simp [StairCodec.reg]) hnd m n s

/-! ### Row-425 repair (LT43f): orientation on the unmoved b rail

At tick 424 the record keeps its b rail on the x I/O word `base (770 + k)`, and
`bSite 83` / `cSite 83` still hold the raw letters `s 422` / `s 424` of the
not-yet-encoded packet 84 (they are that packet's two hole ports).  The b rail
may therefore only be moved onto `bSite` after the packet codec has run, while
the orientation (controlled by the raw letter 424 of the same packet) must run
before it.  The orientation is run on the unmoved b rail: `xRelabel` is
`phaseRelabel` followed by the exchange `bSite k ↔ base (770 + k)`. -/


/-! K4C (replay budget): `xSwap_pairs` and `phaseBMove_ends` are proved symbolically (the
kernel no longer runs 176 `find?` scans, nor builds the `Finset` of `phaseBMove`). -/






theorem xSwap_invol (q : Wire) : xSwap (xSwap q) = q := by
  rcases xSwap_cases q with ⟨k, mem, rfl, e⟩ | ⟨k, mem, rfl, e⟩ | e
  · rw [e, (xSwap_pairs k mem).2]
  · rw [e, (xSwap_pairs k mem).1]
  · rw [e, e]


theorem k4v_mem_wires (i : Instr) : ∀ (P : Program), i ∈ P → ∀ q ∈ i.wires, q ∈ wires P
  | [], h, _, _ => absurd h List.not_mem_nil
  | j :: P, h, q, hq => by
    simp only [wires, Finset.mem_union]
    rcases List.mem_cons.mp h with e | h
    · subst e
      exact Or.inl hq
    · exact Or.inr (k4v_mem_wires i P h q hq)

theorem phaseBMove_ends : ∀ k ∈ List.range 88,
    base (770 + k) ∈ wires phaseBMove ∧ bSite k ∈ wires phaseBMove := by
  intro k hk
  have hi : Instr.CX (base (770 + k)) (bSite k) ∈ phaseBMove := by
    unfold phaseBMove
    exact List.mem_flatMap.mpr ⟨k, hk, by simp [moveWire]⟩
  exact ⟨k4v_mem_wires _ _ hi _ (by simp [Instr.wires]),
    k4v_mem_wires _ _ hi _ (by simp [Instr.wires])⟩

/-- The x-word orientation uses only wires of the b-rail move and of the
`phaseRelabel` orientation. -/
theorem orientX_wires (P : Program) :
    wires (renameProgram xRelabel P) ⊆
      wires phaseBMove ∪ wires (renameProgram phaseRelabel P) := by
  intro q hq
  rw [renameProgram_support] at hq
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hq
  rw [Finset.mem_union]
  rcases xSwap_cases (phaseRelabel r) with ⟨k, mem, -, e⟩ | ⟨k, mem, -, e⟩ | e
  · exact Or.inl (by rw [xRelabel, e]; exact (phaseBMove_ends k mem).2)
  · exact Or.inl (by rw [xRelabel, e]; exact (phaseBMove_ends k mem).1)
  · refine Or.inr ?_
    rw [renameProgram_support, xRelabel, e]
    exact Finset.mem_image_of_mem _ hr

/-- First-row pack in the phase context (LT13 `phasePackTail` with the
repaired orientation; LT43f order: orientation on the unmoved b rail, the
record packet 84, then the b-rail move, then the codec). -/
def firstPack : Program :=
  renameProgram xRelabel (orientFlip 425) ++
    renameProgram (OB5.sig 425) (Rolling1588.Integer.packFirst base true 425) ++
    phaseBMove ++ renameProgram phaseRelabel (StairPhysicalPrimitives.pack 87)

/-- First-row unpack in the phase context: the exact mirror of `firstPack`. -/
def firstUnpack : Program :=
  renameProgram phaseRelabel (StairPhysicalPrimitives.unpack 87) ++ phaseBReturn ++
    renameProgram (OB5.sig 425) (Rolling1588.unpackAtTick true 425) ++
    renameProgram xRelabel (orientFlip 425)


/-- The row (budget) whose stored checkpoint is live while groups run at
deficit `d` (groups after a segment use the deficit of the row it packed). -/
def budgetOfDeficit (d : Nat) : Nat :=
  if d = 0 then 87 else if d = 13 then 62 else if d = 22 then 47
  else if d = 30 then 32 else if d = 36 then 22 else 12


/-- The pool site `base 720` joins the hosts of every loaned tail group (the pool-host scheme of
submissions 18809238 / c22eff8e, which used `base 721`; here `base 720` is the window's tag
`exclusiveRoles[0]`, placed on wire 4835).  It is an exclusive role, lent by every loan of depth
at least 1 and clean at every cut of both field passes. -/
def poolHosts : List Wire := [MappedCompressed.base 720]


/-- The hosts of a group at loan depth `d < 44`.  The loan depth of a loaned tail group is one
below the row's host shortfall `deficitFor B`, so the row's `hosts B` plus `poolHosts` are exactly
`44 - d` sites.  The terminal group runs at loan depth 43 on `poolHosts` alone (exactly
`44 - 43` sites, no row hosts). -/
def groupHosts (d : Nat) : List Wire :=
  if d = 0 then hosts 87 else if d = 43 then poolHosts else hosts (budgetOfDeficit d) ++ poolHosts

/-- v3 hosts: groups at deficit `d < 44` rebind the `44 - d` not-yet-loaned
exclusive roles onto LT13's `hosts` of the live row (future payload letters);
at the terminal deficit 44 nothing is hosted.  The other host lists are
v3 also hosts both first packets on `hosts 87` (LT13 round 7, item 5); the
other lists are unused. -/
def hostPlan : StairHostsSchedule.HostPlan where
  group := fun _ d _ _ => if d = 44 then [] else groupHosts d
  endpoint := fun _ _ => []
  copy := fun _ => []
  canon := []
  center := []
  firstPacket := fun _ => hosts 87
  x1 := fun _ => []






end ECDSAAdd.Entrant.StairV3Primitives

end
end Merge_StairV3Primitives_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairConcreteAssembly_at_StairSideA` -/
section Merge_StairConcreteAssembly_at_StairSideA

/-!
# Concrete staircase assembly (CANON v3: k = 44 re-plan, Q 1542)

This module fixes one program provider, one codec layout family, the concrete
host plan, and the state predicates used at the two arithmetic-kernel replay
boundaries.  The outer program is the current record wrapper with its two
arithmetic rests replaced by the hosted staircase rests.

The final section deliberately exposes the one remaining semantic boundary as
`ConcreteComposition concreteAssembly`.  Its fields refer to fixed, named
record programs; no caller-chosen decomposition or whole-replay premise is
hidden in `entryPre` or `exitPre`.
-/

section

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.StairConcreteAssembly

open ECDSAAdd Arithmetic Challenge
open MappedCompressed Secp256k1 BalancedField

/-! ## Concrete checkpoint programs (CANON v3)

The k = 44 re-plan: LT13's physical codec layouts and primitives with LT14's
repaired orientation and first-row relocation (`StairV3Primitives`). -/

abbrev codecLayout : Nat → StairCodec.Layout :=
  StairPhysicalLayout.physicalLayout


/-! ## Hosted arithmetic rests and outer program -/

def hostPlan : StairHostsSchedule.HostPlan :=
  StairV3Primitives.hostPlan











/-! ## Exact record arithmetic preconditions -/











end ECDSAAdd.Entrant.StairConcreteAssembly

end
end Merge_StairConcreteAssembly_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairCodecFunctionalV3_at_StairSideA` -/
section Merge_StairCodecFunctionalV3_at_StairSideA

/-!
# Field 1 for the CANON v3 assembly

LT1's layout-generic theorem `StairCodec.PackA.functionalSpecA` instantiated at
the six v3 budgets `87/62/47/32/22/12` on LT13's `physicalLayout`, using
`StairPhysicalLayout.physicalLayout_nodup`.
-/

section

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

namespace ECDSAAdd.Entrant.StairCodecFunctionalV3

theorem checkpointBudgets_eq :
    StairSchedule.checkpoints.map Prod.snd = StairPhysicalLayout.budgets := rfl

theorem three_le_of_mem {B : Nat} (hB : B ∈ StairPhysicalLayout.budgets) : 3 ≤ B := by
  simp only [StairPhysicalLayout.budgets, List.mem_cons, List.not_mem_nil,
    or_false] at hB
  omega


end ECDSAAdd.Entrant.StairCodecFunctionalV3

end
end Merge_StairCodecFunctionalV3_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairCountWalk_at_StairSideA` -/
section Merge_StairCountWalk_at_StairSideA

/-!
# Count ledger, part 1: packets, ticks, moved walks, record-walk additivity
-/

section

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.StairCountLedger

open ECDSAAdd Arithmetic RecordedQuantum Challenge
open MappedCompressed Secp256k1 BalancedField
open StairConcreteAssembly

/-! ## Packets and ticks cost the same on every duplicate-free map -/





/-! ## Moved walks against the record walks -/



/-! ## Additivity of the record walks and packet sequences -/


theorem reverse_succ_counts (isA : Bool) (i n j k : Nat) (hj : j = i + 1)
    (hk : k = n + 1) :
    toffoliCount (Rolling1588.reverse isA i k) =
        toffoliCount (Rolling1588.reverse isA j n) +
          toffoliCount (Rolling1588.unpackAtTick isA i) +
          toffoliCount (W.ReverseCarry.compactReceiverTick base i) ∧
      measurementCount (Rolling1588.reverse isA i k) =
        measurementCount (Rolling1588.reverse isA j n) +
          measurementCount (Rolling1588.unpackAtTick isA i) +
          measurementCount (W.ReverseCarry.compactReceiverTick base i) := by
  subst hj
  subst hk
  refine ⟨?_, ?_⟩ <;>
    simp only [Rolling1588.reverse, toffoliCount_append,
      measurementCount_append, renameProgram_counts] <;> omega


theorem reverse_counts_add (isA : Bool) (n : Nat) :
    ∀ i m j k : Nat, j = i + n → k = n + m →
      toffoliCount (Rolling1588.reverse isA i k) =
          toffoliCount (Rolling1588.reverse isA i n) +
            toffoliCount (Rolling1588.reverse isA j m) ∧
        measurementCount (Rolling1588.reverse isA i k) =
          measurementCount (Rolling1588.reverse isA i n) +
            measurementCount (Rolling1588.reverse isA j m) := by
  induction n with
  | zero =>
    intro i m j k hj hk
    rw [hj, hk]
    have z1 : toffoliCount (Rolling1588.reverse isA i 0) = 0 := rfl
    have z2 : measurementCount (Rolling1588.reverse isA i 0) = 0 := rfl
    simp only [Nat.add_zero, Nat.zero_add]
    constructor <;> omega
  | succ n ih =>
    intro i m j k hj hk
    subst hj
    subst hk
    obtain ⟨r1, r2⟩ := ih (i + 1) m (i + (n + 1)) (n + m) (by omega) rfl
    rw [show n + 1 + m = (n + m) + 1 by omega]
    simp only [Rolling1588.reverse, toffoliCount_append,
      measurementCount_append, renameProgram_counts]
    constructor <;> omega

theorem program_counts_add (fw : Bool) (p : Nat → Program) (n : Nat) :
    ∀ j m j' k : Nat, j' = j + n → k = n + m →
      toffoliCount (PacketSequence.program fw p j k) =
          toffoliCount (PacketSequence.program fw p j n) +
            toffoliCount (PacketSequence.program fw p j' m) ∧
        measurementCount (PacketSequence.program fw p j k) =
          measurementCount (PacketSequence.program fw p j n) +
            measurementCount (PacketSequence.program fw p j' m) := by
  induction n with
  | zero =>
    intro j m j' k hj hk
    rw [hj, hk]
    have z1 : toffoliCount (PacketSequence.program fw p j 0) = 0 := rfl
    have z2 : measurementCount (PacketSequence.program fw p j 0) = 0 := rfl
    simp only [Nat.add_zero, Nat.zero_add]
    constructor <;> omega
  | succ n ih =>
    intro j m j' k hj hk
    subst hj
    subst hk
    obtain ⟨r1, r2⟩ := ih (j + 1) m (j + (n + 1)) (n + m) (by omega) rfl
    rw [show n + 1 + m = (n + m) + 1 by omega]
    cases fw with
    | false =>
      have e1 : PacketSequence.program false p j (n + m + 1) =
          PacketSequence.program false p (j + 1) (n + m) ++ p j := rfl
      have e2 : PacketSequence.program false p j (n + 1) =
          PacketSequence.program false p (j + 1) n ++ p j := rfl
      rw [e1, e2]
      simp only [toffoliCount_append, measurementCount_append]
      constructor <;> omega
    | true =>
      have e1 : PacketSequence.program true p j (n + m + 1) =
          p j ++ PacketSequence.program true p (j + 1) (n + m) := rfl
      have e2 : PacketSequence.program true p j (n + 1) =
          p j ++ PacketSequence.program true p (j + 1) n := rfl
      rw [e1, e2]
      simp only [toffoliCount_append, measurementCount_append]
      constructor <;> omega

theorem groups_counts_add (divide : Bool) (j n m j' k : Nat)
    (hj : j' = j + n) (hk : k = n + m) :
    toffoliCount (Rolling1588.groups divide j k) =
        toffoliCount (Rolling1588.groups divide j n) +
          toffoliCount (Rolling1588.groups divide j' m) ∧
      measurementCount (Rolling1588.groups divide j k) =
        measurementCount (Rolling1588.groups divide j n) +
          measurementCount (Rolling1588.groups divide j' m) :=
  program_counts_add divide (Rolling1588.packet divide) n j m j' k hj hk


end ECDSAAdd.Entrant.StairCountLedger

end
end Merge_StairCountWalk_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairCountsHostedPrim_at_StairSideA` -/
section Merge_StairCountsHostedPrim_at_StairSideA

/-!
# Field 10 ledger, part P: counts of the CANON v3 primitive provider

Generic in the budget / letter wherever the definitions are: the codec row
(`2B-3` / `3B-3+dc` / swapped), the repaired `B+1` orientation, moved ticks
and moved walks (= record ticks / walks on any duplicate-free map), and the
first-row pack / unpack of the phase context.  The table enters only through
`StairPhysicalLayout.budgets` and its six concrete codec constants.
-/

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 400000

namespace ECDSAAdd.Entrant.StairCountsHosted

open ECDSAAdd Arithmetic RecordedQuantum Challenge
open MappedCompressed Secp256k1 BalancedField
open StairConcreteAssembly

/-! ## Codec rows -/



theorem v3_bitWidth_eq (B k : Nat) (h1 : 2 ^ k ≤ B - 1)
    (h2 : B - 1 < 2 ^ (k + 1)) : StairCodec.bitWidth B = k + 1 := by
  unfold StairCodec.bitWidth
  rw [(Nat.log2_eq_iff (by omega)).mpr ⟨h1, h2⟩]








/-! ## Repaired orientation: `B + 1` Fredkins (LT14 defect G) -/

theorem v3_orientFull_counts (letter : Wire) (L : StairCodec.Layout) (B : Nat)
    (sumExt diffExt : Wire) :
    toffoliCount (StairV3Primitives.orientFull letter L B sumExt diffExt) = B + 1 ∧
      measurementCount (StairV3Primitives.orientFull letter L B sumExt diffExt) = 0 := by
  have hlen : (StairCodec.reg L.S B ++ [sumExt]).length =
      (StairCodec.reg L.D B ++ [diffExt]).length := by simp [StairCodec.reg]
  have hback := copyRegister_counts none (StairCodec.reg L.D B ++ [diffExt])
    (StairCodec.reg L.S B ++ [sumExt]) hlen.symm
  have hmid := copyRegister_counts (some letter) (StairCodec.reg L.S B ++ [sumExt])
    (StairCodec.reg L.D B ++ [diffExt]) hlen
  have hbT : toffoliCount (copyRegister none (StairCodec.reg L.D B ++ [diffExt])
      (StairCodec.reg L.S B ++ [sumExt])) = 0 := by
    simpa using hback.1
  have hmT : toffoliCount (copyRegister (some letter) (StairCodec.reg L.S B ++ [sumExt])
      (StairCodec.reg L.D B ++ [diffExt])) = B + 1 := by
    simpa [StairCodec.reg] using hmid.1
  rw [StairV3Primitives.orientFull, swapRegisters]
  refine ⟨?_, ?_⟩ <;>
    simp only [toffoliCount_append, measurementCount_append, hbT, hmT, hback.2, hmid.2,
      Nat.zero_add, Nat.add_zero]


/-! ## Moved ticks and walks cost the record ticks and walks -/

theorem v3_segmentOf_mem (i : Nat) :
    StairPhysicalPrimitives.segmentOf i ∈ StairPhysicalLayout.budgets := by
  unfold StairPhysicalPrimitives.segmentOf
  split_ifs <;> decide





/-! ## Generic segments (any rows of the table) -/



/-! ## First row (phase context) -/



end ECDSAAdd.Entrant.StairCountsHosted
end Merge_StairCountsHostedPrim_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairCountsHostedShapeER_at_StairSideA` -/
section Merge_StairCountsHostedShapeER_at_StairSideA

/-! Count shape of the record division field `Rolling1588.entryFieldHosted`. -/

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 400000

namespace ECDSAAdd.Entrant.StairCountsHosted

open ECDSAAdd Arithmetic RecordedQuantum Challenge
open MappedCompressed Secp256k1 BalancedField
open StairConcreteAssembly

attribute [local irreducible] toffoliCount measurementCount

theorem entryFieldRecord_shape :
    (toffoliCount (Rolling1588.entryFieldHosted) =
        toffoliCount StairSchedule.paritySetup +
        toffoliCount StairSchedule.hostedX +
        toffoliCount (Rolling1588.placedFirstPacket true) +
        toffoliCount FourScratchWindow.clearProgram +
        toffoliCount (Rolling1588.groups true 1 101) +
        toffoliCount (R2SqEp760.endPacket760 true) +
        toffoliCount HalfFieldOB5.copyN +
        toffoliCount R2SqEp760.canon760 +
        toffoliCount FourScratchWindow.unprefix +
        toffoliCount StairSchedule.hostedX +
        toffoliCount StairSchedule.paritySetup) ∧
    (measurementCount (Rolling1588.entryFieldHosted) =
        measurementCount StairSchedule.paritySetup +
        measurementCount StairSchedule.hostedX +
        measurementCount (Rolling1588.placedFirstPacket true) +
        measurementCount FourScratchWindow.clearProgram +
        measurementCount (Rolling1588.groups true 1 101) +
        measurementCount (R2SqEp760.endPacket760 true) +
        measurementCount HalfFieldOB5.copyN +
        measurementCount R2SqEp760.canon760 +
        measurementCount FourScratchWindow.unprefix +
        measurementCount StairSchedule.hostedX +
        measurementCount StairSchedule.paritySetup) := by
  rw [Rolling1588.entryFieldHosted, ParityField1591.program, ParityHostTransport5.program, FrontierEntry1591Field.hosted, Rolling1588.entryField, Rolling1588.entryTail, StairSchedule.paritySetup, StairSchedule.hostedX]
  refine ⟨?_, ?_⟩
  · simp only [toffoliCount_append, renameProgram_counts, Nat.add_assoc]
  · simp only [measurementCount_append, renameProgram_counts, Nat.add_assoc]

end ECDSAAdd.Entrant.StairCountsHosted
end Merge_StairCountsHostedShapeER_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairCountsHostedShapeXR_at_StairSideA` -/
section Merge_StairCountsHostedShapeXR_at_StairSideA

/-! Count shape of the record multiplication field `Rolling1588.exitFieldHosted`. -/

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 400000

namespace ECDSAAdd.Entrant.StairCountsHosted

open ECDSAAdd Arithmetic RecordedQuantum Challenge
open MappedCompressed Secp256k1 BalancedField
open StairConcreteAssembly

attribute [local irreducible] toffoliCount measurementCount

theorem exitFieldRecord_shape :
    (toffoliCount (Rolling1588.exitFieldHosted) =
        toffoliCount StairSchedule.paritySetup +
        toffoliCount StairSchedule.hostedX +
        toffoliCount FourScratchWindow.clearProgram +
        toffoliCount R2SqEp760.center760 +
        toffoliCount HalfFieldOB5.copyN +
        toffoliCount (R2SqEp760.endPacket760 false) +
        toffoliCount (Rolling1588.groups false 1 101) +
        toffoliCount FourScratchWindow.unprefix +
        toffoliCount (Rolling1588.placedFirstPacket false) +
        toffoliCount StairSchedule.hostedX +
        toffoliCount StairSchedule.paritySetup) ∧
    (measurementCount (Rolling1588.exitFieldHosted) =
        measurementCount StairSchedule.paritySetup +
        measurementCount StairSchedule.hostedX +
        measurementCount FourScratchWindow.clearProgram +
        measurementCount R2SqEp760.center760 +
        measurementCount HalfFieldOB5.copyN +
        measurementCount (R2SqEp760.endPacket760 false) +
        measurementCount (Rolling1588.groups false 1 101) +
        measurementCount FourScratchWindow.unprefix +
        measurementCount (Rolling1588.placedFirstPacket false) +
        measurementCount StairSchedule.hostedX +
        measurementCount StairSchedule.paritySetup) := by
  rw [Rolling1588.exitFieldHosted, ParityField1591.program, ParityHostTransport5.program, FrontierEntry1591Field.hosted, Rolling1588.exitField, Rolling1588.exitHead, StairSchedule.paritySetup, StairSchedule.hostedX]
  refine ⟨?_, ?_⟩
  · simp only [toffoliCount_append, renameProgram_counts, Nat.add_assoc]
  · simp only [measurementCount_append, renameProgram_counts, Nat.add_assoc]

end ECDSAAdd.Entrant.StairCountsHosted
end Merge_StairCountsHostedShapeXR_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairCountsHostedTail_at_StairSideA` -/
section Merge_StairCountsHostedTail_at_StairSideA

/-!
# Field 10 ledger, part T: the v3 hosted field tails

Group deficits 0/14/23/31/37/42 and terminal 44 on the record packet runs
1–84, 85–89, 90–92, 93–95, 96–97, 98–99, 100–101.  Loans cost
`20·deficit·count` per run (`StairConcrete.placedGroups_counts`):
7800 before the terminal group and 1760 in it, 9560 per kernel.
The four boundary components are kept as atoms here; their deltas are the
separate `v3_boundary_counts` (the one place that changes when the boundary
loans are replaced).
-/

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 400000

namespace ECDSAAdd.Entrant.StairCountsHosted

open ECDSAAdd Arithmetic RecordedQuantum Challenge
open MappedCompressed Secp256k1 BalancedField
open StairConcreteAssembly

theorem v3_recordGroups_counts (divide : Bool) (d first count : Nat) :
    toffoliCount (StairSchedule.placedGroups StairSchedule.recordLoans divide d first count) =
        toffoliCount (Rolling1588.groups divide first count) ∧
      measurementCount
          (StairSchedule.placedGroups StairSchedule.recordLoans divide d first count) =
        measurementCount (Rolling1588.groups divide first count) := by
  have e : StairSchedule.recordLoans.groups divide d first count =
      Rolling1588.groups divide first count := rfl
  rw [StairSchedule.placedGroups, e]
  exact renameProgram_counts _ _

/-- A loan-aware group run at deficit `d`: record run plus `20·d·count`. -/
theorem v3_group_counts (divide : Bool) (d first count : Nat) (hd : d ≤ 68) :
    toffoliCount (StairSchedule.placedGroups StairConcrete.bestLoans divide d first count) =
        toffoliCount (Rolling1588.groups divide first count) + 20 * d * count ∧
      measurementCount
          (StairSchedule.placedGroups StairConcrete.bestLoans divide d first count) =
        measurementCount (Rolling1588.groups divide first count) + 20 * d * count := by
  obtain ⟨g1, g2⟩ := StairConcrete.placedGroups_counts divide d first count hd
  obtain ⟨r1, r2⟩ := v3_recordGroups_counts divide d first count
  constructor <;> omega

/-- The record packet run `1..101` split at the v3 group boundaries. -/
theorem v3_groups_split_counts (divide : Bool) :
    toffoliCount (Rolling1588.groups divide 1 101) =
        toffoliCount (Rolling1588.groups divide 1 84) +
        toffoliCount (Rolling1588.groups divide 85 5) +
        toffoliCount (Rolling1588.groups divide 90 3) +
        toffoliCount (Rolling1588.groups divide 93 3) +
        toffoliCount (Rolling1588.groups divide 96 2) +
        toffoliCount (Rolling1588.groups divide 98 2) +
        toffoliCount (Rolling1588.groups divide 100 2) ∧
      measurementCount (Rolling1588.groups divide 1 101) =
        measurementCount (Rolling1588.groups divide 1 84) +
        measurementCount (Rolling1588.groups divide 85 5) +
        measurementCount (Rolling1588.groups divide 90 3) +
        measurementCount (Rolling1588.groups divide 93 3) +
        measurementCount (Rolling1588.groups divide 96 2) +
        measurementCount (Rolling1588.groups divide 98 2) +
        measurementCount (Rolling1588.groups divide 100 2) := by
  obtain ⟨a1, b1⟩ := StairCountLedger.groups_counts_add divide 1 84 17 85 101
    (by norm_num) (by norm_num)
  obtain ⟨a2, b2⟩ := StairCountLedger.groups_counts_add divide 85 5 12 90 17
    (by norm_num) (by norm_num)
  obtain ⟨a3, b3⟩ := StairCountLedger.groups_counts_add divide 90 3 9 93 12
    (by norm_num) (by norm_num)
  obtain ⟨a4, b4⟩ := StairCountLedger.groups_counts_add divide 93 3 6 96 9
    (by norm_num) (by norm_num)
  obtain ⟨a5, b5⟩ := StairCountLedger.groups_counts_add divide 96 2 4 98 6
    (by norm_num) (by norm_num)
  obtain ⟨a6, b6⟩ := StairCountLedger.groups_counts_add divide 98 2 2 100 4
    (by norm_num) (by norm_num)
  constructor <;> omega


theorem v3_entryTailSuffix_counts :
    toffoliCount (StairHostsSchedule.entryTailSuffix hostPlan) =
      toffoliCount (Rolling1588.groups true 100 2) + 1720 +
      toffoliCount (renameProgram (OB5.sig 511) StairConcrete.bestLoans.divEndpoint) +
      toffoliCount HalfFieldOB5.copyN + toffoliCount StairConcrete.bestLoans.canon ∧
    measurementCount (StairHostsSchedule.entryTailSuffix hostPlan) =
      measurementCount (Rolling1588.groups true 100 2) + 1720 +
      measurementCount (renameProgram (OB5.sig 511) StairConcrete.bestLoans.divEndpoint) +
      measurementCount HalfFieldOB5.copyN +
      measurementCount StairConcrete.bestLoans.canon := by
  obtain ⟨g6, g6'⟩ := v3_group_counts true 43 100 2 (by norm_num)
  rw [StairHostsSchedule.entryTailSuffix]
  simp only [StairHostsSchedule.hostedGroup, toffoliCount_append, measurementCount_append,
    StairLoan.rebindMany_counts]
  constructor <;> omega

theorem v3_exitHeadPrefix_counts :
    toffoliCount (StairHostsSchedule.exitHeadPrefix hostPlan) =
      toffoliCount StairConcrete.bestLoans.center + toffoliCount HalfFieldOB5.copyN +
      toffoliCount (StairSchedule.placedEndPacket StairConcrete.bestLoans false 68) +
      toffoliCount (Rolling1588.groups false 100 2) + 1720 ∧
    measurementCount (StairHostsSchedule.exitHeadPrefix hostPlan) =
      measurementCount StairConcrete.bestLoans.center +
      measurementCount HalfFieldOB5.copyN +
      measurementCount (StairSchedule.placedEndPacket StairConcrete.bestLoans false 68) +
      measurementCount (Rolling1588.groups false 100 2) + 1720 := by
  obtain ⟨g6, g6'⟩ := v3_group_counts false 43 100 2 (by norm_num)
  rw [StairHostsSchedule.exitHeadPrefix, StairHostsSchedule.hostedEndpoint]
  simp only [StairHostsSchedule.hostedGroup, toffoliCount_append, measurementCount_append,
    StairLoan.rebindMany_counts]
  constructor <;> omega


/-! ## Boundary components (the only plan input that is not a table row) -/

theorem v3_recordEndPacket_counts (divide : Bool) (d : Nat) :
    toffoliCount (StairSchedule.placedEndPacket StairSchedule.recordLoans divide d) =
        toffoliCount (R2SqEp760.endPacket760 divide) ∧
      measurementCount (StairSchedule.placedEndPacket StairSchedule.recordLoans divide d) =
        measurementCount (R2SqEp760.endPacket760 divide) := by
  have e : StairSchedule.recordLoans.endPacket divide d = R2SqEp760.endPacket760 divide := rfl
  rw [StairSchedule.placedEndPacket, e]
  exact renameProgram_counts _ _

/-- Frozen-program boundary: division endpoint = LT18's `endPacket760DivLoan` (+44), the two
converters are LT8's loaned `canon760Loan` / `center760Loan` (+44 each), the multiplication
endpoint slot holds LT19's 44-site loan `endPacket760Loan44 false` (+132): δE = 88, δX = 176. -/
theorem v3_boundary_counts :
    (toffoliCount (renameProgram (OB5.sig 511) StairConcrete.bestLoans.divEndpoint) +
        toffoliCount StairConcrete.bestLoans.canon =
      toffoliCount (R2SqEp760.endPacket760 true) + toffoliCount R2SqEp760.canon760 + 87 ∧
    measurementCount (renameProgram (OB5.sig 511) StairConcrete.bestLoans.divEndpoint) +
        measurementCount StairConcrete.bestLoans.canon =
      measurementCount (R2SqEp760.endPacket760 true) +
        measurementCount R2SqEp760.canon760 + 87) ∧
    (toffoliCount StairConcrete.bestLoans.center +
        toffoliCount (StairSchedule.placedEndPacket StairConcrete.bestLoans false 68) =
      toffoliCount R2SqEp760.center760 + toffoliCount (R2SqEp760.endPacket760 false) + 175 ∧
    measurementCount StairConcrete.bestLoans.center +
        measurementCount (StairSchedule.placedEndPacket StairConcrete.bestLoans false 68) =
      measurementCount R2SqEp760.center760 +
        measurementCount (R2SqEp760.endPacket760 false) + 175) := by
  have x := StairConcrete.placedEndPacket_counts false 68
  norm_num at x
  obtain ⟨x1, x2⟩ := x
  obtain ⟨q1, q2⟩ := v3_recordEndPacket_counts false 68
  obtain ⟨d1, d2⟩ :=
    renameProgram_counts (OB5.sig 511) CompareDecoder.BoundaryLoan.endPacket760DivLoan
  obtain ⟨l1, l2⟩ := CompareDecoder.BoundaryLoan.endPacket760DivLoan_counts
  obtain ⟨k1, k2⟩ := StairBoundaryLoan.canon760Loan_counts
  obtain ⟨n1, n2⟩ := StairBoundaryLoan.center760Loan_counts
  rw [StairConcrete.bestLoans_divEndpoint, StairConcrete.bestLoans_canon,
    StairConcrete.bestLoans_center]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> omega

end ECDSAAdd.Entrant.StairCountsHosted
end Merge_StairCountsHostedTail_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairField13V3_at_StairSideA` -/
section Merge_StairField13V3_at_StairSideA

/-!
# Field 13 (host replay) on CANON v3 (LT25)

On the v3 program the hosted kernels `StairHostsSchedule.entryKernel/exitKernel
checkpointPrimitives hostPlan` differ from the logical kernels
`StairSchedule.entryKernel/exitKernel checkpointPrimitives bestLoans` in exactly
eight slots per kernel: the seven packet groups (deficits 0/14/23/31/37/42/44),
each `rebindMany (exclusiveRoles.drop d) (hostPlan.group …)` of the logical
group, and the first packet, `rebindMany exclusiveRoles (hosts 87)` of the
logical first packet.  Every other piece (phases, segments, terminals, parity
setup / hosted X, endpoints, copy, canon, center, scratch window, `x1N`) is
literally the same program.

A `rebindMany` slot is a wire permutation of the logical piece which moves only
the listed roles and hosts, so it computes the logical piece exactly when those
wires are zero before and after the piece.  This module

* proves that generically (`rebindMany_run_eq_of_clean`, `rename_rebindMany`,
  `slot_local`);
* gives a same-tape chain over an explicit piece list (`Piece`, `Cuts`,
  `run_eq_of_cuts`) whose only obligations are zero bits of the LOGICAL kernel
  at the cut before and after each hosted slot (`CutClean`);
* fixes the exact 25-piece lists of both kernels (`entryPieces`,
  `exitPieces`) and proves they concatenate to the kernels for every primitive
  provider and host plan (`entryPieces_hosted`, `entryPieces_logical`, …);
* concludes field 13 (`StairCertificate.HostReplaySpec concreteAssembly`)
  from the slot cleanliness facts plus field 7 (`LoanReplaySpec`, which
  supplies tape freedom of the logical kernel): `hostReplaySpec_of_slots`.

No hypothesis states a run equality of a hosted kernel.  The x-flag is NOT an
issue on v3: `x1N` is not hosted (`StairHostsSchedule.lastXN` =
`StairSchedule.lastXN`), so the exact `HostReplaySpec` is the right field-13
statement (LT9's `FlagHostReplaySpec A pkP`); a later re-host of `x1N` / the
phases composes with LT9's `kernel_rehost(X)_run_eq`.
-/

section

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

namespace ECDSAAdd.Entrant.StairField13V3

open ECDSAAdd Arithmetic Challenge
open MappedCompressed

attribute [local irreducible] run

/-! ## Swaps and `rebindMany` on clean wires -/

theorem pullState_swap_clean (a b : Wire) (s : State)
    (ha : s.basis a = false) (hb : s.basis b = false) :
    pullState (Equiv.swap a b) s = s := by
  refine State.extensionality _ _ rfl (funext fun q => ?_)
  show s.basis (Equiv.swap a b q) = s.basis q
  rcases eq_or_ne q a with rfl | h1
  · rw [Equiv.swap_apply_left, ha, hb]
  · rcases eq_or_ne q b with rfl | h2
    · rw [Equiv.swap_apply_right, ha, hb]
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

theorem pullState_swap_swap (a b : Wire) (s : State) :
    pullState (Equiv.swap a b) (pullState (Equiv.swap a b) s) = s := by
  refine State.extensionality _ _ rfl (funext fun q => ?_)
  show s.basis (Equiv.swap a b (Equiv.swap a b q)) = s.basis q
  rw [Equiv.swap_apply_self]

/-- One swap of two wires that are zero before and after the piece is
invisible. -/
theorem run_swap_eq_of_clean (a b : Wire) (P : Program) (m : List Bool)
    (s : State) (h0a : s.basis a = false) (h0b : s.basis b = false)
    (h1a : (run P m s).basis a = false) (h1b : (run P m s).basis b = false) :
    run (renameProgram (Equiv.swap a b) P) m s = run P m s := by
  have r := run_rename (Equiv.swap a b) (Equiv.swap a b).injective P m s
  rw [pullState_swap_clean a b s h0a h0b] at r
  have e := congrArg (pullState (Equiv.swap a b)) r
  rw [pullState_swap_swap] at e
  rw [e, pullState_swap_clean a b _ h1a h1b]

theorem mem_cons_append_left {r h q : Wire} {rs hs : List Wire}
    (hq : q ∈ rs ++ hs) : q ∈ (r :: rs) ++ (h :: hs) := by
  simp only [List.mem_append, List.mem_cons] at hq ⊢
  tauto

/-- `rebindMany` is invisible when every rebound role and host is zero before
and after the logical piece. -/
theorem rebindMany_run_eq_of_clean :
    ∀ (rs hs : List Wire) (P : Program) (m : List Bool) (s : State),
      (∀ q ∈ rs ++ hs, s.basis q = false) →
      (∀ q ∈ rs ++ hs, (run P m s).basis q = false) →
      run (StairLoan.rebindMany rs hs P) m s = run P m s
  | [], hs, P, m, s, _, _ => by cases hs <;> rfl
  | _ :: _, [], P, m, s, _, _ => rfl
  | r :: rs, h :: hs, P, m, s, c0, c1 => by
    have ih := rebindMany_run_eq_of_clean rs hs P m s
      (fun q hq => c0 q (mem_cons_append_left hq))
      (fun q hq => c1 q (mem_cons_append_left hq))
    show run (renameProgram (Equiv.swap r h) (StairLoan.rebindMany rs hs P)) m s =
      run P m s
    have mr : r ∈ (r :: rs) ++ (h :: hs) := by simp
    have mh : h ∈ (r :: rs) ++ (h :: hs) := by simp
    rw [run_swap_eq_of_clean r h _ m s (c0 r mr) (c0 h mh)
      (by rw [ih]; exact c1 r mr) (by rw [ih]; exact c1 h mh), ih]

theorem comp_swap (F : Wire → Wire) (hF : Function.Injective F) (a b : Wire) :
    F ∘ (Equiv.swap a b : Wire → Wire) =
      (Equiv.swap (F a) (F b) : Wire → Wire) ∘ F := by
  funext x
  simp only [Function.comp_apply]
  rcases eq_or_ne x a with rfl | h1
  · rw [Equiv.swap_apply_left, Equiv.swap_apply_left]
  · rcases eq_or_ne x b with rfl | h2
    · rw [Equiv.swap_apply_right, Equiv.swap_apply_right]
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2,
        Equiv.swap_apply_of_ne_of_ne (hF.ne h1) (hF.ne h2)]

/-- An injective outer rename transports a `rebindMany`. -/
theorem rename_rebindMany (F : Wire → Wire) (hF : Function.Injective F) :
    ∀ (rs hs : List Wire) (P : Program),
      renameProgram F (StairLoan.rebindMany rs hs P) =
        StairLoan.rebindMany (rs.map F) (hs.map F) (renameProgram F P)
  | [], hs, P => by cases hs <;> rfl
  | _ :: _, [], P => rfl
  | r :: rs, h :: hs, P => by
    show renameProgram F (renameProgram (Equiv.swap r h)
        (StairLoan.rebindMany rs hs P)) =
      renameProgram (Equiv.swap (F r) (F h))
        (StairLoan.rebindMany (rs.map F) (hs.map F) (renameProgram F P))
    rw [renameProgram_comp, comp_swap F hF, ← renameProgram_comp,
      rename_rebindMany F hF rs hs P]

theorem rename_append (f : Wire → Wire) (a b : Program) :
    renameProgram f (a ++ b) = renameProgram f a ++ renameProgram f b := by
  unfold renameProgram
  exact List.map_append

/-! ## Kernel coordinates of the field and of the borrowed low field -/

/-- The field rename `StairSchedule.fieldRename` as one wire map. -/
def fieldMap (q : Wire) : Wire :=
  (Equiv.swap FrontierEntry1591Field.work FrontierEntry1591Field.host)
    (HostOB5.hostSwap q)

theorem fieldMap_injective : Function.Injective fieldMap :=
  (Equiv.injective _).comp HostOB5.hostSwap_injective

theorem fieldRename_eq (P : Program) :
    StairSchedule.fieldRename P = renameProgram fieldMap P := by
  unfold StairSchedule.fieldRename StairSchedule.parityRename
  rw [renameProgram_comp]
  rfl

theorem fieldRename_append (a b : Program) :
    StairSchedule.fieldRename (a ++ b) =
      StairSchedule.fieldRename a ++ StairSchedule.fieldRename b := by
  rw [fieldRename_eq, fieldRename_eq, fieldRename_eq, rename_append]

/-- Kernel coordinates of the borrowed low field (groups, segments,
endpoints, copy, canon, center): `StairSchedule.fieldRename ∘ Prefix1590.borrow`. -/
def lowMap (q : Wire) : Wire := fieldMap (Prefix1590.borrow q)

theorem lowMap_injective : Function.Injective lowMap :=
  fieldMap_injective.comp (Equiv.injective _)

theorem lowRename_eq (P : Program) :
    StairSchedule.fieldRename (renameProgram Prefix1590.borrow P) =
      renameProgram lowMap P := by
  rw [fieldRename_eq, renameProgram_comp]
  rfl

/-! ## Same-tape chain over a piece list -/

/-- One position of a kernel: hosted piece `H`, logical piece `L`, and the
wires `moved` that the hosting relabels (empty for a common piece). -/
structure Piece where
  H : Program
  L : Program
  moved : List Wire

/-- `H` computes `L` (same tape) whenever the moved wires are zero before and
after `L`; same measurement count. -/
structure Piece.Local (pc : Piece) : Prop where
  counts : measurementCount pc.H = measurementCount pc.L
  run_eq : ∀ (m : List Bool) (s : State), (∀ q ∈ pc.moved, s.basis q = false) →
      (∀ q ∈ pc.moved, (run pc.L m s).basis q = false) →
      run pc.H m s = run pc.L m s

/-- A piece that is the same program in both kernels. -/
def common (P : Program) : Piece := ⟨P, P, []⟩

theorem common_local (P : Program) : (common P).Local :=
  ⟨rfl, fun _ _ _ _ => rfl⟩

/-- A hosted slot in coordinates `F`: the kernel contains
`renameProgram F (rebindMany rs hs P)` where the logical kernel contains
`renameProgram F P`. -/
def slot (F : Wire → Wire) (rs hs : List Wire) (P : Program) : Piece :=
  ⟨renameProgram F (StairLoan.rebindMany rs hs P), renameProgram F P,
    (rs ++ hs).map F⟩

theorem slot_local (F : Wire → Wire) (hF : Function.Injective F)
    (rs hs : List Wire) (P : Program) : (slot F rs hs P).Local := by
  refine ⟨?_, fun m s c0 c1 => ?_⟩
  · show measurementCount (renameProgram F (StairLoan.rebindMany rs hs P)) =
      measurementCount (renameProgram F P)
    rw [rename_rebindMany F hF]
    exact (StairLoan.rebindMany_counts _ _ _).2
  · show run (renameProgram F (StairLoan.rebindMany rs hs P)) m s =
      run (renameProgram F P) m s
    rw [rename_rebindMany F hF]
    refine rebindMany_run_eq_of_clean _ _ _ m s (fun q hq => ?_) (fun q hq => ?_)
    · exact c0 q (by rw [← List.map_append] at hq; exact hq)
    · exact c1 q (by rw [← List.map_append] at hq; exact hq)


theorem cutClean_nil (pre : State → Prop) (X : Program) : CutClean pre X [] := by
  intro _ _ _ q hq
  simp at hq

/-- Cut obligations along a piece list after the logical prefix `X`. -/
def Cuts (pre : State → Prop) : Program → List Piece → Prop
  | _, [] => True
  | X, pc :: ps => CutClean pre X pc.moved ∧ CutClean pre (X ++ pc.L) pc.moved ∧
      Cuts pre (X ++ pc.L) ps

theorem run_eq_of_cuts (pre : State → Prop) :
    ∀ (ps : List Piece) (X : Program), (∀ pc ∈ ps, pc.Local) → Cuts pre X ps →
      ∀ s, pre s → ∀ m : List Bool,
        run (X ++ (ps.map Piece.H).flatten) m s =
          run (X ++ (ps.map Piece.L).flatten) m s
  | [], _, _, _, _, _, _ => rfl
  | pc :: ps, X, loc, cs, s, hs, m => by
    have cs' : CutClean pre X pc.moved ∧ CutClean pre (X ++ pc.L) pc.moved ∧
        Cuts pre (X ++ pc.L) ps := cs
    obtain ⟨c0, c1, c⟩ := cs'
    simp only [List.map_cons, List.flatten_cons]
    rw [← List.append_assoc, ← List.append_assoc,
      ← run_eq_of_cuts pre ps (X ++ pc.L) (fun q hq => loc q (by simp [hq]))
        c s hs m]
    have l := loc pc (by simp)
    have cnt : measurementCount (X ++ pc.H) = measurementCount (X ++ pc.L) := by
      rw [measurementCount_append, measurementCount_append, l.counts]
    have key : ∀ m' : List Bool, run (X ++ pc.H) m' s = run (X ++ pc.L) m' s := by
      intro m'
      rw [run_append X pc.H, run_append X pc.L]
      refine l.run_eq _ _ (c0 s hs _) ?_
      have a := c1 s hs m'
      rw [run_append] at a
      exact a
    rw [run_append (X ++ pc.H), run_append (X ++ pc.L), cnt, key]

/-- Index form of the cut obligations: at every slot `j`, the moved wires are
zero at the logical cut before it and at the logical cut after it. -/
theorem cuts_of_index (pre : State → Prop) :
    ∀ (ps : List Piece) (X : Program),
      (∀ j (hj : j < ps.length),
        CutClean pre (X ++ ((ps.take j).map Piece.L).flatten) (ps[j]).moved ∧
          CutClean pre (X ++ ((ps.take (j + 1)).map Piece.L).flatten)
            (ps[j]).moved) →
      Cuts pre X ps
  | [], _, _ => trivial
  | pc :: ps, X, h => by
    show CutClean pre X pc.moved ∧ CutClean pre (X ++ pc.L) pc.moved ∧
      Cuts pre (X ++ pc.L) ps
    refine ⟨?_, ?_, cuts_of_index pre ps (X ++ pc.L) (fun j hj => ?_)⟩
    · have a := (h 0 (by simp)).1
      simpa using a
    · have a := (h 0 (by simp)).2
      simpa using a
    · have a := h (j + 1) (by simp only [List.length_cons]; omega)
      simpa [List.take_succ_cons, List.append_assoc] using a

theorem run_eq_of_index (pre : State → Prop) (ps : List Piece)
    (loc : ∀ pc ∈ ps, pc.Local)
    (cuts : ∀ j (hj : j < ps.length),
      CutClean pre (((ps.take j).map Piece.L).flatten) (ps[j]).moved ∧
        CutClean pre (((ps.take (j + 1)).map Piece.L).flatten) (ps[j]).moved) :
    ∀ s, pre s → ∀ m : List Bool,
      run ((ps.map Piece.H).flatten) m s = run ((ps.map Piece.L).flatten) m s := by
  intro s hs m
  have c : Cuts pre [] ps := cuts_of_index pre ps [] (fun j hj => by
    simpa only [List.nil_append] using cuts j hj)
  have e := run_eq_of_cuts pre ps [] loc c s hs m
  simpa only [List.nil_append] using e

/-! ## The exact piece lists of the two v3 kernels -/

/-- A hosted packet group in the borrowed low field. -/
def groupSlot (h : StairHostsSchedule.HostPlan) (divide : Bool)
    (d first count : Nat) : Piece :=
  ⟨StairSchedule.fieldRename (renameProgram Prefix1590.borrow
      (StairHostsSchedule.hostedGroup h divide d first count)),
    StairSchedule.fieldRename (renameProgram Prefix1590.borrow
      (StairSchedule.placedGroups StairConcrete.bestLoans divide d first count)),
    (StairSchedule.exclusiveRoles.drop d ++ h.group divide d first count).map lowMap⟩

/-- A hosted first packet in the field. -/
def firstSlot (h : StairHostsSchedule.HostPlan) (divide : Bool) : Piece :=
  ⟨StairSchedule.fieldRename (StairLoan.rebindMany StairSchedule.exclusiveRoles (h.firstPacket divide)
      (Rolling1588.placedFirstPacket divide)),
    StairSchedule.fieldRename (Rolling1588.placedFirstPacket divide),
    (StairSchedule.exclusiveRoles ++ h.firstPacket divide).map fieldMap⟩

/-- A common piece of the borrowed low field. -/
def lowCommon (P : Program) : Piece :=
  common (StairSchedule.fieldRename (renameProgram Prefix1590.borrow P))

theorem groupSlot_local (h : StairHostsSchedule.HostPlan) (divide : Bool)
    (d first count : Nat) : (groupSlot h divide d first count).Local := by
  have e : groupSlot h divide d first count =
      slot lowMap (StairSchedule.exclusiveRoles.drop d) (h.group divide d first count)
        (StairSchedule.placedGroups StairConcrete.bestLoans divide d first count) := by
    simp only [groupSlot, slot, lowRename_eq, StairHostsSchedule.hostedGroup]
  rw [e]
  exact slot_local lowMap lowMap_injective _ _ _

theorem firstSlot_local (h : StairHostsSchedule.HostPlan) (divide : Bool) :
    (firstSlot h divide).Local := by
  have e : firstSlot h divide =
      slot fieldMap StairSchedule.exclusiveRoles (h.firstPacket divide)
        (Rolling1588.placedFirstPacket divide) := by
    simp only [firstSlot, slot, fieldRename_eq]
  rw [e]
  exact slot_local fieldMap fieldMap_injective _ _ _







/-! ## Finer per-slot form: hosts need only be zero BEFORE the slot

The "after" half of a slot obligation splits into the roles being zero after
the logical piece (the group cleans its scratch roles) and a static fact: the
hosts are not wires of the logical piece. -/

/-- Logical prefix of a piece list before position `j`. -/
def cut (ps : List Piece) (j : Nat) : Program := ((ps.take j).map Piece.L).flatten

theorem cut_succ : ∀ (ps : List Piece) (j : Nat) (hj : j < ps.length),
    cut ps (j + 1) = cut ps j ++ (ps[j]).L
  | [], _, hj => absurd hj (by simp)
  | pc :: ps, 0, _ => by simp [cut]
  | pc :: ps, j + 1, hj => by
    have ih := cut_succ ps j (by simp only [List.length_cons] at hj; omega)
    simp only [cut, List.take_succ_cons, List.map_cons, List.flatten_cons,
      List.getElem_cons_succ] at ih ⊢
    rw [ih, List.append_assoc]


theorem slot_after (pre : State → Prop) (X : Program) (F : Wire → Wire)
    (hF : Function.Injective F) (rs hs : List Wire) (P : Program)
    (before : CutClean pre X ((rs ++ hs).map F))
    (rolesAfter : CutClean pre (X ++ renameProgram F P) (rs.map F))
    (hostsFresh : ∀ q ∈ hs, q ∉ wires P) :
    CutClean pre (X ++ renameProgram F P) ((rs ++ hs).map F) := by
  intro s h0 m q hq
  rw [List.map_append, List.mem_append] at hq
  rcases hq with hq | hq
  · exact rolesAfter s h0 m q hq
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
    have nf : F x ∉ wires (renameProgram F P) := by
      rw [renameProgram_support]
      intro hm
      obtain ⟨y, hy, hxy⟩ := Finset.mem_image.mp hm
      exact hostsFresh x hx (hF hxy ▸ hy)
    rw [run_append, run_preserves_outside _ _ _ _ nf]
    exact before s h0 _ (F x) (by
      rw [List.map_append]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨x, hx, rfl⟩))

/-- The three parts of one hosted slot at position `j` of `ps`. -/
structure SlotParts (pre : State → Prop) (ps : List Piece) (j : Nat)
    (rs hs : List Wire) (F : Wire → Wire) (P : Program) : Prop where
  before : CutClean pre (cut ps j) ((rs ++ hs).map F)
  rolesAfter : CutClean pre (cut ps (j + 1)) (rs.map F)
  hostsFresh : ∀ q ∈ hs, q ∉ wires P

theorem slotParts_clean (pre : State → Prop) (ps : List Piece) (j : Nat)
    (hj : j < ps.length) (F : Wire → Wire) (hF : Function.Injective F)
    (rs hs : List Wire) (P : Program) (hpc : ps[j] = slot F rs hs P)
    (c : SlotParts pre ps j rs hs F P) :
    CutClean pre (cut ps j) (ps[j]).moved ∧ CutClean pre (cut ps (j + 1)) (ps[j]).moved := by
  have b := c.before
  have r := c.rolesAfter
  rw [cut_succ ps j hj, hpc] at r ⊢
  exact ⟨b, slot_after pre _ F hF rs hs P b r c.hostsFresh⟩

theorem groupSlot_eq (h : StairHostsSchedule.HostPlan) (divide : Bool)
    (d first count : Nat) : groupSlot h divide d first count =
      slot lowMap (StairSchedule.exclusiveRoles.drop d) (h.group divide d first count)
        (StairSchedule.placedGroups StairConcrete.bestLoans divide d first count) := by
  simp only [groupSlot, slot, lowRename_eq, StairHostsSchedule.hostedGroup]

theorem firstSlot_eq (h : StairHostsSchedule.HostPlan) (divide : Bool) :
    firstSlot h divide = slot fieldMap StairSchedule.exclusiveRoles (h.firstPacket divide)
      (Rolling1588.placedFirstPacket divide) := by
  simp only [firstSlot, slot, fieldRename_eq]








end ECDSAAdd.Entrant.StairField13V3

end
end Merge_StairField13V3_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairField13V3ChkPhase_at_StairSideA` -/
section Merge_StairField13V3ChkPhase_at_StairSideA

/-!
# Field 13 on v3: kernel check for the stair `firstPack` (LT29)

The roles in phase coordinates (`phaseHost`: roles 720/721/722 sit on
`base 1542/1026/1541`, the others on themselves) are kept zero by the stair
`firstPack` (decided by the static zero tracker; no run is evaluated).
-/

section

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ECDSAAdd.Entrant.StairField13V3Clean

open ECDSAAdd Arithmetic Challenge MappedCompressed


theorem phaseTargets_window : ∀ q ∈ phaseTargets, 739 ≤ q ∧ q < 739 + 820 := by
  decide +kernel

/-- LT50 (replay budget): two pieces that keep status `true` compose. -/
theorem ztAll_true_append (lo width : Nat) (ws : List Wire) (X Y : Program)
    (hr : ∀ w ∈ ws, lo ≤ w ∧ w < lo + width)
    (hX : ztAll lo width true ws X = true) (hY : ztAll lo width true ws Y = true) :
    ztAll lo width true ws (X ++ Y) = true :=
  ztAll_of_zt lo width true ws _ hr (fun w hw => by
    rw [zt_append, zt_of_ztAll lo width true ws X hr hX w hw]
    exact zt_of_ztAll lo width true ws Y hr hY w hw)

/-- LT50: the codec `pack 87` stays on its row sites. -/
theorem pack87_rows : ∀ r ∈ wires (StairPhysicalPrimitives.pack 87), r ∈ StairPhysicalLayout.rowSites 87 :=
  StairPhysicalPhase.pack_inside 87 StairPhysicalPhase.budget87_mem

/-- LT50 (replay budget): the relabelled codec `pack 87` (≈ 11 s to evaluate) touches no phase
target: its wires are row sites (`pack87_rows`), checked on the closed-form relabelling. -/
theorem keep_pack87 : ztAll 739 820 true phaseTargets
    (renameProgram StairPhysicalLayout.phaseRelabel (StairPhysicalPrimitives.pack 87)) = true := by
  have avoid : (StairPhysicalLayout.rowSites 87).all (fun r =>
      !(StairLoan.maskOf phaseTargets).testBit
        (StairPlaceFast.phaseHostB (StairPlaceFast.fieldPlaceB r))) = true := by
    decide +kernel
  apply ztAll_true_of_not_mem 739 820 _ _ phaseTargets_window
  intro w hw hm
  rw [renameProgram_support, Finset.mem_image] at hm
  obtain ⟨r, hr, rfl⟩ := hm
  have hrow := pack87_rows r hr
  have t := List.all_eq_true.mp avoid r hrow
  have e : StairPhysicalLayout.phaseRelabel r =
      StairPlaceFast.phaseHostB (StairPlaceFast.fieldPlaceB r) := by
    rw [StairPhysicalLayout.phaseRelabel, StairPlaceFast.phaseHost_eqB, StairPlaceFast.fieldPlace_eqB]
  rw [e] at hw
  rw [StairLoan.testBit_maskOf] at t
  simp [hw] at t

/-! K4C (replay budget): the x-word orientation was decided through `xRelabel`, i.e. one
`xSwap` (two 88-entry `find?` scans) per gate (≈ 2.8 s).  `xSwap` fixes every phase target
(`k4p_xSwap_fix`, one bit-mask disjointness check), so the tracker of the `xRelabel` program
equals that of the `phaseRelabel` program (`k4p_zt_x`), which is decided on the closed-form
relabelling. -/

theorem k4p_disj : StairLoan.maskOf phaseTargets &&& StairLoan.maskOf
    ((List.range 88).map (fun k => base (770 + k)) ++ (List.range 88).map StairPhysicalLayout.bSite) =
      0 := by
  decide +kernel

theorem k4p_xSwap_fix (w : Wire) (hw : w ∈ phaseTargets) : StairV3Primitives.xSwap w = w := by
  have away : ∀ q ∈ (List.range 88).map (fun k => base (770 + k)) ++
      (List.range 88).map StairPhysicalLayout.bSite, q ≠ w := by
    intro q hq e
    subst e
    have h3 : (StairLoan.maskOf phaseTargets &&& StairLoan.maskOf
        ((List.range 88).map (fun k => base (770 + k)) ++
          (List.range 88).map StairPhysicalLayout.bSite)).testBit q = false := by
      rw [k4p_disj]
      exact Nat.zero_testBit q
    rw [Nat.testBit_and, StairLoan.testBit_maskOf, StairLoan.testBit_maskOf, decide_eq_true hw,
      decide_eq_true hq] at h3
    exact absurd h3 (by decide)
  rcases StairV3Primitives.xSwap_cases w with ⟨k, mem, e, -⟩ | ⟨k, mem, e, -⟩ | e
  · exact absurd e.symm (away _ (List.mem_append_left _ (List.mem_map.mpr ⟨k, mem, rfl⟩)))
  · exact absurd e.symm (away _ (List.mem_append_right _ (List.mem_map.mpr ⟨k, mem, rfl⟩)))
  · exact e

theorem k4p_zt_x (w : Wire) (hw : StairV3Primitives.xSwap w = w) : ∀ (P : Program) (b : Bool),
    zt w b (renameProgram StairV3Primitives.xRelabel P) =
      zt w b (renameProgram StairPhysicalLayout.phaseRelabel P)
  | [], _ => rfl
  | i :: P, b => by
    simp only [renameProgram, List.map_cons, zt, tgt_rename, isMeas_rename]
    have key : StairV3Primitives.xRelabel (tgt i) = w ↔
        StairPhysicalLayout.phaseRelabel (tgt i) = w := by
      unfold StairV3Primitives.xRelabel
      constructor
      · intro h
        rw [← StairV3Primitives.xSwap_invol (StairPhysicalLayout.phaseRelabel (tgt i)), h, hw]
      · intro h
        rw [h, hw]
    by_cases h : StairPhysicalLayout.phaseRelabel (tgt i) = w
    · rw [if_pos (key.2 h), if_pos h]
      exact k4p_zt_x w hw P _
    · rw [if_neg (fun h' => h (key.1 h')), if_neg h]
      exact k4p_zt_x w hw P b

theorem k4p_orient0 : ztAll 739 820 true phaseTargets
    (renameProgram StairV3Primitives.xRelabel (StairV3Primitives.orient 425)) = true := by
  have fast : ztAll 739 820 true phaseTargets (renameProgram
      (fun q => StairPlaceFast.phaseHostB (StairPlaceFast.fieldPlaceB q))
      (StairV3Primitives.orient 425)) = true := by
    decide +kernel
  have e : renameProgram StairPhysicalLayout.phaseRelabel (StairV3Primitives.orient 425) =
      renameProgram (fun q => StairPlaceFast.phaseHostB (StairPlaceFast.fieldPlaceB q))
        (StairV3Primitives.orient 425) := by
    congr 1
    funext q
    rw [StairPhysicalLayout.phaseRelabel, StairPlaceFast.phaseHost_eqB,
      StairPlaceFast.fieldPlace_eqB]
  rw [← e] at fast
  apply ztAll_of_zt 739 820 true phaseTargets _ phaseTargets_window
  intro w hw
  rw [k4p_zt_x w (k4p_xSwap_fix w hw)]
  exact zt_of_ztAll 739 820 true phaseTargets _ phaseTargets_window fast w hw


set_option maxHeartbeats 0 in

/-- The first-row orientation keeps every phase target clean (from the Fredkin form). -/
theorem k4p_orient : ztAll 739 820 true phaseTargets
    (renameProgram StairV3Primitives.xRelabel (StairV3Primitives.orientFlip 425)) = true := by
  apply ztAll_of_zt 739 820 true phaseTargets _ phaseTargets_window
  intro w hw
  have h := zt_of_ztAll 739 820 true phaseTargets _ phaseTargets_window k4p_orient0 w hw
  unfold StairV3Primitives.orientFlip StairV3Primitives.orientFullFlip
  rw [FlipSwap.zt_rename_flip' _ _ _ _ _ _ (by simp [StairCodec.reg])]
  exact h

theorem chk_pkeep_encNew : ztAll 739 820 true phaseTargets ParityCodec5New.encode = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem chk_pkeep_encA : ztAll 739 820 true phaseTargets (Rolling1588.codeEncode true) = true := by
  decide +kernel

end ECDSAAdd.Entrant.StairField13V3Clean

end
end Merge_StairField13V3ChkPhase_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairField13V3ChkSegF_at_StairSideA` -/
section Merge_StairField13V3ChkSegF_at_StairSideA

/-!
# Field 13 on v3: kernel checks for `EntryClean` / `ExitClean` (LT29): forward rows

Static zero tracker `ztAll` (`StairField13V3ZT`) on the segment programs in
their own unrenamed coordinates.

LT46 (replay budget): the segments are no longer evaluated by the kernel
(≈ 1.8 ms per gate, 190 s per module).  Every large component (unpack, tick,
moved middle walk, pack) has its wires inside the row list `rowSitesL B`
(`StairPhysicalPrimitives.*_rows`), and no row site lies in the role window
`[736, 781)` (one Boolean check per row); a wire that a program does not touch
keeps its status (`zt_of_not_mem`).  Only the two small components of a segment
(orientation and the record packet codec) are still evaluated.
-/

section

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ECDSAAdd.Entrant.StairField13V3Clean

open ECDSAAdd Arithmetic Challenge MappedCompressed
open StairPhysicalLayout StairPhysicalPrimitives

/-- No row site is in the role window. -/
theorem rowsWindowF : ∀ B ∈ budgets,
    (rowSitesL B).all (fun q => !(Nat.ble 736 q && Nat.blt q 781)) = true := by
  intro B hB
  simp only [budgets, List.mem_cons, List.not_mem_nil, or_false] at hB
  rcases hB with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

theorem rows_roleF (B : Nat) (hB : B ∈ budgets) (w : Wire) (hw : w ∈ rolesL)
    (h : w ∈ rowSitesL B) : False := by
  have hb := List.all_eq_true.mp (rowsWindowF B hB) w h
  have hwin := rolesL_window w hw
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff] at hb
  rcases hb with hb | hb
  · rw [Nat.ble_eq_true_of_le hwin.1] at hb; exact Bool.noConfusion hb
  · have : Nat.blt w 781 = true := Nat.ble_eq_true_of_le hwin.2
    rw [this] at hb; exact Bool.noConfusion hb

/-- A program whose wires are row sites keeps every role. -/
theorem zt_rowF (B : Nat) (hB : B ∈ budgets) (P : Program)
    (sub : ∀ q ∈ wires P, q ∈ rowSitesL B) (w : Wire) (hw : w ∈ rolesL) :
    zt w true P = true :=
  zt_of_not_mem w P true (fun h => rows_roleF B hB w hw (sub w h))

theorem zt_smallF (P : Program) (h : ztAll 736 45 true rolesL P = true) (w : Wire)
    (hw : w ∈ rolesL) : zt w true P = true :=
  zt_of_ztAll 736 45 true rolesL P rolesL_window h w hw

/-- Converse of `zt_of_ztAll` on the role window. -/
theorem ztAll_rolesF (P : Program) (h : ∀ w ∈ rolesL, zt w true P = true) :
    ztAll 736 45 true rolesL P = true := by
  unfold ztAll
  rw [List.all_eq_true]
  intro w hw
  have win := rolesL_window w hw
  rw [ztM_spec 736 45 P _ w win.1 win.2]
  have lt : w - 736 < 45 := Nat.sub_lt_left_of_lt_add win.1 win.2
  have init : (if true = true then 2 ^ 45 - 1 else 0 : Nat).testBit (w - 736) = true := by
    rw [if_pos rfl, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true lt
  rw [init]
  exact h w hw

-- assemble.py: dropped ECDSAAdd.Entrant.StairField13V3Clean.chk_fsegOrient87
theorem chk_fsegPacket87 : ztAll 736 45 true (rolesL)
    (renameProgram (OB5.sig 450) (Rolling1588.Integer.packFirst base true 450)) = true := by
  decide +kernel


-- assemble.py: dropped ECDSAAdd.Entrant.StairField13V3Clean.chk_fsegOrient62
theorem chk_fsegPacket62 : ztAll 736 45 true (rolesL)
    (renameProgram (OB5.sig 465) (Rolling1588.Integer.packFirst base true 465)) = true := by
  decide +kernel


-- assemble.py: dropped ECDSAAdd.Entrant.StairField13V3Clean.chk_fsegOrient47
theorem chk_fsegPacket47 : ztAll 736 45 true (rolesL)
    (renameProgram (OB5.sig 480) (Rolling1588.Integer.packFirst base true 480)) = true := by
  decide +kernel


-- assemble.py: dropped ECDSAAdd.Entrant.StairField13V3Clean.chk_fsegOrient32
theorem chk_fsegPacket32 : ztAll 736 45 true (rolesL)
    (renameProgram (OB5.sig 490) (Rolling1588.Integer.packFirst base true 490)) = true := by
  decide +kernel


-- assemble.py: dropped ECDSAAdd.Entrant.StairField13V3Clean.chk_fsegOrient22
theorem chk_fsegPacket22 : ztAll 736 45 true (rolesL)
    (renameProgram (OB5.sig 500) (Rolling1588.Integer.packFirst base true 500)) = true := by
  decide +kernel


end ECDSAAdd.Entrant.StairField13V3Clean

end
end Merge_StairField13V3ChkSegF_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairField13V3ChkSegR_at_StairSideA` -/
section Merge_StairField13V3ChkSegR_at_StairSideA

/-!
# Field 13 on v3: kernel checks for `EntryClean` / `ExitClean` (LT29): reverse rows

Static zero tracker `ztAll` (`StairField13V3ZT`) on the segment programs in
their own unrenamed coordinates.

LT46 (replay budget): the segments are no longer evaluated by the kernel
(≈ 1.8 ms per gate, 190 s per module).  Every large component (unpack, tick,
moved middle walk, pack) has its wires inside the row list `rowSitesL B`
(`StairPhysicalPrimitives.*_rows`), and no row site lies in the role window
`[736, 781)` (one Boolean check per row); a wire that a program does not touch
keeps its status (`zt_of_not_mem`).  Only the two small components of a segment
(orientation and the record packet codec) are still evaluated.
-/

section

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ECDSAAdd.Entrant.StairField13V3Clean

open ECDSAAdd Arithmetic Challenge MappedCompressed
open StairPhysicalLayout StairPhysicalPrimitives StairPhysicalPrimitivesFix505

/-- No row site is in the role window. -/
theorem rowsWindowR : ∀ B ∈ budgets,
    (rowSitesL B).all (fun q => !(Nat.ble 736 q && Nat.blt q 781)) = true := by
  intro B hB
  simp only [budgets, List.mem_cons, List.not_mem_nil, or_false] at hB
  rcases hB with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

theorem rows_roleR (B : Nat) (hB : B ∈ budgets) (w : Wire) (hw : w ∈ rolesL)
    (h : w ∈ rowSitesL B) : False := by
  have hb := List.all_eq_true.mp (rowsWindowR B hB) w h
  have hwin := rolesL_window w hw
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff] at hb
  rcases hb with hb | hb
  · rw [Nat.ble_eq_true_of_le hwin.1] at hb; exact Bool.noConfusion hb
  · have : Nat.blt w 781 = true := Nat.ble_eq_true_of_le hwin.2
    rw [this] at hb; exact Bool.noConfusion hb

/-- A program whose wires are row sites keeps every role. -/
theorem zt_rowR (B : Nat) (hB : B ∈ budgets) (P : Program)
    (sub : ∀ q ∈ wires P, q ∈ rowSitesL B) (w : Wire) (hw : w ∈ rolesL) :
    zt w true P = true :=
  zt_of_not_mem w P true (fun h => rows_roleR B hB w hw (sub w h))

theorem zt_smallR (P : Program) (h : ztAll 736 45 true rolesL P = true) (w : Wire)
    (hw : w ∈ rolesL) : zt w true P = true :=
  zt_of_ztAll 736 45 true rolesL P rolesL_window h w hw

/-- Converse of `zt_of_ztAll` on the role window. -/
theorem ztAll_rolesR (P : Program) (h : ∀ w ∈ rolesL, zt w true P = true) :
    ztAll 736 45 true rolesL P = true := by
  unfold ztAll
  rw [List.all_eq_true]
  intro w hw
  have win := rolesL_window w hw
  rw [ztM_spec 736 45 P _ w win.1 win.2]
  have lt : w - 736 < 45 := Nat.sub_lt_left_of_lt_add win.1 win.2
  have init : (if true = true then 2 ^ 45 - 1 else 0 : Nat).testBit (w - 736) = true := by
    rw [if_pos rfl, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true lt
  rw [init]
  exact h w hw

-- assemble.py: dropped ECDSAAdd.Entrant.StairField13V3Clean.chk_rsegOrient22
theorem chk_rsegPacket22 : ztAll 736 45 true (rolesL)
    (renameProgram (OB5.sig 500) (Rolling1588.unpackAtTick true 500)) = true := by
  decide +kernel


-- assemble.py: dropped ECDSAAdd.Entrant.StairField13V3Clean.chk_rsegOrient32
theorem chk_rsegPacket32 : ztAll 736 45 true (rolesL)
    (renameProgram (OB5.sig 490) (Rolling1588.unpackAtTick true 490)) = true := by
  decide +kernel


-- assemble.py: dropped ECDSAAdd.Entrant.StairField13V3Clean.chk_rsegOrient47
theorem chk_rsegPacket47 : ztAll 736 45 true (rolesL)
    (renameProgram (OB5.sig 480) (Rolling1588.unpackAtTick true 480)) = true := by
  decide +kernel


-- assemble.py: dropped ECDSAAdd.Entrant.StairField13V3Clean.chk_rsegOrient62
theorem chk_rsegPacket62 : ztAll 736 45 true (rolesL)
    (renameProgram (OB5.sig 465) (Rolling1588.unpackAtTick true 465)) = true := by
  decide +kernel


-- assemble.py: dropped ECDSAAdd.Entrant.StairField13V3Clean.chk_rsegOrient87
theorem chk_rsegPacket87 : ztAll 736 45 true (rolesL)
    (renameProgram (OB5.sig 450) (Rolling1588.unpackAtTick true 450)) = true := by
  decide +kernel




end ECDSAAdd.Entrant.StairField13V3Clean

end
end Merge_StairField13V3ChkSegR_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairField2V3Core_at_StairSideA` -/
section Merge_StairField2V3Core_at_StairSideA

/-!
# LT21: field 2 on CANON v3 — reduction to the two arithmetic cores

v3 port of LT14's `StairChainWitness.compositionOfCores` (which imported the
old-layout `StairChainPredicates`).  Everything except the two arithmetic run
equalities is proved here:

* `compositionOfCores entryCore exitCore : ConcreteComposition concreteAssembly`
* `field2_of_cores entryCore exitCore :
    CodecFunctionalSpec concreteAssembly → CheckpointReplaySpec concreteAssembly`
  (= the certificate's `checkpoint_composition` field type).

Each core is further split (`entryCore_of_split`, `exitCore_of_split`) into a
*basis* simulation with the empty tape and a *phase* statement.  The basis
evolution of `run` ignores the tape (`run_basis_records`), so the basis part is
a purely classical simulation; the record side is tape-free on the relevant
states, so only the staircase phase has to be matched.
-/

section

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.StairField2V3Core

open ECDSAAdd Arithmetic RecordedQuantum Challenge
open MappedCompressed Secp256k1 BalancedField











/-- Variable-program form: the second half of a tape-free split is tape-free
on every reachable intermediate state. -/
theorem tapeFree_tail (O R K : Program) (hK : O ++ R = K) (s : State)
    (free : StairField2V3Replay.TapeFree K s) (records : List Bool) (t : State)
    (ht : t = run O records s) : StairField2V3Replay.TapeFree R t := by
  subst hK
  subst ht
  intro m n
  exact StairField2V3Replay.nested_tapeFree _ _ s free records m records n




/-! ## Basis / phase split of a core -/



end ECDSAAdd.Entrant.StairField2V3Core

end
end Merge_StairField2V3Core_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairField2V3Entry_at_StairSideA` -/
section Merge_StairField2V3Entry_at_StairSideA

/-!
# LT21: the division core of field 2 as a coupled chain (generic in the primitives)

Both arithmetic programs are cut into the same list of pieces
(`selArith_shape`, `refArith_shape`):

```
selected  : W ++ J0sel ++ FP ++ G(1,84) ++ S425 ++ G(85,5) ++ S450 ++ G(90,3) ++ S465 ++ G(93,3)
              ++ S480 ++ G(96,2) ++ S490 ++ G(98,2) ++ LAST ++ TAIL
reference : W ++ J0ref ++ FP ++ G(1,84) ++        G(85,5) ++        G(90,3) ++        G(93,3)
              ++        G(96,2) ++        G(98,2) ++         TAIL
```
`W` = native forward + record ticks 1..424 (shared), `FP` = placed first packet + scratch
clear (shared), `G` = lifted record packet groups (shared), `TAIL` = lifted suffix
(groups 100..101, endpoint, copy, canon) + unprefix + X + setup (shared).
`J0sel` = `phaseHost firstPack` (the clear is inside the v3 terminal block), `J0ref` = `phaseHost (ticks 425..504 ++ record
terminal ++ clear) ++ setup ++ X`; `S…` = lifted staircase segments; `LAST` = lifted
`forwardLast ++ setup ++ X`.

`EntryPlan p` collects exactly the remaining obligations: one junction, five segment
steps, the last segment, the avoidance of the six group blocks and the first packet, and
the locality of the side conditions.  `entryArith_of_plan` turns a plan into the run
equality for independent tapes.
-/

section

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.StairField2V3Entry

open ECDSAAdd Arithmetic RecordedQuantum Challenge
open MappedCompressed
open StairField2V3Replay StairField2V3Couple

/-! ## Pieces -/













/-! ## Shape lemmas (variable programs only) -/










/-! ## The plan -/




-- assemble.py: dropped ECDSAAdd.Entrant.StairField2V3Entry.RowRel
theorem crel_eq_shared (P : Program) : CRel Eq Eq P P := by
  rintro s t rfl fresh
  exact ⟨fresh, rfl⟩

/-- Selected-only step followed by the rest; the reference list keeps its shape. -/
theorem crel_sel_cons {A B C : State → State → Prop} {P P' Q' : Program}
    (h1 : CRel A B P []) (h2 : CRel B C P' Q') : CRel A C (P ++ P') Q' := by
  have h := crel_append h1 h2
  simpa only [List.nil_append] using h



theorem junction_track_gen {B : State → State → Prop} {P Q : Program}
    (pre : State → Prop) (X : Program)
    (h : CRel (fun s t => s = t ∧ ReachBy pre X s) B P Q) :
    CRel (fun s t => s = t ∧ ReachBy pre X s)
      (fun s t => B s t ∧ ReachBy pre (X ++ Q) t) P Q := by
  rintro s t ⟨rfl, hR⟩ fresh
  obtain ⟨old, hB⟩ := h s s ⟨rfl, hR⟩ fresh
  refine ⟨old, hB, ?_⟩
  obtain ⟨s0, m, hs0, hs⟩ := hR
  refine ⟨s0, padTape (measurementCount X) m ++ old, hs0, ?_⟩
  rw [hs]
  exact nested_run_eq_append X Q m old s0





end ECDSAAdd.Entrant.StairField2V3Entry

end
end Merge_StairField2V3Entry_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairField2V3ExitCore_at_StairSideA` -/
section Merge_StairField2V3ExitCore_at_StairSideA

/-!
# Field 2, multiplication side: the exit core on CANON v3 (LT24)

`exitCore` is the multiplication half of field 2 (`checkpoint_composition`) in
LT14's `StairChainWitness.compositionOfCores` form, stated directly on the v3
programs: after the (unchanged, record) multiplication opening, the staircase
remainder computes exactly what the record remainder computes, for independent
measurement tapes.

This module fixes the statement and splits both remainders into the same
named blocks:

* selected  = `S0 · SX · WT · G98 · W500 · G96 · W490 · G93 · W480 · G90 · W465 · G85 · W450 · G1 · Tail · FU · Fin`
* reference = `S0 · G98 · G96 · G93 · G90 · G85 · G1 · Tail · XS · RefWalk · Fin`

(`G*` = record packet groups, `W*` = the staircase reverse segments, `WT` =
`RSegLast`, `SX`/`XS` = parity setup and hosted X, `FU` = first-row unpack,
`RefWalk` = the record reverse terminal and unticks `505 .. 425`, `Fin` = the
common record unticks `424 .. 1` and `x1N`).
-/

section

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

namespace ECDSAAdd.Entrant.StairExitLT24

open ECDSAAdd Arithmetic RecordedQuantum Challenge
open MappedCompressed DirectSkywalk

abbrev L : StairSchedule.StairLoans := StairSchedule.recordLoans

/-! ## The statement -/









/-! ## Named blocks -/

/-- Field-tail wrapper of the logical exit head (`fieldRename ∘ borrow`). -/
def wrap (Q : Program) : Program :=
  StairSchedule.fieldRename (renameProgram Prefix1590.borrow Q)




def XS : Program := StairSchedule.hostedX ++ StairSchedule.paritySetup

/-- Placed record packet groups `j .. j + n - 1` (run downwards). -/
def G (j n : Nat) : Program :=
  wrap (renameProgram (OB5.sig 511) (Rolling1588.groups false j n))








/-! ## Splitting lemmas -/





/-! ## The two remainders in block form -/




end ECDSAAdd.Entrant.StairExitLT24

end
end Merge_StairField2V3ExitCore_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairField2V3ExitPlanFree_at_StairSideA` -/
section Merge_StairField2V3ExitPlanFree_at_StairSideA

/-! # LT21: the record multiplication kernel is tape-free on `ExitPre k` -/

section

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

namespace ECDSAAdd.Entrant.StairField2V3ExitPlanFree

open ECDSAAdd Arithmetic RecordedQuantum Challenge
open MappedCompressed Secp256k1 BalancedField
open StairField2V3Replay


attribute [local irreducible] run wires Rolling1588.exitFieldHosted

/-! ## Record tape-freeness -/

theorem append_run_eqN (P Q R : Program) (s : State) (m : List Bool)
    (records : measurementCount P = measurementCount Q)
    (same : ∀ r, run P r s = run Q r s) :
    run (P ++ R) m s = run (Q ++ R) m s := by
  rw [run_append, run_append, records, same]


end ECDSAAdd.Entrant.StairField2V3ExitPlanFree

end
end Merge_StairField2V3ExitPlanFree_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairField2V3ExitPlanShape_at_StairSideA` -/
section Merge_StairField2V3ExitPlanShape_at_StairSideA

/-!
# LT21: the multiplication core of field 2 as a coupled chain

Both remainders are cut into the same pieces (`selRem_shape`, `refRem_shape`):

```
selected  : HEAD ++ FIRST ++ g(98,2) ++ R490 ++ g(96,2) ++ R480 ++ g(93,3) ++ R465 ++ g(90,3)
              ++ R450 ++ g(85,5) ++ R425 ++ g(1,84) ++ LOW ++ CLOSEsel ++ CLOSE
reference : HEAD ++         g(98,2) ++        g(96,2) ++        g(93,3) ++        g(90,3)
              ++        g(85,5) ++        g(1,84) ++ LOW ++ CLOSEref ++ CLOSE
```
`HEAD` = setup + X + scratch clear + lifted (center, copy, endpoint, groups 101..100)
(shared); `FIRST` = setup + X + lifted `reverseLast`; `R…` = lifted reverse segments;
`LOW` = unprefix + first packet (shared); `CLOSEsel` = `phaseHost firstUnpack` (clear inside the v3 terminal),
`CLOSEref` = X + setup + `phaseHost (clear ++ tickR ++ unpack 510 ++ candidate15 ++ unticks
505..425)`; `CLOSE` = `phaseHost (unticks 424..1 ++ x1N k)` (shared).
-/

section

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.StairField2V3ExitPlan

open ECDSAAdd Arithmetic RecordedQuantum Challenge
open MappedCompressed
open StairField2V3Replay StairField2V3Couple StairField2V3Entry

/-! ## Pieces -/











/-! ## Shape lemmas -/



theorem groups_false_101 : Rolling1588.groups false 1 101 =
    Rolling1588.groups false 100 2 ++ (Rolling1588.groups false 98 2 ++
      (Rolling1588.groups false 96 2 ++ (Rolling1588.groups false 93 3 ++
        (Rolling1588.groups false 90 3 ++ (Rolling1588.groups false 85 5 ++
          Rolling1588.groups false 1 84))))) := by
  rw [show (101 : Nat) = 84 + 17 from rfl, groups_false_add,
    show (17 : Nat) = 5 + 12 from rfl, groups_false_add,
    show (12 : Nat) = 3 + 9 from rfl, groups_false_add,
    show (9 : Nat) = 3 + 6 from rfl, groups_false_add,
    show (6 : Nat) = 2 + 4 from rfl, groups_false_add,
    show (4 : Nat) = 2 + 2 from rfl, groups_false_add]
  simp only [List.append_assoc]

theorem reverse_add (isA : Bool) :
    ∀ (a b i : Nat), Rolling1588.reverse isA i (a + b) =
      Rolling1588.reverse isA (i + a) b ++ Rolling1588.reverse isA i a
  | 0, b, i => by simp [Rolling1588.reverse]
  | a + 1, b, i => by
      have h : a + 1 + b = (a + b) + 1 := by omega
      rw [h]
      simp only [Rolling1588.reverse, List.append_assoc]
      rw [reverse_add isA a b (i + 1)]
      have hi : i + 1 + a = i + (a + 1) := by omega
      rw [hi, List.append_assoc]

theorem reverse_505 : Rolling1588.reverse true 1 505 =
    Rolling1588.reverse true 425 81 ++ Rolling1588.reverse true 1 424 := by
  rw [show (505 : Nat) = 424 + 81 from rfl, reverse_add]



end ECDSAAdd.Entrant.StairField2V3ExitPlan

end
end Merge_StairField2V3ExitPlanShape_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairField2V3Delta_at_StairSideA` -/
section Merge_StairField2V3Delta_at_StairSideA

/-!
# LT21: the v3 difference sets and the discharged group obligations

`Δv B := fieldPlace '' futurePayload B` (kernel coordinates).  All twelve
group-avoidance fields of `EntryPlan` / `ExitPlan` are proved here, so the
plans reduce to `EntryPlanV3` / `ExitPlanV3` (side conditions, junctions,
segment steps; division also the first packet).
-/

section

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

namespace ECDSAAdd.Entrant.StairField2V3Delta

open ECDSAAdd Arithmetic RecordedQuantum Challenge
open MappedCompressed
open StairField2V3Replay StairField2V3Couple StairField2V3Entry StairField2V3ExitPlan
open StairPhysicalLayout


/-- Row budgets in plan order (rows 425, 450, 465, 480, 490, 500). -/
def rowBudget (i : Fin 6) : Nat := [87, 62, 47, 32, 22, 12].getD i.val 0

def Δrow (i : Fin 6) : Finset Wire := Δv (rowBudget i)

theorem fieldPlace_injective : Function.Injective StairOuterPlacement.fieldPlace := by
  intro a b h
  unfold StairOuterPlacement.fieldPlace at h
  exact Prefix1590.borrow.injective (HostOB5.hostSwap_injective
    ((Equiv.swap FrontierEntry1591Field.work FrontierEntry1591Field.host).injective h))

theorem liftF_wires (P : Program) (q : Wire) (hq : q ∈ wires (liftF P)) :
    ∃ r ∈ wires P, q = StairOuterPlacement.fieldPlace r := by
  unfold liftF StairSchedule.fieldRename StairSchedule.parityRename at hq
  rw [renameProgram_support, renameProgram_support, renameProgram_support] at hq
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hb
  exact ⟨c, hc, rfl⟩

theorem lift_away (B : Nat) (P : Program)
    (h : ∀ r ∈ futurePayload B, r ∉ wires P) :
    ∀ q ∈ Δv B, q ∉ wires (liftF P) := by
  intro q hq hw
  obtain ⟨r, hr, rfl⟩ := liftF_wires P q hw
  simp only [Δv, List.mem_toFinset, List.mem_map] at hq
  obtain ⟨f, hf, he⟩ := hq
  rw [fieldPlace_injective he] at hf
  exact h r hf hr

theorem grp_away (B : Nat) (hB : B ∈ budgets) (j n : Nat) (h : j + n ≤ startFor B / 5) :
    ∀ q ∈ Δv B, q ∉ wires (grp j n) :=
  lift_away B _ (StairField2V3Groups.groups_avoid_payload true B hB n j h)

theorem grpF_away (B : Nat) (hB : B ∈ budgets) (j n : Nat) (h : j + n ≤ startFor B / 5) :
    ∀ q ∈ Δv B, q ∉ wires (grpF j n) :=
  lift_away B _ (StairField2V3Groups.groups_avoid_payload false B hB n j h)

/-! ## Plans with the v3 difference sets -/






end ECDSAAdd.Entrant.StairField2V3Delta

end
end Merge_StairField2V3Delta_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairField2V3ExitTrips_at_StairSideA` -/
section Merge_StairField2V3ExitTrips_at_StairSideA

/-!
# Primitive round trips for the exit rows (LT24)

Every staircase reverse row is the mirror of the corresponding forward row;
the row round trip `Wᵢ ∘ Fᵢ = id` splits into primitive trips.  This module
proves the placement-only ones and the codec ones (from field 1's
`FunctionalSpec` only):

* `codec_pack_unpack` / `codec_unpack_pack` — `StairCodec.unpack ∘ pack = id`
  on `CodecInput` states and `pack ∘ unpack = id` on `CompactCode` states;
* `run_flatten_reverse` — pairwise wire-disjoint blocks run in any order
  (here: reversed);
* `relocate_trip`, `unrelocate_trip`, `phaseB_trip` — unconditional (CX moves);
* `orient_trip` — the codec orientation is an involution (unconditional);
* `pack_trip`, `unpack_trip` — the physical row codec
  (`signExt · pack · relocate`, `unrelocate · unpack · signExt`).
-/

section

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

namespace ECDSAAdd.Entrant.StairField2V3ExitTrips

open ECDSAAdd Arithmetic RecordedQuantum Challenge
open StairField2V3ExitGates

/-! ## Codec trips from the functional specification -/

private theorem declared_cases (L : StairCodec.Layout) (B : Nat) (q : Wire)
    (hq : q ∈ StairCodec.declaredSites L B) :
    q ∈ StairCodec.reg L.S B ∨ q ∈ StairCodec.reg L.D B ∨
      q ∈ StairCodec.workSites L B := by
  unfold StairCodec.declaredSites at hq
  simp only [List.mem_append] at hq
  tauto

theorem codecInput_declared_eq (L : StairCodec.Layout) (B u v : Nat)
    (sigma : Bool) (a b : BasisState)
    (ha : StairCodec.CodecInput L B u v sigma a)
    (hb : StairCodec.CodecInput L B u v sigma b) :
    ∀ q ∈ StairCodec.declaredSites L B, a q = b q := by
  intro q hq
  rcases declared_cases L B q hq with hS | hD | hW
  · exact (regValue_eq_iff _ a b).mp (ha.1.trans hb.1.symm) q hS
  · exact (regValue_eq_iff _ a b).mp (ha.2.1.trans hb.2.1.symm) q hD
  · rw [ha.2.2 q hW, hb.2.2 q hW]

theorem codec_pack_unpack (L : StairCodec.Layout) (B u v : Nat) (sigma : Bool)
    (spec : StairCodec.FunctionalSpec L B)
    (domain : StairCodec.CodecDomain B u v sigma) (nodup : L.Nodup B)
    (s : State) (m n : List Bool)
    (input : StairCodec.CodecInput L B u v sigma s.basis) :
    run (StairCodec.unpack L B) n (run (StairCodec.pack L B) m s) = s := by
  have hspec := spec.2.2 u v sigma domain nodup
  have packed := hspec.1 s m input
  have unpacked := hspec.2 (run (StairCodec.pack L B) m s) n packed.2
  have lower : 3 ≤ B := domain.1
  apply State.extensionality
  · exact unpacked.1.trans packed.1
  · funext q
    by_cases hq : q ∈ StairCodec.declaredSites L B
    · exact codecInput_declared_eq L B u v sigma _ _ unpacked.2 input q hq
    · have hp : q ∉ wires (StairCodec.pack L B) := fun used =>
        hq (List.mem_toFinset.mp (StairCodec.pack_support L B lower used))
      have hu : q ∉ wires (StairCodec.unpack L B) := fun used =>
        hq (List.mem_toFinset.mp (StairCodec.unpack_support L B lower used))
      rw [run_preserves_outside _ _ _ q hu, run_preserves_outside _ _ _ q hp]

private theorem mem_reg (f : Nat → Wire) (n : Nat) (q : Wire) (hq : q ∈ StairCodec.reg f n) :
    ∃ i, i < n ∧ q = f i := by
  simp only [StairCodec.reg, List.mem_map, List.mem_range] at hq
  obtain ⟨i, hi, rfl⟩ := hq
  exact ⟨i, hi, rfl⟩

private theorem mem_reg_of (f : Nat → Wire) (n i : Nat) (hi : i < n) :
    f i ∈ StairCodec.reg f n := by
  simp only [StairCodec.reg, List.mem_map, List.mem_range]
  exact ⟨i, hi, rfl⟩

theorem compactCode_declared_eq (L : StairCodec.Layout) (B u v : Nat) (hB : 3 ≤ B)
    (sigma : Bool) (a b : BasisState)
    (ha : StairCodec.CompactCode L B u v sigma a)
    (hb : StairCodec.CompactCode L B u v sigma b) :
    ∀ q ∈ StairCodec.declaredSites L B, a q = b q := by
  obtain ⟨ha1, ha2, ha3, ha4, ha5, ha6⟩ := ha
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6⟩ := hb
  intro q hq
  rcases declared_cases L B q hq with hS | hD | hW
  · exact (regValue_eq_iff _ a b).mp (ha5.trans hb5.symm) q hS
  · obtain ⟨i, hi, rfl⟩ := mem_reg L.D B q hD
    by_cases h1 : i < B - 2
    · exact (regValue_eq_iff _ a b).mp (ha2.trans hb2.symm) _ (mem_reg_of L.D (B - 2) i h1)
    · by_cases h2 : i = B - 2
      · subst h2; rw [ha3, hb3]
      · have h3 : i = B - 1 := by omega
        subst h3; rw [ha4, hb4]
  · unfold StairCodec.workSites at hW
    simp only [List.mem_append] at hW
    rcases hW with (((hA | hC) | hzt) | hl) | hh
    · exact (regValue_eq_iff _ a b).mp (ha1.trans hb1.symm) q hA
    · have m : q ∈ StairCodec.reg L.C (B - 2) ++ [L.z, L.t] ++ (StairCodec.lowDecoder L B).sites ++
          (StairCodec.highDecoder L B).sites := by simp only [List.mem_append]; tauto
      rw [ha6 q m, hb6 q m]
    · have m : q ∈ StairCodec.reg L.C (B - 2) ++ [L.z, L.t] ++ (StairCodec.lowDecoder L B).sites ++
          (StairCodec.highDecoder L B).sites := by simp only [List.mem_append]; tauto
      rw [ha6 q m, hb6 q m]
    · have m : q ∈ StairCodec.reg L.C (B - 2) ++ [L.z, L.t] ++ (StairCodec.lowDecoder L B).sites ++
          (StairCodec.highDecoder L B).sites := by simp only [List.mem_append]; tauto
      rw [ha6 q m, hb6 q m]
    · have m : q ∈ StairCodec.reg L.C (B - 2) ++ [L.z, L.t] ++ (StairCodec.lowDecoder L B).sites ++
          (StairCodec.highDecoder L B).sites := by simp only [List.mem_append]; tauto
      rw [ha6 q m, hb6 q m]

theorem codec_unpack_pack (L : StairCodec.Layout) (B u v : Nat) (sigma : Bool)
    (spec : StairCodec.FunctionalSpec L B)
    (domain : StairCodec.CodecDomain B u v sigma) (nodup : L.Nodup B)
    (s : State) (m n : List Bool)
    (code : StairCodec.CompactCode L B u v sigma s.basis) :
    run (StairCodec.pack L B) n (run (StairCodec.unpack L B) m s) = s := by
  have hspec := spec.2.2 u v sigma domain nodup
  have unpacked := hspec.2 s m code
  have packed := hspec.1 (run (StairCodec.unpack L B) m s) n unpacked.2
  have lower : 3 ≤ B := domain.1
  apply State.extensionality
  · exact packed.1.trans unpacked.1
  · funext q
    by_cases hq : q ∈ StairCodec.declaredSites L B
    · exact compactCode_declared_eq L B u v lower sigma _ _ packed.2 code q hq
    · have hp : q ∉ wires (StairCodec.pack L B) := fun used =>
        hq (List.mem_toFinset.mp (StairCodec.pack_support L B lower used))
      have hu : q ∉ wires (StairCodec.unpack L B) := fun used =>
        hq (List.mem_toFinset.mp (StairCodec.unpack_support L B lower used))
      rw [run_preserves_outside _ _ _ q hp, run_preserves_outside _ _ _ q hu]

/-! ## Reordering wire-disjoint blocks -/

theorem wires_flatten_mem (L : List Program) (q : Wire) (hq : q ∈ wires L.flatten) :
    ∃ P ∈ L, q ∈ wires P := by
  induction L with
  | nil => simp [wires] at hq
  | cons P L ih =>
      simp only [List.flatten_cons, wires_append, Finset.mem_union] at hq
      rcases hq with h | h
      · exact ⟨P, by simp, h⟩
      · obtain ⟨Q, hQ, hq⟩ := ih h
        exact ⟨Q, by simp [hQ], hq⟩

theorem run_flatten_reverse (L : List Program)
    (hd : L.Pairwise (fun P Q => Disjoint (wires P) (wires Q))) (s : State) :
    run L.reverse.flatten [] s = run L.flatten [] s := by
  induction L generalizing s with
  | nil => rfl
  | cons P L ih =>
      rw [List.pairwise_cons] at hd
      have dis : Disjoint (wires P) (wires L.flatten) := by
        rw [Finset.disjoint_right]
        intro q hq hP
        obtain ⟨Q, hQ, hq'⟩ := wires_flatten_mem L q hq
        exact Finset.disjoint_left.mp (hd.1 Q hQ) hP hq'
      rw [List.reverse_cons, List.flatten_append, run_append]
      simp only [List.take_nil, List.drop_nil, List.flatten_cons, List.flatten_nil,
        List.append_nil]
      rw [ih hd.2, run_append P]
      simp only [List.take_nil, List.drop_nil]
      exact run_disjoint_commute P L.flatten dis [] [] s

/-- Swap-free "move" blocks `[CX a b, CX b a]` are good gates. -/
theorem moveWire_good (a b : Wire) (h : a ≠ b) :
    ∀ g ∈ StairPhysicalLayout.moveWire a b, Good g := by
  intro g hg
  simp only [StairPhysicalLayout.moveWire, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl
  · exact ⟨trivial, by simp [tgt, ctrlWires]; exact Ne.symm h⟩
  · exact ⟨trivial, by simp [tgt, ctrlWires]; exact h⟩

theorem moveWire_reverse (a b : Wire) :
    (StairPhysicalLayout.moveWire a b).reverse = StairPhysicalLayout.moveWire b a := rfl


theorem rev_flatMap (L : List Nat) (f : Nat → Program) :
    (L.flatMap f).reverse = (L.reverse.map (fun i => (f i).reverse)).flatten := by
  induction L with
  | nil => rfl
  | cons a L ih =>
      simp only [List.flatMap_cons, List.reverse_append, ih, List.reverse_cons, List.map_append,
        List.map_cons, List.map_nil, List.flatten_append, List.flatten_cons, List.flatten_nil,
        List.append_nil]

theorem flatMap_eq_flatten (L : List Nat) (f : Nat → Program) :
    L.flatMap f = (L.map f).flatten := by
  induction L with
  | nil => rfl
  | cons a L ih => simp only [List.flatMap_cons, ih, List.map_cons, List.flatten_cons]

theorem wires_moveWire (x y q : Wire) (hq : q ∈ wires (StairPhysicalLayout.moveWire x y)) :
    q = x ∨ q = y := by
  simp [StairPhysicalLayout.moveWire, wires, Instr.wires] at hq
  tauto

/-- A family of disjoint CX moves is undone by the opposite moves. -/
theorem moves_trip (n : Nat) (a b : Nat → Wire)
    (hab : ∀ i < n, ∀ j < n, a i ≠ b j)
    (ha : ∀ i < n, ∀ j < n, a i = a j → i = j)
    (hb : ∀ i < n, ∀ j < n, b i = b j → i = j) (s : State) :
    run ((List.range n).flatMap (fun i => StairPhysicalLayout.moveWire (b i) (a i))) []
        (run ((List.range n).flatMap (fun i => StairPhysicalLayout.moveWire (a i) (b i))) [] s) = s := by
  have good : ∀ g ∈ (List.range n).flatMap (fun i => StairPhysicalLayout.moveWire (a i) (b i)),
      Good g := by
    intro g hg
    simp only [List.mem_flatMap, List.mem_range] at hg
    obtain ⟨i, hi, hg⟩ := hg
    exact moveWire_good (a i) (b i) (hab i hi i hi) g hg
  have pw : ((List.range n).map (fun i => StairPhysicalLayout.moveWire (b i) (a i))).Pairwise
      (fun P Q => Disjoint (wires P) (wires Q)) := by
    rw [List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ (List.pairwise_lt_range (n := n))
    intro i j hi hj hij
    rw [List.mem_range] at hi hj
    rw [Finset.disjoint_left]
    intro q hq hq'
    rcases wires_moveWire _ _ q hq with h1 | h1 <;> rcases wires_moveWire _ _ q hq' with h2 | h2
    · exact absurd (hb i hi j hj (h1.symm.trans h2)) (by omega)
    · exact hab j hj i hi (h2.symm.trans h1)
    · exact hab i hi j hj (h1.symm.trans h2)
    · exact absurd (ha i hi j hj (h1.symm.trans h2)) (by omega)
  have rev := run_reverse_cancel _ good s
  rw [rev_flatMap] at rev
  simp only [moveWire_reverse] at rev
  rw [List.map_reverse, run_flatten_reverse _ pw, ← flatMap_eq_flatten] at rev
  exact rev


theorem flatMap_congr_range (m : Nat) (f g : Nat → Program) (h : ∀ i < m, f i = g i) :
    (List.range m).flatMap f = (List.range m).flatMap g := by
  rw [flatMap_eq_flatten, flatMap_eq_flatten]
  congr 1
  apply List.map_congr_left
  intro i hi
  exact h i (List.mem_range.mp hi)

theorem wires_moves (m : Nat) (a b : Nat → Wire) (q : Wire)
    (hq : q ∈ wires ((List.range m).flatMap (fun i => StairPhysicalLayout.moveWire (a i) (b i)))) :
    ∃ i < m, q = a i ∨ q = b i := by
  rw [flatMap_eq_flatten] at hq
  obtain ⟨P, hP, hq⟩ := wires_flatten_mem _ q hq
  simp only [List.mem_map, List.mem_range] at hP
  obtain ⟨i, hi, rfl⟩ := hP
  exact ⟨i, hi, wires_moveWire _ _ q hq⟩

/-- The relocation shape `moves(D→S, i<m) · move(dl→sl)` is undone by
`move(sl→dl) · moves(S→D, i<m)`. -/
theorem relocate_like_trip (m : Nat) (D S : Nat → Wire) (dl sl : Wire)
    (hab : ∀ i < m + 1, ∀ j < m + 1, (if i < m then D i else dl) ≠ (if j < m then S j else sl))
    (ha : ∀ i < m + 1, ∀ j < m + 1,
      (if i < m then D i else dl) = (if j < m then D j else dl) → i = j)
    (hb : ∀ i < m + 1, ∀ j < m + 1,
      (if i < m then S i else sl) = (if j < m then S j else sl) → i = j) (s : State) :
    run (StairPhysicalLayout.moveWire sl dl ++
        (List.range m).flatMap (fun i => StairPhysicalLayout.moveWire (S i) (D i))) []
      (run ((List.range m).flatMap (fun i => StairPhysicalLayout.moveWire (D i) (S i)) ++
        StairPhysicalLayout.moveWire dl sl) [] s) = s := by
  let a : Nat → Wire := fun i => if i < m then D i else dl
  let b : Nat → Wire := fun i => if i < m then S i else sl
  have fwd : (List.range (m + 1)).flatMap (fun i => StairPhysicalLayout.moveWire (a i) (b i)) =
      (List.range m).flatMap (fun i => StairPhysicalLayout.moveWire (D i) (S i)) ++
        StairPhysicalLayout.moveWire dl sl := by
    rw [List.range_succ, List.flatMap_append]
    congr 1
    · apply flatMap_congr_range
      intro i hi
      simp only [a, b, if_pos hi]
    · simp [a, b]
  have bwd : (List.range (m + 1)).flatMap (fun i => StairPhysicalLayout.moveWire (b i) (a i)) =
      (List.range m).flatMap (fun i => StairPhysicalLayout.moveWire (S i) (D i)) ++
        StairPhysicalLayout.moveWire sl dl := by
    rw [List.range_succ, List.flatMap_append]
    congr 1
    · apply flatMap_congr_range
      intro i hi
      simp only [a, b, if_pos hi]
    · simp [a, b]
  have trip := moves_trip (m + 1) a b hab ha hb s
  rw [fwd, bwd] at trip
  have dis : Disjoint (wires (StairPhysicalLayout.moveWire sl dl))
      (wires ((List.range m).flatMap (fun i => StairPhysicalLayout.moveWire (S i) (D i)))) := by
    rw [Finset.disjoint_left]
    intro q hq hq'
    obtain ⟨i, hi, hi'⟩ := wires_moves m S D q hq'
    rcases wires_moveWire _ _ q hq with h | h <;> rcases hi' with h' | h'
    · have := hb m (by omega) i (by omega)
        (by simp only [lt_irrefl, if_false, if_pos hi]; exact h.symm.trans h')
      omega
    · exact hab i (by omega) m (by omega)
        (by simp only [lt_irrefl, if_false, if_pos hi]; exact h'.symm.trans h)
    · exact hab m (by omega) i (by omega)
        (by simp only [lt_irrefl, if_false, if_pos hi]; exact h.symm.trans h')
    · have := ha m (by omega) i (by omega)
        (by simp only [lt_irrefl, if_false, if_pos hi]; exact h.symm.trans h')
      omega
  rw [run_append (StairPhysicalLayout.moveWire sl dl)]
  simp only [List.take_nil, List.drop_nil]
  rw [run_disjoint_commute _ _ dis.symm [] []]
  rw [run_append_nil ((List.range m).flatMap (fun i => StairPhysicalLayout.moveWire (S i) (D i)))
    (StairPhysicalLayout.moveWire sl dl)] at trip
  exact trip

end ECDSAAdd.Entrant.StairField2V3ExitTrips

end
end Merge_StairField2V3ExitTrips_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairField2V3ExitRowTrips_at_StairSideA` -/
section Merge_StairField2V3ExitRowTrips_at_StairSideA

/-!
# Concrete primitive round trips of the v3 rows (LT24)

For every budget `B ∈ {87, 62, 47, 32, 22, 12}` of the v3 table:

* `relocate_trip`, `unrelocate_trip` — `unrelocate B ∘ relocate B = id`,
  `relocate B ∘ unrelocate B = id` (unconditional);
* `phaseB_trip`, `phaseB_trip'` — `phaseBReturn ∘ phaseBMove = id` and back;
* `orient_trip` — `StairV3Primitives.orient i` is an involution for the six
  row letters `i ∈ {425, 450, 465, 480, 490, 500}` (unconditional);
* `pack_trip` / `unpack_trip` — the physical row codec
  (`StairPhysicalPrimitives.pack/unpack`) round trips from field 1's
  `FunctionalSpec`, on `CodecInput` / `CompactCode` states.
-/

section

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

namespace ECDSAAdd.Entrant.StairField2V3ExitRowTrips

open ECDSAAdd Arithmetic RecordedQuantum Challenge
open MappedCompressed Secp256k1 BalancedField Baselines
open StairField2V3ExitGates StairField2V3ExitTrips StairPhysicalLayout

/-! ## Reverse-direction relocation shape -/

theorem relocate_like_trip' (m : Nat) (D S : Nat → Wire) (dl sl : Wire)
    (hab : ∀ i < m + 1, ∀ j < m + 1, (if i < m then D i else dl) ≠ (if j < m then S j else sl))
    (ha : ∀ i < m + 1, ∀ j < m + 1,
      (if i < m then D i else dl) = (if j < m then D j else dl) → i = j)
    (hb : ∀ i < m + 1, ∀ j < m + 1,
      (if i < m then S i else sl) = (if j < m then S j else sl) → i = j) (s : State) :
    run ((List.range m).flatMap (fun i => moveWire (D i) (S i)) ++ moveWire dl sl) []
      (run (moveWire sl dl ++ (List.range m).flatMap (fun i => moveWire (S i) (D i))) [] s) = s := by
  let a : Nat → Wire := fun i => if i < m then D i else dl
  let b : Nat → Wire := fun i => if i < m then S i else sl
  have fwd : (List.range (m + 1)).flatMap (fun i => moveWire (a i) (b i)) =
      (List.range m).flatMap (fun i => moveWire (D i) (S i)) ++ moveWire dl sl := by
    rw [List.range_succ, List.flatMap_append]
    congr 1
    · apply flatMap_congr_range
      intro i hi
      simp only [a, b, if_pos hi]
    · simp [a, b]
  have bwd : (List.range (m + 1)).flatMap (fun i => moveWire (b i) (a i)) =
      (List.range m).flatMap (fun i => moveWire (S i) (D i)) ++ moveWire sl dl := by
    rw [List.range_succ, List.flatMap_append]
    congr 1
    · apply flatMap_congr_range
      intro i hi
      simp only [a, b, if_pos hi]
    · simp [a, b]
  have trip := moves_trip (m + 1) b a (fun i hi j hj e => hab j hj i hi e.symm) hb ha s
  rw [fwd, bwd] at trip
  have dis : Disjoint (wires (moveWire sl dl))
      (wires ((List.range m).flatMap (fun i => moveWire (S i) (D i)))) := by
    rw [Finset.disjoint_left]
    intro q hq hq'
    obtain ⟨i, hi, hi'⟩ := wires_moves m S D q hq'
    rcases wires_moveWire _ _ q hq with h | h <;> rcases hi' with h' | h'
    · have := hb m (by omega) i (by omega)
        (by simp only [lt_irrefl, if_false, if_pos hi]; exact h.symm.trans h')
      omega
    · exact hab i (by omega) m (by omega)
        (by simp only [lt_irrefl, if_false, if_pos hi]; exact h'.symm.trans h)
    · exact hab m (by omega) i (by omega)
        (by simp only [lt_irrefl, if_false, if_pos hi]; exact h.symm.trans h')
    · have := ha m (by omega) i (by omega)
        (by simp only [lt_irrefl, if_false, if_pos hi]; exact h.symm.trans h')
      omega
  have e : run (moveWire sl dl ++ (List.range m).flatMap (fun i => moveWire (S i) (D i))) [] s =
      run ((List.range m).flatMap (fun i => moveWire (S i) (D i)) ++ moveWire sl dl) [] s := by
    rw [run_append_nil, run_append_nil]
    exact run_disjoint_commute _ _ dis.symm [] [] s
  rw [e]
  exact trip

/-! ## Static facts of the six rows (decided) -/

def Dl (B : Nat) : Wire := (physicalLayout B).D (B - 1)
def Sl (B : Nat) : Wire := (physicalLayout B).S (B - 2)

def RelocFacts (B : Nat) : Prop :=
  (∀ i < B - 1, ∀ j < B - 1,
      (if i < B - 2 then (physicalLayout B).D i else Dl B) ≠
        (if j < B - 2 then (physicalLayout B).S j else Sl B)) ∧
    (∀ i < B - 1, ∀ j < B - 1,
      (if i < B - 2 then (physicalLayout B).D i else Dl B) =
        (if j < B - 2 then (physicalLayout B).D j else Dl B) → i = j) ∧
    (∀ i < B - 1, ∀ j < B - 1,
      (if i < B - 2 then (physicalLayout B).S i else Sl B) =
        (if j < B - 2 then (physicalLayout B).S j else Sl B) → i = j)

/-- K6 (replay budget): `RelocFacts` from two `nodupMask` passes and one bit-mask pass
(the decided form was quadratic in `B`), sound for every `B`. -/
def k6DL (B : Nat) : List Wire :=
  (List.range (B - 1)).map (fun i => if i < B - 2 then (physicalLayout B).D i else Dl B)
def k6SL (B : Nat) : List Wire :=
  (List.range (B - 1)).map (fun i => if i < B - 2 then (physicalLayout B).S i else Sl B)

def k6RF (B : Nat) : Bool :=
  StairLoan.nodupMask (k6DL B) 0 && StairLoan.nodupMask (k6SL B) 0 &&
    (k6DL B).all (fun x => !(StairLoan.maskOf (k6SL B)).testBit x)

theorem k6RF_sound (B : Nat) (h : k6RF B = true) : RelocFacts B := by
  simp only [k6RF, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have nd1 := (StairLoan.nodupMask_sound _ 0 h1).1
  have nd2 := (StairLoan.nodupMask_sound _ 0 h2).1
  unfold k6DL at nd1
  unfold k6SL at nd2
  refine ⟨?_, ?_, ?_⟩
  · intro i hi j hj e
    have hx := h3 (if i < B - 2 then (physicalLayout B).D i else Dl B)
      (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
    rw [StairLoan.testBit_maskOf, e, decide_eq_false_iff_not] at hx
    exact hx (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
  · intro i hi j hj e
    exact (List.nodup_map_iff_inj_on List.nodup_range).mp nd1 i (List.mem_range.mpr hi) j
      (List.mem_range.mpr hj) e
  · intro i hi j hj e
    exact (List.nodup_map_iff_inj_on List.nodup_range).mp nd2 i (List.mem_range.mpr hi) j
      (List.mem_range.mpr hj) e

theorem relocFacts : ∀ B ∈ budgets, RelocFacts B := by
  intro B hB
  simp only [budgets, List.mem_cons, List.not_mem_nil, or_false] at hB
  rcases hB with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact k6RF_sound _ (by decide +kernel)

theorem budget_ge (B : Nat) (hB : B ∈ budgets) : 3 ≤ B := by
  simp only [budgets, List.mem_cons, List.not_mem_nil, or_false] at hB
  omega

theorem relocate_trip (B : Nat) (hB : B ∈ budgets) (s : State) :
    run (unrelocate B) [] (run (relocate B) [] s) = s := by
  obtain ⟨f1, f2, f3⟩ := relocFacts B hB
  have h3 := budget_ge B hB
  have e : B - 2 + 1 = B - 1 := by omega
  exact relocate_like_trip (B - 2) (physicalLayout B).D (physicalLayout B).S (Dl B) (Sl B)
    (by rw [e]; exact f1) (by rw [e]; exact f2) (by rw [e]; exact f3) s

theorem unrelocate_trip (B : Nat) (hB : B ∈ budgets) (s : State) :
    run (relocate B) [] (run (unrelocate B) [] s) = s := by
  obtain ⟨f1, f2, f3⟩ := relocFacts B hB
  have h3 := budget_ge B hB
  have e : B - 2 + 1 = B - 1 := by omega
  exact relocate_like_trip' (B - 2) (physicalLayout B).D (physicalLayout B).S (Dl B) (Sl B)
    (by rw [e]; exact f1) (by rw [e]; exact f2) (by rw [e]; exact f3) s

theorem phaseB_facts :
    (∀ i < 88, ∀ j < 88, base (770 + i) ≠ bSite j) ∧
      (∀ i < 88, ∀ j < 88, base (770 + i) = base (770 + j) → i = j) ∧
      (∀ i < 88, ∀ j < 88, bSite i = bSite j → i = j) := by
  -- K6 (replay budget): arithmetic instead of 3 × 88² decided comparisons
  refine ⟨?_, ?_, ?_⟩
  · intro i hi j hj e
    have t := MappedCompressed.base_injective e
    unfold bNum at t
    split_ifs at t <;> omega
  · intro i hi j hj e
    have t := MappedCompressed.base_injective e
    omega
  · intro i hi j hj e
    have t := MappedCompressed.base_injective e
    unfold bNum at t
    split_ifs at t <;> omega

theorem phaseB_trip (s : State) :
    run StairPhysicalPhase.phaseBReturn [] (run phaseBMove [] s) = s := by
  obtain ⟨f1, f2, f3⟩ := phaseB_facts
  exact moves_trip 88 (fun k => base (770 + k)) bSite f1 f2 f3 s


/-! ## Orientation -/

def OrientFacts (i : Nat) : Prop :=
  let L := physicalLayout (512 - i)
  let a := StairCodec.reg L.S (512 - i) ++ [base 512]
  let b := StairCodec.reg L.D (512 - i) ++ [bSite (512 - i)]
  (∀ x ∈ a, ∀ y ∈ b, x ≠ y) ∧ letterSite (i - 1) ∉ b ∧ a.Nodup ∧ b.Nodup

def rowLetters : List Nat := [425, 450, 465, 480, 490, 500]

/-- K6 (replay budget): Boolean form of `OrientFacts` (bit masks, `nodupMask`). -/
def k6OF (i : Nat) : Bool :=
  (StairCodec.reg (physicalLayout (512 - i)).S (512 - i) ++ [base 512]).all (fun x =>
    !(StairLoan.maskOf (StairCodec.reg (physicalLayout (512 - i)).D (512 - i) ++ [bSite (512 - i)])).testBit x) &&
  !(StairLoan.maskOf (StairCodec.reg (physicalLayout (512 - i)).D (512 - i) ++
    [bSite (512 - i)])).testBit (letterSite (i - 1)) &&
  StairLoan.nodupMask (StairCodec.reg (physicalLayout (512 - i)).S (512 - i) ++ [base 512]) 0 &&
  StairLoan.nodupMask (StairCodec.reg (physicalLayout (512 - i)).D (512 - i) ++ [bSite (512 - i)]) 0

theorem k6OF_sound (i : Nat) (h : k6OF i = true) : OrientFacts i := by
  simp only [k6OF, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, StairLoan.testBit_maskOf,
    decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  unfold OrientFacts
  dsimp only
  refine ⟨fun x hx y hy e => h1 x hx (e ▸ hy), h2, (StairLoan.nodupMask_sound _ 0 h3).1,
    (StairLoan.nodupMask_sound _ 0 h4).1⟩

theorem orientFacts : ∀ i ∈ rowLetters, OrientFacts i := by
  intro i hi
  simp only [rowLetters, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact k6OF_sound _ (by decide +kernel)

theorem orient_trip (i : Nat) (hi : i ∈ rowLetters) (s : State) (m n : List Bool) :
    run (StairV3Primitives.orient i) m (run (StairV3Primitives.orient i) n s) = s := by
  obtain ⟨f1, f2, f3, f4⟩ := orientFacts i hi
  exact swapRegisters_involution _ _ _ f1 f2 f3 f4 s m n

/-! ## Physical row codec -/

theorem signExt_good (B : Nat) (h : (physicalLayout B).D (B - 1) ≠ bSite B) :
    Good (Instr.CX ((physicalLayout B).D (B - 1)) (bSite B)) :=
  ⟨trivial, by simp [tgt, ctrlWires]; exact Ne.symm h⟩

theorem signExt_ne : ∀ B ∈ budgets, (physicalLayout B).D (B - 1) ≠ bSite B := by
  intro B hB
  simp only [budgets, List.mem_cons, List.not_mem_nil, or_false] at hB
  rcases hB with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

theorem signExt_trip (B : Nat) (hB : B ∈ budgets) (s : State) :
    run (StairPhysicalPrimitives.signExt B) [] (run (StairPhysicalPrimitives.signExt B) [] s) = s :=
  single_involution _ (signExt_good B (signExt_ne B hB)) s


theorem signExt_meas (B : Nat) : measurementCount (StairPhysicalPrimitives.signExt B) = 0 := rfl

theorem relocate_meas (B : Nat) (hB : B ∈ budgets) : measurementCount (relocate B) = 0 :=
  (relocate_counts B hB).2.1

theorem unrelocate_meas (B : Nat) (hB : B ∈ budgets) : measurementCount (unrelocate B) = 0 :=
  (relocate_counts B hB).2.2.2

theorem run_three (A Bp C : Program) (hA : measurementCount A = 0)
    (hC : measurementCount C = 0) (m : List Bool) (s : State) :
    run (A ++ Bp ++ C) m s = run C [] (run Bp m (run A [] s)) := by
  rw [run_append, run_noMeas_any C hC, run_append, hA]
  simp only [List.take_zero, List.drop_zero]
  rw [measurementCount_append, hA, Nat.zero_add, run_take]

theorem pack_run (B : Nat) (hB : B ∈ budgets) (m : List Bool) (s : State) :
    run (StairPhysicalPrimitives.pack B) m s =
      run (relocate B) [] (run (StairCodec.pack (physicalLayout B) B) m
        (run (StairPhysicalPrimitives.signExt B) [] s)) :=
  run_three _ _ _ (signExt_meas B) (relocate_meas B hB) m s

theorem unpack_run (B : Nat) (hB : B ∈ budgets) (m : List Bool) (s : State) :
    run (StairPhysicalPrimitives.unpack B) m s =
      run (StairPhysicalPrimitives.signExt B) [] (run (StairCodec.unpack (physicalLayout B) B) m
        (run (unrelocate B) [] s)) :=
  run_three _ _ _ (unrelocate_meas B hB) (signExt_meas B) m s

/-- `unpack B ∘ pack B = id` on states whose sign-extended rails are a
codec input. -/
theorem pack_trip (B : Nat) (hB : B ∈ budgets) (u v : Nat) (sigma : Bool)
    (spec : StairCodec.FunctionalSpec (physicalLayout B) B)
    (domain : StairCodec.CodecDomain B u v sigma) (s : State) (m n : List Bool)
    (input : StairCodec.CodecInput (physicalLayout B) B u v sigma
      (run (StairPhysicalPrimitives.signExt B) [] s).basis) :
    run (StairPhysicalPrimitives.unpack B) n (run (StairPhysicalPrimitives.pack B) m s) = s := by
  rw [pack_run B hB, unpack_run B hB, relocate_trip B hB,
    codec_pack_unpack _ B u v sigma spec domain (physicalLayout_nodup B hB) _ m n input,
    signExt_trip B hB]

/-- `pack B ∘ unpack B = id` on states whose un-relocated code is a compact
code. -/
theorem unpack_trip (B : Nat) (hB : B ∈ budgets) (u v : Nat) (sigma : Bool)
    (spec : StairCodec.FunctionalSpec (physicalLayout B) B)
    (domain : StairCodec.CodecDomain B u v sigma) (s : State) (m n : List Bool)
    (code : StairCodec.CompactCode (physicalLayout B) B u v sigma
      (run (unrelocate B) [] s).basis) :
    run (StairPhysicalPrimitives.pack B) n (run (StairPhysicalPrimitives.unpack B) m s) = s := by
  rw [unpack_run B hB, pack_run B hB, signExt_trip B hB,
    codec_unpack_pack _ B u v sigma spec domain (physicalLayout_nodup B hB) _ m n code,
    unrelocate_trip B hB]

end ECDSAAdd.Entrant.StairField2V3ExitRowTrips

end
end Merge_StairField2V3ExitRowTrips_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairField2V3ExitWalk_at_StairSideA` -/
section Merge_StairField2V3ExitWalk_at_StairSideA

/-!
# Exit core: the walk obligation (LT24)

`walk_of_core` reduces the `Walk k` obligation of `exitCore_of_parts` to
`WalkCore k`: on the state reached after the record prefix and the parity
setup / hosted X, the staircase walk `WT · W500 · W490 · W480 · W465 · W450 · FU`
gives the same state as the record reverse terminal + unticks `505 .. 425`
(`RefWalk`), for independent tapes.  Proved here: the setup / X commutation
(`base 511` is neither a payload control nor the parity host) and the tape
bookkeeping (via `refTailFree`).
-/

section

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

namespace ECDSAAdd.Entrant.StairExitLT24

open ECDSAAdd Arithmetic RecordedQuantum Challenge
open MappedCompressed
open StairField2V3ExitAlgebra



theorem setup_wires (cs : List Wire) (h q : Wire)
    (hq : q ∈ wires (ParityHost5.setup cs h)) : q ∈ cs ∨ q = h := by
  induction cs with
  | nil => simp [ParityHost5.setup, wires] at hq
  | cons c cs ih =>
      simp only [ParityHost5.setup, List.map_cons, wires, Finset.mem_union] at hq
      rcases hq with hq | hq
      · simp [Instr.wires] at hq
        rcases hq with rfl | rfl
        · exact Or.inl List.mem_cons_self
        · exact Or.inr rfl
      · rcases ih (by simpa [ParityHost5.setup] using hq) with h1 | h1
        · exact Or.inl (List.mem_cons_of_mem _ h1)
        · exact Or.inr h1



theorem XS_measurements : measurementCount XS = 0 := by
  simp only [XS, StairSchedule.paritySetup, StairSchedule.hostedX, measurementCount_append,
    setup_measurements]
  rfl


theorem controls_avoid_511 : base 511 ∉ FrontierEntry1591Field.controls := by
  decide +kernel

theorem host_ne_511 : FrontierEntry1591Field.host ≠ base 511 := by
  decide +kernel

theorem XS_eq_SX (s : State) : run XS [] s = run SX [] s := by
  have hd : Disjoint (wires StairSchedule.hostedX) (wires StairSchedule.paritySetup) := by
    rw [Finset.disjoint_left]
    intro q hq hq'
    simp [StairSchedule.hostedX, wires, Instr.wires] at hq
    subst hq
    rcases setup_wires _ _ _ hq' with h | h
    · exact controls_avoid_511 h
    · exact host_ne_511 h.symm
  simp only [XS, SX, run_append]
  simp only [List.take_nil, List.drop_nil]
  exact (run_disjoint_commute _ _ hd [] [] s).symm

/- LT47: removed (dead LT24 exit-core route; its walk began with the unwindowed `SX`,
which is not the fixed program). -/

end ECDSAAdd.Entrant.StairExitLT24

end
end Merge_StairField2V3ExitWalk_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairField2V3ExitRoundtrip_at_StairSideA` -/
section Merge_StairField2V3ExitRoundtrip_at_StairSideA

/-!
# Exit core: the walk core as forward equality + segment round trips (LT24)

The staircase reverse walk is the row-by-row inverse of the staircase forward
walk (the division side's segments):

* `StairFwd = FP · F450 · F465 · F480 · F490 · F500 · FT` (first pack, forward
  segments, `SegLast`), in the same placements as the exit pieces;
* `stairWalk = WT · W500 · W490 · W480 · W465 · W450 · FU`.

`walkCore_of` proves `WalkCore k` from
* `FwdEq k` — after the record reverse `RefWalk`, the staircase FORWARD walk
  rebuilds the walk state (the walk content of the division core; shared with
  the entry side), and
* `RowTrips k` — seven local round trips `Wᵢ ∘ Fᵢ = id` on the states of the
  staircase forward trajectory (`FU∘FP`, `W450∘F450`, …, `WT∘FT`).
-/

section

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

namespace ECDSAAdd.Entrant.StairExitLT24

open ECDSAAdd Arithmetic RecordedQuantum Challenge
open StairField2V3ExitAlgebra



def fwdOf : List (Program × Program) → Program
  | [] => []
  | (f, _) :: r => f ++ fwdOf r

def invOf : List (Program × Program) → Program
  | [] => []
  | (_, g) :: r => invOf r ++ g



/-- Generic nested round trip along a forward trajectory. -/
def TripChain : List (Program × Program) → State → Prop
  | [], _ => True
  | (f, g) :: r, σ => (∀ c a, run g a (run f c σ) = σ) ∧ ∀ c, TripChain r (run f c σ)

theorem tripChain_run :
    ∀ (L : List (Program × Program)) (σ : State), TripChain L σ →
      ∀ c a, run (invOf L) a (run (fwdOf L) c σ) = σ
  | [], σ, _, c, a => rfl
  | (f, g) :: r, σ, h, c, a => by
      obtain ⟨trip, next⟩ := h
      simp only [invOf, fwdOf]
      rw [run_append f (fwdOf r), run_append (invOf r) g,
        tripChain_run r _ (next _) _ _, trip]





end ECDSAAdd.Entrant.StairExitLT24

end
end Merge_StairField2V3ExitRoundtrip_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairField2V3ExitRowChain_at_StairSideA` -/
section Merge_StairField2V3ExitRowChain_at_StairSideA

/-!
# Row round trips from primitive round trips (LT24)

* `rename_trip` — round trips transport through any invertible relabelling
  (field placement `wrap`, history placement `OB5.sig f`, `phaseHost`);
* `segTrip` — the lifted reverse segment `W B B' s f` undoes the lifted forward
  segment `F B B' s f` on `σ` as soon as the six primitive pairs
  `(unpack B, pack B)`, `(tick s)`, `(middle)`, `(orient f)`, `(packet f)`,
  `(pack B', unpack B')` form a `TripChain` on the field-pulled state;
* the primitive trips: codec (`pack_trip`/`unpack_trip`, field 1),
  orientation (unconditional), moved middle (`movedMiddle_roundtrip`, from a
  `Stage`), packet (`encode_decode_roundtrip`, from legality).
-/

section

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

namespace ECDSAAdd.Entrant.StairExitLT24

open ECDSAAdd Arithmetic RecordedQuantum Challenge
open MappedCompressed Secp256k1 BalancedField
open StairField2V3ExitAlgebra StairField2V3ExitRowTrips StairPhysicalLayout

/-! ## Relabelling -/

theorem run_rename_inv (f g : Wire → Wire) (hf : ∀ q, f (g q) = q) (hg : ∀ q, g (f q) = q)
    (Q : Program) (m : List Bool) (t : State) :
    run (renameProgram f Q) m t = pullState g (run Q m (pullState f t)) := by
  have finj : Function.Injective f := fun a b h => by rw [← hg a, ← hg b, h]
  rw [← ECDSAAdd.run_rename f finj Q m t]
  apply State.extensionality
  · rfl
  · funext q
    show _ = (run (renameProgram f Q) m t).basis (f (g q))
    rw [hf]

theorem pull_pull (f g : Wire → Wire) (h : ∀ q, g (f q) = q) (t : State) :
    pullState f (pullState g t) = t := by
  apply State.extensionality
  · rfl
  · funext q
    show t.basis (g (f q)) = t.basis q
    rw [h]

theorem rename_trip (f g : Wire → Wire) (hf : ∀ q, f (g q) = q) (hg : ∀ q, g (f q) = q)
    (Fw Gw : Program) (σ : State)
    (h : ∀ c a, run Gw a (run Fw c (pullState f σ)) = pullState f σ) :
    ∀ c a, run (renameProgram f Gw) a (run (renameProgram f Fw) c σ) = σ := by
  intro c a
  rw [run_rename_inv f g hf hg Fw, run_rename_inv f g hf hg Gw, pull_pull f g hg, h c a,
    pull_pull g f hf]

theorem renameInstr_comp (f g : Wire → Wire) (i : Instr) :
    renameInstr f (renameInstr g i) = renameInstr (fun q => f (g q)) i := by
  have hc : ∀ cs : List Correction, (cs.map (renameCorrection g)).map (renameCorrection f) =
      cs.map (renameCorrection (fun q => f (g q))) := by
    intro cs
    rw [List.map_map]
    apply List.map_congr_left
    intro c _
    cases c <;> rfl
  cases i with
  | X t => rfl
  | CX a t => rfl
  | CCX a b t => rfl
  | measureX t c0 c1 => simp only [renameInstr, hc]

theorem rename_rename (f g : Wire → Wire) (Q : Program) :
    renameProgram f (renameProgram g Q) = renameProgram (fun q => f (g q)) Q := by
  simp only [renameProgram, List.map_map]
  apply List.map_congr_left
  intro i _
  exact renameInstr_comp f g i

/-- The field placement of `wrap` and its inverse. -/
def fPlace (q : Wire) : Wire :=
  (Equiv.swap FrontierEntry1591Field.work FrontierEntry1591Field.host)
    (HostOB5.hostSwap (Prefix1590.borrow q))

def fPlaceInv (q : Wire) : Wire :=
  Prefix1590.borrow (HostOB5.hostSwap
    ((Equiv.swap FrontierEntry1591Field.work FrontierEntry1591Field.host) q))

theorem borrow_invol (q : Wire) : Prefix1590.borrow (Prefix1590.borrow q) = q := by
  simp [Prefix1590.borrow]

theorem fPlace_inv (q : Wire) : fPlace (fPlaceInv q) = q := by
  simp [fPlace, fPlaceInv, borrow_invol, HostOB5.hostSwap_invol]

theorem fPlaceInv_fPlace (q : Wire) : fPlaceInv (fPlace q) = q := by
  simp [fPlace, fPlaceInv, borrow_invol, HostOB5.hostSwap_invol]

theorem wrap_eq (Q : Program) : wrap Q = renameProgram fPlace Q := by
  simp only [wrap, StairSchedule.fieldRename, StairSchedule.parityRename, rename_rename]
  rfl

/-! ## The six primitive pairs of a nonterminal row -/





/-! ## Primitive trips -/

theorem p_facts : 0 < p ∧ p % 2 = 1 ∧ p < 2 ^ 256 ∧ p + 2 ^ 32 ≤ 2 ^ 256 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [p]


/-- Packet trip at a row end `f` (a multiple of 5) from legality of the five
letters before `f`, in the `OB5.sig f` placement. -/
theorem packet_trip (f : Nat) (hf5 : 5 < f) (hfm : f % 5 = 0) (hf : f ≤ 511)
    (hn : (skywalkPoolWires base).Nodup) (t : State)
    (legal : MeasuredCodec5.legalAt (History5.historyMap base (f - 5))
      (pullState (OB5.sig f) t).basis) (c a : List Bool) :
    run (renameProgram (OB5.sig f) (Rolling1588.unpackAtTick true f)) a
      (run (renameProgram (OB5.sig f) (Rolling1588.Integer.packFirst base true f)) c t) = t := by
  have due : History5.packDue f = true := by
    simp only [History5.packDue, decide_eq_true_eq]; exact ⟨by omega, hfm⟩
  have h5 : f ≠ 5 := by omega
  apply rename_trip (OB5.sig f) (OB5.sig f) (fun q => OB5.sig_invol f hf q)
    (fun q => OB5.sig_invol f hf q) _ _ t _ c a
  intro c' a'
  rw [← Rolling1588.Integer.unpackFirst_base]
  simp only [Rolling1588.Integer.packFirst, Rolling1588.Integer.unpackFirst, if_neg h5,
    Rolling1588.Integer.packAfter, Rolling1588.Integer.decodeBefore, due, if_true]
  exact Rolling1588.Integer.encode_decode_roundtrip base true hn (f - 5) (by omega) _ c' a' legal

end ECDSAAdd.Entrant.StairExitLT24

end
end Merge_StairField2V3ExitRowChain_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairField2V3ExitFirst_at_StairSideA` -/
section Merge_StairField2V3ExitFirst_at_StairSideA

/-!
# First-row round trip `FU ∘ FP = id` (LT24)

`FP = phaseHost (xRelabel orient 425 · sig 425 packFirst 425 · phaseBMove ·
phaseRelabel pack 87)` (LT43f order) and `FU` is its exact mirror.  `firstTrip` reduces the
first-row round trip to four primitive trips on the `phaseHost`-pulled state;
three are discharged here (b-rail moves and orientation unconditionally, the
packet from legality) and the codec one from `CodecInput` (field 1).
-/

section

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

namespace ECDSAAdd.Entrant.StairExitLT24

open ECDSAAdd Arithmetic RecordedQuantum Challenge
open MappedCompressed Secp256k1 BalancedField
open StairField2V3ExitAlgebra StairField2V3ExitRowTrips StairPhysicalLayout

def relabelInv (q : Wire) : Wire := fPlaceInv (Rolling1588Lifetime.phaseHost.symm q)

theorem relabel_inv (q : Wire) : phaseRelabel (relabelInv q) = q := by
  show Rolling1588Lifetime.phaseHost (fPlace (fPlaceInv (Rolling1588Lifetime.phaseHost.symm q))) = q
  rw [fPlace_inv, Equiv.apply_symm_apply]

theorem relabelInv_relabel (q : Wire) : relabelInv (phaseRelabel q) = q := by
  show fPlaceInv (Rolling1588Lifetime.phaseHost.symm (Rolling1588Lifetime.phaseHost (fPlace q))) = q
  rw [Equiv.symm_apply_apply, fPlaceInv_fPlace]

/-- LT43f: inverse of the x-word relabelling of the repaired first-row orientation. -/
def xRelabelInv (q : Wire) : Wire := relabelInv (StairV3Primitives.xSwap q)

theorem xRelabel_inv (q : Wire) : StairV3Primitives.xRelabel (xRelabelInv q) = q := by
  show StairV3Primitives.xSwap (phaseRelabel (relabelInv (StairV3Primitives.xSwap q))) = q
  rw [relabel_inv, StairV3Primitives.xSwap_invol]

theorem xRelabelInv_relabel (q : Wire) : xRelabelInv (StairV3Primitives.xRelabel q) = q := by
  show relabelInv (StairV3Primitives.xSwap (StairV3Primitives.xSwap (phaseRelabel q))) = q
  rw [StairV3Primitives.xSwap_invol, relabelInv_relabel]

def firstPieces : List (Program × Program) :=
  [(renameProgram StairV3Primitives.xRelabel (StairV3Primitives.orientFlip 425),
      renameProgram StairV3Primitives.xRelabel (StairV3Primitives.orientFlip 425)),
    (renameProgram (OB5.sig 425) (Rolling1588.Integer.packFirst base true 425),
      renameProgram (OB5.sig 425) (Rolling1588.unpackAtTick true 425)),
    (phaseBMove, StairPhysicalPhase.phaseBReturn),
    (renameProgram phaseRelabel (StairPhysicalPrimitives.pack 87),
      renameProgram phaseRelabel (StairPhysicalPrimitives.unpack 87))]




/-! ## The primitive trips of the first row -/

theorem phaseB_trip_any (t : State) (c a : List Bool) :
    run StairPhysicalPhase.phaseBReturn a (run phaseBMove c t) = t := by
  rw [run_noMeas_any _ phaseBMove_counts.2, run_noMeas_any _ StairPhysicalPhase.phaseBReturn_counts.2]
  exact phaseB_trip t

theorem orient425_trip (t : State) (c a : List Bool) :
    run (renameProgram StairV3Primitives.xRelabel (StairV3Primitives.orientFlip 425)) a
      (run (renameProgram StairV3Primitives.xRelabel (StairV3Primitives.orientFlip 425)) c t) = t :=
  rename_trip StairV3Primitives.xRelabel xRelabelInv xRelabel_inv xRelabelInv_relabel _ _ t
    (fun c' a' => StairV3Primitives.orientFlip425_invol _ a' c') c a

theorem pack87_trip (u v : Nat) (sigma : Bool)
    (spec : StairCodec.FunctionalSpec (physicalLayout 87) 87)
    (domain : StairCodec.CodecDomain 87 u v sigma) (t : State)
    (input : StairCodec.CodecInput (physicalLayout 87) 87 u v sigma
      (run (StairPhysicalPrimitives.signExt 87) [] (pullState phaseRelabel t)).basis)
    (c a : List Bool) :
    run (renameProgram phaseRelabel (StairPhysicalPrimitives.unpack 87)) a
      (run (renameProgram phaseRelabel (StairPhysicalPrimitives.pack 87)) c t) = t :=
  rename_trip phaseRelabel relabelInv relabel_inv relabelInv_relabel _ _ t
    (fun c' a' => pack_trip 87 (by simp [budgets]) u v sigma spec domain _ c' a' input) c a

theorem packet425_trip (hn : (skywalkPoolWires base).Nodup) (t : State)
    (legal : MeasuredCodec5.legalAt (History5.historyMap base 420)
      (pullState (OB5.sig 425) t).basis) (c a : List Bool) :
    run (renameProgram (OB5.sig 425) (Rolling1588.unpackAtTick true 425)) a
      (run (renameProgram (OB5.sig 425) (Rolling1588.Integer.packFirst base true 425)) c t) = t :=
  packet_trip 425 (by omega) (by omega) (by omega) hn t legal c a

/-- The first-row trip chain from its two semantic preconditions (LT43f order:
orientation on the x word, packet 84, b-rail move, codec). -/
theorem firstPieces_chain (hn : (skywalkPoolWires base).Nodup) (x0 : State)
    (legal : ∀ c1, MeasuredCodec5.legalAt (History5.historyMap base 420)
      (pullState (OB5.sig 425)
        (run (renameProgram StairV3Primitives.xRelabel (StairV3Primitives.orientFlip 425)) c1
          x0)).basis)
    (code : ∀ c1 c2 c3, ∃ u v sigma, StairCodec.CodecDomain 87 u v sigma ∧
      StairCodec.CodecInput (physicalLayout 87) 87 u v sigma
        (run (StairPhysicalPrimitives.signExt 87) [] (pullState phaseRelabel
          (run phaseBMove c3
            (run (renameProgram (OB5.sig 425) (Rolling1588.Integer.packFirst base true 425)) c2
              (run (renameProgram StairV3Primitives.xRelabel (StairV3Primitives.orientFlip 425)) c1
                x0))))).basis)
    (spec : StairCodec.FunctionalSpec (physicalLayout 87) 87) :
    TripChain firstPieces x0 := by
  refine ⟨orient425_trip x0, fun c1 => ⟨packet425_trip hn _ (legal c1), fun c2 =>
    ⟨phaseB_trip_any _, fun c3 => ⟨?_, fun _ => trivial⟩⟩⟩⟩
  intro c a
  obtain ⟨u, v, sigma, dom, inp⟩ := code c1 c2 c3
  exact pack87_trip u v sigma spec dom _ inp c a




/-! ## Local (virtual-state) form of the trips

The moved maps send old letters to shadow labels that no moved program touches;
a genuine `Stage` therefore only holds on a *virtual* state that agrees with the
physical one on the programs' wires.  `trip_of_local` transfers a round trip
from such a virtual state. -/

theorem trip_of_local (Fp Gp : Program) (t t' : State)
    (hph : t.phase = t'.phase)
    (hagree : ∀ q, q ∈ wires Fp ∨ q ∈ wires Gp → t.basis q = t'.basis q)
    (htrip : ∀ c a, run Gp a (run Fp c t') = t') :
    ∀ c a, run Gp a (run Fp c t) = t := by
  intro c a
  have incF := run_local_increment Fp t t' c (fun q hq => hagree q (Or.inl hq))
  have agreeG : ∀ q ∈ wires Gp, (run Fp c t).basis q = (run Fp c t').basis q := by
    intro q hq
    by_cases hF : q ∈ wires Fp
    · exact incF.2 q hF
    · rw [run_preserves_outside Fp c t q hF, run_preserves_outside Fp c t' q hF]
      exact hagree q (Or.inr hq)
  have incG := run_local_increment Gp (run Fp c t) (run Fp c t') a agreeG
  have tr := htrip c a
  apply State.extensionality
  · have h1 := incF.1
    have h2 := incG.1
    rw [tr] at h2
    rw [hph] at h1 ⊢
    revert h1 h2
    cases (run Fp c t).phase <;> cases (run Fp c t').phase <;> cases t'.phase <;>
      cases (run Gp a (run Fp c t)).phase <;> simp
  · funext q
    by_cases hG : q ∈ wires Gp
    · rw [incG.2 q hG, tr]
      exact (hagree q (Or.inr hG)).symm
    · rw [run_preserves_outside Gp a _ q hG]
      by_cases hF : q ∈ wires Fp
      · rw [incF.2 q hF, ← run_preserves_outside Gp a (run Fp c t') q hG, tr]
        exact (hagree q (Or.inl hF)).symm
      · exact run_preserves_outside Fp c t q hF


end ECDSAAdd.Entrant.StairExitLT24

end
end Merge_StairField2V3ExitFirst_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairField2V3ExitMirror_at_StairSideA` -/
section Merge_StairField2V3ExitMirror_at_StairSideA

/-!
# Exit plan steps as mirrors of entry plan steps (LT24)

In LT21's coupled-chain vocabulary (`CRel`, `Rel Δ C`): a selected-only
reverse step `CRel R' R W []` follows from the corresponding selected-only
forward step `CRel R R' F []` (the entry side's segment step, if the exit plan
uses the same `Δ`/`C`), a round trip `W ∘ F = id` on `R`-states, and a cover
condition (every `R'`-state is a forward image).  `cover_of_functional` derives
the cover from existence of `R`-partners and uniqueness of `R'`-partners.

`rseg_of_seg` instantiates this for the v3 rows: the trip is `segTrip`
(six primitive trips on the field-pulled state).
-/

section

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

namespace ECDSAAdd.Entrant.StairExitLT24

open ECDSAAdd Arithmetic RecordedQuantum Challenge
open MappedCompressed
open StairField2V3Couple StairField2V3ExitAlgebra StairField2V3ExitGates StairField2V3ExitRowTrips






/- LT47: removed (dead LT24 exit-core route; its walk began with the unwindowed `SX`,
which is not the fixed program). -/


/-! ## Junction as the mirror of the entry's last step -/

theorem host_avoid_controls : FrontierEntry1591Field.host ∉ FrontierEntry1591Field.controls := by
  decide +kernel

theorem setup_invol (s : State) :
    run StairSchedule.paritySetup [] (run StairSchedule.paritySetup [] s) = s := by
  simp only [StairSchedule.paritySetup]
  rw [ParityHost5.setup_run _ _ _ _ host_avoid_controls,
    ParityHost5.setup_run _ _ _ _ host_avoid_controls]
  apply State.extensionality
  · rfl
  · funext q
    have keep : FrontierEntry1591Field.controls.map
        (writeBit s.basis FrontierEntry1591Field.host
          (s.basis FrontierEntry1591Field.host ^^
            TraceParity5.parity (FrontierEntry1591Field.controls.map s.basis))) =
        FrontierEntry1591Field.controls.map s.basis := by
      apply List.map_congr_left
      intro a ha
      have ah : a ≠ FrontierEntry1591Field.host := fun e => host_avoid_controls (e ▸ ha)
      simp [writeBit, ah]
    simp only [keep]
    by_cases qh : q = FrontierEntry1591Field.host
    · subst qh
      simp [writeBit]
    · simp [writeBit, qh]

theorem SX_invol (s : State) : run SX [] (run SX [] s) = s := by
  have nm : measurementCount StairSchedule.hostedX = 0 := rfl
  have x2 : ∀ t, run StairSchedule.hostedX [] (run StairSchedule.hostedX [] t) = t := by
    intro t
    exact StairField2V3ExitGates.single_involution (Instr.X (base 511))
      ⟨trivial, by simp [StairField2V3ExitGates.tgt, StairField2V3ExitGates.ctrlWires]⟩ t
  have comm : ∀ t, run StairSchedule.hostedX [] (run StairSchedule.paritySetup [] t) =
      run StairSchedule.paritySetup [] (run StairSchedule.hostedX [] t) := by
    intro t
    have e := XS_eq_SX t
    simp only [XS, SX, run_append, List.take_nil, List.drop_nil] at e
    exact e.symm
  simp only [SX, run_append, List.take_nil, List.drop_nil]
  rw [← comm, setup_invol, x2]

/- LT47: the unpinned exit junction was removed: on the defect-2-fixed program the
selected setup sits between two windows and is not an unconditional involution; the
pinned junction is `StairField2V3Field2R.junctionRX`. -/

end ECDSAAdd.Entrant.StairExitLT24

end
end Merge_StairField2V3ExitMirror_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairField2V3ExitTerminal_at_StairSideA` -/
section Merge_StairField2V3ExitTerminal_at_StairSideA

/-!
# Terminal row round trip `WT ∘ FT = id`, reduced to the terminal blocks (LT24)

`FT = wrap (unpack 12 · tick 500 · middleForward 501 4 · forwardTerminalV3)`,
`WT = wrap (reverseTerminalV3 · middleReverseFix 501 5 · untick 500 · pack 12)`.
Peeling the top moved untick off `middleReverseFix 501 5` gives the mirror
pairing `termPieces`; `termTrip` reduces `WT ∘ FT = id` to a `TripChain` whose
only non-generic link is the terminal-block fact
`(reverseTerminalV3 · untick 505) ∘ forwardTerminalV3 = id`.
-/

section

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

namespace ECDSAAdd.Entrant.StairExitLT24

open ECDSAAdd Arithmetic RecordedQuantum Challenge
open MappedCompressed Secp256k1 BalancedField
open StairField2V3ExitAlgebra StairPhysicalLayout




theorem segmentOf_501 : StairPhysicalPrimitives.segmentOf 501 = 12 := by
  decide






end ECDSAAdd.Entrant.StairExitLT24

end
end Merge_StairField2V3ExitTerminal_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairField2V3ExitTermLink_at_StairSideA` -/
section Merge_StairField2V3ExitTermLink_at_StairSideA

/-!
# Terminal link of the terminal row, staircase coordinates (LT24, obligation 3(b))

`termTrip` (StairField2V3ExitTerminal) reduces the terminal row round trip
`WT ∘ FT = id` to four links.  The last one is the terminal-block link

`run (reverseTerminalV3 ++ movedReverse wRev 505 1) a (run forwardTerminalV3 c σ) = σ`.

All three programs are the record programs relabelled by `terminalPerm`
(`step505_moved`), so the link follows from the record round trip
`StairExitLT24Term.terminal_record_trip` on a *virtual* record state: the
state pulled back through `terminalPerm` has to agree with a record state at
tick 505 of some stage-1 trajectory, on the wires of the record blocks only.
No phase hypothesis is needed (the virtual trajectory's phase is adjusted).
-/

section

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

namespace ECDSAAdd.Entrant.StairExitLT24

open ECDSAAdd Arithmetic RecordedQuantum Challenge
open MappedCompressed Secp256k1

/-- Record carry bits `0 .. 4` of the untick 505 (record coordinates). -/
def carryR : List Wire := (List.range 5).map (fun k => base (1540 + k))




theorem carry_sites_free : ∀ k, k < 5 →
    StairPhysicalLayout.cSite k ∉ StairTerminalV3.forwardSites ∧
      StairPhysicalLayout.cSite k ∉ StairTerminalV3.reverseSites := by
  decide +kernel

theorem swaps_fix (L : List (Wire × Wire)) (s : State)
    (h : ∀ q ∈ L, s.basis q.1 = s.basis q.2) :
    ∀ w, s.basis ((L.foldr (fun p e => (Equiv.swap p.1 p.2).trans e) (Equiv.refl Wire)) w) =
      s.basis w := by
  induction L with
  | nil => intro w; rfl
  | cons q L ih =>
      intro w
      have hq := h q (List.mem_cons_self ..)
      have ih' := ih (fun r hr => h r (List.mem_cons_of_mem _ hr))
      simp only [List.foldr_cons, Equiv.trans_apply]
      rw [ih']
      rw [Equiv.swap_apply_def]
      split_ifs with h1 h2
      · rw [h1]; exact hq.symm
      · rw [h2]; exact hq
      · rfl


theorem pull_inj (e : Equiv.Perm Wire) {s t : State} (h : pullState e s = pullState e t) :
    s = t := by
  apply State.extensionality
  · have h' := congrArg State.phase h
    exact h'
  · funext q
    have := congrFun (congrArg State.basis h) (e.symm q)
    simpa [pullState] using this








end ECDSAAdd.Entrant.StairExitLT24

end
end Merge_StairField2V3ExitTermLink_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairField2V3First_at_StairSideA` -/
section Merge_StairField2V3First_at_StairSideA

/-!
# LT21: the division first packet and scratch clear avoid the row-425 difference set

Discharges `EntryPlanV3.fp_away`: the shared piece `firstPkt =
fieldRename (placedFirstPacket true ++ FourScratchWindow.clearProgram)` avoids
`Δrow 0 = fieldPlace '' futurePayload 87`.  Same support chain as the packet
groups (`StairField2V3Groups`), with `Q6EndpointReplay.firstBody_support`.
-/

section

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

namespace ECDSAAdd.Entrant.StairField2V3First

open ECDSAAdd Arithmetic RecordedQuantum Challenge
open MappedCompressed
open StairField2V3Replay StairField2V3Couple StairField2V3Entry StairField2V3Delta
open StairPhysicalLayout StairField2V3Groups

set_option linter.constructorNameAsVariable false in
theorem firstPacket_avoid_payload (divide : Bool) (B : Nat) (hB : B ∈ budgets) :
    ∀ r ∈ futurePayload B, r ∉ wires (Rolling1588.placedFirstPacket divide) := by
  intro r hr hw
  have h1 := Rolling1588.placedFirstPacket_old_support divide hw
  have h2 := ControlLoan1589.placedFirstPacket_support divide h1
  have h3 := Prefix1590.placedFirstPacket_support divide h2
  rw [renameProgram_support] at h3
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp h3
  rw [FrontierSW1591.first_support_eq] at hq
  have h4 := (OneFlagSW.selFirstPacket_sel divide).sub.wires_sub hq
  have h5 := OneFlagReplay.firstPacket_subset_old divide h4
  unfold Q6EndpointReplay.firstPacket at h5
  rw [renameProgram_support] at h5
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h5
  have k0 : (0 : Nat) < startFor B / 5 := by
    simp only [budgets, List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hist : ∀ i : Fin 10, x = History5.historyMap base (5 * 0) i → False := by
    intro i hxi
    subst hxi
    apply history_avoid B hB 0 k0 i
    simpa only [History5.historyMap, shifted_base] using hr
  have cell : ∀ i, x = base i → ¬ Placement5.holeRegion i → i ∈ cellIds → False := by
    intro i hxi hi hc
    subst hxi
    apply placed_cell_avoid B hB 0 (by decide) i hi hc
    simpa only [shifted_base] using hr
  simp only [Q6EndpointReplay.baseFirstPacket, wires_append, Finset.mem_union] at hx
  rcases hx with (hdec | hbody) | henc
  · obtain ⟨i, hi⟩ := History5.history_gate_mem base 0 _ (Or.inr rfl) x hdec
    exact hist i hi
  · have hs := Q6EndpointReplay.firstBody_support divide hbody
    simp only [Q6EndpointReplay.readSites, Q6EndpointReplay.fieldSites, Finset.mem_union,
      List.mem_toFinset, List.mem_cons, List.mem_map, Finset.mem_insert,
      Finset.mem_singleton] at hs
    rcases hs with ((h2409 | ⟨i, hi, hxi⟩) | (h2400 | h2410)) | henc
    · exact cell 2409 h2409 fixed_not_hole.1 (by simp [cellIds])
    · exact cell i hxi.symm (cells_not_hole i hi) (by simp [cellIds, hi])
    · exact cell 2400 h2400 fixed_not_hole.2.1 (by simp [cellIds])
    · exact cell 2410 h2410 fixed_not_hole.2.2 (by simp [cellIds])
    · obtain ⟨i, hi⟩ := History5.history_gate_mem base 0 _ (Or.inl rfl) x henc
      exact hist i hi
  · obtain ⟨i, hi⟩ := History5.history_gate_mem base 0 _ (Or.inl rfl) x henc
    exact hist i hi

theorem borrow_fix : ∀ r ∈ futurePayload 87, Prefix1590.borrow r = r := by
  decide +kernel

theorem history0_avoid : ∀ i : Fin 10, History5.historyMap base 0 i ∉ futurePayload 87 := by
  decide +kernel

theorem label_avoid (n : Nat) : FourScratchWindow.label n ∉ futurePayload 87 := by
  unfold FourScratchWindow.label
  split_ifs with h1 h2
  · exact history0_avoid ⟨n, h1⟩
  · decide +kernel
  · decide +kernel

theorem clear_avoid : ∀ r ∈ futurePayload 87, r ∉ wires FourScratchWindow.clearProgram := by
  intro r hr h
  unfold FourScratchWindow.clearProgram at h
  rw [renameProgram_support] at h
  obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp h
  exact label_avoid n hr

theorem fieldRename_wires (P : Program) (q : Wire)
    (hq : q ∈ wires (StairSchedule.fieldRename P)) :
    ∃ r ∈ wires P, q = (Equiv.swap FrontierEntry1591Field.work FrontierEntry1591Field.host)
      (HostOB5.hostSwap r) := by
  unfold StairSchedule.fieldRename StairSchedule.parityRename at hq
  rw [renameProgram_support, renameProgram_support] at hq
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
  exact ⟨b, hb, rfl⟩

theorem fieldPlace_eq (f : Wire) : StairOuterPlacement.fieldPlace f =
    (Equiv.swap FrontierEntry1591Field.work FrontierEntry1591Field.host)
      (HostOB5.hostSwap (Prefix1590.borrow f)) := rfl

/-- Variable-program form. -/
theorem fieldRename_away (B : Nat) (P : Program)
    (hfix : ∀ f ∈ futurePayload B, Prefix1590.borrow f = f)
    (h : ∀ r ∈ futurePayload B, r ∉ wires P) :
    ∀ q ∈ Δv B, q ∉ wires (StairSchedule.fieldRename P) := by
  intro q hq hw
  obtain ⟨r, hr, hqr⟩ := fieldRename_wires P q hw
  simp only [Δv, List.mem_toFinset, List.mem_map] at hq
  obtain ⟨f, hf, hfq⟩ := hq
  rw [← hfq, fieldPlace_eq, hfix f hf] at hqr
  have e1 := (Equiv.swap FrontierEntry1591Field.work FrontierEntry1591Field.host).injective hqr
  have e2 := HostOB5.hostSwap_injective e1
  rw [e2] at hf
  exact h r hf hr

theorem append_avoid (S : List Wire) (P Q : Program) (hP : ∀ r ∈ S, r ∉ wires P)
    (hQ : ∀ r ∈ S, r ∉ wires Q) : ∀ r ∈ S, r ∉ wires (P ++ Q) := by
  intro r hr h
  rw [wires_append, Finset.mem_union] at h
  rcases h with h | h
  · exact hP r hr h
  · exact hQ r hr h

theorem budget87 : (87 : Nat) ∈ budgets := by
  simp [budgets]

theorem firstPkt_payload : ∀ r ∈ futurePayload 87,
    r ∉ wires (Rolling1588.placedFirstPacket true ++ FourScratchWindow.clearProgram) :=
  append_avoid _ _ _ (firstPacket_avoid_payload true 87 budget87) clear_avoid

theorem fp_away : ∀ q ∈ Δrow 0, q ∉ wires firstPkt :=
  fieldRename_away 87 _ borrow_fix firstPkt_payload



end ECDSAAdd.Entrant.StairField2V3First

end
end Merge_StairField2V3First_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairField2V3Seg_at_StairSideA` -/
section Merge_StairField2V3Seg_at_StairSideA

/-!
# LT21: segment obligations from a pure staircase spec and a record fact

Concrete side condition for a v3 row of budget `B` (start `ℓ = startFor B`):
`Cv B a b` — there are an input `x` and a record transcript `origin` with
`TraceOK x origin`, such that on every future payload site `r`
* the record state holds the A-encoded transcript: `b (fieldPlace r) = recVal origin r`,
* the staircase state holds the compact checkpoint of the walk at `ℓ`:
  `a (fieldPlace r) = cmpBits B x r`.

`Cv B` reads only `Δv B` (`cv_local`).  A segment obligation of `EntryPlanV3b`
follows (`seg_of_spec`) from
* `SegSpecT p B B' ℓ e` — a statement about the *tail-level* staircase program
  `forwardSegment p B B' ℓ e` alone (no record state): from the compact
  checkpoint of row `B` and clean scratch it writes the record's encoded packets
  of the segment, stores the compact checkpoint of row `B'`, leaves the scratch
  clean and touches nothing else; and
* `RecordScratch B B' X` — the genuine record state after the record prefix `X`
  is clean on the segment's scratch sites (`scratchT B B'`).
-/

section

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

namespace ECDSAAdd.Entrant.StairField2V3Seg

open ECDSAAdd Arithmetic RecordedQuantum Challenge
open MappedCompressed
open StairField2V3Replay StairField2V3Couple StairField2V3Entry StairField2V3Delta
open StairPhysicalLayout StairOuterPlacement

/-! ## Values -/





/-- The side condition at a row of budget `B`. -/
def Cv (B : Nat) (a b : BasisState) : Prop :=
  ∃ x origin, TraceOK x origin ∧
    ∀ r ∈ futurePayload B, b (fieldPlace r) = recVal origin r ∧ a (fieldPlace r) = cmpBits B x r


/-! ## Field coordinates -/


theorem fieldPlace_inv (q : Wire) : fieldPlace (fieldPlaceInv q) = q := by
  unfold fieldPlace fieldPlaceInv
  simp only [Prefix1590.borrow, Equiv.swap_apply_self, HostOB5.hostSwap_invol]





/-! ## The two remaining statements per segment -/






end ECDSAAdd.Entrant.StairField2V3Seg

end
end Merge_StairField2V3Seg_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairField2V3EntryC_at_StairSideA` -/
section Merge_StairField2V3EntryC_at_StairSideA

/-!
# LT21: the division plan with concrete side conditions

`EntryPlanV3c p` is `EntryPlanV3b p` with `C i := Cv (rowBudget i)` (locality
proved) and each segment step replaced by its pure staircase spec `SegSpecT`
and the record fact `RecordScratch` (`StairField2V3Seg.seg_of_spec`).
-/

section

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

namespace ECDSAAdd.Entrant.StairField2V3EntryC

open ECDSAAdd Arithmetic RecordedQuantum Challenge
open MappedCompressed
open StairField2V3Replay StairField2V3Couple StairField2V3Entry StairField2V3Delta
open StairField2V3First StairField2V3Seg
open StairPhysicalLayout

/-- K4C (replay budget): list inclusion from one bit mask of the containing list (the
`decide` scanned the larger payload list once per element). -/
theorem k4e_sub (l L : List Wire) (h : l.all (fun q => (StairLoan.maskOf L).testBit q) = true) :
    ∀ q ∈ l, q ∈ L := by
  intro q hq
  have t := List.all_eq_true.mp h q hq
  rw [StairLoan.testBit_maskOf] at t
  exact of_decide_eq_true t

theorem sub62 : ∀ r ∈ futurePayload 62, r ∈ futurePayload 87 := k4e_sub _ _ (by decide +kernel)
theorem sub47 : ∀ r ∈ futurePayload 47, r ∈ futurePayload 62 := k4e_sub _ _ (by decide +kernel)
theorem sub32 : ∀ r ∈ futurePayload 32, r ∈ futurePayload 47 := k4e_sub _ _ (by decide +kernel)
theorem sub22 : ∀ r ∈ futurePayload 22, r ∈ futurePayload 32 := k4e_sub _ _ (by decide +kernel)
theorem sub12 : ∀ r ∈ futurePayload 12, r ∈ futurePayload 22 := k4e_sub _ _ (by decide +kernel)





/-! ## The last step as a pure spec plus a record value fact (LT10 request (b)) -/





end ECDSAAdd.Entrant.StairField2V3EntryC

end
end Merge_StairField2V3EntryC_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairField2V3ExitPlanR_at_StairSideA` -/
section Merge_StairField2V3ExitPlanR_at_StairSideA

/-!
# LT43: the multiplication plan with reachability and a pinned input

`ExitPlanV3` relates the two exit runs by `Rel (Δrow i) (C i)` only.  Every exit
step, however, needs a fact about the *reference* (multiplication record) state
that a `Δ`-local side condition cannot express: the reverse segments need the
record transcript on the whole `futurePayload B` (LT24's `ExitRowRel`), the exit
junction needs the last-step predicate of the record state, and the close needs
the record state at row 425 (for `close_record_trip`).

`ExitPlanR p k x` therefore carries, like the division plan, the reachability of the
reference state (`ReachE k x Y t`: reached from a multiplication middle state of
input `x` by the reference prefix `Y`), and pins the input `x` in the side
condition (`CvX x B`), so that the selected partner of a reference state is unique.

`field2_of_entryD_R` is field 2 from LT21's `EntryPlanV3d` and this plan.
-/

section

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

namespace ECDSAAdd.Entrant.StairField2V3ExitPlanR

open ECDSAAdd Arithmetic RecordedQuantum Challenge
open MappedCompressed
open StairField2V3Replay StairField2V3Couple StairField2V3Entry StairField2V3ExitPlan
open StairField2V3Delta StairField2V3Seg
open StairPhysicalLayout StairOuterPlacement

/-! ## Multiplication middle states with a pinned input -/





/-! ## Side condition with the input pinned -/


theorem cvX_cv (x B : Nat) (a b : BasisState) (h : CvX x B a b) : Cv B a b := by
  obtain ⟨origin, ho, hv⟩ := h
  exact ⟨x, origin, ho, hv⟩


theorem not_mem_Δv (B : Nat) (r : Wire) (hr : r ∉ futurePayload B) : fieldPlace r ∉ Δv B := by
  intro h
  simp only [Δv, List.mem_toFinset, List.mem_map] at h
  obtain ⟨f, hf, he⟩ := h
  have := StairField2V3Delta.fieldPlace_injective he
  subst this
  exact hr hf

theorem mem_Δv_iff (B : Nat) (q : Wire) (hq : q ∈ Δv B) : ∃ r ∈ futurePayload B, q = fieldPlace r := by
  simp only [Δv, List.mem_toFinset, List.mem_map] at hq
  obtain ⟨r, hr, he⟩ := hq
  exact ⟨r, hr, he.symm⟩




/-- **Uniqueness**: the selected partner of a reference state is unique. -/
theorem relX_unique (x B : Nat) (s1 s2 t : State) (h1 : RelX x B s1 t) (h2 : RelX x B s2 t) :
    s1 = s2 := by
  obtain ⟨⟨p1, o1⟩, _, _, v1⟩ := h1
  obtain ⟨⟨p2, o2⟩, _, _, v2⟩ := h2
  apply State.extensionality
  · rw [p1, p2]
  · funext q
    by_cases hq : q ∈ Δv B
    · obtain ⟨r, hr, rfl⟩ := mem_Δv_iff B q hq
      rw [(v1 r hr).2, (v2 r hr).2]
    · rw [o1 q hq, o2 q hq]

/-- The canonical selected partner: the reference state with the compact checkpoint
of row `B` written on the future payload. -/
def partner (x B : Nat) (t : State) : State :=
  ⟨t.phase, fun q => if q ∈ Δv B then cmpBits B x (fieldPlaceInv q) else t.basis q⟩

theorem partner_rel (x B : Nat) (t : State) (origin : BasisState) (ho : TraceOK x origin)
    (hv : ∀ r ∈ futurePayload B, t.basis (fieldPlace r) = recVal origin r) :
    RelX x B (partner x B t) t := by
  refine ⟨⟨rfl, ?_⟩, origin, ho, ?_⟩
  · intro q hq
    show (if q ∈ Δv B then _ else t.basis q) = _
    rw [if_neg hq]
  · intro r hr
    refine ⟨hv r hr, ?_⟩
    show (if fieldPlace r ∈ Δv B then cmpBits B x (fieldPlaceInv (fieldPlace r)) else _) = _
    rw [if_pos (mem_Δv B r hr), inv_fieldPlace]

/-! ## Exit pieces of the reference prefix (left-nested, as produced by `crel_track`) -/




/-! ## The chain -/





theorem unprefix_avoid : ∀ r ∈ futurePayload 87, r ∉ wires FourScratchWindow.unprefix := by
  intro r hr h
  unfold FourScratchWindow.unprefix at h
  rw [renameProgram_support] at h
  obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp h
  exact StairField2V3First.label_avoid n hr

/-- `ExitPlanV3.low_away`, proved (same support chain as `fp_away`). -/
theorem low_away : ∀ q ∈ Δv 87, q ∉ wires lowTail :=
  StairField2V3First.fieldRename_away 87 _ StairField2V3First.borrow_fix
    (StairField2V3First.append_avoid _ _ _ unprefix_avoid
      (StairField2V3First.firstPacket_avoid_payload false 87 StairField2V3First.budget87))





end ECDSAAdd.Entrant.StairField2V3ExitPlanR

end
end Merge_StairField2V3ExitPlanR_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairField2V3EntryPlanR_at_StairSideA` -/
section Merge_StairField2V3EntryPlanR_at_StairSideA

/-!
# LT43g: the division plan with reachability and a pinned input

LT21's `EntryPlan` relates the two division runs by `Rel (Δv B) (Cv B)`, where
`Cv B` only knows *some* input consistent with the record transcript on
`futurePayload B`.  The last step, however, needs the history letter `s 510` of the
*genuine* input (LT43c, finding F3).  `EntryPlanR p x` is the pinned mirror of
`EntryPlan`, exactly as `ExitPlanR` on the multiplication side: the reference state is
reached from a division input of input `x` (`ReachEn x X t`), and the side condition
is `CvX x B`.

`entryArith_of_planR` / `entryCore_of_planR` turn one plan per input into the
division core of field 2.
-/

section

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

namespace ECDSAAdd.Entrant.StairField2V3EntryPlanR

open ECDSAAdd Arithmetic RecordedQuantum Challenge
open MappedCompressed
open StairField2V3Replay StairField2V3Couple StairField2V3Entry
open StairField2V3Delta StairField2V3Seg StairField2V3ExitPlanR
open StairPhysicalLayout StairOuterPlacement

/-! ## Division inputs with a pinned input -/


theorem entryPre_x (s : State) (h : StairConcreteAssembly.EntryPre s) :
    ∃ x, EntryPreX x s := by
  obtain ⟨f⟩ := h
  exact ⟨f.x, f, rfl⟩



/-- Pinned reachability implies LT21's reachability. -/
theorem reach_of_x (x : Nat) (X : Program) (t : State) (h : ReachEn x X t) : Reach X t := by
  obtain ⟨s0, m, hs0, ht⟩ := h
  exact ⟨s0, m, entryPre_of_x x s0 hs0, ht⟩



/-- Relation before a division step: pinned side condition and reachability. -/
def RowRelEn (x B : Nat) (X : Program) (s t : State) : Prop :=
  RelX x B s t ∧ ReachEn x X t




/-! ## The chain -/


theorem sharedEn (x B : Nat) (P X : Program) (away : ∀ q ∈ Δv B, q ∉ wires P) :
    CRel (RowRelEn x B X) (RowRelEn x B (X ++ P)) P P :=
  crel_track (shared_step (Δv B) (CvX x B) (cvX_local x B) P away) (EntryPreX x) X

theorem segEn {x B B' : Nat} {P X : Program}
    (h : CRel (RowRelEn x B X) (RelX x B') P []) :
    CRel (RowRelEn x B X) (RowRelEn x B' X) P [] :=
  crel_sel_reach (EntryPreX x) X h


theorem fp_awayX : ∀ q ∈ Δv 87, q ∉ wires firstPkt := StairField2V3First.fp_away




/-! ## Segment steps from the pure spec and the record fact (pinned `seg_of_spec`) -/



end ECDSAAdd.Entrant.StairField2V3EntryPlanR

end
end Merge_StairField2V3EntryPlanR_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairField2V3ExitRSeg_at_StairSideA` -/
section Merge_StairField2V3ExitRSeg_at_StairSideA

/-!
# Exit reverse segments from the entry segment spec + the row round trip (LT24)

LT21 reduces each division segment to the pure staircase spec
`SegSpecT p B B' ℓ e` (`StairField2V3Seg`).  The multiplication segment is its
mirror:

* `RSegSpecT p B B' ℓ e` — from the compact checkpoint of row `B'`, the
  segment's encoded packets (`recVal`) and clean scratch, the reverse segment
  gives the compact checkpoint of row `B` with clean scratch, nothing else changed;
* `rspec_of_spec : SegSpecT → RowTripT → RSegSpecT` — the forward spec + the
  row round trip `W ∘ F = id` give the reverse spec, because every admissible
  reverse input is the forward image of an admissible forward input (state surgery
  on `futurePayload B`);
* `rseg_of_rspec` — the coupled step for the exit chain (mirror of `seg_of_spec`).
  The source relation `ExitRowRel` carries what the reference state must satisfy
  at the exit: the record transcript on `futurePayload B` and clean segment scratch.
  Plain `Cv B'` is not enough here: it fixes the reference only on `futurePayload B'`.
-/

section

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

namespace ECDSAAdd.Entrant.StairExitLT24RSeg

open ECDSAAdd Arithmetic RecordedQuantum Challenge
open MappedCompressed
open StairField2V3Replay StairField2V3Couple StairField2V3Entry StairField2V3Delta StairField2V3Seg
open StairPhysicalLayout StairOuterPlacement



theorem scratch_not_fut (B B' : Nat) : ∀ r ∈ scratchT B B', r ∉ futurePayload B := by
  intro r hr
  exact of_decide_eq_true (List.mem_filter.mp hr).2






end ECDSAAdd.Entrant.StairExitLT24RSeg

end
end Merge_StairField2V3ExitRSeg_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairField2V3Packet_at_StairSideA` -/
section Merge_StairField2V3Packet_at_StairSideA

/-!
# LT21: the closing packet of a v3 forward segment

`forwardSegment p B B' ℓ e` writes the packet of letters `e-5 .. e-1` with
`renameProgram (OB5.sig e) (Rolling1588.Integer.packFirst base true e)`.  This
is the record's `OB5.sig 511`-placed `encodeGroup base true ((e-5)/5)`
(`closingPacket_eq`, per row by `decide`), and on any state whose ten packet
sites carry the transcript it writes exactly the record's A-encoded values
`recVal origin` (`packet_value`).
-/

section

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

namespace ECDSAAdd.Entrant.StairField2V3Packet

open ECDSAAdd Arithmetic RecordedQuantum Challenge
open MappedCompressed
open StairPhysicalLayout StairField2V3Seg

/-! K6 (replay budget): `closingPacket_eq` from the definitional identity of the two packet
programs and one pass over the program's wires comparing the two placements (closed forms),
instead of evaluating and comparing both renamed programs. -/

def k6corrWs : List Correction → List Wire
  | [] => []
  | .Z t :: cs => t :: k6corrWs cs
  | .CZ a b :: cs => a :: b :: k6corrWs cs

def k6instrWs : Instr → List Wire
  | .X t => [t]
  | .CX c t => [c, t]
  | .CCX a b t => [a, b, t]
  | .measureX t c0 c1 => t :: (k6corrWs c0 ++ k6corrWs c1)

theorem k6_mem_corrWs (q : Wire) (cs : List Correction) :
    q ∈ k6corrWs cs ↔ q ∈ correctionWires cs := by
  induction cs with
  | nil => simp [k6corrWs, correctionWires]
  | cons c cs ih =>
      cases c <;> simp [k6corrWs, correctionWires, ih]

theorem k6_mem_instrWs (q : Wire) (i : Instr) : q ∈ k6instrWs i ↔ q ∈ i.wires := by
  cases i <;> simp [k6instrWs, Instr.wires, k6_mem_corrWs]

theorem k6_all_wires (c : Wire → Bool) : ∀ (P : Program),
    P.all (fun i => (k6instrWs i).all c) = true → ∀ q ∈ wires P, c q = true
  | [], _, q, hq => by simp [wires] at hq
  | i :: P, h, q, hq => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    rw [wires, Finset.mem_union] at hq
    rcases hq with hq | hq
    · exact List.all_eq_true.mp h.1 q ((k6_mem_instrWs q i).mpr hq)
    · exact k6_all_wires c P h.2 q hq

def k6sigB (i q : Nat) : Nat :=
  cond ((Nat.ble 1301 q && Nat.ble q (1044 + i)) || (Nat.ble 2069 (q + i) && Nat.ble q 1812)) (3113 - q) q

theorem k6_sig_eq (i q : Nat) : OB5.sig i q = k6sigB i q := by
  unfold OB5.sig k6sigB
  simp only [cond_eq_ite, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq]

theorem k6_close (e j : Nat) (h0 : Rolling1588.Integer.packFirst base true e = Rolling1588.encodeGroup base true j)
    (h : (Rolling1588.encodeGroup base true j).all (fun i => (k6instrWs i).all (fun q =>
      Nat.beq (k6sigB e q) (k6sigB 511 q))) = true) :
    renameProgram (OB5.sig e) (Rolling1588.Integer.packFirst base true e) =
      renameProgram (OB5.sig 511) (Rolling1588.encodeGroup base true j) := by
  rw [h0]
  apply renameProgram_congr_support
  intro q hq
  have t := k6_all_wires _ _ h q hq
  rw [Nat.beq_eq, ← k6_sig_eq, ← k6_sig_eq] at t
  exact t

theorem closingPacket_eq : ∀ e ∈ ([450, 465, 480, 490, 500] : List Nat),
    renameProgram (OB5.sig e) (Rolling1588.Integer.packFirst base true e) =
      renameProgram (OB5.sig 511) (Rolling1588.encodeGroup base true ((e - 5) / 5)) := by
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  all_goals exact k6_close _ _ rfl (by decide +kernel)



theorem allEncode_succ (n : Nat) : Rolling1588.allEncode base true (n + 1) =
    Rolling1588.allEncode base true n ++ Rolling1588.encodeGroup base true n := rfl

/-- Later packet groups do not touch packet `k`. -/
theorem allEncode_stable (k : Nat) (hk : 5 * k + 5 ≤ 512) (o : State) (q : Wire)
    (hq : q ∈ wires (Rolling1588.encodeGroup base true k)) :
    ∀ n, k + 1 ≤ n → 5 * n ≤ 512 →
      (run (Rolling1588.allEncode base true n) [] o).basis q =
        (run (Rolling1588.allEncode base true (k + 1)) [] o).basis q := by
  intro n hn hb
  induction n with
  | zero => omega
  | succ n ih =>
      by_cases hkn : k + 1 = n + 1
      · rw [hkn]
      · have ih' := ih (by omega) (by omega)
        rw [allEncode_succ, run_append]
        have hdis := Rolling1588.allEncode_disjoint base true base_pool_nodup (k + 1) n
          (by omega) (by omega) (by omega)
        have hnot : q ∉ wires (Rolling1588.encodeGroup base true n) := by
          intro h
          have hin : q ∈ wires (Rolling1588.allEncode base true (k + 1)) := by
            rw [allEncode_succ, wires_append]
            exact Finset.mem_union_right _ hq
          exact Finset.disjoint_left.mp hdis hin h
        rw [run_preserves_outside _ _ _ q hnot]
        have e1 : (List.take (measurementCount (Rolling1588.allEncode base true n)) ([] : List Bool)) = [] :=
          by simp
        rw [e1]
        exact ih'

/-- LT49 (replay budget): `recVal` unfolded at the function level.  The pointwise `rfl`
(`unfold recVal`) made the kernel evaluate the record's 102-group encoding (≈ 41 s);
the function-level equation is checked syntactically. -/
theorem recVal_fun : recVal = fun (origin : BasisState) (r : Wire) =>
    (run (Rolling1588.allEncode base true 102) [] ⟨false, origin⟩).basis (OB5.sig 511 r) := rfl

theorem recVal_unfold (origin : BasisState) (q : Wire) : recVal origin q =
    (run (Rolling1588.allEncode base true 102) [] ⟨false, origin⟩).basis (OB5.sig 511 q) :=
  congrFun (congrFun recVal_fun origin) q

/-- Generic in the group count (no concrete encoding in the kernel's view). -/
theorem allEncode_after (n k : Nat) (hk : 5 * k + 5 ≤ 512) (hn : k + 1 ≤ n) (hb : 5 * n ≤ 512)
    (o : State) (q : Wire) (hmem : q ∈ wires (Rolling1588.encodeGroup base true k)) :
    (run (Rolling1588.allEncode base true n) [] o).basis q =
      (run (Rolling1588.encodeGroup base true k) []
        (run (Rolling1588.allEncode base true k) [] o)).basis q := by
  rw [allEncode_stable k hk o q hmem n hn hb, allEncode_succ, run_append]
  simp

/-- The record value of a packet site: only packet `k`'s own group matters. -/
theorem recVal_packet (origin : BasisState) (k : Nat) (hk : 5 * k + 5 ≤ 510) (r : Fin 10) :
    recVal origin (packetSite k r) =
      (run (Rolling1588.encodeGroup base true k) []
        (run (Rolling1588.allEncode base true k) [] ⟨false, origin⟩)).basis
        (History5.historyMap base (5 * k) r) := by
  have hmem : History5.historyMap base (5 * k) r ∈ wires (Rolling1588.encodeGroup base true k) := by
    rw [Rolling1588.encodeGroup_support_eq]
    exact NewHistory5.history_site_mem base (5 * k) r
  rw [recVal_unfold, packetSite, OB5.sig_invol 511 (by decide)]
  exact allEncode_after 102 k (by omega) (by omega) (by decide) _ _ hmem

/-- **The closing packet writes the record's encoded transcript.** -/
theorem packet_value (k : Nat) (hk : 5 * k + 5 ≤ 510) (origin : BasisState) (y : State)
    (hin : ∀ r : Fin 10, y.basis (packetSite k r) = origin (History5.historyMap base (5 * k) r))
    (m : List Bool) :
    ∀ r : Fin 10,
      (run (renameProgram (OB5.sig 511) (Rolling1588.encodeGroup base true k)) m y).basis
        (packetSite k r) = recVal origin (packetSite k r) := by
  intro r
  rw [sig_conj, recVal_packet origin k hk r]
  set P := Rolling1588.encodeGroup base true k
  set o : State := ⟨false, origin⟩
  have hsite : ∀ q ∈ wires P, ∃ i : Fin 10, q = History5.historyMap base (5 * k) i := by
    intro q hq
    rw [Rolling1588.encodeGroup_support_eq] at hq
    exact NewHistory5.history_gate_mem base (5 * k) _ (Or.inl rfl) q hq
  have hmem : History5.historyMap base (5 * k) r ∈ wires P := by
    rw [Rolling1588.encodeGroup_support_eq]
    exact NewHistory5.history_site_mem base (5 * k) r
  change (run P m (pullState (OB5.sig 511) y)).basis
      (OB5.sig 511 (OB5.sig 511 (History5.historyMap base (5 * k) r))) = _
  rw [OB5.sig_invol 511 (by decide)]
  -- both inputs agree on the group's wires
  have hdis := Rolling1588.allEncode_disjoint base true base_pool_nodup k k (by omega) (le_refl _)
    (by omega)
  have agree : ∀ q ∈ wires P, (pullState (OB5.sig 511) y).basis q =
      (run (Rolling1588.allEncode base true k) [] o).basis q := by
    intro q hq
    obtain ⟨i, rfl⟩ := hsite q hq
    rw [run_preserves_outside _ _ _ _ (fun h => Finset.disjoint_left.mp hdis h hq)]
    exact hin i
  have loc := (ECDSAAdd.Arithmetic.run_local_increment P _ _ m agree).2 _ hmem
  rw [loc]
  exact congrFun (ECDSAAdd.Arithmetic.run_basis_records P _ _ m [] rfl) _

end ECDSAAdd.Entrant.StairField2V3Packet

end
end Merge_StairField2V3Packet_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairField2V3Unpack_at_StairSideA` -/
section Merge_StairField2V3Unpack_at_StairSideA

/-!
# LT21: unpacking a stored v3 checkpoint

From the relocated compact checkpoint `cmpBits B x` on the row's future payload
and clean row scratch, `unrelocate B` yields LT1's `CompactCode` of the walk at
the row start (`compactCode_after_unrelocate`), and the codec unpack (field 1,
proved) yields `CodecInput` (`codecInput_after_unpack`).  Generic in the row,
per-row data are `decide +kernel` list facts (`rowFacts`).
-/

section

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

namespace ECDSAAdd.Entrant.StairField2V3Unpack

open ECDSAAdd Arithmetic RecordedQuantum Challenge
open MappedCompressed
open StairPhysicalLayout StairField2V3Seg StairField2V3Codec



/-! ## Arithmetic -/







/-! ## Row data -/







/-- K6 (replay budget): Boolean form of `RowFacts` (bit masks, `nodupMask`), sound for every `B`. -/
def k6RB (B : Nat) : Bool :=
  Nat.ble 3 B && Nat.ble B 87 &&
  StairLoan.nodupMask (moveSites (unrelocPairs B)) 0 &&
  decide (restLetters B = (List.range (B - 1)).map (physicalLayout B).S) &&
  StairLoan.nodupMask (restLetters B) 0 &&
  (restLetters B).all (fun q => (StairLoan.maskOf (futurePayload B)).testBit q) &&
  !(StairLoan.maskOf (moveSites (unrelocPairs B))).testBit ((physicalLayout B).D (B - 2)) &&
  (List.range B).all (fun i => (StairLoan.maskOf (rowSites B)).testBit ((physicalLayout B).D i) &&
    !(StairLoan.maskOf (futurePayload B)).testBit ((physicalLayout B).D i)) &&
  ((StairLoan.maskOf (rowSites B)).testBit ((physicalLayout B).S (B - 1)) &&
    (!(StairLoan.maskOf (futurePayload B)).testBit ((physicalLayout B).S (B - 1)) &&
    !(StairLoan.maskOf (moveSites (unrelocPairs B))).testBit ((physicalLayout B).S (B - 1)))) &&
  StairLoan.nodupMask (aReg B) 0 &&
  (aReg B).all (fun q => (StairLoan.maskOf (futurePayload B)).testBit q &&
    (!(StairLoan.maskOf (restLetters B)).testBit q &&
    !(StairLoan.maskOf (moveSites (unrelocPairs B))).testBit q)) &&
  (cleanList B).all (fun q => !(StairLoan.maskOf (moveSites (unrelocPairs B))).testBit q &&
    (!(StairLoan.maskOf (restLetters B)).testBit q && (!(StairLoan.maskOf (aReg B)).testBit q &&
    ((StairLoan.maskOf (futurePayload B)).testBit q || ((StairLoan.maskOf (rowSites B)).testBit q &&
      !(StairLoan.maskOf (futurePayload B)).testBit q)))))

theorem k6RB_sound (B : Nat) (h : k6RB B = true) : RowFacts B := by
  simp only [k6RB, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true,
    StairLoan.testBit_maskOf, Nat.ble_eq, decide_eq_true_eq, decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩ := h
  exact ⟨h1, h2, (StairLoan.nodupMask_sound _ 0 h3).1, h4, (StairLoan.nodupMask_sound _ 0 h5).1, h6,
    h7, fun i hi => h8 i (List.mem_range.mpr hi), h9, (StairLoan.nodupMask_sound _ 0 h10).1, h11, h12⟩

theorem rowFacts : ∀ B ∈ budgets, RowFacts B := by
  intro B hB
  simp only [budgets, List.mem_cons, List.not_mem_nil, or_false] at hB
  rcases hB with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact k6RB_sound _ (by decide +kernel)

/-! ## Unrelocation -/

section
variable (B : Nat) (hR : RowFacts B) (x : Nat)




end





theorem p_facts : 0 < ECDSAAdd.p ∧ ECDSAAdd.p % 2 = 1 ∧ ECDSAAdd.p < 2 ^ 256 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [ECDSAAdd.p]

theorem coprime_of_lt (x : Nat) (hx0 : 0 < x) (hx : x < ECDSAAdd.p) : x.Coprime ECDSAAdd.p :=
  Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd ECDSAAdd.Secp256k1.p_prime).mpr
    (Nat.not_dvd_of_pos_of_lt hx0 hx))

theorem budget_mem_checkpoints (B : Nat) (hB : B ∈ budgets) :
    B ∈ StairSchedule.checkpoints.map Prod.snd := by
  simp only [budgets, List.mem_cons, List.not_mem_nil, or_false] at hB
  rcases hB with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [StairSchedule.checkpoints]

theorem domain_row (B : Nat) (hB : B ∈ budgets) (x : Nat) (hx0 : 0 < x) (hx : x < ECDSAAdd.p) :
    StairCodec.CodecDomain B
      (StairBridgeDomain.realNatState x ECDSAAdd.p (startFor B)).u
      (StairBridgeDomain.realNatState x ECDSAAdd.p (startFor B)).v
      (StairBridgeDomain.realSign x ECDSAAdd.p (startFor B)) := by
  obtain ⟨hp0, hodd, hp⟩ := p_facts
  have h87 : B ≤ 87 ∧ 3 ≤ B := by
    simp only [budgets, List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have h := StairBridgeDomain.real_codecDomain x ECDSAAdd.p (startFor B) hp0 hx0 hodd hp hx
    (coprime_of_lt x hx0 hx) (by unfold startFor; omega)
  have e : 512 - startFor B = B := by unfold startFor; omega
  rwa [e] at h


end ECDSAAdd.Entrant.StairField2V3Unpack

end
end Merge_StairField2V3Unpack_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairField2V3Pack_at_StairSideA` -/
section Merge_StairField2V3Pack_at_StairSideA

/-!
# LT21: packing a v3 checkpoint at a segment end

From LT1's `CodecInput` of the walk at the row start `startFor B` (with the
sign extension on `bSite B`), `StairPhysicalPrimitives.pack B` (sign-extension
clear, codec pack (field 1, proved), relocation) stores exactly `cmpBits B x`
on the row's future payload (`stored_after_pack`).  Generic in the row; per-row
list facts are `decide +kernel` (`packFacts`).
-/

section

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

namespace ECDSAAdd.Entrant.StairField2V3Pack

open ECDSAAdd Arithmetic RecordedQuantum Challenge
open MappedCompressed
open StairPhysicalLayout StairField2V3Seg StairField2V3Codec StairField2V3Unpack

/-! ## Moves -/

theorem moveProgram_append : ∀ (l1 l2 : List (Wire × Wire)),
    moveProgram (l1 ++ l2) = moveProgram l1 ++ moveProgram l2
  | [], _ => rfl
  | (a, b) :: l1, l2 => by
      simp only [List.cons_append, moveProgram, List.append_assoc, moveProgram_append l1 l2]


theorem relocate_eq (B : Nat) : relocate B = moveProgram (relocPairs B) := by
  unfold relocate relocPairs
  rw [flatMap_moveWire, moveProgram_append]
  rfl

/-! ## Bits from register values -/

theorem bits_of_regValue : ∀ (bits : List Wire) (s : BasisState) (X : Nat),
    regValue bits s = X → ∀ i (hi : i < bits.length), s bits[i] = X.testBit i
  | [], _, _, _, i, hi => by simp at hi
  | a :: rest, s, X, h, i, hi => by
      have hv : regValue (a :: rest) s = (if s a then 1 else 0) + 2 * regValue rest s := rfl
      rw [hv] at h
      cases i with
      | zero =>
          simp only [List.getElem_cons_zero, Nat.testBit_zero]
          cases hs : s a <;> simp [hs] at h ⊢ <;> omega
      | succ i =>
          simp only [List.getElem_cons_succ]
          have hr : regValue rest s = X / 2 := by
            cases hs : s a <;> simp [hs] at h <;> omega
          rw [bits_of_regValue rest s (X / 2) hr i (by simp at hi; omega), Nat.testBit_div_two]

theorem testBit_low (F c k i : Nat) (hik : i < k) :
    (F + c * 2 ^ k).testBit i = F.testBit i := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  have hpos : 0 < 2 ^ i := by positivity
  have hk : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by rw [← pow_add]; congr 1; omega
  have e : (F + c * 2 ^ k) / 2 ^ i = F / 2 ^ i + c * 2 ^ (k - i) := by
    rw [hk, show c * (2 ^ i * 2 ^ (k - i)) = 2 ^ i * (c * 2 ^ (k - i)) by ring,
      Nat.add_mul_div_left _ _ hpos]
  rw [e]
  have h2 : 2 ∣ 2 ^ (k - i) := dvd_pow_self 2 (by omega)
  obtain ⟨t, ht⟩ := h2
  rw [ht, show c * (2 * t) = 2 * (c * t) by ring, Nat.add_mul_mod_self_left]

/-! ## Row data -/

def PackFactsA (B : Nat) : Prop :=
  3 ≤ B ∧ B ≤ 87 ∧
  (moveSites (relocPairs B)).Nodup ∧
  restLetters B = (List.range (B - 1)).map (physicalLayout B).S ∧
  (restLetters B).Nodup ∧ (aReg B).Nodup ∧
  bSite B ∉ StairCodec.reg (physicalLayout B).S B ∧ bSite B ∉ StairCodec.reg (physicalLayout B).D B ∧
  bSite B ∉ aReg B ∧ bSite B ∉ cleanList B ∧
  bSite B ∉ moveSites (relocPairs B) ∧
  (physicalLayout B).D (B - 1) ≠ bSite B ∧
  (physicalLayout B).D (B - 2) ∉ moveSites (relocPairs B) ∧
  (physicalLayout B).S (B - 1) ∉ moveSites (relocPairs B)

def PackFactsB (B : Nat) : Prop :=
  (∀ q ∈ aReg B, q ∉ restLetters B ∧ q ∉ moveSites (relocPairs B)) ∧
  (∀ q ∈ cleanList B, q ∉ moveSites (relocPairs B)) ∧
  (∀ r ∈ futurePayload B, r ∉ restLetters B → r ∉ aReg B →
    r ∉ moveSites (relocPairs B) ∧ (r = bSite B ∨
      ((r ∉ StairCodec.reg (physicalLayout B).S B ∧ r ∉ StairCodec.reg (physicalLayout B).D B ∧
        r ∉ cleanList B) ∨ r ∈ cleanList B)))

def PackFacts (B : Nat) : Prop := PackFactsA B ∧ PackFactsB B

theorem declared_eq (B : Nat) (q : Wire) :
    q ∈ StairCodec.declaredSites (physicalLayout B) B ↔
      q ∈ StairCodec.reg (physicalLayout B).S B ∨ q ∈ StairCodec.reg (physicalLayout B).D B ∨
        q ∈ aReg B ∨ q ∈ cleanList B := by
  simp only [StairCodec.declaredSites, StairCodec.workSites, aReg, cleanList, List.mem_append,
    List.append_assoc]

/-! K6 (replay budget): the row facts as one Boolean pass per row (bit masks for the
memberships, `nodupMask` for the `Nodup`s), sound for every `B`; only the Boolean is decided. -/

/-- Boolean form of `PackFactsA`. -/
def k6PA (B : Nat) : Bool :=
  Nat.ble 3 B && Nat.ble B 87 && StairLoan.nodupMask (moveSites (relocPairs B)) 0 &&
  decide (restLetters B = (List.range (B - 1)).map (physicalLayout B).S) &&
  StairLoan.nodupMask (restLetters B) 0 && StairLoan.nodupMask (aReg B) 0 &&
  !(StairLoan.maskOf (StairCodec.reg (physicalLayout B).S B)).testBit (bSite B) &&
  !(StairLoan.maskOf (StairCodec.reg (physicalLayout B).D B)).testBit (bSite B) &&
  !(StairLoan.maskOf (aReg B)).testBit (bSite B) &&
  !(StairLoan.maskOf (cleanList B)).testBit (bSite B) &&
  !(StairLoan.maskOf (moveSites (relocPairs B))).testBit (bSite B) &&
  !decide ((physicalLayout B).D (B - 1) = bSite B) &&
  !(StairLoan.maskOf (moveSites (relocPairs B))).testBit ((physicalLayout B).D (B - 2)) &&
  !(StairLoan.maskOf (moveSites (relocPairs B))).testBit ((physicalLayout B).S (B - 1))

theorem k6PA_sound (B : Nat) (h : k6PA B = true) : PackFactsA B := by
  simp only [k6PA, Bool.and_eq_true, Bool.not_eq_true', StairLoan.testBit_maskOf, Nat.ble_eq,
    decide_eq_true_eq, decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩ := h
  exact ⟨h1, h2, (StairLoan.nodupMask_sound _ 0 h3).1, h4, (StairLoan.nodupMask_sound _ 0 h5).1,
    (StairLoan.nodupMask_sound _ 0 h6).1, h7, h8, h9, h10, h11, h12, h13, h14⟩

/-- Boolean form of `PackFactsB`. -/
def k6PB (B : Nat) : Bool :=
  (aReg B).all (fun q => !(StairLoan.maskOf (restLetters B)).testBit q &&
    !(StairLoan.maskOf (moveSites (relocPairs B))).testBit q) &&
  (cleanList B).all (fun q => !(StairLoan.maskOf (moveSites (relocPairs B))).testBit q) &&
  (futurePayload B).all (fun r => (StairLoan.maskOf (restLetters B)).testBit r ||
    (StairLoan.maskOf (aReg B)).testBit r ||
    (!(StairLoan.maskOf (moveSites (relocPairs B))).testBit r && (Nat.beq r (bSite B) ||
      ((!(StairLoan.maskOf (StairCodec.reg (physicalLayout B).S B)).testBit r &&
        !(StairLoan.maskOf (StairCodec.reg (physicalLayout B).D B)).testBit r &&
        !(StairLoan.maskOf (cleanList B)).testBit r) ||
       (StairLoan.maskOf (cleanList B)).testBit r))))

theorem k6PB_sound (B : Nat) (h : k6PB B = true) : PackFactsB B := by
  simp only [k6PB, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true,
    StairLoan.testBit_maskOf, decide_eq_true_eq, decide_eq_false_iff_not, Nat.beq_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨h1, h2, fun r hr hR hA => ?_⟩
  rcases h3 r hr with (hR' | hA') | ⟨hM, hb⟩
  · exact absurd hR' hR
  · exact absurd hA' hA
  · exact ⟨hM, hb.imp id (fun h => h.imp (fun h => ⟨h.1.1, h.1.2, h.2⟩) id)⟩

theorem packFactsA : ∀ B ∈ budgets, PackFactsA B := by
  intro B hB
  simp only [budgets, List.mem_cons, List.not_mem_nil, or_false] at hB
  rcases hB with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact k6PA_sound _ (by decide +kernel)

theorem packFactsB : ∀ B ∈ budgets, PackFactsB B := by
  intro B hB
  simp only [budgets, List.mem_cons, List.not_mem_nil, or_false] at hB
  rcases hB with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact k6PB_sound _ (by decide +kernel)

theorem packFacts (B : Nat) (hB : B ∈ budgets) : PackFacts B :=
  ⟨packFactsA B hB, packFactsB B hB⟩

/-! ## Codec input depends only on the declared sites -/

theorem codecInput_congr (L : StairCodec.Layout) (B u v : Nat) (σ : Bool) (a b : BasisState)
    (h : ∀ q ∈ StairCodec.declaredSites L B, a q = b q)
    (ha : StairCodec.CodecInput L B u v σ a) : StairCodec.CodecInput L B u v σ b := by
  obtain ⟨hS, hD, hW⟩ := ha
  refine ⟨?_, ?_, ?_⟩
  · rw [← hS]
    exact ((regValue_eq_iff _ _ _).mpr (fun w hw => (h w (by
      simp only [StairCodec.declaredSites, List.mem_append]; exact Or.inl (Or.inl hw))).symm))
  · rw [← hD]
    exact ((regValue_eq_iff _ _ _).mpr (fun w hw => (h w (by
      simp only [StairCodec.declaredSites, List.mem_append]; exact Or.inl (Or.inr hw))).symm))
  · intro q hq
    rw [← h q (by simp only [StairCodec.declaredSites, List.mem_append]; exact Or.inr hq)]
    exact hW q hq

theorem registerBasis_mem (bits : List Wire) (X : Nat) (q : Wire)
    (hq : q ∈ bits) : ∃ i, ∃ hi : i < bits.length, bits[i] = q ∧
      StairCodec.registerBasis bits X q = X.testBit i := by
  have hi : bits.idxOf q < bits.length := List.idxOf_lt_length_iff.mpr hq
  have hg : bits[bits.idxOf q] = q := by
    simp
  refine ⟨bits.idxOf q, hi, hg, ?_⟩
  unfold StairCodec.registerBasis
  rw [if_pos hi]


end ECDSAAdd.Entrant.StairField2V3Pack

end
end Merge_StairField2V3Pack_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairField2V3End_at_StairSideA` -/
section Merge_StairField2V3End_at_StairSideA

/-!
# LT21: the end of a v3 forward segment

At a row start `e = startFor B` (the end of the previous segment) the moved
walk holds the RAW rails `ρ = realRails x p e` on the full words
`S ++ [base 512]` / `D ++ [bSite B]` with the raw letter on
`letterSite (e - 1)`.  `orient e` (LT14's repaired `orientFull`) then yields
LT1's `CodecInput` of the walk at `e` with the sign extension on `bSite B`
(`codecInput_after_orient`), which is exactly the precondition of
`StairField2V3Pack.stored_after_pack`.
-/

section

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

namespace ECDSAAdd.Entrant.StairField2V3End

open ECDSAAdd Arithmetic RecordedQuantum Challenge
open MappedCompressed
open StairPhysicalLayout StairField2V3Seg StairField2V3Codec StairField2V3Unpack StairField2V3Pack


def EndFacts (B : Nat) : Prop :=
  3 ≤ B ∧ B ≤ 87 ∧
  (letterSite (startFor B - 1) :: (fullS B ++ fullD B)).Nodup ∧
  bSite B ∉ StairCodec.reg (physicalLayout B).S B ∧ bSite B ∉ StairCodec.reg (physicalLayout B).D B ∧
  base 512 ≠ bSite B ∧
  (∀ q ∈ aReg B ++ cleanList B, q ∉ fullS B ∧ q ∉ fullD B ∧ q ≠ letterSite (startFor B - 1))

/-- K6 (replay budget): Boolean form of `EndFacts` (bit masks, `nodupMask`), sound for every `B`. -/
def k6EB (B : Nat) : Bool :=
  Nat.ble 3 B && Nat.ble B 87 &&
  StairLoan.nodupMask (letterSite (startFor B - 1) :: (fullS B ++ fullD B)) 0 &&
  !(StairLoan.maskOf (StairCodec.reg (physicalLayout B).S B)).testBit (bSite B) &&
  !(StairLoan.maskOf (StairCodec.reg (physicalLayout B).D B)).testBit (bSite B) &&
  !decide (base 512 = bSite B) &&
  (aReg B ++ cleanList B).all (fun q => !(StairLoan.maskOf (fullS B)).testBit q &&
    (!(StairLoan.maskOf (fullD B)).testBit q && !decide (q = letterSite (startFor B - 1))))

theorem k6EB_sound (B : Nat) (h : k6EB B = true) : EndFacts B := by
  simp only [k6EB, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, StairLoan.testBit_maskOf,
    Nat.ble_eq, decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  exact ⟨h1, h2, (StairLoan.nodupMask_sound _ 0 h3).1, h4, h5, h6, h7⟩

theorem endFacts : ∀ B ∈ budgets, EndFacts B := by
  intro B hB
  simp only [budgets, List.mem_cons, List.not_mem_nil, or_false] at hB
  rcases hB with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact k6EB_sound _ (by decide +kernel)

theorem orient_eq (B : Nat) (h87 : B ≤ 87) :
    StairV3Primitives.orient (startFor B) =
      StairField2V3Boundary.orientFull (letterSite (startFor B - 1)) (physicalLayout B) B
        (base 512) (bSite B) := by
  have e : 512 - startFor B = B := by unfold startFor; omega
  unfold StairV3Primitives.orient
  rw [e]
  rfl

theorem workSites_eq (B : Nat) (q : Wire) :
    q ∈ StairCodec.workSites (physicalLayout B) B ↔ q ∈ aReg B ++ cleanList B := by
  simp only [StairCodec.workSites, aReg, cleanList, List.mem_append, List.append_assoc]

/-- **Orientation at a row start gives `CodecInput` with the sign extension.** -/
theorem codecInput_after_orient (B : Nat) (hB : B ∈ budgets) (x : Nat)
    (hx0 : 0 < x) (hx : x < ECDSAAdd.p) (y : State)
    (hl : y.basis (letterSite (startFor B - 1)) =
      (StairBridgeDomain.realRails x ECDSAAdd.p (startFor B)).g)
    (ha : signedRegValue (fullS B) y.basis =
      (StairBridgeDomain.realRails x ECDSAAdd.p (startFor B)).a)
    (hb : signedRegValue (fullD B) y.basis =
      (StairBridgeDomain.realRails x ECDSAAdd.p (startFor B)).b)
    (hwork : ∀ q ∈ StairCodec.workSites (physicalLayout B) B, y.basis q = false)
    (m : List Bool) :
    (run (StairV3Primitives.orient (startFor B)) m y).phase = y.phase ∧
    StairCodec.CodecInput (physicalLayout B) B
      (StairBridgeDomain.realNatState x ECDSAAdd.p (startFor B)).u
      (StairBridgeDomain.realNatState x ECDSAAdd.p (startFor B)).v
      (StairBridgeDomain.realSign x ECDSAAdd.p (startFor B))
      (run (StairV3Primitives.orient (startFor B)) m y).basis ∧
    (run (StairV3Primitives.orient (startFor B)) m y).basis (bSite B) =
      (run (StairV3Primitives.orient (startFor B)) m y).basis ((physicalLayout B).D (B - 1)) ∧
    (run (StairV3Primitives.orient (startFor B)) m y).basis (base 512) = false ∧
    ∀ q, q ∉ fullS B → q ∉ fullD B →
      (run (StairV3Primitives.orient (startFor B)) m y).basis q = y.basis q := by
  obtain ⟨h3, h87, hnd, hbS, hbD, h512b, hws⟩ := endFacts B hB
  obtain ⟨hp0, hodd, _⟩ := p_facts
  have hdom := domain_row B hB x hx0 hx
  have hrho := StairBridgeDomain.orient_realRails x ECDSAAdd.p (startFor B) hp0 hodd
  have sb := StairField2V3Boundary.segmentEnd_boundary (physicalLayout B) B
    (letterSite (startFor B - 1)) (base 512) (bSite B) _ _ _ hdom _ hrho hnd y m hl ha hb
  rw [orient_eq B h87]
  set A := StairField2V3Boundary.orientFull (letterSite (startFor B - 1)) (physicalLayout B) B
    (base 512) (bSite B)
  set E := StairBridgeSign.signExtend ((physicalLayout B).D (B - 1)) (bSite B)
  obtain ⟨oph, oS, oD, o512, obS, oframe⟩ := sb
  have split : run (A ++ E) m y = run E (m.drop (measurementCount A)) (run A m y) := by
    rw [run_append, run_take]
  rw [split] at oph oS oD o512 obS oframe
  set mid := run A m y
  obtain ⟨eph, ebS, eout⟩ := StairBridgeSign.signExtend_run ((physicalLayout B).D (B - 1)) (bSite B) mid
    (m.drop (measurementCount A))
  have back : ∀ q, q ≠ bSite B → mid.basis q = (run E (m.drop (measurementCount A)) mid).basis q :=
    fun q hq => (eout q hq).symm
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [← eph]; exact oph
  · rw [← oS]
    exact (regValue_eq_iff _ _ _).mpr (fun w hw => back w (fun e => hbS (e ▸ hw)))
  · rw [← oD]
    exact (regValue_eq_iff _ _ _).mpr (fun w hw => back w (fun e => hbD (e ▸ hw)))
  · intro q hq
    have hq' := (hws q ((workSites_eq B q).mp hq))
    have hqS : q ∉ StairCodec.reg (physicalLayout B).S B := fun h => hq'.1 (by
      simp only [fullS, List.mem_append]; exact Or.inl h)
    have hqD : q ∉ StairCodec.reg (physicalLayout B).D B := fun h => hq'.2.1 (by
      simp only [fullD, List.mem_append]; exact Or.inl h)
    have hq512 : q ≠ base 512 := fun h => hq'.1 (by
      simp only [fullS, List.mem_append, List.mem_singleton]; exact Or.inr h)
    have hqb : q ≠ bSite B := fun h => hq'.2.1 (by
      simp only [fullD, List.mem_append, List.mem_singleton]; exact Or.inr h)
    rw [back q hqb, oframe q hqS hqD hq512 hqb]
    exact hwork q hq
  · have key : (mid.basis (bSite B) ^^ mid.basis ((physicalLayout B).D (B - 1))) = false :=
      ebS.symm.trans obS
    revert key
    generalize mid.basis (bSite B) = a
    generalize mid.basis ((physicalLayout B).D (B - 1)) = b
    intro key
    cases a <;> cases b <;> simp at key ⊢
  · rw [back _ h512b]; exact o512
  · intro q hqS hqD
    have hqS' : q ∉ StairCodec.reg (physicalLayout B).S B := fun h => hqS (by
      simp only [fullS, List.mem_append]; exact Or.inl h)
    have hqD' : q ∉ StairCodec.reg (physicalLayout B).D B := fun h => hqD (by
      simp only [fullD, List.mem_append]; exact Or.inl h)
    have hq512 : q ≠ base 512 := fun h => hqS (by
      simp only [fullS, List.mem_append, List.mem_singleton]; exact Or.inr h)
    have hqb : q ≠ bSite B := fun h => hqD (by
      simp only [fullD, List.mem_append, List.mem_singleton]; exact Or.inr h)
    rw [back q hqb, oframe q hqS' hqD' hq512 hqb]

end ECDSAAdd.Entrant.StairField2V3End

end
end Merge_StairField2V3End_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairField2V3Walk_at_StairSideA` -/
section Merge_StairField2V3Walk_at_StairSideA

/-!
# LT21: the moved walk of a v3 forward segment

* `walk_stage`: from LT30's `Decoded` checkpoint, the first moved tick and the
  moved middle reach — on the middle's wires — a VIRTUAL state carrying the
  record's `Rolling1588.Integer.Stage (midSegmentMap B) … (startFor B + 1 + n)`
  (LT30 `middle_virtual_provider` + LT14 `movedForward_run_eq_regular` + the
  record's `regularForward_spec`).
* `stage_end_values`: at a row end `e = startFor B'` such a stage puts the RAW
  rails `realRails x p e` on `fullS B'` / `fullD B'` and the raw letter on
  `letterSite (e - 1)` — exactly the premises of
  `StairField2V3End.codecInput_after_orient`.
-/

section

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

namespace ECDSAAdd.Entrant.StairField2V3Walk

open ECDSAAdd Arithmetic RecordedQuantum Challenge
open MappedCompressed
open StairPhysicalLayout StairField2V3End

theorem p_hyp (x : Nat) (hx0 : 0 < x) (hx : x < ECDSAAdd.p) : StairFirstTickV3.RealHyp x ECDSAAdd.p := by
  obtain ⟨hp0, hodd, hp⟩ := StairField2V3Unpack.p_facts
  exact ⟨hp0, hx0, hodd, hp, by norm_num [ECDSAAdd.p], hx, StairField2V3Unpack.coprime_of_lt x hx0 hx⟩



/-! ## Values at the row end -/

theorem signedRegValue_congr (r : List Wire) (a b : BasisState) (h : ∀ q ∈ r, a q = b q) :
    signedRegValue r a = signedRegValue r b := by
  unfold signedRegValue
  rw [(regValue_eq_iff r a b).mpr h]


/-- Per-row wire facts at the row end `e = startFor B'` for the middle map of row `B`. -/
def EndWireFacts (B B' : Nat) : Prop :=
  (W.compactSkywalkSignPoolA (StairPhysicalPrimitives.midSegmentMap B) (startFor B')).retained =
      fullS B' ∧
  (W.compactSkywalkSignPoolB (StairPhysicalPrimitives.midSegmentMap B) (startFor B')).retained =
      fullD B' ∧
  StairPhysicalPrimitives.midSegmentMap B (skywalkPoolPreviousId (startFor B')) =
      letterSite (startFor B' - 1) ∧
  (∀ q ∈ fullS B' ++ fullD B' ++ [letterSite (startFor B' - 1)],
    q ∈ (W.compactSkywalkTickLayout (StairPhysicalPrimitives.midSegmentMap B) (startFor B')).wires)

/-- K4C (replay budget): list inclusion from one bit mask of the containing list. -/
theorem k4w_sub (l L : List Wire) (h : l.all (fun q => (StairLoan.maskOf L).testBit q) = true) :
    ∀ q ∈ l, q ∈ L := by
  intro q hq
  have t := List.all_eq_true.mp h q hq
  rw [StairLoan.testBit_maskOf] at t
  exact of_decide_eq_true t

theorem endWireFacts : ∀ pr ∈ rowPairs, EndWireFacts pr.1 pr.2 := by
  intro pr hpr
  simp only [rowPairs, List.mem_cons, List.not_mem_nil, or_false] at hpr
  -- K4C (replay budget): the layout membership on the layout's bit mask (one pass).
  rcases hpr with rfl | rfl | rfl | rfl | rfl
  all_goals
    unfold EndWireFacts
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel,
      k4w_sub _ _ (by decide +kernel)⟩

theorem pair_mem (B B' : Nat) (h : (B, B') ∈ rowPairs) : B ∈ budgets ∧ B' ∈ budgets ∧
    startFor B' < 512 := by
  simp only [rowPairs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- **The record stage at a row end gives the raw rails and letter.** -/
theorem stage_end_values (B B' : Nat) (hpair : (B, B') ∈ rowPairs) (x : Nat) (z : State)
    (hz : Rolling1588.Integer.Stage (StairPhysicalPrimitives.midSegmentMap B) true x ECDSAAdd.p
      (startFor B') z.basis) :
    z.basis (letterSite (startFor B' - 1)) = (StairBridgeDomain.realRails x ECDSAAdd.p (startFor B')).g ∧
    signedRegValue (fullS B') z.basis = (StairBridgeDomain.realRails x ECDSAAdd.p (startFor B')).a ∧
    signedRegValue (fullD B') z.basis = (StairBridgeDomain.realRails x ECDSAAdd.p (startFor B')).b := by
  obtain ⟨hB, hB', he⟩ := pair_mem B B' hpair
  obtain ⟨hA, hBw, hprev, hlay⟩ := endWireFacts (B, B') hpair
  have hnod := StairPhysicalPrimitives.midSegmentMap_pool_nodup B hB
  obtain ⟨raw, cs, hbits⟩ := hz
  have F := (W.compactSkywalkStage_fields_iff (StairPhysicalPrimitives.midSegmentMap B)
    (SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int)) (startFor B') (by omega) hnod
    raw.basis).mp cs
  obtain ⟨fa, fb, fg, _⟩ := F
  have dis := Rolling1588.Integer.prefix_disjoint_layout (StairPhysicalPrimitives.midSegmentMap B) true
    hnod (startFor B') (startFor B') le_rfl he
  have same : ∀ q ∈ fullS B' ++ fullD B' ++ [letterSite (startFor B' - 1)],
      z.basis q = raw.basis q := by
    intro q hq
    rw [hbits]
    exact run_preserves_outside _ _ _ q (fun h => Finset.disjoint_left.mp dis h
      (List.mem_toFinset.mpr (hlay q hq)))
  refine ⟨?_, ?_, ?_⟩
  · rw [same _ (by simp), ← hprev]
    exact fg
  · rw [signedRegValue_congr _ _ _ (fun q hq => same q (by simp [hq])), ← hA]
    exact fa
  · rw [signedRegValue_congr _ _ _ (fun q hq => same q (by simp [hq])), ← hBw]
    exact fb

end ECDSAAdd.Entrant.StairField2V3Walk

end
end Merge_StairField2V3Walk_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairField2V3Decode_at_StairSideA` -/
section Merge_StairField2V3Decode_at_StairSideA

/-!
# LT21: the decoded checkpoint after `unpack B`

On a tail state holding the stored checkpoint `cmpBits B x` on the row's
future payload, clean on the row's scratch, and clean on the shadow labels
(`≥ base 4000`, never touched by any v3 primitive), the full `unpack B`
(unrelocation, codec unpack, sign copy) produces LT30's `Decoded` checkpoint
(`decoded_after_unpack`).  The zero sites are collected in `ZList B`.
-/

section

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

namespace ECDSAAdd.Entrant.StairField2V3Decode

open ECDSAAdd Arithmetic RecordedQuantum Challenge
open MappedCompressed
open StairPhysicalLayout StairField2V3Seg StairField2V3Codec StairField2V3Unpack StairField2V3Pack





def pw (B : Nat) : Nat := W.compactSkywalkTickPreWidth (startFor B)

def ZFacts (B : Nat) : Prop :=
  bSite B ∉ moveSites (unrelocPairs B) ∧
  bSite B ∉ StairCodec.reg (physicalLayout B).S B ∧ bSite B ∉ StairCodec.reg (physicalLayout B).D B ∧
  bSite B ∉ aReg B ∧ bSite B ∉ cleanList B ∧
  ((bSite B ∈ rowSites B ∧ bSite B ∉ futurePayload B) ∨
    (bSite B ∈ futurePayload B ∧ bSite B ∉ restLetters B ∧ bSite B ∉ aReg B)) ∧
  base 512 ∈ ZList B ∧ zeroWire ∈ ZList B ∧
  (∀ q ∈ unpackSites B, q < base 4000)

def ZFactsA (B : Nat) : Prop :=
  ∀ j ∈ List.range' (startFor B + pw B) (770 - (startFor B + pw B)),
    base 4000 ≤ segmentMap B j ∨ segmentMap B j ∈ ZList B

def ZFactsB (B : Nat) : Prop :=
  ∀ j ∈ List.range' (770 + pw B) (1028 - (770 + pw B)),
    base 4000 ≤ segmentMap B j ∨ segmentMap B j ∈ ZList B

def ZFactsS (B : Nat) : Prop :=
  ∀ j ∈ List.range' (startFor B) (512 - startFor B),
    base 4000 ≤ segmentMap B (1028 + j) ∨ segmentMap B (1028 + j) ∈ ZList B

def ZFactsC (B : Nat) : Prop :=
  ∀ j ∈ List.range' 1540 257, base 4000 ≤ segmentMap B j ∨ segmentMap B j ∈ ZList B

/-! ## LT49 (replay budget): `ZList B` as a bit-mask literal

`ZList B` is a quadratic filter (`futurePayload` / `unpackSites` membership per site); the
kernel re-evaluated it for every fact.  Its bit mask is checked once per budget
(`zlMask_eq`) and membership becomes a `Nat.testBit` on a literal (`mem_zl`). -/







theorem zFacts : ∀ B ∈ budgets, ZFacts B := by
  intro B hB
  simp only [budgets, List.mem_cons, List.not_mem_nil, or_false] at hB
  rcases hB with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals unfold ZFacts; simp only [mem_zl]; decide +kernel

/-! ## K4C (replay budget): the `ZFacts*` range checks on their non-trivial parts only

Above label `513` (below `770`), between `858` and `1027`, and from `1627` on, `segMap` is the
shadow branch `base (4000 + q)`, so `base 4000 ≤ segmentMap B j` holds symbolically
(`k4d_hi`); the kernel only checks the remaining ids. -/

theorem k4d_hi (l e j : Nat) (hl : l ≤ 513) (he : e ≤ 599)
    (h : (514 ≤ j ∧ j < 770) ∨ (858 ≤ j ∧ j < 1028) ∨ 1627 ≤ j) :
    base 4000 ≤ segMap l e j := by
  unfold segMap
  split_ifs
  all_goals first
    | (exfalso; omega)
    | exact Nat.add_le_add_right (Nat.le_add_right 4000 j) 16

theorem k4d_bounds : ∀ B ∈ budgets, startFor B ≤ 513 ∧ endFor B ≤ 599 := by
  intro B hB
  simp only [budgets, List.mem_cons, List.not_mem_nil, or_false] at hB
  rcases hB with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem k4d_hiB (B : Nat) (hB : B ∈ budgets) (j : Nat)
    (h : (514 ≤ j ∧ j < 770) ∨ (858 ≤ j ∧ j < 1028) ∨ 1627 ≤ j) :
    base 4000 ≤ segmentMap B j :=
  k4d_hi _ _ j (k4d_bounds B hB).1 (k4d_bounds B hB).2 h

theorem k4dA : ∀ B ∈ budgets,
    ∀ j ∈ List.range' (startFor B + pw B) (514 - (startFor B + pw B)),
      base 4000 ≤ segmentMap B j ∨ (zlMask B).testBit (segmentMap B j) = true := by
  intro B hB
  simp only [budgets, List.mem_cons, List.not_mem_nil, or_false] at hB
  rcases hB with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

theorem k4dB : ∀ B ∈ budgets,
    ∀ j ∈ List.range' (770 + pw B) (858 - (770 + pw B)),
      base 4000 ≤ segmentMap B j ∨ (zlMask B).testBit (segmentMap B j) = true := by
  intro B hB
  simp only [budgets, List.mem_cons, List.not_mem_nil, or_false] at hB
  rcases hB with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

theorem k4dC : ∀ B ∈ budgets,
    ∀ j ∈ List.range' 1540 87,
      base 4000 ≤ segmentMap B j ∨ (zlMask B).testBit (segmentMap B j) = true := by
  intro B hB
  simp only [budgets, List.mem_cons, List.not_mem_nil, or_false] at hB
  rcases hB with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

theorem zFactsA : ∀ B ∈ budgets, ZFactsA B := by
  intro B hB
  unfold ZFactsA
  intro j hj
  rw [List.mem_range'_1] at hj
  by_cases h : 514 ≤ j
  · exact Or.inl (k4d_hiB B hB j (Or.inl ⟨h, by omega⟩))
  · rw [mem_zl]
    exact k4dA B hB j (List.mem_range'_1.mpr ⟨hj.1, by omega⟩)

theorem zFactsB : ∀ B ∈ budgets, ZFactsB B := by
  intro B hB
  unfold ZFactsB
  intro j hj
  rw [List.mem_range'_1] at hj
  by_cases h : 858 ≤ j
  · exact Or.inl (k4d_hiB B hB j (Or.inr (Or.inl ⟨h, by omega⟩)))
  · rw [mem_zl]
    exact k4dB B hB j (List.mem_range'_1.mpr ⟨hj.1, by omega⟩)

theorem zFactsS : ∀ B ∈ budgets, ZFactsS B := by
  intro B hB
  simp only [budgets, List.mem_cons, List.not_mem_nil, or_false] at hB
  rcases hB with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals unfold ZFactsS; simp only [mem_zl]; decide +kernel

theorem zFactsC : ∀ B ∈ budgets, ZFactsC B := by
  intro B hB
  unfold ZFactsC
  intro j hj
  rw [List.mem_range'_1] at hj
  by_cases h : 1627 ≤ j
  · exact Or.inl (k4d_hiB B hB j (Or.inr (Or.inr h)))
  · rw [mem_zl]
    exact k4dC B hB j (List.mem_range'_1.mpr ⟨hj.1, by omega⟩)

/-! ## The decoded checkpoint -/

theorem unpack_split (B : Nat) : StairPhysicalPrimitives.unpack B =
    (unrelocate B ++ StairCodec.unpack (physicalLayout B) B) ++
      StairBridgeSign.signExtend ((physicalLayout B).D (B - 1)) (bSite B) := rfl



end ECDSAAdd.Entrant.StairField2V3Decode

end
end Merge_StairField2V3Decode_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairField2V3SegFacts_at_StairSideA` -/
section Merge_StairField2V3SegFacts_at_StairSideA

/-!
# LT21: per-row-pair site facts for the forward-segment spec

All facts are finite list checks (`decide +kernel`) for the five row pairs
`(87,62) (62,47) (47,32) (32,22) (22,12)`.
-/

section

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 2000000

namespace ECDSAAdd.Entrant.StairField2V3SegFacts

open ECDSAAdd Arithmetic RecordedQuantum Challenge
open MappedCompressed
open StairPhysicalLayout StairField2V3Seg StairField2V3Codec StairField2V3Unpack StairField2V3Pack
open StairField2V3End StairField2V3Decode StairField2V3Walk

def kk (B' : Nat) : Nat := startFor B' / 5 - 1
def segPk (B B' : Nat) : List Nat := List.range' (startFor B / 5) (kk B' - startFor B / 5)
def holes (k : Nat) : List Wire :=
  [StairField2V3Packet.packetSite k 5, StairField2V3Packet.packetSite k 9]
def carryZ (B : Nat) : List Wire := wireBlock (wmB B) 1540 257
def relZ (B B' : Nat) : List Wire :=
  (W.compactSkywalkSignPoolA (wmB B) (startFor B')).released ++
    (W.compactSkywalkSignPoolB (wmB B) (startFor B')).released
def ZEnd (B B' : Nat) : List Wire :=
  (rowSites B').filter (fun q => decide (q ∉ futurePayload B) && decide (q ∉ unpackSites B))
def orientSites (B' : Nat) : List Wire := letterSite (startFor B' - 1) :: (fullS B' ++ fullD B')



def pwE (B' : Nat) : Nat := W.compactSkywalkTickPreWidth (startFor B')

/-- Representations of the needed sites as images of the middle map (non-virtual ids). -/
def FactsRep (B B' : Nat) : Prop :=
  fullS B' = wireBlock (wmB B) (startFor B') (pwE B') ∧
  fullD B' = wireBlock (wmB B) 770 (pwE B') ∧
  letterSite (startFor B' - 1) = wmB B (startFor B' - 1) ∧
  relZ B B' = wireBlock (wmB B) (startFor B' + pwE B') (258 - pwE B') ++
    wireBlock (wmB B) (770 + pwE B') (258 - pwE B') ∧
  startFor B' + pwE B' ≤ 770 ∧ pwE B' ≤ 258 ∧ startFor B + 1 ≤ startFor B' ∧ startFor B' ≤ 500 ∧
  kk B' * 5 + 5 = startFor B' ∧ startFor B / 5 * 5 = startFor B ∧
  (∀ k ∈ kk B' :: segPk B B', pk k = (List.finRange 10).map (History5.historyMap (wmB B) (5 * k)))


def FactsWork (B B' : Nat) : Prop :=
  ∀ q ∈ StairCodec.workSites (physicalLayout B') B',
    (q ∉ walkSites B ∧ (q ∈ ZList B ∨ q ∈ ZEnd B B')) ∨ q ∈ carryZ B ∨ q ∈ relZ B B'

def FactsRest (B B' : Nat) : Prop :=
  ∀ r ∈ futurePayload B', r ∉ restLetters B' → r ∉ aReg B' → r ≠ bSite B' → r ∉ cleanList B' →
    (r ∉ walkSites B ∧ r ∉ orientSites B' ∧ r ∉ pk (kk B') ∧ (r ∈ ZList B ∨ r ∈ ZEnd B B')) ∨
    ((r ∈ carryZ B ∨ r ∈ relZ B B') ∧ r ∉ orientSites B' ∧ r ∉ pk (kk B'))

def FactsFrame (B B' : Nat) : Prop :=
  (∀ q ∈ unpackSites B ++ orientSites B' ++ pk (kk B') ++ packSites B',
    q ∈ futurePayload B ∨ q ∈ scratchT B B') ∧
  letterSite (startFor B - 1) ∉ walkSites B

def FactsScratch (B B' : Nat) : Prop :=
  ∀ r ∈ scratchT B B',
    r ∈ packOut B' ∨
    (r ∈ holes (kk B') ∧ r ∉ packSites B') ∨
    (r ∈ (segPk B B').flatMap holes ∧ r ∉ orientSites B' ∧ r ∉ pk (kk B') ∧ r ∉ packSites B') ∨
    ((r ∈ carryZ B ∨ r ∈ relZ B B') ∧ r ∉ orientSites B' ∧ r ∉ pk (kk B') ∧ r ∉ packSites B') ∨
    (r = base 512 ∧ r ∉ pk (kk B') ∧ r ∉ packSites B') ∨
    (r = zeroWire ∧ r ∉ orientSites B' ∧ r ∉ pk (kk B') ∧ r ∉ packSites B') ∨
    (r ∉ walkSites B ∧ r ∉ orientSites B' ∧ r ∉ pk (kk B') ∧ r ∉ packSites B' ∧
      (r ∈ ZList B ∨ r ∈ ZEnd B B'))



def FactsProg (B B' : Nat) : Prop :=
  ∀ k ∈ segPk B B', Rolling1588.encodeGroup (wmB B) true k =
    renameProgram (OB5.sig 511) (Rolling1588.encodeGroup base true k)

def FactsLow (B B' : Nat) : Prop :=
  ∀ q ∈ StairPhysicalPrimitives.rowSitesL B ++ unpackSites B ++ orientSites B' ++ pk (kk B') ++
    packSites B', q < base 4000

/-! ## LT49 (replay budget): the walk label sets as bit-mask literals

`walkSites B` (≈ 5,800 labels: the moved walk's tick layouts) was re-evaluated by the
kernel in every fact (`FactsWork`, `FactsRest`, `FactsScratch`, `FactsFrame`; ≈ 13 s per
evaluation, ≈ 260 s in total).  Its bit mask is now checked once per budget
(`walkMask_eq`) and membership is a `Nat.testBit` on a literal (`mem_walk`); the same for
`futurePayload` (`mem_fp`), and `scratchT` / `ZEnd` are rewritten to their filter
characterisation (`forall_scratchT`, `mem_scratchT`) or literal masks (`mem_ze`,
`StairField2V3Decode.mem_zl`) before `decide`
(`ZEnd 87 62` alone took ≈ 11 s per evaluation). -/

/-- `StairLoan.maskOf (walkSites B)`, as literals for the five row budgets. -/
def walkMask (B : Nat) : Nat :=
  if B = 87 then
    0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034a5294a5294a5294a5294a5294a5294a5294a5294bffffff000000000000007100000000000000000000000000000000000000000000000000000000000000005294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a52808000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000077ffffffffffffffffffffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  else if B = 62 then
    0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014a5294a5294a529000000000000000000000000000000000fffe00000000000000000000000000000000000000000000000000000000000000000000000000005294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a52800000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000037ffffffffffffffc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  else if B = 47 then
    0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fffc0000000000000000000000000000000000000000000000000000000000000000000000000004a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a52800000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000037ffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  else if B = 32 then
    0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000094a5294a5294a5294a5294a5294a5294a5294a52800000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000037fffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  else if B = 22 then
    0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025294a5294a5294a5294a5294a52800000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000037ffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  else StairLoan.maskOf (walkSites B)

theorem walkMask_eq (B : Nat) : StairLoan.maskOf (walkSites B) = walkMask B := by
  unfold walkMask
  split_ifs with h87 h62 h47 h32 h22
  · subst h87; decide +kernel
  · subst h62; decide +kernel
  · subst h47; decide +kernel
  · subst h32; decide +kernel
  · subst h22; decide +kernel
  · rfl

theorem mem_walk (B q : Nat) : q ∈ walkSites B ↔ (walkMask B).testBit q = true := by
  rw [← walkMask_eq, StairLoan.testBit_maskOf, decide_eq_true_iff]








/-- `StairLoan.maskOf (ZEnd B B')`, as literals for the five row pairs. -/
def zeMask (B B' : Nat) : Nat :=
  if B = 87 ∧ B' = 62 then
    0x25294a400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  else if B = 62 ∧ B' = 47 then
    0x129480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  else if B = 47 ∧ B' = 32 then
    0x2000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  else if B = 32 ∧ B' = 22 then
    0x4a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  else if B = 22 ∧ B' = 12 then
    0x210000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  else StairLoan.maskOf (ZEnd B B')

/-- K1 (replay budget): `ZEnd B B'` with its membership filters on list masks (each mask is a
closed term the kernel evaluates once, instead of one list scan per site). -/
def k1ZEndM (B B' : Nat) : List Wire :=
  (rowSites B').filter (fun q => !(StairLoan.maskOf (futurePayload B)).testBit q &&
    !(StairLoan.maskOf (unpackSites B)).testBit q)

theorem k1_ZEnd_eq (B B' : Nat) : ZEnd B B' = k1ZEndM B B' := by
  simp only [ZEnd, k1ZEndM, StairField2V3Decode.k1_decide_not_mem]

theorem zeMask_eq (B B' : Nat) : StairLoan.maskOf (ZEnd B B') = zeMask B B' := by
  unfold zeMask
  split_ifs with h1 h2 h3 h4 h5
  · obtain ⟨rfl, rfl⟩ := h1; rw [k1_ZEnd_eq]; decide +kernel
  · obtain ⟨rfl, rfl⟩ := h2; rw [k1_ZEnd_eq]; decide +kernel
  · obtain ⟨rfl, rfl⟩ := h3; rw [k1_ZEnd_eq]; decide +kernel
  · obtain ⟨rfl, rfl⟩ := h4; rw [k1_ZEnd_eq]; decide +kernel
  · obtain ⟨rfl, rfl⟩ := h5; rw [k1_ZEnd_eq]; decide +kernel
  · rfl

/-- K1 (replay budget): list membership as a bit test on the list's mask. -/
theorem k1_mem_mask (l : List Wire) (q : Wire) : q ∈ l ↔ (StairLoan.maskOf l).testBit q = true := by
  rw [StairLoan.testBit_maskOf, decide_eq_true_iff]

theorem k1_mem_packOut (B' q : Nat) : q ∈ packOut B' ↔ (StairLoan.maskOf (packOut B')).testBit q = true :=
  k1_mem_mask _ _
theorem k1_mem_packSites (B' q : Nat) :
    q ∈ packSites B' ↔ (StairLoan.maskOf (packSites B')).testBit q = true :=
  k1_mem_mask _ _
theorem k1_mem_orientSites (B' q : Nat) :
    q ∈ orientSites B' ↔ (StairLoan.maskOf (orientSites B')).testBit q = true :=
  k1_mem_mask _ _
theorem k1_mem_pk (k q : Nat) : q ∈ pk k ↔ (StairLoan.maskOf (pk k)).testBit q = true :=
  k1_mem_mask _ _
theorem k1_mem_carryZ (B q : Nat) : q ∈ carryZ B ↔ (StairLoan.maskOf (carryZ B)).testBit q = true :=
  k1_mem_mask _ _
theorem k1_mem_relZ (B B' q : Nat) : q ∈ relZ B B' ↔ (StairLoan.maskOf (relZ B B')).testBit q = true :=
  k1_mem_mask _ _
theorem k1_mem_segHoles (B B' q : Nat) :
    q ∈ (segPk B B').flatMap holes ↔ (StairLoan.maskOf ((segPk B B').flatMap holes)).testBit q = true :=
  k1_mem_mask _ _
theorem k1_mem_rows3 (B B' q : Nat) :
    q ∈ rowSites B ++ rowSites B' ++ allBC ↔
      (StairLoan.maskOf (rowSites B ++ rowSites B' ++ allBC)).testBit q = true :=
  k1_mem_mask _ _

theorem mem_ze (B B' q : Nat) : q ∈ ZEnd B B' ↔ (zeMask B B').testBit q = true := by
  rw [← zeMask_eq, StairLoan.testBit_maskOf, decide_eq_true_iff]


theorem FactsRep_ok (B B' : Nat) (h : (B, B') ∈ rowPairs) : FactsRep B B' := by
  rcases pairs_cases B B' h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals unfold FactsRep; decide +kernel



theorem FactsWork_ok (B B' : Nat) (h : (B, B') ∈ rowPairs) : FactsWork B B' := by
  rcases pairs_cases B B' h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals unfold FactsWork; simp only [mem_walk, mem_zl, mem_ze]; decide +kernel

theorem FactsRest_ok (B B' : Nat) (h : (B, B') ∈ rowPairs) : FactsRest B B' := by
  rcases pairs_cases B B' h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals unfold FactsRest; simp only [mem_walk, mem_zl, mem_ze]; decide +kernel

theorem FactsFrame_ok (B B' : Nat) (h : (B, B') ∈ rowPairs) : FactsFrame B B' := by
  rcases pairs_cases B B' h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals unfold FactsFrame; simp only [mem_walk, mem_scratchT, mem_fp, k1_mem_rows3]; decide +kernel

theorem FactsScratch_ok (B B' : Nat) (h : (B, B') ∈ rowPairs) : FactsScratch B B' := by
  rcases pairs_cases B B' h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals unfold FactsScratch; simp only [forall_scratchT, mem_walk, mem_zl, mem_ze]
  -- K1 (replay budget): the body's list memberships as bit tests on list masks (each mask once).
  all_goals simp only [k1_mem_packOut, k1_mem_packSites, k1_mem_orientSites, k1_mem_pk,
    k1_mem_carryZ, k1_mem_relZ, k1_mem_segHoles]
  all_goals decide +kernel

theorem FactsProg_ok (B B' : Nat) (h : (B, B') ∈ rowPairs) : FactsProg B B' := by
  rcases pairs_cases B B' h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals unfold FactsProg; decide +kernel

theorem FactsLow_ok (B B' : Nat) (h : (B, B') ∈ rowPairs) : FactsLow B B' := by
  rcases pairs_cases B B' h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals unfold FactsLow; decide +kernel

end ECDSAAdd.Entrant.StairField2V3SegFacts

end
end Merge_StairField2V3SegFacts_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairField2V3SegFacts2_at_StairSideA` -/
section Merge_StairField2V3SegFacts2_at_StairSideA

/-!
# LT42: further per-row-pair site facts for the forward-segment spec

Finite list checks (`decide +kernel`) for the five row pairs, complementing
LT21's `StairField2V3SegFacts`: the segment end, labels below the shadow range,
the closing packet against the next row's codec / full rails, the difference of
the two future payloads, and the spare `zeroWire` against the middle walk.
-/

section

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 2000000

namespace ECDSAAdd.Entrant.StairField2V3SegFacts2

open ECDSAAdd Arithmetic RecordedQuantum Challenge
open MappedCompressed
open StairPhysicalLayout StairField2V3Seg StairField2V3Codec StairField2V3Unpack StairField2V3Pack
open StairField2V3End StairField2V3Decode StairField2V3Walk StairField2V3SegFacts




def FactsEnd (B B' : Nat) : Prop :=
  endFor B = startFor B' ∧ startFor B' ∈ ([450, 465, 480, 490, 500] : List Nat)

def FactsLow2 (B B' : Nat) : Prop :=
  ∀ q ∈ StairPhysicalPrimitives.rowSitesL B' ++ futurePayload B ++ futurePayload B' ++ scratchT B B',
    q < base 4000

def FactsPkO (B' : Nat) : Prop :=
  ∀ q ∈ pk (kk B'), q ∉ fullS B' ∧ q ∉ fullD B'

def FactsPkP (B' : Nat) : Prop :=
  ∀ q ∈ packSites B', q ∉ pk (kk B')

def FactsDiff (B B' : Nat) : Prop :=
  ∀ r ∈ futurePayload B, r ∉ futurePayload B' →
    r ∈ pk (kk B') ∨
    (r ∈ (segPk B B').flatMap pk ∧ r ∉ orientSites B' ∧ r ∉ pk (kk B') ∧ r ∉ packSites B')



theorem FactsEnd_ok (B B' : Nat) (h : (B, B') ∈ rowPairs) : FactsEnd B B' := by
  rcases pairs_cases B B' h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals unfold FactsEnd; decide +kernel

/-- LT49 (replay budget): the four lists are checked separately and `scratchT` through
`StairField2V3SegFacts.forall_scratchT` (no evaluation of its quadratic filter). -/
theorem FactsLow2_ok (B B' : Nat) (h : (B, B') ∈ rowPairs) : FactsLow2 B B' := by
  rcases pairs_cases B B' h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals unfold FactsLow2
  all_goals simp only [List.forall_mem_append, StairField2V3SegFacts.forall_scratchT]; decide +kernel

theorem FactsPkO_ok (B B' : Nat) (h : (B, B') ∈ rowPairs) : FactsPkO B' := by
  rcases pairs_cases B B' h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals unfold FactsPkO; decide +kernel

theorem FactsPkP_ok (B B' : Nat) (h : (B, B') ∈ rowPairs) : FactsPkP B' := by
  rcases pairs_cases B B' h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals unfold FactsPkP; simp only [k1_mem_pk]; decide +kernel

/-- K6 (replay budget): Boolean form of `FactsDiff` (literal / list bit masks), sound for
every row pair. -/
def k6DB (B B' : Nat) : Bool :=
  (futurePayload B).all (fun r => (fpMask B').testBit r ||
    ((StairLoan.maskOf (pk (kk B'))).testBit r ||
      ((StairLoan.maskOf ((segPk B B').flatMap pk)).testBit r &&
        (!(StairLoan.maskOf (orientSites B')).testBit r &&
          (!(StairLoan.maskOf (pk (kk B'))).testBit r &&
            !(StairLoan.maskOf (packSites B')).testBit r)))))

theorem k6DB_sound (B B' : Nat) (h : k6DB B B' = true) : FactsDiff B B' := by
  simp only [k6DB, List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    StairLoan.testBit_maskOf, decide_eq_true_eq, decide_eq_false_iff_not] at h
  intro r hr hn
  rcases h r hr with h1 | h2
  · exact absurd ((mem_fp B' r).mpr h1) hn
  · exact h2

theorem FactsDiff_ok (B B' : Nat) (h : (B, B') ∈ rowPairs) : FactsDiff B B' := by
  rcases pairs_cases B B' h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals exact k6DB_sound _ _ (by decide +kernel)



end ECDSAAdd.Entrant.StairField2V3SegFacts2

end
end Merge_StairField2V3SegFacts2_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairField2V3SegSpec_at_StairSideA` -/
section Merge_StairField2V3SegSpec_at_StairSideA

/-!
# LT42: the forward-segment spec `SegSpecT` for the five middle rows

Assembly of LT21's segment ingredients (codec unpack, LT30's first moved tick
and virtual middle stage, orientation at the row end, the closing packet, the
codec pack) into `StairField2V3Seg.SegSpecT` for the concrete CANON v3
provider and the five row pairs `(87,62) (62,47) (47,32) (32,22) (22,12)`.

* `core`: the spec on states that are clean on the shadow labels `≥ base 4000`;
* `low_reduce`: every label of a segment is below `base 4000`, so arbitrary
  shadow contents are irrelevant;
* `segSpec`: the spec itself; `spec0 … spec4`: the five instances.
-/

section

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

namespace ECDSAAdd.Entrant.StairField2V3SegSpec

open ECDSAAdd Arithmetic RecordedQuantum Challenge
open MappedCompressed
open StairPhysicalLayout StairField2V3Seg StairField2V3Codec StairField2V3Unpack StairField2V3Pack
open StairField2V3End StairField2V3Decode StairField2V3Walk StairField2V3SegFacts StairField2V3SegFacts2

/-! ## Generic helpers -/

theorem run6 (A B C D E F : Program) (m : List Bool) (s : State) :
    ∃ m1 m2 m3 m4 m5 m6, run (A ++ B ++ C ++ D ++ E ++ F) m s =
      run F m6 (run E m5 (run D m4 (run C m3 (run B m2 (run A m1 s))))) := by
  rw [run_append, run_append, run_append, run_append, run_append]
  exact ⟨_, _, _, _, _, _, rfl⟩

/-- The state with every shadow label (`≥ base 4000`) cleared. -/
def zeroHigh (u : State) : State :=
  ⟨u.phase, fun q => if base 4000 ≤ q then false else u.basis q⟩

theorem low_reduce (P : Program) (hP : ∀ q ∈ wires P, q < base 4000) (m : List Bool)
    (u : State) :
    ((run P m (zeroHigh u)).phase = u.phase → (run P m u).phase = u.phase) ∧
    (∀ q, q < base 4000 → (run P m u).basis q = (run P m (zeroHigh u)).basis q) ∧
    (∀ q, base 4000 ≤ q → (run P m u).basis q = u.basis q) := by
  have agree : ∀ q ∈ wires P, u.basis q = (zeroHigh u).basis q := by
    intro q hq
    have h := hP q hq
    show u.basis q = (if base 4000 ≤ q then false else u.basis q)
    rw [if_neg (Nat.not_le.mpr h)]
  have inc := run_local_increment P u (zeroHigh u) m agree
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h1 := inc.1
    rw [h] at h1
    change ((run P m u).phase ^^ u.phase) = (u.phase ^^ u.phase) at h1
    revert h1
    generalize (run P m u).phase = a
    generalize u.phase = b
    cases a <;> cases b <;> simp
  · intro q hq
    by_cases hw : q ∈ wires P
    · exact inc.2 q hw
    · rw [run_preserves_outside _ _ _ q hw, run_preserves_outside _ _ _ q hw]
      show u.basis q = (if base 4000 ≤ q then false else u.basis q)
      rw [if_neg (Nat.not_le.mpr hq)]
  · intro q hq
    exact run_preserves_outside _ _ _ q (fun h => absurd (hP q h) (Nat.not_lt.mpr hq))


theorem nonvirt (B : Nat) (hB : B ∈ budgets) (id : Nat)
    (h : ¬ StairFirstTickV3.Virt (startFor B) id) :
    ¬ StairFirstTickV3.virtualSites B (StairPhysicalPrimitives.midSegmentMap B id) :=
  StairFirstTickV3.not_vwire _ (StairFirstTickV3.midSegmentMap_injective B hB) _ id h

theorem hist_facts (l k : Nat) (r : Fin 10) (h1 : l ≤ 5 * k) (h2 : 5 * k + 5 ≤ 512) :
    ¬ StairFirstTickV3.Virt l (History5.historyId (5 * k) r) ∧
    ((5 * k ≤ History5.historyId (5 * k) r ∧ History5.historyId (5 * k) r < 1028) ∨
      1028 + 5 * k ≤ History5.historyId (5 * k) r) := by
  have hr := r.isLt
  unfold StairFirstTickV3.Virt History5.historyId
  by_cases hc : r.val % 2 = 0
  · simp only [hc, ↓reduceIte]
    omega
  · simp only [hc, ↓reduceIte]
    omega


/-- Holes of the record's encoded transcript are zero. -/
theorem recVal_hole (origin : BasisState) (hlegal : NewHistory5.RawLegal base 102 origin)
    (k : Nat) (hk : k < 102) (i : Fin 10) (hi : i = 5 ∨ i = 9) :
    recVal origin (StairField2V3Packet.packetSite k i) = false := by
  -- LT49 (replay budget): `recVal_unfold` instead of `unfold recVal` (41 s → < 0.1 s)
  rw [StairField2V3Packet.recVal_unfold, StairField2V3Packet.packetSite,
    OB5.sig_invol 511 (by decide)]
  exact Rolling1588.allEncode_hole base true base_pool_nodup 102 k (by decide) hk ⟨false, origin⟩ []
    hlegal i hi

/-- The closing packet only touches its own ten sites. -/
theorem closing_wires (k : Nat) (q : Wire)
    (hq : q ∈ wires (renameProgram (OB5.sig 511) (Rolling1588.encodeGroup base true k))) :
    q ∈ pk k := by
  rw [renameProgram_support] at hq
  obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp hq
  rw [Rolling1588.encodeGroup_support_eq] at hq0
  obtain ⟨i, rfl⟩ := NewHistory5.history_gate_mem base (5 * k) _ (Or.inl rfl) _ hq0
  exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩

/-- The raw record stage holds the transcript letters on every completed packet. -/
theorem raw_packet (B : Nat) (x : Nat) (origin : BasisState) (hx : TraceOK x origin)
    (raw : BasisState) (e : Nat)
    (fpast : ∀ j, j < e → raw (StairPhysicalPrimitives.midSegmentMap B j) =
        (SkywalkTrace.code (SkywalkTrace.next^[j]
          (SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int)))).1 ∧
      raw (StairPhysicalPrimitives.midSegmentMap B (1028 + j)) =
        (SkywalkTrace.code (SkywalkTrace.next^[j]
          (SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int)))).2)
    (k : Nat) (hk : 5 * k + 5 ≤ e) (he : e ≤ 512) (r : Fin 10) :
    raw (StairPhysicalPrimitives.midSegmentMap B (History5.historyId (5 * k) r)) =
      origin (History5.historyMap base (5 * k) r) := by
  have hr := r.isLt
  unfold History5.historyMap History5.historyId
  by_cases hc : r.val % 2 = 0
  · simp only [hc, ↓reduceIte]
    obtain ⟨o1, -⟩ := StairField2V3Trace.origin_letters x origin hx (5 * k + r.val / 2) (by omega)
    rw [(fpast (5 * k + r.val / 2) (by omega)).1, o1]
  · simp only [hc, ↓reduceIte]
    obtain ⟨-, o2⟩ := StairField2V3Trace.origin_letters x origin hx (5 * k + r.val / 2) (by omega)
    rw [show 1028 + 5 * k + r.val / 2 = 1028 + (5 * k + r.val / 2) by omega,
      (fpast (5 * k + r.val / 2) (by omega)).2, o2]


/-! ## Walk frames -/





/-! ## The segment program -/



theorem closing_eq (B' : Nat) (hE : startFor B' ∈ ([450, 465, 480, 490, 500] : List Nat)) :
    renameProgram (OB5.sig (startFor B')) (Rolling1588.Integer.packFirst base true (startFor B')) =
      renameProgram (OB5.sig 511) (Rolling1588.encodeGroup base true (kk B')) := by
  rw [StairField2V3Packet.closingPacket_eq (startFor B') hE]
  have hk : (startFor B' - 5) / 5 = kk B' := by unfold kk; omega
  rw [hk]

/-! ## The spec on shadow-clean states -/


/-! ## The spec -/

section
/- K4C (build budget): keep the elaborator from unfolding the codec programs while it matches
the `*_rows` lemmas against the hypotheses (as in `StairField2V3LastTraj.rev_low`). -/
attribute [local irreducible] StairPhysicalPrimitives.pack StairPhysicalPrimitives.unpack



end






end ECDSAAdd.Entrant.StairField2V3SegSpec

end
end Merge_StairField2V3SegSpec_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairField2V3LastStage_at_StairSideA` -/
section Merge_StairField2V3LastStage_at_StairSideA

/-!
# LT43c: the moved stage of row 500 against the record stage at tick 505

The moved walk of the terminal row ends (virtually) in a record integer stage on
the moved map `midSegmentMap 12` at tick 505.  The record walk
`Rolling1588TickGap.forward true 1 504` ends in the same stage on `base`
(placed by `OB5.sig 504`).  Both are determined by the input `x` on every stage
id that the terminal blocks read:

* `stage_agree`: id-wise agreement of the two stages (past letters, retained
  rail words, released pools, future letters, carries);
* `stage1_exists`: a record stage-1 state exists for every `0 < x < p`;
* `rec505`: the record state after ticks `1 .. 504` as a placed stage.
-/

section

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

namespace ECDSAAdd.Entrant.StairField2V3LastStage

open ECDSAAdd Arithmetic RecordedQuantum Challenge
open MappedCompressed
open StairPhysicalLayout


/-- Record label ↦ moved label. -/
def tr (q : Wire) : Wire := wm (q - 16)

theorem tr_base (id : Nat) : tr (base id) = wm id := by
  have e : base id - 16 = id := by
    show id + 16 - 16 = id
    omega
  unfold tr
  rw [e]

theorem reg_map (f : Wire → Wire) (R : List Wire) (s : BasisState) :
    regValue (R.map f) s = regValue R (fun q => s (f q)) := by
  induction R with
  | nil => rfl
  | cons a R ih =>
      show (if s (f a) then 1 else 0) + 2 * regValue (R.map f) s =
        (if s (f a) then 1 else 0) + 2 * regValue R (fun q => s (f q))
      rw [ih]

theorem sreg_map (f : Wire → Wire) (R : List Wire) (s : BasisState) :
    signedRegValue (R.map f) s = signedRegValue R (fun q => s (f q)) := by
  unfold signedRegValue
  rw [reg_map, List.length_map]

/-- The sign-word views of the two maps at tick 505 correspond through `tr`. -/
theorem poolFacts :
    (W.compactSkywalkSignPoolA wm 505).retained =
        (W.compactSkywalkSignPoolA base 505).retained.map tr ∧
      (W.compactSkywalkSignPoolB wm 505).retained =
        (W.compactSkywalkSignPoolB base 505).retained.map tr ∧
      (W.compactSkywalkSignPoolA wm 505).released =
        (W.compactSkywalkSignPoolA base 505).released.map tr ∧
      (W.compactSkywalkSignPoolB wm 505).released =
        (W.compactSkywalkSignPoolB base 505).released.map tr := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel



theorem raw_agree (x : Nat) (rz rr : BasisState)
    (hz : W.CompactSkywalkStage wm
      (SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int)) 505 rz)
    (hr : W.CompactSkywalkStage base
      (SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int)) 505 rr) :
    (∀ id, ValI id → rz (wm id) = rr (base id)) ∧
      (∀ id, ZeroI id → rz (wm id) = false ∧ rr (base id) = false) := by
  obtain ⟨pRA, pRB, pZA, pZB⟩ := poolFacts
  obtain ⟨za, zb, -, zpast, zfut, zcarry, z1797, zclA, zclB⟩ :=
    (W.compactSkywalkStage_fields_iff wm _ 505 (by omega)
      (StairPhysicalPrimitives.midSegmentMap_pool_nodup 12 (by decide)) rz).mp hz
  obtain ⟨ra, rb, -, rpast, rfut, rcarry, r1797, rclA, rclB⟩ :=
    (W.compactSkywalkStage_fields_iff base _ 505 (by omega) base_pool_nodup rr).mp hr
  rw [pRA, sreg_map] at za
  rw [pRB, sreg_map] at zb
  refine ⟨?_, ?_⟩
  · rintro id (h | h | h | h)
    · exact (zpast id (by omega)).1.trans (rpast id (by omega)).1.symm
    · have e : id = 1028 + (id - 1028) := by omega
      rw [e]
      exact (zpast (id - 1028) (by omega)).2.trans (rpast (id - 1028) (by omega)).2.symm
    · have hb := (signedRegValue_eq_iff _ _ _).mp (za.trans ra.symm) (base id) h
      simpa only [tr_base] using hb
    · have hb := (signedRegValue_eq_iff _ _ _).mp (zb.trans rb.symm) (base id) h
      simpa only [tr_base] using hb
  · rintro id (h | h | h | h | h)
    · refine ⟨?_, rclA _ h⟩
      have hm : tr (base id) ∈ (W.compactSkywalkSignPoolA wm 505).released := by
        rw [pZA]
        exact List.mem_map.mpr ⟨_, h, rfl⟩
      rw [← tr_base]
      exact zclA _ hm
    · refine ⟨?_, rclB _ h⟩
      have hm : tr (base id) ∈ (W.compactSkywalkSignPoolB wm 505).released := by
        rw [pZB]
        exact List.mem_map.mpr ⟨_, h, rfl⟩
      rw [← tr_base]
      exact zclB _ hm
    · have e : id = id - 258 + 258 := by omega
      rw [e]
      exact ⟨(zfut (id - 258) (by omega) (by omega)).1, (rfut (id - 258) (by omega) (by omega)).1⟩
    · by_cases hc : id < 1540
      · have e : id = 1028 + (id - 1028) := by omega
        rw [e]
        exact ⟨(zfut (id - 1028) (by omega) (by omega)).2,
          (rfut (id - 1028) (by omega) (by omega)).2⟩
      · exact ⟨(regValue_zero _ _).mp zcarry _
            (List.mem_map.mpr ⟨id, List.mem_range'_1.mpr ⟨by omega, by omega⟩, rfl⟩),
          (regValue_zero _ _).mp rcarry _
            (List.mem_map.mpr ⟨id, List.mem_range'_1.mpr ⟨by omega, by omega⟩, rfl⟩)⟩
    · rw [h]
      exact ⟨z1797, r1797⟩

/-- **The moved and the record stage at tick 505 agree id-wise.** -/
theorem stage_agree (x : Nat) (zb ρ : BasisState)
    (hz : Rolling1588.Integer.Stage wm true x ECDSAAdd.p 505 zb)
    (hρ : Rolling1588.Integer.Stage base true x ECDSAAdd.p 505 ρ) :
    (∀ id, (500 ≤ id ∧ id < 1028) ∨ 1528 ≤ id → ValI id → zb (wm id) = ρ (base id)) ∧
      (∀ id, (500 ≤ id ∧ id < 1028) ∨ 1528 ≤ id → ZeroI id →
        zb (wm id) = false ∧ ρ (base id) = false) := by
  obtain ⟨rawz, cz, hzb⟩ := hz
  obtain ⟨rawr, cr, hρb⟩ := hρ
  have pz := StairField2V3Trace.encodePrefix_boundary wm 100
  have pr := StairField2V3Trace.encodePrefix_boundary base 100
  rw [show 5 * 100 + 5 = 505 from rfl] at pz pr
  rw [pz] at hzb
  rw [pr] at hρb
  have kz : ∀ id, (500 ≤ id ∧ id < 1028) ∨ 1528 ≤ id → zb (wm id) = rawz.basis (wm id) := by
    intro id h
    rw [hzb]
    exact run_preserves_outside _ _ _ _ (StairField2V3SegSpec.allEncode_avoid wm
      (StairFirstTickV3.midSegmentMap_injective 12 (by decide)) 100 id (by omega))
  have kr : ∀ id, (500 ≤ id ∧ id < 1028) ∨ 1528 ≤ id → ρ (base id) = rawr.basis (base id) := by
    intro id h
    rw [hρb]
    exact run_preserves_outside _ _ _ _ (StairField2V3SegSpec.allEncode_avoid base
      base_injective 100 id (by omega))
  obtain ⟨v, z⟩ := raw_agree x rawz.basis rawr.basis cz cr
  refine ⟨fun id h hv => ?_, fun id h hz0 => ?_⟩
  · rw [kz id h, kr id h]
    exact v id hv
  · rw [kz id h, kr id h]
    exact z id hz0

/-! ## A record stage-1 state for every input -/




end ECDSAAdd.Entrant.StairField2V3LastStage

end
end Merge_StairField2V3LastStage_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairField2V3Win_at_StairSideA` -/
section Merge_StairField2V3Win_at_StairSideA

/-!
# LT47: the selected setup/X between two scratch windows (defect-2 fix)

The fixed program runs `unprefix ; setup ; X ; clearProgram` at both selected setup
sites (`SXW`).  On a state whose twelve window wires hold the window image of a clean
canonical state `s1` (`WinImg`), `unprefix` puts `s1` back on the window (`U_run`), the
setup reads the encoded packet 0 (`mix`), and `clearProgram` restores the window image
(`C_run`).  `sxw_bwd` / `sxw_fwd`: `SXW` maps the record state `t` to `sxState v t` and back.
-/

section

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.StairField2V3Win

open ECDSAAdd Arithmetic RecordedQuantum Challenge
open MappedCompressed Secp256k1 BalancedField

/-! ## The window wires -/



theorem not_L {q : Wire} (h : ∀ r : Fin 12, FourScratchWindow.label r.val ≠ q) : q ∉ L := by
  rw [mem_L]
  rintro ⟨r, hr⟩
  exact h r hr

theorem label11 : FourScratchWindow.label 11 = base 1037 := by decide +kernel

theorem label_mem (q : Nat) : FourScratchWindow.label q ∈ L := by
  by_cases h : q < 12
  · exact mem_L.mpr ⟨⟨q, h⟩, rfl⟩
  · have e : FourScratchWindow.label q = base 1037 := by
      unfold FourScratchWindow.label
      split_ifs with h1 h2
      · exact absurd h1 (by omega)
      · exact absurd h2 (by omega)
      · rfl
    rw [e, ← label11]
    exact mem_L.mpr ⟨⟨11, by omega⟩, rfl⟩

theorem wires_U : wires FourScratchWindow.unprefix ⊆ L := by
  intro q hq
  rw [FourScratchWindow.supports.2.2] at hq
  exact hq

theorem wires_C : wires FourScratchWindow.clearProgram ⊆ L := by
  intro q hq
  rw [FourScratchWindow.supports.2.1] at hq
  exact hq


/-! ## Window states -/




theorem pull_eq_of (y s : State) (h : ∀ q ∈ L, y.basis q = s.basis q) :
    (FourScratchWindow.pull y).basis = (FourScratchWindow.pull s).basis :=
  funext fun q => h _ (label_mem q)

theorem clean_of_L (y s : State) (h : ∀ q ∈ L, y.basis q = s.basis q)
    (cl : FourScratchWindow.Clean s) : FourScratchWindow.Clean y := by
  unfold FourScratchWindow.Clean
  rw [pull_eq_of y s h]
  exact cl

theorem canon_of_L (y s : State) (h : ∀ q ∈ L, y.basis q = s.basis q) (cn : Canon s) :
    Canon y := by
  unfold Canon
  rw [← FourScratchWindow.code_compat, pull_eq_of y s h, FourScratchWindow.code_compat]
  exact cn


/-- `unprefix` on a window image puts the canonical state back on the window. -/
theorem U_run (t s1 : State) (h : WinImg t.basis s1) (m : List Bool) :
    run FourScratchWindow.unprefix m t = ⟨t.phase, mix t.basis s1⟩ := by
  obtain ⟨cl, cn, ag⟩ := h
  let s1' : State := ⟨t.phase, s1.basis⟩
  have cl' : FourScratchWindow.Clean s1' := cl
  have cn' : Prefix1590Codec.codeOf (FourScratchWindow.pull s1').basis ∈
      Prefix1590Codec.canonicalCodes := cn
  have rt : run FourScratchWindow.unprefix m (run FourScratchWindow.prefixProgram [] s1') = s1' :=
    FourScratchWindow.roundtrip s1' [] m cl' cn'
  have vph : (run FourScratchWindow.prefixProgram [] s1').phase = t.phase :=
    FourScratchWindow.prefix_phase s1' [] cl'
  have vb : ∀ q ∈ L, t.basis q = (run FourScratchWindow.prefixProgram [] s1').basis q := by
    intro q hq
    rw [ag q hq]
    exact congrFun (StairDivLoanTop.run_basis_records _ [] [] s1 s1' rfl) q
  have loc := run_measured_locality FourScratchWindow.unprefix L wires_U t _ m vph.symm vb
  apply State.extensionality
  · have hph : (run FourScratchWindow.unprefix m t).phase = s1'.phase :=
      loc.1.trans (congrArg State.phase rt)
    exact hph
  · funext q
    show (run FourScratchWindow.unprefix m t).basis q = (if q ∈ L then s1.basis q else t.basis q)
    by_cases hq : q ∈ L
    · rw [if_pos hq, loc.2 q hq, rt]
    · rw [if_neg hq]
      exact run_preserves_outside _ m t q (fun h => hq (wires_U h))

/-- `clearProgram` on a state that holds the clean canonical `s1` on the window. -/
theorem C_run (y s1 : State) (cl : FourScratchWindow.Clean s1) (cn : Canon s1)
    (hy : ∀ q ∈ L, y.basis q = s1.basis q) (m : List Bool) :
    run FourScratchWindow.clearProgram m y =
      ⟨y.phase, fun q => if q ∈ L then (run FourScratchWindow.prefixProgram [] s1).basis q
        else y.basis q⟩ := by
  have cly := clean_of_L y s1 hy cl
  have cny := canon_of_L y s1 hy cn
  rw [FourScratchWindow.clear_eq y m [] cly cny]
  apply State.extensionality
  · exact FourScratchWindow.prefix_phase y [] cly
  · funext q
    show (run FourScratchWindow.prefixProgram [] y).basis q =
      (if q ∈ L then (run FourScratchWindow.prefixProgram [] s1).basis q else y.basis q)
    by_cases hq : q ∈ L
    · rw [if_pos hq]
      exact local_basis _ wires_Pf y s1 hy [] [] q hq
    · rw [if_neg hq]
      exact run_preserves_outside _ [] y q (fun h => hq (wires_Pf h))

/-! ## `fieldRename` fixes the window -/

theorem renameCorrection_id' (c : Correction) : renameCorrection (fun q => q) c = c := by
  cases c <;> rfl

theorem renameProgram_id' (P : Program) : renameProgram (fun q => q) P = P := by
  induction P with
  | nil => rfl
  | cons i P ih =>
      have hc : renameCorrection (fun q => q) = id := funext renameCorrection_id'
      have hi : renameInstr (fun q => q) i = i := by
        cases i with
        | X q => rfl
        | CX a q => rfl
        | CCX a b q => rfl
        | measureX q c0 c1 => simp only [renameInstr, hc, List.map_id]
      show renameInstr (fun q => q) i :: renameProgram (fun q => q) P = i :: P
      rw [hi, ih]

theorem field_fix_labels : ∀ r : Fin 12,
    (Equiv.swap FrontierEntry1591Field.work FrontierEntry1591Field.host)
      (HostOB5.hostSwap (FourScratchWindow.label r.val)) = FourScratchWindow.label r.val := by
  decide +kernel

theorem fR_fix (P : Program) (hP : wires P ⊆ L) : StairSchedule.fieldRename P = P := by
  unfold StairSchedule.fieldRename StairSchedule.parityRename
  rw [renameProgram_comp, renameProgram_congr_support _ (fun q => q) P, renameProgram_id']
  intro q hq
  obtain ⟨r, rfl⟩ := mem_L.mp (hP hq)
  exact field_fix_labels r

theorem fR_U : StairSchedule.fieldRename FourScratchWindow.unprefix = FourScratchWindow.unprefix :=
  fR_fix _ wires_U

theorem fR_C : StairSchedule.fieldRename FourScratchWindow.clearProgram =
    FourScratchWindow.clearProgram :=
  fR_fix _ wires_C

/-! ## The selected setup between the windows -/

/-- The selected setup/X of the fixed program, with the window end and restart. -/
def SXW : Program :=
  StairSchedule.fieldRename FourScratchWindow.unprefix ++ StairSchedule.paritySetup ++
    StairSchedule.hostedX ++ StairSchedule.fieldRename FourScratchWindow.clearProgram

theorem host_not_L : FrontierEntry1591Field.host ∉ L :=
  not_L (by decide +kernel)

theorem x511_not_L : base 511 ∉ L :=
  not_L (by decide +kernel)

theorem host_ne_511 : FrontierEntry1591Field.host ≠ base 511 := by decide

theorem mix_off (b : BasisState) (s1 : State) (q : Wire) (hq : q ∉ L) : mix b s1 q = b q := by
  unfold mix
  rw [if_neg hq]

theorem sxw_run (t s1 : State) (h : WinImg t.basis s1) (m : List Bool) :
    run SXW m t = ⟨t.phase, writeBit (writeBit t.basis FrontierEntry1591Field.host
      (t.basis FrontierEntry1591Field.host ^^
        TraceParity5.parity (FrontierEntry1591Field.controls.map (mix t.basis s1))))
      (base 511) (!t.basis (base 511))⟩ := by
  unfold SXW
  rw [fR_U, fR_C, run_append, run_append, run_append, U_run t s1 h,
    StairSchedule.paritySetup,
    ParityHost5.setup_run _ _ _ _ FrontierEntry1591Field.host_not_controls]
  dsimp only
  rw [StairSchedule.hostedX, HostOB5.host_xrun]
  dsimp only
  have mh : mix t.basis s1 FrontierEntry1591Field.host = t.basis FrontierEntry1591Field.host :=
    mix_off _ _ _ host_not_L
  have m5 : mix t.basis s1 (base 511) = t.basis (base 511) := mix_off _ _ _ x511_not_L
  rw [mh]
  generalize TraceParity5.parity (FrontierEntry1591Field.controls.map (mix t.basis s1)) = par
  have w5 : writeBit (mix t.basis s1) FrontierEntry1591Field.host
      (t.basis FrontierEntry1591Field.host ^^ par) (base 511) = t.basis (base 511) := by
    simp only [writeBit, Function.update_of_ne host_ne_511.symm, m5]
  rw [w5]
  have hy : ∀ q ∈ L, (⟨t.phase, writeBit (writeBit (mix t.basis s1) FrontierEntry1591Field.host
      (t.basis FrontierEntry1591Field.host ^^ par)) (base 511) (!t.basis (base 511))⟩ :
        State).basis q = s1.basis q := by
    intro q hq
    have q1 : q ≠ base 511 := fun e => x511_not_L (e ▸ hq)
    have q2 : q ≠ FrontierEntry1591Field.host := fun e => host_not_L (e ▸ hq)
    show writeBit (writeBit (mix t.basis s1) _ _) _ _ q = _
    simp only [writeBit, Function.update_of_ne q1, Function.update_of_ne q2, mix, if_pos hq]
  rw [C_run _ s1 h.1 h.2.1 hy]
  apply State.extensionality
  · rfl
  · funext q
    show (if q ∈ L then (run FourScratchWindow.prefixProgram [] s1).basis q else
        writeBit (writeBit (mix t.basis s1) FrontierEntry1591Field.host
          (t.basis FrontierEntry1591Field.host ^^ par)) (base 511) (!t.basis (base 511)) q) =
      writeBit (writeBit t.basis FrontierEntry1591Field.host
        (t.basis FrontierEntry1591Field.host ^^ par)) (base 511) (!t.basis (base 511)) q
    by_cases hq : q ∈ L
    · have q1 : q ≠ base 511 := fun e => x511_not_L (e ▸ hq)
      have q2 : q ≠ FrontierEntry1591Field.host := fun e => host_not_L (e ▸ hq)
      rw [if_pos hq]
      simp only [writeBit, Function.update_of_ne q1, Function.update_of_ne q2]
      exact (h.2.2 q hq).symm
    · rw [if_neg hq]
      by_cases q1 : q = base 511
      · subst q1
        simp only [writeBit, Function.update_self]
      · by_cases q2 : q = FrontierEntry1591Field.host
        · subst q2
          simp only [writeBit, Function.update_of_ne q1, Function.update_self]
        · simp only [writeBit, Function.update_of_ne q1, Function.update_of_ne q2]
          exact mix_off _ _ _ hq

/-- The state between `FT` and `SXW`: host holds `v`, `base 511` is set. -/
def sxState (v : Bool) (t : State) : State :=
  ⟨t.phase, writeBit (writeBit t.basis FrontierEntry1591Field.host v) (base 511) true⟩

theorem sxw_bwd (t s1 : State) (h : WinImg t.basis s1)
    (h0 : t.basis FrontierEntry1591Field.host = false) (h1 : t.basis (base 511) = false)
    (v : Bool)
    (hp : TraceParity5.parity (FrontierEntry1591Field.controls.map (mix t.basis s1)) = v)
    (m : List Bool) : run SXW m t = sxState v t := by
  rw [sxw_run t s1 h m, h0, h1, hp]
  simp only [Bool.false_xor, Bool.not_false]
  rfl

theorem sx_mix_controls (t s1 : State) (v : Bool) :
    FrontierEntry1591Field.controls.map (mix (sxState v t).basis s1) =
      FrontierEntry1591Field.controls.map (mix t.basis s1) := by
  apply List.map_congr_left
  intro c hc
  have c1 : c ≠ base 511 := fun e => by
    have : base 511 ∈ FrontierEntry1591Field.controls := e ▸ hc
    exact absurd this (by decide +kernel)
  have c2 : c ≠ FrontierEntry1591Field.host := fun e =>
    FrontierEntry1591Field.host_not_controls (e ▸ hc)
  show (if c ∈ L then s1.basis c else (sxState v t).basis c) =
    (if c ∈ L then s1.basis c else t.basis c)
  split_ifs
  · rfl
  · show writeBit (writeBit t.basis _ _) _ _ c = _
    simp only [writeBit, Function.update_of_ne c1, Function.update_of_ne c2]

theorem sxw_fwd (t s1 : State) (h : WinImg t.basis s1)
    (h0 : t.basis FrontierEntry1591Field.host = false) (h1 : t.basis (base 511) = false)
    (v : Bool)
    (hp : TraceParity5.parity (FrontierEntry1591Field.controls.map (mix t.basis s1)) = v)
    (m : List Bool) : run SXW m (sxState v t) = t := by
  have h' : WinImg (sxState v t).basis s1 := by
    refine ⟨h.1, h.2.1, fun q hq => ?_⟩
    have q1 : q ≠ base 511 := fun e => x511_not_L (e ▸ hq)
    have q2 : q ≠ FrontierEntry1591Field.host := fun e => host_not_L (e ▸ hq)
    show writeBit (writeBit t.basis _ _) _ _ q = _
    simp only [writeBit, Function.update_of_ne q1, Function.update_of_ne q2]
    exact h.2.2 q hq
  rw [sxw_run _ s1 h' m, sx_mix_controls, hp]
  apply State.extensionality
  · rfl
  · funext q
    show writeBit (writeBit (writeBit (writeBit t.basis FrontierEntry1591Field.host v)
        (base 511) true) FrontierEntry1591Field.host
        (writeBit (writeBit t.basis FrontierEntry1591Field.host v) (base 511) true
          FrontierEntry1591Field.host ^^ v)) (base 511)
        (!writeBit (writeBit t.basis FrontierEntry1591Field.host v) (base 511) true (base 511)) q =
      t.basis q
    by_cases q1 : q = base 511
    · subst q1
      simp only [writeBit, Function.update_self, Bool.not_true, h1]
    · by_cases q2 : q = FrontierEntry1591Field.host
      · subst q2
        simp only [writeBit, Function.update_of_ne q1, Function.update_self,
          Function.update_of_ne host_ne_511, Bool.xor_self, h0]
      · simp only [writeBit, Function.update_of_ne q1, Function.update_of_ne q2]

/-! ## The window invariant of the record walk -/








end ECDSAAdd.Entrant.StairField2V3Win

end
end Merge_StairField2V3Win_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairFirstTickV3Exit_at_StairSideA` -/
section Merge_StairFirstTickV3Exit_at_StairSideA

/-!
# LT30 first-moved-tick lemmas in LT24's exit shapes

* `tick_link` — the `tick` link of `rowPieces_chain` / `termPieces` (tick 500);
* `middle_link` — the nonterminal middle trip from the decoded checkpoint
  (through `middle_trip_local`, virtual stage from `StairFirstTickV3.middle_virtual_provider`);
* `rowPieces_chain_decoded` — `rowPieces_chain` with its two impossible
  premises (`tick`, genuine `middle` stage) replaced by `Decoded` after `unpack B`;
* `terminal_middle_link`, `termChain_of` — the terminal row: links 2 and 3 of
  `termPieces` are discharged; links 1 (codec) and 4 (terminal blocks) remain.
-/

section

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

namespace ECDSAAdd.Entrant.StairFirstTickV3Exit

open ECDSAAdd Arithmetic RecordedQuantum Challenge
open MappedCompressed Secp256k1 BalancedField
open StairField2V3ExitAlgebra StairField2V3ExitRowTrips StairPhysicalLayout StairExitLT24
open StairFirstTickV3 (Decoded RealHyp budget_range)

theorem realHyp (x : Nat) (hx0 : 0 < x) (hx : x < p) (hcop : x.Coprime p) : RealHyp x p := by
  obtain ⟨hp0, hodd, hp, hgap⟩ := p_facts
  exact ⟨hp0, hx0, hodd, hp, hgap, hx, hcop⟩




theorem budget12 : (12 : Nat) ∈ budgets := by simp [budgets]




end ECDSAAdd.Entrant.StairFirstTickV3Exit

end
end Merge_StairFirstTickV3Exit_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairField2V3ExitRecClose_at_StairSideA` -/
section Merge_StairField2V3ExitRecClose_at_StairSideA

/-!
# LT43d: the multiplication reference state at row 425 (`YF`) in closed form

The reference state `t` after `YF` (all multiplication groups and `lowTail`) is the
state inside the record's hosted exit field just before the closing `X`/parity
wrapper: `YF ++ XS = Rolling1588.exitFieldHosted` (`YF_XS`).  By the record's
`Rolling1588.exit_boundary`, the state after the whole hosted exit field is the
division first phase `run (firstPhase true) mp s` of the same caller state `s`
except on the numerator word (`wireBlock base 2056 256`), which holds
`centerWord (Y * x / 2)`.  The first phase does not touch the numerator, so that
state is the division first phase of the division input `s'` (= `s` with the new
numerator): an `EntryFrame` state with the same `x`.  Since
`prefixW ++ refJ0 = ph (TickGap.firstPhase true) ++ SX` and `SX` is an involution
equal to `XS`,

  `t = run refJ0 c1 (run prefixW c0 s')`   (`close_form`),

i.e. `t` is the `refJ0` image of a `Reach prefixW` state, which is admissible
(`closeRec_true`, for `Extra := fun _ _ => True`).
-/

section

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.StairField2V3ExitRecClose

open ECDSAAdd Arithmetic RecordedQuantum Challenge
open MappedCompressed Secp256k1 BalancedField
open StairField2V3Replay StairField2V3Couple StairField2V3Entry StairField2V3ExitPlan
open StairField2V3Delta StairField2V3Seg StairField2V3ExitPlanR StairField2V3ExitStepsR
open StairField2V3RecScratch StairField2V3Final
open StairPhysicalLayout StairOuterPlacement

attribute [local irreducible] wires run

/-! ## Shapes -/

theorem YF_XS : YF ++ StairExitLT24.XS = Rolling1588.exitFieldHosted := by
  simp only [YF, YE, YD, YC, YB, YA, StairExitLT24.XS, Rolling1588.exitFieldHosted,
    ParityField1591.program, ParityHostTransport5.program, FrontierEntry1591Field.hosted,
    Rolling1588.exitField, Rolling1588.exitHead, groups_false_101,
    StairSchedule.paritySetup, StairSchedule.hostedX,
    StairSchedule.fieldRename, StairSchedule.parityRename,
    headE, grpF, lowTail, liftF, rename_append', parity_X, List.append_assoc]


/-! ## A register can be given any value -/

theorem exists_reg : ∀ (r : List Wire), r.Nodup → ∀ (s : BasisState) (v : Nat),
    v < 2 ^ r.length → ∃ b : BasisState, regValue r b = v ∧ ∀ q, q ∉ r → b q = s q
  | [], _, s, v, hv => by
      refine ⟨s, ?_, fun _ _ => rfl⟩
      have : v = 0 := by simpa using hv
      rw [this]
      rfl
  | w :: ws, hn, s, v, hv => by
      have hw : w ∉ ws := (List.nodup_cons.mp hn).1
      have hv' : v / 2 < 2 ^ ws.length := by
        rw [List.length_cons, pow_succ] at hv
        omega
      obtain ⟨b0, hb0, off0⟩ := exists_reg ws (List.nodup_cons.mp hn).2 s (v / 2) hv'
      refine ⟨Function.update b0 w (decide (v % 2 = 1)), ?_, ?_⟩
      · have tail : regValue ws (Function.update b0 w (decide (v % 2 = 1))) = v / 2 := by
          rw [← hb0]
          apply regValue_congr
          intro q hq
          exact Function.update_of_ne (fun h => hw (by rw [← h]; exact hq)) _ _
        show (if Function.update b0 w (decide (v % 2 = 1)) w then 1 else 0) +
          2 * regValue ws (Function.update b0 w (decide (v % 2 = 1))) = v
        rw [tail, Function.update_self]
        by_cases h1 : v % 2 = 1
        · rw [decide_eq_true h1, if_pos rfl]
          omega
        · rw [decide_eq_false h1, if_neg (by decide)]
          omega
      · intro q hq
        have hq' : q ≠ w := fun h => hq (by rw [h]; exact List.mem_cons_self)
        rw [Function.update_of_ne hq']
        exact off0 q (fun h => hq (List.mem_cons_of_mem _ h))

theorem numerator_nodup : (wireBlock base 2056 256).Nodup := by
  unfold wireBlock
  exact (List.nodup_range' (step := 1)).map base_injective

/-! ## The closed form -/


/-! ## Admissibility -/







end ECDSAAdd.Entrant.StairField2V3ExitRecClose

end
end Merge_StairField2V3ExitRecClose_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairField2V3JuncSelFacts_at_StairSideA` -/
section Merge_StairField2V3JuncSelFacts_at_StairSideA

/-!
# LT43a: site facts for the selected half of the row-425 junction

Definitions (`bPairs`, `cleanRec`, `ExtraSel`, `Zrec`, `Zsel`) and the finite site
facts (all `decide +kernel` on explicit site lists, no program is evaluated except
the ten-site packet codec in `closing425`) used by `StairField2V3JuncSel`.

Coordinates: *record* labels are the labels of `pullState phaseHost t0` (the record
walk state); *tail* labels are the labels of the codec programs (`orient 425`,
`pack 87`), which act on record label `phaseRelabel q`; *outer* labels are those of
`t0` (record label `q` sits on outer label `phaseHost q`).
-/

section

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

namespace ECDSAAdd.Entrant.StairField2V3JuncSel

open ECDSAAdd Arithmetic RecordedQuantum Challenge
open MappedCompressed
open StairPhysicalLayout StairOuterPlacement StairField2V3Seg StairField2V3Codec
open StairField2V3Unpack StairField2V3Pack StairField2V3End StairField2V3SegFacts








/-- The same set in outer labels. -/
def Zsel : List Wire := Zrec.map Rolling1588Lifetime.phaseHost

theorem Zsel_eq : Zsel = (List.range 88).map (fun k => base (770 + k)) ++ [base 511, base 512] := by
  decide +kernel

theorem bPairs_nodup : (moveSites bPairs).Nodup :=
  StairLoan.nodup_of_mask _ (by decide +kernel)

theorem fS_map : (fullS 87).map (fun q => OB5.sig 424 (phaseRelabel q)) =
    (W.compactSkywalkSignPoolA base 425).retained := by
  decide +kernel

theorem fD_eq : fullD 87 = (List.range 88).map bSite := by
  decide +kernel


theorem fB_map : (List.range 88).map (fun k => OB5.sig 424 (base (770 + k))) =
    (W.compactSkywalkSignPoolB base 425).retained := by
  decide +kernel

theorem letter_map : OB5.sig 424 (phaseRelabel (letterSite 424)) = base 424 := by
  decide +kernel




/-- **The row-425 collision.**  The two hole sites of packet 84 are the D-rail site
`bSite 83` and the carry site `cSite 83` of the budget-87 codec layout. -/
theorem pk_collide : StairField2V3Packet.packetSite 84 5 = bSite 83 ∧
    StairField2V3Packet.packetSite 84 9 = cSite 83 := by
  decide +kernel




theorem pk_sig : ∀ r ∈ List.finRange 10,
    OB5.sig 424 (StairField2V3Packet.packetSite 84 r) = History5.historyMap base 420 r := by
  decide +kernel




theorem fp_symm : ∀ r ∈ futurePayload 87,
    Rolling1588Lifetime.phaseHost.symm (fieldPlace r) = phaseRelabel r := by
  decide +kernel





theorem topK6 : base 2409 ∈ packSites 87 := by
  decide +kernel

/-- The record packet of tick 425 is packet 84 in the `sig 511` placement. -/
theorem closing425 :
    renameProgram (OB5.sig 425) (Rolling1588.Integer.packFirst base true 425) =
      renameProgram (OB5.sig 511) (Rolling1588.encodeGroup base true 84) := by
  decide +kernel

/-- Packet 84's ten sites carry the same label in record, tail and outer coordinates. -/
theorem pk_fixed : ∀ q ∈ pk 84, Rolling1588Lifetime.phaseHost q = q ∧ fieldPlace q = q ∧
    Rolling1588Lifetime.phaseHost.symm q = q := by
  decide +kernel



end ECDSAAdd.Entrant.StairField2V3JuncSel

end
end Merge_StairField2V3JuncSelFacts_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairField2V3JuncSel2Facts_at_StairSideA` -/
section Merge_StairField2V3JuncSel2Facts_at_StairSideA

/-!
# LT43f: site facts for the selected half of the row-425 junction (repaired first pack)

The repaired first pack is `xRelabel (orient 425) · packet 84 · phaseBMove ·
phaseRelabel (pack 87)` (`StairV3Primitives.firstPack`).  This file holds the
definitions (`cleanRec2`, `ExtraSel`, `XS`) and the finite site facts (all
`decide +kernel` on explicit site lists; the only program evaluated is the 88-gate
orientation, for one non-membership).  Coordinates as in `StairField2V3JuncSelFacts`.
-/

section

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

namespace ECDSAAdd.Entrant.StairField2V3JuncSel2

open ECDSAAdd Arithmetic RecordedQuantum Challenge
open MappedCompressed
open StairPhysicalLayout StairOuterPlacement StairField2V3Seg StairField2V3Codec
open StairField2V3Unpack StairField2V3Pack StairField2V3End StairField2V3SegFacts
open StairField2V3JuncSel StairV3Primitives








theorem xwork : ∀ q ∈ StairCodec.workSites (physicalLayout 87) 87 ++ hosts 87,
    q ≠ bSite 87 → xRelabel q = phaseRelabel q :=
  fun q hq hne => xSwap_fix _ (work_unmoved q hq hne)

/-! K6 (replay budget): the non-membership in the orientation's wires by one pass over its
instruction list (no `Finset` of wires is built). -/

def k6corrWs : List Correction → List Wire
  | [] => []
  | .Z t :: cs => t :: k6corrWs cs
  | .CZ a b :: cs => a :: b :: k6corrWs cs

def k6instrWs : Instr → List Wire
  | .X t => [t]
  | .CX c t => [c, t]
  | .CCX a b t => [a, b, t]
  | .measureX t c0 c1 => t :: (k6corrWs c0 ++ k6corrWs c1)

theorem k6_mem_corrWs (q : Wire) (cs : List Correction) :
    q ∈ k6corrWs cs ↔ q ∈ correctionWires cs := by
  induction cs with
  | nil => simp [k6corrWs, correctionWires]
  | cons c cs ih =>
      cases c <;> simp [k6corrWs, correctionWires, ih]

theorem k6_mem_instrWs (q : Wire) (i : Instr) : q ∈ k6instrWs i ↔ q ∈ i.wires := by
  cases i <;> simp [k6instrWs, Instr.wires, k6_mem_corrWs]

theorem k6_not_mem_wires (x : Wire) : ∀ (P : Program),
    P.all (fun i => (k6instrWs i).all (fun q => !Nat.beq q x)) = true → x ∉ wires P
  | [], _ => by simp [wires]
  | i :: P, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    rw [wires, Finset.mem_union]
    rintro (hx | hx)
    · have t := List.all_eq_true.mp h.1 x ((k6_mem_instrWs x i).mpr hx)
      simp [Nat.beq_refl] at t
    · exact k6_not_mem_wires x P h.2 hx

theorem c83 : cSite 83 ∉ wires (StairV3Primitives.orient 425) ∧ cSite 83 ∉ fullS 87 ∧
    cSite 83 ∉ fullD 87 ∧ phaseRelabel (cSite 83) = cSite 83 ∧
    phaseRelabel (bSite 83) = bSite 83 ∧ cSite 83 ∉ moveSites bPairs ∧
    cSite 83 ∈ packSites 87 ∧ bSite 83 ∈ packSites 87 ∧
    cSite 83 ∈ cleanList 87 ∧ (83 : Nat) ∈ List.range 87 ∧
    (physicalLayout 87).D 83 = bSite 83 :=
  ⟨k6_not_mem_wires _ _ (by decide +kernel), by decide +kernel⟩

theorem c83ne : (∀ q ∈ letterSite 424 :: fullS 87, q ≠ cSite 83) ∧
    ∀ k ∈ List.range 88, bSite k ≠ cSite 83 := by
  decide +kernel








theorem pk_sig425 : ∀ r ∈ List.finRange 10,
    OB5.sig 425 (History5.historyMap base 420 r) = StairField2V3Packet.packetSite 84 r := by
  decide +kernel

theorem cleanB_mem (k : Nat) (hk : k ∈ List.range 88) (h83 : k ≠ 83) : bSite k ∈ cleanRec2 :=
  List.mem_append_left _ (List.mem_map.mpr
    ⟨k, List.mem_filter.mpr ⟨hk, decide_eq_true h83⟩, rfl⟩)

theorem cleanW_mem (q : Wire) (hq : q ∈ StairCodec.workSites (physicalLayout 87) 87 ++ hosts 87)
    (hc : q ≠ cSite 83) : phaseRelabel q ∈ cleanRec2 :=
  List.mem_append_right _ (List.mem_map.mpr
    ⟨q, List.mem_filter.mpr ⟨hq, decide_eq_true hc⟩, rfl⟩)

end ECDSAAdd.Entrant.StairField2V3JuncSel2

end
end Merge_StairField2V3JuncSel2Facts_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairField2V3JuncSel2_at_StairSideA` -/
section Merge_StairField2V3JuncSel2_at_StairSideA

/-!
# LT43f: the selected half of the row-425 junction and the first-row round trip

On an admissible tick-424 state `t0` (`StairField2V3Final.Adm ExtraSel x t0`) the
repaired selected first pack
`selJ0 P = phaseHost (xRelabel orient 425 · packet 84 · phaseBMove · pack 87)`

* keeps the phase;
* writes the compact checkpoint `cmpBits 87 x` on `fieldPlace '' futurePayload 87`;
* writes the record's encoded packet 84 (`recVal origin`) on packet 84's ten sites
  (off `Δv 87`; the raw letters `420..424` are replaced by their five-trit code);
* everywhere else off `Δv 87` leaves `t0` cleared on `Zsel`.

`traj` collects the forward-trajectory facts; `junc_sel` and `firstTrip_sel` follow.
-/

section

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

namespace ECDSAAdd.Entrant.StairField2V3JuncSel2

open ECDSAAdd Arithmetic RecordedQuantum Challenge
open MappedCompressed
open StairPhysicalLayout StairOuterPlacement StairField2V3Seg StairField2V3Codec
open StairField2V3Unpack StairField2V3Pack StairField2V3End StairField2V3SegFacts
open StairField2V3SegSpec StairField2V3Entry StairField2V3Delta
open StairField2V3ExitStepsR StairField2V3ExitPlanR StairField2V3Final
open StairField2V3JuncSel StairV3Primitives

attribute [local irreducible] run wires Rolling1588.Integer.regularForward Rolling1588.Integer.encodePrefix Rolling1588.allEncode Rolling1588.encodeGroup StairPhysicalPrimitives.pack

/-! ## Generic helpers -/

theorem regValue_map2 {α : Type} (f g : α → Wire) (s t : BasisState) :
    ∀ L : List α, (∀ k ∈ L, s (f k) = t (g k)) →
      regValue (L.map f) s = regValue (L.map g) t
  | [], _ => rfl
  | k :: L, h => by
      have ih := regValue_map2 f g s t L (fun k' hk' => h k' (List.mem_cons_of_mem _ hk'))
      have h0 := h k (List.mem_cons.mpr (Or.inl rfl))
      show (if s (f k) then 1 else 0) + 2 * regValue (L.map f) s =
        (if t (g k) then 1 else 0) + 2 * regValue (L.map g) t
      rw [ih, h0]

theorem signedRegValue_map2 {α : Type} (f g : α → Wire) (s t : BasisState) (L : List α)
    (h : ∀ k ∈ L, s (f k) = t (g k)) :
    signedRegValue (L.map f) s = signedRegValue (L.map g) t := by
  unfold signedRegValue
  rw [regValue_map2 f g s t L h, List.length_map, List.length_map]

theorem signedRegValue_mapW (g : Wire → Wire) (s t : BasisState) (L : List Wire)
    (h : ∀ q ∈ L, s q = t (g q)) :
    signedRegValue L s = signedRegValue (L.map g) t := by
  have e := signedRegValue_map2 (fun q : Wire => q) g s t L h
  rwa [List.map_id'] at e

/-- Every raw letter pair of the walk of `x` is a legal trit. -/
theorem code_legal (x j : Nat) :
    ((SkywalkTrace.code (SkywalkTrace.next^[j]
        (SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int)))).1 &&
      (SkywalkTrace.code (SkywalkTrace.next^[j]
        (SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int)))).2) = false := by
  obtain ⟨hp0, hodd, -⟩ := p_facts
  obtain ⟨G, S, henc⟩ := SkywalkTrace.iter_encoded j false false (SkywalkNat.init x ECDSAAdd.p)
    hp0 hodd
  have valid := SkywalkNat.iter_valid j (SkywalkNat.init x ECDSAAdd.p) hp0 hodd
  have henc' : SkywalkTrace.next^[j]
      (SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int)) =
      SkywalkRails.encode G S ((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u : Int)
        ((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v : Int) := henc
  rw [henc']
  exact SkywalkRails.ternary_history G S _ _ (by omega) (by omega)
    (by exact_mod_cast valid.2.1)

/-- The raw record stage holds the transcript letters on every completed packet. -/
theorem raw_packet_base (x : Nat) (origin : BasisState) (hx : TraceOK x origin)
    (raw : BasisState) (e : Nat)
    (fpast : ∀ j, j < e → raw (base j) =
        (SkywalkTrace.code (SkywalkTrace.next^[j]
          (SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int)))).1 ∧
      raw (base (1028 + j)) =
        (SkywalkTrace.code (SkywalkTrace.next^[j]
          (SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int)))).2)
    (k : Nat) (hk : 5 * k + 5 ≤ e) (he : e ≤ 512) (r : Fin 10) :
    raw (History5.historyMap base (5 * k) r) = origin (History5.historyMap base (5 * k) r) := by
  have hr := r.isLt
  unfold History5.historyMap History5.historyId
  by_cases hc : r.val % 2 = 0
  · simp only [hc, ↓reduceIte]
    obtain ⟨o1, -⟩ := StairField2V3Trace.origin_letters x origin hx (5 * k + r.val / 2) (by omega)
    rw [(fpast (5 * k + r.val / 2) (by omega)).1, o1]
  · simp only [hc, ↓reduceIte]
    obtain ⟨-, o2⟩ := StairField2V3Trace.origin_letters x origin hx (5 * k + r.val / 2) (by omega)
    rw [show 1028 + 5 * k + r.val / 2 = 1028 + (5 * k + r.val / 2) by omega,
      (fpast (5 * k + r.val / 2) (by omega)).2, o2]

/-! ## The four steps of the first pack, in record coordinates -/

abbrev W0 (t0 : State) : State := pullState Rolling1588Lifetime.phaseHost t0

abbrev W1 (c1 : List Bool) (t0 : State) : State :=
  run (renameProgram xRelabel (StairV3Primitives.orientFlip 425)) c1 (W0 t0)

abbrev W2 (c1 c2 : List Bool) (t0 : State) : State :=
  run (renameProgram (OB5.sig 425) (Rolling1588.Integer.packFirst base true 425)) c2
    (W1 c1 t0)

abbrev W3 (c1 c2 c3 : List Bool) (t0 : State) : State := run phaseBMove c3 (W2 c1 c2 t0)

abbrev W4 (c1 c2 c3 c4 : List Bool) (t0 : State) : State :=
  run (renameProgram phaseRelabel (StairPhysicalPrimitives.pack 87)) c4 (W3 c1 c2 c3 t0)


theorem bool_phase (a b c : Bool) (h : (a ^^ b) = (c ^^ c)) : a = b := by
  revert h
  cases a <;> cases b <;> cases c <;> simp


/-! ## The selected half of the junction -/



/-! ## The junction from the two halves (with the packet-84 class) -/


end ECDSAAdd.Entrant.StairField2V3JuncSel2

end
end Merge_StairField2V3JuncSel2_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairField2V3JuncSel2Final_at_StairSideA` -/
section Merge_StairField2V3JuncSel2Final_at_StairSideA

/-!
# LT43f: the row-425 junction on the repaired first pack

* `extraSel_genuine`: the extra admissibility fact `ExtraSel` (clean sites of the
  tick-424 record state) holds on every `prefixW` image of a division input;
* `junc_sel_ref`: the selected half in the shape of LT43b's combinator
  `StairField2V3JuncRef.junctionG_of_halves`;
* `junc`: the junction `JunctionG P x (Adm ExtraSel x)`.
-/

section

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

namespace ECDSAAdd.Entrant.StairField2V3JuncSel2

open ECDSAAdd Arithmetic RecordedQuantum Challenge
open MappedCompressed
open StairPhysicalLayout StairOuterPlacement StairField2V3Seg
open StairField2V3SegFacts StairField2V3Entry StairField2V3Delta
open StairField2V3ExitStepsR StairField2V3Final
open StairField2V3JuncSel StairField2V3JuncRefWalk




theorem pk_iff : (∀ q ∈ pk 84, q ∈ StairField2V3JuncRef.pk84) ∧
    ∀ q ∈ StairField2V3JuncRef.pk84, q ∈ pk 84 := by
  decide +kernel

theorem z_iff : (∀ q ∈ Zsel, q ∈ StairField2V3JuncRef.Zref) ∧
    ∀ q ∈ StairField2V3JuncRef.Zref, q ∈ Zsel := by
  -- K4C (replay budget): symbolic, from the explicit form `Zsel_eq` (no list evaluation).
  rw [Zsel_eq]
  constructor
  · intro q hq
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    simp only [StairField2V3JuncRef.Zref, List.mem_cons]
    rcases hq with h | h | h
    · exact Or.inr (Or.inr h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · intro q hq
    simp only [StairField2V3JuncRef.Zref, List.mem_cons] at hq
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    rcases hq with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact Or.inl h

attribute [local irreducible] run wires W.compactSkywalkForward Rolling1588.stackForward Rolling1588.allEncode Rolling1588.encodeGroup Rolling1588.Integer.regularForward Rolling1588.Integer.compactForward Rolling1588.Integer.encodePrefix skywalkArithmeticClear FrontierEntry1591Native.forward





end ECDSAAdd.Entrant.StairField2V3JuncSel2

end
end Merge_StairField2V3JuncSel2Final_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairField2V3TripLT42_at_StairSideA` -/
section Merge_StairField2V3TripLT42_at_StairSideA

/-!
# LT42: the row round trip `RowTripT` for the five middle rows (exit side)

`RowTripT P B B' ℓ e` (LT24, `StairField2V3ExitRSeg`): on every admissible row
input (compact checkpoint of row `B`, clean `scratchT B B'`) the reverse segment
undoes the forward one, for independent tapes.

* On a shadow-clean input (`zeroHigh u`) LT24's `rowPieces_chain_decoded` gives
  the six primitive trips; its premises are the forward-trajectory facts of
  `StairField2V3SegSpec.core` (`traj`: closing-packet sites carry the transcript,
  `CodecInput` of the next row after orientation).
* Both segments only touch labels `< base 4000` (`seg_low`, `rev_low`), so the
  identity transfers to an arbitrary input (`low_pair`).
-/

section

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

namespace ECDSAAdd.Entrant.StairField2V3TripLT42

open ECDSAAdd Arithmetic RecordedQuantum Challenge
open MappedCompressed
open StairPhysicalLayout StairField2V3Seg StairField2V3Codec StairField2V3Unpack StairField2V3Pack
open StairField2V3End StairField2V3Decode StairField2V3Walk StairField2V3SegFacts StairField2V3SegFacts2
open StairField2V3SegSpec

/-! ## Per-pair facts -/

def FactsTrip (B B' : Nat) : Prop :=
  B ≠ 12 ∧ 5 < startFor B' ∧ startFor B' % 5 = 0 ∧ startFor B' ≤ 511 ∧
  startFor B' ∈ StairField2V3ExitRowTrips.rowLetters ∧ startFor B' ≠ 5 ∧
  History5.packDue (startFor B') = true ∧
  (∀ r : Fin 10, OB5.sig (startFor B') (History5.historyMap base (startFor B' - 5) r) =
    StairField2V3Packet.packetSite (kk B') r)

theorem factsTrip_ok (B B' : Nat) (h : (B, B') ∈ rowPairs) : FactsTrip B B' := by
  rcases pairs_cases B B' h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals unfold FactsTrip; decide +kernel

/-! ## Locality below the shadow range -/

theorem low_pair (P : Program) (hP : ∀ q ∈ wires P, q < base 4000) (m : List Bool)
    (s t : State) (h : ∀ q, q < base 4000 → s.basis q = t.basis q) :
    ((run P m s).phase ^^ s.phase) = ((run P m t).phase ^^ t.phase) ∧
    (∀ q, q < base 4000 → (run P m s).basis q = (run P m t).basis q) ∧
    (∀ q, base 4000 ≤ q → (run P m s).basis q = s.basis q) := by
  have agree : ∀ q ∈ wires P, s.basis q = t.basis q := fun q hq => h q (hP q hq)
  have inc := run_local_increment P s t m agree
  refine ⟨inc.1, ?_, ?_⟩
  · intro q hq
    by_cases hw : q ∈ wires P
    · exact inc.2 q hw
    · rw [run_preserves_outside _ _ _ q hw, run_preserves_outside _ _ _ q hw]
      exact h q hq
  · intro q hq
    exact run_preserves_outside _ _ _ q (fun hw => absurd (hP q hw) (Nat.not_lt.mpr hq))


/-! ## The forward trajectory (from `StairField2V3SegSpec.core`) -/


/-! ## The row round trip -/








end ECDSAAdd.Entrant.StairField2V3TripLT42

end
end Merge_StairField2V3TripLT42_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairField2V3LastTraj_at_StairSideA` -/
section Merge_StairField2V3LastTraj_at_StairSideA

/-!
# LT43c: the last step of field 2 — forward trajectory to tick 504 and the terminal round trip

Tail coordinates, terminal row (budget 12, ticks 500 .. 504).

* `traj504`: on a shadow-clean state holding the compact checkpoint of row 500 and
  clean on `CT`, after `unpack 12 · tick 500 · middle 501..504` the state agrees
  (off the virtual sites) with a moved record stage at tick 505;
* `termVirtual`: LT24's `TermVirtual` at that state (record state at tick 505 of a
  stage-1 trajectory, through `terminalPerm`);
* `trip_clean` / `trip_tail`: `reverseLast ∘ forwardLast = id` (shadow-clean, then
  arbitrary shadow labels);
* `lastTrip_of_clean`: `LastTrip Φ` for every `Φ` that implies `CleanT`.
-/

section

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

namespace ECDSAAdd.Entrant.StairField2V3LastTraj

open ECDSAAdd Arithmetic RecordedQuantum Challenge
open MappedCompressed
open StairPhysicalLayout StairField2V3Seg StairField2V3Codec StairField2V3Unpack StairField2V3Pack
open StairField2V3End StairField2V3Decode StairField2V3Walk StairField2V3SegFacts StairField2V3SegFacts2
open StairField2V3SegSpec StairField2V3LastStage




theorem zw12 : zeroWire ∉ midTicks 12 ∧ zeroWire ∉ midPackets 12 := by
  decide +kernel

theorem h12 : (12 : Nat) ∈ budgets := by decide

theorem pre2_of (u : State)
    (preC : ∀ r ∈ CT, r ∉ futurePayload 12 → u.basis r = false) :
    ∀ r ∈ rowSites 12 ++ allBC, r ∉ futurePayload 12 → u.basis r = false := by
  intro r hr hf
  exact preC r (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hr))) hf


/-! ## The virtual record state at the terminal link -/





/-! ## K4C (replay budget): `Chk` on literal bit masks, one pass per program

`Chk` tested membership in `ZList 12`, `walkSites 12`, `CT`, `futurePayload 12`,
`unpackSites 12` and the sign pools by list scans, re-evaluated per wire, and the support of
each block was a `Finset` union.  Every list is now a literal mask (checked once below), and
each block is checked by one linear pass over its instructions (`k4cAll`). -/






















theorem k4c_chk_all' {f : Wire → Wire} {P : Program}
    (h : k4cAll (fun q => decide (k4cChk (f q))) P = true) :
    ∀ q ∈ wires P, Chk (f q) :=
  fun q hq => k4c_chk (f q) (of_decide_eq_true (k4cAll_sound h q hq))




theorem chk_step : ∀ q ∈ wires StairExitLT24Term.step505, Chk q :=
  k4c_chk_all (by decide +kernel)

theorem chk_carry : ∀ q ∈ StairExitLT24.carryR, Chk q :=
  k4c_chk_list (f := id) (by decide +kernel)

theorem csite_wm : ∀ k, k < 5 → cSite k = wm (1540 + k) := by
  decide +kernel


/-! ## The terminal round trip in tail coordinates -/


theorem low12 :
    (∀ q ∈ StairPhysicalPrimitives.rowSitesL 12, q < base 4000) ∧
      (∀ q ∈ StairTerminalV3.forwardSites, q < base 4000) ∧
      (∀ q ∈ StairTerminalV3.reverseSites, q < base 4000) ∧
      (∀ q ∈ CT, q < base 4000) ∧ (∀ q ∈ futurePayload 12, q < base 4000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel


section
/- K4C (elaboration): without this the elaborator unfolds `StairPhysicalPrimitives.pack 12`
while matching `pack_rows` against `StairExitLT24.P.pack 12` (≈ 145 s); the kernel is unaffected. -/
attribute [local irreducible] StairPhysicalPrimitives.pack


end


/-! ## `LastTrip` -/


theorem notΔ (r : Wire) (hr : r ∉ futurePayload 12) :
    StairOuterPlacement.fieldPlace r ∉ StairField2V3Delta.Δv 12 := by
  intro h
  simp only [StairField2V3Delta.Δv, List.mem_toFinset, List.mem_map] at h
  obtain ⟨f, hf, he⟩ := h
  have := StairField2V3Delta.fieldPlace_injective he
  subst this
  exact hr hf


end ECDSAAdd.Entrant.StairField2V3LastTraj

end
end Merge_StairField2V3LastTraj_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairField2V3LastTail_at_StairSideA` -/
section Merge_StairField2V3LastTail_at_StairSideA

/-!
# LT43c: the terminal division segment `forwardLast` in tail coordinates

`lastTail`: from the compact checkpoint of row 500 (clean `CT`), `forwardLast`
writes the record's encoded packets 100/101 and `g 510` on the payload, the
terminal letter `g 511 = 1` on `base 2409`, the history letter `s 510` on
`base 1797`, leaves every other label of `CT` clean and touches nothing else.
-/

section

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

namespace ECDSAAdd.Entrant.StairField2V3LastTail

open ECDSAAdd Arithmetic RecordedQuantum Challenge
open MappedCompressed
open StairPhysicalLayout StairField2V3Seg StairField2V3Decode StairField2V3SegFacts
open StairField2V3SegSpec StairField2V3LastStage StairField2V3LastTraj StairField2V3LastRec

/-- Stage ids of the moved carries and released rail-`b` bits (clean at tick 505). -/
def zcand : List Nat := List.range' 779 79 ++ List.range' 1540 87

abbrev FsClass (r : Wire) : Prop :=
  (r ∈ pk 100 ++ pk 101 ∧ StairTerminalV3.terminalPerm r = r) ∨
    (r = base 510 ∧ StairTerminalV3.terminalPerm r = base 510) ∨
    (r = base 2409 ∧ StairTerminalV3.terminalPerm r = base 511) ∨
    (r = base 1797 ∧ StairTerminalV3.terminalPerm r = base 1543) ∨
    (StairTerminalV3.terminalPerm r ∈ (List.range' 512 516).map base ∧ r ∉ futurePayload 12)

/-- K6 (replay budget): the bit mask of `walkSites 12` as a literal, checked once and shared. -/
def k6walk12 : Nat :=
  0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000094a5294a5294a52800000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000037ff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

theorem k6_walk12_eq : StairLoan.maskOf (walkSites 12) = k6walk12 := by
  decide +kernel

theorem k6_mem_walk12 (q : Nat) : q ∈ walkSites 12 ↔ k6walk12.testBit q = true := by
  rw [← k6_walk12_eq, StairLoan.testBit_maskOf, decide_eq_true_iff]

/-- K6 (replay budget): `terminalPerm` as a fold of `Nat.beq` exchanges. -/
def k6tpF : List (Wire × Wire) → Nat → Nat
  | [], q => q
  | p :: ps, q => k6tpF ps (StairPlaceFast.swB p.1 p.2 q)

theorem k6_tpF_eq : ∀ (l : List (Wire × Wire)) (q : Wire),
    (l.foldr (fun p e => (Equiv.swap p.1 p.2).trans e) (Equiv.refl Wire)) q = k6tpF l q
  | [], q => rfl
  | p :: ps, q => by
    rw [List.foldr_cons, Equiv.trans_apply, k6_tpF_eq ps, StairPlaceFast.swap_eq_sw,
      ← StairPlaceFast.swB_eq]
    rfl

theorem k6_tp_eq (q : Wire) : StairTerminalV3.terminalPerm q = k6tpF StairTerminalV3.terminalSwaps q :=
  k6_tpF_eq _ q

theorem fs_chk : ∀ r ∈ StairTerminalV3.forwardSites,
    StairTerminalV3.terminalPerm (StairTerminalV3.terminalPerm r) = r ∧
      Chk (StairTerminalV3.terminalPerm r) := by
  -- K6 (replay budget): the pool memberships as bit tests on the pool masks
  have eA : ∀ q, q ∈ (W.compactSkywalkSignPoolA base 505).released ↔
      (StairLoan.maskOf (W.compactSkywalkSignPoolA base 505).released).testBit q = true :=
    fun q => k1_mem_mask _ _
  have eB : ∀ q, q ∈ (W.compactSkywalkSignPoolB base 505).released ↔
      (StairLoan.maskOf (W.compactSkywalkSignPoolB base 505).released).testBit q = true :=
    fun q => k1_mem_mask _ _
  have eRA : ∀ q, q ∈ (W.compactSkywalkSignPoolA base 505).retained ↔
      (StairLoan.maskOf (W.compactSkywalkSignPoolA base 505).retained).testBit q = true :=
    fun q => k1_mem_mask _ _
  have eRB : ∀ q, q ∈ (W.compactSkywalkSignPoolB base 505).retained ↔
      (StairLoan.maskOf (W.compactSkywalkSignPoolB base 505).retained).testBit q = true :=
    fun q => k1_mem_mask _ _
  have e1 : ∀ q, q ∈ CT ↔ (StairLoan.maskOf CT).testBit q = true := fun q => k1_mem_mask _ _
  have e4 : ∀ q, q ∈ ZList 12 ↔ (StairLoan.maskOf (ZList 12)).testBit q = true :=
    fun q => k1_mem_mask _ _
  have e5 : ∀ q, q ∈ unpackSites 12 ↔ (StairLoan.maskOf (unpackSites 12)).testBit q = true :=
    fun q => k1_mem_mask _ _
  simp only [Chk, ChkI, ValI, ZeroI, KZ, eA, eB, eRA, eRB, e1, e4, e5, k6_mem_walk12, mem_fp, k6_tp_eq]
  decide +kernel

theorem fs_class : ∀ r ∈ StairTerminalV3.forwardSites, FsClass r := by
  decide +kernel

theorem fp_class : ∀ r ∈ futurePayload 12, r ∈ StairTerminalV3.forwardSites ∧
    r ≠ base 2409 ∧ r ≠ base 1797 := by
  decide +kernel

theorem pk_class : ∀ r ∈ pk 100 ++ pk 101, r ∈ futurePayload 12 ∨ r ∈ holes 100 ++ holes 101 := by
  decide +kernel

theorem zcand_ok : ∀ id ∈ zcand, 500 ≤ id ∧ ¬ (1028 ≤ id ∧ id < 1528) ∧ id ≠ 1797 ∧
    ((500 ≤ id ∧ id < 1028) ∨ 1528 ≤ id) ∧ ZeroI id := by
  -- K6 (replay budget): the released-pool memberships as bit tests on the pool masks
  have eA : ∀ q, q ∈ (W.compactSkywalkSignPoolA base 505).released ↔
      (StairLoan.maskOf (W.compactSkywalkSignPoolA base 505).released).testBit q = true :=
    fun q => k1_mem_mask _ _
  have eB : ∀ q, q ∈ (W.compactSkywalkSignPoolB base 505).released ↔
      (StairLoan.maskOf (W.compactSkywalkSignPoolB base 505).released).testBit q = true :=
    fun q => k1_mem_mask _ _
  simp only [ZeroI, eA, eB]
  decide +kernel

theorem rest12 : ∀ r ∈ unpackSites 12 ++ walkSites 12,
    (r ∈ CT ∨ r ∈ futurePayload 12) ∧
      (r ∈ StairTerminalV3.forwardSites ∨ r = zeroWire ∨ (r ∈ ZList 12 ∧ r ∉ walkSites 12) ∨
        r ∈ zcand.map wm) := by
  -- K6 (replay budget): every membership in a fixed list as a bit test on its mask
  have e1 : ∀ q, q ∈ CT ↔ (StairLoan.maskOf CT).testBit q = true := fun q => k1_mem_mask _ _
  have e2 : ∀ q, q ∈ StairTerminalV3.forwardSites ↔
      (StairLoan.maskOf StairTerminalV3.forwardSites).testBit q = true := fun q => k1_mem_mask _ _
  have e3 : ∀ q, q ∈ zcand.map wm ↔ (StairLoan.maskOf (zcand.map wm)).testBit q = true :=
    fun q => k1_mem_mask _ _
  have e4 : ∀ q, q ∈ ZList 12 ↔ (StairLoan.maskOf (ZList 12)).testBit q = true :=
    fun q => k1_mem_mask _ _
  simp only [e1, e2, e3, e4, k6_mem_walk12, mem_fp]
  decide +kernel

theorem fs_CT : ∀ r ∈ StairTerminalV3.forwardSites, r ∈ CT := fun _ hr =>
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hr))

theorem recVal_510 (origin : BasisState) :
    recVal origin (base 510) = origin (base 510) := by
  rw [recVal_defLR]
  rw [sig_low 510 (by omega)]
  exact run_preserves_outside _ _ _ _
    (allEncode_avoid base base_injective 102 510 (by omega))

theorem bool3 (a b c : Bool) (h : (a ^^ b) = (c ^^ c)) : a = b := by
  cases a <;> cases b <;> cases c <;> simp at h ⊢





end ECDSAAdd.Entrant.StairField2V3LastTail

end
end Merge_StairField2V3LastTail_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairField2V3LastSpec_at_StairSideA` -/
section Merge_StairField2V3LastSpec_at_StairSideA

/-!
# LT43c + LT47: the division last step of field 2 (fixed program, defect 2)

* `ftSpecX`: the terminal forward block `FT` maps the selected state to `sxState`
  (record state with `s 510` on the host and `base 511` set);
* LT47: `lastSeg = FT ++ SXW` (`SXW` = unprefix ; setup ; X ; clearProgram);
  `lastΦx` (window image + parity read between the windows), `sx_pinned_bwd`,
  `ftSpec_pinned`, `lastSpec_pinned`, `lastTrip_pinned`.
-/

section

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.StairField2V3LastSpec

open ECDSAAdd Arithmetic RecordedQuantum Challenge
open MappedCompressed
open StairField2V3Replay StairField2V3Entry StairField2V3Delta StairField2V3Seg
open StairPhysicalLayout StairOuterPlacement
open StairField2V3LastTraj StairField2V3LastTail

theorem place_facts : fieldPlace (base 2409) = base 511 ∧
    fieldPlace (base 1797) = FrontierEntry1591Field.host ∧
    base 2409 ∈ CT ∧ base 1797 ∈ CT ∧ base 2409 ∉ futurePayload 12 ∧
    base 1797 ∉ futurePayload 12 := by
  decide +kernel


-- assemble.py: dropped ECDSAAdd.Entrant.StairField2V3LastSpec.k4l_pullOut
-- assemble.py: dropped ECDSAAdd.Entrant.StairField2V3LastSpec.k4l_pullOut_phase
-- assemble.py: dropped ECDSAAdd.Entrant.StairField2V3LastSpec.k4l_pullIn_phase
-- assemble.py: dropped ECDSAAdd.Entrant.StairField2V3LastSpec.k4l_sx_phase
-- assemble.py: dropped ECDSAAdd.Entrant.StairField2V3LastSpec.k4l_sx_basis
theorem origin_s510 (x : Nat) (origin : BasisState) (hx : TraceOK x origin) :
    origin (base 1538) = s510 x :=
  (StairField2V3Trace.origin_letters x origin hx 510 (by omega)).2


theorem phi_zero (x : Nat) (b : BasisState) (h : lastΦx x b) :
    b FrontierEntry1591Field.host = false ∧ b (base 511) = false := by
  obtain ⟨p511, phost, c2409, c1797, f2409, f1797⟩ := place_facts
  constructor
  · rw [← phost]
    exact h.1 _ c1797 f1797
  · rw [← p511]
    exact h.1 _ c2409 f2409

/-- The selected setup between the windows takes the record state to `sxState`. -/
theorem sx_pinned_bwd (x : Nat) (t : State) (h : lastΦx x t.basis) (m : List Bool) :
    run StairField2V3Win.SXW m t = StairField2V3Win.sxState (s510 x) t := by
  obtain ⟨hcl, s1, hw, hpar⟩ := h
  exact StairField2V3Win.sxw_bwd t s1 hw (phi_zero x _ ⟨hcl, s1, hw, hpar⟩).1
    (phi_zero x _ ⟨hcl, s1, hw, hpar⟩).2 _ hpar m




end ECDSAAdd.Entrant.StairField2V3LastSpec

end
end Merge_StairField2V3LastSpec_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairLoanRecordExitKernel_at_StairSideA` -/
section Merge_StairLoanRecordExitKernel_at_StairSideA

/-!
# The loaned record-shaped multiplication kernel equals the record kernel

Level 3: `exitFieldHostedShape bestLoans` equals `Rolling1588.exitFieldHosted`
on the record's `exit_frame` input (record hosting lemmas on both sides,
Level 2 equality in the middle, forced control bit removed by
`Stack5.local_replace`).

Level 4: on `ExitPre k`, the record-shaped kernel
`renameProgram phaseHost (Rolling1588TickGap.firstPhase false) ++
 (exitFieldHostedShape bestLoans ++ renameProgram phaseHost
   (ParityXExitInverse23Kernel.lastXN k))`
equals `ParityXExitInverse23Kernel.kernelXN k`: both reduce through the
record's parametric `hostedN` to `put` of the `lastX` kernel, whose output
the record's parametric `hostedX` pins completely.
-/

section

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.StairLoanRecordExitKernel

open ECDSAAdd Arithmetic RecordedQuantum Challenge
open MappedCompressed Secp256k1 BalancedField
open StairLoanRecordShape StairLoanRecordSupport StairLoanExitSupport
  StairLoanRecordExit

attribute [local irreducible] wires run

/-! ## Copies of private record helpers -/

private theorem field_flags {isA : Bool} (origin : BasisState)
    (ctx : FrontierReplay1591.Context origin) (X Y : Fp) (state : State)
    (input : Rolling1588Frame.EncodedFieldFrame isA origin X Y state) :
    state.basis (base 2409) = false ∧ state.basis (base 2410) = false := by
  have a := Rolling1588Frame.field_special_at origin X Y state 2409 (by simp)
    input
  have b := Rolling1588Frame.field_special_at origin X Y state 2410 (by simp)
    input
  have fa : OB5.sig 511 (base 2409) = base 2409 := by decide
  have fb : OB5.sig 511 (base 2410) = base 2410 := by decide
  exact ⟨(fa ▸ a).trans ctx.hg0, (fb ▸ b).trans ctx.hs0⟩

private theorem canonical_flags {isA : Bool} (origin : BasisState)
    (ctx : FrontierReplay1591.Context origin) (X Y : Fp) (state : State)
    (input : Rolling1588Frame.EncodedCanonicalFrame isA origin X Y state) :
    state.basis (base 2409) = false ∧ state.basis (base 2410) = false := by
  have a := Rolling1588Frame.canonical_special_at origin X Y state 2409
    (by simp) input
  have b := Rolling1588Frame.canonical_special_at origin X Y state 2410
    (by simp) input
  have fa : OB5.sig 511 (base 2409) = base 2409 := by decide
  have fb : OB5.sig 511 (base 2410) = base 2410 := by decide
  exact ⟨(fa ▸ a).trans ctx.hg0, (fb ▸ b).trans ctx.hs0⟩

private theorem trace_last (x : Nat) (hx0 : 0 < x) (hx : x < p)
    (origin : BasisState)
    (trace : skywalkTapeControls origin (skywalkSharedTape base) =
      SkywalkTrace.trace 512 (SkywalkRails.encode false false (x : Int)
        (p : Int))) :
    origin (base 511) = true := by
  have tr : (skywalkTapeControls origin (skywalkSharedTape base)).getD 511
      (false, false) = (true, false) := by
    rw [trace]
    exact SkywalkTrace.trace512_last x hx0 hx _
  have e : (skywalkTapeControls origin (skywalkSharedTape base)).getD 511
      (false, false) = (origin (base 511), origin (base (1028 + 511))) := by
    simp [skywalkTapeControls, skywalkSharedTape]
  rw [e] at tr
  exact (Prod.mk.inj tr).1


/-! ## Level 3: the hosted multiplication field -/

theorem exitFieldHosted_core_run_eq (half : HalfReplayHypothesis)
    (endpoint : StairEndpointLoan44.MultiplicationRunSpec44)
    (origin : BasisState) (ctx : FrontierReplay1591.Context origin)
    (ha : regValue (skywalkSharedField base).a origin = 0)
    (x : Nat) (hx0 : 0 < x) (hx : x < p)
    (trace : skywalkTapeControls origin (skywalkSharedTape base) =
      SkywalkTrace.trace 512 (SkywalkRails.encode false false (x : Int)
        (p : Int)))
    (enabled : origin (base 2400) = true) (Y : Fp) (state : State)
    (input : Rolling1588Frame.EncodedCanonicalFrame false origin Y 0 state)
    (in511 : state.basis (base 511) = true)
    (in1542 : state.basis (base 1542) = false)
    (workIn : state.basis FrontierEntry1591Field.work = false)
    (parity : state.basis FrontierEntry1591Field.host =
      TraceParity5.parity (FrontierEntry1591Field.controls.map state.basis))
    (fresh old : List Bool) :
    run (exitFieldHostedShape StairConcrete.bestLoans) fresh state =
      run Rolling1588.exitFieldHosted old state := by
  have fieldEq (a b : List Bool) :=
    exitField_run_eq half endpoint origin ctx ha x hx0 hx trace enabled Y state
      input a b
  have result (r : List Bool) :=
    Rolling1588.exitField_frame origin ctx ha x hx0 hx trace enabled Y state r
      input
  have before := canonical_flags origin ctx Y 0 state input
  have after (r : List Bool) := field_flags origin ctx _ _ _ (result r).2
  have workSame (r : List Bool) :
      (run Rolling1588.exitField r state).basis FrontierEntry1591Field.work =
        state.basis FrontierEntry1591Field.work := by
    have a := Rolling1588Frame.canonical_special_at origin Y 0 state 1797
      (by simp) input
    have b := Rolling1588Frame.field_special_at origin _ _ _ 1797 (by simp)
      (result r).2
    have fixed : OB5.sig 511 (base 1797) = FrontierEntry1591Field.work := by
      decide
    simpa only [fixed] using b.trans a.symm
  have payload (r : List Bool) :=
    Rolling1588.exit_payload_xor false true origin ctx.hn (ctx.hp _ (by simp))
      ctx.legal Y 0 _ _ state _ input (result r).2
  have hostedR (r : List Bool) :
      run (FrontierEntry1591Field.hosted Rolling1588.exitField) r state =
        run Rolling1588.exitField r state :=
    HostOB5.hosted_run Rolling1588.exitField state r
      Rolling1588.exitField_hosts_free.1 Rolling1588.exitField_hosts_free.2
      before.1 in511 before.2 in1542 (after r).1 (after r).2
  have wrappedR (r : List Bool) :
      run Rolling1588.exitFieldHosted r state =
        run (FrontierEntry1591Field.hosted Rolling1588.exitField) r state :=
    ParityField1591.run_eq_xor FrontierEntry1591Field.controls
      FrontierEntry1591Field.work FrontierEntry1591Field.host _ state r
      (by decide) FrontierEntry1591Field.host_not_controls
      Rolling1588.exitHosted_avoids_host parity workIn
      (by rw [hostedR r]; exact (workSame r).trans workIn)
      (by rw [hostedR r]; exact payload r)
  have sameOut (r : List Bool) :
      run (exitFieldShape StairConcrete.bestLoans) r state =
        run Rolling1588.exitField r state := fieldEq r r
  have hostsFree := exitFieldShape_hosts_free half
  have hostedB (r : List Bool) :
      run (FrontierEntry1591Field.hosted
          (exitFieldShape StairConcrete.bestLoans)) r state =
        run (exitFieldShape StairConcrete.bestLoans) r state :=
    HostOB5.hosted_run _ state r hostsFree.1 hostsFree.2 before.1 in511
      before.2 in1542 (by rw [sameOut r]; exact (after r).1)
      (by rw [sameOut r]; exact (after r).2)
  have wrappedB (r : List Bool) :
      run (exitFieldHostedShape StairConcrete.bestLoans) r state =
        run (FrontierEntry1591Field.hosted
          (exitFieldShape StairConcrete.bestLoans)) r state :=
    ParityField1591.run_eq_xor FrontierEntry1591Field.controls
      FrontierEntry1591Field.work FrontierEntry1591Field.host _ state r
      (by decide) FrontierEntry1591Field.host_not_controls
      (exitHostedShape_avoids_host half) parity workIn
      (by rw [hostedB r, sameOut r]; exact (workSame r).trans workIn)
      (by rw [hostedB r, sameOut r]; exact payload r)
  rw [wrappedB, hostedB, wrappedR, hostedR]
  exact fieldEq fresh old

theorem exitFieldHosted_run_eq (half : HalfReplayHypothesis)
    (endpoint : StairEndpointLoan44.MultiplicationRunSpec44)
    (origin : BasisState) (ctx : FrontierReplay1591.Context origin)
    (ha : regValue (skywalkSharedField base).a origin = 0)
    (x : Nat) (hx0 : 0 < x) (hx : x < p)
    (trace : skywalkTapeControls origin (skywalkSharedTape base) =
      SkywalkTrace.trace 512 (SkywalkRails.encode false false (x : Int)
        (p : Int)))
    (Y : Fp) (state : State)
    (input : Rolling1588Frame.EncodedCanonicalFrame false origin Y 0 state)
    (in511 : state.basis (base 511) = true)
    (in1542 : state.basis (base 1542) = false)
    (workIn : state.basis FrontierEntry1591Field.work = false)
    (parity : state.basis FrontierEntry1591Field.host =
      TraceParity5.parity (FrontierEntry1591Field.controls.map state.basis))
    (fresh old : List Bool) :
    run (exitFieldHostedShape StairConcrete.bestLoans) fresh state =
      run Rolling1588.exitFieldHosted old state := by
  let origin' := writeBit origin (base 2400) true
  let forced : State := ⟨state.phase, writeBit state.basis (base 2400) true⟩
  have ctx' := FrontierEntry1591.context_control_set origin ctx true
  have ha' := FrontierEntry1591.source_zero_control_set origin true ha
  have trace' : skywalkTapeControls origin' (skywalkSharedTape base) =
      SkywalkTrace.trace 512 (SkywalkRails.encode false false (x : Int)
        (p : Int)) := by
    rw [FrontierEntry1591.trace_control_set]
    exact trace
  have input' := Rolling1588.canonical_control_set origin Y 0 state true input
  have parity' := FrontierEntry1591.parity_host_control_set
    FrontierEntry1591Field.controls FrontierEntry1591Field.host (by decide)
    FrontierEntry1591Field.controls_away_control state true parity
  have core := exitFieldHosted_core_run_eq half endpoint origin' ctx' ha' x hx0
    hx trace' (by simp only [origin', writeBit, Function.update_self]) Y
    forced input'
    (by simpa only [forced, writeBit, Function.update_of_ne (show base 511 ≠ base 2400 from by decide)] using in511)
    (by simpa only [forced, writeBit, Function.update_of_ne (show base 1542 ≠ base 2400 from by decide)] using in1542)
    (by simpa only [forced, writeBit, Function.update_of_ne (show FrontierEntry1591Field.work ≠ base 2400 from by decide)] using workIn)
    parity' fresh old
  apply Stack5.local_replace (exitFieldHostedShape StairConcrete.bestLoans)
    Rolling1588.exitFieldHosted
    (wires (exitFieldHostedShape StairConcrete.bestLoans) ∪
      wires Rolling1588.exitFieldHosted)
    Finset.subset_union_left Finset.subset_union_right state forced fresh old
    _ core
  intro q hq
  have ne : q ≠ base 2400 := by
    rintro rfl
    rcases Finset.mem_union.mp hq with h | h
    · exact exitHostedShape_control_free half h
    · exact Rolling1588.exit_control_free h
  change state.basis q = writeBit state.basis (base 2400) true q
  simp only [writeBit, Function.update_of_ne ne]

/-! ## Level 4: the record-shaped multiplication kernel -/

/-- The loaned analogue of the record's `exit_boundary` (concrete first-phase
runs abstracted first, as in the record). -/
theorem shape_exit_boundary (half : HalfReplayHypothesis)
    (endpoint : StairEndpointLoan44.MultiplicationRunSpec44)
    (hn : (skywalkSharedWires base).Nodup)
    (hlo : History5.HistoryAbove base)
    (ho : ∀ q ∈ [base 2400, base 2409, base 2410], q ∉ skywalkSharedWires base)
    (hf : MixedTranscriptReplayLayout base (base 2400) (base 2409) (base 2410)
      (mixedTranscriptTape base))
    (x : Nat) (Y : Fp) (hx0 : 0 < x) (hx : x < p) (s : State)
    (mp mf : List Bool)
    (input : SkywalkArithmeticInput base x Y.val s.basis)
    (hg : s.basis (base 2409) = false) (hs : s.basis (base 2410) = false) :
    let beforeA := run (Rolling1588.firstPhase false) mp s
    let beforeB := run (Rolling1588.firstPhase true) mp s
    let after := run (exitFieldHostedShape StairConcrete.bestLoans) mf beforeA
    after.phase = beforeB.phase ∧
      regValue (wireBlock base 2056 256) after.basis =
        centerWord (Y * (x : Fp) / 2) ∧
      ∀ q, q ∉ wireBlock base 2056 256 → after.basis q = beforeB.basis q := by
  have record := Rolling1588.exit_boundary hn hlo ho hf x Y hx0 hx s mp mf input
    hg hs
  obtain ⟨beforeA, beforeAEq⟩ : ∃ beforeA : State,
      run (Rolling1588.firstPhase false) mp s = beforeA := ⟨_, rfl⟩
  obtain ⟨beforeB, beforeBEq⟩ : ∃ beforeB : State,
      run (Rolling1588.firstPhase true) mp s = beforeB := ⟨_, rfl⟩
  obtain ⟨origin, facts, legal, frames⟩ := Rolling1588Lifetime.first_prepared
    hn hlo ho x Y hx0 hx s mp input
  have ctx := Rolling1588Lifetime.prepared_context hn ho hf x Y s origin facts
    legal hg hs
  have frameA := frames false
  rw [beforeAEq] at frameA
  have bits := Rolling1588Lifetime.first_clean false hn hlo x Y.val hx0 hx s mp
    input
  have work := Rolling1588Lifetime.first_work_zero false hn x Y.val s mp input
  have parity := Rolling1588Lifetime.first_parity false hn hlo x Y.val hx0 hx s
    mp input
  rw [beforeAEq] at bits work parity
  have code := Rolling1588Frame.canonical_special_at origin.basis Y 0 beforeA 511
    (by simp) frameA
  have fixed : OB5.sig 511 (base 511) = base 511 := by decide +kernel
  rw [fixed] at code
  have eq := exitFieldHosted_run_eq half endpoint origin.basis ctx
    facts.sourceZero x hx0 hx facts.trace Y beforeA frameA
    (code.trans (trace_last x hx0 hx origin.basis facts.trace))
    (bits _ (by simp [FrontierEntry1591Native.workSites])) work parity mf mf
  rw [beforeAEq, beforeBEq] at record
  rw [beforeAEq, beforeBEq]
  dsimp only at record ⊢
  obtain ⟨after, afterEq⟩ : ∃ after : State,
      run Rolling1588.exitFieldHosted mf beforeA = after := ⟨_, rfl⟩
  rw [afterEq] at record eq
  rw [eq]
  exact record


/-- Two outputs pinned by `hostedX` are equal. -/
theorem exit_output_unique (s a b : State) (value value' : Nat)
    (ha : a.phase = s.phase ∧ regValue (wireBlock base 2056 256) a.basis = value ∧
      regValue (wireBlock base 770 258) a.basis = value' ∧
      ∀ q, q ∉ wireBlock base 2056 256 → q ∉ wireBlock base 770 258 →
        a.basis q = s.basis q)
    (hb : b.phase = s.phase ∧ regValue (wireBlock base 2056 256) b.basis = value ∧
      regValue (wireBlock base 770 258) b.basis = value' ∧
      ∀ q, q ∉ wireBlock base 2056 256 → q ∉ wireBlock base 770 258 →
        b.basis q = s.basis q) :
    a = b := by
  have block1 := (regValue_eq_iff (wireBlock base 2056 256) a.basis b.basis).mp
    (ha.2.1.trans hb.2.1.symm)
  have block2 := (regValue_eq_iff (wireBlock base 770 258) a.basis b.basis).mp
    (ha.2.2.1.trans hb.2.2.1.symm)
  apply State.extensionality _ _ (ha.1.trans hb.1.symm)
  funext q
  by_cases h1 : q ∈ wireBlock base 2056 256
  · exact block1 q h1
  · by_cases h2 : q ∈ wireBlock base 770 258
    · exact block2 q h2
    · exact (ha.2.2.2 q h1 h2).trans (hb.2.2.2 q h1 h2).symm


end ECDSAAdd.Entrant.StairLoanRecordExitKernel

end
end Merge_StairLoanRecordExitKernel_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairLoanRecordKernel_at_StairSideA` -/
section Merge_StairLoanRecordKernel_at_StairSideA

/-!
# The loaned record-shaped division kernel equals the record kernel

Level 3: the hosted loaned field `entryFieldHostedShape bestLoans` equals the
record's `Rolling1588.entryFieldHosted` on the record's own `entry_frame`
input.  Both sides are unwrapped with the record's parametric hosting lemmas
(`HostOB5.hosted_run`, `ParityField1591.run_eq_xor`); the loaned side's
output facts are transferred from the record through the Level 2 equality,
and the forced control bit is removed by `Stack5.local_replace` (neither
program touches `base 2400`).

Level 4: `EntryCorrect` for the loaned record-shaped kernel
`InverseFiveEntry23.kernel15 true false (entryFieldHostedShape bestLoans)`,
by the record's parametric `kernel_result15` / `kernel_first_eq15`, and then
run equality with `InverseFiveEntry23.entryKernel15` on `EntryPre`: both
outputs have the same phase, the same numerator block (`regValue_eq_iff`)
and are unchanged elsewhere.
-/

section

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.StairLoanRecordKernel

open ECDSAAdd Arithmetic RecordedQuantum Challenge
open MappedCompressed Secp256k1 BalancedField
open StairLoanRecordShape StairLoanRecordSupport

attribute [local irreducible] wires run

/-! ## Copies of private record helpers -/

private theorem field_flags {isA : Bool} (origin : BasisState)
    (ctx : FrontierReplay1591.Context origin) (X Y : Fp) (state : State)
    (input : Rolling1588Frame.EncodedFieldFrame isA origin X Y state) :
    state.basis (base 2409) = false ∧ state.basis (base 2410) = false := by
  have a := Rolling1588Frame.field_special_at origin X Y state 2409 (by simp)
    input
  have b := Rolling1588Frame.field_special_at origin X Y state 2410 (by simp)
    input
  have fa : OB5.sig 511 (base 2409) = base 2409 := by decide
  have fb : OB5.sig 511 (base 2410) = base 2410 := by decide
  exact ⟨(fa ▸ a).trans ctx.hg0, (fb ▸ b).trans ctx.hs0⟩

private theorem canonical_flags {isA : Bool} (origin : BasisState)
    (ctx : FrontierReplay1591.Context origin) (X Y : Fp) (state : State)
    (input : Rolling1588Frame.EncodedCanonicalFrame isA origin X Y state) :
    state.basis (base 2409) = false ∧ state.basis (base 2410) = false := by
  have a := Rolling1588Frame.canonical_special_at origin X Y state 2409
    (by simp) input
  have b := Rolling1588Frame.canonical_special_at origin X Y state 2410
    (by simp) input
  have fa : OB5.sig 511 (base 2409) = base 2409 := by decide
  have fb : OB5.sig 511 (base 2410) = base 2410 := by decide
  exact ⟨(fa ▸ a).trans ctx.hg0, (fb ▸ b).trans ctx.hs0⟩

private theorem trace_last (x : Nat) (hx0 : 0 < x) (hx : x < p)
    (origin : BasisState)
    (trace : skywalkTapeControls origin (skywalkSharedTape base) =
      SkywalkTrace.trace 512 (SkywalkRails.encode false false (x : Int)
        (p : Int))) :
    origin (base 511) = true := by
  have tr : (skywalkTapeControls origin (skywalkSharedTape base)).getD 511
      (false, false) = (true, false) := by
    rw [trace]
    exact SkywalkTrace.trace512_last x hx0 hx _
  have e : (skywalkTapeControls origin (skywalkSharedTape base)).getD 511
      (false, false) = (origin (base 511), origin (base (1028 + 511))) := by
    simp [skywalkTapeControls, skywalkSharedTape]
  rw [e] at tr
  exact (Prod.mk.inj tr).1

/-! ## Level 3: the hosted division field -/

/-- On a state whose control bit is already set (`entry_core_frame` form). -/
theorem entryFieldHosted_core_run_eq (half : HalfReplayHypothesis)
    (origin : BasisState) (ctx : FrontierReplay1591.Context origin)
    (ha : regValue (skywalkSharedField base).a origin = 0)
    (x : Nat) (hx0 : 0 < x) (hx : x < p)
    (trace : skywalkTapeControls origin (skywalkSharedTape base) =
      SkywalkTrace.trace 512 (SkywalkRails.encode false false (x : Int)
        (p : Int)))
    (enabled : origin (base 2400) = true) (Z : Fp) (state : State)
    (input : Rolling1588Frame.EncodedFieldFrame true origin Z 0 state)
    (in511 : state.basis (base 511) = true)
    (in1542 : state.basis (base 1542) = false)
    (workIn : state.basis FrontierEntry1591Field.work = false)
    (parity : state.basis FrontierEntry1591Field.host =
      TraceParity5.parity (FrontierEntry1591Field.controls.map state.basis))
    (fresh old : List Bool) :
    run (entryFieldHostedShape StairConcrete.bestLoans) fresh state =
      run Rolling1588.entryFieldHosted old state := by
  have fieldEq (a b : List Bool) :=
    entryField_run_eq half origin ctx ha enabled x hx0 hx trace Z state input a b
  have result (r : List Bool) :=
    Rolling1588.entryField_frame origin ctx ha enabled x hx0 hx trace Z state r
      input
  have before := field_flags origin ctx Z 0 state input
  have after (r : List Bool) := canonical_flags origin ctx _ _ _ (result r).2
  have workSame (r : List Bool) :
      (run Rolling1588.entryField r state).basis FrontierEntry1591Field.work =
        state.basis FrontierEntry1591Field.work := by
    have a := Rolling1588Frame.field_special_at origin Z 0 state 1797 (by simp)
      input
    have b := Rolling1588Frame.canonical_special_at origin _ _ _ 1797 (by simp)
      (result r).2
    have fixed : OB5.sig 511 (base 1797) = FrontierEntry1591Field.work := by
      decide
    simpa only [fixed] using b.trans a.symm
  have payload (r : List Bool) :=
    Rolling1588.entry_payload_xor true false origin ctx.hn (ctx.hp _ (by simp))
      ctx.legal Z 0 _ _ state _ input (result r).2
  have hostedR (r : List Bool) :
      run (FrontierEntry1591Field.hosted Rolling1588.entryField) r state =
        run Rolling1588.entryField r state :=
    HostOB5.hosted_run Rolling1588.entryField state r
      Rolling1588.entryField_hosts_free.1 Rolling1588.entryField_hosts_free.2
      before.1 in511 before.2 in1542 (after r).1 (after r).2
  have wrappedR (r : List Bool) :
      run Rolling1588.entryFieldHosted r state =
        run (FrontierEntry1591Field.hosted Rolling1588.entryField) r state :=
    ParityField1591.run_eq_xor FrontierEntry1591Field.controls
      FrontierEntry1591Field.work FrontierEntry1591Field.host _ state r
      (by decide) FrontierEntry1591Field.host_not_controls
      Rolling1588.entryHosted_avoids_host parity workIn
      (by rw [hostedR r]; exact (workSame r).trans workIn)
      (by rw [hostedR r]; exact payload r)
  have sameOut (r : List Bool) :
      run (entryFieldShape StairConcrete.bestLoans) r state =
        run Rolling1588.entryField r state := fieldEq r r
  have hostsFree := entryFieldShape_hosts_free half
  have hostedB (r : List Bool) :
      run (FrontierEntry1591Field.hosted
          (entryFieldShape StairConcrete.bestLoans)) r state =
        run (entryFieldShape StairConcrete.bestLoans) r state :=
    HostOB5.hosted_run _ state r hostsFree.1 hostsFree.2 before.1 in511
      before.2 in1542 (by rw [sameOut r]; exact (after r).1)
      (by rw [sameOut r]; exact (after r).2)
  have wrappedB (r : List Bool) :
      run (entryFieldHostedShape StairConcrete.bestLoans) r state =
        run (FrontierEntry1591Field.hosted
          (entryFieldShape StairConcrete.bestLoans)) r state :=
    ParityField1591.run_eq_xor FrontierEntry1591Field.controls
      FrontierEntry1591Field.work FrontierEntry1591Field.host _ state r
      (by decide) FrontierEntry1591Field.host_not_controls
      (entryHostedShape_avoids_host half) parity workIn
      (by rw [hostedB r, sameOut r]; exact (workSame r).trans workIn)
      (by rw [hostedB r, sameOut r]; exact payload r)
  rw [wrappedB, hostedB, wrappedR, hostedR]
  exact fieldEq fresh old

/-- On the record's `entry_frame` input (control bit unconstrained). -/
theorem entryFieldHosted_run_eq (half : HalfReplayHypothesis)
    (origin : BasisState) (ctx : FrontierReplay1591.Context origin)
    (ha : regValue (skywalkSharedField base).a origin = 0)
    (x : Nat) (hx0 : 0 < x) (hx : x < p)
    (trace : skywalkTapeControls origin (skywalkSharedTape base) =
      SkywalkTrace.trace 512 (SkywalkRails.encode false false (x : Int)
        (p : Int)))
    (Y : Fp) (state : State)
    (input : Rolling1588Frame.EncodedFieldFrame true origin (Y / 2) 0 state)
    (in511 : state.basis (base 511) = true)
    (in1542 : state.basis (base 1542) = false)
    (workIn : state.basis FrontierEntry1591Field.work = false)
    (parity : state.basis FrontierEntry1591Field.host =
      TraceParity5.parity (FrontierEntry1591Field.controls.map state.basis))
    (fresh old : List Bool) :
    run (entryFieldHostedShape StairConcrete.bestLoans) fresh state =
      run Rolling1588.entryFieldHosted old state := by
  let origin' := writeBit origin (base 2400) true
  let forced : State := ⟨state.phase, writeBit state.basis (base 2400) true⟩
  have ctx' := FrontierEntry1591.context_control_set origin ctx true
  have ha' := FrontierEntry1591.source_zero_control_set origin true ha
  have trace' : skywalkTapeControls origin' (skywalkSharedTape base) =
      SkywalkTrace.trace 512 (SkywalkRails.encode false false (x : Int)
        (p : Int)) := by
    rw [FrontierEntry1591.trace_control_set]
    exact trace
  have input' := Rolling1588.frame_control_set origin (Y / 2) 0 state true input
  have parity' := FrontierEntry1591.parity_host_control_set
    FrontierEntry1591Field.controls FrontierEntry1591Field.host (by decide)
    FrontierEntry1591Field.controls_away_control state true parity
  have core := entryFieldHosted_core_run_eq half origin' ctx' ha' x hx0 hx
    trace' (by simp only [origin', writeBit, Function.update_self]) (Y / 2)
    forced input'
    (by simpa only [forced, writeBit, Function.update_of_ne (show base 511 ≠ base 2400 from by decide)] using in511)
    (by simpa only [forced, writeBit, Function.update_of_ne (show base 1542 ≠ base 2400 from by decide)] using in1542)
    (by simpa only [forced, writeBit, Function.update_of_ne (show FrontierEntry1591Field.work ≠ base 2400 from by decide)] using workIn)
    parity' fresh old
  apply Stack5.local_replace (entryFieldHostedShape StairConcrete.bestLoans)
    Rolling1588.entryFieldHosted
    (wires (entryFieldHostedShape StairConcrete.bestLoans) ∪
      wires Rolling1588.entryFieldHosted)
    Finset.subset_union_left Finset.subset_union_right state forced fresh old
    _ core
  intro q hq
  have ne : q ≠ base 2400 := by
    rintro rfl
    rcases Finset.mem_union.mp hq with h | h
    · exact entryHostedShape_control_free half h
    · exact Rolling1588.entry_control_free h
  change state.basis q = writeBit state.basis (base 2400) true q
  simp only [writeBit, Function.update_of_ne ne]

/-! ## Level 4: the record-shaped division kernel -/

/-- The loaned analogue of the record's `entry_boundary`.  As in the record,
the concrete first-phase runs are abstracted into named states first. -/
theorem shape_entry_boundary (half : HalfReplayHypothesis)
    (hn : (skywalkSharedWires base).Nodup)
    (hlo : History5.HistoryAbove base)
    (ho : ∀ q ∈ [base 2400, base 2409, base 2410], q ∉ skywalkSharedWires base)
    (hf : MixedTranscriptReplayLayout base (base 2400) (base 2409) (base 2410)
      (mixedTranscriptTape base))
    (x : Nat) (Y : Fp) (hx0 : 0 < x) (hx : x < p) (s t : State)
    (mp mf : List Bool)
    (input : SkywalkArithmeticInput base x Y.val s.basis)
    (hg : s.basis (base 2409) = false) (hs : s.basis (base 2410) = false)
    (phase : t.phase = s.phase)
    (same : ∀ q, q ∉ wireBlock base 2056 256 → t.basis q = s.basis q)
    (halfValue : regValue (wireBlock base 2056 256) t.basis = centerWord (Y / 2)) :
    let beforeA := run (Rolling1588.firstPhase true) mp t
    let beforeB := run (Rolling1588.firstPhase false) mp t
    let after := run (entryFieldHostedShape StairConcrete.bestLoans) mf beforeA
    after.phase = beforeB.phase ∧
      regValue (wireBlock base 2056 256) after.basis = (Y / (x : Fp)).val ∧
      ∀ q, q ∉ wireBlock base 2056 256 → after.basis q = beforeB.basis q := by
  have record := Rolling1588.entry_boundary hn hlo ho hf x Y hx0 hx s t mp mf
    input hg hs phase same halfValue
  obtain ⟨beforeA, beforeAEq⟩ : ∃ beforeA : State,
      run (Rolling1588.firstPhase true) mp t = beforeA := ⟨_, rfl⟩
  obtain ⟨beforeB, beforeBEq⟩ : ∃ beforeB : State,
      run (Rolling1588.firstPhase false) mp t = beforeB := ⟨_, rfl⟩
  obtain ⟨origin, facts, legal, frames⟩ := Rolling1588Lifetime.entry_first_prepared
    hn hlo ho x Y hx0 hx s t mp input phase same halfValue
  have ctx := Rolling1588Lifetime.prepared_context hn ho hf x Y s origin facts
    legal hg hs
  have frameA := frames true
  rw [beforeAEq] at frameA
  have actualInput := FrontierEntry1591Kernel.paired_input x Y.val s t input same
  have bits := Rolling1588Lifetime.first_clean true hn hlo x _ hx0 hx t mp
    actualInput
  have work := Rolling1588Lifetime.first_work_zero true hn x _ t mp actualInput
  have parity := Rolling1588Lifetime.first_parity true hn hlo x _ hx0 hx t mp
    actualInput
  rw [beforeAEq] at bits work parity
  have code := Rolling1588Frame.field_special_at origin.basis (Y / 2) 0 beforeA
    511 (by simp) frameA
  have fixed : OB5.sig 511 (base 511) = base 511 := by decide +kernel
  rw [fixed] at code
  have eq := entryFieldHosted_run_eq half origin.basis ctx facts.sourceZero x hx0
    hx facts.trace Y beforeA frameA
    (code.trans (trace_last x hx0 hx origin.basis facts.trace))
    (bits _ (by simp [FrontierEntry1591Native.workSites])) work parity mf mf
  rw [beforeAEq, beforeBEq] at record
  rw [beforeAEq, beforeBEq]
  dsimp only at record ⊢
  obtain ⟨after, afterEq⟩ : ∃ after : State,
      run Rolling1588.entryFieldHosted mf beforeA = after := ⟨_, rfl⟩
  rw [afterEq] at record eq
  rw [eq]
  exact record



/-- Two outputs with the same `EntryCorrect` characterization are equal. -/
theorem entry_output_unique (s a b : State) (value : Nat)
    (ha : a.phase = s.phase ∧ regValue (wireBlock base 2056 256) a.basis = value ∧
      ∀ q, q ∉ wireBlock base 2056 256 → a.basis q = s.basis q)
    (hb : b.phase = s.phase ∧ regValue (wireBlock base 2056 256) b.basis = value ∧
      ∀ q, q ∉ wireBlock base 2056 256 → b.basis q = s.basis q) :
    a = b := by
  have block := (regValue_eq_iff (wireBlock base 2056 256) a.basis b.basis).mp
    (ha.2.1.trans hb.2.1.symm)
  apply State.extensionality _ _ (ha.1.trans hb.1.symm)
  funext q
  by_cases hq : q ∈ wireBlock base 2056 256
  · exact block q hq
  · exact (ha.2.2 q hq).trans (hb.2.2 q hq).symm


end ECDSAAdd.Entrant.StairLoanRecordKernel

end
end Merge_StairLoanRecordKernel_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairLoanField7Cores_at_StairSideA` -/
section Merge_StairLoanField7Cores_at_StairSideA

/-!
# Field 7 in the core shape of field 2 (one proof for both)

LT21's field 2 (`StairField2V3Core.field2_of_cores`) consumes two cores on the
four named kernel boundaries: the division arithmetic on `EntryPre` and the
multiplication remainder on `ExitMiddle k`.  This module states the same two
cores for an arbitrary loan provider (`CoresFor loans`; bodies of the four
programs are LT21's with `recordLoans` replaced by `loans` on the staircase
side and by the record-shaped loaned field on the reference side) and proves

* `commutationFor_of_cores : CoresFor loans → … → StairLoanField7.CommutationFor loans`
  (the unchanged entry closing / exit opening are tape-free on the reached
  states; both facts are proved here for `bestLoans` and `recordLoans`);
* `loan_composition_of_cores (best : CoresFor bestLoans) (record : CoresFor recordLoans)`
  = the exact `StairOpen.loan_composition` type.

The record instance of `CoresFor` is literally LT21's pair of cores
(`entryReferenceArithmeticFor_record`, `exitReferenceRemainderFor_record`).
-/

section

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.StairLoanField7Cores

open ECDSAAdd Arithmetic RecordedQuantum Challenge
open MappedCompressed Secp256k1 BalancedField

/-! ## Tape algebra (generic) -/


def padTape (k : Nat) (m : List Bool) : List Bool :=
  m.take k ++ List.replicate (k - (m.take k).length) false

theorem padTape_length (k : Nat) (m : List Bool) :
    (padTape k m).length = k := by
  unfold padTape
  simp only [List.length_append, List.length_replicate, List.length_take]
  omega

theorem run_append_false (P : Program) (m : List Bool) (k : Nat) (s : State) :
    run P (m ++ List.replicate k false) s = run P m s := by
  induction P generalizing m k s with
  | nil => rfl
  | cons i P ih =>
      cases i with
      | X t =>
          simp only [run]
          exact ih m k _
      | CX c t =>
          simp only [run]
          exact ih m k _
      | CCX a b t =>
          simp only [run]
          exact ih m k _
      | measureX t c0 c1 =>
          cases m with
          | nil =>
              cases k with
              | zero => rfl
              | succ k =>
                  have h := ih [] k (measureAndCorrect t c0 c1 false s)
                  simpa [run, List.replicate_succ] using h
          | cons b m =>
              have h := ih m k (measureAndCorrect t c0 c1 b s)
              simpa [run] using h

theorem run_padTape (P : Program) (m : List Bool) (s : State) :
    run P (padTape (measurementCount P) m) s = run P m s := by
  unfold padTape
  rw [run_append_false, run_take]

theorem nested_run_eq_append (P Q : Program) (m n : List Bool) (s : State) :
    run Q n (run P m s) =
      run (P ++ Q) (padTape (measurementCount P) m ++ n) s := by
  rw [run_append]
  have hlen := padTape_length (measurementCount P) m
  have htake : (padTape (measurementCount P) m ++ n).take
      (measurementCount P) = padTape (measurementCount P) m := by
    rw [List.take_append_of_le_length (by omega)]
    exact List.take_of_length_le (by omega)
  have hdrop : (padTape (measurementCount P) m ++ n).drop
      (measurementCount P) = n := by
    rw [List.drop_append_of_le_length (by omega),
      List.drop_of_length_le (by omega), List.nil_append]
  rw [htake, hdrop, run_padTape]

theorem nested_tapeFree (P Q : Program) (s : State)
    (free : TapeFree (P ++ Q) s) (m n m' n' : List Bool) :
    run Q n (run P m s) = run Q n' (run P m' s) := by
  rw [nested_run_eq_append, nested_run_eq_append]
  exact free _ _

/-! ## The four kernel boundaries, for any loan provider -/









/-! ## Record instances are LT21's programs -/



/-! ## Kernel splits -/





/-! ## Cores give the commutation -/


/-! ## The two side conditions, proved -/






/-! ## Field 7 from the two instances of the cores -/




end ECDSAAdd.Entrant.StairLoanField7Cores

end
end Merge_StairLoanField7Cores_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairLoanField7Transport_at_StairSideA` -/
section Merge_StairLoanField7Transport_at_StairSideA

/-!
# Field 7 from LT21's field-2 plans (transport along the loans)

LT21's coupled chains (`StairField2V3Entry.EntryPlan`, `StairField2V3ExitPlan.ExitPlan`;
copied unchanged from `../LT21/Entrant`) cut both kernels of field 2 into the same pieces.
The loan provider enters only through the packet groups, the division tail
(group 100+2, `divEndpoint`, `copyN`, `canon`) and the multiplication head (`center`,
`copyN`, 68 endpoint, group 100+2).  Here every such piece is a function of a variable
`loans` (`grpL`, `tailPL`, `grpFL`, `headEL`); both cores for `loans` have the same
piece decomposition (`selArithL_shape`, `refArithL_shape`, `selRemL_shape`,
`refRemL_shape`), and the record instances are LT21's pieces (`grpL_record`, …, `rfl`).

Transport of the record plans to `bestLoans`:

* group avoidance (`g*_away`): by inclusion (`StairLoanGroupSupport.liftedGroups_sub`) —
  wires only;
* junction, first packet, segments, last step, low tail, close: no loan piece — copied;
* **value-dependent** (exactly two families, both about the RECORD trajectory only):
  - `EntryReachTransport bestLoans`: every reference state reached through the loaned
    group prefix `RᵢL` is reached through LT21's record prefix `Rᵢ` (i = 1..6), i.e. the
    loaned groups replay the record groups on the record trajectory — used because LT21's
    `seg*`/`lastStep` read `Reach Rᵢ t` as an abstract record fact;
  - `ExitHeadTransport bestLoans k`: the loaned multiplication head `headEL bestLoans`
    reaches only states the record head `headE` reaches from `ExitMiddle k` — used because
    LT21's exit `junction` reads `JE k` (the head's output values);
* reference tape-freeness for `bestLoans`: proved here from LT10's
  `shapeEntryKernel_run_eq` / `shapeExitKernel_run_eq` (fields 3–6).

`site_local_reach` is the value-free alternative: if a plan obligation only reads the
reference state on sites `S` avoided by the record pieces, the loaned prefix reaches a
state agreeing with a record-reachable one on `S`.
-/

section

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.StairLoanField7Transport

open ECDSAAdd Arithmetic RecordedQuantum Challenge
open MappedCompressed
open StairField2V3Replay StairField2V3Couple StairField2V3Entry StairField2V3ExitPlan

/-! ## Generic tape and locality facts (variable programs) -/

/-- A tape-free concatenation has a tape-free head (phases via `run_local_increment`). -/
theorem tapeFree_head (A C : Program) (s : State) (free : TapeFree (A ++ C) s) :
    TapeFree A s := by
  intro m n
  apply State.extensionality
  · have h := congrArg State.phase (nested_tapeFree A C s free m [] n [])
    have inc := ECDSAAdd.Arithmetic.run_local_increment C (run A m s) (run A n s) []
      (fun q _ => by rw [run_basis_records _ s s m n rfl])
    have e1 := inc.1
    revert h e1
    generalize (run C [] (run A m s)).phase = a
    generalize (run C [] (run A n s)).phase = b
    generalize (run A m s).phase = c
    generalize (run A n s).phase = d
    intro h e1
    subst h
    cases a <;> cases c <;> cases d <;> simp_all
  · exact run_basis_records _ s s m n rfl



theorem away_of_sub (Δ : Finset Wire) (A B : Program) (sub : wires A ⊆ wires B)
    (away : ∀ q ∈ Δ, q ∉ wires B) : ∀ q ∈ Δ, q ∉ wires A :=
  fun q hq used => away q hq (sub used)



/-! ## Division pieces with loans -/







/-! ## Division transport -/



/-- Wires-only input: the six loaned division groups inside LT21's `grp` (a `def`, not a
`structure`: the kernel's positivity check would evaluate the closed group programs). -/
def EntryGroupSub (loans : StairSchedule.StairLoans) : Prop :=
  (wires (grpL loans 0 1 84) ⊆ wires (grp 1 84)) ∧
  (wires (grpL loans 13 85 5) ⊆ wires (grp 85 5)) ∧
  (wires (grpL loans 22 90 3) ⊆ wires (grp 90 3)) ∧
  (wires (grpL loans 30 93 3) ⊆ wires (grp 93 3)) ∧
  (wires (grpL loans 36 96 2) ⊆ wires (grp 96 2)) ∧
  (wires (grpL loans 41 98 2) ⊆ wires (grp 98 2))

theorem entryGroupSub_best : EntryGroupSub StairConcrete.bestLoans := by
  unfold EntryGroupSub grpL grp liftF
  exact ⟨StairLoanGroupSupport.liftedGroups_sub true 0 (by omega) 1 84,
    StairLoanGroupSupport.liftedGroups_sub true 13 (by omega) 85 5,
    StairLoanGroupSupport.liftedGroups_sub true 22 (by omega) 90 3,
    StairLoanGroupSupport.liftedGroups_sub true 30 (by omega) 93 3,
    StairLoanGroupSupport.liftedGroups_sub true 36 (by omega) 96 2,
    StairLoanGroupSupport.liftedGroups_sub true 41 (by omega) 98 2⟩



/-! ### Wire-only route: site-local record facts through the loaned prefixes -/








/-! ## Multiplication pieces with loans -/







/-! ## Multiplication transport -/



/-- Wires-only input: the six loaned multiplication groups inside LT21's `grpF`. -/
def ExitGroupSub (loans : StairSchedule.StairLoans) : Prop :=
  (wires (grpFL loans 41 98 2) ⊆ wires (grpF 98 2)) ∧
  (wires (grpFL loans 36 96 2) ⊆ wires (grpF 96 2)) ∧
  (wires (grpFL loans 30 93 3) ⊆ wires (grpF 93 3)) ∧
  (wires (grpFL loans 22 90 3) ⊆ wires (grpF 90 3)) ∧
  (wires (grpFL loans 13 85 5) ⊆ wires (grpF 85 5)) ∧
  (wires (grpFL loans 0 1 84) ⊆ wires (grpF 1 84))

theorem exitGroupSub_best : ExitGroupSub StairConcrete.bestLoans := by
  unfold ExitGroupSub grpFL grpF liftF
  exact ⟨StairLoanGroupSupport.liftedGroups_sub false 41 (by omega) 98 2,
    StairLoanGroupSupport.liftedGroups_sub false 36 (by omega) 96 2,
    StairLoanGroupSupport.liftedGroups_sub false 30 (by omega) 93 3,
    StairLoanGroupSupport.liftedGroups_sub false 22 (by omega) 90 3,
    StairLoanGroupSupport.liftedGroups_sub false 13 (by omega) 85 5,
    StairLoanGroupSupport.liftedGroups_sub false 0 (by omega) 1 84⟩





/-! ## Assembly: field 7 from LT21's plans -/





end ECDSAAdd.Entrant.StairLoanField7Transport

end
end Merge_StairLoanField7Transport_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairLoanField7RR_at_StairSideA` -/
section Merge_StairLoanField7RR_at_StairSideA

/-!
# LT43g: field 7 with BOTH plans pinned (`EntryPlanR`, `ExitPlanR`)

`StairLoanField7R.loan_composition_R` (LT43e) still takes LT21's unpinned division
plan `EntryPlan`, which cannot be instantiated (the last step needs the genuine input,
LT43c F3).  Here the division half of LT32's transport is ported to the pinned chain:

  `ReachEn x (RᵢL bestLoans) t → ReachEn x Rᵢ t`      (`EntryReachTransportR`)

The proof is LT32's run equality `StairLoanField7Values.entryGroups_run` on the same
start state, so the pin is free.  `loan_composition_RR` is field 7 from the two pinned
plan families; `loan_composition_final_RR` plugs in LT43g's instances, leaving the two
record facts `LastRecX` / `JuncRecX` (owner LT43h).
-/

section

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

namespace ECDSAAdd.Entrant.StairLoanField7RR

open ECDSAAdd Arithmetic RecordedQuantum Challenge
open MappedCompressed Secp256k1 BalancedField
open StairField2V3Replay StairField2V3Couple StairField2V3Entry
open StairField2V3ExitPlanR StairField2V3EntryPlanR
open StairLoanField7Transport StairLoanField7Values
open StairField2V3Delta

attribute [local irreducible] wires run


/-! ## The division reach transport with a pinned input -/




/-! ## The loaned division chain in the R form -/

theorem stepLn {x B B' : Nat} {XL X Q : Program}
    (tr : ∀ t, ReachEn x XL t → ReachEn x X t)
    (h : CRel (RowRelEn x B X) (RelX x B') Q []) :
    CRel (RowRelEn x B XL) (RowRelEn x B' XL) Q [] :=
  segEn (crel_mono (fun _ t hst => ⟨hst.1, tr t hst.2⟩) (fun _ _ y => y) h)



/-! ## Assembly: field 7 -/





/-! ## Wiring test (the two `StairOpenWiring` fields from the `Nonempty` pinned plans) -/




end ECDSAAdd.Entrant.StairLoanField7RR

end
end Merge_StairLoanField7RR_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairPhysicalV3_at_StairSideA` -/
section Merge_StairPhysicalV3_at_StairSideA

/-!
# Field 9 for CANON v3, parametric in the slots

`Sound P` = `GatePhysical P` and every label of `P` in `InDom` (the 2,326
caller labels on which the record placement `wireFn2` is injective).  Every
rename inside the hosted rests preserves `InDom`, so soundness composes.

The v3 hosted rests are assembled from

* record pieces (proved here),
* the loaned packet groups (proved here from the field-9 antecedent),
* first packets rebound on a host list, exclusive roles (proved here, given
  the host list is in `InDom`),
* the **slots**: the primitive provider `p` (`PrimitiveSlots p`), the
  boundary programs of the loan provider `StairConcrete.bestLoans`
  (`BoundarySlots`: both endpoints, `canon`, `center`) and the host plan
  (`HostSlots h`).

`entryLocal_sound` / `exitLocal_sound` hold for ANY `p`, `h`; the concrete
field-9 statement `physical_composition_of_slots` then needs only the three
slot facts for `checkpointPrimitives`, `bestLoans` and `hostPlan`.  No proof
here unfolds `StairConcrete.bestLoans.endPacket/canon/center` or a field of
`p`, so replacing those programs only changes the slot proofs.
-/

section

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.StairPhysicalV3

open ECDSAAdd Arithmetic RecordedQuantum Challenge
open MappedCompressed Secp256k1 BalancedField Baselines
open StairRestSupport

/-! ## Soundness and its composition -/


theorem sound_append {P Q : Program} (hP : Sound P) (hQ : Sound Q) :
    Sound (P ++ Q) :=
  ⟨(gatePhysical_append P Q).mpr ⟨hP.physical, hQ.physical⟩,
    good_append.mpr ⟨hP.good, hQ.good⟩⟩

theorem sound_rename (f : Wire → Wire) (inj : Function.Injective f)
    (hf : ∀ q, InDom q → InDom (f q)) {P : Program} (hP : Sound P) :
    Sound (renameProgram f P) :=
  ⟨gatePhysical_rename f inj P hP.physical, good_rename f hf hP.good⟩

theorem gp_left {P Q : Program} (h : GatePhysical (P ++ Q)) : GatePhysical P :=
  ((gatePhysical_append P Q).mp h).1

theorem gp_right {P Q : Program} (h : GatePhysical (P ++ Q)) : GatePhysical Q :=
  ((gatePhysical_append P Q).mp h).2

theorem unrename_physical (f : Wire → Wire) (P : Program)
    (hp : GatePhysical (renameProgram f P)) : GatePhysical P := by
  intro i hi
  have h := hp (renameInstr f i) (List.mem_map.mpr ⟨i, hi, rfl⟩)
  cases i with
  | X _ => trivial
  | CX _ _ => exact fun e => h (congrArg f e)
  | CCX _ _ _ =>
      exact ⟨fun e => h.1 (congrArg f e),
        fun e => h.2 (congrArg f e)⟩
  | measureX _ _ _ => trivial

theorem sound_sig (i : Nat) (hi : i < 512) {P : Program} (hP : Sound P) :
    Sound (renameProgram (OB5.sig i) P) :=
  sound_rename _ (OB5.sig_injective i (by omega)) (indom_sig i (by omega)) hP

theorem sound_borrow {P : Program} (hP : Sound P) :
    Sound (renameProgram Prefix1590.borrow P) :=
  sound_rename _ Prefix1590.borrow.injective indom_borrow hP

theorem sound_phaseHost {P : Program} (hP : Sound P) :
    Sound (renameProgram Rolling1588Lifetime.phaseHost P) :=
  sound_rename _ Rolling1588Lifetime.phaseHost.injective indom_phaseHost hP

theorem sound_fieldRename {P : Program} (hP : Sound P) :
    Sound (StairSchedule.fieldRename P) :=
  ⟨gatePhysical_rename _ (Equiv.swap
      FrontierEntry1591Field.work FrontierEntry1591Field.host).injective _
      (gatePhysical_rename _ HostOB5.hostSwap_injective _ hP.physical),
    good_fieldRename hP.good⟩

theorem sound_rebindMany (roles hosts : List Wire) {P : Program}
    (hr : ∀ r ∈ roles, InDom r) (hh : ∀ q ∈ hosts, InDom q) (hP : Sound P) :
    Sound (StairLoan.rebindMany roles hosts P) :=
  ⟨StairLoan.rebindMany_physical roles hosts P hP.physical,
    good_rebindMany roles hosts P hr hh hP.good⟩

theorem exclusiveRoles_indom : ∀ r ∈ StairSchedule.exclusiveRoles, InDom r := by
  decide +kernel

theorem exclusiveRoles_drop_indom (d : Nat) :
    ∀ r ∈ StairSchedule.exclusiveRoles.drop d, InDom r :=
  fun r hr => exclusiveRoles_indom r (List.mem_of_mem_drop hr)

/-! ## Record pieces -/






theorem recordReverse_physical (isA : Bool) (i n : Nat)
    (bound : i + n ≤ 512) :
    GatePhysical (Rolling1588.reverse isA i n) := by
  induction n generalizing i with
  | zero => simp [Rolling1588.reverse, GatePhysical]
  | succ n ih =>
      have unpack : GatePhysical (Rolling1588.unpackAtTick isA i) := by
        rw [← Rolling1588.Integer.unpackFirst_base]
        exact unpackFirst_physical base base_pool_nodup isA i (by omega)
      simp only [Rolling1588.reverse, gatePhysical_append]
      exact ⟨ih (i + 1) (by omega),
        gatePhysical_rename _ (OB5.sig_injective i (by omega)) _
          ((gatePhysical_append _ _).mpr
            ⟨unpack,
              W.ReverseCarry.compactReceiverTick_physical base i
                (by omega) base_pool_nodup⟩)⟩

/-- Record packet write at letter `f` (inside a segment). -/
theorem sound_packAt (f : Nat) (h5 : 5 < f) (hf : f < 512) :
    Sound (renameProgram (OB5.sig f) (Rolling1588.Integer.packFirst base true f)) :=
  ⟨gatePhysical_rename _ (OB5.sig_injective f (by omega)) _
      (packFirst_physical base base_pool_nodup true f hf),
    good_rename _ (indom_sig f (by omega))
      (good_packFirst base f h5 hf base_history_indom)⟩

/-- Record packet read at letter `f` (inside a reverse segment). -/
theorem sound_unpackAt (f : Nat) (h5 : 5 < f) (hf : f < 512) :
    Sound (renameProgram (OB5.sig f) (Rolling1588.unpackAtTick true f)) := by
  rw [← Rolling1588.Integer.unpackFirst_base]
  exact ⟨gatePhysical_rename _ (OB5.sig_injective f (by omega)) _
      (unpackFirst_physical base base_pool_nodup true f hf),
    good_rename _ (indom_sig f (by omega))
      (good_unpackFirst base f h5 hf base_history_indom)⟩











theorem sound_hostedX : Sound StairSchedule.hostedX :=
  ⟨by simp [StairSchedule.hostedX, GatePhysical, PhysicalInstr, ProperGate],
    rec_hostedX⟩

theorem append_middle_physical (A B C : Program)
    (h : GatePhysical (A ++ B ++ C)) : GatePhysical B :=
  gp_right (gp_left h)

theorem append_middle_right_physical (A B C : Program)
    (h : GatePhysical (A ++ (B ++ C))) : GatePhysical B :=
  gp_left (gp_right h)

theorem recordEntryField_physical :
    GatePhysical Rolling1588.entryField := by
  have h := Rolling1588.entryFieldHosted_physical
  have transported : GatePhysical
      (ParityHostTransport5.program FrontierEntry1591Field.work
        FrontierEntry1591Field.host
        (FrontierEntry1591Field.hosted Rolling1588.entryField)) := by
    rw [Rolling1588.entryFieldHosted, ParityField1591.program] at h
    exact append_middle_physical _ _ _ h
  have hosted : GatePhysical
      (FrontierEntry1591Field.hosted Rolling1588.entryField) := by
    rw [ParityHostTransport5.program] at transported
    exact unrename_physical
      (Equiv.swap FrontierEntry1591Field.work
        FrontierEntry1591Field.host)
      (FrontierEntry1591Field.hosted Rolling1588.entryField)
      transported
  have placed : GatePhysical
      (renameProgram HostOB5.hostSwap Rolling1588.entryField) := by
    rw [FrontierEntry1591Field.hosted] at hosted
    exact append_middle_right_physical _ _ _ hosted
  exact unrename_physical HostOB5.hostSwap Rolling1588.entryField placed

theorem recordExitField_physical :
    GatePhysical Rolling1588.exitField := by
  have h := Rolling1588.exitFieldHosted_physical
  have transported : GatePhysical
      (ParityHostTransport5.program FrontierEntry1591Field.work
        FrontierEntry1591Field.host
        (FrontierEntry1591Field.hosted Rolling1588.exitField)) := by
    rw [Rolling1588.exitFieldHosted, ParityField1591.program] at h
    exact append_middle_physical _ _ _ h
  have hosted : GatePhysical
      (FrontierEntry1591Field.hosted Rolling1588.exitField) := by
    rw [ParityHostTransport5.program] at transported
    exact unrename_physical
      (Equiv.swap FrontierEntry1591Field.work
        FrontierEntry1591Field.host)
      (FrontierEntry1591Field.hosted Rolling1588.exitField)
      transported
  have placed : GatePhysical
      (renameProgram HostOB5.hostSwap Rolling1588.exitField) := by
    rw [FrontierEntry1591Field.hosted] at hosted
    exact append_middle_right_physical _ _ _ hosted
  exact unrename_physical HostOB5.hostSwap Rolling1588.exitField placed


/-! ## Loaned packet groups (from the field-9 antecedent's support) -/

theorem swapBody_physical : GatePhysical FrontierSW1591.swapBody := by
  have old := Prefix1590.firstBody_physical true
  simp only [Prefix1590.firstBody, G0CarryLoan5.program,
    gatePhysical_append] at old
  have body : GatePhysical (FrontierSW1591.firstBodyS true) :=
    unrename_physical (Equiv.swap (base 768) (base 0))
      (FrontierSW1591.firstBodyS true) old.1.2
  simp only [FrontierSW1591.firstBodyS, if_true,
    gatePhysical_append] at body
  have firstSwap : GatePhysical FrontierSW1591.firstSwapS := body.1
  simp only [FrontierSW1591.firstSwapS, SW.selW,
    gatePhysical_append] at firstSwap
  exact firstSwap.1.2

theorem selected_physical (source flag : Wire) (P : Program)
    (away : source ≠ flag) (physical : GatePhysical P) :
    GatePhysical (SW.selW source flag P) := by
  have first : GatePhysical [.CX source flag] := by
    simp [GatePhysical, PhysicalInstr, ProperGate, away]
  have last : GatePhysical [.measureX flag [] [.Z source]] := by
    simp [GatePhysical, PhysicalInstr]
  simpa only [SW.selW, gatePhysical_append] using
    And.intro (And.intro first physical) last

theorem loanHalfWindow_physical (divide : Bool)
    (d j active hole : Nat) (hj : j < 102) (ha : active < 5) :
    GatePhysical (StairGroups.halfWindow divide d j active hole) := by
  apply ControlLoan1589.loanWindow_physical
  · exact HostOB5.host_ne _ _ (by omega)
  · exact gatePhysical_rename _
      (Equiv.swap (base 719) (Rolling1588.s j hole)).injective _
      (by
        simpa only [StairLoanAdapter.concreteHalf760Loan] using
          StairLoanSupport.half760Loan_physical d divide)

theorem loanCell_physical (divide : Bool)
    (d j active hole : Nat) (hj : j < 102) (ha : active < 5) :
    GatePhysical (StairGroups.cell divide d j active hole) := by
  have half := loanHalfWindow_physical divide d j active hole hj ha
  have swap := selected_physical (Rolling1588.s j active) (base 2409)
    FrontierSW1591.swapBody (HostOB5.host_ne _ _ (by omega))
      swapBody_physical
  cases divide <;>
    simp only [StairGroups.cell, Bool.false_eq_true, if_false, if_true,
      gatePhysical_append]
  · exact ⟨swap, half⟩
  · exact ⟨half, swap⟩

theorem onPacket_physical (j : Nat) (hj : j < 102)
    (P : Program) (support : wires P ⊆ Finset.range 10)
    (physical : GatePhysical P) :
    GatePhysical (Rolling1588.onPacket j P) :=
  gatePhysical_rename_support _ P
    (fun a ha b hb eq =>
      FirstNonzeroCodec.label_inj'
        (History5.historyMap base (5 * j))
        (History5.historyMap_injective base base_pool_nodup
          (5 * j) (by omega))
        a (support ha) b (support hb) eq) physical

theorem stage_physical :
    GatePhysical Rolling1588.stageOpen ∧
    GatePhysical Rolling1588.stageClose ∧
    ∀ divide k, k < 2 →
      GatePhysical (Rolling1588.stageTransition divide k) := by
  refine ⟨?_, ?_, ?_⟩
  · apply physicalGateCheck_correct
    decide +kernel
  · apply physicalGateCheck_correct
    decide +kernel
  · intro divide k hk
    apply physicalGateCheck_correct
    cases divide <;> interval_cases k <;> decide +kernel

theorem loanBasePacket_physical (divide : Bool)
    (d j : Nat) (hj : j < 102) :
    GatePhysical (StairGroups.basePacket divide d j) := by
  have opening := onPacket_physical j hj
    Rolling1588.stageOpen Rolling1588.stageOpen_support stage_physical.1
  have closing := onPacket_physical j hj
    Rolling1588.stageClose Rolling1588.stageClose_support stage_physical.2.1
  have transfer (b : Bool) (k : Nat) (hk : k < 2) :=
    onPacket_physical j hj (Rolling1588.stageTransition b k)
      (Rolling1588.stageTransition_support b k hk)
      (stage_physical.2.2 b k hk)
  have cellAt (k : Nat) (hk : k < 5) :=
    loanCell_physical divide d j k 2 hj hk
  cases divide <;>
    simp only [StairGroups.basePacket, Rolling1588.stageOpen,
      Rolling1588.stageClose, Bool.false_eq_true, if_false, if_true,
      gatePhysical_append]
  all_goals repeat' apply And.intro
  all_goals first
    | exact opening
    | exact closing
    | exact transfer false 0 (by decide)
    | exact transfer false 1 (by decide)
    | exact transfer true 0 (by decide)
    | exact transfer true 1 (by decide)
    | exact cellAt 3 (by decide)
    | exact cellAt 4 (by decide)

theorem loanGroups_physical (divide : Bool)
    (d first count : Nat) (bound : first + count ≤ 102) :
    GatePhysical (StairGroups.groups divide d first count) := by
  induction count generalizing first with
  | zero => simp [StairGroups.groups, PacketSequence.program, GatePhysical]
  | succ count ih =>
      have head : GatePhysical (StairGroups.packet divide d first) :=
        gatePhysical_rename _ (shifted (Placement5.pi first)).injective _
          (loanBasePacket_physical divide d first (by omega))
      have rest := ih (first + 1) (by omega)
      cases divide <;>
        simp only [StairGroups.groups, PacketSequence.program,
          Bool.false_eq_true, if_false, if_true, gatePhysical_append] at rest ⊢
      · exact ⟨rest, head⟩
      · exact ⟨head, rest⟩


/-- The field-9 antecedent. -/
abbrev LoanHyp : Prop :=
  StairReplay.Half760LoanHypothesis (fun divide d => StairLoan.half760Loan d divide)

/-! ## The slots -/

/-- The v3 table's group runs `(deficit, first, count)`. -/
def v3Groups : List (Nat × Nat × Nat) :=
  [(0, 1, 84), (13, 85, 5), (22, 90, 3), (30, 93, 3), (36, 96, 2), (41, 98, 2),
    (43, 100, 2), (44, 100, 2)]

/-- The v3 table's nonterminal segments `(start, finish)`. -/
def v3Segments : List (Nat × Nat) :=
  [(425, 450), (450, 465), (465, 480), (480, 490), (490, 500)]


/-- Boundary slot of the loan provider. -/
structure BoundarySlots : Prop where
  divEndpoint : Sound StairConcrete.bestLoans.divEndpoint
  multEndpoint : Sound (StairConcrete.bestLoans.endPacket false 68)
  canon : Sound StairConcrete.bestLoans.canon
  center : Sound StairConcrete.bestLoans.center

/-- Host-plan slot: group hosts and first-packet hosts are caller labels. -/
structure HostSlots (h : StairHostsSchedule.HostPlan) : Prop where
  group : ∀ divide d f c, (d, f, c) ∈ v3Groups →
    ∀ q ∈ h.group divide d f c, InDom q
  firstPacket : ∀ divide, ∀ q ∈ h.firstPacket divide, InDom q

/-! ## Generic composition of the v3 schedule -/

section Generic















end Generic

/-! ## The literal outer caller chain of the v3 `concreteProgram` -/


theorem rest_physical (L : Program) (hL : Sound L) :
    GatePhysical (renameProgram (wireFn2 Baselines.layout) L) := by
  apply gatePhysical_rename_support (wireFn2 Baselines.layout) L
  · intro a ha b hb eq
    exact StairPlacedDomain.wireFn2_injOn Baselines.layout Baselines.layout_widths
      Baselines.layout_nodup a (placed_of_good hL.good ha) b
      (placed_of_good hL.good hb) eq
  · exact hL.physical




end ECDSAAdd.Entrant.StairPhysicalV3

end
end Merge_StairPhysicalV3_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairPhysicalV3CheckCodec_at_StairSideA` -/
section Merge_StairPhysicalV3CheckCodec_at_StairSideA

/-!
# Field 9 on v3: kernel checks for the row codec and the repaired orientation

Physicality of `StairPhysicalPrimitives.pack/unpack B` and soundness of
`StairV3Primitives.orient f` (LT14's `orientFull`) at the six v3 budgets, by
evaluating the gate-distinctness test `CodecBitSliceVerify.physicalCheck` and
the domain test `StairRestSupport.goodCheck` on the concrete programs.
-/

section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace ECDSAAdd.Entrant.StairPhysicalV3

open ECDSAAdd Arithmetic Challenge
open StairRestSupport

theorem v3_pack_physical : ∀ B ∈ StairPhysicalLayout.budgets,
    GatePhysical (StairPhysicalPrimitives.pack B) := by
  -- LT50 (replay budget): the codec part by the generic `StairCodec.pack_physical` on the layout's
  -- `Nodup` (`physicalLayout_nodup`, needed anyway); only the sign extension and the relocation
  -- are evaluated (20.8 s → ≈ 1 s)
  intro B hB
  have hc := StairCodec.pack_physical (StairPhysicalLayout.physicalLayout B) B
    (StairPhysicalPrimitives.budget_three B hB) (StairPhysicalLayout.physicalLayout_nodup B hB)
  rw [StairPhysicalPrimitives.pack]
  refine (gatePhysical_append _ _).mpr ⟨(gatePhysical_append _ _).mpr ⟨?_, hc⟩, ?_⟩
  all_goals
    simp only [StairPhysicalLayout.budgets, List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact CodecBitSliceVerify.physical_of_check _ (by decide +kernel)

theorem v3_unpack_physical : ∀ B ∈ StairPhysicalLayout.budgets,
    GatePhysical (StairPhysicalPrimitives.unpack B) := by
  -- LT50 (replay budget): as `v3_pack_physical` (`StairCodec.unpack_physical`)
  intro B hB
  have hc := StairCodec.unpack_physical (StairPhysicalLayout.physicalLayout B) B
    (StairPhysicalPrimitives.budget_three B hB) (StairPhysicalLayout.physicalLayout_nodup B hB)
  rw [StairPhysicalPrimitives.unpack]
  refine (gatePhysical_append _ _).mpr ⟨(gatePhysical_append _ _).mpr ⟨?_, hc⟩, ?_⟩
  all_goals
    simp only [StairPhysicalLayout.budgets, List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact CodecBitSliceVerify.physical_of_check _ (by decide +kernel)

theorem v3_orient_sound : ∀ f ∈ ([450, 465, 480, 490, 500] : List Nat),
    Sound (StairV3Primitives.orient f) := by
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨CodecBitSliceVerify.physical_of_check _ (by decide +kernel),
    good_of_check _ (by decide +kernel)⟩

end ECDSAAdd.Entrant.StairPhysicalV3

end
end Merge_StairPhysicalV3CheckCodec_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairPhysicalV3CheckPhase_at_StairSideA` -/
section Merge_StairPhysicalV3CheckPhase_at_StairSideA

/-!
# Field 9 on v3: kernel checks for the first-row phase pieces

`StairV3Primitives.firstPack` / `firstUnpack` (LT13's phase context with the
b-rail moves `phaseBMove` / `phaseBReturn` and `phaseRelabel`, LT14's
orientation) are physical and use only caller labels.

LT50 (replay budget): the codec pieces `renameProgram phaseRelabel (pack 87)` /
`(unpack 87)` (≈ 11 s each to evaluate, twice per theorem) are not evaluated: physicality from
`v3_pack_physical` / `v3_unpack_physical` (renaming by an injection), domain from their row-site
support (`StairPhysicalPhase.pack_inside` / `unpack_inside`) checked on the closed-form relabelling.
The other pieces are still decided.
-/

section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace ECDSAAdd.Entrant.StairPhysicalV3

open ECDSAAdd Arithmetic Challenge
open StairRestSupport

theorem phaseRelabel_injective : Function.Injective StairPhysicalLayout.phaseRelabel :=
  fun _ _ h => StairOuterPlacement.fieldPlace_injective (Rolling1588Lifetime.phaseHost.injective h)

theorem phaseRelabel_eqB (r : Wire) : StairPhysicalLayout.phaseRelabel r =
    StairPlaceFast.phaseHostB (StairPlaceFast.fieldPlaceB r) := by
  rw [StairPhysicalLayout.phaseRelabel, StairPlaceFast.phaseHost_eqB, StairPlaceFast.fieldPlace_eqB]

theorem rows87_inDom : (StairPhysicalLayout.rowSites 87).all (fun r =>
    decide (InDomN (StairPlaceFast.phaseHostB (StairPlaceFast.fieldPlaceB r)))) = true := by
  decide +kernel

/-- A codec piece of budget 87 on its row sites, relabelled into the phase context. -/
theorem sound_codec87 (P : Program) (hp : GatePhysical P)
    (hrow : ∀ r ∈ wires P, r ∈ StairPhysicalLayout.rowSites 87) :
    Sound (renameProgram StairPhysicalLayout.phaseRelabel P) := by
  refine ⟨gatePhysical_rename _ phaseRelabel_injective P hp, ?_⟩
  intro q hq
  rw [renameProgram_support, Finset.mem_image] at hq
  obtain ⟨r, hr, rfl⟩ := hq
  have t := List.all_eq_true.mp rows87_inDom r (hrow r hr)
  rw [phaseRelabel_eqB]
  exact of_decide_eq_true t

theorem pack87_rows' : ∀ r ∈ wires (StairPhysicalPrimitives.pack 87),
    r ∈ StairPhysicalLayout.rowSites 87 :=
  StairPhysicalPhase.pack_inside 87 StairPhysicalPhase.budget87_mem

theorem unpack87_rows' : ∀ r ∈ wires (StairPhysicalPrimitives.unpack 87),
    r ∈ StairPhysicalLayout.rowSites 87 :=
  StairPhysicalPhase.unpack_inside 87 StairPhysicalPhase.budget87_mem

/-! K6 (replay budget): the `xRelabel` orientation piece without evaluating `xRelabel` (a
`List.find?` over 88 sites per label, ≈ 5 s per theorem): physicality by renaming with an
injection, domain from the closed-form `phaseRelabel` and the 176 fixed `xSwap` images. -/

theorem k6_xRelabel_injective : Function.Injective StairV3Primitives.xRelabel := by
  intro a b h
  have t := congrArg StairV3Primitives.xSwap h
  unfold StairV3Primitives.xRelabel at t
  rw [StairV3Primitives.xSwap_invol, StairV3Primitives.xSwap_invol] at t
  exact phaseRelabel_injective t

theorem k6_all_wires (c : Wire → Bool) : ∀ (P : Program),
    P.all (fun i => (instrList i).all c) = true → ∀ q ∈ wires P, c q = true
  | [], _, q, hq => by simp [wires] at hq
  | i :: P, h, q, hq => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    rw [wires, Finset.mem_union] at hq
    rcases hq with hq | hq
    · exact List.all_eq_true.mp h.1 q (mem_instrList q i hq)
    · exact k6_all_wires c P h.2 q hq

theorem k6_xSwap_fixed : (List.range 88).all (fun k =>
    decide (InDomN (StairPhysicalLayout.bSite k)) && decide (InDomN (MappedCompressed.base (770 + k)))) = true := by
  decide +kernel

theorem k6_orient_sound : Sound (renameProgram StairV3Primitives.xRelabel (StairV3Primitives.orient 425)) := by
  refine ⟨gatePhysical_rename _ k6_xRelabel_injective _
    (CodecBitSliceVerify.physical_of_check _ (by decide +kernel)), ?_⟩
  have hc : (StairV3Primitives.orient 425).all (fun i => (instrList i).all (fun q =>
      decide (InDomN (StairPlaceFast.phaseHostB (StairPlaceFast.fieldPlaceB q))))) = true := by
    decide +kernel
  intro q hq
  rw [renameProgram_support, Finset.mem_image] at hq
  obtain ⟨r, hr, rfl⟩ := hq
  have hp : InDomN (StairPhysicalLayout.phaseRelabel r) := by
    rw [phaseRelabel_eqB]
    exact of_decide_eq_true (k6_all_wires _ _ hc r hr)
  unfold StairV3Primitives.xRelabel
  rcases StairV3Primitives.xSwap_cases (StairPhysicalLayout.phaseRelabel r) with
    ⟨k, mem, -, e⟩ | ⟨k, mem, -, e⟩ | e
  · rw [e]
    have t := List.all_eq_true.mp k6_xSwap_fixed k mem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at t
    exact t.1
  · rw [e]
    have t := List.all_eq_true.mp k6_xSwap_fixed k mem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at t
    exact t.2
  · rw [e]
    exact hp

theorem k6_orientFlip_sound :
    Sound (renameProgram StairV3Primitives.xRelabel (StairV3Primitives.orientFlip 425)) := by
  refine ⟨?_, fun q hq => k6_orient_sound.good q
    (FlipSwap.rename_wires_sub _ _ _ (StairV3Primitives.orientFlip_wires 425) hq)⟩
  have hp := k6_orient_sound.physical
  unfold StairV3Primitives.orient StairV3Primitives.orientFull at hp
  unfold StairV3Primitives.orientFlip StairV3Primitives.orientFullFlip
  exact FlipSwap.flipSwap_physical_rename' _ _ _ _ (by simp [StairCodec.reg]) hp

theorem v3_firstPack_sound : Sound StairV3Primitives.firstPack := by
  rw [StairV3Primitives.firstPack]
  apply sound_append
  · apply sound_append
    · apply sound_append
      · exact k6_orientFlip_sound
      · exact ⟨CodecBitSliceVerify.physical_of_check _ (by decide +kernel),
          good_of_check _ (by decide +kernel)⟩
    · exact ⟨CodecBitSliceVerify.physical_of_check _ (by decide +kernel),
        good_of_check _ (by decide +kernel)⟩
  · exact sound_codec87 _ (v3_pack_physical 87 StairPhysicalPhase.budget87_mem) pack87_rows'

theorem v3_firstUnpack_sound : Sound StairV3Primitives.firstUnpack := by
  rw [StairV3Primitives.firstUnpack, List.append_assoc, List.append_assoc]
  apply sound_append
  · exact sound_codec87 _ (v3_unpack_physical 87 StairPhysicalPhase.budget87_mem) unpack87_rows'
  · apply sound_append
    · exact ⟨CodecBitSliceVerify.physical_of_check _ (by decide +kernel),
        good_of_check _ (by decide +kernel)⟩
    · apply sound_append
      · exact ⟨CodecBitSliceVerify.physical_of_check _ (by decide +kernel),
          good_of_check _ (by decide +kernel)⟩
      · exact k6_orientFlip_sound

end ECDSAAdd.Entrant.StairPhysicalV3

end
end Merge_StairPhysicalV3CheckPhase_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairPhysicalV3Instance_at_StairSideA` -/
section Merge_StairPhysicalV3Instance_at_StairSideA

/-!
# Field 9 on CANON v3: the slot instances for the tree as built

* `hostSlots_v3` — the v3 host plan (`StairV3Primitives.hostPlan`: LT13's
  `hosts` of the live row, first packets on `hosts 87`);
* `boundarySlots_current` — the loan provider as built in CANON 1719
  (division endpoint `endPacket760DivLoan` (LT8/LT18), `endPacket760Loan68 false`,
  LT8's `canon760Loan` / `center760Loan`);
* `PrimitiveRowFacts` — the v3 primitive provider, row by row, from LT13's
  site lemmas (`StairPhysicalPrimitives.*_rows`) and kernel checks.
-/

section

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.StairPhysicalV3

open ECDSAAdd Arithmetic RecordedQuantum Challenge
open MappedCompressed Secp256k1 BalancedField Baselines
open StairRestSupport

/-! ## Host plan -/

theorem hosts_indom : ∀ B ∈ StairPhysicalLayout.budgets,
    ∀ q ∈ StairPhysicalLayout.hosts B, InDom q := by
  intro B hB
  simp only [StairPhysicalLayout.budgets, List.mem_cons, List.not_mem_nil,
    or_false] at hB
  rcases hB with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel


/-- A loaned group's hosts (row hosts or `poolHosts`) are in the placed domain. -/
theorem groupHosts_indom (B : Nat) (hB : B ∈ StairPhysicalLayout.budgets) (q : Wire)
    (hq : q ∈ StairPhysicalLayout.hosts B ∨ q ∈ StairV3Primitives.poolHosts) : InDom q := by
  rcases hq with hq | hq
  · exact hosts_indom B hB q hq
  · simp only [StairV3Primitives.poolHosts, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl
    decide

theorem hostSlots_v3 : HostSlots StairConcreteAssembly.hostPlan where
  group := by
    intro divide d f c mem q hq
    simp only [v3Groups, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq] at mem
    rcases mem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact hosts_indom 87 (by decide) q hq
    · exact groupHosts_indom 62 (by decide) q (List.mem_append.mp hq)
    · exact groupHosts_indom 47 (by decide) q (List.mem_append.mp hq)
    · exact groupHosts_indom 32 (by decide) q (List.mem_append.mp hq)
    · exact groupHosts_indom 22 (by decide) q (List.mem_append.mp hq)
    · exact groupHosts_indom 12 (by decide) q (List.mem_append.mp hq)
    · exact groupHosts_indom 12 (by decide) q (Or.inr hq)
    · simp [StairConcreteAssembly.hostPlan, StairV3Primitives.hostPlan] at hq
  firstPacket := fun _ q hq => hosts_indom 87 (by decide) q hq

/-! ## Boundary programs of the loan provider as built -/

theorem bestLoans_endPacket_false68 :
    StairConcrete.bestLoans.endPacket false 68 =
      StairEndpointLoan44.endPacket760Loan44 false := by
  simp only [StairConcrete.bestLoans, StairConcrete.endPacket, Bool.false_eq_true,
    if_false, if_true]

/-- LT44 (replay budget): the 44 borrowed converter hosts are in the placed domain (one small
kernel evaluation; the loaned converters themselves are no longer evaluated: 24 s + 19 s). -/
theorem converterHosts_indom :
    StairBoundaryLoan.converterHosts.all (fun q => decide (InDom q)) = true := by
  decide +kernel








/-! ## The primitive provider, row by row -/















/-- Pack/unpack support of a row (LT13 `pack_rows` / `unpack_rows`). -/
theorem good_pack_row (B : Nat) (hB : B ∈ StairPhysicalLayout.budgets) :
    Good (StairPhysicalPrimitives.pack B) :=
  good_of_mem_list (StairPhysicalPrimitives.pack_rows B hB) (rowSitesL_indom B hB)

theorem good_unpack_row (B : Nat) (hB : B ∈ StairPhysicalLayout.budgets) :
    Good (StairPhysicalPrimitives.unpack B) :=
  good_of_mem_list (StairPhysicalPrimitives.unpack_rows B hB) (rowSitesL_indom B hB)


theorem sound_tickReverse_row (B : Nat) (hB : B ∈ StairPhysicalLayout.budgets) :
    Sound (StairPhysicalPrimitives.tickReverse (StairPhysicalLayout.startFor B)) := by
  obtain ⟨s1, -, -, s4, -, s6⟩ := StairPhysicalPrimitives.budget_shape B hB
  refine ⟨?_, good_of_mem_list (StairPhysicalPrimitives.tickReverse_rows B hB)
    (rowSitesL_indom B hB)⟩
  unfold StairPhysicalPrimitives.tickReverse
  rw [s1]
  exact W.ReverseCarry.compactReceiverTick_physical _ _ (by omega)
    (StairPhysicalLayout.segmentMap_pool_nodup B hB)




theorem reverseSites_indom : ∀ q ∈ StairTerminalV3.reverseSites, InDom q := by
  decide +kernel





/-- The primitive slot, given the four facts not derived from LT13's row
lemmas: the codec pack/unpack and orientation physicality and the first-row
phase pieces (kernel checks, `StairPhysicalV3CheckCodec` / `CheckPhase`). -/
structure PrimitiveChecks : Prop where
  packPhysical : ∀ B ∈ StairPhysicalLayout.budgets,
    GatePhysical (StairPhysicalPrimitives.pack B)
  unpackPhysical : ∀ B ∈ StairPhysicalLayout.budgets,
    GatePhysical (StairPhysicalPrimitives.unpack B)
  orient : ∀ f ∈ ([450, 465, 480, 490, 500] : List Nat),
    Sound (StairV3Primitives.orient f)
  firstPack : Sound StairV3Primitives.firstPack
  firstUnpack : Sound StairV3Primitives.firstUnpack




end ECDSAAdd.Entrant.StairPhysicalV3

end
end Merge_StairPhysicalV3Instance_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairPhysicalV3Final_at_StairSideA` -/
section Merge_StairPhysicalV3Final_at_StairSideA

/-!
# Field 9 `physical_composition` for the CANON v3 assembly as built

CANON 1719 (frozen program).  All slots are discharged for the program as
built: LT13/LT1 primitives (with `StairPhysicalPrimitivesFix505` and
`StairTerminalV3`), the v3 host plan, and `StairConcrete.bestLoans`
(`boundarySlots_current`).  The exact `StairOpen.physical_composition` field
type (= `StairOpenWiring.Remaining.physical_composition`); no hypotheses.
-/

section

set_option autoImplicit false

namespace ECDSAAdd.Entrant.StairPhysicalV3

open ECDSAAdd Arithmetic Challenge

theorem primitiveChecks : PrimitiveChecks :=
  ⟨v3_pack_physical, v3_unpack_physical, v3_orient_sound, v3_firstPack_sound,
    v3_firstUnpack_sound⟩


end ECDSAAdd.Entrant.StairPhysicalV3

end
end Merge_StairPhysicalV3Final_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairCallerEntry_at_StairSideA` -/
section Merge_StairCallerEntry_at_StairSideA

/-!
# Caller replay, entry stage (LT6, field 8)

The record's division stage `entryYAll ++ entryXNew ++ restEntry` is replaced
in the hosted program by `entryYAll ++ entryXNew ++ hostedEntryRest`.  The
record proves the stage through the kernel-generic `division_step`; the same
proof with the hosted kernel gives the same `PointDialogValues` triple.  Since
`PointDialogValues` determines the whole basis, the two stages then have equal
runs for arbitrary measurement tapes (`entryStage_eq`).
-/

section

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.StairCallerEntry

open ECDSAAdd Arithmetic Challenge

attribute [local irreducible] run wires toffoliCount measurementCount gateSlots GatePhysical

/-- Two states with the same phase and the same complete `PointDialogValues`
description are equal. -/
theorem state_eq_of_values {L : ControlledPointLayout} {X Y : Fp} {G : Bool}
    {base : BasisState} {s a b : State}
    (ha : a.phase = s.phase ∧ PointDialogValues L X Y G base a.basis)
    (hb : b.phase = s.phase ∧ PointDialogValues L X Y G base b.basis) : a = b := by
  apply State.extensionality
  · exact ha.1.trans hb.1.symm
  · funext q
    by_cases hx : q ∈ L.point.x
    · exact (regValue_eq_iff _ _ _).mp (ha.2.x.trans hb.2.x.symm) q hx
    by_cases hy : q ∈ L.point.y
    · exact (regValue_eq_iff _ _ _).mp (ha.2.y.trans hb.2.y.symm) q hy
    have hq : q ∉ L.point.x ++ L.point.y := by
      simp [hx, hy]
    exact (ha.2.rest q hq).trans (hb.2.rest q hq).symm

section Division
open Arithmetic Secp256k1 Challenge Baselines ControlledPointLayout MappedCompressed
  CompressedPointDialog CompressedAllocation CompressedFieldSupport DirectSkywalk
  BalancedField History5 EntryFuse EntryFuseFinite ExitFusionResearch FrontierEntry1591Callers
  ReflectionE1TickGap OB5 Rolling1588Lifetime ParityCarry ParityConvert ParityUniform ParityXEntry
attribute [local irreducible] Rolling1588.entryFieldHosted




end Division

section Head
open Arithmetic RecordedQuantum MeasuredCodec5 Baselines Secp256k1 ControlledPointLayout
  InputSentinel CompressedPointDialog CompressedAllocation CompressedFieldSupport
  EntryFuse EntryFuseFinite ExitFusionResearch FrontierEntry1591Callers BalancedField
  Challenge ParityCarry FlagEntry ParityFinalBothInverse23Out ParityEven ParityUniform
open FlagExit
open ParityXExitInverse23Kernel ParityStageBothInverse23 A161Generic ParityXEntry



end Head

end ECDSAAdd.Entrant.StairCallerEntry

end
end Merge_StairCallerEntry_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairCallerDomain_at_StairSideA` -/
section Merge_StairCallerDomain_at_StairSideA

/-!
# Field 8 caller chain on the full placed domain (LT11)

The record's caller theorems (`FrontierEntry1591Callers.entry_correct`,
`entry_eq`, `division_step`, and LT6's `hostedExitN_pw`) take the kernel support
premise `wires K ⊆ OB5Support.logicalSites` only to feed the domain-generic
transfer theorems `FrontierEntry1591Callers.entryTransfer` and
`wordTransferN` with an injectivity domain.  `OB5Support.logicalSites` excludes
the record's omitted bank `base 515..716`, so it cannot contain the hosted
kernels of the staircase (slack hosts `base 515..582`, codec scratch).

Here the same transfers are run on `callerDomain` = the 2,314 shared labels
plus the generic control and the three scalar selectors.  On that domain
`wireFn2 L` is injective (it is a sub-domain of the record's placed point
inventory `MappedCompressed.pointIndexSites`), every shared work label is sent
into the clean dialog pool (`MappedCompressed.pointIndexWire_work_mem`), and no
label is sent to the caller's `control` wire (whose only preimage in the placed
inventory is the metadata label `base 2402`).

Proved here (namespace `ECDSAAdd.Entrant.StairSemanticFinal`):
* `callerDomain`, `logical_sub_caller`, `placed_injOn`, `wireFn2_injOn_caller`,
  `sharedWork_caller`, `control_not_caller_image`;
* `entry_correctD`, `entry_eqD`, `division_stepD` (record proofs, domain
  `callerDomain`);
* `hostedEntryRef_stepD`, `hostedStageAll_stepD`, `entryStage_eqD`,
  `hostedExitN_pwD`, `hosted_rest_pwD`, `secondStage_eqD` (LT6's hosted stage
  lemmas with the support premise in `callerDomain`).
-/

section

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.StairSemanticFinal

open ECDSAAdd Arithmetic Challenge
open MappedCompressed

attribute [local irreducible] run wires toffoliCount measurementCount gateSlots GatePhysical

/-! ## The caller domain -/




theorem caller_index (q : Wire) (hq : q ∈ callerDomain) :
    ∃ i, (i < 2314 ∨ i = 2400 ∨ i = 2409 ∨ i = 2410 ∨ i = 2411) ∧ q = base i := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq)
  refine ⟨i, ?_, rfl⟩
  simp only [callerIndices, List.mem_append, List.mem_range'_1, List.mem_cons,
    List.not_mem_nil, or_false] at hi
  omega

theorem logical_sub_caller : OB5Support.logicalSites ⊆ callerDomain := by
  intro q hq
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq)
  simp only [OB5Support.logicalIndices, List.mem_append, List.mem_range'_1, List.mem_cons,
    List.not_mem_nil, or_false] at hi
  exact base_mem_caller i (by omega)

theorem divisor_caller : (wireBlock base 770 256).toFinset ⊆ callerDomain := by
  intro q hq
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq)
  simp only [List.mem_range'_1] at hi
  exact base_mem_caller i (by omega)

theorem numerator_caller : (wireBlock base 2056 256).toFinset ⊆ callerDomain := by
  intro q hq
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq)
  simp only [List.mem_range'_1] at hi
  exact base_mem_caller i (by omega)

theorem generic_caller : base 2400 ∈ callerDomain := base_mem_caller 2400 (by omega)

/-! ## Injectivity of the record placement on the placed point inventory -/

/-- The record's placed point inventory (LT7's `StairPlacedDomain.placedDomain`). -/
def placedDomain : Finset Wire := (MappedCompressed.pointIndexSites.map base).toFinset

private theorem nodup_map_injD (f : Nat → Wire) (xs : List Nat)
    (nd : (xs.map f).Nodup) (a b : Nat) (ha : a ∈ xs) (hb : b ∈ xs)
    (eq : f a = f b) : a = b := by
  induction xs generalizing a b with
  | nil => simp at ha
  | cons c cs ih =>
    have head := List.nodup_cons.mp nd
    rcases List.mem_cons.mp ha with atHead | inTailA
    · rcases List.mem_cons.mp hb with btHead | inTailB
      · exact atHead.trans btHead.symm
      · have inMap : f b ∈ cs.map f := List.mem_map.mpr ⟨b, inTailB, rfl⟩
        have headEq : f c = f b := (congrArg f atHead).symm.trans eq
        exact (head.1 (headEq.symm ▸ inMap)).elim
    · rcases List.mem_cons.mp hb with btHead | inTailB
      · have inMap : f a ∈ cs.map f := List.mem_map.mpr ⟨a, inTailA, rfl⟩
        have headEq : f a = f c := eq.trans (congrArg f btHead)
        exact (head.1 (headEq ▸ inMap)).elim
      · exact ih head.2 a b inTailA inTailB eq

private theorem swap2_placed (a : Wire) (ha : a ∈ placedDomain) :
    ∃ j, j ∈ MappedCompressed.pointIndexSites ∧ swap2 a = base j := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
  have m1797 : (1797 : Nat) ∈ MappedCompressed.pointIndexSites :=
    List.mem_append.mpr (Or.inl (List.mem_range'_1.mpr ⟨by norm_num, by norm_num⟩))
  have m769 : (769 : Nat) ∈ MappedCompressed.pointIndexSites :=
    List.mem_append.mpr (Or.inl (List.mem_range'_1.mpr ⟨by norm_num, by norm_num⟩))
  unfold swap2
  split_ifs
  · exact ⟨1797, m1797, rfl⟩
  · exact ⟨769, m769, rfl⟩
  · exact ⟨i, hi, rfl⟩

/-- `wireFn2 L` is injective on the placed point inventory (LT7's argument). -/
theorem placed_injOn (L : ControlledPointLayout) (hw : L.Widths) (hn : L.wires.Nodup) :
    ∀ a ∈ placedDomain, ∀ b ∈ placedDomain, wireFn2 L a = wireFn2 L b → a = b := by
  have nd := (MappedCompressed.pointIndexSites_perm L hw).nodup_iff.mpr
    (L.skywalkDirectDeclaredSites_nodup hn)
  intro a ha b hb eq
  obtain ⟨i, hi, hai⟩ := swap2_placed a ha
  obtain ⟨j, hj, hbj⟩ := swap2_placed b hb
  have e : MappedCompressed.pointIndexWire L i =
      MappedCompressed.pointIndexWire L j := by
    have h := eq
    simp only [wireFn2, hai, hbj, MappedCompressed.pointWireFn_base] at h
    exact h
  have ij : i = j :=
    nodup_map_injD (MappedCompressed.pointIndexWire L) _ nd i j hi hj e
  have sw : swap2 a = swap2 b := by rw [hai, hbj, ij]
  calc a = swap2 (swap2 a) := (swap2_involutive a).symm
    _ = swap2 (swap2 b) := by rw [sw]
    _ = b := swap2_involutive b

theorem caller_sub_placed : callerDomain ⊆ placedDomain := by
  intro q hq
  obtain ⟨i, hi, rfl⟩ := caller_index q hq
  apply List.mem_toFinset.mpr
  apply List.mem_map.mpr
  refine ⟨i, ?_, rfl⟩
  simp only [MappedCompressed.pointIndexSites, List.mem_append, List.mem_range'_1]
  omega

theorem wireFn2_injOn_caller (L : ControlledPointLayout) (hw : L.Widths)
    (hn : L.wires.Nodup) :
    ∀ a ∈ callerDomain, ∀ b ∈ callerDomain, wireFn2 L a = wireFn2 L b → a = b :=
  fun a ha b hb eq => placed_injOn L hw hn a (caller_sub_placed ha) b (caller_sub_placed hb) eq

/-! ## Shared work and the control wire -/

/-- Every shared work label of the caller domain is placed in the clean dialog
pool. -/
theorem sharedWork_caller (L : ControlledPointLayout) (hw : L.Widths) :
    ∀ q ∈ skywalkSharedWires base, q ∈ callerDomain →
      q ∉ wireBlock base 770 256 → q ∉ wireBlock base 2056 256 →
      wireFn2 L q ∈ L.dialogPool := by
  intro q hq _ hx hy
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
  simp only [List.mem_range'_1] at hi
  have outsideX : i < 770 ∨ 1026 ≤ i := by
    by_contra bad
    exact hx (List.mem_map.mpr ⟨i, List.mem_range'_1.mpr ⟨by omega, by omega⟩, rfl⟩)
  have outsideY : i < 2056 ∨ 2312 ≤ i := by
    by_contra bad
    exact hy (List.mem_map.mpr ⟨i, List.mem_range'_1.mpr ⟨by omega, by omega⟩, rfl⟩)
  simp only [wireFn2]
  by_cases h1 : i = 769
  · subst h1
    rw [show swap2 (base 769) = base 1797 by simp [swap2], pointWireFn_base]
    exact pointIndexWire_work_mem L hw 1797 (by omega) (by omega) (by omega)
  · by_cases h2 : i = 1797
    · subst h2
      rw [show swap2 (base 1797) = base 769 by simp only [swap2, base]; simp,
        pointWireFn_base]
      exact pointIndexWire_work_mem L hw 769 (by omega) (by omega) (by omega)
    · rw [swap2_fix (base i)
        (fun e => h1 (by have e' : i + 16 = 769 + 16 := e; omega))
        (fun e => h2 (by have e' : i + 16 = 1797 + 16 := e; omega)),
        pointWireFn_base]
      exact pointIndexWire_work_mem L hw i hi.2 outsideX outsideY

/-- No caller-domain label is placed on the caller's `control` wire. -/
theorem control_not_caller_image (L : ControlledPointLayout) (hw : L.Widths)
    (hn : L.wires.Nodup) :
    ∀ q ∈ callerDomain, wireFn2 L q ≠ L.control := by
  intro q hq eq
  have c2402 : wireFn2 L (base 2402) = L.control := by
    simp only [wireFn2]
    rw [swap2_fix (base 2402) (by decide) (by decide), pointWireFn_base]
    exact (pointIndexWire_metadata L).2.2.1
  have m2402 : base 2402 ∈ placedDomain := by
    apply List.mem_toFinset.mpr
    apply List.mem_map.mpr
    refine ⟨2402, ?_, rfl⟩
    simp only [MappedCompressed.pointIndexSites, List.mem_append, List.mem_range'_1]
    omega
  have same : q = base 2402 :=
    placed_injOn L hw hn q (caller_sub_placed hq) _ m2402 (eq.trans c2402.symm)
  obtain ⟨i, hi, rfl⟩ := caller_index q hq
  have e : i + 16 = 2402 + 16 := same
  omega

/-! ## The record's division-kernel caller theorems on the caller domain -/

section Entry
open Arithmetic Secp256k1 DirectSkywalk MappedCompressed MappedCompressed.LaneA
  CompressedAllocation CompressedFieldSupport OffsetBorrowedCanonical BalancedField History5
  ControlledPointLayout CompressedPointDialog EntryFuse EntryFuseFinite
open FrontierEntry1591Callers



section EntryStep
attribute [local irreducible] fusedY fastConstAdd


end EntryStep
end Entry

/-! ## The support premises -/



/-! ## Hosted division stage (LT6's `StairCallerEntry`, caller domain) -/

section Division
open Arithmetic Secp256k1 Challenge Baselines ControlledPointLayout MappedCompressed
  CompressedPointDialog CompressedAllocation CompressedFieldSupport DirectSkywalk
  BalancedField History5 EntryFuse EntryFuseFinite ExitFusionResearch FrontierEntry1591Callers
  ReflectionE1TickGap OB5 Rolling1588Lifetime ParityCarry ParityConvert ParityUniform ParityXEntry
attribute [local irreducible] Rolling1588.entryFieldHosted



end Division

section Head
open Arithmetic RecordedQuantum MeasuredCodec5 Baselines Secp256k1 ControlledPointLayout
  InputSentinel CompressedPointDialog CompressedAllocation CompressedFieldSupport
  EntryFuse EntryFuseFinite ExitFusionResearch FrontierEntry1591Callers BalancedField
  Challenge ParityCarry FlagEntry ParityFinalBothInverse23Out ParityEven ParityUniform
open FlagExit
open ParityXExitInverse23Kernel ParityStageBothInverse23 A161Generic ParityXEntry


end Head

/-! ## Hosted multiplication stage (LT6's `StairCallerGeneric`, caller domain) -/

section ExitKernel
open Arithmetic MappedCompressed DirectSkywalk Secp256k1 Rolling1588Lifetime BalancedField
  ControlledPointLayout CompressedPointDialog ParityEven
open ParityXExitInverse23Kernel


end ExitKernel

section Second
open Arithmetic RecordedQuantum MeasuredCodec5 Baselines Secp256k1 ControlledPointLayout
  InputSentinel CompressedPointDialog CompressedAllocation CompressedFieldSupport
  EntryFuse EntryFuseFinite ExitFusionResearch FrontierEntry1591Callers BalancedField
  Challenge ParityCarry FlagEntry ParityFinalBothInverse23Out ParityEven ParityUniform
open FlagExit
open ParityXExitInverse23Kernel ParityStageBothInverse23 A161Generic ParityXEntry



end Second

end ECDSAAdd.Entrant.StairSemanticFinal

end
end Merge_StairCallerDomain_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairCallerCheck_at_StairSideA` -/
section Merge_StairCallerCheck_at_StairSideA

/-!
# A Boolean support checker for the caller domain (LT11, fields 8 and 9)

`allCaller P = true` says that every wire of every instruction of `P`
(including both correction lists of every measurement) is a caller-domain
label: `base i` with `i < 2314`, or one of the four scalar labels
`base 2400, 2409, 2410, 2411`.  It is a plain structural recursion with
`Nat` comparisons, so `decide +kernel` evaluates it on a concrete program.

`allCaller_sound` turns it into `wires P ⊆ callerDomain`, the support premise
`EntrySupportD` / `ExitSupportD` of field 8 (and, by `placed_of_caller`, the
placed-domain premise of field 9).

The structural rules (`allCaller_append`, `allCaller_rename`) and the
`PreservesCaller` facts for the wrapper renamings (`phaseHost`,
`Prefix1590.borrow`, `HostOB5.hostSwap`, the parity swap, `OB5.sig i`) let a
kernel be checked component by component.
-/

section

set_option autoImplicit false
set_option maxRecDepth 30000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.StairSemanticFinal

open ECDSAAdd Arithmetic Challenge
open MappedCompressed

/-! ## Numeric membership -/

/-- Numeric form of caller-domain membership (`base i = i + 16`). -/
abbrev CallerNatP (q : Nat) : Prop :=
  (16 ≤ q ∧ q < 2330) ∨ q = 2416 ∨ q = 2425 ∨ q = 2426 ∨ q = 2427

def callerNat (q : Nat) : Bool := decide (CallerNatP q)

theorem callerNat_iff (q : Nat) : callerNat q = true ↔ CallerNatP q := by
  unfold callerNat
  exact decide_eq_true_iff

private theorem nat_low_helper (q : Nat) (h1 : 16 ≤ q) (h2 : q < 2330) :
    q - 16 + 16 = q ∧ q - 16 < 2314 := ⟨by omega, by omega⟩

theorem callerNat_sound (q : Wire) (h : callerNat q = true) : q ∈ callerDomain := by
  have hq : CallerNatP q := (callerNat_iff q).mp h
  rcases hq with ⟨h1, h2⟩ | h3 | h3 | h3 | h3
  · have ar := nat_low_helper q h1 h2
    have e : base (q - 16) = q := ar.1
    rw [← e]
    exact base_mem_caller (q - 16) (Or.inl ar.2)
  · subst h3
    exact base_mem_caller 2400 (by decide)
  · subst h3
    exact base_mem_caller 2409 (by decide)
  · subst h3
    exact base_mem_caller 2410 (by decide)
  · subst h3
    exact base_mem_caller 2411 (by decide)

theorem callerNat_complete (q : Wire) (h : q ∈ callerDomain) : callerNat q = true := by
  obtain ⟨i, hi, rfl⟩ := caller_index q h
  rw [callerNat_iff]
  show (16 ≤ i + 16 ∧ i + 16 < 2330) ∨ i + 16 = 2416 ∨ i + 16 = 2425 ∨
    i + 16 = 2426 ∨ i + 16 = 2427
  rcases hi with h1 | h1 | h1 | h1 | h1
  · have a : 16 ≤ i + 16 := by omega
    have b : i + 16 < 2330 := by omega
    exact Or.inl ⟨a, b⟩
  · subst h1
    exact Or.inr (Or.inl rfl)
  · subst h1
    exact Or.inr (Or.inr (Or.inl rfl))
  · subst h1
    exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · subst h1
    exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

/-! ## The checker -/

def corrCaller : List Correction → Bool
  | [] => true
  | .Z t :: cs => callerNat t && corrCaller cs
  | .CZ a b :: cs => callerNat a && callerNat b && corrCaller cs

def instrCaller : Instr → Bool
  | .X t => callerNat t
  | .CX c t => callerNat c && callerNat t
  | .CCX a b t => callerNat a && callerNat b && callerNat t
  | .measureX t c₀ c₁ => callerNat t && corrCaller c₀ && corrCaller c₁

def allCaller : Program → Bool
  | [] => true
  | i :: p => instrCaller i && allCaller p

theorem corrCaller_sound (cs : List Correction) (h : corrCaller cs = true) :
    correctionWires cs ⊆ callerDomain := by
  induction cs with
  | nil => simp [correctionWires]
  | cons c cs ih =>
    cases c with
    | Z t =>
      simp only [corrCaller, Bool.and_eq_true] at h
      intro q hq
      simp only [correctionWires, Finset.mem_union, Finset.mem_singleton] at hq
      rcases hq with rfl | hq
      · exact callerNat_sound _ h.1
      · exact ih h.2 hq
    | CZ a b =>
      simp only [corrCaller, Bool.and_eq_true] at h
      intro q hq
      simp only [correctionWires, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton] at hq
      rcases hq with (rfl | rfl) | hq
      · exact callerNat_sound _ h.1.1
      · exact callerNat_sound _ h.1.2
      · exact ih h.2 hq

theorem instrCaller_sound (i : Instr) (h : instrCaller i = true) :
    i.wires ⊆ callerDomain := by
  intro q hq
  cases i with
  | X t =>
    simp only [Instr.wires, Finset.mem_singleton] at hq
    subst hq
    exact callerNat_sound _ h
  | CX c t =>
    simp only [instrCaller, Bool.and_eq_true] at h
    simp only [Instr.wires, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact callerNat_sound _ h.1
    · exact callerNat_sound _ h.2
  | CCX a b t =>
    simp only [instrCaller, Bool.and_eq_true] at h
    simp only [Instr.wires, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · exact callerNat_sound _ h.1.1
    · exact callerNat_sound _ h.1.2
    · exact callerNat_sound _ h.2
  | measureX t c₀ c₁ =>
    simp only [instrCaller, Bool.and_eq_true] at h
    simp only [Instr.wires, Finset.mem_union, Finset.mem_singleton] at hq
    rcases hq with (rfl | h0) | h1
    · exact callerNat_sound _ h.1.1
    · exact corrCaller_sound c₀ h.1.2 h0
    · exact corrCaller_sound c₁ h.2 h1

/-- Soundness: a checked program is supported in the caller domain. -/
theorem allCaller_sound (P : Program) (h : allCaller P = true) : wires P ⊆ callerDomain := by
  induction P with
  | nil => simp [wires]
  | cons i p ih =>
    simp only [allCaller, Bool.and_eq_true] at h
    intro q hq
    simp only [wires, Finset.mem_union] at hq
    rcases hq with hq | hq
    · exact instrCaller_sound i h.1 hq
    · exact ih h.2 hq

/-! ## Structural rules -/


theorem wires_sub_of_parts (P Q : Program) (hP : wires P ⊆ callerDomain)
    (hQ : wires Q ⊆ callerDomain) : wires (P ++ Q) ⊆ callerDomain := by
  rw [wires_append]
  exact Finset.union_subset hP hQ


theorem rename_caller (f : Wire → Wire) (hf : PreservesCaller f) (P : Program)
    (hP : wires P ⊆ callerDomain) : wires (renameProgram f P) ⊆ callerDomain := by
  rw [renameProgram_support]
  intro q hq
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hq
  exact hf r (hP hr)



theorem preserves_perm_trans (e₁ e₂ : Equiv.Perm Wire) (h₁ : PreservesCaller e₁)
    (h₂ : PreservesCaller e₂) : PreservesCaller (e₁.trans e₂) :=
  fun q hq => h₂ _ (h₁ q hq)

/-! ## The wrapper renamings preserve the caller domain -/

theorem preserves_phaseHost : PreservesCaller Rolling1588Lifetime.phaseHost := by
  unfold Rolling1588Lifetime.phaseHost
  exact preserves_perm_trans _ _
    (preserves_swap _ _ (base_mem_caller _ (by omega)) (base_mem_caller _ (by omega)))
    (preserves_perm_trans _ _
      (preserves_swap _ _ (base_mem_caller _ (by omega)) (base_mem_caller _ (by omega)))
      (preserves_swap _ _ (base_mem_caller _ (by omega)) (base_mem_caller _ (by omega))))




theorem sig_values (i : Nat) (hi : i ≤ 511) (q : Nat) (h1 : 16 ≤ q) (h2 : q < 2330) :
    16 ≤ OB5.sig i q ∧ OB5.sig i q < 2330 := by
  unfold OB5.sig
  by_cases hc : (1301 ≤ q ∧ q ≤ 1044+i) ∨ (2069 ≤ q+i ∧ q ≤ 1812)
  · rw [if_pos hc]
    rcases hc with ⟨c1, c2⟩ | ⟨c1, c2⟩
    · have a : 16 ≤ 3113 - q := by omega
      have b : 3113 - q < 2330 := by omega
      exact ⟨a, b⟩
    · have a : 16 ≤ 3113 - q := by omega
      have b : 3113 - q < 2330 := by omega
      exact ⟨a, b⟩
  · rw [if_neg hc]
    exact ⟨h1, h2⟩

theorem sig_fixed (i : Nat) (hi : i ≤ 511) (q : Nat) (h : 2330 ≤ q) : OB5.sig i q = q := by
  unfold OB5.sig
  have hc : ¬((1301 ≤ q ∧ q ≤ 1044+i) ∨ (2069 ≤ q+i ∧ q ≤ 1812)) := by
    intro hc
    rcases hc with ⟨c1, c2⟩ | ⟨c1, c2⟩ <;> omega
  rw [if_neg hc]

theorem preserves_sig (i : Nat) (hi : i ≤ 511) : PreservesCaller (OB5.sig i) := by
  intro q hq
  have h : CallerNatP q := (callerNat_iff q).mp (callerNat_complete q hq)
  apply callerNat_sound
  rw [callerNat_iff]
  rcases h with ⟨h1, h2⟩ | h3 | h3 | h3 | h3
  · exact Or.inl (sig_values i hi q h1 h2)
  · subst h3
    rw [sig_fixed i hi 2416 (by decide)]
    exact Or.inr (Or.inl rfl)
  · subst h3
    rw [sig_fixed i hi 2425 (by decide)]
    exact Or.inr (Or.inr (Or.inl rfl))
  · subst h3
    rw [sig_fixed i hi 2426 (by decide)]
    exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · subst h3
    rw [sig_fixed i hi 2427 (by decide)]
    exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

/-- The composite field-tail placement is caller-preserving. -/
theorem fieldRename_caller (P : Program) (hP : wires P ⊆ callerDomain) :
    wires (StairSchedule.fieldRename P) ⊆ callerDomain := by
  unfold StairSchedule.fieldRename StairSchedule.parityRename
  exact rename_caller _ preserves_paritySwap _ (rename_caller _ preserves_hostSwap _ hP)

theorem borrow_caller (P : Program) (hP : wires P ⊆ callerDomain) :
    wires (renameProgram Prefix1590.borrow P) ⊆ callerDomain :=
  rename_caller _ preserves_borrow P hP

theorem phaseHost_caller (P : Program) (hP : wires P ⊆ callerDomain) :
    wires (renameProgram Rolling1588Lifetime.phaseHost P) ⊆ callerDomain :=
  rename_caller _ preserves_phaseHost P hP

end ECDSAAdd.Entrant.StairSemanticFinal

end
end Merge_StairCallerCheck_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairCallerParts_at_StairSideA` -/
section Merge_StairCallerParts_at_StairSideA

/-!
# Caller-domain support of the record pieces of the hosted kernels (LT11)

Every hosted kernel of the staircase (current CANON and the k = 44 re-plan)
is assembled from (i) the placed checkpoint primitives (LT13:
`StairPhysicalPrimitives.physicalPrimitives_caller`), (ii) hosted/loaned
groups and boundary components, and (iii) unchanged record pieces: tick
ranges of the record walk, the six-tick bridge, the terminal reverse bridge,
packet writes/reads at checkpoint ticks, the native first tick, the clears and
the scalar glue.  This module proves (iii).

Method.  The record kernels `InverseFiveEntry23.entryKernel15` and
`ParityXExitInverse23Kernel.kernelXN k` have support in
`OB5Support.logicalSites ⊆ callerDomain` (record theorems `entry_support530`,
`kernelXN_support`).  Their phases contain the record pieces as literal
append factors (after the tick-range split lemmas below).  Since
`phaseHost` is a permutation whose inverse preserves the caller domain, the
pieces' own labels are caller labels (`own_of_renamed`); every new wrapper
(`phaseHost`, `Prefix1590.borrow`, `fieldRename`, `OB5.sig i`) preserves the
caller domain (`StairCallerCheck`), so the pieces stay inside it wherever the
re-planned schedule places them.  Small field pieces are checked by
`decide +kernel` on `allCaller`.
-/

section

set_option autoImplicit false
set_option maxRecDepth 30000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.StairSemanticFinal

open ECDSAAdd Arithmetic Challenge
open MappedCompressed

/-! ## Generic support tools -/

theorem sub_left (P Q : Program) : wires P ⊆ wires (P ++ Q) := by
  rw [wires_append]
  exact Finset.subset_union_left

theorem sub_right (P Q : Program) : wires Q ⊆ wires (P ++ Q) := by
  rw [wires_append]
  exact Finset.subset_union_right


theorem preserves_swap_symm (a b : Wire) (ha : a ∈ callerDomain) (hb : b ∈ callerDomain) :
    PreservesCaller (Equiv.swap a b).symm := by
  rw [Equiv.symm_swap]
  exact preserves_swap a b ha hb

theorem preserves_symm_trans (e₁ e₂ : Equiv.Perm Wire) (h₁ : PreservesCaller e₁.symm)
    (h₂ : PreservesCaller e₂.symm) : PreservesCaller (e₁.trans e₂).symm := by
  intro q hq
  rw [Equiv.symm_trans_apply]
  exact h₁ _ (h₂ q hq)

theorem preserves_phaseHost_symm : PreservesCaller Rolling1588Lifetime.phaseHost.symm := by
  unfold Rolling1588Lifetime.phaseHost
  exact preserves_symm_trans _ _
    (preserves_swap_symm _ _ (base_mem_caller _ (by omega)) (base_mem_caller _ (by omega)))
    (preserves_symm_trans _ _
      (preserves_swap_symm _ _ (base_mem_caller _ (by omega)) (base_mem_caller _ (by omega)))
      (preserves_swap_symm _ _ (base_mem_caller _ (by omega)) (base_mem_caller _ (by omega))))

/-- Own labels from renamed labels, for a permutation whose inverse preserves the
caller domain. -/
theorem own_of_renamed (e : Equiv.Perm Wire) (he : PreservesCaller e.symm) (P : Program)
    (h : wires (renameProgram e P) ⊆ callerDomain) : wires P ⊆ callerDomain := by
  intro q hq
  have img : e q ∈ wires (renameProgram e P) := by
    rw [renameProgram_support]
    exact Finset.mem_image_of_mem _ hq
  have back := he _ (h img)
  simpa only [Equiv.symm_apply_apply] using back

theorem own_of_phaseHost (P : Program)
    (h : wires (renameProgram Rolling1588Lifetime.phaseHost P) ⊆ callerDomain) :
    wires P ⊆ callerDomain :=
  own_of_renamed _ preserves_phaseHost_symm P h

/-! ## Tick-range split lemmas -/


theorem reverse_split (isA : Bool) (m : Nat) : ∀ i n : Nat,
    Rolling1588.reverse isA i (m + n) =
      Rolling1588.reverse isA (i + m) n ++ Rolling1588.reverse isA i m := by
  induction m with
  | zero =>
    intro i n
    simp [Rolling1588.reverse]
  | succ m ih =>
    intro i n
    rw [Nat.succ_add]
    simp only [Rolling1588.reverse]
    rw [ih (i + 1) n, List.append_assoc, show i + 1 + m = i + (m + 1) by omega]

/-! ## The record phases are caller-supported in their own coordinates -/








/-! ## Record pieces of the first phase -/









/-! ## Record pieces of the reverse phases -/








/-! ## Packet reads/writes at the checkpoint ticks (direct check) -/

theorem packet_checkpoints :
    ∀ f ∈ [385, 410, 425, 430, 450, 465, 480, 490, 500],
      allCaller (renameProgram (OB5.sig f) (Rolling1588.Integer.packFirst base true f)) = true ∧
      allCaller (renameProgram (OB5.sig f) (Rolling1588.unpackAtTick true f)) = true := by
  decide +kernel

theorem packet_checkpoints_own (f : Nat)
    (hf : f ∈ [385, 410, 425, 430, 450, 465, 480, 490, 500]) :
    wires (renameProgram (OB5.sig f) (Rolling1588.Integer.packFirst base true f)) ⊆ callerDomain ∧
      wires (renameProgram (OB5.sig f) (Rolling1588.unpackAtTick true f)) ⊆ callerDomain :=
  ⟨allCaller_sound _ (packet_checkpoints f hf).1, allCaller_sound _ (packet_checkpoints f hf).2⟩

/-! ## Scalar glue of the hosted field -/

theorem glue_own :
    wires StairSchedule.hostedX ⊆ callerDomain ∧
      wires StairSchedule.paritySetup ⊆ callerDomain ∧
      wires FourScratchWindow.clearProgram ⊆ callerDomain ∧
      wires FourScratchWindow.unprefix ⊆ callerDomain :=
  ⟨allCaller_sound _ (by decide +kernel), allCaller_sound _ (by decide +kernel),
    allCaller_sound _ (by decide +kernel), allCaller_sound _ (by decide +kernel)⟩

end ECDSAAdd.Entrant.StairSemanticFinal

end
end Merge_StairCallerParts_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairCallerHosted_at_StairSideA` -/
section Merge_StairCallerHosted_at_StairSideA

/-!
# Caller-domain support of the hosted / loaned pieces (LT11)

Every hosted piece of the schedule is `StairHostsRetirement.retiredProgram d
hosts P`, i.e. the role-to-host rebinding (`StairLoan.rebindMany`, a nest of
swaps) followed by `retirementSwap`.  Both preserve the caller domain as soon
as roles and hosts are caller labels (`retiredProgram_caller`).

The inner programs are
* record field pieces (`R2SqEp760.endPacket760`, `HalfFieldOB5.copyN`,
  `R2SqEp760.canon760`, `R2SqEp760.center760`, `Rolling1588.placedFirstPacket`,
  record packet groups), whose own labels are caller labels by the record
  theorems `Rolling1588.entryFieldHosted_support` /
  `exitFieldHosted_support` and the invertibility of the field wrappers;
* the loaned packet groups `StairGroups.groups divide d first count`, proved
  structurally from the support of the loaned half
  (`StairLoan.half760Loan d divide`, field 5: `StairHalfSupportField.half_support`),
  through `loanWindow`, `selW`, `onPacket`, `shifted (Placement5.pi j)` and
  `PacketSequence.program`.  The half-support input is a parameter, so the
  k = 44 re-plan only needs the re-planned field-5 theorem.
-/

section

set_option autoImplicit false
set_option maxRecDepth 30000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.StairSemanticFinal

open ECDSAAdd Arithmetic Challenge
open MappedCompressed

/-! ## Generic local-label checker -/

def corrIn (p : Nat → Bool) : List Correction → Bool
  | [] => true
  | .Z t :: cs => p t && corrIn p cs
  | .CZ a b :: cs => p a && p b && corrIn p cs

def instrIn (p : Nat → Bool) : Instr → Bool
  | .X t => p t
  | .CX c t => p c && p t
  | .CCX a b t => p a && p b && p t
  | .measureX t c₀ c₁ => p t && corrIn p c₀ && corrIn p c₁

def allIn (p : Nat → Bool) : Program → Bool
  | [] => true
  | i :: P => instrIn p i && allIn p P

theorem corrIn_sound (p : Nat → Bool) (cs : List Correction) (h : corrIn p cs = true) :
    ∀ q ∈ correctionWires cs, p q = true := by
  induction cs with
  | nil => simp [correctionWires]
  | cons c cs ih =>
    cases c with
    | Z t =>
      simp only [corrIn, Bool.and_eq_true] at h
      intro q hq
      simp only [correctionWires, Finset.mem_union, Finset.mem_singleton] at hq
      rcases hq with rfl | hq
      · exact h.1
      · exact ih h.2 q hq
    | CZ a b =>
      simp only [corrIn, Bool.and_eq_true] at h
      intro q hq
      simp only [correctionWires, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton] at hq
      rcases hq with (rfl | rfl) | hq
      · exact h.1.1
      · exact h.1.2
      · exact ih h.2 q hq

theorem instrIn_sound (p : Nat → Bool) (i : Instr) (h : instrIn p i = true) :
    ∀ q ∈ i.wires, p q = true := by
  intro q hq
  cases i with
  | X t =>
    simp only [Instr.wires, Finset.mem_singleton] at hq
    subst hq
    exact h
  | CX c t =>
    simp only [instrIn, Bool.and_eq_true] at h
    simp only [Instr.wires, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact h.1
    · exact h.2
  | CCX a b t =>
    simp only [instrIn, Bool.and_eq_true] at h
    simp only [Instr.wires, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · exact h.1.1
    · exact h.1.2
    · exact h.2
  | measureX t c₀ c₁ =>
    simp only [instrIn, Bool.and_eq_true] at h
    simp only [Instr.wires, Finset.mem_union, Finset.mem_singleton] at hq
    rcases hq with (rfl | h0) | h1
    · exact h.1.1
    · exact corrIn_sound p c₀ h.1.2 q h0
    · exact corrIn_sound p c₁ h.2 q h1

theorem allIn_sound (p : Nat → Bool) (P : Program) (h : allIn p P = true) :
    ∀ q ∈ wires P, p q = true := by
  induction P with
  | nil => simp [wires]
  | cons i P ih =>
    simp only [allIn, Bool.and_eq_true] at h
    intro q hq
    simp only [wires, Finset.mem_union] at hq
    rcases hq with hq | hq
    · exact instrIn_sound p i h.1 q hq
    · exact ih h.2 q hq

/-- Packet-local labels `0..9`, or caller labels. -/
def localNat (q : Nat) : Bool := decide (q < 10) || callerNat q

theorem localNat_sound (q : Wire) (h : localNat q = true) : q < 10 ∨ q ∈ callerDomain := by
  simp only [localNat, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (callerNat_sound q h)

/-! ## Rebinding, retirement and the hosted wrapper -/

theorem rebindMany_caller (roles hosts : List Wire) (P : Program)
    (hr : ∀ r ∈ roles, r ∈ callerDomain) (hh : ∀ h ∈ hosts, h ∈ callerDomain)
    (hP : wires P ⊆ callerDomain) : wires (StairLoan.rebindMany roles hosts P) ⊆ callerDomain := by
  induction roles generalizing hosts with
  | nil => simpa [StairLoan.rebindMany] using hP
  | cons r rs ih =>
    cases hosts with
    | nil => simpa [StairLoan.rebindMany] using hP
    | cons h hs =>
      simp only [StairLoan.rebindMany]
      exact rename_caller _ (preserves_swap r h (hr r (by simp)) (hh h (by simp))) _
        (ih hs (fun x hx => hr x (by simp [hx])) (fun x hx => hh x (by simp [hx])))


theorem roles_caller : ∀ r ∈ StairSchedule.retiredRoles, r ∈ callerDomain := by
  have h : ∀ r ∈ StairSchedule.retiredRoles, callerNat r = true := by decide +kernel
  exact fun r hr => callerNat_sound r (h r hr)


/-! ## Inversion through the record field wrappers -/

theorem own_of_involution (f : Wire → Wire) (hinv : ∀ q, f (f q) = q)
    (hf : PreservesCaller f) (P : Program)
    (h : wires (renameProgram f P) ⊆ callerDomain) : wires P ⊆ callerDomain := by
  intro q hq
  have img : f q ∈ wires (renameProgram f P) := by
    rw [renameProgram_support]
    exact Finset.mem_image_of_mem _ hq
  have back := hf _ (h img)
  rwa [hinv] at back

theorem sig511_invol (q : Nat) : OB5.sig 511 (OB5.sig 511 q) = q := by
  by_cases hc : (1301 ≤ q ∧ q ≤ 1044+511) ∨ (2069 ≤ q+511 ∧ q ≤ 1812)
  · have e1 : OB5.sig 511 q = 3113 - q := by
      unfold OB5.sig
      exact if_pos hc
    have hc2 : (1301 ≤ 3113 - q ∧ 3113 - q ≤ 1044+511) ∨
        (2069 ≤ (3113 - q)+511 ∧ 3113 - q ≤ 1812) := by
      rcases hc with ⟨a, b⟩ | ⟨a, b⟩
      · right
        have x : 2069 ≤ (3113 - q) + 511 := by omega
        have y : 3113 - q ≤ 1812 := by omega
        exact ⟨x, y⟩
      · left
        have x : 1301 ≤ 3113 - q := by omega
        have y : 3113 - q ≤ 1044 + 511 := by omega
        exact ⟨x, y⟩
    have e2 : OB5.sig 511 (3113 - q) = 3113 - (3113 - q) := by
      unfold OB5.sig
      exact if_pos hc2
    rw [e1, e2]
    have le : q ≤ 3113 := by rcases hc with ⟨a, b⟩ | ⟨a, b⟩ <;> omega
    exact Nat.sub_sub_self le
  · have e1 : OB5.sig 511 q = q := by
      unfold OB5.sig
      exact if_neg hc
    rw [e1, e1]

theorem own_of_sig511 (P : Program)
    (h : wires (renameProgram (OB5.sig 511) P) ⊆ callerDomain) : wires P ⊆ callerDomain :=
  own_of_involution _ sig511_invol (preserves_sig 511 (by omega)) P h

theorem own_of_borrow (P : Program)
    (h : wires (renameProgram Prefix1590.borrow P) ⊆ callerDomain) : wires P ⊆ callerDomain := by
  apply own_of_renamed _ _ P h
  unfold Prefix1590.borrow
  exact preserves_swap_symm _ _ (base_mem_caller _ (by omega)) (base_mem_caller _ (by omega))

theorem own_of_hostSwap (P : Program)
    (h : wires (renameProgram HostOB5.hostSwap P) ⊆ callerDomain) : wires P ⊆ callerDomain :=
  own_of_involution _ HostOB5.hostSwap_invol preserves_hostSwap P h

theorem own_of_paritySwap (P : Program)
    (h : wires (renameProgram (Equiv.swap FrontierEntry1591Field.work FrontierEntry1591Field.host) P)
      ⊆ callerDomain) : wires P ⊆ callerDomain := by
  apply own_of_renamed _ _ P h
  unfold FrontierEntry1591Field.work FrontierEntry1591Field.host
  exact preserves_swap_symm _ _ (base_mem_caller _ (by omega)) (base_mem_caller _ (by omega))

/-- Own support of the record division field. -/
theorem recordEntryField_own : wires Rolling1588.entryField ⊆ callerDomain := by
  have h := Rolling1588.entryFieldHosted_support.trans logical_sub_caller
  unfold Rolling1588.entryFieldHosted ParityField1591.program ParityHostTransport5.program
    FrontierEntry1591Field.hosted at h
  have h1 := own_of_paritySwap _ (((sub_right _ _).trans (sub_left _ _)).trans h)
  have h2 := own_of_hostSwap _ ((sub_left _ _).trans ((sub_right _ _).trans h1))
  exact h2

theorem recordExitField_own : wires Rolling1588.exitField ⊆ callerDomain := by
  have h := Rolling1588.exitFieldHosted_support.trans logical_sub_caller
  unfold Rolling1588.exitFieldHosted ParityField1591.program ParityHostTransport5.program
    FrontierEntry1591Field.hosted at h
  have h1 := own_of_paritySwap _ (((sub_right _ _).trans (sub_left _ _)).trans h)
  have h2 := own_of_hostSwap _ ((sub_left _ _).trans ((sub_right _ _).trans h1))
  exact h2

theorem recordEntryTail_own : wires Rolling1588.entryTail ⊆ callerDomain := by
  have h := recordEntryField_own
  unfold Rolling1588.entryField at h
  exact own_of_borrow _ (((sub_right _ _).trans (sub_left _ _)).trans h)

theorem recordExitHead_own : wires Rolling1588.exitHead ⊆ callerDomain := by
  have h := recordExitField_own
  unfold Rolling1588.exitField at h
  exact own_of_borrow _ ((((sub_right _ _).trans (sub_left _ _)).trans (sub_left _ _)).trans h)

theorem recordFirstPacket_own (divide : Bool) :
    wires (Rolling1588.placedFirstPacket divide) ⊆ callerDomain := by
  cases divide
  · have h := recordExitField_own
    unfold Rolling1588.exitField at h
    exact (sub_right _ _).trans h
  · have h := recordEntryField_own
    unfold Rolling1588.entryField at h
    exact (((sub_left _ _).trans (sub_left _ _)).trans (sub_left _ _)).trans h

theorem copyN_own : wires HalfFieldOB5.copyN ⊆ callerDomain := by
  have h := recordEntryTail_own
  unfold Rolling1588.entryTail at h
  exact ((sub_right _ _).trans (sub_left _ _)).trans h

theorem canon760_own : wires R2SqEp760.canon760 ⊆ callerDomain := by
  have h := recordEntryTail_own
  unfold Rolling1588.entryTail at h
  exact (sub_right _ _).trans h

theorem center760_own : wires R2SqEp760.center760 ⊆ callerDomain := by
  have h := recordExitHead_own
  unfold Rolling1588.exitHead at h
  exact ((sub_left _ _).trans (sub_left _ _)).trans h

theorem endPacket760_own (divide : Bool) : wires (R2SqEp760.endPacket760 divide) ⊆ callerDomain := by
  cases divide
  · have h := recordExitHead_own
    unfold Rolling1588.exitHead at h
    exact (sub_left _ _).trans (own_of_sig511 _ ((sub_right _ _).trans h))
  · have h := recordEntryTail_own
    unfold Rolling1588.entryTail at h
    exact (sub_right _ _).trans (own_of_sig511 _ (((sub_left _ _).trans (sub_left _ _)).trans h))

/-! ## Loaned packet groups -/

theorem preserves_label (j : Nat) (hj : j ≤ 101) (q : Wire) (hq : q < 10 ∨ q ∈ callerDomain) :
    MeasuredCodec5.label (History5.historyMap base (5 * j)) q ∈ callerDomain := by
  unfold MeasuredCodec5.label
  split
  · rename_i h
    unfold History5.historyMap
    exact base_mem_caller _ (Or.inl (lt_of_lt_of_le
      (History5.historyId_bound (5 * j) (by omega) ⟨q, h⟩) (by norm_num)))
  · rename_i h
    rcases hq with h' | h'
    · exact absurd h' h
    · exact h'

theorem onPacket_caller (j : Nat) (hj : j ≤ 101) (P : Program)
    (hP : allIn localNat P = true) : wires (Rolling1588.onPacket j P) ⊆ callerDomain := by
  unfold Rolling1588.onPacket
  rw [renameProgram_support]
  intro q hq
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hq
  exact preserves_label j hj r (localNat_sound r (allIn_sound localNat P hP r hr))

theorem selW_caller (source flag : Wire) (body : Program) (hs : source ∈ callerDomain)
    (hf : flag ∈ callerDomain) (hb : wires body ⊆ callerDomain) :
    wires (SW.selW source flag body) ⊆ callerDomain := by
  have ns := callerNat_complete _ hs
  have nf := callerNat_complete _ hf
  have a : wires [Instr.CX source flag] ⊆ callerDomain :=
    allCaller_sound _ (by simp [allCaller, instrCaller, ns, nf])
  have b : wires [Instr.measureX flag [] [.Z source]] ⊆ callerDomain :=
    allCaller_sound _ (by simp [allCaller, instrCaller, corrCaller, ns, nf])
  unfold SW.selW
  exact wires_sub_of_parts _ _ (wires_sub_of_parts _ _ a hb) b

theorem loanWindow_caller (g flag c : Wire) (P : Program) (hg : g ∈ callerDomain)
    (hf : flag ∈ callerDomain) (hc : c ∈ callerDomain) (hP : wires P ⊆ callerDomain) :
    wires (ControlLoan1589.loanWindow g flag c P) ⊆ callerDomain := by
  have ng := callerNat_complete _ hg
  have nf := callerNat_complete _ hf
  have a : wires [Instr.CX g flag, Instr.CX flag g] ⊆ callerDomain :=
    allCaller_sound _ (by simp [allCaller, instrCaller, ng, nf])
  have b : wires [Instr.CX flag g, Instr.measureX flag [] [.Z g]] ⊆ callerDomain :=
    allCaller_sound _ (by simp [allCaller, instrCaller, corrCaller, ng, nf])
  unfold ControlLoan1589.loanWindow
  exact wires_sub_of_parts _ _
    (wires_sub_of_parts _ _ a (rename_caller _ (preserves_swap c g hc hg) _ hP)) b

theorem g_caller (j k : Nat) (h : 5 * j + k < 2314) : Rolling1588.g j k ∈ callerDomain :=
  base_mem_caller _ (Or.inl h)

theorem s_caller (j k : Nat) (h : 1028 + 5 * j + k < 2314) : Rolling1588.s j k ∈ callerDomain :=
  base_mem_caller _ (Or.inl h)

theorem carry_caller (j : Nat) (h : 516 + 2 * j < 2314) :
    Rolling1588.packetCarry j ∈ callerDomain :=
  base_mem_caller _ (Or.inl h)

/-- The record half on the 760 endpoint has caller support. -/
theorem endpointHalf_caller (divide : Bool) :
    wires (Q6EndpointCell.half divide base (base 2409)) ⊆ callerDomain := by
  apply Q6EndpointCell.half_support
  intro q hq
  simp only [List.mem_toFinset, List.mem_cons, List.mem_map] at hq
  rcases hq with rfl | ⟨i, hi, rfl⟩
  · exact base_mem_caller 2409 (by omega)
  · exact base_mem_caller i (Or.inl (Q6EndpointCell.ids_bound i hi))

/-- Field 5 (current 68-role plan) gives the loaned half caller support. -/
theorem half760Loan_caller (d : Nat) (hd : d ≤ 68) (divide : Bool) :
    wires (StairLoan.half760Loan d divide) ⊆ callerDomain := by
  intro q hq
  have h := StairHalfSupportField.half_support divide d hd hq
  exact endpointHalf_caller divide (Finset.mem_sdiff.mp h).1

theorem halfWindow_caller (divide : Bool) (d j active hole : Nat)
    (hHalf : wires (StairLoan.half760Loan d divide) ⊆ callerDomain)
    (hj : j ≤ 101) (ha : active < 5) (hh : hole < 5) :
    wires (StairGroups.halfWindow divide d j active hole) ⊆ callerDomain := by
  unfold StairGroups.halfWindow StairLoanAdapter.concreteHalf760Loan
  exact loanWindow_caller _ _ _ _ (g_caller j active (by omega))
    (base_mem_caller 2409 (by omega)) (carry_caller j (by omega))
    (rename_caller _ (preserves_swap _ _ (base_mem_caller 719 (by omega))
      (s_caller j hole (by omega))) _ hHalf)

theorem swapBody_caller : wires FrontierSW1591.swapBody ⊆ callerDomain :=
  allCaller_sound _ (by decide +kernel)

theorem cell_caller (divide : Bool) (d j active hole : Nat)
    (hHalf : wires (StairLoan.half760Loan d divide) ⊆ callerDomain)
    (hj : j ≤ 101) (ha : active < 5) (hh : hole < 5) :
    wires (StairGroups.cell divide d j active hole) ⊆ callerDomain := by
  have hw := halfWindow_caller divide d j active hole hHalf hj ha hh
  have hs := selW_caller _ _ _ (s_caller j active (by omega)) (base_mem_caller 2409 (by omega))
    swapBody_caller
  unfold StairGroups.cell
  cases divide
  · simp only [Bool.false_eq_true, if_false]
    exact wires_sub_of_parts _ _ hs hw
  · simp only [if_true]
    exact wires_sub_of_parts _ _ hw hs

theorem codecPieces_local :
    allIn localNat (Rolling1588.dp ++ ParityCodec5New.untwist) = true ∧
      allIn localNat (ParityCodec5New.twist ++ Rolling1588.ep) = true ∧
      allIn localNat Rolling1588.bridge7 = true ∧
      allIn localNat Rolling1588.bridge7inv = true ∧
      allIn localNat Rolling1588.bridge5 = true := by
  decide +kernel

theorem basePacket_caller (divide : Bool) (d j : Nat)
    (hHalf : wires (StairLoan.half760Loan d divide) ⊆ callerDomain) (hj : j ≤ 101) :
    wires (StairGroups.basePacket divide d j) ⊆ callerDomain := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := codecPieces_local
  have o1 := onPacket_caller j hj _ c1
  have o2 := onPacket_caller j hj _ c2
  have o3 := onPacket_caller j hj _ c3
  have o4 := onPacket_caller j hj _ c4
  have o5 := onPacket_caller j hj _ c5
  have cl (a : Nat) (ha : a < 5) := cell_caller divide d j a 2 hHalf hj ha (by omega)
  unfold StairGroups.basePacket
  apply wires_sub_of_parts _ _ (wires_sub_of_parts _ _ o1 _) o2
  cases divide
  · simp only [Bool.false_eq_true, if_false]
    exact wires_sub_of_parts _ _ (wires_sub_of_parts _ _ (wires_sub_of_parts _ _
      (wires_sub_of_parts _ _ (wires_sub_of_parts _ _ (wires_sub_of_parts _ _
        (cl 4 (by omega)) o5) (cl 3 (by omega))) (cl 4 (by omega))) o4)
      (cl 4 (by omega))) (cl 3 (by omega))
  · simp only [if_true]
    exact wires_sub_of_parts _ _ (wires_sub_of_parts _ _ (wires_sub_of_parts _ _
      (wires_sub_of_parts _ _ (wires_sub_of_parts _ _ (wires_sub_of_parts _ _
        (cl 3 (by omega)) (cl 4 (by omega))) o3) (cl 4 (by omega))) (cl 3 (by omega)))
      o5) (cl 4 (by omega))

theorem pi_fix (j : Nat) (hj : j ≤ 101) (i : Nat) (hi : 2314 ≤ i) : Placement5.pi j i = i := by
  unfold Placement5.pi
  simp only [Equiv.trans_apply]
  have w1 : i ≠ Placement5.W (2 * j) := by unfold Placement5.W; omega
  have w2 : i ≠ Placement5.W (2 * j + 1) := by unfold Placement5.W; omega
  have h1 : i ≠ Placement5.H (2 * j) := by unfold Placement5.H; omega
  have h2 : i ≠ Placement5.H (2 * j + 1) := by unfold Placement5.H; omega
  have h3 : i ≠ Placement5.H 202 := by unfold Placement5.H; omega
  have h4 : i ≠ Placement5.H 203 := by unfold Placement5.H; omega
  rw [Equiv.swap_apply_of_ne_of_ne w1 h1, Equiv.swap_apply_of_ne_of_ne w2 h2,
    Equiv.swap_apply_of_ne_of_ne h1 h3, Equiv.swap_apply_of_ne_of_ne h2 h4]
  apply Placement5.pi0_outside
  unfold Placement5.zeroRegion Placement5.workRegion Placement5.holeRegion
  omega

theorem pi_lt (j : Nat) (hj : j ≤ 101) (i : Nat) (hi : i < 2314) : Placement5.pi j i < 2314 := by
  by_contra hc
  have big : 2314 ≤ Placement5.pi j i := by omega
  have fix := pi_fix j hj _ big
  have same : Placement5.pi j i = Placement5.pi j (Placement5.pi j i) := fix.symm
  have eq := (Placement5.pi j).injective same
  omega

theorem preserves_shifted_pi (j : Nat) (hj : j ≤ 101) :
    PreservesCaller (shifted (Placement5.pi j)) := by
  intro q hq
  obtain ⟨i, hi, rfl⟩ := caller_index q hq
  rw [shifted_base]
  rcases hi with h | h | h | h | h
  · exact base_mem_caller _ (Or.inl (pi_lt j hj i h))
  · subst h
    rw [pi_fix j hj 2400 (by norm_num)]
    exact base_mem_caller 2400 (by decide)
  · subst h
    rw [pi_fix j hj 2409 (by norm_num)]
    exact base_mem_caller 2409 (by decide)
  · subst h
    rw [pi_fix j hj 2410 (by norm_num)]
    exact base_mem_caller 2410 (by decide)
  · subst h
    rw [pi_fix j hj 2411 (by norm_num)]
    exact base_mem_caller 2411 (by decide)

theorem packet_caller (divide : Bool) (d j : Nat)
    (hHalf : wires (StairLoan.half760Loan d divide) ⊆ callerDomain) (hj : j ≤ 101) :
    wires (StairGroups.packet divide d j) ⊆ callerDomain := by
  unfold StairGroups.packet
  exact rename_caller _ (preserves_shifted_pi j hj) _ (basePacket_caller divide d j hHalf hj)

theorem packetSequence_caller (forward : Bool) (p : Nat → Program) (n : Nat) :
    ∀ j, (∀ k, j ≤ k → k < j + n → wires (p k) ⊆ callerDomain) →
      wires (PacketSequence.program forward p j n) ⊆ callerDomain := by
  induction n with
  | zero =>
    intro j _
    simp [PacketSequence.program, wires]
  | succ n ih =>
    intro j h
    have here := h j le_rfl (by omega)
    have rest := ih (j + 1) (fun k h1 h2 => h k (by omega) (by omega))
    cases forward
    · simp only [PacketSequence.program, Bool.false_eq_true, if_false]
      exact wires_sub_of_parts _ _ rest here
    · simp only [PacketSequence.program, if_true]
      exact wires_sub_of_parts _ _ here rest

/-- Loaned packet groups, from the loaned half's caller support. -/
theorem groups_caller (divide : Bool) (d first count : Nat)
    (hHalf : wires (StairLoan.half760Loan d divide) ⊆ callerDomain)
    (hfc : first + count ≤ 102) :
    wires (StairGroups.groups divide d first count) ⊆ callerDomain := by
  unfold StairGroups.groups
  exact packetSequence_caller divide _ count first
    (fun k h1 h2 => packet_caller divide d k hHalf (by omega))

theorem placedGroups_caller (divide : Bool) (d first count : Nat)
    (hHalf : wires (StairLoan.half760Loan d divide) ⊆ callerDomain)
    (hfc : first + count ≤ 102) :
    wires (StairSchedule.placedGroups StairConcrete.bestLoans divide d first count) ⊆
      callerDomain := by
  unfold StairSchedule.placedGroups
  exact rename_caller _ (preserves_sig 511 (by omega)) _
    (groups_caller divide d first count hHalf hfc)



/-! ## Hosted boundary and first-packet pieces (record inner programs) -/






end ECDSAAdd.Entrant.StairSemanticFinal

end
end Merge_StairCallerHosted_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairCallerEndpointCheck_at_StairSideA` -/
section Merge_StairCallerEndpointCheck_at_StairSideA

/-!
# Caller-domain support of the two loaned boundary endpoints (LT11)

Kernel checks (`allCaller`, `decide +kernel`, as LT1/LT8 check these programs'
counts and avoidance) of the CANON v3 division endpoint
`CompareDecoder.BoundaryLoan.endPacket760DivLoan` (`bestLoans.divEndpoint`) and
of the multiplication endpoint in the `bestLoans.endPacket false 68` slot, which
since Entrant_1806 is LT19's 44-site loan `StairEndpointLoan44.endPacket760Loan44
false` (LT6 adaptation of LT11's 68-loan check).
-/

section

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ECDSAAdd.Entrant.StairSemanticFinal

open ECDSAAdd Arithmetic Challenge
open MappedCompressed

/-! ## LT44: completeness of the checker (so a structural support proof yields the check) -/

private theorem corrCaller_complete (cs : List Correction)
    (h : correctionWires cs ⊆ callerDomain) : corrCaller cs = true := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    cases c with
    | Z t =>
      simp only [corrCaller, Bool.and_eq_true]
      refine ⟨callerNat_complete t (h ?_), ih (fun q hq => h ?_)⟩
      · simp [correctionWires]
      · simp [correctionWires, hq]
    | CZ a b =>
      simp only [corrCaller, Bool.and_eq_true]
      refine ⟨⟨callerNat_complete a (h ?_), callerNat_complete b (h ?_)⟩,
        ih (fun q hq => h ?_)⟩
      · simp [correctionWires]
      · simp [correctionWires]
      · simp [correctionWires, hq]

private theorem instrCaller_complete (i : Instr) (h : i.wires ⊆ callerDomain) :
    instrCaller i = true := by
  cases i with
  | X t => exact callerNat_complete t (h (by simp [Instr.wires]))
  | CX c t =>
    simp only [instrCaller, Bool.and_eq_true]
    exact ⟨callerNat_complete c (h (by simp [Instr.wires])),
      callerNat_complete t (h (by simp [Instr.wires]))⟩
  | CCX a b t =>
    simp only [instrCaller, Bool.and_eq_true]
    exact ⟨⟨callerNat_complete a (h (by simp [Instr.wires])),
      callerNat_complete b (h (by simp [Instr.wires]))⟩,
      callerNat_complete t (h (by simp [Instr.wires]))⟩
  | measureX t c₀ c₁ =>
    simp only [instrCaller, Bool.and_eq_true]
    exact ⟨⟨callerNat_complete t (h (by simp [Instr.wires])),
      corrCaller_complete c₀ (fun q hq => h (by simp [Instr.wires, hq]))⟩,
      corrCaller_complete c₁ (fun q hq => h (by simp [Instr.wires, hq]))⟩

/-- Completeness: a program supported in the caller domain passes the check. -/
theorem allCaller_complete (P : Program) (h : wires P ⊆ callerDomain) : allCaller P = true := by
  induction P with
  | nil => rfl
  | cons i p ih =>
    simp only [allCaller, Bool.and_eq_true]
    exact ⟨instrCaller_complete i (fun q hq => h (by simp [wires, hq])),
      ih (fun q hq => h (by simp [wires, hq]))⟩

/-- LT45 (replay budget): no kernel evaluation of the division endpoint (30 s → < 1 s).  The
loaned division endpoint only touches wires of the record endpoint
(`Inclusion.endPacket760DivLoan_sub`, structural), which is caller-supported
(`endPacket760_own`); `allCaller` is complete. -/
theorem divLoanEndpoint_check :
    allCaller CompareDecoder.BoundaryLoan.endPacket760DivLoan = true :=
  allCaller_complete _
    (CompareDecoder.BoundaryLoan.Inclusion.endPacket760DivLoan_sub.trans (endPacket760_own true))

/-- LT44 (replay budget): no kernel evaluation of the endpoint (87 s → < 1 s).  The 44-site
endpoint only touches wires of the record endpoint (`endPacket760Loan44_support`), which is
caller-supported (`endPacket760_own`); `allCaller` is complete. -/
theorem multLoanEndpoint_check :
    allCaller (StairEndpointLoan44.endPacket760Loan44 false) = true :=
  allCaller_complete _
    (StairEndpointLoan44.endPacket760Loan44_support.trans (endPacket760_own false))

/-- The v3 division endpoint (`bestLoans.divEndpoint`). -/
theorem divEndpointV3_own : wires StairConcrete.bestLoans.divEndpoint ⊆ callerDomain :=
  allCaller_sound _ divLoanEndpoint_check

/-- The `bestLoans` multiplication endpoint at deficit 68. -/
theorem multEndpointV3_own :
    wires (StairConcrete.bestLoans.endPacket false 68) ⊆ callerDomain := by
  have e : StairConcrete.endPacket false 68 = StairEndpointLoan44.endPacket760Loan44 false := by
    unfold StairConcrete.endPacket
    rw [if_neg (show ¬(false = true) by decide), if_pos (show (68 : Nat) = 68 from rfl)]
  show wires (StairConcrete.endPacket false 68) ⊆ callerDomain
  rw [e]
  exact allCaller_sound _ multLoanEndpoint_check

end ECDSAAdd.Entrant.StairSemanticFinal

end
end Merge_StairCallerEndpointCheck_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairCallerSchedule_at_StairSideA` -/
section Merge_StairCallerSchedule_at_StairSideA

/-!
# Caller-domain support of the schedule constructors (LT11)

Constructor-level lemmas for the hosted kernels, stated for an arbitrary
primitive provider `p` and loan provider: the checkpoint segments
(`StairSchedule.forwardSegment` / `reverseSegment`, identical in the current
CANON and the k = 44 re-plan), the placed endpoint, and the v3 group hosting
`rebindMany (exclusive roles) hosts (placedGroups …)`.

`own_of_fieldPlace` converts LT13's kernel-level facts
(`fieldPlace q ∈ callerList`, `StairPhysicalPrimitives.physicalPrimitives_caller`)
into own-label support: `fieldPlace` is a composite of involutive
caller-preserving swaps.
-/

section

set_option autoImplicit false
set_option maxRecDepth 30000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.StairSemanticFinal

open ECDSAAdd Arithmetic Challenge
open MappedCompressed

/-! ## The field-tail placement and its inverse -/





/-! ## Checkpoint segments -/



/-! ## Endpoints and v3 group hosting -/

theorem placedEndPacket_caller (loans : StairSchedule.StairLoans) (divide : Bool) (d : Nat)
    (h : wires (loans.endPacket divide d) ⊆ callerDomain) :
    wires (StairSchedule.placedEndPacket loans divide d) ⊆ callerDomain := by
  unfold StairSchedule.placedEndPacket
  exact rename_caller _ (preserves_sig 511 (by omega)) _ h


/-- v3 group hosting `rebindMany roles hosts (placedGroups bestLoans …)`. -/
theorem reboundGroups_caller (roles hosts : List Wire) (divide : Bool) (d first count : Nat)
    (hr : ∀ r ∈ roles, r ∈ callerDomain) (hh : ∀ h ∈ hosts, h ∈ callerDomain)
    (hHalf : wires (StairLoan.half760Loan d divide) ⊆ callerDomain)
    (hfc : first + count ≤ 102) :
    wires (StairLoan.rebindMany roles hosts
      (StairSchedule.placedGroups StairConcrete.bestLoans divide d first count)) ⊆ callerDomain :=
  rebindMany_caller roles hosts _ hr hh (placedGroups_caller divide d first count hHalf hfc)

/-- Any sublist of the 68 retired roles (in particular the 44 exclusive roles
of the re-plan, `retiredRoles.drop 24`, and every `drop d` of them). -/
theorem roles_drop_caller (k : Nat) : ∀ r ∈ StairSchedule.retiredRoles.drop k, r ∈ callerDomain :=
  fun r hr => roles_caller r (List.mem_of_mem_drop hr)

end ECDSAAdd.Entrant.StairSemanticFinal

end
end Merge_StairCallerSchedule_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairCallerV3Inputs_at_StairSideA` -/
section Merge_StairCallerV3Inputs_at_StairSideA

/-!
# Inputs of the k = 44 re-plan for the caller-support assembly (LT11)

Own-label caller support of the re-planned primitives and hosts, from LT13's
placement facts:
* `primitive_own` — every wire of every placed primitive of a re-planned row
  (`StairPhysicalPrimitives.PrimitiveWire`) is a caller label
  (from `physicalPrimitives_caller`, kernel labels, via `own_of_fieldPlace`);
* `hosts_caller` — LT13's group hosts `StairPhysicalLayout.hosts B`;
* the phase-context first-row pieces (`phaseBMove`, `phaseBReturn`, the
  `phaseRelabel` relabelled codec; LT13's `phasePackTail` / `phaseUnpackHead`)
  from `StairPhysicalPhase.phaseKernel_caller`.
-/

section

set_option autoImplicit false
set_option maxRecDepth 30000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.StairSemanticFinal

open ECDSAAdd Arithmetic Challenge
open MappedCompressed



/-! ## Re-planned primitives -/









/-! ## Re-planned hosts -/

theorem hosts_caller : ∀ B ∈ StairPhysicalLayout.budgets, ∀ h ∈ StairPhysicalLayout.hosts B,
    h ∈ callerDomain := by
  have k : ∀ B ∈ StairPhysicalLayout.budgets, ∀ h ∈ StairPhysicalLayout.hosts B,
      callerNat h = true := by
    decide +kernel
  intro B hB h hh
  exact callerNat_sound h (k B hB h hh)

/-! ## Phase-context first row -/

theorem caller_of_phaseHost (q : Wire) (h : Rolling1588Lifetime.phaseHost q ∈ callerDomain) :
    q ∈ callerDomain := by
  have back := preserves_phaseHost_symm _ h
  simpa only [Equiv.symm_apply_apply] using back

theorem phaseRelabel_own (P : Program)
    (hP : ∀ r ∈ wires P, r ∈ StairPhysicalLayout.letterSite 424 :: StairPhysicalLayout.rowSites 87) :
    wires (renameProgram StairPhysicalLayout.phaseRelabel P) ⊆ callerDomain := by
  rw [renameProgram_support]
  intro q hq
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hq
  exact caller_of_phaseHost _
    ((callerList_iff _).mp (StairPhysicalPhase.phaseKernel_caller.1 r (hP r hr)))

theorem phaseBMove_own : wires StairPhysicalLayout.phaseBMove ⊆ callerDomain :=
  allCaller_sound _ (by decide +kernel)

theorem phaseBReturn_own : wires StairPhysicalPhase.phaseBReturn ⊆ callerDomain :=
  allCaller_sound _ (by decide +kernel)

theorem phasePack_relabel_own :
    wires (renameProgram StairPhysicalLayout.phaseRelabel StairPhysicalPhase.phasePack) ⊆
      callerDomain :=
  phaseRelabel_own _ StairPhysicalPhase.pack87_inside

theorem phaseUnpack_relabel_own :
    wires (renameProgram StairPhysicalLayout.phaseRelabel StairPhysicalPhase.phaseUnpack) ⊆
      callerDomain :=
  phaseRelabel_own _ StairPhysicalPhase.unpack87_inside



end ECDSAAdd.Entrant.StairSemanticFinal

end
end Merge_StairCallerV3Inputs_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairCallerV3Checks_at_StairSideA` -/
section Merge_StairCallerV3Checks_at_StairSideA

/-!
# Direct caller-domain checks of the CANON v3 pieces (LT11)

`decide +kernel` checks (`allCaller`) of the v3 pieces not covered by the
structural lemmas: LT14's full-rail orientation `StairV3Primitives.orient` at
the five field checkpoints and (phase-relabelled) at 425, and LT8's loaned
converters `StairBoundaryLoan.canon760Loan` / `center760Loan`.
-/

section

set_option autoImplicit false
set_option maxRecDepth 30000

namespace ECDSAAdd.Entrant.StairSemanticFinal

open ECDSAAdd Arithmetic Challenge
open MappedCompressed

set_option maxHeartbeats 4000000 in
theorem orientV3_checks :
    ∀ f ∈ [450, 465, 480, 490, 500], allCaller (StairV3Primitives.orient f) = true := by
  decide +kernel

theorem orientV3_own (f : Nat) (hf : f ∈ [450, 465, 480, 490, 500]) :
    wires (StairV3Primitives.orient f) ⊆ callerDomain :=
  allCaller_sound _ (orientV3_checks f hf)

set_option maxHeartbeats 4000000 in
theorem orientV3_425_relabel_own :
    wires (renameProgram StairPhysicalLayout.phaseRelabel (StairV3Primitives.orient 425)) ⊆
      callerDomain :=
  allCaller_sound _ (by decide +kernel)

/-- LT44 (replay budget): the 44 borrowed converter hosts are caller wires (one small kernel
evaluation; the loaned programs themselves are no longer evaluated: 24 s + 18 s). -/
theorem converterHosts_caller :
    StairBoundaryLoan.converterHosts.all callerNat = true := by
  decide +kernel

private theorem own_of_envelope {P Q : Program}
    (env : wires P ⊆ wires Q ∪ StairBoundaryLoan.converterHosts.toFinset)
    (hQ : wires Q ⊆ callerDomain) : wires P ⊆ callerDomain := by
  intro q hq
  rcases Finset.mem_union.mp (env hq) with h | h
  · exact hQ h
  · exact callerNat_sound q
      (List.all_eq_true.mp converterHosts_caller q (List.mem_toFinset.mp h))

theorem canon760Loan_own : wires StairBoundaryLoan.canon760Loan ⊆ callerDomain :=
  own_of_envelope StairBoundaryLoan.canon760Loan_envelope canon760_own

theorem center760Loan_own : wires StairBoundaryLoan.center760Loan ⊆ callerDomain :=
  own_of_envelope StairBoundaryLoan.center760Loan_envelope center760_own

end ECDSAAdd.Entrant.StairSemanticFinal

end
end Merge_StairCallerV3Checks_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairField13V3Fresh_at_StairSideA` -/
section Merge_StairField13V3Fresh_at_StairSideA

/-!
# Field 13 on v3: static freshness of the hosts (LT25)

v3 hosts are s-history letters `sLetter t = OB5.sig 511 (base (1028 + t))` of
future payload ticks (`StairPhysicalLayout.hosts B`, ticks `t ≡ 0, 1, 3 mod 5`,
`t ≥ startFor B`).  A placed loaned packet group over packets `[j, j+n)` touches
no history letter of any other packet, and the placed first packet touches no
history letter of packets `1..101`.  This discharges the `hostsFresh` part of
every hosted slot (`StairField13V3.SlotParts`).  Ported from LT9's 1337
`windowHosts_fresh` (letters `g`) to history letters; field-5 support only, no
run equality.
-/

section

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.StairField13V3Fresh

open ECDSAAdd Arithmetic Challenge
open MappedCompressed Secp256k1 BalancedField

attribute [local irreducible] run wires

/-! ## LT9's read-region bounds (verbatim) -/

theorem fieldIds_read' (j : Nat) :
    (base 2409 :: Q6EndpointCell.ids.map base).toFinset ⊆
      FrontierReplay1591.readSites (5 * j) :=
  fun _ used => Finset.mem_union_left _ (Finset.mem_union_left _ used)

theorem id_read' (j i : Nat) (used : i ∈ Q6EndpointCell.ids) :
    base i ∈ FrontierReplay1591.readSites (5 * j) :=
  fieldIds_read' j (List.mem_toFinset.mpr
    (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i, used, rfl⟩)))

theorem flag_read' (j : Nat) :
    base 2409 ∈ FrontierReplay1591.readSites (5 * j) :=
  fieldIds_read' j (by simp)

theorem history_read' (j active : Nat) (ha : active < 5) :
    Rolling1588.g j active ∈ FrontierReplay1591.readSites (5 * j) ∧
      Rolling1588.s j active ∈ FrontierReplay1591.readSites (5 * j) := by
  have controls := Replay5.history_controls (5 * j) active ha
  rw [← NewHistory5.encode_support_eq] at controls
  exact ⟨Finset.mem_union_right _ controls.1,
    Finset.mem_union_right _ controls.2⟩

theorem selected_read_support' (source flag : Wire) (P : Program)
    (W : Finset Wire) (sourceIn : source ∈ W) (flagIn : flag ∈ W)
    (body : wires P ⊆ W) :
    wires (SW.selW source flag P) ⊆ W := by
  simpa [SW.selW, wires_append, wires, Instr.wires, correctionWires,
    Finset.union_subset_iff, Finset.insert_subset_iff, sourceIn, flagIn] using body

theorem rename_swap_support' (P : Program) (a b : Wire)
    (W : Finset Wire) (old : wires P ⊆ W) (ha : a ∈ W) (hb : b ∈ W) :
    wires (renameProgram (Equiv.swap a b) P) ⊆ W := by
  rw [renameProgram_support]
  intro q used
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp used
  by_cases sameA : i = a
  · subst i
    simpa only [Equiv.swap_apply_left] using hb
  · by_cases sameB : i = b
    · subst i
      simpa only [Equiv.swap_apply_right] using ha
    · simpa only [Equiv.swap_apply_of_ne_of_ne sameA sameB] using old hi

/-- LT10's `halfWindow_read_support` with the field-5 support theorem in
place of the full half-replay hypothesis. -/
theorem halfWindow_read_support' (divide : Bool) (d j active hole : Nat)
    (hd : d ≤ 68) (hj : j < 102) (ha : active < 5) (hh : hole < 5) :
    wires (StairGroups.halfWindow divide d j active hole) ⊆
      FrontierReplay1591.readSites (5 * j) := by
  let W := FrontierReplay1591.readSites (5 * j)
  let P := StairLoan.half760Loan d divide
  let rebound := renameProgram (Equiv.swap (base 719) (Rolling1588.s j hole)) P
  have raw : wires P ⊆ W := by
    intro q used
    have old := (Finset.mem_sdiff.mp
      (StairLoanSupport.wholeHalfSupport divide d hd used)).1
    exact Q6EndpointCell.half_support divide base (base 2409) W
      (fieldIds_read' j) old
  have carry719 : base 719 ∈ W := id_read' j 719 (by
    simp only [Q6EndpointCell.ids, List.mem_append, List.mem_cons,
      List.not_mem_nil, List.mem_range'_1, or_false]
    omega)
  have carry : Rolling1588.packetCarry j ∈ W := id_read' j (516 + 2 * j) (by
    simp only [Q6EndpointCell.ids, List.mem_append, List.mem_cons,
      List.not_mem_nil, List.mem_range'_1, or_false]
    omega)
  have source := (history_read' j active ha).1
  have rebind : wires rebound ⊆ W := rename_swap_support' P
    (base 719) (Rolling1588.s j hole) W raw carry719
    (history_read' j hole hh).2
  have loanBody :
      (wires rebound).image
        (Equiv.swap (Rolling1588.packetCarry j) (Rolling1588.g j active)) ⊆ W := by
    rw [← renameProgram_support]
    exact rename_swap_support' rebound (Rolling1588.packetCarry j)
      (Rolling1588.g j active) W rebind carry source
  intro q used
  rcases Finset.mem_union.mp
      (ControlLoan1589.loanWindow_support (Rolling1588.g j active)
        (base 2409) (Rolling1588.packetCarry j) rebound used) with edge | body
  · simp only [Finset.mem_insert, Finset.mem_singleton] at edge
    rcases edge with rfl | rfl
    · exact source
    · exact flag_read' j
  · exact loanBody body

theorem cell_read_support' (divide : Bool) (d j active hole : Nat)
    (hd : d ≤ 68) (hj : j < 102) (ha : active < 5) (hh : hole < 5) :
    wires (StairGroups.cell divide d j active hole) ⊆
      FrontierReplay1591.readSites (5 * j) := by
  let W := FrontierReplay1591.readSites (5 * j)
  have swap : wires FrontierSW1591.swapBody ⊆ W := by
    have old : wires FrontierSW1591.swapBody ⊆
        wires (Q6EndpointCell.body true base (base 2409) (base 2409)) := by
      simp only [FrontierSW1591.swapBody, Q6EndpointCell.body, if_true,
        wires_append, Q6EndpointCell.ports_r, Q6EndpointCell.ports_y]
      exact Finset.subset_union_right
    exact old.trans (Q6EndpointCell.body_support true base (base 2409)
      (base 2409) W (fieldIds_read' j) (flag_read' j))
  have selected := selected_read_support' (Rolling1588.s j active) (base 2409)
    FrontierSW1591.swapBody W (history_read' j active ha).2 (flag_read' j) swap
  have loan := halfWindow_read_support' divide d j active hole hd hj ha hh
  cases divide <;>
    simp only [StairGroups.cell, Bool.false_eq_true, if_false, if_true,
      wires_append, Finset.union_subset_iff] at loan ⊢
  · exact ⟨selected, loan⟩
  · exact ⟨loan, selected⟩

/-- Read-region bound for the loaned base packet at every deficit (LT10's
statement, field-5 support only). -/
theorem loanedBasePacket_read_support (divide : Bool) (d j : Nat)
    (hd : d ≤ 68) (hj : j < 102) :
    wires (StairGroups.basePacket divide d j) ⊆
      NewHistory5.groupReadSites base (base 2400) (base 2409) (base 2410)
        (5 * j) ∪ {base 2312} := by
  let W := FrontierReplay1591.readSites (5 * j)
  have join {P Q : Program} (left : wires P ⊆ W) (right : wires Q ⊆ W) :
      wires (P ++ Q) ⊆ W := by
    rw [wires_append, Finset.union_subset_iff]
    exact ⟨left, right⟩
  have opening := Rolling1588.onPacket_read_support j Rolling1588.stageOpen
    Rolling1588.stageOpen_support
  have closing := Rolling1588.onPacket_read_support j Rolling1588.stageClose
    Rolling1588.stageClose_support
  have transfer (direction : Bool) (k : Nat) (hk : k < 2) :=
    Rolling1588.onPacket_read_support j
      (Rolling1588.stageTransition direction k)
      (Rolling1588.stageTransition_support direction k hk)
  have cellAt (direction : Bool) (active : Nat) (ha : active < 5) :=
    cell_read_support' direction d j active 2 hd hj ha (by decide)
  have all : wires (StairGroups.basePacket divide d j) ⊆ W := by
    cases divide
    · simp only [StairGroups.basePacket, Bool.false_eq_true, if_false]
      exact join (join opening
        (join (join (join (join (join (join
          (cellAt false 4 (by decide)) (transfer false 0 (by decide)))
          (cellAt false 3 (by decide))) (cellAt false 4 (by decide)))
          (transfer false 1 (by decide))) (cellAt false 4 (by decide)))
          (cellAt false 3 (by decide)))) closing
    · simp only [StairGroups.basePacket, if_true]
      exact join (join opening
        (join (join (join (join (join (join
          (cellAt true 3 (by decide)) (cellAt true 4 (by decide)))
          (transfer true 0 (by decide))) (cellAt true 4 (by decide)))
          (cellAt true 3 (by decide))) (transfer true 1 (by decide)))
          (cellAt true 4 (by decide)))) closing
  exact all.trans (FrontierReplay1591.readSites_sub (5 * j))





/-! ## History letters -/

/-- No history letter `1028 + t` is a shared field site. -/
theorem hist_not_sharedSites (t : Nat) (ht : t < 512) :
    base (1028 + t) ∉ CompressedFieldSupport.sharedSites base (base 2409) := by
  intro h
  simp [CompressedFieldSupport.sharedSites, balancedSharedPorts,
    BalancedCircuit.Layout.wires, BalancedCleanup.Layout.wires,
    OffsetCleanupBorrowedCaller.carry, wireBlock, MappedCompressed.base] at h
  omega

theorem hist_not_encode (t i : Nat) (ht : t < 512) (hi : i < 102) (hne : t / 5 ≠ i) :
    base (1028 + t) ∉ wires (NewHistory5.encode base (5 * i)) := by
  intro h
  rw [NewHistory5.encode_support_eq] at h
  obtain ⟨q, hq⟩ := History5.history_gate_mem base (5 * i) _ (Or.inl rfl) _ h
  have bound := q.isLt
  have hq' : base (1028 + t) = base (History5.historyId (5 * i) q) := hq
  have hv : 1028 + t = History5.historyId (5 * i) q := base_injective hq'
  unfold History5.historyId at hv
  split at hv <;> omega

theorem hist_not_groupRead (t i : Nat) (ht : t < 510) (hi : i < 102) (hne : t / 5 ≠ i) :
    base (1028 + t) ∉ NewHistory5.groupReadSites base (base 2400) (base 2409)
      (base 2410) (5 * i) ∪ {base 2312} := by
  intro h
  simp only [NewHistory5.groupReadSites, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton, List.mem_toFinset] at h
  rcases h with (((shared | flag) | enc) | last)
  · exact hist_not_sharedSites t (by omega) shared
  · rcases flag with eq | eq
    · have same := base_injective eq
      omega
    · have same := base_injective eq
      omega
  · exact hist_not_encode t i (by omega) hi hne enc
  · have same := base_injective last
    omega

/-- A placed loaned packet does not touch the history letter of any other
packet, outside the hole ticks `t ≡ 2, 4 (mod 5)`. -/
theorem loanedPacket_hist_free (divide : Bool) (d i t : Nat) (hd : d ≤ 68)
    (hi : i < 102) (ht : t < 510) (hne : t / 5 ≠ i) (h2 : t % 5 ≠ 2) (h4 : t % 5 ≠ 4) :
    base (1028 + t) ∉ wires (StairGroups.packet divide d i) := by
  intro used
  rw [StairGroups.packet, renameProgram_support] at used
  obtain ⟨x, hx, eq⟩ := Finset.mem_image.mp used
  have fixed : shifted (Placement5.pi i) (base (1028 + t)) = base (1028 + t) := by
    rw [shifted_base, Placement5.pi_outside i (1028 + t) hi (by
      unfold Placement5.zeroRegion Placement5.workRegion Placement5.holeRegion
      omega)]
  have same : x = base (1028 + t) :=
    (shifted (Placement5.pi i)).injective (eq.trans fixed.symm)
  subst x
  exact hist_not_groupRead t i ht hi hne
    (loanedBasePacket_read_support divide d i hd hi hx)

theorem loanedGroups_hist_free (divide : Bool) (d : Nat) (hd : d ≤ 68)
    (t : Nat) (ht : t < 510) (h2 : t % 5 ≠ 2) (h4 : t % 5 ≠ 4) :
    ∀ n j, j + n ≤ 102 → (t / 5 < j ∨ j + n ≤ t / 5) →
      base (1028 + t) ∉ wires (StairGroups.groups divide d j n) := by
  intro n
  induction n with
  | zero =>
      intro j _ _ used
      simp [StairGroups.groups, PacketSequence.program, wires] at used
  | succ n ih =>
      intro j bound outside used
      have head := loanedPacket_hist_free divide d j t hd (by omega) ht
        (by omega) h2 h4
      have rest := ih (j + 1) (by omega) (by omega)
      cases divide <;>
        simp only [StairGroups.groups, PacketSequence.program,
          Bool.false_eq_true, if_false, if_true, wires_append,
          Finset.mem_union] at used rest
      · rcases used with h | h
        · exact rest h
        · exact head h
      · rcases used with h | h
        · exact head h
        · exact rest h

/-- The placed loaned group does not touch the history letters `sLetter t` of
packets outside its range (non-hole ticks). -/
theorem placedGroups_sLetter_free (divide : Bool) (d j n : Nat) (hd : d ≤ 68)
    (bound : j + n ≤ 102) (t : Nat) (ht : t < 510) (h2 : t % 5 ≠ 2) (h4 : t % 5 ≠ 4)
    (outside : t / 5 < j ∨ j + n ≤ t / 5) :
    StairPhysicalLayout.sLetter t ∉ wires (StairSchedule.placedGroups StairConcrete.bestLoans
      divide d j n) := by
  intro used
  change OB5.sig 511 (base (1028 + t)) ∈ wires (renameProgram (OB5.sig 511)
    (StairGroups.groups divide d j n)) at used
  rw [renameProgram_support] at used
  obtain ⟨x, hx, eq⟩ := Finset.mem_image.mp used
  have same : x = base (1028 + t) := OB5.sig_injective 511 (by omega) eq
  subst x
  exact loanedGroups_hist_free divide d hd t ht h2 h4 n j bound outside hx

/-! ## The v3 hosts are future non-hole history letters -/

theorem hosts_ticks (B : Nat) (hl : StairPhysicalLayout.startFor B % 5 = 0)
    (hle : StairPhysicalLayout.startFor B ≤ 510) :
    ∀ q ∈ StairPhysicalLayout.hosts B, ∃ t, q = StairPhysicalLayout.sLetter t ∧ t < 510 ∧
      t % 5 ≠ 2 ∧ t % 5 ≠ 4 ∧ StairPhysicalLayout.startFor B / 5 ≤ t / 5 := by
  intro q hq
  unfold StairPhysicalLayout.hosts at hq
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.mem_of_mem_take hq)
  rw [List.mem_range] at hi
  refine ⟨_, rfl, ?_⟩
  generalize StairPhysicalLayout.startFor B = l at hl hle hi ⊢
  generalize StairCodec.bitWidth B = w at hi ⊢
  unfold StairPhysicalLayout.payloadTick
  split_ifs <;> omega

theorem budgets_start (B : Nat) (hB : B ∈ StairPhysicalLayout.budgets) :
    StairPhysicalLayout.startFor B % 5 = 0 ∧ StairPhysicalLayout.startFor B ≤ 510 := by
  simp only [StairPhysicalLayout.budgets, List.mem_cons, List.not_mem_nil, or_false] at hB
  rcases hB with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Host freshness for a placed loaned group that ends at or before the row's
start packet. -/
theorem hosts_fresh_group (B : Nat) (hB : B ∈ StairPhysicalLayout.budgets)
    (divide : Bool) (d j n : Nat) (hd : d ≤ 68) (bound : j + n ≤ 102)
    (before : j + n ≤ StairPhysicalLayout.startFor B / 5) :
    ∀ q ∈ StairPhysicalLayout.hosts B,
      q ∉ wires (StairSchedule.placedGroups StairConcrete.bestLoans divide d j n) := by
  intro q hq
  obtain ⟨hl, hle⟩ := budgets_start B hB
  obtain ⟨t, rfl, ht, h2, h4, hs⟩ := hosts_ticks B hl hle q hq
  exact placedGroups_sLetter_free divide d j n hd bound t ht h2 h4 (Or.inr (by omega))


/-! ## First packets -/

theorem hist_not_firstCodec (t : Nat) (ht : t < 510) (hne : t / 5 ≠ 0)
    (f : Fin 10 → Wire) (hf : f = History5.historyMap base 0)
    (P : Program) (support : wires P ⊆ Finset.univ.image f) :
    base (1028 + t) ∉ wires P := by
  intro used
  obtain ⟨q, _, hq⟩ := Finset.mem_image.mp (support used)
  subst hf
  have bound := q.isLt
  have hq' : base (History5.historyId 0 q) = base (1028 + t) := hq
  have hv := base_injective hq'
  unfold History5.historyId at hv
  split at hv <;> omega

/-- The placed first packet touches no non-hole history letter of packets
`1 .. 101`. -/
theorem firstPacket_sLetter_free (divide : Bool) (t : Nat) (ht : t < 510)
    (hne : t / 5 ≠ 0) (h2 : t % 5 ≠ 2) (h4 : t % 5 ≠ 4) :
    StairPhysicalLayout.sLetter t ∉ wires (Rolling1588.placedFirstPacket divide) := by
  intro used
  change OB5.sig 511 (base (1028 + t)) ∈ wires (renameProgram (OB5.sig 511)
    (Rolling1588.firstPacket divide)) at used
  rw [renameProgram_support] at used
  obtain ⟨x, hx, eq⟩ := Finset.mem_image.mp used
  have sx : x = base (1028 + t) := OB5.sig_injective 511 (by omega) eq
  subst sx
  change base (1028 + t) ∈ wires (renameProgram (shifted (Placement5.pi 0))
    (Rolling1588.firstCore divide)) at hx
  rw [renameProgram_support] at hx
  obtain ⟨y, hy, eq2⟩ := Finset.mem_image.mp hx
  have fixedPi : shifted (Placement5.pi 0) (base (1028 + t)) = base (1028 + t) := by
    rw [shifted_base, Placement5.pi_outside 0 (1028 + t) (by decide) (by
      unfold Placement5.zeroRegion Placement5.workRegion Placement5.holeRegion
      omega)]
  have sy : y = base (1028 + t) :=
    (shifted (Placement5.pi 0)).injective (eq2.trans fixedPi.symm)
  subst sy
  have model := Rolling1588First.first_wires_of_mem _ _
    (Rolling1588First.firstCore_mem divide) hy
  rw [Rolling1588.firstCoreModel, wires_append, wires_append, Finset.mem_union,
    Finset.mem_union] at model
  rcases model with (dec | body) | enc
  · apply hist_not_firstCodec t ht hne _ rfl Prefix1590.firstDecode _ dec
    rw [show Prefix1590.firstDecode =
        ParityCodec5New.decodeAtFirst (History5.historyMap base 0) from rfl,
      (ParityCodec5New.first_mapped_support _).2]
    exact (ParityCodec5New.supportAt _).2
  · exact hist_not_groupRead t 0 ht (by decide) hne
      (Rolling1588.firstBorrowedBody_read_support divide body)
  · apply hist_not_firstCodec t ht hne _ rfl Prefix1590.firstEncode _ enc
    rw [show Prefix1590.firstEncode =
        ParityCodec5New.encodeAtFirst (History5.historyMap base 0) from rfl,
      (ParityCodec5New.first_mapped_support _).1]
    exact (ParityCodec5New.supportAt _).1

/-- The concrete first-packet hosts (`hosts 87`) are fresh for both placed
first packets. -/
theorem hostPlan_firstPacket_fresh (divide : Bool) :
    ∀ q ∈ StairConcreteAssembly.hostPlan.firstPacket divide,
      q ∉ wires (Rolling1588.placedFirstPacket divide) := by
  intro q hq
  obtain ⟨hl, hle⟩ := budgets_start 87 (by decide)
  obtain ⟨t, rfl, ht, h2, h4, hs⟩ := hosts_ticks 87 hl hle q hq
  have s85 : StairPhysicalLayout.startFor 87 / 5 = 85 := by decide
  exact firstPacket_sLetter_free divide t ht (by omega) h2 h4

/-! ## Field 13 on v3 with host freshness discharged -/







end ECDSAAdd.Entrant.StairField13V3Fresh

end
end Merge_StairField13V3Fresh_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairField13V3CleanCore_at_StairSideA` -/
section Merge_StairField13V3CleanCore_at_StairSideA

/-!
# Field 13 on v3: cut facts for `EntryClean` / `ExitClean` (LT29)

Single-wire cut facts (`ZeroAt`) along the piece lists of LT25's
`StairField13V3`, and the static facts about the field coordinate maps.
-/

section

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

namespace ECDSAAdd.Entrant.StairField13V3Clean

open ECDSAAdd Arithmetic Challenge
open StairField13V3

/-! ## Cut facts for single wires -/

/-- `w` is zero at the end of `X` on every `pre` input and tape. -/
def ZeroAt (pre : State → Prop) (X : Program) (w : Wire) : Prop :=
  ∀ s, pre s → ∀ m : List Bool, (run X m s).basis w = false

theorem zeroAt_append (pre : State → Prop) (X P : Program) (w : Wire) (b : Bool)
    (prev : b = true → ZeroAt pre X w) (h : zt w b P = true) :
    ZeroAt pre (X ++ P) w := by
  intro s hs m
  rw [run_append]
  exact zt_sound w P b _ _ h (fun hb => prev hb s hs _)





theorem cutClean_append_lists (pre : State → Prop) (X : Program) (S T : List Wire)
    (hS : CutClean pre X S) (hT : CutClean pre X T) : CutClean pre X (S ++ T) := by
  intro s hs m q hq
  rcases List.mem_append.mp hq with h | h
  · exact hS s hs m q h
  · exact hT s hs m q h

/-- One piece step along a piece list. -/
theorem zeroAt_cut_step (pre : State → Prop) (ps : List Piece) (j : Nat) (hj : j < ps.length)
    (w : Wire) (b : Bool) (prev : b = true → ZeroAt pre (cut ps j) w)
    (h : zt w b (ps[j]).L = true) : ZeroAt pre (cut ps (j + 1)) w := by
  rw [cut_succ ps j hj]
  exact zeroAt_append pre _ _ w b prev h




set_option maxHeartbeats 0 in
theorem chk_lowMap_fix : ∀ w ∈ StairSchedule.exclusiveRoles, StairField13V3.lowMap w = w := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem chk_fieldMap_fix : ∀ w ∈ StairSchedule.exclusiveRoles, StairField13V3.fieldMap w = w := by
  decide +kernel

theorem chk_retired_take : StairLoan.retiredRoles.take 44 = StairSchedule.exclusiveRoles := by
  decide +kernel

end ECDSAAdd.Entrant.StairField13V3Clean

end
end Merge_StairField13V3CleanCore_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairField13V3CleanGroups_at_StairSideA` -/
section Merge_StairField13V3CleanGroups_at_StairSideA

/-!
# Field 13 on v3: every logical packet group keeps the 44 roles zero (LT29)

For a role `w` (exclusive site, raw window `[736, 781)`) and every group used
by the two logical kernels, `zt w true (group) = true`: roles below the
deficit are outside the loaned half (field 5, `wholeHalfSupport`), the others
are reset by the half's own measurements (kernel checks `chk_half_*`); every
other packet component keeps them (`chk_keep_*`), and all renamings fix them.
-/

section

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

namespace ECDSAAdd.Entrant.StairField13V3Clean

open ECDSAAdd Arithmetic Challenge MappedCompressed
open StairField13V3

/-! ## Keeping and resetting -/


/-- `P` resets `w` to zero. -/
def Resets (w : Wire) (P : Program) : Prop := zt w false P = true

theorem Resets.keeps {w : Wire} {P : Program} (h : Resets w P) : Keeps w P :=
  zt_mono w P true h








theorem pre_swap (a b w : Wire) (ha : a ≠ w) (hb : b ≠ w) :
    ∀ q, Equiv.swap a b q = w ↔ q = w :=
  pre_of_inj _ (Equiv.injective _) w (Equiv.swap_apply_of_ne_of_ne (Ne.symm ha) (Ne.symm hb))


theorem resets_rename (f : Wire → Wire) {w : Wire} (hf : ∀ q, f q = w ↔ q = w) {P : Program}
    (h : Resets w P) : Resets w (renameProgram f P) := by
  unfold Resets at *; rw [zt_rename_pre f w hf]; exact h

/-- A program none of whose instructions writes `w` keeps it. -/
theorem keeps_of_tgt {w : Wire} : ∀ {P : Program}, (∀ i ∈ P, tgt i ≠ w) → Keeps w P := by
  intro P
  induction P with
  | nil => intro _; rfl
  | cons i p ih =>
    intro h
    unfold Keeps at ih ⊢
    simp only [zt, if_neg (h i (by simp))]
    exact ih (fun x hx => h x (by simp [hx]))

/-! ## Roles -/





theorem resets_of_ztAll {ws : List Wire} {P : Program}
    (h : ztAll 736 45 false ws P = true) (hr : ∀ w ∈ ws, w ∈ StairSchedule.exclusiveRoles) :
    ∀ w ∈ ws, Resets w P :=
  zt_of_ztAll 736 45 false ws P (fun w hw => roles_window w (hr w hw)) h

theorem historySite_out (j : Nat) (hj : j < 102) (k : Fin 10) :
    History5.historyId (5 * j) k + 16 < 736 ∨ 781 ≤ History5.historyId (5 * j) k + 16 := by
  have key : ∀ (jj kk : Nat), jj < 102 → kk < 10 →
      (5 * jj + kk / 2 + 16 < 736 ∨ 781 ≤ 5 * jj + kk / 2 + 16) ∧
      (1028 + 5 * jj + kk / 2 + 16 < 736 ∨ 781 ≤ 1028 + 5 * jj + kk / 2 + 16) := by
    intro jj kk h1 h2
    omega
  have hk := key j k.val hj k.isLt
  unfold History5.historyId
  split
  · exact hk.1
  · exact hk.2

theorem label_pre (j : Nat) (hj : j < 102) (w : Wire) (hw : InWin w) :
    ∀ q, MeasuredCodec5.label (History5.historyMap base (5 * j)) q = w ↔ q = w := by
  intro q
  unfold MeasuredCodec5.label
  split
  · rename_i hq
    have ne : History5.historyMap base (5 * j) ⟨q, hq⟩ ≠ w :=
      wne (historySite_out j hj ⟨q, hq⟩) hw
    have small : ∀ x : Nat, x < 10 → x < 736 ∨ 781 ≤ x := by intro x hx; omega
    have ne2 : q ≠ w := wne (small q hq) hw
    exact ⟨fun e => absurd e ne, fun e => absurd e ne2⟩
  · exact Iff.rfl

theorem keeps_onPacket (j : Nat) (hj : j < 102) {w : Wire} (hw : InWin w) {P : Program}
    (h : Keeps w P) : Keeps w (Rolling1588.onPacket j P) :=
  keeps_rename _ (label_pre j hj w hw) h

/-! ## Halves, cells, packets -/

theorem half_keeps (divide : Bool) (d : Nat) (hd : d ≤ 44)
    (hres : ∀ w ∈ StairSchedule.exclusiveRoles.drop d, Resets w (StairLoan.half760Loan d divide)) :
    ∀ w ∈ StairSchedule.exclusiveRoles, Keeps w (StairLoan.half760Loan d divide) := by
  intro w hw
  have split := List.take_append_drop d StairSchedule.exclusiveRoles
  rw [← split] at hw
  rcases List.mem_append.mp hw with ht | hdr
  · apply keeps_of_not_mem
    intro hm
    have sup := StairLoanSupport.wholeHalfSupport divide d (by omega) hm
    have hn := (Finset.mem_sdiff.mp sup).2
    have e : StairSchedule.exclusiveRoles.take d = StairLoan.retiredRoles.take d := by
      rw [← chk_retired_take, List.take_take]
      congr 1
      omega
    apply hn
    rw [List.mem_toFinset, ← e]
    exact ht
  · exact (hres w hdr).keeps

theorem halfWindow_keeps (divide : Bool) (d j a h : Nat) (hj : j < 102) (ha : a < 5) (hh : h < 5)
    {w : Wire} (hw : InWin w) (half : Keeps w (StairLoan.half760Loan d divide)) :
    Keeps w (StairGroups.halfWindow divide d j a h) := by
  have ng : Rolling1588.g j a ≠ w :=
    wne (by left; simp only [Rolling1588.g, base]; omega) hw
  have nf : (base 2409 : Wire) ≠ w := wne (by right; simp only [base]; omega) hw
  have nc : Rolling1588.packetCarry j ≠ w :=
    wne (by left; simp only [Rolling1588.packetCarry, base]; omega) hw
  have n719 : (base 719 : Wire) ≠ w := wne (by left; simp only [base]; omega) hw
  have ns : Rolling1588.s j h ≠ w :=
    wne (by right; simp only [Rolling1588.s, base]; omega) hw
  have inner : Keeps w (renameProgram (Equiv.swap (Rolling1588.packetCarry j) (Rolling1588.g j a))
      (renameProgram (Equiv.swap (base 719) (Rolling1588.s j h))
        (StairLoanAdapter.concreteHalf760Loan divide d))) :=
    keeps_rename _ (pre_swap _ _ w nc ng) (keeps_rename _ (pre_swap _ _ w n719 ns) half)
  have pre : Keeps w [Instr.CX (Rolling1588.g j a) (base 2409), Instr.CX (base 2409) (Rolling1588.g j a)] :=
    keeps_of_tgt (by
      intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      · exact nf
      · exact ng)
  have post : Keeps w [Instr.CX (base 2409) (Rolling1588.g j a),
      Instr.measureX (base 2409) [] [Correction.Z (Rolling1588.g j a)]] :=
    keeps_of_tgt (by
      intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      · exact ng
      · exact nf)
  exact keeps_append (keeps_append pre inner) post

theorem selW_keeps {w : Wire} (j a : Nat) (hw : InWin w)
    (body : Keeps w FrontierSW1591.swapBody) :
    Keeps w (SW.selW (Rolling1588.s j a) (base 2409) FrontierSW1591.swapBody) := by
  have nf : (base 2409 : Wire) ≠ w := wne (by right; simp only [base]; omega) hw
  have pre : Keeps w [Instr.CX (Rolling1588.s j a) (base 2409)] :=
    keeps_of_tgt (by
      intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      subst hi
      exact nf)
  have post : Keeps w [Instr.measureX (base 2409) [] [Correction.Z (Rolling1588.s j a)]] :=
    keeps_of_tgt (by
      intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      subst hi
      exact nf)
  exact keeps_append (keeps_append pre body) post

theorem cell_keeps (divide : Bool) (d j a h : Nat) (hj : j < 102) (ha : a < 5) (hh : h < 5)
    {w : Wire} (hw : w ∈ StairSchedule.exclusiveRoles)
    (half : Keeps w (StairLoan.half760Loan d divide)) :
    Keeps w (StairGroups.cell divide d j a h) := by
  have win := inWin_of_role hw
  have sw := selW_keeps j a win (keeps_of_ztAll chk_keep_swapBody (fun _ x => x) w hw)
  have hwn := halfWindow_keeps divide d j a h hj ha hh win half
  cases divide
  · simp only [StairGroups.cell, Bool.false_eq_true, if_false]
    exact keeps_append sw hwn
  · simp only [StairGroups.cell, if_true]
    exact keeps_append hwn sw

theorem basePacket_keeps (divide : Bool) (d j : Nat) (hj : j < 102)
    {w : Wire} (hw : w ∈ StairSchedule.exclusiveRoles)
    (half : Keeps w (StairLoan.half760Loan d divide)) :
    Keeps w (StairGroups.basePacket divide d j) := by
  have win := inWin_of_role hw
  have k (P : Program) (h : ztAll 736 45 true StairSchedule.exclusiveRoles P = true) :
      Keeps w (Rolling1588.onPacket j P) :=
    keeps_onPacket j hj win (keeps_of_ztAll h (fun _ x => x) w hw)
  have op := k _ chk_keep_stageOpen
  have cl := k _ chk_keep_stageClose
  have b5 := k _ chk_keep_bridge5
  have b7 := k _ chk_keep_bridge7
  have b7i := k _ chk_keep_bridge7inv
  have c3 := cell_keeps divide d j 3 2 hj (by decide) (by decide) hw half
  have c4 := cell_keeps divide d j 4 2 hj (by decide) (by decide) hw half
  cases divide
  · simp only [StairGroups.basePacket, Bool.false_eq_true, if_false]
    exact keeps_append (keeps_append op (keeps_append (keeps_append (keeps_append (keeps_append
      (keeps_append (keeps_append c4 b5) c3) c4) b7i) c4) c3)) cl
  · simp only [StairGroups.basePacket, if_true]
    exact keeps_append (keeps_append op (keeps_append (keeps_append (keeps_append (keeps_append
      (keeps_append (keeps_append c3 c4) b7) c4) c3) b5) c4)) cl

theorem packet_keeps (divide : Bool) (d j : Nat) (hj : j < 102)
    {w : Wire} (hw : w ∈ StairSchedule.exclusiveRoles)
    (half : Keeps w (StairLoan.half760Loan d divide)) :
    Keeps w (StairGroups.packet divide d j) :=
  keeps_rename _ (pre_of_inj _ (Equiv.injective _) w (chk_shifted_fix j hj w hw))
    (basePacket_keeps divide d j hj hw half)

theorem packetSequence_keeps (w : Wire) (fwd : Bool) (p : Nat → Program) :
    ∀ (n j : Nat), (∀ i, j ≤ i → i < j + n → Keeps w (p i)) →
      Keeps w (PacketSequence.program fwd p j n) := by
  intro n
  induction n with
  | zero => intro j _; exact keeps_nil w
  | succ n ih =>
    intro j h
    have hj := h j (le_refl j) (by omega)
    have rest := ih (j + 1) (fun i h1 h2 => h i (by omega) (by omega))
    cases fwd
    · simp only [PacketSequence.program, Bool.false_eq_true, if_false]
      exact keeps_append rest hj
    · simp only [PacketSequence.program, if_true]
      exact keeps_append hj rest

/-- Every logical group keeps every role zero. -/
theorem groups_keeps (divide : Bool) (d first count : Nat) (hr : first + count ≤ 102)
    {w : Wire} (hw : w ∈ StairSchedule.exclusiveRoles)
    (half : Keeps w (StairLoan.half760Loan d divide)) :
    Keeps w (StairSchedule.placedGroups StairConcrete.bestLoans divide d first count) := by
  show Keeps w (renameProgram (OB5.sig 511) (StairGroups.groups divide d first count))
  apply keeps_rename (OB5.sig 511) (pre_of_inj _ (OB5.sig_injective 511 (by decide)) w (chk_sig_fix w hw))
  exact packetSequence_keeps w divide _ count first
    (fun i _ h2 => packet_keeps divide d i (by omega) hw half)

/-- The group slot's logical piece keeps every role zero. -/
theorem groupSlot_keeps (h : StairHostsSchedule.HostPlan) (divide : Bool) (d first count : Nat)
    (hr : first + count ≤ 102) {w : Wire} (hw : w ∈ StairSchedule.exclusiveRoles)
    (half : Keeps w (StairLoan.half760Loan d divide)) :
    Keeps w (groupSlot h divide d first count).L := by
  show Keeps w (StairSchedule.fieldRename (renameProgram Prefix1590.borrow
      (StairSchedule.placedGroups StairConcrete.bestLoans divide d first count)))
  rw [lowRename_eq]
  exact keeps_rename _ (pre_of_inj _ lowMap_injective w (chk_lowMap_fix w hw))
    (groups_keeps divide d first count hr hw half)

theorem half_reset_of (divide : Bool) (dd : Nat)
    (h : ztAll 736 45 false (StairSchedule.exclusiveRoles.drop dd)
      (StairLoan.half760Loan dd divide) = true) :
    ∀ w ∈ StairSchedule.exclusiveRoles.drop dd, Resets w (StairLoan.half760Loan dd divide) :=
  resets_of_ztAll h (fun _ hw => List.mem_of_mem_drop hw)

theorem half_keeps_44 (divide : Bool) :
    ∀ w ∈ StairSchedule.exclusiveRoles, Keeps w (StairLoan.half760Loan 44 divide) :=
  half_keeps divide 44 (le_refl _) (by
    intro w hw
    rw [List.drop_eq_nil_of_le (by rw [StairSchedule.exclusiveRoles_length])] at hw
    simp at hw)

/-- Half keeping facts at the deficits of both kernels. -/
theorem half_keeps_at (divide : Bool) (d : Nat) (hd : d ∈ [0, 13, 22, 30, 36, 41, 43, 44]) :
    ∀ w ∈ StairSchedule.exclusiveRoles, Keeps w (StairLoan.half760Loan d divide) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  cases divide
  · rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact half_keeps false 0 (by decide) (half_reset_of false 0 chk_half_false_0)
    · exact half_keeps false 13 (by decide) (half_reset_of false 13 chk_half_false_13)
    · exact half_keeps false 22 (by decide) (half_reset_of false 22 chk_half_false_22)
    · exact half_keeps false 30 (by decide) (half_reset_of false 30 chk_half_false_30)
    · exact half_keeps false 36 (by decide) (half_reset_of false 36 chk_half_false_36)
    · exact half_keeps false 41 (by decide) (half_reset_of false 41 chk_half_false_41)
    · exact half_keeps false 43 (by decide) (half_reset_of false 43 chk_half_false_43)
    · exact half_keeps_44 false
  · rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact half_keeps true 0 (by decide) (half_reset_of true 0 chk_half_true_0)
    · exact half_keeps true 13 (by decide) (half_reset_of true 13 chk_half_true_13)
    · exact half_keeps true 22 (by decide) (half_reset_of true 22 chk_half_true_22)
    · exact half_keeps true 30 (by decide) (half_reset_of true 30 chk_half_true_30)
    · exact half_keeps true 36 (by decide) (half_reset_of true 36 chk_half_true_36)
    · exact half_keeps true 41 (by decide) (half_reset_of true 41 chk_half_true_41)
    · exact half_keeps true 43 (by decide) (half_reset_of true 43 chk_half_true_43)
    · exact half_keeps_44 true

end ECDSAAdd.Entrant.StairField13V3Clean

end
end Merge_StairField13V3CleanGroups_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairField13V3CleanPhase_at_StairSideA` -/
section Merge_StairField13V3CleanPhase_at_StairSideA

/-!
# Field 13 on v3: the 44 roles after the logical first phase (LT29)

`phaseRoles_clean : CutClean EntryPre (cut eps 1) (exclusiveRoles.map fieldMap)`.

Through `phaseHost` the roles are, in phase coordinates, the wires
`base 1542, 1026, 1541` (for roles 720, 721, 722) and `base 723 .. 764`
(the others).  After the native seed the state is the record's compact walk
stage 1 (`caller_first_stageW`); the record ticks 1..424 of
`Rolling1588TickGap.forward` reach the encoded stage 425
(`forward_gen`, `regularForward_spec`).  At that stage the extension bits
`base (j + 258)`, `j ≥ 425`, the carry block and the released part of the
`b` pool are zero, and the history encoder never touches these wires
(`prefix_disjoint_layout`, tick-508 layout).  The stair `firstPack` keeps
them (kernel check `chk_keep_firstPack`).
-/

section

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

namespace ECDSAAdd.Entrant.StairField13V3Clean

open ECDSAAdd Arithmetic Challenge MappedCompressed Secp256k1 BalancedField
open StairField13V3

theorem regValue_congr' : ∀ (r : List Wire) (a b : BasisState), (∀ q ∈ r, a q = b q) →
    regValue r a = regValue r b := by
  intro r
  induction r with
  | nil => intro a b _; rfl
  | cons w r ih =>
    intro a b h
    simp only [regValue, List.foldr] at ih ⊢
    rw [h w (by simp), ih a b (fun q hq => h q (by simp [hq]))]


theorem block_disjoint (q : Wire) (hq : q ∈ wireBlock base 770 256) : q ∉ wireBlock base 2056 256 := by
  intro hn
  simp only [wireBlock, List.mem_map, List.mem_range'_1] at hq hn
  obtain ⟨i, hi, rfl⟩ := hq
  obtain ⟨j, hj, e⟩ := hn
  have := base_injective e
  omega

/-- The division kernel input is a skywalk arithmetic input (numerator
`centerWord (Y/2)`). -/
theorem entryInput {t : State} (F : StairConcreteAssembly.EntryFrame t) :
    SkywalkArithmeticInput base F.x (centerWord (F.Y / 2)) t.basis := by
  obtain ⟨hdiv, -, hzero⟩ := F.input
  refine ⟨?_, F.numerator, ?_⟩
  · rw [← hdiv]
    exact regValue_congr' _ _ _ (fun q hq => F.outsideNumerator q (block_disjoint q hq))
  · intro q hq h1 h2
    rw [F.outsideNumerator q h2]
    exact hzero q hq h1 h2

/-- Phase-site zeros of the input. -/
theorem entry_zero {t : State} (F : StairConcreteAssembly.EntryFrame t) (l : Nat)
    (hl : l < 2314) (h1 : ¬(770 ≤ l ∧ l < 1026)) (h2 : ¬(2056 ≤ l ∧ l < 2312)) :
    t.basis (base l) = false := by
  have hin := entryInput F
  apply hin.2.2
  · simp only [skywalkSharedWires, wireBlock, List.mem_map, List.mem_range'_1]
    exact ⟨l, ⟨by omega, by omega⟩, rfl⟩
  · simp only [skywalkArithmeticDivisor, wireBlock, List.mem_map, List.mem_range'_1]
    rintro ⟨i, hi, e⟩
    have := base_injective e
    omega
  · simp only [skywalkArithmeticNumerator, wireBlock, List.mem_map, List.mem_range'_1]
    rintro ⟨i, hi, e⟩
    have := base_injective e
    omega

theorem pull_phaseHost_entry {t : State} (F : StairConcreteAssembly.EntryFrame t) :
    pullState Rolling1588Lifetime.phaseHost t = t := by
  have z (l : Nat) (hl : l = 720 ∨ l = 721 ∨ l = 722 ∨ l = 1026 ∨ l = 1541 ∨ l = 1542) :
      t.basis (base l) = false := by
    apply entry_zero F l <;> omega
  apply State.extensionality
  · rfl
  · funext q
    show t.basis (Rolling1588Lifetime.phaseHost q) = t.basis q
    simp only [Rolling1588Lifetime.phaseHost, Equiv.trans_apply, Equiv.swap_apply_def]
    split_ifs <;> subst_vars <;>
      first
      | rfl
      | (rw [z 720 (by omega), z 1542 (by omega)])
      | (rw [z 721 (by omega), z 1026 (by omega)])
      | (rw [z 722 (by omega), z 1541 (by omega)])
      | simp_all [base]

theorem phaseHost_roles : ∀ w ∈ StairSchedule.exclusiveRoles,
    Rolling1588Lifetime.phaseHost.symm w ∈ phaseTargets := by
  decide +kernel

/-- Generic: reading a renamed run on a state fixed by the renaming. -/
theorem rename_basis (f : Equiv.Perm Wire) (P : Program) (m : List Bool) (t : State)
    (ht : pullState f t = t) (w : Wire) :
    (run (renameProgram f P) m t).basis w = (run P m t).basis (f.symm w) := by
  have rr := run_rename f f.injective P m t
  rw [ht] at rr
  have := congrArg (fun s : State => s.basis (f.symm w)) rr
  simpa [pullState] using this

theorem phaseTargets_sig : ∀ q ∈ phaseTargets, OB5.sig 424 q = q := by
  decide +kernel

theorem phaseTargets_kind : ∀ q ∈ phaseTargets,
    q ∈ (W.compactSkywalkSignPoolB base 425).released ∨ q ∈ wireBlock base 1540 257 ∨
      q ∈ (List.range' 425 87).map (fun j => base (j + 258)) := by
  -- K4C (replay budget): one bit mask per list instead of one list scan per target.
  have h : phaseTargets.all (fun q =>
      (StairLoan.maskOf (W.compactSkywalkSignPoolB base 425).released).testBit q ||
        (StairLoan.maskOf (wireBlock base 1540 257)).testBit q ||
        (StairLoan.maskOf ((List.range' 425 87).map (fun j => base (j + 258)))).testBit q) =
      true := by
    decide +kernel
  intro q hq
  have t := List.all_eq_true.mp h q hq
  simp only [Bool.or_eq_true, StairLoan.testBit_maskOf, decide_eq_true_eq] at t
  rcases t with (t | t) | t
  · exact Or.inl t
  · exact Or.inr (Or.inl t)
  · exact Or.inr (Or.inr t)

/-- Wires off the history letters of packets `start ≤ 507`. -/
abbrev OutHist (q : Nat) : Prop := 528 ≤ q ∧ (q < 1044 ∨ 1556 ≤ q)

theorem phaseTargets_outHist : ∀ q ∈ phaseTargets, OutHist q := by
  decide +kernel

theorem label_pre_hist (start : Nat) (hs : start ≤ 507) (w : Wire) (hw : OutHist w) :
    ∀ q, MeasuredCodec5.label (History5.historyMap base start) q = w ↔ q = w := by
  have ne : ∀ x y : Nat, (x < 528 ∨ (1044 ≤ x ∧ x < 1556)) → OutHist y → x ≠ y := by
    intro x y hx hy
    obtain ⟨h1, h2⟩ := hy
    omega
  intro q
  unfold MeasuredCodec5.label
  split
  · rename_i hq
    have key : ∀ (st kk : Nat), st ≤ 507 → kk < 10 →
        (st + kk / 2 + 16 < 528 ∨ (1044 ≤ st + kk / 2 + 16 ∧ st + kk / 2 + 16 < 1556)) ∧
        (1028 + st + kk / 2 + 16 < 528 ∨
          (1044 ≤ 1028 + st + kk / 2 + 16 ∧ 1028 + st + kk / 2 + 16 < 1556)) := by
      intro st kk h1 h2
      omega
    have hk := key start q hs hq
    have n1 : History5.historyMap base start ⟨q, hq⟩ ≠ w := by
      show History5.historyId start ⟨q, hq⟩ + 16 ≠ w
      unfold History5.historyId
      split
      · exact ne _ _ hk.1 hw
      · exact ne _ _ hk.2 hw
    have small : ∀ x : Nat, x < 10 → x < 528 ∨ (1044 ≤ x ∧ x < 1556) := by intro x hx; omega
    have n2 : q ≠ w := ne _ _ (small q hq) hw
    exact ⟨fun e => absurd e n1, fun e => absurd e n2⟩
  · exact Iff.rfl

theorem packAfter_keeps_pt (n : Nat) (hn : n ≤ 512) {q : Wire} (hq : q ∈ phaseTargets) :
    Keeps q (Rolling1588.Integer.packAfter base true n) := by
  have ho := phaseTargets_outHist q hq
  unfold Rolling1588.Integer.packAfter
  split
  · unfold Rolling1588.Integer.encode
    split
    · exact keeps_rename _ (label_pre_hist _ (by omega) q ho)
        (zt_of_ztAll 739 820 true phaseTargets _ phaseTargets_window chk_pkeep_encNew q hq)
    · exact keeps_rename _ (label_pre_hist _ (by omega) q ho)
        (zt_of_ztAll 739 820 true phaseTargets _ phaseTargets_window chk_pkeep_encA q hq)
  · exact keeps_nil q

theorem encodePrefix_keeps_pt {q : Wire} (hq : q ∈ phaseTargets) :
    ∀ n, n ≤ 512 → Keeps q (Rolling1588.Integer.encodePrefix base true n) := by
  intro n
  induction n with
  | zero => intro _; exact keeps_nil q
  | succ n ih =>
    intro h
    show Keeps q (Rolling1588.Integer.encodePrefix base true n ++
      Rolling1588.Integer.packAfter base true n)
    exact keeps_append (ih (by omega)) (packAfter_keeps_pt n (by omega) hq)

/-- Zero facts of a compact walk stage (generic in the tick). -/
theorem stage_fields_zero (r : SkywalkRails.State) (i : Nat) (hi : i ≤ 512) (s : BasisState)
    (hs : W.CompactSkywalkStage base r i s) :
    (∀ j, i ≤ j → j < 512 → s (base (j + 258)) = false) ∧
      (∀ q ∈ wireBlock base 1540 257, s q = false) ∧
      (∀ q ∈ (W.compactSkywalkSignPoolB base i).released, s q = false) := by
  have f := (W.compactSkywalkStage_fields_iff base r i hi base_pool_nodup s).mp hs
  obtain ⟨_, _, _, _, hext, hcarry, _, _, hB⟩ := f
  exact ⟨fun j h1 h2 => (hext j h1 h2).1, fun q hq => (regValue_zero _ _).mp hcarry q hq, hB⟩

/-- The roles in phase coordinates are zero at the encoded walk stage 425. -/
theorem stage425_zero {X : State} (x : Nat)
    (hX : Rolling1588.Integer.Stage base true x p 425 X.basis) :
    ∀ q ∈ phaseTargets, X.basis q = false := by
  obtain ⟨raw, hraw, hbits⟩ := hX
  have fz := stage_fields_zero _ 425 (by decide) raw.basis hraw
  intro q hq
  rw [congrFun hbits q]
  refine zt_sound q _ true [] raw (encodePrefix_keeps_pt hq 425 (by decide)) (fun _ => ?_)
  rcases phaseTargets_kind q hq with hb | hc | hj
  · exact fz.2.2 q hb
  · exact fz.2.1 q hc
  · obtain ⟨j, hjr, rfl⟩ := List.mem_map.mp hj
    rw [List.mem_range'_1] at hjr
    exact fz.1 j hjr.1 (by omega)




end ECDSAAdd.Entrant.StairField13V3Clean

end
end Merge_StairField13V3CleanPhase_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairField13V3CleanPhaseX_at_StairSideA` -/
section Merge_StairField13V3CleanPhaseX_at_StairSideA

/-!
# Field 13 on v3: the 44 roles after the multiplication first phase (LT29)

`phaseRolesX_clean k : CutClean (ExitPre k) (cut (exitPieces …) 1) (exclusiveRoles.map fieldMap)`.

In phase coordinates the roles are `base 1542, 1026, 1541` (record phase work
sites, zero after the record forward walk: `forward_host_bits_of_boundary`
with `Rolling1588.stackForward_boundary`, via `TickGap.stackForward_run_eq`)
and `base 723 .. 764`, which the multiplication first phase never writes
(`forward_keeps` + kernel checks of the native seed, the six-tick tail and
the clear).
-/

section

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

namespace ECDSAAdd.Entrant.StairField13V3Clean

open ECDSAAdd Arithmetic Challenge MappedCompressed Secp256k1 BalancedField
open StairField13V3


theorem pull_phaseHost_exit {k : Nat} {s : State} (F : StairConcreteAssembly.ExitFrame k s) :
    pullState Rolling1588Lifetime.phaseHost s = s := by
  have z (l : Nat) (hl : l = 720 ∨ l = 721 ∨ l = 722 ∨ l = 1026 ∨ l = 1541 ∨ l = 1542) :
      s.basis (base l) = false := by
    apply exit_zero F l <;> omega
  apply State.extensionality
  · rfl
  · funext q
    show s.basis (Rolling1588Lifetime.phaseHost q) = s.basis q
    simp only [Rolling1588Lifetime.phaseHost, Equiv.trans_apply, Equiv.swap_apply_def]
    split_ifs <;> subst_vars <;>
      first
      | rfl
      | (rw [z 720 (by omega), z 1542 (by omega)])
      | (rw [z 721 (by omega), z 1026 (by omega)])
      | (rw [z 722 (by omega), z 1541 (by omega)])
      | simp_all [base]





end ECDSAAdd.Entrant.StairField13V3Clean

end
end Merge_StairField13V3CleanPhaseX_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairField13V3CleanSteps_at_StairSideA` -/
section Merge_StairField13V3CleanSteps_at_StairSideA

/-!
# Field 13 on v3: step lemmas along the logical piece lists (LT29)
-/

section

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

namespace ECDSAAdd.Entrant.StairField13V3Clean

open ECDSAAdd Arithmetic Challenge MappedCompressed
open StairField13V3

/-! ## Steps along a piece list -/

theorem stepK (pre : State → Prop) (ps : List Piece) (j : Nat) (hj : j < ps.length) (w : Wire)
    (P : Program) (hP : (ps[j]'hj).L = P) (prev : ZeroAt pre (cut ps j) w) (h : Keeps w P) :
    ZeroAt pre (cut ps (j + 1)) w :=
  zeroAt_cut_step pre ps j hj w true (fun _ => prev) (hP ▸ h)

theorem stepR (pre : State → Prop) (ps : List Piece) (j : Nat) (hj : j < ps.length) (w : Wire)
    (P : Program) (hP : (ps[j]'hj).L = P) (h : Resets w P) :
    ZeroAt pre (cut ps (j + 1)) w :=
  zeroAt_cut_step pre ps j hj w false (fun hf => by simp at hf) (hP ▸ h)

theorem rolesClean (pre : State → Prop) (X : Program) (F : Wire → Wire)
    (hF : ∀ w ∈ StairSchedule.exclusiveRoles, F w = w) (S : List Wire)
    (hS : ∀ w ∈ S, w ∈ StairSchedule.exclusiveRoles)
    (z : ∀ w ∈ StairSchedule.exclusiveRoles, ZeroAt pre X w) : CutClean pre X (S.map F) := by
  intro s hs m q hq
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hq
  rw [hF w (hS w hw)]
  exact z w (hS w hw) s hs m

/-! ## Piece facts for roles -/

abbrev hp : StairHostsSchedule.HostPlan := StairConcreteAssembly.hostPlan

theorem fieldMap_pre {w : Wire} (hw : w ∈ StairSchedule.exclusiveRoles) :
    ∀ q, fieldMap q = w ↔ q = w :=
  pre_of_inj _ fieldMap_injective w (chk_fieldMap_fix w hw)

theorem lowMap_pre {w : Wire} (hw : w ∈ StairSchedule.exclusiveRoles) :
    ∀ q, lowMap q = w ↔ q = w :=
  pre_of_inj _ lowMap_injective w (chk_lowMap_fix w hw)

theorem sig_pre {w : Wire} (hw : w ∈ StairSchedule.exclusiveRoles) :
    ∀ q, OB5.sig 511 q = w ↔ q = w :=
  pre_of_inj _ (OB5.sig_injective 511 (by decide)) w (chk_sig_fix w hw)

theorem firstSlot_resets (divide : Bool) {w : Wire} (hw : w ∈ StairSchedule.exclusiveRoles)
    (core : Resets w (Rolling1588.firstCore divide)) :
    Resets w (firstSlot hp divide).L := by
  show Resets w (StairSchedule.fieldRename (Rolling1588.placedFirstPacket divide))
  rw [fieldRename_eq]
  apply resets_rename _ (fieldMap_pre hw)
  apply resets_rename _ (sig_pre hw)
  exact resets_rename _ (pre_of_inj _ (Equiv.injective _) w (chk_shifted_fix 0 (by decide) w hw))
    core

theorem lowCommon_keeps {w : Wire} (hw : w ∈ StairSchedule.exclusiveRoles) (P : Program)
    (h : ztAll 736 45 true StairSchedule.exclusiveRoles P = true) :
    Keeps w (lowCommon P).L := by
  show Keeps w (StairSchedule.fieldRename (renameProgram Prefix1590.borrow P))
  rw [lowRename_eq]
  exact keeps_rename _ (lowMap_pre hw) (keeps_of_ztAll h (fun _ x => x) w hw)

theorem fieldCommon_keeps {w : Wire} (hw : w ∈ StairSchedule.exclusiveRoles) (P : Program)
    (h : ztAll 736 45 true StairSchedule.exclusiveRoles P = true) :
    Keeps w (common (StairSchedule.fieldRename P)).L := by
  show Keeps w (StairSchedule.fieldRename P)
  rw [fieldRename_eq]
  exact keeps_rename _ (fieldMap_pre hw) (keeps_of_ztAll h (fun _ x => x) w hw)

theorem group_keeps {w : Wire} (hw : w ∈ StairSchedule.exclusiveRoles) (divide : Bool)
    (d first count : Nat) (hd : d ∈ [0, 13, 22, 30, 36, 41, 43, 44]) (hr : first + count ≤ 102) :
    Keeps w (groupSlot hp divide d first count).L :=
  groupSlot_keeps hp divide d first count hr hw (half_keeps_at divide d hd w hw)

end ECDSAAdd.Entrant.StairField13V3Clean

end
end Merge_StairField13V3CleanSteps_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairField13V3CleanExit_at_StairSideA` -/
section Merge_StairField13V3CleanExit_at_StairSideA

/-!
# Field 13 on v3: the 44 roles at the multiplication cuts 1 .. 24 (LT29)

One small lemma per piece step (bounded heartbeats each), then the chain.
-/

section

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 400000

namespace ECDSAAdd.Entrant.StairField13V3Clean

open ECDSAAdd Arithmetic Challenge MappedCompressed
open StairField13V3

/-! ## The multiplication kernel: roles zero at cuts 1 .. 24 -/





/-- Generic (no concrete program in sight): a fixed point of `F` in `S` is
zero wherever `S.map F` is clean.  Converting at the `ZeroAt` / `CutClean`
level keeps the unifier away from `State.basis (run …)` (a projection of a
concrete run, which it would otherwise try to evaluate). -/
theorem zeroAt_of_cutClean_fix (pre : State → Prop) (X : Program) (F : Wire → Wire)
    (S : List Wire) (h : CutClean pre X (S.map F)) (w : Wire) (hw : w ∈ S) (hF : F w = w) :
    ZeroAt pre X w := by
  intro s hs m
  have := h s hs m (F w) (List.mem_map_of_mem hw)
  rwa [hF] at this


theorem hostedX_keeps {w : Wire} (hw : w ∈ StairSchedule.exclusiveRoles) :
    Keeps w [Instr.X (base 511)] := by
  have win := inWin_of_role hw
  apply keeps_of_tgt
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  subst hi
  exact wne (by left; simp only [tgt, base]; omega) win






theorem endPacket68_eq : StairConcrete.bestLoans.endPacket false 68 =
    StairEndpointLoan44.endPacket760Loan44 false := by
  show StairConcrete.endPacket false 68 = _
  unfold StairConcrete.endPacket
  rw [if_neg (show ¬(false = true) by decide), if_pos (show (68 : Nat) = 68 from rfl)]

theorem endPacket_keeps {w : Wire} (hw : w ∈ StairSchedule.exclusiveRoles) :
    Keeps w (StairSchedule.fieldRename (renameProgram Prefix1590.borrow
      (renameProgram (OB5.sig 511) (StairEndpointLoan44.endPacket760Loan44 false)))) := by
  rw [lowRename_eq]
  exact keeps_rename _ (lowMap_pre hw) (keeps_rename _ (sig_pre hw)
    (keeps_of_ztAll chk_keep_endPacket44 (fun _ x => x) w hw))






















end ECDSAAdd.Entrant.StairField13V3Clean

end
end Merge_StairField13V3CleanExit_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairField13V3Clean_at_StairSideA` -/
section Merge_StairField13V3Clean_at_StairSideA

/-!
# Field 13 on v3: `EntryClean` and `ExitClean` (LT29)

The role halves of LT25's `StairField13V3Fresh.EntryClean` / `ExitClean k`
are proved on the kernel preconditions.  After each logical first phase the
44 exclusive roles are zero (`phaseRoles_clean`, `phaseRolesX_clean`: record
walk stages); afterwards every logical piece up to the last cut keeps them
zero or resets them by measurement (`Keeps` / `Resets`, from the kernel
checks `chk_*` and the group structure lemmas of `StairField13V3CleanGroups`).

What remains are the host halves (future payload `sLetter`s written by the
first phase and by the codec rows): reachable-state facts of the logical
kernel (field-2 row invariants), taken as the explicit named hypotheses
`EntryHostsClean` / `ExitHostsClean k`.
-/

section

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 400000

namespace ECDSAAdd.Entrant.StairField13V3Clean

open ECDSAAdd Arithmetic Challenge MappedCompressed
open StairField13V3

/-! ## Remaining named hypotheses (host halves; field-2 row invariants) -/



theorem drop_sub (d : Nat) : ∀ w ∈ StairSchedule.exclusiveRoles.drop d,
    w ∈ StairSchedule.exclusiveRoles := fun _ hw => List.mem_of_mem_drop hw

/-! ## The two theorems -/




end ECDSAAdd.Entrant.StairField13V3Clean

end
end Merge_StairField13V3Clean_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairField13V3CleanHosts_at_StairSideA` -/
section Merge_StairField13V3CleanHosts_at_StairSideA

/-!
# Field 13 on v3: the host halves of `EntryClean` / `ExitClean` (LT29)

The hosts of a hosted slot are future payload letters of the live row
(`StairPhysicalLayout.hosts B`; `hosts 87` for both first packets).  At every
row cut of the LOGICAL `bestLoans` kernel they are zero, because the field-2 /
field-7 coupled chain (LT21's record plans, LT32's loan transport) relates the
logical state there to the record state by a side condition `C i` which, for
LT21's concrete plans (`Cv (rowBudget i)`: the stored compact checkpoint
`cmpBits B x` on `futurePayload B`), forces those letters to `0`
(`HostsSide`, `hostsSide_cv`).

Proof shape: the chain of LT32's `chainL_of_plan` / `chainXL_of_plan`, cut
after each prefix (`ech*`, `xch*`), and the cut programs of LT25's piece lists
are exactly those prefixes (`ecut*`, `xcut*`, by rewriting with per-piece `rfl`
facts; no concrete program is ever evaluated).

Result (`entryClean_of_planH`, `exitClean_of_planH`): `EntryClean` /
`∀ k, ExitClean k` from the same two record plans that close fields 2 and 7
(bundled with their `HostsSide` fact) and the half-loan interface `half760`.
-/

section

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 400000

namespace ECDSAAdd.Entrant.StairField13V3Clean

open ECDSAAdd Arithmetic Challenge MappedCompressed
open StairField13V3
open StairField2V3Couple StairField2V3Entry StairField2V3ExitPlan StairLoanField7Transport

/-! ## Hosts and the field-2 side conditions -/

/-- The side conditions of a field-2 plan force the hosts of the row
(`rowBudget i`) to zero on the selected (logical-kernel) side. -/
def HostsSide (C : Fin 6 → BasisState → BasisState → Prop) : Prop :=
  ∀ (i : Fin 6) (a b : BasisState), C i a b →
    ∀ r ∈ StairPhysicalLayout.hosts (StairField2V3Delta.rowBudget i),
      a (StairOuterPlacement.fieldPlace r) = false

theorem registerBasis_out (bits : List Wire) (v : Nat) (r : Wire) (h : r ∉ bits) :
    StairCodec.registerBasis bits v r = false := by
  show (if bits.idxOf r < bits.length then v.testBit (bits.idxOf r) else false) = false
  rw [List.idxOf_eq_length h]
  simp

/-- The hosts are future payload letters outside the rest word, so the stored
compact checkpoint is `0` on them. -/
theorem hosts_cmp (B : Nat) (hB : B ∈ StairPhysicalLayout.budgets) (x : Nat) (r : Wire)
    (hr : r ∈ StairPhysicalLayout.hosts B) :
    r ∈ StairPhysicalLayout.futurePayload B ∧ StairField2V3Seg.cmpBits B x r = false := by
  obtain ⟨nd, sub, -⟩ := StairPhysicalLayout.rest_hosts_fit B hB
  have hm : r ∈ StairPhysicalLayout.restSites B ++ StairPhysicalLayout.hosts B :=
    List.mem_append_right _ hr
  refine ⟨sub r hm, ?_⟩
  have out : r ∉ StairPhysicalLayout.restSites B := by
    intro h
    exact (List.nodup_append.mp nd).2.2 r h r hr rfl
  have out1 : r ∉ StairField2V3Seg.restLetters B := fun h => out (List.mem_append_left _ h)
  have out2 : r ∉ StairCodec.reg (StairPhysicalLayout.physicalLayout B).A
      (StairCodec.bitWidth B) := fun h => out (List.mem_append_right _ h)
  have h1 : ∀ v, StairCodec.registerBasis (StairField2V3Seg.restLetters B) v r = false :=
    fun v => registerBasis_out _ v _ out1
  have h2 : ∀ v, StairCodec.registerBasis
      (StairCodec.reg (StairPhysicalLayout.physicalLayout B).A (StairCodec.bitWidth B)) v r = false :=
    fun v => registerBasis_out _ v _ out2
  unfold StairField2V3Seg.cmpBits
  simp only [h1, h2, Bool.or_false]

theorem rowBudget_mem : ∀ i : Fin 6, StairField2V3Delta.rowBudget i ∈ StairPhysicalLayout.budgets := by
  decide

/-- Any side condition implying LT21's `Cv (rowBudget i)` forces the hosts. -/
theorem hostsSide_of_cv (C : Fin 6 → BasisState → BasisState → Prop)
    (h : ∀ i a b, C i a b → StairField2V3Seg.Cv (StairField2V3Delta.rowBudget i) a b) :
    HostsSide C := by
  intro i a b hc r hr
  obtain ⟨x, origin, -, hv⟩ := h i a b hc
  obtain ⟨hf, hz⟩ := hosts_cmp _ (rowBudget_mem i) x r hr
  rw [(hv r hf).2, hz]

/-- LT21's concrete side conditions (`EntryPlanV3c.toV3b`: `C i := Cv (rowBudget i)`). -/
theorem hostsSide_cv : HostsSide (fun i => StairField2V3Seg.Cv (StairField2V3Delta.rowBudget i)) :=
  hostsSide_of_cv _ (fun _ _ _ h => h)

theorem lowMap_fieldPlace (r : Wire) : lowMap r = StairOuterPlacement.fieldPlace r := rfl

theorem hosts_low (C : Fin 6 → BasisState → BasisState → Prop) (hC : HostsSide C) (i : Fin 6)
    (B : Nat) (hB : B = StairField2V3Delta.rowBudget i) :
    ∀ a b, C i a b → ∀ q ∈ (StairPhysicalLayout.hosts B).map lowMap, a q = false := by
  subst hB
  intro a b h q hq
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
  rw [lowMap_fieldPlace]
  exact hC i a b h r hr

theorem hosts87_field (C : Fin 6 → BasisState → BasisState → Prop) (hC : HostsSide C) :
    ∀ a b, C 0 a b → ∀ q ∈ (StairPhysicalLayout.hosts 87).map fieldMap, a q = false := by
  intro a b h q hq
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
  have e : fieldMap r = StairOuterPlacement.fieldPlace r := by
    show fieldMap r = fieldMap (Prefix1590.borrow r)
    rw [chk_hosts87_borrow r hr]
  rw [e]
  exact hC 0 a b h r hr

theorem hp_group (dv : Bool) (d f c : Nat) (hd : d ≠ 44) :
    hp.group dv d f c = StairV3Primitives.groupHosts d := by
  show (if d = 44 then [] else StairV3Primitives.groupHosts d) = _
  rw [if_neg hd]


/-- At a loaned depth the hosts are the row's payload hosts followed by `poolHosts`. -/
theorem hp_group_loaned (dv : Bool) (d f c : Nat) (hd : d ≠ 44) (h0 : d ≠ 0) (h43 : d ≠ 43) :
    hp.group dv d f c = StairPhysicalLayout.hosts (StairV3Primitives.budgetOfDeficit d) ++
      StairV3Primitives.poolHosts := by
  rw [hp_group dv d f c hd]
  show (if d = 0 then _ else if d = 43 then _ else _) = _
  rw [if_neg h0, if_neg h43]


theorem hp_group_row (dv : Bool) (d f c B : Nat) (hd : d ≠ 44) (h0 : d ≠ 0) (h43 : d ≠ 43)
    (hB : StairV3Primitives.budgetOfDeficit d = B) :
    hp.group dv d f c = StairPhysicalLayout.hosts B ++ StairV3Primitives.poolHosts := by
  rw [hp_group_loaned dv d f c hd h0 h43, hB]



/-- The terminal group (loan depth 43) is hosted on `poolHosts` alone. -/
theorem hp_group43 (dv : Bool) (f c : Nat) :
    hp.group dv 43 f c = StairV3Primitives.poolHosts := rfl

theorem hp_first (dv : Bool) : hp.firstPacket dv = StairPhysicalLayout.hosts 87 := rfl

/-! ## Generic extraction: a coupled prefix gives a cut fact -/



/-! ## Division: the logical prefixes and the coupled chain cut after each -/

theorem cut_zero (ps : List Piece) : cut ps 0 = [] := rfl








section EntryChain














end EntryChain


/-! ## Multiplication: the logical prefixes and the coupled chain cut after each -/


theorem liftF_append (a b : Program) : liftF (a ++ b) = liftF a ++ liftF b := by
  unfold liftF
  rw [rename_append', fieldRename_append]




theorem unprefix_sub : wires (StairSchedule.fieldRename FourScratchWindow.unprefix) ⊆ wires lowTail := by
  unfold lowTail
  rw [fieldRename_append, wires_append]
  exact fun q hq => Finset.mem_union_left _ hq


section ExitChain









end ExitChain


/-! ## The deliverables -/







end ECDSAAdd.Entrant.StairField13V3Clean

end
end Merge_StairField13V3CleanHosts_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairField13V3CleanHostsR_at_StairSideA` -/
section Merge_StairField13V3CleanHostsR_at_StairSideA

/-!
# Field 13 on v3: the host halves from the plans that are actually open (LT29)

* Division: `entryHostsClean_of_rest` — `EntryHostsClean` from the integrator's
  `StairEntryOpen.EntryRest` (its plan has LT21's concrete side conditions
  `Cv (rowBudget i)`, so `HostsSide` holds by `hostsSide_cv`).
* Multiplication: `exitHostsClean_of_planR` — `ExitHostsClean k` from LT43's plans with
  reachability `∀ x, ExitPlanR checkpointPrimitives k x`.  The chain is LT43's
  `chain_of_planR` with the loaned groups, cut after each prefix; the reverse-segment
  steps of the plan are moved to the loaned reference prefixes by
  `StairLoanExitReachX.reachX_*`.

No concrete program is evaluated.
-/

section

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 400000

namespace ECDSAAdd.Entrant.StairField13V3Clean

open ECDSAAdd Arithmetic Challenge MappedCompressed
open StairField13V3
open StairField2V3Couple StairField2V3Entry StairField2V3ExitPlan StairLoanField7Transport
open StairField2V3Delta StairField2V3ExitPlanR StairLoanExitReachX

/-! ## Division -/



/-! ## Multiplication: hosts from the pinned side condition -/

theorem hostsX_low (x B : Nat) (i : Fin 6) (hB : B = rowBudget i) :
    ∀ a b, CvX x B a b → ∀ q ∈ (StairPhysicalLayout.hosts B).map lowMap, a q = false := by
  subst hB
  intro a b h
  exact hosts_low _ hostsSide_cv i _ rfl a b (cvX_cv x _ a b h)

theorem hostsX_87 (x : Nat) :
    ∀ a b, CvX x 87 a b → ∀ q ∈ (StairPhysicalLayout.hosts 87).map fieldMap, a q = false := by
  intro a b h
  exact hosts87_field _ hostsSide_cv a b (cvX_cv x 87 a b h)


/-! ## Multiplication: the coupled chain with loaned groups, cut after each prefix -/














/-! ## Deliverables in the final shapes -/



end ECDSAAdd.Entrant.StairField13V3Clean

end
end Merge_StairField13V3CleanHostsR_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairField13V3CleanHostsRR_at_StairSideA` -/
section Merge_StairField13V3CleanHostsRR_at_StairSideA

/-!
# Field 13 on v3: the division host halves from the PINNED division plans (LT43g)

LT29's `entryHostsClean_of` / `entryHostsClean_of_rest` consume LT21's unpinned
`EntryPlan` (side conditions `Cv`).  Field 2's division side is closed in the pinned
form `∀ x, EntryPlanR cp x` (side conditions `CvX x B`, reachability from
`EntryPreX x`).  This file is the mechanical port, mirroring LT29's
`exitHostsClean_of_planR`: the pinned chain with the loaned groups, cut after each
prefix (`ern*`), and `CvX x B → Cv B` for the host facts (`hostsX_low`, `hostsX_87`).

No concrete program is evaluated.
-/

section

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 400000

namespace ECDSAAdd.Entrant.StairField13V3Clean

open ECDSAAdd Arithmetic Challenge MappedCompressed
open StairField13V3
open StairField2V3Couple StairField2V3Entry StairLoanField7Transport
open StairField2V3Delta StairField2V3ExitPlanR StairField2V3EntryPlanR StairLoanField7RR

/-- Pinned division pre-relation. -/
abbrev EPreX (x : Nat) : State → State → Prop := fun s t => EntryPreX x s ∧ s = t



section EntryChainR













end EntryChainR



end ECDSAAdd.Entrant.StairField13V3Clean

end
end Merge_StairField13V3CleanHostsRR_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairSemanticFinal_at_StairSideA` -/
section Merge_StairSemanticFinal_at_StairSideA

/-!
# Field 8 `semantic_composition` for the hosted `concreteAssembly` (LT11)

The outer caller chain of the record (`FlagExit.genericN`, the point block
under `FlagTop.rho`, `AboveFieldPointDevelop.middle`, `finiteBorrow`, the
`Wrapper5.U` wrapper) is reused unchanged: the hosted program differs from the
record program only in the two kernels, and every caller theorem sees a kernel
only through the kernel-generic transfers of `StairCallerDomain`.

Compared with LT6's `StairCallerMiddle.semantic_composition_of_field`, whose
placement premise `wires K ⊆ OB5Support.logicalSites` excludes the record's
omitted bank `base 515..716` (and therefore fails for the slack hosts
`base 515..582` and the codec scratch of the current host plan), the premise
here is the support of the hosted kernels in `callerDomain` (the 2,314 shared
point labels plus the generic control and the scalar selectors), which is the
exact injectivity domain of the record placement on shared labels.

Main results (namespace `ECDSAAdd.Entrant.StairSemanticFinal`):
* `semantic_composition_of_supportD` / `semantic_composition_final`
  (from `StairCertificate.HostReplaySpec concreteAssembly`, field 13);
* the premises `EntrySupportD` / `ExitSupportD` are stated directly on the
  hosted kernels `StairHostsSchedule.entryKernel/exitKernel checkpointPrimitives
  hostPlan` (proved for CANON v3 in `StairCallerV3Kernel`).
-/

section

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.StairSemanticFinal

open ECDSAAdd Arithmetic Challenge

attribute [local irreducible] run wires toffoliCount measurementCount gateSlots GatePhysical

/-! ## Generic and point block (LT6's `StairCallerBlock`, caller domain) -/

section Generic
open Arithmetic RecordedQuantum MeasuredCodec5 Baselines Secp256k1 ControlledPointLayout
  InputSentinel CompressedPointDialog CompressedAllocation CompressedFieldSupport
  EntryFuse EntryFuseFinite ExitFusionResearch FrontierEntry1591Callers BalancedField
  Challenge ParityCarry FlagEntry ParityFinalBothInverse23Out ParityEven ParityUniform
open FlagExit
open ParityXExitInverse23Kernel ParityStageBothInverse23 A161Generic ParityXEntry




end Generic

section Block
open Arithmetic RecordedQuantum MeasuredCodec5 Baselines Secp256k1 ControlledPointLayout
  InputSentinel CompressedPointDialog CompressedAllocation CompressedFieldSupport
  EntryFuse EntryFuseFinite ExitFusionResearch FrontierEntry1591Callers BalancedField
  Challenge ParityCarry FlagEntry ParityFinalBothInverse23Out FlagTop FlagExit OutFlag ParityEven
  ParityUniform FlagTop2
open ControlGenericPointDevelop





end Block

/-! ## The caller's control wire is untouched by the hosted kernels -/

section Control
open Arithmetic Challenge Secp256k1 Baselines ControlledPointLayout
attribute [local irreducible] layout




end Control

section Parked
open Arithmetic RecordedQuantum MeasuredCodec5 Baselines Secp256k1 ControlledPointLayout
  InputSentinel CompressedPointDialog CompressedAllocation CompressedFieldSupport
  EntryFuse EntryFuseFinite ExitFusionResearch FrontierEntry1591Callers BalancedField
  Challenge ParityCarry FlagEntry ParityFinalBothInverse23Out FlagTop FlagExit OutFlag ParityEven
  ParityUniform FlagTop2
open ControlGenericPointDevelop
attribute [local irreducible] layout


end Parked

end ECDSAAdd.Entrant.StairSemanticFinal

namespace ECDSAAdd.Entrant.AboveFieldTagDevelop.LT11Final
open Arithmetic Challenge Secp256k1 Baselines ControlledPointLayout InputSentinel FlagTop FlagExit
  FlagTop2 ParityEven ControlGenericPointDevelop ControlPointEncodingDevelop
open StairSemanticFinal
attribute [local irreducible] layout run wires


end ECDSAAdd.Entrant.AboveFieldTagDevelop.LT11Final

namespace ECDSAAdd.Entrant.AboveFieldPointDevelop.LT11Final
open ControlPointEncodingDevelop
open Arithmetic Challenge Secp256k1 Baselines ControlledPointLayout InputSentinel FlagTop FlagExit
  FlagTop2 ParityEven ControlGenericPointDevelop
open StairSemanticFinal AboveFieldTagDevelop.LT11Final
attribute [local irreducible] layout run wires




set_option maxHeartbeats 8000000 in
/-- Complete-state replay is stable under an injective wire permutation. -/
theorem rename_replayD (U : Equiv.Perm Wire) (P Q : Program)
    (pre : State → Prop)
    (replay : ∀ s, pre s → ∀ fresh,
      ∃ old, run P fresh s = run Q old s) :
    ∀ s, pre (pullState U s) → ∀ fresh, ∃ old,
      run (renameProgram U P) fresh s = run (renameProgram U Q) old s := by
  intro s hs fresh
  let pulled := pullState U s
  obtain ⟨old, inner⟩ := replay pulled hs fresh
  let support := wires P ∪ wires Q
  refine ⟨old, ?_⟩
  exact ECDSAAdd.run_rename_eq_of_eq U support
    (fun a _ b _ eq => U.injective eq) P Q
    Finset.subset_union_left Finset.subset_union_right fresh old pulled s
    rfl (fun _ _ => rfl) inner


end ECDSAAdd.Entrant.AboveFieldPointDevelop.LT11Final

namespace ECDSAAdd.Entrant.StairSemanticFinal

open ECDSAAdd Arithmetic Challenge




end ECDSAAdd.Entrant.StairSemanticFinal

end
end Merge_StairSemanticFinal_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairCallerV3Kernel_at_StairSideA` -/
section Merge_StairCallerV3Kernel_at_StairSideA

/-!
# Field 8 support premises on the frozen CANON v3 program (LT11)

For the v3 program of `../CANON/Entrant_1719`
(`StairConcreteAssembly.checkpointPrimitives = StairV3Primitives.primitives`
with LT1's terminal blocks `StairTerminalV3` and fixed reverse middle segments
`StairPhysicalPrimitivesFix505.middleReverseFix`, `StairConcreteAssembly.hostPlan
= StairV3Primitives.hostPlan`, division endpoint `bestLoans.divEndpoint`),
assembled leaf by leaf from the component lemmas of `StairCallerParts`,
`StairCallerHosted`, `StairCallerSchedule`, `StairCallerV3Inputs`,
`StairCallerV3Checks` and `StairCallerEndpointCheck`:

* `entrySupportV3 : EntrySupportD`;
* `exitSupportV3 : ExitSupportD`;
* `semantic_composition_v3` — field 8 (`StairOpen.semantic_composition`) for
  the concrete assembly from field 13 (`HostReplaySpec`) alone.
-/

section

set_option autoImplicit false
set_option maxRecDepth 30000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.StairSemanticFinal

open ECDSAAdd Arithmetic Challenge
open MappedCompressed

/-! ## Host plan and roles -/

theorem budgetOfDeficit_mem (d : Nat) :
    StairV3Primitives.budgetOfDeficit d ∈ StairPhysicalLayout.budgets := by
  unfold StairV3Primitives.budgetOfDeficit
  split_ifs <;> decide


theorem poolHosts_caller : ∀ x ∈ StairV3Primitives.poolHosts, x ∈ callerDomain := by
  intro x hx
  simp only [StairV3Primitives.poolHosts, List.mem_cons, List.not_mem_nil, or_false] at hx
  subst hx
  exact base_mem_caller 720 (Or.inl (by decide))

theorem hostPlan_group_caller (divide : Bool) (d first count : Nat) :
    ∀ x ∈ StairConcreteAssembly.hostPlan.group divide d first count, x ∈ callerDomain := by
  intro x hx
  change x ∈ (if d = 44 then [] else StairV3Primitives.groupHosts d) at hx
  split_ifs at hx with h44
  · simp at hx
  · unfold StairV3Primitives.groupHosts at hx
    split_ifs at hx with h0 h43
    · exact hosts_caller 87 (by decide) x hx
    · exact poolHosts_caller x hx
    · rcases List.mem_append.mp hx with hx | hx
      · exact hosts_caller _ (budgetOfDeficit_mem d) x hx
      · exact poolHosts_caller x hx

theorem hostPlan_firstPacket_caller (divide : Bool) :
    ∀ x ∈ StairConcreteAssembly.hostPlan.firstPacket divide, x ∈ callerDomain := by
  intro x hx
  change x ∈ StairPhysicalLayout.hosts 87 at hx
  exact hosts_caller 87 (by decide) x hx

theorem exclusive_caller : ∀ r ∈ StairSchedule.exclusiveRoles, r ∈ callerDomain := by
  rw [StairSchedule.exclusiveRoles_eq]
  exact roles_drop_caller 24

theorem exclusive_drop_caller (d : Nat) :
    ∀ r ∈ StairSchedule.exclusiveRoles.drop d, r ∈ callerDomain :=
  fun r hr => exclusive_caller r (List.mem_of_mem_drop hr)

theorem hostedGroupV3_caller (divide : Bool) (d first count : Nat) (hd : d ≤ 44)
    (hfc : first + count ≤ 102) :
    wires (StairHostsSchedule.hostedGroup StairConcreteAssembly.hostPlan divide d first count) ⊆
      callerDomain := by
  unfold StairHostsSchedule.hostedGroup
  exact reboundGroups_caller _ _ divide d first count (exclusive_drop_caller d)
    (hostPlan_group_caller divide d first count) (half760Loan_caller d (by omega) divide) hfc

theorem hostedFirstPacketV3_caller (divide : Bool) :
    wires (StairLoan.rebindMany StairSchedule.exclusiveRoles
      (StairConcreteAssembly.hostPlan.firstPacket divide)
      (Rolling1588.placedFirstPacket divide)) ⊆ callerDomain :=
  rebindMany_caller _ _ _ exclusive_caller (hostPlan_firstPacket_caller divide)
    (recordFirstPacket_own divide)

/-! ## The v3 primitive provider -/







/-- LT43f: the x-word orientation of the repaired first row stays in the caller domain. -/
theorem orientX_425_own0 :
    wires (renameProgram StairV3Primitives.xRelabel (StairV3Primitives.orient 425)) ⊆
      callerDomain := by
  intro q hq
  rcases Finset.mem_union.mp (StairV3Primitives.orientX_wires _ hq) with h | h
  · exact phaseBMove_own h
  · exact orientV3_425_relabel_own h








/-! ## Segments of the v3 table -/





/-! ## Division kernel -/



/-- The flipped first-row orientation stays in the caller domain. -/
theorem orientX_425_own :
    wires (renameProgram StairV3Primitives.xRelabel (StairV3Primitives.orientFlip 425)) ⊆
      callerDomain :=
  fun _ hq => orientX_425_own0 (FlipSwap.rename_wires_sub _ _ _ (StairV3Primitives.orientFlip_wires 425) hq)

theorem entryTailSuffixV3_caller :
    wires (StairHostsSchedule.entryTailSuffix StairConcreteAssembly.hostPlan) ⊆ callerDomain := by
  unfold StairHostsSchedule.entryTailSuffix
  exact wires_sub_of_parts _ _ (wires_sub_of_parts _ _ (wires_sub_of_parts _ _
    (hostedGroupV3_caller true 43 100 2 (by omega) (by omega))
    (rename_caller _ (preserves_sig 511 (by omega)) _ divEndpointV3_own)) copyN_own)
    canon760Loan_own


theorem entryLowSuffixV3_caller :
    wires (StairHostsSchedule.entryLowSuffix StairConcreteAssembly.hostPlan) ⊆ callerDomain := by
  unfold StairHostsSchedule.entryLowSuffix
  exact wires_sub_of_parts _ _ (wires_sub_of_parts _ _ glue_own.2.2.1
    (borrow_caller _ entryTailSuffixV3_caller)) glue_own.2.2.2




/-! ## Multiplication kernel -/


theorem exitHeadPrefixV3_caller :
    wires (StairHostsSchedule.exitHeadPrefix StairConcreteAssembly.hostPlan) ⊆ callerDomain := by
  unfold StairHostsSchedule.exitHeadPrefix StairHostsSchedule.hostedEndpoint
  exact wires_sub_of_parts _ _ (wires_sub_of_parts _ _ (wires_sub_of_parts _ _
    center760Loan_own copyN_own) (placedEndPacket_caller _ false 68 multEndpointV3_own))
    (hostedGroupV3_caller false 43 100 2 (by omega) (by omega))

theorem exitLowPrefixV3_caller :
    wires (StairHostsSchedule.exitLowPrefix StairConcreteAssembly.hostPlan) ⊆ callerDomain := by
  unfold StairHostsSchedule.exitLowPrefix
  exact wires_sub_of_parts _ _ (wires_sub_of_parts _ _ glue_own.2.2.1
    (borrow_caller _ exitHeadPrefixV3_caller)) glue_own.2.2.2






end ECDSAAdd.Entrant.StairSemanticFinal

end
end Merge_StairCallerV3Kernel_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairSiteAvoidance_at_StairSideA` -/
section Merge_StairSiteAvoidance_at_StairSideA

/-!
# Field 12 (`site_avoidance`) for the CANON v3 program, parametric in the hole list

`StairCertificate.HolePlacement holes P` is LT7's parametric placement
(RV5 F4): the program stays inside the record
arena, avoids the 15 old omissions, and avoids every site of `holes`.  The main
theorem `site_avoidance` proves `∀ C, HolePlacement holes (concreteProgram C)`
for every `holes ⊆ physicalHoles` from per-piece facts:

* every piece of the literal program is listed once, together with the map
  that sends its own labels to physical wires (`U` for the finite stage,
  `UG = U ∘ swap ∘ rho` for the generic block, `kernelPlace` for kernel labels,
  `phasePlace = kernelPlace ∘ phaseHost` for the two phases, `lowPlace` for the
  un-borrowed field level, `StairPhysicalInventory.place` for the field tail);
* a piece fact is `PieceOK holes f P`: arena and old-hole freedom (`ArenaOld`)
  plus freedom of the given holes (`HolesFree`);
* the staircase pieces (all forward/reverse segments, `forwardLast`,
  `reverseLast` with the v3 terminals and the s505-fixed reverse middle, the
  parity setup and hosted X) are PROVED here for every sublist of the 44 holes;
* every other piece is a named field of `OpenPieces holes` (owners in the
  report).  `record_ok` / `rec_stage` / `rec_borrowOut` already transport the
  record's own arena and old-hole theorems to two frame pieces; the remaining
  frame extractions are pending.
-/

section

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.StairSiteAvoidance

open ECDSAAdd Arithmetic Challenge
open MappedCompressed Secp256k1 BalancedField
open StairConcreteAssembly

/-! ## Parametric placement predicates -/





theorem PieceOK.rename {holes : List Wire} {f g : Wire → Wire} {P : Program}
    (h : PieceOK holes (fun x => f (g x)) P) : PieceOK holes f (renameProgram g P) := by
  refine ⟨?_, ?_⟩ <;> intro x hx <;> rw [renameProgram_support, Finset.mem_image] at hx <;>
    obtain ⟨y, hy, rfl⟩ := hx
  · exact h.1 y hy
  · exact h.2 y hy

theorem pieceOK_nil (holes : List Wire) (f : Wire → Wire) : PieceOK holes f [] := by
  refine ⟨?_, ?_⟩ <;> intro x hx <;> simp [wires] at hx

/-- A good site (LT13's `Good`, at the physical level) is fine for every sublist
of the 44 holes. -/
theorem pieceOK_of_good {holes : List Wire}
    (hsub : ∀ q ∈ holes, q ∈ StairPhysicalInventory.physicalHoles)
    {f : Wire → Wire} {P : Program}
    (h : ∀ x ∈ wires P, f x ∈ StairHoleSupport.recordArena ∧
      f x ∉ StairHoleSupport.oldHoles ∧ f x ∉ StairPhysicalInventory.physicalHoles) :
    PieceOK holes f P := by
  refine ⟨fun x hx => ⟨(h x hx).1, (h x hx).2.1⟩, fun x hx hh => ?_⟩
  exact (h x hx).2.2 (hsub _ hh)

theorem holePlacement_of_ok {holes : List Wire} {P : Program}
    (h : PieceOK holes (fun x => x) P) : StairCertificate.HolePlacement holes P := by
  refine ⟨?_, ?_, ?_⟩
  · apply Finset.union_subset FiniteHostStack.io_support_original
    intro q hq
    exact List.mem_toFinset.mpr (h.1 q hq).1
  · intro q hq hw
    exact (h.1 q hw).2 hq
  · intro q hq hw
    exact h.2 q hw hq

/-! ## Iterative site checker (no deep `wires` recursion in the kernel) -/








/-- Good physical site against the 44 new holes (fast list form). -/
def goodNat (q : Wire) : Bool :=
  decide (q ∈ StairPhysicalLayout.arenaNat) && decide (q ∉ StairPhysicalLayout.oldHolesNat) &&
    decide (q ∉ StairPhysicalLayout.newHolesNat)

theorem goodNat_spec {q : Wire} (h : goodNat q = true) :
    q ∈ StairHoleSupport.recordArena ∧ q ∉ StairHoleSupport.oldHoles ∧
      q ∉ StairPhysicalInventory.physicalHoles := by
  rw [StairPhysicalLayout.recordArena_eq, StairPhysicalLayout.oldHoles_eq,
    StairPhysicalLayout.physicalHoles_eq_nat]
  simp only [goodNat, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem ok_of_all {holes : List Wire}
    (hsub : ∀ q ∈ holes, q ∈ StairPhysicalInventory.physicalHoles)
    {f : Wire → Wire} {P : Program} (h : allSites (fun x => goodNat (f x)) P = true) :
    PieceOK holes f P :=
  pieceOK_of_good hsub (fun x hx => goodNat_spec (allSites_sound h x hx))

/-! ## Physical maps of the program levels -/

/-- Finite stage (inside `Wrapper5.U`). -/
def U (q : Wire) : Wire := Wrapper5.U Baselines.layout q


/-- Kernel labels (arguments of `wireFn2`). -/
abbrev KP : Wire → Wire := StairOuterPlacement.kernelPlace


/-- Field level before `Prefix1590.borrow` (`StairSchedule.fieldRename` only). -/
def lowPlace (q : Wire) : Wire :=
  StairOuterPlacement.kernelPlace
    ((Equiv.swap FrontierEntry1591Field.work FrontierEntry1591Field.host) (HostOB5.hostSwap q))

/-- Field tail (inside `Prefix1590.borrow`): `StairPhysicalInventory.place`. -/
abbrev TP : Wire → Wire := StairPhysicalInventory.place



/-! ## The literal pieces of the v3 program -/

abbrev hp : StairHostsSchedule.HostPlan := hostPlan





/-- The scheduled hosted groups (division then multiplication). -/
def entryGroups : List (Nat × Nat × Nat) :=
  [(0, 1, 84), (13, 85, 5), (22, 90, 3), (30, 93, 3), (36, 96, 2), (41, 98, 2), (43, 100, 2)]

def exitGroups : List (Nat × Nat × Nat) :=
  [(43, 100, 2), (41, 98, 2), (36, 96, 2), (30, 93, 3), (22, 90, 3), (13, 85, 5), (0, 1, 84)]

/-! ## Named pieces still owned by other workers -/


/-! ## Staircase pieces proved here -/

section Proved

open StairPhysicalLayout StairPhysicalPrimitives StairPhysicalPrimitivesFix505

variable {holes : List Wire}

/-- Row sites are good under `TP`, hence fine for every sublist of the 44 holes. -/
theorem ok_rows (hsub : ∀ q ∈ holes, q ∈ StairPhysicalInventory.physicalHoles)
    (B : Nat) (hB : B ∈ budgets) (P : Program)
    (h : ∀ q ∈ wires P, q ∈ rowSitesL B) : PieceOK holes TP P :=
  pieceOK_of_good hsub (fun x hx => (rowSitesL_sound B hB x (h x hx)).1)

/-- The v3 orientation (LT14 `orientFull`) at a checkpoint letter uses only row sites. -/
theorem orientV3_rows : ∀ B ∈ budgets,
    ∀ q ∈ wires (StairV3Primitives.orient (startFor B)), q ∈ rowSitesL B := by
  intro B hB q hq
  obtain ⟨s1, -, -, -, -, -⟩ := budget_shape B hB
  unfold StairV3Primitives.orient StairV3Primitives.orientFull at hq
  rw [s1] at hq
  have hlen : (StairCodec.reg (physicalLayout B).S B ++ [base 512]).length =
      (StairCodec.reg (physicalLayout B).D B ++ [bSite B]).length := by
    simp [StairCodec.reg]
  have mem := List.mem_toFinset.mp (swapRegisters_wires _ _ _ hlen hq)
  exact orientFullSites_rows B hB q mem

/-! K6 (replay budget): end-packet row checks as one site pass with the row mask and a
kernel-fast `OB5.sig`, instead of `decide` over the `Finset` of wires. -/

def k6sa_sigB (i q : Nat) : Nat :=
  cond ((Nat.ble 1301 q && Nat.ble q (1044 + i)) || (Nat.ble 2069 (q + i) && Nat.ble q 1812)) (3113 - q) q

theorem k6sa_sig_eq (i q : Nat) : OB5.sig i q = k6sa_sigB i q := by
  unfold OB5.sig k6sa_sigB
  simp only [cond_eq_ite, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq]

theorem k6sa_rows (i : Nat) (P : Program) (L : List Wire)
    (h : allSites (fun x => (StairLoan.maskOf L).testBit (k6sa_sigB i x)) P = true) :
    ∀ q ∈ wires (renameProgram (OB5.sig i) P), q ∈ L := by
  intro q hq
  rw [renameProgram_support] at hq
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hq
  have t := allSites_sound h y hy
  rw [← k6sa_sig_eq] at t
  exact StairLoan.mem_of_maskOf t

/-- Packet writes and reads at the segment ends are row sites of the ending row. -/
theorem packEnd_rows :
    (∀ q ∈ wires (renameProgram (OB5.sig 450) (Rolling1588.Integer.packFirst base true 450)),
      q ∈ rowSitesL 87) ∧
    (∀ q ∈ wires (renameProgram (OB5.sig 465) (Rolling1588.Integer.packFirst base true 465)),
      q ∈ rowSitesL 62) ∧
    (∀ q ∈ wires (renameProgram (OB5.sig 480) (Rolling1588.Integer.packFirst base true 480)),
      q ∈ rowSitesL 47) ∧
    (∀ q ∈ wires (renameProgram (OB5.sig 490) (Rolling1588.Integer.packFirst base true 490)),
      q ∈ rowSitesL 32) ∧
    (∀ q ∈ wires (renameProgram (OB5.sig 500) (Rolling1588.Integer.packFirst base true 500)),
      q ∈ rowSitesL 22) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> exact k6sa_rows _ _ _ (by decide +kernel)

theorem unpackEnd_rows :
    (∀ q ∈ wires (renameProgram (OB5.sig 450) (Rolling1588.unpackAtTick true 450)),
      q ∈ rowSitesL 87) ∧
    (∀ q ∈ wires (renameProgram (OB5.sig 465) (Rolling1588.unpackAtTick true 465)),
      q ∈ rowSitesL 62) ∧
    (∀ q ∈ wires (renameProgram (OB5.sig 480) (Rolling1588.unpackAtTick true 480)),
      q ∈ rowSitesL 47) ∧
    (∀ q ∈ wires (renameProgram (OB5.sig 490) (Rolling1588.unpackAtTick true 490)),
      q ∈ rowSitesL 32) ∧
    (∀ q ∈ wires (renameProgram (OB5.sig 500) (Rolling1588.unpackAtTick true 500)),
      q ∈ rowSitesL 22) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> exact k6sa_rows _ _ _ (by decide +kernel)



theorem budget12 : (12 : Nat) ∈ budgets := by decide



theorem goodNat_of_goodB {v : Wire} (h : StairPhysicalLayout.goodB v = true) : goodNat v = true := by
  have g := StairPhysicalLayout.good_of_goodB v h
  simp only [goodNat, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨g.1, g.2.1⟩, g.2.2⟩

/-- LT44 (replay budget): a site scan may use the interval test `goodB` instead of the list
memberships of `goodNat` (≈ 4× less kernel time per placed wire). -/
theorem allSites_of_goodB {f : Wire → Wire} {P : Program}
    (h : allSites (fun x => StairPhysicalLayout.goodB (f x)) P = true) :
    allSites (fun x => goodNat (f x)) P = true := by
  unfold allSites at h ⊢
  rw [List.all_eq_true] at h ⊢
  intro i hi
  rw [List.all_eq_true]
  intro x hx
  exact goodNat_of_goodB (List.all_eq_true.mp (h i hi) x hx)

/-- K6 (replay budget): `goodB` with the old-omission list membership as a `Nat.beq` chain. -/
def k6sa_oldB (v : Nat) : Bool :=
  Nat.ble 4833 v && (Nat.beq v 5515 || Nat.beq v 5915 || Nat.beq v 4881 || Nat.beq v 4880 ||
    Nat.beq v 4882 || Nat.beq v 5655 || Nat.beq v 4885 || Nat.beq v 5400 || Nat.beq v 5401 ||
    Nat.beq v 4884 || Nat.beq v 4883 || Nat.beq v 4833 || Nat.beq v 4834 || Nat.beq v 4875 ||
    Nat.beq v 9815)

theorem k6sa_old_eq (v : Nat) : StairPhysicalLayout.oldHolesNat.contains v = k6sa_oldB v := by
  rw [Bool.eq_iff_iff]
  simp only [StairPhysicalLayout.oldHolesNat, k6sa_oldB, List.contains_cons, List.contains_nil,
    Bool.or_false, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Nat.ble_eq, Nat.beq_eq, or_assoc]
  constructor
  · intro h
    refine ⟨?_, h⟩
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> (subst h; decide)
  · intro h
    exact h.2

def k6sa_goodB (v : Nat) : Bool :=
  StairPhysicalLayout.arenaB v && !(k6sa_oldB v) && !(StairPhysicalLayout.newB v)

theorem k6sa_goodB_eq (v : Nat) : StairPhysicalLayout.goodB v = k6sa_goodB v := by
  unfold StairPhysicalLayout.goodB k6sa_goodB
  rw [k6sa_old_eq]

/-- LT46 (replay budget): decided on the closed-form `kernelPlace`
(`StairPlaceFast.kernelPlace_eqB`; 32 s → ≈ 3 s). -/
private theorem parityControls_good :
    FrontierEntry1591Field.controls.all (fun q => StairPhysicalLayout.goodB (KP q)) = true := by
  have fast : FrontierEntry1591Field.controls.all
      (fun q => StairPhysicalLayout.goodB (StairPlaceFast.kernelPlaceB q)) = true := by
    -- K6 (replay budget): the old-omission list test as a `Nat.beq` chain
    have eB : (fun q : Wire => StairPhysicalLayout.goodB (StairPlaceFast.kernelPlaceB q)) =
        (fun q => k6sa_goodB (StairPlaceFast.kernelPlaceB q)) :=
      funext (fun q => k6sa_goodB_eq _)
    rw [eB]
    decide +kernel
  have e : (fun q : Wire => StairPhysicalLayout.goodB (KP q)) =
      (fun q => StairPhysicalLayout.goodB (StairPlaceFast.kernelPlaceB q)) :=
    funext (fun q => by rw [show KP q = StairOuterPlacement.kernelPlace q from rfl,
      StairPlaceFast.kernelPlace_eqB])
  rw [e]
  exact fast

private theorem parityHost_good :
    StairPhysicalLayout.goodB (KP FrontierEntry1591Field.host) = true := by
  decide +kernel

/-- Parity setup and hosted X (kernel level, record programs).  LT44 (replay budget): the 816
controls are placed once each and the host once (was 2 × 816 placements with list
membership: 130 s → ≈ 35 s). -/
theorem paritySetup_all : allSites (fun x => goodNat (KP x)) StairSchedule.paritySetup = true := by
  unfold allSites StairSchedule.paritySetup ParityHost5.setup
  rw [List.all_eq_true]
  intro i hi
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hi
  have hc := goodNat_of_goodB (List.all_eq_true.mp parityControls_good q hq)
  have hh := goodNat_of_goodB parityHost_good
  simp only [instrWs, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨hc, hh⟩

theorem hostedX_all : allSites (fun x => goodNat (KP x)) StairSchedule.hostedX = true := by
  decide +kernel


end Proved

/-! ## Record frame: arena and old-hole freedom from the record's own theorems -/

section RecordFrame





section
variable {cx cy : Fp} (hc : curve.toAffine.Nonsingular cx cy)





end


end RecordFrame

/-! ## Composition along the literal program -/

section Composition

variable {holes : List Wire}

theorem ok_phase {X : Program} (h : PieceOK holes PP X) :
    PieceOK holes KP (renameProgram Rolling1588Lifetime.phaseHost X) :=
  PieceOK.rename h

theorem ok_field {X : Program} (h : PieceOK holes lowPlace X) :
    PieceOK holes KP (StairSchedule.fieldRename X) := by
  unfold StairSchedule.fieldRename StairSchedule.parityRename
  exact PieceOK.rename (PieceOK.rename h)

theorem ok_borrow {X : Program} (h : PieceOK holes TP X) :
    PieceOK holes lowPlace (renameProgram Prefix1590.borrow X) :=
  PieceOK.rename h



theorem ok_wrapper {X : Program} (h : PieceOK holes U X) :
    PieceOK holes (fun x => x) (renameProgram (Wrapper5.U Baselines.layout) X) :=
  PieceOK.rename h








end Composition

end ECDSAAdd.Entrant.StairSiteAvoidance

end
end Merge_StairSiteAvoidance_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairSitePieces_at_StairSideA` -/
section Merge_StairSitePieces_at_StairSideA

/-!
# Field 12: closing the pieces that touch none of the holes

The three small record pieces below (four-scratch clear/unprefix, `copyN`) touch
none of the 44 new holes, are inside the arena and avoid the 15 old omissions.  Each fact is a
`decide +kernel` run of the iterative checker `allSites` over the piece's
instruction list (no `wires` Finset recursion), so it holds for every
`holes ⊆ physicalHoles`.  `OpenPiecesRest holes` is `OpenPieces holes` without
these fields, and `site_avoidance_rest` / `site_avoidance40_rest` are the field-12
theorems with only the remaining named hypotheses.
-/

section

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

namespace ECDSAAdd.Entrant.StairSiteAvoidance

open ECDSAAdd Arithmetic Challenge
open MappedCompressed Secp256k1 BalancedField
open StairConcreteAssembly

/-! K6 (replay budget): the three scans on the closed-form placements (`kernelPlaceB`,
`outerPlaceB`) and a `Nat.beq` form of the old-omission test. -/

def k6sp_oldB (v : Nat) : Bool :=
  Nat.ble 4833 v && (Nat.beq v 5515 || Nat.beq v 5915 || Nat.beq v 4881 || Nat.beq v 4880 ||
    Nat.beq v 4882 || Nat.beq v 5655 || Nat.beq v 4885 || Nat.beq v 5400 || Nat.beq v 5401 ||
    Nat.beq v 4884 || Nat.beq v 4883 || Nat.beq v 4833 || Nat.beq v 4834 || Nat.beq v 4875 ||
    Nat.beq v 9815)

theorem k6sp_old_eq (v : Nat) : StairPhysicalLayout.oldHolesNat.contains v = k6sp_oldB v := by
  rw [Bool.eq_iff_iff]
  simp only [StairPhysicalLayout.oldHolesNat, k6sp_oldB, List.contains_cons, List.contains_nil,
    Bool.or_false, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Nat.ble_eq, Nat.beq_eq, or_assoc]
  constructor
  · intro h
    refine ⟨?_, h⟩
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> (subst h; decide)
  · intro h
    exact h.2

def k6sp_goodB (v : Nat) : Bool :=
  StairPhysicalLayout.arenaB v && !(k6sp_oldB v) && !(StairPhysicalLayout.newB v)

theorem k6sp_goodB_eq (v : Nat) : StairPhysicalLayout.goodB v = k6sp_goodB v := by
  unfold StairPhysicalLayout.goodB k6sp_goodB
  rw [k6sp_old_eq]

def k6sp_lowB (q : Nat) : Nat :=
  StairPlaceFast.kernelPlaceB (StairPlaceFast.swB 1813 1559
    (StairPlaceFast.swB 2426 1558 (StairPlaceFast.swB 2425 527 q)))

theorem k6sp_low_eq (q : Nat) : StairPhysicalLayout.goodB (lowPlace q) = k6sp_goodB (k6sp_lowB q) := by
  unfold lowPlace k6sp_lowB
  rw [StairPlaceFast.kernelPlace_eqB, StairPlaceFast.hostSwap_eqB, StairPlaceFast.swap_eq_sw,
    ← StairPlaceFast.swB_eq, k6sp_goodB_eq]
  rfl

theorem k6sp_low_all {P : Program} (h : allSites (fun x => k6sp_goodB (k6sp_lowB x)) P = true) :
    allSites (fun x => goodNat (lowPlace x)) P = true := by
  apply allSites_of_goodB
  have e : (fun x => StairPhysicalLayout.goodB (lowPlace x)) = fun x => k6sp_goodB (k6sp_lowB x) :=
    funext k6sp_low_eq
  rw [e]
  exact h

theorem scratchClear_all :
    allSites (fun x => goodNat (lowPlace x)) FourScratchWindow.clearProgram = true :=
  k6sp_low_all (by decide +kernel)

theorem scratchUnprefix_all :
    allSites (fun x => goodNat (lowPlace x)) FourScratchWindow.unprefix = true :=
  k6sp_low_all (by decide +kernel)

theorem copyN_all : allSites (fun x => goodNat (TP x)) HalfFieldOB5.copyN = true := by
  -- LT44 (replay budget): interval test instead of list membership (was 21 s)
  apply allSites_of_goodB
  have e : (fun x => StairPhysicalLayout.goodB (TP x)) =
      fun x => k6sp_goodB (StairPlaceFast.outerPlaceB x) :=
    funext (fun x => by rw [show TP x = StairPlaceFast.outerPlaceB x from
      StairPlaceFast.outerPlace_eqB x, k6sp_goodB_eq])
  rw [e]
  decide +kernel





end ECDSAAdd.Entrant.StairSiteAvoidance

end
end Merge_StairSitePieces_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairSiteEasyCore_at_StairSideA` -/
section Merge_StairSiteEasyCore_at_StairSideA

/-!
# Field 12 on CANON 1945, easy pieces: a fast checker for the 39-hole list (LT35)

`Good39 q` is an interval test (no list walks except the 15 old omissions):
`q` is in the record arena, is not an old omission and is not one of the
39 holes `poolWire 725 .. 759, 761 .. 764 = 4840 .. 4874, 4876 .. 4879`.
`good39_spec` turns it into the three facts that `PieceOK holes39` needs.

Two ways to close a piece `PieceOK holes39 f P`:
* `ok39_of_cover`: a support lemma `∀ x ∈ wires P, x ∈ S` for a small
  (duplicate-free) list `S`, plus one `decide +kernel` of `∀ x ∈ S, Good39 (f x)`;
* `ok39_of_all`: an iterative per-instruction check (small programs only).
-/

section

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

namespace ECDSAAdd.Entrant.StairSiteEasy

open ECDSAAdd Arithmetic Challenge
open MappedCompressed Secp256k1 BalancedField
open StairConcreteAssembly StairSiteAvoidance StairPhysicalLayout




instance instDecArena39 (q : Nat) : Decidable (Arena39 q) := by
  unfold Arena39; infer_instance

instance instDecHole39 (q : Nat) : Decidable (Hole39 q) := by
  unfold Hole39; infer_instance

instance instDecGood39 (q : Nat) : Decidable (Good39 q) := by
  unfold Good39; infer_instance






/-- Support list + one check over the list. -/
theorem ok39_of_cover {f : Wire → Wire} {P : Program} (S : List Wire)
    (hS : ∀ x ∈ wires P, x ∈ S) (hc : ∀ x ∈ S, Good39 (f x)) :
    PieceOK StairCertificate.holes39 f P :=
  ok39_of_good (fun x hx => hc x (hS x hx))




/-! ## LT46: kernel-fast checks on the closed-form placements -/




/-- Support list + one check over the list, on a kernel-fast form `g` of `f`. -/
theorem ok39_of_allB {f : Wire → Wire} {P : Program} (g : Nat → Nat) (hg : ∀ x, f x = g x)
    (h : allSites (fun x => good39B (g x)) P = true) :
    PieceOK StairCertificate.holes39 f P :=
  ok39_of_good (fun x hx => by rw [hg]; exact good39_of_B (allSites_sound h x hx))

/-- Support list + one check over the list, on a kernel-fast form `g` of `f`. -/
theorem good39_of_listB {f : Wire → Wire} (g : Nat → Nat) (hg : ∀ x, f x = g x) {S : List Wire}
    (h : S.all (fun x => good39B (g x)) = true) : ∀ x ∈ S, Good39 (f x) :=
  fun x hx => by rw [hg]; exact good39_of_B (List.all_eq_true.mp h x hx)

theorem U_fast (x : Wire) : U x = StairPlaceFast.uB x := StairPlaceFast.U_eqB x






/-! ## K4-B (replay budget): `ppList_good` / `tpList_good` by intervals

On every interval below the closed-form placement is affine (all literal exchanges are the
identity, `pwB` is one interval shift), so goodness is proved symbolically; only the ~20
exceptional labels are evaluated. -/




theorem kbFP {x : Nat} (h : (17 ≤ x ∧ x < 527) ∨ (528 ≤ x ∧ x < 784) ∨ (785 ≤ x ∧ x < 1558) ∨
    (1560 ≤ x ∧ x < 1813) ∨ (1814 ≤ x ∧ x < 2425)) : StairPlaceFast.fieldPlaceB x = x := by
  unfold StairPlaceFast.fieldPlaceB
  rw [kbSw_id (show x ≠ 784 by omega) (show x ≠ 16 by omega),
    kbSw_id (show x ≠ 2425 by omega) (show x ≠ 527 by omega),
    kbSw_id (show x ≠ 2426 by omega) (show x ≠ 1558 by omega),
    kbSw_id (show x ≠ 1813 by omega) (show x ≠ 1559 by omega)]















theorem kbTP1 (x : Nat) (h1 : 17 ≤ x) (h2 : x < 527) :
    good39B (StairPlaceFast.outerPlaceB x) = true := by
  unfold StairPlaceFast.outerPlaceB StairPlaceFast.kernelPlaceB
  rw [kbFP (Or.inl ⟨by omega, by omega⟩),
    kbSw_id (show x ≠ 785 by omega) (show x ≠ 1813 by omega),
    kbPw_lo (show x - 16 < 770 by omega),
    kbKT (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  exact kbG_in (a := 4116) (b := 4626) (Or.inl ⟨by omega, by omega⟩) (by omega) (by omega)

theorem kbTP4 (x : Nat) (h1 : 786 ≤ x) (h2 : x < 1042) :
    good39B (StairPlaceFast.outerPlaceB x) = true := by
  unfold StairPlaceFast.outerPlaceB StairPlaceFast.kernelPlaceB
  rw [kbFP (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))),
    kbSw_id (show x ≠ 785 by omega) (show x ≠ 1813 by omega),
    kbPw_x (show 770 ≤ x - 16 by omega) (show x - 16 < 1026 by omega),
    kbKT (Or.inl ⟨by omega, by omega⟩)]
  exact kbG_lo (by omega)

theorem kbTP5 (x : Nat) (h1 : 1043 ≤ x) (h2 : x < 1301) :
    good39B (StairPlaceFast.outerPlaceB x) = true := by
  unfold StairPlaceFast.outerPlaceB StairPlaceFast.kernelPlaceB
  rw [kbFP (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))),
    kbSw_id (show x ≠ 785 by omega) (show x ≠ 1813 by omega),
    kbPw_mid (show 1026 ≤ x - 16 by omega) (show x - 16 < 2056 by omega),
    kbKT (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))]
  exact kbG_in (a := 4886) (b := 5144) (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))) (by omega) (by omega)

theorem kbTP7 (x : Nat) (h1 : 1560 ≤ x) (h2 : x < 1672) :
    good39B (StairPlaceFast.outerPlaceB x) = true := by
  unfold StairPlaceFast.outerPlaceB StairPlaceFast.kernelPlaceB
  rw [kbFP (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))),
    kbSw_id (show x ≠ 785 by omega) (show x ≠ 1813 by omega),
    kbPw_mid (show 1026 ≤ x - 16 by omega) (show x - 16 < 2056 by omega),
    kbKT (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))]
  exact kbG_in (a := 5403) (b := 5515) (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))) (by omega) (by omega)

theorem kbTP8 (x : Nat) (h1 : 1673 ≤ x) (h2 : x < 1812) :
    good39B (StairPlaceFast.outerPlaceB x) = true := by
  unfold StairPlaceFast.outerPlaceB StairPlaceFast.kernelPlaceB
  rw [kbFP (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))),
    kbSw_id (show x ≠ 785 by omega) (show x ≠ 1813 by omega),
    kbPw_mid (show 1026 ≤ x - 16 by omega) (show x - 16 < 2056 by omega),
    kbKT (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))]
  exact kbG_in (a := 5516) (b := 5655) (Or.inr (Or.inr (Or.inr (Or.inr (⟨by omega, by omega⟩))))) (by omega) (by omega)

theorem kbTP9 (x : Nat) (h1 : 2072 ≤ x) (h2 : x < 2328) :
    good39B (StairPlaceFast.outerPlaceB x) = true := by
  unfold StairPlaceFast.outerPlaceB StairPlaceFast.kernelPlaceB
  rw [kbFP (Or.inr (Or.inr (Or.inr (Or.inr (⟨by omega, by omega⟩))))),
    kbSw_id (show x ≠ 785 by omega) (show x ≠ 1813 by omega),
    kbPw_y (show 2056 ≤ x - 16 by omega) (show x - 16 < 2312 by omega),
    kbKT (Or.inl ⟨by omega, by omega⟩)]
  exact kbG_lo (by omega)

theorem kbTPm (x : Nat) (h1 : 2330 ≤ x) (h2 : x < 2417) :
    good39B (StairPlaceFast.outerPlaceB x) = true := by
  unfold StairPlaceFast.outerPlaceB StairPlaceFast.kernelPlaceB
  rw [kbFP (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))),
    kbSw_id (show x ≠ 785 by omega) (show x ≠ 1813 by omega),
    kbPw_meta (show 2314 ≤ x - 16 by omega) (show x - 16 ≤ 2400 by omega)]
  decide

/-! ## Good label intervals of the two placements used most (probed, then checked once) -/







/-- Labels whose field-tail placement `TP` is 39-good (intervals). -/
def TPI (x : Nat) : Prop :=
  x < 16 ∨ (17 ≤ x ∧ x < 527) ∨ (528 ≤ x ∧ x < 531) ∨ x = 733 ∨ (736 ≤ x ∧ x < 741) ∨
    x = 784 ∨ (786 ≤ x ∧ x < 1042) ∨ (1043 ≤ x ∧ x < 1301) ∨ x = 1556 ∨
    (1560 ≤ x ∧ x < 1814) ∨ (2072 ≤ x ∧ x < 2328) ∨ (2330 ≤ x ∧ x < 2417) ∨ x = 2425

instance instDecTPI (x : Nat) : Decidable (TPI x) := by
  unfold TPI; infer_instance

def tpList : List Nat :=
  List.range' 0 16 ++ List.range' 17 510 ++ [528, 529, 530, 733, 736, 737, 738, 739, 740, 784] ++
    List.range' 786 256 ++ List.range' 1043 258 ++ [1556] ++ List.range' 1560 254 ++
    List.range' 2072 256 ++ List.range' 2330 87 ++ [2425]

/-- LT46 (replay budget): decided on the closed-form field-tail placement
(`StairPlaceFast.outerPlace_eqB`; 53 s → ≈ 2.5 s).  K4-B: symbolic on the affine intervals
(`kbTP*`), only the exceptional labels are evaluated. -/
theorem tpList_good : ∀ x ∈ tpList, Good39 (TP x) := by
  have low : ∀ x, x < 16 → good39B (StairPlaceFast.outerPlaceB x) = true := by
    decide +kernel
  have key : ∀ x ∈ tpList, good39B (StairPlaceFast.outerPlaceB x) = true := by
    intro x hx
    simp only [tpList, List.mem_append, List.mem_range'_1, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    rcases hx with ((((((((hA | hB) | hC) | hD) | hE) | hF) | hG) | hH) | hI) | hJ
    · exact low x (by omega)
    · exact kbTP1 x (by omega) (by omega)
    · rcases hC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · exact kbTP4 x (by omega) (by omega)
    · exact kbTP5 x (by omega) (by omega)
    · rw [hF]
      decide
    · rcases Nat.lt_or_ge x 1672 with h | h
      · exact kbTP7 x (by omega) h
      · rcases Nat.lt_or_ge x 1673 with h' | h'
        · obtain rfl : x = 1672 := by omega
          decide
        · rcases Nat.lt_or_ge x 1812 with h'' | h''
          · exact kbTP8 x h' h''
          · have : x = 1812 ∨ x = 1813 := by omega
            rcases this with rfl | rfl <;> decide
    · exact kbTP9 x (by omega) (by omega)
    · exact kbTPm x (by omega) (by omega)
    · rw [hJ]
      decide
  intro x hx
  have h := good39_of_B (key x hx)
  rwa [← StairPlaceFast.outerPlace_eqB] at h

theorem tpi_good {x : Nat} (h : TPI x) : Good39 (TP x) := by
  apply tpList_good
  unfold TPI at h
  simp only [tpList, List.mem_append, List.mem_range'_1, List.mem_cons, List.not_mem_nil,
    or_false]
  omega

theorem ok39_of_tpi {P : Program} (h : ∀ x ∈ wires P, TPI x) :
    PieceOK StairCertificate.holes39 TP P :=
  ok39_of_good (fun x hx => tpi_good (h x hx))


end ECDSAAdd.Entrant.StairSiteEasy

end
end Merge_StairSiteEasyCore_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairSiteEasyFrameG_at_StairSideA` -/
section Merge_StairSiteEasyFrameG_at_StairSideA

/-!
# Field 12: the Y entry and exit of the generic block (LT35)

`entryYAll c` and `exitYAll c` depend on the constant only through
gate choices; the record's support lemmas put every wire in a fixed list:
`ParityUniform.entryYAll_wires` / `exitYAll_wires` into the fused Y entry / exit,
then `EntryFuse.fusedY_support` / `ExitFusionResearch.exitY_support` (the generic
wire and the Y recovery layout, 772 distinct wires).  The list is checked once
against `Good39 ∘ UG`; no program is evaluated.  (`entryXNew`: `StairSiteEasyFrameX`.)
-/

section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace ECDSAAdd.Entrant.StairSiteEasy

open ECDSAAdd Arithmetic Challenge
open MappedCompressed Secp256k1 BalancedField
open StairConcreteAssembly StairSiteAvoidance

/-- The generic wire and the Y recovery layout. -/
def yList : List Wire :=
  Baselines.layout.core.generic :: (Baselines.layout.recoveryConstant Baselines.layout.point.y).wires


theorem yList_mem {x : Wire}
    (h : x ∈ (Baselines.layout.core.generic ::
      (Baselines.layout.recoveryConstant Baselines.layout.point.y).wires).toFinset) : x ∈ yList :=
  List.mem_toFinset.mp h

attribute [local irreducible] Baselines.layout wires



end ECDSAAdd.Entrant.StairSiteEasy

end
end Merge_StairSiteEasyFrameG_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairSiteEasyFrameU_at_StairSideA` -/
section Merge_StairSiteEasyFrameU_at_StairSideA

/-!
# Field 12: the point-dependent finite-stage pieces, affine points (LT35)

`stageNew`, `encode`, `decode` and `borrowOut` depend on the classical point only
through constants; the record's own support lemmas put every wire in a fixed
port list (`ControlStageSupportDevelop.stage_support`,
`AboveFieldTagDevelop.encoding_support`, `OutSpareDevelop.output_support`).
The port lists (≈ 780 wires) are checked once against `Good39 ∘ U`; no program
is evaluated.  `borrowOut` is the output stage under the swap
`doubleSelect ↔ pool 511`, so its list is checked through that swap
(it uses pool 723 and 724, which are not among the 39 holes).
-/

section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace ECDSAAdd.Entrant.StairSiteEasy

open ECDSAAdd Arithmetic Challenge
open MappedCompressed Secp256k1 BalancedField
open StairConcreteAssembly StairSiteAvoidance




theorem outSwap_fast (q : Wire) :
    U ((Equiv.swap Baselines.layout.doubleSelect (Baselines.layout.core.poolWire 511)) q) =
      StairPlaceFast.uB (StairPlaceFast.swB 9815 4626 q) := by
  rw [U_fast, StairPlaceFast.swap_eq_sw, StairHoleSupport.poolWire_eq 511 (by omega),
    ← StairPlaceFast.swB_eq]
  rfl





section
variable {cx cy : Fp} (hc : curve.toAffine.Nonsingular cx cy)





end

end ECDSAAdd.Entrant.StairSiteEasy

end
end Merge_StairSiteEasyFrameU_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairSiteEasyFrameX_at_StairSideA` -/
section Merge_StairSiteEasyFrameX_at_StairSideA

/-!
# Field 12: the X entry `entryXNew` (LT35)

The record's support lemma for the merged X entry (`E1QubitPlacement.merged_S`,
label list `mSites`) also covers the comparison prefix, whose carry block
`256 .. 511` contains the one label (`base 511`) that the placement sends to a
hole (pool 725).  `entryXNew` drops that prefix (the flag is read from `pk`),
so its wires lie in the smaller list `tSites` (the blocks used by the tail
`tailX`: `0 .. 257`, `770 .. 1284`, `1540 .. 1797` and `514, 721, 722, g`).
`tailX_tight` is the record's own support proof (`merged_support`) restricted to
the tail; the placed list is checked once against `Good39`.  The entry uses pool
720..724 (not among the 39 holes).  No program is evaluated.
-/

section

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.StairSiteEasy

open ECDSAAdd Arithmetic Challenge RecordedQuantum NativeFirstDirect
open MappedCompressed Secp256k1 BalancedField
open StairConcreteAssembly StairSiteAvoidance
open E1Merge E1WholeKAdd52Research

/-- The labels of the X-entry tail (no comparison carries). -/
def tSites (w : Nat → Wire) (g : Wire) : List Wire :=
  wireBlock w 0 258 ++ wireBlock w 770 515 ++ wireBlock w 1540 258 ++ [w 514, w 721, w 722, g]

theorem in_tSites (w : Nat → Wire) (g : Wire) (i : Nat)
    (hi : i < 258 ∨ (770 ≤ i ∧ i < 1285) ∨ (1540 ≤ i ∧ i < 1798) ∨ i = 514 ∨ i = 721 ∨ i = 722) :
    w i ∈ tSites w g := by
  simp only [tSites, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  rcases hi with h | h | h | h | h | h
  · exact Or.inl (Or.inl (Or.inl (List.mem_map.mpr ⟨i, by simp only [List.mem_range'_1]; omega, rfl⟩)))
  · exact Or.inl (Or.inl (Or.inr (List.mem_map.mpr ⟨i, by simp only [List.mem_range'_1]; omega, rfl⟩)))
  · exact Or.inl (Or.inr (List.mem_map.mpr ⟨i, by simp only [List.mem_range'_1]; omega, rfl⟩))
  · subst h; exact Or.inr (Or.inl rfl)
  · subst h; exact Or.inr (Or.inr (Or.inl rfl))
  · subst h; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))

theorem blk_tSites (w : Nat → Wire) (g : Wire) (a n : Nat)
    (h : a + n ≤ 258 ∨ (770 ≤ a ∧ a + n ≤ 1285) ∨ (1540 ≤ a ∧ a + n ≤ 1798)) :
    ∀ q ∈ wireBlock w a n, q ∈ tSites w g := by
  intro q hq
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
  simp only [List.mem_range'_1] at hi
  exact in_tSites w g i (by omega)

theorem g_tSites (w : Nat → Wire) (g : Wire) : g ∈ tSites w g := by simp [tSites]

theorem tl_sub (w : Nat → Wire) (g : Wire) (l : List Wire) (h : ∀ q ∈ l, q ∈ tSites w g) :
    l.toFinset ⊆ (tSites w g).toFinset := by
  intro q hq; exact List.mem_toFinset.mpr (h q (List.mem_toFinset.mp hq))

theorem tgate_sub (w : Nat → Wire) (g : Wire) (i : Instr) (h : ∀ q ∈ i.wires, q ∈ tSites w g) :
    wires [i] ⊆ (tSites w g).toFinset := by
  intro q hq
  simp only [wires, Finset.union_empty] at hq
  exact List.mem_toFinset.mpr (h q hq)



/-- The placed tail labels. -/
def xList : List Wire := tSites base (base 2400)





/-! K4-B (replay budget): `xList_good` by affine intervals.  On each interval of the x-tail labels
every literal exchange of `e1B` / `kernelPlaceB` is the identity and `pwB` is one interval shift,
so goodness is proved symbolically; only a dozen exceptional labels are evaluated. -/

theorem kbXSw_id {a b q : Nat} (h1 : q ≠ a) (h2 : q ≠ b) : StairPlaceFast.swB a b q = q := by
  simp only [StairPlaceFast.swB, cond_eq_ite, Nat.beq_eq, if_neg h1, if_neg h2]

theorem kbXKT {w : Nat} (h : (2 ≤ w ∧ w < 4112) ∨ (4114 ≤ w ∧ w < 4799) ∨ (4833 ≤ w ∧ w < 5515) ∨
    (5516 ≤ w ∧ w < 5655) ∨ (5656 ≤ w ∧ w < 9814)) :
    StairPlaceFast.swB 4799 4832 (StairPlaceFast.swB 9815 0 (StairPlaceFast.swB 9815 5655
      (StairPlaceFast.swB 4112 4799 (StairPlaceFast.swB 4113 9814 (StairPlaceFast.swB 4799 4832
        (StairPlaceFast.swB 1 5515 w)))))) = w := by
  have h0 : w ≠ 0 := by omega
  have h1 : w ≠ 1 := by omega
  have h2 : w ≠ 4112 := by omega
  have h3 : w ≠ 4113 := by omega
  have h4 : w ≠ 4799 := by omega
  have h5 : w ≠ 4832 := by omega
  have h6 : w ≠ 5515 := by omega
  have h7 : w ≠ 5655 := by omega
  have h8 : w ≠ 9814 := by omega
  have h9 : w ≠ 9815 := by omega
  rw [kbXSw_id h1 h6, kbXSw_id h4 h5, kbXSw_id h3 h8, kbXSw_id h2 h4, kbXSw_id h9 h7,
    kbXSw_id h9 h0, kbXSw_id h4 h5]

theorem kbXE1 {x : Nat} (h : x < 527 ∨ (786 ≤ x ∧ x < 1042) ∨ (1043 ≤ x ∧ x < 1557) ∨
    (1559 ≤ x ∧ x < 1813)) : e1B x = x := by
  unfold e1B
  rw [kbXSw_id (show x ≠ 527 by omega) (show x ≠ 741 by omega),
    kbXSw_id (show x ≠ 737 by omega) (show x ≠ 739 by omega),
    kbXSw_id (show x ≠ 738 by omega) (show x ≠ 740 by omega),
    kbXSw_id (show x ≠ 1813 by omega) (show x ≠ 527 by omega),
    kbXSw_id (show x ≠ 1042 by omega) (show x ≠ 737 by omega),
    kbXSw_id (show x ≠ 1557 by omega) (show x ≠ 738 by omega),
    kbXSw_id (show x ≠ 1558 by omega) (show x ≠ 736 by omega)]

theorem kbXPw_lo {i : Nat} (h : i < 770) : StairPlaceFast.pwB i = 4115 + i := by
  unfold StairPlaceFast.pwB
  simp only [cond_eq_ite, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]
  split_ifs <;> omega

theorem kbXPw_x {i : Nat} (h1 : 770 ≤ i) (h2 : i < 1026) : StairPlaceFast.pwB i = i - 768 := by
  unfold StairPlaceFast.pwB
  simp only [cond_eq_ite, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]
  split_ifs <;> omega

theorem kbXPw_mid {i : Nat} (h1 : 1026 ≤ i) (h2 : i < 2056) :
    StairPlaceFast.pwB i = 4115 + (i - 256) := by
  unfold StairPlaceFast.pwB
  simp only [cond_eq_ite, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]
  split_ifs <;> omega

theorem kbXG_lo {w : Nat} (h : w ≤ 513) : good39B w = true := by
  simp only [good39B, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
    ne_eq, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq]
  omega

theorem kbXG_in {w a b : Nat} (hab : (4115 ≤ a ∧ b ≤ 4630) ∨ (4886 ≤ a ∧ b ≤ 5144) ∨
    (5402 ≤ a ∧ b ≤ 5515) ∨ (5516 ≤ a ∧ b ≤ 5655)) (h1 : a ≤ w) (h2 : w < b) :
    good39B w = true := by
  simp only [good39B, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
    ne_eq, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq]
  omega


theorem kbXI1 (i : Nat) (h1 : 0 ≤ i) (h2 : i < 258) :
    good39B (StairPlaceFast.kernelPlaceB (e1B (base i))) = true := by
  show good39B (StairPlaceFast.kernelPlaceB (e1B (i + 16))) = true
  rw [kbXE1 (Or.inl (by omega))]
  unfold StairPlaceFast.kernelPlaceB
  rw [kbXSw_id (show i + 16 ≠ 785 by omega) (show i + 16 ≠ 1813 by omega),
    show i + 16 - 16 = i by omega, kbXPw_lo (show i < 770 by omega), kbXKT (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  exact kbXG_in (a := 4115) (b := 4373) (Or.inl ⟨by omega, by omega⟩) (by omega) (by omega)

theorem kbXI2 (i : Nat) (h1 : 770 ≤ i) (h2 : i < 1026) :
    good39B (StairPlaceFast.kernelPlaceB (e1B (base i))) = true := by
  show good39B (StairPlaceFast.kernelPlaceB (e1B (i + 16))) = true
  rw [kbXE1 (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  unfold StairPlaceFast.kernelPlaceB
  rw [kbXSw_id (show i + 16 ≠ 785 by omega) (show i + 16 ≠ 1813 by omega),
    show i + 16 - 16 = i by omega, kbXPw_x (show 770 ≤ i by omega) (show i < 1026 by omega), kbXKT (Or.inl ⟨by omega, by omega⟩)]
  exact kbXG_lo (by omega)

theorem kbXI3 (i : Nat) (h1 : 1027 ≤ i) (h2 : i < 1285) :
    good39B (StairPlaceFast.kernelPlaceB (e1B (base i))) = true := by
  show good39B (StairPlaceFast.kernelPlaceB (e1B (i + 16))) = true
  rw [kbXE1 (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))]
  unfold StairPlaceFast.kernelPlaceB
  rw [kbXSw_id (show i + 16 ≠ 785 by omega) (show i + 16 ≠ 1813 by omega),
    show i + 16 - 16 = i by omega, kbXPw_mid (show 1026 ≤ i by omega) (show i < 2056 by omega), kbXKT (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))]
  exact kbXG_in (a := 4886) (b := 5144) (Or.inr (Or.inl ⟨by omega, by omega⟩)) (by omega) (by omega)

theorem kbXI4 (i : Nat) (h1 : 1543 ≤ i) (h2 : i < 1656) :
    good39B (StairPlaceFast.kernelPlaceB (e1B (base i))) = true := by
  show good39B (StairPlaceFast.kernelPlaceB (e1B (i + 16))) = true
  rw [kbXE1 (Or.inr (Or.inr (Or.inr (⟨by omega, by omega⟩))))]
  unfold StairPlaceFast.kernelPlaceB
  rw [kbXSw_id (show i + 16 ≠ 785 by omega) (show i + 16 ≠ 1813 by omega),
    show i + 16 - 16 = i by omega, kbXPw_mid (show 1026 ≤ i by omega) (show i < 2056 by omega), kbXKT (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))]
  exact kbXG_in (a := 5402) (b := 5515) (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))) (by omega) (by omega)

theorem kbXI5 (i : Nat) (h1 : 1657 ≤ i) (h2 : i < 1796) :
    good39B (StairPlaceFast.kernelPlaceB (e1B (base i))) = true := by
  show good39B (StairPlaceFast.kernelPlaceB (e1B (i + 16))) = true
  rw [kbXE1 (Or.inr (Or.inr (Or.inr (⟨by omega, by omega⟩))))]
  unfold StairPlaceFast.kernelPlaceB
  rw [kbXSw_id (show i + 16 ≠ 785 by omega) (show i + 16 ≠ 1813 by omega),
    show i + 16 - 16 = i by omega, kbXPw_mid (show 1026 ≤ i by omega) (show i < 2056 by omega), kbXKT (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))]
  exact kbXG_in (a := 5516) (b := 5655) (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))) (by omega) (by omega)







end ECDSAAdd.Entrant.StairSiteEasy

end
end Merge_StairSiteEasyFrameX_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairSiteEasyFrameZ_at_StairSideA` -/
section Merge_StairSiteEasyFrameZ_at_StairSideA

/-!
# Field 12: the finite-stage pieces at the point at infinity (LT35)

The program is empty at the point at infinity, but the piece facts are stated for
every point.
LT50 (replay budget): the test runs on the closed-form `U` (`StairPlaceFast.uB`): 51 → 44 s;
the rest is the evaluation of the zero-point programs themselves.
K4 (replay budget, 46 s → < 0.3 s): `stageNew`, `borrowOut`, `encode`, `decode` at `Point.zero` are
no longer evaluated.  The record's support lemmas (`ControlStageSupportDevelop.stage_support`,
`OutSpareDevelop.output_support`) assume a valid comparison triple, which fails at the zero
point (its two compared words coincide), but their proofs only use the pivot bounds
`r1, r2 < 256` and `idx ⊆ range 256`, which hold for every triple.  The `z0_` copies below
are those proofs with the validity hypothesis replaced by these unconditional bounds; the
zero-point pieces then reuse the port-list checks of `StairSiteEasyFrameU` (`encode` / `decode`: the
record's `ControlPointEncodingDevelop.normalize_support` chain, same treatment).
-/

section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

namespace ECDSAAdd.Entrant.InputSentinel
open Arithmetic RecordedQuantum MeasuredCodec5 Baselines Challenge

/-- K4: the pivot search always returns a bit below 256. -/
theorem z0_getD_lt (o : Option Nat) (h : ∀ i, o = some i → i < 256) : o.getD 0 < 256 := by
  cases o with
  | none => simp
  | some i => exact h i rfl








end ECDSAAdd.Entrant.InputSentinel

namespace ECDSAAdd.Entrant.OutputOpt
open Arithmetic Challenge RecordedQuantum MeasuredCodec5 Baselines InputSentinel Secp256k1 ControlledPointLayout


end ECDSAAdd.Entrant.OutputOpt

namespace ECDSAAdd.Entrant.ZeroFill
open Arithmetic
open InputSentinel ParityEven






end ECDSAAdd.Entrant.ZeroFill

namespace ECDSAAdd.Entrant.OutFlag
open Arithmetic Challenge RecordedQuantum MeasuredCodec5 Baselines InputSentinel Secp256k1 ControlledPointLayout
  ZeroFill OutputOpt ParityEven


end ECDSAAdd.Entrant.OutFlag

namespace ECDSAAdd.Entrant.OutSpareDevelop
open Arithmetic Challenge Secp256k1 Baselines ControlledPointLayout InputSentinel
  CompressedPointDialog FlagTop FlagTop2 FlagEntry OutFlag
attribute [local irreducible] layout wires


end ECDSAAdd.Entrant.OutSpareDevelop

namespace ECDSAAdd.Entrant.ControlStageSupportDevelop
open Arithmetic Challenge Secp256k1 Baselines ControlledPointLayout InputSentinel
 CompressedPointDialog FlagTop FlagEntry ZeroFill
attribute [local irreducible] layout wires


end ECDSAAdd.Entrant.ControlStageSupportDevelop

namespace ECDSAAdd.Entrant.ControlPointEncodingDevelop
open Arithmetic Challenge Secp256k1 Baselines ControlledPointLayout InputSentinel ControlMarkerDevelop
attribute [local irreducible] layout wires run



end ECDSAAdd.Entrant.ControlPointEncodingDevelop

namespace ECDSAAdd.Entrant.AboveFieldTagDevelop
open Arithmetic Challenge Secp256k1 Baselines ControlledPointLayout InputSentinel ControlPointEncodingDevelop
attribute [local irreducible] layout run wires


end ECDSAAdd.Entrant.AboveFieldTagDevelop

end

section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace ECDSAAdd.Entrant.StairSiteEasy

open ECDSAAdd Arithmetic Challenge
open MappedCompressed Secp256k1 BalancedField
open StairConcreteAssembly StairSiteAvoidance

/-! K4: the covering steps are stated for a variable program, so that no closed
zero-point program meets the elaborator's unifier (a closed `x ∈ wires P` hypothesis makes it
evaluate `wires P`). -/

theorem z0_cover {P : Program} {S : List Wire} (h : wires P ⊆ S.toFinset)
    (hc : ∀ x ∈ S, Good39 (U x)) : PieceOK StairCertificate.holes39 U P :=
  ok39_of_cover S (fun _ hx => List.mem_toFinset.mp (h hx)) hc









end ECDSAAdd.Entrant.StairSiteEasy

end
end Merge_StairSiteEasyFrameZ_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairSiteEasyGroupsBase_at_StairSideA` -/
section Merge_StairSiteEasyGroupsBase_at_StairSideA

/-!
# Field 12 on CANON 1945: the 14 hosted packet groups (LT35)

`hostedGroup hp divide d first count = rebindMany (exclusiveRoles.drop d) hosts P`
with `P = renameProgram (OB5.sig 511) (StairGroups.groups divide d first count)`.

* `rebind_mem`: a label of a rebound program is a host, or a label of `P`
  that is not a rebound role (hosts fresh: LT25's `hostPlan_group_fresh`).
* A label of `P` is `Mj j z = OB5.sig 511 (shifted (Placement5.pi j) z)` for a
  packet `j ∈ [first, first + count)` and a label `z` of `basePacket divide d j`.
* `basePacket_tgt`: for `1 ≤ j < 102` and `d ≤ 44`, every such label avoids the
  loaned roles `exclusiveRoles.take d` and is a role or `TPI`.  The packet's
  fixed parts (`onPacket` blocks, `selW`, the loan-window gates) are checked by
  small tables; the five loaned halves use LT9's `half760Loan_support760`
  (a loaned half uses only record half760 labels and avoids
  `StairLoan.retiredRoles.take d = exclusiveRoles.take d`) and a table of the
  record half labels (each placed half label is a fixed role or a non-role `TPI`
  label).  The packet map `Mj j` equals the fixed map `M0` except on six labels
  (`pi_eq_pi0`), so the big tables do not depend on `j`.
* Hence every label of the hosted group is a host or a non-role label of `P`,
  i.e. `TPI`, and `tpList_good` finishes.
-/

section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

namespace ECDSAAdd.Entrant.StairSiteEasy

open ECDSAAdd Arithmetic RecordedQuantum Challenge
open MappedCompressed Secp256k1 BalancedField
open StairConcreteAssembly StairSiteAvoidance

/-! ## Rebinding -/

theorem rebind_mem : ∀ (rs hs : List Wire) (P : Program),
    (∀ h ∈ hs, h ∉ wires P) → (∀ r ∈ rs, r ∉ hs) → rs.Nodup → hs.Nodup →
    rs.length ≤ hs.length →
    ∀ x ∈ wires (StairLoan.rebindMany rs hs P), x ∈ hs ∨ (x ∈ wires P ∧ x ∉ rs)
  | [], hs, P, _, _, _, _, _, x, hx => by
      right
      simp only [StairLoan.rebindMany] at hx
      exact ⟨hx, by simp⟩
  | _ :: _, [], _, _, _, _, _, hlen, _, _ => by simp at hlen
  | r :: rs, h :: hs, P, fresh, disj, nr, nh, hlen, x, hx => by
      simp only [StairLoan.rebindMany] at hx
      rw [renameProgram_support] at hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      have nr' := List.nodup_cons.mp nr
      have nh' := List.nodup_cons.mp nh
      have dr := disj r (List.mem_cons_self ..)
      have rh : r ≠ h := fun e => dr (e ▸ List.mem_cons_self ..)
      have rhs : r ∉ hs := fun m => dr (List.mem_cons_of_mem _ m)
      have ih := rebind_mem rs hs P (fun q hq => fresh q (List.mem_cons_of_mem _ hq))
        (fun q hq m => disj q (List.mem_cons_of_mem _ hq) (List.mem_cons_of_mem _ m))
        nr'.2 nh'.2 (by simp at hlen; omega) y hy
      rcases ih with hyh | ⟨hyP, hyr⟩
      · left
        have y1 : y ≠ r := fun e => rhs (e ▸ hyh)
        have y2 : y ≠ h := fun e => nh'.1 (e ▸ hyh)
        rw [Equiv.swap_apply_of_ne_of_ne y1 y2]
        exact List.mem_cons_of_mem _ hyh
      · by_cases e1 : y = r
        · left
          rw [e1, Equiv.swap_apply_left]
          exact List.mem_cons_self ..
        · by_cases e2 : y = h
          · exact absurd (e2 ▸ hyP) (fresh h (List.mem_cons_self ..))
          · right
            rw [Equiv.swap_apply_of_ne_of_ne e1 e2]
            refine ⟨hyP, ?_⟩
            intro m
            rcases List.mem_cons.mp m with m | m
            · exact e1 m
            · exact hyr m

/-! ## Packet sequences -/

theorem seq_mem (fw : Bool) (p : Nat → Program) : ∀ (n j : Nat) (x : Wire),
    x ∈ wires (PacketSequence.program fw p j n) → ∃ i, j ≤ i ∧ i < j + n ∧ x ∈ wires (p i)
  | 0, j, x, h => by simp [PacketSequence.program, wires] at h
  | n + 1, j, x, h => by
      have ih := seq_mem fw p n (j + 1) x
      cases fw <;>
        simp only [PacketSequence.program, Bool.false_eq_true, if_false, if_true, wires_append,
          Finset.mem_union] at h
      · rcases h with h | h
        · obtain ⟨i, h1, h2, h3⟩ := ih h
          exact ⟨i, by omega, by omega, h3⟩
        · exact ⟨j, le_refl _, by omega, h⟩
      · rcases h with h | h
        · exact ⟨j, le_refl _, by omega, h⟩
        · obtain ⟨i, h1, h2, h3⟩ := ih h
          exact ⟨i, by omega, by omega, h3⟩

/-! ## Per-packet label conditions -/

/-- Placement of a base-packet label of packet `j` inside the placed group. -/
def Mj (j : Nat) (z : Wire) : Wire := OB5.sig 511 (shifted (Placement5.pi j) z)

/-- A good non-role group label. -/
def GC (y : Wire) : Prop := y ∉ StairSchedule.exclusiveRoles ∧ TPI y

instance instDecGC (y : Wire) : Decidable (GC y) := by
  unfold GC; infer_instance

/-- The target property of a piece of packet `j` at deficit `d`. -/
def Tgt (d j : Nat) (P : Program) : Prop :=
  ∀ z ∈ wires P, Mj j z ∉ StairSchedule.exclusiveRoles.take d ∧
    (Mj j z ∈ StairSchedule.exclusiveRoles ∨ TPI (Mj j z))

theorem tgt_append {d j : Nat} {P Q : Program} : Tgt d j (P ++ Q) ↔ Tgt d j P ∧ Tgt d j Q := by
  unfold Tgt
  constructor
  · intro h
    exact ⟨fun z hz => h z (by rw [wires_append]; exact Finset.mem_union_left _ hz),
      fun z hz => h z (by rw [wires_append]; exact Finset.mem_union_right _ hz)⟩
  · intro h z hz
    rw [wires_append, Finset.mem_union] at hz
    rcases hz with hz | hz
    · exact h.1 z hz
    · exact h.2 z hz


/-! ## Dedup'd label sets of the packet-independent pieces (probed, each checked once) -/

/-- Fixed per-packet labels: the two history-letter selectors, the two window letters,
the shared selector `base 2409` and the packet carry. -/
def fixedL (j : Nat) : List Wire :=
  [Rolling1588.s j 3, Rolling1588.s j 4, Rolling1588.g j 3, Rolling1588.g j 4, base 2409]

/-- Labels of `FrontierSW1591.swapBody`. -/
def SwI (z : Nat) : Prop := (786 ≤ z ∧ z < 1042) ∨ (2072 ≤ z ∧ z < 2328) ∨ z = 2425

instance instDecSwI (z : Nat) : Decidable (SwI z) := by unfold SwI; infer_instance

def swList : List Wire := List.range' 786 256 ++ List.range' 2072 256 ++ [2425]

theorem swI_mem {z : Nat} (h : SwI z) : z ∈ swList := by
  unfold SwI at h
  simp only [swList, List.mem_append, List.mem_range'_1, List.mem_cons, List.not_mem_nil,
    or_false]
  omega

theorem swapBody_in : ∀ z ∈ wires FrontierSW1591.swapBody, SwI z := by
  have h : allSites (fun z => decide (SwI z)) FrontierSW1591.swapBody = true := by
    decide +kernel
  exact fun z hz => of_decide_eq_true (allSites_sound h z hz)

/-- Labels of the record half `R2Life760.half760` (both directions). -/
def HalfI (h : Nat) : Prop :=
  (528 ≤ h ∧ h < 776) ∨ (777 ≤ h ∧ h < 781) ∨ h = 784 ∨ (786 ≤ h ∧ h < 1042) ∨ h = 1043 ∨
    h = 1556 ∨ h = 1813 ∨ (2072 ≤ h ∧ h < 2328) ∨ h = 2425

instance instDecHalfI (h : Nat) : Decidable (HalfI h) := by unfold HalfI; infer_instance

def half760L : List Wire :=
  List.range' 528 248 ++ List.range' 777 4 ++ [784] ++ List.range' 786 256 ++
    [1043, 1556, 1813] ++ List.range' 2072 256 ++ [2425]

theorem halfI_mem {h : Nat} (hh : HalfI h) : h ∈ half760L := by
  unfold HalfI at hh
  simp only [half760L, List.mem_append, List.mem_range'_1, List.mem_cons, List.not_mem_nil,
    or_false]
  omega

attribute [local irreducible] ECDSAAdd.wires OwnQ6Core5.kernel in
/-- LT45 (replay budget): structural instead of two kernel passes over the record half
(210 s): the record's layout support `R2Life760.half760_support` /
`OwnQ6Core5.support` minus the record's omission lemmas
`Q6EndpointOmissions.kernel_free` (labels `765, 766, 767, 1026, 1541, 2312`) and the
retired label `760`. -/
theorem half760_in (divide : Bool) : ∀ h ∈ wires (R2Life760.half760 divide), HalfI h := by
  intro h hh
  obtain ⟨h760, hold⟩ := Finset.mem_erase.mp (R2Life760.half760_support divide hh)
  have hw := Q6EndpointCell.ports_widths base (base 2409)
  have split : h = base 2409 ∨
      h ∈ wires (OwnQ6Core5.kernel divide (Q6EndpointCell.ports base (base 2409))) := by
    rw [Q6EndpointCell.half, OwnQ6Core5.half, wires_append, wires_append, Finset.mem_union,
      Finset.mem_union] at hold
    have one : ∀ s : Wire, h ∈ wires [Instr.X s] → h = s := by
      intro s hs
      simpa [wires, Instr.wires] using hs
    rcases hold with (hx | hk) | hx
    · exact Or.inl (one _ hx)
    · exact Or.inr hk
    · exact Or.inl (one _ hx)
  have sgn : HalfI (base 2409) := by decide
  rcases split with rfl | hk
  · exact sgn
  · have hp := (Q6EndpointCell.mem_ports_wires base (base 2409) h).mp
      (List.mem_toFinset.mp (OwnQ6Core5.support divide _ hw hk))
    rcases List.mem_cons.mp hp with rfl | hm
    · exact sgn
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hm
      have fr : ∀ k ∈ [1541, 1026, 2312, 766, 765, 767], i ≠ k := fun k hk' e =>
        Q6EndpointOmissions.kernel_free divide k hk' (e ▸ hk)
      have n1 := fr 1541 (by decide)
      have n2 := fr 1026 (by decide)
      have n3 := fr 2312 (by decide)
      have n4 := fr 766 (by decide)
      have n5 := fr 765 (by decide)
      have n6 := fr 767 (by decide)
      have n7 : i ≠ 760 := fun e => h760 (e ▸ rfl)
      simp only [Q6EndpointCell.ids, List.mem_append, List.mem_cons, List.mem_range'_1,
        List.not_mem_nil, or_false] at hi
      have hb : base i = i + 16 := rfl
      rw [hb]
      unfold HalfI
      omega

theorem small_code (X : Program) (hX : allSites (fun z => decide (z < 10)) X = true) :
    ∀ z ∈ wires X, z ∈ List.range 10 :=
  fun z hz => List.mem_range.mpr (of_decide_eq_true (allSites_sound hX z hz))

/-- Placed half label `h` of the window `(j, a)`. -/
def halfPlace (j a : Nat) (h : Wire) : Wire :=
  Mj j (Equiv.swap (Rolling1588.packetCarry j) (Rolling1588.g j a)
    (Equiv.swap (base 719) (Rolling1588.s j 2) h))

/-- The half-label condition. -/
def HC (j a : Nat) (h : Wire) : Prop :=
  (h ∈ StairSchedule.exclusiveRoles ∧ halfPlace j a h = h) ∨ GC (halfPlace j a h)

instance instDecHC (j a : Nat) (h : Wire) : Decidable (HC j a h) := by
  unfold HC; infer_instance

/-! ## The packet map off six special labels -/

/-- The packet-independent part of the packet placement. -/
def M0 (z : Wire) : Wire := OB5.sig 511 (shifted Placement5.pi0 z)

/-- The six labels on which `Placement5.pi j` differs from `pi0`. -/
def piSpec (j : Nat) : List Wire :=
  [base (Placement5.W (2 * j)), base (Placement5.H (2 * j)), base (Placement5.W (2 * j + 1)),
    base (Placement5.H (2 * j + 1)), base (Placement5.H 202), base (Placement5.H 203)]

theorem pi_eq_pi0 (j x : Nat) (h1 : x ≠ Placement5.W (2 * j)) (h2 : x ≠ Placement5.H (2 * j))
    (h3 : x ≠ Placement5.W (2 * j + 1)) (h4 : x ≠ Placement5.H (2 * j + 1))
    (h5 : x ≠ Placement5.H 202) (h6 : x ≠ Placement5.H 203) :
    Placement5.pi j x = Placement5.pi0 x := by
  unfold Placement5.pi
  simp only [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne h1 h2,
    Equiv.swap_apply_of_ne_of_ne h3 h4, Equiv.swap_apply_of_ne_of_ne h2 h5,
    Equiv.swap_apply_of_ne_of_ne h4 h6]

theorem Mj_eq (j z : Nat) (hz : z ∉ piSpec j) : Mj j z = M0 z := by
  simp only [piSpec, List.mem_cons, List.not_mem_nil, or_false, not_or] at hz
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hz
  unfold Mj M0
  congr 1
  show shiftedFn (Placement5.pi j) z = shiftedFn Placement5.pi0 z
  unfold shiftedFn
  split_ifs with hlt
  · rfl
  · have ne (x : Nat) (h : z ≠ base x) : z - 16 ≠ x := by
      intro e; apply h; unfold base; omega
    rw [pi_eq_pi0 j (z - 16) (ne _ h1) (ne _ h2) (ne _ h3) (ne _ h4) (ne _ h5) (ne _ h6)]

/-- Special labels of the window `(j, a)`: the two half swaps and `piSpec j`. -/
def specW (j a : Nat) : List Wire :=
  Rolling1588.packetCarry j :: Rolling1588.g j a :: base 719 :: Rolling1588.s j 2 :: piSpec j

/-- Fixed-map version of the half condition. -/
def HC0 (h : Wire) : Prop :=
  (h ∈ StairSchedule.exclusiveRoles ∧ M0 h = h) ∨ GC (M0 h)

instance instDecHC0 (h : Wire) : Decidable (HC0 h) := by
  unfold HC0; infer_instance

theorem halfPlace_eq (j a h : Nat) (hs : h ∉ specW j a) : halfPlace j a h = M0 h := by
  have hs' := hs
  simp only [specW, List.mem_cons, not_or] at hs'
  obtain ⟨n1, n2, n3, n4, hp⟩ := hs'
  unfold halfPlace
  rw [Equiv.swap_apply_of_ne_of_ne n3 n4, Equiv.swap_apply_of_ne_of_ne n1 n2]
  exact Mj_eq j h hp

end ECDSAAdd.Entrant.StairSiteEasy

end
end Merge_StairSiteEasyGroupsBase_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairSiteEasyGroupsTab_at_StairSideA` -/
section Merge_StairSiteEasyGroupsTab_at_StairSideA

/-! Kernel tables for the hosted groups (LT35); about 5,500 label checks in total. -/

section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

namespace ECDSAAdd.Entrant.StairSiteEasy

open ECDSAAdd Arithmetic RecordedQuantum Challenge
open MappedCompressed Secp256k1 BalancedField
open StairConcreteAssembly StairSiteAvoidance

/-! ### K6 (replay budget): kernel-fast forms (`cond` / `Nat.ble` / `Nat.beq`) of the label maps and
predicates of the tables, each with a small bridge lemma; the tables are decided on the fast forms. -/

theorem k6_exclusiveRoles_eq : StairSchedule.exclusiveRoles = List.range' 736 40 ++ List.range' 777 4 := by
  decide +kernel

def k6exB (y : Nat) : Bool := Nat.ble 736 y && Nat.blt y 776 || Nat.ble 777 y && Nat.blt y 781

theorem k6_ex_eq (y : Nat) : decide (y ∈ StairSchedule.exclusiveRoles) = k6exB y := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, k6_exclusiveRoles_eq]
  simp only [k6exB, List.mem_append, List.mem_range'_1, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq,
    Nat.blt_eq]

def k6TPIB (x : Nat) : Bool :=
  Nat.blt x 16 || Nat.ble 17 x && Nat.blt x 527 || Nat.ble 528 x && Nat.blt x 531 || Nat.beq x 733 ||
    Nat.ble 736 x && Nat.blt x 741 || Nat.beq x 784 || Nat.ble 786 x && Nat.blt x 1042 ||
    Nat.ble 1043 x && Nat.blt x 1301 || Nat.beq x 1556 || Nat.ble 1560 x && Nat.blt x 1814 ||
    Nat.ble 2072 x && Nat.blt x 2328 || Nat.ble 2330 x && Nat.blt x 2417 || Nat.beq x 2425

theorem k6_TPI_eq (x : Nat) : decide (TPI x) = k6TPIB x := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  unfold TPI k6TPIB
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq, or_assoc]

def k6GCB (y : Nat) : Bool := !k6exB y && k6TPIB y

theorem k6_GC_eq (y : Nat) : decide (GC y) = k6GCB y := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  unfold GC k6GCB
  simp only [Bool.and_eq_true, Bool.not_eq_true', ← k6_ex_eq, ← k6_TPI_eq, decide_eq_true_eq,
    decide_eq_false_iff_not]

def k6SwIB (z : Nat) : Bool := Nat.ble 786 z && Nat.blt z 1042 || Nat.ble 2072 z && Nat.blt z 2328 || Nat.beq z 2425

theorem k6_SwI_eq (z : Nat) : decide (SwI z) = k6SwIB z := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  unfold SwI k6SwIB
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq, or_assoc]

def k6HalfIB (h : Nat) : Bool :=
  Nat.ble 528 h && Nat.blt h 776 || Nat.ble 777 h && Nat.blt h 781 || Nat.beq h 784 ||
    Nat.ble 786 h && Nat.blt h 1042 || Nat.beq h 1043 || Nat.beq h 1556 || Nat.beq h 1813 ||
    Nat.ble 2072 h && Nat.blt h 2328 || Nat.beq h 2425

theorem k6_HalfI_eq (h : Nat) : decide (HalfI h) = k6HalfIB h := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  unfold HalfI k6HalfIB
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq, or_assoc]

def k6sigB (q : Nat) : Nat :=
  cond ((Nat.ble 1301 q && Nat.ble q 1555) || (Nat.ble 2069 (q + 511) && Nat.ble q 1812)) (3113 - q) q

theorem k6_sig_eq (q : Nat) : OB5.sig 511 q = k6sigB q := by
  unfold OB5.sig k6sigB
  simp only [cond_eq_ite, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq]

def k6pi0B (y : Nat) : Nat :=
  cond (Nat.ble 515 y && Nat.ble y 718) (1030 + 5 * ((y - 515) / 2) + 2 * ((y - 515) % 2))
    (cond (Nat.ble 1030 y && (Nat.ble y 1537 &&
        (Nat.beq ((y - 1030) % 5) 0 || Nat.beq ((y - 1030) % 5) 2)))
      (515 + (2 * ((y - 1030) / 5) + (y - 1030) % 5 / 2)) y)

theorem k6_pi0_eq (y : Nat) : Placement5.pi0 y = k6pi0B y := by
  unfold k6pi0B
  simp only [cond_eq_ite, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq]
  by_cases hw : 515 ≤ y ∧ y ≤ 718
  · rw [if_pos hw]
    have hk : y - 515 < 204 := by omega
    have e : Placement5.W (y - 515) = y := by unfold Placement5.W; omega
    have t := Placement5.pi0_W (y - 515) hk
    rw [e] at t
    rw [t]; rfl
  · rw [if_neg hw]
    by_cases hh : 1030 ≤ y ∧ y ≤ 1537 ∧ ((y - 1030) % 5 = 0 ∨ (y - 1030) % 5 = 2)
    · rw [if_pos hh]
      obtain ⟨h1, h2⟩ := Placement5.hole_recover y hh
      have t := Placement5.pi0_H _ h1
      rw [h2] at t
      rw [t]; rfl
    · rw [if_neg hh]
      exact Placement5.pi0_outside y (fun h => h.elim hw hh)

/-- `Placement5.pi j`, kernel-fast. -/
def k6piB (j y : Nat) : Nat :=
  k6pi0B (StairPlaceFast.swB (Placement5.H (2 * j + 1)) (Placement5.H 203)
    (StairPlaceFast.swB (Placement5.H (2 * j)) (Placement5.H 202)
      (StairPlaceFast.swB (Placement5.W (2 * j + 1)) (Placement5.H (2 * j + 1))
        (StairPlaceFast.swB (Placement5.W (2 * j)) (Placement5.H (2 * j)) y))))

theorem k6_pi_eq (j y : Nat) : Placement5.pi j y = k6piB j y := by
  unfold k6piB
  simp only [Placement5.pi, Equiv.trans_apply, StairPlaceFast.swap_eq_sw, ← StairPlaceFast.swB_eq,
    ← k6_pi0_eq]

/-- `Mj`, kernel-fast. -/
def k6MjB (j z : Nat) : Nat := k6sigB (cond (Nat.blt z 16) z (k6piB j (z - 16) + 16))

theorem k6_Mj_eq (j z : Nat) : Mj j z = k6MjB j z := by
  unfold Mj k6MjB
  rw [← k6_sig_eq]
  congr 1
  show shiftedFn _ z = _
  unfold shiftedFn
  rw [cond_eq_ite, ← k6_pi_eq]
  simp only [Nat.blt_eq]

/-- `M0`, kernel-fast. -/
def k6M0B (z : Nat) : Nat := k6sigB (cond (Nat.blt z 16) z (k6pi0B (z - 16) + 16))

theorem k6_M0_eq (z : Nat) : M0 z = k6M0B z := by
  unfold M0 k6M0B
  rw [← k6_sig_eq]
  congr 1
  show shiftedFn _ z = _
  unfold shiftedFn
  rw [cond_eq_ite, ← k6_pi0_eq]
  simp only [Nat.blt_eq]

def k6HC0B (h : Nat) : Bool := k6exB h && Nat.beq (k6M0B h) h || k6GCB (k6M0B h)

theorem k6_HC0_eq (h : Nat) : decide (HC0 h) = k6HC0B h := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  unfold HC0 k6HC0B
  rw [← k6_M0_eq]
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, ← k6_ex_eq, ← k6_GC_eq, decide_eq_true_eq]

def k6hpB (j a h : Nat) : Nat :=
  k6MjB j (StairPlaceFast.swB (Rolling1588.packetCarry j) (Rolling1588.g j a)
    (StairPlaceFast.swB (base 719) (Rolling1588.s j 2) h))

theorem k6_halfPlace_eq (j a h : Nat) : halfPlace j a h = k6hpB j a h := by
  unfold halfPlace k6hpB
  rw [StairPlaceFast.swap_eq_sw, StairPlaceFast.swap_eq_sw, ← StairPlaceFast.swB_eq,
    ← StairPlaceFast.swB_eq, k6_Mj_eq]

def k6HCB (j a h : Nat) : Bool := k6exB h && Nat.beq (k6hpB j a h) h || k6GCB (k6hpB j a h)

theorem k6_HC_eq (j a h : Nat) : decide (HC j a h) = k6HCB j a h := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  unfold HC k6HCB
  rw [← k6_halfPlace_eq]
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, ← k6_ex_eq, ← k6_GC_eq, decide_eq_true_eq]

def k6codeB (j z : Nat) : Nat := cond (Nat.beq (z % 2) 0) (5 * j + z / 2 + 16) (1028 + 5 * j + z / 2 + 16)

theorem k6_code_eq (j z : Nat) (hz : z < 10) :
    MeasuredCodec5.label (History5.historyMap base (5 * j)) z = k6codeB j z := by
  unfold MeasuredCodec5.label k6codeB
  rw [dif_pos hz]
  show base (History5.historyId (5 * j) ⟨z, hz⟩) = _
  unfold History5.historyId base
  simp only [cond_eq_ite, Nat.beq_eq]
  split_ifs <;> rfl

theorem k6_imp {p q : Prop} [Decidable p] [Decidable q] (h : (!decide p || decide q) = true) (hp : p) :
    q := by
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at h
  exact h.resolve_left (not_not.mpr hp)

theorem fixedTable : ∀ j ∈ List.range' 1 101, ∀ z ∈ fixedL j, GC (Mj j z) := by
  have hB : (List.range' 1 101).all (fun j => (fixedL j).all (fun z => k6GCB (k6MjB j z))) = true := by
    decide +kernel
  intro j hj z hz
  have t := List.all_eq_true.mp (List.all_eq_true.mp hB j hj) z hz
  rw [← k6_Mj_eq, ← k6_GC_eq] at t
  exact of_decide_eq_true t

theorem swTable : ∀ z ∈ swList, GC (M0 z) := by
  have hB : swList.all (fun z => k6GCB (k6M0B z)) = true := by
    decide +kernel
  intro z hz
  have t := List.all_eq_true.mp hB z hz
  rw [← k6_M0_eq, ← k6_GC_eq] at t
  exact of_decide_eq_true t

theorem swSpecTable : ∀ j ∈ List.range' 1 101, ∀ z ∈ piSpec j, SwI z → GC (Mj j z) := by
  have hB : (List.range' 1 101).all (fun j => (piSpec j).all (fun z =>
      !k6SwIB z || k6GCB (k6MjB j z))) = true := by
    decide +kernel
  intro j hj z hz hs
  have t := List.all_eq_true.mp (List.all_eq_true.mp hB j hj) z hz
  rw [← k6_Mj_eq, ← k6_GC_eq, ← k6_SwI_eq] at t
  exact k6_imp t hs

theorem codeTable : ∀ j ∈ List.range' 1 101, ∀ z ∈ List.range 10,
    GC (Mj j (MeasuredCodec5.label (History5.historyMap base (5 * j)) z)) := by
  have hB : (List.range' 1 101).all (fun j => (List.range 10).all (fun z =>
      k6GCB (k6MjB j (k6codeB j z)))) = true := by
    decide +kernel
  intro j hj z hz
  have t := List.all_eq_true.mp (List.all_eq_true.mp hB j hj) z hz
  rw [← k6_code_eq j z (List.mem_range.mp hz), ← k6_Mj_eq, ← k6_GC_eq] at t
  exact of_decide_eq_true t

theorem halfTable0 : ∀ h ∈ half760L, h ≠ base 719 → HC0 h := by
  have hB : half760L.all (fun h => Nat.beq h 735 || k6HC0B h) = true := by
    decide +kernel
  intro h hh hne
  have t := List.all_eq_true.mp hB h hh
  have e : Nat.beq h 735 = decide (h = base 719) := by
    rw [Bool.eq_iff_iff, Nat.beq_eq, decide_eq_true_iff]; rfl
  rw [← k6_HC0_eq, e] at t
  simp only [Bool.or_eq_true, decide_eq_true_eq] at t
  exact t.resolve_left hne

theorem halfSpecTable : ∀ j ∈ List.range' 1 101, ∀ a ∈ [3, 4], ∀ h ∈ specW j a,
    HalfI h → HC j a h := by
  have hB : (List.range' 1 101).all (fun j => [3, 4].all (fun a => (specW j a).all (fun h =>
      !k6HalfIB h || k6HCB j a h))) = true := by
    decide +kernel
  intro j hj a ha h hh hI
  have t := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hB j hj) a ha) h hh
  rw [← k6_HC_eq, ← k6_HalfI_eq] at t
  exact k6_imp t hI

end ECDSAAdd.Entrant.StairSiteEasy

end
end Merge_StairSiteEasyGroupsTab_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairSiteEasyGroups_at_StairSideA` -/
section Merge_StairSiteEasyGroups_at_StairSideA

/-!
# Field 12 on CANON 1945: the 14 hosted packet groups (LT35)

See `StairSiteEasyGroupsBase` for the method.  Labels of a hosted group are hosts
(fresh: LT25 `hostPlan_group_fresh`; `TPI` by `hostFacts`) or non-rebound labels of the
placed loaned group.  Those are `Mj j z` for a packet `j` and a label `z` of the
loaned base packet: fixed letters / `swapBody` labels (`fixedTable`), history code
images (`codeTable`), or a placed label of a loaned half, which by LT9's
`half760Loan_support760` is a record half760 label (`half760_in`) outside the loaned
roles `retiredRoles.take d = exclusiveRoles.take d` (`halfTable0`, `halfSpecTable`).
-/

section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.StairSiteEasy

open ECDSAAdd Arithmetic RecordedQuantum Challenge
open MappedCompressed Secp256k1 BalancedField
open StairConcreteAssembly StairSiteAvoidance

theorem tgt_of_list {d j : Nat} {P : Program} (L : List Wire) (hP : ∀ z ∈ wires P, z ∈ L)
    (hL : ∀ z ∈ L, GC (Mj j z)) : Tgt d j P := by
  intro z hz
  have g := hL z (hP z hz)
  exact ⟨fun m => g.1 (List.mem_of_mem_take m), Or.inr g.2⟩

theorem tgt_fixed {d j : Nat} {P : Program} (hj : j ∈ List.range' 1 101)
    (hP : ∀ z ∈ wires P, z ∈ fixedL j) : Tgt d j P :=
  tgt_of_list (fixedL j) hP (fun z hz => fixedTable j hj z hz)

theorem tgt_swapBody {d j : Nat} (hj : j ∈ List.range' 1 101) :
    Tgt d j FrontierSW1591.swapBody := by
  intro z hz
  have sw := swapBody_in z hz
  have g : GC (Mj j z) := by
    by_cases hs : z ∈ piSpec j
    · exact swSpecTable j hj z hs sw
    · rw [Mj_eq j z hs]
      exact swTable z (swI_mem sw)
  exact ⟨fun m => g.1 (List.mem_of_mem_take m), Or.inr g.2⟩

theorem tgt_onPacket {d j : Nat} {X : Program} (hj : j ∈ List.range' 1 101)
    (hX : allSites (fun z => decide (z < 10)) X = true) : Tgt d j (Rolling1588.onPacket j X) := by
  intro x hx
  unfold Rolling1588.onPacket at hx
  rw [renameProgram_support] at hx
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
  have g := codeTable j hj z (small_code X hX z hz)
  exact ⟨fun m => g.1 (List.mem_of_mem_take m), Or.inr g.2⟩

theorem retired_take (d : Nat) (hd : d ≤ 44) :
    StairLoan.retiredRoles.take d = StairSchedule.exclusiveRoles.take d := by
  have e : StairLoan.retiredRoles = StairSchedule.exclusiveRoles ++
      (List.range' 696 24).map base := by
    decide +kernel
  rw [e, List.take_append_of_le_length (by rw [StairSchedule.exclusiveRoles_length]; exact hd)]

theorem tgt_half {d j a : Nat} {divide : Bool} (hj : j ∈ List.range' 1 101) (ha : a ∈ [3, 4])
    (hd : d ≤ 44) :
    Tgt d j (renameProgram (Equiv.swap (Rolling1588.packetCarry j) (Rolling1588.g j a))
      (renameProgram (Equiv.swap (base 719) (Rolling1588.s j 2))
        (StairLoanAdapter.concreteHalf760Loan divide d))) := by
  intro z hz
  rw [renameProgram_support] at hz
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
  rw [renameProgram_support] at hy
  obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hy
  have f5 := StairLoanSupport.half760Loan_support760 d divide (by omega) hh
  rw [Finset.mem_sdiff, StairLoan.half760Loan_zero] at f5
  have hI : HalfI h := half760_in divide h f5.1
  have notTake : h ∉ StairSchedule.exclusiveRoles.take d := by
    rw [← retired_take d hd]
    exact fun m => f5.2 (List.mem_toFinset.mpr m)
  have hc : HC j a h := by
    by_cases hs : h ∈ specW j a
    · exact halfSpecTable j hj a ha h hs hI
    · have e := halfPlace_eq j a h hs
      have n719 : h ≠ base 719 := fun e => hs (by rw [e]; simp [specW])
      have t := halfTable0 h (halfI_mem hI) n719
      unfold HC
      unfold HC0 at t
      rw [e]
      exact t
  rcases hc with ⟨hr, he⟩ | g
  · change halfPlace j a h ∉ _ ∧ (halfPlace j a h ∈ _ ∨ _)
    rw [he]
    exact ⟨notTake, Or.inl hr⟩
  · exact ⟨fun m => g.1 (List.mem_of_mem_take m), Or.inr g.2⟩

theorem tgt_fixedAll {d j : Nat} {P : Program} (hj : j ∈ List.range' 1 101)
    (h : allSites (fun z => decide (z ∈ fixedL j)) P = true) : Tgt d j P :=
  tgt_fixed hj (fun z hz => of_decide_eq_true (allSites_sound h z hz))

theorem tgt_halfWindow {d j a : Nat} {divide : Bool} (hj : j ∈ List.range' 1 101)
    (ha : a ∈ [3, 4]) (hd : d ≤ 44) : Tgt d j (StairGroups.halfWindow divide d j a 2) := by
  unfold StairGroups.halfWindow ControlLoan1589.loanWindow
  rw [tgt_append, tgt_append]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · exact ⟨⟨tgt_fixedAll hj (by simp [allSites, instrWs, corrWs, fixedL]),
      tgt_half hj (by decide) hd⟩, tgt_fixedAll hj (by simp [allSites, instrWs, corrWs, fixedL])⟩
  · exact ⟨⟨tgt_fixedAll hj (by simp [allSites, instrWs, corrWs, fixedL]),
      tgt_half hj (by decide) hd⟩, tgt_fixedAll hj (by simp [allSites, instrWs, corrWs, fixedL])⟩

theorem tgt_selW {d j a : Nat} (hj : j ∈ List.range' 1 101) (ha : a ∈ [3, 4]) :
    Tgt d j (SW.selW (Rolling1588.s j a) (base 2409) FrontierSW1591.swapBody) := by
  unfold SW.selW
  rw [tgt_append, tgt_append]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · exact ⟨⟨tgt_fixedAll hj (by simp [allSites, instrWs, corrWs, fixedL]), tgt_swapBody hj⟩,
      tgt_fixedAll hj (by simp [allSites, instrWs, corrWs, fixedL])⟩
  · exact ⟨⟨tgt_fixedAll hj (by simp [allSites, instrWs, corrWs, fixedL]), tgt_swapBody hj⟩,
      tgt_fixedAll hj (by simp [allSites, instrWs, corrWs, fixedL])⟩

section
attribute [local irreducible] SW.selW Rolling1588.onPacket StairGroups.halfWindow

theorem basePacket_tgt (divide : Bool) (d j : Nat) (hj : j ∈ List.range' 1 101) (hd : d ≤ 44) :
    Tgt d j (StairGroups.basePacket divide d j) := by
  cases divide <;>
    simp only [StairGroups.basePacket, StairGroups.cell, Bool.false_eq_true, ↓reduceIte,
      tgt_append] <;>
    repeat' constructor
  all_goals first
    | exact tgt_halfWindow hj (by decide) hd
    | exact tgt_selW hj (by decide)
    | exact tgt_onPacket hj (by decide +kernel)

end


/-- Lemma P of submission 18809238: a placed group at loan depth `3 ≤ d ≤ 44` never touches
`poolHosts` (`base 720` is among the first three lent roles of every such loan). -/
theorem poolHosts_fresh (divide : Bool) (d f c : Nat) (h3 : 3 ≤ d) (hd : d ≤ 44) (hf : 1 ≤ f)
    (hfc : f + c ≤ 102) :
    ∀ q ∈ StairV3Primitives.poolHosts,
      q ∉ wires (StairSchedule.placedGroups StairConcrete.bestLoans divide d f c) := by
  intro q hq hx
  change q ∈ wires (renameProgram (OB5.sig 511) (StairGroups.groups divide d f c)) at hx
  rw [renameProgram_support] at hx
  obtain ⟨w, hw, hwq⟩ := Finset.mem_image.mp hx
  obtain ⟨j, hj1, hj2, hjw⟩ := seq_mem divide (StairGroups.packet divide d) c f w hw
  unfold StairGroups.packet at hjw
  rw [renameProgram_support] at hjw
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hjw
  have hjr : j ∈ List.range' 1 101 := List.mem_range'_1.mpr ⟨by omega, by omega⟩
  obtain ⟨nt, -⟩ := basePacket_tgt divide d j hjr hd z hz
  apply nt
  have hmj : Mj j z = q := hwq
  rw [hmj]
  have h3q : q ∈ StairSchedule.exclusiveRoles.take 3 := by
    simp only [StairV3Primitives.poolHosts, List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq
    decide
  have e : d = 3 + (d - 3) := by omega
  rw [e, List.take_add]
  exact List.mem_append_left _ h3q

/-! ## The hosted groups -/

/-- The scheduled groups (both directions use the same seven triples). -/
def schedule : List (Nat × Nat × Nat) :=
  [(0, 1, 84), (13, 85, 5), (22, 90, 3), (30, 93, 3), (36, 96, 2), (41, 98, 2), (43, 100, 2),
    (44, 100, 2)]

theorem schedule_bounds : ∀ g ∈ schedule, g.1 ≤ 44 ∧ 1 ≤ g.2.1 ∧ g.2.1 + g.2.2 ≤ 102 := by
  decide

/-- K4-B (replay budget): `TPI` with kernel-primitive tests only. -/
def kbTpiB (x : Nat) : Bool :=
  Nat.blt x 16 || (Nat.ble 17 x && Nat.blt x 527) || (Nat.ble 528 x && Nat.blt x 531) ||
    Nat.beq x 733 || (Nat.ble 736 x && Nat.blt x 741) || Nat.beq x 784 ||
    (Nat.ble 786 x && Nat.blt x 1042) || (Nat.ble 1043 x && Nat.blt x 1301) || Nat.beq x 1556 ||
    (Nat.ble 1560 x && Nat.blt x 1814) || (Nat.ble 2072 x && Nat.blt x 2328) ||
    (Nat.ble 2330 x && Nat.blt x 2417) || Nat.beq x 2425

theorem kbTpiB_tpi {x : Nat} (h : kbTpiB x = true) : TPI x := by
  unfold kbTpiB at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq] at h
  unfold TPI
  simp only [or_assoc] at h
  exact h

/-- K4-B (replay budget): the host facts of one scheduled group as one linear Boolean pass
(bit masks instead of quadratic membership / `Nodup` decisions). -/
def kbHostCheck (g : Nat × Nat × Nat) : Bool :=
  (StairSchedule.exclusiveRoles.drop g.1).all
      (fun r => !(StairLoan.maskOf (hp.group true g.1 g.2.1 g.2.2)).testBit r) &&
    StairLoan.nodupMask (StairSchedule.exclusiveRoles.drop g.1) 0 &&
    StairLoan.nodupMask (hp.group true g.1 g.2.1 g.2.2) 0 &&
    Nat.ble (StairSchedule.exclusiveRoles.drop g.1).length (hp.group true g.1 g.2.1 g.2.2).length &&
    (hp.group true g.1 g.2.1 g.2.2).all kbTpiB

/-- Host facts for the scheduled deficits (`hp.group` is direction-independent). -/
theorem hostFacts : ∀ g ∈ schedule,
    (∀ r ∈ StairSchedule.exclusiveRoles.drop g.1, r ∉ hp.group true g.1 g.2.1 g.2.2) ∧
    (StairSchedule.exclusiveRoles.drop g.1).Nodup ∧ (hp.group true g.1 g.2.1 g.2.2).Nodup ∧
    (StairSchedule.exclusiveRoles.drop g.1).length ≤ (hp.group true g.1 g.2.1 g.2.2).length ∧
    ∀ h ∈ hp.group true g.1 g.2.1 g.2.2, TPI h := by
  have hc : schedule.all kbHostCheck = true := by
    decide +kernel
  intro g hg
  have h := List.all_eq_true.mp hc g hg
  unfold kbHostCheck at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨fun r hr hm => ?_, StairLoan.nodup_of_mask _ h2, StairLoan.nodup_of_mask _ h3, h4,
    fun x hx => kbTpiB_tpi (List.all_eq_true.mp h5 x hx)⟩
  have hb := List.all_eq_true.mp h1 r hr
  rw [Bool.not_eq_true'] at hb
  exact StairLoan.not_mem_of_maskOf hb hm

theorem group_dir (divide : Bool) (d f c : Nat) :
    hp.group divide d f c = hp.group true d f c := rfl

end ECDSAAdd.Entrant.StairSiteEasy

section
namespace ECDSAAdd.Entrant.StairField13V3Fresh
open ECDSAAdd Arithmetic Challenge
open MappedCompressed Secp256k1 BalancedField
attribute [local irreducible] run wires
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

-- Placed after `StairSiteEasy.poolHosts_fresh`, which the loaned groups' pool host needs.
/-- The concrete plan's group hosts are fresh for their own logical group, at
every scheduled deficit below 44. -/
theorem hostPlan_group_fresh (divide : Bool) (d f c : Nat)
    (hsched : (d, f, c) ∈ [(0, 1, 84), (13, 85, 5), (22, 90, 3), (30, 93, 3),
      (36, 96, 2), (41, 98, 2)]) :
    ∀ q ∈ StairConcreteAssembly.hostPlan.group divide d f c,
      q ∉ wires (StairSchedule.placedGroups StairConcrete.bestLoans divide d f c) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hsched
  rcases hsched with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact hosts_fresh_group 87 (by decide) divide 0 1 84 (by omega) (by omega) (by decide)
  all_goals
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact hosts_fresh_group _ (by decide) divide _ _ _ (by omega) (by omega) (by decide) q hq
    · exact StairSiteEasy.poolHosts_fresh divide _ _ _ (by decide) (by decide) (by decide)
        (by decide) q hq


/-- The terminal group (loan depth 43) is hosted on `poolHosts` alone; they are fresh for it. -/
theorem hostPlan_group43_fresh (divide : Bool) (f c : Nat) (hf : 1 ≤ f) (hfc : f + c ≤ 102) :
    ∀ q ∈ StairConcreteAssembly.hostPlan.group divide 43 f c,
      q ∉ wires (StairSchedule.placedGroups StairConcrete.bestLoans divide 43 f c) :=
  StairSiteEasy.poolHosts_fresh divide 43 f c (by decide) (by decide) hf hfc

end ECDSAAdd.Entrant.StairField13V3Fresh
end

namespace ECDSAAdd.Entrant.StairSiteEasy

open ECDSAAdd Arithmetic RecordedQuantum Challenge
open MappedCompressed Secp256k1 BalancedField
open StairConcreteAssembly StairSiteAvoidance

theorem hostsFresh (divide : Bool) (d f c : Nat) (hg : (d, f, c) ∈ schedule) :
    ∀ q ∈ hp.group divide d f c,
      q ∉ wires (StairSchedule.placedGroups StairConcrete.bestLoans divide d f c) := by
  by_cases h44 : d = 44
  · subst h44
    intro q hq
    simp [hp, StairConcreteAssembly.hostPlan, StairV3Primitives.hostPlan] at hq
  by_cases h43 : d = 43
  · subst h43
    obtain ⟨-, hf, hc⟩ := schedule_bounds _ hg
    exact StairField13V3Fresh.hostPlan_group43_fresh divide f c hf hc
  · -- K4-B (replay budget): case split on the schedule instead of one large `omega`
    apply StairField13V3Fresh.hostPlan_group_fresh divide d f c
    simp only [schedule, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hg
    rcases hg with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    all_goals first | decide | exact absurd rfl h44 | exact absurd rfl h43

theorem hostedGroup39 (divide : Bool) (d f c : Nat) (hg : (d, f, c) ∈ schedule) :
    PieceOK StairCertificate.holes39 TP (StairHostsSchedule.hostedGroup hp divide d f c) := by
  obtain ⟨hd, hf, hc⟩ := schedule_bounds _ hg
  obtain ⟨disj, nr, nh, hlen, htpi⟩ := hostFacts _ hg
  simp only at hd hf hc disj nr nh hlen htpi
  rw [← group_dir divide] at disj nh hlen htpi
  apply ok39_of_tpi
  intro x hx
  unfold StairHostsSchedule.hostedGroup at hx
  rcases rebind_mem _ _ _ (hostsFresh divide d f c hg) disj nr nh hlen x hx with hh | ⟨hP, hnr⟩
  · exact htpi x hh
  · change x ∈ wires (renameProgram (OB5.sig 511) (StairGroups.groups divide d f c)) at hP
    rw [renameProgram_support] at hP
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨j, hj1, hj2, hjw⟩ := seq_mem divide (StairGroups.packet divide d) c f w hw
    unfold StairGroups.packet at hjw
    rw [renameProgram_support] at hjw
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hjw
    have hjr : j ∈ List.range' 1 101 := List.mem_range'_1.mpr ⟨by omega, by omega⟩
    obtain ⟨nt, hr⟩ := basePacket_tgt divide d j hjr hd z hz
    rcases hr with hr | hr
    · exfalso
      rw [← List.take_append_drop d StairSchedule.exclusiveRoles, List.mem_append] at hr
      rcases hr with hr | hr
      · exact nt hr
      · exact hnr hr
    · exact hr

theorem groups39 : ∀ g ∈ entryGroups,
    PieceOK StairCertificate.holes39 TP (StairHostsSchedule.hostedGroup hp true g.1 g.2.1 g.2.2) := by
  intro g hg
  exact hostedGroup39 true g.1 g.2.1 g.2.2 (by
    simp only [entryGroups, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)

theorem groupsExit39 : ∀ g ∈ exitGroups,
    PieceOK StairCertificate.holes39 TP (StairHostsSchedule.hostedGroup hp false g.1 g.2.1 g.2.2) := by
  intro g hg
  exact hostedGroup39 false g.1 g.2.1 g.2.2 (by
    simp only [exitGroups, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)

end ECDSAAdd.Entrant.StairSiteEasy

end
end Merge_StairSiteEasyGroups_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairSiteEasyLoans_at_StairSideA` -/
section Merge_StairSiteEasyLoans_at_StairSideA

/-!
# Field 12 on CANON 1945: boundary loans (LT35)

The four boundary components of the field tail (`TP` placement): the division
endpoint (LT8/LT18 `endPacket760DivLoan`), the multiplication endpoint (LT19
`endPacket760Loan44 false`, the `bestLoans.endPacket false 68` slot), and the
two converter loans (LT8 `canon760Loan`, `center760Loan`).  Every operand
label passes the interval test `TPI`, and `tpList_good` (one check of the 2,200 good
labels) sends `TPI` labels to 39-good physical sites.  LT45: only the division
endpoint is still scanned by the kernel (`allSites`); the converters and the
multiplication endpoint follow from support envelopes and small label tables.
-/

section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace ECDSAAdd.Entrant.StairSiteEasy

open ECDSAAdd Arithmetic Challenge
open MappedCompressed Secp256k1 BalancedField
open StairConcreteAssembly StairSiteAvoidance

/-! ## LT45: the 44 exclusive roles as an interval test -/

/-- The 44 exclusive roles `base 720 .. base 764` without `base 760`. -/
def RoleI (q : Nat) : Prop := (736 ≤ q ∧ q < 776) ∨ (777 ≤ q ∧ q < 781)

instance instDecRoleI (q : Nat) : Decidable (RoleI q) := by unfold RoleI; infer_instance

theorem roleI_mem {q : Nat} (h : RoleI q) :
    q ∈ (List.range' 720 40 ++ List.range' 761 4).map base := by
  unfold RoleI at h
  refine List.mem_map.mpr ⟨q - 16, ?_, ?_⟩
  · simp only [List.mem_append, List.mem_range'_1]
    omega
  · show q - 16 + 16 = q
    omega

/-! ## K5 (replay budget): Bool interval tests

`decide (TPI x)` unfolds the `Decidable` instance built by `unfold TPI; infer_instance` for
every label; the tables below test `Nat.ble` / `Nat.blt` / `Nat.beq` directly. -/

def k5roleB (q : Nat) : Bool :=
  (Nat.ble 736 q && Nat.blt q 776) || (Nat.ble 777 q && Nat.blt q 781)

def k5tpiB (x : Nat) : Bool :=
  Nat.blt x 16 || (Nat.ble 17 x && Nat.blt x 527) || (Nat.ble 528 x && Nat.blt x 531) ||
    Nat.beq x 733 || (Nat.ble 736 x && Nat.blt x 741) || Nat.beq x 784 ||
    (Nat.ble 786 x && Nat.blt x 1042) || (Nat.ble 1043 x && Nat.blt x 1301) || Nat.beq x 1556 ||
    (Nat.ble 1560 x && Nat.blt x 1814) || (Nat.ble 2072 x && Nat.blt x 2328) ||
    (Nat.ble 2330 x && Nat.blt x 2417) || Nat.beq x 2425

theorem k5_roleB (q : Nat) (h : k5roleB q = true) : RoleI q := by
  unfold k5roleB at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  unfold RoleI
  omega

theorem k5_tpiB (x : Nat) (h : k5tpiB x = true) : TPI x := by
  unfold k5tpiB at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq] at h
  unfold TPI
  omega

theorem k5_tab_conv (l : List Nat) (g : Nat → Nat)
    (h : l.all (fun y => k5roleB y || k5tpiB (g y)) = true) :
    l.all (fun y => decide (RoleI y) || decide (TPI (g y))) = true := by
  rw [List.all_eq_true] at h ⊢
  intro y hy
  have t := h y hy
  rw [Bool.or_eq_true] at t ⊢
  rcases t with t | t
  · exact Or.inl (decide_eq_true (k5_roleB y t))
  · exact Or.inr (decide_eq_true (k5_tpiB _ t))

/-! ## LT45 (replay budget): the two converter loans without a kernel pass

LT44's envelopes bound the loaned converters by the record converters plus the 44
borrowed carry hosts; the record converters are `HalfConvert.canonical` / `.center` on
`converterLayout760` (`canon760_eq`, `center760_eq`), whose labels are the layout's
(`HalfConvert.support`); the loans avoid the 44 roles (`canon760Loan_avoids`,
`center760Loan_avoids`).  One table over the 514 layout labels and the 44 hosts
(instead of two program passes, 25 s + 20 s). -/

theorem converter_tab :
    (StairBoundaryLoan.converterLayout760.wires ++ StairBoundaryLoan.converterHosts).all
      (fun y => decide (RoleI y) || decide (TPI y)) = true :=
  k5_tab_conv _ (fun y => y) (by decide +kernel)



/-- `converter39` for a loan that lends only the 43 sites `canonRoles`: the one other role it
may touch is the pool host `base 720`, which passes `TPI` (it hosts the stair groups). -/
theorem converter39_pool {P Q : Program}
    (env : wires P ⊆ wires Q ∪ StairBoundaryLoan.converterHosts.toFinset)
    (rec : wires Q ⊆ StairBoundaryLoan.converterLayout760.wires.toFinset)
    (avoid : ∀ q ∈ StairBoundaryLoan.canonRoles, q ∉ wires P) :
    PieceOK StairCertificate.holes39 TP P := by
  apply ok39_of_tpi
  intro x hx
  have mem : x ∈ StairBoundaryLoan.converterLayout760.wires ++
      StairBoundaryLoan.converterHosts := by
    rcases Finset.mem_union.mp (env hx) with h | h
    · exact List.mem_append_left _ (List.mem_toFinset.mp (rec h))
    · exact List.mem_append_right _ (List.mem_toFinset.mp h)
  have t := List.all_eq_true.mp converter_tab x mem
  simp only [Bool.or_eq_true, decide_eq_true_eq] at t
  rcases t with m | t
  · rcases StairBoundaryLoan.exclusiveHoles_cases (roleI_mem m) with h | h
    · exact absurd hx (avoid x h)
    · rw [h]
      decide
  · exact t


theorem canon39 : PieceOK StairCertificate.holes39 TP StairConcrete.bestLoans.canon :=
  converter39_pool StairBoundaryLoan.canon760Loan_envelope
    (by
      rw [StairBoundaryLoan.canon760_eq]
      exact (HalfConvert.support _ StairBoundaryLoan.converterLayout760_facts.widths).2)
    StairBoundaryLoan.canon760Loan_avoids

theorem center39 : PieceOK StairCertificate.holes39 TP StairConcrete.bestLoans.center :=
  converter39_pool StairBoundaryLoan.center760Loan_envelope
    (by
      rw [StairBoundaryLoan.center760_eq]
      exact (HalfConvert.support _ StairBoundaryLoan.converterLayout760_facts.widths).1)
    StairBoundaryLoan.center760Loan_avoids

/-! ## K5 (replay budget): the division endpoint without a kernel pass

`endPacket760DivLoan` only touches the record decoder's layout labels (`CompareDecoder.support`
via `Inclusion.cellDecoderLoan_sub`) under the endpoint wrappers, plus `base 510`, `base 2409`
and the padding wire `base 512`.  The loaned decoder avoids the 44 roles structurally: before
the window by `loanPre_avoids_tail_check`, inside `emitLoan` by
`StairLoanSupport.emitLoan_support_erase`, after it by one mask pass over `loanSuf`.  One table
over the 770 layout labels then gives `TPI` (instead of one pass over the endpoint, 37 s). -/

theorem k5_holes_take :
    StairBoundaryLoan.exclusiveHoles.take 44 = StairBoundaryLoan.exclusiveHoles := by
  decide +kernel

theorem k5_holes_mask : StairLoan.maskOf StairBoundaryLoan.exclusiveHoles =
    0x1effffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  decide +kernel

theorem k5_downsHead_check : StairBoundaryLoan.exclusiveHoles.all (fun q =>
    (StairLoan.emitDowns CompareDecoder.BoundaryLoan.headL).all
      (fun i => decide (q ∉ Instr.wires i))) = true :=
  CompareDecoder.BoundaryLoan.avoid_of_mask _ _ _ k5_holes_mask (by decide +kernel)

theorem k5_map_wires {α : Type} (l : List α) (f : α → Instr) (q : Wire)
    (h : q ∈ wires (l.map f)) : ∃ a ∈ l, q ∈ Instr.wires (f a) := by
  obtain ⟨i, hi, hq⟩ := (ECDSAAdd.Entrant.SW.mem_wires_iff _ _).mp h
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hi
  exact ⟨a, ha, hq⟩

/-- After the window the decoder touches only the layout's `y`, `r`, `sigma` and the first
ladder layers (structural; replaces a mask pass over `loanSuf`). -/
theorem k5_suf_avoids (q : Wire) (hq : q ∈ StairBoundaryLoan.exclusiveHoles) :
    q ∉ wires CompareDecoder.BoundaryLoan.loanSuf := by
  have hq' : q ∈ StairBoundaryLoan.exclusiveHoles.take 44 := by
    rw [k5_holes_take]
    exact hq
  have ht : q ∈ CompareDecoder.BoundaryLoan.tailCs :=
    List.mem_of_mem_drop (CompareDecoder.BoundaryLoan.role_tail q hq')
  have safe : ∀ x ∈ DecoderBiasReuse.fixedLayout.y ++ DecoderBiasReuse.fixedLayout.r ++
      [DecoderBiasReuse.fixedLayout.sigma, 0], x ≠ q := by
    intro x hx e
    have t := List.all_eq_true.mp CompareDecoder.BoundaryLoan.k5_layout_safe x hx
    rw [e] at t
    simp [StairLoan.testBit_maskOf, ht] at t
  have sy : ∀ x ∈ DecoderBiasReuse.fixedLayout.y, x ≠ q := fun x hx =>
    safe x (List.mem_append_left _ (List.mem_append_left _ hx))
  have sr : ∀ x ∈ DecoderBiasReuse.fixedLayout.r, x ≠ q := fun x hx =>
    safe x (List.mem_append_left _ (List.mem_append_right _ hx))
  have sS : DecoderBiasReuse.fixedLayout.sigma ≠ q :=
    safe _ (List.mem_append_right _ (by simp))
  have s0 : (0 : Wire) ≠ q := safe _ (List.mem_append_right _ (by simp))
  have sY : ∀ j, DecoderBiasReuse.fixedLayout.Y j ≠ q := fun j =>
    CompareDecoder.BoundaryLoan.k5_getD_safe _ j (fun x => x ≠ q) s0 sy
  unfold CompareDecoder.BoundaryLoan.loanSuf
  simp only [wires_append, Finset.mem_union, not_or]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · exact CompareDecoder.BoundaryLoan.not_mem_wires_of_all _ q
      (List.all_eq_true.mp k5_downsHead_check q hq)
  · rw [CompareDecoder.BoundaryLoan.mem_wires_notRegister]
    intro hx
    exact sy q (List.mem_of_mem_take hx) rfl
  · intro h
    simp only [wires, Instr.wires, Finset.mem_union, Finset.mem_singleton,
      Finset.notMem_empty, or_false] at h
    rcases h with h | h
    · exact sS h.symm
    · exact sY 255 h.symm
  · intro h
    unfold TerminalGraph.restoreSource at h
    obtain ⟨a, ha, hm⟩ := k5_map_wires _ _ q h
    simp only [Instr.wires, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with hm | hm
    · exact sY 255 hm.symm
    · exact sy a (List.mem_of_mem_take ha) hm.symm
  · intro h
    unfold TerminalGraph.copySource at h
    obtain ⟨a, ha, hm⟩ := k5_map_wires _ _ q h
    simp only [Instr.wires, Finset.mem_insert, Finset.mem_singleton] at hm
    have hz := List.of_mem_zip ha
    rcases hm with hm | hm
    · exact sy a.1 hz.1 hm.symm
    · exact sr a.2 hz.2 hm.symm

theorem k5_outside_check : StairBoundaryLoan.exclusiveHoles.all (fun q =>
    (StairLoan.emitUps (CompareDecoder.BoundaryLoan.tailL.take (44 + 1)) ++
      StairLoan.emitErases (CompareDecoder.BoundaryLoan.tailL.take 44) ++
      StairLoan.emitUps (CompareDecoder.BoundaryLoan.tailL.take 44) ++
      StairLoan.emitDowns (CompareDecoder.BoundaryLoan.tailL.take (44 + 1))).all
        (fun i => decide (q ∉ Instr.wires i))) = true :=
  CompareDecoder.BoundaryLoan.avoid_of_mask _ _ _ k5_holes_mask (by decide +kernel)

attribute [local irreducible] ECDSAAdd.wires in
theorem k5_window_avoids (q : Wire) (hq : q ∈ StairBoundaryLoan.exclusiveHoles) :
    q ∉ wires (StairLoan.emitLoan 44 StairBoundaryLoan.exclusiveHoles
      CompareDecoder.BoundaryLoan.tailL CompareDecoder.BoundaryLoan.top760) := by
  have hosts := CompareDecoder.BoundaryLoan.host_shape
  have hq' : q ∈ StairBoundaryLoan.exclusiveHoles.take 44 := by
    rw [k5_holes_take]
    exact hq
  have nd : (StairBoundaryLoan.exclusiveHoles.take 44 ++
      StairLoan.layerHosts (CompareDecoder.BoundaryLoan.tailL.take 44)).Nodup := by
    rw [hosts, k5_holes_take]
    exact StairLoan.nodup_of_mask _ (by decide +kernel)
  have len : (StairBoundaryLoan.exclusiveHoles.take 44).length =
      (StairLoan.layerHosts (CompareDecoder.BoundaryLoan.tailL.take 44)).length := by
    rw [hosts, k5_holes_take]
    decide +kernel
  have sub := StairLoanSupport.emitLoan_support_erase 44 StairBoundaryLoan.exclusiveHoles
    CompareDecoder.BoundaryLoan.tailL CompareDecoder.BoundaryLoan.top760 len nd
    (fun h hh used => by
      rw [hosts] at hh
      exact CompareDecoder.BoundaryLoan.loanUpper_avoids_hosts h used hh)
    (fun r hr => CompareDecoder.BoundaryLoan.not_mem_wires_of_all _ r
      (List.all_eq_true.mp k5_outside_check r (List.mem_of_mem_take hr)))
  intro used
  rcases Finset.mem_union.mp (sub used) with h | h
  · exact (Finset.mem_sdiff.mp h).2 (List.mem_toFinset.mpr hq')
  · exact (List.nodup_append.mp nd).2.2 q hq' q (List.mem_toFinset.mp h) rfl

attribute [local irreducible] ECDSAAdd.wires in
/-- The loaned division decoder avoids the 44 roles (structural). -/
theorem k5_loan_avoids (q : Wire) (hq : q ∈ StairBoundaryLoan.exclusiveHoles) :
    q ∉ wires CompareDecoder.BoundaryLoan.cellDecoderLoan := by
  rw [CompareDecoder.BoundaryLoan.cellDecoderLoan_split, wires_append, wires_append]
  intro used
  rcases Finset.mem_union.mp used with h | h
  · have hq' : q ∈ StairBoundaryLoan.exclusiveHoles.take 44 := by
      rw [k5_holes_take]
      exact hq
    have ht : q ∈ CompareDecoder.BoundaryLoan.tailCs :=
      List.mem_of_mem_drop (CompareDecoder.BoundaryLoan.role_tail q hq')
    exact CompareDecoder.BoundaryLoan.not_mem_wires_of_all _ q
      (List.all_eq_true.mp CompareDecoder.BoundaryLoan.loanPre_avoids_tail_check q ht) h
  · rcases Finset.mem_union.mp h with h | h
    · exact k5_window_avoids q hq h
    · exact k5_suf_avoids q hq h

/-- The endpoint table: the record decoder's 770 layout labels under the wrappers. -/
theorem k5_divEnd_tab : DecoderBiasReuse.fixedLayout.wires.all (fun w =>
    decide (RoleI w) || decide (TPI (OB5.sig 511 (Equiv.swap (base 760) (base 717)
      (shifted Placement5.pi0 (Equiv.swap (base 719) (base 510) w)))))) = true :=
  k5_tab_conv _ (fun w => OB5.sig 511 (Equiv.swap (base 760) (base 717)
    (shifted Placement5.pi0 (Equiv.swap (base 719) (base 510) w)))) (by decide +kernel)

theorem k5_divEnd_g : TPI (OB5.sig 511 (Equiv.swap (base 760) (base 717)
    (shifted Placement5.pi0 (base 510)))) := by
  decide +kernel

theorem k5_divEnd_flag : TPI (OB5.sig 511 (Equiv.swap (base 760) (base 717)
    (shifted Placement5.pi0 (base 2409)))) := by
  decide +kernel

theorem k5_divEnd_pad : TPI (OB5.sig 511 (Equiv.swap (base 760) (base 717)
    (shifted Placement5.pi0 (Equiv.swap (base 719) (base 510) (base 512))))) := by
  decide +kernel

attribute [local irreducible] ECDSAAdd.wires in
theorem k5_divEnd_tpi (y : Wire)
    (hy : y ∈ wires CompareDecoder.BoundaryLoan.endPacket760DivLoan) : TPI (OB5.sig 511 y) := by
  unfold CompareDecoder.BoundaryLoan.endPacket760DivLoan at hy
  rw [renameProgram_support] at hy
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
  rw [renameProgram_support] at ha
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
  rcases Finset.mem_union.mp (ControlLoan1589.loanWindow_support _ _ _ _ hb) with h | h
  · rw [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl
    · exact k5_divEnd_g
    · exact k5_divEnd_flag
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp h
    rw [wires_append, Finset.mem_union] at hz
    rcases hz with hz | hz
    · have hl := List.mem_toFinset.mp
        (CompareDecoder.support (CompareDecoder.BoundaryLoan.Inclusion.cellDecoderLoan_sub hz))
      have t := List.all_eq_true.mp k5_divEnd_tab z hl
      simp only [Bool.or_eq_true, decide_eq_true_eq] at t
      exact t.resolve_left (fun m => k5_loan_avoids z (roleI_mem m) hz)
    · have hc := (InverseEndpointWires.pad_facts 507 (base 512)).2.2.2.1 hz
      rw [Finset.mem_singleton] at hc
      rw [hc]
      exact k5_divEnd_pad

attribute [local irreducible] ECDSAAdd.wires in
theorem endpointDiv39 : PieceOK StairCertificate.holes39 TP
    (renameProgram (OB5.sig 511) StairConcrete.bestLoans.divEndpoint) := by
  apply ok39_of_tpi
  intro x hx
  rw [renameProgram_support, StairConcrete.bestLoans_divEndpoint] at hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
  exact k5_divEnd_tpi y hy

/-! ## LT45 (replay budget): the multiplication endpoint without a kernel pass

`endPacket760Loan44 false` only touches wires of the record endpoint
(`endPacket760Loan44_support`) and none of the 44 roles
(`endPacket760Loan44_avoids_roles`).  The record endpoint is three renames and a
`loanWindow` around `InverseEndpointC.half` plus padding, and the record's
`InverseTailC.half_tight` lists the labels of that half.  One table over these 770
labels (instead of 11,624 instructions, 88 s) gives `TPI` off the roles. -/

/-- The record endpoint layout. -/
abbrev endLayout : BalancedCircuit.Layout := Q6EndpointCell.ports base (base 2409)

theorem endLayout_nodup : endLayout.wires.Nodup :=
  Q6EndpointCell.ports_nodup_injective base (base 2409) base_injective (by
    intro member
    obtain ⟨i, hi, eq⟩ := List.mem_map.mp member
    have same := base_injective eq
    have bound := Q6EndpointCell.ids_bound i hi
    omega)

/-- A superset of the labels of `R2SqEp760.endPacket760 false`. -/
def multEndL : List Wire :=
  (base 510 :: base 2409 :: ((base 512 :: (endLayout.sign :: endLayout.parity ::
      endLayout.one :: endLayout.lower ::
        (endLayout.y ++ endLayout.r ++ endLayout.carry.take 254))).map
    (Equiv.swap (base 719) (base 510)))).map
      (fun z => Equiv.swap (base 760) (base 717) (shifted Placement5.pi0 z))

theorem multEnd_tab : multEndL.all (fun y =>
    decide (RoleI y) || decide (TPI (OB5.sig 511 y))) = true :=
  k5_tab_conv _ (OB5.sig 511) (by decide +kernel)

theorem endPacket760_false_shape :
    R2SqEp760.endPacket760 false =
      renameProgram (Equiv.swap (base 760) (base 717))
        (renameProgram (shifted Placement5.pi0)
          (ControlLoan1589.loanWindow (base 510) (base 2409) (base 719)
            (InverseEndpointC.half endLayout ++
              List.replicate 256 (Instr.measureX (base 512) [] [])))) := by
  unfold R2SqEp760.endPacket760 Rolling1588Lifetime.endPacket
    Rolling1588Lifetime.rawEnd Rolling1588Lifetime.endHalf
  rfl

attribute [local irreducible] ECDSAAdd.wires in
theorem endPacket760_false_mem :
    ∀ y ∈ wires (R2SqEp760.endPacket760 false), y ∈ multEndL := by
  intro y hrec
  rw [endPacket760_false_shape, renameProgram_support] at hrec
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hrec
  rw [renameProgram_support] at ha
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ha
  apply List.mem_map.mpr
  refine ⟨z, ?_, rfl⟩
  rcases Finset.mem_union.mp (ControlLoan1589.loanWindow_support _ _ _ _ hz) with h | h
  · rw [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp h
    refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨w, ?_, rfl⟩))
    rw [wires_append, Finset.mem_union] at hw
    rcases hw with hw | hw
    · exact List.mem_cons_of_mem _ (List.mem_toFinset.mp
        (InverseTailC.half_tight endLayout (Q6EndpointCell.ports_widths base (base 2409))
          endLayout_nodup hw))
    · have hc := (InverseEndpointWires.pad_facts 256 (base 512)).2.2.2.1 hw
      rw [Finset.mem_singleton] at hc
      rw [hc]
      exact List.mem_cons_self ..

attribute [local irreducible] ECDSAAdd.wires in
theorem endpointMult39 : PieceOK StairCertificate.holes39 TP
    (StairHostsSchedule.hostedEndpoint hp false 68) := by
  apply ok39_of_tpi
  intro x hx
  have e : StairConcrete.bestLoans.endPacket false 68 =
      StairEndpointLoan44.endPacket760Loan44 false := by
    simp only [StairConcrete.bestLoans, StairConcrete.endPacket, Bool.false_eq_true,
      if_false, if_true]
  rw [StairHostsSchedule.hostedEndpoint, StairSchedule.placedEndPacket, e,
    renameProgram_support] at hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
  have notRole : ¬ RoleI y := fun m =>
    StairEndpointLoan44.endPacket760Loan44_avoids y (roleI_mem m) hy
  have t := List.all_eq_true.mp multEnd_tab y
    (endPacket760_false_mem y (StairEndpointLoan44.endPacket760Loan44_support hy))
  simp only [Bool.or_eq_true, decide_eq_true_eq] at t
  exact t.resolve_left notRole

end ECDSAAdd.Entrant.StairSiteEasy

end
end Merge_StairSiteEasyLoans_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairSiteEasyPhase_at_StairSideA` -/
section Merge_StairSiteEasyPhase_at_StairSideA

/-!
# Field 12 on CANON 1945: phase pieces (LT35)

Pieces under the phase placement `PP = kernelPlace ∘ phaseHost`:

* the record walks `Rolling1588TickGap.forward true 1 424` (entry ticks) and
  `Rolling1588.reverse true 1 424` (exit ticks): the record support chain
  `forward_support` → `forward_support_eq` → `NewStackOB5.forward_support_eq` →
  `StackOB5.support_gen` puts every label in `integerSites`
  (`base l`, `l < 515 ∨ 770 ≤ l < 1285 ∨ 1540 ≤ l < 1797`), all `PPI`;
* `InverseFive23.lastPhase15 false` (entry last) and
  `Rolling1588TickGap.tailPhase false` (exit tail): their long walks the same
  way, the native inverse by `FrontierEntry1591Native.support`, the short
  blocks by an `allSites` interval check;
* the v3 first row `firstPack` / `firstUnpack`: `allSites` interval check.

No concrete walk is evaluated; the decided programs are a few thousand gates.
-/

section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace ECDSAAdd.Entrant.StairSiteEasy

open ECDSAAdd Arithmetic Challenge
open MappedCompressed Secp256k1 BalancedField
open StairConcreteAssembly StairSiteAvoidance

/-! K4-B (replay budget): `PPI` as one Boolean test with the kernel-primitive `Nat.blt` /
`Nat.ble` / `Nat.beq` only (the `Decidable (PPI x)` instance costs several ms per wire), and the
phase relabelling on its closed forms. -/




theorem kbRelabel_eqB (q : Wire) : StairPhysicalLayout.phaseRelabel q =
    StairPlaceFast.phaseHostB (StairPlaceFast.fieldPlaceB q) := by
  unfold StairPhysicalLayout.phaseRelabel
  rw [StairPlaceFast.fieldPlace_eqB, StairPlaceFast.phaseHost_eqB]



theorem reverse_ppi (isA : Bool) (n : Nat) (hn : n ≤ 511) :
    ∀ x ∈ wires (Rolling1588.reverse isA 1 n), PPI x := by
  intro x hx
  rw [Rolling1588.reverse_support_eq, NewStackOB5.reverse_support_eq] at hx
  exact ppi_of_int ((StackOB5.support_gen 1 n (by omega) (by omega)).2 x hx)

section
/- K4C (build budget): without these the elaborator unfolds the native inverse programs (and
their `wires`) while instantiating `wires_sub` / `support` (≈ 24 s + ≈ 4 s linting). -/
attribute [local irreducible] wires run FrontierEntry1591NativeH.inverse FrontierEntry1591Native.inverse

set_option exponentiation.threshold 600 in
/-- The record native inverse (end of `lastPhase15`).  (Unifying the record's
pool-nodup premise evaluates a 258-bit power; the threshold is raised locally.) -/
theorem nativeInverse_ppi :
    ∀ x ∈ wires (FrontierEntry1591NativeH.inverse base), PPI x := by
  have pre : ∀ x ∈ NativeFirstDirect.prefixSites base, x ≠ base 1797 → PPI x := by
    have hB : (NativeFirstDirect.prefixSites base).all
        (fun x => Nat.beq x (base 1797) || kbPpiB x) = true := by
      decide +kernel
    intro x hx hne
    have h := List.all_eq_true.mp hB x hx
    rw [Bool.or_eq_true, Nat.beq_eq] at h
    rcases h with h | h
    · exact absurd h hne
    · exact kbPpiB_ppi h
  intro x hx
  have h := (FrontierEntry1591Native.support base base_pool_nodup).2
    (FrontierEntry1591NativeH.wires_sub base base_pool_nodup hx)
  have h2 : x ≠ base 1797 ∧ x ∈ insert (base 511) (NativeFirstDirect.prefixSites base).toFinset :=
    Finset.mem_erase.mp h
  rcases Finset.mem_insert.mp h2.2 with h3 | h3
  · rw [h3]
    show PPI (511 + 16)
    unfold PPI
    omega
  · exact pre x (List.mem_toFinset.mp h3) h2.1

end

/-! K4-B (replay budget): the two large record blocks `Six505.cand6` / `candidate15` are not
evaluated: their exact supports (`StairTerminalV3.cand6_support` / `candidate15_support`, 30 and 35
labels) are checked once. -/



/-! ## The six phase pieces -/


theorem exitTicks39 :
    PieceOK StairCertificate.holes39 PP (Rolling1588.reverse true 1 424) :=
  ok39_of_ppi (reverse_ppi true 424 (by omega))



/-! ### The v3 first row (LT46, replay budget)

`pack 87` / `unpack 87` are not evaluated: their wires lie in `rowSitesL 87`
(`StairPhysicalPrimitives.pack_rows` / `unpack_rows`), and the row sites are checked once
under `phaseRelabel`.  The three small components (x-word orientation, record packet 84,
b-rail move) are checked per instruction.  The proof is one lemma per component, combined
by `PieceOK.append`. -/

theorem rows87_ppi : ∀ q ∈ StairPhysicalPrimitives.rowSitesL 87,
    PPI (StairPhysicalLayout.phaseRelabel q) := by
  -- K4-B (replay budget): closed-form relabelling and the primitive interval test
  have hB : (StairPhysicalPrimitives.rowSitesL 87).all
      (fun q => kbPpiB (StairPlaceFast.phaseHostB (StairPlaceFast.fieldPlaceB q))) = true := by
    decide +kernel
  intro q hq
  rw [kbRelabel_eqB]
  exact kbPpiB_ppi (List.all_eq_true.mp hB q hq)

theorem phaseRows39 {P : Program}
    (h : ∀ q ∈ wires P, q ∈ StairPhysicalPrimitives.rowSitesL 87) :
    PieceOK StairCertificate.holes39 PP (renameProgram StairPhysicalLayout.phaseRelabel P) := by
  apply ok39_of_ppi
  intro x hx
  rw [renameProgram_support] at hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
  exact rows87_ppi y (h y hy)

/-- K4-B: the support of the first-row orientation (letter, rails and their extensions). -/
def kbOrientSites : List Wire :=
  StairPhysicalLayout.letterSite 424 ::
    ((StairCodec.reg (StairPhysicalLayout.physicalLayout 87).S 87 ++ [base 512]) ++
      (StairCodec.reg (StairPhysicalLayout.physicalLayout 87).D 87 ++ [StairPhysicalLayout.bSite 87]))

theorem kbOrientSites_ppi : kbOrientSites.all
    (fun q => kbPpiB (StairPlaceFast.phaseHostB (StairPlaceFast.fieldPlaceB q))) = true := by
  decide +kernel

theorem kbBSite_ppi : (List.range 88).all (fun k => kbPpiB (StairPhysicalLayout.bSite k)) = true := by
  decide +kernel

/-- K4-B (replay budget): structural (`swapRegisters_wires`, `xSwap_cases`) instead of evaluating
the relabelled orientation program; one check over its 176 support sites. -/
theorem firstOrient39 : PieceOK StairCertificate.holes39 PP
    (renameProgram StairV3Primitives.xRelabel (StairV3Primitives.orientFlip 425)) := by
  apply ok39_of_ppi
  intro x hx
  rw [renameProgram_support] at hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
  have hsup0 : wires (StairV3Primitives.orient 425) ⊆ (StairPhysicalLayout.letterSite 424 ::
      ((StairCodec.reg (StairPhysicalLayout.physicalLayout 87).S 87 ++ [base 512]) ++
        (StairCodec.reg (StairPhysicalLayout.physicalLayout 87).D 87 ++
          [StairPhysicalLayout.bSite 87]))).toFinset :=
    swapRegisters_wires _ _ _ (by simp [StairCodec.reg])
  have hsup := (StairV3Primitives.orientFlip_wires 425).trans hsup0
  have hyL : y ∈ kbOrientSites := List.mem_toFinset.mp (hsup hy)
  show PPI (StairV3Primitives.xSwap (StairPhysicalLayout.phaseRelabel y))
  rcases StairV3Primitives.xSwap_cases (StairPhysicalLayout.phaseRelabel y) with
    ⟨k, hk, -, e⟩ | ⟨k, hk, -, e⟩ | e
  · rw [e]
    exact kbPpiB_ppi (List.all_eq_true.mp kbBSite_ppi k hk)
  · rw [e]
    have hk' := List.mem_range.mp hk
    unfold PPI
    simp only [MappedCompressed.base]
    omega
  · rw [e, kbRelabel_eqB]
    exact kbPpiB_ppi (List.all_eq_true.mp kbOrientSites_ppi y hyL)

theorem firstPacket39 : PieceOK StairCertificate.holes39 PP
    (renameProgram (OB5.sig 425) (Rolling1588.Integer.packFirst base true 425)) :=
  kbOk39_of_ppiAllB (by decide +kernel)

theorem firstUnpacket39 : PieceOK StairCertificate.holes39 PP
    (renameProgram (OB5.sig 425) (Rolling1588.unpackAtTick true 425)) :=
  kbOk39_of_ppiAllB (by decide +kernel)

theorem phaseBMove39 : PieceOK StairCertificate.holes39 PP StairPhysicalLayout.phaseBMove :=
  kbOk39_of_ppiAllB (by decide +kernel)

theorem phaseBReturn39 : PieceOK StairCertificate.holes39 PP StairPhysicalPhase.phaseBReturn :=
  kbOk39_of_ppiAllB (by decide +kernel)



end ECDSAAdd.Entrant.StairSiteEasy

end
end Merge_StairSiteEasyPhase_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairSiteEasyX1N_at_StairSideA` -/
section Merge_StairSiteEasyX1N_at_StairSideA

/-!
# Field 12 on CANON 1945: the exit x-tail `x1N k` for every `k` (LT35)

`ParityXExitInverse23Kernel.x1N k = renameProgram pi (ParityXExit.programN base (base 2400) k)`.
The record bounds its labels by `mSites`, which contains `base 511` (and
`pi (base 511) = base 725`, a hole label), so the record support is too
coarse.  Here the merged exit `ExitMerge.program base (base 2400) k` is
unfolded once: its only `k`-dependent parts are masked / xor constant loads
(`maskedConstant c r v`, `xorConstant r v`), whose wires lie in `c :: r`
(`maskedConstant_wires_subset`, `xorConstant_wires_subset`), and the two
parity-dependent `CX` pairs of `parBack`.  Every other leaf is a fixed
program, checked once by `allSites`.  `ParityXExit.prefix_sub` and
`programAll_wires` carry the bound to `programN`.
-/

section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace ECDSAAdd.Entrant.StairSiteEasy

open ECDSAAdd Arithmetic Challenge
open MappedCompressed Secp256k1 BalancedField
open StairConcreteAssembly StairSiteAvoidance






section Tight
open E1Merge E1WholeKAdd52Research ExitMerge

set_option linter.unusedSimpArgs false in
/-- LT46 (replay budget): the record's `ExitMerge.program_support`, tightened from `mSites`
to the tail labels `tSites` (same proof; no index in `258 .. 513` other than `514` is used). -/
theorem exitMerge_tight (w : Nat → Wire) (g : Wire) (k : Nat) :
    wires (ExitMerge.program w g k) ⊆ (tSites w g).toFinset := by
  have B := blk_tSites w g
  have I := in_tSites w g
  have G := g_tSites w g
  have mskH (c : Wire) (hc : c∈tSites w g) (v : Nat) : wires (maskedConstant c (hR w) v)⊆(tSites w g).toFinset :=
    (maskedConstant_wires_subset c (hR w) v).trans (tl_sub w g _ (fun q hq => by
      rcases List.mem_cons.mp hq with rfl|hq
      · exact hc
      · exact B 0 258 (by omega) q hq))
  have mskT (c : Wire) (hc : c∈tSites w g) (v : Nat) : wires (maskedConstant c (tR w) v)⊆(tSites w g).toFinset :=
    (maskedConstant_wires_subset c (tR w) v).trans (tl_sub w g _ (fun q hq => by
      rcases List.mem_cons.mp hq with rfl|hq
      · exact hc
      · exact B 1029 256 (by omega) q hq))
  have notT : wires (notRegister (tR w))⊆(tSites w g).toFinset := by
    rw [notRegister_wires]; exact tl_sub w g _ (B 1029 256 (by omega))
  have cx (a b : Nat) (ha : a < 258 ∨ (770 ≤ a ∧ a < 1285) ∨ (1540 ≤ a ∧ a < 1798) ∨ a = 514 ∨ a = 721 ∨ a = 722)
      (hb : b < 258 ∨ (770 ≤ b ∧ b < 1285) ∨ (1540 ≤ b ∧ b < 1798) ∨ b = 514 ∨ b = 721 ∨ b = 722) :
      wires [.CX (w a) (w b)]⊆(tSites w g).toFinset := tgate_sub w g _ (by
    intro q hq; simp only [Instr.wires,Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl|rfl
    · exact I a ha
    · exact I b hb)
  have cxg (b : Nat) (hb : b < 258 ∨ (770 ≤ b ∧ b < 1285) ∨ (1540 ≤ b ∧ b < 1798) ∨ b = 514 ∨ b = 721 ∨ b = 722) :
      wires [.CX g (w b)]⊆(tSites w g).toFinset := tgate_sub w g _ (by
    intro q hq; simp only [Instr.wires,Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl|rfl
    · exact G
    · exact I b hb)
  have ccx1 : wires [.CCX g (w 1028) (w 721)]⊆(tSites w g).toFinset := by
    apply tgate_sub; intro q hq
    simp only [Instr.wires,Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl|rfl|rfl
    · exact G
    · exact I _ (by omega)
    · exact I _ (by omega)
  have ccx2 : wires [.CCX (w 514) (w 1028) (w 722)]⊆(tSites w g).toFinset := by
    apply tgate_sub; intro q hq
    simp only [Instr.wires,Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl|rfl|rfl <;> exact I _ (by omega)
  have hT : wires (loadTX w g k)⊆(tSites w g).toFinset := by
    simp only [loadTX,wires_append,Finset.union_subset_iff]
    exact ⟨mskT g G _,mskT _ (I 721 (by omega)) _⟩
  have cmp : wires (compareLt none (hp8 w) (tR w) (hC2 w) (w 1797) (w 514))⊆(tSites w g).toFinset := by
    rw [(compareLt_wires none (hp8 w) (tR w) (hC2 w) (w 1797) (w 514) (by simp [hp8,tR,wireBlock_length])
      (by simp [hC2,tR,wireBlock_length])).1]
    apply tl_sub; intro q hq
    simp only [Option.toList_none,List.nil_append,List.mem_cons,List.mem_append] at hq
    rcases hq with rfl|rfl|(hq|hq)|hq
    · exact I 514 (by omega)
    · exact I 1797 (by omega)
    · exact B 1 256 (by omega) q hq
    · exact B 1029 256 (by omega) q hq
    · exact B 1540 256 (by omega) q hq
  have hF : wires (fPart w g k)⊆(tSites w g).toFinset := by
    simp only [fPart,wires_append,Finset.union_subset_iff]
    exact ⟨⟨⟨⟨⟨ccx1,hT⟩,cmp⟩,cxg 514 (by omega)⟩,hT⟩,ccx2⟩
  have hW : wires [.CX (w 1028) (w 0),.X (w 0)]⊆(tSites w g).toFinset := by
    rw [show ([.CX (w 1028) (w 0),.X (w 0)] : Program)=[.CX (w 1028) (w 0)]++[.X (w 0)] from rfl,
      wires_append,Finset.union_subset_iff]
    refine ⟨cx 1028 0 (by omega) (by omega),tgate_sub w g _ ?_⟩
    intro q hq; simp only [Instr.wires,Finset.mem_singleton] at hq; rw [hq]; exact I 0 (by omega)
  have hKn : wires (knownH w)⊆(tSites w g).toFinset := by
    apply (KnownOutputAdder.program_support _ _ _ _ _).trans
    apply tl_sub; intro q hq
    simp only [List.mem_append,List.mem_singleton] at hq
    rcases hq with (((hq|hq)|hq)|hq)|rfl
    · rw [dBitsX_wire w q hq]; exact I 1028 (by omega)
    · rw [desiredX,mappedRead_wires] at hq; exact B 770 257 (by omega) q hq
    · exact B 1 257 (by omega) q hq
    · exact B 1540 256 (by omega) q hq
    · exact I 1797 (by omega)
  have hCp : wires (copyRegister none (wireBlock w 770 257) (hpR w))⊆(tSites w g).toFinset := by
    rw [copyRegister_wires none _ _ (by simp [hpR,wireBlock_length])]
    split
    · exact Finset.empty_subset _
    · apply tl_sub; intro q hq
      simp only [Option.toList_none,List.nil_append,List.mem_append] at hq
      rcases hq with hq|hq
      · exact B 770 257 (by omega) q hq
      · exact B 1 257 (by omega) q hq
  have hE : wires (eraseH w)⊆(tSites w g).toFinset := by
    simp only [eraseH,wires_append,Finset.union_subset_iff]
    exact ⟨⟨hW,hKn⟩,hCp⟩
  have hNeg : wires (FastConst.maskedNot g (kR w))⊆(tSites w g).toFinset :=
    (maskedConstant_wires_subset g (kR w) _).trans (tl_sub w g _ (fun q hq => by
      rcases List.mem_cons.mp hq with rfl|hq
      · exact G
      · exact B 770 258 (by omega) q hq))
  have hL : wires (loadKX w g k)⊆(tSites w g).toFinset := by
    simp only [loadKX,wires_append,Finset.union_subset_iff]
    refine ⟨⟨⟨⟨⟨?_,mskH g G _⟩,mskH _ (I 514 (by omega)) _⟩,mskH _ (I 1028 (by omega)) _⟩,
      mskH _ (I 721 (by omega)) _⟩,mskH _ (I 722 (by omega)) _⟩
    exact (xorConstant_wires_subset (hR w) _).trans (tl_sub w g _ (B 0 258 (by omega)))
  have hKOld : wires (kAddM w)⊆(tSites w g).toFinset := by
    apply (mappedAdd_wires_subset _ _ _ _).trans
    apply tl_sub; intro q hq
    simp only [mappedRead_wires,List.mem_append,List.mem_singleton] at hq
    rcases hq with ((hq|hq)|hq)|rfl
    · exact B 0 258 (by omega) q hq
    · exact B 770 258 (by omega) q hq
    · exact B 1540 257 (by omega) q hq
    · exact I 1797 (by omega)
  have hK : wires (Verifier.Leaf4.zero4KAdd w)⊆(tSites w g).toFinset := by
    apply (Verifier.Leaf4.zero4_support w).trans
    simpa only [←kAdd_literal] using hKOld
  have hM : wires ([.measureX (w 722) [] [.CZ (w 514) (w 1028)],.measureX (w 721) [] [.CZ g (w 1028)]] : Program)⊆
      (tSites w g).toFinset := by
    rw [show ([.measureX (w 722) [] [.CZ (w 514) (w 1028)],.measureX (w 721) [] [.CZ g (w 1028)]] : Program)=
      [.measureX (w 722) [] [.CZ (w 514) (w 1028)]]++[.measureX (w 721) [] [.CZ g (w 1028)]] from rfl,
      wires_append,Finset.union_subset_iff]
    constructor <;> apply tgate_sub <;> intro q hq <;>
      simp only [Instr.wires,correctionWires,Finset.mem_union,Finset.mem_singleton,Finset.mem_insert,
        Finset.notMem_empty,Finset.union_empty,Finset.empty_union] at hq <;>
      rcases hq with rfl|rfl|rfl <;> first | exact G | exact I _ (by omega)
  have hA : wires (addPart w g k)⊆(tSites w g).toFinset := by
    simp only [addPart,wires_append,Finset.union_subset_iff]
    exact ⟨⟨⟨⟨hNeg,hL⟩,hK⟩,hL⟩,hM⟩
  have hRot : wires (rotateLeft (kR w))⊆(tSites w g).toFinset := by
    rw [(rotate_wires (kR w)).2]
    simp only [kR,wireBlock_length,show ¬(258<2) by omega,if_false]
    exact tl_sub w g _ (B 770 258 (by omega))
  have hP : wires (parBack w g k)⊆(tSites w g).toFinset := by
    unfold parBack
    split_ifs <;> simp only [wires_append,Finset.union_subset_iff] <;>
      refine ⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩ <;>
      first | exact cx _ _ (by omega) (by omega) | exact cxg _ (by omega) | simp [wires]
  have hEr : wires (eraseLtChain (tR w) (xR w) (hC3 w) (w 1797) (w 514))⊆(tSites w g).toFinset := by
    apply (eraseLtChain_wires_subset _ _ _ _ _).trans
    apply tl_sub; intro q hq
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with ((hq|hq)|hq)|rfl|rfl
    · exact B 1029 256 (by omega) q hq
    · exact B 770 256 (by omega) q hq
    · exact B 1540 255 (by omega) q hq
    · exact I 1797 (by omega)
    · exact I 514 (by omega)
  have hEF : wires (eraseF w g k)⊆(tSites w g).toFinset := by
    simp only [eraseF,wires_append,Finset.union_subset_iff]
    exact ⟨⟨⟨⟨mskT g G _,notT⟩,hEr⟩,notT⟩,mskT g G _⟩
  simp only [ExitMerge.program,wires_append,Finset.union_subset_iff]
  exact ⟨⟨⟨⟨⟨hF,hE⟩,hA⟩,hRot⟩,hP⟩,hEF⟩

end Tight





end ECDSAAdd.Entrant.StairSiteEasy

end
end Merge_StairSiteEasyX1N_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairSlotsV3_at_StairSideA` -/
section Merge_StairSlotsV3_at_StairSideA

/-!
# Field 11 (`slot_composition`) on the frozen CANON v3.1 (`Entrant_1719`)

Instance of the plan-parametric ledger for the k = 44 re-plan:
`v3WalkFacts` (LT13 primitives + LT14 orientation + LT13 phase first row),
`v3GroupFacts` (any host plan: hosting is a rebinding), `v3BoundaryFacts`
(loaned division endpoint `endPacket760DivLoan` with a loose `+10,000`, LT8's
`canon760Loan` / `center760Loan` at `+440` each, the multiplication endpoint
`endPacket760Loan68` at `+680`).

Total overhead: at most `303,856 + 11,560 = 313,882` slots over the record
program, i.e. `gateSlots (concreteAssembly.program C) ≤ 50,829,625`, well inside
the certificate's `50,515,743 + bestSlotDelta = 51,155,937`.
-/

section

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.StairSlotsPlan

open ECDSAAdd Arithmetic RecordedQuantum Challenge
open MappedCompressed DirectSkywalk Secp256k1 BalancedField Baselines
open StairPhysicalLayout StairPhysicalPhase

attribute [local irreducible] gateSlots

/-! ## Walk facts of the CANON v3 primitive provider -/

theorem codecPair_physical : ∀ B, B ∈ v3Plan.rows.map Prod.snd →
    gateSlots (StairPhysicalPrimitives.pack B) +
      gateSlots (StairPhysicalPrimitives.unpack B) = v3CodecPair B := by
  intro B hB
  simp only [v3Plan, List.map_cons, List.map_nil, List.mem_cons,
    List.not_mem_nil, or_false] at hB
  rcases hB with rfl | rfl | rfl | rfl | rfl | rfl
  · exact codecPair87.trans (by decide)
  · exact codecPair62.trans (by decide)
  · exact codecPair47.trans (by decide)
  · exact codecPair32.trans (by decide)
  · exact codecPair22.trans (by decide)
  · exact codecPair12.trans (by decide)

/-- LT14's repaired orientation over the full `B + 1`-bit rails. -/
theorem orientFull_slots (letter : Wire) (L : StairCodec.Layout) (B : Nat)
    (x y : Wire) :
    gateSlots (StairV3Primitives.orientFull letter L B x y) = 3 * (B + 1) := by
  rw [StairV3Primitives.orientFull, swapRegisters_gateSlots]
  simp [StairCodec.reg]

theorem orient_slots (i B : Nat) (hB : 512 - i = B) :
    gateSlots (StairV3Primitives.orient i) = 3 * (B + 1) := by
  rw [StairV3Primitives.orient, orientFull_slots, hB]


theorem tickReverse_slots (i : Nat) (h0 : 425 ≤ i) (h1 : i ≤ 500)
    (hB : 512 - i ∈ budgets) :
    gateSlots (StairPhysicalPrimitives.tickReverse i) =
      gateSlots (W.ReverseCarry.compactReceiverTick base i) :=
  StairSlotsLib.receiverTick_slots_map _ base i (by omega) (by omega)
    (segmentMap_pool_nodup _ hB) base_pool_nodup




/-! ## Groups: hosting is a rebinding of the placed loaned groups -/

theorem hostedGroup_slots_le (roles hosts : List Wire) (divide : Bool)
    (d first count : Nat) (hd : d ≤ 68) :
    gateSlots (StairLoan.rebindMany roles hosts
        (renameProgram (OB5.sig 511) (StairGroups.groups divide d first count))) ≤
      gateSlots (Rolling1588.groups divide first count) + 280 * (d * count) := by
  rw [StairSlotsLib.rebindMany_slots, rename_gateSlots, ← Nat.mul_assoc]
  exact StairSlotsLib.groups_slots_le divide d first count hd

theorem v3_groups_le68 (d first count : Nat) (hg : (d, first, count) ∈ v3Plan.groups) :
    d ≤ 68 := by
  simp only [v3Plan, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hg
  omega

theorem v3GroupFacts (h : StairHostsSchedule.HostPlan) : GroupFacts h v3Costs where
  group := by
    intro divide d first count hg
    rw [StairHostsSchedule.hostedGroup, StairSchedule.placedGroups]
    exact hostedGroup_slots_le _ _ divide d first count (v3_groups_le68 d first count hg)

/-! ## Boundary programs -/

theorem mappedAddLoan_units10_slots_le (d : Nat) (roles : List Wire)
    (bits : List MappedBit) (ys cs : List Wire) (cin : Wire)
    (hb : bits.length = ys.length) (hc : cs.length + 1 = ys.length)
    (hd : d <= cs.length) (hu : ∀ b ∈ bits, StairSlotsLib.MappedUnit10 b) :
    gateSlots (StairLoan.mappedAddLoan d roles bits ys cs cin) <=
      gateSlots (mappedAdd bits ys cs cin) + 10 * d := by
  have len := StairLoan.mappedLayers_length bits ys cs cin hb hc
  have bound := StairSlotsLib.emitLoan_slots_le10 d roles
    (StairLoan.mappedLayers bits ys cs cin)
    (StairLoan.mappedTop bits ys cs cin)
    (by omega)
    (StairSlotsLib.mappedLayers_slotUnit10 bits ys cs cin hu)
  rw [← StairLoan.mappedAdd_as_sweep] at bound
  simpa only [StairLoan.mappedAddLoan] using bound

theorem mappedSubLoan_units10_slots_le (d : Nat) (roles : List Wire)
    (bits : List MappedBit) (ys cs : List Wire) (cin : Wire)
    (hb : bits.length = ys.length) (hc : cs.length + 1 = ys.length)
    (hd : d <= cs.length) (hu : ∀ b ∈ bits, StairSlotsLib.MappedUnit10 b) :
    gateSlots (StairLoan.mappedSubLoan d roles bits ys cs cin) <=
      gateSlots (mappedSub bits ys cs cin) + 10 * d := by
  have h := mappedAddLoan_units10_slots_le d roles bits ys cs cin hb hc hd hu
  simp only [StairLoan.mappedSubLoan, mappedSub, gateSlots_append] at h ⊢
  omega

theorem lowCorrection_units10 (L : BalancedConvert.Layout) :
    ∀ b ∈ HalfConvert.lowCorrection L, StairSlotsLib.MappedUnit10 b := by
  intro b hb
  simp only [HalfConvert.lowCorrection, List.mem_map, List.mem_range] at hb
  obtain ⟨i, _, rfl⟩ := hb
  split
  · exact StairSlotsLib.mappedConstantBit_some_unit10 L.flag true
  · exact StairSlotsLib.mappedConstantBit_some_unit10 L.flag false

theorem lowCorrection_ladder (L : BalancedConvert.Layout) (hw : L.Widths) :
    (HalfConvert.lowCorrection L).length = L.low.length ∧
      (L.carry.take 254).length + 1 = L.low.length ∧
      (L.carry.take 254).length = 254 := by
  have l : (HalfConvert.lowCorrection L).length = 255 := by
    simp [HalfConvert.lowCorrection]
  have w : L.low.length = 255 ∧ L.carry.length = 255 := hw
  refine ⟨?_, ?_, ?_⟩
  · rw [l, w.1]
  · simp only [List.length_take, w.1, w.2]
    omega
  · simp only [List.length_take, w.2]
    omega

/-- LT8's loaned canonicalisation: at most `10 d` slots over the record. -/
theorem canonicalLoan_slots_le (d : Nat) (roles : List Wire)
    (L : BalancedConvert.Layout) (hw : L.Widths) (hd : d ≤ 254) :
    gateSlots (StairBoundaryLoan.canonicalLoan d roles L) ≤
      gateSlots (HalfConvert.canonical L) + 10 * d := by
  obtain ⟨l1, l2, l3⟩ := lowCorrection_ladder L hw
  have sub := mappedSubLoan_units10_slots_le d roles _ _ _ L.cin l1 l2
    (by omega) (lowCorrection_units10 L)
  rw [StairBoundaryLoan.canonicalLoan, HalfConvert.canonical]
  simp only [gateSlots_append]
  omega

/-- LT8's loaned centering: at most `10 d` slots over the record. -/
theorem centerLoan_slots_le (d : Nat) (roles : List Wire)
    (L : BalancedConvert.Layout) (hw : L.Widths) (hd : d ≤ 254) :
    gateSlots (StairBoundaryLoan.centerLoan d roles L) ≤
      gateSlots (HalfConvert.center L) + 10 * d := by
  obtain ⟨l1, l2, l3⟩ := lowCorrection_ladder L hw
  have add := mappedAddLoan_units10_slots_le d roles _ _ _ L.cin l1 l2
    (by omega) (lowCorrection_units10 L)
  rw [StairBoundaryLoan.centerLoan, HalfConvert.center]
  simp only [gateSlots_append]
  omega

theorem canon760Loan_slots_le :
    gateSlots StairBoundaryLoan.canon760Loan ≤ gateSlots R2SqEp760.canon760 + 430 := by
  -- LT44 (replay budget): `10 * 44` is rewritten to `440` by an equation.  Through the old
  -- definitional cast (`exact` up to `10 * 44 = 440`) the kernel's `Nat.add` reduction
  -- evaluated `gateSlots` of the whole concrete converter (≈ 10-15 s).
  have h := canonicalLoan_slots_le 43 StairBoundaryLoan.canonRoles
    StairBoundaryLoan.converterLayout760
    StairBoundaryLoan.converterLayout760_facts.widths (by omega)
  rw [show (10 : Nat) * 43 = 430 from rfl] at h
  rw [StairBoundaryLoan.canon760Loan, StairBoundaryLoan.canon760_eq]
  exact h

theorem center760Loan_slots_le :
    gateSlots StairBoundaryLoan.center760Loan ≤ gateSlots R2SqEp760.center760 + 430 := by
  -- LT44 (replay budget): `10 * 44` is rewritten to `440` by an equation.  Through the old
  -- definitional cast (`exact` up to `10 * 44 = 440`) the kernel's `Nat.add` reduction
  -- evaluated `gateSlots` of the whole concrete converter (≈ 10-15 s).
  have h := centerLoan_slots_le 43 StairBoundaryLoan.canonRoles
    StairBoundaryLoan.converterLayout760
    StairBoundaryLoan.converterLayout760_facts.widths (by omega)
  rw [show (10 : Nat) * 43 = 430 from rfl] at h
  rw [StairBoundaryLoan.center760Loan, StairBoundaryLoan.center760_eq]
  exact h

theorem v3BoundaryFacts (h : StairHostsSchedule.HostPlan) :
    BoundaryFacts h v3Boundary1806 where
  -- LT41 + LT44 (replay budget): every field is brought to the lemma's statement by rewriting
  -- with equations.  Through a definitional cast (`+ v3Boundary1806.divEnd` against `+ 10000`,
  -- `show` + `omega`) the kernel's `Nat.add` reduction evaluated `gateSlots` of the concrete
  -- record programs (115 s of kernel time in this one declaration).
  divEnd := by
    rw [show v3Boundary1806.divEnd = 10000 from rfl, StairConcrete.bestLoans_divEndpoint]
    exact divLoan_slots_le
  multEnd := by
    have e0 : StairHostsSchedule.hostedEndpoint h false 68 =
        renameProgram (OB5.sig 511) (StairEndpointLoan44.endPacket760Loan44 false) := by
      simp only [StairHostsSchedule.hostedEndpoint, StairSchedule.placedEndPacket,
        StairConcrete.bestLoans, StairConcrete.endPacket, Bool.false_eq_true, if_false, if_true,
        ite_true, ite_false, reduceIte]
    rw [show v3Boundary1806.multEnd = 30000 from rfl, e0, rename_gateSlots]
    exact mult44_slots_le
  canon := by
    rw [show v3Boundary1806.canon = 430 from rfl,
      show StairConcrete.bestLoans.canon = StairBoundaryLoan.canon760Loan from rfl]
    exact canon760Loan_slots_le
  center := by
    rw [show v3Boundary1806.center = 430 from rfl,
      show StairConcrete.bestLoans.center = StairBoundaryLoan.center760Loan from rfl]
    exact center760Loan_slots_le

/-! ## Field 11 on CANON v3 -/





end ECDSAAdd.Entrant.StairSlotsPlan

end
end Merge_StairSlotsV3_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairSquareEntryRSites_at_StairSideA` -/
section Merge_StairSquareEntryRSites_at_StairSideA

/-! # LT40 U5: field-12 piece fact for the new square tail `entryRH` -/

section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false

namespace ECDSAAdd.Entrant.StairSquareEntryR

open ECDSAAdd Arithmetic Secp256k1 ControlledPointLayout MappedCompressed CompressedPointDialog
  CompressedAllocation CompressedFieldSupport DirectSkywalk E1QubitPlacement
  E1ReflectedPlacement StairSquareHolesCore

attribute [local irreducible] ECDSAAdd.run ECDSAAdd.wires

/-! ## Field-12 piece fact -/

def holes39Nat : List Wire := List.range' 4840 35 ++ List.range' 4876 4

theorem holes39_eq : StairCertificate.holes39 = holes39Nat := by
  -- K4-B (replay budget): pool wires in closed form (`poolWire_eq`) instead of list lookups
  have e : StairCertificate.holes39 = StairCertificate.holeIndices39.map (fun i => 4115 + i) := by
    unfold StairCertificate.holes39
    apply List.map_congr_left
    intro i hi
    apply StairHoleSupport.poolWire_eq
    simp only [StairCertificate.holeIndices39, List.mem_append, List.mem_range'_1] at hi
    omega
  rw [e]
  decide +kernel









/-! K4-B (replay budget): `entryR_sites_goodB` by affine intervals.  On each interval of the
`mS5` labels every literal exchange of `e1B` / `ugB` is the identity and `pwB` is one interval
shift, so the test is proved symbolically; only a dozen exceptional labels are evaluated. -/






















end ECDSAAdd.Entrant.StairSquareEntryR

end
end Merge_StairSquareEntryRSites_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairSquareSitesK_at_StairSideA` -/
section Merge_StairSquareSitesK_at_StairSideA

/-! # LT40 U6: kernel-checked site tables for the arena half of field 12 (no proofs to edit here) -/

section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace ECDSAAdd.Entrant.StairSquareSites

open ECDSAAdd Arithmetic Arithmetic.CuccaroStreamedSquareWideLayout ControlledPointLayout Challenge Baselines
  StairSquareContract StairSquareAssembly

/-! ## LT48 (replay budget): closed forms of the placement maps.
`Baselines.layout.core.poolWire i` is `List.getD` on `List.range' 4115 5699`, which the kernel walks on every
call; every map below is rewritten once (by proof) into Nat arithmetic, and the arena list test into the
interval test `StairPhysicalLayout.arenaB`, so the per-wire kernel checks are arithmetic. -/
namespace LT48K



theorem pw_fun : Baselines.layout.core.poolWire = pwF := funext pw_eq



def blockF (n x : Nat) : Nat :=
  if 4630 ≤ x ∧ x < 4630 + n then x + 261 else if 4891 ≤ x ∧ x < 4891 + n then x - 261 else x

theorem blockF_succ (n x : Nat) (hn : n + 1 ≤ 202) :
    swF (4630 + n) (4891 + n) (blockF n x) = blockF (n + 1) x := by
  unfold swF blockF
  by_cases a : 4630 ≤ x ∧ x < 4630 + n
  · have a' : 4630 ≤ x ∧ x < 4630 + (n + 1) := by omega
    have b1 : ¬ (x + 261 = 4630 + n) := by omega
    have b2 : ¬ (x + 261 = 4891 + n) := by omega
    rw [if_pos a, if_neg b1, if_neg b2, if_pos a']
  · by_cases b : 4891 ≤ x ∧ x < 4891 + n
    · have a' : ¬ (4630 ≤ x ∧ x < 4630 + (n + 1)) := by omega
      have b' : 4891 ≤ x ∧ x < 4891 + (n + 1) := by omega
      have b1 : ¬ (x - 261 = 4630 + n) := by omega
      have b2 : ¬ (x - 261 = 4891 + n) := by omega
      rw [if_neg a, if_pos b, if_neg b1, if_neg b2, if_neg a', if_pos b']
    · rw [if_neg a, if_neg b]
      by_cases c : x = 4630 + n
      · have a' : 4630 ≤ x ∧ x < 4630 + (n + 1) := by omega
        rw [if_pos c, if_pos a']
        omega
      · by_cases d : x = 4891 + n
        · have a' : ¬ (4630 ≤ x ∧ x < 4630 + (n + 1)) := by omega
          have b' : 4891 ≤ x ∧ x < 4891 + (n + 1) := by omega
          rw [if_neg c, if_pos d, if_neg a', if_pos b']
          omega
        · have a' : ¬ (4630 ≤ x ∧ x < 4630 + (n + 1)) := by omega
          have b' : ¬ (4891 ≤ x ∧ x < 4891 + (n + 1)) := by omega
          rw [if_neg c, if_neg d, if_neg a', if_neg b']

theorem blockPerm_eq (n : Nat) (hn : n ≤ 202) (x : Nat) :
    Square5Placement.blockPerm Baselines.layout n x = blockF n x := by
  induction n with
  | zero =>
    rw [Square5Placement.blockPerm, Equiv.refl_apply]
    unfold blockF
    rw [if_neg (by omega), if_neg (by omega)]
  | succ n ih =>
    have e1 : pwF (515 + n) = 4630 + n := by unfold pwF; rw [if_pos (by omega)]; omega
    have e2 : pwF (776 + n) = 4891 + n := by unfold pwF; rw [if_pos (by omega)]; omega
    rw [Square5Placement.blockPerm, Equiv.trans_apply, ih (by omega), pw_eq, pw_eq, swap_eq, e1, e2]
    exact blockF_succ n x hn

/-- `placeFn` (= `SquareCarryLoan719BF.place L0`): `blockPerm L0 202` then nine pool swaps. -/
def placeF (x : Nat) : Nat :=
  swF (pwF 718) (pwF 907) (swF (pwF 768) (pwF 775) (swF (pwF 769) (pwF 1539)
    (swF (pwF 1286) (pwF 1538) (swF (pwF 1285) (pwF 1537) (swF (pwF 770) (pwF 1536)
      (swF (pwF 767) (pwF 1532) (swF (pwF 765) (pwF 1531) (swF (pwF 766) (pwF 1530) (blockF 202 x)))))))))

theorem placeFn_eq (x : Wire) : placeFn x = placeF x := by
  simp only [placeFn, placeF, ControlLoan1589Square.swap, Prefix1590Square.swap, PrefixFrontierSquare1591.swap,
    OwnDiagAll12PlacedQ7.swap, OwnDiagAll12PlacedQ6.swap, OwnQ5Square.swap, OwnQ4Square.swap, OwnGuardSquare.swap,
    OwnPlusSquare.swap, blockPerm_eq 202 (le_refl _), pw_eq, swap_eq]

/-- `StairSiteAvoidance.UG` (`FlagTop.rho`, the double-select swap, `Wrapper5.U`). -/
def UGF (q : Nat) : Nat :=
  swF (pwF 684) (pwF 717) (swF 9815 0 (swF 9815 (pwF 1540) (swF 4112 (pwF 684) (swF 4113 9814
    (swF (pwF 684) (pwF 717) (swF 1 (pwF 1400) q))))))




/-- The arena list test is the interval test `arenaB`. -/
theorem arena_dec (v : Nat) :
    decide (v ∈ StairPhysicalLayout.arenaNat) = StairPhysicalLayout.arenaB v := by
  by_cases h : StairPhysicalLayout.arenaB v = true
  · rw [h]
    exact decide_eq_true (StairPhysicalLayout.mem_arenaNat_of v h)
  · have hf : StairPhysicalLayout.arenaB v = false := by simpa using h
    rw [hf]
    apply decide_eq_false
    intro hm
    simp only [StairPhysicalLayout.arenaB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at h
    simp only [StairPhysicalLayout.arenaNat, List.mem_append, List.mem_cons, List.mem_range'_1,
      List.not_mem_nil, or_false] at hm
    omega

end LT48K

theorem placeFn_fixes : ∀ q ∈ StairSquareEntryR.holes39Nat, placeFn q = q := by
  simp only [LT48K.placeFn_eq]
  decide +kernel

def bad12 : List Nat := [1800,766,765,767,770,1285,1286,769,768,718,719,760]


def LT48K.bridgeF (y : Nat) : Bool :=
  decide (y ∈ bad12.map LT48K.pwF) ||
    (StairPhysicalLayout.arenaB (LT48K.UGF y) && decide (LT48K.UGF y ∉ StairPhysicalLayout.oldHolesNat))


/-! ## K4-D (replay budget): closed-form bit masks and interval checks

The per-wire site tests are replaced by bits of closed-form masks (`K4D.YM`, `K4D.ZM`), tied to the original
predicates by symbolic soundness lemmas; the kernel then checks each wire range with one comparison
`(m >>> a) % 2 ^ n = 2 ^ n - 1` instead of evaluating the placement maps wire by wire. -/
namespace K4D

/-- Mask of the interval `[a, a + n)`. -/
def rM (a n : Nat) : Nat := (2 ^ n - 1) <<< a

theorem testBit_rM (a n v : Nat) : (rM a n).testBit v = (decide (a ≤ v) && decide (v < a + n)) := by
  unfold rM
  rw [Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
  by_cases h1 : a ≤ v
  · simp only [ge_iff_le, h1, decide_true, Bool.true_and]
    exact decide_eq_decide.mpr (by omega)
  · simp only [ge_iff_le, h1, decide_false, Bool.false_and]

/-- `a` without the bits of `b`. -/
def andNot (a b : Nat) : Nat := a ^^^ (a &&& b)

theorem testBit_andNot (a b i : Nat) : (andNot a b).testBit i = (a.testBit i && !b.testBit i) := by
  unfold andNot
  rw [Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl

theorem maskOf_append (l1 l2 : List Nat) :
    StairLoan.maskOf (l1 ++ l2) = StairLoan.maskOf l1 ||| StairLoan.maskOf l2 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_or, StairLoan.testBit_maskOf, List.mem_append, Bool.decide_or]

theorem maskOf_range' (a n : Nat) : StairLoan.maskOf (List.range' a n) = rM a n := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [StairLoan.testBit_maskOf, testBit_rM, List.mem_range'_1, Bool.decide_and]

/-- A whole interval of `f`-good wires from one mask comparison. -/
theorem all_range (f : Nat → Bool) (m : Nat) (hm : ∀ y, m.testBit y = true → f y = true)
    (a n : Nat) (h : (m >>> a) % 2 ^ n = 2 ^ n - 1) : (List.range' a n).all f = true := by
  rw [List.all_eq_true]
  intro y hy
  rw [List.mem_range'_1] at hy
  apply hm
  have hlt : y - a < n := by omega
  have hy' : a + (y - a) = y := by omega
  have e := congrArg (fun t => Nat.testBit t (y - a)) h
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one, hlt,
    decide_true, Bool.true_and, hy'] at e
  exact e

/-- The arena as a closed-form mask (same pieces as `StairPhysicalLayout.arenaNat`). -/
def AM : Nat := StairLoan.maskOf [1] ||| rM 2 256 ||| rM 258 256 ||| StairLoan.maskOf [0, 9815, 9814, 4112] |||
  rM 4115 515 ||| rM 4833 311 ||| rM 5399 257 ||| StairLoan.maskOf [5915]

theorem AM_eq : StairLoan.maskOf StairPhysicalLayout.arenaNat = AM := by
  simp only [StairPhysicalLayout.arenaNat, maskOf_append, maskOf_range', AM]

def HM : Nat := StairLoan.maskOf StairPhysicalLayout.oldHolesNat

/-- Good physical sites: arena minus the old omissions. -/
def GM : Nat := andNot AM HM

theorem GM_spec (v : Nat) :
    GM.testBit v = (StairPhysicalLayout.arenaB v && decide (v ∉ StairPhysicalLayout.oldHolesNat)) := by
  have hA : AM.testBit v = StairPhysicalLayout.arenaB v := by
    rw [← AM_eq, StairLoan.testBit_maskOf, LT48K.arena_dec]
  unfold GM HM
  rw [testBit_andNot, hA, StairLoan.testBit_maskOf]
  simp only [decide_not]

theorem swF_id (a b x : Nat) (ha : x ≠ a) (hb : x ≠ b) : LT48K.swF a b x = x := by
  unfold LT48K.swF
  rw [if_neg ha, if_neg hb]

/-- The ten wires moved by `UGF`. -/
def ugMoved : List Nat := [4799, 4832, 9815, 0, 5655, 4112, 4113, 9814, 1, 5515]

def UM : Nat := StairLoan.maskOf ugMoved

theorem UGF_id (y : Nat) (h : UM.testBit y = false) : LT48K.UGF y = y := by
  have hy := StairLoan.not_mem_of_maskOf h
  simp only [ugMoved, List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hy
  have e1 : LT48K.pwF 684 = 4799 := by decide
  have e2 : LT48K.pwF 717 = 4832 := by decide
  have e3 : LT48K.pwF 1540 = 5655 := by decide
  have e4 : LT48K.pwF 1400 = 5515 := by decide
  unfold LT48K.UGF
  rw [e1, e2, e3, e4, swF_id 1 5515 y h9 h10, swF_id 4799 4832 y h1 h2, swF_id 4113 9814 y h7 h8,
    swF_id 4112 4799 y h6 h1, swF_id 9815 5655 y h3 h5, swF_id 9815 0 y h3 h4, swF_id 4799 4832 y h1 h2]

theorem mr (a n : Nat) : (List.range n).map (· + a) = List.range' a n := by
  rw [List.range'_eq_map_range]
  exact List.map_congr_left (fun x _ => Nat.add_comm x a)

theorem blk (a n : Nat) (h : a + n ≤ 5699) : wireBlock LT48K.pwF a n = List.range' (4115 + a) n := by
  unfold wireBlock
  rw [← List.map_add_range']
  apply List.map_congr_left
  intro x hx
  rw [List.mem_range'_1] at hx
  unfold LT48K.pwF
  rw [if_pos (by omega)]

/-! ### `bridge_all` -/

def BM : Nat := StairLoan.maskOf (bad12.map LT48K.pwF)

/-- The sites moved by `UGF` (checked directly). -/
def bridgeSpecial : List Nat := [4113, 4832, 5515, 5655]

/-- `bridgeF`-good wires: (`bad12` or good) and not moved by `UGF`, or one of the checked moved sites. -/
def YM : Nat := andNot (BM ||| GM) UM ||| StairLoan.maskOf bridgeSpecial

theorem bridgeSpecial_ok : ∀ y ∈ bridgeSpecial, LT48K.bridgeF y = true := by
  decide +kernel

theorem YM_sound (y : Nat) (h : YM.testBit y = true) : LT48K.bridgeF y = true := by
  unfold YM at h
  rw [Nat.testBit_or, Bool.or_eq_true] at h
  rcases h with h | h
  · rw [testBit_andNot, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨hq, hu⟩ := h
    unfold LT48K.bridgeF
    rw [UGF_id y hu]
    rw [Nat.testBit_or, GM_spec] at hq
    unfold BM at hq
    rw [StairLoan.testBit_maskOf] at hq
    exact hq
  · exact bridgeSpecial_ok y (StairLoan.mem_of_maskOf h)

theorem sites_eq : OB5Support.sites layout =
    4113 :: List.range' 2 256 ++ List.range' 258 256 ++
      (List.range' 4115 515 ++ List.range' 4832 312 ++ List.range' 5399 257 ++ [5915]) := by
  have e0 : layout.core.generic = 4113 := rfl
  have ex : layout.point.x = List.range' 2 256 := mr 2 256
  have ey : layout.point.y = List.range' 258 256 := mr 258 256
  have b1 : wireBlock LT48K.pwF 0 515 = List.range' 4115 515 := blk 0 515 (by decide)
  have b2 : wireBlock LT48K.pwF 717 312 = List.range' 4832 312 := blk 717 312 (by decide)
  have b3 : wireBlock LT48K.pwF 1284 257 = List.range' 5399 257 := blk 1284 257 (by decide)
  have b4 : LT48K.pwF 1800 = 5915 := by decide
  simp only [OB5Support.sites, OB5Support.poolSites, LT48K.pw_fun, e0, ex, ey, b1, b2, b3, b4]

end K4D



def LT48K.bodyGoodF (x : Nat) : Bool :=
  decide (x = LT48K.pwF 646) ||
    (StairPhysicalLayout.arenaB (LT48K.UGF (LT48K.placeF (LT48K.swF 4834 5093 (LT48K.swF 4875 5478 x)))) &&
      decide (LT48K.UGF (LT48K.placeF (LT48K.swF 4834 5093 (LT48K.swF 4875 5478 x))) ∉
        StairPhysicalLayout.oldHolesNat))


/-! ### K4-D: `bodyGood_all` -/
namespace K4D

/-- The 18 wires moved by the nine pool swaps of `placeF`. -/
def placeMoved : List Nat :=
  [4881, 5645, 4880, 5646, 4882, 5647, 4885, 5651, 5400, 5652, 5401, 5653, 4884, 5654, 4883, 4890, 4833, 5022]

def PM : Nat := StairLoan.maskOf placeMoved

/-- `placeF` with its pool swaps evaluated. -/
def placeL (z : Nat) : Nat :=
  LT48K.swF 4833 5022 (LT48K.swF 4883 4890 (LT48K.swF 4884 5654 (LT48K.swF 5401 5653 (LT48K.swF 5400 5652
    (LT48K.swF 4885 5651 (LT48K.swF 4882 5647 (LT48K.swF 4880 5646 (LT48K.swF 4881 5645 z))))))))

theorem placeF_eq (x : Nat) : LT48K.placeF x = placeL (LT48K.blockF 202 x) := rfl

theorem placeL_id (z : Nat) (h : PM.testBit z = false) : placeL z = z := by
  have hy := StairLoan.not_mem_of_maskOf h
  simp only [placeMoved, List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ := hy
  unfold placeL
  rw [swF_id 4881 5645 z h1 h2, swF_id 4880 5646 z h3 h4, swF_id 4882 5647 z h5 h6, swF_id 4885 5651 z h7 h8,
    swF_id 5400 5652 z h9 h10, swF_id 5401 5653 z h11 h12, swF_id 4884 5654 z h13 h14,
    swF_id 4883 4890 z h15 h16, swF_id 4833 5022 z h17 h18]

/-- The wires moved by `sqSwap` / `foldPerm`. -/
def bodyIn : List Nat := [4875, 5478, 4834, 5093]

def SM : Nat := StairLoan.maskOf bodyIn

theorem inner_id (x : Nat) (h : SM.testBit x = false) :
    LT48K.swF 4834 5093 (LT48K.swF 4875 5478 x) = x := by
  have hy := StairLoan.not_mem_of_maskOf h
  simp only [bodyIn, List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
  obtain ⟨h1, h2, h3, h4⟩ := hy
  rw [swF_id 4875 5478 x h1 h2, swF_id 4834 5093 x h3 h4]

theorem blockF_R1 (x : Nat) (h : (rM 4630 202).testBit x = true) : LT48K.blockF 202 x = 261 + x := by
  rw [testBit_rM, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  unfold LT48K.blockF
  rw [if_pos h, Nat.add_comm]

theorem blockF_R0 (x : Nat) (h : (rM 4630 202 ||| rM 4891 202).testBit x = false) :
    LT48K.blockF 202 x = x := by
  rw [Nat.testBit_or, Bool.or_eq_false_iff, testBit_rM, testBit_rM] at h
  obtain ⟨h1, h2⟩ := h
  have c1 : ¬(4630 ≤ x ∧ x < 4630 + 202) := fun hc => by
    rw [decide_eq_true hc.1, decide_eq_true hc.2] at h1
    exact absurd h1 (by decide)
  have c2 : ¬(4891 ≤ x ∧ x < 4891 + 202) := fun hc => by
    rw [decide_eq_true hc.1, decide_eq_true hc.2] at h2
    exact absurd h2 (by decide)
  unfold LT48K.blockF
  rw [if_neg c1, if_neg c2]

/-- Body wires checked directly (moved by a swap, or `normFlag`). -/
def bodySpecial : List Nat := [4113, 4761, 4832, 4833, 4834, 4875, 4880, 4881, 4882, 4883, 4884, 4885]

theorem bodySpecial_ok : ∀ x ∈ bodySpecial, LT48K.bodyGoodF x = true := by
  decide +kernel

/-- `bodyGoodF`-good wires: `blockF` image good and not moved by any swap, or one of the checked wires. -/
def ZM : Nat :=
  andNot (((andNot GM (PM ||| UM) >>> 261) &&& rM 4630 202) |||
    andNot (andNot GM (PM ||| UM)) (rM 4630 202 ||| rM 4891 202)) SM ||| StairLoan.maskOf bodySpecial

theorem ZM_sound (x : Nat) (h : ZM.testBit x = true) : LT48K.bodyGoodF x = true := by
  unfold ZM at h
  rw [Nat.testBit_or, Bool.or_eq_true] at h
  rcases h with h | h
  · rw [testBit_andNot, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨hA, hS⟩ := h
    have hz : (andNot GM (PM ||| UM)).testBit (LT48K.blockF 202 x) = true := by
      rw [Nat.testBit_or, Bool.or_eq_true] at hA
      rcases hA with hA | hA
      · rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftRight] at hA
        rw [blockF_R1 x hA.2]
        exact hA.1
      · rw [testBit_andNot, Bool.and_eq_true, Bool.not_eq_true'] at hA
        rw [blockF_R0 x hA.2]
        exact hA.1
    rw [testBit_andNot, Bool.and_eq_true, Bool.not_eq_true', Nat.testBit_or, Bool.or_eq_false_iff] at hz
    obtain ⟨hG, hP, hU⟩ := hz
    unfold LT48K.bodyGoodF
    rw [inner_id x hS, placeF_eq, placeL_id _ hP, UGF_id _ hU, ← GM_spec, hG, Bool.or_true]
  · exact bodySpecial_ok x (StairLoan.mem_of_maskOf h)

theorem K0W_eq : K0.wires = List.range' 258 256 ++ List.range' 2 256 ++ List.range' 4115 258 ++
    List.range' 4373 128 ++ List.range' 4501 256 ++ List.range' 4757 7 ++ List.range' 4764 126 := by
  have hp : L0.dialogPool = List.range' 4115 2613 := List.take_range'_of_length_ge (by decide)
  have e1 : L0.dialogPool.take 258 = List.range' 4115 258 := by
    rw [hp]; exact List.take_range'_of_length_ge (by decide)
  have e2 : (L0.dialogPool.drop 258).take 128 = List.range' 4373 128 := by
    rw [hp, List.drop_range']; exact List.take_range'_of_length_ge (by decide)
  have e3 : (L0.dialogPool.drop 386).take 256 = List.range' 4501 256 := by
    rw [hp, List.drop_range']; exact List.take_range'_of_length_ge (by decide)
  have e4 : (L0.dialogPool.drop 649).take 126 = List.range' 4764 126 := by
    rw [hp, List.drop_range']; exact List.take_range'_of_length_ge (by decide)
  have ex : L0.point.x = List.range' 2 256 := mr 2 256
  have ey : L0.point.y = List.range' 258 256 := mr 258 256
  have e7 : [LT48K.pwF 642, LT48K.pwF 643, LT48K.pwF 644, LT48K.pwF 645, LT48K.pwF 646, LT48K.pwF 647,
      LT48K.pwF 648] = List.range' 4757 7 := by decide
  simp only [CuccaroStreamedSquareWideLayout.wires, CuccaroStreamedSquareLayout.wires,
    ControlledPointLayout.dialogStreamedSquareWide, ControlledPointLayout.dialogStreamedSquare,
    LT48K.pw_fun, ex, ey, e1, e2, e3, e4, e7]

end K4D



def LT48K.hostGoodF (n : Nat) : Bool :=
  StairPhysicalLayout.arenaB (LT48K.UGF (LT48K.placeF (LT48K.pwF n))) &&
    decide (LT48K.UGF (LT48K.placeF (LT48K.pwF n)) ∉ StairPhysicalLayout.oldHolesNat)


end ECDSAAdd.Entrant.StairSquareSites

end
end Merge_StairSquareSitesK_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairSquareFinalSites_at_StairSideA` -/
section Merge_StairSquareFinalSites_at_StairSideA

/-! # LT40 U6: field 12's `square` piece for the new square -/

section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.StairSquareFinal

open ECDSAAdd Arithmetic ControlledPointLayout Secp256k1 CompressedPointDialog
  StairSquareContract StairSquareAssembly StairSquareSites

attribute [local irreducible] ECDSAAdd.run ECDSAAdd.wires

theorem memCert (hl : List Wire) (hsub : hl.Sublist StairSqLoopA.holes) :
    ∀ q ∈ hl, q ∈ StairCertificate.holes39 := fun q hq => hsub.subset hq



/-! ## The full hole list -/

theorem holes_refl : StairSqLoopA.holes.Sublist StairSqLoopA.holes := List.Sublist.refl _




end ECDSAAdd.Entrant.StairSquareFinal

end
end Merge_StairSquareFinalSites_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairWireCheck_at_StairSideA` -/
section Merge_StairWireCheck_at_StairSideA

/-!
# List-level wire checks (LT20)

`wires P` is a `Finset` union, which is expensive to evaluate in the kernel.
This module gives a list-level description of the wires of an instruction and
two Boolean checks over a concrete program, each with a soundness theorem, so
static touch/avoid facts about concrete programs can be closed by
`decide +kernel` on a `Bool` equation.
-/

section

set_option autoImplicit false

namespace ECDSAAdd.Entrant.StairWireCheck

open ECDSAAdd

/-- Wires of a correction list, as a list. -/
def corrWs : List Correction → List Wire
  | [] => []
  | .Z t :: cs => t :: corrWs cs
  | .CZ a b :: cs => a :: b :: corrWs cs

/-- Wires of an instruction, as a list. -/
def instrWs : Instr → List Wire
  | .X t => [t]
  | .CX c t => [c, t]
  | .CCX a b t => [a, b, t]
  | .measureX t c0 c1 => t :: (corrWs c0 ++ corrWs c1)

theorem mem_corrWs (q : Wire) (cs : List Correction) :
    q ∈ corrWs cs ↔ q ∈ correctionWires cs := by
  induction cs with
  | nil => simp [corrWs, correctionWires]
  | cons c cs ih =>
      cases c <;> simp [corrWs, correctionWires, ih]

theorem mem_instrWs (q : Wire) (i : Instr) : q ∈ instrWs i ↔ q ∈ i.wires := by
  cases i <;> simp [instrWs, Instr.wires, mem_corrWs]

theorem mem_wires (q : Wire) (P : Program) :
    q ∈ wires P ↔ ∃ i ∈ P, q ∈ instrWs i := by
  induction P with
  | nil => simp [wires]
  | cons i P ih =>
      simp only [wires, Finset.mem_union, ih, List.mem_cons, mem_instrWs]
      constructor
      · rintro (h | ⟨j, hj, hq⟩)
        · exact ⟨i, Or.inl rfl, h⟩
        · exact ⟨j, Or.inr hj, hq⟩
      · rintro ⟨j, hj | hj, hq⟩
        · exact Or.inl (hj ▸ hq)
        · exact Or.inr ⟨j, hj, hq⟩





/-! ## Good physical sites (fast list form) -/

/-- Inside the record arena, not an old omission, not one of the 44 new
omissions. -/
def goodNat (q : Wire) : Bool :=
  decide (q ∈ StairPhysicalLayout.arenaNat) &&
    decide (q ∉ StairPhysicalLayout.oldHolesNat) &&
    decide (q ∉ StairPhysicalLayout.newHolesNat)

theorem goodNat_spec {q : Wire} (h : goodNat q = true) :
    q ∈ StairHoleSupport.recordArena ∧ q ∉ StairHoleSupport.oldHoles ∧
      q ∉ StairPhysicalInventory.physicalHoles := by
  rw [StairPhysicalLayout.recordArena_eq, StairPhysicalLayout.oldHoles_eq,
    StairPhysicalLayout.physicalHoles_eq_nat]
  simp only [goodNat, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩



/-- The field level before `Prefix1590.borrow` (LT1's `lowPlace`): the map
under which the two first packets of `StairHostsSchedule.entryLowPrefix` /
`exitLowSuffix` land in the final program. -/
def lowPlace (q : Wire) : Wire :=
  StairOuterPlacement.kernelPlace
    ((Equiv.swap FrontierEntry1591Field.work FrontierEntry1591Field.host)
      (HostOB5.hostSwap q))

/-! ## Literal role and host lists of the first packets -/

/-- `StairSchedule.exclusiveRoles` (labels `base 720 .. base 764` without
`base 760`) as literal wires. -/
def exclusiveNat : List Wire := List.range' 736 40 ++ List.range' 777 4

theorem exclusiveRoles_eq_nat : StairSchedule.exclusiveRoles = exclusiveNat := by
  decide +kernel


/-- `StairPhysicalLayout.hosts 87` (the v3 first-packet hosts) as literal
wires. -/
def hosts87Nat : List Wire :=
  [1633, 1631, 1629, 1628, 1626, 1624, 1623, 1621, 1619, 1618, 1616, 1614,
   1613, 1611, 1609, 1608, 1606, 1604, 1603, 1601, 1599, 1598, 1596, 1594,
   1593, 1591, 1589, 1588, 1586, 1584, 1583, 1581, 1579, 1578, 1576, 1574,
   1573, 1571, 1569, 1568, 1566, 1564, 1563, 1561]

theorem hosts87_eq_nat : StairPhysicalLayout.hosts 87 = hosts87Nat := by
  decide +kernel

/-! ## A generic single-pass site check and the support of `rebindMany` -/

/-- Every wire of every instruction of `P` satisfies `c`. -/
def allSites (c : Wire → Bool) (P : Program) : Bool :=
  P.all (fun i => (instrWs i).all c)

theorem allSites_sound (c : Wire → Bool) (P : Program)
    (h : allSites c P = true) : ∀ x ∈ wires P, c x = true := by
  intro x hx
  obtain ⟨i, hi, hw⟩ := (mem_wires x P).mp hx
  exact List.all_eq_true.mp (List.all_eq_true.mp h i hi) x hw

/-- A wire of a rebound program is a host, a role, or a wire of the original
program. -/
theorem rebindMany_support (roles hosts : List Wire) (P : Program) :
    ∀ x ∈ wires (StairLoan.rebindMany roles hosts P),
      x ∈ hosts ∨ x ∈ roles ∨ x ∈ wires P := by
  induction roles generalizing hosts with
  | nil =>
      intro x hx
      exact Or.inr (Or.inr (by simpa only [StairLoan.rebindMany] using hx))
  | cons r rs ih =>
      cases hosts with
      | nil =>
          intro x hx
          exact Or.inr (Or.inr (by simpa only [StairLoan.rebindMany] using hx))
      | cons h hs =>
          intro x hx
          rw [StairLoan.rebindMany, renameProgram_support] at hx
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
          by_cases hyr : y = r
          · subst hyr
            left
            rw [Equiv.swap_apply_left]
            simp
          by_cases hyh : y = h
          · subst hyh
            right; left
            rw [Equiv.swap_apply_right]
            simp
          rw [Equiv.swap_apply_of_ne_of_ne hyr hyh]
          rcases ih hs y hy with h1 | h1 | h1
          · exact Or.inl (List.mem_cons_of_mem _ h1)
          · exact Or.inr (Or.inl (List.mem_cons_of_mem _ h1))
          · exact Or.inr (Or.inr h1)

/-- The per-wire predicate of the first-packet pass: not a host, and either an
exclusive role or a good physical site under `lowPlace`. -/
def firstCheck (w : Wire) : Bool :=
  !decide (w ∈ hosts87Nat) && (decide (w ∈ exclusiveNat) || goodNat (lowPlace w))

theorem hostsGood : hosts87Nat.all (fun h => goodNat (lowPlace h)) = true := by
  -- K6 (replay budget): numeric kernel placement `kernelPlaceB` and interval test `goodB`
  have hB : hosts87Nat.all (fun h => StairPhysicalLayout.goodB (StairPlaceFast.kernelPlaceB
      ((Equiv.swap FrontierEntry1591Field.work FrontierEntry1591Field.host)
        (HostOB5.hostSwap h)))) = true := by
    decide +kernel
  rw [List.all_eq_true] at hB ⊢
  intro w hw
  have g' := StairPhysicalLayout.good_of_goodB _ (hB w hw)
  rw [lowPlace, StairPlaceFast.kernelPlace_eqB]
  simp only [goodNat, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨g'.1, g'.2.1⟩, g'.2.2⟩

/-- An explicit superset of the support of both record first packets
(field-tail labels).  Its periodic parts are the packet-0 history letters. -/
def fpSup (w : Wire) : Bool := decide (w < 2426) && (
  (decide (16 ≤ w) && decide (w ≤ 20)) || (decide (528 ≤ w) && decide (w ≤ 530)) ||
  decide (w = 733) || (decide (736 ≤ w) && decide (w ≤ 775)) ||
  (decide (777 ≤ w) && decide (w ≤ 780)) || (decide (786 ≤ w) && decide (w ≤ 1041)) ||
  (decide (1043 ≤ w) && decide (w ≤ 1048)) ||
  (decide (1051 ≤ w) && decide (w ≤ 1298) &&
    (decide ((w - 1051) % 5 = 0) || decide ((w - 1051) % 5 = 2))) ||
  decide (w = 1556) ||
  (decide (1560 ≤ w) && decide (w ≤ 1810) &&
    (decide ((w - 1560) % 5 = 0) || decide ((w - 1560) % 5 = 2))) ||
  (decide (1812 ≤ w) && decide (w ≤ 1813)) || (decide (2072 ≤ w) && decide (w ≤ 2327)) ||
  decide (w = 2425))

theorem fpSup_lt (w : Wire) (h : fpSup w = true) : w < 2426 := by
  unfold fpSup at h
  simp only [Bool.and_eq_true] at h
  exact of_decide_eq_true h.1

end ECDSAAdd.Entrant.StairWireCheck

end
end Merge_StairWireCheck_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairFirstPacketKernelF_at_StairSideA` -/
section Merge_StairFirstPacketKernelF_at_StairSideA

/-!
# Kernel checks for the record first packet `Rolling1588.placedFirstPacket false`
(LT20).  Iterative Boolean checkers from `StairWireCheck`, closed by
`decide +kernel`.
-/

section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

namespace ECDSAAdd.Entrant.StairFirstPacketKernel

open ECDSAAdd StairWireCheck

/-! ## LT48 (replay budget): structural support instead of one kernel pass over the packet

The kernel pass over the 52k-gate packet cost ≈ 300 s per packet (all of it in generating the
body: three lifetime halves `R2Life760.half760`, the joint kernel, the codec triples).  Here every
piece is bounded by the record's own support lemmas (`tripleMap` has a 6-wire range,
`ControlLoan1589.loanWindow_support`, `R2Life760.half760_support`, `Q6EndpointCell.half_support`
with the six `half_avoid` omissions, `paddedD/GD_support` with `_free`), and `fpSup` is checked on
those envelopes (≈ 3,000 wires).  The touch check reads one bit mask of the shortest prefix. -/
namespace LT48F
open Arithmetic.MappedCompressed Rolling1588
attribute [local irreducible] ECDSAAdd.wires

/-- Every wire of `P` passes `c`. -/
def Ok (c : Wire → Bool) (P : Program) : Prop := ∀ x ∈ wires P, c x = true

theorem ok_of_all {c : Wire → Bool} {P : Program} (h : allSites c P = true) : Ok c P :=
  allSites_sound c P h

theorem allSites_of_ok {c : Wire → Bool} {P : Program} (h : Ok c P) : allSites c P = true := by
  unfold allSites
  rw [List.all_eq_true]
  intro i hi
  rw [List.all_eq_true]
  intro x hx
  exact h x ((StairWireCheck.mem_wires x P).mpr ⟨i, hi, hx⟩)

theorem ok_append {c : Wire → Bool} {A B : Program} (ha : Ok c A) (hb : Ok c B) : Ok c (A ++ B) := by
  intro x hx
  rw [wires_append, Finset.mem_union] at hx
  exact hx.elim (ha x) (hb x)


theorem ok_rename {c : Wire → Bool} (f : Wire → Wire) (P : Program)
    (h : Ok (fun x => c (f x)) P) : Ok c (renameProgram f P) := by
  intro x hx
  rw [ECDSAAdd.renameProgram_support] at hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
  exact h y hy

theorem ok_selW {c : Wire → Bool} (src flag : Wire) (P : Program) (h1 : c src = true)
    (h2 : c flag = true) (hP : Ok c P) : Ok c (SW.selW src flag P) := by
  intro x hx
  rw [SW.selW, wires_append, wires_append, Finset.mem_union, Finset.mem_union] at hx
  rcases hx with (hx | hx) | hx
  · obtain ⟨i, hi, hw⟩ := (StairWireCheck.mem_wires x _).mp hx
    simp only [List.mem_singleton] at hi
    subst hi
    simp only [instrWs, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> assumption
  · exact hP x hx
  · obtain ⟨i, hi, hw⟩ := (StairWireCheck.mem_wires x _).mp hx
    simp only [List.mem_singleton] at hi
    subst hi
    simp only [instrWs, corrWs, List.mem_cons, List.nil_append, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> assumption

theorem ok_loanWindow {c : Wire → Bool} (g0 flag cc : Wire) (P : Program) (hg : c g0 = true)
    (hf : c flag = true) (hP : Ok (fun x => c (Equiv.swap cc g0 x)) P) :
    Ok c (ControlLoan1589.loanWindow g0 flag cc P) := by
  intro x hx
  have h := ControlLoan1589.loanWindow_support g0 flag cc P hx
  rcases Finset.mem_union.mp h with h | h
  · rcases Finset.mem_insert.mp h with rfl | h
    · exact hg
    · rw [Finset.mem_singleton.mp h]
      exact hf
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
    exact hP y hy

theorem tripleMap_mem (a b cc : Nat) (y : Wire) :
    tripleMap a b cc y ∈ [g 0 a, s 0 a, g 0 b, s 0 b, g 0 cc, s 0 cc] := by
  simp only [tripleMap]
  split_ifs <;> simp

theorem ok_triple {c : Wire → Bool} (a b cc : Nat) (P : Program)
    (h : [g 0 a, s 0 a, g 0 b, s 0 b, g 0 cc, s 0 cc].all c = true) : Ok c (triple a b cc P) := by
  apply ok_rename
  intro y _
  exact List.all_eq_true.mp h _ (tripleMap_mem a b cc y)

/-- Envelope of the lifetime half (`Q6EndpointCell.half_support`) and its seven omissions. -/
def env : List Wire := base 2409 :: Q6EndpointCell.ids.map base
def bad : List Wire := [base 760, base 765, base 766, base 767, base 1026, base 1541, base 2312]

theorem half_env (d : Bool) (z : Wire) (hz : z ∈ wires (R2Life760.half760 d)) : z ∈ env ∧ z ∉ bad := by
  obtain ⟨n760, hq⟩ := Finset.mem_erase.mp (R2Life760.half760_support d hz)
  have W := Q6EndpointCell.half_support d base (base 2409) env.toFinset (Finset.Subset.refl _) hq
  refine ⟨List.mem_toFinset.mp W, ?_⟩
  have a1541 := Q6EndpointRetired.half_avoid (fun d => Q6EndpointOmissions.kernel_free d 1541 (by decide)) d
  have a1026 := Q6EndpointFree1026.half_avoid (fun d => Q6EndpointOmissions.kernel_free d 1026 (by decide)) d
  have a2312 := Q6EndpointFree2312.half_avoid (fun d => Q6EndpointOmissions.kernel_free d 2312 (by decide)) d
  have a766 := Q6EndpointFree766.half_avoid (fun d => Q6EndpointOmissions.kernel_free d 766 (by decide)) d
  have a765 := Q6EndpointFree765.half_avoid (fun d => Q6EndpointOmissions.kernel_free d 765 (by decide)) d
  have a767 := Q6EndpointFree767.half_avoid (fun d => Q6EndpointOmissions.kernel_free d 767 (by decide)) d
  intro hb
  simp only [bad, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n760 rfl
  · exact a765 hq
  · exact a766 hq
  · exact a767 hq
  · exact a1026 hq
  · exact a1541 hq
  · exact a2312 hq

theorem ok_halfWindow {c : Wire → Bool} (d : Bool) (a h : Nat) (hg : c (g 0 a) = true)
    (hf : c (base 2409) = true)
    (hh : env.all (fun z => decide (z ∈ bad) ||
      c (Equiv.swap (packetCarry 0) (g 0 a) (Equiv.swap (base 719) (s 0 h) z))) = true) :
    Ok c (halfWindow d 0 a h) := by
  show Ok c (ControlLoan1589.loanWindow (g 0 a) (base 2409) (packetCarry 0)
    (renameProgram (Equiv.swap (base 719) (s 0 h)) (R2Life760.half760 d)))
  apply ok_loanWindow _ _ _ _ hg hf
  apply ok_rename
  intro z hz
  obtain ⟨he, hb⟩ := half_env d z hz
  have t := List.all_eq_true.mp hh z he
  simp only [Bool.or_eq_true, decide_eq_true_eq] at t
  exact t.resolve_left hb

/-- `JointInverse1588.kernelSites` as a list. -/
def kList : List Wire :=
  JointInverse1588.portsJ.r++JointInverse1588.portsJ.y++JointInverse1588.portsJ.carry.take 254++
    [JointInverse1588.portsJ.parity,JointInverse1588.portsJ.lower,JointInverse1588.portsJ.one,
      JointInverse1588.portsJ.sign,base 1028,base 1,base 1032]
def badP : List Wire := [base 0, base 516, base 719, base 1541, base 760]

def maskL : List Nat → Nat
  | [] => 0
  | x :: xs => 2 ^ x ||| maskL xs

theorem testBit_maskL : ∀ (l : List Nat) (q : Nat), (maskL l).testBit q = decide (q ∈ l)
  | [], q => by simp [maskL]
  | x :: xs, q => by
    simp only [maskL, Nat.testBit_or, testBit_maskL xs q, Nat.testBit_two_pow,
      List.mem_cons, Bool.decide_or]
    congr 1
    exact decide_eq_decide.mpr eq_comm




def Q (x : Wire) : Bool := fpSup (OB5.sig 511 (shifted (Placement5.pi 0) x))
/-- `Q` inside the G0 carry loan `G0CarryLoan5.program (base 1028) (base 0) (base 768)`. -/
def QF (x : Wire) : Bool := Q (Equiv.swap (base 768) (base 0) x)

/-! ### K6 (replay budget): kernel-fast forms of `QF` (`cond` / `Nat.ble` / `Nat.beq` only) -/

theorem bleD (a b : Nat) : Nat.ble a b = decide (a ≤ b) := by
  rw [Bool.eq_iff_iff, Nat.ble_eq, decide_eq_true_iff]
theorem bltD (a b : Nat) : Nat.blt a b = decide (a < b) := by
  rw [Bool.eq_iff_iff, Nat.blt_eq, decide_eq_true_iff]
theorem beqD (a b : Nat) : Nat.beq a b = decide (a = b) := by
  rw [Bool.eq_iff_iff, Nat.beq_eq, decide_eq_true_iff]

/-- `fpSup`, kernel-fast. -/
def fpSupB (w : Wire) : Bool := Nat.blt w 2426 && (
  (Nat.ble 16 w && Nat.ble w 20) || (Nat.ble 528 w && Nat.ble w 530) ||
  Nat.beq w 733 || (Nat.ble 736 w && Nat.ble w 775) ||
  (Nat.ble 777 w && Nat.ble w 780) || (Nat.ble 786 w && Nat.ble w 1041) ||
  (Nat.ble 1043 w && Nat.ble w 1048) ||
  (Nat.ble 1051 w && Nat.ble w 1298 &&
    (Nat.beq ((w - 1051) % 5) 0 || Nat.beq ((w - 1051) % 5) 2)) ||
  Nat.beq w 1556 ||
  (Nat.ble 1560 w && Nat.ble w 1810 &&
    (Nat.beq ((w - 1560) % 5) 0 || Nat.beq ((w - 1560) % 5) 2)) ||
  (Nat.ble 1812 w && Nat.ble w 1813) || (Nat.ble 2072 w && Nat.ble w 2327) ||
  Nat.beq w 2425)

theorem fpSup_eqB (w : Wire) : fpSup w = fpSupB w := by
  simp only [fpSupB, bleD, bltD, beqD]; rfl

def sigB (q : Nat) : Nat :=
  cond ((Nat.ble 1301 q && Nat.ble q 1555) || (Nat.ble 2069 (q + 511) && Nat.ble q 1812)) (3113 - q) q

theorem sig_eqB (q : Nat) : OB5.sig 511 q = sigB q := by
  unfold OB5.sig sigB
  simp only [cond_eq_ite, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq]

def pi0B (y : Nat) : Nat :=
  cond (Nat.ble 515 y && Nat.ble y 718) (1030 + 5 * ((y - 515) / 2) + 2 * ((y - 515) % 2))
    (cond (Nat.ble 1030 y && (Nat.ble y 1537 &&
        (Nat.beq ((y - 1030) % 5) 0 || Nat.beq ((y - 1030) % 5) 2)))
      (515 + (2 * ((y - 1030) / 5) + (y - 1030) % 5 / 2)) y)

theorem pi0_eqB (y : Nat) : Placement5.pi0 y = pi0B y := by
  unfold pi0B
  simp only [cond_eq_ite, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq]
  by_cases hw : 515 ≤ y ∧ y ≤ 718
  · rw [if_pos hw]
    have hk : y - 515 < 204 := by omega
    have e : Placement5.W (y - 515) = y := by unfold Placement5.W; omega
    have t := Placement5.pi0_W (y - 515) hk
    rw [e] at t
    rw [t]; rfl
  · rw [if_neg hw]
    by_cases hh : 1030 ≤ y ∧ y ≤ 1537 ∧ ((y - 1030) % 5 = 0 ∨ (y - 1030) % 5 = 2)
    · rw [if_pos hh]
      obtain ⟨h1, h2⟩ := Placement5.hole_recover y hh
      have t := Placement5.pi0_H _ h1
      rw [h2] at t
      rw [t]; rfl
    · rw [if_neg hh]
      exact Placement5.pi0_outside y (fun h => h.elim hw hh)

def piB (y : Nat) : Nat :=
  pi0B (StairPlaceFast.swB 1032 1537 (StairPlaceFast.swB 1030 1535
    (StairPlaceFast.swB 516 1032 (StairPlaceFast.swB 515 1030 y))))

theorem pi_eqB (y : Nat) : Placement5.pi 0 y = piB y := by
  unfold piB
  simp only [Placement5.pi, Equiv.trans_apply, StairPlaceFast.swap_eq_sw, ← StairPlaceFast.swB_eq,
    ← pi0_eqB]
  rfl

def shB (q : Nat) : Nat := cond (Nat.blt q 16) q (piB (q - 16) + 16)

theorem shifted_eqB (q : Nat) : shifted (Placement5.pi 0) q = shB q := by
  show shiftedFn _ q = _
  unfold shiftedFn shB
  rw [cond_eq_ite, ← pi_eqB]
  simp only [Nat.blt_eq]

/-- `QF`, kernel-fast. -/
def QFB (x : Wire) : Bool := fpSupB (sigB (shB (StairPlaceFast.swB 784 16 x)))

theorem QF_eqB : QF = QFB := by
  funext x
  unfold QF Q QFB
  rw [StairPlaceFast.swap_eq_sw, ← StairPlaceFast.swB_eq, shifted_eqB, sig_eqB, fpSup_eqB]
  rfl

/-- `decide (· ∈ bad)`, kernel-fast. -/
def badB (z : Wire) : Bool :=
  Nat.beq z (base 760) || Nat.beq z (base 765) || Nat.beq z (base 766) || Nat.beq z (base 767) ||
    Nat.beq z (base 1026) || Nat.beq z (base 1541) || Nat.beq z (base 2312)

theorem badB_eq (z : Wire) : decide (z ∈ bad) = badB z := by
  simp only [bad, badB, List.mem_cons, List.not_mem_nil, or_false, Bool.decide_or, beqD, Bool.or_assoc]

/-- `decide (· ∈ badP)`, kernel-fast. -/
def badPB (z : Wire) : Bool :=
  Nat.beq z (base 0) || Nat.beq z (base 516) || Nat.beq z (base 719) || Nat.beq z (base 1541) ||
    Nat.beq z (base 760)

theorem badPB_eq (z : Wire) : decide (z ∈ badP) = badPB z := by
  simp only [badP, badPB, List.mem_cons, List.not_mem_nil, or_false, Bool.decide_or, beqD, Bool.or_assoc]

theorem env_hyp_eqB (c : Wire → Bool) (a h : Nat) :
    env.all (fun z => decide (z ∈ bad) ||
      c (Equiv.swap (packetCarry 0) (g 0 a) (Equiv.swap (base 719) (s 0 h) z))) =
    env.all (fun z => badB z ||
      c (StairPlaceFast.swB (packetCarry 0) (g 0 a) (StairPlaceFast.swB (base 719) (s 0 h) z))) := by
  congr 1
  funext z
  rw [badB_eq, StairPlaceFast.swap_eq_sw, StairPlaceFast.swap_eq_sw, ← StairPlaceFast.swB_eq,
    ← StairPlaceFast.swB_eq]

/-! K6: one envelope pass shared by the three cells; the cell swaps only move the seven
special labels `k6S`, which are checked per cell. -/

def k6S : List Wire := [packetCarry 0, base 719, g 0 2, g 0 3, g 0 4, s 0 2, s 0 4]

def k6specB (z : Wire) : Bool :=
  Nat.beq z (packetCarry 0) || (Nat.beq z (base 719) || (Nat.beq z (g 0 2) || (Nat.beq z (g 0 3) ||
    (Nat.beq z (g 0 4) || (Nat.beq z (s 0 2) || Nat.beq z (s 0 4))))))

theorem k6_ne_of_beq {a b : Nat} (h : Nat.beq a b = false) : a ≠ b := by
  intro e
  subst e
  simp [Nat.beq_refl] at h

theorem k6_swsw (p q r t z : Nat) (h1 : z ≠ p) (h2 : z ≠ q) (h3 : z ≠ r) (h4 : z ≠ t) :
    StairPlaceFast.swB p q (StairPlaceFast.swB r t z) = z := by
  rw [StairPlaceFast.swB_eq, StairPlaceFast.swB_eq]
  unfold StairPlaceFast.sw
  simp [h1, h2, h3, h4]

theorem k6_cell (a h : Nat) (ha : g 0 a ∈ k6S) (hh : s 0 h ∈ k6S)
    (hG : env.all (fun z => badB z || k6specB z || QFB z) = true)
    (hC : k6S.all (fun z => !(maskL env).testBit z || badB z ||
      QFB (StairPlaceFast.swB (packetCarry 0) (g 0 a) (StairPlaceFast.swB (base 719) (s 0 h) z)))
      = true) :
    env.all (fun z => badB z ||
      QFB (StairPlaceFast.swB (packetCarry 0) (g 0 a) (StairPlaceFast.swB (base 719) (s 0 h) z)))
      = true := by
  rw [List.all_eq_true] at hG ⊢
  intro z hz
  cases hsp : k6specB z
  · have t := hG z hz
    rw [hsp, Bool.or_false] at t
    simp only [k6specB, Bool.or_eq_false_iff] at hsp
    obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := hsp
    have hnot : z ∉ k6S := by
      intro hm
      simp only [k6S, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with e | e | e | e | e | e | e
      exacts [k6_ne_of_beq n1 e, k6_ne_of_beq n2 e, k6_ne_of_beq n3 e, k6_ne_of_beq n4 e,
        k6_ne_of_beq n5 e, k6_ne_of_beq n6 e, k6_ne_of_beq n7 e]
    rw [k6_swsw _ _ _ _ z (k6_ne_of_beq n1) (fun e => hnot (e ▸ ha)) (k6_ne_of_beq n2)
      (fun e => hnot (e ▸ hh))]
    exact t
  · have hm : z ∈ k6S := by
      simp only [k6specB, Bool.or_eq_true, Nat.beq_eq] at hsp
      simp only [k6S, List.mem_cons, List.not_mem_nil, or_false]
      exact hsp
    have t := List.all_eq_true.mp hC z hm
    rw [testBit_maskL, decide_eq_true hz, Bool.not_true, Bool.false_or] at t
    exact t

theorem kList_hyp_eqB (c : Wire → Bool) :
    kList.all (fun z => decide (z ∈ badP) || c z) = kList.all (fun z => badPB z || c z) := by
  congr 1
  funext z
  rw [badPB_eq]

theorem ok_paddedD {c : Wire → Bool} (h : kList.all (fun z => decide (z ∈ badP) || c z) = true) :
    Ok c JointInverse1588.paddedD := by
  intro z hz
  have m : z ∈ kList := List.mem_toFinset.mp (JointInverse1588.paddedD_support hz)
  have hb : z ∉ badP := by
    intro hb
    simp only [badP, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact JointInverse1588.paddedD_free 0 (Or.inl rfl) hz
    · exact JointInverse1588.paddedD_free 516 (Or.inr (Or.inl rfl)) hz
    · exact JointInverse1588.paddedD_free 719 (Or.inr (Or.inr (Or.inl rfl))) hz
    · exact JointInverse1588.paddedD_free 1541 (Or.inr (Or.inr (Or.inr rfl))) hz
    · exact JointInverse1588.paddedD_760_free hz
  have t := List.all_eq_true.mp h z m
  simp only [Bool.or_eq_true, decide_eq_true_eq] at t
  exact t.resolve_left hb

theorem ok_cell {c : Wire → Bool} (a h : Nat) (hsw : Ok c FrontierSW1591.swapBody)
    (hs : c (s 0 a) = true) (hb : c (base 2409) = true) (hg : c (g 0 a) = true)
    (hh : env.all (fun z => decide (z ∈ bad) ||
      c (Equiv.swap (packetCarry 0) (g 0 a) (Equiv.swap (base 719) (s 0 h) z))) = true) :
    Ok c (cell false 0 a h) :=
  ok_append (ok_selW _ _ _ hs hb hsw) (ok_halfWindow false a h hg hb hh)

theorem body_ok : Ok QF (firstBodyShort false) := by
  rw [QF_eqB]
  have hG : env.all (fun z => badB z || k6specB z || QFB z) = true := by decide +kernel
  have hsw : Ok QFB FrontierSW1591.swapBody := ok_of_all (by decide +kernel)
  have t0 : Ok QFB (triple 3 1 2 e3short) := ok_triple _ _ _ _ (by decide +kernel)
  have c1 : Ok QFB (cell false 0 4 2) :=
    ok_cell 4 2 hsw (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by rw [env_hyp_eqB]; exact k6_cell _ _ (by decide) (by decide) hG (by decide +kernel))
  have t2 : Ok QFB (triple 3 1 2 d3short) := ok_triple _ _ _ _ (by decide +kernel)
  have t3 : Ok QFB (triple 4 1 2 e3short) := ok_triple _ _ _ _ (by decide +kernel)
  have c4 : Ok QFB (cell false 0 3 2) :=
    ok_cell 3 2 hsw (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by rw [env_hyp_eqB]; exact k6_cell _ _ (by decide) (by decide) hG (by decide +kernel))
  have t5 : Ok QFB (triple 4 1 2 d3) := ok_triple _ _ _ _ (by decide +kernel)
  have t6 : Ok QFB (triple 1 3 4 e3) := ok_triple _ _ _ _ (by decide +kernel)
  have c7 : Ok QFB (cell false 0 2 4) :=
    ok_cell 2 4 hsw (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by rw [env_hyp_eqB]; exact k6_cell _ _ (by decide) (by decide) hG (by decide +kernel))
  have t8 : Ok QFB (triple 1 3 4 d3short) := ok_triple _ _ _ _ (by decide +kernel)
  have t9 : Ok QFB (triple 2 3 4 e3short) := ok_triple _ _ _ _ (by decide +kernel)
  have s10 : Ok QFB (SW.selW (s 0 1) (base 2409) FrontierSW1591.swapBody) :=
    ok_selW _ _ _ (by decide +kernel) (by decide +kernel) hsw
  have p11 : Ok QFB JointInverse1588.paddedD := ok_paddedD (by rw [kList_hyp_eqB]; decide +kernel)
  have t12 : Ok QFB (triple 2 3 4 d3) := ok_triple _ _ _ _ (by decide +kernel)
  exact ok_append t0 (ok_append (ok_append (ok_append (ok_append (ok_append (ok_append (ok_append
    (ok_append (ok_append (ok_append (ok_append c1 t2) t3) c4) t5) t6) c7) t8) t9) s10) p11) t12)

theorem core_ok : Ok Q (firstCore false) := by
  show Ok Q (firstDecodeShort ++ G0CarryLoan5.program (base 1028) (base 0) (base 768) (firstBodyShort false) ++ Prefix1590.firstEncode)
  refine ok_append (ok_append (ok_of_all (by decide +kernel)) ?_) (ok_of_all (by decide +kernel))
  show Ok Q (G0CarryLoan5.expose (base 1028) (base 0) ++
    renameProgram (Equiv.swap (base 768) (base 0)) (firstBodyShort false) ++ G0CarryLoan5.restore (base 1028) (base 0))
  exact ok_append (ok_append (ok_of_all (by decide +kernel)) (ok_rename _ _ body_ok)) (ok_of_all (by decide +kernel))

theorem passSup : allSites fpSup (Rolling1588.placedFirstPacket false) = true :=
  allSites_of_ok (ok_rename _ _ (ok_rename _ _ core_ok))

end LT48F

/-- One pass over the record packet: every wire lies in the explicit support
superset `fpSup`. (LT48: from the structural support `LT48F.passSup`.) -/
theorem passSup_false :
    allSites fpSup (Rolling1588.placedFirstPacket false) = true :=
  LT48F.passSup


end ECDSAAdd.Entrant.StairFirstPacketKernel

end
end Merge_StairFirstPacketKernelF_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairFirstPacketKernelT_at_StairSideA` -/
section Merge_StairFirstPacketKernelT_at_StairSideA

/-!
# Kernel checks for the record first packet `Rolling1588.placedFirstPacket true`
(LT20).  Iterative Boolean checkers from `StairWireCheck`, closed by
`decide +kernel`.
-/

section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

namespace ECDSAAdd.Entrant.StairFirstPacketKernel

open ECDSAAdd StairWireCheck

/-! ## LT48 (replay budget): structural support instead of one kernel pass over the packet

The kernel pass over the 52k-gate packet cost ≈ 300 s per packet (all of it in generating the
body: three lifetime halves `R2Life760.half760`, the joint kernel, the codec triples).  Here every
piece is bounded by the record's own support lemmas (`tripleMap` has a 6-wire range,
`ControlLoan1589.loanWindow_support`, `R2Life760.half760_support`, `Q6EndpointCell.half_support`
with the six `half_avoid` omissions, `paddedD/GD_support` with `_free`), and `fpSup` is checked on
those envelopes (≈ 3,000 wires).  The touch check reads one bit mask of the shortest prefix. -/
namespace LT48T
open Arithmetic.MappedCompressed Rolling1588
attribute [local irreducible] ECDSAAdd.wires

/-- Every wire of `P` passes `c`. -/
def Ok (c : Wire → Bool) (P : Program) : Prop := ∀ x ∈ wires P, c x = true

theorem ok_of_all {c : Wire → Bool} {P : Program} (h : allSites c P = true) : Ok c P :=
  allSites_sound c P h

theorem allSites_of_ok {c : Wire → Bool} {P : Program} (h : Ok c P) : allSites c P = true := by
  unfold allSites
  rw [List.all_eq_true]
  intro i hi
  rw [List.all_eq_true]
  intro x hx
  exact h x ((StairWireCheck.mem_wires x P).mpr ⟨i, hi, hx⟩)

theorem ok_append {c : Wire → Bool} {A B : Program} (ha : Ok c A) (hb : Ok c B) : Ok c (A ++ B) := by
  intro x hx
  rw [wires_append, Finset.mem_union] at hx
  exact hx.elim (ha x) (hb x)


theorem ok_rename {c : Wire → Bool} (f : Wire → Wire) (P : Program)
    (h : Ok (fun x => c (f x)) P) : Ok c (renameProgram f P) := by
  intro x hx
  rw [ECDSAAdd.renameProgram_support] at hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
  exact h y hy

theorem ok_selW {c : Wire → Bool} (src flag : Wire) (P : Program) (h1 : c src = true)
    (h2 : c flag = true) (hP : Ok c P) : Ok c (SW.selW src flag P) := by
  intro x hx
  rw [SW.selW, wires_append, wires_append, Finset.mem_union, Finset.mem_union] at hx
  rcases hx with (hx | hx) | hx
  · obtain ⟨i, hi, hw⟩ := (StairWireCheck.mem_wires x _).mp hx
    simp only [List.mem_singleton] at hi
    subst hi
    simp only [instrWs, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> assumption
  · exact hP x hx
  · obtain ⟨i, hi, hw⟩ := (StairWireCheck.mem_wires x _).mp hx
    simp only [List.mem_singleton] at hi
    subst hi
    simp only [instrWs, corrWs, List.mem_cons, List.nil_append, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> assumption

theorem ok_loanWindow {c : Wire → Bool} (g0 flag cc : Wire) (P : Program) (hg : c g0 = true)
    (hf : c flag = true) (hP : Ok (fun x => c (Equiv.swap cc g0 x)) P) :
    Ok c (ControlLoan1589.loanWindow g0 flag cc P) := by
  intro x hx
  have h := ControlLoan1589.loanWindow_support g0 flag cc P hx
  rcases Finset.mem_union.mp h with h | h
  · rcases Finset.mem_insert.mp h with rfl | h
    · exact hg
    · rw [Finset.mem_singleton.mp h]
      exact hf
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
    exact hP y hy

theorem tripleMap_mem (a b cc : Nat) (y : Wire) :
    tripleMap a b cc y ∈ [g 0 a, s 0 a, g 0 b, s 0 b, g 0 cc, s 0 cc] := by
  simp only [tripleMap]
  split_ifs <;> simp

theorem ok_triple {c : Wire → Bool} (a b cc : Nat) (P : Program)
    (h : [g 0 a, s 0 a, g 0 b, s 0 b, g 0 cc, s 0 cc].all c = true) : Ok c (triple a b cc P) := by
  apply ok_rename
  intro y _
  exact List.all_eq_true.mp h _ (tripleMap_mem a b cc y)

/-- Envelope of the lifetime half (`Q6EndpointCell.half_support`) and its seven omissions. -/
def env : List Wire := base 2409 :: Q6EndpointCell.ids.map base
def bad : List Wire := [base 760, base 765, base 766, base 767, base 1026, base 1541, base 2312]

theorem half_env (d : Bool) (z : Wire) (hz : z ∈ wires (R2Life760.half760 d)) : z ∈ env ∧ z ∉ bad := by
  obtain ⟨n760, hq⟩ := Finset.mem_erase.mp (R2Life760.half760_support d hz)
  have W := Q6EndpointCell.half_support d base (base 2409) env.toFinset (Finset.Subset.refl _) hq
  refine ⟨List.mem_toFinset.mp W, ?_⟩
  have a1541 := Q6EndpointRetired.half_avoid (fun d => Q6EndpointOmissions.kernel_free d 1541 (by decide)) d
  have a1026 := Q6EndpointFree1026.half_avoid (fun d => Q6EndpointOmissions.kernel_free d 1026 (by decide)) d
  have a2312 := Q6EndpointFree2312.half_avoid (fun d => Q6EndpointOmissions.kernel_free d 2312 (by decide)) d
  have a766 := Q6EndpointFree766.half_avoid (fun d => Q6EndpointOmissions.kernel_free d 766 (by decide)) d
  have a765 := Q6EndpointFree765.half_avoid (fun d => Q6EndpointOmissions.kernel_free d 765 (by decide)) d
  have a767 := Q6EndpointFree767.half_avoid (fun d => Q6EndpointOmissions.kernel_free d 767 (by decide)) d
  intro hb
  simp only [bad, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n760 rfl
  · exact a765 hq
  · exact a766 hq
  · exact a767 hq
  · exact a1026 hq
  · exact a1541 hq
  · exact a2312 hq

theorem ok_halfWindow {c : Wire → Bool} (d : Bool) (a h : Nat) (hg : c (g 0 a) = true)
    (hf : c (base 2409) = true)
    (hh : env.all (fun z => decide (z ∈ bad) ||
      c (Equiv.swap (packetCarry 0) (g 0 a) (Equiv.swap (base 719) (s 0 h) z))) = true) :
    Ok c (halfWindow d 0 a h) := by
  show Ok c (ControlLoan1589.loanWindow (g 0 a) (base 2409) (packetCarry 0)
    (renameProgram (Equiv.swap (base 719) (s 0 h)) (R2Life760.half760 d)))
  apply ok_loanWindow _ _ _ _ hg hf
  apply ok_rename
  intro z hz
  obtain ⟨he, hb⟩ := half_env d z hz
  have t := List.all_eq_true.mp hh z he
  simp only [Bool.or_eq_true, decide_eq_true_eq] at t
  exact t.resolve_left hb

/-- `JointInverse1588.kernelSites` as a list. -/
def kList : List Wire :=
  JointInverse1588.portsJ.r++JointInverse1588.portsJ.y++JointInverse1588.portsJ.carry.take 254++
    [JointInverse1588.portsJ.parity,JointInverse1588.portsJ.lower,JointInverse1588.portsJ.one,
      JointInverse1588.portsJ.sign,base 1028,base 1,base 1032]
def badP : List Wire := [base 0, base 516, base 719, base 1541, base 760]

def maskL : List Nat → Nat
  | [] => 0
  | x :: xs => 2 ^ x ||| maskL xs

theorem testBit_maskL : ∀ (l : List Nat) (q : Nat), (maskL l).testBit q = decide (q ∈ l)
  | [], q => by simp [maskL]
  | x :: xs, q => by
    simp only [maskL, Nat.testBit_or, testBit_maskL xs q, Nat.testBit_two_pow,
      List.mem_cons, Bool.decide_or]
    congr 1
    exact decide_eq_decide.mpr eq_comm




def Q (x : Wire) : Bool := fpSup (OB5.sig 511 (shifted (Placement5.pi 0) x))
/-- `Q` inside the G0 carry loan `G0CarryLoan5.program (base 1028) (base 0) (base 768)`. -/
def QF (x : Wire) : Bool := Q (Equiv.swap (base 768) (base 0) x)

/-! ### K6 (replay budget): kernel-fast forms of `QF` (`cond` / `Nat.ble` / `Nat.beq` only) -/

theorem bleD (a b : Nat) : Nat.ble a b = decide (a ≤ b) := by
  rw [Bool.eq_iff_iff, Nat.ble_eq, decide_eq_true_iff]
theorem bltD (a b : Nat) : Nat.blt a b = decide (a < b) := by
  rw [Bool.eq_iff_iff, Nat.blt_eq, decide_eq_true_iff]
theorem beqD (a b : Nat) : Nat.beq a b = decide (a = b) := by
  rw [Bool.eq_iff_iff, Nat.beq_eq, decide_eq_true_iff]

/-- `fpSup`, kernel-fast. -/
def fpSupB (w : Wire) : Bool := Nat.blt w 2426 && (
  (Nat.ble 16 w && Nat.ble w 20) || (Nat.ble 528 w && Nat.ble w 530) ||
  Nat.beq w 733 || (Nat.ble 736 w && Nat.ble w 775) ||
  (Nat.ble 777 w && Nat.ble w 780) || (Nat.ble 786 w && Nat.ble w 1041) ||
  (Nat.ble 1043 w && Nat.ble w 1048) ||
  (Nat.ble 1051 w && Nat.ble w 1298 &&
    (Nat.beq ((w - 1051) % 5) 0 || Nat.beq ((w - 1051) % 5) 2)) ||
  Nat.beq w 1556 ||
  (Nat.ble 1560 w && Nat.ble w 1810 &&
    (Nat.beq ((w - 1560) % 5) 0 || Nat.beq ((w - 1560) % 5) 2)) ||
  (Nat.ble 1812 w && Nat.ble w 1813) || (Nat.ble 2072 w && Nat.ble w 2327) ||
  Nat.beq w 2425)

theorem fpSup_eqB (w : Wire) : fpSup w = fpSupB w := by
  simp only [fpSupB, bleD, bltD, beqD]; rfl

def sigB (q : Nat) : Nat :=
  cond ((Nat.ble 1301 q && Nat.ble q 1555) || (Nat.ble 2069 (q + 511) && Nat.ble q 1812)) (3113 - q) q

theorem sig_eqB (q : Nat) : OB5.sig 511 q = sigB q := by
  unfold OB5.sig sigB
  simp only [cond_eq_ite, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq]

def pi0B (y : Nat) : Nat :=
  cond (Nat.ble 515 y && Nat.ble y 718) (1030 + 5 * ((y - 515) / 2) + 2 * ((y - 515) % 2))
    (cond (Nat.ble 1030 y && (Nat.ble y 1537 &&
        (Nat.beq ((y - 1030) % 5) 0 || Nat.beq ((y - 1030) % 5) 2)))
      (515 + (2 * ((y - 1030) / 5) + (y - 1030) % 5 / 2)) y)

theorem pi0_eqB (y : Nat) : Placement5.pi0 y = pi0B y := by
  unfold pi0B
  simp only [cond_eq_ite, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq]
  by_cases hw : 515 ≤ y ∧ y ≤ 718
  · rw [if_pos hw]
    have hk : y - 515 < 204 := by omega
    have e : Placement5.W (y - 515) = y := by unfold Placement5.W; omega
    have t := Placement5.pi0_W (y - 515) hk
    rw [e] at t
    rw [t]; rfl
  · rw [if_neg hw]
    by_cases hh : 1030 ≤ y ∧ y ≤ 1537 ∧ ((y - 1030) % 5 = 0 ∨ (y - 1030) % 5 = 2)
    · rw [if_pos hh]
      obtain ⟨h1, h2⟩ := Placement5.hole_recover y hh
      have t := Placement5.pi0_H _ h1
      rw [h2] at t
      rw [t]; rfl
    · rw [if_neg hh]
      exact Placement5.pi0_outside y (fun h => h.elim hw hh)

def piB (y : Nat) : Nat :=
  pi0B (StairPlaceFast.swB 1032 1537 (StairPlaceFast.swB 1030 1535
    (StairPlaceFast.swB 516 1032 (StairPlaceFast.swB 515 1030 y))))

theorem pi_eqB (y : Nat) : Placement5.pi 0 y = piB y := by
  unfold piB
  simp only [Placement5.pi, Equiv.trans_apply, StairPlaceFast.swap_eq_sw, ← StairPlaceFast.swB_eq,
    ← pi0_eqB]
  rfl

def shB (q : Nat) : Nat := cond (Nat.blt q 16) q (piB (q - 16) + 16)

theorem shifted_eqB (q : Nat) : shifted (Placement5.pi 0) q = shB q := by
  show shiftedFn _ q = _
  unfold shiftedFn shB
  rw [cond_eq_ite, ← pi_eqB]
  simp only [Nat.blt_eq]

/-- `QF`, kernel-fast. -/
def QFB (x : Wire) : Bool := fpSupB (sigB (shB (StairPlaceFast.swB 784 16 x)))

theorem QF_eqB : QF = QFB := by
  funext x
  unfold QF Q QFB
  rw [StairPlaceFast.swap_eq_sw, ← StairPlaceFast.swB_eq, shifted_eqB, sig_eqB, fpSup_eqB]
  rfl

/-- `decide (· ∈ bad)`, kernel-fast. -/
def badB (z : Wire) : Bool :=
  Nat.beq z (base 760) || Nat.beq z (base 765) || Nat.beq z (base 766) || Nat.beq z (base 767) ||
    Nat.beq z (base 1026) || Nat.beq z (base 1541) || Nat.beq z (base 2312)

theorem badB_eq (z : Wire) : decide (z ∈ bad) = badB z := by
  simp only [bad, badB, List.mem_cons, List.not_mem_nil, or_false, Bool.decide_or, beqD, Bool.or_assoc]

/-- `decide (· ∈ badP)`, kernel-fast. -/
def badPB (z : Wire) : Bool :=
  Nat.beq z (base 0) || Nat.beq z (base 516) || Nat.beq z (base 719) || Nat.beq z (base 1541) ||
    Nat.beq z (base 760)

theorem badPB_eq (z : Wire) : decide (z ∈ badP) = badPB z := by
  simp only [badP, badPB, List.mem_cons, List.not_mem_nil, or_false, Bool.decide_or, beqD, Bool.or_assoc]

theorem env_hyp_eqB (c : Wire → Bool) (a h : Nat) :
    env.all (fun z => decide (z ∈ bad) ||
      c (Equiv.swap (packetCarry 0) (g 0 a) (Equiv.swap (base 719) (s 0 h) z))) =
    env.all (fun z => badB z ||
      c (StairPlaceFast.swB (packetCarry 0) (g 0 a) (StairPlaceFast.swB (base 719) (s 0 h) z))) := by
  congr 1
  funext z
  rw [badB_eq, StairPlaceFast.swap_eq_sw, StairPlaceFast.swap_eq_sw, ← StairPlaceFast.swB_eq,
    ← StairPlaceFast.swB_eq]

/-! K6: one envelope pass shared by the three cells; the cell swaps only move the seven
special labels `k6S`, which are checked per cell. -/

def k6S : List Wire := [packetCarry 0, base 719, g 0 2, g 0 3, g 0 4, s 0 2, s 0 4]

def k6specB (z : Wire) : Bool :=
  Nat.beq z (packetCarry 0) || (Nat.beq z (base 719) || (Nat.beq z (g 0 2) || (Nat.beq z (g 0 3) ||
    (Nat.beq z (g 0 4) || (Nat.beq z (s 0 2) || Nat.beq z (s 0 4))))))

theorem k6_ne_of_beq {a b : Nat} (h : Nat.beq a b = false) : a ≠ b := by
  intro e
  subst e
  simp [Nat.beq_refl] at h

theorem k6_swsw (p q r t z : Nat) (h1 : z ≠ p) (h2 : z ≠ q) (h3 : z ≠ r) (h4 : z ≠ t) :
    StairPlaceFast.swB p q (StairPlaceFast.swB r t z) = z := by
  rw [StairPlaceFast.swB_eq, StairPlaceFast.swB_eq]
  unfold StairPlaceFast.sw
  simp [h1, h2, h3, h4]

theorem k6_cell (a h : Nat) (ha : g 0 a ∈ k6S) (hh : s 0 h ∈ k6S)
    (hG : env.all (fun z => badB z || k6specB z || QFB z) = true)
    (hC : k6S.all (fun z => !(maskL env).testBit z || badB z ||
      QFB (StairPlaceFast.swB (packetCarry 0) (g 0 a) (StairPlaceFast.swB (base 719) (s 0 h) z)))
      = true) :
    env.all (fun z => badB z ||
      QFB (StairPlaceFast.swB (packetCarry 0) (g 0 a) (StairPlaceFast.swB (base 719) (s 0 h) z)))
      = true := by
  rw [List.all_eq_true] at hG ⊢
  intro z hz
  cases hsp : k6specB z
  · have t := hG z hz
    rw [hsp, Bool.or_false] at t
    simp only [k6specB, Bool.or_eq_false_iff] at hsp
    obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := hsp
    have hnot : z ∉ k6S := by
      intro hm
      simp only [k6S, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with e | e | e | e | e | e | e
      exacts [k6_ne_of_beq n1 e, k6_ne_of_beq n2 e, k6_ne_of_beq n3 e, k6_ne_of_beq n4 e,
        k6_ne_of_beq n5 e, k6_ne_of_beq n6 e, k6_ne_of_beq n7 e]
    rw [k6_swsw _ _ _ _ z (k6_ne_of_beq n1) (fun e => hnot (e ▸ ha)) (k6_ne_of_beq n2)
      (fun e => hnot (e ▸ hh))]
    exact t
  · have hm : z ∈ k6S := by
      simp only [k6specB, Bool.or_eq_true, Nat.beq_eq] at hsp
      simp only [k6S, List.mem_cons, List.not_mem_nil, or_false]
      exact hsp
    have t := List.all_eq_true.mp hC z hm
    rw [testBit_maskL, decide_eq_true hz, Bool.not_true, Bool.false_or] at t
    exact t

theorem kList_hyp_eqB (c : Wire → Bool) :
    kList.all (fun z => decide (z ∈ badP) || c z) = kList.all (fun z => badPB z || c z) := by
  congr 1
  funext z
  rw [badPB_eq]

theorem ok_paddedD {c : Wire → Bool} (h : kList.all (fun z => decide (z ∈ badP) || c z) = true) :
    Ok c JointForward1588.paddedGD := by
  intro z hz
  have m : z ∈ kList := List.mem_toFinset.mp (JointForward1588.paddedGD_support hz)
  have hb : z ∉ badP := by
    intro hb
    simp only [badP, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact JointForward1588.paddedGD_free 0 (Or.inl rfl) hz
    · exact JointForward1588.paddedGD_free 516 (Or.inr (Or.inl rfl)) hz
    · exact JointForward1588.paddedGD_free 719 (Or.inr (Or.inr (Or.inl rfl))) hz
    · exact JointForward1588.paddedGD_free 1541 (Or.inr (Or.inr (Or.inr rfl))) hz
    · exact JointForward1588.paddedGD_760_free hz
  have t := List.all_eq_true.mp h z m
  simp only [Bool.or_eq_true, decide_eq_true_eq] at t
  exact t.resolve_left hb

theorem ok_cell {c : Wire → Bool} (a h : Nat) (hsw : Ok c FrontierSW1591.swapBody)
    (hs : c (s 0 a) = true) (hb : c (base 2409) = true) (hg : c (g 0 a) = true)
    (hh : env.all (fun z => decide (z ∈ bad) ||
      c (Equiv.swap (packetCarry 0) (g 0 a) (Equiv.swap (base 719) (s 0 h) z))) = true) :
    Ok c (cell true 0 a h) :=
  ok_append (ok_halfWindow true a h hg hb hh) (ok_selW _ _ _ hs hb hsw)

theorem body_ok : Ok QF (firstBodyShort true) := by
  rw [QF_eqB]
  have hG : env.all (fun z => badB z || k6specB z || QFB z) = true := by decide +kernel
  have hsw : Ok QFB FrontierSW1591.swapBody := ok_of_all (by decide +kernel)
  have u0 : Ok QFB (triple 2 3 4 e3) := ok_triple _ _ _ _ (by decide +kernel)
  have p1 : Ok QFB JointForward1588.paddedGD := ok_paddedD (by rw [kList_hyp_eqB]; decide +kernel)
  have s2 : Ok QFB (SW.selW (s 0 1) (base 2409) FrontierSW1591.swapBody) :=
    ok_selW _ _ _ (by decide +kernel) (by decide +kernel) hsw
  have t1 : Ok QFB (triple 2 3 4 d3short) := ok_triple _ _ _ _ (by decide +kernel)
  have t2 : Ok QFB (triple 1 3 4 e3short) := ok_triple _ _ _ _ (by decide +kernel)
  have c3 : Ok QFB (cell true 0 2 4) :=
    ok_cell 2 4 hsw (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by rw [env_hyp_eqB]; exact k6_cell _ _ (by decide) (by decide) hG (by decide +kernel))
  have t4 : Ok QFB (triple 1 3 4 d3) := ok_triple _ _ _ _ (by decide +kernel)
  have t5 : Ok QFB (triple 4 1 2 e3) := ok_triple _ _ _ _ (by decide +kernel)
  have c6 : Ok QFB (cell true 0 3 2) :=
    ok_cell 3 2 hsw (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by rw [env_hyp_eqB]; exact k6_cell _ _ (by decide) (by decide) hG (by decide +kernel))
  have t7 : Ok QFB (triple 4 1 2 d3short) := ok_triple _ _ _ _ (by decide +kernel)
  have t8 : Ok QFB (triple 3 1 2 e3short) := ok_triple _ _ _ _ (by decide +kernel)
  have c9 : Ok QFB (cell true 0 4 2) :=
    ok_cell 4 2 hsw (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by rw [env_hyp_eqB]; exact k6_cell _ _ (by decide) (by decide) hG (by decide +kernel))
  have tz : Ok QFB (triple 3 1 2 d3short) := ok_triple _ _ _ _ (by decide +kernel)
  have rz : Ok QFB firstRestZFront := ok_append (ok_append (ok_append (ok_append (ok_append (ok_append
    (ok_append (ok_append t1 t2) c3) t4) t5) c6) t7) t8) c9
  exact ok_append (ok_append u0 (ok_append p1 (ok_append s2 rz))) tz

theorem core_ok : Ok Q (firstCore true) := by
  show Ok Q (Prefix1590.firstDecode ++ G0CarryLoan5.program (base 1028) (base 0) (base 768) (firstBodyShort true) ++ firstEncodeShort)
  refine ok_append (ok_append (ok_of_all (by decide +kernel)) ?_) (ok_of_all (by decide +kernel))
  show Ok Q (G0CarryLoan5.expose (base 1028) (base 0) ++
    renameProgram (Equiv.swap (base 768) (base 0)) (firstBodyShort true) ++ G0CarryLoan5.restore (base 1028) (base 0))
  exact ok_append (ok_append (ok_of_all (by decide +kernel)) (ok_rename _ _ body_ok)) (ok_of_all (by decide +kernel))

theorem passSup : allSites fpSup (Rolling1588.placedFirstPacket true) = true :=
  allSites_of_ok (ok_rename _ _ (ok_rename _ _ core_ok))

end LT48T

/-- One pass over the record packet: every wire lies in the explicit support
superset `fpSup`. (LT48: from the structural support `LT48T.passSup`.) -/
theorem passSup_true :
    allSites fpSup (Rolling1588.placedFirstPacket true) = true :=
  LT48T.passSup


end ECDSAAdd.Entrant.StairFirstPacketKernel

end
end Merge_StairFirstPacketKernelT_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairFirstPacketSup_at_StairSideA` -/
section Merge_StairFirstPacketSup_at_StairSideA

/-!
# Every wire of the first-packet support superset passes `firstCheck` (LT20)
-/

section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

namespace ECDSAAdd.Entrant.StairFirstPacketKernel

open ECDSAAdd StairWireCheck

/-- LT44 (replay budget): `firstCheck` with the interval test `goodB` instead of the list
memberships of `goodNat` (the arena list walk was most of `supGood`'s kernel time). -/
private def firstCheckB (w : Wire) : Bool :=
  !decide (w ∈ hosts87Nat) &&
    (decide (w ∈ exclusiveNat) || StairPhysicalLayout.goodB (lowPlace w))

private theorem firstCheck_of_B {w : Wire} (h : firstCheckB w = true) : firstCheck w = true := by
  simp only [firstCheckB, Bool.and_eq_true, Bool.or_eq_true] at h
  simp only [firstCheck, Bool.and_eq_true, Bool.or_eq_true]
  refine ⟨h.1, h.2.imp id (fun g => ?_)⟩
  have g' := StairPhysicalLayout.good_of_goodB _ g
  simp only [goodNat, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨g'.1, g'.2.1⟩, g'.2.2⟩

/-- K1 (replay budget): `firstCheckB` with the numeric kernel placement `kernelPlaceB`
(`StairPlaceFast.kernelPlace_eqB`) instead of the layout-record placement. -/
private def k1maskOf : List Nat → Nat
  | [] => 0
  | x :: xs => 2 ^ x ||| k1maskOf xs

private theorem k1_testBit_maskOf : ∀ (l : List Nat) (q : Nat), (k1maskOf l).testBit q = decide (q ∈ l)
  | [], q => by simp [k1maskOf]
  | x :: xs, q => by
    simp only [k1maskOf, Nat.testBit_or, k1_testBit_maskOf xs q, Nat.testBit_two_pow,
      List.mem_cons, Bool.decide_or]
    congr 1
    exact decide_eq_decide.mpr eq_comm

private theorem k1_mem_excl (w : Nat) :
    decide (w ∈ exclusiveNat) = (decide (736 ≤ w ∧ w < 776) || decide (777 ≤ w ∧ w < 781)) := by
  simp only [exclusiveNat, List.mem_append, List.mem_range'_1, Bool.decide_or]

/-- K1 (replay budget): `firstCheckB` with the host list as a bit mask (one closed term), the
roles as intervals, and the numeric kernel placement `kernelPlaceB`
(`StairPlaceFast.kernelPlace_eqB`) instead of the layout-record placement. -/
private def k1firstCheckF (w : Wire) : Bool :=
  !(k1maskOf hosts87Nat).testBit w &&
    ((decide (736 ≤ w ∧ w < 776) || decide (777 ≤ w ∧ w < 781)) ||
      StairPhysicalLayout.goodB (StairPlaceFast.kernelPlaceB
        ((Equiv.swap FrontierEntry1591Field.work FrontierEntry1591Field.host) (HostOB5.hostSwap w))))

private theorem k1_firstCheckB_eq (w : Wire) : firstCheckB w = k1firstCheckF w := by
  simp only [firstCheckB, k1firstCheckF, lowPlace, StairPlaceFast.kernelPlace_eqB, k1_testBit_maskOf,
    k1_mem_excl]

/-! K6 (replay budget): `fpSup` and the placement chain in `cond` / `Nat.ble` / `Nat.beq` form. -/
private theorem k6_bleD (a b : Nat) : Nat.ble a b = decide (a ≤ b) := by
  rw [Bool.eq_iff_iff, Nat.ble_eq, decide_eq_true_iff]
private theorem k6_bltD (a b : Nat) : Nat.blt a b = decide (a < b) := by
  rw [Bool.eq_iff_iff, Nat.blt_eq, decide_eq_true_iff]
private theorem k6_beqD (a b : Nat) : Nat.beq a b = decide (a = b) := by
  rw [Bool.eq_iff_iff, Nat.beq_eq, decide_eq_true_iff]

private def k6fpSupB (w : Wire) : Bool := Nat.blt w 2426 && (
  (Nat.ble 16 w && Nat.ble w 20) || (Nat.ble 528 w && Nat.ble w 530) ||
  Nat.beq w 733 || (Nat.ble 736 w && Nat.ble w 775) ||
  (Nat.ble 777 w && Nat.ble w 780) || (Nat.ble 786 w && Nat.ble w 1041) ||
  (Nat.ble 1043 w && Nat.ble w 1048) ||
  (Nat.ble 1051 w && Nat.ble w 1298 &&
    (Nat.beq ((w - 1051) % 5) 0 || Nat.beq ((w - 1051) % 5) 2)) ||
  Nat.beq w 1556 ||
  (Nat.ble 1560 w && Nat.ble w 1810 &&
    (Nat.beq ((w - 1560) % 5) 0 || Nat.beq ((w - 1560) % 5) 2)) ||
  (Nat.ble 1812 w && Nat.ble w 1813) || (Nat.ble 2072 w && Nat.ble w 2327) ||
  Nat.beq w 2425)

private theorem k6_fpSup_eqB (w : Wire) : fpSup w = k6fpSupB w := by
  simp only [k6fpSupB, k6_bleD, k6_bltD, k6_beqD]; rfl

private def k6oldB (v : Nat) : Bool :=
  Nat.ble 4833 v && (Nat.beq v 5515 || Nat.beq v 5915 || Nat.beq v 4881 || Nat.beq v 4880 ||
    Nat.beq v 4882 || Nat.beq v 5655 || Nat.beq v 4885 || Nat.beq v 5400 || Nat.beq v 5401 ||
    Nat.beq v 4884 || Nat.beq v 4883 || Nat.beq v 4833 || Nat.beq v 4834 || Nat.beq v 4875 ||
    Nat.beq v 9815)

private theorem k6_old_eqB (v : Nat) : StairPhysicalLayout.oldHolesNat.contains v = k6oldB v := by
  rw [Bool.eq_iff_iff]
  simp only [StairPhysicalLayout.oldHolesNat, k6oldB, List.contains_cons, List.contains_nil,
    Bool.or_false, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Nat.ble_eq, Nat.beq_eq, or_assoc]
  constructor
  · intro h
    refine ⟨?_, h⟩
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> (subst h; decide)
  · intro h
    exact h.2

private def k6goodB (v : Nat) : Bool :=
  StairPhysicalLayout.arenaB v && !(k6oldB v) && !(StairPhysicalLayout.newB v)

private theorem k6_goodB_eq (v : Nat) : StairPhysicalLayout.goodB v = k6goodB v := by
  unfold StairPhysicalLayout.goodB k6goodB
  rw [k6_old_eqB]

private def k6firstCheckF (w : Wire) : Bool :=
  !(k1maskOf hosts87Nat).testBit w &&
    ((Nat.ble 736 w && Nat.blt w 776 || Nat.ble 777 w && Nat.blt w 781) ||
      k6goodB (StairPlaceFast.kernelPlaceB (StairPlaceFast.swB 1813 1559
        (StairPlaceFast.swB 2426 1558 (StairPlaceFast.swB 2425 527 w)))))

private theorem k6_firstCheckF_eq (w : Wire) : k1firstCheckF w = k6firstCheckF w := by
  unfold k1firstCheckF k6firstCheckF
  rw [StairPlaceFast.hostSwap_eqB, StairPlaceFast.swap_eq_sw, ← StairPlaceFast.swB_eq]
  simp only [Bool.decide_and, k6_bleD, k6_bltD, k6_goodB_eq]
  rfl

private theorem supGoodB :
    (List.range 2426).all (fun w => !fpSup w || firstCheckB w) = true := by
  simp only [k1_firstCheckB_eq, k6_firstCheckF_eq, k6_fpSup_eqB]
  decide +kernel

theorem supGood :
    (List.range 2426).all (fun w => !fpSup w || firstCheck w) = true := by
  have h := supGoodB
  rw [List.all_eq_true] at h ⊢
  intro w hw
  have hw' := h w hw
  simp only [Bool.or_eq_true] at hw' ⊢
  exact hw'.imp id firstCheck_of_B

theorem firstCheck_of_sup (x : Wire) (h : fpSup x = true) : firstCheck x = true := by
  have hx := List.all_eq_true.mp supGood x (List.mem_range.mpr (fpSup_lt x h))
  simpa only [h, Bool.not_true, Bool.false_or] using hx

end ECDSAAdd.Entrant.StairFirstPacketKernel

end
end Merge_StairFirstPacketSup_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairFirstPacketHosted_at_StairSideA` -/
section Merge_StairFirstPacketHosted_at_StairSideA

/-!
# The two first packets hosted on `hosts 87` (LT20, field-12 prep, CANON 1719)

The v3 program (`StairHostsSchedule.entryLowPrefix` / `exitLowSuffix` with
`StairV3Primitives.hostPlan`) runs
`StairLoan.rebindMany StairSchedule.exclusiveRoles (hostPlan.firstPacket d)
(Rolling1588.placedFirstPacket d)`; `hostPlan.firstPacket d = hosts 87`.
This module proves its facts about exactly that program (`hostedFirstPacket`).

* Static touch map (kernel-checked): BOTH record first packets touch ALL 44
  exclusive roles `base 720 .. base 764 \ base 760`
  (`placedFirstPacket_touches`) and NO host (`placedFirstPacket_hostsFree`).
* The hosted packet avoids all 44 roles (`hostedFirstPacket_avoids`); under
  `lowPlace` (its physical map in the final program) every one of its wires is
  a record-arena site that is neither an old omission nor one of the 44 new
  omissions (`hostedFirstPacket_placed`), hence `hostedFirstPacket_pieceOK`
  for every hole list `holes ⊆ physicalHoles` (in particular `holes40`).
* T-free (`hostedFirstPacket_counts`), gate-physical
  (`hostedFirstPacket_physical`), and it runs exactly like the record packet
  when roles and hosts are zero on entry and the record packet returns the
  roles to zero (`hostedFirstPacket_run_eq`).
-/

section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace ECDSAAdd.Entrant.StairFirstPacketHosted

open ECDSAAdd Arithmetic RecordedQuantum Challenge
open MappedCompressed Secp256k1 BalancedField Baselines
open StairWireCheck StairFirstPacketKernel

attribute [local irreducible] ECDSAAdd.wires ECDSAAdd.run

/-- LT6's v3 hosted first packet, verbatim. -/
def hostedFirstPacket (divide : Bool) : Program :=
  StairLoan.rebindMany StairSchedule.exclusiveRoles
    (StairV3Primitives.hostPlan.firstPacket divide)
    (Rolling1588.placedFirstPacket divide)



theorem hostPlan_firstPacket (divide : Bool) :
    StairV3Primitives.hostPlan.firstPacket divide = hosts87Nat := by
  show StairPhysicalLayout.hosts 87 = hosts87Nat
  exact hosts87_eq_nat


/-! ## Static touch map of the record first packets -/


/-- The kernel passes, as a statement about wires: every wire of a record first
packet is not a host, and is an exclusive role or a good site under `lowPlace`. -/
theorem placedFirstPacket_pass (divide : Bool) :
    ∀ x ∈ wires (Rolling1588.placedFirstPacket divide), firstCheck x = true := by
  intro x hx
  apply firstCheck_of_sup
  cases divide
  · exact allSites_sound _ _ passSup_false x hx
  · exact allSites_sound _ _ passSup_true x hx

/-- Neither record first packet touches a host. -/
theorem placedFirstPacket_hostsFree (divide : Bool) :
    ∀ q ∈ StairV3Primitives.hostPlan.firstPacket divide,
      q ∉ wires (Rolling1588.placedFirstPacket divide) := by
  rw [hostPlan_firstPacket]
  intro q hq used
  have h := placedFirstPacket_pass divide q used
  simp only [firstCheck, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not] at h
  exact h.1 hq

theorem roles_hosts_length (divide : Bool) :
    StairSchedule.exclusiveRoles.length =
      (StairV3Primitives.hostPlan.firstPacket divide).length := by
  rw [hostPlan_firstPacket, exclusiveRoles_eq_nat]
  decide

theorem roles_hosts_nodup (divide : Bool) :
    (StairSchedule.exclusiveRoles ++
      StairV3Primitives.hostPlan.firstPacket divide).Nodup := by
  rw [hostPlan_firstPacket, exclusiveRoles_eq_nat]
  decide +kernel

/-! ## The hosted first packet -/

/-- The hosted packet touches none of the 44 exclusive roles. -/
theorem hostedFirstPacket_avoids (divide : Bool) :
    ∀ q ∈ StairSchedule.exclusiveRoles, q ∉ wires (hostedFirstPacket divide) :=
  StairLoan.rebindMany_roles_free _ _ _ (roles_hosts_length divide)
    (roles_hosts_nodup divide) (placedFirstPacket_hostsFree divide)

/-- Physical sites of the hosted packet (map `lowPlace`). -/
theorem hostedFirstPacket_placed (divide : Bool) :
    ∀ x ∈ wires (hostedFirstPacket divide),
      lowPlace x ∈ StairHoleSupport.recordArena ∧
        lowPlace x ∉ StairHoleSupport.oldHoles ∧
        lowPlace x ∉ StairPhysicalInventory.physicalHoles := by
  intro x hx
  have avoid := hostedFirstPacket_avoids divide
  have hx' := hx
  rw [hostedFirstPacket] at hx'
  rcases rebindMany_support _ _ _ x hx' with hh | hr | hp
  · rw [hostPlan_firstPacket] at hh
    exact goodNat_spec (List.all_eq_true.mp hostsGood x hh)
  · exact absurd hx (avoid x hr)
  · have h := placedFirstPacket_pass divide x hp
    simp only [firstCheck, Bool.and_eq_true, Bool.or_eq_true,
      decide_eq_true_eq] at h
    rcases h.2 with hr | hg
    · rw [← exclusiveRoles_eq_nat] at hr
      exact absurd hx (avoid x hr)
    · exact goodNat_spec hg

/-- LT1's `PieceOK holes lowPlace` shape, for every hole list inside the 44
new omissions (in particular `StairCertificateV3.holes40`). -/
theorem hostedFirstPacket_pieceOK (holes : List Wire)
    (hsub : ∀ q ∈ holes, q ∈ StairPhysicalInventory.physicalHoles)
    (divide : Bool) :
    (∀ x ∈ wires (hostedFirstPacket divide),
        lowPlace x ∈ StairHoleSupport.recordArena ∧
          lowPlace x ∉ StairHoleSupport.oldHoles) ∧
      (∀ x ∈ wires (hostedFirstPacket divide), lowPlace x ∉ holes) := by
  refine ⟨fun x hx => ?_, fun x hx hh => ?_⟩
  · have h := hostedFirstPacket_placed divide x hx
    exact ⟨h.1, h.2.1⟩
  · exact (hostedFirstPacket_placed divide x hx).2.2 (hsub _ hh)



/-! ## Physicality (record proof, re-stated publicly) -/








end ECDSAAdd.Entrant.StairFirstPacketHosted

end
end Merge_StairFirstPacketHosted_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairSiteOpenPieces_at_StairSideA` -/
section Merge_StairSiteOpenPieces_at_StairSideA

/-!
# Field 12: the still-open pieces (LT6 integrator)

`StairSiteAvoidance.OpenPiecesRest holes` (LT1) lists one `PieceOK holes f P`
fact per program piece.  `PiecesOpen holes` is that list minus the pieces that
are closed by a peer theorem, and `piecesRest_of` fills the closed ones:

* `firstPacketEntry` / `firstPacketExit` — LT20's
  `StairFirstPacketHosted.hostedFirstPacket_pieceOK` (the two first packets hosted
  on `hosts 87`; every hole list inside the 44 physical holes);
* `canon`, `center`, `endpointDiv`, `endpointMult`, `entryTicks`, `exitTicks`,
  `entryLast`, `exitTail`, `entryFirstPack`, `exitFirstUnpack`, `eraseB`, `loadB`,
  `x1N`, `groups`, `groupsExit` — LT35's `StairSiteEasy.*39` facts for `holes39`, transported to every
  sub-list of `holes39` (`PieceOK` is antitone in the hole list);
* `square` — LT40's `StairSquareFinal.squareEntryHL_pieceOK` (the hole-free square, LT36–LT40).

ALL pieces are now closed (stage/encode/decode/borrowOut/entryY/entryX/exitY: LT35's
`StairSiteEasyFrame*`), so `piecesRest_of` has no open-piece argument any more.
-/

section

set_option autoImplicit false

namespace ECDSAAdd.Entrant.StairSiteOpenPieces

open ECDSAAdd Arithmetic Challenge
open MappedCompressed Secp256k1 BalancedField
open StairConcreteAssembly StairSiteAvoidance

/-- `PieceOK` for a hole list gives it for every sub-list. -/
theorem pieceOK_mono {holes holes' : List Wire} (hh : ∀ q ∈ holes, q ∈ holes')
    {f : Wire → Wire} {P : Program} (h : PieceOK holes' f P) : PieceOK holes f P :=
  ⟨h.1, fun x hx hq => h.2 x hx (hh _ hq)⟩


end ECDSAAdd.Entrant.StairSiteOpenPieces

end
end Merge_StairSiteOpenPieces_at_StairSideA

/-! ### merged from `ECDSAAdd.Submission.Entrant.StairOpenWiring_at_StairSideA` -/
section Merge_StairOpenWiring_at_StairSideA

/-!
# StairOpen wiring for the concrete assembly (LT6 integrator)

`StairCertificate.StairOpen concreteAssembly` is the official checklist.  This
module fills every field that is proved in exact form and collects what is
still open, verbatim, in `Remaining`.  When a peer closes a field, the field is
removed from `Remaining` and filled in `stairOpen_of_remaining` from the peer
theorem.

Closed unconditionally here:
* field 1 `codec_functional`  — `StairCodecFunctionalV3.codecFunctionalSpec` (LT1's proof, v3 budgets)
* field 3 `loan_forward`      — `StairLoanForwardB.half760Loan_forward_spec` (LT12)
* field 4 `loan_inverse`      — `StairLoanInverse.loan_inverse` (LT8)
* field 5 `half_support`      — `StairHalfSupportField.half_support` (LT9)
* field 6 `endpoint_run`      — `StairEndpointLoan44.multiplicationRunSpec44` (LT19, 44-site endpoint)
* field 9 `physical_composition` — `StairPhysicalV3.physical_composition` (LT7, no hypotheses)
* field 11 `slot_composition` — `StairSlotsPlan.slot_composition` (LT4; overhead ≤ 344,736 with the 44 endpoint and LT47's windows)
* field 10 `count_composition` — `count_composition` below (LT12's ledger `StairCountsHosted.count_totals`)

* fields 2 `checkpoint_composition`, 7 `loan_composition`, 13 `host_replay` — CLOSED (LT47, on the
  defect-2-fixed program) from the pinned plans of LT43g: `StairField2V3Field2R.entryPlanR` /
  `exitPlanR` with LT47's record facts `StairField2V3LastRecX.lastRecX` / `juncRecX`;
  field 2 = `field2_of_plansR`, field 7 = `StairLoanField7RR.loan_composition_RR`, field 13 =
  `hostReplaySpec_v3_final` from `entryClean_of_planR` / `exitClean_of_planR` and field 7

* field 12 `site_avoidance` — CLOSED: LT1's `StairSitePieces.site_avoidance_rest` with every
  piece filled in `StairSiteOpenPieces.piecesRest_of` (LT20 first packets, LT35 easy + frame
  pieces, LT40 square)

Derived here (no longer a separate open field):
* field 8 `semantic_composition` — LT11's `StairSemanticFinal.semantic_composition_v3`
  from field 13 alone (`host_replay_of h`); its caller-support premises
  `EntrySupportD`/`ExitSupportD` are proved (`entrySupportV3`, `exitSupportV3`).
-/

section

set_option autoImplicit false

namespace ECDSAAdd.Entrant.StairOpenWiring

open ECDSAAdd Arithmetic Challenge
open MappedCompressed Secp256k1 BalancedField

/-- What is still open for `concreteAssembly`: NOTHING (LT47).  Kept as an (empty)
structure so the wiring and the final `Main` swap keep their shape. -/
structure RemainingFor (holes : List Wire) : Prop

/-- ★ THE hole list of the entry, as pool indices — the ONE line to change when the
proved list changes (any duplicate-free sub-list of the 44 physical holes
`720 … 764` without `760`; `finalHoles_sub` / `finalHoles_nodup` re-check it by
kernel evaluation).  Now: the 39 sites 725..759, 761..764 (coordinator 18:37);
Q = 1586 − length is passed to `certificate_of_remaining` and checked by `decide`. -/
def finalHoleIndices : List Nat := List.range' 725 35 ++ List.range' 761 4

def finalHoles : List Wire := finalHoleIndices.map Baselines.layout.core.poolWire

theorem finalHoles_sub : ∀ q ∈ finalHoles, q ∈ StairPhysicalInventory.physicalHoles := by
  -- K4-B (replay budget): structural on the pool indices (no pool lookup is evaluated)
  rw [StairPhysicalInventory.physicalHoles_eq]
  intro q hq
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
  apply List.mem_map_of_mem
  simp only [finalHoleIndices, List.mem_append, List.mem_range'_1] at hi ⊢
  omega

-- assemble.py: dropped ECDSAAdd.Entrant.StairOpenWiring.finalHoles_nodup
/-- The entry's list lies inside `holes39` (LT35's easy field-12 pieces are stated for
`holes39`; re-prove them if the list ever grows beyond it). -/
theorem finalHoles_sub39 : ∀ q ∈ finalHoles, q ∈ StairCertificate.holes39 :=
  fun _ hq => hq

/-- What is still open, for the entry's hole list. -/
abbrev Remaining : Prop := RemainingFor finalHoles


/-- Field 3, closed. -/
theorem loan_forward : StairCertificate.PositiveHalfRunSpec true :=
  StairLoanForwardB.half760Loan_forward_spec

/-- Field 4, closed. -/
theorem loan_inverse : StairCertificate.PositiveHalfRunSpec false :=
  StairLoanInverse.loan_inverse

/-- Field 5, closed. -/
theorem half_support : StairCertificate.WholeHalfSupport :=
  StairHalfSupportField.half_support

/-- Field 6, closed: LT19's 44-site multiplication endpoint (the value of the
`bestLoans.endPacket false 68` slot), no hypotheses. -/
theorem endpoint_run : StairEndpointLoan44.MultiplicationRunSpec44 :=
  StairEndpointLoan44.multiplicationRunSpec44


/-- The half-loan interface from the closed fields 3, 4, 5 (the body of
`StairCertificate.half760_interface`, which needs a whole `StairOpen`). -/
theorem half760 :
    StairReplay.Half760LoanHypothesis
      (fun divide d => StairLoan.half760Loan d divide) where
  run_eq divide d hd origin clean X Y s fresh old input := by
    by_cases hz : d = 0
    · subst d
      exact StairLoan.half760Loan_zero_run_eq divide
        Rolling1588Lifetime.half_ports_nodup origin clean X Y s fresh old input
    · have hp : 0 < d := Nat.pos_of_ne_zero hz
      cases divide with
      | false => exact loan_inverse d hp hd origin clean X Y s fresh old input
      | true => exact loan_forward d hp hd origin clean X Y s fresh old input
  counts divide d hd := by
    have loan := StairLoan.half760Loan_counts d divide hd
    have record := R2Life760.half760_counts divide
    constructor <;> omega
  support divide d hd := half_support divide d hd
  physical divide d _ := StairLoanSupport.half760Loan_physical d divide









/-- LT47: nothing remains. -/
theorem remaining : Remaining := ⟨⟩


end ECDSAAdd.Entrant.StairOpenWiring

end
end Merge_StairOpenWiring_at_StairSideA
end
-- ==== end StairSideA ====

end
