import ECDSAAdd.Framework.WireRename
import ECDSAAdd.Challenge.Contract
import ECDSAAdd.Arithmetic.PhysicalGateCheck

namespace ECDSAAdd.Entrant.ExtensionParity
set_option linter.unusedSimpArgs false

/-- The late division junction's letter, sum extension, difference extension
    and parity destination in the kernel wire numbering. -/
def swap : Program := [.CX 528 1752, .CCX 465 1752 528, .CX 528 1752]
def parityTap : Program := [.CX 1752 1288, .CX 528 1288]
def corrected : Program := [.CX 528 1752, .measureX 528 [] [.CZ 465 1752]]
def direct : Program := [.CX 528 1752, .measureX 528 [] []]

private theorem tap_commutes (m : List Bool) (s : State) :
    run (swap ++ parityTap) m s = run (parityTap ++ swap) m s := by
  apply State.extensionality
  · rfl
  funext q
  by_cases qa : q = 528 <;> by_cases qb : q = 1752 <;> by_cases qz : q = 1288 <;>
    simp_all [swap, parityTap, run, writeBit, Function.update_apply, Bool.xor_assoc,
      Bool.xor_left_comm, Bool.xor_comm]

/-- The old measured sum is x xor (letter AND (x xor y)). Its CZ correction
    cancels the second term exactly when the measurement outcome is one. -/
theorem absorb (m : List Bool) (s : State) :
    run (swap ++ corrected) m s = run direct m s := by
  cases m with
  | nil =>
    apply State.extensionality
    · rfl
    · funext q
      by_cases qa : q = 528 <;> by_cases qb : q = 1752 <;>
        simp_all [swap, corrected, direct, run, measureAndCorrect, correct, writeBit,
          Function.update_apply, Bool.xor_assoc, Bool.xor_comm, Bool.xor_left_comm]
  | cons v rest =>
    cases v <;> apply State.extensionality
    all_goals first
    | (cases ha : s.basis 528 <;> cases hb : s.basis 1752 <;> cases hc : s.basis 465 <;>
        solve | simp [swap, corrected, direct, run, measureAndCorrect, correct, writeBit,
          Function.update_apply, ha, hb, hc])
    | (funext q
       by_cases qa : q = 528 <;> by_cases qb : q = 1752 <;>
         simp_all [swap, corrected, direct, run, measureAndCorrect, correct, writeBit,
           Function.update_apply, Bool.xor_assoc, Bool.xor_comm, Bool.xor_left_comm])

theorem splice (body : Program)
    (move : ∀ m s, run (swap ++ body) m s = run (body ++ swap) m s) (m : List Bool) (s : State) :
    run (parityTap ++ (body ++ direct)) m s =
    run (swap ++ (parityTap ++ (body ++ corrected))) m s := by
  have app {p q : Program} (eqv : ∀ n t, run p n t = run q n t)
      (hm : measurementCount p = measurementCount q) (r : Program) (n : List Bool) (t : State) :
      run (p ++ r) n t = run (q ++ r) n t := by
    rw [run_append, run_append, hm, eqv]
  have left {p q : Program} (eqv : ∀ n t, run p n t = run q n t)
      (r : Program) (n : List Bool) (t : State) :
      run (r ++ p) n t = run (r ++ q) n t := by rw [run_append, run_append, eqv]
  symm
  calc
    _ = run (parityTap ++ (swap ++ (body ++ corrected))) m s := by
      simpa only [List.append_assoc] using app tap_commutes (by decide) (body ++ corrected) m s
    _ = run (parityTap ++ (body ++ (swap ++ corrected))) m s := by
      apply left _ parityTap
      intro n t
      simpa only [List.append_assoc] using app move
        (by simp [measurementCount_append, swap, measurementCount]) corrected n t
    _ = _ := left (left absorb body) parityTap m s

end ECDSAAdd.Entrant.ExtensionParity
