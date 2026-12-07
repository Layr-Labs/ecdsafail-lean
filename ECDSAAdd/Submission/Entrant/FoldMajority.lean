import ECDSAAdd.Framework.Semantics

namespace ECDSAAdd.Entrant.FoldMajority

/-- Accumulate the carry of the three low bits using
    maj(z,b,c) = c xor ((b xor c) and (z xor c)), where z = a xor lo. -/
def forward (a b c lo hi : Wire) : Program :=
  [.CX a lo, .CX c lo, .CX c b, .CCX b lo hi, .CX c hi, .CX c b, .CX b lo]

def backward (a b c lo hi : Wire) : Program :=
  (forward a b c lo hi).reverse

private theorem state_eq {s r : State} (hp : s.phase = r.phase)
    (hb : ∀ w, s.basis w = r.basis w) : s = r := by
  cases s; cases r; congr 1; funext w; exact hb w

set_option linter.unusedSimpArgs false in
theorem forward_eq (a b c lo hi spare : Wire) (h : [a,b,c,lo,hi,spare].Nodup)
    (m : List Bool) (s : State) :
    run (forward a b c lo hi) m s =
      run [.CX a lo, .CCX b lo hi, .CX b lo, .CCX c lo hi, .CX c lo] m s := by
  apply state_eq
  · rfl
  intro w
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  obtain ⟨⟨hab,hac,hal,hah,_⟩, ⟨hbc,hbl,hbh,_⟩, ⟨hcl,hch,_⟩, ⟨hlh,_⟩, _, _⟩ := h
  have casesWire : w = b ∨ w = lo ∨ w = hi ∨ (w ≠ b ∧ w ≠ lo ∧ w ≠ hi) := by
    by_cases hb : w = b <;> by_cases hl : w = lo <;> by_cases hh : w = hi <;> simp [*]
  rcases casesWire with hw | hw | hw | ⟨hwb,hwl,hwh⟩
  all_goals try subst w
  all_goals simp (disch := first | assumption | exact Ne.symm (by assumption)) only
    [forward, run, writeBit, Function.update_self, Function.update_of_ne]
  all_goals cases s.basis a <;> cases s.basis b <;> cases s.basis c <;> cases s.basis lo <;> cases s.basis hi <;> rfl

set_option linter.unusedSimpArgs false in
theorem backward_eq (a b c lo hi spare : Wire) (h : [a,b,c,lo,hi,spare].Nodup)
    (m : List Bool) (s : State) :
    run (backward a b c lo hi) m s =
      run [.CX c lo, .CCX c lo hi, .CX b lo, .CCX b lo hi, .CX a lo] m s := by
  apply state_eq
  · rfl
  intro w
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  obtain ⟨⟨hab,hac,hal,hah,_⟩, ⟨hbc,hbl,hbh,_⟩, ⟨hcl,hch,_⟩, ⟨hlh,_⟩, _, _⟩ := h
  have casesWire : w = b ∨ w = lo ∨ w = hi ∨ (w ≠ b ∧ w ≠ lo ∧ w ≠ hi) := by
    by_cases hb : w = b <;> by_cases hl : w = lo <;> by_cases hh : w = hi <;> simp [*]
  rcases casesWire with hw | hw | hw | ⟨hwb,hwl,hwh⟩
  all_goals try subst w
  all_goals simp (disch := first | assumption | exact Ne.symm (by assumption)) only
    [backward, forward, List.reverse_cons, List.reverse_nil, List.cons_append, List.nil_append, run, writeBit, Function.update_self, Function.update_of_ne]
  all_goals cases s.basis a <;> cases s.basis b <;> cases s.basis c <;> cases s.basis lo <;> cases s.basis hi <;> rfl

end ECDSAAdd.Entrant.FoldMajority
