import ECDSAAdd.Submission.Entrant.MainT4

/-!
# `OptSquareR34`: Negated 0-T Row-0 Squarers for `R3` & `R4` (`-137 T`, `-128 M`, `-207,966 Q×T`)

Replaces `rawMakeSquare` (`row0AndChain(65)` = `65 T`) and `JointCarry.selected` on both `R3` and `R4`
inside `toom4LeavesMakeOpt` / `toom4LeavesClearOpt` with `ptriUnheldMake` (`0 T` row-0, only `64`
reusable carry wires!) and `ptriUnheldClear` (`63` reusable carry wires!), negating the triangular
outputs at `0 T` and propagating the negation cleanly through `toom4InterpFwdR34` / `RevR34` and
Cascade Step 4 (`rsubKBC` restores `+c4` identically!).

Exact T-count delta:
* `R3` make: `-65 T, -64 M` (`ptriUnheldMake` vs `rawMakeSquare`, `addGidney 66×67` vs `subGidney 66×67`)
* `R3` clear: `0 T` (`ptriUnheldClear` vs `JointCarry.selected`)
* `R4` make: `-64 T, -64 M` (`ptriUnheldMake` + `addGidney 66×66 cout=s4`) + `1 T` (`u0_hi[28]` borrow shift) = `-63 T`
* `R4` clear: `0 T` (`subGidneyCout0T 66×66 cout=s4` + `ptriUnheldClear`) + `1 T` (`u0_hi[28]` borrow shift) = `+1 T`
* `Op 02` (`subKBC 133×133` vs `rsubKBC 136×136`): `-3 T` fwd, `-3 T` rev = `-6 T`
* `Op 09` (`addKBC 125×133` vs `subKBC 128×136`): `-3 T` fwd, `-3 T` rev = `-6 T`
* `Cascade Step 4` (`rsubKBC 66×131` vs `addKBC 66×130`): `+1 T` fwd, `+1 T` rev = `+2 T`
* **Total: `-137 T, -128 M` (`43,234 → 43,097 T`), 0 extra wires (`wires ⊆ toom4U`).**
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false


namespace ECDSAAdd.Entrant.OptSquareR34

open ECDSAAdd ECDSAAdd.Secp256k1 ECDSAAdd.Arithmetic ECDSAAdd.Entrant
open W4_Toom4_Square W4_Toom4_Sem W4_Toom4_Arith7 W4_Toom4_Sem7a

/-! ## 0. Unheld 0-T Row-0 Triangular Squarer (`pool.length ≥ m - 3 = 64`) -/

/-- Exact make-dual of `OptSquareK2.triRowsUnheldClear`: adds rows `ci :: rest` into `dstTail`
    while erasing carries after each row via `OptSquareCore.addGidney` (`pool.length ≥ xs.length - 2`). -/
def triRowsUnheldMake : List Wire → List Wire → List Wire → Program
  | ci :: r :: rs, dstTail, pool =>
      let L := (r :: rs).length
      let row := dstTail.take (L + 1)
      let rowLo := dstTail.take L
      let rowTop := (dstTail.drop L).headD 0
      let cs := pool.take (L - 1)
      (OptSquareCore.xorWhenFalse ci rowLo ++
        OptSquareCore.addGidney (r :: rs) rowLo cs (some ci) (some rowTop) ++
        OptSquareCore.xorWhenFalse ci row) ++
      triRowsUnheldMake (r :: rs) (dstTail.drop 2) pool
  | _, _, _ => []

/-- Unheld `0-T` row-0 no-top triangular squarer: requires only `pool.length ≥ xs.length - 3` (`64` for `m = 67`!). -/
def ptriUnheldMake (xs dstFrom1 pool : List Wire) : Program :=
  match xs with
  | c0 :: c1 :: r2 :: rs =>
      let rest0 := c1 :: r2 :: rs
      let rest1 := r2 :: rs
      let k0 := rest0.length
      let L1 := rest1.length
      let row1 := (dstFrom1.drop 2).take (L1 + 1)
      let row1Lo := (dstFrom1.drop 2).take L1
      let row1Top := (dstFrom1.drop (2 + L1)).headD 0
      let cs1 := pool.take (L1 - 1)
      OptSquareCore.row0InitLoop c0 rest0 (dstFrom1.take k0) ++
      (OptSquareCore.xorWhenFalse c1 row1Lo ++
        OptSquareCore.addGidney rest1 row1Lo cs1 (some c1) (some row1Top) ++
        OptSquareCore.xorWhenFalse c1 row1) ++
      triRowsUnheldMake rest1 (dstFrom1.drop 4) pool
  | _ => []

def triRowsUnheldMakeCnt : Nat → OptSquareCore.Counts
  | n + 2 =>
      let r := OptSquareCore.Counts.add
        (OptSquareCore.Counts.add ⟨0, 0, 2 * (n + 1)⟩
          (OptSquareCore.addGidneyCnt (n + 1) (n + 1) true true))
        ⟨0, 0, 2 * (n + 2)⟩
      OptSquareCore.Counts.add r (triRowsUnheldMakeCnt (n + 1))
  | _ => OptSquareCore.Counts.zero

def ptriUnheldMakeCnt (k : Nat) : OptSquareCore.Counts :=
  let row0 : OptSquareCore.Counts := ⟨0, 0, 3 * (k - 1)⟩
  let row1 : OptSquareCore.Counts :=
    OptSquareCore.Counts.add
      (OptSquareCore.Counts.add ⟨0, 0, 2 * (k - 2)⟩
        (OptSquareCore.addGidneyCnt (k - 2) (k - 2) true true))
      ⟨0, 0, 2 * (k - 1)⟩
  OptSquareCore.Counts.add (OptSquareCore.Counts.add row0 row1) (triRowsUnheldMakeCnt (k - 2))

theorem nodup_of_count_le_local {α : Type*} [BEq α] [LawfulBEq α] {l₁ l₂ : List α}
    (hnd : l₂.Nodup) (hle : ∀ a, l₁.count a ≤ l₂.count a) : l₁.Nodup :=
  List.nodup_iff_count_le_one.mpr fun a => (hle a).trans (List.nodup_iff_count_le_one.mp hnd a)

private theorem regValue_nil_local (b : BasisState) : regValue [] b = 0 := rfl

private theorem regValue_cons_local (w : Wire) (ws : List Wire) (b : BasisState) :
    regValue (w :: ws) b = OptSquareCore.b2n (b w) + 2 * regValue ws b := by
  simp [regValue, OptSquareCore.b2n]

private theorem triRow_nodup_local (ci : Wire) (rest dstTail pool : List Wire)
    (hdst : rest.length + 1 ≤ dstTail.length)
    (hnd : ((ci :: rest) ++ dstTail ++ pool).Nodup) :
    let L := rest.length
    let row := dstTail.take (L + 1)
    let rowLo := dstTail.take L
    let rowTop := (dstTail.drop L).headD 0
    let cs := pool.take (L - 1)
    row = rowLo ++ [rowTop] ∧
    (ci :: row).Nodup ∧
    (ci :: rowLo).Nodup ∧
    (rest ++ rowLo ++ cs ++ [ci, rowTop]).Nodup ∧
    (rest ++ dstTail.drop 2 ++ pool).Nodup := by
  intro L row rowLo rowTop cs
  have hne : dstTail.drop L ≠ [] := by
    intro h; have := congrArg List.length h; simp [L] at this; omega
  have hrow_eq : row = rowLo ++ [rowTop] := by
    cases hd : dstTail.drop L with
    | nil => exact absurd hd hne
    | cons x xs' =>
      have hsp : dstTail = rowLo ++ x :: xs' := by rw [← hd, List.take_append_drop]
      have hl : rowLo.length = L := by simp [rowLo, L]; omega
      have htk : (rowLo ++ x :: xs').take (L + 1) = rowLo ++ [x] := by
        rw [List.take_append, hl]; simp [Nat.add_sub_cancel_left, hl]
      dsimp only [row, rowTop]; rw [hd, List.headD_cons]; conv_lhs => rw [hsp]; exact htk
  have hnd_row : (ci :: row).Nodup := by
    have hsub : (ci :: row).Sublist ((ci :: rest) ++ dstTail ++ pool) := by
      simp only [List.cons_append, List.append_assoc]
      exact List.Sublist.cons₂ ci (List.sublist_append_of_sublist_right
        ((List.take_sublist _ _).trans (List.sublist_append_left _ _)))
    exact hsub.nodup hnd
  have hnd_lo : (ci :: rowLo).Nodup :=
    (List.Sublist.cons₂ ci (hrow_eq ▸ List.sublist_append_left rowLo [rowTop])).nodup hnd_row
  have hnd_keep : (rest ++ rowLo ++ cs ++ [ci, rowTop]).Nodup := by
    have hsub : (ci :: rest ++ row ++ cs).Sublist ((ci :: rest) ++ dstTail ++ pool) := by
      simp only [List.cons_append, List.append_assoc]
      exact List.Sublist.cons₂ ci (List.Sublist.append (List.Sublist.refl _)
        ((List.take_sublist _ _).append (List.take_sublist _ _)))
    have hperm : List.Perm (rest ++ rowLo ++ cs ++ [ci, rowTop]) (ci :: rest ++ row ++ cs) := by
      rw [hrow_eq, List.perm_iff_count]; intro u
      simp only [List.cons_append, List.count_append, List.count_cons, List.count_nil]; omega
    exact hperm.nodup_iff.mpr (hsub.nodup hnd)
  have hnd_next : (rest ++ dstTail.drop 2 ++ pool).Nodup :=
    (((List.sublist_cons_self ci rest).append (List.drop_sublist 2 dstTail)).append
      (List.Sublist.refl pool)).nodup hnd
  exact ⟨hrow_eq, hnd_row, hnd_lo, hnd_keep, hnd_next⟩

private theorem regValue_snoc_local (l : List Wire) (x : Wire) (b : BasisState) :
    regValue (l ++ [x]) b = regValue l b + 2 ^ l.length * OptSquareCore.b2n (b x) := by
  rw [regValue_append]; simp [regValue_cons_local, regValue_nil_local, OptSquareCore.b2n]

private theorem triRowsUnheldMake_counts (xs dstTail pool : List Wire)
    (hdst : 2 * xs.length - 2 ≤ dstTail.length) (hpool : xs.length - 2 ≤ pool.length) :
    OptSquareCore.progCounts (triRowsUnheldMake xs dstTail pool) = triRowsUnheldMakeCnt xs.length := by
  induction xs generalizing dstTail with
  | nil => rfl
  | cons ci rest ih =>
    cases rest with
    | nil => rfl
    | cons r rs =>
      have hlo_len : (dstTail.take (rs.length + 1)).length = rs.length + 1 := by simp at hdst ⊢; omega
      have hrow_len : (dstTail.take (rs.length + 1 + 1)).length = rs.length + 1 + 1 := by simp at hdst ⊢; omega
      have hcs_len : (pool.take (rs.length + 1 - 1)).length = rs.length + 1 - 1 := by simp at hpool ⊢; omega
      simp only [triRowsUnheldMake, List.length_cons]
      rw [OptSquareCore.progCounts_append, OptSquareCore.progCounts_append, OptSquareCore.progCounts_append,
        OptSquareCore.xorWhenFalse_counts,
        OptSquareCore.addGidney_counts (r :: rs) _ _ (some ci) (some _) (by rw [hlo_len, hcs_len]),
        OptSquareCore.xorWhenFalse_counts,
        ih (dstTail.drop 2) (by simp at hdst ⊢; omega) (by simp at hpool ⊢; omega)]
      simp only [List.length_cons, hlo_len, hrow_len, Option.isSome_some, triRowsUnheldMakeCnt]

private theorem triRowsUnheldMake_wires (xs dstTail pool : List Wire)
    (hdst : 2 * xs.length - 2 ≤ dstTail.length) :
    wires (triRowsUnheldMake xs dstTail pool) ⊆ (xs ++ dstTail ++ pool).toFinset := by
  induction xs generalizing dstTail with
  | nil => simp [triRowsUnheldMake, wires]
  | cons ci rest ih =>
    cases rest with
    | nil => simp [triRowsUnheldMake, wires]
    | cons r rs =>
      set L := (r :: rs).length
      intro u hu; simp only [triRowsUnheldMake, wires_append, Finset.mem_union] at hu
      rcases hu with ((h1 | h2) | h3) | h4
      · have hm := OptSquareCore.xorWhenFalse_wires ci (dstTail.take L) h1
        simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢
        rcases hm with rfl | ht
        · left; left; left; rfl
        · left; right; exact List.mem_of_mem_take ht
      · have hm := OptSquareCore.addGidney_wires (r :: rs) (dstTail.take L) (pool.take (L - 1)) (some ci) (some _) h2
        simp only [List.mem_toFinset, List.mem_append, List.mem_cons, Option.mem_toList, Option.some.injEq] at hm ⊢
        rcases hm with (((hr | hd) | hp) | rfl) | rfl
        · left; left; right; exact hr
        · left; right; exact List.mem_of_mem_take hd
        · right; exact List.mem_of_mem_take hp
        · left; left; left; rfl
        · left; right
          have hne : dstTail.drop L ≠ [] := by intro h; have := congrArg List.length h; simp [L] at this hdst; omega
          cases hd : dstTail.drop L with
          | nil => exact absurd hd hne
          | cons x xs' => simp only [List.headD_cons]; exact List.mem_of_mem_drop (hd ▸ List.mem_cons_self)
      · have hm := OptSquareCore.xorWhenFalse_wires ci (dstTail.take (L + 1)) h3
        simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢
        rcases hm with rfl | ht
        · left; left; left; rfl
        · left; right; exact List.mem_of_mem_take ht
      · have hm := ih (dstTail.drop 2) (by simp [L] at hdst ⊢; omega) h4
        simp only [List.mem_toFinset, List.mem_append, List.mem_cons] at hm ⊢
        rcases hm with (hr | hd) | hp
        · left; left; right; exact hr
        · left; right; exact List.mem_of_mem_drop hd
        · right; exact hp

private theorem triRowsUnheldMake_physical (xs dstTail pool : List Wire)
    (hdst : 2 * xs.length - 2 ≤ dstTail.length) (hnd : (xs ++ dstTail ++ pool).Nodup) :
    OptSquareCore.GatePhysical (triRowsUnheldMake xs dstTail pool) := by
  induction xs generalizing dstTail with
  | nil => exact OptSquareCore.gatePhysical_nil
  | cons ci rest ih =>
    cases rest with
    | nil => exact OptSquareCore.gatePhysical_nil
    | cons r rs =>
      obtain ⟨hrow_eq, hnd_row, hnd_lo, hnd_keep, hnd_next⟩ :=
        triRow_nodup_local ci (r :: rs) dstTail pool (by simp at hdst ⊢; omega) hnd
      have hnd_add : ((r :: rs) ++ dstTail.take (r :: rs).length ++ pool.take ((r :: rs).length - 1) ++
          (some ci).toList ++ (some ((dstTail.drop (r :: rs).length).headD 0)).toList).Nodup := by
        simpa only [Option.toList_some, List.append_assoc] using hnd_keep
      simp only [triRowsUnheldMake]
      exact OptSquareCore.gatePhysical_append
        (OptSquareCore.gatePhysical_append
          (OptSquareCore.gatePhysical_append
            (OptSquareCore.xorWhenFalse_physical ci _ (List.nodup_cons.mp hnd_lo).1)
            (OptSquareCore.addGidney_physical _ _ _ _ _ hnd_add))
          (OptSquareCore.xorWhenFalse_physical ci _ (List.nodup_cons.mp hnd_row).1))
        (ih (dstTail.drop 2) (by simp at hdst ⊢; omega) hnd_next)

private theorem triRowsUnheldMake_spec (xs dstTail pool : List Wire)
    (hdst : dstTail.length = 2 * xs.length - 2)
    (hpool : xs.length - 2 ≤ pool.length)
    (hnd : (xs ++ dstTail ++ pool).Nodup)
    (s : State) (m : List Bool)
    (hhi0 : OptSquareCore.AllZero (dstTail.drop (xs.length - 1)) s.basis)
    (hpool0 : OptSquareCore.AllZero pool s.basis) :
    let out := run (triRowsUnheldMake xs dstTail pool) m s
    out.phase = s.phase ∧
    regValue dstTail out.basis =
      regValue (dstTail.take (xs.length - 1)) s.basis + OptSquareRows.triContrib xs s.basis ∧
    (∀ w, w ∉ dstTail → out.basis w = s.basis w) := by
  induction xs generalizing dstTail s m with
  | nil =>
    have hdn : dstTail = [] := List.eq_nil_of_length_eq_zero (by simpa using hdst)
    subst hdn; exact ⟨rfl, rfl, fun _ _ => rfl⟩
  | cons ci rest ih =>
    cases rest with
    | nil =>
      have hdn : dstTail = [] := List.eq_nil_of_length_eq_zero (by simpa using hdst)
      subst hdn; exact ⟨rfl, rfl, fun _ _ => rfl⟩
    | cons r rs =>
      intro out
      set L := (r :: rs).length with hL_def
      have hL1 : 1 ≤ L := by simp [L]
      have hxs_len : (ci :: r :: rs).length = L + 1 := rfl
      rw [hxs_len] at hdst hpool
      rw [hxs_len, Nat.add_sub_cancel] at hhi0 ⊢
      obtain ⟨hrow_eq, hnd_row, hnd_lo, hnd_keep, hnd_next⟩ :=
        triRow_nodup_local ci (r :: rs) dstTail pool (by omega) hnd
      set row := dstTail.take (L + 1)
      set rowLo := dstTail.take L
      set rowTop := (dstTail.drop L).headD 0
      set cs := pool.take (L - 1)
      have hlo_len : rowLo.length = L := by simp [rowLo]; omega
      have hrow_len : row.length = L + 1 := by simp [row]; omega
      have hcs_len : cs.length = L - 1 := by simp [cs]; omega
      have hnd_add : ((r :: rs) ++ rowLo ++ cs ++ (some ci).toList ++ (some rowTop).toList).Nodup := by
        simpa only [Option.toList_some, List.append_assoc] using hnd_keep
      have htop_mem : rowTop ∈ dstTail.drop L := by
        have hne : dstTail.drop L ≠ [] := by intro h; have := congrArg List.length h; simp [L] at this hdst; omega
        cases hd : dstTail.drop L with
        | nil => exact absurd hd hne
        | cons x xs' => simp [rowTop, hd]
      have htop0 : s.basis rowTop = false := hhi0 rowTop htop_mem
      have htop_nlo : rowTop ∉ rowLo := by
        have hr : (rowLo ++ [rowTop]).Nodup := hrow_eq ▸ (List.nodup_cons.mp hnd_row).2
        exact fun hm => (List.nodup_append.mp hr).2.2 rowTop hm rowTop (List.mem_singleton_self _) rfl
      have hdisj_dst_pool : ∀ w ∈ pool, w ∉ dstTail := fun w hw hm => by
        have hsub : (dstTail ++ pool).Sublist ((ci :: r :: rs) ++ dstTail ++ pool) := by
          simp only [List.append_assoc]; exact List.sublist_append_of_sublist_right (List.Sublist.refl _)
        exact (List.nodup_append.mp (hsub.nodup hnd)).2.2 w hm w hw rfl
      have hdisj_x_dst : ∀ w ∈ ci :: r :: rs, w ∉ dstTail := fun w hw hm => by
        have hsub : ((ci :: r :: rs) ++ dstTail).Sublist ((ci :: r :: rs) ++ dstTail ++ pool) :=
          List.sublist_append_left _ _
        exact (List.nodup_append.mp (hsub.nodup hnd)).2.2 w hw w hm rfl
      set rowP := OptSquareCore.xorWhenFalse ci rowLo ++
        OptSquareCore.addGidney (r :: rs) rowLo cs (some ci) (some rowTop) ++
        OptSquareCore.xorWhenFalse ci row
      have hmk_eq : triRowsUnheldMake (ci :: r :: rs) dstTail pool =
          rowP ++ triRowsUnheldMake (r :: rs) (dstTail.drop 2) pool := rfl
      obtain ⟨m1, m2, hrun⟩ := run_append2 rowP (triRowsUnheldMake (r :: rs) (dstTail.drop 2) pool) m s
      have hm_lo : measurementCount (OptSquareCore.xorWhenFalse ci rowLo) = 0 := by
        have h := OptSquareCore.xorWhenFalse_counts ci rowLo; simp [OptSquareCore.progCounts] at h; exact h.2.1
      have hm_row : measurementCount (OptSquareCore.xorWhenFalse ci row) = 0 := by
        have h := OptSquareCore.xorWhenFalse_counts ci row; simp [OptSquareCore.progCounts] at h; exact h.2.1
      obtain ⟨m1a, m1b, m1c, hrunR⟩ := run_append3 (OptSquareCore.xorWhenFalse ci rowLo)
        (OptSquareCore.addGidney (r :: rs) rowLo cs (some ci) (some rowTop))
        (OptSquareCore.xorWhenFalse ci row) m1 s
      set s1a := run (OptSquareCore.xorWhenFalse ci rowLo) m1a s
      set s1b := run (OptSquareCore.addGidney (r :: rs) rowLo cs (some ci) (some rowTop)) m1b s1a
      set s1 := run rowP m1 s
      have hs1_eq : s1 = run (OptSquareCore.xorWhenFalse ci row) m1c s1b := hrunR
      obtain ⟨hp1a, _, ho1a⟩ := OptSquareCore.xorWhenFalse_spec ci rowLo hnd_lo s m1a
      have hv1a := OptSquareCore.xorWhenFalse_regValue ci rowLo hnd_lo s m1a
      have hcs1a0 : OptSquareCore.AllZero cs s1a.basis := fun w hw =>
        (ho1a w (fun hm => hdisj_dst_pool w (List.mem_of_mem_take hw) (List.mem_of_mem_take hm))).trans
          (hpool0 w (List.mem_of_mem_take hw))
      obtain ⟨hp1b, hv1b, ho1b⟩ := OptSquareCore.addGidney_spec (r :: rs) rowLo cs (some ci) (some rowTop)
        hnd_add (by intro h; rw [h] at hlo_len; simp [hL_def] at hlo_len) (by omega) (by omega) s1a m1b hcs1a0
        (fun co hce => by injection hce with hce; subst hce; exact (ho1a rowTop htop_nlo).trans htop0)
      dsimp only at hv1b
      obtain ⟨hp1c, _, ho1c⟩ := OptSquareCore.xorWhenFalse_spec ci row hnd_row s1b m1c
      have hv1c := OptSquareCore.xorWhenFalse_regValue ci row hnd_row s1b m1c
      have hs1_out : ∀ w, w ∉ row → s1.basis w = s.basis w := fun w hw => by
        have hw_sp : w ∉ rowLo ++ [rowTop] := by rwa [← hrow_eq]
        rw [hs1_eq, ho1c w hw, ho1b w (by simpa only [Option.toList_some] using hw_sp),
          ho1a w (fun hm => hw_sp (List.mem_append_left _ hm))]
      have hs1_x : ∀ w ∈ ci :: r :: rs, s1.basis w = s.basis w := fun w hw =>
        hs1_out w (fun hm => hdisj_x_dst w hw (List.mem_of_mem_take hm))
      have hs1_ci : s1b.basis ci = s.basis ci :=
        (ho1b ci (fun hm => hdisj_x_dst ci (by simp) (by
          rw [Option.toList_some] at hm; exact List.mem_of_mem_take (hrow_eq.symm ▸ hm)))).trans
          ((ho1a ci (List.nodup_cons.mp hnd_lo).1))
      have hs1a_ci : s1a.basis ci = s.basis ci := ho1a ci (List.nodup_cons.mp hnd_lo).1
      have hs1a_r : regValue (r :: rs) s1a.basis = regValue (r :: rs) s.basis :=
        regValue_congr _ _ _ (fun w hw => ho1a w (fun hm =>
          hdisj_x_dst w (List.mem_cons_of_mem _ hw) (List.mem_of_mem_take hm)))
      set c0v := if s.basis ci then regValue (r :: rs) s.basis + 1 else 2 ^ L - regValue (r :: rs) s.basis
      have hs1_row_val : regValue row s1.basis = regValue rowLo s.basis + c0v := by
        rw [hs1_eq, hv1c, hs1_ci, hrow_len]
        have hrv : regValue row s1b.basis = regValue rowLo s1b.basis + 2 ^ L * OptSquareCore.b2n (s1b.basis rowTop) := by
          rw [hrow_eq, regValue_snoc_local, hlo_len]
        rw [hlo_len] at hv1b; rw [← hrv] at hv1b
        rw [hv1b, hv1a, hs1a_r, hs1a_ci, hlo_len]
        have hltA : regValue (r :: rs) s.basis < 2 ^ L := regValue_lt _ _
        have hltB : regValue rowLo s.basis < 2 ^ L := hlo_len ▸ regValue_lt rowLo s.basis
        have hpow : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [pow_succ, Nat.mul_comm]
        cases hc : s.basis ci
        · simp only [c0v, OptSquareCore.b2n, hc, ↓reduceIte, Bool.false_eq_true, Nat.add_zero] at hv1b ⊢
          have h1 : 2 ^ L - 1 - regValue rowLo s.basis + regValue (r :: rs) s.basis < 2 ^ (L + 1) := by omega
          omega
        · simp only [c0v, OptSquareCore.b2n, hc, ↓reduceIte] at hv1b ⊢
          omega
      have hs1_hi0 : OptSquareCore.AllZero ((dstTail.drop 2).drop (L - 1)) s1.basis := by
        intro w hw; rw [List.drop_drop] at hw
        have hw' : w ∈ dstTail.drop (L + 1) := by
          simpa only [show 2 + (L - 1) = L + 1 by omega] using hw
        have hnd_d : (row ++ dstTail.drop (L + 1)).Nodup := by
          rw [List.take_append_drop]
          exact ((List.sublist_append_of_sublist_right (List.Sublist.refl _)).trans
            (List.sublist_append_left _ _)).nodup hnd
        rw [hs1_out w (fun hm => (List.nodup_append.mp hnd_d).2.2 w hm w hw' rfl)]
        exact hhi0 w (by
          have hsub : (dstTail.drop (L + 1)).Sublist (dstTail.drop L) := by
            rw [← List.drop_drop]; exact List.drop_sublist 1 _
          exact hsub.subset hw')
      have hs1_pool0 : OptSquareCore.AllZero pool s1.basis := fun w hw =>
        (hs1_out w (fun hm => hdisj_dst_pool w hw (List.mem_of_mem_take hm))).trans (hpool0 w hw)
      obtain ⟨hp2, hv2, ho2⟩ := ih (dstTail.drop 2) (by simp [L] at hdst ⊢; omega) (by omega)
        hnd_next s1 m2 hs1_hi0 hs1_pool0
      have htake2_len : (dstTail.take 2).length = 2 := by simp; omega
      have hdisj_t2 : ∀ w ∈ dstTail.take 2, w ∉ dstTail.drop 2 := fun w hw hm => by
        have hnd_d : (dstTail.take 2 ++ dstTail.drop 2).Nodup := by
          rw [List.take_append_drop]
          exact ((List.sublist_append_of_sublist_right (List.Sublist.refl _)).trans
            (List.sublist_append_left _ _)).nodup hnd
        exact (List.nodup_append.mp hnd_d).2.2 w hw w hm rfl
      have hrow_sp : row = dstTail.take 2 ++ (dstTail.drop 2).take (L - 1) := by
        dsimp only [row]
        have h1 : (dstTail.take 2 ++ dstTail.drop 2).take (L + 1) =
            dstTail.take 2 ++ (dstTail.drop 2).take (L - 1) := by
          rw [List.take_append, htake2_len, List.take_of_length_le (by omega),
            show L + 1 - 2 = L - 1 by omega]
        rwa [List.take_append_drop] at h1
      have htri_s1 : OptSquareRows.triContrib (r :: rs) s1.basis = OptSquareRows.triContrib (r :: rs) s.basis := by
        have hcongr : ∀ (l : List Wire), (∀ w ∈ l, s1.basis w = s.basis w) →
            OptSquareRows.triContrib l s1.basis = OptSquareRows.triContrib l s.basis := by
          intro l; induction l with
          | nil => intro _; rfl
          | cons a as' iht =>
            intro hag; cases as' with
            | nil => rfl
            | cons a' as'' =>
              simp only [OptSquareRows.triContrib]
              rw [hag a List.mem_cons_self,
                regValue_congr (a' :: as'') _ _ (fun w hw => hag w (List.mem_cons_of_mem _ hw)),
                iht (fun w hw => hag w (List.mem_cons_of_mem _ hw))]
        exact hcongr (r :: rs) (fun w hw => hs1_x w (List.mem_cons_of_mem _ hw))
      have hrowLo_eq : regValue rowLo s.basis = regValue (dstTail.take L) s.basis := rfl
      simp only [out, hmk_eq, hrun]
      refine ⟨hp2.trans (hs1_eq ▸ hp1c.trans (hp1b.trans hp1a)), ?_, fun w hw => ?_⟩
      · have hsp2 : regValue dstTail (run (triRowsUnheldMake (r :: rs) (dstTail.drop 2) pool) m2 s1).basis =
            regValue (dstTail.take 2) s1.basis + 4 * regValue (dstTail.drop 2)
              (run (triRowsUnheldMake (r :: rs) (dstTail.drop 2) pool) m2 s1).basis := by
          have hsp := (List.take_append_drop 2 dstTail).symm
          calc regValue dstTail (run (triRowsUnheldMake (r :: rs) (dstTail.drop 2) pool) m2 s1).basis
              = regValue (dstTail.take 2 ++ dstTail.drop 2) (run (triRowsUnheldMake (r :: rs) (dstTail.drop 2) pool) m2 s1).basis := by
                  rw [← hsp]
            _ = regValue (dstTail.take 2) (run (triRowsUnheldMake (r :: rs) (dstTail.drop 2) pool) m2 s1).basis +
                  2 ^ (dstTail.take 2).length * regValue (dstTail.drop 2) (run (triRowsUnheldMake (r :: rs) (dstTail.drop 2) pool) m2 s1).basis :=
                  regValue_append _ _ _
            _ = regValue (dstTail.take 2) s1.basis +
                  4 * regValue (dstTail.drop 2) (run (triRowsUnheldMake (r :: rs) (dstTail.drop 2) pool) m2 s1).basis := by
                  rw [htake2_len, regValue_congr (dstTail.take 2) _ _ (fun w hw => ho2 w (hdisj_t2 w hw))]; norm_num
        rw [hsp2, hv2, htri_s1]
        have hrow_s1_sp : regValue row s1.basis =
            regValue (dstTail.take 2) s1.basis + 4 * regValue ((dstTail.drop 2).take (L - 1)) s1.basis := by
          rw [hrow_sp, regValue_append, htake2_len]; norm_num
        have hL_eq : (r :: rs).length - 1 = L - 1 := rfl
        rw [hL_eq]
        have htri_def : OptSquareRows.triContrib (ci :: r :: rs) s.basis =
            c0v + 4 * OptSquareRows.triContrib (r :: rs) s.basis := by
          simp only [OptSquareRows.triContrib, c0v, L]
        rw [htri_def, ← hrowLo_eq]
        omega
      · rw [ho2 w (fun hm => hw (List.mem_of_mem_drop hm)),
          hs1_out w (fun hm => hw (List.mem_of_mem_take hm))]

theorem ptriUnheldMake_counts (xs dstFrom1 pool : List Wire)
    (hge : 3 ≤ xs.length) (hdst : dstFrom1.length = 2 * xs.length - 2)
    (hpool : xs.length - 3 ≤ pool.length) :
    OptSquareCore.progCounts (ptriUnheldMake xs dstFrom1 pool) = ptriUnheldMakeCnt xs.length := by
  rcases xs with _ | ⟨c0, _ | ⟨c1, _ | ⟨r2, rs⟩⟩⟩ <;> simp at hge
  set rest0 := c1 :: r2 :: rs
  set rest1 := r2 :: rs
  have hxs_l : (c0 :: rest0).length = rs.length + 3 := rfl
  have hr0_l : rest0.length = rs.length + 2 := rfl
  have hr1_l : rest1.length = rs.length + 1 := rfl
  rw [hxs_l] at hdst hpool
  have h0len : rest0.length = (dstFrom1.take rest0.length).length := by simp [hr0_l, hdst]; omega
  have hlo_len : ((dstFrom1.drop 2).take rest1.length).length = rest1.length := by simp [hr1_l, hdst]; omega
  have hrow_len : ((dstFrom1.drop 2).take (rest1.length + 1)).length = rest1.length + 1 := by simp [hr1_l, hdst]; omega
  have hcs_len : (pool.take (rest1.length - 1)).length = rest1.length - 1 := by simp [hr1_l]; omega
  rw [ptriUnheldMake, OptSquareCore.progCounts_append, OptSquareCore.progCounts_append,
    OptSquareCore.progCounts_append, OptSquareCore.progCounts_append,
    OptSquareRows.row0InitLoop_counts c0 rest0 _ h0len,
    OptSquareCore.xorWhenFalse_counts,
    OptSquareCore.addGidney_counts rest1 _ _ (some c1) (some _) (by rw [hlo_len, hcs_len]),
    OptSquareCore.xorWhenFalse_counts,
    triRowsUnheldMake_counts rest1 (dstFrom1.drop 4) pool (by simp [hr1_l, hdst]; omega) (by rw [hr1_l]; omega)]
  have hlo_len2 : (List.take (r2 :: rs).length (List.drop 2 dstFrom1)).length = rs.length + 1 :=
    hlo_len.trans hr1_l
  have hrow_len2 : (List.take ((r2 :: rs).length + 1) (List.drop 2 dstFrom1)).length = rs.length + 2 :=
    hrow_len.trans (by rw [hr1_l])
  simp only [ptriUnheldMakeCnt, hxs_l, hr0_l, hr1_l, hlo_len2, hrow_len2, Option.isSome_some,
    OptSquareCore.Counts.add, show rs.length + 3 - 2 = rs.length + 1 by omega,
    show rs.length + 3 - 1 = rs.length + 2 by omega]

theorem ptriUnheldMake_wires (xs dstFrom1 pool : List Wire)
    (hge : 3 ≤ xs.length) (hdst : dstFrom1.length = 2 * xs.length - 2) :
    wires (ptriUnheldMake xs dstFrom1 pool) ⊆ (xs ++ dstFrom1 ++ pool).toFinset := by
  rcases xs with _ | ⟨c0, _ | ⟨c1, _ | ⟨r2, rs⟩⟩⟩ <;> simp at hge
  set rest0 := c1 :: r2 :: rs
  set rest1 := r2 :: rs
  have hxs_l : (c0 :: rest0).length = rs.length + 3 := rfl
  have hr1_l : rest1.length = rs.length + 1 := rfl
  rw [hxs_l] at hdst
  intro u hu
  rw [ptriUnheldMake] at hu
  simp only [wires_append, Finset.mem_union] at hu
  rcases hu with (h0 | ((h1a | h1b) | h1c)) | h2
  · have hm := OptSquareRows.row0InitLoop_wires c0 rest0 (dstFrom1.take rest0.length) h0
    simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢
    rcases hm with rfl | hr | hd
    · left; left; left; rfl
    · left; left; right; exact hr
    · left; right; exact List.mem_of_mem_take hd
  · have hm := OptSquareCore.xorWhenFalse_wires c1 ((dstFrom1.drop 2).take rest1.length) h1a
    simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢
    rcases hm with rfl | hd
    · left; left; right; exact List.mem_cons_self
    · left; right; exact List.mem_of_mem_drop (List.mem_of_mem_take hd)
  · have hm := OptSquareCore.addGidney_wires rest1 ((dstFrom1.drop 2).take rest1.length)
      (pool.take (rest1.length - 1)) (some c1) (some _) h1b
    simp only [List.mem_toFinset, List.mem_append, List.mem_cons, Option.mem_toList, Option.some.injEq] at hm ⊢
    rcases hm with (((hr | hd) | hp) | rfl) | rfl
    · left; left; right; right; exact hr
    · left; right; exact List.mem_of_mem_drop (List.mem_of_mem_take hd)
    · right; exact List.mem_of_mem_take hp
    · left; left; right; exact List.mem_cons_self
    · left; right
      have hne : dstFrom1.drop (2 + rest1.length) ≠ [] := by
        intro h; have := congrArg List.length h; simp [hr1_l, hdst] at this; omega
      cases hd : dstFrom1.drop (2 + rest1.length) with
      | nil => exact absurd hd hne
      | cons x xs' => simp only [List.headD_cons]; exact List.mem_of_mem_drop (hd ▸ List.mem_cons_self)
  · have hm := OptSquareCore.xorWhenFalse_wires c1 ((dstFrom1.drop 2).take (rest1.length + 1)) h1c
    simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢
    rcases hm with rfl | hd
    · left; left; right; exact List.mem_cons_self
    · left; right; exact List.mem_of_mem_drop (List.mem_of_mem_take hd)
  · have hm := triRowsUnheldMake_wires rest1 (dstFrom1.drop 4) pool (by simp [hr1_l, hdst]; omega) h2
    simp only [List.mem_toFinset, List.mem_append, List.mem_cons] at hm ⊢
    rcases hm with (hr | hd) | hp
    · left; left; right; right; exact hr
    · left; right; exact List.mem_of_mem_drop hd
    · right; exact hp

theorem ptriUnheldMake_physical (xs dstFrom1 pool : List Wire)
    (hge : 3 ≤ xs.length) (hdst : dstFrom1.length = 2 * xs.length - 2)
    (hnd : (xs ++ dstFrom1 ++ pool).Nodup) :
    OptSquareCore.GatePhysical (ptriUnheldMake xs dstFrom1 pool) := by
  rcases xs with _ | ⟨c0, _ | ⟨c1, _ | ⟨r2, rs⟩⟩⟩ <;> simp at hge
  set rest0 := c1 :: r2 :: rs
  set rest1 := r2 :: rs
  have hxs_l : (c0 :: rest0).length = rs.length + 3 := rfl
  have hr1_l : rest1.length = rs.length + 1 := rfl
  rw [hxs_l] at hdst
  have hnd0 : (c0 :: (rest0 ++ dstFrom1.take rest0.length)).Nodup := by
    have hsub : (c0 :: (rest0 ++ dstFrom1.take rest0.length)).Sublist ((c0 :: rest0) ++ dstFrom1 ++ pool) := by
      simp only [List.cons_append, List.append_assoc]
      exact List.Sublist.cons₂ _ (List.Sublist.append (List.Sublist.refl _)
        ((List.take_sublist _ _).trans (List.sublist_append_left _ _)))
    exact hsub.nodup hnd
  have hnd_r1_base : ((c1 :: rest1) ++ dstFrom1.drop 2 ++ pool).Nodup :=
    (((List.sublist_cons_self c0 rest0).append (List.drop_sublist 2 dstFrom1)).append
      (List.Sublist.refl pool)).nodup hnd
  obtain ⟨hrow1_eq, hnd_row1, hnd_lo1, hnd_keep1, _⟩ :=
    triRow_nodup_local c1 rest1 (dstFrom1.drop 2) pool (by simp [hr1_l, hdst]; omega) hnd_r1_base
  have htop_eq : ((dstFrom1.drop 2).drop rest1.length).headD 0 = (dstFrom1.drop (2 + rest1.length)).headD 0 := by
    rw [List.drop_drop]
  rw [htop_eq] at hrow1_eq hnd_keep1
  have hnd_add1 : (rest1 ++ (dstFrom1.drop 2).take rest1.length ++ pool.take (rest1.length - 1) ++
      (some c1).toList ++ (some ((dstFrom1.drop (2 + rest1.length)).headD 0)).toList).Nodup := by
    simpa only [Option.toList_some, List.append_assoc] using hnd_keep1
  have hnd2 : (rest1 ++ dstFrom1.drop 4 ++ pool).Nodup :=
    ((((List.sublist_cons_self c1 rest1).trans (List.sublist_cons_self c0 rest0)).append
      (List.drop_sublist 4 dstFrom1)).append (List.Sublist.refl pool)).nodup hnd
  exact OptSquareCore.gatePhysical_append
    (OptSquareCore.gatePhysical_append
      (OptSquareRows.row0InitLoop_physical c0 rest0 _ hnd0)
      (OptSquareCore.gatePhysical_append
        (OptSquareCore.gatePhysical_append (OptSquareCore.xorWhenFalse_physical c1 _ (List.nodup_cons.mp hnd_lo1).1)
          (OptSquareCore.addGidney_physical _ _ _ _ _ hnd_add1))
        (OptSquareCore.xorWhenFalse_physical c1 _ (List.nodup_cons.mp hnd_row1).1)))
    (triRowsUnheldMake_physical rest1 (dstFrom1.drop 4) pool (by simp [hr1_l, hdst]; omega) hnd2)

/-- Full Hoare spec for `ptriUnheldMake` using ONLY `xs.length - 3` reusable carry wires (`64` for `m = 67`!).
    Exact same arithmetic identity as `ptriNoTopFullHeld_spec`, with stronger frame `w ∉ dstFrom1`! -/
theorem ptriUnheldMake_spec (xs dstFrom1 pool : List Wire)
    (hge : 3 ≤ xs.length) (hdst : dstFrom1.length = 2 * xs.length - 2)
    (hpool : xs.length - 3 ≤ pool.length)
    (hnd : (xs ++ dstFrom1 ++ pool).Nodup)
    (s : State) (m : List Bool)
    (hdst0 : OptSquareCore.AllZero dstFrom1 s.basis) (hpool0 : OptSquareCore.AllZero pool s.basis) :
    let out := run (ptriUnheldMake xs dstFrom1 pool) m s
    out.phase = s.phase ∧
    2 * regValue dstFrom1 out.basis + 2 + 2 ^ xs.length * regValue xs s.basis =
      regValue xs s.basis * regValue xs s.basis + regValue xs s.basis +
        2 ^ xs.length * (2 ^ (xs.length - 1) - 1) ∧
    (∀ w, w ∉ dstFrom1 → out.basis w = s.basis w) := by
  rcases xs with _ | ⟨c0, _ | ⟨c1, _ | ⟨r2, rs⟩⟩⟩ <;> simp at hge
  set rest0 := c1 :: r2 :: rs
  set rest1 := r2 :: rs
  set k0 := rest0.length
  set L1 := rest1.length
  have hxs_l : (c0 :: rest0).length = rs.length + 3 := rfl
  have hr0_l : rest0.length = rs.length + 2 := rfl
  have hk0_l : k0 = rs.length + 2 := rfl
  have hL1_l : L1 = rs.length + 1 := rfl
  rw [hxs_l] at hdst hpool
  set row1 := (dstFrom1.drop 2).take (L1 + 1)
  set row1Lo := (dstFrom1.drop 2).take L1
  set row1Top := (dstFrom1.drop (2 + L1)).headD 0
  set cs1 := pool.take (L1 - 1)
  have hnd0 : (c0 :: (rest0 ++ dstFrom1.take k0)).Nodup := by
    have hsub : (c0 :: (rest0 ++ dstFrom1.take k0)).Sublist ((c0 :: rest0) ++ dstFrom1 ++ pool) := by
      simp only [List.cons_append, List.append_assoc]
      exact List.Sublist.cons₂ _ (List.Sublist.append (List.Sublist.refl _)
        ((List.take_sublist _ _).trans (List.sublist_append_left _ _)))
    exact hsub.nodup hnd
  have hnd_r1_base : ((c1 :: rest1) ++ dstFrom1.drop 2 ++ pool).Nodup :=
    (((List.sublist_cons_self c0 rest0).append (List.drop_sublist 2 dstFrom1)).append
      (List.Sublist.refl pool)).nodup hnd
  obtain ⟨hrow1_eq, hnd_row1, hnd_lo1, hnd_keep1, _⟩ :=
    triRow_nodup_local c1 rest1 (dstFrom1.drop 2) pool (by simp [hL1_l, hdst]; omega) hnd_r1_base
  have htop_eq : ((dstFrom1.drop 2).drop L1).headD 0 = row1Top := by
    dsimp only [row1Top]; rw [List.drop_drop]
  rw [htop_eq] at hrow1_eq hnd_keep1
  have hnd_add1 : (rest1 ++ row1Lo ++ cs1 ++ (some c1).toList ++ (some row1Top).toList).Nodup := by
    simpa only [Option.toList_some, List.append_assoc] using hnd_keep1
  have hnd2 : (rest1 ++ dstFrom1.drop 4 ++ pool).Nodup :=
    ((((List.sublist_cons_self c1 rest1).trans (List.sublist_cons_self c0 rest0)).append
      (List.drop_sublist 4 dstFrom1)).append (List.Sublist.refl pool)).nodup hnd
  have hm0 : measurementCount (OptSquareCore.row0InitLoop c0 rest0 (dstFrom1.take k0)) = 0 :=
    OptSquareRows.row0InitLoop_meas c0 rest0 _ (by simp [hk0_l, hr0_l, hdst]; omega)
  rw [ptriUnheldMake, List.append_assoc, run_append, hm0, List.take_zero, List.drop_zero, run_append]
  set s1 := run (OptSquareCore.row0InitLoop c0 rest0 (dstFrom1.take k0)) [] s
  obtain ⟨hp1, hout1, _, hval1⟩ := OptSquareRows.row0InitLoop_spec c0 rest0 (dstFrom1.take k0)
    (by simp [hk0_l, hr0_l, hdst]; omega) hnd0 s [] (fun w hw => hdst0 w (List.mem_of_mem_take hw))
  set row1P := OptSquareCore.xorWhenFalse c1 row1Lo ++
    OptSquareCore.addGidney rest1 row1Lo cs1 (some c1) (some row1Top) ++
    OptSquareCore.xorWhenFalse c1 row1
  set s2 := run row1P (m.take (measurementCount row1P)) s1
  have hmx_lo : measurementCount (OptSquareCore.xorWhenFalse c1 row1Lo) = 0 := by
    have h := OptSquareCore.xorWhenFalse_counts c1 row1Lo; simp [OptSquareCore.progCounts] at h; exact h.2.1
  have hmx_row : measurementCount (OptSquareCore.xorWhenFalse c1 row1) = 0 := by
    have h := OptSquareCore.xorWhenFalse_counts c1 row1; simp [OptSquareCore.progCounts] at h; exact h.2.1
  have hs2_eq : s2 = run (OptSquareCore.xorWhenFalse c1 row1) []
      (run (OptSquareCore.addGidney rest1 row1Lo cs1 (some c1) (some row1Top)) (m.take (measurementCount row1P))
        (run (OptSquareCore.xorWhenFalse c1 row1Lo) [] s1)) := by
    dsimp only [s2, row1P]
    rw [List.append_assoc, run_append, hmx_lo, List.take_zero, List.drop_zero, run_append]
    have hmt : measurementCount (OptSquareCore.addGidney rest1 row1Lo cs1 (some c1) (some row1Top)) =
        measurementCount row1P := by simp only [row1P, measurementCount_append, hmx_lo, hmx_row]; omega
    have hmt' : measurementCount (OptSquareCore.xorWhenFalse c1 row1Lo ++
        (OptSquareCore.addGidney rest1 row1Lo cs1 (some c1) (some row1Top) ++ OptSquareCore.xorWhenFalse c1 row1)) =
        measurementCount row1P := by simp only [row1P, measurementCount_append]; omega
    rw [hmt, hmt', List.take_take, Nat.min_self, ← run_take (OptSquareCore.xorWhenFalse c1 row1), hmx_row, List.take_zero]
  have hlo1_len : row1Lo.length = L1 := by simp [row1Lo, hL1_l, hdst]; omega
  have hrow1_len : row1.length = L1 + 1 := by simp [row1, hL1_l, hdst]; omega
  have hcs1_len : cs1.length = L1 - 1 := by simp only [cs1, List.length_take]; omega
  have hdisj_dst_pool : ∀ w ∈ pool, w ∉ dstFrom1 := fun w hw hm => by
    have hsub : (dstFrom1 ++ pool).Sublist ((c0 :: rest0) ++ dstFrom1 ++ pool) := by
      simp only [List.append_assoc]; exact List.sublist_append_of_sublist_right (List.Sublist.refl _)
    exact (List.nodup_append.mp (hsub.nodup hnd)).2.2 w hm w hw rfl
  have hdisj_x_dst : ∀ w ∈ c0 :: rest0, w ∉ dstFrom1 := fun w hw hm => by
    have hsub : ((c0 :: rest0) ++ dstFrom1).Sublist ((c0 :: rest0) ++ dstFrom1 ++ pool) :=
      List.sublist_append_left _ _
    exact (List.nodup_append.mp (hsub.nodup hnd)).2.2 w hw w hm rfl
  have hs1_pool0 : OptSquareCore.AllZero pool s1.basis := fun w hw =>
    (hout1 w (fun hm => hdisj_dst_pool w hw (List.mem_of_mem_take hm))).trans (hpool0 w hw)
  have htop_not_k0 : row1Top ∉ dstFrom1.take k0 := by
    have htop_in : row1Top ∈ dstFrom1.drop k0 := by
      have hne : dstFrom1.drop (2 + L1) ≠ [] := by
        intro h; have := congrArg List.length h; simp [hL1_l, hdst] at this; omega
      have hsub : (dstFrom1.drop (2 + L1)).Sublist (dstFrom1.drop k0) := by
        have heq : 2 + L1 = k0 + 1 := by omega
        rw [heq, ← List.drop_drop]; exact List.drop_sublist 1 _
      cases h : dstFrom1.drop (2 + L1) with
      | nil => exact absurd h hne
      | cons x xs' => exact hsub.subset (by simp [row1Top, h])
    have hnd_d : (dstFrom1.take k0 ++ dstFrom1.drop k0).Nodup := by
      rw [List.take_append_drop]
      exact ((List.sublist_append_of_sublist_right (List.Sublist.refl _)).trans
        (List.sublist_append_left _ _)).nodup hnd
    exact fun hm => (List.nodup_append.mp hnd_d).2.2 row1Top hm row1Top htop_in rfl
  have hs1_top0 : s1.basis row1Top = false := (hout1 row1Top htop_not_k0).trans (by
    have hne : dstFrom1.drop (2 + L1) ≠ [] := by
      intro h; have := congrArg List.length h; simp [hL1_l, hdst] at this; omega
    cases h : dstFrom1.drop (2 + L1) with
    | nil => exact absurd h hne
    | cons x xs' =>
      have hrt : row1Top = x := by simp [row1Top, h]
      rw [hrt]; exact hdst0 x (List.mem_of_mem_drop (h ▸ List.mem_cons_self)))
  set s1a := run (OptSquareCore.xorWhenFalse c1 row1Lo) [] s1
  obtain ⟨hp1a, _, hout1a⟩ := OptSquareCore.xorWhenFalse_spec c1 row1Lo hnd_lo1 s1 []
  have hval1a := OptSquareCore.xorWhenFalse_regValue c1 row1Lo hnd_lo1 s1 []
  have htop_not_lo1 : row1Top ∉ row1Lo := by
    have hr : (row1Lo ++ [row1Top]).Nodup := hrow1_eq ▸ (List.nodup_cons.mp hnd_row1).2
    exact fun hm => (List.nodup_append.mp hr).2.2 row1Top hm row1Top (List.mem_singleton_self _) rfl
  set s1b := run (OptSquareCore.addGidney rest1 row1Lo cs1 (some c1) (some row1Top))
    (m.take (measurementCount row1P)) s1a
  obtain ⟨hp1b, hval1b, hout1b⟩ := OptSquareCore.addGidney_spec rest1 row1Lo cs1 (some c1) (some row1Top) hnd_add1
    (by intro h; rw [h] at hlo1_len; simp [hL1_l] at hlo1_len) (by omega) (by omega) s1a _
    (fun w hw => (hout1a w (fun hm => hdisj_dst_pool w (List.mem_of_mem_take hw)
      (List.mem_of_mem_drop (List.mem_of_mem_take hm)))).trans (hs1_pool0 w (List.mem_of_mem_take hw)))
    (fun co hce => by injection hce with hce; subst hce; exact (hout1a row1Top htop_not_lo1).trans hs1_top0)
  dsimp only at hval1b
  obtain ⟨hp1c, _, hout1c⟩ := OptSquareCore.xorWhenFalse_spec c1 row1 hnd_row1 s1b []
  have hval1c := OptSquareCore.xorWhenFalse_regValue c1 row1 hnd_row1 s1b []
  have hs2_ph : s2.phase = s.phase := by rw [hs2_eq]; exact hp1c.trans (hp1b.trans (hp1a.trans hp1))
  have hs2_out : ∀ w, w ∉ row1 → s2.basis w = s1.basis w := fun w hw => by
    have hw_sp : w ∉ row1Lo ++ [row1Top] := by rwa [← hrow1_eq]
    rw [hs2_eq, hout1c w hw, hout1b w (by simpa only [Option.toList_some] using hw_sp),
      hout1a w (fun hm => hw_sp (List.mem_append_left _ hm))]
  have hs1_c1 : s1.basis c1 = s.basis c1 :=
    hout1 c1 (fun hm => hdisj_x_dst c1 (by simp [rest0]) (List.mem_of_mem_take hm))
  have hs1_rest1 : regValue rest1 s1.basis = regValue rest1 s.basis :=
    regValue_congr rest1 _ _ (fun w hw => hout1 w (fun hm =>
      hdisj_x_dst w (by simp [rest0, rest1] at hw ⊢; tauto) (List.mem_of_mem_take hm)))
  have hs1a_c1 : s1a.basis c1 = s.basis c1 := (hout1a c1 (List.nodup_cons.mp hnd_lo1).1).trans hs1_c1
  have hs1a_rest1 : regValue rest1 s1a.basis = regValue rest1 s.basis :=
    (regValue_congr rest1 _ _ (fun w hw => hout1a w (fun hm =>
      hdisj_x_dst w (by simp [rest0, rest1] at hw ⊢; tauto)
        (List.mem_of_mem_drop (List.mem_of_mem_take hm))))).trans hs1_rest1
  have hs1b_c1 : s1b.basis c1 = s.basis c1 :=
    (hout1b c1 (fun hm => hdisj_x_dst c1 (by simp [rest0]) (by
      rw [Option.toList_some] at hm
      exact List.mem_of_mem_drop (List.mem_of_mem_take (hrow1_eq.symm ▸ hm))))).trans hs1a_c1
  have hs2_row1_val : regValue row1 s2.basis =
      regValue row1Lo s1.basis +
        (if s.basis c1 then regValue rest1 s.basis + 1 else 2 ^ L1 - regValue rest1 s.basis) := by
    rw [hs2_eq, hval1c, hs1b_c1, hrow1_len]
    have hrv : regValue row1 s1b.basis = regValue row1Lo s1b.basis + 2 ^ L1 * OptSquareCore.b2n (s1b.basis row1Top) := by
      dsimp only [row1, row1Lo]; rw [hrow1_eq, regValue_snoc_local, hlo1_len]
    rw [hlo1_len] at hval1b; rw [← hrv] at hval1b
    rw [hval1b, hval1a, hs1a_rest1, hs1a_c1, hs1_c1, hlo1_len]
    have hltA : regValue rest1 s.basis < 2 ^ L1 := regValue_lt rest1 s.basis
    have hltB : regValue row1Lo s1.basis < 2 ^ L1 := hlo1_len ▸ regValue_lt row1Lo s1.basis
    have hpow : 2 ^ (L1 + 1) = 2 * 2 ^ L1 := by rw [pow_succ, Nat.mul_comm]
    cases hc1 : s.basis c1 <;> simp [OptSquareCore.b2n, hc1] <;> omega
  have hs2_hi0 : OptSquareCore.AllZero ((dstFrom1.drop 4).drop (L1 - 1)) s2.basis := by
    intro w hw; rw [List.drop_drop] at hw
    have hw_not_r1 : w ∉ row1 := by
      have hnd_d : ((dstFrom1.drop 2).take (L1 + 1) ++ (dstFrom1.drop 2).drop (L1 + 1)).Nodup := by
        rw [List.take_append_drop]
        exact ((List.sublist_append_of_sublist_right (List.drop_sublist 2 dstFrom1)).trans
          (List.sublist_append_left _ _)).nodup hnd
      have hw' : w ∈ (dstFrom1.drop 2).drop (L1 + 1) := by
        rw [List.drop_drop]; simpa only [show 2 + (L1 + 1) = 4 + (L1 - 1) by omega] using hw
      exact fun hm => (List.nodup_append.mp hnd_d).2.2 w hm w hw' rfl
    rw [hs2_out w hw_not_r1]
    have hw_not_k0 : w ∉ dstFrom1.take k0 := by
      have hnd_d : (dstFrom1.take k0 ++ dstFrom1.drop k0).Nodup := by
        rw [List.take_append_drop]
        exact ((List.sublist_append_of_sublist_right (List.Sublist.refl _)).trans
          (List.sublist_append_left _ _)).nodup hnd
      have hw' : w ∈ dstFrom1.drop k0 := by
        have hsub : (dstFrom1.drop (4 + (L1 - 1))).Sublist (dstFrom1.drop k0) := by
          have heq : 4 + (L1 - 1) = k0 + 2 := by omega
          rw [heq, ← List.drop_drop]; exact List.drop_sublist 2 _
        exact hsub.subset hw
      exact fun hm => (List.nodup_append.mp hnd_d).2.2 w hm w hw' rfl
    rw [hout1 w hw_not_k0]; exact hdst0 w (List.mem_of_mem_drop hw)
  have hs2_pool0 : OptSquareCore.AllZero pool s2.basis := fun w hw => by
    rw [hs2_out w (fun hm => hdisj_dst_pool w hw (List.mem_of_mem_drop (List.mem_of_mem_take hm)))]
    exact hs1_pool0 w hw
  obtain ⟨hp3, hval3, hout3⟩ := triRowsUnheldMake_spec rest1 (dstFrom1.drop 4) pool
    (by simp [hL1_l, hdst]; omega) (by omega) hnd2 s2 _ hs2_hi0 hs2_pool0
  set out := run (triRowsUnheldMake rest1 (dstFrom1.drop 4) pool) (m.drop (measurementCount row1P)) s2
  have htake4_out : ∀ w ∈ dstFrom1.take 4, out.basis w = s2.basis w := fun w hw =>
    hout3 w (by
      have hnd_d : (dstFrom1.take 4 ++ dstFrom1.drop 4).Nodup := by
        rw [List.take_append_drop]
        exact ((List.sublist_append_of_sublist_right (List.Sublist.refl _)).trans
          (List.sublist_append_left _ _)).nodup hnd
      exact fun hm => (List.nodup_append.mp hnd_d).2.2 w hw w hm rfl)
  have htake2_s2 : ∀ w ∈ dstFrom1.take 2, s2.basis w = s1.basis w := fun w hw =>
    hs2_out w (by
      have hnd_d : (dstFrom1.take 2 ++ dstFrom1.drop 2).Nodup := by
        rw [List.take_append_drop]
        exact ((List.sublist_append_of_sublist_right (List.Sublist.refl _)).trans
          (List.sublist_append_left _ _)).nodup hnd
      exact fun hm => (List.nodup_append.mp hnd_d).2.2 w hw w (List.mem_of_mem_take hm) rfl)
  have htri_s2 : OptSquareRows.triContrib rest1 s2.basis = OptSquareRows.triContrib rest1 s.basis := by
    have hcongr : ∀ (l : List Wire), (∀ w ∈ l, s2.basis w = s.basis w) →
        OptSquareRows.triContrib l s2.basis = OptSquareRows.triContrib l s.basis := by
      intro l; induction l with
      | nil => intro _; rfl
      | cons a as' iht =>
        intro hag; cases as' with
        | nil => rfl
        | cons a' as'' =>
          simp only [OptSquareRows.triContrib]
          rw [hag a List.mem_cons_self,
            regValue_congr (a' :: as'') _ _ (fun w hw => hag w (List.mem_cons_of_mem _ hw)),
            iht (fun w hw => hag w (List.mem_cons_of_mem _ hw))]
    exact hcongr rest1 (fun w hw => by
      have hnd_w : w ∉ dstFrom1 := hdisj_x_dst w (by simp [rest0, rest1] at hw ⊢; tauto)
      rw [hs2_out w (fun hm => hnd_w (List.mem_of_mem_drop (List.mem_of_mem_take hm))),
        hout1 w (fun hm => hnd_w (List.mem_of_mem_take hm))])
  -- Assemble `regValue dstFrom1 out.basis` in terms of `regValue (dstFrom1.take k0) s1.basis` and `triContrib rest1 s.basis`
  have ht2_l : (dstFrom1.take 2).length = 2 := by simp [hdst]; omega
  have ht4_l : (dstFrom1.take 4).length = 4 := by simp [hdst]; omega
  have hdst_sp : regValue dstFrom1 out.basis =
      regValue (dstFrom1.take 2) s1.basis + 4 * regValue ((dstFrom1.drop 2).take 2) s2.basis +
        16 * regValue ((dstFrom1.drop 4).take (L1 - 1)) s2.basis + 16 * OptSquareRows.triContrib rest1 s.basis := by
    have h1 : regValue dstFrom1 out.basis =
        regValue (dstFrom1.take 4) s2.basis + 16 * regValue (dstFrom1.drop 4) out.basis := by
      conv_lhs => rw [← List.take_append_drop 4 dstFrom1]
      rw [regValue_append, ht4_l, regValue_congr (dstFrom1.take 4) _ _ htake4_out]; norm_num
    have h4sp : dstFrom1.take 4 = dstFrom1.take 2 ++ (dstFrom1.drop 2).take 2 := by
      have h := (List.take_append_drop 2 dstFrom1).symm
      conv_lhs => rw [h, List.take_append, ht2_l]
      simp [ht2_l]
    have h2 : regValue (dstFrom1.take 4) s2.basis =
        regValue (dstFrom1.take 2) s1.basis + 4 * regValue ((dstFrom1.drop 2).take 2) s2.basis := by
      rw [h4sp, regValue_append, ht2_l, regValue_congr (dstFrom1.take 2) _ _ htake2_s2]; norm_num
    rw [h1, h2, hval3, htri_s2]; ring
  have hrow1_sp : regValue row1 s2.basis =
      regValue ((dstFrom1.drop 2).take 2) s2.basis + 4 * regValue ((dstFrom1.drop 4).take (L1 - 1)) s2.basis := by
    have h := (List.take_append_drop 2 (dstFrom1.drop 2)).symm
    have heq : row1 = (dstFrom1.drop 2).take 2 ++ (dstFrom1.drop 4).take (L1 - 1) := by
      dsimp only [row1]
      conv_lhs => rw [h, List.take_append]
      have hl : ((dstFrom1.drop 2).take 2).length = 2 := by simp [hdst]; omega
      rw [hl, List.take_of_length_le (by omega), show L1 + 1 - 2 = L1 - 1 by omega, List.drop_drop]
    rw [heq, regValue_append]; have hl : ((dstFrom1.drop 2).take 2).length = 2 := by simp [hdst]; omega
    rw [hl]; norm_num
  have hrow1Lo_sp : regValue row1Lo s1.basis = regValue ((dstFrom1.take k0).drop 2) s1.basis := by
    have h1 : row1Lo.take (L1 - 1) = (dstFrom1.take k0).drop 2 := by
      dsimp only [row1Lo]; rw [List.take_take, Nat.min_eq_left (by omega), List.drop_take, show L1 - 1 = k0 - 2 by omega]
    have h2 : row1Lo = (dstFrom1.take k0).drop 2 ++ [dstFrom1[k0]'(by omega)] := by
      rw [← h1]
      have hsp := (List.take_append_drop (L1 - 1) row1Lo).symm
      have hd : row1Lo.drop (L1 - 1) = [dstFrom1[k0]'(by omega)] := by
        dsimp only [row1Lo]
        rw [List.drop_take, List.drop_drop, show 2 + (L1 - 1) = k0 by omega,
          show L1 - (L1 - 1) = 1 by omega]
        have hde : dstFrom1.drop k0 = dstFrom1[k0]'(by omega) :: dstFrom1.drop (k0 + 1) :=
          List.drop_eq_getElem_cons (by omega)
        rw [hde, List.take_succ_cons, List.take_zero]
      rwa [hd] at hsp
    have hnot : dstFrom1[k0]'(by omega) ∉ dstFrom1.take k0 := by
      have hnd_d : (dstFrom1.take k0 ++ dstFrom1.drop k0).Nodup := by
        rw [List.take_append_drop]
        exact ((List.sublist_append_of_sublist_right (List.Sublist.refl _)).trans
          (List.sublist_append_left _ _)).nodup hnd
      have hin : dstFrom1[k0]'(by omega) ∈ dstFrom1.drop k0 := by
        rw [List.drop_eq_getElem_cons (by omega)]; exact List.mem_cons_self
      exact fun hm => (List.nodup_append.mp hnd_d).2.2 _ hm _ hin rfl
    rw [h2, regValue_snoc_local, hout1 _ hnot, hdst0 _ (List.getElem_mem _)]
    simp [OptSquareCore.b2n]
  have hk0_sp : regValue (dstFrom1.take k0) s1.basis =
      regValue (dstFrom1.take 2) s1.basis + 4 * regValue ((dstFrom1.take k0).drop 2) s1.basis := by
    have h : dstFrom1.take k0 = dstFrom1.take 2 ++ (dstFrom1.take k0).drop 2 := by
      conv_lhs => rw [← List.take_append_drop 2 (dstFrom1.take k0)]
      rw [List.take_take, Nat.min_eq_left (by omega)]
    calc regValue (dstFrom1.take k0) s1.basis
        = regValue (dstFrom1.take 2 ++ (dstFrom1.take k0).drop 2) s1.basis :=
            congrArg (fun l => regValue l s1.basis) h
      _ = regValue (dstFrom1.take 2) s1.basis + 4 * regValue ((dstFrom1.take k0).drop 2) s1.basis := by
            rw [regValue_append, ht2_l]; norm_num
  have hdst_val : regValue dstFrom1 out.basis =
      regValue (dstFrom1.take k0) s1.basis +
        4 * (if s.basis c1 then regValue rest1 s.basis + 1 else 2 ^ L1 - regValue rest1 s.basis) +
        16 * OptSquareRows.triContrib rest1 s.basis := by
    rw [hdst_sp, hk0_sp]
    have h := hs2_row1_val; rw [hrow1_sp, hrow1Lo_sp] at h
    omega
  refine ⟨hp3.trans hs2_ph, ?_, fun w hw => ?_⟩
  · have htri_eq := OptSquareRows.two_mul_triContrib rest1 s.basis (by simp [rest1])
    have hx_sp : regValue (c0 :: rest0) s.basis =
        OptSquareCore.b2n (s.basis c0) + 2 * regValue rest0 s.basis := by
      rw [regValue_cons_local]
    have hr0_sp : regValue rest0 s.basis =
        OptSquareCore.b2n (s.basis c1) + 2 * regValue rest1 s.basis := by
      rw [regValue_cons_local]
    have hlt_r1 : regValue rest1 s.basis < 2 ^ L1 := regValue_lt _ _
    have hpow_m : 2 ^ (rs.length + 3) = 4 * 2 ^ L1 := by
      rw [hL1_l, show rs.length + 3 = (rs.length + 1) + 2 by omega, pow_add]; ring
    have hpow_m1 : 2 ^ (rs.length + 3 - 1) = 2 * 2 ^ L1 := by
      rw [hL1_l, show rs.length + 3 - 1 = (rs.length + 1) + 1 by omega, pow_add]; ring
    have hpow_rs : 2 ^ (rs.length + 1) = 2 * 2 ^ rs.length := by
      rw [pow_succ, Nat.mul_comm]
    have hpow_r2 : 2 ^ (rs.length + 2) = 2 * 2 ^ (rs.length + 1) := by
      rw [pow_succ, Nat.mul_comm]
    have hpos_rs : 1 ≤ 2 ^ rs.length := Nat.one_le_pow _ _ (by decide)
    have hlt_r0 : regValue rest0 s.basis < 2 ^ (rs.length + 2) := by
      simpa only [hr0_l] using regValue_lt rest0 s.basis
    rw [hdst_val, hxs_l, hx_sp, hr0_sp, hpow_m, hpow_m1]
    have h1 := hval1; rw [hr0_l] at h1
    rw [hL1_l] at hlt_r1 ⊢
    have htri_eq' : 2 * OptSquareRows.triContrib rest1 s.basis + 2 ^ (rs.length + 1) * regValue rest1 s.basis =
        regValue rest1 s.basis * regValue rest1 s.basis + regValue rest1 s.basis +
          2 ^ (rs.length + 1) * (2 ^ rs.length - 1) := by
      simpa only [rest1, List.length_cons, Nat.add_sub_cancel] using htri_eq
    have h1' : regValue (dstFrom1.take k0) s1.basis =
        if s.basis c0 = true then regValue rest0 s.basis else 2 ^ (rs.length + 2) - 1 - regValue rest0 s.basis := by
      simpa only [s1, hr0_l] using h1
    rw [hr0_sp] at h1'
    have hpow_r2_1 : 1 ≤ 2 * 2 ^ (rs.length + 1) := by omega
    have hpow_r2_ge1 : 1 ≤ 2 ^ (rs.length + 2) := Nat.one_le_pow _ _ (by decide)
    have hsub_r0 : OptSquareCore.b2n (s.basis c1) + 2 * regValue rest1 s.basis ≤ 2 ^ (rs.length + 2) - 1 := by
      rw [hr0_sp] at hlt_r0; omega
    cases hc0 : s.basis c0 <;> cases hc1 : s.basis c1 <;>
      simp [OptSquareCore.b2n, hc0, hc1] at h1' htri_eq' hsub_r0 ⊢ <;>
      (clear * - h1' htri_eq' hpow_rs hpow_r2 hpos_rs hpow_r2_1 hpow_r2_ge1 hlt_r1 hsub_r0;
       zify [hpos_rs, hpow_r2_1, hpow_r2_ge1, hlt_r1.le, hsub_r0] at h1' htri_eq' hpow_rs hpow_r2 hsub_r0 ⊢;
       nlinarith)
  · rw [hout3 w (fun hm => hw (List.mem_of_mem_drop hm)),
      hs2_out w (fun hm => hw (List.mem_of_mem_drop (List.mem_of_mem_take hm))),
      hout1 w (fun hm => hw (List.mem_of_mem_take hm))]

/-- Low-pool Hoare spec for `OptSquareK2.ptriUnheldClear` (`xs.length - 3 ≤ pool.length`, no `triCarryNeed`!). -/
theorem ptriUnheldClear_spec_lowpool (xs dstFrom1 pool : List Wire)
    (hge : 3 ≤ xs.length) (hdst : dstFrom1.length = 2 * xs.length - 2)
    (hpool : xs.length - 3 ≤ pool.length)
    (hnd : (xs ++ dstFrom1 ++ pool).Nodup)
    (s : State) (m : List Bool)
    (hval : 2 * regValue dstFrom1 s.basis + 2 + 2 ^ xs.length * regValue xs s.basis =
      regValue xs s.basis * regValue xs s.basis + regValue xs s.basis +
        2 ^ xs.length * (2 ^ (xs.length - 1) - 1))
    (hpool0 : OptSquareCore.AllZero pool s.basis) :
    let out := run (OptSquareK2.ptriUnheldClear xs dstFrom1 pool) m s
    out.phase = s.phase ∧
    OptSquareCore.AllZero dstFrom1 out.basis ∧
    (∀ w, w ∉ dstFrom1 → out.basis w = s.basis w) := by
  intro out
  have hdisj_dst_pool' : ∀ w ∈ pool, w ∉ dstFrom1 := fun w hw hm => by
    have hsub : (dstFrom1 ++ pool).Sublist (xs ++ dstFrom1 ++ pool) := by
      simp only [List.append_assoc]; exact List.sublist_append_right _ _
    exact (List.nodup_append.mp (hsub.nodup hnd)).2.2 w hm w hw rfl
  have hdisj_x_dst' : ∀ w ∈ xs, w ∉ dstFrom1 := fun w hw hm => by
    have hsub : (xs ++ dstFrom1).Sublist (xs ++ dstFrom1 ++ pool) := List.sublist_append_left _ _
    exact (List.nodup_append.mp (hsub.nodup hnd)).2.2 w hw w hm rfl
  set s0 : State := ⟨s.phase, fun w => if w ∈ dstFrom1 then false else s.basis w⟩
  have hs0_dst0 : OptSquareCore.AllZero dstFrom1 s0.basis := fun w hw => by simp [s0, hw]
  have hs0_pool0 : OptSquareCore.AllZero pool s0.basis := fun w hw => by
    simp [s0, hdisj_dst_pool' w hw, hpool0 w hw]
  have hs0_out : ∀ w, w ∉ dstFrom1 → s0.basis w = s.basis w := fun w hw => by simp [s0, hw]
  have hs0_xs : regValue xs s0.basis = regValue xs s.basis :=
    regValue_congr xs _ _ (fun w hw => hs0_out w (hdisj_x_dst' w hw))
  obtain ⟨_, hvalH, houtH⟩ := ptriUnheldMake_spec xs dstFrom1 pool hge hdst hpool hnd s0 [] hs0_dst0 hs0_pool0
  have hdstH : ∀ w ∈ dstFrom1, (run (ptriUnheldMake xs dstFrom1 pool) [] s0).basis w = s.basis w := by
    have hv : regValue dstFrom1 (run (ptriUnheldMake xs dstFrom1 pool) [] s0).basis = regValue dstFrom1 s.basis := by
      rw [hs0_xs] at hvalH; omega
    exact OptSquareK2.regValue_inj dstFrom1 _ _ hv
  suffices hfin : out = s0 by rw [hfin]; exact ⟨rfl, hs0_dst0, hs0_out⟩
  rcases xs with _ | ⟨c0, _ | ⟨c1, _ | ⟨r2, rs⟩⟩⟩ <;> simp at hge
  set rest0 := c1 :: r2 :: rs
  set rest1 := r2 :: rs
  set k0 := rest0.length
  set L1 := rest1.length
  have hxs_l : (c0 :: rest0).length = rs.length + 3 := rfl
  have hr0_l : rest0.length = rs.length + 2 := rfl
  have hk0_l : k0 = rs.length + 2 := rfl
  have hL1_l : L1 = rs.length + 1 := rfl
  rw [hxs_l] at hdst hpool
  set row1 := (dstFrom1.drop 2).take (L1 + 1)
  set row1Lo := (dstFrom1.drop 2).take L1
  set row1Top := (dstFrom1.drop (2 + L1)).headD 0
  set cs1 := pool.take (L1 - 1)
  have hnd0 : (c0 :: (rest0 ++ dstFrom1.take k0)).Nodup := by
    have hsub : (c0 :: (rest0 ++ dstFrom1.take k0)).Sublist ((c0 :: rest0) ++ dstFrom1 ++ pool) := by
      simp only [List.cons_append, List.append_assoc]
      exact List.Sublist.cons₂ _ (List.Sublist.append (List.Sublist.refl _)
        ((List.take_sublist _ _).trans (List.sublist_append_left _ _)))
    exact hsub.nodup hnd
  have hnd_r1_base : ((c1 :: rest1) ++ dstFrom1.drop 2 ++ pool).Nodup :=
    (((List.sublist_cons_self c0 rest0).append (List.drop_sublist 2 dstFrom1)).append
      (List.Sublist.refl pool)).nodup hnd
  obtain ⟨hrow1_eq, hnd_row1, hnd_lo1, hnd_keep1, _⟩ :=
    triRow_nodup_local c1 rest1 (dstFrom1.drop 2) pool (by simp [hL1_l, hdst]; omega) hnd_r1_base
  have htop_eq : ((dstFrom1.drop 2).drop L1).headD 0 = row1Top := by
    dsimp only [row1Top]; rw [List.drop_drop]
  rw [htop_eq] at hrow1_eq hnd_keep1
  have hnd_inv1 : (c0 :: c1 :: (rest1 ++ row1 ++ cs1)).Nodup := by
    have hsub : (c0 :: c1 :: (rest1 ++ row1 ++ cs1)).Sublist ((c0 :: c1 :: rest1) ++ dstFrom1 ++ pool) := by
      simp only [List.cons_append, List.append_assoc]
      exact List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.append (List.Sublist.refl _)
        (((List.take_sublist _ _).trans (List.drop_sublist 2 dstFrom1)).append (List.take_sublist _ _))))
    exact hsub.nodup hnd
  have hnd2 : (rest1 ++ dstFrom1.drop 4 ++ pool).Nodup :=
    ((((List.sublist_cons_self c1 rest1).trans (List.sublist_cons_self c0 rest0)).append
      (List.drop_sublist 4 dstFrom1)).append (List.Sublist.refl pool)).nodup hnd
  have hm0 : measurementCount (OptSquareCore.row0InitLoop c0 rest0 (dstFrom1.take k0)) = 0 :=
    OptSquareRows.row0InitLoop_meas c0 rest0 _ (by simp [hk0_l, hr0_l, hdst]; omega)
  set p0 := OptSquareCore.row0InitLoop c0 rest0 (dstFrom1.take k0)
  set row1P := OptSquareCore.xorWhenFalse c1 row1Lo ++
    OptSquareCore.addGidney rest1 row1Lo cs1 (some c1) (some row1Top) ++
    OptSquareCore.xorWhenFalse c1 row1
  set s1 := run p0 [] s0
  set s2 := run row1P (([] : List Bool).take (measurementCount row1P)) s1
  have hmk_split : run (ptriUnheldMake (c0 :: rest0) dstFrom1 pool) [] s0 =
      run (triRowsUnheldMake rest1 (dstFrom1.drop 4) pool) (([] : List Bool).drop (measurementCount row1P)) s2 := by
    rw [ptriUnheldMake, List.append_assoc, run_append, hm0, List.take_zero, List.drop_zero, run_append]
  obtain ⟨hp_r0, hout1, hbits1, _⟩ := OptSquareRows.row0InitLoop_spec c0 rest0 (dstFrom1.take k0)
    (by simp [hk0_l, hr0_l, hdst]; omega) hnd0 s0 [] (fun w hw => hs0_dst0 w (List.mem_of_mem_take hw))
  have hdisj_dst_pool : ∀ w ∈ pool, w ∉ dstFrom1 := hdisj_dst_pool'
  have hdisj_x_dst : ∀ w ∈ c0 :: rest0, w ∉ dstFrom1 := hdisj_x_dst'
  have hs1_pool0 : OptSquareCore.AllZero pool s1.basis := fun w hw =>
    (hout1 w (fun hm => hdisj_dst_pool w hw (List.mem_of_mem_take hm))).trans (hs0_pool0 w hw)
  have hmx_lo : measurementCount (OptSquareCore.xorWhenFalse c1 row1Lo) = 0 := by
    have h := OptSquareCore.xorWhenFalse_counts c1 row1Lo; simp [OptSquareCore.progCounts] at h; exact h.2.1
  have hmx_row : measurementCount (OptSquareCore.xorWhenFalse c1 row1) = 0 := by
    have h := OptSquareCore.xorWhenFalse_counts c1 row1; simp [OptSquareCore.progCounts] at h; exact h.2.1
  have hnd_add1 : (rest1 ++ row1Lo ++ cs1 ++ (some c1).toList ++ (some row1Top).toList).Nodup := by
    simpa only [Option.toList_some, List.append_assoc] using hnd_keep1
  have hlo1_len : row1Lo.length = L1 := by simp [row1Lo, hL1_l, hdst]; omega
  have hcs1_len : cs1.length = L1 - 1 := by simp only [cs1, List.length_take]; omega
  have htop_not_k0 : row1Top ∉ dstFrom1.take k0 := by
    have htop_in : row1Top ∈ dstFrom1.drop k0 := by
      have hne : dstFrom1.drop (2 + L1) ≠ [] := by
        intro h; have := congrArg List.length h; simp [hL1_l, hdst] at this; omega
      have hsub : (dstFrom1.drop (2 + L1)).Sublist (dstFrom1.drop k0) := by
        have heq : 2 + L1 = k0 + 1 := by omega
        rw [heq, ← List.drop_drop]; exact List.drop_sublist 1 _
      cases h : dstFrom1.drop (2 + L1) with
      | nil => exact absurd h hne
      | cons x xs' => exact hsub.subset (by simp [row1Top, h])
    have hnd_d : (dstFrom1.take k0 ++ dstFrom1.drop k0).Nodup := by
      rw [List.take_append_drop]
      exact ((List.sublist_append_of_sublist_right (List.Sublist.refl _)).trans
        (List.sublist_append_left _ _)).nodup hnd
    exact fun hm => (List.nodup_append.mp hnd_d).2.2 row1Top hm row1Top htop_in rfl
  have hs1_top0 : s1.basis row1Top = false := (hout1 row1Top htop_not_k0).trans (by
    have hne : dstFrom1.drop (2 + L1) ≠ [] := by
      intro h; have := congrArg List.length h; simp [hL1_l, hdst] at this; omega
    cases h : dstFrom1.drop (2 + L1) with
    | nil => exact absurd h hne
    | cons x xs' =>
      have hrt : row1Top = x := by simp [row1Top, h]
      rw [hrt]; exact hs0_dst0 x (List.mem_of_mem_drop (h ▸ List.mem_cons_self)))
  have htop_not_lo1 : row1Top ∉ row1Lo := by
    have hr : (row1Lo ++ [row1Top]).Nodup := hrow1_eq ▸ (List.nodup_cons.mp hnd_row1).2
    exact fun hm => (List.nodup_append.mp hr).2.2 row1Top hm row1Top (List.mem_singleton_self _) rfl
  have hs2_eq : s2 = run (OptSquareCore.xorWhenFalse c1 row1) []
      (run (OptSquareCore.addGidney rest1 row1Lo cs1 (some c1) (some row1Top)) []
        (run (OptSquareCore.xorWhenFalse c1 row1Lo) [] s1)) := by
    dsimp only [s2, row1P]
    rw [List.take_nil, List.append_assoc, run_append, List.take_nil, List.drop_nil,
      run_append, List.take_nil, List.drop_nil]
  have hs2_out : ∀ w, w ∉ row1 → s2.basis w = s1.basis w := fun w hw => by
    rw [hs2_eq]
    obtain ⟨_, _, ho1a⟩ := OptSquareCore.xorWhenFalse_spec c1 row1Lo hnd_lo1 s1 []
    obtain ⟨_, _, ho1b⟩ := OptSquareCore.addGidney_spec rest1 row1Lo cs1 (some c1) (some row1Top) hnd_add1
      (by intro h; rw [h] at hlo1_len; simp [hL1_l] at hlo1_len) (by omega) (by omega) _ []
      (fun u hu => (ho1a u (fun hm => hdisj_dst_pool u (List.mem_of_mem_take hu)
        (List.mem_of_mem_drop (List.mem_of_mem_take hm)))).trans (hs1_pool0 u (List.mem_of_mem_take hu)))
      (fun co hce => by injection hce with hce; subst hce; exact (ho1a row1Top htop_not_lo1).trans hs1_top0)
    obtain ⟨_, _, ho1c⟩ := OptSquareCore.xorWhenFalse_spec c1 row1 hnd_row1 _ []
    have hw_sp : w ∉ row1Lo ++ [row1Top] := by rwa [← hrow1_eq]
    rw [ho1c w hw, ho1b w (by simpa only [Option.toList_some] using hw_sp),
      ho1a w (fun hm => hw_sp (List.mem_append_left _ hm))]
  have hs2_hi0 : OptSquareCore.AllZero ((dstFrom1.drop 4).drop (L1 - 1)) s2.basis := by
    intro w hw; rw [List.drop_drop] at hw
    have hw_not_r1 : w ∉ row1 := by
      have hnd_d : ((dstFrom1.drop 2).take (L1 + 1) ++ (dstFrom1.drop 2).drop (L1 + 1)).Nodup := by
        rw [List.take_append_drop]
        exact ((List.sublist_append_of_sublist_right (List.drop_sublist 2 dstFrom1)).trans
          (List.sublist_append_left _ _)).nodup hnd
      have hw' : w ∈ (dstFrom1.drop 2).drop (L1 + 1) := by
        rw [List.drop_drop]; simpa only [show 2 + (L1 + 1) = 4 + (L1 - 1) by omega] using hw
      exact fun hm => (List.nodup_append.mp hnd_d).2.2 w hm w hw' rfl
    rw [hs2_out w hw_not_r1]
    have hw_not_k0 : w ∉ dstFrom1.take k0 := by
      have hnd_d : (dstFrom1.take k0 ++ dstFrom1.drop k0).Nodup := by
        rw [List.take_append_drop]
        exact ((List.sublist_append_of_sublist_right (List.Sublist.refl _)).trans
          (List.sublist_append_left _ _)).nodup hnd
      have hw' : w ∈ dstFrom1.drop k0 := by
        have hsub : (dstFrom1.drop (4 + (L1 - 1))).Sublist (dstFrom1.drop k0) := by
          have heq : 4 + (L1 - 1) = k0 + 2 := by omega
          rw [heq, ← List.drop_drop]; exact List.drop_sublist 2 _
        exact hsub.subset hw
      exact fun hm => (List.nodup_append.mp hnd_d).2.2 w hm w hw' rfl
    rw [hout1 w hw_not_k0]; exact hs0_dst0 w (List.mem_of_mem_drop hw)
  have hs2_pool0 : OptSquareCore.AllZero pool s2.basis := fun w hw => by
    rw [hs2_out w (fun hm => hdisj_dst_pool w hw (List.mem_of_mem_drop (List.mem_of_mem_take hm)))]
    exact hs1_pool0 w hw
  have hs2_phase : s2.phase = s1.phase := by
    rw [hs2_eq]
    obtain ⟨hpa, _, ho1a⟩ := OptSquareCore.xorWhenFalse_spec c1 row1Lo hnd_lo1 s1 []
    obtain ⟨hpb, _, _⟩ := OptSquareCore.addGidney_spec rest1 row1Lo cs1 (some c1) (some row1Top) hnd_add1
      (by intro h; rw [h] at hlo1_len; simp [hL1_l] at hlo1_len) (by omega) (by omega) _ []
      (fun u hu => (ho1a u (fun hm => hdisj_dst_pool u (List.mem_of_mem_take hu)
        (List.mem_of_mem_drop (List.mem_of_mem_take hm)))).trans (hs1_pool0 u (List.mem_of_mem_take hu)))
      (fun co hce => by injection hce with hce; subst hce; exact (ho1a row1Top htop_not_lo1).trans hs1_top0)
    obtain ⟨hpc, _, _⟩ := OptSquareCore.xorWhenFalse_spec c1 row1 hnd_row1 _ []
    rw [hpc, hpb, hpa]
  obtain ⟨_, hvalK, houtK⟩ := triRowsUnheldMake_spec rest1 (dstFrom1.drop 4) pool
    (by simp [hL1_l, hdst]; omega) (by omega) hnd2 s2 [] hs2_hi0 hs2_pool0
  simp only [List.drop_nil] at hmk_split
  rw [← hmk_split] at hvalK houtK
  have hs2_x : ∀ w ∈ c0 :: rest0, s2.basis w = s.basis w := fun w hw => by
    have hnd_w : w ∉ dstFrom1 := hdisj_x_dst w hw
    rw [hs2_out w (fun hm => hnd_w (List.mem_of_mem_drop (List.mem_of_mem_take hm))),
      hout1 w (fun hm => hnd_w (List.mem_of_mem_take hm)), hs0_out w hnd_w]
  have htri_eq : OptSquareRows.triContrib rest1 s2.basis = OptSquareRows.triContrib rest1 s.basis := by
    have hcongr : ∀ (l : List Wire), (∀ w ∈ l, s2.basis w = s.basis w) →
        OptSquareRows.triContrib l s2.basis = OptSquareRows.triContrib l s.basis := by
      intro l; induction l with
      | nil => intro _; rfl
      | cons a as' iht =>
        intro hag; cases as' with
        | nil => rfl
        | cons a' as'' =>
          simp only [OptSquareRows.triContrib]
          rw [hag a List.mem_cons_self,
            regValue_congr (a' :: as'') _ _ (fun w hw => hag w (List.mem_cons_of_mem _ hw)),
            iht (fun w hw => hag w (List.mem_cons_of_mem _ hw))]
    exact hcongr rest1 (fun w hw => hs2_x w (by simp only [List.mem_cons, rest0, rest1] at hw ⊢; tauto))
  set U := regValue ((dstFrom1.drop 4).take (L1 - 1)) s2.basis with hU_def
  have hval_rows : regValue (dstFrom1.drop 4) s.basis = U + OptSquareRows.triContrib rest1 s.basis := by
    have h1 : regValue (dstFrom1.drop 4) s.basis =
        regValue (dstFrom1.drop 4) (run (ptriUnheldMake (c0 :: rest0) dstFrom1 pool) [] s0).basis :=
      regValue_congr _ _ _ (fun w hw => (hdstH w (List.mem_of_mem_drop hw)).symm)
    rw [h1, hvalK, htri_eq]
  have hU_lt : U < 2 ^ (rest1.length - 1) := by
    have h := regValue_lt ((dstFrom1.drop 4).take (L1 - 1)) s2.basis
    have hl : ((dstFrom1.drop 4).take (L1 - 1)).length = L1 - 1 := by simp [hL1_l, hdst]; omega
    rwa [hl] at h
  have hs4_eq : ∀ ma, run (OptSquareK2.triRowsUnheldClear rest1 (dstFrom1.drop 4) pool) ma s = s2 := by
    intro ma
    obtain ⟨hp4, hlo4, hhi4, hout4⟩ := OptSquareK2.triRowsUnheldClear_spec rest1 (dstFrom1.drop 4) pool
      (by simp [hL1_l, hdst]; omega) (by omega) hnd2 s ma U hU_lt hval_rows hpool0
    refine OptSquareCore.state_ext ?_ (fun w => ?_)
    · rw [hp4, hs2_phase, hp_r0]
    · by_cases hwd : w ∈ dstFrom1
      · by_cases hw4 : w ∈ dstFrom1.drop 4
        · by_cases hwlo : w ∈ (dstFrom1.drop 4).take (L1 - 1)
          · exact OptSquareK2.regValue_inj ((dstFrom1.drop 4).take (L1 - 1)) _ s2.basis (hlo4.trans hU_def) w hwlo
          · have hwhi : w ∈ (dstFrom1.drop 4).drop (L1 - 1) := by
              rw [← List.take_append_drop (L1 - 1) (dstFrom1.drop 4)] at hw4
              exact (List.mem_append.mp hw4).resolve_left hwlo
            rw [hhi4 w hwhi, hs2_hi0 w hwhi]
        · rw [hout4 w hw4, ← hdstH w hwd]; exact houtK w hw4
      · rw [hout4 w (fun hm => hwd (List.mem_of_mem_drop hm))]
        by_cases hwp : w ∈ pool
        · rw [hpool0 w hwp, hs2_pool0 w hwp]
        · rw [hs2_out w (fun hm => hwd (List.mem_of_mem_drop (List.mem_of_mem_take hm))),
            hout1 w (fun hm => hwd (List.mem_of_mem_take hm)), hs0_out w hwd]
  simp only [out]
  rw [OptSquareK2.ptriUnheldClear, run_append, run_append, hs4_eq]
  have hpre1 : OptSquareRows.Row1Pre c0 rest1 row1 s1.basis := by
    have hrow1_len : row1.length = L1 + 1 := by simp [row1, hL1_l, hdst]; omega
    have hrow1_take : row1.take (L1 - 1) = (dstFrom1.take k0).drop 2 := by
      dsimp only [row1]
      rw [List.take_take, Nat.min_eq_left (by omega), List.drop_take, show L1 - 1 = k0 - 2 by omega]
    have hrow1_drop_zero : OptSquareCore.AllZero (row1.drop (L1 - 1)) s1.basis := by
      intro w hw
      have hw_d : w ∈ dstFrom1.drop k0 := by
        dsimp only [row1] at hw
        have hsub : (((dstFrom1.drop 2).take (L1 + 1)).drop (L1 - 1)).Sublist (dstFrom1.drop k0) := by
          rw [List.drop_take, List.drop_drop, show 2 + (L1 - 1) = k0 by omega]
          exact List.take_sublist _ _
        exact hsub.subset hw
      have hnot : w ∉ dstFrom1.take k0 := by
        have hnd_d : (dstFrom1.take k0 ++ dstFrom1.drop k0).Nodup := by
          rw [List.take_append_drop]
          exact ((List.sublist_append_of_sublist_right (List.Sublist.refl _)).trans
            (List.sublist_append_left _ _)).nodup hnd
        exact fun hm => (List.nodup_append.mp hnd_d).2.2 w hm w hw_d rfl
      rw [hout1 w hnot]; exact hs0_dst0 w (List.mem_of_mem_drop hw_d)
    have hbits_tail : OptSquareRows.Row0Bits c0 (rest1.drop 1) (row1.take (L1 - 1)) s0.basis s1.basis := by
      rw [hrow1_take]
      rcases hdk : dstFrom1.take k0 with _ | ⟨d0, _ | ⟨d1, drest⟩⟩
      · have := congrArg List.length hdk; simp [hk0_l, hdst] at this; omega
      · have := congrArg List.length hdk; simp [hk0_l, hdst] at this; omega
      · rw [hdk] at hbits1; dsimp only [s1, p0, rest0, rest1]; rw [hdk]; exact hbits1.2.2
    have hgen : ∀ (rs' r' : List Wire),
        r'.length = rs'.length + 1 → rs' ≠ [] →
        OptSquareRows.Row0Bits c0 (rs'.drop 1) (r'.take (rs'.length - 1)) s0.basis s1.basis →
        OptSquareCore.AllZero (r'.drop (rs'.length - 1)) s1.basis →
        (∀ x ∈ c0 :: rs', s1.basis x = s0.basis x) →
        OptSquareRows.Row1Pre c0 rs' r' s1.basis := by
      intro rs'; induction rs' with
      | nil => intro _ _ h; exact absurd rfl h
      | cons a rs'' ihr =>
        intro r' hl _ hb0 hdz hs1x
        cases rs'' with
        | nil =>
          cases r' with
          | nil => simp at hl
          | cons w ws' =>
            cases ws' with
            | nil => simp at hl
            | cons wt ws'' =>
              cases ws'' with
              | cons _ _ => simp at hl
              | nil =>
                simp only [List.length_singleton, Nat.sub_self, List.drop_zero] at hdz
                exact ⟨hdz w (by simp), hdz wt (by simp)⟩
        | cons r'2 rs''' =>
          cases r' with
          | nil => simp at hl
          | cons w ws' =>
            cases ws' with
            | nil => simp at hl
            | cons w1 ws'' =>
              simp only [List.length_cons, Nat.add_sub_cancel, List.take_succ_cons,
                List.drop_succ_cons, List.drop_zero, OptSquareRows.Row0Bits] at hb0 hdz
              refine ⟨?_, ihr (w1 :: ws'') (by simp at hl ⊢; omega) (List.cons_ne_nil _ _)
                hb0.2 hdz (fun x hx => hs1x x (by simp only [List.mem_cons] at hx ⊢; tauto))⟩
              rw [hb0.1, hs1x r'2 (by simp), hs1x c0 (by simp)]
    exact hgen rest1 row1 hrow1_len (List.cons_ne_nil _ _) hbits_tail hrow1_drop_zero
      (fun x hx => hout1 x (fun hm => hdisj_x_dst x (by simp only [List.mem_cons, rest0, rest1] at hx ⊢; tauto)
        (List.mem_of_mem_take hm)))
  have hdl_eq : row1.dropLast = row1Lo := by
    dsimp only [row1, row1Lo]; rw [hrow1_eq, List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)]; simp; rfl
  have hgl_eq : row1.getLastD 0 = row1Top := by
    dsimp only [row1]; rw [hrow1_eq]
    have : ∀ (l : List Wire) (a : Wire), (l ++ [a]).getLastD 0 = a := by
      intro l a; induction l with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.cons_append, List.getLastD_cons]
        cases xs with
        | nil => rfl
        | cons y ys => exact ih
    exact this row1Lo row1Top
  have hcancel1 : ∀ mb, run (OptSquareCore.sqRow1Inv0T c0 c1 rest1 row1) mb s2 = s1 := fun mb => by
    have h := OptSquareRows.sqRow1Inv0T_cancel c0 c1 rest1 row1 cs1 (by simp [row1, hL1_l, hdst]; omega)
      (List.cons_ne_nil _ _) (by omega) hnd_inv1 s1 ([] : List Bool) mb
      hpre1 (fun w hw => hs1_pool0 w (List.mem_of_mem_take hw))
    rw [hdl_eq, hgl_eq] at h
    exact (by simpa only [s2, row1P, List.append_assoc, List.take_nil] using h)
  rw [hcancel1]
  exact OptSquareRows.row0InitLoop_self_inv c0 rest0 (dstFrom1.take k0) (by simp [hk0_l, hr0_l, hdst]; omega) hnd0 s0 [] _

private def toSqCounts (c : OptSquareCore.Counts) : Counts :=
  ⟨c.toffoli, c.measures, c.slots⟩

theorem ptriUnheldMake_stat {U : List Wire} (xs dstFrom1 pool : List Wire)
    (hctx : CtxOK U (xs ++ dstFrom1 ++ pool))
    (hge : 3 ≤ xs.length) (hdst : dstFrom1.length = 2 * xs.length - 2)
    (hpool : xs.length - 3 ≤ pool.length) :
    ProgStat U (ptriUnheldMake xs dstFrom1 pool) (toSqCounts (ptriUnheldMakeCnt xs.length)) := by
  have hc := ptriUnheldMake_counts xs dstFrom1 pool hge hdst hpool
  have hw := ptriUnheldMake_wires xs dstFrom1 pool hge hdst
  have hp := ptriUnheldMake_physical xs dstFrom1 pool hge hdst hctx.nodup
  have hc' := congrArg (fun c : OptSquareCore.Counts => (c.toffoli, c.measures, c.slots)) hc
  simp only [OptSquareCore.progCounts, Prod.mk.injEq] at hc'
  exact ⟨fun w h => hctx.sub w (List.mem_toFinset.mp (hw h)), hp, hc'.1, hc'.2.1, hc'.2.2⟩

theorem ptriUnheldClear_stat {U : List Wire} (xs dstFrom1 pool : List Wire)
    (hctx : CtxOK U (xs ++ dstFrom1 ++ pool))
    (hge : 3 ≤ xs.length) (hdst : dstFrom1.length = 2 * xs.length - 2)
    (hpool : xs.length - 4 ≤ pool.length) :
    ProgStat U (OptSquareK2.ptriUnheldClear xs dstFrom1 pool) (toSqCounts (OptSquareK2.ptriUnheldClearCnt xs.length)) := by
  have hc := OptSquareK2.ptriUnheldClear_counts xs dstFrom1 pool hge hdst hpool
  have hw := OptSquareK2.ptriUnheldClear_wires xs dstFrom1 pool hge hdst
  have hp := OptSquareK2.ptriUnheldClear_physical xs dstFrom1 pool hge hdst hctx.nodup
  have hc' := congrArg (fun c : OptSquareCore.Counts => (c.toffoli, c.measures, c.slots)) hc
  simp only [OptSquareCore.progCounts, Prod.mk.injEq] at hc'
  exact ⟨fun w h => hctx.sub w (List.mem_toFinset.mp (hw h)), hp, hc'.1, hc'.2.1, hc'.2.2⟩

/-! ## 1. Negated 0-T Row-0 Squarers (`R3` mod `2^133`, `R4` signed `132+1` bits) -/

/-- Exact arithmetic identity for `ptriNoTopFullHeldMake` on `m` bits:
    `d = (x^2 + x)/2 + 2^{m-1}*(2^{m-1} - 1 - x) - 1 < 2^{2m-2}`. -/
theorem ptri_val_eq (m x d : Nat) (hm : 2 ≤ m) (hx : x < 2 ^ m)
    (hspec : 2 * d + 2 + 2 ^ m * x = x * x + x + 2 ^ m * (2 ^ (m - 1) - 1)) :
    d < 2 ^ (2 * m - 2) ∧
    d + 1 + 2 ^ (m - 1) * x = (x * x + x) / 2 + 2 ^ (2 * m - 2) - 2 ^ (m - 1) := by
  have hp : 2 ^ m = 2 * 2 ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have hp2 : 2 ^ (2 * m - 2) = 2 ^ (m - 1) * 2 ^ (m - 1) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hpos : 1 ≤ 2 ^ (m - 1) := Nat.two_pow_pos _
  have hev : 2 ∣ x * x + x := by
    rcases Nat.even_or_odd x with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨2 * k * k + k, by rw [hk]; ring⟩
    · exact ⟨2 * k * k + 3 * k + 1, by rw [hk]; ring⟩
  obtain ⟨q, hq⟩ := hev
  have hdiv : (x * x + x) / 2 = q := by rw [hq, Nat.mul_div_cancel_left _ (by omega)]
  have h1 : d + 1 + 2 ^ (m - 1) * x = q + 2 ^ (m - 1) * (2 ^ (m - 1) - 1) := by
    rw [hp, hq] at hspec
    have hs : 2 * (d + 1 + 2 ^ (m - 1) * x) = 2 * (q + 2 ^ (m - 1) * (2 ^ (m - 1) - 1)) := by
      linarith
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hs
  have h2 : 2 ^ (m - 1) * (2 ^ (m - 1) - 1) = 2 ^ (2 * m - 2) - 2 ^ (m - 1) := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one, hp2]
  have hq_le : q ≤ 2 ^ (m - 1) * x := by
    have hx_le : x + 1 ≤ 2 ^ m := hx
    have hmul : x * (x + 1) ≤ x * 2 ^ m := Nat.mul_le_mul_left x hx_le
    rw [hp] at hmul
    have : x * x + x = x * (x + 1) := by ring
    nlinarith
  have hle_pow : 2 ^ (m - 1) ≤ 2 ^ (m - 1) * 2 ^ (m - 1) := by
    nlinarith
  refine ⟨by rw [hp2] at h2 ⊢; omega, ?_⟩
  have hsub : 2 ^ (m - 1) ≤ 2 ^ (2 * m - 2) := by rw [hp2]; exact hle_pow
  rw [hdiv, Nat.add_sub_assoc hsub, ← h2]; exact h1

/-- Exact negated identity for `R3` (`m = 67`, `dst = 133` bits, no cout needed):
    after `d = ptriNoTopFullHeld(x)` into `dst[0..131]`, `notReg dst`, `addGidney (~x_lo) dst[66..132]`,
    and `CX x[66] dst[132]`, we have `regValue dst = (2^133 - (x^2+x)/2) % 2^133`. -/
theorem neg_r3_arith (x d : Nat) (hx : x < 2 ^ 67)
    (hspec : 2 * d + 2 + 2 ^ 67 * x = x * x + x + 2 ^ 67 * (2 ^ 66 - 1)) :
    let q := (x * x + x) / 2
    let nd := (2 ^ 133 - 1) - d
    let ndLo := nd % 2 ^ 66
    let ndHi := nd / 2 ^ 66
    let xLo := x % 2 ^ 66
    let xHi := x / 2 ^ 66
    let sHi := (ndHi + ((2 ^ 66 - 1) - xLo)) % 2 ^ 67
    let sHi' := if xHi = 1 then (if sHi ≥ 2 ^ 66 then sHi - 2 ^ 66 else sHi + 2 ^ 66) else sHi
    ndLo + 2 ^ 66 * sHi' = (2 ^ 133 - q) % 2 ^ 133 := by
  dsimp only
  obtain ⟨hd_lt, hd_eq⟩ := ptri_val_eq 67 x d (by omega) hx hspec
  set q := (x * x + x) / 2
  set nd := (2 ^ 133 - 1) - d
  have h133 : 2 ^ 133 = 2 ^ 66 * 2 ^ 67 := by norm_num
  have h132 : 2 ^ 132 = 2 ^ 66 * 2 ^ 66 := by norm_num
  have hx_sp : x = x % 2 ^ 66 + 2 ^ 66 * (x / 2 ^ 66) := (Nat.mod_add_div x (2 ^ 66)).symm
  have hxHi_lt : x / 2 ^ 66 < 2 := by
    have : 2 ^ 67 = 2 ^ 66 * 2 := by norm_num
    omega
  have hnd_lt : nd < 2 ^ 133 := by omega
  have hnd_eq : nd + 2 ^ 66 * ((2 ^ 66 - 1) - x % 2 ^ 66) + q =
      2 ^ 133 + 2 ^ 132 * (x / 2 ^ 66) := by
    have : 2 ^ 66 * (x / 2 ^ 66) * 2 ^ 66 = 2 ^ 132 * (x / 2 ^ 66) := by ring
    have : 2 ^ 66 * ((2 ^ 66 - 1) - x % 2 ^ 66) = 2 ^ 132 - 2 ^ 66 - 2 ^ 66 * (x % 2 ^ 66) := by
      have hm := Nat.mod_lt x (show 0 < 2 ^ 66 by norm_num)
      omega
    omega
  have hnd_sp : nd = nd % 2 ^ 66 + 2 ^ 66 * (nd / 2 ^ 66) := (Nat.mod_add_div nd (2 ^ 66)).symm
  have hs_mod : (nd % 2 ^ 66 + 2 ^ 66 * ((nd / 2 ^ 66 + ((2 ^ 66 - 1) - x % 2 ^ 66)) % 2 ^ 67)) =
      (nd + 2 ^ 66 * ((2 ^ 66 - 1) - x % 2 ^ 66)) % 2 ^ 133 := by
    have hlt1 : nd % 2 ^ 66 < 2 ^ 66 := Nat.mod_lt _ (by norm_num)
    have hsum_eq : nd + 2 ^ 66 * ((2 ^ 66 - 1) - x % 2 ^ 66) =
        nd % 2 ^ 66 + 2 ^ 66 * (nd / 2 ^ 66 + ((2 ^ 66 - 1) - x % 2 ^ 66)) := by
      conv_lhs => rw [hnd_sp]
      ring
    rw [hsum_eq, h133]
    set B := nd / 2 ^ 66 + ((2 ^ 66 - 1) - x % 2 ^ 66)
    have hB : B = B % 2 ^ 67 + 2 ^ 67 * (B / 2 ^ 67) := (Nat.mod_add_div B (2 ^ 67)).symm
    have hltB : nd % 2 ^ 66 + 2 ^ 66 * (B % 2 ^ 67) < 2 ^ 66 * 2 ^ 67 := by
      have := Nat.mod_lt B (show 0 < 2 ^ 67 by norm_num)
      nlinarith
    conv_rhs => rw [hB, show nd % 2 ^ 66 + 2 ^ 66 * (B % 2 ^ 67 + 2 ^ 67 * (B / 2 ^ 67)) =
      (nd % 2 ^ 66 + 2 ^ 66 * (B % 2 ^ 67)) + (2 ^ 66 * 2 ^ 67) * (B / 2 ^ 67) by ring,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hltB]
  have hxHi_cases : x / 2 ^ 66 = 0 ∨ x / 2 ^ 66 = 1 := by omega
  have hq_lt : q < 2 ^ 133 := by
    have : x * x + x < 2 ^ 134 := by nlinarith
    omega
  have hndLo_lt : nd % 2 ^ 66 < 2 ^ 66 := Nat.mod_lt _ (by norm_num)
  set sHi := (nd / 2 ^ 66 + ((2 ^ 66 - 1) - x % 2 ^ 66)) % 2 ^ 67
  have hsHi_lt : sHi < 2 ^ 67 := Nat.mod_lt _ (by norm_num)
  rcases hxHi_cases with h0 | h1
  · simp only [h0, show ¬(0 = 1) by omega, ↓reduceIte]
    rw [hs_mod]
    rw [h0] at hnd_eq; simp only [Nat.mul_zero, Nat.add_zero] at hnd_eq
    omega
  · simp only [h1, ↓reduceIte]
    have hmod_val : nd % 2 ^ 66 + 2 ^ 66 * sHi = (2 ^ 133 + 2 ^ 132 - q) % 2 ^ 133 := by
      rw [hs_mod]; rw [h1] at hnd_eq; simp only [Nat.mul_one] at hnd_eq; omega
    by_cases hq0 : q = 0
    · omega
    · by_cases hge : sHi ≥ 2 ^ 66
      · simp only [hge, ↓reduceIte]
        have h132_val : 2 ^ 132 = 2 ^ 66 * 2 ^ 66 := by norm_num
        have hge_val : 2 ^ 132 ≤ nd % 2 ^ 66 + 2 ^ 66 * sHi := by
          rw [h132_val]; exact le_trans (Nat.mul_le_mul_left _ hge) (Nat.le_add_left _ _)
        rw [hmod_val] at hge_val
        have hq_gt : 2 ^ 132 < q := by
          by_contra hle
          have h2 : 2 ^ 133 = 2 * 2 ^ 132 := by norm_num
          have hmod_eq : (2 ^ 133 + 2 ^ 132 - q) % 2 ^ 133 = 2 ^ 132 - q := by
            rw [show 2 ^ 133 + 2 ^ 132 - q = (2 ^ 132 - q) + 2 ^ 133 by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
          rw [hmod_eq] at hge_val
          omega
        have hsub : nd % 2 ^ 66 + 2 ^ 66 * (sHi - 2 ^ 66) = (nd % 2 ^ 66 + 2 ^ 66 * sHi) - 2 ^ 132 := by
          rw [Nat.mul_sub_left_distrib, ← h132_val]; omega
        rw [hsub, hmod_val,
          Nat.mod_eq_of_lt (by omega : 2 ^ 133 + 2 ^ 132 - q < 2 ^ 133),
          Nat.mod_eq_of_lt (by omega : 2 ^ 133 - q < 2 ^ 133)]
        omega
      · simp only [hge, ↓reduceIte]
        have h132_val : 2 ^ 132 = 2 ^ 66 * 2 ^ 66 := by norm_num
        have hs_lt : nd % 2 ^ 66 + 2 ^ 66 * sHi < 2 ^ 132 := by nlinarith
        omega

/-- Exact negated identity for `R4` (`m = 67`, `dst = 132` bits, sign bit `s4 = 1 ⊕ xHi ⊕ cout`):
    `val4 - s4 * 2^132 = -((x^2 + x) / 2)` identically over `ℤ`, for all `x` with `(x^2 + x)/2 < 2^132`! -/
theorem neg_r4_arith (x d : Nat) (hx : x < 2 ^ 67)
    (hq_lt : (x * x + x) / 2 < 2 ^ 132)
    (hspec : 2 * d + 2 + 2 ^ 67 * x = x * x + x + 2 ^ 67 * (2 ^ 66 - 1)) :
    let q := (x * x + x) / 2
    let nd := (2 ^ 132 - 1) - d
    let ndLo := nd % 2 ^ 66
    let ndHi := nd / 2 ^ 66
    let xLo := x % 2 ^ 66
    let xHi := x / 2 ^ 66
    let tot := ndHi + ((2 ^ 66 - 1) - xLo)
    let sumHi := tot % 2 ^ 66
    let cout := tot / 2 ^ 66
    let val4 : Nat := ndLo + 2 ^ 66 * sumHi
    let s4 : Nat := (1 + xHi + cout) % 2
    (val4 : Int) - (s4 : Int) * (2 ^ 132 : Int) = -(q : Int) := by
  dsimp only
  obtain ⟨hd_lt, hd_eq⟩ := ptri_val_eq 67 x d (by omega) hx hspec
  set q := (x * x + x) / 2
  set nd := (2 ^ 132 - 1) - d
  have h132 : 2 ^ 132 = 2 ^ 66 * 2 ^ 66 := by norm_num
  have hx_sp : x = x % 2 ^ 66 + 2 ^ 66 * (x / 2 ^ 66) := (Nat.mod_add_div x (2 ^ 66)).symm
  have hxHi_lt : x / 2 ^ 66 < 2 := by
    have : 2 ^ 67 = 2 ^ 66 * 2 := by norm_num
    omega
  have hnd_eq : nd + 2 ^ 66 * ((2 ^ 66 - 1) - x % 2 ^ 66) + q = 2 ^ 132 * (1 + x / 2 ^ 66) := by
    have hm := Nat.mod_lt x (show 0 < 2 ^ 66 by norm_num)
    have h1 : 2 ^ 66 * ((2 ^ 66 - 1) - x % 2 ^ 66) = 2 ^ 132 - 2 ^ 66 - 2 ^ 66 * (x % 2 ^ 66) := by omega
    have h2 : 2 ^ 66 * (x / 2 ^ 66) * 2 ^ 66 = 2 ^ 132 * (x / 2 ^ 66) := by ring
    omega
  have hnd_sp : nd = nd % 2 ^ 66 + 2 ^ 66 * (nd / 2 ^ 66) := (Nat.mod_add_div nd (2 ^ 66)).symm
  set tot := nd / 2 ^ 66 + ((2 ^ 66 - 1) - x % 2 ^ 66)
  have htot_sp : tot = tot % 2 ^ 66 + 2 ^ 66 * (tot / 2 ^ 66) := (Nat.mod_add_div tot (2 ^ 66)).symm
  have hval_eq : nd % 2 ^ 66 + 2 ^ 66 * (tot % 2 ^ 66) + 2 ^ 132 * (tot / 2 ^ 66) + q =
      2 ^ 132 * (1 + x / 2 ^ 66) := by
    have : nd % 2 ^ 66 + 2 ^ 66 * tot = nd + 2 ^ 66 * ((2 ^ 66 - 1) - x % 2 ^ 66) := by
      conv_rhs => rw [hnd_sp]
      dsimp only [tot]; ring
    have : 2 ^ 66 * tot = 2 ^ 66 * (tot % 2 ^ 66) + 2 ^ 132 * (tot / 2 ^ 66) := by
      conv_lhs => rw [htot_sp]
      rw [h132]; ring
    omega
  have hval_lt : nd % 2 ^ 66 + 2 ^ 66 * (tot % 2 ^ 66) < 2 ^ 132 := by
    have := Nat.mod_lt nd (show 0 < 2 ^ 66 by norm_num)
    have := Nat.mod_lt tot (show 0 < 2 ^ 66 by norm_num)
    nlinarith
  have hcout_lt : tot / 2 ^ 66 < 2 := by
    have : nd / 2 ^ 66 < 2 ^ 66 := (Nat.div_lt_iff_lt_mul (by norm_num)).mpr (by omega)
    omega
  have hxHi_cases : x / 2 ^ 66 = 0 ∨ x / 2 ^ 66 = 1 := by omega
  have hcout_cases : tot / 2 ^ 66 = 0 ∨ tot / 2 ^ 66 = 1 := by omega
  rcases hxHi_cases with hxh | hxh <;> rcases hcout_cases with hc | hc <;>
    simp only [hxh, hc] at hval_eq ⊢ <;> omega

/-- `R3` negated 0-T row-0 squarer (`m = 67`, `dst` of `133` bits, `pool ≥ 65` wires):
    computes `dst = (2^133 - (x^2 + x)/2) % 2^133` with `0` extra ancilla and `-65 T, -64 M` vs `rawMakeSquare`! -/
def negR3BodyMake (xs dst : List Wire) (pool : Pool) : Program :=
  let xLo := xs.take 66
  let xHi := (xs.drop 66).headD 0
  let cs  := pool.take 66
  ptriUnheldMake xs (dst.take 132) pool ++
    OptSquareCore.notReg dst ++
    OptSquareCore.notReg xLo ++
    OptSquareCore.addGidney xLo (dst.drop 66) cs none none ++
    OptSquareCore.notReg xLo ++
    [.CX xHi ((dst.drop 132).headD 0)]

/-- Exact inverse of `negR3BodyMake` using `OptSquareK2.ptriUnheldClear` (0 extra T vs `JointCarry.selected`!). -/
def negR3BodyClear (xs dst : List Wire) (pool : Pool) : Program :=
  let xLo := xs.take 66
  let xHi := (xs.drop 66).headD 0
  let cs  := pool.take 66
  [.CX xHi ((dst.drop 132).headD 0)] ++
    OptSquareCore.notReg xLo ++
    OptSquareCore.subGidney xLo (dst.drop 66) cs none none ++
    OptSquareCore.notReg xLo ++
    OptSquareCore.notReg dst ++
    OptSquareK2.ptriUnheldClear xs (dst.take 132) pool

/-- `R4` negated 0-T row-0 squarer (`m = 67`, `dst` of `132` bits, sign bit `s4`, `pool ≥ 65` wires):
    computes `val4 - s4 * 2^132 = -((x^2 + x) / 2)`! -/
def negR4BodyMake (xs dst : List Wire) (s4 : Wire) (pool : Pool) : Program :=
  let xLo := xs.take 66
  let xHi := (xs.drop 66).headD 0
  let cs  := pool.take 65
  ptriUnheldMake xs dst pool ++
    OptSquareCore.notReg dst ++
    OptSquareCore.notReg xLo ++
    OptSquareCore.addGidney xLo (dst.drop 66) cs none (some s4) ++
    OptSquareCore.notReg xLo ++
    [.X s4, .CX xHi s4]

/-- Exact inverse of `negR4BodyMake` using `subGidneyCout0T` (`65 T`, `0 T` cout clear!) and `OptSquareK2.ptriUnheldClear`. -/
def negR4BodyClear (xs dst : List Wire) (s4 : Wire) (pool : Pool) : Program :=
  let xLo := xs.take 66
  let xHi := (xs.drop 66).headD 0
  let cs  := pool.take 65
  [.CX xHi s4, .X s4] ++
    OptSquareCore.notReg xLo ++
    subGidneyCout0T xLo (dst.drop 66) cs none s4 ++
    OptSquareCore.notReg xLo ++
    OptSquareCore.notReg dst ++
    OptSquareK2.ptriUnheldClear xs dst pool

def negR3BodyMakeCnt : Counts :=
  (((((toSqCounts (ptriUnheldMakeCnt 67)).add ⟨0, 0, 133⟩).add ⟨0, 0, 66⟩).add
    (toSqCounts (OptSquareCore.addGidneyCnt 66 67 false false))).add ⟨0, 0, 66⟩).add ⟨0, 0, 1⟩

def negR3BodyClearCnt : Counts :=
  ((((⟨0, 0, 1⟩ : Counts).add ⟨0, 0, 66⟩).add
    (subGidneyCnt 66 67 false false)).add ⟨0, 0, 66⟩).add ⟨0, 0, 133⟩ |>.add
    (toSqCounts (OptSquareK2.ptriUnheldClearCnt 67))

def negR4BodyMakeCnt : Counts :=
  (((((toSqCounts (ptriUnheldMakeCnt 67)).add ⟨0, 0, 132⟩).add ⟨0, 0, 66⟩).add
    (toSqCounts (OptSquareCore.addGidneyCnt 66 66 false true))).add ⟨0, 0, 66⟩).add ⟨0, 0, 2⟩

def negR4BodyClearCnt : Counts :=
  ((((⟨0, 0, 2⟩ : Counts).add ⟨0, 0, 66⟩).add
    (subGidneyCout0TCnt 66 66 false)).add ⟨0, 0, 66⟩).add ⟨0, 0, 132⟩ |>.add
    (toSqCounts (OptSquareK2.ptriUnheldClearCnt 67))

private theorem notReg_opt_stat {U : List Wire} (ws : List Wire) (hsub : ∀ w ∈ ws, w ∈ U) :
    ProgStat U (OptSquareCore.notReg ws) ⟨0, 0, ws.length⟩ := by
  have hc := OptSquareCore.notReg_counts ws
  have hc' := congrArg (fun c : OptSquareCore.Counts => (c.toffoli, c.measures, c.slots)) hc
  simp only [OptSquareCore.progCounts, Prod.mk.injEq] at hc'
  refine ⟨fun w hw => hsub w (by rw [OptSquareCore.notReg_wires] at hw; exact List.mem_toFinset.mp hw),
    OptSquareCore.notReg_physical ws, hc'.1, hc'.2.1, hc'.2.2⟩

private theorem addGidney_opt_stat {U : List Wire} (A B cs : List Wire) (cin cout : Option Wire)
    (hctx : CtxOK U (A ++ B ++ cs ++ cin.toList ++ cout.toList))
    (hAB : A.length ≤ B.length) (hcs : B.length - 1 ≤ cs.length) :
    ProgStat U (OptSquareCore.addGidney A B cs cin cout)
      (toSqCounts (OptSquareCore.addGidneyCnt A.length B.length cin.isSome cout.isSome)) := by
  have hc := OptSquareCore.addGidney_counts A B cs cin cout hcs
  have hc' := congrArg (fun c : OptSquareCore.Counts => (c.toffoli, c.measures, c.slots)) hc
  simp only [OptSquareCore.progCounts, Prod.mk.injEq] at hc'
  exact ⟨fun w hw => hctx.sub w (List.mem_toFinset.mp (OptSquareCore.addGidney_wires A B cs cin cout hw)),
    OptSquareCore.addGidney_physical A B cs cin cout hctx.nodup, hc'.1, hc'.2.1, hc'.2.2⟩

private theorem subGidney_opt_stat {U : List Wire} (A B cs : List Wire) (cin cout : Option Wire)
    (hctx : CtxOK U (A ++ B ++ cs ++ cin.toList ++ cout.toList))
    (hAB : A.length ≤ B.length) (hcs : B.length - 1 ≤ cs.length) :
    ProgStat U (OptSquareCore.subGidney A B cs cin cout) (subGidneyCnt A.length B.length cin.isSome cout.isSome) := by
  have hBsub : ∀ w ∈ B, w ∈ U := fun w hw => hctx.sub w (by simp [hw])
  have hadd := addGidney_opt_stat A B cs cin cout hctx hAB hcs
  have heq : toSqCounts (OptSquareCore.addGidneyCnt A.length B.length cin.isSome cout.isSome) =
      addGidneyCnt A.length B.length cin.isSome cout.isSome := by
    have h1 := OptSquareCore.addGidney_counts A B cs cin cout hcs
    have h2 := addGidney_stat A B cs cin cout (by cases cin <;> cases cout <;> simpa [W4_Toom4_Square.optL] using hctx) hcs
    have h1' := congrArg (fun c : OptSquareCore.Counts => (c.toffoli, c.measures, c.slots)) h1
    simp only [OptSquareCore.progCounts, Prod.mk.injEq] at h1'
    have : OptSquareCore.addGidney A B cs cin cout = addGidney A B cs cin cout := by
      clear * -
      induction B generalizing A cs cin with
      | nil => rfl
      | cons b bs ih =>
        cases bs with
        | nil => cases A <;> cases cin <;> cases cout <;> rfl
        | cons b' bs' =>
          cases A <;> cases cs <;> cases cin <;>
            simp [OptSquareCore.addGidney, OptSquareCore.addGidneyStepFwd, OptSquareCore.addGidneyStepBwd, addGidney, ih]
    rw [← this] at h2
    simp only [toSqCounts, ← h1'.1, ← h1'.2.1, ← h1'.2.2, h2.tc, h2.mc, h2.sl]
  exact (((notReg_opt_stat B hBsub).append (hadd.of_eq heq)).append (notReg_opt_stat B hBsub)).of_eq
    (by simp [subGidneyCnt, Counts.add]; omega)

theorem count_headD_at (l : List Wire) (i : Nat) (hi : i < l.length) (w : Wire) :
    ([(l.drop i).headD 0] : List Wire).count w ≤ l.count w := by
  have hne : l.drop i ≠ [] := by intro h; have := congrArg List.length h; simp at this; omega
  cases hd : l.drop i with
  | nil => exact absurd hd hne
  | cons x xs' =>
    have h1 : ([x] : List Wire).count w ≤ (l.drop i).count w := by rw [hd, List.count_cons, List.count_cons, List.count_nil]; omega
    exact le_trans h1 (W4_Toom4_Square.count_drop_le l i w)

theorem headD_drop_mem (l : List Wire) (i : Nat) (hi : i < l.length) :
    (l.drop i).headD 0 ∈ l := by
  have hne : l.drop i ≠ [] := by intro h; have := congrArg List.length h; simp at this; omega
  cases hd : l.drop i with
  | nil => exact absurd hd hne
  | cons x xs' => simp only [List.headD_cons]; exact List.mem_of_mem_drop (hd ▸ List.mem_cons_self)

theorem negR3BodyMake_stat {U : List Wire} (xs dst : List Wire) (pool : Pool)
    (hctx : CtxOK U (xs ++ dst ++ pool))
    (hxs : xs.length = 67) (hdst : dst.length = 133) (hpool : 66 ≤ pool.length) :
    ProgStat U (negR3BodyMake xs dst pool) negR3BodyMakeCnt := by
  unfold negR3BodyMake negR3BodyMakeCnt; dsimp only
  set xLo := xs.take 66; set xHi := (xs.drop 66).headD 0; set cs := pool.take 66
  have hc_tri : CtxOK U (xs ++ dst.take 132 ++ pool) :=
    CtxOK.of_count_le hctx (fun w => by
      have h := W4_Toom4_Square.count_take_le dst 132 w; simp only [List.count_append]; exact Nat.add_le_add_right (Nat.add_le_add_left h _) _)
  have hc_add : CtxOK U (xLo ++ dst.drop 66 ++ cs ++ (none : Option Wire).toList ++ (none : Option Wire).toList) :=
    CtxOK.of_count_le hctx (fun w => by
      have h1 := W4_Toom4_Square.count_take_le xs 66 w
      have h2 := W4_Toom4_Square.count_drop_le dst 66 w
      have h3 := W4_Toom4_Square.count_take_le pool 66 w
      simp only [List.count_append, Option.toList_none, List.count_nil, Nat.add_zero]
      have ha : List.count w xLo + List.count w (dst.drop 66) ≤ List.count w xs + List.count w dst :=
        Nat.add_le_add h1 h2
      have hb : List.count w cs ≤ List.count w pool := (List.take_sublist 66 pool).count_le w
      omega)
  have hxHi_U : xHi ∈ U := hctx.sub xHi (List.mem_append_left _ (List.mem_append_left _ (headD_drop_mem xs 66 (by omega))))
  have hd132_U : (dst.drop 132).headD 0 ∈ U := hctx.sub _ (List.mem_append_left _ (List.mem_append_right _ (headD_drop_mem dst 132 (by omega))))
  have hne : xHi ≠ (dst.drop 132).headD 0 := fun he => by
    have hnd_xd : (xs ++ dst).Nodup :=
      (List.sublist_append_left (xs ++ dst) pool).nodup hctx.nodup
    exact (List.nodup_append.mp hnd_xd).2.2 xHi (headD_drop_mem xs 66 (by omega))
      ((dst.drop 132).headD 0) (headD_drop_mem dst 132 (by omega)) he
  have htri := ptriUnheldMake_stat xs (dst.take 132) pool hc_tri (by omega) (by simp [hdst, hxs]) (by omega)
  have hndst := notReg_opt_stat dst (fun w hw => hctx.sub w (by simp [hw]))
  have hnxlo := notReg_opt_stat xLo (fun w hw => hctx.sub w (by simp [xLo, List.mem_of_mem_take hw]))
  have hadd := addGidney_opt_stat xLo (dst.drop 66) cs none none hc_add (by simp [xLo, hxs, hdst]) (by simp [cs, hdst]; omega)
  have hxLo_l : xLo.length = 66 := by simp [xLo, hxs]
  have hd66_l : (dst.drop 66).length = 67 := by simp [hdst]
  rw [hxs] at htri; rw [hdst] at hndst; rw [hxLo_l] at hnxlo
  rw [hxLo_l, hd66_l, Option.isSome_none] at hadd
  exact (((((htri.append hndst).append hnxlo).append hadd).append hnxlo).append (ProgStat.CX hxHi_U hd132_U hne))

theorem negR3BodyClear_stat {U : List Wire} (xs dst : List Wire) (pool : Pool)
    (hctx : CtxOK U (xs ++ dst ++ pool))
    (hxs : xs.length = 67) (hdst : dst.length = 133) (hpool : 66 ≤ pool.length) :
    ProgStat U (negR3BodyClear xs dst pool) negR3BodyClearCnt := by
  unfold negR3BodyClear negR3BodyClearCnt; dsimp only
  set xLo := xs.take 66; set xHi := (xs.drop 66).headD 0; set cs := pool.take 66
  have hc_tri : CtxOK U (xs ++ dst.take 132 ++ pool) :=
    CtxOK.of_count_le hctx (fun w => by
      have h := W4_Toom4_Square.count_take_le dst 132 w; simp only [List.count_append]; exact Nat.add_le_add_right (Nat.add_le_add_left h _) _)
  have hc_sub : CtxOK U (xLo ++ dst.drop 66 ++ cs ++ (none : Option Wire).toList ++ (none : Option Wire).toList) :=
    CtxOK.of_count_le hctx (fun w => by
      have h1 := W4_Toom4_Square.count_take_le xs 66 w
      have h2 := W4_Toom4_Square.count_drop_le dst 66 w
      have h3 := W4_Toom4_Square.count_take_le pool 66 w
      simp only [List.count_append, Option.toList_none, List.count_nil, Nat.add_zero]
      have ha : List.count w xLo + List.count w (dst.drop 66) ≤ List.count w xs + List.count w dst :=
        Nat.add_le_add h1 h2
      have hb : List.count w cs ≤ List.count w pool := (List.take_sublist 66 pool).count_le w
      omega)
  have hxHi_U : xHi ∈ U := hctx.sub xHi (List.mem_append_left _ (List.mem_append_left _ (headD_drop_mem xs 66 (by omega))))
  have hd132_U : (dst.drop 132).headD 0 ∈ U := hctx.sub _ (List.mem_append_left _ (List.mem_append_right _ (headD_drop_mem dst 132 (by omega))))
  have hne : xHi ≠ (dst.drop 132).headD 0 := fun he => by
    have hnd_xd : (xs ++ dst).Nodup :=
      (List.sublist_append_left (xs ++ dst) pool).nodup hctx.nodup
    exact (List.nodup_append.mp hnd_xd).2.2 xHi (headD_drop_mem xs 66 (by omega))
      ((dst.drop 132).headD 0) (headD_drop_mem dst 132 (by omega)) he
  have hsub := subGidney_opt_stat xLo (dst.drop 66) cs none none hc_sub (by simp [xLo, hxs, hdst]) (by simp [cs, hdst]; omega)
  have hndst := notReg_opt_stat dst (fun w hw => hctx.sub w (by simp [hw]))
  have hnxlo := notReg_opt_stat xLo (fun w hw => hctx.sub w (by simp [xLo, List.mem_of_mem_take hw]))
  have htri := ptriUnheldClear_stat xs (dst.take 132) pool hc_tri (by omega) (by simp [hdst, hxs]) (by omega)
  have hxLo_l : xLo.length = 66 := by simp [xLo, hxs]
  have hd66_l : (dst.drop 66).length = 67 := by simp [hdst]
  rw [hxs] at htri; rw [hdst] at hndst; rw [hxLo_l] at hnxlo
  rw [hxLo_l, hd66_l, Option.isSome_none] at hsub
  exact ((((((ProgStat.CX hxHi_U hd132_U hne).append hnxlo).append hsub).append hnxlo).append hndst).append htri)

theorem negR4BodyMake_stat {U : List Wire} (xs dst : List Wire) (s4 : Wire) (pool : Pool)
    (hctx : CtxOK U (xs ++ dst ++ [s4] ++ pool))
    (hxs : xs.length = 67) (hdst : dst.length = 132) (hpool : 65 ≤ pool.length) :
    ProgStat U (negR4BodyMake xs dst s4 pool) negR4BodyMakeCnt := by
  unfold negR4BodyMake negR4BodyMakeCnt; dsimp only
  set xLo := xs.take 66; set xHi := (xs.drop 66).headD 0; set cs := pool.take 65
  have hc_tri : CtxOK U (xs ++ dst ++ pool) :=
    CtxOK.of_count_le hctx (fun w => by simp only [List.count_append]; omega)
  have hc_add : CtxOK U (xLo ++ dst.drop 66 ++ cs ++ (none : Option Wire).toList ++ (some s4).toList) :=
    CtxOK.of_count_le hctx (fun w => by
      have h1 := W4_Toom4_Square.count_take_le xs 66 w
      have h2 := W4_Toom4_Square.count_drop_le dst 66 w
      have h3 := W4_Toom4_Square.count_take_le pool 65 w
      simp only [List.count_append, Option.toList_none, Option.toList_some, List.count_nil, Nat.add_zero]
      have ha : List.count w xLo + List.count w (dst.drop 66) ≤ List.count w xs + List.count w dst := Nat.add_le_add h1 h2
      have hb : List.count w cs + List.count w [s4] ≤ List.count w pool + List.count w [s4] := Nat.add_le_add_right h3 _
      omega)
  have hs4_U : s4 ∈ U := hctx.sub s4 (by simp)
  have hxHi_U : xHi ∈ U := hctx.sub xHi (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (headD_drop_mem xs 66 (by omega)))))
  have hne : xHi ≠ s4 := fun he => by
    have hnd_xs : (xs ++ dst ++ [s4]).Nodup :=
      (List.sublist_append_left (xs ++ dst ++ [s4]) pool).nodup hctx.nodup
    exact (List.nodup_append.mp hnd_xs).2.2 xHi
      (List.mem_append_left _ (headD_drop_mem xs 66 (by omega)))
      s4 (List.mem_singleton_self s4) he
  have htri := ptriUnheldMake_stat xs dst pool hc_tri (by omega) (by omega) (by omega)
  have hndst := notReg_opt_stat dst (fun w hw => hctx.sub w (by simp [hw]))
  have hnxlo := notReg_opt_stat xLo (fun w hw => hctx.sub w (by simp [xLo, List.mem_of_mem_take hw]))
  have hadd := addGidney_opt_stat xLo (dst.drop 66) cs none (some s4) hc_add (by simp [xLo, hxs, hdst]) (by simp [cs, hdst]; omega)
  have hxLo_l : xLo.length = 66 := by simp [xLo, hxs]
  have hd66_l : (dst.drop 66).length = 66 := by simp [hdst]
  rw [hxs] at htri; rw [hdst] at hndst; rw [hxLo_l] at hnxlo
  rw [hxLo_l, hd66_l, Option.isSome_none, Option.isSome_some] at hadd
  exact (((((htri.append hndst).append hnxlo).append hadd).append hnxlo).append ((ProgStat.X hs4_U).append (ProgStat.CX hxHi_U hs4_U hne)))

theorem negR4BodyClear_stat {U : List Wire} (xs dst : List Wire) (s4 : Wire) (pool : Pool)
    (hctx : CtxOK U (xs ++ dst ++ [s4] ++ pool))
    (hxs : xs.length = 67) (hdst : dst.length = 132) (hpool : 65 ≤ pool.length) :
    ProgStat U (negR4BodyClear xs dst s4 pool) negR4BodyClearCnt := by
  unfold negR4BodyClear negR4BodyClearCnt; dsimp only
  set xLo := xs.take 66; set xHi := (xs.drop 66).headD 0; set cs := pool.take 65
  have hc_tri : CtxOK U (xs ++ dst ++ pool) :=
    CtxOK.of_count_le hctx (fun w => by simp only [List.count_append]; omega)
  have hc_sub : CtxOK U (xLo ++ dst.drop 66 ++ cs ++ (none : Option Wire).toList ++ [s4]) :=
    CtxOK.of_count_le hctx (fun w => by
      have h1 := W4_Toom4_Square.count_take_le xs 66 w
      have h2 := W4_Toom4_Square.count_drop_le dst 66 w
      have h3 := W4_Toom4_Square.count_take_le pool 65 w
      simp only [List.count_append, Option.toList_none, List.count_nil, Nat.add_zero]
      have ha : List.count w xLo + List.count w (dst.drop 66) ≤ List.count w xs + List.count w dst := Nat.add_le_add h1 h2
      have hb : List.count w cs + List.count w [s4] ≤ List.count w pool + List.count w [s4] := Nat.add_le_add_right h3 _
      omega)
  have hs4_U : s4 ∈ U := hctx.sub s4 (by simp)
  have hxHi_U : xHi ∈ U := hctx.sub xHi (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (headD_drop_mem xs 66 (by omega)))))
  have hne : xHi ≠ s4 := fun he => by
    have hnd_xs : (xs ++ dst ++ [s4]).Nodup :=
      (List.sublist_append_left (xs ++ dst ++ [s4]) pool).nodup hctx.nodup
    exact (List.nodup_append.mp hnd_xs).2.2 xHi
      (List.mem_append_left _ (headD_drop_mem xs 66 (by omega)))
      s4 (List.mem_singleton_self s4) he
  have hsub := subGidneyCout0T_stat xLo (dst.drop 66) cs none s4 hc_sub (by simp [cs, hdst]; omega)
  have hndst := notReg_opt_stat dst (fun w hw => hctx.sub w (by simp [hw]))
  have hnxlo := notReg_opt_stat xLo (fun w hw => hctx.sub w (by simp [xLo, List.mem_of_mem_take hw]))
  have htri := ptriUnheldClear_stat xs dst pool hc_tri (by omega) (by omega) (by omega)
  have hxLo_l : xLo.length = 66 := by simp [xLo, hxs]
  have hd66_l : (dst.drop 66).length = 66 := by simp [hdst]
  rw [hxs] at htri; rw [hdst] at hndst; rw [hxLo_l] at hnxlo
  rw [hxLo_l, hd66_l, Option.isSome_none] at hsub
  exact ((((((ProgStat.CX hxHi_U hs4_U hne).append (ProgStat.X hs4_U)).append hnxlo).append hsub).append hnxlo).append hndst).append htri

private theorem regValue_split66 (l : List Wire) (b : BasisState) (hl : 66 ≤ l.length) :
    regValue l b = regValue (l.take 66) b + 2 ^ 66 * regValue (l.drop 66) b := by
  conv_lhs => rw [← List.take_append_drop 66 l]
  rw [regValue_append, show (l.take 66).length = 66 by simp; omega]

private theorem regValue_bit_xHi (xs : List Wire) (b : BasisState) (hxs : xs.length = 67) :
    regValue (xs.drop 66) b = OptSquareCore.b2n (b ((xs.drop 66).headD 0)) := by
  have hd : xs.drop 66 = [(xs.drop 66).headD 0] := by
    have hne : xs.drop 66 ≠ [] := by intro h; have := congrArg List.length h; simp [hxs] at this
    cases he : xs.drop 66 with
    | nil => exact absurd he hne
    | cons x xs' =>
      have hl : xs'.length = 0 := by
        have hlen := congrArg List.length he
        simp only [List.length_drop, List.length_cons, hxs] at hlen; omega
      rw [List.eq_nil_of_length_eq_zero hl]; rfl
  rw [hd, regValue_cons_local, regValue_nil_local]; simp [OptSquareCore.b2n]

theorem negR3BodyMake_spec (xs dst : List Wire) (pool : Pool)
    (hnd : (xs ++ dst ++ pool).Nodup)
    (hxs : xs.length = 67) (hdst : dst.length = 133) (hpool : 66 ≤ pool.length)
    (s : State) (m : List Bool)
    (hdst0 : AllZero dst s.basis) (hpool0 : AllZero pool s.basis) :
    let out := run (negR3BodyMake xs dst pool) m s
    let x := regValue xs s.basis
    out.phase = s.phase ∧
    regValue dst out.basis = (2 ^ 133 - (x * x + x) / 2) % 2 ^ 133 ∧
    (∀ w, w ∉ dst → out.basis w = s.basis w) := by
  dsimp only; unfold negR3BodyMake; dsimp only
  set xLo := xs.take 66; set xHi := (xs.drop 66).headD 0; set cs := pool.take 66
  set d132 := (dst.drop 132).headD 0
  have hdst_sp : dst = dst.take 132 ++ [d132] := by
    have hne : dst.drop 132 ≠ [] := by intro h; have := congrArg List.length h; simp [hdst] at this
    cases he : dst.drop 132 with
    | nil => exact absurd he hne
    | cons x xs' =>
      have hl : xs'.length = 0 := by have := congrArg List.length he; simp only [List.length_drop, List.length_cons, hdst] at this; omega
      have hsp := (List.take_append_drop 132 dst).symm
      rw [he, List.eq_nil_of_length_eq_zero hl] at hsp; simpa [d132, he] using hsp
  have hnd_tri : (xs ++ dst.take 132 ++ pool).Nodup :=
    nodup_of_count_le_local hnd (fun w => by
      have := W4_Toom4_Square.count_take_le dst 132 w; simp only [List.count_append]; omega)
  have hnd_dst : dst.Nodup :=
    nodup_of_count_le_local hnd (fun w => by simp only [List.count_append]; omega)
  have hnd_xLo : xLo.Nodup :=
    nodup_of_count_le_local hnd (fun w => by
      have := W4_Toom4_Square.count_take_le xs 66 w; simp only [xLo, List.count_append]; omega)
  have hnd_add : (xLo ++ dst.drop 66 ++ cs ++ (none : Option Wire).toList ++ (none : Option Wire).toList).Nodup :=
    nodup_of_count_le_local hnd (fun w => by
      have h1 := W4_Toom4_Square.count_take_le xs 66 w
      have h2 := W4_Toom4_Square.count_drop_le dst 66 w
      have h3 := W4_Toom4_Square.count_take_le pool 66 w
      simp only [List.count_append, Option.toList_none, List.count_nil, Nat.add_zero]
      have ha : List.count w xLo + List.count w (dst.drop 66) ≤ List.count w xs + List.count w dst :=
        Nat.add_le_add h1 h2
      have hb : List.count w cs ≤ List.count w pool := (List.take_sublist 66 pool).count_le w
      omega)
  have hdisj_x_dst : ∀ w ∈ xs, w ∉ dst := fun w hw hm => by
    have hcnt := List.nodup_iff_count.mp hnd w
    have h1 := List.count_pos_iff.mpr hw; have h2 := List.count_pos_iff.mpr hm
    simp only [List.count_append] at hcnt; omega
  have hdisj_p_dst : ∀ w ∈ pool, w ∉ dst := fun w hw hm => by
    have hcnt := List.nodup_iff_count.mp hnd w
    have h1 := List.count_pos_iff.mpr hw; have h2 := List.count_pos_iff.mpr hm
    simp only [List.count_append] at hcnt; omega
  have hdisj_p_x : ∀ w ∈ pool, w ∉ xs := fun w hw hm => by
    have hcnt := List.nodup_iff_count.mp hnd w
    have h1 := List.count_pos_iff.mpr hw; have h2 := List.count_pos_iff.mpr hm
    simp only [List.count_append] at hcnt; omega
  have hdisj_xLo_d : ∀ w ∈ xLo, w ∉ dst := fun w hw => hdisj_x_dst w (List.mem_of_mem_take hw)
  obtain ⟨m_pre1, m6, hr⟩ := run_append2 _ [.CX xHi d132] m s; rw [hr]; clear hr
  obtain ⟨m_pre2, m5, hr⟩ := run_append2 _ (OptSquareCore.notReg xLo) m_pre1 s; rw [hr]; clear hr
  obtain ⟨m_pre3, m4, hr⟩ := run_append2 _ (OptSquareCore.addGidney xLo (dst.drop 66) cs none none) m_pre2 s; rw [hr]; clear hr
  obtain ⟨m_pre4, m3, hr⟩ := run_append2 _ (OptSquareCore.notReg xLo) m_pre3 s; rw [hr]; clear hr
  obtain ⟨m1, m2, hr⟩ := run_append2 (ptriUnheldMake xs (dst.take 132) pool) (OptSquareCore.notReg dst) m_pre4 s; rw [hr]; clear hr
  obtain ⟨hp1, h1_eq, h1_fr⟩ := ptriUnheldMake_spec xs (dst.take 132) pool (by omega)
    (by simp [hdst, hxs]) (by omega) hnd_tri s m1 (fun w hw => hdst0 w (List.mem_of_mem_take hw)) hpool0
  set s1 := run (ptriUnheldMake xs (dst.take 132) pool) m1 s
  have hd132_nt : d132 ∉ dst.take 132 := fun hm => by
    have hnd2 : (dst.take 132 ++ [d132]).Nodup := hdst_sp ▸ hnd_dst
    exact (List.nodup_append.mp hnd2).2.2 d132 hm d132 (List.mem_singleton_self _) rfl
  have hs1_dst : regValue dst s1.basis = regValue (dst.take 132) s1.basis := by
    conv_lhs => rw [hdst_sp]
    rw [regValue_snoc_local, h1_fr d132 hd132_nt, hdst0 d132 (headD_drop_mem dst 132 (by omega))]
    simp [OptSquareCore.b2n]
  obtain ⟨hp2, _, h2_fr⟩ := OptSquareCore.notReg_spec dst hnd_dst s1 m2
  set s2 := run (OptSquareCore.notReg dst) m2 s1
  have h2_nd := OptSquareCore.notReg_regValue dst hnd_dst s1 m2
  obtain ⟨hp3, _, h3_fr⟩ := OptSquareCore.notReg_spec xLo hnd_xLo s2 m3
  set s3 := run (OptSquareCore.notReg xLo) m3 s2
  have h3_xLo := OptSquareCore.notReg_regValue xLo hnd_xLo s2 m3
  have hs3_cs0 : OptSquareCore.AllZero cs s3.basis := fun w hw => by
    rw [h3_fr w (fun hm => hdisj_p_x w (List.mem_of_mem_take hw) (List.mem_of_mem_take hm)),
      h2_fr w (hdisj_p_dst w (List.mem_of_mem_take hw)),
      h1_fr w (fun hm => hdisj_p_dst w (List.mem_of_mem_take hw) (List.mem_of_mem_take hm)),
      hpool0 w (List.mem_of_mem_take hw)]
  obtain ⟨hp4, h4_val, h4_fr⟩ := OptSquareCore.addGidney_spec xLo (dst.drop 66) cs none none hnd_add
    (by intro h; have := congrArg List.length h; simp [hdst] at this)
    (by simp [xLo, hxs, hdst]) (by simp [cs, hdst]; omega) s3 m4 hs3_cs0 (fun _ h => nomatch h)
  dsimp only at h4_val
  set s4 := run (OptSquareCore.addGidney xLo (dst.drop 66) cs none none) m4 s3
  obtain ⟨hp5, _, h5_fr⟩ := OptSquareCore.notReg_spec xLo hnd_xLo s4 m5
  set s5 := run (OptSquareCore.notReg xLo) m5 s4
  have hxHi_nd : xHi ∉ dst := hdisj_x_dst xHi (headD_drop_mem xs 66 (by omega))
  have hxHi_nxLo : xHi ∉ xLo := fun hm => by
    have hnd_x : (xLo ++ xs.drop 66).Nodup := by
      rw [List.take_append_drop]
      exact nodup_of_count_le_local hnd (fun w => by simp only [List.count_append]; omega)
    have hin : xHi ∈ xs.drop 66 := by
      have hne : xs.drop 66 ≠ [] := by intro h; have := congrArg List.length h; simp [hxs] at this
      cases he : xs.drop 66 with
      | nil => exact absurd he hne
      | cons x xs' => simp [xHi, he]
    exact (List.nodup_append.mp hnd_x).2.2 xHi hm xHi hin rfl
  have hs5_xHi : s5.basis xHi = s.basis xHi := by
    rw [h5_fr xHi hxHi_nxLo, h4_fr xHi (by simpa only [Option.toList_none, List.append_nil] using (fun hm => hxHi_nd (List.mem_of_mem_drop hm))),
      h3_fr xHi hxHi_nxLo, h2_fr xHi hxHi_nd,
      h1_fr xHi (fun hm => hxHi_nd (List.mem_of_mem_take hm))]
  have hs3_d66 : regValue (dst.drop 66) s3.basis = regValue (dst.drop 66) s2.basis :=
    regValue_congr _ _ _ (fun w hw => h3_fr w (fun hm => hdisj_xLo_d w hm (List.mem_of_mem_drop hw)))
  have hs2_xLo : regValue xLo s2.basis = regValue xLo s.basis :=
    regValue_congr _ _ _ (fun w hw => by
      rw [h2_fr w (hdisj_xLo_d w hw), h1_fr w (fun hm => hdisj_xLo_d w hw (List.mem_of_mem_take hm))])
  have hcx_val : regValue dst (run [.CX xHi d132] m6 s5).basis =
      regValue (dst.take 66) s2.basis + 2 ^ 66 *
        (if s.basis xHi = true then
          (if regValue (dst.drop 66) s4.basis ≥ 2 ^ 66
           then regValue (dst.drop 66) s4.basis - 2 ^ 66
           else regValue (dst.drop 66) s4.basis + 2 ^ 66)
         else regValue (dst.drop 66) s4.basis) := by
    have hnd132_66 : d132 ∉ (dst.drop 66).take 66 := fun hm =>
      hd132_nt (by
        have h1 : dst.take 132 = dst.take 66 ++ (dst.drop 66).take 66 := by
          conv_lhs => rw [← List.take_append_drop 66 dst]
          rw [List.take_append, show (dst.take 66).length = 66 by simp [hdst]]
          simp [show (dst.take 66).length = 66 by simp [hdst]]
        rw [h1]; exact List.mem_append_right _ hm)
    have hnd66_132 : d132 ∉ dst.take 66 := fun hm => hd132_nt (by
      have h1 : dst.take 132 = dst.take 66 ++ (dst.drop 66).take 66 := by
        conv_lhs => rw [← List.take_append_drop 66 dst]
        rw [List.take_append, show (dst.take 66).length = 66 by simp [hdst]]
        simp [show (dst.take 66).length = 66 by simp [hdst]]
      rw [h1]; exact List.mem_append_left _ hm)
    have hd66_sp : dst.drop 66 = (dst.drop 66).take 66 ++ [d132] := by
      have hsp := (List.take_append_drop 66 (dst.drop 66)).symm
      rw [List.drop_drop] at hsp
      cases he : dst.drop 132 with
      | nil => exfalso; have := congrArg List.length he; simp [hdst] at this
      | cons x xs' =>
        have hl : xs'.length = 0 := by have := congrArg List.length he; simp only [List.length_drop, List.length_cons, hdst] at this; omega
        rw [he, List.eq_nil_of_length_eq_zero hl] at hsp; simpa [d132, he] using hsp
    have hs4_eq_split : regValue (dst.drop 66) s4.basis =
        regValue ((dst.drop 66).take 66) s5.basis + 2 ^ 66 * OptSquareCore.b2n (s5.basis d132) := by
      rw [← regValue_congr (dst.drop 66) s5.basis s4.basis (fun w hw =>
        h5_fr w (fun hm => hdisj_xLo_d w hm (List.mem_of_mem_drop hw)))]
      conv_lhs => rw [hd66_sp]
      rw [regValue_snoc_local, show ((dst.drop 66).take 66).length = 66 by simp [hdst]]
    have hrun_eq : (run [.CX xHi d132] m6 s5).basis = writeBit s5.basis d132 (s5.basis d132 ^^ s5.basis xHi) := rfl
    rw [hrun_eq, regValue_split66 dst _ (by omega)]
    have ht_eq : regValue (dst.take 66) (writeBit s5.basis d132 (s5.basis d132 ^^ s5.basis xHi)) =
        regValue (dst.take 66) s2.basis :=
      regValue_congr _ _ _ (fun w hw => by
        rw [show writeBit s5.basis d132 (s5.basis d132 ^^ s5.basis xHi) w = s5.basis w from by
          have hw_ne : w ≠ d132 := fun he => hnd66_132 (he ▸ hw)
          simp [writeBit, hw_ne]]
        have hw_d : w ∈ dst := List.mem_of_mem_take hw
        have hw_nd66 : w ∉ dst.drop 66 := fun hm => by
          have hnd2 : (dst.take 66 ++ dst.drop 66).Nodup := by rw [List.take_append_drop]; exact hnd_dst
          exact (List.nodup_append.mp hnd2).2.2 w hw w hm rfl
        rw [h5_fr w (fun hm => hdisj_xLo_d w hm hw_d),
          h4_fr w (by simpa only [Option.toList_none, List.append_nil] using hw_nd66),
          h3_fr w (fun hm => hdisj_xLo_d w hm hw_d)])
    have hd_eq : regValue (dst.drop 66) (writeBit s5.basis d132 (s5.basis d132 ^^ s5.basis xHi)) =
        regValue ((dst.drop 66).take 66) s5.basis + 2 ^ 66 * OptSquareCore.b2n (s5.basis d132 ^^ s.basis xHi) := by
      conv_lhs => rw [hd66_sp]
      rw [regValue_snoc_local, show ((dst.drop 66).take 66).length = 66 by simp [hdst],
        regValue_congr ((dst.drop 66).take 66) _ s5.basis (fun w hw => by
          have hw_ne : w ≠ d132 := fun he => hnd132_66 (he ▸ hw)
          simp [writeBit, hw_ne]),
        writeBit_self, hs5_xHi]
    rw [ht_eq, hd_eq]
    have hlt66 : regValue ((dst.drop 66).take 66) s5.basis < 2 ^ 66 := by
      have := regValue_lt ((dst.drop 66).take 66) s5.basis
      rwa [show ((dst.drop 66).take 66).length = 66 by simp [hdst]] at this
    congr 2; rw [hs4_eq_split]
    cases hx : s.basis xHi <;> cases hb : s5.basis d132 <;> simp [OptSquareCore.b2n, hx, hb]; omega
  refine ⟨by rw [show (run [.CX xHi d132] m6 s5).phase = s5.phase from rfl, hp5, hp4, hp3, hp2, hp1], ?_, fun w hw => ?_⟩
  · have hnd_val : regValue dst s2.basis = (2 ^ 133 - 1) - regValue (dst.take 132) s1.basis := by
      rw [h2_nd, hdst, hs1_dst]
    have hnd_sp := regValue_split66 dst s2.basis (by omega)
    have hlt66 : regValue (dst.take 66) s2.basis < 2 ^ 66 := by
      have := regValue_lt (dst.take 66) s2.basis; rwa [show (dst.take 66).length = 66 by simp [hdst]] at this
    have hndLo_eq : regValue (dst.take 66) s2.basis = regValue dst s2.basis % 2 ^ 66 := by
      rw [hnd_sp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt66]
    have hndHi_eq : regValue (dst.drop 66) s2.basis = regValue dst s2.basis / 2 ^ 66 := by
      rw [hnd_sp, Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt hlt66, Nat.zero_add]
    have hx_sp := regValue_split66 xs s.basis (by omega)
    have hltx : regValue xLo s.basis < 2 ^ 66 := by
      have := regValue_lt xLo s.basis; rwa [show xLo.length = 66 by simp [xLo, hxs]] at this
    have hxLo_eq : regValue xLo s.basis = regValue xs s.basis % 2 ^ 66 := by
      rw [hx_sp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hltx]
    have hxHi_eq : OptSquareCore.b2n (s.basis xHi) = regValue xs s.basis / 2 ^ 66 := by
      rw [← regValue_bit_xHi xs s.basis hxs, hx_sp, Nat.add_mul_div_left _ _ (by norm_num),
        Nat.div_eq_of_lt hltx, Nat.zero_add]
    have hs4_val : regValue (dst.drop 66) s4.basis =
        (regValue dst s2.basis / 2 ^ 66 + ((2 ^ 66 - 1) - regValue xs s.basis % 2 ^ 66)) % 2 ^ 67 := by
      rw [h4_val, hs3_d66, hndHi_eq, h3_xLo, hs2_xLo, show xLo.length = 66 by simp [xLo, hxs],
        show (dst.drop 66).length = 67 by simp [hdst], hxLo_eq]; simp
    have hmain := neg_r3_arith (regValue xs s.basis) (regValue (dst.take 132) s1.basis)
      (by simpa [hxs] using regValue_lt xs s.basis) (by simpa [hxs] using h1_eq)
    rw [hcx_val, hndLo_eq, hs4_val, hnd_val]
    have hcond : (s.basis xHi = true) ↔ (regValue xs s.basis / 2 ^ 66 = 1) := by
      rw [← hxHi_eq]; cases s.basis xHi <;> simp [OptSquareCore.b2n]
    dsimp only at hmain; simpa only [hcond] using hmain
  · have hw_nd132 : w ∉ dst.take 132 := fun hm => hw (List.mem_of_mem_take hm)
    have hw_nd66 : w ∉ dst.drop 66 := fun hm => hw (List.mem_of_mem_drop hm)
    have hw_d132 : w ≠ d132 := fun he => hw (he ▸ headD_drop_mem dst 132 (by omega))
    have hrun_cx : (run [.CX xHi d132] m6 s5).basis w = s5.basis w := writeBit_of_ne _ _ hw_d132
    rw [hrun_cx]
    by_cases hwx : w ∈ xLo
    · have h5 := OptSquareCore.notReg_spec xLo hnd_xLo s4 m5
      have h3 := OptSquareCore.notReg_spec xLo hnd_xLo s2 m3
      rw [h5.2.1 w hwx, h4_fr w (by simpa only [Option.toList_none, List.append_nil] using hw_nd66),
        h3.2.1 w hwx, Bool.not_not, h2_fr w hw, h1_fr w hw_nd132]
    · rw [h5_fr w hwx, h4_fr w (by simpa only [Option.toList_none, List.append_nil] using hw_nd66),
        h3_fr w hwx, h2_fr w hw, h1_fr w hw_nd132]

theorem negR3BodyClear_spec (xs dst : List Wire) (pool : Pool)
    (hnd : (xs ++ dst ++ pool).Nodup)
    (hxs : xs.length = 67) (hdst : dst.length = 133) (hpool : 66 ≤ pool.length)
    (s : State) (m : List Bool)
    (hval : regValue dst s.basis = (2 ^ 133 - (regValue xs s.basis * regValue xs s.basis + regValue xs s.basis) / 2) % 2 ^ 133)
    (hpool0 : AllZero pool s.basis) :
    let out := run (negR3BodyClear xs dst pool) m s
    out.phase = s.phase ∧ AllZero dst out.basis ∧ (∀ w, w ∉ dst → out.basis w = s.basis w) := by
  dsimp only
  have hdisj_x_dst : ∀ w ∈ xs, w ∉ dst := fun w hw hm => by
    have hcnt := List.nodup_iff_count.mp hnd w
    have h1 := List.count_pos_iff.mpr hw; have h2 := List.count_pos_iff.mpr hm
    simp only [List.count_append] at hcnt; omega
  have hdisj_p_dst : ∀ w ∈ pool, w ∉ dst := fun w hw hm => by
    have hcnt := List.nodup_iff_count.mp hnd w
    have h1 := List.count_pos_iff.mpr hw; have h2 := List.count_pos_iff.mpr hm
    simp only [List.count_append] at hcnt; omega
  have hdisj_p_x : ∀ w ∈ pool, w ∉ xs := fun w hw hm => by
    have hcnt := List.nodup_iff_count.mp hnd w
    have h1 := List.count_pos_iff.mpr hw; have h2 := List.count_pos_iff.mpr hm
    simp only [List.count_append] at hcnt; omega
  set s0 : State := ⟨s.phase, fun w => if w ∈ dst then false else s.basis w⟩
  have hs0_dst0 : AllZero dst s0.basis := fun w hw => by simp [s0, hw]
  have hs0_pool0 : AllZero pool s0.basis := fun w hw => by simp [s0, hdisj_p_dst w hw, hpool0 w hw]
  have hs0_out : ∀ w, w ∉ dst → s0.basis w = s.basis w := fun w hw => by simp [s0, hw]
  have hs0_xs : regValue xs s0.basis = regValue xs s.basis :=
    regValue_congr xs _ _ (fun w hw => hs0_out w (hdisj_x_dst w hw))
  set xLo := xs.take 66; set xHi := (xs.drop 66).headD 0; set cs := pool.take 66
  set d132 := (dst.drop 132).headD 0
  have hnd_dst : dst.Nodup := nodup_of_count_le_local hnd (fun w => by simp only [List.count_append]; omega)
  have hnd_xLo : xLo.Nodup := nodup_of_count_le_local hnd (fun w => by
    have := W4_Toom4_Square.count_take_le xs 66 w; simp only [xLo, List.count_append]; omega)
  have hnd_tri : (xs ++ dst.take 132 ++ pool).Nodup := nodup_of_count_le_local hnd (fun w => by
    have := W4_Toom4_Square.count_take_le dst 132 w; simp only [List.count_append]; omega)
  have hnd_sub : (xLo ++ dst.drop 66 ++ cs ++ (none : Option Wire).toList ++ (none : Option Wire).toList).Nodup :=
    nodup_of_count_le_local hnd (fun w => by
      have h1 := W4_Toom4_Square.count_take_le xs 66 w
      have h2 := W4_Toom4_Square.count_drop_le dst 66 w
      have h3 := W4_Toom4_Square.count_take_le pool 66 w
      simp only [List.count_append, Option.toList_none, List.count_nil, Nat.add_zero]
      have ha : List.count w xLo + List.count w (dst.drop 66) ≤ List.count w xs + List.count w dst :=
        Nat.add_le_add h1 h2
      have hb : List.count w cs ≤ List.count w pool := (List.take_sublist 66 pool).count_le w
      omega)
  obtain ⟨hpM, hM_eq, hM_fr⟩ := ptriUnheldMake_spec xs (dst.take 132) pool (by omega)
    (by simp [hdst, hxs]) (by omega) hnd_tri s0 [] (fun w hw => hs0_dst0 w (List.mem_of_mem_take hw)) hs0_pool0
  set m1 := run (ptriUnheldMake xs (dst.take 132) pool) [] s0
  set m2 := run (OptSquareCore.notReg dst) [] m1
  set m3 := run (OptSquareCore.notReg xLo) [] m2
  set m4 := run (OptSquareCore.addGidney xLo (dst.drop 66) cs none none) [] m3
  set m5 := run (OptSquareCore.notReg xLo) [] m4
  set m6 := run [.CX xHi d132] [] m5
  have hm6_eq_s : m6 = s := by
    obtain ⟨hp_tot, hv_tot, hf_tot⟩ := negR3BodyMake_spec xs dst pool hnd hxs hdst hpool s0 [] hs0_dst0 hs0_pool0
    have hrun_m6 : run (negR3BodyMake xs dst pool) [] s0 = m6 := by
      unfold negR3BodyMake; dsimp only
      simp only [List.append_assoc, run_append, List.take_nil, List.drop_nil, m1, m2, m3, m4, m5, m6, xLo, xHi, cs, d132]
    rw [hrun_m6] at hp_tot hv_tot hf_tot
    refine OptSquareCore.state_ext hp_tot (fun w => ?_)
    by_cases hw : w ∈ dst
    · exact OptSquareK2.regValue_inj dst m6.basis s.basis (by rw [hv_tot, hs0_xs, hval]) w hw
    · rw [hf_tot w hw, hs0_out w hw]
  unfold negR3BodyClear; dsimp only
  obtain ⟨ma_pre1, ma6, hr⟩ := run_append2 _ (OptSquareK2.ptriUnheldClear xs (dst.take 132) pool) m s; rw [hr]; clear hr
  obtain ⟨ma_pre2, ma5, hr⟩ := run_append2 _ (OptSquareCore.notReg dst) ma_pre1 s; rw [hr]; clear hr
  obtain ⟨ma_pre3, ma4, hr⟩ := run_append2 _ (OptSquareCore.notReg xLo) ma_pre2 s; rw [hr]; clear hr
  obtain ⟨ma_pre4, ma3, hr⟩ := run_append2 _ (OptSquareCore.subGidney xLo (dst.drop 66) cs none none) ma_pre3 s; rw [hr]; clear hr
  obtain ⟨ma1, ma2, hr⟩ := run_append2 [.CX xHi d132] (OptSquareCore.notReg xLo) ma_pre4 s; rw [hr]; clear hr
  have hxHi_nd : xHi ∉ dst := hdisj_x_dst xHi (headD_drop_mem xs 66 (by omega))
  have hxHi_ne_d132 : xHi ≠ d132 := fun he => hxHi_nd (he ▸ headD_drop_mem dst 132 (by omega))
  have h1_inv : run [.CX xHi d132] ma1 s = m5 := by
    rw [← hm6_eq_s]
    refine OptSquareCore.state_ext rfl (fun w => ?_)
    change writeBit (writeBit m5.basis d132 (m5.basis d132 ^^ m5.basis xHi)) d132
      (writeBit m5.basis d132 (m5.basis d132 ^^ m5.basis xHi) d132 ^^
       writeBit m5.basis d132 (m5.basis d132 ^^ m5.basis xHi) xHi) w = m5.basis w
    rw [writeBit_of_ne _ _ hxHi_ne_d132, writeBit_self]
    by_cases hwd : w = d132
    · subst hwd; rw [writeBit_self]; cases m5.basis d132 <;> cases m5.basis xHi <;> rfl
    · rw [writeBit_of_ne _ _ hwd, writeBit_of_ne _ _ hwd]
  have h2_inv : run (OptSquareCore.notReg xLo) ma2 m5 = m4 := by
    obtain ⟨hpA, hfA, hoA⟩ := OptSquareCore.notReg_spec xLo hnd_xLo m4 []
    obtain ⟨hpB, hfB, hoB⟩ := OptSquareCore.notReg_spec xLo hnd_xLo m5 ma2
    refine OptSquareCore.state_ext (hpB.trans hpA) (fun w => ?_)
    by_cases hw : w ∈ xLo
    · rw [hfB w hw, hfA w hw, Bool.not_not]
    · rw [hoB w hw, hoA w hw]
  have hm3_cs0 : OptSquareCore.AllZero cs m3.basis := fun w hw => by
    obtain ⟨_, _, h3⟩ := OptSquareCore.notReg_spec xLo hnd_xLo m2 []
    obtain ⟨_, _, h2⟩ := OptSquareCore.notReg_spec dst hnd_dst m1 []
    rw [h3 w (fun hm => hdisj_p_x w (List.mem_of_mem_take hw) (List.mem_of_mem_take hm)),
      h2 w (hdisj_p_dst w (List.mem_of_mem_take hw)),
      hM_fr w (fun hm => hdisj_p_dst w (List.mem_of_mem_take hw) (List.mem_of_mem_take hm)),
      hs0_pool0 w (List.mem_of_mem_take hw)]
  have hs4_cs0 : OptSquareCore.AllZero cs m4.basis := fun w hw => by
    obtain ⟨_, _, h_a⟩ := OptSquareCore.addGidney_spec xLo (dst.drop 66) cs none none hnd_sub
      (by intro h; have := congrArg List.length h; simp [hdst] at this)
      (by simp [xLo, hxs, hdst]) (by simp [cs, hdst]; omega) m3 [] hm3_cs0 (fun _ h => nomatch h)
    rw [h_a w (by simpa only [Option.toList_none, List.append_nil] using (fun hm => hdisj_p_dst w (List.mem_of_mem_take hw) (List.mem_of_mem_drop hm))), hm3_cs0 w hw]
  have h3_inv : run (OptSquareCore.subGidney xLo (dst.drop 66) cs none none) ma3 m4 = m3 := by
    obtain ⟨hpA, hvA, hoA⟩ := OptSquareCore.addGidney_spec xLo (dst.drop 66) cs none none hnd_sub
      (by intro h; have := congrArg List.length h; simp [hdst] at this)
      (by simp [xLo, hxs, hdst]) (by simp [cs, hdst]; omega) m3 [] hm3_cs0 (fun _ h => nomatch h)
    obtain ⟨hpB, hvB, hoB⟩ := OptSquareCore.subGidney_spec xLo (dst.drop 66) cs none none hnd_sub
      (by intro h; have := congrArg List.length h; simp [hdst] at this)
      (by simp [xLo, hxs, hdst]) (by simp [cs, hdst]; omega) m4 ma3 hs4_cs0 (fun _ h => nomatch h)
    dsimp only at hvA hvB
    have hdisj_xLo_d66 : ∀ w ∈ xLo, w ∉ dst.drop 66 := fun w hw hm => hdisj_x_dst w (List.mem_of_mem_take hw) (List.mem_of_mem_drop hm)
    have hA_eq : regValue xLo m4.basis = regValue xLo m3.basis :=
      regValue_congr _ _ _ (fun w hw => hoA w (by simpa only [Option.toList_none, List.append_nil] using hdisj_xLo_d66 w hw))
    have hrv_eq : regValue (dst.drop 66) (run (OptSquareCore.subGidney xLo (dst.drop 66) cs none none) ma3 m4).basis =
        regValue (dst.drop 66) m3.basis := by
      rw [hvB, hvA, hA_eq]
      have hlA := regValue_lt xLo m3.basis; have hlB := regValue_lt (dst.drop 66) m3.basis
      have hxLo_l : xLo.length = 66 := by simp [xLo, hxs]
      have hd66_l : (dst.drop 66).length = 67 := by simp [hdst]
      rw [hxLo_l] at hlA; rw [hd66_l] at hlB hvB hvA ⊢
      simp only [Option.toList_none, List.append_nil, optVal, Nat.add_zero, Nat.sub_zero] at *
      clear * - hlA hlB hvA hvB
      have h2_67 : 2 ^ 67 = 2 * 2 ^ 66 := by norm_num
      have h2_66 : 0 < 2 ^ 66 := by norm_num
      by_cases hsum : regValue (dst.drop 66) m3.basis + regValue xLo m3.basis < 2 ^ 67
      · rw [Nat.mod_eq_of_lt hsum,
            show 2 ^ 67 + 2 ^ 67 + (regValue (dst.drop 66) m3.basis + regValue xLo m3.basis) - regValue xLo m3.basis =
              regValue (dst.drop 66) m3.basis + 2 ^ 67 * 2 by omega,
            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlB]
      · have hwrap : (regValue (dst.drop 66) m3.basis + regValue xLo m3.basis) % 2 ^ 67 =
            regValue (dst.drop 66) m3.basis + regValue xLo m3.basis - 2 ^ 67 := by
          conv_lhs => rw [show regValue (dst.drop 66) m3.basis + regValue xLo m3.basis =
              (regValue (dst.drop 66) m3.basis + regValue xLo m3.basis - 2 ^ 67) + 2 ^ 67 by omega]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hwrap,
            show 2 ^ 67 + 2 ^ 67 + (regValue (dst.drop 66) m3.basis + regValue xLo m3.basis - 2 ^ 67) - regValue xLo m3.basis =
              regValue (dst.drop 66) m3.basis + 2 ^ 67 by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hlB]
    refine OptSquareCore.state_ext (hpB.trans hpA) (fun w => ?_)
    by_cases hw : w ∈ dst.drop 66
    · exact OptSquareK2.regValue_inj (dst.drop 66) _ _ hrv_eq w hw
    · rw [hoB w (by simpa only [Option.toList_none, List.append_nil] using hw),
        hoA w (by simpa only [Option.toList_none, List.append_nil] using hw)]
  have h4_inv : run (OptSquareCore.notReg xLo) ma4 m3 = m2 := by
    obtain ⟨hpA, hfA, hoA⟩ := OptSquareCore.notReg_spec xLo hnd_xLo m2 []
    obtain ⟨hpB, hfB, hoB⟩ := OptSquareCore.notReg_spec xLo hnd_xLo m3 ma4
    refine OptSquareCore.state_ext (hpB.trans hpA) (fun w => ?_)
    by_cases hw : w ∈ xLo
    · rw [hfB w hw, hfA w hw, Bool.not_not]
    · rw [hoB w hw, hoA w hw]
  have h5_inv : run (OptSquareCore.notReg dst) ma5 m2 = m1 := by
    obtain ⟨hpA, hfA, hoA⟩ := OptSquareCore.notReg_spec dst hnd_dst m1 []
    obtain ⟨hpB, hfB, hoB⟩ := OptSquareCore.notReg_spec dst hnd_dst m2 ma5
    refine OptSquareCore.state_ext (hpB.trans hpA) (fun w => ?_)
    by_cases hw : w ∈ dst
    · rw [hfB w hw, hfA w hw, Bool.not_not]
    · rw [hoB w hw, hoA w hw]
  rw [h1_inv, h2_inv, h3_inv, h4_inv, h5_inv]
  have hsp : dst = dst.take 132 ++ [d132] := by
    have hne : dst.drop 132 ≠ [] := by intro h; have := congrArg List.length h; simp [hdst] at this
    cases he : dst.drop 132 with
    | nil => exact absurd he hne
    | cons x xs' =>
      have hl : xs'.length = 0 := by have := congrArg List.length he; simp only [List.length_drop, List.length_cons, hdst] at this; omega
      have h := (List.take_append_drop 132 dst).symm
      rw [he, List.eq_nil_of_length_eq_zero hl] at h; simpa [d132, he] using h
  have hd132_nt : d132 ∉ dst.take 132 := fun hm =>
    (List.nodup_append.mp (hsp ▸ hnd_dst)).2.2 d132 hm d132 (List.mem_singleton_self _) rfl
  have hm1_d132 : m1.basis d132 = false := by
    rw [hM_fr d132 hd132_nt, hs0_dst0 d132 (headD_drop_mem dst 132 (by omega))]
  have hm1_xs : regValue xs m1.basis = regValue xs s.basis :=
    (regValue_congr xs _ _ (fun w hw => hM_fr w (fun hm => hdisj_x_dst w hw (List.mem_of_mem_take hm)))).trans hs0_xs
  have hm1_p0 : OptSquareCore.AllZero pool m1.basis := fun w hw => by
    rw [hM_fr w (fun hm => hdisj_p_dst w hw (List.mem_of_mem_take hm)), hs0_pool0 w hw]
  obtain ⟨hp6, h6_z, h6_fr⟩ := ptriUnheldClear_spec_lowpool xs (dst.take 132) pool (by omega)
    (by simp [hdst, hxs]) (by omega) hnd_tri m1 ma6 (by rw [hm1_xs, ← hs0_xs]; exact hM_eq) hm1_p0
  refine ⟨hp6.trans hpM, fun w hw => ?_, fun w hw => ?_⟩
  · by_cases hwt : w ∈ dst.take 132
    · exact h6_z w hwt
    · have hw_eq : w = d132 := by
        rw [hsp, List.mem_append, List.mem_singleton] at hw; exact hw.resolve_left hwt
      rw [h6_fr w hwt, hw_eq, hm1_d132]
  · rw [h6_fr w (fun hm => hw (List.mem_of_mem_take hm)),
      hM_fr w (fun hm => hw (List.mem_of_mem_take hm)), hs0_out w hw]

theorem negR4BodyMake_spec (xs dst : List Wire) (s4 : Wire) (pool : Pool)
    (hnd : (xs ++ dst ++ [s4] ++ pool).Nodup)
    (hxs : xs.length = 67) (hdst : dst.length = 132) (hpool : 65 ≤ pool.length)
    (s : State) (m : List Bool)
    (hq_lt : (regValue xs s.basis * regValue xs s.basis + regValue xs s.basis) / 2 < 2 ^ 132)
    (hdst0 : AllZero dst s.basis) (hs4_0 : s.basis s4 = false) (hpool0 : AllZero pool s.basis) :
    let out := run (negR4BodyMake xs dst s4 pool) m s
    let q := (regValue xs s.basis * regValue xs s.basis + regValue xs s.basis) / 2
    out.phase = s.phase ∧
    (regValue dst out.basis : Int) - (OptSquareCore.b2n (out.basis s4) : Int) * (2 ^ 132 : Int) = -(q : Int) ∧
    (∀ w, w ∉ dst ++ [s4] → out.basis w = s.basis w) := by
  dsimp only; unfold negR4BodyMake; dsimp only
  set xLo := xs.take 66; set xHi := (xs.drop 66).headD 0; set cs := pool.take 65
  have hnd_tri : (xs ++ dst ++ pool).Nodup :=
    nodup_of_count_le_local hnd (fun w => by simp only [List.count_append]; omega)
  have hnd_dst : dst.Nodup := nodup_of_count_le_local hnd (fun w => by simp only [List.count_append]; omega)
  have hnd_xLo : xLo.Nodup := nodup_of_count_le_local hnd (fun w => by
    have := W4_Toom4_Square.count_take_le xs 66 w; simp only [xLo, List.count_append]; omega)
  have hnd_add : (xLo ++ dst.drop 66 ++ cs ++ (none : Option Wire).toList ++ (some s4).toList).Nodup :=
    nodup_of_count_le_local hnd (fun w => by
      have h1 := W4_Toom4_Square.count_take_le xs 66 w
      have h2 := W4_Toom4_Square.count_drop_le dst 66 w
      have h3 := W4_Toom4_Square.count_take_le pool 65 w
      simp only [List.count_append, Option.toList_none, Option.toList_some, List.count_nil, Nat.add_zero]
      have ha : List.count w xLo + List.count w (dst.drop 66) ≤ List.count w xs + List.count w dst :=
        Nat.add_le_add (by exact h1) h2
      have hb : List.count w cs + List.count w [s4] ≤ List.count w pool + List.count w [s4] :=
        Nat.add_le_add_right (by exact h3) _
      omega)
  have hdisj_x_ds : ∀ w ∈ xs, w ∉ dst ++ [s4] := fun w hw hm => by
    have hcnt := List.nodup_iff_count.mp hnd w
    have h1 := List.count_pos_iff.mpr hw; have h2 := List.count_pos_iff.mpr hm
    simp only [List.count_append] at hcnt h2; omega
  have hdisj_p_ds : ∀ w ∈ pool, w ∉ dst ++ [s4] := fun w hw hm => by
    have hcnt := List.nodup_iff_count.mp hnd w
    have h1 := List.count_pos_iff.mpr hw; have h2 := List.count_pos_iff.mpr hm
    simp only [List.count_append] at hcnt h2; omega
  have hdisj_p_x : ∀ w ∈ pool, w ∉ xs := fun w hw hm => by
    have hcnt := List.nodup_iff_count.mp hnd w
    have h1 := List.count_pos_iff.mpr hw; have h2 := List.count_pos_iff.mpr hm
    simp only [List.count_append] at hcnt; omega
  have hs4_ndst : s4 ∉ dst := fun hm => by
    have hcnt := List.nodup_iff_count.mp hnd s4
    have h1 := List.count_pos_iff.mpr hm
    simp only [List.count_append, List.count_cons, beq_self_eq_true, ↓reduceIte, List.count_nil] at hcnt; omega
  have hxHi_nds : xHi ∉ dst ++ [s4] := hdisj_x_ds xHi (headD_drop_mem xs 66 (by omega))
  have hxHi_ne_s4 : xHi ≠ s4 := fun he => hxHi_nds (by simp [he])
  have hxHi_nxLo : xHi ∉ xLo := fun hm => by
    have hnd_x : (xLo ++ xs.drop 66).Nodup := by
      rw [List.take_append_drop]
      exact nodup_of_count_le_local hnd (fun w => by simp only [List.count_append]; omega)
    have hin : xHi ∈ xs.drop 66 := by
      have hne : xs.drop 66 ≠ [] := by intro h; have := congrArg List.length h; simp [hxs] at this
      cases he : xs.drop 66 with
      | nil => exact absurd he hne
      | cons x xs' => simp [xHi, he]
    exact (List.nodup_append.mp hnd_x).2.2 xHi hm xHi hin rfl
  obtain ⟨m_pre1, m6, hr⟩ := run_append2 _ [.X s4, .CX xHi s4] m s; rw [hr]; clear hr
  obtain ⟨m_pre2, m5, hr⟩ := run_append2 _ (OptSquareCore.notReg xLo) m_pre1 s; rw [hr]; clear hr
  obtain ⟨m_pre3, m4, hr⟩ := run_append2 _ (OptSquareCore.addGidney xLo (dst.drop 66) cs none (some s4)) m_pre2 s; rw [hr]; clear hr
  obtain ⟨m_pre4, m3, hr⟩ := run_append2 _ (OptSquareCore.notReg xLo) m_pre3 s; rw [hr]; clear hr
  obtain ⟨m1, m2, hr⟩ := run_append2 (ptriUnheldMake xs dst pool) (OptSquareCore.notReg dst) m_pre4 s; rw [hr]; clear hr
  obtain ⟨hp1, h1_eq, h1_fr⟩ := ptriUnheldMake_spec xs dst pool (by omega) (by omega) (by omega) hnd_tri s m1 hdst0 hpool0
  set s1 := run (ptriUnheldMake xs dst pool) m1 s
  obtain ⟨hp2, _, h2_fr⟩ := OptSquareCore.notReg_spec dst hnd_dst s1 m2
  set s2 := run (OptSquareCore.notReg dst) m2 s1
  have h2_nd := OptSquareCore.notReg_regValue dst hnd_dst s1 m2
  obtain ⟨hp3, _, h3_fr⟩ := OptSquareCore.notReg_spec xLo hnd_xLo s2 m3
  set s3 := run (OptSquareCore.notReg xLo) m3 s2
  have h3_xLo := OptSquareCore.notReg_regValue xLo hnd_xLo s2 m3
  have hs3_cs0 : OptSquareCore.AllZero cs s3.basis := fun w hw => by
    rw [h3_fr w (fun hm => hdisj_p_x w (List.mem_of_mem_take hw) (List.mem_of_mem_take hm)),
      h2_fr w (fun hm => hdisj_p_ds w (List.mem_of_mem_take hw) (by simp [hm])),
      h1_fr w (fun hm => hdisj_p_ds w (List.mem_of_mem_take hw) (by simp [hm])),
      hpool0 w (List.mem_of_mem_take hw)]
  have hs3_s4 : s3.basis s4 = false := by
    rw [h3_fr s4 (fun hm => hdisj_x_ds s4 (List.mem_of_mem_take hm) (by simp)),
      h2_fr s4 hs4_ndst, h1_fr s4 hs4_ndst, hs4_0]
  obtain ⟨hp4, h4_val, h4_fr⟩ := OptSquareCore.addGidney_spec xLo (dst.drop 66) cs none (some s4) hnd_add
    (by intro h; have := congrArg List.length h; simp [hdst] at this)
    (by simp [xLo, hxs, hdst]) (by simp [cs, hdst]; omega) s3 m4 hs3_cs0
    (fun co hce => by injection hce with hce; subst hce; exact hs3_s4)
  dsimp only at h4_val
  set s4st := run (OptSquareCore.addGidney xLo (dst.drop 66) cs none (some s4)) m4 s3
  obtain ⟨hp5, _, h5_fr⟩ := OptSquareCore.notReg_spec xLo hnd_xLo s4st m5
  set s5 := run (OptSquareCore.notReg xLo) m5 s4st
  have hs5_xHi : s5.basis xHi = s.basis xHi := by
    have hxHi_nd66 : xHi ∉ dst.drop 66 ++ [s4] := fun hm =>
      hxHi_nds (by simp only [List.mem_append, List.mem_singleton] at hm ⊢; exact hm.imp List.mem_of_mem_drop id)
    rw [h5_fr xHi hxHi_nxLo, h4_fr xHi (by simpa only [Option.toList_some] using hxHi_nd66),
      h3_fr xHi hxHi_nxLo, h2_fr xHi (fun hm => hxHi_nds (by simp [hm])),
      h1_fr xHi (fun hm => hxHi_nds (by simp [hm]))]
  have hs5_s4 : s5.basis s4 = s4st.basis s4 :=
    h5_fr s4 (fun hm => hdisj_x_ds s4 (List.mem_of_mem_take hm) (by simp))
  have hs5_dst_sp : regValue dst s5.basis =
      regValue (dst.take 66) s2.basis + 2 ^ 66 * regValue (dst.drop 66) s4st.basis := by
    rw [regValue_split66 dst s5.basis (by omega),
      regValue_congr (dst.take 66) s5.basis s2.basis (fun w hw => by
        have hw_d : w ∈ dst := List.mem_of_mem_take hw
        have hw_nd66 : w ∉ dst.drop 66 := fun hm => by
          have hnd2 : (dst.take 66 ++ dst.drop 66).Nodup := by rw [List.take_append_drop]; exact hnd_dst
          exact (List.nodup_append.mp hnd2).2.2 w hw w hm rfl
        have hw_ns4 : w ≠ s4 := fun he => hs4_ndst (he ▸ hw_d)
        rw [h5_fr w (fun hm => hdisj_x_ds w (List.mem_of_mem_take hm) (by simp [hw_d])),
          h4_fr w (by simp [Option.toList_some, hw_nd66, hw_ns4]),
          h3_fr w (fun hm => hdisj_x_ds w (List.mem_of_mem_take hm) (by simp [hw_d]))]),
      regValue_congr (dst.drop 66) s5.basis s4st.basis (fun w hw =>
        h5_fr w (fun hm => hdisj_x_ds w (List.mem_of_mem_take hm) (by simp [List.mem_of_mem_drop hw])))]
  have htail_dst : regValue dst (run [.X s4, .CX xHi s4] m6 s5).basis = regValue dst s5.basis :=
    regValue_congr dst _ _ (fun w hw => by
      have hw_ne : w ≠ s4 := fun he => hs4_ndst (he ▸ hw)
      simp only [run, writeBit_of_ne _ _ hw_ne])
  have htail_s4 : (run [.X s4, .CX xHi s4] m6 s5).basis s4 = (!s4st.basis s4 ^^ s.basis xHi) := by
    simp only [run, writeBit_self, writeBit_of_ne _ _ hxHi_ne_s4, hs5_s4, hs5_xHi]
  refine ⟨by rw [show (run [.X s4, .CX xHi s4] m6 s5).phase = s5.phase from rfl, hp5, hp4, hp3, hp2, hp1], ?_, fun w hw => ?_⟩
  · have hnd_val : regValue dst s2.basis = (2 ^ 132 - 1) - regValue dst s1.basis := by rw [h2_nd, hdst]
    have hnd_sp := regValue_split66 dst s2.basis (by omega)
    have hlt66 : regValue (dst.take 66) s2.basis < 2 ^ 66 := by
      have := regValue_lt (dst.take 66) s2.basis; rwa [show (dst.take 66).length = 66 by simp [hdst]] at this
    have hndLo_eq : regValue (dst.take 66) s2.basis = regValue dst s2.basis % 2 ^ 66 := by
      rw [hnd_sp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt66]
    have hndHi_eq : regValue (dst.drop 66) s2.basis = regValue dst s2.basis / 2 ^ 66 := by
      rw [hnd_sp, Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt hlt66, Nat.zero_add]
    have hx_sp := regValue_split66 xs s.basis (by omega)
    have hltx : regValue xLo s.basis < 2 ^ 66 := by
      have := regValue_lt xLo s.basis; rwa [show xLo.length = 66 by simp [xLo, hxs]] at this
    have hxLo_eq : regValue xLo s.basis = regValue xs s.basis % 2 ^ 66 := by
      rw [hx_sp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hltx]
    have hxHi_eq : OptSquareCore.b2n (s.basis xHi) = regValue xs s.basis / 2 ^ 66 := by
      rw [← regValue_bit_xHi xs s.basis hxs, hx_sp, Nat.add_mul_div_left _ _ (by norm_num),
        Nat.div_eq_of_lt hltx, Nat.zero_add]
    have hs3_d66 : regValue (dst.drop 66) s3.basis = regValue (dst.drop 66) s2.basis :=
      regValue_congr _ _ _ (fun w hw => h3_fr w (fun hm => hdisj_x_ds w (List.mem_of_mem_take hm) (by simp [List.mem_of_mem_drop hw])))
    have hs2_xLo : regValue xLo s2.basis = regValue xLo s.basis :=
      regValue_congr _ _ _ (fun w hw => by
        rw [h2_fr w (fun hm => hdisj_x_ds w (List.mem_of_mem_take hw) (by simp [hm])),
          h1_fr w (fun hm => hdisj_x_ds w (List.mem_of_mem_take hw) (by simp [hm]))])
    rw [show (dst.drop 66).length = 66 by simp [hdst], hs3_d66, hndHi_eq, h3_xLo, hs2_xLo,
      show xLo.length = 66 by simp [xLo, hxs], hxLo_eq] at h4_val
    simp only [Nat.add_zero] at h4_val
    set tot := regValue dst s2.basis / 2 ^ 66 + ((2 ^ 66 - 1) - regValue xs s.basis % 2 ^ 66)
    have hsum_lt : regValue (dst.drop 66) s4st.basis < 2 ^ 66 := by
      have := regValue_lt (dst.drop 66) s4st.basis; rwa [show (dst.drop 66).length = 66 by simp [hdst]] at this
    have hsum_eq : regValue (dst.drop 66) s4st.basis = tot % 2 ^ 66 := by
      have := congrArg (fun x => x % 2 ^ 66) h4_val
      dsimp only at this
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsum_lt] at this; exact this
    have hcout_eq : OptSquareCore.b2n (s4st.basis s4) = tot / 2 ^ 66 := by
      have := congrArg (fun x => x / 2 ^ 66) h4_val
      dsimp only at this
      rw [Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt hsum_lt, Nat.zero_add] at this; exact this
    have hs4_b2n : OptSquareCore.b2n (!s4st.basis s4 ^^ s.basis xHi) =
        (1 + regValue xs s.basis / 2 ^ 66 + tot / 2 ^ 66) % 2 := by
      rw [← hxHi_eq, ← hcout_eq]; cases s4st.basis s4 <;> cases s.basis xHi <;> simp [OptSquareCore.b2n]
    have hmain := neg_r4_arith (regValue xs s.basis) (regValue dst s1.basis)
      (by simpa [hxs] using regValue_lt xs s.basis) hq_lt (by simpa [hxs] using h1_eq)
    rw [htail_dst, hs5_dst_sp, hndLo_eq, hsum_eq, htail_s4, hs4_b2n]
    dsimp only [tot]
    rw [hnd_val]
    dsimp only at hmain
    exact hmain
  · simp only [List.mem_append, List.mem_singleton, not_or] at hw
    simp only [run, writeBit_of_ne _ _ hw.2]
    have hw_nd66 : w ∉ dst.drop 66 := fun hm => hw.1 (List.mem_of_mem_drop hm)
    by_cases hwx : w ∈ xLo
    · have h5 := OptSquareCore.notReg_spec xLo hnd_xLo s4st m5
      have h3 := OptSquareCore.notReg_spec xLo hnd_xLo s2 m3
      rw [h5.2.1 w hwx, h4_fr w (by simp [Option.toList_some, hw_nd66, hw.2]),
        h3.2.1 w hwx, Bool.not_not, h2_fr w hw.1, h1_fr w hw.1]
    · rw [h5_fr w hwx, h4_fr w (by simp [Option.toList_some, hw_nd66, hw.2]),
        h3_fr w hwx, h2_fr w hw.1, h1_fr w hw.1]

theorem negR4BodyClear_spec (xs dst : List Wire) (s4 : Wire) (pool : Pool)
    (hnd : (xs ++ dst ++ [s4] ++ pool).Nodup)
    (hxs : xs.length = 67) (hdst : dst.length = 132) (hpool : 65 ≤ pool.length)
    (s : State) (m : List Bool)
    (hq_lt : (regValue xs s.basis * regValue xs s.basis + regValue xs s.basis) / 2 < 2 ^ 132)
    (hval : (regValue dst s.basis : Int) - (OptSquareCore.b2n (s.basis s4) : Int) * (2 ^ 132 : Int) =
      -(((regValue xs s.basis * regValue xs s.basis + regValue xs s.basis) / 2 : Nat) : Int))
    (hpool0 : AllZero pool s.basis) :
    let out := run (negR4BodyClear xs dst s4 pool) m s
    out.phase = s.phase ∧ AllZero dst out.basis ∧ out.basis s4 = false ∧
    (∀ w, w ∉ dst ++ [s4] → out.basis w = s.basis w) := by
  dsimp only
  have hdisj_x_ds : ∀ w ∈ xs, w ∉ dst ++ [s4] := fun w hw hm => by
    have hcnt := List.nodup_iff_count.mp hnd w
    have h1 := List.count_pos_iff.mpr hw; have h2 := List.count_pos_iff.mpr hm
    simp only [List.count_append] at hcnt h2; omega
  have hdisj_p_ds : ∀ w ∈ pool, w ∉ dst ++ [s4] := fun w hw hm => by
    have hcnt := List.nodup_iff_count.mp hnd w
    have h1 := List.count_pos_iff.mpr hw; have h2 := List.count_pos_iff.mpr hm
    simp only [List.count_append] at hcnt h2; omega
  have hdisj_p_x : ∀ w ∈ pool, w ∉ xs := fun w hw hm => by
    have hcnt := List.nodup_iff_count.mp hnd w
    have h1 := List.count_pos_iff.mpr hw; have h2 := List.count_pos_iff.mpr hm
    simp only [List.count_append] at hcnt; omega
  have hs4_ndst : s4 ∉ dst := fun hm => by
    have hcnt := List.nodup_iff_count.mp hnd s4
    have h1 := List.count_pos_iff.mpr hm
    simp only [List.count_append, List.count_cons, beq_self_eq_true, ↓reduceIte, List.count_nil] at hcnt; omega
  set s0 : State := ⟨s.phase, fun w => if w ∈ dst ++ [s4] then false else s.basis w⟩
  have hs0_dst0 : AllZero dst s0.basis := fun w hw => by simp [s0, hw]
  have hs0_s4 : s0.basis s4 = false := by simp [s0]
  have hs0_pool0 : AllZero pool s0.basis := fun w hw => by simp [s0, hdisj_p_ds w hw, hpool0 w hw]
  have hs0_out : ∀ w, w ∉ dst ++ [s4] → s0.basis w = s.basis w := fun w hw => by simp [s0, hw]
  have hs0_xs : regValue xs s0.basis = regValue xs s.basis :=
    regValue_congr xs _ _ (fun w hw => hs0_out w (hdisj_x_ds w hw))
  set xLo := xs.take 66; set xHi := (xs.drop 66).headD 0; set cs := pool.take 65
  have hnd_tri : (xs ++ dst ++ pool).Nodup := nodup_of_count_le_local hnd (fun w => by simp only [List.count_append]; omega)
  have hnd_dst : dst.Nodup := nodup_of_count_le_local hnd (fun w => by simp only [List.count_append]; omega)
  have hnd_xLo : xLo.Nodup := nodup_of_count_le_local hnd (fun w => by
    have := W4_Toom4_Square.count_take_le xs 66 w; simp only [xLo, List.count_append]; omega)
  have hnd_add : (xLo ++ dst.drop 66 ++ cs ++ (none : Option Wire).toList ++ (some s4).toList).Nodup :=
    nodup_of_count_le_local hnd (fun w => by
      have h1 := W4_Toom4_Square.count_take_le xs 66 w
      have h2 := W4_Toom4_Square.count_drop_le dst 66 w
      have h3 := W4_Toom4_Square.count_take_le pool 65 w
      simp only [List.count_append, Option.toList_none, Option.toList_some, List.count_nil, Nat.add_zero]
      have ha : List.count w xLo + List.count w (dst.drop 66) ≤ List.count w xs + List.count w dst :=
        Nat.add_le_add (by exact h1) h2
      have hb : List.count w cs + List.count w [s4] ≤ List.count w pool + List.count w [s4] :=
        Nat.add_le_add_right (by exact h3) _
      omega)
  have hnd_sub : (xLo ++ dst.drop 66 ++ cs ++ (none : Option Wire).toList ++ [s4]).Nodup := by
    simpa only [W4_Toom4_Square.optL, Option.toList_none, Option.toList_some] using hnd_add
  obtain ⟨hpM, hM_eq, hM_fr⟩ := ptriUnheldMake_spec xs dst pool (by omega) (by omega) (by omega) hnd_tri s0 [] hs0_dst0 hs0_pool0
  set m1 := run (ptriUnheldMake xs dst pool) [] s0
  set m2 := run (OptSquareCore.notReg dst) [] m1
  set m3 := run (OptSquareCore.notReg xLo) [] m2
  set m4 := run (OptSquareCore.addGidney xLo (dst.drop 66) cs none (some s4)) [] m3
  set m5 := run (OptSquareCore.notReg xLo) [] m4
  set m6 := run [.X s4, .CX xHi s4] [] m5
  have hm6_eq_s : m6 = s := by
    obtain ⟨hp_tot, hv_tot, hf_tot⟩ := negR4BodyMake_spec xs dst s4 pool hnd hxs hdst hpool s0 []
      (by rwa [hs0_xs]) hs0_dst0 hs0_s4 hs0_pool0
    have hrun_m6 : run (negR4BodyMake xs dst s4 pool) [] s0 = m6 := by
      unfold negR4BodyMake; dsimp only
      simp only [List.append_assoc, run_append, List.take_nil, List.drop_nil]; rfl
    rw [hrun_m6] at hp_tot hv_tot hf_tot
    rw [hs0_xs] at hv_tot
    have hs4_eq : m6.basis s4 = s.basis s4 := by
      have hm_lt : regValue dst m6.basis < 2 ^ 132 := by simpa [hdst] using regValue_lt dst m6.basis
      have hs_lt : regValue dst s.basis < 2 ^ 132 := by simpa [hdst] using regValue_lt dst s.basis
      have hm_lt_i : (regValue dst m6.basis : Int) < (2 : Int) ^ 132 := by exact_mod_cast hm_lt
      have hs_lt_i : (regValue dst s.basis : Int) < (2 : Int) ^ 132 := by exact_mod_cast hs_lt
      have hm_nn : (0 : Int) ≤ regValue dst m6.basis := Nat.cast_nonneg _
      have hs_nn : (0 : Int) ≤ regValue dst s.basis := Nat.cast_nonneg _
      have heq_int := hv_tot.trans hval.symm
      clear * - heq_int hm_lt_i hs_lt_i hm_nn hs_nn
      cases h1 : m6.basis s4 <;> cases h2 : s.basis s4 <;>
        simp only [h1, h2, OptSquareCore.b2n, Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, Nat.cast_one,
          zero_mul, one_mul, sub_zero] at heq_int
      · rfl
      · exfalso; linarith
      · exfalso; linarith
      · rfl
    have hdst_eq : regValue dst m6.basis = regValue dst s.basis := by rw [hs4_eq] at hv_tot; omega
    refine OptSquareCore.state_ext hp_tot (fun w => ?_)
    by_cases hwd : w ∈ dst
    · exact OptSquareK2.regValue_inj dst m6.basis s.basis hdst_eq w hwd
    · by_cases hws : w = s4
      · rw [hws]; exact hs4_eq
      · rw [hf_tot w (by simp [hwd, hws]), hs0_out w (by simp [hwd, hws])]
  unfold negR4BodyClear; dsimp only
  obtain ⟨ma_pre1, ma6, hr⟩ := run_append2 _ (OptSquareK2.ptriUnheldClear xs dst pool) m s; rw [hr]; clear hr
  obtain ⟨ma_pre2, ma5, hr⟩ := run_append2 _ (OptSquareCore.notReg dst) ma_pre1 s; rw [hr]; clear hr
  obtain ⟨ma_pre3, ma4, hr⟩ := run_append2 _ (OptSquareCore.notReg xLo) ma_pre2 s; rw [hr]; clear hr
  obtain ⟨ma_pre4, ma3, hr⟩ := run_append2 _ (subGidneyCout0T xLo (dst.drop 66) cs none s4) ma_pre3 s; rw [hr]; clear hr
  obtain ⟨ma1, ma2, hr⟩ := run_append2 [.CX xHi s4, .X s4] (OptSquareCore.notReg xLo) ma_pre4 s; rw [hr]; clear hr
  have hxHi_nds : xHi ∉ dst ++ [s4] := hdisj_x_ds xHi (headD_drop_mem xs 66 (by omega))
  have hxHi_ne_s4 : xHi ≠ s4 := fun he => hxHi_nds (by simp [he])
  have h1_inv : run [.CX xHi s4, .X s4] ma1 s = m5 := by
    rw [← hm6_eq_s]
    refine OptSquareCore.state_ext rfl (fun w => ?_)
    by_cases hws : w = s4
    · subst w; simp only [m6, run, writeBit_self, writeBit_of_ne _ _ hxHi_ne_s4]
      cases m5.basis s4 <;> cases m5.basis xHi <;> rfl
    · simp only [m6, run, writeBit_of_ne _ _ hws]
  have h2_inv : run (OptSquareCore.notReg xLo) ma2 m5 = m4 := by
    obtain ⟨hpA, hfA, hoA⟩ := OptSquareCore.notReg_spec xLo hnd_xLo m4 []
    obtain ⟨hpB, hfB, hoB⟩ := OptSquareCore.notReg_spec xLo hnd_xLo m5 ma2
    refine OptSquareCore.state_ext (hpB.trans hpA) (fun w => ?_)
    by_cases hw : w ∈ xLo
    · rw [hfB w hw, hfA w hw, Bool.not_not]
    · rw [hoB w hw, hoA w hw]
  have hm3_cs0 : OptSquareCore.AllZero cs m3.basis := fun w hw => by
    obtain ⟨_, _, h3⟩ := OptSquareCore.notReg_spec xLo hnd_xLo m2 []
    obtain ⟨_, _, h2⟩ := OptSquareCore.notReg_spec dst hnd_dst m1 []
    rw [h3 w (fun hm => hdisj_p_x w (List.mem_of_mem_take hw) (List.mem_of_mem_take hm)),
      h2 w (fun hm => hdisj_p_ds w (List.mem_of_mem_take hw) (by simp [hm])),
      hM_fr w (fun hm => hdisj_p_ds w (List.mem_of_mem_take hw) (by simp [hm])),
      hs0_pool0 w (List.mem_of_mem_take hw)]
  have hm3_s4 : m3.basis s4 = false := by
    obtain ⟨_, _, h3⟩ := OptSquareCore.notReg_spec xLo hnd_xLo m2 []
    obtain ⟨_, _, h2⟩ := OptSquareCore.notReg_spec dst hnd_dst m1 []
    rw [h3 s4 (fun hm => hdisj_x_ds s4 (List.mem_of_mem_take hm) (by simp)),
      h2 s4 hs4_ndst, hM_fr s4 hs4_ndst, hs0_s4]
  have h3_inv : run (subGidneyCout0T xLo (dst.drop 66) cs none s4) ma3 m4 = m3 := by
    obtain ⟨hpA, hvA, hoA⟩ := OptSquareCore.addGidney_spec xLo (dst.drop 66) cs none (some s4) hnd_add
      (by intro h; have := congrArg List.length h; simp [hdst] at this)
      (by simp [xLo, hxs, hdst]) (by simp [cs, hdst]; omega) m3 [] hm3_cs0
      (fun co hce => by injection hce with hce; subst hce; exact hm3_s4)
    dsimp only at hvA
    have hdisj_xLo_ds : ∀ w ∈ xLo, w ∉ dst.drop 66 ++ [s4] := fun w hw hm =>
      hdisj_x_ds w (List.mem_of_mem_take hw) (by
        simp only [List.mem_append, List.mem_singleton] at hm ⊢
        exact hm.imp List.mem_of_mem_drop id)
    have hm4_cs0 : AllZero cs m4.basis := fun w hw => by
      have hw_nd : w ∉ dst.drop 66 ++ [s4] := fun hm =>
        hdisj_p_ds w (List.mem_of_mem_take hw) (by
          simp only [List.mem_append, List.mem_singleton] at hm ⊢
          exact hm.imp List.mem_of_mem_drop id)
      rw [hoA w (by simpa only [Option.toList_some] using hw_nd), hm3_cs0 w hw]
    have hm4_xLo : regValue xLo m4.basis = regValue xLo m3.basis :=
      regValue_congr _ _ _ (fun w hw => hoA w (by simpa only [Option.toList_some] using hdisj_xLo_ds w hw))
    have hco_m4 : m4.basis s4 = decide (regValue (dst.drop 66) m4.basis < regValue xLo m4.basis + optVal none m4.basis) := by
      have hlt_a : regValue xLo m3.basis < 2 ^ 66 := by
        have := regValue_lt xLo m3.basis; rwa [show xLo.length = 66 by simp [xLo, hxs]] at this
      have hlt_b : regValue (dst.drop 66) m3.basis < 2 ^ 66 := by
        have := regValue_lt (dst.drop 66) m3.basis; rwa [show (dst.drop 66).length = 66 by simp [hdst]] at this
      have hlt_o : regValue (dst.drop 66) m4.basis < 2 ^ 66 := by
        have := regValue_lt (dst.drop 66) m4.basis; rwa [show (dst.drop 66).length = 66 by simp [hdst]] at this
      rw [show (dst.drop 66).length = 66 by simp [hdst]] at hvA
      rw [hm4_xLo, optVal, optBit]; simp only [Bool.toNat_false, Nat.add_zero] at hvA ⊢
      have h2_66 : 2 ^ 66 = 73786976294838206464 := by norm_num
      change regValue (dst.drop 66) m4.basis + 2 ^ 66 * OptSquareCore.b2n (m4.basis s4) =
        regValue (dst.drop 66) m3.basis + regValue xLo m3.basis at hvA
      clear * - hvA hlt_a hlt_b hlt_o h2_66
      cases hs : m4.basis s4 <;> simp only [hs, OptSquareCore.b2n, Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, Nat.mul_one, Nat.add_zero] at hvA ⊢
      · exact (decide_eq_false (by omega)).symm
      · exact (decide_eq_true (by omega)).symm
    obtain ⟨hpB, hvB, hs4B, hoB⟩ := subGidneyCout0T_spec xLo (dst.drop 66) cs none s4 hnd_sub
      (by simp [hdst]) (by simp [xLo, hxs, hdst]) (by simp [cs, hdst]; omega) m4 ma3 hm4_cs0 hco_m4
    have hrv_eq : regValue (dst.drop 66) (run (subGidneyCout0T xLo (dst.drop 66) cs none s4) ma3 m4).basis =
        regValue (dst.drop 66) m3.basis := by
      rw [hvB, hm4_xLo, optVal, optBit]; simp only [Bool.toNat_false, Nat.add_zero]
      have hlt_b : regValue (dst.drop 66) m3.basis < 2 ^ 66 := by
        have := regValue_lt (dst.drop 66) m3.basis; rwa [show (dst.drop 66).length = 66 by simp [hdst]] at this
      have hlt_a : regValue xLo m3.basis < 2 ^ 66 := by
        have := regValue_lt xLo m3.basis; rwa [show xLo.length = 66 by simp [xLo, hxs]] at this
      rw [show (dst.drop 66).length = 66 by simp [hdst]] at hvA ⊢
      change regValue (dst.drop 66) m4.basis + 2 ^ 66 * OptSquareCore.b2n (m4.basis s4) =
        regValue (dst.drop 66) m3.basis + regValue xLo m3.basis at hvA
      cases hs : m4.basis s4 <;> simp only [hs, OptSquareCore.b2n, Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, Nat.mul_one, Nat.add_zero] at hvA ⊢
      · rw [show regValue (dst.drop 66) m4.basis + 2 ^ 66 - regValue xLo m3.basis =
            regValue (dst.drop 66) m3.basis + 2 ^ 66 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hlt_b]
      · rw [show regValue (dst.drop 66) m4.basis + 2 ^ 66 - regValue xLo m3.basis =
            regValue (dst.drop 66) m3.basis by omega, Nat.mod_eq_of_lt hlt_b]
    refine OptSquareCore.state_ext (hpB.trans hpA) (fun w => ?_)
    by_cases hw : w ∈ dst.drop 66
    · exact OptSquareK2.regValue_inj (dst.drop 66) _ _ hrv_eq w hw
    · by_cases hws : w = s4
      · rw [hws, hs4B, hm3_s4]
      · rw [hoB w (by simp [hw, hws]), hoA w (by simp [Option.toList_some, hw, hws])]
  have h4_inv : run (OptSquareCore.notReg xLo) ma4 m3 = m2 := by
    obtain ⟨hpA, hfA, hoA⟩ := OptSquareCore.notReg_spec xLo hnd_xLo m2 []
    obtain ⟨hpB, hfB, hoB⟩ := OptSquareCore.notReg_spec xLo hnd_xLo m3 ma4
    refine OptSquareCore.state_ext (hpB.trans hpA) (fun w => ?_)
    by_cases hw : w ∈ xLo
    · rw [hfB w hw, hfA w hw, Bool.not_not]
    · rw [hoB w hw, hoA w hw]
  have h5_inv : run (OptSquareCore.notReg dst) ma5 m2 = m1 := by
    obtain ⟨hpA, hfA, hoA⟩ := OptSquareCore.notReg_spec dst hnd_dst m1 []
    obtain ⟨hpB, hfB, hoB⟩ := OptSquareCore.notReg_spec dst hnd_dst m2 ma5
    refine OptSquareCore.state_ext (hpB.trans hpA) (fun w => ?_)
    by_cases hw : w ∈ dst
    · rw [hfB w hw, hfA w hw, Bool.not_not]
    · rw [hoB w hw, hoA w hw]
  rw [h1_inv, h2_inv, h3_inv, h4_inv, h5_inv]
  have hm1_xs : regValue xs m1.basis = regValue xs s.basis :=
    (regValue_congr xs _ _ (fun w hw => hM_fr w (fun hm => hdisj_x_ds w hw (by simp [hm])))).trans hs0_xs
  have hm1_p0 : OptSquareCore.AllZero pool m1.basis := fun w hw => by
    rw [hM_fr w (fun hm => hdisj_p_ds w hw (by simp [hm])), hs0_pool0 w hw]
  have hm1_s4 : m1.basis s4 = false := by rw [hM_fr s4 hs4_ndst, hs0_s4]
  obtain ⟨hp6, h6_z, h6_fr⟩ := ptriUnheldClear_spec_lowpool xs dst pool (by omega)
    (by omega) (by omega) hnd_tri m1 ma6 (by rw [hm1_xs, ← hs0_xs]; exact hM_eq) hm1_p0
  refine ⟨hp6.trans hpM, h6_z, by rw [h6_fr s4 hs4_ndst, hm1_s4], fun w hw => ?_⟩
  simp only [List.mem_append, List.mem_singleton, not_or] at hw
  rw [h6_fr w hw.1, hM_fr w hw.1, hs0_out w (by simp [hw.1, hw.2])]

/-- Shifted `R4` borrow window (starts at `27` instead of `28`, freeing `u0_hi[28]` for `65` carries!). -/
def r4FreeProg27 (y0r y1 y2 y3 u0_hi u1 g2 r3 : List Wire) (sgnM2 r5_0 r1_0 r2_0 : Wire) : Program :=
  let base := OptSquare.r4LinearBase y0r y1 y2 y3 u0_hi u1 r3 r5_0 r1_0 r2_0
  -- Skip `.X r3_0` (at index 7) because negated `r3[0] = 0` already!
  let baseNoR30 := base.take 7 ++ base.drop 8
  baseNoR30 ++
    OptSquare.r4LinearExt (y0r.headD 0) (y1.headD 0) (g2.headD 0) ((g2.drop 1).headD 0) ((r3.drop 3).headD 0) sgnM2 ++
    OptSquare.partialUncomputeAddOop0T (y0r.drop 27) (y2.drop 26) (u0_hi.drop 27)

def r4RestoreProg27 (y0r y1 y2 y3 u0_hi u1 g2 r3 : List Wire) (sgnM2 r5_0 r1_0 r2_0 : Wire) : Program :=
  let base := OptSquare.r4LinearBase y0r y1 y2 y3 u0_hi u1 r3 r5_0 r1_0 r2_0
  let baseNoR30 := base.take 7 ++ base.drop 8
  OptSquare.partialRecomputeAddOop (y0r.drop 27) (y2.drop 26) (u0_hi.drop 27) ++
    baseNoR30 ++
    OptSquare.r4LinearExt (y0r.headD 0) (y1.headD 0) (g2.headD 0) ((g2.drop 1).headD 0) ((r3.drop 3).headD 0) sgnM2

/-- `65`-wire pool for `R4` (excludes `r4[1]`, which serves as `s4` / `cout`!). -/
def r4PoolOf27 (u0_hi u1 r3 r4 scExtra : List Wire) (sgnM2 r5_0 r5_1 r1_0 r1_1 r2_0 r2_1 : Wire) : List Wire :=
  scExtra ++ [r4.headD 0, (r4.drop 2).headD 0] ++ u0_hi.take 2 ++ u1.take 3 ++ r3.take 4 ++
    [sgnM2, r5_0, r5_1, r1_0, r1_1, r2_0, r2_1] ++ u0_hi.drop 28

def r4SqWrapMakeR34 (y0r y1 y2 y3 u0_hi u1 g2 r3 r4 scExtra : List Wire)
    (sgnM2 r5_0 r5_1 r1_0 r1_1 r2_0 r2_1 : Wire) : Program :=
  let poolR4 := r4PoolOf27 u0_hi u1 r3 r4 scExtra sgnM2 r5_0 r5_1 r1_0 r1_1 r2_0 r2_1
  let s4 := (r4.drop 1).headD 0
  r4FreeProg27 y0r y1 y2 y3 u0_hi u1 g2 r3 sgnM2 r5_0 r1_0 r2_0 ++
    negR4BodyMake g2 (r4.drop 3) s4 poolR4 ++
    r4RestoreProg27 y0r y1 y2 y3 u0_hi u1 g2 r3 sgnM2 r5_0 r1_0 r2_0

def r4SqWrapClearR34 (y0r y1 y2 y3 u0_hi u1 g2 r3 r4 scExtra : List Wire)
    (sgnM2 r5_0 r5_1 r1_0 r1_1 r2_0 r2_1 : Wire) : Program :=
  let poolR4 := r4PoolOf27 u0_hi u1 r3 r4 scExtra sgnM2 r5_0 r5_1 r1_0 r1_1 r2_0 r2_1
  let s4 := (r4.drop 1).headD 0
  r4FreeProg27 y0r y1 y2 y3 u0_hi u1 g2 r3 sgnM2 r5_0 r1_0 r2_0 ++
    negR4BodyClear g2 (r4.drop 3) s4 poolR4 ++
    r4RestoreProg27 y0r y1 y2 y3 u0_hi u1 g2 r3 sgnM2 r5_0 r1_0 r2_0

def makeR34R34 (y0r y1 y2 y3 r3 r4 sc34 : List Wire)
    (r5_0 r5_1 r1_0 r1_1 r2_0 r2_1 : Wire) : Program :=
  let u0_hi   := sc34.take 66
  let s1      := sc34.drop 66
  let u1      := s1.take 67
  let s2      := s1.drop 67
  let g2      := s2.take 67
  let s3      := s2.drop 67
  let sgnM2   := s3.headD 0
  let scExtra := s3.tail.take 9
  addShiftedOop y0r y2 1 u0_hi ++ addShiftedOop y1 y3 2 u1 ++ addOutOfPlace u0_hi u1 g2 ++
    negR3BodyMake g2 (r3.drop 3) r4 ++
    uncomputeAddOop0T u0_hi u1 g2 ++ oddAbsDiffHalfMake u0_hi u1 g2 sgnM2 ++
    r4SqWrapMakeR34 y0r y1 y2 y3 u0_hi u1 g2 r3 r4 scExtra sgnM2 r5_0 r5_1 r1_0 r1_1 r2_0 r2_1 ++
    oddAbsDiffHalfClear u0_hi u1 g2 sgnM2 ++ uncomputeAddShiftedOop0T y1 y3 2 u1 ++
    uncomputeAddShiftedOop0T y0r y2 1 u0_hi

def clearR43R34 (y0r y1 y2 y3 r3 r4 sc34 : List Wire)
    (r5_0 r5_1 r1_0 r1_1 r2_0 r2_1 : Wire) : Program :=
  let u0_hi   := sc34.take 66
  let s1      := sc34.drop 66
  let u1      := s1.take 67
  let s2      := s1.drop 67
  let g2      := s2.take 67
  let s3      := s2.drop 67
  let sgnM2   := s3.headD 0
  let scExtra := s3.tail.take 9
  addShiftedOop y0r y2 1 u0_hi ++ addShiftedOop y1 y3 2 u1 ++
    oddAbsDiffHalfMake u0_hi u1 g2 sgnM2 ++
    r4SqWrapClearR34 y0r y1 y2 y3 u0_hi u1 g2 r3 r4 scExtra sgnM2 r5_0 r5_1 r1_0 r1_1 r2_0 r2_1 ++
    oddAbsDiffHalfClear u0_hi u1 g2 sgnM2 ++ addOutOfPlace u0_hi u1 g2 ++
    negR3BodyClear g2 (r3.drop 3) r4 ++
    uncomputeAddOop0T u0_hi u1 g2 ++ uncomputeAddShiftedOop0T y1 y3 2 u1 ++
    uncomputeAddShiftedOop0T y0r y2 1 u0_hi

/-- Stage 1 (Leaf Make) with negated 0-T row-0 `R3` & `R4`. -/
def toom4LeavesMakeR34 (M : List Wire) (L : LeafRegs) (pFree : Pool) : Program :=
  let y0r  := slice M 0 63
  let y1   := slice M 63 127
  let y2   := slice M 127 191
  let y3   := slice M 191 255
  let sc21 := L.r0Hi ++ L.r3 ++ L.r4 ++ L.r5 ++ L.r6Hi ++ pFree
  let sc5  := L.r0Hi ++ L.r3 ++ L.r4 ++ L.r6Hi ++ pFree
  let sc6  := L.r0Hi ++ L.r3 ++ L.r4 ++ pFree
  let sc34 := L.r0Hi ++ pFree
  OptSquare.makeR21Opt y0r y1 y2 y3 L.r1 L.r2 sc21 ++
    OptSquare.makeR5Opt y0r y1 y2 y3 L.r5 sc5
      (L.r1.headD 0) ((L.r1.drop 1).headD 0)
      (L.r2.headD 0) ((L.r2.drop 1).headD 0) ++
    OptSquare.makeR6Opt y1 y2 y3 L.r6Hi sc6
      (L.r5.headD 0) ((L.r5.drop 1).headD 0)
      (L.r1.headD 0) ((L.r1.drop 1).headD 0)
      (L.r2.headD 0) ((L.r2.drop 1).headD 0) ++
    makeR34R34 y0r y1 y2 y3 L.r3 L.r4 sc34
      (L.r5.headD 0) ((L.r5.drop 1).headD 0)
      (L.r1.headD 0) ((L.r1.drop 1).headD 0)
      (L.r2.headD 0) ((L.r2.drop 1).headD 0) ++
    (directSquareMake y0r L.r0Hi true pFree).1

/-- Stage 9 (Leaf Clear) with negated 0-T row-0 `R3` & `R4`. -/
def toom4LeavesClearR34 (M : List Wire) (L : LeafRegs) (pFree : Pool) : Program :=
  let y0r  := slice M 0 63
  let y1   := slice M 63 127
  let y2   := slice M 127 191
  let y3   := slice M 191 255
  let sc34 := L.r0Hi ++ pFree
  let sc6  := L.r0Hi ++ L.r3 ++ L.r4 ++ pFree
  let sc5  := L.r0Hi ++ L.r3 ++ L.r4 ++ L.r6Hi ++ pFree
  let sc21 := L.r0Hi ++ L.r3 ++ L.r4 ++ L.r5 ++ L.r6Hi ++ pFree
  (pairedClear y0r L.r0Hi true pFree).1 ++
    clearR43R34 y0r y1 y2 y3 L.r3 L.r4 sc34
      (L.r5.headD 0) ((L.r5.drop 1).headD 0)
      (L.r1.headD 0) ((L.r1.drop 1).headD 0)
      (L.r2.headD 0) ((L.r2.drop 1).headD 0) ++
    OptSquare.clearR6Opt y1 y2 y3 L.r6Hi sc6
      (L.r5.headD 0) ((L.r5.drop 1).headD 0)
      (L.r1.headD 0) ((L.r1.drop 1).headD 0)
      (L.r2.headD 0) ((L.r2.drop 1).headD 0) ++
    OptSquare.clearR5Opt y0r y1 y2 y3 L.r5 sc5
      (L.r1.headD 0) ((L.r1.drop 1).headD 0)
      (L.r2.headD 0) ((L.r2.drop 1).headD 0) ++
    OptSquare.clearR12Opt y0r y1 y2 y3 L.r1 L.r2 sc21

/-! ## 1b. Static & Semantic Proofs for `R3`/`R4` Wrappers and Stage 1 / Stage 9 Leaves -/

end ECDSAAdd.Entrant.OptSquareR34
