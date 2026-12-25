import ECDSAAdd.Submission.Entrant.MainT4
-- ===== Consolidated OptSquareR34Part1 =====
section Consolidated_OptSquareR34Part1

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

end Consolidated_OptSquareR34Part1

-- ===== Consolidated OptSquareR34Part2 =====
section Consolidated_OptSquareR34Part2

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open private
  ECDSAAdd.Entrant.OptSquare.clearR12Opt_spec
  ECDSAAdd.Entrant.OptSquare.clearR12Opt_stat
  ECDSAAdd.Entrant.OptSquare.clearR5Opt_spec
  ECDSAAdd.Entrant.OptSquare.clearR5Opt_stat
  ECDSAAdd.Entrant.OptSquare.clearR6Opt_spec
  ECDSAAdd.Entrant.OptSquare.clearR6Opt_stat
  ECDSAAdd.Entrant.OptSquare.count_mem_of_le
  ECDSAAdd.Entrant.OptSquare.count_tail_le
  ECDSAAdd.Entrant.OptSquare.decide_mod2_natAbs_sub
  ECDSAAdd.Entrant.OptSquare.decide_mod2_odd_sum3
  ECDSAAdd.Entrant.OptSquare.decide_mod2_r5
  ECDSAAdd.Entrant.OptSquare.makeR21Opt_spec
  ECDSAAdd.Entrant.OptSquare.makeR21Opt_stat
  ECDSAAdd.Entrant.OptSquare.makeR5Opt_spec
  ECDSAAdd.Entrant.OptSquare.makeR5Opt_stat
  ECDSAAdd.Entrant.OptSquare.makeR6Opt_spec
  ECDSAAdd.Entrant.OptSquare.makeR6Opt_stat
  ECDSAAdd.Entrant.OptSquare.odd_abs_diff_sgn_bit0
  ECDSAAdd.Entrant.OptSquare.odd_abs_diff_sq_identity
  ECDSAAdd.Entrant.OptSquare.odd_sq_low3_bits
  ECDSAAdd.Entrant.OptSquare.odd_sq_sum_bit3
  ECDSAAdd.Entrant.OptSquare.partialRecomputeAddOop_spec
  ECDSAAdd.Entrant.OptSquare.partialRecomputeAddOop_stat
  ECDSAAdd.Entrant.OptSquare.partialUncomputeAddOop0T_spec
  ECDSAAdd.Entrant.OptSquare.partialUncomputeAddOop0T_stat
  ECDSAAdd.Entrant.OptSquare.r4LinearBase_run_spec
  ECDSAAdd.Entrant.OptSquare.r4LinearExt_run_spec
  ECDSAAdd.Entrant.OptSquare.regValue_drop_add_carry
  ECDSAAdd.Entrant.OptSquare.sq_low2_bits
from ECDSAAdd.Submission.Entrant.MainT4

namespace ECDSAAdd.Entrant.OptSquareR34

open ECDSAAdd ECDSAAdd.Secp256k1 ECDSAAdd.Arithmetic ECDSAAdd.Entrant
open W4_Toom4_Square W4_Toom4_Sem W4_Toom4_Arith7 W4_Toom4_Sem7a

section LeavesProofs

private theorem headD_mem_of_pos (l : List Wire) (h : 0 < l.length) : l.headD 0 ∈ l := by
  simpa only [List.drop_zero] using headD_drop_mem l 0 h

private theorem l_count_take_drop (l : List Wire) (k : Nat) (w : Wire) :
    (l.take k).count w + (l.drop k).count w = l.count w := by
  rw [← List.count_append, List.take_append_drop]

private theorem l_count_headD_tail (l : List Wire) (hl : 1 ≤ l.length) (w : Wire) :
    ([l.headD 0] : List Wire).count w + l.tail.count w = l.count w := by
  cases l with
  | nil => simp at hl
  | cons a rs => simp only [List.headD_cons, List.tail_cons, List.count_cons, List.count_nil]; omega

private theorem l_count_first2_le (l : List Wire) (hl : 2 ≤ l.length) (w : Wire) :
    ([l.headD 0, (l.drop 1).headD 0] : List Wire).count w ≤ l.count w := by
  rcases l with _ | ⟨a, _ | ⟨b, rs⟩⟩ <;> try (simp at hl)
  simp only [List.headD_cons, List.drop_succ_cons, List.drop_zero, W4_Toom4_Square.count_cons_eq, List.count_nil]; omega

private theorem l_count_first3_le (l : List Wire) (hl : 3 ≤ l.length) (w : Wire) :
    ([l.headD 0, (l.drop 1).headD 0, (l.drop 2).headD 0] : List Wire).count w ≤ l.count w := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, rs⟩⟩⟩ <;> try (simp at hl)
  simp only [List.headD_cons, List.drop_succ_cons, List.drop_zero, W4_Toom4_Square.count_cons_eq, List.count_nil]; omega

private theorem l_count_u0_hi_pool27 (u0_hi : List Wire) (hu0 : u0_hi.length = 66) (w : Wire) :
    (u0_hi.take 2 ++ u0_hi.drop 28).count w ≤ u0_hi.count w := by
  have h1 := l_count_take_drop u0_hi 2 w
  have h2 : (u0_hi.drop 28).count w ≤ (u0_hi.drop 2).count w := by
    rw [show (28 : Nat) = 2 + 26 by omega, ← List.drop_drop]; exact W4_Toom4_Square.count_drop_le _ 26 w
  simp only [List.count_append]; omega

private theorem l_count_r4_02_d3 (r4 : List Wire) (hr4 : r4.length = 135) (w : Wire) :
    ([r4.headD 0, (r4.drop 2).headD 0] : List Wire).count w +
      ([(r4.drop 1).headD 0] : List Wire).count w + (r4.drop 3).count w = r4.count w := by
  rcases r4 with _ | ⟨a, _ | ⟨b, _ | ⟨c, rs⟩⟩⟩ <;> try (simp at hr4)
  simp only [List.headD_cons, List.drop_succ_cons, List.drop_zero, W4_Toom4_Square.count_cons_eq, List.count_nil]; omega

private theorem l_allZero_of_count_le {l1 l2 : List Wire} {b : BasisState}
    (hle : ∀ w, l1.count w ≤ l2.count w) (hz : AllZero l2 b) : AllZero l1 b := fun w hw =>
  hz w (List.count_pos_iff.mp (lt_of_lt_of_le (List.count_pos_iff.mpr hw) (hle w)))

private theorem l_count_mem_of_le {l1 l2 : List Wire} {w : Wire}
    (hle : ∀ u, l1.count u ≤ l2.count u) (hm : w ∈ l1) : w ∈ l2 :=
  List.count_pos_iff.mp (lt_of_lt_of_le (List.count_pos_iff.mpr hm) (hle w))

private theorem l_decide_add_mod2 (a b : Nat) :
    decide ((a + b) % 2 = 1) = (decide (a % 2 = 1) ^^ decide (b % 2 = 1)) := by
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;> simp [Nat.add_mod, ha, hb]

private theorem l_regValue_bit_at (r : List Wire) (b : BasisState) (i : Nat) (hi : i < r.length) :
    b ((r.drop i).headD 0) = decide ((regValue r b / 2 ^ i) % 2 = 1) := by
  have h1 := regValue_getElem_eq r i hi b
  have heq : (r.drop i).headD 0 = r[i]'hi := by
    cases hd : r.drop i with
    | nil => exfalso; have := congrArg List.length hd; simp at this; omega
    | cons x xs =>
      simp only [List.headD_cons]
      have := congrArg (·[0]?) hd
      simp [List.getElem?_drop, List.getElem?_eq_getElem hi] at this
      exact this.symm
  rw [heq]; exact h1

private theorem l_regValue_neg_r3_bit0 (r : List Wire) (b : BasisState) (k : Nat)
    (hr : r.length = 136) (hq_le : (k * k + k) / 2 ≤ 2 ^ 133)
    (hv : regValue (r.drop 3) b = (2 ^ 133 - (k * k + k) / 2) % 2 ^ 133) :
    b ((r.drop 3).headD 0) = decide ((((2 * k + 1) * (2 * k + 1)) / 8) % 2 = 1) := by
  have h := l_regValue_bit_at (r.drop 3) b 0 (by simp [hr])
  simp only [List.drop_zero, Nat.pow_zero, Nat.div_one] at h
  rw [h, hv]; congr 1
  obtain ⟨q, hq⟩ := oddLeaf_even_sq_add k
  have hdiv1 : (k * k + k) / 2 = q := by
    have : k * k + k = k ^ 2 + k := by ring
    rw [this, hq, Nat.mul_div_cancel_left _ (by omega)]
  have hdiv2 : ((2 * k + 1) * (2 * k + 1)) / 8 = q := by
    have : (2 * k + 1) * (2 * k + 1) = 1 + 8 * q := by nlinarith
    omega
  rw [hdiv1] at hq_le
  rw [hdiv1, hdiv2]
  have hmod : ((2 ^ 133 - q) % 2 ^ 133) % 2 = (2 ^ 133 - q) % 2 :=
    Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (by omega))
  rw [hmod]
  have hsub_mod : (2 ^ 133 - q) % 2 = q % 2 := by
    have hev : 2 ∣ 2 ^ 133 := dvd_pow_self 2 (by omega)
    rcases hev with ⟨m, hm⟩
    have hm' : 2 ^ 133 = 2 * m := hm
    omega
  rw [hsub_mod]

private theorem r4LinearBaseNoR30_stat {U : List Wire} (y0r y1 y2 y3 u0_hi u1 r3 : List Wire) (r5_0 r1_0 r2_0 : Wire)
    (hctx : CtxOK U (y0r ++ y1 ++ y2 ++ y3 ++ u0_hi ++ u1 ++ r3 ++ [r5_0, r1_0, r2_0]))
    (hy0r : y0r.length = 63) (hy1 : y1.length = 64) (hy2 : y2.length = 64) (hy3 : y3.length = 64)
    (hu0 : u0_hi.length = 66) (hu1 : u1.length = 67) (hr3 : r3.length = 136) :
    let base := OptSquare.r4LinearBase y0r y1 y2 y3 u0_hi u1 r3 r5_0 r1_0 r2_0
    ProgStat U (base.take 7 ++ base.drop 8) ⟨0, 0, 16⟩ := by
  dsimp only; unfold OptSquare.r4LinearBase; dsimp only
  have hu : ∀ (x : Wire), (∀ w, ([x] : List Wire).count w ≤
      (y0r ++ y1 ++ y2 ++ y3 ++ u0_hi ++ u1 ++ r3 ++ [r5_0, r1_0, r2_0]).count w) → x ∈ U :=
    fun x h => CtxOK.mem_of_count_le hctx h
  have hne : ∀ (a b : Wire), (∀ w, ([a] : List Wire).count w + ([b] : List Wire).count w ≤
      (y0r ++ y1 ++ y2 ++ y3 ++ u0_hi ++ u1 ++ r3 ++ [r5_0, r1_0, r2_0]).count w) → a ≠ b :=
    fun a b h => CtxOK.ne_of_count_le hctx (fun w => by
      have := h w; simp only [W4_Toom4_Square.count_cons_eq, List.count_nil] at this ⊢; omega)
  have hy00 : ∀ w, ([y0r.headD 0] : List Wire).count w ≤ y0r.count w := by simpa using count_headD_at y0r 0 (by omega)
  have hy01 : ∀ w, ([(y0r.drop 1).headD 0] : List Wire).count w ≤ y0r.count w := count_headD_at y0r 1 (by omega)
  have hy10 : ∀ w, ([y1.headD 0] : List Wire).count w ≤ y1.count w := by simpa using count_headD_at y1 0 (by omega)
  have hy11 : ∀ w, ([(y1.drop 1).headD 0] : List Wire).count w ≤ y1.count w := count_headD_at y1 1 (by omega)
  have hy12 : ∀ w, ([(y1.drop 2).headD 0] : List Wire).count w ≤ y1.count w := count_headD_at y1 2 (by omega)
  have hy20 : ∀ w, ([y2.headD 0] : List Wire).count w ≤ y2.count w := by simpa using count_headD_at y2 0 (by omega)
  have hy30 : ∀ w, ([y3.headD 0] : List Wire).count w ≤ y3.count w := by simpa using count_headD_at y3 0 (by omega)
  have hu00 : ∀ w, ([u0_hi.headD 0] : List Wire).count w ≤ u0_hi.count w := by simpa using count_headD_at u0_hi 0 (by omega)
  have hu01 : ∀ w, ([(u0_hi.drop 1).headD 0] : List Wire).count w ≤ u0_hi.count w := count_headD_at u0_hi 1 (by omega)
  have hu10 : ∀ w, ([u1.headD 0] : List Wire).count w ≤ u1.count w := by simpa using count_headD_at u1 0 (by omega)
  have hu11 : ∀ w, ([(u1.drop 1).headD 0] : List Wire).count w ≤ u1.count w := count_headD_at u1 1 (by omega)
  have hu12 : ∀ w, ([(u1.drop 2).headD 0] : List Wire).count w ≤ u1.count w := count_headD_at u1 2 (by omega)
  have g1 := ProgStat.CX (hu (y0r.headD 0) (fun w => by have := hy00 w; simp only [List.count_append]; omega))
    (hu (u0_hi.headD 0) (fun w => by have := hu00 w; simp only [List.count_append]; omega))
    (hne (y0r.headD 0) (u0_hi.headD 0) (fun w => by have := hy00 w; have := hu00 w; simp only [List.count_append]; omega))
  have g2 := ProgStat.CX (hu ((y0r.drop 1).headD 0) (fun w => by have := hy01 w; simp only [List.count_append]; omega))
    (hu ((u0_hi.drop 1).headD 0) (fun w => by have := hu01 w; simp only [List.count_append]; omega))
    (hne ((y0r.drop 1).headD 0) ((u0_hi.drop 1).headD 0) (fun w => by have := hy01 w; have := hu01 w; simp only [List.count_append]; omega))
  have g3 := ProgStat.CX (hu (y2.headD 0) (fun w => by have := hy20 w; simp only [List.count_append]; omega))
    (hu ((u0_hi.drop 1).headD 0) (fun w => by have := hu01 w; simp only [List.count_append]; omega))
    (hne (y2.headD 0) ((u0_hi.drop 1).headD 0) (fun w => by have := hy20 w; have := hu01 w; simp only [List.count_append]; omega))
  have g4 := ProgStat.CX (hu (y1.headD 0) (fun w => by have := hy10 w; simp only [List.count_append]; omega))
    (hu (u1.headD 0) (fun w => by have := hu10 w; simp only [List.count_append]; omega))
    (hne (y1.headD 0) (u1.headD 0) (fun w => by have := hy10 w; have := hu10 w; simp only [List.count_append]; omega))
  have g5 := ProgStat.CX (hu ((y1.drop 1).headD 0) (fun w => by have := hy11 w; simp only [List.count_append]; omega))
    (hu ((u1.drop 1).headD 0) (fun w => by have := hu11 w; simp only [List.count_append]; omega))
    (hne ((y1.drop 1).headD 0) ((u1.drop 1).headD 0) (fun w => by have := hy11 w; have := hu11 w; simp only [List.count_append]; omega))
  have g6 := ProgStat.CX (hu ((y1.drop 2).headD 0) (fun w => by have := hy12 w; simp only [List.count_append]; omega))
    (hu ((u1.drop 2).headD 0) (fun w => by have := hu12 w; simp only [List.count_append]; omega))
    (hne ((y1.drop 2).headD 0) ((u1.drop 2).headD 0) (fun w => by have := hy12 w; have := hu12 w; simp only [List.count_append]; omega))
  have g7 := ProgStat.CX (hu (y3.headD 0) (fun w => by have := hy30 w; simp only [List.count_append]; omega))
    (hu ((u1.drop 2).headD 0) (fun w => by have := hu12 w; simp only [List.count_append]; omega))
    (hne (y3.headD 0) ((u1.drop 2).headD 0) (fun w => by have := hy30 w; have := hu12 w; simp only [List.count_append]; omega))
  have hr5 : ∀ w, ([r5_0] : List Wire).count w ≤ ([r5_0, r1_0, r2_0] : List Wire).count w := fun w => by
    simp only [W4_Toom4_Square.count_cons_eq, List.count_nil]; omega
  have hr1 : ∀ w, ([r1_0] : List Wire).count w ≤ ([r5_0, r1_0, r2_0] : List Wire).count w := fun w => by
    simp only [W4_Toom4_Square.count_cons_eq, List.count_nil]; omega
  have hr2 : ∀ w, ([r2_0] : List Wire).count w ≤ ([r5_0, r1_0, r2_0] : List Wire).count w := fun w => by
    simp only [W4_Toom4_Square.count_cons_eq, List.count_nil]; omega
  have g9 := ProgStat.CX (hu (y3.headD 0) (fun w => by have := hy30 w; simp only [List.count_append]; omega))
    (hu r5_0 (fun w => by have := hr5 w; simp only [List.count_append]; omega))
    (hne (y3.headD 0) r5_0 (fun w => by have := hy30 w; have := hr5 w; simp only [List.count_append]; omega))
  have g10 := ProgStat.X (hu r1_0 (fun w => by have := hr1 w; simp only [List.count_append]; omega))
  have g11 := ProgStat.CX (hu (y1.headD 0) (fun w => by have := hy10 w; simp only [List.count_append]; omega))
    (hu r1_0 (fun w => by have := hr1 w; simp only [List.count_append]; omega))
    (hne (y1.headD 0) r1_0 (fun w => by have := hy10 w; have := hr1 w; simp only [List.count_append]; omega))
  have g12 := ProgStat.CX (hu (y2.headD 0) (fun w => by have := hy20 w; simp only [List.count_append]; omega))
    (hu r1_0 (fun w => by have := hr1 w; simp only [List.count_append]; omega))
    (hne (y2.headD 0) r1_0 (fun w => by have := hy20 w; have := hr1 w; simp only [List.count_append]; omega))
  have g13 := ProgStat.CX (hu (y3.headD 0) (fun w => by have := hy30 w; simp only [List.count_append]; omega))
    (hu r1_0 (fun w => by have := hr1 w; simp only [List.count_append]; omega))
    (hne (y3.headD 0) r1_0 (fun w => by have := hy30 w; have := hr1 w; simp only [List.count_append]; omega))
  have g14 := ProgStat.X (hu r2_0 (fun w => by have := hr2 w; simp only [List.count_append]; omega))
  have g15 := ProgStat.CX (hu (y1.headD 0) (fun w => by have := hy10 w; simp only [List.count_append]; omega))
    (hu r2_0 (fun w => by have := hr2 w; simp only [List.count_append]; omega))
    (hne (y1.headD 0) r2_0 (fun w => by have := hy10 w; have := hr2 w; simp only [List.count_append]; omega))
  have g16 := ProgStat.CX (hu (y2.headD 0) (fun w => by have := hy20 w; simp only [List.count_append]; omega))
    (hu r2_0 (fun w => by have := hr2 w; simp only [List.count_append]; omega))
    (hne (y2.headD 0) r2_0 (fun w => by have := hy20 w; have := hr2 w; simp only [List.count_append]; omega))
  have g17 := ProgStat.CX (hu (y3.headD 0) (fun w => by have := hy30 w; simp only [List.count_append]; omega))
    (hu r2_0 (fun w => by have := hr2 w; simp only [List.count_append]; omega))
    (hne (y3.headD 0) r2_0 (fun w => by have := hy30 w; have := hr2 w; simp only [List.count_append]; omega))
  exact (g1.append (g2.append (g3.append (g4.append (g5.append (g6.append (g7.append
    (g9.append (g10.append (g11.append (g12.append (g13.append (g14.append (g15.append (g16.append g17))))))))))))))).of_eq
    (by simp [Counts.add])

private theorem r4LinearNoR30_run_spec (y0r y1 y2 y3 u0_hi u1 g2 r3 : List Wire) (sgnM2 r5_0 r1_0 r2_0 : Wire)
    (hnd : (y0r ++ y1 ++ y2 ++ y3 ++ u0_hi ++ u1 ++ g2 ++ r3 ++ [sgnM2, r5_0, r1_0, r2_0]).Nodup)
    (hy0r : y0r.length = 63) (hy1 : y1.length = 64) (hy2 : y2.length = 64) (hy3 : y3.length = 64)
    (hu0 : u0_hi.length = 66) (hu1 : u1.length = 67) (hg2 : g2.length = 67) (hr3 : r3.length = 136)
    (s : State) (m : List Bool) :
    let base := OptSquare.r4LinearBase y0r y1 y2 y3 u0_hi u1 r3 r5_0 r1_0 r2_0
    let p := (base.take 7 ++ base.drop 8) ++
      OptSquare.r4LinearExt (y0r.headD 0) (y1.headD 0) (g2.headD 0) ((g2.drop 1).headD 0) ((r3.drop 3).headD 0) sgnM2
    let tgts := [u0_hi.headD 0, (u0_hi.drop 1).headD 0, u1.headD 0, (u1.drop 1).headD 0,
      (u1.drop 2).headD 0, (r3.drop 3).headD 0, sgnM2, r5_0, r1_0, r2_0]
    let out := run p m s
    out.phase = s.phase ∧
    out.basis (u0_hi.headD 0) = (s.basis (u0_hi.headD 0) ^^ s.basis (y0r.headD 0)) ∧
    out.basis ((u0_hi.drop 1).headD 0) = (s.basis ((u0_hi.drop 1).headD 0) ^^ s.basis ((y0r.drop 1).headD 0) ^^ s.basis (y2.headD 0)) ∧
    out.basis (u1.headD 0) = (s.basis (u1.headD 0) ^^ s.basis (y1.headD 0)) ∧
    out.basis ((u1.drop 1).headD 0) = (s.basis ((u1.drop 1).headD 0) ^^ s.basis ((y1.drop 1).headD 0)) ∧
    out.basis ((u1.drop 2).headD 0) = (s.basis ((u1.drop 2).headD 0) ^^ s.basis ((y1.drop 2).headD 0) ^^ s.basis (y3.headD 0)) ∧
    out.basis ((r3.drop 3).headD 0) = (s.basis ((r3.drop 3).headD 0) ^^ s.basis ((g2.drop 1).headD 0) ^^ s.basis (g2.headD 0) ^^ s.basis (y1.headD 0)) ∧
    out.basis sgnM2 = (s.basis sgnM2 ^^ s.basis (g2.headD 0) ^^ s.basis (y0r.headD 0) ^^ s.basis (y1.headD 0)) ∧
    out.basis r5_0 = (s.basis r5_0 ^^ s.basis (y3.headD 0)) ∧
    out.basis r1_0 = (!(s.basis r1_0) ^^ s.basis (y1.headD 0) ^^ s.basis (y2.headD 0) ^^ s.basis (y3.headD 0)) ∧
    out.basis r2_0 = (!(s.basis r2_0) ^^ s.basis (y1.headD 0) ^^ s.basis (y2.headD 0) ^^ s.basis (y3.headD 0)) ∧
    (∀ q, q ∉ tgts → out.basis q = s.basis q) := by
  dsimp only
  have hnd_b : (y0r ++ y1 ++ y2 ++ y3 ++ u0_hi ++ u1 ++ r3 ++ [r5_0, r1_0, r2_0]).Nodup :=
    nodup_of_count_le_local hnd (fun w => by simp only [List.count_append, W4_Toom4_Square.count_cons_eq, List.count_nil]; omega)
  have hnd_e : [y0r.headD 0, y1.headD 0, g2.headD 0, (g2.drop 1).headD 0, (r3.drop 3).headD 0, sgnM2].Nodup :=
    nodup_of_count_le_local hnd (fun w => by
      have ha := count_headD_at y0r 0 (by omega) w
      have hb := count_headD_at y1 0 (by omega) w
      have hc := l_count_first2_le g2 (by omega) w
      have hd := count_headD_at r3 3 (by omega) w
      simp only [List.drop_zero] at ha hb
      simp only [List.count_append, W4_Toom4_Square.count_cons_eq, List.count_nil] at ha hb hc hd ⊢; omega)
  -- Show `run (base.take 7 ++ base.drop 8) m1 s` = flip `r3.headD 0` on `run base m1 s`!
  have hr30_ne : ∀ w ∈ [y0r.headD 0, (y0r.drop 1).headD 0, y1.headD 0, (y1.drop 1).headD 0,
      (y1.drop 2).headD 0, y2.headD 0, y3.headD 0, u0_hi.headD 0, (u0_hi.drop 1).headD 0,
      u1.headD 0, (u1.drop 1).headD 0, (u1.drop 2).headD 0, r5_0, r1_0, r2_0], w ≠ r3.headD 0 := by
    intro w hw he; subst he
    have hcnt := List.nodup_iff_count.mp hnd_b (r3.headD 0)
    have h0 := count_headD_at r3 0 (by omega) (r3.headD 0)
    have ha := l_count_first2_le y0r (by omega) (r3.headD 0)
    have hb := l_count_first3_le y1 (by omega) (r3.headD 0)
    have hc := count_headD_at y2 0 (by omega) (r3.headD 0)
    have hd := count_headD_at y3 0 (by omega) (r3.headD 0)
    have he' := l_count_first2_le u0_hi (by omega) (r3.headD 0)
    have hf := l_count_first3_le u1 (by omega) (r3.headD 0)
    simp only [List.drop_zero, List.count_cons, beq_self_eq_true, ↓reduceIte, List.count_nil] at h0 hc hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    simp only [List.count_append, W4_Toom4_Square.count_cons_eq, List.count_nil] at hcnt ha hb hc hd he' hf
    rcases hw with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;>
      (simp only [h, beq_self_eq_true, ↓reduceIte] at ha hb hc hd he' hf h0 hcnt; omega)
  obtain ⟨m1, m2, hr⟩ := run_append2 _ _ m s; rw [hr]; clear hr
  have hbase_eq : ∀ q,
      (run ((OptSquare.r4LinearBase y0r y1 y2 y3 u0_hi u1 r3 r5_0 r1_0 r2_0).take 7 ++
        (OptSquare.r4LinearBase y0r y1 y2 y3 u0_hi u1 r3 r5_0 r1_0 r2_0).drop 8) m1 s).basis q =
      if q = r3.headD 0 then s.basis (r3.headD 0)
      else (run (OptSquare.r4LinearBase y0r y1 y2 y3 u0_hi u1 r3 r5_0 r1_0 r2_0) m1 s).basis q := by
    intro q
    have hflip : ∀ (w0 : Wire) (st : State) (p : Program),
        (∀ g ∈ p, ∀ w ∈ wires [g], w ≠ w0) →
        (∀ g ∈ p, ∀ a b c, g ≠ .measureX a b c) →
        run p [] ⟨st.phase, writeBit st.basis w0 (!st.basis w0)⟩ =
          ⟨(run p [] st).phase, writeBit (run p [] st).basis w0 (!(run p [] st).basis w0)⟩ := by
      intro w0 st p hp hnm
      induction p generalizing st with
      | nil => rfl
      | cons g gs ih =>
        have hg := hp g List.mem_cons_self
        have hgs : ∀ g' ∈ gs, ∀ w ∈ wires [g'], w ≠ w0 := fun g' hg' => hp g' (List.mem_cons_of_mem _ hg')
        have hnm_g := hnm g List.mem_cons_self
        have hnm_gs : ∀ g' ∈ gs, ∀ a b c, g' ≠ .measureX a b c := fun g' hg' => hnm g' (List.mem_cons_of_mem _ hg')
        cases g with
        | X t =>
          have ht : t ≠ w0 := hg t (by simp [wires, Instr.wires])
          have heq : (⟨st.phase, writeBit (writeBit st.basis w0 (!st.basis w0)) t
                (!(writeBit st.basis w0 (!st.basis w0) t))⟩ : State) =
              ⟨st.phase, writeBit (writeBit st.basis t (!st.basis t)) w0 (!(writeBit st.basis t (!st.basis t) w0))⟩ := by
            refine OptSquareCore.state_ext rfl (fun u => ?_)
            by_cases hu : u = t
            · subst hu; simp [writeBit, Function.update_apply, ht, ht.symm]
            · by_cases hr' : u = w0
              · subst hr'; simp [writeBit, Function.update_apply, ht, ht.symm]
              · simp [writeBit, Function.update_apply, hu, hr']
          change run gs [] _ = _
          rw [heq]; exact ih ⟨st.phase, writeBit st.basis t (!st.basis t)⟩ hgs hnm_gs
        | CX c t =>
          have hc : c ≠ w0 := hg c (by simp [wires, Instr.wires])
          have ht : t ≠ w0 := hg t (by simp [wires, Instr.wires])
          have heq : (⟨st.phase, writeBit (writeBit st.basis w0 (!st.basis w0)) t
                (writeBit st.basis w0 (!st.basis w0) t ^^
                 writeBit st.basis w0 (!st.basis w0) c)⟩ : State) =
              ⟨st.phase, writeBit (writeBit st.basis t (st.basis t ^^ st.basis c)) w0
                (!(writeBit st.basis t (st.basis t ^^ st.basis c) w0))⟩ := by
            refine OptSquareCore.state_ext rfl (fun u => ?_)
            by_cases hu : u = t
            · subst hu; simp [writeBit, Function.update_apply, ht, ht.symm, hc, hc.symm]
            · by_cases hr' : u = w0
              · subst hr'; simp [writeBit, Function.update_apply, ht, ht.symm]
              · simp [writeBit, Function.update_apply, hu, hr']
          change run gs [] _ = _
          rw [heq]; exact ih ⟨st.phase, writeBit st.basis t (st.basis t ^^ st.basis c)⟩ hgs hnm_gs
        | CCX a b t =>
          have ha : a ≠ w0 := hg a (by simp [wires, Instr.wires])
          have hb' : b ≠ w0 := hg b (by simp [wires, Instr.wires])
          have ht : t ≠ w0 := hg t (by simp [wires, Instr.wires])
          have heq : (⟨st.phase, writeBit (writeBit st.basis w0 (!st.basis w0)) t
                (writeBit st.basis w0 (!st.basis w0) t ^^
                 (writeBit st.basis w0 (!st.basis w0) a &&
                  writeBit st.basis w0 (!st.basis w0) b))⟩ : State) =
              ⟨st.phase, writeBit (writeBit st.basis t (st.basis t ^^ (st.basis a && st.basis b))) w0
                (!(writeBit st.basis t (st.basis t ^^ (st.basis a && st.basis b)) w0))⟩ := by
            refine OptSquareCore.state_ext rfl (fun u => ?_)
            by_cases hu : u = t
            · subst hu; simp [writeBit, Function.update_apply, ht, ht.symm, ha, ha.symm, hb', hb'.symm]
            · by_cases hr' : u = w0
              · subst hr'; simp [writeBit, Function.update_apply, ht, ht.symm]
              · simp [writeBit, Function.update_apply, hu, hr']
          change run gs [] _ = _
          rw [heq]; exact ih ⟨st.phase, writeBit st.basis t (st.basis t ^^ (st.basis a && st.basis b))⟩ hgs hnm_gs
        | measureX a b c => exact absurd rfl (hnm_g a b c)
    have hno_m1 : run ((OptSquare.r4LinearBase y0r y1 y2 y3 u0_hi u1 r3 r5_0 r1_0 r2_0).take 7 ++
        (OptSquare.r4LinearBase y0r y1 y2 y3 u0_hi u1 r3 r5_0 r1_0 r2_0).drop 8) m1 s =
        run ((OptSquare.r4LinearBase y0r y1 y2 y3 u0_hi u1 r3 r5_0 r1_0 r2_0).take 7 ++
        (OptSquare.r4LinearBase y0r y1 y2 y3 u0_hi u1 r3 r5_0 r1_0 r2_0).drop 8) [] s := by
      have hm0 : measurementCount ((OptSquare.r4LinearBase y0r y1 y2 y3 u0_hi u1 r3 r5_0 r1_0 r2_0).take 7 ++
        (OptSquare.r4LinearBase y0r y1 y2 y3 u0_hi u1 r3 r5_0 r1_0 r2_0).drop 8) = 0 := rfl
      rw [← run_take, hm0, List.take_zero]
    have hno_mb : run (OptSquare.r4LinearBase y0r y1 y2 y3 u0_hi u1 r3 r5_0 r1_0 r2_0) m1 s =
        run (OptSquare.r4LinearBase y0r y1 y2 y3 u0_hi u1 r3 r5_0 r1_0 r2_0) [] s := by
      have hm0 : measurementCount (OptSquare.r4LinearBase y0r y1 y2 y3 u0_hi u1 r3 r5_0 r1_0 r2_0) = 0 := rfl
      rw [← run_take, hm0, List.take_zero]
    rw [hno_m1, hno_mb]
    have hsp : OptSquare.r4LinearBase y0r y1 y2 y3 u0_hi u1 r3 r5_0 r1_0 r2_0 =
        (OptSquare.r4LinearBase y0r y1 y2 y3 u0_hi u1 r3 r5_0 r1_0 r2_0).take 7 ++
        [.X (r3.headD 0)] ++ (OptSquare.r4LinearBase y0r y1 y2 y3 u0_hi u1 r3 r5_0 r1_0 r2_0).drop 8 := rfl
    have hfl := hflip (r3.headD 0) (run ((OptSquare.r4LinearBase y0r y1 y2 y3 u0_hi u1 r3 r5_0 r1_0 r2_0).take 7) [] s)
      ((OptSquare.r4LinearBase y0r y1 y2 y3 u0_hi u1 r3 r5_0 r1_0 r2_0).drop 8)
      (fun g hg w hw => by
        unfold OptSquare.r4LinearBase at hg
        simp only [List.drop_succ_cons, List.drop_zero, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
        all_goals
          simp only [wires, Instr.wires, Finset.union_empty, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
            Finset.mem_insert, Finset.mem_singleton, List.toFinset_cons, List.toFinset_nil] at hw
          first
          | (rcases hw with hw|hw <;> (subst hw; exact hr30_ne _ (by simp)))
          | (subst hw; exact hr30_ne _ (by simp)))
      (fun g hg a b c h => by
        unfold OptSquare.r4LinearBase at hg
        simp only [List.drop_succ_cons, List.drop_zero, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases h)
    have hb_eq : run (OptSquare.r4LinearBase y0r y1 y2 y3 u0_hi u1 r3 r5_0 r1_0 r2_0) [] s =
        ⟨(run ((OptSquare.r4LinearBase y0r y1 y2 y3 u0_hi u1 r3 r5_0 r1_0 r2_0).take 7 ++
          (OptSquare.r4LinearBase y0r y1 y2 y3 u0_hi u1 r3 r5_0 r1_0 r2_0).drop 8) [] s).phase,
         writeBit (run ((OptSquare.r4LinearBase y0r y1 y2 y3 u0_hi u1 r3 r5_0 r1_0 r2_0).take 7 ++
          (OptSquare.r4LinearBase y0r y1 y2 y3 u0_hi u1 r3 r5_0 r1_0 r2_0).drop 8) [] s).basis
          (r3.headD 0)
          (!(run ((OptSquare.r4LinearBase y0r y1 y2 y3 u0_hi u1 r3 r5_0 r1_0 r2_0).take 7 ++
          (OptSquare.r4LinearBase y0r y1 y2 y3 u0_hi u1 r3 r5_0 r1_0 r2_0).drop 8) [] s).basis (r3.headD 0))⟩ := by
      conv_lhs => rw [hsp]
      rw [run_append, run_append, run_append]
      simpa only [List.take_nil, List.drop_nil] using hfl
    have hph : (run ((OptSquare.r4LinearBase y0r y1 y2 y3 u0_hi u1 r3 r5_0 r1_0 r2_0).take 7 ++
        (OptSquare.r4LinearBase y0r y1 y2 y3 u0_hi u1 r3 r5_0 r1_0 r2_0).drop 8) [] s).basis (r3.headD 0) = s.basis (r3.headD 0) := by
      have hrb := ECDSAAdd.Entrant.OptSquare.r4LinearBase_run_spec y0r y1 y2 y3 u0_hi u1 r3 r5_0 r1_0 r2_0 hnd_b hy0r hy1 hy2 hy3 hu0 hu1 hr3 s []
      have h1 := congrArg (fun st => st.basis (r3.headD 0)) hb_eq
      dsimp only at h1; rw [writeBit_self] at h1
      rw [hrb.2.2.2.2.2.2.1] at h1
      cases h1' : (run ((OptSquare.r4LinearBase y0r y1 y2 y3 u0_hi u1 r3 r5_0 r1_0 r2_0).take 7 ++
        (OptSquare.r4LinearBase y0r y1 y2 y3 u0_hi u1 r3 r5_0 r1_0 r2_0).drop 8) [] s).basis (r3.headD 0) <;>
        cases h2' : s.basis (r3.headD 0) <;>
        rw [h1', h2'] at h1 <;> cases h1
    by_cases hq : q = r3.headD 0
    · subst hq; exact (by simpa only [↓reduceIte] using hph)
    · simp only [hq, ↓reduceIte]; rw [hb_eq]; dsimp only; rw [writeBit_of_ne _ _ hq]
  have hrb := ECDSAAdd.Entrant.OptSquare.r4LinearBase_run_spec y0r y1 y2 y3 u0_hi u1 r3 r5_0 r1_0 r2_0 hnd_b hy0r hy1 hy2 hy3 hu0 hu1 hr3 s m1
  dsimp only at hrb
  set s1 := run ((OptSquare.r4LinearBase y0r y1 y2 y3 u0_hi u1 r3 r5_0 r1_0 r2_0).take 7 ++
    (OptSquare.r4LinearBase y0r y1 y2 y3 u0_hi u1 r3 r5_0 r1_0 r2_0).drop 8) m1 s
  have hs1_ph : s1.phase = s.phase := rfl
  have he := ECDSAAdd.Entrant.OptSquare.r4LinearExt_run_spec (y0r.headD 0) (y1.headD 0) (g2.headD 0) ((g2.drop 1).headD 0) ((r3.drop 3).headD 0) sgnM2 hnd_e s1 m2
  dsimp only at he
  set tgtsB := [u0_hi.headD 0, (u0_hi.drop 1).headD 0, u1.headD 0, (u1.drop 1).headD 0,
    (u1.drop 2).headD 0, (r3.drop 3).headD 0, sgnM2, r5_0, r1_0, r2_0]
  have hne_r30_of : ∀ u, (u = u0_hi.headD 0 ∨ u = (u0_hi.drop 1).headD 0 ∨ u = u1.headD 0 ∨
      u = (u1.drop 1).headD 0 ∨ u = (u1.drop 2).headD 0 ∨ u = r5_0 ∨ u = r1_0 ∨ u = r2_0) →
      u ≠ r3.headD 0 := fun u hu => hr30_ne u (by simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto)
  have hnotB : ∀ u, (u = y0r.headD 0 ∨ u = y1.headD 0 ∨ u = g2.headD 0 ∨ u = (g2.drop 1).headD 0 ∨
      u = (r3.drop 3).headD 0 ∨ u = sgnM2) →
      u ∉ [u0_hi.headD 0, (u0_hi.drop 1).headD 0, u1.headD 0, (u1.drop 1).headD 0,
        (u1.drop 2).headD 0, r3.headD 0, r5_0, r1_0, r2_0] := fun u hu hm => by
    have hc := List.nodup_iff_count.mp hnd u
    have ha := count_headD_at y0r 0 (by omega) u
    have hb' := count_headD_at y1 0 (by omega) u
    have hc' := l_count_first2_le g2 (by omega) u
    have hd0 := count_headD_at r3 0 (by omega) u
    have hr3_03 : ([r3.headD 0] : List Wire).count u + ([(r3.drop 3).headD 0] : List Wire).count u ≤ r3.count u := by
      rcases r3 with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rs⟩⟩⟩⟩ <;> try (simp at hr3)
      simp only [List.headD_cons, List.drop_succ_cons, List.drop_zero, W4_Toom4_Square.count_cons_eq, List.count_nil]; omega
    have hu0t := l_count_first2_le u0_hi (by omega) u
    have hu1t := l_count_first3_le u1 (by omega) u
    have hpos := List.count_pos_iff.mpr hm
    simp only [List.drop_zero] at ha hb' hd0
    simp only [List.count_append, W4_Toom4_Square.count_cons_eq, List.count_nil] at hc ha hb' hc' hr3_03 hu0t hu1t hd0 hpos
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl <;>
      (simp only [beq_self_eq_true, ↓reduceIte] at ha hb' hc' hr3_03 hc; omega)
  have hne_ext : ∀ u, (u = u0_hi.headD 0 ∨ u = (u0_hi.drop 1).headD 0 ∨ u = u1.headD 0 ∨
      u = (u1.drop 1).headD 0 ∨ u = (u1.drop 2).headD 0 ∨ u = r5_0 ∨ u = r1_0 ∨ u = r2_0) →
      u ≠ (r3.drop 3).headD 0 ∧ u ≠ sgnM2 := fun u hu => by
    constructor
    · intro h; exact hnotB u (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto)
    · intro h; exact hnotB u (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto)
  have hs1_val : ∀ u, u ≠ r3.headD 0 → s1.basis u = (run (OptSquare.r4LinearBase y0r y1 y2 y3 u0_hi u1 r3 r5_0 r1_0 r2_0) m1 s).basis u :=
    fun u hu => by have := hbase_eq u; simpa only [hu, ↓reduceIte] using this
  have hs1_r33 : s1.basis ((r3.drop 3).headD 0) = s.basis ((r3.drop 3).headD 0) := by
    rw [hs1_val _ (fun he => hnotB _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) (by rw [he]; simp))]
    exact hrb.2.2.2.2.2.2.2.2.2.2 _ (hnotB _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  have hs1_sgn : s1.basis sgnM2 = s.basis sgnM2 := by
    rw [hs1_val _ (fun he => hnotB _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) (by rw [he]; simp))]
    exact hrb.2.2.2.2.2.2.2.2.2.2 _ (hnotB _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
  have hs1_g21 : s1.basis ((g2.drop 1).headD 0) = s.basis ((g2.drop 1).headD 0) := by
    rw [hs1_val _ (fun he => hnotB _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (by rw [he]; simp))]
    exact hrb.2.2.2.2.2.2.2.2.2.2 _ (hnotB _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have hs1_g20 : s1.basis (g2.headD 0) = s.basis (g2.headD 0) := by
    rw [hs1_val _ (fun he => hnotB _ (Or.inr (Or.inr (Or.inl rfl))) (by rw [he]; simp))]
    exact hrb.2.2.2.2.2.2.2.2.2.2 _ (hnotB _ (Or.inr (Or.inr (Or.inl rfl))))
  have hs1_y00 : s1.basis (y0r.headD 0) = s.basis (y0r.headD 0) := by
    rw [hs1_val _ (fun he => hnotB _ (Or.inl rfl) (by rw [he]; simp))]
    exact hrb.2.2.2.2.2.2.2.2.2.2 _ (hnotB _ (Or.inl rfl))
  have hs1_y10 : s1.basis (y1.headD 0) = s.basis (y1.headD 0) := by
    rw [hs1_val _ (fun he => hnotB _ (Or.inr (Or.inl rfl)) (by rw [he]; simp))]
    exact hrb.2.2.2.2.2.2.2.2.2.2 _ (hnotB _ (Or.inr (Or.inl rfl)))
  refine ⟨he.1.trans hs1_ph, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [he.2.2.2 _ (hne_ext _ (by tauto)).1 (hne_ext _ (by tauto)).2, hs1_val _ (hne_r30_of _ (by tauto)), hrb.2.1]
  · rw [he.2.2.2 _ (hne_ext _ (by tauto)).1 (hne_ext _ (by tauto)).2, hs1_val _ (hne_r30_of _ (by tauto)), hrb.2.2.1]
  · rw [he.2.2.2 _ (hne_ext _ (by tauto)).1 (hne_ext _ (by tauto)).2, hs1_val _ (hne_r30_of _ (by tauto)), hrb.2.2.2.1]
  · rw [he.2.2.2 _ (hne_ext _ (by tauto)).1 (hne_ext _ (by tauto)).2, hs1_val _ (hne_r30_of _ (by tauto)), hrb.2.2.2.2.1]
  · rw [he.2.2.2 _ (hne_ext _ (by tauto)).1 (hne_ext _ (by tauto)).2, hs1_val _ (hne_r30_of _ (by tauto)), hrb.2.2.2.2.2.1]
  · rw [he.2.1, hs1_r33, hs1_g21, hs1_g20, hs1_y10]
  · rw [he.2.2.1, hs1_sgn, hs1_g20, hs1_y00, hs1_y10]
  · rw [he.2.2.2 _ (hne_ext _ (by tauto)).1 (hne_ext _ (by tauto)).2, hs1_val _ (hne_r30_of _ (by tauto)), hrb.2.2.2.2.2.2.2.1]
  · rw [he.2.2.2 _ (hne_ext _ (by tauto)).1 (hne_ext _ (by tauto)).2, hs1_val _ (hne_r30_of _ (by tauto)), hrb.2.2.2.2.2.2.2.2.1]
  · rw [he.2.2.2 _ (hne_ext _ (by tauto)).1 (hne_ext _ (by tauto)).2, hs1_val _ (hne_r30_of _ (by tauto)), hrb.2.2.2.2.2.2.2.2.2.1]
  · intro q hq
    simp only [tgtsB, List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    rw [he.2.2.2 q hq.2.2.2.2.2.1 hq.2.2.2.2.2.2.1]
    by_cases hr' : q = r3.headD 0
    · rw [hr']; have := hbase_eq (r3.headD 0); simpa only [↓reduceIte] using this
    · rw [hs1_val q hr']
      exact hrb.2.2.2.2.2.2.2.2.2.2 q (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1, hr', hq.2.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2.2⟩)

private theorem r4LinearExt_stat_local {U : List Wire} (y0r_0 y1_0 g2_0 g2_1 r3_3 sgnM2 : Wire)
    (hctx : CtxOK U [y0r_0, y1_0, g2_0, g2_1, r3_3, sgnM2]) :
    ProgStat U (OptSquare.r4LinearExt y0r_0 y1_0 g2_0 g2_1 r3_3 sgnM2) ⟨0, 0, 6⟩ := by
  unfold OptSquare.r4LinearExt
  have hmem : ∀ w ∈ [y0r_0, y1_0, g2_0, g2_1, r3_3, sgnM2], w ∈ U := fun w hw => hctx.sub w hw
  have hnd := hctx.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨_, _, _, _, hy0s⟩, ⟨_, _, hy1r, hy1s⟩, ⟨_, hg0r, hg0s⟩, ⟨hg1r, _⟩, _⟩ := hnd
  exact ((ProgStat.CX (hmem g2_1 (by simp)) (hmem r3_3 (by simp)) hg1r).append
    ((ProgStat.CX (hmem g2_0 (by simp)) (hmem r3_3 (by simp)) hg0r).append
    ((ProgStat.CX (hmem y1_0 (by simp)) (hmem r3_3 (by simp)) hy1r).append
    ((ProgStat.CX (hmem g2_0 (by simp)) (hmem sgnM2 (by simp)) hg0s).append
    ((ProgStat.CX (hmem y0r_0 (by simp)) (hmem sgnM2 (by simp)) hy0s).append
     (ProgStat.CX (hmem y1_0 (by simp)) (hmem sgnM2 (by simp)) hy1s)))))).of_eq rfl

def r4Free27Cnt : Counts :=
  (⟨0, 0, 22⟩ : Counts).add (OptSquare.partialUncomputeAddOop0TCnt 36 38 39)

def r4Restore27Cnt : Counts :=
  (OptSquare.partialRecomputeAddOopCnt 36 38 39).add ⟨0, 0, 22⟩

def r4SqWrapMakeR34Cnt : Counts :=
  (r4Free27Cnt.add negR4BodyMakeCnt).add r4Restore27Cnt

def r4SqWrapClearR34Cnt : Counts :=
  (r4Free27Cnt.add negR4BodyClearCnt).add r4Restore27Cnt

def makeR34R34Cnt : Counts :=
  ((((((((addShiftedOopCnt 63 64 1 66).add (addShiftedOopCnt 64 64 2 67)).add
    (addOutOfPlaceCnt 66 67 67)).add negR3BodyMakeCnt).add
    (uncomputeAddOop0TCnt 66 67 67)).add (oddAbsDiffHalfMakeCnt 66 67 67)).add
    r4SqWrapMakeR34Cnt).add (oddAbsDiffHalfClearCnt 66 67 67)).add
    (uncomputeAddShiftedOop0TCnt 64 64 2 67) |>.add (uncomputeAddShiftedOop0TCnt 63 64 1 66)

def clearR43R34Cnt : Counts :=
  ((((((((addShiftedOopCnt 63 64 1 66).add (addShiftedOopCnt 64 64 2 67)).add
    (oddAbsDiffHalfMakeCnt 66 67 67)).add r4SqWrapClearR34Cnt).add
    (oddAbsDiffHalfClearCnt 66 67 67)).add (addOutOfPlaceCnt 66 67 67)).add
    negR3BodyClearCnt).add (uncomputeAddOop0TCnt 66 67 67)).add
    (uncomputeAddShiftedOop0TCnt 64 64 2 67) |>.add (uncomputeAddShiftedOop0TCnt 63 64 1 66)

def toom4LeavesMakeR34Cnt (pLen : Nat) : Counts :=
  ((((OptSquare.makeR21OptCnt (594 + pLen)).add OptSquare.makeR5OptCnt).add
    OptSquare.makeR6OptCnt).add makeR34R34Cnt).add (directSquareMakeCnt 63 125 true)

def toom4LeavesClearR34Cnt (pLen : Nat) : Counts :=
  ((((pairedClearCnt 63 125 true).add clearR43R34Cnt).add
    OptSquare.clearR6OptCnt).add OptSquare.clearR5OptCnt).add (OptSquare.clearR12OptCnt (594 + pLen))

private theorem r4SqWrapMakeR34_stat {U : List Wire} (y0r y1 y2 y3 u0_hi u1 g2 r3 r4 scExtra : List Wire)
    (sgnM2 r5_0 r5_1 r1_0 r1_1 r2_0 r2_1 : Wire)
    (hctx : CtxOK U (y0r ++ y1 ++ y2 ++ y3 ++ u0_hi ++ u1 ++ g2 ++ r3 ++ r4 ++ scExtra ++ [sgnM2, r5_0, r5_1, r1_0, r1_1, r2_0, r2_1]))
    (hy0r : y0r.length = 63) (hy1 : y1.length = 64) (hy2 : y2.length = 64) (hy3 : y3.length = 64)
    (hu0 : u0_hi.length = 66) (hu1 : u1.length = 67) (hg2 : g2.length = 67)
    (hr3 : r3.length = 136) (hr4 : r4.length = 135) (hse : scExtra.length = 9) :
    ProgStat U (r4SqWrapMakeR34 y0r y1 y2 y3 u0_hi u1 g2 r3 r4 scExtra sgnM2 r5_0 r5_1 r1_0 r1_1 r2_0 r2_1)
      r4SqWrapMakeR34Cnt := by
  unfold r4SqWrapMakeR34 r4SqWrapMakeR34Cnt r4FreeProg27 r4RestoreProg27 r4Free27Cnt r4Restore27Cnt r4PoolOf27; dsimp only
  have hc_base : CtxOK U (y0r ++ y1 ++ y2 ++ y3 ++ u0_hi ++ u1 ++ r3 ++ [r5_0, r1_0, r2_0]) :=
    CtxOK.of_count_le hctx (fun w => by simp only [List.count_append, W4_Toom4_Square.count_cons_eq, List.count_nil]; omega)
  have hc_ext : CtxOK U [y0r.headD 0, y1.headD 0, g2.headD 0, (g2.drop 1).headD 0, (r3.drop 3).headD 0, sgnM2] :=
    CtxOK.of_count_le hctx (fun w => by
      have _a := count_headD_at y0r 0 (by omega) w; have _b := count_headD_at y1 0 (by omega) w
      have _c := l_count_first2_le g2 (by omega) w; have _d := count_headD_at r3 3 (by omega) w
      simp only [List.drop_zero] at _a _b
      simp only [List.count_append, W4_Toom4_Square.count_cons_eq, List.count_nil] at _a _b _c _d ⊢; omega)
  have hc_pu : CtxOK U (y0r.drop 27 ++ y2.drop 26 ++ u0_hi.drop 27) :=
    CtxOK.of_count_le hctx (fun w => by
      have h1 := W4_Toom4_Square.count_drop_le y0r 27 w; have h2 := W4_Toom4_Square.count_drop_le y2 26 w
      have h3 := W4_Toom4_Square.count_drop_le u0_hi 27 w; simp only [List.count_append]; omega)
  have hc_body : CtxOK U (g2 ++ r4.drop 3 ++ [(r4.drop 1).headD 0] ++
      (scExtra ++ [r4.headD 0, (r4.drop 2).headD 0] ++ u0_hi.take 2 ++ u1.take 3 ++ r3.take 4 ++
        [sgnM2, r5_0, r5_1, r1_0, r1_1, r2_0, r2_1] ++ u0_hi.drop 28)) :=
    CtxOK.of_count_le hctx (fun w => by
      have h1 := l_count_r4_02_d3 r4 hr4 w; have h2 := l_count_u0_hi_pool27 u0_hi hu0 w
      have h3 := W4_Toom4_Square.count_take_le u1 3 w; have h4 := W4_Toom4_Square.count_take_le r3 4 w
      simp only [List.count_append, W4_Toom4_Square.count_cons_eq, List.count_nil] at h1 h2 h3 h4 ⊢; omega)
  have hbase := r4LinearBaseNoR30_stat y0r y1 y2 y3 u0_hi u1 r3 r5_0 r1_0 r2_0 hc_base hy0r hy1 hy2 hy3 hu0 hu1 hr3
  have hext := r4LinearExt_stat_local _ _ _ _ _ _ hc_ext
  have hlin := (hbase.append hext).of_eq (by decide : (⟨0, 0, 16⟩ : Counts).add ⟨0, 0, 6⟩ = ⟨0, 0, 22⟩)
  have hpu := ECDSAAdd.Entrant.OptSquare.partialUncomputeAddOop0T_stat (y0r.drop 27) (y2.drop 26) (u0_hi.drop 27) (by simp [hu0]) hc_pu
  have hpr := ECDSAAdd.Entrant.OptSquare.partialRecomputeAddOop_stat (y0r.drop 27) (y2.drop 26) (u0_hi.drop 27) (by simp [hu0]) hc_pu
  have hbd := negR4BodyMake_stat g2 (r4.drop 3) ((r4.drop 1).headD 0) _ hc_body hg2 (by simp [hr4])
    (by simp [List.length_append, List.length_cons, List.length_nil, List.length_take, List.length_drop, hse, hu0, hu1, hr3])
  simp only [List.length_drop, hy0r, hy2, hu0] at hpu hpr
  have htail := (hpr.append hbase).append hext
  have hraw := ((hlin.append hpu).append hbd).append htail
  rw [show (63 - 27 : Nat) = 36 by omega, show (64 - 26 : Nat) = 38 by omega, show (66 - 27 : Nat) = 39 by omega] at hraw
  exact hraw.of_eq (by simp only [r4Free27Cnt, r4Restore27Cnt, Counts.add])

private theorem r4SqWrapClearR34_stat {U : List Wire} (y0r y1 y2 y3 u0_hi u1 g2 r3 r4 scExtra : List Wire)
    (sgnM2 r5_0 r5_1 r1_0 r1_1 r2_0 r2_1 : Wire)
    (hctx : CtxOK U (y0r ++ y1 ++ y2 ++ y3 ++ u0_hi ++ u1 ++ g2 ++ r3 ++ r4 ++ scExtra ++ [sgnM2, r5_0, r5_1, r1_0, r1_1, r2_0, r2_1]))
    (hy0r : y0r.length = 63) (hy1 : y1.length = 64) (hy2 : y2.length = 64) (hy3 : y3.length = 64)
    (hu0 : u0_hi.length = 66) (hu1 : u1.length = 67) (hg2 : g2.length = 67)
    (hr3 : r3.length = 136) (hr4 : r4.length = 135) (hse : scExtra.length = 9) :
    ProgStat U (r4SqWrapClearR34 y0r y1 y2 y3 u0_hi u1 g2 r3 r4 scExtra sgnM2 r5_0 r5_1 r1_0 r1_1 r2_0 r2_1)
      r4SqWrapClearR34Cnt := by
  unfold r4SqWrapClearR34 r4SqWrapClearR34Cnt r4FreeProg27 r4RestoreProg27 r4Free27Cnt r4Restore27Cnt r4PoolOf27; dsimp only
  have hc_base : CtxOK U (y0r ++ y1 ++ y2 ++ y3 ++ u0_hi ++ u1 ++ r3 ++ [r5_0, r1_0, r2_0]) :=
    CtxOK.of_count_le hctx (fun w => by simp only [List.count_append, W4_Toom4_Square.count_cons_eq, List.count_nil]; omega)
  have hc_ext : CtxOK U [y0r.headD 0, y1.headD 0, g2.headD 0, (g2.drop 1).headD 0, (r3.drop 3).headD 0, sgnM2] :=
    CtxOK.of_count_le hctx (fun w => by
      have _a := count_headD_at y0r 0 (by omega) w; have _b := count_headD_at y1 0 (by omega) w
      have _c := l_count_first2_le g2 (by omega) w; have _d := count_headD_at r3 3 (by omega) w
      simp only [List.drop_zero] at _a _b
      simp only [List.count_append, W4_Toom4_Square.count_cons_eq, List.count_nil] at _a _b _c _d ⊢; omega)
  have hc_pu : CtxOK U (y0r.drop 27 ++ y2.drop 26 ++ u0_hi.drop 27) :=
    CtxOK.of_count_le hctx (fun w => by
      have h1 := W4_Toom4_Square.count_drop_le y0r 27 w; have h2 := W4_Toom4_Square.count_drop_le y2 26 w
      have h3 := W4_Toom4_Square.count_drop_le u0_hi 27 w; simp only [List.count_append]; omega)
  have hc_body : CtxOK U (g2 ++ r4.drop 3 ++ [(r4.drop 1).headD 0] ++
      (scExtra ++ [r4.headD 0, (r4.drop 2).headD 0] ++ u0_hi.take 2 ++ u1.take 3 ++ r3.take 4 ++
        [sgnM2, r5_0, r5_1, r1_0, r1_1, r2_0, r2_1] ++ u0_hi.drop 28)) :=
    CtxOK.of_count_le hctx (fun w => by
      have h1 := l_count_r4_02_d3 r4 hr4 w; have h2 := l_count_u0_hi_pool27 u0_hi hu0 w
      have h3 := W4_Toom4_Square.count_take_le u1 3 w; have h4 := W4_Toom4_Square.count_take_le r3 4 w
      simp only [List.count_append, W4_Toom4_Square.count_cons_eq, List.count_nil] at h1 h2 h3 h4 ⊢; omega)
  have hbase := r4LinearBaseNoR30_stat y0r y1 y2 y3 u0_hi u1 r3 r5_0 r1_0 r2_0 hc_base hy0r hy1 hy2 hy3 hu0 hu1 hr3
  have hext := r4LinearExt_stat_local _ _ _ _ _ _ hc_ext
  have hlin := (hbase.append hext).of_eq (by decide : (⟨0, 0, 16⟩ : Counts).add ⟨0, 0, 6⟩ = ⟨0, 0, 22⟩)
  have hpu := ECDSAAdd.Entrant.OptSquare.partialUncomputeAddOop0T_stat (y0r.drop 27) (y2.drop 26) (u0_hi.drop 27) (by simp [hu0]) hc_pu
  have hpr := ECDSAAdd.Entrant.OptSquare.partialRecomputeAddOop_stat (y0r.drop 27) (y2.drop 26) (u0_hi.drop 27) (by simp [hu0]) hc_pu
  have hbd := negR4BodyClear_stat g2 (r4.drop 3) ((r4.drop 1).headD 0) _ hc_body hg2 (by simp [hr4])
    (by simp [List.length_append, List.length_cons, List.length_nil, List.length_take, List.length_drop, hse, hu0, hu1, hr3])
  simp only [List.length_drop, hy0r, hy2, hu0] at hpu hpr
  have htail := (hpr.append hbase).append hext
  have hraw := ((hlin.append hpu).append hbd).append htail
  rw [show (63 - 27 : Nat) = 36 by omega, show (64 - 26 : Nat) = 38 by omega, show (66 - 27 : Nat) = 39 by omega] at hraw
  exact hraw.of_eq (by simp only [r4Free27Cnt, r4Restore27Cnt, Counts.add])

private theorem r4FreeProg27_spec (y0r y1 y2 y3 u0_hi u1 g2 r3 r4 scExtra : List Wire)
    (sgnM2 r5_0 r5_1 r1_0 r1_1 r2_0 r2_1 : Wire)
    (hnd : (y0r ++ y1 ++ y2 ++ y3 ++ u0_hi ++ u1 ++ g2 ++ r3 ++ r4 ++ scExtra ++ [sgnM2, r5_0, r5_1, r1_0, r1_1, r2_0, r2_1]).Nodup)
    (hy0r : y0r.length = 63) (hy1 : y1.length = 64) (hy2 : y2.length = 64) (hy3 : y3.length = 64)
    (hu0 : u0_hi.length = 66) (hu1 : u1.length = 67) (hg2 : g2.length = 67)
    (hr3 : r3.length = 136) (hr4 : r4.length = 135) (hse : scExtra.length = 9)
    (s : State) (m : List Bool)
    (hu0_v : regValue u0_hi s.basis = regValue y0r s.basis + 2 * regValue y2 s.basis)
    (hu1_v : regValue u1 s.basis = regValue y1 s.basis + 4 * regValue y3 s.basis)
    (hr3_0 : s.basis (r3.headD 0) = false) (hr3_1 : s.basis ((r3.drop 1).headD 0) = false) (hr3_2 : s.basis ((r3.drop 2).headD 0) = false)
    (hr3_3 : s.basis ((r3.drop 3).headD 0) = (s.basis ((g2.drop 1).headD 0) ^^ s.basis (g2.headD 0) ^^ s.basis (y1.headD 0)))
    (hsgn : s.basis sgnM2 = (s.basis (g2.headD 0) ^^ s.basis (y0r.headD 0) ^^ s.basis (y1.headD 0)))
    (hr5_0 : s.basis r5_0 = s.basis (y3.headD 0)) (hr5_1 : s.basis r5_1 = false)
    (hr1_0 : s.basis r1_0 = !(s.basis (y1.headD 0) ^^ s.basis (y2.headD 0) ^^ s.basis (y3.headD 0))) (hr1_1 : s.basis r1_1 = false)
    (hr2_0 : s.basis r2_0 = !(s.basis (y1.headD 0) ^^ s.basis (y2.headD 0) ^^ s.basis (y3.headD 0))) (hr2_1 : s.basis r2_1 = false)
    (hse0 : AllZero scExtra s.basis) :
    let out := run (r4FreeProg27 y0r y1 y2 y3 u0_hi u1 g2 r3 sgnM2 r5_0 r1_0 r2_0) m s
    let tgts := [u0_hi.headD 0, (u0_hi.drop 1).headD 0, u1.headD 0, (u1.drop 1).headD 0,
      (u1.drop 2).headD 0, (r3.drop 3).headD 0, sgnM2, r5_0, r1_0, r2_0]
    let cin := decide (2 ^ 26 ≤ regValue (y0r.drop 1) s.basis % 2 ^ 26 + regValue y2 s.basis % 2 ^ 26)
    out.phase = s.phase ∧
    AllZero (scExtra ++ u0_hi.take 2 ++ u1.take 3 ++ r3.take 4 ++
      [sgnM2, r5_0, r5_1, r1_0, r1_1, r2_0, r2_1] ++ u0_hi.drop 28) out.basis ∧
    out.basis ((u0_hi.drop 27).headD 0) = cin ∧
    ∀ q, q ∉ tgts ++ u0_hi.drop 27 → out.basis q = s.basis q := by
  dsimp only; unfold r4FreeProg27; dsimp only
  obtain ⟨m1, m2, hr⟩ := run_append2 _ _ m s; rw [hr]; clear hr
  have hnd_lin : (y0r ++ y1 ++ y2 ++ y3 ++ u0_hi ++ u1 ++ g2 ++ r3 ++ [sgnM2, r5_0, r1_0, r2_0]).Nodup :=
    nodup_of_count_le_local hnd (fun w => by simp only [List.count_append, W4_Toom4_Square.count_cons_eq, List.count_nil]; omega)
  set s1 := run _ m1 s
  obtain ⟨hp1, hb_u00, hb_u01, hb_u10, hb_u11, hb_u12, hb_r33, hb_sgn, hb_r50, hb_r10, hb_r20, hfr1⟩ :=
    r4LinearNoR30_run_spec y0r y1 y2 y3 u0_hi u1 g2 r3 sgnM2 r5_0 r1_0 r2_0 hnd_lin hy0r hy1 hy2 hy3 hu0 hu1 hg2 hr3 s m1
  set tgts := [u0_hi.headD 0, (u0_hi.drop 1).headD 0, u1.headD 0, (u1.drop 1).headD 0,
    (u1.drop 2).headD 0, (r3.drop 3).headD 0, sgnM2, r5_0, r1_0, r2_0]
  have htgts_cnt : ∀ w, tgts.count w ≤ (u0_hi.take 2).count w + (u1.take 3).count w +
      (r3.take 4).count w + ([sgnM2, r5_0, r1_0, r2_0] : List Wire).count w := by
    intro w
    have hu0_2 : u0_hi.take 2 = [u0_hi.headD 0, (u0_hi.drop 1).headD 0] := by
      rcases u0_hi with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> try (simp at hu0)
      rfl
    have hu1_3 : u1.take 3 = [u1.headD 0, (u1.drop 1).headD 0, (u1.drop 2).headD 0] := by
      rcases u1 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> try (simp at hu1)
      rfl
    have hr3_4 : r3.take 4 = [r3.headD 0, (r3.drop 1).headD 0, (r3.drop 2).headD 0, (r3.drop 3).headD 0] := by
      rcases r3 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ <;> try (simp at hr3)
      rfl
    rw [hu0_2, hu1_3, hr3_4]; simp only [tgts, W4_Toom4_Square.count_cons_eq, List.count_nil]; omega
  have hdisj_pu : ∀ q ∈ y0r.drop 27 ++ y2.drop 26 ++ u0_hi.drop 27, q ∉ tgts := fun q hq hm => by
    have hc := List.nodup_iff_count.mp hnd q; have ht := htgts_cnt q
    have hu0s : (u0_hi.take 2).count q + (u0_hi.drop 27).count q ≤ u0_hi.count q := by
      have h1 := l_count_take_drop u0_hi 2 q
      have h2 : (u0_hi.drop 27).count q ≤ (u0_hi.drop 2).count q := by
        rw [show (27 : Nat) = 2 + 25 by omega, ← List.drop_drop]; exact W4_Toom4_Square.count_drop_le _ 25 q
      omega
    have hy0 := W4_Toom4_Square.count_drop_le y0r 27 q; have hy2d := W4_Toom4_Square.count_drop_le y2 26 q
    have hu1t := W4_Toom4_Square.count_take_le u1 3 q; have hr3t := W4_Toom4_Square.count_take_le r3 4 q
    have hp1' := List.count_pos_iff.mpr hq; have hp2' := List.count_pos_iff.mpr hm
    simp only [List.count_append, W4_Toom4_Square.count_cons_eq, List.count_nil] at hc ht hp1' hp2'; omega
  have hnd_pu : (y0r.drop 27 ++ y2.drop 26 ++ u0_hi.drop 27).Nodup :=
    nodup_of_count_le_local hnd (fun w => by
      have h1 := W4_Toom4_Square.count_drop_le y0r 27 w; have h2 := W4_Toom4_Square.count_drop_le y2 26 w
      have h3 := W4_Toom4_Square.count_drop_le u0_hi 27 w; simp only [List.count_append]; omega)
  have hu0_d1 : regValue (u0_hi.drop 1) s.basis = (regValue (y0r.drop 1) s.basis + regValue y2 s.basis) % 2 ^ (u0_hi.drop 1).length := by
    rw [regValue_drop_eq, regValue_drop_eq, hu0_v, List.length_drop, hu0, Nat.pow_one]
    have hlt1 : regValue y0r s.basis < 2 ^ 63 := by simpa [hy0r] using regValue_lt y0r s.basis
    have hlt2 : regValue y2 s.basis < 2 ^ 64 := by simpa [hy2] using regValue_lt y2 s.basis
    rw [show (regValue y0r s.basis + 2 * regValue y2 s.basis) / 2 = regValue y0r s.basis / 2 + regValue y2 s.basis by omega,
        Nat.mod_eq_of_lt (by omega)]
  have hs1_val : regValue (u0_hi.drop 27) s1.basis =
      (regValue (y0r.drop 27) s1.basis + regValue (y2.drop 26) s1.basis +
        (decide (2 ^ 26 ≤ regValue (y0r.drop 1) s.basis % 2 ^ 26 + regValue y2 s.basis % 2 ^ 26)).toNat) % 2 ^ (u0_hi.drop 27).length := by
    rw [regValue_congr (u0_hi.drop 27) _ s.basis (fun q hq => hfr1 q (hdisj_pu q (by simp [hq]))),
        regValue_congr (y0r.drop 27) _ s.basis (fun q hq => hfr1 q (hdisj_pu q (by simp [hq]))),
        regValue_congr (y2.drop 26) _ s.basis (fun q hq => hfr1 q (hdisj_pu q (by simp [hq])))]
    have h := ECDSAAdd.Entrant.OptSquare.regValue_drop_add_carry (y0r.drop 1) y2 (u0_hi.drop 1) 26 s.basis (by simp [hu0]) hu0_d1
    simpa only [List.drop_drop] using h
  have hpu := ECDSAAdd.Entrant.OptSquare.partialUncomputeAddOop0T_spec (y0r.drop 27) (y2.drop 26) (u0_hi.drop 27) hnd_pu
    (by simp [hu0]) (by simp [hy0r, hu0]) (by simp [hy2, hu0]) s1 m2 _ hs1_val
  have hs_u00 : s.basis (u0_hi.headD 0) = s.basis (y0r.headD 0) := by
    have h1 := l_regValue_bit_at u0_hi s.basis 0 (by omega); have h2 := l_regValue_bit_at y0r s.basis 0 (by omega)
    simp only [List.drop_zero, Nat.pow_zero, Nat.div_one] at h1 h2
    rw [h1, hu0_v, show (regValue y0r s.basis + 2 * regValue y2 s.basis) % 2 = regValue y0r s.basis % 2 by omega, ← h2]
  have hs_u01 : s.basis ((u0_hi.drop 1).headD 0) = (s.basis ((y0r.drop 1).headD 0) ^^ s.basis (y2.headD 0)) := by
    have h1 := l_regValue_bit_at u0_hi s.basis 1 (by omega); have h2 := l_regValue_bit_at y0r s.basis 1 (by omega)
    have h3 := l_regValue_bit_at y2 s.basis 0 (by omega)
    simp only [List.drop_zero, Nat.pow_zero, Nat.div_one, Nat.pow_one] at h1 h2 h3
    rw [h1, h2, h3, hu0_v, show (regValue y0r s.basis + 2 * regValue y2 s.basis) / 2 = regValue y0r s.basis / 2 + regValue y2 s.basis by omega, l_decide_add_mod2]
  have hs_u10 : s.basis (u1.headD 0) = s.basis (y1.headD 0) := by
    have h1 := l_regValue_bit_at u1 s.basis 0 (by omega); have h2 := l_regValue_bit_at y1 s.basis 0 (by omega)
    simp only [List.drop_zero, Nat.pow_zero, Nat.div_one] at h1 h2
    rw [h1, hu1_v, show (regValue y1 s.basis + 4 * regValue y3 s.basis) % 2 = regValue y1 s.basis % 2 by omega, ← h2]
  have hs_u11 : s.basis ((u1.drop 1).headD 0) = s.basis ((y1.drop 1).headD 0) := by
    have h1 := l_regValue_bit_at u1 s.basis 1 (by omega); have h2 := l_regValue_bit_at y1 s.basis 1 (by omega)
    simp only [Nat.pow_one] at h1 h2
    rw [h1, hu1_v, show ((regValue y1 s.basis + 4 * regValue y3 s.basis) / 2) % 2 = (regValue y1 s.basis / 2) % 2 by omega, ← h2]
  have hs_u12 : s.basis ((u1.drop 2).headD 0) = (s.basis ((y1.drop 2).headD 0) ^^ s.basis (y3.headD 0)) := by
    have h1 := l_regValue_bit_at u1 s.basis 2 (by omega); have h2 := l_regValue_bit_at y1 s.basis 2 (by omega)
    have h3 := l_regValue_bit_at y3 s.basis 0 (by omega)
    simp only [List.drop_zero, Nat.pow_zero, Nat.div_one] at h1 h2 h3
    rw [h1, h2, h3, hu1_v, show (2 : Nat) ^ 2 = 4 from rfl, show (regValue y1 s.basis + 4 * regValue y3 s.basis) / 4 = regValue y1 s.basis / 4 + regValue y3 s.basis by omega, l_decide_add_mod2]
  have htl27 : (u0_hi.drop 27).tail = u0_hi.drop 28 := by rw [← List.drop_one, List.drop_drop]
  refine ⟨hpu.1.trans hp1, ?_, hpu.2.1, fun q hq => ?_⟩
  · intro q hq
    have hu0_2 : u0_hi.take 2 = [u0_hi.headD 0, (u0_hi.drop 1).headD 0] := by
      rcases u0_hi with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> try (simp at hu0)
      rfl
    have hu1_3 : u1.take 3 = [u1.headD 0, (u1.drop 1).headD 0, (u1.drop 2).headD 0] := by
      rcases u1 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> try (simp at hu1)
      rfl
    have hr3_4 : r3.take 4 = [r3.headD 0, (r3.drop 1).headD 0, (r3.drop 2).headD 0, (r3.drop 3).headD 0] := by
      rcases r3 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ <;> try (simp at hr3)
      rfl
    have hnot_d27 : ∀ u, (u ∈ scExtra ∨ u ∈ u0_hi.take 2 ∨ u ∈ u1.take 3 ∨ u ∈ r3.take 4 ∨
        u ∈ ([sgnM2, r5_0, r5_1, r1_0, r1_1, r2_0, r2_1] : List Wire)) → u ∉ u0_hi.drop 27 := by
      intro u hu hm
      have hc := List.nodup_iff_count.mp hnd u
      have hu0s : (u0_hi.take 2).count u + (u0_hi.drop 27).count u ≤ u0_hi.count u := by
        have h1 := l_count_take_drop u0_hi 2 u
        have h2 : (u0_hi.drop 27).count u ≤ (u0_hi.drop 2).count u := by
          rw [show (27 : Nat) = 2 + 25 by omega, ← List.drop_drop]; exact W4_Toom4_Square.count_drop_le _ 25 u
        omega
      have hu1t := W4_Toom4_Square.count_take_le u1 3 u; have hr3t := W4_Toom4_Square.count_take_le r3 4 u
      have hpos2 := List.count_pos_iff.mpr hm
      simp only [List.count_append, W4_Toom4_Square.count_cons_eq, List.count_nil] at hc hu0s hu1t hr3t
      rcases hu with hu|hu|hu|hu|hu <;>
        (have hpos1 := List.count_pos_iff.mpr hu; simp only [W4_Toom4_Square.count_cons_eq, List.count_nil] at hpos1; omega)
    have hnot_tgts : ∀ u, (u ∈ scExtra ∨ u = r3.headD 0 ∨ u = (r3.drop 1).headD 0 ∨ u = (r3.drop 2).headD 0 ∨
        u = r5_1 ∨ u = r1_1 ∨ u = r2_1) → u ∉ tgts := by
      intro u hu hm
      have hc := List.nodup_iff_count.mp hnd u
      have hu0t := W4_Toom4_Square.count_take_le u0_hi 2 u; have hu1t := W4_Toom4_Square.count_take_le u1 3 u
      have hr3_sp : (r3.take 4).count u = ([r3.headD 0] : List Wire).count u + ([(r3.drop 1).headD 0] : List Wire).count u +
          ([(r3.drop 2).headD 0] : List Wire).count u + ([(r3.drop 3).headD 0] : List Wire).count u := by
        rw [hr3_4]; simp only [W4_Toom4_Square.count_cons_eq, List.count_nil]; omega
      have hr3t := W4_Toom4_Square.count_take_le r3 4 u
      have ht2 : tgts.count u ≤ (u0_hi.take 2).count u + (u1.take 3).count u +
          ([(r3.drop 3).headD 0] : List Wire).count u + ([sgnM2, r5_0, r1_0, r2_0] : List Wire).count u := by
        rw [hu0_2, hu1_3]; simp only [tgts, W4_Toom4_Square.count_cons_eq, List.count_nil]; omega
      have hpos2 := List.count_pos_iff.mpr hm
      simp only [List.count_append, W4_Toom4_Square.count_cons_eq, List.count_nil] at hc hu0t hu1t hr3_sp hr3t ht2
      rcases hu with hu|rfl|rfl|rfl|rfl|rfl|rfl
      · have hpos1 := List.count_pos_iff.mpr hu; omega
      · simp only [beq_self_eq_true, ↓reduceIte] at hr3_sp; omega
      · simp only [beq_self_eq_true, ↓reduceIte] at hr3_sp; omega
      · simp only [beq_self_eq_true, ↓reduceIte] at hr3_sp; omega
      · simp only [beq_self_eq_true, ↓reduceIte] at hc; omega
      · simp only [beq_self_eq_true, ↓reduceIte] at hc; omega
      · simp only [beq_self_eq_true, ↓reduceIte] at hc; omega
    simp only [List.mem_append] at hq
    rcases hq with (((((hse_m | hu0_m) | hu1_m) | hr3_m) | h7_m) | hd28_m)
    · rw [hpu.2.2.2 q (hnot_d27 q (Or.inl hse_m)), hfr1 q (hnot_tgts q (Or.inl hse_m)), hse0 q hse_m]
    · rw [hpu.2.2.2 q (hnot_d27 q (Or.inr (Or.inl hu0_m)))]
      rw [hu0_2] at hu0_m; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu0_m
      rcases hu0_m with rfl | rfl
      · rw [hb_u00, hs_u00, Bool.xor_self]
      · rw [hb_u01, hs_u01]; cases s.basis ((y0r.drop 1).headD 0) <;> cases s.basis (y2.headD 0) <;> rfl
    · rw [hpu.2.2.2 q (hnot_d27 q (Or.inr (Or.inr (Or.inl hu1_m))))]
      rw [hu1_3] at hu1_m; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu1_m
      rcases hu1_m with rfl | rfl | rfl
      · rw [hb_u10, hs_u10, Bool.xor_self]
      · rw [hb_u11, hs_u11, Bool.xor_self]
      · rw [hb_u12, hs_u12]; cases s.basis ((y1.drop 2).headD 0) <;> cases s.basis (y3.headD 0) <;> rfl
    · rw [hpu.2.2.2 q (hnot_d27 q (Or.inr (Or.inr (Or.inr (Or.inl hr3_m)))))]
      rw [hr3_4] at hr3_m; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr3_m
      rcases hr3_m with rfl | rfl | rfl | rfl
      · rw [hfr1 _ (hnot_tgts _ (Or.inr (Or.inl rfl))), hr3_0]
      · rw [hfr1 _ (hnot_tgts _ (Or.inr (Or.inr (Or.inl rfl)))), hr3_1]
      · rw [hfr1 _ (hnot_tgts _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), hr3_2]
      · rw [hb_r33, hr3_3]; cases s.basis ((g2.drop 1).headD 0) <;> cases s.basis (g2.headD 0) <;> cases s.basis (y1.headD 0) <;> rfl
    · rw [hpu.2.2.2 q (hnot_d27 q (Or.inr (Or.inr (Or.inr (Or.inr h7_m)))))]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h7_m
      rcases h7_m with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hb_sgn, hsgn]; cases s.basis (g2.headD 0) <;> cases s.basis (y0r.headD 0) <;> cases s.basis (y1.headD 0) <;> rfl
      · rw [hb_r50, hr5_0, Bool.xor_self]
      · rw [hfr1 _ (hnot_tgts _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))), hr5_1]
      · rw [hb_r10, hr1_0]; cases s.basis (y1.headD 0) <;> cases s.basis (y2.headD 0) <;> cases s.basis (y3.headD 0) <;> rfl
      · rw [hfr1 _ (hnot_tgts _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))), hr1_1]
      · rw [hb_r20, hr2_0]; cases s.basis (y1.headD 0) <;> cases s.basis (y2.headD 0) <;> cases s.basis (y3.headD 0) <;> rfl
      · rw [hfr1 _ (hnot_tgts _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))), hr2_1]
    · exact hpu.2.2.1 q (htl27.symm ▸ hd28_m)
  · simp only [List.mem_append, not_or] at hq
    rw [hpu.2.2.2 q hq.2, hfr1 q hq.1]

private theorem r4RestoreProg27_spec (y0r y1 y2 y3 u0_hi u1 g2 r3 r4 scExtra : List Wire)
    (sgnM2 r5_0 r5_1 r1_0 r1_1 r2_0 r2_1 : Wire)
    (hnd : (y0r ++ y1 ++ y2 ++ y3 ++ u0_hi ++ u1 ++ g2 ++ r3 ++ r4 ++ scExtra ++ [sgnM2, r5_0, r5_1, r1_0, r1_1, r2_0, r2_1]).Nodup)
    (hy0r : y0r.length = 63) (hy1 : y1.length = 64) (hy2 : y2.length = 64) (hy3 : y3.length = 64)
    (hu0 : u0_hi.length = 66) (hu1 : u1.length = 67) (hg2 : g2.length = 67)
    (hr3 : r3.length = 136) (hr4 : r4.length = 135) (hse : scExtra.length = 9)
    (s sMid : State) (m : List Bool)
    (hu0_v : regValue u0_hi s.basis = regValue y0r s.basis + 2 * regValue y2 s.basis)
    (hu1_v : regValue u1 s.basis = regValue y1 s.basis + 4 * regValue y3 s.basis)
    (hr3_3 : s.basis ((r3.drop 3).headD 0) = (s.basis ((g2.drop 1).headD 0) ^^ s.basis (g2.headD 0) ^^ s.basis (y1.headD 0)))
    (hsgn : s.basis sgnM2 = (s.basis (g2.headD 0) ^^ s.basis (y0r.headD 0) ^^ s.basis (y1.headD 0)))
    (hr5_0 : s.basis r5_0 = s.basis (y3.headD 0))
    (hr1_0 : s.basis r1_0 = !(s.basis (y1.headD 0) ^^ s.basis (y2.headD 0) ^^ s.basis (y3.headD 0)))
    (hr2_0 : s.basis r2_0 = !(s.basis (y1.headD 0) ^^ s.basis (y2.headD 0) ^^ s.basis (y3.headD 0)))
    (hMid_cin : sMid.basis ((u0_hi.drop 27).headD 0) =
      decide (2 ^ 26 ≤ regValue (y0r.drop 1) s.basis % 2 ^ 26 + regValue y2 s.basis % 2 ^ 26))
    (hMid_d28 : AllZero (u0_hi.drop 28) sMid.basis)
    (hMid_tgts : AllZero [u0_hi.headD 0, (u0_hi.drop 1).headD 0, u1.headD 0, (u1.drop 1).headD 0,
      (u1.drop 2).headD 0, (r3.drop 3).headD 0, sgnM2, r5_0, r1_0, r2_0] sMid.basis)
    (hMid_out : ∀ q, q ∉ r4 ++ [u0_hi.headD 0, (u0_hi.drop 1).headD 0, u1.headD 0, (u1.drop 1).headD 0,
      (u1.drop 2).headD 0, (r3.drop 3).headD 0, sgnM2, r5_0, r1_0, r2_0] ++ u0_hi.drop 27 → sMid.basis q = s.basis q) :
    let out := run (r4RestoreProg27 y0r y1 y2 y3 u0_hi u1 g2 r3 sgnM2 r5_0 r1_0 r2_0) m sMid
    out.phase = sMid.phase ∧
    (∀ q ∈ r4, out.basis q = sMid.basis q) ∧
    (∀ q, q ∉ r4 → out.basis q = s.basis q) := by
  dsimp only; unfold r4RestoreProg27; dsimp only; rw [List.append_assoc]
  obtain ⟨m1, m2, hr⟩ := run_append2 _ _ m sMid; rw [hr]; clear hr
  set tgts := [u0_hi.headD 0, (u0_hi.drop 1).headD 0, u1.headD 0, (u1.drop 1).headD 0,
    (u1.drop 2).headD 0, (r3.drop 3).headD 0, sgnM2, r5_0, r1_0, r2_0]
  have hnd_lin : (y0r ++ y1 ++ y2 ++ y3 ++ u0_hi ++ u1 ++ g2 ++ r3 ++ [sgnM2, r5_0, r1_0, r2_0]).Nodup :=
    nodup_of_count_le_local hnd (fun w => by simp only [List.count_append, W4_Toom4_Square.count_cons_eq, List.count_nil]; omega)
  have hnd_pr : (y0r.drop 27 ++ y2.drop 26 ++ u0_hi.drop 27).Nodup :=
    nodup_of_count_le_local hnd (fun w => by
      have h1 := W4_Toom4_Square.count_drop_le y0r 27 w; have h2 := W4_Toom4_Square.count_drop_le y2 26 w
      have h3 := W4_Toom4_Square.count_drop_le u0_hi 27 w; simp only [List.count_append]; omega)
  have htl27 : (u0_hi.drop 27).tail = u0_hi.drop 28 := by rw [← List.drop_one, List.drop_drop]
  have hpr := ECDSAAdd.Entrant.OptSquare.partialRecomputeAddOop_spec (y0r.drop 27) (y2.drop 26) (u0_hi.drop 27) hnd_pr
    (by simp [hu0]) (by simp [hy0r, hu0]) (by simp [hy2, hu0]) sMid m1 _ hMid_cin (htl27 ▸ hMid_d28)
  set s1 := run (OptSquare.partialRecomputeAddOop (y0r.drop 27) (y2.drop 26) (u0_hi.drop 27)) m1 sMid
  obtain ⟨hp2, hb_u00, hb_u01, hb_u10, hb_u11, hb_u12, hb_r33, hb_sgn, hb_r50, hb_r10, hb_r20, hfr2⟩ :=
    r4LinearNoR30_run_spec y0r y1 y2 y3 u0_hi u1 g2 r3 sgnM2 r5_0 r1_0 r2_0 hnd_lin hy0r hy1 hy2 hy3 hu0 hu1 hg2 hr3 s1 m2
  have htgts_cnt : ∀ w, tgts.count w ≤ (u0_hi.take 2).count w + (u1.take 3).count w +
      (r3.take 4).count w + ([sgnM2, r5_0, r1_0, r2_0] : List Wire).count w := by
    intro w
    have hu0_2 : u0_hi.take 2 = [u0_hi.headD 0, (u0_hi.drop 1).headD 0] := by
      rcases u0_hi with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> try (simp at hu0)
      rfl
    have hu1_3 : u1.take 3 = [u1.headD 0, (u1.drop 1).headD 0, (u1.drop 2).headD 0] := by
      rcases u1 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> try (simp at hu1)
      rfl
    have hr3_4 : r3.take 4 = [r3.headD 0, (r3.drop 1).headD 0, (r3.drop 2).headD 0, (r3.drop 3).headD 0] := by
      rcases r3 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ <;> try (simp at hr3)
      rfl
    rw [hu0_2, hu1_3, hr3_4]; simp only [tgts, W4_Toom4_Square.count_cons_eq, List.count_nil]; omega
  have hdisj_yg : ∀ q, (q ∈ y0r ∨ q ∈ y1 ∨ q ∈ y2 ∨ q ∈ y3 ∨ q ∈ g2) → q ∉ r4 ++ tgts ++ u0_hi.drop 27 := fun q hq hm => by
    have hc := List.nodup_iff_count.mp hnd q; have ht := htgts_cnt q
    have hu0s : (u0_hi.take 2).count q + (u0_hi.drop 27).count q ≤ u0_hi.count q := by
      have h1 := l_count_take_drop u0_hi 2 q
      have h2 : (u0_hi.drop 27).count q ≤ (u0_hi.drop 2).count q := by
        rw [show (27 : Nat) = 2 + 25 by omega, ← List.drop_drop]; exact W4_Toom4_Square.count_drop_le _ 25 q
      omega
    have hu1t := W4_Toom4_Square.count_take_le u1 3 q; have hr3t := W4_Toom4_Square.count_take_le r3 4 q
    have hp2' := List.count_pos_iff.mpr hm
    simp only [List.count_append, W4_Toom4_Square.count_cons_eq, List.count_nil] at hc ht hu0s hu1t hr3t hp2'
    rcases hq with hq|hq|hq|hq|hq <;> (have hpos1 := List.count_pos_iff.mpr hq; omega)
  have hdisj_tgts_d27 : ∀ q ∈ tgts, q ∉ u0_hi.drop 27 := fun q hq hm => by
    have hc := List.nodup_iff_count.mp hnd q; have ht := htgts_cnt q
    have hu0s : (u0_hi.take 2).count q + (u0_hi.drop 27).count q ≤ u0_hi.count q := by
      have h1 := l_count_take_drop u0_hi 2 q
      have h2 : (u0_hi.drop 27).count q ≤ (u0_hi.drop 2).count q := by
        rw [show (27 : Nat) = 2 + 25 by omega, ← List.drop_drop]; exact W4_Toom4_Square.count_drop_le _ 25 q
      omega
    have hu1t := W4_Toom4_Square.count_take_le u1 3 q; have hr3t := W4_Toom4_Square.count_take_le r3 4 q
    have hp1' := List.count_pos_iff.mpr hq; have hp2' := List.count_pos_iff.mpr hm
    simp only [List.count_append, W4_Toom4_Square.count_cons_eq, List.count_nil] at hc ht hu0s hu1t hr3t hp1' hp2'; omega
  have hdisj_r4 : ∀ q ∈ r4, q ∉ tgts ∧ q ∉ u0_hi.drop 27 := fun q hq => by
    have hc := List.nodup_iff_count.mp hnd q; have ht := htgts_cnt q
    have hu0t := W4_Toom4_Square.count_take_le u0_hi 2 q; have hu0d := W4_Toom4_Square.count_drop_le u0_hi 27 q
    have hu1t := W4_Toom4_Square.count_take_le u1 3 q; have hr3t := W4_Toom4_Square.count_take_le r3 4 q
    have hp1' := List.count_pos_iff.mpr hq
    simp only [List.count_append, W4_Toom4_Square.count_cons_eq, List.count_nil] at hc ht hu0t hu0d hu1t hr3t
    exact ⟨fun hm => by have hpos2 := List.count_pos_iff.mpr hm; omega,
           fun hm => by have hpos2 := List.count_pos_iff.mpr hm; omega⟩
  have hs1_yg : ∀ q, (q ∈ y0r ∨ q ∈ y1 ∨ q ∈ y2 ∨ q ∈ y3 ∨ q ∈ g2) → s1.basis q = s.basis q := fun q hq => by
    have hnd27 := hdisj_yg q hq
    rw [hpr.2.2 q (fun hm => hnd27 (by simp [hm])), hMid_out q hnd27]
  have hs1_d27 : ∀ q ∈ u0_hi.drop 27, s1.basis q = s.basis q := by
    have hval_eq : regValue (u0_hi.drop 27) s1.basis = regValue (u0_hi.drop 27) s.basis := by
      rw [hpr.2.1,
          regValue_congr (y0r.drop 27) sMid.basis s.basis (fun q hq => hMid_out q (hdisj_yg q (Or.inl (List.mem_of_mem_drop hq)))),
          regValue_congr (y2.drop 26) sMid.basis s.basis (fun q hq => hMid_out q (hdisj_yg q (Or.inr (Or.inr (Or.inl (List.mem_of_mem_drop hq))))))]
      have hu0_d1 : regValue (u0_hi.drop 1) s.basis = (regValue (y0r.drop 1) s.basis + regValue y2 s.basis) % 2 ^ (u0_hi.drop 1).length := by
        rw [regValue_drop_eq, regValue_drop_eq, hu0_v, List.length_drop, hu0, Nat.pow_one]
        have hlt1 : regValue y0r s.basis < 2 ^ 63 := by simpa [hy0r] using regValue_lt y0r s.basis
        have hlt2 : regValue y2 s.basis < 2 ^ 64 := by simpa [hy2] using regValue_lt y2 s.basis
        rw [show (regValue y0r s.basis + 2 * regValue y2 s.basis) / 2 = regValue y0r s.basis / 2 + regValue y2 s.basis by omega,
            Nat.mod_eq_of_lt (by omega)]
      have h := ECDSAAdd.Entrant.OptSquare.regValue_drop_add_carry (y0r.drop 1) y2 (u0_hi.drop 1) 26 s.basis (by simp [hu0]) hu0_d1
      simpa only [List.drop_drop] using h.symm
    exact OptSquareK2.regValue_inj (u0_hi.drop 27) s1.basis s.basis hval_eq
  have hs_u00 : s.basis (u0_hi.headD 0) = s.basis (y0r.headD 0) := by
    have h1 := l_regValue_bit_at u0_hi s.basis 0 (by omega); have h2 := l_regValue_bit_at y0r s.basis 0 (by omega)
    simp only [List.drop_zero, Nat.pow_zero, Nat.div_one] at h1 h2
    rw [h1, hu0_v, show (regValue y0r s.basis + 2 * regValue y2 s.basis) % 2 = regValue y0r s.basis % 2 by omega, ← h2]
  have hs_u01 : s.basis ((u0_hi.drop 1).headD 0) = (s.basis ((y0r.drop 1).headD 0) ^^ s.basis (y2.headD 0)) := by
    have h1 := l_regValue_bit_at u0_hi s.basis 1 (by omega); have h2 := l_regValue_bit_at y0r s.basis 1 (by omega)
    have h3 := l_regValue_bit_at y2 s.basis 0 (by omega)
    simp only [List.drop_zero, Nat.pow_zero, Nat.div_one, Nat.pow_one] at h1 h2 h3
    rw [h1, h2, h3, hu0_v, show (regValue y0r s.basis + 2 * regValue y2 s.basis) / 2 = regValue y0r s.basis / 2 + regValue y2 s.basis by omega, l_decide_add_mod2]
  have hs_u10 : s.basis (u1.headD 0) = s.basis (y1.headD 0) := by
    have h1 := l_regValue_bit_at u1 s.basis 0 (by omega); have h2 := l_regValue_bit_at y1 s.basis 0 (by omega)
    simp only [List.drop_zero, Nat.pow_zero, Nat.div_one] at h1 h2
    rw [h1, hu1_v, show (regValue y1 s.basis + 4 * regValue y3 s.basis) % 2 = regValue y1 s.basis % 2 by omega, ← h2]
  have hs_u11 : s.basis ((u1.drop 1).headD 0) = s.basis ((y1.drop 1).headD 0) := by
    have h1 := l_regValue_bit_at u1 s.basis 1 (by omega); have h2 := l_regValue_bit_at y1 s.basis 1 (by omega)
    simp only [Nat.pow_one] at h1 h2
    rw [h1, hu1_v, show ((regValue y1 s.basis + 4 * regValue y3 s.basis) / 2) % 2 = (regValue y1 s.basis / 2) % 2 by omega, ← h2]
  have hs_u12 : s.basis ((u1.drop 2).headD 0) = (s.basis ((y1.drop 2).headD 0) ^^ s.basis (y3.headD 0)) := by
    have h1 := l_regValue_bit_at u1 s.basis 2 (by omega); have h2 := l_regValue_bit_at y1 s.basis 2 (by omega)
    have h3 := l_regValue_bit_at y3 s.basis 0 (by omega)
    simp only [List.drop_zero, Nat.pow_zero, Nat.div_one] at h1 h2 h3
    rw [h1, h2, h3, hu1_v, show (2 : Nat) ^ 2 = 4 from rfl, show (regValue y1 s.basis + 4 * regValue y3 s.basis) / 4 = regValue y1 s.basis / 4 + regValue y3 s.basis by omega, l_decide_add_mod2]
  have hs1_t0 : ∀ q ∈ tgts, s1.basis q = false := fun q hq =>
    (hpr.2.2 q (hdisj_tgts_d27 q hq)).trans (hMid_tgts q hq)
  refine ⟨hp2.trans hpr.1, fun q hq => by
    rw [hfr2 q (hdisj_r4 q hq).1, hpr.2.2 q (hdisj_r4 q hq).2], fun q hq => ?_⟩
  by_cases ht : q ∈ tgts
  · simp only [tgts, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hb_u00, hs1_t0 _ (by simp [tgts]), hs1_yg _ (Or.inl (headD_mem_of_pos y0r (by omega))), hs_u00, Bool.false_xor]
    · rw [hb_u01, hs1_t0 _ (by simp [tgts]), hs1_yg _ (Or.inl (headD_drop_mem y0r 1 (by omega))),
          hs1_yg _ (Or.inr (Or.inr (Or.inl (headD_mem_of_pos y2 (by omega))))), hs_u01, Bool.false_xor]
    · rw [hb_u10, hs1_t0 _ (by simp [tgts]), hs1_yg _ (Or.inr (Or.inl (headD_mem_of_pos y1 (by omega)))), hs_u10, Bool.false_xor]
    · rw [hb_u11, hs1_t0 _ (by simp [tgts]), hs1_yg _ (Or.inr (Or.inl (headD_drop_mem y1 1 (by omega)))), hs_u11, Bool.false_xor]
    · rw [hb_u12, hs1_t0 _ (by simp [tgts]), hs1_yg _ (Or.inr (Or.inl (headD_drop_mem y1 2 (by omega)))),
          hs1_yg _ (Or.inr (Or.inr (Or.inr (Or.inl (headD_mem_of_pos y3 (by omega)))))), hs_u12, Bool.false_xor]
    · rw [hb_r33, hs1_t0 _ (by simp [tgts]),
          hs1_yg _ (Or.inr (Or.inr (Or.inr (Or.inr (headD_drop_mem g2 1 (by omega)))))),
          hs1_yg _ (Or.inr (Or.inr (Or.inr (Or.inr (headD_mem_of_pos g2 (by omega)))))),
          hs1_yg _ (Or.inr (Or.inl (headD_mem_of_pos y1 (by omega)))), hr3_3, Bool.false_xor]
    · rw [hb_sgn, hs1_t0 _ (by simp [tgts]),
          hs1_yg _ (Or.inr (Or.inr (Or.inr (Or.inr (headD_mem_of_pos g2 (by omega)))))),
          hs1_yg _ (Or.inl (headD_mem_of_pos y0r (by omega))),
          hs1_yg _ (Or.inr (Or.inl (headD_mem_of_pos y1 (by omega)))), hsgn, Bool.false_xor]
    · rw [hb_r50, hs1_t0 _ (by simp [tgts]), hs1_yg _ (Or.inr (Or.inr (Or.inr (Or.inl (headD_mem_of_pos y3 (by omega)))))), hr5_0, Bool.false_xor]
    · rw [hb_r10, hs1_t0 _ (by simp [tgts]), hs1_yg _ (Or.inr (Or.inl (headD_mem_of_pos y1 (by omega)))),
          hs1_yg _ (Or.inr (Or.inr (Or.inl (headD_mem_of_pos y2 (by omega))))),
          hs1_yg _ (Or.inr (Or.inr (Or.inr (Or.inl (headD_mem_of_pos y3 (by omega)))))), hr1_0]
      cases s.basis (y1.headD 0) <;> cases s.basis (y2.headD 0) <;> cases s.basis (y3.headD 0) <;> rfl
    · rw [hb_r20, hs1_t0 _ (by simp [tgts]), hs1_yg _ (Or.inr (Or.inl (headD_mem_of_pos y1 (by omega)))),
          hs1_yg _ (Or.inr (Or.inr (Or.inl (headD_mem_of_pos y2 (by omega))))),
          hs1_yg _ (Or.inr (Or.inr (Or.inr (Or.inl (headD_mem_of_pos y3 (by omega)))))), hr2_0]
      cases s.basis (y1.headD 0) <;> cases s.basis (y2.headD 0) <;> cases s.basis (y3.headD 0) <;> rfl
  · rw [hfr2 q ht]
    by_cases hd27 : q ∈ u0_hi.drop 27
    · exact hs1_d27 q hd27
    · rw [hpr.2.2 q hd27]; exact hMid_out q (by simp [hq, ht, hd27])

private theorem r4SqWrapMakeR34_spec (y0r y1 y2 y3 u0_hi u1 g2 r3 r4 scExtra : List Wire)
    (sgnM2 r5_0 r5_1 r1_0 r1_1 r2_0 r2_1 : Wire)
    (hnd : (y0r ++ y1 ++ y2 ++ y3 ++ u0_hi ++ u1 ++ g2 ++ r3 ++ r4 ++ scExtra ++ [sgnM2, r5_0, r5_1, r1_0, r1_1, r2_0, r2_1]).Nodup)
    (hy0r : y0r.length = 63) (hy1 : y1.length = 64) (hy2 : y2.length = 64) (hy3 : y3.length = 64)
    (hu0 : u0_hi.length = 66) (hu1 : u1.length = 67) (hg2 : g2.length = 67)
    (hr3 : r3.length = 136) (hr4 : r4.length = 135) (hse : scExtra.length = 9)
    (s : State) (m : List Bool)
    (hQlt : (regValue g2 s.basis * regValue g2 s.basis + regValue g2 s.basis) / 2 < 2 ^ 132)
    (hr4_0 : AllZero r4 s.basis) (hse0 : AllZero scExtra s.basis)
    (hu0_v : regValue u0_hi s.basis = regValue y0r s.basis + 2 * regValue y2 s.basis)
    (hu1_v : regValue u1 s.basis = regValue y1 s.basis + 4 * regValue y3 s.basis)
    (hr3_0 : s.basis (r3.headD 0) = false) (hr3_1 : s.basis ((r3.drop 1).headD 0) = false) (hr3_2 : s.basis ((r3.drop 2).headD 0) = false)
    (hr3_3 : s.basis ((r3.drop 3).headD 0) = (s.basis ((g2.drop 1).headD 0) ^^ s.basis (g2.headD 0) ^^ s.basis (y1.headD 0)))
    (hsgn : s.basis sgnM2 = (s.basis (g2.headD 0) ^^ s.basis (y0r.headD 0) ^^ s.basis (y1.headD 0)))
    (hr5_0 : s.basis r5_0 = s.basis (y3.headD 0)) (hr5_1 : s.basis r5_1 = false)
    (hr1_0 : s.basis r1_0 = !(s.basis (y1.headD 0) ^^ s.basis (y2.headD 0) ^^ s.basis (y3.headD 0))) (hr1_1 : s.basis r1_1 = false)
    (hr2_0 : s.basis r2_0 = !(s.basis (y1.headD 0) ^^ s.basis (y2.headD 0) ^^ s.basis (y3.headD 0))) (hr2_1 : s.basis r2_1 = false) :
    let out := run (r4SqWrapMakeR34 y0r y1 y2 y3 u0_hi u1 g2 r3 r4 scExtra sgnM2 r5_0 r5_1 r1_0 r1_1 r2_0 r2_1) m s
    let q := (regValue g2 s.basis * regValue g2 s.basis + regValue g2 s.basis) / 2
    out.phase = s.phase ∧
    out.basis (r4.headD 0) = false ∧
    out.basis ((r4.drop 2).headD 0) = false ∧
    (regValue (r4.drop 3) out.basis : Int) - (OptSquareCore.b2n (out.basis ((r4.drop 1).headD 0)) : Int) * (2 ^ 132 : Int) = -(q : Int) ∧
    ∀ q', q' ∉ r4 → out.basis q' = s.basis q' := by
  dsimp only; unfold r4SqWrapMakeR34; dsimp only
  set poolR4 := r4PoolOf27 u0_hi u1 r3 r4 scExtra sgnM2 r5_0 r5_1 r1_0 r1_1 r2_0 r2_1
  set s4 := (r4.drop 1).headD 0
  obtain ⟨m12, m3, hr⟩ := run_append2 _ _ m s; rw [hr]; clear hr
  obtain ⟨m1, m2, hr⟩ := run_append2 _ (negR4BodyMake g2 (r4.drop 3) s4 poolR4) m12 s; rw [hr]; clear hr
  set tgts := [u0_hi.headD 0, (u0_hi.drop 1).headD 0, u1.headD 0, (u1.drop 1).headD 0,
    (u1.drop 2).headD 0, (r3.drop 3).headD 0, sgnM2, r5_0, r1_0, r2_0]
  have hf := r4FreeProg27_spec y0r y1 y2 y3 u0_hi u1 g2 r3 r4 scExtra sgnM2 r5_0 r5_1 r1_0 r1_1 r2_0 r2_1
    hnd hy0r hy1 hy2 hy3 hu0 hu1 hg2 hr3 hr4 hse s m1 hu0_v hu1_v hr3_0 hr3_1 hr3_2 hr3_3 hsgn hr5_0 hr5_1 hr1_0 hr1_1 hr2_0 hr2_1 hse0
  set s1 := run (r4FreeProg27 y0r y1 y2 y3 u0_hi u1 g2 r3 sgnM2 r5_0 r1_0 r2_0) m1 s
  have htgts_cnt : ∀ w, tgts.count w ≤ (u0_hi.take 2).count w + (u1.take 3).count w +
      (r3.take 4).count w + ([sgnM2, r5_0, r1_0, r2_0] : List Wire).count w := by
    intro w
    have hu0_2 : u0_hi.take 2 = [u0_hi.headD 0, (u0_hi.drop 1).headD 0] := by
      rcases u0_hi with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> try (simp at hu0)
      rfl
    have hu1_3 : u1.take 3 = [u1.headD 0, (u1.drop 1).headD 0, (u1.drop 2).headD 0] := by
      rcases u1 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> try (simp at hu1)
      rfl
    have hr3_4 : r3.take 4 = [r3.headD 0, (r3.drop 1).headD 0, (r3.drop 2).headD 0, (r3.drop 3).headD 0] := by
      rcases r3 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ <;> try (simp at hr3)
      rfl
    rw [hu0_2, hu1_3, hr3_4]; simp only [tgts, W4_Toom4_Square.count_cons_eq, List.count_nil]; omega
  have hnd_body : (g2 ++ r4.drop 3 ++ [s4] ++ poolR4).Nodup :=
    nodup_of_count_le_local hnd (fun w => by
      have h1 := l_count_r4_02_d3 r4 hr4 w; have h2 := l_count_u0_hi_pool27 u0_hi hu0 w
      have h3 := W4_Toom4_Square.count_take_le u1 3 w; have h4 := W4_Toom4_Square.count_take_le r3 4 w
      simp only [poolR4, r4PoolOf27, s4, List.count_append, W4_Toom4_Square.count_cons_eq, List.count_nil] at h1 h2 h3 h4 ⊢; omega)
  have hdisj_gr4 : ∀ q, (q ∈ g2 ∨ q ∈ r4) → q ∉ tgts ++ u0_hi.drop 27 := fun q hq hm => by
    have hc := List.nodup_iff_count.mp hnd q; have ht := htgts_cnt q
    have hu0t := W4_Toom4_Square.count_take_le u0_hi 2 q; have hu0d := W4_Toom4_Square.count_drop_le u0_hi 27 q
    have hu1t := W4_Toom4_Square.count_take_le u1 3 q; have hr3t := W4_Toom4_Square.count_take_le r3 4 q
    have hp2' := List.count_pos_iff.mpr hm
    simp only [List.count_append, W4_Toom4_Square.count_cons_eq, List.count_nil] at hc ht hu0t hu0d hu1t hr3t hp2'
    rcases hq with hq|hq <;> (have hpos1 := List.count_pos_iff.mpr hq; omega)
  have hs1_g2 : regValue g2 s1.basis = regValue g2 s.basis :=
    regValue_congr g2 _ _ (fun q hq => hf.2.2.2 q (hdisj_gr4 q (Or.inl hq)))
  have hs1_r4_0 : AllZero r4 s1.basis := fun q hq => (hf.2.2.2 q (hdisj_gr4 q (Or.inr hq))).trans (hr4_0 q hq)
  have hs1_pool0 : AllZero poolR4 s1.basis := fun q hq => by
    simp only [poolR4, r4PoolOf27, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with ((((((h | (h | h)) | h) | h) | h) | h) | h)
    · exact hf.2.1 q (by simp [h])
    · rw [h]; exact hs1_r4_0 _ (headD_mem_of_pos r4 (by omega))
    · rw [h]; exact hs1_r4_0 _ (headD_drop_mem r4 2 (by omega))
    · exact hf.2.1 q (by simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]; tauto)
    · exact hf.2.1 q (by simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]; tauto)
    · exact hf.2.1 q (by simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]; tauto)
    · exact hf.2.1 q (by simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]; tauto)
    · exact hf.2.1 q (by simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]; tauto)
  have hbd := negR4BodyMake_spec g2 (r4.drop 3) s4 poolR4 hnd_body hg2 (by simp [hr4])
    (by simp [poolR4, r4PoolOf27, hse, hu0, hu1, hr3]) s1 m2 (by rwa [hs1_g2])
    (fun q hq => hs1_r4_0 q (List.mem_of_mem_drop hq)) (hs1_r4_0 s4 (headD_drop_mem r4 1 (by omega))) hs1_pool0
  set s2 := run (negR4BodyMake g2 (r4.drop 3) s4 poolR4) m2 s1
  have hnot_r4 : ∀ q, (q ∈ tgts ∨ q ∈ u0_hi.drop 27) → q ∉ r4 := fun q hq hm =>
    hdisj_gr4 q (Or.inr hm) (by rcases hq with h | h <;> simp [h])
  have hds_sub : ∀ q ∈ r4.drop 3 ++ [s4], q ∈ r4 := fun q hq => by
    simp only [List.mem_append, List.mem_singleton] at hq
    rcases hq with h | rfl
    · exact List.mem_of_mem_drop h
    · exact headD_drop_mem r4 1 (by omega)
  have hres := r4RestoreProg27_spec y0r y1 y2 y3 u0_hi u1 g2 r3 r4 scExtra sgnM2 r5_0 r5_1 r1_0 r1_1 r2_0 r2_1
    hnd hy0r hy1 hy2 hy3 hu0 hu1 hg2 hr3 hr4 hse s s2 m3 hu0_v hu1_v hr3_3 hsgn hr5_0 hr1_0 hr2_0
    (by rw [hbd.2.2 _ (fun hm => hnot_r4 _ (Or.inr (headD_mem_of_pos (u0_hi.drop 27) (by simp [hu0]))) (hds_sub _ hm)), hf.2.2.1])
    (fun q hq => by
      have hqd27 : q ∈ u0_hi.drop 27 := by rw [show (28 : Nat) = 27 + 1 by omega, ← List.drop_drop] at hq; exact List.mem_of_mem_drop hq
      rw [hbd.2.2 q (fun hm => hnot_r4 q (Or.inr hqd27) (hds_sub q hm)), hf.2.1 q (by simp [hq])])
    (fun q hq => by
      rw [hbd.2.2 q (fun hm => hnot_r4 q (Or.inl hq) (hds_sub q hm))]
      have hq_sub : q ∈ u0_hi.take 2 ++ u1.take 3 ++ r3.take 4 ++ [sgnM2, r5_0, r5_1, r1_0, r1_1, r2_0, r2_1] :=
        l_count_mem_of_le (fun w => by
          have htc := htgts_cnt w
          have hsub : ([sgnM2, r5_0, r1_0, r2_0] : List Wire).count w ≤
              ([sgnM2, r5_0, r5_1, r1_0, r1_1, r2_0, r2_1] : List Wire).count w :=
            (List.Sublist.cons₂ sgnM2 (List.Sublist.cons₂ r5_0 (List.Sublist.cons r5_1
              (List.Sublist.cons₂ r1_0 (List.Sublist.cons r1_1 (List.Sublist.cons₂ r2_0
                (List.Sublist.cons r2_1 List.Sublist.slnil))))))).count_le w
          exact le_trans htc (by simp only [List.count_append]; omega)) hq
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq_sub
      exact hf.2.1 q (by simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]; tauto))
    (fun q hq => by
      simp only [List.mem_append, not_or] at hq
      rw [hbd.2.2 q (fun hm => hq.1.1 (hds_sub q hm)),
          hf.2.2.2 q (by simp only [List.mem_append, not_or]; exact ⟨hq.1.2, hq.2⟩)])
  have hr4_sp : r4 = r4.headD 0 :: (r4.drop 1).headD 0 :: (r4.drop 2).headD 0 :: r4.drop 3 := by
    rcases r4 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> try (simp at hr4)
    rfl
  have hr4_nd : r4.Nodup := nodup_of_count_le_local hnd (fun w => by simp only [List.count_append]; omega)
  have hr4_nd3 : (r4.headD 0 :: (r4.drop 1).headD 0 :: (r4.drop 2).headD 0 :: r4.drop 3).Nodup := hr4_sp ▸ hr4_nd
  simp only [List.nodup_cons, List.mem_cons, not_or] at hr4_nd3
  refine ⟨hres.1.trans (hbd.1.trans hf.1), ?_, ?_, ?_, hres.2.2⟩
  · rw [hres.2.1 _ (headD_mem_of_pos r4 (by omega)),
        hbd.2.2 _ (by simp only [List.mem_append, List.mem_singleton, not_or]; exact ⟨hr4_nd3.1.2.2, hr4_nd3.1.1⟩),
        hs1_r4_0 _ (headD_mem_of_pos r4 (by omega))]
  · rw [hres.2.1 _ (headD_drop_mem r4 2 (by omega)),
        hbd.2.2 _ (by simp only [List.mem_append, List.mem_singleton, not_or]; exact ⟨hr4_nd3.2.2.1, Ne.symm hr4_nd3.2.1.1⟩),
        hs1_r4_0 _ (headD_drop_mem r4 2 (by omega))]
  · rw [regValue_congr (r4.drop 3) _ s2.basis (fun q hq => hres.2.1 q (List.mem_of_mem_drop hq)),
        hres.2.1 s4 (headD_drop_mem r4 1 (by omega))]
    simpa only [hs1_g2] using hbd.2.1

private theorem r4SqWrapClearR34_spec (y0r y1 y2 y3 u0_hi u1 g2 r3 r4 scExtra : List Wire)
    (sgnM2 r5_0 r5_1 r1_0 r1_1 r2_0 r2_1 : Wire)
    (hnd : (y0r ++ y1 ++ y2 ++ y3 ++ u0_hi ++ u1 ++ g2 ++ r3 ++ r4 ++ scExtra ++ [sgnM2, r5_0, r5_1, r1_0, r1_1, r2_0, r2_1]).Nodup)
    (hy0r : y0r.length = 63) (hy1 : y1.length = 64) (hy2 : y2.length = 64) (hy3 : y3.length = 64)
    (hu0 : u0_hi.length = 66) (hu1 : u1.length = 67) (hg2 : g2.length = 67)
    (hr3 : r3.length = 136) (hr4 : r4.length = 135) (hse : scExtra.length = 9)
    (s : State) (m : List Bool)
    (hQlt : (regValue g2 s.basis * regValue g2 s.basis + regValue g2 s.basis) / 2 < 2 ^ 132)
    (hr4_b0 : s.basis (r4.headD 0) = false) (hr4_b2 : s.basis ((r4.drop 2).headD 0) = false)
    (hr4_v : (regValue (r4.drop 3) s.basis : Int) - (OptSquareCore.b2n (s.basis ((r4.drop 1).headD 0)) : Int) * (2 ^ 132 : Int) =
      -(((regValue g2 s.basis * regValue g2 s.basis + regValue g2 s.basis) / 2 : Nat) : Int))
    (hse0 : AllZero scExtra s.basis)
    (hu0_v : regValue u0_hi s.basis = regValue y0r s.basis + 2 * regValue y2 s.basis)
    (hu1_v : regValue u1 s.basis = regValue y1 s.basis + 4 * regValue y3 s.basis)
    (hr3_0 : s.basis (r3.headD 0) = false) (hr3_1 : s.basis ((r3.drop 1).headD 0) = false) (hr3_2 : s.basis ((r3.drop 2).headD 0) = false)
    (hr3_3 : s.basis ((r3.drop 3).headD 0) = (s.basis ((g2.drop 1).headD 0) ^^ s.basis (g2.headD 0) ^^ s.basis (y1.headD 0)))
    (hsgn : s.basis sgnM2 = (s.basis (g2.headD 0) ^^ s.basis (y0r.headD 0) ^^ s.basis (y1.headD 0)))
    (hr5_0 : s.basis r5_0 = s.basis (y3.headD 0)) (hr5_1 : s.basis r5_1 = false)
    (hr1_0 : s.basis r1_0 = !(s.basis (y1.headD 0) ^^ s.basis (y2.headD 0) ^^ s.basis (y3.headD 0))) (hr1_1 : s.basis r1_1 = false)
    (hr2_0 : s.basis r2_0 = !(s.basis (y1.headD 0) ^^ s.basis (y2.headD 0) ^^ s.basis (y3.headD 0))) (hr2_1 : s.basis r2_1 = false) :
    let out := run (r4SqWrapClearR34 y0r y1 y2 y3 u0_hi u1 g2 r3 r4 scExtra sgnM2 r5_0 r5_1 r1_0 r1_1 r2_0 r2_1) m s
    out.phase = s.phase ∧ AllZero r4 out.basis ∧ ∀ q, q ∉ r4 → out.basis q = s.basis q := by
  dsimp only; unfold r4SqWrapClearR34; dsimp only
  set poolR4 := r4PoolOf27 u0_hi u1 r3 r4 scExtra sgnM2 r5_0 r5_1 r1_0 r1_1 r2_0 r2_1
  set s4 := (r4.drop 1).headD 0
  obtain ⟨m12, m3, hr⟩ := run_append2 _ _ m s; rw [hr]; clear hr
  obtain ⟨m1, m2, hr⟩ := run_append2 _ (negR4BodyClear g2 (r4.drop 3) s4 poolR4) m12 s; rw [hr]; clear hr
  set tgts := [u0_hi.headD 0, (u0_hi.drop 1).headD 0, u1.headD 0, (u1.drop 1).headD 0,
    (u1.drop 2).headD 0, (r3.drop 3).headD 0, sgnM2, r5_0, r1_0, r2_0]
  have hf := r4FreeProg27_spec y0r y1 y2 y3 u0_hi u1 g2 r3 r4 scExtra sgnM2 r5_0 r5_1 r1_0 r1_1 r2_0 r2_1
    hnd hy0r hy1 hy2 hy3 hu0 hu1 hg2 hr3 hr4 hse s m1 hu0_v hu1_v hr3_0 hr3_1 hr3_2 hr3_3 hsgn hr5_0 hr5_1 hr1_0 hr1_1 hr2_0 hr2_1 hse0
  set s1 := run (r4FreeProg27 y0r y1 y2 y3 u0_hi u1 g2 r3 sgnM2 r5_0 r1_0 r2_0) m1 s
  have htgts_cnt : ∀ w, tgts.count w ≤ (u0_hi.take 2).count w + (u1.take 3).count w +
      (r3.take 4).count w + ([sgnM2, r5_0, r1_0, r2_0] : List Wire).count w := by
    intro w
    have hu0_2 : u0_hi.take 2 = [u0_hi.headD 0, (u0_hi.drop 1).headD 0] := by
      rcases u0_hi with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> try (simp at hu0)
      rfl
    have hu1_3 : u1.take 3 = [u1.headD 0, (u1.drop 1).headD 0, (u1.drop 2).headD 0] := by
      rcases u1 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> try (simp at hu1)
      rfl
    have hr3_4 : r3.take 4 = [r3.headD 0, (r3.drop 1).headD 0, (r3.drop 2).headD 0, (r3.drop 3).headD 0] := by
      rcases r3 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ <;> try (simp at hr3)
      rfl
    rw [hu0_2, hu1_3, hr3_4]; simp only [tgts, W4_Toom4_Square.count_cons_eq, List.count_nil]; omega
  have hnd_body : (g2 ++ r4.drop 3 ++ [s4] ++ poolR4).Nodup :=
    nodup_of_count_le_local hnd (fun w => by
      have h1 := l_count_r4_02_d3 r4 hr4 w; have h2 := l_count_u0_hi_pool27 u0_hi hu0 w
      have h3 := W4_Toom4_Square.count_take_le u1 3 w; have h4 := W4_Toom4_Square.count_take_le r3 4 w
      simp only [poolR4, r4PoolOf27, s4, List.count_append, W4_Toom4_Square.count_cons_eq, List.count_nil] at h1 h2 h3 h4 ⊢; omega)
  have hdisj_gr4 : ∀ q, (q ∈ g2 ∨ q ∈ r4) → q ∉ tgts ++ u0_hi.drop 27 := fun q hq hm => by
    have hc := List.nodup_iff_count.mp hnd q; have ht := htgts_cnt q
    have hu0t := W4_Toom4_Square.count_take_le u0_hi 2 q; have hu0d := W4_Toom4_Square.count_drop_le u0_hi 27 q
    have hu1t := W4_Toom4_Square.count_take_le u1 3 q; have hr3t := W4_Toom4_Square.count_take_le r3 4 q
    have hp2' := List.count_pos_iff.mpr hm
    simp only [List.count_append, W4_Toom4_Square.count_cons_eq, List.count_nil] at hc ht hu0t hu0d hu1t hr3t hp2'
    rcases hq with hq|hq <;> (have hpos1 := List.count_pos_iff.mpr hq; omega)
  have hs1_g2 : regValue g2 s1.basis = regValue g2 s.basis :=
    regValue_congr g2 _ _ (fun q hq => hf.2.2.2 q (hdisj_gr4 q (Or.inl hq)))
  have hs1_r4 : ∀ q ∈ r4, s1.basis q = s.basis q := fun q hq => hf.2.2.2 q (hdisj_gr4 q (Or.inr hq))
  have hs1_pool0 : AllZero poolR4 s1.basis := fun q hq => by
    simp only [poolR4, r4PoolOf27, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with ((((((h | (h | h)) | h) | h) | h) | h) | h)
    · exact hf.2.1 q (by simp [h])
    · rw [h, hs1_r4 _ (headD_mem_of_pos r4 (by omega)), hr4_b0]
    · rw [h, hs1_r4 _ (headD_drop_mem r4 2 (by omega)), hr4_b2]
    · exact hf.2.1 q (by simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]; tauto)
    · exact hf.2.1 q (by simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]; tauto)
    · exact hf.2.1 q (by simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]; tauto)
    · exact hf.2.1 q (by simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]; tauto)
    · exact hf.2.1 q (by simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]; tauto)
  have hbd := negR4BodyClear_spec g2 (r4.drop 3) s4 poolR4 hnd_body hg2 (by simp [hr4])
    (by simp [poolR4, r4PoolOf27, hse, hu0, hu1, hr3]) s1 m2 (by rwa [hs1_g2])
    (by rw [regValue_congr (r4.drop 3) _ s.basis (fun q hq => hs1_r4 q (List.mem_of_mem_drop hq)),
            hs1_r4 s4 (headD_drop_mem r4 1 (by omega)), hs1_g2]; exact hr4_v)
    hs1_pool0
  set s2 := run (negR4BodyClear g2 (r4.drop 3) s4 poolR4) m2 s1
  have hnot_r4 : ∀ q, (q ∈ tgts ∨ q ∈ u0_hi.drop 27) → q ∉ r4 := fun q hq hm =>
    hdisj_gr4 q (Or.inr hm) (by rcases hq with h | h <;> simp [h])
  have hds_sub : ∀ q ∈ r4.drop 3 ++ [s4], q ∈ r4 := fun q hq => by
    simp only [List.mem_append, List.mem_singleton] at hq
    rcases hq with h | rfl
    · exact List.mem_of_mem_drop h
    · exact headD_drop_mem r4 1 (by omega)
  have hres := r4RestoreProg27_spec y0r y1 y2 y3 u0_hi u1 g2 r3 r4 scExtra sgnM2 r5_0 r5_1 r1_0 r1_1 r2_0 r2_1
    hnd hy0r hy1 hy2 hy3 hu0 hu1 hg2 hr3 hr4 hse s s2 m3 hu0_v hu1_v hr3_3 hsgn hr5_0 hr1_0 hr2_0
    (by rw [hbd.2.2.2 _ (fun hm => hnot_r4 _ (Or.inr (headD_mem_of_pos (u0_hi.drop 27) (by simp [hu0]))) (hds_sub _ hm)), hf.2.2.1])
    (fun q hq => by
      have hqd27 : q ∈ u0_hi.drop 27 := by rw [show (28 : Nat) = 27 + 1 by omega, ← List.drop_drop] at hq; exact List.mem_of_mem_drop hq
      rw [hbd.2.2.2 q (fun hm => hnot_r4 q (Or.inr hqd27) (hds_sub q hm)), hf.2.1 q (by simp [hq])])
    (fun q hq => by
      rw [hbd.2.2.2 q (fun hm => hnot_r4 q (Or.inl hq) (hds_sub q hm))]
      have hq_sub : q ∈ u0_hi.take 2 ++ u1.take 3 ++ r3.take 4 ++ [sgnM2, r5_0, r5_1, r1_0, r1_1, r2_0, r2_1] :=
        l_count_mem_of_le (fun w => by
          have htc := htgts_cnt w
          have hsub : ([sgnM2, r5_0, r1_0, r2_0] : List Wire).count w ≤
              ([sgnM2, r5_0, r5_1, r1_0, r1_1, r2_0, r2_1] : List Wire).count w :=
            (List.Sublist.cons₂ sgnM2 (List.Sublist.cons₂ r5_0 (List.Sublist.cons r5_1
              (List.Sublist.cons₂ r1_0 (List.Sublist.cons r1_1 (List.Sublist.cons₂ r2_0
                (List.Sublist.cons r2_1 List.Sublist.slnil))))))).count_le w
          exact le_trans htc (by simp only [List.count_append]; omega)) hq
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq_sub
      exact hf.2.1 q (by simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]; tauto))
    (fun q hq => by
      simp only [List.mem_append, not_or] at hq
      rw [hbd.2.2.2 q (fun hm => hq.1.1 (hds_sub q hm)),
          hf.2.2.2 q (by simp only [List.mem_append, not_or]; exact ⟨hq.1.2, hq.2⟩)])
  have hr4_sp : r4 = r4.headD 0 :: (r4.drop 1).headD 0 :: (r4.drop 2).headD 0 :: r4.drop 3 := by
    rcases r4 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> try (simp at hr4)
    rfl
  have hr4_nd : r4.Nodup := nodup_of_count_le_local hnd (fun w => by simp only [List.count_append]; omega)
  have hr4_nd3 : (r4.headD 0 :: (r4.drop 1).headD 0 :: (r4.drop 2).headD 0 :: r4.drop 3).Nodup := hr4_sp ▸ hr4_nd
  simp only [List.nodup_cons, List.mem_cons, not_or] at hr4_nd3
  refine ⟨hres.1.trans (hbd.1.trans hf.1), fun q hq => ?_, hres.2.2⟩
  rw [hres.2.1 q hq]
  rw [hr4_sp] at hq; simp only [List.mem_cons] at hq
  rcases hq with rfl | rfl | rfl | hq
  · rw [hbd.2.2.2 _ (by simp only [List.mem_append, List.mem_singleton, not_or]; exact ⟨hr4_nd3.1.2.2, hr4_nd3.1.1⟩),
        hs1_r4 _ (headD_mem_of_pos r4 (by omega)), hr4_b0]
  · exact hbd.2.2.1
  · rw [hbd.2.2.2 _ (by simp only [List.mem_append, List.mem_singleton, not_or]; exact ⟨hr4_nd3.2.2.1, Ne.symm hr4_nd3.2.1.1⟩),
        hs1_r4 _ (headD_drop_mem r4 2 (by omega)), hr4_b2]
  · exact hbd.2.1 q hq

theorem makeR34R34_stat {U : List Wire} (y0r y1 y2 y3 r3 r4 sc34 : List Wire)
    (r5_0 r5_1 r1_0 r1_1 r2_0 r2_1 : Wire)
    (hctx : CtxOK U (y0r ++ y1 ++ y2 ++ y3 ++ r3 ++ r4 ++ sc34 ++ [r5_0, r5_1, r1_0, r1_1, r2_0, r2_1]))
    (hy0r : y0r.length = 63) (hy1 : y1.length = 64) (hy2 : y2.length = 64) (hy3 : y3.length = 64)
    (hr3 : r3.length = 136) (hr4 : r4.length = 135) (hsc : 210 ≤ sc34.length) :
    ProgStat U (makeR34R34 y0r y1 y2 y3 r3 r4 sc34 r5_0 r5_1 r1_0 r1_1 r2_0 r2_1) makeR34R34Cnt := by
  unfold makeR34R34 makeR34R34Cnt; dsimp only
  set u0_hi := sc34.take 66; set s1 := sc34.drop 66; set u1 := s1.take 67
  set s2 := s1.drop 67; set g2 := s2.take 67; set s3 := s2.drop 67
  set sgnM2 := s3.headD 0; set scExtra := s3.tail.take 9
  have hcnt : ∀ w, u0_hi.count w + u1.count w + g2.count w +
      ([sgnM2] : List Wire).count w + scExtra.count w ≤ sc34.count w := by
    intro w
    have h1 := l_count_take_drop sc34 66 w; have h2 := l_count_take_drop s1 67 w
    have h3 := l_count_take_drop s2 67 w
    have hs3_l : 10 ≤ s3.length := by simp [s3, s2, s1]; omega
    have h4 := l_count_headD_tail s3 (by omega) w
    have h5 := W4_Toom4_Square.count_take_le s3.tail 9 w
    dsimp only [u0_hi, s1, u1, s2, g2, s3, sgnM2, scExtra] at h1 h2 h3 h4 h5 ⊢; omega
  have hu0_l : u0_hi.length = 66 := by simp [u0_hi]; omega
  have hu1_l : u1.length = 67 := by simp [u1, s1]; omega
  have hg2_l : g2.length = 67 := by simp [g2, s2, s1]; omega
  have hse_l : scExtra.length = 9 := by simp [scExtra, s3, s2, s1]; omega
  have hc_u0 : CtxOK U (y0r ++ y2 ++ u0_hi) := CtxOK.of_count_le hctx (fun w => by have := hcnt w; simp only [List.count_append]; omega)
  have hc_u1 : CtxOK U (y1 ++ y3 ++ u1) := CtxOK.of_count_le hctx (fun w => by have := hcnt w; simp only [List.count_append]; omega)
  have hc_g2 : CtxOK U (u0_hi ++ u1 ++ g2) := CtxOK.of_count_le hctx (fun w => by have := hcnt w; simp only [List.count_append]; omega)
  have hc_r3 : CtxOK U (g2 ++ r3.drop 3 ++ r4) := CtxOK.of_count_le hctx (fun w => by
    have := hcnt w; have := W4_Toom4_Square.count_drop_le r3 3 w; simp only [List.count_append]; omega)
  have hc_oad : CtxOK U (u0_hi ++ u1 ++ g2 ++ [sgnM2]) := CtxOK.of_count_le hctx (fun w => by have := hcnt w; simp only [List.count_append]; omega)
  have hc_r4w : CtxOK U (y0r ++ y1 ++ y2 ++ y3 ++ u0_hi ++ u1 ++ g2 ++ r3 ++ r4 ++ scExtra ++ [sgnM2, r5_0, r5_1, r1_0, r1_1, r2_0, r2_1]) :=
    CtxOK.of_count_le hctx (fun w => by
      have h := hcnt w
      have hsgn : ([sgnM2, r5_0, r5_1, r1_0, r1_1, r2_0, r2_1] : List Wire).count w =
          ([sgnM2] : List Wire).count w + ([r5_0, r5_1, r1_0, r1_1, r2_0, r2_1] : List Wire).count w := by
        rw [← List.count_append]; rfl
      simp only [List.count_append]; omega)
  have h_u0 := addShiftedOop_stat y0r y2 1 u0_hi hc_u0
  have h_u1 := addShiftedOop_stat y1 y3 2 u1 hc_u1
  have h_g2 := addOutOfPlace_stat u0_hi u1 g2 hc_g2
  have h_r3 := negR3BodyMake_stat g2 (r3.drop 3) r4 hc_r3 hg2_l (by simp [hr3]) (by omega)
  have h_ug2 := uncomputeAddOop0T_stat u0_hi u1 g2 hc_g2
  have h_om := oddAbsDiffHalfMake_stat u0_hi u1 g2 sgnM2 hc_oad
  have h_r4 := r4SqWrapMakeR34_stat y0r y1 y2 y3 u0_hi u1 g2 r3 r4 scExtra sgnM2 r5_0 r5_1 r1_0 r1_1 r2_0 r2_1
    hc_r4w hy0r hy1 hy2 hy3 hu0_l hu1_l hg2_l hr3 hr4 hse_l
  have h_oc := oddAbsDiffHalfClear_stat u0_hi u1 g2 sgnM2 hc_oad
  have h_uu1 := uncomputeAddShiftedOop0T_stat y1 y3 2 u1 hc_u1
  have h_uu0 := uncomputeAddShiftedOop0T_stat y0r y2 1 u0_hi hc_u0
  simp only [hy0r, hy1, hy2, hy3, hu0_l, hu1_l, hg2_l] at h_u0 h_u1 h_g2 h_ug2 h_om h_oc h_uu1 h_uu0
  exact (((((((((h_u0.append h_u1).append h_g2).append h_r3).append h_ug2).append
    h_om).append h_r4).append h_oc).append h_uu1).append h_uu0)

theorem clearR43R34_stat {U : List Wire} (y0r y1 y2 y3 r3 r4 sc34 : List Wire)
    (r5_0 r5_1 r1_0 r1_1 r2_0 r2_1 : Wire)
    (hctx : CtxOK U (y0r ++ y1 ++ y2 ++ y3 ++ r3 ++ r4 ++ sc34 ++ [r5_0, r5_1, r1_0, r1_1, r2_0, r2_1]))
    (hy0r : y0r.length = 63) (hy1 : y1.length = 64) (hy2 : y2.length = 64) (hy3 : y3.length = 64)
    (hr3 : r3.length = 136) (hr4 : r4.length = 135) (hsc : 210 ≤ sc34.length) :
    ProgStat U (clearR43R34 y0r y1 y2 y3 r3 r4 sc34 r5_0 r5_1 r1_0 r1_1 r2_0 r2_1) clearR43R34Cnt := by
  unfold clearR43R34 clearR43R34Cnt; dsimp only
  set u0_hi := sc34.take 66; set s1 := sc34.drop 66; set u1 := s1.take 67
  set s2 := s1.drop 67; set g2 := s2.take 67; set s3 := s2.drop 67
  set sgnM2 := s3.headD 0; set scExtra := s3.tail.take 9
  have hcnt : ∀ w, u0_hi.count w + u1.count w + g2.count w +
      ([sgnM2] : List Wire).count w + scExtra.count w ≤ sc34.count w := by
    intro w
    have h1 := l_count_take_drop sc34 66 w; have h2 := l_count_take_drop s1 67 w
    have h3 := l_count_take_drop s2 67 w
    have hs3_l : 10 ≤ s3.length := by simp [s3, s2, s1]; omega
    have h4 := l_count_headD_tail s3 (by omega) w
    have h5 := W4_Toom4_Square.count_take_le s3.tail 9 w
    dsimp only [u0_hi, s1, u1, s2, g2, s3, sgnM2, scExtra] at h1 h2 h3 h4 h5 ⊢; omega
  have hu0_l : u0_hi.length = 66 := by simp [u0_hi]; omega
  have hu1_l : u1.length = 67 := by simp [u1, s1]; omega
  have hg2_l : g2.length = 67 := by simp [g2, s2, s1]; omega
  have hse_l : scExtra.length = 9 := by simp [scExtra, s3, s2, s1]; omega
  have hc_u0 : CtxOK U (y0r ++ y2 ++ u0_hi) := CtxOK.of_count_le hctx (fun w => by have := hcnt w; simp only [List.count_append]; omega)
  have hc_u1 : CtxOK U (y1 ++ y3 ++ u1) := CtxOK.of_count_le hctx (fun w => by have := hcnt w; simp only [List.count_append]; omega)
  have hc_g2 : CtxOK U (u0_hi ++ u1 ++ g2) := CtxOK.of_count_le hctx (fun w => by have := hcnt w; simp only [List.count_append]; omega)
  have hc_r3 : CtxOK U (g2 ++ r3.drop 3 ++ r4) := CtxOK.of_count_le hctx (fun w => by
    have := hcnt w; have := W4_Toom4_Square.count_drop_le r3 3 w; simp only [List.count_append]; omega)
  have hc_oad : CtxOK U (u0_hi ++ u1 ++ g2 ++ [sgnM2]) := CtxOK.of_count_le hctx (fun w => by have := hcnt w; simp only [List.count_append]; omega)
  have hc_r4w : CtxOK U (y0r ++ y1 ++ y2 ++ y3 ++ u0_hi ++ u1 ++ g2 ++ r3 ++ r4 ++ scExtra ++ [sgnM2, r5_0, r5_1, r1_0, r1_1, r2_0, r2_1]) :=
    CtxOK.of_count_le hctx (fun w => by
      have h := hcnt w
      have hsgn : ([sgnM2, r5_0, r5_1, r1_0, r1_1, r2_0, r2_1] : List Wire).count w =
          ([sgnM2] : List Wire).count w + ([r5_0, r5_1, r1_0, r1_1, r2_0, r2_1] : List Wire).count w := by
        rw [← List.count_append]; rfl
      simp only [List.count_append]; omega)
  have h_u0 := addShiftedOop_stat y0r y2 1 u0_hi hc_u0
  have h_u1 := addShiftedOop_stat y1 y3 2 u1 hc_u1
  have h_om := oddAbsDiffHalfMake_stat u0_hi u1 g2 sgnM2 hc_oad
  have h_r4 := r4SqWrapClearR34_stat y0r y1 y2 y3 u0_hi u1 g2 r3 r4 scExtra sgnM2 r5_0 r5_1 r1_0 r1_1 r2_0 r2_1
    hc_r4w hy0r hy1 hy2 hy3 hu0_l hu1_l hg2_l hr3 hr4 hse_l
  have h_oc := oddAbsDiffHalfClear_stat u0_hi u1 g2 sgnM2 hc_oad
  have h_g2 := addOutOfPlace_stat u0_hi u1 g2 hc_g2
  have h_r3 := negR3BodyClear_stat g2 (r3.drop 3) r4 hc_r3 hg2_l (by simp [hr3]) (by omega)
  have h_ug2 := uncomputeAddOop0T_stat u0_hi u1 g2 hc_g2
  have h_uu1 := uncomputeAddShiftedOop0T_stat y1 y3 2 u1 hc_u1
  have h_uu0 := uncomputeAddShiftedOop0T_stat y0r y2 1 u0_hi hc_u0
  simp only [hy0r, hy1, hy2, hy3, hu0_l, hu1_l, hg2_l] at h_u0 h_u1 h_om h_oc h_g2 h_ug2 h_uu1 h_uu0
  exact (((((((((h_u0.append h_u1).append h_om).append h_r4).append h_oc).append
    h_g2).append h_r3).append h_ug2).append h_uu1).append h_uu0)

/-- Negated `(R3, R4)` leaf values matching `negR3BodyMake` & `negR4BodyMake`. -/
def NegR3Val (y0r y1 y2 y3 : Nat) (r3 : List Wire) (b : BasisState) : Prop :=
  b (r3.headD 0) = false ∧ b ((r3.drop 1).headD 0) = false ∧ b ((r3.drop 2).headD 0) = false ∧
  regValue (r3.drop 3) b = (2 ^ 133 - (iv_r3 y0r y1 y2 y3) / 8) % 2 ^ 133

def NegR4Val (y0r y1 y2 y3 : Nat) (r4 : List Wire) (b : BasisState) : Prop :=
  b (r4.headD 0) = false ∧ b ((r4.drop 2).headD 0) = false ∧
  (regValue (r4.drop 3) b : Int) - (OptSquareCore.b2n (b ((r4.drop 1).headD 0)) : Int) * (2 ^ 132 : Int) =
    -(((iv_r4 y0r y1 y2 y3) / 8 : Nat) : Int)

def LeafValuesR34 (y0r y1 y2 y3 : Nat) (L : LeafRegs) (b : BasisState) : Prop :=
  regValue L.r0Hi b = (y0r * y0r + y0r) / 2 ∧
  regValue L.r1 b = iv_r1 y0r y1 y2 y3 ∧
  regValue L.r2 b = iv_r2 y0r y1 y2 y3 ∧
  NegR3Val y0r y1 y2 y3 L.r3 b ∧
  NegR4Val y0r y1 y2 y3 L.r4 b ∧
  regValue L.r5 b = iv_r5 y0r y1 y2 y3 ∧
  regValue L.r6Hi b = y3 * y3 / 4

private theorem makeR34R34_spec (y0r y1 y2 y3 r3 r4 sc34 : List Wire)
    (r5_0 r5_1 r1_0 r1_1 r2_0 r2_1 : Wire)
    (hnd : (y0r ++ y1 ++ y2 ++ y3 ++ r3 ++ r4 ++ sc34 ++ [r5_0, r5_1, r1_0, r1_1, r2_0, r2_1]).Nodup)
    (hy0r : y0r.length = 63) (hy1 : y1.length = 64) (hy2 : y2.length = 64) (hy3 : y3.length = 64)
    (hr3 : r3.length = 136) (hr4 : r4.length = 135) (hsc : 210 ≤ sc34.length)
    (s0 : State) (m : List Bool)
    (hr3_0 : AllZero r3 s0.basis) (hr4_0 : AllZero r4 s0.basis) (hsc_0 : AllZero sc34 s0.basis)
    (hr5_0 : s0.basis r5_0 = s0.basis (y3.headD 0)) (hr5_1 : s0.basis r5_1 = false)
    (hr1_0 : s0.basis r1_0 = !(s0.basis (y1.headD 0) ^^ s0.basis (y2.headD 0) ^^ s0.basis (y3.headD 0))) (hr1_1 : s0.basis r1_1 = false)
    (hr2_0 : s0.basis r2_0 = !(s0.basis (y1.headD 0) ^^ s0.basis (y2.headD 0) ^^ s0.basis (y3.headD 0))) (hr2_1 : s0.basis r2_1 = false) :
    let out := run (makeR34R34 y0r y1 y2 y3 r3 r4 sc34 r5_0 r5_1 r1_0 r1_1 r2_0 r2_1) m s0
    out.phase = s0.phase ∧
    NegR3Val (regValue y0r s0.basis) (regValue y1 s0.basis) (regValue y2 s0.basis) (regValue y3 s0.basis) r3 out.basis ∧
    NegR4Val (regValue y0r s0.basis) (regValue y1 s0.basis) (regValue y2 s0.basis) (regValue y3 s0.basis) r4 out.basis ∧
    AllZero sc34 out.basis ∧
    ∀ q, q ∉ r3 ++ r4 ++ sc34 → out.basis q = s0.basis q := by
  unfold makeR34R34; dsimp only
  set u0_hi := sc34.take 66; set l1 := sc34.drop 66; set u1 := l1.take 67
  set l2 := l1.drop 67; set g2 := l2.take 67; set l3 := l2.drop 67
  set sgnM2 := l3.headD 0; set scExtra := l3.tail.take 9; set rem34 := l3.tail.drop 9
  set y0rV := regValue y0r s0.basis; set y1V := regValue y1 s0.basis
  set y2V := regValue y2 s0.basis; set y3V := regValue y3 s0.basis
  have hcnt : ∀ w, u0_hi.count w + u1.count w + g2.count w +
      ([sgnM2] : List Wire).count w + scExtra.count w + rem34.count w = sc34.count w := by
    intro w
    have h1 := l_count_take_drop sc34 66 w; have h2 := l_count_take_drop l1 67 w
    have h3 := l_count_take_drop l2 67 w
    have hl3 : 10 ≤ l3.length := by simp [l3, l2, l1]; omega
    have h4 := l_count_headD_tail l3 (by omega) w
    have h5 := l_count_take_drop l3.tail 9 w
    dsimp only [u0_hi, l1, u1, l2, g2, l3, sgnM2, scExtra, rem34] at h1 h2 h3 h4 h5 ⊢; omega
  have hu0_l : u0_hi.length = 66 := by simp [u0_hi]; omega
  have hu1_l : u1.length = 67 := by simp [u1, l1]; omega
  have hg2_l : g2.length = 67 := by simp [g2, l2, l1]; omega
  have hse_l : scExtra.length = 9 := by simp [scExtra, l3, l2, l1]; omega
  have hy0r_lt : y0rV < 2 ^ 63 := by simpa [hy0r] using regValue_lt y0r s0.basis
  have hy1_lt : y1V < 2 ^ 64 := by simpa [hy1] using regValue_lt y1 s0.basis
  have hy2_lt : y2V < 2 ^ 64 := by simpa [hy2] using regValue_lt y2 s0.basis
  have hy3_lt : y3V < 2 ^ 64 := by simpa [hy3] using regValue_lt y3 s0.basis
  obtain ⟨m_pre8, m10, hr⟩ := run_append2 _ _ m s0; rw [hr]; clear hr
  obtain ⟨m_pre7, m9, hr⟩ := run_append2 _ _ m_pre8 s0; rw [hr]; clear hr
  obtain ⟨m_pre6, m8, hr⟩ := run_append2 _ _ m_pre7 s0; rw [hr]; clear hr
  obtain ⟨m_pre5, m7, hr⟩ := run_append2 _ _ m_pre6 s0; rw [hr]; clear hr
  obtain ⟨m_pre4, m6, hr⟩ := run_append2 _ _ m_pre5 s0; rw [hr]; clear hr
  obtain ⟨m_pre3, m5, hr⟩ := run_append2 _ _ m_pre4 s0; rw [hr]; clear hr
  obtain ⟨m_pre2, m4, hr⟩ := run_append2 _ _ m_pre3 s0; rw [hr]; clear hr
  obtain ⟨m_pre1, m3, hr⟩ := run_append2 _ _ m_pre2 s0; rw [hr]; clear hr
  obtain ⟨m1, m2, hr⟩ := run_append2 _ _ m_pre1 s0; rw [hr]; clear hr
  let allW := y0r ++ y1 ++ y2 ++ y3 ++ r3 ++ r4 ++ sc34 ++ [r5_0, r5_1, r1_0, r1_1, r2_0, r2_1]
  have hnd_u0 : (y0r ++ y2 ++ u0_hi).Nodup := nodup_of_count_le_local hnd (fun w => by have := hcnt w; simp only [List.count_append]; omega)
  obtain ⟨hp1, h1_u0, h1_fr⟩ := addShiftedOop_spec y0r y2 1 u0_hi hnd_u0 (by omega) (by omega) (by omega) s0 m1
    (fun q hq => hsc_0 q (l_count_mem_of_le (fun w => by have := hcnt w; omega) hq))
  set st1 := run (addShiftedOop y0r y2 1 u0_hi) m1 s0
  have hst1_u0 : regValue u0_hi st1.basis = y0rV + 2 * y2V := by rw [h1_u0, hu0_l, Nat.mod_eq_of_lt (by omega)]; dsimp only [y0rV, y2V]; omega
  have h1_disj : ∀ (sub : List Wire), (∀ w, u0_hi.count w + sub.count w ≤ allW.count w) → ∀ q ∈ sub, st1.basis q = s0.basis q :=
    fun sub hle q hq => h1_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have := hle w; dsimp only [allW] at this; omega) hq)
  have hnd_u1 : (y1 ++ y3 ++ u1).Nodup := nodup_of_count_le_local hnd (fun w => by have := hcnt w; simp only [List.count_append]; omega)
  obtain ⟨hp2, h2_u1, h2_fr⟩ := addShiftedOop_spec y1 y3 2 u1 hnd_u1 (by omega) (by omega) (by omega) st1 m2
    (fun q hq => (h1_disj u1 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq).trans
      (hsc_0 q (l_count_mem_of_le (fun w => by have := hcnt w; omega) hq)))
  set st2 := run (addShiftedOop y1 y3 2 u1) m2 st1
  have hst2_u1 : regValue u1 st2.basis = y1V + 4 * y3V := by
    rw [h2_u1, regValue_congr y1 _ _ (h1_disj y1 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega)),
        regValue_congr y3 _ _ (h1_disj y3 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega)),
        hu1_l, Nat.mod_eq_of_lt (by omega)]; dsimp only [y1V, y3V]; omega
  have h2_disj : ∀ (sub : List Wire), (∀ w, u1.count w + sub.count w ≤ allW.count w) → ∀ q ∈ sub, st2.basis q = st1.basis q :=
    fun sub hle q hq => h2_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have := hle w; dsimp only [allW] at this; omega) hq)
  have hst2_u0 : regValue u0_hi st2.basis = y0rV + 2 * y2V :=
    (regValue_congr u0_hi _ _ (h2_disj u0_hi (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega))).trans hst1_u0
  have hnd_g2 : (u0_hi ++ u1 ++ g2).Nodup := nodup_of_count_le_local hnd (fun w => by have := hcnt w; simp only [List.count_append]; omega)
  obtain ⟨hp3, h3_g2, h3_fr⟩ := addOutOfPlace_spec u0_hi u1 g2 hnd_g2 (by omega) (by omega) st2 m3
    (fun q hq => ((h2_disj g2 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq).trans
      (h1_disj g2 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq)).trans
      (hsc_0 q (l_count_mem_of_le (fun w => by have := hcnt w; omega) hq)))
  set st3 := run (addOutOfPlace u0_hi u1 g2) m3 st2
  have hst3_g2 : regValue g2 st3.basis = y0rV + 2 * y2V + (y1V + 4 * y3V) := by rw [h3_g2, hst2_u0, hst2_u1, hg2_l, Nat.mod_eq_of_lt (by omega)]
  have h3_disj : ∀ (sub : List Wire), (∀ w, g2.count w + sub.count w ≤ allW.count w) → ∀ q ∈ sub, st3.basis q = st2.basis q :=
    fun sub hle q hq => h3_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have := hle w; dsimp only [allW] at this; omega) hq)
  have hnd_r3 : (g2 ++ r3.drop 3 ++ r4).Nodup := nodup_of_count_le_local hnd (fun w => by
    have := hcnt w; have := W4_Toom4_Square.count_drop_le r3 3 w; simp only [List.count_append]; omega)
  have hr3_pres : ∀ q ∈ r3, st3.basis q = s0.basis q := fun q hq =>
    ((h3_disj r3 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq).trans
     (h2_disj r3 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq)).trans
     (h1_disj r3 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq)
  have hr4_pres : ∀ q ∈ r4, st3.basis q = s0.basis q := fun q hq =>
    ((h3_disj r4 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq).trans
     (h2_disj r4 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq)).trans
     (h1_disj r4 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq)
  obtain ⟨hp4, h4_r3, h4_fr⟩ := negR3BodyMake_spec g2 (r3.drop 3) r4 hnd_r3 hg2_l (by simp [hr3]) (by omega) st3 m4
    (fun q hq => (hr3_pres q (List.mem_of_mem_drop hq)).trans (hr3_0 q (List.mem_of_mem_drop hq)))
    (fun q hq => (hr4_pres q hq).trans (hr4_0 q hq))
  set st4 := run (negR3BodyMake g2 (r3.drop 3) r4) m4 st3
  have h4_disj : ∀ (sub : List Wire), (∀ w, r3.count w + sub.count w ≤ allW.count w) → ∀ q ∈ sub, st4.basis q = st3.basis q :=
    fun sub hle q hq => h4_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by
      have h1 := hle w; have h2 := W4_Toom4_Square.count_drop_le r3 3 w; simp only [allW, List.count_append] at h1 h2 ⊢; omega) hq)
  have hst4_g2 : regValue g2 st4.basis = (regValue u0_hi st4.basis + regValue u1 st4.basis) % 2 ^ g2.length := by
    rw [regValue_congr g2 _ _ (h4_disj g2 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega)),
        regValue_congr u0_hi _ _ (fun q hq => (h4_disj u0_hi (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq).trans
          (h3_disj u0_hi (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq)),
        regValue_congr u1 _ _ (fun q hq => (h4_disj u1 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq).trans
          (h3_disj u1 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq))]
    exact h3_g2
  obtain ⟨hp5, h5_g20, h5_fr⟩ := uncomputeAddOop0T_spec u0_hi u1 g2 hnd_g2 (by omega) (by omega) st4 m5 hst4_g2
  set st5 := run (uncomputeAddOop0T u0_hi u1 g2) m5 st4
  have h5_disj : ∀ (sub : List Wire), (∀ w, g2.count w + sub.count w ≤ allW.count w) → ∀ q ∈ sub, st5.basis q = st4.basis q :=
    fun sub hle q hq => h5_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have := hle w; dsimp only [allW] at this; omega) hq)
  have hnd_oad : (u0_hi ++ u1 ++ g2 ++ [sgnM2]).Nodup := nodup_of_count_le_local hnd (fun w => by have := hcnt w; simp only [List.count_append]; omega)
  have hst5_sgn0 : st5.basis sgnM2 = false :=
    (((((h5_disj [sgnM2] (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) sgnM2 (by simp)).trans
      (h4_disj [sgnM2] (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) sgnM2 (by simp))).trans
      (h3_disj [sgnM2] (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) sgnM2 (by simp))).trans
      (h2_disj [sgnM2] (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) sgnM2 (by simp))).trans
      (h1_disj [sgnM2] (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) sgnM2 (by simp))).trans
      (hsc_0 sgnM2 (l_count_mem_of_le (fun w => by have := hcnt w; omega) (by simp : sgnM2 ∈ [sgnM2])))
  obtain ⟨hp6, h6_sgn, h6_g2, h6_fr⟩ := oddAbsDiffHalfMake_spec u0_hi u1 g2 sgnM2 hnd_oad (by omega) (by omega) st5 m6 h5_g20 hst5_sgn0
  set st6 := run (oddAbsDiffHalfMake u0_hi u1 g2 sgnM2) m6 st5
  have hst5_u0 : regValue u0_hi st5.basis = y0rV + 2 * y2V :=
    (regValue_congr u0_hi _ _ (fun q hq => ((h5_disj u0_hi (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq).trans
      (h4_disj u0_hi (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq)).trans
      (h3_disj u0_hi (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq))).trans hst2_u0
  have hst5_u1 : regValue u1 st5.basis = y1V + 4 * y3V :=
    (regValue_congr u1 _ _ (fun q hq => ((h5_disj u1 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq).trans
      (h4_disj u1 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq)).trans
      (h3_disj u1 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq))).trans hst2_u1
  have h6_disj : ∀ (sub : List Wire), (∀ w, (g2.count w + ([sgnM2] : List Wire).count w) + sub.count w ≤ allW.count w) →
      ∀ q ∈ sub, st6.basis q = st5.basis q := fun sub hle q hq =>
    h6_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have := hle w; dsimp only [allW] at this; simp only [List.count_append] at this ⊢; omega) hq)
  have hst6_pres : ∀ (sub : List Wire), (∀ w, (u0_hi.count w + u1.count w + g2.count w + ([sgnM2] : List Wire).count w + r3.count w) + sub.count w ≤ allW.count w) →
      ∀ q ∈ sub, st6.basis q = s0.basis q := fun sub hle q hq =>
    (((((h6_disj sub (fun w => by have := hle w; omega) q hq).trans (h5_disj sub (fun w => by have := hle w; omega) q hq)).trans
      (h4_disj sub (fun w => by have := hle w; omega) q hq)).trans (h3_disj sub (fun w => by have := hle w; omega) q hq)).trans
      (h2_disj sub (fun w => by have := hle w; omega) q hq)).trans (h1_disj sub (fun w => by have := hle w; omega) q hq)
  have hst6_g2_val : regValue g2 st6.basis =
      if y0rV + 2 * y2V < y1V + 4 * y3V then (y1V + 4 * y3V) - (y0rV + 2 * y2V) - 1 else (y0rV + 2 * y2V) - (y1V + 4 * y3V) := by
    rw [h6_g2, hst5_u0, hst5_u1]
  have hQlt : (regValue g2 st6.basis * regValue g2 st6.basis + regValue g2 st6.basis) / 2 < 2 ^ 132 := by
    have hlt_base : 2 * regValue g2 st6.basis + 1 < 10 * 2 ^ 64 := by rw [hst6_g2_val]; split_ifs <;> omega
    have hlt_sq : (2 * regValue g2 st6.basis + 1) ^ 2 < 2 ^ 135 := by
      calc (2 * regValue g2 st6.basis + 1) ^ 2 < (10 * 2 ^ 64) ^ 2 := Nat.pow_lt_pow_left hlt_base (by decide)
        _ = 100 * 2 ^ 128 := by ring
        _ < 128 * 2 ^ 128 := by omega
        _ = 2 ^ 135 := by norm_num
    obtain ⟨q, hq⟩ := oddLeaf_even_sq_add (regValue g2 st6.basis)
    have hdiv : (regValue g2 st6.basis * regValue g2 st6.basis + regValue g2 st6.basis) / 2 = q := by
      have : regValue g2 st6.basis * regValue g2 st6.basis + regValue g2 st6.basis = regValue g2 st6.basis ^ 2 + regValue g2 st6.basis := by ring
      rw [this, hq, Nat.mul_div_cancel_left _ (by omega)]
    rw [hdiv]; nlinarith
  have hr3_nd : r3.Nodup := nodup_of_count_le_local hnd (fun w => by simp only [List.count_append]; omega)
  have hr3_sp : r3 = r3.headD 0 :: (r3.drop 1).headD 0 :: (r3.drop 2).headD 0 :: r3.drop 3 := by
    rcases r3 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> try (simp at hr3)
    rfl
  have hr3_nd3 : (r3.headD 0 :: (r3.drop 1).headD 0 :: (r3.drop 2).headD 0 :: r3.drop 3).Nodup := hr3_sp ▸ hr3_nd
  simp only [List.nodup_cons, List.mem_cons, not_or] at hr3_nd3
  have hr3_65 : ∀ q ∈ r3, st6.basis q = st4.basis q := fun q hq =>
    (h6_disj r3 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq).trans
    (h5_disj r3 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq)
  have hst6_r30 : st6.basis (r3.headD 0) = false := by
    rw [hr3_65 _ (headD_mem_of_pos r3 (by omega)), h4_fr _ hr3_nd3.1.2.2, hr3_pres _ (headD_mem_of_pos r3 (by omega)), hr3_0 _ (headD_mem_of_pos r3 (by omega))]
  have hst6_r31 : st6.basis ((r3.drop 1).headD 0) = false := by
    rw [hr3_65 _ (headD_drop_mem r3 1 (by omega)), h4_fr _ hr3_nd3.2.1.2, hr3_pres _ (headD_drop_mem r3 1 (by omega)), hr3_0 _ (headD_drop_mem r3 1 (by omega))]
  have hst6_r32 : st6.basis ((r3.drop 2).headD 0) = false := by
    rw [hr3_65 _ (headD_drop_mem r3 2 (by omega)), h4_fr _ hr3_nd3.2.2.1, hr3_pres _ (headD_drop_mem r3 2 (by omega)), hr3_0 _ (headD_drop_mem r3 2 (by omega))]
  have hst6_r3d3 : regValue (r3.drop 3) st6.basis = (2 ^ 133 - (regValue g2 st3.basis * regValue g2 st3.basis + regValue g2 st3.basis) / 2) % 2 ^ 133 := by
    rw [regValue_congr (r3.drop 3) _ st4.basis (fun q hq => hr3_65 q (List.mem_of_mem_drop hq)), h4_r3]
  have hst6_y00 : st6.basis (y0r.headD 0) = s0.basis (y0r.headD 0) :=
    hst6_pres y0r (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) _ (headD_mem_of_pos y0r (by omega))
  have hst6_y10 : st6.basis (y1.headD 0) = s0.basis (y1.headD 0) :=
    hst6_pres y1 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) _ (headD_mem_of_pos y1 (by omega))
  have hst6_y20 : st6.basis (y2.headD 0) = s0.basis (y2.headD 0) :=
    hst6_pres y2 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) _ (headD_mem_of_pos y2 (by omega))
  have hst6_y30 : st6.basis (y3.headD 0) = s0.basis (y3.headD 0) :=
    hst6_pres y3 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) _ (headD_mem_of_pos y3 (by omega))
  have hst6_r33 : st6.basis ((r3.drop 3).headD 0) =
      (st6.basis ((g2.drop 1).headD 0) ^^ st6.basis (g2.headD 0) ^^ st6.basis (y1.headD 0)) := by
    have hb_g21 := l_regValue_bit_at g2 st6.basis 1 (by omega)
    have hb_g20 := l_regValue_bit_at g2 st6.basis 0 (by omega)
    have hb_y10 := l_regValue_bit_at y1 s0.basis 0 (by omega)
    simp only [List.drop_zero, Nat.pow_zero, Nat.div_one, Nat.pow_one] at hb_g21 hb_g20 hb_y10
    rw [l_regValue_neg_r3_bit0 r3 st6.basis (regValue g2 st3.basis) hr3
        (by have hlt := regValue_lt g2 st3.basis; rw [hg2_l] at hlt
            have h67 : 2 ^ 67 = 147573952589676412928 := by norm_num
            have h133 : 2 ^ 133 = 10889035741470030830827987437816582766592 := by norm_num
            have hle : regValue g2 st3.basis * regValue g2 st3.basis + regValue g2 st3.basis < 2 ^ 134 := by nlinarith
            omega) hst6_r3d3,
        hb_g21, hb_g20, hst6_y10, hb_y10, hst3_g2, hst6_g2_val,
        show regValue y1 s0.basis % 2 = (y1V + 4 * y3V) % 2 by dsimp only [y1V]; omega]
    exact ECDSAAdd.Entrant.OptSquare.odd_sq_sum_bit3 (y0rV + 2 * y2V) (y1V + 4 * y3V)
  have hst6_sgn : st6.basis sgnM2 = (st6.basis (g2.headD 0) ^^ st6.basis (y0r.headD 0) ^^ st6.basis (y1.headD 0)) := by
    have hb_g20 := l_regValue_bit_at g2 st6.basis 0 (by omega)
    have hb_y00 := l_regValue_bit_at y0r s0.basis 0 (by omega)
    have hb_y10 := l_regValue_bit_at y1 s0.basis 0 (by omega)
    simp only [List.drop_zero, Nat.pow_zero, Nat.div_one] at hb_g20 hb_y00 hb_y10
    rw [h6_sgn, hst5_u0, hst5_u1, hb_g20, hst6_g2_val, hst6_y00, hst6_y10, hb_y00, hb_y10,
        show regValue y0r s0.basis % 2 = (y0rV + 2 * y2V) % 2 by dsimp only [y0rV]; omega,
        show regValue y1 s0.basis % 2 = (y1V + 4 * y3V) % 2 by dsimp only [y1V]; omega]
    exact ECDSAAdd.Entrant.OptSquare.odd_abs_diff_sgn_bit0 (y0rV + 2 * y2V) (y1V + 4 * y3V)
  have hst6_6 : ∀ q ∈ ([r5_0, r5_1, r1_0, r1_1, r2_0, r2_1] : List Wire), st6.basis q = s0.basis q :=
    hst6_pres [r5_0, r5_1, r1_0, r1_1, r2_0, r2_1] (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega)
  have hnd_r4w : (y0r ++ y1 ++ y2 ++ y3 ++ u0_hi ++ u1 ++ g2 ++ r3 ++ r4 ++ scExtra ++ [sgnM2, r5_0, r5_1, r1_0, r1_1, r2_0, r2_1]).Nodup :=
    nodup_of_count_le_local hnd (fun w => by
      have h := hcnt w
      have hsgn : ([sgnM2, r5_0, r5_1, r1_0, r1_1, r2_0, r2_1] : List Wire).count w =
          ([sgnM2] : List Wire).count w + ([r5_0, r5_1, r1_0, r1_1, r2_0, r2_1] : List Wire).count w := by
        rw [← List.count_append]; rfl
      simp only [List.count_append]; omega)
  obtain ⟨hp7, h7_r4b0, h7_r4b2, h7_r4v, h7_fr⟩ := r4SqWrapMakeR34_spec y0r y1 y2 y3 u0_hi u1 g2 r3 r4 scExtra sgnM2 r5_0 r5_1 r1_0 r1_1 r2_0 r2_1
    hnd_r4w hy0r hy1 hy2 hy3 hu0_l hu1_l hg2_l hr3 hr4 hse_l st6 m7 hQlt
    (fun q hq => (hst6_pres r4 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq).trans (hr4_0 q hq))
    (fun q hq => (hst6_pres scExtra (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq).trans
      (hsc_0 q (l_count_mem_of_le (fun w => by have := hcnt w; omega) hq)))
    (by rw [regValue_congr u0_hi _ st5.basis (h6_disj u0_hi (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega)),
            regValue_congr y0r _ s0.basis (hst6_pres y0r (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega)),
            regValue_congr y2 _ s0.basis (hst6_pres y2 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega)), hst5_u0])
    (by rw [regValue_congr u1 _ st5.basis (h6_disj u1 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega)),
            regValue_congr y1 _ s0.basis (hst6_pres y1 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega)),
            regValue_congr y3 _ s0.basis (hst6_pres y3 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega)), hst5_u1])
    hst6_r30 hst6_r31 hst6_r32 hst6_r33 hst6_sgn
    (by rw [hst6_6 r5_0 (by simp), hst6_y30, hr5_0]) (by rw [hst6_6 r5_1 (by simp), hr5_1])
    (by rw [hst6_6 r1_0 (by simp), hst6_y10, hst6_y20, hst6_y30, hr1_0]) (by rw [hst6_6 r1_1 (by simp), hr1_1])
    (by rw [hst6_6 r2_0 (by simp), hst6_y10, hst6_y20, hst6_y30, hr2_0]) (by rw [hst6_6 r2_1 (by simp), hr2_1])
  set st7 := run (r4SqWrapMakeR34 y0r y1 y2 y3 u0_hi u1 g2 r3 r4 scExtra sgnM2 r5_0 r5_1 r1_0 r1_1 r2_0 r2_1) m7 st6
  have h7_disj : ∀ (sub : List Wire), (∀ w, r4.count w + sub.count w ≤ allW.count w) → ∀ q ∈ sub, st7.basis q = st6.basis q :=
    fun sub hle q hq => h7_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have := hle w; dsimp only [allW] at this; omega) hq)
  have hst7_u0 : regValue u0_hi st7.basis = y0rV + 2 * y2V :=
    (regValue_congr u0_hi _ st5.basis (fun q hq => (h7_disj u0_hi (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq).trans
      (h6_disj u0_hi (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq))).trans hst5_u0
  have hst7_u1 : regValue u1 st7.basis = y1V + 4 * y3V :=
    (regValue_congr u1 _ st5.basis (fun q hq => (h7_disj u1 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq).trans
      (h6_disj u1 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq))).trans hst5_u1
  obtain ⟨hp8, h8_g20, h8_sgn0, h8_fr⟩ := oddAbsDiffHalfClear_spec u0_hi u1 g2 sgnM2 hnd_oad (by omega) (by omega) st7 m8
    (by rw [h7_disj [sgnM2] (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) sgnM2 (by simp),
            h6_sgn, hst5_u0, hst5_u1, hst7_u0, hst7_u1])
    (by rw [regValue_congr g2 _ st6.basis (h7_disj g2 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega)),
            hst6_g2_val, hst7_u0, hst7_u1])
  set st8 := run (oddAbsDiffHalfClear u0_hi u1 g2 sgnM2) m8 st7
  have h8_disj : ∀ (sub : List Wire), (∀ w, (g2.count w + ([sgnM2] : List Wire).count w) + sub.count w ≤ allW.count w) →
      ∀ q ∈ sub, st8.basis q = st7.basis q := fun sub hle q hq =>
    h8_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have := hle w; dsimp only [allW] at this; simp only [List.count_append] at this ⊢; omega) hq)
  obtain ⟨hp9, h9_u10, h9_fr⟩ := uncomputeAddShiftedOop0T_spec y1 y3 2 u1 hnd_u1 (by omega) (by omega) (by omega) st8 m9
    (by rw [regValue_congr u1 _ st7.basis (h8_disj u1 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega)), hst7_u1,
            regValue_congr y1 _ s0.basis (fun q hq => ((h8_disj y1 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq).trans
              (h7_disj y1 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq)).trans
              (hst6_pres y1 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq)),
            regValue_congr y3 _ s0.basis (fun q hq => ((h8_disj y3 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq).trans
              (h7_disj y3 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq)).trans
              (hst6_pres y3 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq)),
            hu1_l, Nat.mod_eq_of_lt (by omega)]; dsimp only [y1V, y3V]; omega)
  set st9 := run (uncomputeAddShiftedOop0T y1 y3 2 u1) m9 st8
  have h9_disj : ∀ (sub : List Wire), (∀ w, u1.count w + sub.count w ≤ allW.count w) → ∀ q ∈ sub, st9.basis q = st8.basis q :=
    fun sub hle q hq => h9_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have := hle w; dsimp only [allW] at this; omega) hq)
  obtain ⟨hp10, h10_u00, h10_fr⟩ := uncomputeAddShiftedOop0T_spec y0r y2 1 u0_hi hnd_u0 (by omega) (by omega) (by omega) st9 m10
    (by rw [regValue_congr u0_hi _ st7.basis (fun q hq => (h9_disj u0_hi (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq).trans
              (h8_disj u0_hi (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq)), hst7_u0,
            regValue_congr y0r _ s0.basis (fun q hq => (((h9_disj y0r (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq).trans
              (h8_disj y0r (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq)).trans
              (h7_disj y0r (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq)).trans
              (hst6_pres y0r (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq)),
            regValue_congr y2 _ s0.basis (fun q hq => (((h9_disj y2 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq).trans
              (h8_disj y2 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq)).trans
              (h7_disj y2 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq)).trans
              (hst6_pres y2 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq)),
            hu0_l, Nat.mod_eq_of_lt (by omega)]; dsimp only [y0rV, y2V]; omega)
  set st10 := run (uncomputeAddShiftedOop0T y0r y2 1 u0_hi) m10 st9
  have h10_disj : ∀ (sub : List Wire), (∀ w, u0_hi.count w + sub.count w ≤ allW.count w) → ∀ q ∈ sub, st10.basis q = st9.basis q :=
    fun sub hle q hq => h10_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have := hle w; dsimp only [allW] at this; omega) hq)
  have hr3_eq : ∀ q ∈ r3, st10.basis q = st6.basis q := fun q hq =>
    ((h10_disj r3 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq).trans
     (h9_disj r3 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq)).trans
     ((h8_disj r3 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq).trans
      (h7_disj r3 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq))
  have hr4_eq : ∀ q ∈ r4, st10.basis q = st7.basis q := fun q hq =>
    ((h10_disj r4 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq).trans
     (h9_disj r4 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq)).trans
     (h8_disj r4 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq)
  refine ⟨by rw [hp10, hp9, hp8, hp7, hp6, hp5, hp4, hp3, hp2, hp1], ?_, ?_, ?_, ?_⟩
  · refine ⟨by rw [hr3_eq _ (headD_mem_of_pos r3 (by omega)), hst6_r30],
            by rw [hr3_eq _ (headD_drop_mem r3 1 (by omega)), hst6_r31],
            by rw [hr3_eq _ (headD_drop_mem r3 2 (by omega)), hst6_r32], ?_⟩
    rw [regValue_congr (r3.drop 3) _ st6.basis (fun q hq => hr3_eq q (List.mem_of_mem_drop hq)), hst6_r3d3, hst3_g2]
    congr 2; unfold iv_r3 iv_y0
    obtain ⟨q, hq⟩ := oddLeaf_even_sq_add (y0rV + 2 * y2V + (y1V + 4 * y3V))
    have hlin : 2 * y0rV + 1 + 2 * y1V + 4 * y2V + 8 * y3V = 2 * (y0rV + 2 * y2V + (y1V + 4 * y3V)) + 1 := by omega
    rw [hlin]
    have hs1 : (y0rV + 2 * y2V + (y1V + 4 * y3V)) * (y0rV + 2 * y2V + (y1V + 4 * y3V)) + (y0rV + 2 * y2V + (y1V + 4 * y3V)) =
        (y0rV + 2 * y2V + (y1V + 4 * y3V)) ^ 2 + (y0rV + 2 * y2V + (y1V + 4 * y3V)) := by ring
    rw [hs1, hq, Nat.mul_div_cancel_left _ (by omega)]
    have hs2 : (2 * (y0rV + 2 * y2V + (y1V + 4 * y3V)) + 1) ^ 2 = 1 + 8 * q := by nlinarith
    rw [← pow_two, hs2]; omega
  · refine ⟨by rw [hr4_eq _ (headD_mem_of_pos r4 (by omega)), h7_r4b0],
            by rw [hr4_eq _ (headD_drop_mem r4 2 (by omega)), h7_r4b2], ?_⟩
    rw [regValue_congr (r4.drop 3) _ st7.basis (fun q hq => hr4_eq q (List.mem_of_mem_drop hq)),
        hr4_eq _ (headD_drop_mem r4 1 (by omega)), h7_r4v, hst6_g2_val]
    congr 2
    have hid := ECDSAAdd.Entrant.OptSquare.odd_abs_diff_sq_identity (y0rV + 2 * y2V) (y1V + 4 * y3V)
    have ha : 2 * (y0rV + 2 * y2V) + 1 = 2 * y0rV + 1 + 4 * y2V := by omega
    rw [ha] at hid
    set g := if y0rV + 2 * y2V < y1V + 4 * y3V then y1V + 4 * y3V - (y0rV + 2 * y2V) - 1 else y0rV + 2 * y2V - (y1V + 4 * y3V)
    obtain ⟨q, hq⟩ := oddLeaf_even_sq_add g
    have hs1 : g * g + g = g ^ 2 + g := by ring
    rw [hs1, hq, Nat.mul_div_cancel_left _ (by omega)]
    unfold iv_r4 iv_y0; rw [← hid]
    have hs2 : (2 * g + 1) ^ 2 = 1 + 8 * q := by
      calc (2 * g + 1) ^ 2 = 4 * (g ^ 2 + g) + 1 := by ring
        _ = 4 * (2 * q) + 1 := by rw [hq]
        _ = 1 + 8 * q := by ring
    rw [hs2]; omega
  · intro q hq
    have hqm : q ∈ u0_hi ++ u1 ++ g2 ++ [sgnM2] ++ scExtra ++ rem34 :=
      l_count_mem_of_le (fun w => by have := hcnt w; simp only [List.count_append]; omega) hq
    simp only [List.mem_append, List.mem_singleton] at hqm
    rcases hqm with ((((hu0m | hu1m) | hg2m) | rfl) | hsem) | hremm
    · exact h10_u00 q hu0m
    · rw [h10_disj u1 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hu1m, h9_u10 q hu1m]
    · rw [h10_disj g2 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hg2m,
          h9_disj g2 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hg2m, h8_g20 q hg2m]
    · rw [h10_disj [sgnM2] (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) sgnM2 (by simp),
          h9_disj [sgnM2] (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) sgnM2 (by simp), h8_sgn0]
    · rw [h10_disj scExtra (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hsem,
          h9_disj scExtra (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hsem,
          h8_disj scExtra (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hsem,
          h7_disj scExtra (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hsem,
          hst6_pres scExtra (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hsem, hsc_0 q hq]
    · rw [h10_disj rem34 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hremm,
          h9_disj rem34 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hremm,
          h8_disj rem34 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hremm,
          h7_disj rem34 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hremm,
          hst6_pres rem34 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hremm, hsc_0 q hq]
  · intro q hq
    simp only [List.mem_append, not_or] at hq
    have hq_sc : ∀ sub : List Wire, (∀ w, sub.count w ≤ sc34.count w) → q ∉ sub := fun sub hle hm =>
      hq.2 (l_count_mem_of_le hle hm)
    rw [h10_fr q (hq_sc u0_hi (fun w => by have := hcnt w; omega)),
        h9_fr q (hq_sc u1 (fun w => by have := hcnt w; omega)),
        h8_fr q (hq_sc (g2 ++ [sgnM2]) (fun w => by have := hcnt w; simp only [List.count_append]; omega)),
        h7_fr q hq.1.2,
        h6_fr q (hq_sc (g2 ++ [sgnM2]) (fun w => by have := hcnt w; simp only [List.count_append]; omega)),
        h5_fr q (hq_sc g2 (fun w => by have := hcnt w; omega)),
        h4_fr q (fun hm => hq.1.1 (List.mem_of_mem_drop hm)),
        h3_fr q (hq_sc g2 (fun w => by have := hcnt w; omega)),
        h2_fr q (hq_sc u1 (fun w => by have := hcnt w; omega)),
        h1_fr q (hq_sc u0_hi (fun w => by have := hcnt w; omega))]

private theorem clearR43R34_spec (y0r y1 y2 y3 r3 r4 sc34 : List Wire)
    (r5_0 r5_1 r1_0 r1_1 r2_0 r2_1 : Wire)
    (hnd : (y0r ++ y1 ++ y2 ++ y3 ++ r3 ++ r4 ++ sc34 ++ [r5_0, r5_1, r1_0, r1_1, r2_0, r2_1]).Nodup)
    (hy0r : y0r.length = 63) (hy1 : y1.length = 64) (hy2 : y2.length = 64) (hy3 : y3.length = 64)
    (hr3 : r3.length = 136) (hr4 : r4.length = 135) (hsc : 210 ≤ sc34.length)
    (s0 : State) (m : List Bool)
    (hr3_v : NegR3Val (regValue y0r s0.basis) (regValue y1 s0.basis) (regValue y2 s0.basis) (regValue y3 s0.basis) r3 s0.basis)
    (hr4_v : NegR4Val (regValue y0r s0.basis) (regValue y1 s0.basis) (regValue y2 s0.basis) (regValue y3 s0.basis) r4 s0.basis)
    (hsc_0 : AllZero sc34 s0.basis)
    (hr5_0 : s0.basis r5_0 = s0.basis (y3.headD 0)) (hr5_1 : s0.basis r5_1 = false)
    (hr1_0 : s0.basis r1_0 = !(s0.basis (y1.headD 0) ^^ s0.basis (y2.headD 0) ^^ s0.basis (y3.headD 0))) (hr1_1 : s0.basis r1_1 = false)
    (hr2_0 : s0.basis r2_0 = !(s0.basis (y1.headD 0) ^^ s0.basis (y2.headD 0) ^^ s0.basis (y3.headD 0))) (hr2_1 : s0.basis r2_1 = false) :
    let out := run (clearR43R34 y0r y1 y2 y3 r3 r4 sc34 r5_0 r5_1 r1_0 r1_1 r2_0 r2_1) m s0
    out.phase = s0.phase ∧ AllZero r3 out.basis ∧ AllZero r4 out.basis ∧ AllZero sc34 out.basis ∧
    ∀ q, q ∉ r3 ++ r4 ++ sc34 → out.basis q = s0.basis q := by
  unfold clearR43R34; dsimp only
  set u0_hi := sc34.take 66; set l1 := sc34.drop 66; set u1 := l1.take 67
  set l2 := l1.drop 67; set g2 := l2.take 67; set l3 := l2.drop 67
  set sgnM2 := l3.headD 0; set scExtra := l3.tail.take 9; set rem34 := l3.tail.drop 9
  set y0rV := regValue y0r s0.basis; set y1V := regValue y1 s0.basis
  set y2V := regValue y2 s0.basis; set y3V := regValue y3 s0.basis
  have hcnt : ∀ w, u0_hi.count w + u1.count w + g2.count w +
      ([sgnM2] : List Wire).count w + scExtra.count w + rem34.count w = sc34.count w := by
    intro w
    have h1 := l_count_take_drop sc34 66 w; have h2 := l_count_take_drop l1 67 w
    have h3 := l_count_take_drop l2 67 w
    have hl3 : 10 ≤ l3.length := by simp [l3, l2, l1]; omega
    have h4 := l_count_headD_tail l3 (by omega) w
    have h5 := l_count_take_drop l3.tail 9 w
    dsimp only [u0_hi, l1, u1, l2, g2, l3, sgnM2, scExtra, rem34] at h1 h2 h3 h4 h5 ⊢; omega
  have hu0_l : u0_hi.length = 66 := by simp [u0_hi]; omega
  have hu1_l : u1.length = 67 := by simp [u1, l1]; omega
  have hg2_l : g2.length = 67 := by simp [g2, l2, l1]; omega
  have hse_l : scExtra.length = 9 := by simp [scExtra, l3, l2, l1]; omega
  have hy0r_lt : y0rV < 2 ^ 63 := by simpa [hy0r] using regValue_lt y0r s0.basis
  have hy1_lt : y1V < 2 ^ 64 := by simpa [hy1] using regValue_lt y1 s0.basis
  have hy2_lt : y2V < 2 ^ 64 := by simpa [hy2] using regValue_lt y2 s0.basis
  have hy3_lt : y3V < 2 ^ 64 := by simpa [hy3] using regValue_lt y3 s0.basis
  obtain ⟨m_pre8, m10, hr⟩ := run_append2 _ _ m s0; rw [hr]; clear hr
  obtain ⟨m_pre7, m9, hr⟩ := run_append2 _ _ m_pre8 s0; rw [hr]; clear hr
  obtain ⟨m_pre6, m8, hr⟩ := run_append2 _ _ m_pre7 s0; rw [hr]; clear hr
  obtain ⟨m_pre5, m7, hr⟩ := run_append2 _ _ m_pre6 s0; rw [hr]; clear hr
  obtain ⟨m_pre4, m6, hr⟩ := run_append2 _ _ m_pre5 s0; rw [hr]; clear hr
  obtain ⟨m_pre3, m5, hr⟩ := run_append2 _ _ m_pre4 s0; rw [hr]; clear hr
  obtain ⟨m_pre2, m4, hr⟩ := run_append2 _ _ m_pre3 s0; rw [hr]; clear hr
  obtain ⟨m_pre1, m3, hr⟩ := run_append2 _ _ m_pre2 s0; rw [hr]; clear hr
  obtain ⟨m1, m2, hr⟩ := run_append2 _ _ m_pre1 s0; rw [hr]; clear hr
  let allW := y0r ++ y1 ++ y2 ++ y3 ++ r3 ++ r4 ++ sc34 ++ [r5_0, r5_1, r1_0, r1_1, r2_0, r2_1]
  have hnd_u0 : (y0r ++ y2 ++ u0_hi).Nodup := nodup_of_count_le_local hnd (fun w => by have := hcnt w; simp only [List.count_append]; omega)
  obtain ⟨hp1, h1_u0, h1_fr⟩ := addShiftedOop_spec y0r y2 1 u0_hi hnd_u0 (by omega) (by omega) (by omega) s0 m1
    (fun q hq => hsc_0 q (l_count_mem_of_le (fun w => by have := hcnt w; omega) hq))
  set st1 := run (addShiftedOop y0r y2 1 u0_hi) m1 s0
  have hst1_u0 : regValue u0_hi st1.basis = y0rV + 2 * y2V := by rw [h1_u0, hu0_l, Nat.mod_eq_of_lt (by omega)]; dsimp only [y0rV, y2V]; omega
  have h1_disj : ∀ (sub : List Wire), (∀ w, u0_hi.count w + sub.count w ≤ allW.count w) → ∀ q ∈ sub, st1.basis q = s0.basis q :=
    fun sub hle q hq => h1_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have := hle w; dsimp only [allW] at this; omega) hq)
  have hnd_u1 : (y1 ++ y3 ++ u1).Nodup := nodup_of_count_le_local hnd (fun w => by have := hcnt w; simp only [List.count_append]; omega)
  obtain ⟨hp2, h2_u1, h2_fr⟩ := addShiftedOop_spec y1 y3 2 u1 hnd_u1 (by omega) (by omega) (by omega) st1 m2
    (fun q hq => (h1_disj u1 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq).trans
      (hsc_0 q (l_count_mem_of_le (fun w => by have := hcnt w; omega) hq)))
  set st2 := run (addShiftedOop y1 y3 2 u1) m2 st1
  have hst2_u1 : regValue u1 st2.basis = y1V + 4 * y3V := by
    rw [h2_u1, regValue_congr y1 _ _ (h1_disj y1 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega)),
        regValue_congr y3 _ _ (h1_disj y3 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega)),
        hu1_l, Nat.mod_eq_of_lt (by omega)]; dsimp only [y1V, y3V]; omega
  have h2_disj : ∀ (sub : List Wire), (∀ w, u1.count w + sub.count w ≤ allW.count w) → ∀ q ∈ sub, st2.basis q = st1.basis q :=
    fun sub hle q hq => h2_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have := hle w; dsimp only [allW] at this; omega) hq)
  have hst2_u0 : regValue u0_hi st2.basis = y0rV + 2 * y2V :=
    (regValue_congr u0_hi _ _ (h2_disj u0_hi (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega))).trans hst1_u0
  have hnd_oad : (u0_hi ++ u1 ++ g2 ++ [sgnM2]).Nodup := nodup_of_count_le_local hnd (fun w => by have := hcnt w; simp only [List.count_append]; omega)
  have hst2_pres : ∀ (sub : List Wire), (∀ w, (u0_hi.count w + u1.count w) + sub.count w ≤ allW.count w) → ∀ q ∈ sub, st2.basis q = s0.basis q :=
    fun sub hle q hq => (h2_disj sub (fun w => by have := hle w; omega) q hq).trans (h1_disj sub (fun w => by have := hle w; omega) q hq)
  obtain ⟨hp3, h3_sgn, h3_g2, h3_fr⟩ := oddAbsDiffHalfMake_spec u0_hi u1 g2 sgnM2 hnd_oad (by omega) (by omega) st2 m3
    (fun q hq => (hst2_pres g2 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq).trans
      (hsc_0 q (l_count_mem_of_le (fun w => by have := hcnt w; omega) hq)))
    ((hst2_pres [sgnM2] (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) sgnM2 (by simp)).trans
      (hsc_0 sgnM2 (l_count_mem_of_le (fun w => by have := hcnt w; omega) (by simp : sgnM2 ∈ [sgnM2]))))
  set st3 := run (oddAbsDiffHalfMake u0_hi u1 g2 sgnM2) m3 st2
  have h3_disj : ∀ (sub : List Wire), (∀ w, (g2.count w + ([sgnM2] : List Wire).count w) + sub.count w ≤ allW.count w) →
      ∀ q ∈ sub, st3.basis q = st2.basis q := fun sub hle q hq =>
    h3_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have := hle w; dsimp only [allW] at this; simp only [List.count_append] at this ⊢; omega) hq)
  have hst3_pres : ∀ (sub : List Wire), (∀ w, (u0_hi.count w + u1.count w + g2.count w + ([sgnM2] : List Wire).count w) + sub.count w ≤ allW.count w) →
      ∀ q ∈ sub, st3.basis q = s0.basis q := fun sub hle q hq =>
    (h3_disj sub (fun w => by have := hle w; omega) q hq).trans (hst2_pres sub (fun w => by have := hle w; omega) q hq)
  have hst3_g2_val : regValue g2 st3.basis =
      if y0rV + 2 * y2V < y1V + 4 * y3V then (y1V + 4 * y3V) - (y0rV + 2 * y2V) - 1 else (y0rV + 2 * y2V) - (y1V + 4 * y3V) := by
    rw [h3_g2, hst2_u0, hst2_u1]
  have hQlt : (regValue g2 st3.basis * regValue g2 st3.basis + regValue g2 st3.basis) / 2 < 2 ^ 132 := by
    have hlt_base : 2 * regValue g2 st3.basis + 1 < 10 * 2 ^ 64 := by rw [hst3_g2_val]; split_ifs <;> omega
    have hlt_sq : (2 * regValue g2 st3.basis + 1) ^ 2 < 2 ^ 135 := by
      calc (2 * regValue g2 st3.basis + 1) ^ 2 < (10 * 2 ^ 64) ^ 2 := Nat.pow_lt_pow_left hlt_base (by decide)
        _ = 100 * 2 ^ 128 := by ring
        _ < 128 * 2 ^ 128 := by omega
        _ = 2 ^ 135 := by norm_num
    obtain ⟨q, hq⟩ := oddLeaf_even_sq_add (regValue g2 st3.basis)
    have hdiv : (regValue g2 st3.basis * regValue g2 st3.basis + regValue g2 st3.basis) / 2 = q := by
      have : regValue g2 st3.basis * regValue g2 st3.basis + regValue g2 st3.basis = regValue g2 st3.basis ^ 2 + regValue g2 st3.basis := by ring
      rw [this, hq, Nat.mul_div_cancel_left _ (by omega)]
    rw [hdiv]; nlinarith
  have hr3_pres3 : ∀ q ∈ r3, st3.basis q = s0.basis q :=
    hst3_pres r3 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega)
  have hr4_pres3 : ∀ q ∈ r4, st3.basis q = s0.basis q :=
    hst3_pres r4 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega)
  have hst3_y00 : st3.basis (y0r.headD 0) = s0.basis (y0r.headD 0) :=
    hst3_pres y0r (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) _ (headD_mem_of_pos y0r (by omega))
  have hst3_y10 : st3.basis (y1.headD 0) = s0.basis (y1.headD 0) :=
    hst3_pres y1 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) _ (headD_mem_of_pos y1 (by omega))
  have hst3_y20 : st3.basis (y2.headD 0) = s0.basis (y2.headD 0) :=
    hst3_pres y2 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) _ (headD_mem_of_pos y2 (by omega))
  have hst3_y30 : st3.basis (y3.headD 0) = s0.basis (y3.headD 0) :=
    hst3_pres y3 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) _ (headD_mem_of_pos y3 (by omega))
  have hr3_sq_eq : (y0rV + 2 * y2V + (y1V + 4 * y3V)) * (y0rV + 2 * y2V + (y1V + 4 * y3V)) +
      (y0rV + 2 * y2V + (y1V + 4 * y3V)) = 2 * (iv_r3 y0rV y1V y2V y3V / 8) := by
    obtain ⟨q, hq⟩ := oddLeaf_even_sq_add (y0rV + 2 * y2V + (y1V + 4 * y3V))
    have hlin : 2 * y0rV + 1 + 2 * y1V + 4 * y2V + 8 * y3V = 2 * (y0rV + 2 * y2V + (y1V + 4 * y3V)) + 1 := by omega
    unfold iv_r3 iv_y0; rw [hlin]
    have hs1 : (y0rV + 2 * y2V + (y1V + 4 * y3V)) * (y0rV + 2 * y2V + (y1V + 4 * y3V)) + (y0rV + 2 * y2V + (y1V + 4 * y3V)) =
        (y0rV + 2 * y2V + (y1V + 4 * y3V)) ^ 2 + (y0rV + 2 * y2V + (y1V + 4 * y3V)) := by ring
    have hs2 : (2 * (y0rV + 2 * y2V + (y1V + 4 * y3V)) + 1) ^ 2 = 1 + 8 * q := by nlinarith
    rw [hs1, hq, ← pow_two, hs2]; omega
  have hr4_sq_eq : (regValue g2 st3.basis * regValue g2 st3.basis + regValue g2 st3.basis) / 2 = iv_r4 y0rV y1V y2V y3V / 8 := by
    rw [hst3_g2_val]
    have hid := ECDSAAdd.Entrant.OptSquare.odd_abs_diff_sq_identity (y0rV + 2 * y2V) (y1V + 4 * y3V)
    have ha : 2 * (y0rV + 2 * y2V) + 1 = 2 * y0rV + 1 + 4 * y2V := by omega
    rw [ha] at hid
    set g := if y0rV + 2 * y2V < y1V + 4 * y3V then y1V + 4 * y3V - (y0rV + 2 * y2V) - 1 else y0rV + 2 * y2V - (y1V + 4 * y3V)
    obtain ⟨q, hq⟩ := oddLeaf_even_sq_add g
    have hs1 : g * g + g = g ^ 2 + g := by ring
    rw [hs1, hq, Nat.mul_div_cancel_left _ (by omega)]
    unfold iv_r4 iv_y0; rw [← hid]
    have hs2 : (2 * g + 1) ^ 2 = 1 + 8 * q := by
      calc (2 * g + 1) ^ 2 = 4 * (g ^ 2 + g) + 1 := by ring
        _ = 4 * (2 * q) + 1 := by rw [hq]
        _ = 1 + 8 * q := by ring
    rw [hs2]; omega
  have hst3_r33 : st3.basis ((r3.drop 3).headD 0) =
      (st3.basis ((g2.drop 1).headD 0) ^^ st3.basis (g2.headD 0) ^^ st3.basis (y1.headD 0)) := by
    have hb_g21 := l_regValue_bit_at g2 st3.basis 1 (by omega)
    have hb_g20 := l_regValue_bit_at g2 st3.basis 0 (by omega)
    have hb_y10 := l_regValue_bit_at y1 s0.basis 0 (by omega)
    simp only [List.drop_zero, Nat.pow_zero, Nat.div_one, Nat.pow_one] at hb_g21 hb_g20 hb_y10
    have hdiv_eq : iv_r3 y0rV y1V y2V y3V / 8 =
        ((y0rV + 2 * y2V + (y1V + 4 * y3V)) * (y0rV + 2 * y2V + (y1V + 4 * y3V)) +
          (y0rV + 2 * y2V + (y1V + 4 * y3V))) / 2 := by omega
    have hst3_r3_lt : ((y0rV + 2 * y2V + (y1V + 4 * y3V)) * (y0rV + 2 * y2V + (y1V + 4 * y3V)) +
        (y0rV + 2 * y2V + (y1V + 4 * y3V))) / 2 ≤ 2 ^ 133 := by
      have : y0rV + 2 * y2V + (y1V + 4 * y3V) < 2 ^ 67 := by omega
      nlinarith
    rw [hr3_pres3 _ (headD_drop_mem r3 3 (by omega)),
        l_regValue_neg_r3_bit0 r3 s0.basis (y0rV + 2 * y2V + (y1V + 4 * y3V)) hr3
      hst3_r3_lt (by rw [← hdiv_eq]; exact hr3_v.2.2.2),
        hb_g21, hb_g20, hst3_y10, hb_y10, hst3_g2_val,
        show regValue y1 s0.basis % 2 = (y1V + 4 * y3V) % 2 by dsimp only [y1V]; omega]
    exact ECDSAAdd.Entrant.OptSquare.odd_sq_sum_bit3 (y0rV + 2 * y2V) (y1V + 4 * y3V)
  have hst3_sgn : st3.basis sgnM2 = (st3.basis (g2.headD 0) ^^ st3.basis (y0r.headD 0) ^^ st3.basis (y1.headD 0)) := by
    have hb_g20 := l_regValue_bit_at g2 st3.basis 0 (by omega)
    have hb_y00 := l_regValue_bit_at y0r s0.basis 0 (by omega)
    have hb_y10 := l_regValue_bit_at y1 s0.basis 0 (by omega)
    simp only [List.drop_zero, Nat.pow_zero, Nat.div_one] at hb_g20 hb_y00 hb_y10
    rw [h3_sgn, hst2_u0, hst2_u1, hb_g20, hst3_g2_val, hst3_y00, hst3_y10, hb_y00, hb_y10,
        show regValue y0r s0.basis % 2 = (y0rV + 2 * y2V) % 2 by dsimp only [y0rV]; omega,
        show regValue y1 s0.basis % 2 = (y1V + 4 * y3V) % 2 by dsimp only [y1V]; omega]
    exact ECDSAAdd.Entrant.OptSquare.odd_abs_diff_sgn_bit0 (y0rV + 2 * y2V) (y1V + 4 * y3V)
  have hst3_6 : ∀ q ∈ ([r5_0, r5_1, r1_0, r1_1, r2_0, r2_1] : List Wire), st3.basis q = s0.basis q :=
    hst3_pres [r5_0, r5_1, r1_0, r1_1, r2_0, r2_1] (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega)
  have hnd_r4w : (y0r ++ y1 ++ y2 ++ y3 ++ u0_hi ++ u1 ++ g2 ++ r3 ++ r4 ++ scExtra ++ [sgnM2, r5_0, r5_1, r1_0, r1_1, r2_0, r2_1]).Nodup :=
    nodup_of_count_le_local hnd (fun w => by
      have h := hcnt w
      have hsgn : ([sgnM2, r5_0, r5_1, r1_0, r1_1, r2_0, r2_1] : List Wire).count w =
          ([sgnM2] : List Wire).count w + ([r5_0, r5_1, r1_0, r1_1, r2_0, r2_1] : List Wire).count w := by
        rw [← List.count_append]; rfl
      simp only [List.count_append]; omega)
  obtain ⟨hp4, h4_r40, h4_fr⟩ := r4SqWrapClearR34_spec y0r y1 y2 y3 u0_hi u1 g2 r3 r4 scExtra sgnM2 r5_0 r5_1 r1_0 r1_1 r2_0 r2_1
    hnd_r4w hy0r hy1 hy2 hy3 hu0_l hu1_l hg2_l hr3 hr4 hse_l st3 m4 hQlt
    (by rw [hr4_pres3 _ (headD_mem_of_pos r4 (by omega))]; exact hr4_v.1)
    (by rw [hr4_pres3 _ (headD_drop_mem r4 2 (by omega))]; exact hr4_v.2.1)
    (by rw [regValue_congr (r4.drop 3) _ s0.basis (fun q hq => hr4_pres3 q (List.mem_of_mem_drop hq)),
            hr4_pres3 _ (headD_drop_mem r4 1 (by omega)), hr4_sq_eq]; exact hr4_v.2.2)
    (fun q hq => (hst3_pres scExtra (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq).trans
      (hsc_0 q (l_count_mem_of_le (fun w => by have := hcnt w; omega) hq)))
    (by rw [regValue_congr u0_hi _ st2.basis (h3_disj u0_hi (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega)),
            regValue_congr y0r _ s0.basis (hst3_pres y0r (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega)),
            regValue_congr y2 _ s0.basis (hst3_pres y2 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega)), hst2_u0])
    (by rw [regValue_congr u1 _ st2.basis (h3_disj u1 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega)),
            regValue_congr y1 _ s0.basis (hst3_pres y1 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega)),
            regValue_congr y3 _ s0.basis (hst3_pres y3 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega)), hst2_u1])
    (by rw [hr3_pres3 _ (headD_mem_of_pos r3 (by omega))]; exact hr3_v.1)
    (by rw [hr3_pres3 _ (headD_drop_mem r3 1 (by omega))]; exact hr3_v.2.1)
    (by rw [hr3_pres3 _ (headD_drop_mem r3 2 (by omega))]; exact hr3_v.2.2.1)
    hst3_r33 hst3_sgn
    (by rw [hst3_6 r5_0 (by simp), hst3_y30, hr5_0]) (by rw [hst3_6 r5_1 (by simp), hr5_1])
    (by rw [hst3_6 r1_0 (by simp), hst3_y10, hst3_y20, hst3_y30, hr1_0]) (by rw [hst3_6 r1_1 (by simp), hr1_1])
    (by rw [hst3_6 r2_0 (by simp), hst3_y10, hst3_y20, hst3_y30, hr2_0]) (by rw [hst3_6 r2_1 (by simp), hr2_1])
  set st4 := run (r4SqWrapClearR34 y0r y1 y2 y3 u0_hi u1 g2 r3 r4 scExtra sgnM2 r5_0 r5_1 r1_0 r1_1 r2_0 r2_1) m4 st3
  have h4_disj : ∀ (sub : List Wire), (∀ w, r4.count w + sub.count w ≤ allW.count w) → ∀ q ∈ sub, st4.basis q = st3.basis q :=
    fun sub hle q hq => h4_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have := hle w; dsimp only [allW] at this; omega) hq)
  have hst4_u0 : regValue u0_hi st4.basis = y0rV + 2 * y2V :=
    (regValue_congr u0_hi _ st2.basis (fun q hq => (h4_disj u0_hi (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq).trans
      (h3_disj u0_hi (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq))).trans hst2_u0
  have hst4_u1 : regValue u1 st4.basis = y1V + 4 * y3V :=
    (regValue_congr u1 _ st2.basis (fun q hq => (h4_disj u1 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq).trans
      (h3_disj u1 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq))).trans hst2_u1
  obtain ⟨hp5, h5_g20, h5_sgn0, h5_fr⟩ := oddAbsDiffHalfClear_spec u0_hi u1 g2 sgnM2 hnd_oad (by omega) (by omega) st4 m5
    (by rw [h4_disj [sgnM2] (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) sgnM2 (by simp),
            h3_sgn, hst2_u0, hst2_u1, hst4_u0, hst4_u1])
    (by rw [regValue_congr g2 _ st3.basis (h4_disj g2 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega)),
            hst3_g2_val, hst4_u0, hst4_u1])
  set st5 := run (oddAbsDiffHalfClear u0_hi u1 g2 sgnM2) m5 st4
  have h5_disj : ∀ (sub : List Wire), (∀ w, (g2.count w + ([sgnM2] : List Wire).count w) + sub.count w ≤ allW.count w) →
      ∀ q ∈ sub, st5.basis q = st4.basis q := fun sub hle q hq =>
    h5_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have := hle w; dsimp only [allW] at this; simp only [List.count_append] at this ⊢; omega) hq)
  have hnd_g2 : (u0_hi ++ u1 ++ g2).Nodup := nodup_of_count_le_local hnd (fun w => by have := hcnt w; simp only [List.count_append]; omega)
  obtain ⟨hp6, h6_g2, h6_fr⟩ := addOutOfPlace_spec u0_hi u1 g2 hnd_g2 (by omega) (by omega) st5 m6 h5_g20
  set st6 := run (addOutOfPlace u0_hi u1 g2) m6 st5
  have h6_disj : ∀ (sub : List Wire), (∀ w, g2.count w + sub.count w ≤ allW.count w) → ∀ q ∈ sub, st6.basis q = st5.basis q :=
    fun sub hle q hq => h6_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have := hle w; dsimp only [allW] at this; omega) hq)
  have hst5_u0 : regValue u0_hi st5.basis = y0rV + 2 * y2V :=
    (regValue_congr u0_hi _ st4.basis (h5_disj u0_hi (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega))).trans hst4_u0
  have hst5_u1 : regValue u1 st5.basis = y1V + 4 * y3V :=
    (regValue_congr u1 _ st4.basis (h5_disj u1 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega))).trans hst4_u1
  have hst6_g2 : regValue g2 st6.basis = y0rV + 2 * y2V + (y1V + 4 * y3V) := by
    rw [h6_g2, hst5_u0, hst5_u1, hg2_l, Nat.mod_eq_of_lt (by omega)]
  have hnd_r3 : (g2 ++ r3.drop 3 ++ r4).Nodup := nodup_of_count_le_local hnd (fun w => by
    have := hcnt w; have := W4_Toom4_Square.count_drop_le r3 3 w; simp only [List.count_append]; omega)
  have hr3_60 : ∀ q ∈ r3, st6.basis q = s0.basis q := fun q hq =>
    (((h6_disj r3 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq).trans
      (h5_disj r3 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq)).trans
      (h4_disj r3 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq)).trans (hr3_pres3 q hq)
  have hr4_60 : AllZero r4 st6.basis := fun q hq =>
    ((h6_disj r4 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq).trans
     (h5_disj r4 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq)).trans (h4_r40 q hq)
  obtain ⟨hp7, h7_r3d3, h7_fr⟩ := negR3BodyClear_spec g2 (r3.drop 3) r4 hnd_r3 hg2_l (by simp [hr3]) (by omega) st6 m7
    (by rw [regValue_congr (r3.drop 3) _ s0.basis (fun q hq => hr3_60 q (List.mem_of_mem_drop hq)), hst6_g2, hr3_sq_eq, Nat.mul_div_cancel_left _ (by omega)]; exact hr3_v.2.2.2)
    hr4_60
  set st7 := run (negR3BodyClear g2 (r3.drop 3) r4) m7 st6
  have h7_disj : ∀ (sub : List Wire), (∀ w, r3.count w + sub.count w ≤ allW.count w) → ∀ q ∈ sub, st7.basis q = st6.basis q :=
    fun sub hle q hq => h7_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by
      have h1 := hle w; have h2 := W4_Toom4_Square.count_drop_le r3 3 w; simp only [allW, List.count_append] at h1 h2 ⊢; omega) hq)
  have hst7_g2 : regValue g2 st7.basis = (regValue u0_hi st7.basis + regValue u1 st7.basis) % 2 ^ g2.length := by
    rw [regValue_congr g2 _ _ (h7_disj g2 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega)),
        regValue_congr u0_hi _ _ (fun q hq => (h7_disj u0_hi (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq).trans
          (h6_disj u0_hi (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq)),
        regValue_congr u1 _ _ (fun q hq => (h7_disj u1 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq).trans
          (h6_disj u1 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq))]
    exact h6_g2
  obtain ⟨hp8, h8_g20, h8_fr⟩ := uncomputeAddOop0T_spec u0_hi u1 g2 hnd_g2 (by omega) (by omega) st7 m8 hst7_g2
  set st8 := run (uncomputeAddOop0T u0_hi u1 g2) m8 st7
  have h8_disj : ∀ (sub : List Wire), (∀ w, g2.count w + sub.count w ≤ allW.count w) → ∀ q ∈ sub, st8.basis q = st7.basis q :=
    fun sub hle q hq => h8_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have := hle w; dsimp only [allW] at this; omega) hq)
  have hst8_u1 : regValue u1 st8.basis = y1V + 4 * y3V :=
    (regValue_congr u1 _ st5.basis (fun q hq => ((h8_disj u1 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq).trans
      (h7_disj u1 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq)).trans
      (h6_disj u1 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq))).trans hst5_u1
  have hst8_u0 : regValue u0_hi st8.basis = y0rV + 2 * y2V :=
    (regValue_congr u0_hi _ st5.basis (fun q hq => ((h8_disj u0_hi (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq).trans
      (h7_disj u0_hi (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq)).trans
      (h6_disj u0_hi (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq))).trans hst5_u0
  have hst8_pres : ∀ (sub : List Wire), (∀ w, (u0_hi.count w + u1.count w + g2.count w + ([sgnM2] : List Wire).count w + r3.count w + r4.count w) + sub.count w ≤ allW.count w) →
      ∀ q ∈ sub, st8.basis q = s0.basis q := fun sub hle q hq =>
    (((((h8_disj sub (fun w => by have := hle w; omega) q hq).trans (h7_disj sub (fun w => by have := hle w; omega) q hq)).trans
      (h6_disj sub (fun w => by have := hle w; omega) q hq)).trans (h5_disj sub (fun w => by have := hle w; omega) q hq)).trans
      (h4_disj sub (fun w => by have := hle w; omega) q hq)).trans (hst3_pres sub (fun w => by have := hle w; omega) q hq)
  obtain ⟨hp9, h9_u10, h9_fr⟩ := uncomputeAddShiftedOop0T_spec y1 y3 2 u1 hnd_u1 (by omega) (by omega) (by omega) st8 m9
    (by rw [hst8_u1,
            regValue_congr y1 _ s0.basis (hst8_pres y1 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega)),
            regValue_congr y3 _ s0.basis (hst8_pres y3 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega)),
            hu1_l, Nat.mod_eq_of_lt (by omega)]; dsimp only [y1V, y3V]; omega)
  set st9 := run (uncomputeAddShiftedOop0T y1 y3 2 u1) m9 st8
  have h9_disj : ∀ (sub : List Wire), (∀ w, u1.count w + sub.count w ≤ allW.count w) → ∀ q ∈ sub, st9.basis q = st8.basis q :=
    fun sub hle q hq => h9_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have := hle w; dsimp only [allW] at this; omega) hq)
  obtain ⟨hp10, h10_u00, h10_fr⟩ := uncomputeAddShiftedOop0T_spec y0r y2 1 u0_hi hnd_u0 (by omega) (by omega) (by omega) st9 m10
    (by rw [regValue_congr u0_hi _ st8.basis (h9_disj u0_hi (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega)), hst8_u0,
            regValue_congr y0r _ s0.basis (fun q hq => (h9_disj y0r (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq).trans
              (hst8_pres y0r (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq)),
            regValue_congr y2 _ s0.basis (fun q hq => (h9_disj y2 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq).trans
              (hst8_pres y2 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq)),
            hu0_l, Nat.mod_eq_of_lt (by omega)]; dsimp only [y0rV, y2V]; omega)
  set st10 := run (uncomputeAddShiftedOop0T y0r y2 1 u0_hi) m10 st9
  have h10_disj : ∀ (sub : List Wire), (∀ w, u0_hi.count w + sub.count w ≤ allW.count w) → ∀ q ∈ sub, st10.basis q = st9.basis q :=
    fun sub hle q hq => h10_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have := hle w; dsimp only [allW] at this; omega) hq)
  refine ⟨by rw [hp10, hp9, hp8, hp7, hp6, hp5, hp4, hp3, hp2, hp1], ?_, ?_, ?_, ?_⟩
  · intro q hq
    rw [h10_disj r3 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq,
        h9_disj r3 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq,
        h8_disj r3 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq]
    have hr3_sp : r3 = r3.headD 0 :: (r3.drop 1).headD 0 :: (r3.drop 2).headD 0 :: r3.drop 3 := by
      rcases r3 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> try (simp at hr3)
      rfl
    have hr3_nd : r3.Nodup := nodup_of_count_le_local hnd (fun w => by simp only [List.count_append]; omega)
    have hr3_nd3 : (r3.headD 0 :: (r3.drop 1).headD 0 :: (r3.drop 2).headD 0 :: r3.drop 3).Nodup := hr3_sp ▸ hr3_nd
    simp only [List.nodup_cons, List.mem_cons, not_or] at hr3_nd3
    rw [hr3_sp] at hq; simp only [List.mem_cons] at hq
    rcases hq with rfl | rfl | rfl | hq
    · rw [h7_fr _ hr3_nd3.1.2.2, hr3_60 _ (headD_mem_of_pos r3 (by omega)), hr3_v.1]
    · rw [h7_fr _ hr3_nd3.2.1.2, hr3_60 _ (headD_drop_mem r3 1 (by omega)), hr3_v.2.1]
    · rw [h7_fr _ hr3_nd3.2.2.1, hr3_60 _ (headD_drop_mem r3 2 (by omega)), hr3_v.2.2.1]
    · exact h7_r3d3 q hq
  · intro q hq
    rw [h10_disj r4 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq,
        h9_disj r4 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq,
        h8_disj r4 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq,
        h7_disj r4 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq, hr4_60 q hq]
  · intro q hq
    have hqm : q ∈ u0_hi ++ u1 ++ g2 ++ [sgnM2] ++ scExtra ++ rem34 :=
      l_count_mem_of_le (fun w => by have := hcnt w; simp only [List.count_append]; omega) hq
    simp only [List.mem_append, List.mem_singleton] at hqm
    rcases hqm with ((((hu0m | hu1m) | hg2m) | rfl) | hsem) | hremm
    · exact h10_u00 q hu0m
    · rw [h10_disj u1 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hu1m, h9_u10 q hu1m]
    · rw [h10_disj g2 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hg2m,
          h9_disj g2 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hg2m, h8_g20 q hg2m]
    · rw [h10_disj [sgnM2] (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) sgnM2 (by simp),
          h9_disj [sgnM2] (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) sgnM2 (by simp),
          h8_disj [sgnM2] (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) sgnM2 (by simp),
          h7_disj [sgnM2] (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) sgnM2 (by simp),
          h6_disj [sgnM2] (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) sgnM2 (by simp), h5_sgn0]
    · rw [h10_disj scExtra (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hsem,
          h9_disj scExtra (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hsem,
          hst8_pres scExtra (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hsem, hsc_0 q hq]
    · rw [h10_disj rem34 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hremm,
          h9_disj rem34 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hremm,
          hst8_pres rem34 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hremm, hsc_0 q hq]
  · intro q hq
    simp only [List.mem_append, not_or] at hq
    have hq_sc : ∀ sub : List Wire, (∀ w, sub.count w ≤ sc34.count w) → q ∉ sub := fun sub hle hm =>
      hq.2 (l_count_mem_of_le hle hm)
    rw [h10_fr q (hq_sc u0_hi (fun w => by have := hcnt w; omega)),
        h9_fr q (hq_sc u1 (fun w => by have := hcnt w; omega)),
        h8_fr q (hq_sc g2 (fun w => by have := hcnt w; omega)),
        h7_fr q (fun hm => hq.1.1 (List.mem_of_mem_drop hm)),
        h6_fr q (hq_sc g2 (fun w => by have := hcnt w; omega)),
        h5_fr q (hq_sc (g2 ++ [sgnM2]) (fun w => by have := hcnt w; simp only [List.count_append]; omega)),
        h4_fr q hq.1.2,
        h3_fr q (hq_sc (g2 ++ [sgnM2]) (fun w => by have := hcnt w; simp only [List.count_append]; omega)),
        h2_fr q (hq_sc u1 (fun w => by have := hcnt w; omega)),
        h1_fr q (hq_sc u0_hi (fun w => by have := hcnt w; omega))]

theorem toom4LeavesMakeR34_stat {U : List Wire} (M : List Wire) (L : LeafRegs) (pFree : Pool)
    (hctx : CtxOK U (M ++ W4_Toom4_Sem7a.leafRegsWires L ++ pFree))
    (hM : M.length = 255) (hL : W4_Toom4_Sem7a.LeafRegsLen L) (hp : 85 ≤ pFree.length) :
    ProgStat U (toom4LeavesMakeR34 M L pFree) (toom4LeavesMakeR34Cnt pFree.length) := by
  unfold toom4LeavesMakeR34 toom4LeavesMakeR34Cnt; dsimp only
  obtain ⟨hr0, hr1, hr2, hr3, hr4, hr5, hr6⟩ := hL
  obtain ⟨hy0r, hy1, hy2, hy3, hMcnt, _, _, _, _, _, _⟩ := W4_Toom4_Sem7a.M_limbs_spec M hM (fun _ => false)
  set y0r := slice M 0 63; set y1 := slice M 63 127; set y2 := slice M 127 191; set y3 := slice M 191 255
  set sc21 := L.r0Hi ++ L.r3 ++ L.r4 ++ L.r5 ++ L.r6Hi ++ pFree
  set sc5 := L.r0Hi ++ L.r3 ++ L.r4 ++ L.r6Hi ++ pFree
  set sc6 := L.r0Hi ++ L.r3 ++ L.r4 ++ pFree
  set sc34 := L.r0Hi ++ pFree
  have hLw : ∀ w, (W4_Toom4_Sem7a.leafRegsWires L).count w =
      L.r0Hi.count w + L.r1.count w + L.r2.count w + L.r3.count w + L.r4.count w + L.r5.count w + L.r6Hi.count w := by
    intro w; simp only [W4_Toom4_Sem7a.leafRegsWires, List.count_append]
  have hc21 : CtxOK U (y0r ++ y1 ++ y2 ++ y3 ++ L.r1 ++ L.r2 ++ sc21) := CtxOK.of_count_le hctx (fun w => by
    have h1 := hMcnt w; have h2 := hLw w; simp only [sc21, List.count_append] at h1 h2 ⊢; omega)
  have hc5 : CtxOK U (y0r ++ y1 ++ y2 ++ y3 ++ L.r5 ++ sc5 ++ [L.r1.headD 0, (L.r1.drop 1).headD 0, L.r2.headD 0, (L.r2.drop 1).headD 0]) :=
    CtxOK.of_count_le hctx (fun w => by
      have h1 := hMcnt w; have h2 := hLw w; have h1f := l_count_first2_le L.r1 (by omega) w; have h2f := l_count_first2_le L.r2 (by omega) w
      simp only [sc5, List.count_append, W4_Toom4_Square.count_cons_eq, List.count_nil] at h1 h2 h1f h2f ⊢; omega)
  have hc6 : CtxOK U (y1 ++ y2 ++ y3 ++ L.r6Hi ++ sc6 ++
      [L.r5.headD 0, (L.r5.drop 1).headD 0, L.r1.headD 0, (L.r1.drop 1).headD 0, L.r2.headD 0, (L.r2.drop 1).headD 0]) :=
    CtxOK.of_count_le hctx (fun w => by
      have h1 := hMcnt w; have h2 := hLw w; have h5f := l_count_first2_le L.r5 (by omega) w
      have h1f := l_count_first2_le L.r1 (by omega) w; have h2f := l_count_first2_le L.r2 (by omega) w
      simp only [sc6, List.count_append, W4_Toom4_Square.count_cons_eq, List.count_nil] at h1 h2 h5f h1f h2f ⊢; omega)
  have hc34 : CtxOK U (y0r ++ y1 ++ y2 ++ y3 ++ L.r3 ++ L.r4 ++ sc34 ++
      [L.r5.headD 0, (L.r5.drop 1).headD 0, L.r1.headD 0, (L.r1.drop 1).headD 0, L.r2.headD 0, (L.r2.drop 1).headD 0]) :=
    CtxOK.of_count_le hctx (fun w => by
      have h1 := hMcnt w; have h2 := hLw w; have h5f := l_count_first2_le L.r5 (by omega) w
      have h1f := l_count_first2_le L.r1 (by omega) w; have h2f := l_count_first2_le L.r2 (by omega) w
      simp only [sc34, List.count_append, W4_Toom4_Square.count_cons_eq, List.count_nil] at h1 h2 h5f h1f h2f ⊢; omega)
  have hc0 : CtxOK U (y0r ++ L.r0Hi ++ pFree) := CtxOK.of_count_le hctx (fun w => by
    have h1 := hMcnt w; have h2 := hLw w; simp only [List.count_append] at h1 h2 ⊢; omega)
  have h21 := ECDSAAdd.Entrant.OptSquare.makeR21Opt_stat y0r y1 y2 y3 L.r1 L.r2 sc21 hc21 hy0r hy1 hy2 hy3 hr1 hr2
    (by simp only [sc21, List.length_append, hr0, hr3, hr4, hr5, hr6]; omega)
  rw [show sc21.length - 64 = 594 + pFree.length by simp only [sc21, List.length_append, hr0, hr3, hr4, hr5, hr6]; omega] at h21
  have h5 := ECDSAAdd.Entrant.OptSquare.makeR5Opt_stat y0r y1 y2 y3 L.r5 sc5 (L.r1.headD 0) ((L.r1.drop 1).headD 0) (L.r2.headD 0) ((L.r2.drop 1).headD 0)
    hc5 hy0r hy1 hy2 hy3 hr5 (by simp only [sc5, List.length_append, hr0, hr3, hr4, hr6]; omega)
  have h6 := ECDSAAdd.Entrant.OptSquare.makeR6Opt_stat y1 y2 y3 L.r6Hi sc6 (L.r5.headD 0) ((L.r5.drop 1).headD 0) (L.r1.headD 0) ((L.r1.drop 1).headD 0)
    (L.r2.headD 0) ((L.r2.drop 1).headD 0) hc6 hy1 hy2 hy3 hr6 (by simp only [sc6, List.length_append, hr0, hr3, hr4]; omega)
  have h34 := makeR34R34_stat y0r y1 y2 y3 L.r3 L.r4 sc34 (L.r5.headD 0) ((L.r5.drop 1).headD 0) (L.r1.headD 0) ((L.r1.drop 1).headD 0)
    (L.r2.headD 0) ((L.r2.drop 1).headD 0) hc34 hy0r hy1 hy2 hy3 hr3 hr4 (by simp only [sc34, List.length_append, hr0]; omega)
  have h0 := (directSquareMake_stat y0r L.r0Hi true pFree hc0 (by omega) (by simp [hy0r, hr0]) (by simp [hy0r]; omega)).1
  simp only [hy0r, hr0] at h0
  exact (((h21.append h5).append h6).append h34).append h0

theorem toom4LeavesClearR34_stat {U : List Wire} (M : List Wire) (L : LeafRegs) (pFree : Pool)
    (hctx : CtxOK U (M ++ W4_Toom4_Sem7a.leafRegsWires L ++ pFree))
    (hM : M.length = 255) (hL : W4_Toom4_Sem7a.LeafRegsLen L) (hp : 85 ≤ pFree.length) :
    ProgStat U (toom4LeavesClearR34 M L pFree) (toom4LeavesClearR34Cnt pFree.length) := by
  unfold toom4LeavesClearR34 toom4LeavesClearR34Cnt; dsimp only
  obtain ⟨hr0, hr1, hr2, hr3, hr4, hr5, hr6⟩ := hL
  obtain ⟨hy0r, hy1, hy2, hy3, hMcnt, _, _, _, _, _, _⟩ := W4_Toom4_Sem7a.M_limbs_spec M hM (fun _ => false)
  set y0r := slice M 0 63; set y1 := slice M 63 127; set y2 := slice M 127 191; set y3 := slice M 191 255
  set sc34 := L.r0Hi ++ pFree; set sc6 := L.r0Hi ++ L.r3 ++ L.r4 ++ pFree
  set sc5 := L.r0Hi ++ L.r3 ++ L.r4 ++ L.r6Hi ++ pFree
  set sc21 := L.r0Hi ++ L.r3 ++ L.r4 ++ L.r5 ++ L.r6Hi ++ pFree
  have hLw : ∀ w, (W4_Toom4_Sem7a.leafRegsWires L).count w =
      L.r0Hi.count w + L.r1.count w + L.r2.count w + L.r3.count w + L.r4.count w + L.r5.count w + L.r6Hi.count w := by
    intro w; simp only [W4_Toom4_Sem7a.leafRegsWires, List.count_append]
  have hc0 : CtxOK U (y0r ++ L.r0Hi ++ pFree) := CtxOK.of_count_le hctx (fun w => by
    have h1 := hMcnt w; have h2 := hLw w; simp only [List.count_append] at h1 h2 ⊢; omega)
  have hc34 : CtxOK U (y0r ++ y1 ++ y2 ++ y3 ++ L.r3 ++ L.r4 ++ sc34 ++
      [L.r5.headD 0, (L.r5.drop 1).headD 0, L.r1.headD 0, (L.r1.drop 1).headD 0, L.r2.headD 0, (L.r2.drop 1).headD 0]) :=
    CtxOK.of_count_le hctx (fun w => by
      have h1 := hMcnt w; have h2 := hLw w; have h5f := l_count_first2_le L.r5 (by omega) w
      have h1f := l_count_first2_le L.r1 (by omega) w; have h2f := l_count_first2_le L.r2 (by omega) w
      simp only [sc34, List.count_append, W4_Toom4_Square.count_cons_eq, List.count_nil] at h1 h2 h5f h1f h2f ⊢; omega)
  have hc6 : CtxOK U (y1 ++ y2 ++ y3 ++ L.r6Hi ++ sc6 ++
      [L.r5.headD 0, (L.r5.drop 1).headD 0, L.r1.headD 0, (L.r1.drop 1).headD 0, L.r2.headD 0, (L.r2.drop 1).headD 0]) :=
    CtxOK.of_count_le hctx (fun w => by
      have h1 := hMcnt w; have h2 := hLw w; have h5f := l_count_first2_le L.r5 (by omega) w
      have h1f := l_count_first2_le L.r1 (by omega) w; have h2f := l_count_first2_le L.r2 (by omega) w
      simp only [sc6, List.count_append, W4_Toom4_Square.count_cons_eq, List.count_nil] at h1 h2 h5f h1f h2f ⊢; omega)
  have hc5 : CtxOK U (y0r ++ y1 ++ y2 ++ y3 ++ L.r5 ++ sc5 ++ [L.r1.headD 0, (L.r1.drop 1).headD 0, L.r2.headD 0, (L.r2.drop 1).headD 0]) :=
    CtxOK.of_count_le hctx (fun w => by
      have h1 := hMcnt w; have h2 := hLw w; have h1f := l_count_first2_le L.r1 (by omega) w; have h2f := l_count_first2_le L.r2 (by omega) w
      simp only [sc5, List.count_append, W4_Toom4_Square.count_cons_eq, List.count_nil] at h1 h2 h1f h2f ⊢; omega)
  have hc21 : CtxOK U (y0r ++ y1 ++ y2 ++ y3 ++ L.r1 ++ L.r2 ++ sc21) := CtxOK.of_count_le hctx (fun w => by
    have h1 := hMcnt w; have h2 := hLw w; simp only [sc21, List.count_append] at h1 h2 ⊢; omega)
  have h0 := (pairedClear_stat y0r L.r0Hi true pFree hc0 (by omega) (by simp [hy0r, hr0]) (by simp [hy0r]; omega)).1
  simp only [hy0r, hr0] at h0
  have h43 := clearR43R34_stat y0r y1 y2 y3 L.r3 L.r4 sc34 (L.r5.headD 0) ((L.r5.drop 1).headD 0) (L.r1.headD 0) ((L.r1.drop 1).headD 0)
    (L.r2.headD 0) ((L.r2.drop 1).headD 0) hc34 hy0r hy1 hy2 hy3 hr3 hr4 (by simp only [sc34, List.length_append, hr0]; omega)
  have h6 := ECDSAAdd.Entrant.OptSquare.clearR6Opt_stat y1 y2 y3 L.r6Hi sc6 (L.r5.headD 0) ((L.r5.drop 1).headD 0) (L.r1.headD 0) ((L.r1.drop 1).headD 0)
    (L.r2.headD 0) ((L.r2.drop 1).headD 0) hc6 hy1 hy2 hy3 hr6 (by simp only [sc6, List.length_append, hr0, hr3, hr4]; omega)
  have h5 := ECDSAAdd.Entrant.OptSquare.clearR5Opt_stat y0r y1 y2 y3 L.r5 sc5 (L.r1.headD 0) ((L.r1.drop 1).headD 0) (L.r2.headD 0) ((L.r2.drop 1).headD 0)
    hc5 hy0r hy1 hy2 hy3 hr5 (by simp only [sc5, List.length_append, hr0, hr3, hr4, hr6]; omega)
  have h12 := ECDSAAdd.Entrant.OptSquare.clearR12Opt_stat y0r y1 y2 y3 L.r1 L.r2 sc21 hc21 hy0r hy1 hy2 hy3 hr1 hr2
    (by simp only [sc21, List.length_append, hr0, hr3, hr4, hr5, hr6]; omega)
  rw [show sc21.length - 64 = 594 + pFree.length by simp only [sc21, List.length_append, hr0, hr3, hr4, hr5, hr6]; omega] at h12
  exact (((h0.append h43).append h6).append h5).append h12

theorem toom4LeavesMakeR34_spec (M : List Wire) (L : LeafRegs) (pFree : Pool)
    (hnd : (M ++ W4_Toom4_Sem7a.leafRegsWires L ++ pFree).Nodup)
    (hM : M.length = 255) (hL : W4_Toom4_Sem7a.LeafRegsLen L) (hp : 85 ≤ pFree.length)
    (s0 : State) (m : List Bool)
    (hL0 : AllZero (W4_Toom4_Sem7a.leafRegsWires L) s0.basis)
    (hp0 : AllZero pFree s0.basis) :
    let out := run (toom4LeavesMakeR34 M L pFree) m s0
    let mVal := regValue M s0.basis
    out.phase = s0.phase ∧
    LeafValuesR34 (W4_Toom4_Sem7a.y0rOf mVal) (W4_Toom4_Sem7a.y1Of mVal)
      (W4_Toom4_Sem7a.y2Of mVal) (W4_Toom4_Sem7a.y3Of mVal) L out.basis ∧
    AllZero pFree out.basis ∧
    ∀ q, q ∉ W4_Toom4_Sem7a.leafRegsWires L ++ pFree → out.basis q = s0.basis q := by
  unfold toom4LeavesMakeR34; dsimp only
  obtain ⟨hr0, hr1, hr2, hr3, hr4, hr5, hr6⟩ := hL
  obtain ⟨hy0r, hy1, hy2, hy3, hMcnt, hv0, hv1, hv2, hv3, _, _⟩ := W4_Toom4_Sem7a.M_limbs_spec M hM s0.basis
  set y0r := slice M 0 63; set y1 := slice M 63 127; set y2 := slice M 127 191; set y3 := slice M 191 255
  set sc21 := L.r0Hi ++ L.r3 ++ L.r4 ++ L.r5 ++ L.r6Hi ++ pFree
  set sc5 := L.r0Hi ++ L.r3 ++ L.r4 ++ L.r6Hi ++ pFree
  set sc6 := L.r0Hi ++ L.r3 ++ L.r4 ++ pFree
  set sc34 := L.r0Hi ++ pFree
  have hLw : ∀ w, (W4_Toom4_Sem7a.leafRegsWires L).count w =
      L.r0Hi.count w + L.r1.count w + L.r2.count w + L.r3.count w + L.r4.count w + L.r5.count w + L.r6Hi.count w := by
    intro w; simp only [W4_Toom4_Sem7a.leafRegsWires, List.count_append]
  have hAll0 : AllZero (W4_Toom4_Sem7a.leafRegsWires L ++ pFree) s0.basis := fun q hq =>
    (List.mem_append.mp hq).elim (hL0 q) (hp0 q)
  have hy10_cnt : ∀ w, ([y1.headD 0] : List Wire).count w ≤ M.count w := fun w => by
    have h1 := l_count_headD_tail y1 (by omega) w; have h2 := hMcnt w; omega
  have hy20_cnt : ∀ w, ([y2.headD 0] : List Wire).count w ≤ M.count w := fun w => by
    have h1 := l_count_headD_tail y2 (by omega) w; have h2 := hMcnt w; omega
  have hy30_cnt : ∀ w, ([y3.headD 0] : List Wire).count w ≤ M.count w := fun w => by
    have h1 := l_count_headD_tail y3 (by omega) w; have h2 := hMcnt w; omega
  have hr1_0m := headD_mem_of_pos L.r1 (by omega); have hr1_1m := headD_drop_mem L.r1 1 (by omega)
  have hr2_0m := headD_mem_of_pos L.r2 (by omega); have hr2_1m := headD_drop_mem L.r2 1 (by omega)
  have hr5_0m := headD_mem_of_pos L.r5 (by omega); have hr5_1m := headD_drop_mem L.r5 1 (by omega)
  obtain ⟨m_pre3, m0, hr⟩ := run_append2 _ _ m s0; rw [hr]; clear hr
  obtain ⟨m_pre2, m34, hr⟩ := run_append2 _ _ m_pre3 s0; rw [hr]; clear hr
  obtain ⟨m_pre1, m6, hr⟩ := run_append2 _ _ m_pre2 s0; rw [hr]; clear hr
  obtain ⟨m21, m5, hr⟩ := run_append2 _ _ m_pre1 s0; rw [hr]; clear hr
  have hnd21 : (y0r ++ y1 ++ y2 ++ y3 ++ L.r1 ++ L.r2 ++ sc21).Nodup := nodup_of_count_le_local hnd (fun w => by
    have _c0 := hMcnt w; have _c1 := hLw w; simp only [sc21, List.count_append] at _c0 _c1 ⊢; omega)
  obtain ⟨hp21, h21_r1, h21_r2, h21_sc0, h21_fr⟩ := ECDSAAdd.Entrant.OptSquare.makeR21Opt_spec y0r y1 y2 y3 L.r1 L.r2 sc21 hnd21 hy0r hy1 hy2 hy3 hr1 hr2
    (by simp only [sc21, List.length_append, hr0, hr3, hr4, hr5, hr6]; omega) s0 m21
    (l_allZero_of_count_le (fun w => by have _c0 := hLw w; simp only [List.count_append]; omega) hAll0)
    (l_allZero_of_count_le (fun w => by have _c0 := hLw w; simp only [List.count_append]; omega) hAll0)
    (l_allZero_of_count_le (fun w => by have _c0 := hLw w; simp only [sc21, List.count_append]; omega) hAll0)
  set s1 := run (OptSquare.makeR21Opt y0r y1 y2 y3 L.r1 L.r2 sc21) m21 s0
  have hs1_M : ∀ q ∈ M, s1.basis q = s0.basis q := fun q hq =>
    h21_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by
      have h_c1 := hLw w; simp only [sc21, List.count_append] at h_c1 ⊢; omega) hq)
  have hy_s1 : regValue y0r s1.basis = W4_Toom4_Sem7a.y0rOf (regValue M s0.basis) ∧
      regValue y1 s1.basis = W4_Toom4_Sem7a.y1Of (regValue M s0.basis) ∧
      regValue y2 s1.basis = W4_Toom4_Sem7a.y2Of (regValue M s0.basis) ∧
      regValue y3 s1.basis = W4_Toom4_Sem7a.y3Of (regValue M s0.basis) :=
    ⟨(regValue_congr y0r _ _ (fun q hq => hs1_M q (l_count_mem_of_le (fun w => by have := hMcnt w; omega) hq))).trans hv0,
     (regValue_congr y1 _ _ (fun q hq => hs1_M q (l_count_mem_of_le (fun w => by have := hMcnt w; omega) hq))).trans hv1,
     (regValue_congr y2 _ _ (fun q hq => hs1_M q (l_count_mem_of_le (fun w => by have := hMcnt w; omega) hq))).trans hv2,
     (regValue_congr y3 _ _ (fun q hq => hs1_M q (l_count_mem_of_le (fun w => by have := hMcnt w; omega) hq))).trans hv3⟩
  have hs1_y10 : s1.basis (y1.headD 0) = decide (regValue y1 s0.basis % 2 = 1) := by
    rw [hs1_M _ (l_count_mem_of_le hy10_cnt (by simp))]; simpa using l_regValue_bit_at y1 s0.basis 0 (by omega)
  have hs1_y20 : s1.basis (y2.headD 0) = decide (regValue y2 s0.basis % 2 = 1) := by
    rw [hs1_M _ (l_count_mem_of_le hy20_cnt (by simp))]; simpa using l_regValue_bit_at y2 s0.basis 0 (by omega)
  have hs1_y30 : s1.basis (y3.headD 0) = decide (regValue y3 s0.basis % 2 = 1) := by
    rw [hs1_M _ (l_count_mem_of_le hy30_cnt (by simp))]; simpa using l_regValue_bit_at y3 s0.basis 0 (by omega)
  have hs1_r1_bits := ECDSAAdd.Entrant.OptSquare.sq_low2_bits L.r1 s1.basis _ (by omega) h21_r1
  have hs1_r2_bits := ECDSAAdd.Entrant.OptSquare.sq_low2_bits L.r2 s1.basis _ (by omega) h21_r2
  have hs1_r10 : s1.basis (L.r1.headD 0) = !(s1.basis (y1.headD 0) ^^ s1.basis (y2.headD 0) ^^ s1.basis (y3.headD 0)) := by
    rw [hs1_r1_bits.1, hs1_y10, hs1_y20, hs1_y30]; exact ECDSAAdd.Entrant.OptSquare.decide_mod2_odd_sum3 _ _ _ _
  have hs1_r20 : s1.basis (L.r2.headD 0) = !(s1.basis (y1.headD 0) ^^ s1.basis (y2.headD 0) ^^ s1.basis (y3.headD 0)) := by
    rw [hs1_r2_bits.1, hs1_y10, hs1_y20, hs1_y30]; exact ECDSAAdd.Entrant.OptSquare.decide_mod2_natAbs_sub _ _ _ _
  have hnd5 : (y0r ++ y1 ++ y2 ++ y3 ++ L.r5 ++ sc5 ++
      [L.r1.headD 0, (L.r1.drop 1).headD 0, L.r2.headD 0, (L.r2.drop 1).headD 0]).Nodup :=
    nodup_of_count_le_local hnd (fun w => by
      have _c0 := hMcnt w; have _c1 := hLw w; have _c1' := l_count_first2_le L.r1 (by omega) w; have _c2 := l_count_first2_le L.r2 (by omega) w
      simp only [sc5, List.count_append, W4_Toom4_Square.count_cons_eq, List.count_nil] at _c0 _c1 _c1' _c2 ⊢; omega)
  obtain ⟨hp5, h5_r5, h5_sc0, h5_fr⟩ := ECDSAAdd.Entrant.OptSquare.makeR5Opt_spec y0r y1 y2 y3 L.r5 sc5
    (L.r1.headD 0) ((L.r1.drop 1).headD 0) (L.r2.headD 0) ((L.r2.drop 1).headD 0) hnd5 hy0r hy1 hy2 hy3 hr5
    (by simp only [sc5, List.length_append, hr0, hr3, hr4, hr6]; omega) s1 m5
    (l_allZero_of_count_le (fun w => by simp only [sc21, List.count_append]; omega) h21_sc0)
    (l_allZero_of_count_le (fun w => by simp only [sc21, sc5, List.count_append]; omega) h21_sc0)
    hs1_r10 hs1_r1_bits.2 hs1_r20 hs1_r2_bits.2
  set s2 := run (OptSquare.makeR5Opt y0r y1 y2 y3 L.r5 sc5 (L.r1.headD 0) ((L.r1.drop 1).headD 0) (L.r2.headD 0) ((L.r2.drop 1).headD 0)) m5 s1
  have h5_pres_M : ∀ q ∈ M, s2.basis q = s1.basis q := fun q hq =>
    h5_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have h_c1 := hLw w; simp only [sc5, List.count_append] at h_c1 ⊢; omega) hq)
  have hs2_M : ∀ q ∈ M, s2.basis q = s0.basis q := fun q hq => (h5_pres_M q hq).trans (hs1_M q hq)
  have hy_s2 : regValue y0r s2.basis = W4_Toom4_Sem7a.y0rOf (regValue M s0.basis) ∧
      regValue y1 s2.basis = W4_Toom4_Sem7a.y1Of (regValue M s0.basis) ∧
      regValue y2 s2.basis = W4_Toom4_Sem7a.y2Of (regValue M s0.basis) ∧
      regValue y3 s2.basis = W4_Toom4_Sem7a.y3Of (regValue M s0.basis) :=
    ⟨(regValue_congr y0r _ _ (fun q hq => hs2_M q (l_count_mem_of_le (fun w => by have := hMcnt w; omega) hq))).trans hv0,
     (regValue_congr y1 _ _ (fun q hq => hs2_M q (l_count_mem_of_le (fun w => by have := hMcnt w; omega) hq))).trans hv1,
     (regValue_congr y2 _ _ (fun q hq => hs2_M q (l_count_mem_of_le (fun w => by have := hMcnt w; omega) hq))).trans hv2,
     (regValue_congr y3 _ _ (fun q hq => hs2_M q (l_count_mem_of_le (fun w => by have := hMcnt w; omega) hq))).trans hv3⟩
  have h5_pres_r1 : ∀ q ∈ L.r1, s2.basis q = s1.basis q := fun q hq =>
    h5_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have := hLw w; simp only [sc5, List.count_append]; omega) hq)
  have h5_pres_r2 : ∀ q ∈ L.r2, s2.basis q = s1.basis q := fun q hq =>
    h5_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have := hLw w; simp only [sc5, List.count_append]; omega) hq)
  have hs2_r5_bits := ECDSAAdd.Entrant.OptSquare.sq_low2_bits L.r5 s2.basis _ (by omega) h5_r5
  have hs2_r50 : s2.basis (L.r5.headD 0) = s2.basis (y3.headD 0) := by
    rw [hs2_r5_bits.1, h5_pres_M _ (l_count_mem_of_le hy30_cnt (by simp)), hs1_y30,
        regValue_congr y3 s1.basis s0.basis (fun q hq => hs1_M q (l_count_mem_of_le (fun w => by have := hMcnt w; omega) hq))]
    exact ECDSAAdd.Entrant.OptSquare.decide_mod2_r5 _ _ _ _
  have hs2_r10 : s2.basis (L.r1.headD 0) = !(s2.basis (y1.headD 0) ^^ s2.basis (y2.headD 0) ^^ s2.basis (y3.headD 0)) := by
    rw [h5_pres_r1 _ hr1_0m, h5_pres_M _ (l_count_mem_of_le hy10_cnt (by simp)),
        h5_pres_M _ (l_count_mem_of_le hy20_cnt (by simp)), h5_pres_M _ (l_count_mem_of_le hy30_cnt (by simp))]; exact hs1_r10
  have hs2_r11 : s2.basis ((L.r1.drop 1).headD 0) = false := (h5_pres_r1 _ hr1_1m).trans hs1_r1_bits.2
  have hs2_r20 : s2.basis (L.r2.headD 0) = !(s2.basis (y1.headD 0) ^^ s2.basis (y2.headD 0) ^^ s2.basis (y3.headD 0)) := by
    rw [h5_pres_r2 _ hr2_0m, h5_pres_M _ (l_count_mem_of_le hy10_cnt (by simp)),
        h5_pres_M _ (l_count_mem_of_le hy20_cnt (by simp)), h5_pres_M _ (l_count_mem_of_le hy30_cnt (by simp))]; exact hs1_r20
  have hs2_r21 : s2.basis ((L.r2.drop 1).headD 0) = false := (h5_pres_r2 _ hr2_1m).trans hs1_r2_bits.2
  have hnd6 : (y1 ++ y2 ++ y3 ++ L.r6Hi ++ sc6 ++
      [L.r5.headD 0, (L.r5.drop 1).headD 0, L.r1.headD 0, (L.r1.drop 1).headD 0, L.r2.headD 0, (L.r2.drop 1).headD 0]).Nodup :=
    nodup_of_count_le_local hnd (fun w => by
      have _c0 := hMcnt w; have _c1 := hLw w; have _c5 := l_count_first2_le L.r5 (by omega) w
      have _c1' := l_count_first2_le L.r1 (by omega) w; have _c2 := l_count_first2_le L.r2 (by omega) w
      simp only [sc6, List.count_append, W4_Toom4_Square.count_cons_eq, List.count_nil] at _c0 _c1 _c5 _c1' _c2 ⊢; omega)
  obtain ⟨hp6, h6_r6, h6_sc0, h6_fr⟩ := ECDSAAdd.Entrant.OptSquare.makeR6Opt_spec y1 y2 y3 L.r6Hi sc6
    (L.r5.headD 0) ((L.r5.drop 1).headD 0) (L.r1.headD 0) ((L.r1.drop 1).headD 0)
    (L.r2.headD 0) ((L.r2.drop 1).headD 0) hnd6 hy1 hy2 hy3 hr6
    (by simp only [sc6, List.length_append, hr0, hr3, hr4]; omega) s2 m6
    (l_allZero_of_count_le (fun w => by simp only [sc5, List.count_append]; omega) h5_sc0)
    (l_allZero_of_count_le (fun w => by simp only [sc5, sc6, List.count_append]; omega) h5_sc0)
    hs2_r50 hs2_r5_bits.2 hs2_r10 hs2_r11 hs2_r20 hs2_r21
  set s3 := run (OptSquare.makeR6Opt y1 y2 y3 L.r6Hi sc6 (L.r5.headD 0) ((L.r5.drop 1).headD 0)
    (L.r1.headD 0) ((L.r1.drop 1).headD 0) (L.r2.headD 0) ((L.r2.drop 1).headD 0)) m6 s2
  have h6_pres_M : ∀ q ∈ M, s3.basis q = s2.basis q := fun q hq =>
    h6_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have h_c1 := hLw w; simp only [sc6, List.count_append] at h_c1 ⊢; omega) hq)
  have hs3_M : ∀ q ∈ M, s3.basis q = s0.basis q := fun q hq => (h6_pres_M q hq).trans (hs2_M q hq)
  have hy_s3 : regValue y0r s3.basis = W4_Toom4_Sem7a.y0rOf (regValue M s0.basis) ∧
      regValue y1 s3.basis = W4_Toom4_Sem7a.y1Of (regValue M s0.basis) ∧
      regValue y2 s3.basis = W4_Toom4_Sem7a.y2Of (regValue M s0.basis) ∧
      regValue y3 s3.basis = W4_Toom4_Sem7a.y3Of (regValue M s0.basis) :=
    ⟨(regValue_congr y0r _ _ (fun q hq => hs3_M q (l_count_mem_of_le (fun w => by have := hMcnt w; omega) hq))).trans hv0,
     (regValue_congr y1 _ _ (fun q hq => hs3_M q (l_count_mem_of_le (fun w => by have := hMcnt w; omega) hq))).trans hv1,
     (regValue_congr y2 _ _ (fun q hq => hs3_M q (l_count_mem_of_le (fun w => by have := hMcnt w; omega) hq))).trans hv2,
     (regValue_congr y3 _ _ (fun q hq => hs3_M q (l_count_mem_of_le (fun w => by have := hMcnt w; omega) hq))).trans hv3⟩
  have h6_pres_r5 : ∀ q ∈ L.r5, s3.basis q = s2.basis q := fun q hq =>
    h6_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have := hLw w; simp only [sc6, List.count_append]; omega) hq)
  have h6_pres_r1 : ∀ q ∈ L.r1, s3.basis q = s2.basis q := fun q hq =>
    h6_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have := hLw w; simp only [sc6, List.count_append]; omega) hq)
  have h6_pres_r2 : ∀ q ∈ L.r2, s3.basis q = s2.basis q := fun q hq =>
    h6_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have := hLw w; simp only [sc6, List.count_append]; omega) hq)
  have hs3_r50 : s3.basis (L.r5.headD 0) = s3.basis (y3.headD 0) := by
    rw [h6_pres_r5 _ hr5_0m, h6_pres_M _ (l_count_mem_of_le hy30_cnt (by simp))]; exact hs2_r50
  have hs3_r51 : s3.basis ((L.r5.drop 1).headD 0) = false := (h6_pres_r5 _ hr5_1m).trans hs2_r5_bits.2
  have hs3_r10 : s3.basis (L.r1.headD 0) = !(s3.basis (y1.headD 0) ^^ s3.basis (y2.headD 0) ^^ s3.basis (y3.headD 0)) := by
    rw [h6_pres_r1 _ hr1_0m, h6_pres_M _ (l_count_mem_of_le hy10_cnt (by simp)),
        h6_pres_M _ (l_count_mem_of_le hy20_cnt (by simp)), h6_pres_M _ (l_count_mem_of_le hy30_cnt (by simp))]; exact hs2_r10
  have hs3_r11 : s3.basis ((L.r1.drop 1).headD 0) = false := (h6_pres_r1 _ hr1_1m).trans hs2_r11
  have hs3_r20 : s3.basis (L.r2.headD 0) = !(s3.basis (y1.headD 0) ^^ s3.basis (y2.headD 0) ^^ s3.basis (y3.headD 0)) := by
    rw [h6_pres_r2 _ hr2_0m, h6_pres_M _ (l_count_mem_of_le hy10_cnt (by simp)),
        h6_pres_M _ (l_count_mem_of_le hy20_cnt (by simp)), h6_pres_M _ (l_count_mem_of_le hy30_cnt (by simp))]; exact hs2_r20
  have hs3_r21 : s3.basis ((L.r2.drop 1).headD 0) = false := (h6_pres_r2 _ hr2_1m).trans hs2_r21
  have hnd34 : (y0r ++ y1 ++ y2 ++ y3 ++ L.r3 ++ L.r4 ++ sc34 ++
      [L.r5.headD 0, (L.r5.drop 1).headD 0, L.r1.headD 0, (L.r1.drop 1).headD 0, L.r2.headD 0, (L.r2.drop 1).headD 0]).Nodup :=
    nodup_of_count_le_local hnd (fun w => by
      have _c0 := hMcnt w; have _c1 := hLw w; have _c5 := l_count_first2_le L.r5 (by omega) w
      have _c1' := l_count_first2_le L.r1 (by omega) w; have _c2 := l_count_first2_le L.r2 (by omega) w
      simp only [sc34, List.count_append, W4_Toom4_Square.count_cons_eq, List.count_nil] at _c0 _c1 _c5 _c1' _c2 ⊢; omega)
  obtain ⟨hp34, h34_r3, h34_r4, h34_sc0, h34_fr⟩ := makeR34R34_spec y0r y1 y2 y3 L.r3 L.r4 sc34
    (L.r5.headD 0) ((L.r5.drop 1).headD 0) (L.r1.headD 0) ((L.r1.drop 1).headD 0)
    (L.r2.headD 0) ((L.r2.drop 1).headD 0) hnd34 hy0r hy1 hy2 hy3 hr3 hr4
    (by simp only [sc34, List.length_append, hr0]; omega) s3 m34
    (l_allZero_of_count_le (fun w => by simp only [sc6, List.count_append]; omega) h6_sc0)
    (l_allZero_of_count_le (fun w => by simp only [sc6, List.count_append]; omega) h6_sc0)
    (l_allZero_of_count_le (fun w => by simp only [sc6, sc34, List.count_append]; omega) h6_sc0)
    hs3_r50 hs3_r51 hs3_r10 hs3_r11 hs3_r20 hs3_r21
  set s4 := run (makeR34R34 y0r y1 y2 y3 L.r3 L.r4 sc34 (L.r5.headD 0) ((L.r5.drop 1).headD 0)
    (L.r1.headD 0) ((L.r1.drop 1).headD 0) (L.r2.headD 0) ((L.r2.drop 1).headD 0)) m34 s3
  have hs4_M : ∀ q ∈ M, s4.basis q = s0.basis q := fun q hq =>
    (h34_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have h_c1 := hLw w; simp only [sc34, List.count_append] at h_c1 ⊢; omega) hq)).trans (hs3_M q hq)
  have hy_s4 : regValue y0r s4.basis = W4_Toom4_Sem7a.y0rOf (regValue M s0.basis) :=
    (regValue_congr y0r _ _ (fun q hq => hs4_M q (l_count_mem_of_le (fun w => by have := hMcnt w; omega) hq))).trans hv0
  have hnd0 : (y0r ++ L.r0Hi ++ pFree).Nodup := nodup_of_count_le_local hnd (fun w => by
    have _c0 := hMcnt w; have _c1 := hLw w; simp only [List.count_append] at _c0 _c1 ⊢; omega)
  obtain ⟨hp0s, h0_r0, _, h0_fr⟩ := directSquareMake_oddStripped_spec y0r L.r0Hi pFree hnd0 (by omega) (by omega) (by omega) s4 m0
    (l_allZero_of_count_le (fun w => by simp only [sc34, List.count_append]; omega) h34_sc0)
    (l_allZero_of_count_le (fun w => by simp only [sc34, List.count_append]; omega) h34_sc0)
  set s5 := run (directSquareMake y0r L.r0Hi true pFree).1 m0 s4
  have h0_pres_L : ∀ (sub : List Wire), (∀ w, sub.count w ≤ L.r1.count w + L.r2.count w + L.r3.count w + L.r4.count w + L.r5.count w + L.r6Hi.count w) →
      ∀ q ∈ sub, s5.basis q = s4.basis q := fun sub hle q hq =>
    h0_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have := hMcnt w; have := hLw w; have := hle w; simp only [List.count_append] at this ⊢; omega) hq)
  refine ⟨by rw [hp0s, hp34, hp6, hp5, hp21], ?_, ?_, ?_⟩
  · refine ⟨by rw [h0_r0, hy_s4, sq], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [regValue_congr L.r1 _ _ (fun q hq =>
        (((h0_pres_L L.r1 (fun w => by omega) q hq).trans
          (h34_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have := hLw w; simp only [sc34, List.count_append]; omega) hq))).trans
          (h6_pres_r1 q hq)).trans (h5_pres_r1 q hq)), h21_r1, hv0, hv1, hv2, hv3]; dsimp only [iv_r1, iv_y0]
    · rw [regValue_congr L.r2 _ _ (fun q hq =>
        (((h0_pres_L L.r2 (fun w => by omega) q hq).trans
          (h34_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have := hLw w; simp only [sc34, List.count_append]; omega) hq))).trans
          (h6_pres_r2 q hq)).trans (h5_pres_r2 q hq)), h21_r2, hv0, hv1, hv2, hv3]; dsimp only [iv_r2, iv_y0]
    · rw [hy_s3.1, hy_s3.2.1, hy_s3.2.2.1, hy_s3.2.2.2] at h34_r3
      exact ⟨by rw [h0_pres_L L.r3 (fun w => by omega) _ (headD_mem_of_pos L.r3 (by omega))]; exact h34_r3.1,
             by rw [h0_pres_L L.r3 (fun w => by omega) _ (headD_drop_mem L.r3 1 (by omega))]; exact h34_r3.2.1,
             by rw [h0_pres_L L.r3 (fun w => by omega) _ (headD_drop_mem L.r3 2 (by omega))]; exact h34_r3.2.2.1,
             by rw [regValue_congr (L.r3.drop 3) _ _ (fun q hq => h0_pres_L L.r3 (fun w => by omega) q (List.mem_of_mem_drop hq))]; exact h34_r3.2.2.2⟩
    · rw [hy_s3.1, hy_s3.2.1, hy_s3.2.2.1, hy_s3.2.2.2] at h34_r4
      exact ⟨by rw [h0_pres_L L.r4 (fun w => by omega) _ (headD_mem_of_pos L.r4 (by omega))]; exact h34_r4.1,
             by rw [h0_pres_L L.r4 (fun w => by omega) _ (headD_drop_mem L.r4 2 (by omega))]; exact h34_r4.2.1,
             by rw [regValue_congr (L.r4.drop 3) _ _ (fun q hq => h0_pres_L L.r4 (fun w => by omega) q (List.mem_of_mem_drop hq)),
                    h0_pres_L L.r4 (fun w => by omega) _ (headD_drop_mem L.r4 1 (by omega))]; exact h34_r4.2.2⟩
    · rw [regValue_congr L.r5 _ _ (fun q hq =>
        ((h0_pres_L L.r5 (fun w => by omega) q hq).trans
          (h34_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have := hLw w; simp only [sc34, List.count_append]; omega) hq))).trans
          (h6_pres_r5 q hq)), h5_r5, hy_s1.1, hy_s1.2.1, hy_s1.2.2.1, hy_s1.2.2.2]; dsimp only [iv_r5, iv_y0]
    · rw [regValue_congr L.r6Hi _ _ (fun q hq =>
        (h0_pres_L L.r6Hi (fun w => by omega) q hq).trans
          (h34_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have := hLw w; simp only [sc34, List.count_append]; omega) hq))),
        h6_r6, hy_s2.2.2.2]
  · intro q hq
    rw [h0_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have := hLw w; simp only [List.count_append]; omega) hq)]
    exact h34_sc0 q (List.mem_append_right _ hq)
  · intro q hq
    have hq_sub : ∀ sub : List Wire, (∀ w, sub.count w ≤ (W4_Toom4_Sem7a.leafRegsWires L ++ pFree).count w) → q ∉ sub :=
      fun sub hle hm => hq (l_count_mem_of_le hle hm)
    rw [h0_fr q (hq_sub L.r0Hi (fun w => by have := hLw w; simp only [List.count_append]; omega)),
        h34_fr q (hq_sub (L.r3 ++ L.r4 ++ sc34) (fun w => by have := hLw w; simp only [sc34, List.count_append]; omega)),
        h6_fr q (hq_sub (L.r6Hi ++ sc6) (fun w => by have := hLw w; simp only [sc6, List.count_append]; omega)),
        h5_fr q (hq_sub (L.r5 ++ sc5) (fun w => by have := hLw w; simp only [sc5, List.count_append]; omega)),
        h21_fr q (hq_sub (L.r1 ++ L.r2 ++ sc21) (fun w => by have := hLw w; simp only [sc21, List.count_append]; omega))]

theorem toom4LeavesClearR34_spec (M : List Wire) (L : LeafRegs) (pFree : Pool)
    (hnd : (M ++ W4_Toom4_Sem7a.leafRegsWires L ++ pFree).Nodup)
    (hM : M.length = 255) (hL : W4_Toom4_Sem7a.LeafRegsLen L) (hp : 85 ≤ pFree.length)
    (s0 : State) (m : List Bool)
    (hLv : LeafValuesR34 (W4_Toom4_Sem7a.y0rOf (regValue M s0.basis))
      (W4_Toom4_Sem7a.y1Of (regValue M s0.basis))
      (W4_Toom4_Sem7a.y2Of (regValue M s0.basis))
      (W4_Toom4_Sem7a.y3Of (regValue M s0.basis)) L s0.basis)
    (hp0 : AllZero pFree s0.basis) :
    let out := run (toom4LeavesClearR34 M L pFree) m s0
    out.phase = s0.phase ∧
    AllZero (W4_Toom4_Sem7a.leafRegsWires L ++ pFree) out.basis ∧
    ∀ q, q ∉ W4_Toom4_Sem7a.leafRegsWires L ++ pFree → out.basis q = s0.basis q := by
  unfold toom4LeavesClearR34; dsimp only
  obtain ⟨hr0, hr1, hr2, hr3, hr4, hr5, hr6⟩ := hL
  obtain ⟨hLv0, hLv1, hLv2, hLv3, hLv4, hLv5, hLv6⟩ := hLv
  obtain ⟨hy0r, hy1, hy2, hy3, hMcnt, hv0, hv1, hv2, hv3, _, _⟩ := W4_Toom4_Sem7a.M_limbs_spec M hM s0.basis
  set y0r := slice M 0 63; set y1 := slice M 63 127; set y2 := slice M 127 191; set y3 := slice M 191 255
  set sc34 := L.r0Hi ++ pFree; set sc6 := L.r0Hi ++ L.r3 ++ L.r4 ++ pFree
  set sc5 := L.r0Hi ++ L.r3 ++ L.r4 ++ L.r6Hi ++ pFree
  set sc21 := L.r0Hi ++ L.r3 ++ L.r4 ++ L.r5 ++ L.r6Hi ++ pFree
  have hLw : ∀ w, (W4_Toom4_Sem7a.leafRegsWires L).count w =
      L.r0Hi.count w + L.r1.count w + L.r2.count w + L.r3.count w + L.r4.count w + L.r5.count w + L.r6Hi.count w := by
    intro w; simp only [W4_Toom4_Sem7a.leafRegsWires, List.count_append]
  have hy10_cnt : ∀ w, ([y1.headD 0] : List Wire).count w ≤ M.count w := fun w => by
    have h1 := l_count_headD_tail y1 (by omega) w; have h2 := hMcnt w; omega
  have hy20_cnt : ∀ w, ([y2.headD 0] : List Wire).count w ≤ M.count w := fun w => by
    have h1 := l_count_headD_tail y2 (by omega) w; have h2 := hMcnt w; omega
  have hy30_cnt : ∀ w, ([y3.headD 0] : List Wire).count w ≤ M.count w := fun w => by
    have h1 := l_count_headD_tail y3 (by omega) w; have h2 := hMcnt w; omega
  have hr1_0m := headD_mem_of_pos L.r1 (by omega); have hr1_1m := headD_drop_mem L.r1 1 (by omega)
  have hr2_0m := headD_mem_of_pos L.r2 (by omega); have hr2_1m := headD_drop_mem L.r2 1 (by omega)
  have hr5_0m := headD_mem_of_pos L.r5 (by omega); have hr5_1m := headD_drop_mem L.r5 1 (by omega)
  obtain ⟨m_pre3, m12, hr⟩ := run_append2 _ _ m s0; rw [hr]; clear hr
  obtain ⟨m_pre2, m5, hr⟩ := run_append2 _ _ m_pre3 s0; rw [hr]; clear hr
  obtain ⟨m_pre1, m6, hr⟩ := run_append2 _ _ m_pre2 s0; rw [hr]; clear hr
  obtain ⟨m0, m43, hr⟩ := run_append2 _ _ m_pre1 s0; rw [hr]; clear hr
  have hnd0 : (y0r ++ L.r0Hi ++ pFree).Nodup := nodup_of_count_le_local hnd (fun w => by
    have _c0 := hMcnt w; have _c1 := hLw w; simp only [List.count_append] at _c0 _c1 ⊢; omega)
  obtain ⟨hp0s, h0_r00, _, h0_fr⟩ := pairedClear_oddStripped_spec y0r L.r0Hi pFree hnd0 (by omega) (by omega) (by omega) s0 m0
    (by rw [hv0, sq]; exact hLv0) hp0
  set s1 := run (pairedClear y0r L.r0Hi true pFree).1 m0 s0
  have hs1_sc340 : AllZero sc34 s1.basis := fun q hq => by
    simp only [sc34, List.mem_append] at hq
    rcases hq with h | h
    · exact h0_r00 q h
    · rw [h0_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have := hLw w; simp only [List.count_append]; omega) h)]
      exact hp0 q h
  have hs1_M : ∀ q ∈ M, s1.basis q = s0.basis q := fun q hq =>
    h0_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have := hLw w; simp only [List.count_append]; omega) hq)
  have hy_s1 : regValue y0r s1.basis = W4_Toom4_Sem7a.y0rOf (regValue M s0.basis) ∧
      regValue y1 s1.basis = W4_Toom4_Sem7a.y1Of (regValue M s0.basis) ∧
      regValue y2 s1.basis = W4_Toom4_Sem7a.y2Of (regValue M s0.basis) ∧
      regValue y3 s1.basis = W4_Toom4_Sem7a.y3Of (regValue M s0.basis) :=
    ⟨(regValue_congr y0r _ _ (fun q hq => hs1_M q (l_count_mem_of_le (fun w => by have := hMcnt w; omega) hq))).trans hv0,
     (regValue_congr y1 _ _ (fun q hq => hs1_M q (l_count_mem_of_le (fun w => by have := hMcnt w; omega) hq))).trans hv1,
     (regValue_congr y2 _ _ (fun q hq => hs1_M q (l_count_mem_of_le (fun w => by have := hMcnt w; omega) hq))).trans hv2,
     (regValue_congr y3 _ _ (fun q hq => hs1_M q (l_count_mem_of_le (fun w => by have := hMcnt w; omega) hq))).trans hv3⟩
  have h0_pres_L : ∀ (sub : List Wire), (∀ w, sub.count w ≤ L.r1.count w + L.r2.count w + L.r3.count w + L.r4.count w + L.r5.count w + L.r6Hi.count w) →
      ∀ q ∈ sub, s1.basis q = s0.basis q := fun sub hle q hq =>
    h0_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have := hMcnt w; have := hLw w; have := hle w; simp only [List.count_append] at this ⊢; omega) hq)
  have hs1_y10 : s1.basis (y1.headD 0) = decide (regValue y1 s1.basis % 2 = 1) := by simpa using l_regValue_bit_at y1 s1.basis 0 (by omega)
  have hs1_y20 : s1.basis (y2.headD 0) = decide (regValue y2 s1.basis % 2 = 1) := by simpa using l_regValue_bit_at y2 s1.basis 0 (by omega)
  have hs1_y30 : s1.basis (y3.headD 0) = decide (regValue y3 s1.basis % 2 = 1) := by simpa using l_regValue_bit_at y3 s1.basis 0 (by omega)
  have hs1_r5_bits := ECDSAAdd.Entrant.OptSquare.sq_low2_bits L.r5 s1.basis _ (by omega) (by rw [regValue_congr L.r5 _ s0.basis (h0_pres_L L.r5 (fun w => by omega))]; exact hLv5)
  have hs1_r1_bits := ECDSAAdd.Entrant.OptSquare.sq_low2_bits L.r1 s1.basis _ (by omega) (by rw [regValue_congr L.r1 _ s0.basis (h0_pres_L L.r1 (fun w => by omega))]; exact hLv1)
  have hs1_r2_bits := ECDSAAdd.Entrant.OptSquare.sq_low2_bits L.r2 s1.basis _ (by omega) (by rw [regValue_congr L.r2 _ s0.basis (h0_pres_L L.r2 (fun w => by omega))]; exact hLv2)
  have hs1_r50 : s1.basis (L.r5.headD 0) = s1.basis (y3.headD 0) := by
    rw [hs1_r5_bits.1, hs1_y30, hy_s1.2.2.2]; exact ECDSAAdd.Entrant.OptSquare.decide_mod2_r5 _ _ _ _
  have hs1_r10 : s1.basis (L.r1.headD 0) = !(s1.basis (y1.headD 0) ^^ s1.basis (y2.headD 0) ^^ s1.basis (y3.headD 0)) := by
    rw [hs1_r1_bits.1, hs1_y10, hs1_y20, hs1_y30, hy_s1.2.1, hy_s1.2.2.1, hy_s1.2.2.2]; exact ECDSAAdd.Entrant.OptSquare.decide_mod2_odd_sum3 _ _ _ _
  have hs1_r20 : s1.basis (L.r2.headD 0) = !(s1.basis (y1.headD 0) ^^ s1.basis (y2.headD 0) ^^ s1.basis (y3.headD 0)) := by
    rw [hs1_r2_bits.1, hs1_y10, hs1_y20, hs1_y30, hy_s1.2.1, hy_s1.2.2.1, hy_s1.2.2.2]; exact ECDSAAdd.Entrant.OptSquare.decide_mod2_natAbs_sub _ _ _ _
  have hnd34 : (y0r ++ y1 ++ y2 ++ y3 ++ L.r3 ++ L.r4 ++ sc34 ++
      [L.r5.headD 0, (L.r5.drop 1).headD 0, L.r1.headD 0, (L.r1.drop 1).headD 0, L.r2.headD 0, (L.r2.drop 1).headD 0]).Nodup :=
    nodup_of_count_le_local hnd (fun w => by
      have _c0 := hMcnt w; have _c1 := hLw w; have _c5 := l_count_first2_le L.r5 (by omega) w
      have _c1' := l_count_first2_le L.r1 (by omega) w; have _c2 := l_count_first2_le L.r2 (by omega) w
      simp only [sc34, List.count_append, W4_Toom4_Square.count_cons_eq, List.count_nil] at _c0 _c1 _c5 _c1' _c2 ⊢; omega)
  obtain ⟨hp43, h43_r30, h43_r40, h43_sc0, h43_fr⟩ := clearR43R34_spec y0r y1 y2 y3 L.r3 L.r4 sc34
    (L.r5.headD 0) ((L.r5.drop 1).headD 0) (L.r1.headD 0) ((L.r1.drop 1).headD 0)
    (L.r2.headD 0) ((L.r2.drop 1).headD 0) hnd34 hy0r hy1 hy2 hy3 hr3 hr4
    (by simp only [sc34, List.length_append, hr0]; omega) s1 m43
    ⟨by rw [h0_pres_L L.r3 (fun w => by omega) _ (headD_mem_of_pos L.r3 (by omega))]; exact hLv3.1,
     by rw [h0_pres_L L.r3 (fun w => by omega) _ (headD_drop_mem L.r3 1 (by omega))]; exact hLv3.2.1,
     by rw [h0_pres_L L.r3 (fun w => by omega) _ (headD_drop_mem L.r3 2 (by omega))]; exact hLv3.2.2.1,
     by rw [regValue_congr (L.r3.drop 3) _ s0.basis (fun q hq => h0_pres_L L.r3 (fun w => by omega) q (List.mem_of_mem_drop hq)),
            hy_s1.1, hy_s1.2.1, hy_s1.2.2.1, hy_s1.2.2.2]; exact hLv3.2.2.2⟩
    ⟨by rw [h0_pres_L L.r4 (fun w => by omega) _ (headD_mem_of_pos L.r4 (by omega))]; exact hLv4.1,
     by rw [h0_pres_L L.r4 (fun w => by omega) _ (headD_drop_mem L.r4 2 (by omega))]; exact hLv4.2.1,
     by rw [regValue_congr (L.r4.drop 3) _ s0.basis (fun q hq => h0_pres_L L.r4 (fun w => by omega) q (List.mem_of_mem_drop hq)),
            h0_pres_L L.r4 (fun w => by omega) _ (headD_drop_mem L.r4 1 (by omega)),
            hy_s1.1, hy_s1.2.1, hy_s1.2.2.1, hy_s1.2.2.2]; exact hLv4.2.2⟩
    hs1_sc340 hs1_r50 hs1_r5_bits.2 hs1_r10 hs1_r1_bits.2 hs1_r20 hs1_r2_bits.2
  set s2 := run (clearR43R34 y0r y1 y2 y3 L.r3 L.r4 sc34 (L.r5.headD 0) ((L.r5.drop 1).headD 0)
    (L.r1.headD 0) ((L.r1.drop 1).headD 0) (L.r2.headD 0) ((L.r2.drop 1).headD 0)) m43 s1
  have hs2_sc60 : AllZero sc6 s2.basis := fun q hq => by
    simp only [sc6, List.mem_append] at hq
    rcases hq with ((h | h) | h) | h
    · exact h43_sc0 q (List.mem_append_left _ h)
    · exact h43_r30 q h
    · exact h43_r40 q h
    · exact h43_sc0 q (List.mem_append_right _ h)
  have h43_pres_M : ∀ q ∈ M, s2.basis q = s1.basis q := fun q hq =>
    h43_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have := hLw w; simp only [sc34, List.count_append]; omega) hq)
  have hs2_M : ∀ q ∈ M, s2.basis q = s0.basis q := fun q hq => (h43_pres_M q hq).trans (hs1_M q hq)
  have hy_s2 : regValue y0r s2.basis = W4_Toom4_Sem7a.y0rOf (regValue M s0.basis) ∧
      regValue y1 s2.basis = W4_Toom4_Sem7a.y1Of (regValue M s0.basis) ∧
      regValue y2 s2.basis = W4_Toom4_Sem7a.y2Of (regValue M s0.basis) ∧
      regValue y3 s2.basis = W4_Toom4_Sem7a.y3Of (regValue M s0.basis) :=
    ⟨(regValue_congr y0r _ _ (fun q hq => hs2_M q (l_count_mem_of_le (fun w => by have := hMcnt w; omega) hq))).trans hv0,
     (regValue_congr y1 _ _ (fun q hq => hs2_M q (l_count_mem_of_le (fun w => by have := hMcnt w; omega) hq))).trans hv1,
     (regValue_congr y2 _ _ (fun q hq => hs2_M q (l_count_mem_of_le (fun w => by have := hMcnt w; omega) hq))).trans hv2,
     (regValue_congr y3 _ _ (fun q hq => hs2_M q (l_count_mem_of_le (fun w => by have := hMcnt w; omega) hq))).trans hv3⟩
  have h43_pres_r5 : ∀ q ∈ L.r5, s2.basis q = s1.basis q := fun q hq =>
    h43_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have := hLw w; simp only [sc34, List.count_append]; omega) hq)
  have h43_pres_r1 : ∀ q ∈ L.r1, s2.basis q = s1.basis q := fun q hq =>
    h43_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have := hLw w; simp only [sc34, List.count_append]; omega) hq)
  have h43_pres_r2 : ∀ q ∈ L.r2, s2.basis q = s1.basis q := fun q hq =>
    h43_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have := hLw w; simp only [sc34, List.count_append]; omega) hq)
  have hs2_r50 : s2.basis (L.r5.headD 0) = s2.basis (y3.headD 0) := by
    rw [h43_pres_r5 _ hr5_0m, h43_pres_M _ (l_count_mem_of_le hy30_cnt (by simp))]; exact hs1_r50
  have hs2_r51 : s2.basis ((L.r5.drop 1).headD 0) = false := (h43_pres_r5 _ hr5_1m).trans hs1_r5_bits.2
  have hs2_r10 : s2.basis (L.r1.headD 0) = !(s2.basis (y1.headD 0) ^^ s2.basis (y2.headD 0) ^^ s2.basis (y3.headD 0)) := by
    rw [h43_pres_r1 _ hr1_0m, h43_pres_M _ (l_count_mem_of_le hy10_cnt (by simp)),
        h43_pres_M _ (l_count_mem_of_le hy20_cnt (by simp)), h43_pres_M _ (l_count_mem_of_le hy30_cnt (by simp))]; exact hs1_r10
  have hs2_r11 : s2.basis ((L.r1.drop 1).headD 0) = false := (h43_pres_r1 _ hr1_1m).trans hs1_r1_bits.2
  have hs2_r20 : s2.basis (L.r2.headD 0) = !(s2.basis (y1.headD 0) ^^ s2.basis (y2.headD 0) ^^ s2.basis (y3.headD 0)) := by
    rw [h43_pres_r2 _ hr2_0m, h43_pres_M _ (l_count_mem_of_le hy10_cnt (by simp)),
        h43_pres_M _ (l_count_mem_of_le hy20_cnt (by simp)), h43_pres_M _ (l_count_mem_of_le hy30_cnt (by simp))]; exact hs1_r20
  have hs2_r21 : s2.basis ((L.r2.drop 1).headD 0) = false := (h43_pres_r2 _ hr2_1m).trans hs1_r2_bits.2
  have hnd6 : (y1 ++ y2 ++ y3 ++ L.r6Hi ++ sc6 ++
      [L.r5.headD 0, (L.r5.drop 1).headD 0, L.r1.headD 0, (L.r1.drop 1).headD 0, L.r2.headD 0, (L.r2.drop 1).headD 0]).Nodup :=
    nodup_of_count_le_local hnd (fun w => by
      have _c0 := hMcnt w; have _c1 := hLw w; have _c5 := l_count_first2_le L.r5 (by omega) w
      have _c1' := l_count_first2_le L.r1 (by omega) w; have _c2 := l_count_first2_le L.r2 (by omega) w
      simp only [sc6, List.count_append, W4_Toom4_Square.count_cons_eq, List.count_nil] at _c0 _c1 _c5 _c1' _c2 ⊢; omega)
  obtain ⟨hp6, h6_r60, h6_sc0, h6_fr⟩ := ECDSAAdd.Entrant.OptSquare.clearR6Opt_spec y1 y2 y3 L.r6Hi sc6
    (L.r5.headD 0) ((L.r5.drop 1).headD 0) (L.r1.headD 0) ((L.r1.drop 1).headD 0)
    (L.r2.headD 0) ((L.r2.drop 1).headD 0) hnd6 hy1 hy2 hy3 hr6
    (by simp only [sc6, List.length_append, hr0, hr3, hr4]; omega) s2 m6
    (by rw [regValue_congr L.r6Hi _ s0.basis (fun q hq =>
          (h43_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have := hLw w; simp only [sc34, List.count_append]; omega) hq)).trans
          (h0_pres_L L.r6Hi (fun w => by omega) q hq)), hy_s2.2.2.2]; exact hLv6)
    hs2_sc60 hs2_r50 hs2_r51 hs2_r10 hs2_r11 hs2_r20 hs2_r21
  set s3 := run (OptSquare.clearR6Opt y1 y2 y3 L.r6Hi sc6 (L.r5.headD 0) ((L.r5.drop 1).headD 0)
    (L.r1.headD 0) ((L.r1.drop 1).headD 0) (L.r2.headD 0) ((L.r2.drop 1).headD 0)) m6 s2
  have hs3_sc50 : AllZero sc5 s3.basis := fun q hq => by
    simp only [sc5, List.mem_append] at hq
    rcases hq with (((h | h) | h) | h) | h
    · exact h6_sc0 q (by simp [sc6, h])
    · exact h6_sc0 q (by simp [sc6, h])
    · exact h6_sc0 q (by simp [sc6, h])
    · exact h6_r60 q h
    · exact h6_sc0 q (by simp [sc6, h])
  have h6_pres_M : ∀ q ∈ M, s3.basis q = s2.basis q := fun q hq =>
    h6_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have := hLw w; simp only [sc6, List.count_append]; omega) hq)
  have hs3_M : ∀ q ∈ M, s3.basis q = s0.basis q := fun q hq => (h6_pres_M q hq).trans (hs2_M q hq)
  have hy_s3 : regValue y0r s3.basis = W4_Toom4_Sem7a.y0rOf (regValue M s0.basis) ∧
      regValue y1 s3.basis = W4_Toom4_Sem7a.y1Of (regValue M s0.basis) ∧
      regValue y2 s3.basis = W4_Toom4_Sem7a.y2Of (regValue M s0.basis) ∧
      regValue y3 s3.basis = W4_Toom4_Sem7a.y3Of (regValue M s0.basis) :=
    ⟨(regValue_congr y0r _ _ (fun q hq => hs3_M q (l_count_mem_of_le (fun w => by have := hMcnt w; omega) hq))).trans hv0,
     (regValue_congr y1 _ _ (fun q hq => hs3_M q (l_count_mem_of_le (fun w => by have := hMcnt w; omega) hq))).trans hv1,
     (regValue_congr y2 _ _ (fun q hq => hs3_M q (l_count_mem_of_le (fun w => by have := hMcnt w; omega) hq))).trans hv2,
     (regValue_congr y3 _ _ (fun q hq => hs3_M q (l_count_mem_of_le (fun w => by have := hMcnt w; omega) hq))).trans hv3⟩
  have h6_pres_r5 : ∀ q ∈ L.r5, s3.basis q = s2.basis q := fun q hq =>
    h6_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have := hLw w; simp only [sc6, List.count_append]; omega) hq)
  have h6_pres_r1 : ∀ q ∈ L.r1, s3.basis q = s2.basis q := fun q hq =>
    h6_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have := hLw w; simp only [sc6, List.count_append]; omega) hq)
  have h6_pres_r2 : ∀ q ∈ L.r2, s3.basis q = s2.basis q := fun q hq =>
    h6_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have := hLw w; simp only [sc6, List.count_append]; omega) hq)
  have hs3_r10 : s3.basis (L.r1.headD 0) = !(s3.basis (y1.headD 0) ^^ s3.basis (y2.headD 0) ^^ s3.basis (y3.headD 0)) := by
    rw [h6_pres_r1 _ hr1_0m, h6_pres_M _ (l_count_mem_of_le hy10_cnt (by simp)),
        h6_pres_M _ (l_count_mem_of_le hy20_cnt (by simp)), h6_pres_M _ (l_count_mem_of_le hy30_cnt (by simp))]; exact hs2_r10
  have hs3_r11 : s3.basis ((L.r1.drop 1).headD 0) = false := (h6_pres_r1 _ hr1_1m).trans hs2_r11
  have hs3_r20 : s3.basis (L.r2.headD 0) = !(s3.basis (y1.headD 0) ^^ s3.basis (y2.headD 0) ^^ s3.basis (y3.headD 0)) := by
    rw [h6_pres_r2 _ hr2_0m, h6_pres_M _ (l_count_mem_of_le hy10_cnt (by simp)),
        h6_pres_M _ (l_count_mem_of_le hy20_cnt (by simp)), h6_pres_M _ (l_count_mem_of_le hy30_cnt (by simp))]; exact hs2_r20
  have hs3_r21 : s3.basis ((L.r2.drop 1).headD 0) = false := (h6_pres_r2 _ hr2_1m).trans hs2_r21
  have hnd5 : (y0r ++ y1 ++ y2 ++ y3 ++ L.r5 ++ sc5 ++
      [L.r1.headD 0, (L.r1.drop 1).headD 0, L.r2.headD 0, (L.r2.drop 1).headD 0]).Nodup :=
    nodup_of_count_le_local hnd (fun w => by
      have _c0 := hMcnt w; have _c1 := hLw w; have _c1' := l_count_first2_le L.r1 (by omega) w; have _c2 := l_count_first2_le L.r2 (by omega) w
      simp only [sc5, List.count_append, W4_Toom4_Square.count_cons_eq, List.count_nil] at _c0 _c1 _c1' _c2 ⊢; omega)
  obtain ⟨hp5, h5_r50, h5_sc0, h5_fr⟩ := ECDSAAdd.Entrant.OptSquare.clearR5Opt_spec y0r y1 y2 y3 L.r5 sc5
    (L.r1.headD 0) ((L.r1.drop 1).headD 0) (L.r2.headD 0) ((L.r2.drop 1).headD 0) hnd5 hy0r hy1 hy2 hy3 hr5
    (by simp only [sc5, List.length_append, hr0, hr3, hr4, hr6]; omega) s3 m5
    (by rw [regValue_congr L.r5 _ s0.basis (fun q hq => ((h6_pres_r5 q hq).trans (h43_pres_r5 q hq)).trans (h0_pres_L L.r5 (fun w => by omega) q hq)),
            hy_s3.1, hy_s3.2.1, hy_s3.2.2.1, hy_s3.2.2.2]; exact hLv5)
    hs3_sc50 hs3_r10 hs3_r11 hs3_r20 hs3_r21
  set s4 := run (OptSquare.clearR5Opt y0r y1 y2 y3 L.r5 sc5 (L.r1.headD 0) ((L.r1.drop 1).headD 0) (L.r2.headD 0) ((L.r2.drop 1).headD 0)) m5 s3
  have hs4_sc210 : AllZero sc21 s4.basis := fun q hq => by
    simp only [sc21, List.mem_append] at hq
    rcases hq with ((((h | h) | h) | h) | h) | h
    · exact h5_sc0 q (by simp [sc5, h])
    · exact h5_sc0 q (by simp [sc5, h])
    · exact h5_sc0 q (by simp [sc5, h])
    · exact h5_r50 q h
    · exact h5_sc0 q (by simp [sc5, h])
    · exact h5_sc0 q (by simp [sc5, h])
  have hs4_M : ∀ q ∈ M, s4.basis q = s0.basis q := fun q hq =>
    (h5_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have := hLw w; simp only [sc5, List.count_append]; omega) hq)).trans (hs3_M q hq)
  have hy_s4 : regValue y0r s4.basis = W4_Toom4_Sem7a.y0rOf (regValue M s0.basis) ∧
      regValue y1 s4.basis = W4_Toom4_Sem7a.y1Of (regValue M s0.basis) ∧
      regValue y2 s4.basis = W4_Toom4_Sem7a.y2Of (regValue M s0.basis) ∧
      regValue y3 s4.basis = W4_Toom4_Sem7a.y3Of (regValue M s0.basis) :=
    ⟨(regValue_congr y0r _ _ (fun q hq => hs4_M q (l_count_mem_of_le (fun w => by have := hMcnt w; omega) hq))).trans hv0,
     (regValue_congr y1 _ _ (fun q hq => hs4_M q (l_count_mem_of_le (fun w => by have := hMcnt w; omega) hq))).trans hv1,
     (regValue_congr y2 _ _ (fun q hq => hs4_M q (l_count_mem_of_le (fun w => by have := hMcnt w; omega) hq))).trans hv2,
     (regValue_congr y3 _ _ (fun q hq => hs4_M q (l_count_mem_of_le (fun w => by have := hMcnt w; omega) hq))).trans hv3⟩
  have hnd21 : (y0r ++ y1 ++ y2 ++ y3 ++ L.r1 ++ L.r2 ++ sc21).Nodup := nodup_of_count_le_local hnd (fun w => by
    have _c0 := hMcnt w; have _c1 := hLw w; simp only [sc21, List.count_append] at _c0 _c1 ⊢; omega)
  have h5_pres_r1 : ∀ q ∈ L.r1, s4.basis q = s0.basis q := fun q hq =>
    (((h5_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have := hLw w; simp only [sc5, List.count_append]; omega) hq)).trans
      (h6_pres_r1 q hq)).trans (h43_pres_r1 q hq)).trans (h0_pres_L L.r1 (fun w => by omega) q hq)
  have h5_pres_r2 : ∀ q ∈ L.r2, s4.basis q = s0.basis q := fun q hq =>
    (((h5_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have := hLw w; simp only [sc5, List.count_append]; omega) hq)).trans
      (h6_pres_r2 q hq)).trans (h43_pres_r2 q hq)).trans (h0_pres_L L.r2 (fun w => by omega) q hq)
  obtain ⟨hp12, h12_r10, h12_r20, h12_sc0, h12_fr⟩ := ECDSAAdd.Entrant.OptSquare.clearR12Opt_spec y0r y1 y2 y3 L.r1 L.r2 sc21 hnd21 hy0r hy1 hy2 hy3 hr1 hr2
    (by simp only [sc21, List.length_append, hr0, hr3, hr4, hr5, hr6]; omega) s4 m12
    (by rw [regValue_congr L.r1 _ s0.basis h5_pres_r1, hy_s4.1, hy_s4.2.1, hy_s4.2.2.1, hy_s4.2.2.2]; exact hLv1)
    (by rw [regValue_congr L.r2 _ s0.basis h5_pres_r2, hy_s4.1, hy_s4.2.1, hy_s4.2.2.1, hy_s4.2.2.2]; exact hLv2)
    hs4_sc210
  refine ⟨by rw [hp12, hp5, hp6, hp43, hp0s], fun q hq => ?_, fun q hq => ?_⟩
  · have hqm : q ∈ L.r1 ++ L.r2 ++ sc21 :=
      l_count_mem_of_le (fun w => by have := hLw w; simp only [sc21, List.count_append]; omega) hq
    simp only [List.mem_append] at hqm
    rcases hqm with (h | h) | h
    · exact h12_r10 q h
    · exact h12_r20 q h
    · exact h12_sc0 q h
  · have hq_sub : ∀ sub : List Wire, (∀ w, sub.count w ≤ (W4_Toom4_Sem7a.leafRegsWires L ++ pFree).count w) → q ∉ sub :=
      fun sub hle hm => hq (l_count_mem_of_le hle hm)
    rw [h12_fr q (hq_sub (L.r1 ++ L.r2 ++ sc21) (fun w => by have := hLw w; simp only [sc21, List.count_append]; omega)),
        h5_fr q (hq_sub (L.r5 ++ sc5) (fun w => by have := hLw w; simp only [sc5, List.count_append]; omega)),
        h6_fr q (hq_sub (L.r6Hi ++ sc6) (fun w => by have := hLw w; simp only [sc6, List.count_append]; omega)),
        h43_fr q (hq_sub (L.r3 ++ L.r4 ++ sc34) (fun w => by have := hLw w; simp only [sc34, List.count_append]; omega)),
        h0_fr q (hq_sub L.r0Hi (fun w => by have := hLw w; simp only [List.count_append]; omega))]

end LeavesProofs

end ECDSAAdd.Entrant.OptSquareR34

end Consolidated_OptSquareR34Part2

-- ===== Consolidated OptSquareR34Part3 =====
section Consolidated_OptSquareR34Part3

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open private
  ECDSAAdd.Entrant.OptSquare.count_mem_of_le
  ECDSAAdd.Entrant.OptSquare.count_tail_le
  ECDSAAdd.Entrant.OptSquare.odd_abs_diff_sq_identity
from ECDSAAdd.Submission.Entrant.MainT4

namespace ECDSAAdd.Entrant.OptSquareR34

open ECDSAAdd ECDSAAdd.Secp256k1 ECDSAAdd.Arithmetic ECDSAAdd.Entrant
open W4_Toom4_Square W4_Toom4_Sem W4_Toom4_Arith7 W4_Toom4_Sem7a

/-! ## 2. Modified 21-Op Interpolation & Cascade Step 4 -/

/-- `InterpRegs` with `c4` of length `131` (holds `(-c4) mod 2^131`, with `c4[130] = (c4 > 0)`). -/
structure InterpKeptR34 where
  k01 : List BankEntry
  k02 : List BankEntry
  k03 : List BankEntry
  k04 : List BankEntry
  k05 : List BankEntry
  k06 : List BankEntry
  k07 : List BankEntry
  k08 : List BankEntry
  k09 : List BankEntry
  k10 : List BankEntry
  k11 : List BankEntry
  k12 : List BankEntry
  k13 : List BankEntry
  k14 : List BankEntry
  k15 : List BankEntry
  k16 : List BankEntry
  k17 : List BankEntry
  k18 : List BankEntry
  k19 : List BankEntry
  k20 : List BankEntry
  k21 : List BankEntry

/-- 21-op interpolation consuming negated `R3`/`R4`, emitting positive `c1Hi, c2, c3, c5Hi`
    and `(-c4) mod 2^131` in `r3` (131 bits). Saves `-6 T` at Op 02 and `-6 T` at Op 09 (fwd+rev)! -/
def toom4InterpFwdR34 (y3_0 : Wire) (L : LeafRegs) (pool : Pool) :
    Program × InterpRegs × InterpKeptR34 × Pool :=
  let r0Hi := L.r0Hi; let r6Hi := L.r6Hi
  -- 01: r2 = (r1 - r2) / 2 -> O1 = c1 + c3 + c5 (unchanged)
  let (r2, p1) := grow L.r2 2 pool
  let (q01, k01, p2) := rsubKBC L.r1 r2 p1
  let (r2, p3) := rshiftRelease r2 1 p2                       -- r2 : 131
  -- 02: r4 = 2 * ((val4 + s4*2^132) - val3) mod 2^133 -> +O2 (134b, positive!)
  let r4_0 := L.r4.headD 0
  let s4   := (L.r4.drop 1).headD 0
  let r4_2 := (L.r4.drop 2).headD 0
  let r4_133 := L.r4.drop 3 ++ [s4]                           -- 133 bits
  let r3_133 := L.r3.drop 3                                   -- 133 bits
  let p4 := release1 r4_2 p3                                  -- av = 85 (releases 0 wire r4_2!)
  let (q02, k02, p5) := subKBC r3_133 r4_133 none none p4     -- 133 bits (-3 T vs 136b rsubKBC!)
  let r4 := r4_0 :: r4_133                                    -- 134 bits (= +O2)
  -- 03: r1 = r1 - R0 (unchanged)
  let (w1, z1, z2, p7) := alloc3 p5
  let (q03b, k03, p8) := subKBC (w1 :: z1 :: z2 :: r0Hi) L.r1 none none p7
  let q03 := [.X w1] ++ q03b ++ [.X w1]
  let p9 := release [w1, z1, z2] p8
  -- 04: r1 = r1 - R6 (unchanged)
  let (z3, p10) := alloc1 p9
  let (q04, k04, p11) := subKBC (y3_0 :: z3 :: r6Hi) L.r1 none none p10
  let p12 := release1 z3 p11
  -- 05: r5 = r5 - 16 r1 (unchanged)
  let (q05, k05, p13) := subKBC L.r1 (L.r5.drop 4) none none p12
  -- 06: r1 = r1 - r2 -> c2 + c4 (unchanged)
  let (q06, k06, p14) := subKBC r2 L.r1 none none p13
  let (r1, p15) := shrinkTop L.r1 1 p14                       -- r1 : 131
  -- 07: r3 = r3 + 4 r1 (addKBC!)
  let (q07, k07, p16) := addKBC r1 (L.r3.drop 2) none none p15
  -- 08: r3 = r3 + 64 R6 (addKBC!)
  let (z4, p17) := alloc1 p16
  let (q08, k08, p18) := addKBC (y3_0 :: z4 :: r6Hi) (L.r3.drop 6) none none p17
  let p19 := release1 z4 p18
  -- 09: r3 = (r3 + (R0 - 1)) / 4 -> (-b9) mod 2^134 (addKBC on 133b, no alloc3, -3 T!)
  let (q09, k09, p22) := addKBC r0Hi (L.r3.drop 3) none none p19
  let (r3, p23) := rshiftRelease L.r3 2 p22                   -- r3 : 134 (= -b9)
  -- 10: r5 = r5 - 4 r3 -> +r10 (subKBC!)
  let (q10, k10, p24) := subKBC r3 (L.r5.drop 2) none none p23
  -- 11: r3 = (2 r3 + r4) / 2 -> (-3 c4) mod 2^134 (addKBC!)
  let (r3, p25) := lshiftAlloc r3 1 p24                       -- r3 : 135
  let (q11, k11, p26) := addKBC r4 r3 none none p25
  let (r3, p27) := rshiftRelease r3 1 p26                     -- r3 : 134
  let b132 := (r3.drop 132).headD 0
  let b133 := (r3.drop 133).headD 0
  let q11s : Program := [.CX b132 b133]
  let p28 := release1 b133 p27                                -- keep b132 (= c4 > 0)!
  let r3_132 := r3.take 132                                   -- r3_132 : 132
  -- 12: r3_132 = r3_132 / 3 -> (-c4) mod 2^132
  let (q12a, k12, p29) := exactDiv3KBC r3_132 p28
  let b130 := (r3_132.drop 130).headD 0
  let b131 := (r3_132.drop 131).headD 0
  let q12s : Program := [.CX b131 b132, .CX b130 b131]
  let p30 := release [b132, b131] p29
  let r3_131 := r3_132.take 131                               -- r3_131 : 131 (bit 130 = c4 > 0!)
  -- 13: r1 = r1 + r3_131 -> +c2 (addKBC!)
  let (q13, k13, p31) := addKBC r3_131 r1 none none p30
  let (r1, p32) := shrinkTop r1 1 p31                         -- r1 : 130
  -- 14..21: unchanged!
  let (z7, p33) := alloc1 p32
  let (q14, k14, p34) := subKBC (y3_0 :: z7 :: r6Hi) L.r5 none none p33
  let p35 := release1 z7 p34
  let (w1c, z8, z9, p36) := alloc3 p35
  let (q15b, k15, p37) := subKBC (w1c :: z8 :: z9 :: r0Hi) (L.r5.drop 6) none none p36
  let q15 := [.X w1c] ++ q15b ++ [.X w1c]
  let p38 := release [w1c, z8, z9] p37
  let (r5, p39) := rshiftRelease L.r5 2 p38                   -- r5 : 134
  let (r5, p40) := shrinkTop r5 1 p39                         -- r5 : 133
  let (q16, k16, p41) := exactDiv9KBC r5 p40
  let (r5, p42) := shrinkTop r5 4 p41                         -- r5 : 129
  let (q17, k17, p43) := subKBC r5 (r2.drop 1) none none p42
  let (r2, p44) := shrinkTop r2 1 p43                         -- r2 : 130
  let (q18, k18, p45) := subKBC r2 (r4.drop 2) none none p44
  let (r5, p46) := lshiftAlloc r5 1 p45                       -- r5 : 130
  let (r5, p47) := grow r5 4 p46                              -- r5 : 134
  let (q19, k19, p48) := rsubKBC r4 r5 p47
  let (r5, p49) := rshiftRelease r5 1 p48                     -- r5 : 133
  let (r5, p50) := shrinkTop r5 1 p49                         -- r5 : 132
  let (q20, k20, p51) := exactDiv15KBC r5 p50
  let (r5, p52) := shrinkTop r5 4 p51                         -- r5 : 128
  let (q21, k21, p53) := subKBC r5 (r4.drop 5) none none p52
  let (r4, p54) := shrinkTop r4 5 p53                         -- r4 : 129
  let (r4, p55) := rshiftRelease r4 1 p54                     -- r4 : 128
  let prg :=
    q01 ++ q02 ++ q03 ++ q04 ++ q05 ++ q06 ++ q07 ++ q08 ++ q09 ++ q10 ++
    q11 ++ q11s ++ q12a ++ q12s ++ q13 ++ q14 ++ q15 ++ q16 ++ q17 ++ q18 ++
    q19 ++ q20 ++ q21
  (prg, ⟨r0Hi, r4, r1, r2, r3_131, r5, r6Hi⟩,
   ⟨k01, k02, k03, k04, k05, k06, k07, k08, k09, k10, k11, k12, k13, k14, k15, k16, k17, k18, k19, k20, k21⟩, p55)

/-- Exact inverse of `toom4InterpFwdR34`. -/
def toom4InterpRevR34 (y3_0 : Wire) (I : InterpRegs) (K : InterpKeptR34) (pool : Pool) :
    Program × LeafRegs × Pool :=
  let r0Hi := I.r0Hi; let r6Hi := I.r6Hi
  let r4 := I.c1Hi; let r1 := I.c2; let r2 := I.c3; let r3_131 := I.c4; let r5 := I.c5Hi
  -- 21 rev .. 14 rev (unchanged!)
  let (r4, p1) := lshiftAlloc r4 1 pool                       -- r4 : 129
  let (r4, p2) := grow r4 5 p1                                -- r4 : 134
  let (q21, p3) := subKBCRev r5 (r4.drop 5) K.k21 none none p2
  let (r5, p4) := grow r5 4 p3                                -- r5 : 132
  let (q20, p5) := exactMul15KBC r5 K.k20 p4
  let (r5, p6) := grow r5 1 p5                                -- r5 : 133
  let (r5, p7) := lshiftAlloc r5 1 p6                         -- r5 : 134
  let (q19, p8) := rsubKBCRev r4 r5 K.k19 p7
  let (r5, p9) := shrinkTop r5 4 p8                           -- r5 : 130
  let (r5, p10) := rshiftRelease r5 1 p9                      -- r5 : 129
  let (q18, p11) := subKBCRev r2 (r4.drop 2) K.k18 none none p10
  let (r2, p12) := grow r2 1 p11                              -- r2 : 131
  let (q17, p13) := subKBCRev r5 (r2.drop 1) K.k17 none none p12
  let (r5, p14) := grow r5 4 p13                              -- r5 : 133
  let (q16, p15) := exactMul9KBC r5 K.k16 p14
  let (r5, p16) := grow r5 1 p15                              -- r5 : 134
  let (r5, p17) := lshiftAlloc r5 2 p16                       -- r5 : 136
  let (w1, z1, z2, p18) := alloc3 p17
  let (q15b, p19) := subKBCRev (w1 :: z1 :: z2 :: r0Hi) (r5.drop 6) K.k15 none none p18
  let q15 := [.X w1] ++ q15b ++ [.X w1]
  let p20 := release [w1, z1, z2] p19
  let (z3, p21) := alloc1 p20
  let (q14, p22) := subKBCRev (y3_0 :: z3 :: r6Hi) r5 K.k14 none none p21
  let p23 := release1 z3 p22
  -- 13 rev: r1 = r1 - r3_131 (addKBCRev!)
  let (r1, p24) := grow r1 1 p23                              -- r1 : 131
  let (q13, p25) := addKBCRev r3_131 r1 K.k13 none none p24
  -- 12 rev: grow r3_131 by 1 (b131) + alloc1 (b132), restore sign bits, exactMul3KBC
  let (b131, b132, p26) := alloc2 p25
  let b130 := (r3_131.drop 130).headD 0
  let r3_132 := r3_131 ++ [b131]
  let q12s : Program := [.CX b130 b131, .CX b131 b132]
  let (q12a, p27) := exactMul3KBC r3_132 K.k12 p26
  -- 11 rev: alloc1 (b133), restore b133, lshiftAlloc 1, addKBCRev, rshiftRelease 1
  let (b133, p28) := alloc1 p27
  let q11s : Program := [.CX b132 b133]
  let r3_134 := r3_132 ++ [b132, b133]
  let (r3_135, p29) := lshiftAlloc r3_134 1 p28
  let (q11, p30) := addKBCRev r4 r3_135 K.k11 none none p29
  let (r3_134b, p31) := rshiftRelease r3_135 1 p30
  -- 10 rev: subKBCRev
  let (q10, p32) := subKBCRev r3_134b (r5.drop 2) K.k10 none none p31
  -- 09 rev: lshiftAlloc 2, addKBCRev r0Hi (r3.drop 3) (133b, no alloc3!)
  let (r3_136, p33) := lshiftAlloc r3_134b 2 p32
  let (q09, p36) := addKBCRev r0Hi (r3_136.drop 3) K.k09 none none p33
  -- 08 rev: addKBCRev
  let (z6, p37) := alloc1 p36
  let (q08, p38) := addKBCRev (y3_0 :: z6 :: r6Hi) (r3_136.drop 6) K.k08 none none p37
  let p39 := release1 z6 p38
  -- 07 rev: addKBCRev
  let (q07, p40) := addKBCRev r1 (r3_136.drop 2) K.k07 none none p39
  -- 06..03 rev (unchanged)
  let (r1, p41) := grow r1 1 p40
  let (q06, p42) := subKBCRev r2 r1 K.k06 none none p41
  let (q05, p43) := subKBCRev r1 (r5.drop 4) K.k05 none none p42
  let (z7, p44) := alloc1 p43
  let (q04, p45) := subKBCRev (y3_0 :: z7 :: r6Hi) r1 K.k04 none none p44
  let p46 := release1 z7 p45
  let (w1c, z8, z9, p47) := alloc3 p46
  let (q03b, p48) := subKBCRev (w1c :: z8 :: z9 :: r0Hi) r1 K.k03 none none p47
  let q03 := [.X w1c] ++ q03b ++ [.X w1c]
  let p49 := release [w1c, z8, z9] p48
  -- 02 rev: subKBCRev on 133 bits, restore r4 = [r4_0, s4, r4_2] ++ r4_132!
  let r4_0 := r4.headD 0
  let r4_133 := r4.tail
  let (q02, p51) := subKBCRev (r3_136.drop 3) r4_133 K.k02 none none p49
  let (r4_2, p52) := alloc1 p51
  let s4 := (r4_133.drop 132).headD 0
  let r4_orig := r4_0 :: s4 :: r4_2 :: r4_133.take 132
  -- 01 rev (unchanged)
  let (r2, p53) := lshiftAlloc r2 1 p52
  let (q01, p54) := rsubKBCRev r1 r2 K.k01 p53
  let (r2, p55) := shrinkTop r2 2 p54
  let prg :=
    q21 ++ q20 ++ q19 ++ q18 ++ q17 ++ q16 ++ q15 ++ q14 ++ q13 ++ q12s ++ q12a ++
    q11s ++ q11 ++ q10 ++ q09 ++ q08 ++ q07 ++ q06 ++ q05 ++ q04 ++ q03 ++ q02 ++ q01
  (prg, ⟨r0Hi, r1, r2, r3_136, r4_orig, r5, r6Hi⟩, p55)

/-- `toom4CascadeFwd` with Step 4 flipped to `rsubKBC` on `131` bits (`c3_hi - (-c4) = +(c3_hi + c4)`!),
    shrinking `I.c4[130]` (now `0`) back to `130` bits so Steps 5–6 and Fold/qprogTq are 100% unchanged!
    Returns `(prg, c4_130, cSt, pool7)` where `c4_130` (130b) is disjoint from `pool7` (which holds `I.c4[130]`). -/
def toom4CascadeFwdR34 (y3_0 : Wire) (I : InterpRegs) (pool : Pool) :
    Program × List Wire × CascadeState × Pool :=
  let (k1, p0) := alloc1 pool
  let (cs62, p0a) := alloc 62 p0
  let p1 := addGidney (W4_Toom4_Square.slice I.r0Hi 62 125) (W4_Toom4_Square.slice I.c1Hi 0 63) cs62 none (some k1)
  let pool1 := release cs62 p0a
  let (p2, kc2, pool2) := addKBC (W4_Toom4_Square.slice I.c1Hi 63 128) I.c2 (some k1) none pool1
  let (p3, kc3, pool3) := addKBC (W4_Toom4_Square.slice I.c2 64 130) I.c3 none none pool2
  let (p4, kc4, pool4) := rsubKBC (W4_Toom4_Square.slice I.c3 64 130) I.c4 pool3
  let (c4_130, pool4a) := shrinkTop I.c4 1 pool4
  let (p5, kc5, pool5) := addKBC (W4_Toom4_Square.slice c4_130 65 130) I.c5Hi none none pool4a
  let (c6_0, c6_1, pool6) := alloc2 pool5
  let c6 := c6_0 :: c6_1 :: I.r6Hi
  let (p6, kc6, pool7) := addKBC (W4_Toom4_Square.slice I.c5Hi 63 128) c6 none none pool6
  (p1 ++ p2 ++ p3 ++ p4 ++ p5 ++ [.CX y3_0 c6_0] ++ p6,
   c4_130, ⟨k1, kc2, kc3, kc4, kc5, kc6, c6_0, c6_1, c6⟩, pool7)

/-- Inverse of `toom4CascadeFwdR34`: takes `c4_130` (130b, disjoint from `pool`), grows 1 wire from `pool3`
    for `c4_131` before `rsubKBCRev`, and returns `(prg, c4_131, pool7)` disjoint from `pool7`! -/
def toom4CascadeRevR34 (y3_0 : Wire) (I : InterpRegs) (c4_130 : List Wire) (C : CascadeState) (pool : Pool) :
    Program × List Wire × Pool :=
  let (p6, pool1) := addKBCRev (W4_Toom4_Square.slice I.c5Hi 63 128) C.c6 C.kc6 none none pool
  let pool2 := release [C.c6_0, C.c6_1] pool1
  let (p5, pool3) := addKBCRev (W4_Toom4_Square.slice c4_130 65 130) I.c5Hi C.kc5 none none pool2
  let (c4_131, pool3a) := grow c4_130 1 pool3
  let (p4, pool4) := rsubKBCRev (W4_Toom4_Square.slice I.c3 64 130) c4_131 C.kc4 pool3a
  let (p3, pool5) := addKBCRev (W4_Toom4_Square.slice I.c2 64 130) I.c3 C.kc3 none none pool4
  let (p2, pool6) := addKBCRev (W4_Toom4_Square.slice I.c1Hi 63 128) I.c2 C.kc2 (some C.k1) none pool5
  let (cs62, pool6a) := alloc 62 pool6
  let p1 := subGidneyCout0T (W4_Toom4_Square.slice I.r0Hi 62 125) (W4_Toom4_Square.slice I.c1Hi 0 63) cs62 none C.k1
  let pool7 := release1 C.k1 (release cs62 pool6a)
  (p6 ++ [.CX y3_0 C.c6_0] ++ p5 ++ p4 ++ p3 ++ p2 ++ p1, c4_131, pool7)

/-! ## 2b. Interpolation R34 Interfaces, Arithmetic, Static & Semantic Proofs -/

def interpKeptWiresR34 (K : InterpKeptR34) : List Wire :=
  keptWires K.k01 ++ keptWires K.k02 ++ keptWires K.k03 ++ keptWires K.k04 ++
  keptWires K.k05 ++ keptWires K.k06 ++ keptWires K.k07 ++ keptWires K.k08 ++
  keptWires K.k09 ++ keptWires K.k10 ++ keptWires K.k11 ++ keptWires K.k12 ++
  keptWires K.k13 ++ keptWires K.k14 ++ keptWires K.k15 ++ keptWires K.k16 ++
  keptWires K.k17 ++ keptWires K.k18 ++ keptWires K.k19 ++ keptWires K.k20 ++
  keptWires K.k21

def InterpRegsLenR34 (I : InterpRegs) : Prop :=
  I.r0Hi.length = 125 ∧ I.c1Hi.length = 128 ∧ I.c2.length = 130 ∧
  I.c3.length = 130 ∧ I.c4.length = 131 ∧ I.c5Hi.length = 128 ∧ I.r6Hi.length = 126

def InterpValuesR34 (y0r y1 y2 y3 : Nat) (I : InterpRegs) (b : BasisState) : Prop :=
  regValue I.r0Hi b = (y0r * y0r + y0r) / 2 ∧
  regValue I.c1Hi b = iv_c1 y0r y1 / 2 ∧
  regValue I.c2 b = iv_c2 y0r y1 y2 ∧
  regValue I.c3 b = iv_c3 y0r y1 y2 y3 ∧
  regValue I.c4 b = (2 ^ 131 - iv_c4 y1 y2 y3) % 2 ^ 131 ∧
  b ((I.c4.drop 130).headD 0) = decide (0 < iv_c4 y1 y2 y3) ∧
  regValue I.c5Hi b = iv_c5 y2 y3 / 2 ∧
  regValue I.r6Hi b = (y3 * y3) / 4

structure InterpAvR34 where
  a01 : Nat
  a02 : Nat
  a03 : Nat
  a04 : Nat
  a05 : Nat
  a06 : Nat
  a07 : Nat
  a08 : Nat
  a09 : Nat
  a10 : Nat
  a11 : Nat
  a12 : Nat
  a13 : Nat
  a14 : Nat
  a15 : Nat
  a16 : Nat
  a17 : Nat
  a18 : Nat
  a19 : Nat
  a20 : Nat
  a21 : Nat

structure InterpAvRelR34 (K : InterpKeptR34) (avEnd : Nat) (av : InterpAvR34) : Prop where
  hEnd : avEnd = av.a21 + 6
  h21  : av.a21 + K.k21.length = av.a20 + 4
  h20  : av.a20 + K.k20.length = av.a19 + 2
  h19  : av.a19 + K.k19.length + 5 = av.a18
  h18  : av.a18 + K.k18.length = av.a17 + 1
  h17  : av.a17 + K.k17.length = av.a16 + 4
  h16  : av.a16 + K.k16.length = av.a15 + 6
  h15  : av.a15 + K.k15.length + 2 = av.a14
  h14  : av.a14 + K.k14.length = av.a13
  h13  : av.a13 + K.k13.length = av.a12 + 2
  h12  : av.a12 + K.k12.length = av.a11 + 2
  h11  : av.a11 + K.k11.length + 1 = av.a10
  h10  : av.a10 + K.k10.length = av.a09 + 2
  h09  : av.a09 + K.k09.length = av.a08 + 1
  h08  : av.a08 + K.k08.length + 1 = av.a07
  h07  : av.a07 + K.k07.length = av.a06 + 1
  h06  : av.a06 + K.k06.length = av.a05
  h05  : av.a05 + K.k05.length = av.a04 + 1
  h04  : av.a04 + K.k04.length = av.a03 + 2
  h03  : av.a03 + K.k03.length + 3 = av.a02
  h02  : av.a02 + K.k02.length = av.a01 + 2
  h01_pos : 1 ≤ av.a01
  h19_pos : 1 ≤ av.a19

structure InterpKeptLayoutsR34 (K : InterpKeptR34) (av : InterpAvR34) : Prop where
  l01 : KbcLayout 0 132 (av.a01 - 1) K.k01
  l02 : KbcLayout 0 133 av.a02 K.k02
  l03 : KbcLayout 0 132 av.a03 K.k03
  l04 : KbcLayout 0 132 av.a04 K.k04
  l05 : KbcLayout 0 132 av.a05 K.k05
  l06 : KbcLayout 0 132 av.a06 K.k06
  l07 : KbcLayout 0 134 av.a07 K.k07
  l08 : KbcLayout 0 130 av.a08 K.k08
  l09 : KbcLayout 0 133 av.a09 K.k09
  l10 : KbcLayout 0 134 av.a10 K.k10
  l11 : KbcLayout 0 135 av.a11 K.k11
  l12 : KbcLayout 1 132 av.a12 K.k12
  l13 : KbcLayout 0 131 av.a13 K.k13
  l14 : KbcLayout 0 136 av.a14 K.k14
  l15 : KbcLayout 0 130 av.a15 K.k15
  l16 : KbcLayout 3 133 av.a16 K.k16
  l17 : KbcLayout 0 130 av.a17 K.k17
  l18 : KbcLayout 0 132 av.a18 K.k18
  l19 : KbcLayout 0 134 (av.a19 - 1) K.k19
  l20 : KbcLayout 0 132 av.a20 K.k20
  l21 : KbcLayout 0 129 av.a21 K.k21

/-- Operand values for the negated-`R3`/`R4` interpolation ops. -/
def ivR34_nr3 (y0r y1 y2 y3 : Nat) : Nat := (2 ^ 133 - iv_r3 y0r y1 y2 y3 / 8) % 2 ^ 133
def ivR34_nr4 (y0r y1 y2 y3 : Nat) : Nat := (2 ^ 133 - iv_r4 y0r y1 y2 y3 / 8) % 2 ^ 133
def ivR34_nb7 (y0r y1 y2 y3 : Nat) : Nat := (2 ^ 134 - W4_Toom4_L2.ivL2_b7 y0r y1 y2 y3 / 4) % 2 ^ 134
def ivR34_nb8 (y0r y1 y2 y3 : Nat) : Nat := (2 ^ 134 - W4_Toom4_L2.ivL2_b8 y0r y1 y2 y3 / 4) % 2 ^ 134
def ivR34_nb9 (y0r y1 y2 y3 : Nat) : Nat := (2 ^ 134 - W4_Toom4_L2.ivL2_b9 y0r y1 y2 y3) % 2 ^ 134
def ivR34_n3c4 (y1 y2 y3 : Nat) : Nat := (2 ^ 134 - 3 * iv_c4 y1 y2 y3) % 2 ^ 134
def ivR34_nc4_132 (y1 y2 y3 : Nat) : Nat := (2 ^ 132 - iv_c4 y1 y2 y3) % 2 ^ 132
def ivR34_nc4_131 (y1 y2 y3 : Nat) : Nat := (2 ^ 131 - iv_c4 y1 y2 y3) % 2 ^ 131

structure InterpKeptBitsR34 (y0r y1 y2 y3 : Nat) (K : InterpKeptR34) (b : BasisState) : Prop where
  b01 : RsubKbcKept (iv_r1 y0r y1 y2 y3) (iv_r2 y0r y1 y2 y3) K.k01 b
  b02 : SubKbcKept (ivR34_nr3 y0r y1 y2 y3) (ivR34_nr4 y0r y1 y2 y3) false K.k02 b
  b03 : SubKbcKept (iv_c0 y0r) (iv_r1 y0r y1 y2 y3) false K.k03 b
  b04 : SubKbcKept (iv_c6 y3) (W4_Toom4_L2.ivL2_a3 y0r y1 y2 y3) false K.k04 b
  b05 : SubKbcKept (W4_Toom4_L2.ivL2_a4 y0r y1 y2 y3) (iv_r5 y0r y1 y2 y3 / 2 ^ 4) false K.k05 b
  b06 : SubKbcKept (iv_S1 y0r y1 y2 y3) (W4_Toom4_L2.ivL2_a4 y0r y1 y2 y3) false K.k06 b
  b07 : AddKbcKept (W4_Toom4_L2.ivL2_e1 y0r y1 y2 y3) (2 * ivR34_nr3 y0r y1 y2 y3) false K.k07 b
  b08 : AddKbcKept (iv_c6 y3) (ivR34_nb7 y0r y1 y2 y3 / 2 ^ 4) false K.k08 b
  b09 : AddKbcKept ((y0r * y0r + y0r) / 2) (ivR34_nb8 y0r y1 y2 y3 / 2) false K.k09 b
  b10 : SubKbcKept (ivR34_nb9 y0r y1 y2 y3) (W4_Toom4_L2.ivL2_r5s y0r y1 y2 y3 / 2 ^ 2) false K.k10 b
  b11 : AddKbcKept (iv_S2 y0r y1 y2 y3) ((2 * ivR34_nb9 y0r y1 y2 y3) % 2 ^ 135) false K.k11 b
  b12 : Div2kp1Kept 1 (ivR34_nc4_132 y1 y2 y3) K.k12 b
  b13 : AddKbcKept (ivR34_nc4_131 y1 y2 y3) (W4_Toom4_L2.ivL2_e1 y0r y1 y2 y3) false K.k13 b
  b14 : SubKbcKept (iv_c6 y3) (W4_Toom4_L2.ivL2_r10 y0r y1 y2 y3) false K.k14 b
  b15 : SubKbcKept (iv_c0 y0r) (W4_Toom4_L2.ivL2_r14 y0r y1 y2 y3 / 2 ^ 6) false K.k15 b
  b16 : Div2kp1Kept 3 (W4_Toom4_L2.ivL2_s y0r y1 y2 y3 / 2) K.k16 b
  b17 : SubKbcKept (W4_Toom4_L2.ivL2_s y0r y1 y2 y3 / 2) (iv_S1 y0r y1 y2 y3 / 2 ^ 1) false K.k17 b
  b18 : SubKbcKept (iv_c3 y0r y1 y2 y3) (iv_S2 y0r y1 y2 y3 / 2 ^ 2) false K.k18 b
  b19 : RsubKbcKept (W4_Toom4_L2.ivL2_r4f y0r y1 y2 y3) (W4_Toom4_L2.ivL2_s y0r y1 y2 y3) K.k19 b
  b20 : Div2km1Kept 4 (iv_c5 y2 y3 / 2) K.k20 b
  b21 : SubKbcKept (iv_c5 y2 y3 / 2) (W4_Toom4_L2.ivL2_r4f y0r y1 y2 y3 / 2 ^ 5) false K.k21 b

theorem InterpKeptBitsR34.congr {y0r y1 y2 y3 : Nat} {K : InterpKeptR34} {b1 b2 : BasisState}
    (h : ∀ w ∈ interpKeptWiresR34 K, b2 w = b1 w) (hk : InterpKeptBitsR34 y0r y1 y2 y3 K b1) :
    InterpKeptBitsR34 y0r y1 y2 y3 K b2 := by
  have sub : ∀ {ks : List BankEntry}, (∀ w ∈ keptWires ks, w ∈ interpKeptWiresR34 K) →
      ∀ w ∈ keptWires ks, b2 w = b1 w := fun hs w hw => h w (hs w hw)
  have subS : ∀ {ks : List BankEntry}, (∀ w ∈ keptWires ks, w ∈ interpKeptWiresR34 K) →
      ∀ w ∈ keptWires ks, b1 w = b2 w := fun hs w hw => (h w (hs w hw)).symm
  exact ⟨
    hk.b01.congr (sub fun w hw => by simp [interpKeptWiresR34, hw]),
    hk.b02.congr (sub fun w hw => by simp [interpKeptWiresR34, hw]),
    hk.b03.congr (sub fun w hw => by simp [interpKeptWiresR34, hw]),
    hk.b04.congr (sub fun w hw => by simp [interpKeptWiresR34, hw]),
    hk.b05.congr (sub fun w hw => by simp [interpKeptWiresR34, hw]),
    hk.b06.congr (sub fun w hw => by simp [interpKeptWiresR34, hw]),
    hk.b07.congr (sub fun w hw => by simp [interpKeptWiresR34, hw]),
    hk.b08.congr (sub fun w hw => by simp [interpKeptWiresR34, hw]),
    hk.b09.congr (sub fun w hw => by simp [interpKeptWiresR34, hw]),
    hk.b10.congr (sub fun w hw => by simp [interpKeptWiresR34, hw]),
    hk.b11.congr (sub fun w hw => by simp [interpKeptWiresR34, hw]),
    hk.b12.congr (subS fun w hw => by simp [interpKeptWiresR34, hw]),
    hk.b13.congr (sub fun w hw => by simp [interpKeptWiresR34, hw]),
    hk.b14.congr (sub fun w hw => by simp [interpKeptWiresR34, hw]),
    hk.b15.congr (sub fun w hw => by simp [interpKeptWiresR34, hw]),
    hk.b16.congr (subS fun w hw => by simp [interpKeptWiresR34, hw]),
    hk.b17.congr (sub fun w hw => by simp [interpKeptWiresR34, hw]),
    hk.b18.congr (sub fun w hw => by simp [interpKeptWiresR34, hw]),
    hk.b19.congr (sub fun w hw => by simp [interpKeptWiresR34, hw]),
    hk.b20.congr (subS fun w hw => by simp [interpKeptWiresR34, hw]),
    hk.b21.congr (sub fun w hw => by simp [interpKeptWiresR34, hw])⟩

theorem r34_arith_facts (y0r y1 y2 y3 : Nat)
    (hy0r : y0r < 2 ^ 63) (hy1 : y1 < 2 ^ 64) (hy2 : y2 < 2 ^ 64) (hy3 : y3 < 2 ^ 64) :
    ((ivR34_nr4 y0r y1 y2 y3 + 2 ^ 133 - ivR34_nr3 y0r y1 y2 y3) % 2 ^ 133 = iv_S2 y0r y1 y2 y3 / 2 ∧
     2 * (iv_S2 y0r y1 y2 y3 / 2) = iv_S2 y0r y1 y2 y3 ∧
     iv_S2 y0r y1 y2 y3 < 2 ^ 134) ∧
    (ivR34_nr3 y0r y1 y2 y3 < 2 ^ 133) ∧
    ((2 * ivR34_nr3 y0r y1 y2 y3 + W4_Toom4_L2.ivL2_e1 y0r y1 y2 y3) % 2 ^ 134 = ivR34_nb7 y0r y1 y2 y3) ∧
    (ivR34_nb7 y0r y1 y2 y3 % 2 ^ 4 +
      2 ^ 4 * ((ivR34_nb7 y0r y1 y2 y3 / 2 ^ 4 + iv_c6 y3) % 2 ^ 130) = ivR34_nb8 y0r y1 y2 y3) ∧
    (ivR34_nb8 y0r y1 y2 y3 % 2 +
      2 * ((ivR34_nb8 y0r y1 y2 y3 / 2 + (y0r * y0r + y0r) / 2) % 2 ^ 133) = ivR34_nb9 y0r y1 y2 y3 ∧
     ivR34_nb9 y0r y1 y2 y3 < 2 ^ 134) ∧
    (W4_Toom4_L2.ivL2_r5s y0r y1 y2 y3 % 2 ^ 2 +
      2 ^ 2 * ((W4_Toom4_L2.ivL2_r5s y0r y1 y2 y3 / 2 ^ 2 + 2 ^ 134 - ivR34_nb9 y0r y1 y2 y3) % 2 ^ 134) =
      W4_Toom4_L2.ivL2_r10 y0r y1 y2 y3) ∧
    ((iv_S2 y0r y1 y2 y3 + (2 * ivR34_nb9 y0r y1 y2 y3) % 2 ^ 135) % 2 ^ 135 = 2 * ivR34_n3c4 y1 y2 y3 % 2 ^ 135 ∧
     ((2 * ivR34_nb9 y0r y1 y2 y3) % 2 ^ 135 + iv_S2 y0r y1 y2 y3) % 2 ^ 135 / 2 = ivR34_n3c4 y1 y2 y3) ∧
    (ivR34_n3c4 y1 y2 y3 % 2 ^ 132 = (2 ^ 132 - 3 * iv_c4 y1 y2 y3) % 2 ^ 132 ∧
     ivR34_nc4_132 y1 y2 y3 < 2 ^ 132 ∧
     ∀ q, q < 2 ^ 132 → (3 * q) % 2 ^ 132 = ivR34_n3c4 y1 y2 y3 % 2 ^ 132 → q = ivR34_nc4_132 y1 y2 y3) ∧
    ((ivR34_nc4_131 y1 y2 y3 + W4_Toom4_L2.ivL2_e1 y0r y1 y2 y3) % 2 ^ 131 = iv_c2 y0r y1 y2) := by
  have F := W4_Toom4_L2.interpL2_arith y0r y1 y2 y3 hy0r hy1 hy2 hy3
  have hy0 : iv_y0 y0r < 2 ^ 64 := by unfold iv_y0; omega
  obtain ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6⟩ := coeff_bounds (iv_y0 y0r) y1 y2 y3 hy0 hy1 hy2 hy3
  have hr3_mod8 : iv_r3 y0r y1 y2 y3 % 8 = 1 := by
    have hlin : iv_y0 y0r + 2 * y1 + 4 * y2 + 8 * y3 = 2 * (y0r + y1 + 2 * y2 + 4 * y3) + 1 := by
      unfold iv_y0; omega
    unfold iv_r3; rw [hlin]
    set m := y0r + y1 + 2 * y2 + 4 * y3
    have hex : ∃ q, m * m + m = 2 * q := by
      rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ⟨2 * k * k + k, by rw [hk]; ring⟩
      · exact ⟨2 * k * k + 3 * k + 1, by rw [hk]; ring⟩
    obtain ⟨q, hq⟩ := hex
    have hsq : (2 * m + 1) ^ 2 = 1 + 8 * q := by
      calc (2 * m + 1) ^ 2 = 1 + 4 * (m * m + m) := by ring
        _ = 1 + 4 * (2 * q) := by rw [hq]
        _ = 1 + 8 * q := by ring
    rw [← pow_two, hsq]; omega
  have hr4_mod8 : iv_r4 y0r y1 y2 y3 % 8 = 1 := by
    have hid := ECDSAAdd.Entrant.OptSquare.odd_abs_diff_sq_identity (y0r + 2 * y2) (y1 + 4 * y3)
    have ha : 2 * (y0r + 2 * y2) + 1 = iv_y0 y0r + 4 * y2 := by unfold iv_y0; omega
    rw [ha] at hid
    set g := if y0r + 2 * y2 < y1 + 4 * y3 then y1 + 4 * y3 - (y0r + 2 * y2) - 1 else y0r + 2 * y2 - (y1 + 4 * y3)
    have hex : ∃ q, g * g + g = 2 * q := by
      rcases Nat.even_or_odd g with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ⟨2 * k * k + k, by rw [hk]; ring⟩
      · exact ⟨2 * k * k + 3 * k + 1, by rw [hk]; ring⟩
    obtain ⟨q, hq⟩ := hex
    have hr4_eq : iv_r4 y0r y1 y2 y3 = (2 * g + 1) ^ 2 := by
      unfold iv_r4
      have harg : (iv_y0 y0r + 4 * y2 : Int) - 2 * (y1 + 4 * y3 : Int) =
          ((iv_y0 y0r + 4 * y2 : Nat) : Int) - ((2 * (y1 + 4 * y3) : Nat) : Int) := by push_cast; ring
      zify at hid ⊢
      rw [← pow_two, harg]
      rw [show |((iv_y0 y0r + 4 * y2 : Nat) : Int) - ((2 * (y1 + 4 * y3) : Nat) : Int)| =
          ((((iv_y0 y0r + 4 * y2 : Nat) : Int) - ((2 * (y1 + 4 * y3) : Nat) : Int)).natAbs : Int) from
        (Int.natCast_natAbs _).symm]
      simpa [pow_two, g] using hid.symm
    have hsq : (2 * g + 1) ^ 2 = 1 + 8 * q := by
      calc (2 * g + 1) ^ 2 = 1 + 4 * (g * g + g) := by ring
        _ = 1 + 4 * (2 * q) := by rw [hq]
        _ = 1 + 8 * q := by ring
    rw [hr4_eq, hsq]; omega
  have hr3_lt : iv_r3 y0r y1 y2 y3 < 2 ^ 136 := by
    have hs : iv_y0 y0r + 2 * y1 + 4 * y2 + 8 * y3 < 2 ^ 68 := by omega
    unfold iv_r3
    calc (iv_y0 y0r + 2 * y1 + 4 * y2 + 8 * y3) * (iv_y0 y0r + 2 * y1 + 4 * y2 + 8 * y3)
        < 2 ^ 68 * 2 ^ 68 := Nat.mul_lt_mul_of_lt_of_lt hs hs
      _ = 2 ^ 136 := by norm_num
  have hr4_lt : iv_r4 y0r y1 y2 y3 < 2 ^ 136 := by
    have h1 : (iv_y0 y0r : Int) + 4 * y2 < 5 * 2 ^ 64 := by omega
    have h2 : 2 * (y1 : Int) + 8 * y3 < 10 * 2 ^ 64 := by omega
    have hpos1 : (0 : Int) ≤ (iv_y0 y0r : Int) + 4 * y2 := by positivity
    have hpos2 : (0 : Int) ≤ 2 * (y1 : Int) + 8 * y3 := by positivity
    unfold iv_r4; zify
    set d : Int := (iv_y0 y0r : Int) - 2 * y1 + 4 * y2 - 8 * y3
    have hd_abs : |d| < 2 ^ 68 := by
      rw [abs_lt]; constructor <;> omega
    calc |((iv_y0 y0r : Int) + 4 * y2 - 2 * (y1 + 4 * y3))| *
          |((iv_y0 y0r : Int) + 4 * y2 - 2 * (y1 + 4 * y3))|
        = |d| ^ 2 := by rw [pow_two]; congr 1 <;> congr 1 <;> dsimp only [d] <;> ring
      _ < (2 ^ 68 : Int) ^ 2 := by nlinarith [abs_nonneg d]
      _ = (2 ^ 136 : Int) := by norm_num
  have hS2_ev : 2 * (iv_S2 y0r y1 y2 y3 / 2) = iv_S2 y0r y1 y2 y3 := by
    have hf := F.f02; omega
  have hS2_lt : iv_S2 y0r y1 y2 y3 < 2 ^ 134 := by
    have hf := F.f02; omega
  have h02 : (ivR34_nr4 y0r y1 y2 y3 + 2 ^ 133 - ivR34_nr3 y0r y1 y2 y3) % 2 ^ 133 = iv_S2 y0r y1 y2 y3 / 2 := by
    unfold ivR34_nr4 ivR34_nr3; have hf := F.f02; omega
  have hnr3_lt : ivR34_nr3 y0r y1 y2 y3 < 2 ^ 133 := by unfold ivR34_nr3; omega
  have h07 : (2 * ivR34_nr3 y0r y1 y2 y3 + W4_Toom4_L2.ivL2_e1 y0r y1 y2 y3) % 2 ^ 134 = ivR34_nb7 y0r y1 y2 y3 := by
    unfold ivR34_nr3 ivR34_nb7; have hf := F.f07; have hl := F.l06; omega
  have h08 : ivR34_nb7 y0r y1 y2 y3 % 2 ^ 4 +
      2 ^ 4 * ((ivR34_nb7 y0r y1 y2 y3 / 2 ^ 4 + iv_c6 y3) % 2 ^ 130) = ivR34_nb8 y0r y1 y2 y3 := by
    have hb7_m4 : W4_Toom4_L2.ivL2_b7 y0r y1 y2 y3 % 4 = 1 := by
      have hf7 := F.f07; omega
    set b7 := W4_Toom4_L2.ivL2_b7 y0r y1 y2 y3
    set c6 := iv_c6 y3
    set b8 := W4_Toom4_L2.ivL2_b8 y0r y1 y2 y3
    have hf8 := F.f08
    change b7 % 64 + 64 * ((b7 / 64 + 2 ^ 130 - c6) % 2 ^ 130) = b8 at hf8
    have hb7_eq : b7 = 1 + 4 * (b7 / 4) := by omega
    set q := b7 / 4
    have hq_div : b7 / 64 = q / 16 := by omega
    have hq_mod : b7 % 64 = 1 + 4 * (q % 16) := by omega
    rw [hq_div, hq_mod] at hf8
    have hb8q : b8 / 4 = q % 16 + 16 * ((q / 16 + 2 ^ 130 - c6) % 2 ^ 130) := by omega
    unfold ivR34_nb7 ivR34_nb8
    change (2 ^ 134 - q) % 2 ^ 134 % 16 + 16 * (((2 ^ 134 - q) % 2 ^ 134 / 16 + c6) % 2 ^ 130) =
      (2 ^ 134 - b8 / 4) % 2 ^ 134
    rw [hb8q]
    set x := (2 ^ 134 - q) % 2 ^ 134
    have hsplit : x % 16 + 16 * ((x / 16 + c6) % 2 ^ 130) = (x + 16 * c6) % 2 ^ 134 := by omega
    rw [hsplit]
    have hmod_add : (x + 16 * c6) % 2 ^ 134 = (2 ^ 134 - q + 16 * c6) % 2 ^ 134 := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [hmod_add]
    set M := (2 ^ 134 : Nat)
    set M130 := (2 ^ 130 : Nat)
    have hM : M = 16 * M130 := by norm_num [M, M130]
    have hsum_zero : ((M - q + 16 * c6) + (q % 16 + 16 * ((q / 16 + M130 - c6) % M130))) % M = 0 := by
      have hq_lt : q < M := by
        have hlt := F.f07
        have h1 : W4_Toom4_L2.ivL2_b7 y0r y1 y2 y3 < 2 ^ 136 := by
          have := Nat.mod_lt (iv_r3 y0r y1 y2 y3 / 2 ^ 2 + 2 ^ 134 - W4_Toom4_L2.ivL2_e1 y0r y1 y2 y3) (by norm_num : 0 < 2 ^ 134)
          omega
        change W4_Toom4_L2.ivL2_b7 y0r y1 y2 y3 / 4 < 2 ^ 134; omega
      have h16c6 : 16 * c6 < M := by have hc6_lt : c6 < 2 ^ 128 := hc6; omega
      have hinner : (q % 16 + 16 * ((q / 16 + M130 - c6) % M130)) % M = (q + M - 16 * c6) % M := by
        have hstep : 16 * ((q / 16 + M130 - c6) % M130) = (16 * (q / 16 + M130 - c6)) % (16 * M130) :=
          (Nat.mul_mod_mul_left 16 _ M130).symm
        rw [hM, hstep, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have hmul : q % 16 + 16 * (q / 16 + M130 - c6) = q + 16 * M130 - 16 * c6 := by omega
        rw [hmul]
      rw [Nat.add_mod, hinner, ← Nat.add_mod]
      have htot : (M - q + 16 * c6) + (q + M - 16 * c6) = 2 * M := by omega
      rw [htot, Nat.mul_mod_left]
    have hq_lt : q < M := by
      have hlt := F.f07
      have h1 : W4_Toom4_L2.ivL2_b7 y0r y1 y2 y3 < 2 ^ 136 := by
        have := Nat.mod_lt (iv_r3 y0r y1 y2 y3 / 2 ^ 2 + 2 ^ 134 - W4_Toom4_L2.ivL2_e1 y0r y1 y2 y3) (by norm_num : 0 < 2 ^ 134)
        omega
      change W4_Toom4_L2.ivL2_b7 y0r y1 y2 y3 / 4 < 2 ^ 134; omega
    have hrhs_lt : q % 16 + 16 * ((q / 16 + M130 - c6) % M130) < M := by
      have := Nat.mod_lt (q / 16 + M130 - c6) (by norm_num : 0 < M130)
      rw [hM]; omega
    set A := (M - q + 16 * c6) % M
    set B := q % 16 + 16 * ((q / 16 + M130 - c6) % M130)
    have hAB : (A + B) % M = 0 := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact hsum_zero
    have hA_lt : A < M := Nat.mod_lt _ (by norm_num [M])
    rcases Nat.eq_zero_or_pos B with hB0 | hBpos
    · rw [hB0] at hAB ⊢; simpa [Nat.mod_eq_of_lt hA_lt] using hAB
    · have hdiv : A + B = M * ((A + B) / M) := by have := Nat.div_add_mod (A + B) M; omega
      have hq1 : (A + B) / M = 1 := by
        have hpos : 0 < (A + B) / M := by
          by_contra h0
          have hz : (A + B) / M = 0 := Nat.eq_zero_of_not_pos h0
          rw [hz, Nat.mul_zero] at hdiv; omega
        have hlt2 : (A + B) / M < 2 := Nat.div_lt_of_lt_mul (by omega)
        omega
      rw [hq1, Nat.mul_one] at hdiv
      rw [Nat.mod_eq_of_lt (by omega : M - B < M)]; omega
  have h09 : ivR34_nb8 y0r y1 y2 y3 % 2 +
      2 * ((ivR34_nb8 y0r y1 y2 y3 / 2 + (y0r * y0r + y0r) / 2) % 2 ^ 133) = ivR34_nb9 y0r y1 y2 y3 := by
    have hb7_m4 : W4_Toom4_L2.ivL2_b7 y0r y1 y2 y3 % 4 = 1 := by
      have hf7 := F.f07; omega
    have hb8_m4 : W4_Toom4_L2.ivL2_b8 y0r y1 y2 y3 % 4 = 1 := by
      have hf8 := F.f08; omega
    have hc0_eq : iv_c0 y0r = 1 + 8 * ((y0r * y0r + y0r) / 2) := F.c0e.symm
    have hstep : (2 ^ 134 - W4_Toom4_L2.ivL2_b8 y0r y1 y2 y3 / 4 + 2 * ((y0r * y0r + y0r) / 2)) % 2 ^ 134 =
        (2 ^ 134 - W4_Toom4_L2.ivL2_b9 y0r y1 y2 y3) % 2 ^ 134 := by
      have hf9 := F.f09
      rw [hc0_eq] at hf9
      set b8q := W4_Toom4_L2.ivL2_b8 y0r y1 y2 y3 / 4
      set k := (y0r * y0r + y0r) / 2
      set b9 := W4_Toom4_L2.ivL2_b9 y0r y1 y2 y3
      have hb8_eq : W4_Toom4_L2.ivL2_b8 y0r y1 y2 y3 = 1 + 4 * b8q := by omega
      rw [hb8_eq] at hf9
      have hsub : (1 + 4 * b8q + 2 ^ 136 - (1 + 8 * k)) % 2 ^ 136 = 4 * ((b8q + 2 ^ 134 - 2 * k) % 2 ^ 134) := by
        have h1 : 1 + 4 * b8q + 2 ^ 136 - (1 + 8 * k) = 4 * (b8q + 2 ^ 134 - 2 * k) := by omega
        rw [h1]
        have h2 : (2 ^ 136 : Nat) = 4 * 2 ^ 134 := by norm_num
        rw [h2, Nat.mul_mod_mul_left]
      rw [hsub] at hf9
      have hb9_eq : (b8q + 2 ^ 134 - 2 * k) % 2 ^ 134 = b9 := by omega
      have hb8q_lt : b8q < 2 ^ 134 := by
        have hlt := F.f08
        have h1 : W4_Toom4_L2.ivL2_b8 y0r y1 y2 y3 < 2 ^ 136 := by
          have := Nat.mod_lt (W4_Toom4_L2.ivL2_b7 y0r y1 y2 y3 / 2 ^ 6 + 2 ^ 130 - iv_c6 y3) (by norm_num : 0 < 2 ^ 130)
          omega
        change W4_Toom4_L2.ivL2_b8 y0r y1 y2 y3 / 4 < 2 ^ 134; omega
      have h2k_lt : 2 * k < 2 ^ 134 := by
        have hc0_lt : iv_c0 y0r < 2 ^ 128 := hc0; omega
      have hb9_lt : b9 < 2 ^ 134 := by
        rw [← hb9_eq]; exact Nat.mod_lt _ (by norm_num)
      set M := (2 ^ 134 : Nat)
      have hsum : ((M - b8q + 2 * k) + b9) % M = 0 := by
        rw [Nat.add_mod, ← hb9_eq, Nat.mod_mod, ← Nat.add_mod]
        have htot : (M - b8q + 2 * k) + (b8q + M - 2 * k) = 2 * M := by omega
        rw [htot, Nat.mul_mod_left]
      set A := (M - b8q + 2 * k) % M
      have hAB : (A + b9) % M = 0 := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact hsum
      have hA_lt : A < M := Nat.mod_lt _ (by norm_num [M])
      rcases Nat.eq_zero_or_pos b9 with h0 | hpos
      · rw [h0] at hAB ⊢; simpa [Nat.mod_eq_of_lt hA_lt] using hAB
      · have hdiv : A + b9 = M * ((A + b9) / M) := by have := Nat.div_add_mod (A + b9) M; omega
        have hq1 : (A + b9) / M = 1 := by
          have hp : 0 < (A + b9) / M := by
            by_contra h0
            have hz : (A + b9) / M = 0 := Nat.eq_zero_of_not_pos h0
            rw [hz, Nat.mul_zero] at hdiv; omega
          have hl2 : (A + b9) / M < 2 := Nat.div_lt_of_lt_mul (by omega)
          omega
        rw [hq1, Nat.mul_one] at hdiv
        rw [Nat.mod_eq_of_lt (by omega : M - b9 < M)]; omega
    unfold ivR34_nb8 ivR34_nb9
    set x := (2 ^ 134 - W4_Toom4_L2.ivL2_b8 y0r y1 y2 y3 / 4) % 2 ^ 134
    set k := (y0r * y0r + y0r) / 2
    have hmod_eq : (x + 2 * k) % 2 ^ 134 = (2 ^ 134 - W4_Toom4_L2.ivL2_b9 y0r y1 y2 y3) % 2 ^ 134 := by
      have hx : x % 2 ^ 134 = (2 ^ 134 - W4_Toom4_L2.ivL2_b8 y0r y1 y2 y3 / 4) % 2 ^ 134 := Nat.mod_mod _ _
      rw [Nat.add_mod, hx, ← Nat.add_mod, hstep]
    have hsplit : x % 2 + 2 * ((x / 2 + k) % 2 ^ 133) = (x + 2 * k) % 2 ^ 134 := by
      omega
    exact hsplit.trans hmod_eq
  have hnb9_lt : ivR34_nb9 y0r y1 y2 y3 < 2 ^ 134 := by unfold ivR34_nb9; omega
  have h10 : W4_Toom4_L2.ivL2_r5s y0r y1 y2 y3 % 2 ^ 2 +
      2 ^ 2 * ((W4_Toom4_L2.ivL2_r5s y0r y1 y2 y3 / 2 ^ 2 + 2 ^ 134 - ivR34_nb9 y0r y1 y2 y3) % 2 ^ 134) =
      W4_Toom4_L2.ivL2_r10 y0r y1 y2 y3 := by
    unfold ivR34_nb9
    have hf := F.f10
    set r5q := W4_Toom4_L2.ivL2_r5s y0r y1 y2 y3 / 2 ^ 2
    set b9 := W4_Toom4_L2.ivL2_b9 y0r y1 y2 y3
    have hb9_lt : b9 < 2 ^ 134 := by
      have hlt : 2 ^ 2 * b9 < 2 ^ 136 := by rw [← F.f09]; exact Nat.mod_lt _ (by norm_num)
      have hpow : (2 ^ 136 : Nat) = 2 ^ 2 * 2 ^ 134 := by norm_num
      rw [hpow] at hlt; exact Nat.lt_of_mul_lt_mul_left hlt
    have heq : (r5q + 2 ^ 134 - (2 ^ 134 - b9) % 2 ^ 134) % 2 ^ 134 = (r5q + b9) % 2 ^ 134 := by
      rcases Nat.eq_zero_or_pos b9 with h0 | hp
      · rw [h0]; simp
      · rw [Nat.mod_eq_of_lt (by omega : 2 ^ 134 - b9 < 2 ^ 134)]
        have : r5q + 2 ^ 134 - (2 ^ 134 - b9) = r5q + b9 := by omega
        rw [this]
    rw [heq]; exact hf
  have h11a : (iv_S2 y0r y1 y2 y3 + (2 * ivR34_nb9 y0r y1 y2 y3) % 2 ^ 135) % 2 ^ 135 =
      2 * ivR34_n3c4 y1 y2 y3 % 2 ^ 135 := by
    have hf := F.f11
    have hl := F.l11
    set s2 := iv_S2 y0r y1 y2 y3
    set b9 := W4_Toom4_L2.ivL2_b9 y0r y1 y2 y3
    set c4 := iv_c4 y1 y2 y3
    have hb9_eq : ivR34_nb9 y0r y1 y2 y3 = (2 ^ 134 - b9) % 2 ^ 134 := rfl
    have hc4_eq : ivR34_n3c4 y1 y2 y3 = (2 ^ 134 - 3 * c4) % 2 ^ 134 := rfl
    rw [hb9_eq, hc4_eq]
    have h2m : (2 * ((2 ^ 134 - b9) % 2 ^ 134)) % 2 ^ 135 = (2 * (2 ^ 134 - b9)) % 2 ^ 135 := by
      have h : (2 ^ 135 : Nat) = 2 * 2 ^ 134 := by norm_num
      rw [h, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, Nat.mod_mod]
    have h2c : (2 * ((2 ^ 134 - 3 * c4) % 2 ^ 134)) % 2 ^ 135 = (2 * (2 ^ 134 - 3 * c4)) % 2 ^ 135 := by
      have h : (2 ^ 135 : Nat) = 2 * 2 ^ 134 := by norm_num
      rw [h, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, Nat.mod_mod]
    rw [Nat.add_mod, h2m, ← Nat.add_mod, h2c]
    have hsum : (s2 + 2 * (2 ^ 134 - b9) + 2 ^ 1 * (3 * c4)) % 2 ^ 135 = 0 := by
      have hb9_lt : b9 < 2 ^ 134 := by
        have hlt : 2 ^ 2 * b9 < 2 ^ 136 := by
          rw [← F.f09]; exact Nat.mod_lt _ (by norm_num)
        have hpow : (2 ^ 136 : Nat) = 2 ^ 2 * 2 ^ 134 := by norm_num
        rw [hpow] at hlt
        exact Nat.lt_of_mul_lt_mul_left hlt
      have hs2_lt : s2 < 2 ^ 134 := hS2_lt
      have hadd : (s2 + 2 * (2 ^ 134 - b9)) + (2 ^ 1 * b9 + 2 ^ 135 - s2) = 2 * 2 ^ 135 := by
        set M := (2 ^ 134 : Nat)
        have h2M : (2 ^ 135 : Nat) = 2 * M := by norm_num
        rw [h2M]; omega
      have h1 := Nat.add_mod (s2 + 2 * (2 ^ 134 - b9)) (2 ^ 1 * b9 + 2 ^ 135 - s2) (2 ^ 135)
      rw [hadd, Nat.mul_mod_left, hf] at h1
      rw [← Nat.mod_add_mod]
      exact h1.symm
    have hrhs : 2 * (2 ^ 134 - 3 * c4) % 2 ^ 135 = (2 ^ 135 - 2 ^ 1 * (3 * c4)) % 2 ^ 135 := by
      have : 2 * (2 ^ 134 - 3 * c4) = 2 ^ 135 - 2 ^ 1 * (3 * c4) := by
        set M := (2 ^ 134 : Nat)
        have h2M : (2 ^ 135 : Nat) = 2 * M := by norm_num
        rw [h2M]; omega
      rw [this]
    rw [hrhs]
    set X := (s2 + 2 * (2 ^ 134 - b9)) % 2 ^ 135
    set Y := 2 ^ 1 * (3 * c4)
    have hXY : (X + Y) % 2 ^ 135 = 0 := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, hsum]
    have hX_lt : X < 2 ^ 135 := Nat.mod_lt _ (by norm_num)
    have hY_lt : Y < 2 ^ 135 := by
      have : 2 * (3 * c4) < 2 * 2 ^ 134 := Nat.mul_lt_mul_of_pos_left (by omega) (by norm_num)
      simpa [Y, show (2 ^ 135 : Nat) = 2 * 2 ^ 134 by norm_num] using this
    set M5 := (2 ^ 135 : Nat)
    have hM5 : 0 < M5 := by norm_num [M5]
    rcases Nat.eq_zero_or_pos Y with hY0 | hYpos
    · rw [hY0] at hXY ⊢
      simpa [Nat.mod_eq_of_lt hX_lt] using hXY
    · have hsum_lt : X + Y < 2 * M5 := by omega
      have hXY_eq : X + Y = M5 := by
        have hdiv : X + Y = M5 * ((X + Y) / M5) := by
          have := Nat.div_add_mod (X + Y) M5; omega
        have hq_pos : 0 < (X + Y) / M5 := by
          by_contra h0
          have hz : (X + Y) / M5 = 0 := Nat.eq_zero_of_not_pos h0
          rw [hz, Nat.mul_zero] at hdiv; omega
        have hq_lt : (X + Y) / M5 < 2 := Nat.div_lt_of_lt_mul (by omega)
        have hq1 : (X + Y) / M5 = 1 := by omega
        rw [hq1, Nat.mul_one] at hdiv; exact hdiv
      rw [Nat.mod_eq_of_lt (by omega : M5 - Y < M5)]
      have hres : X = M5 - Y := by omega
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      exact hres
  have h11b : ((2 * ivR34_nb9 y0r y1 y2 y3) % 2 ^ 135 + iv_S2 y0r y1 y2 y3) % 2 ^ 135 / 2 =
      ivR34_n3c4 y1 y2 y3 := by
    rw [Nat.add_comm, h11a]
    have hlt : ivR34_n3c4 y1 y2 y3 < 2 ^ 134 := by unfold ivR34_n3c4; omega
    have : 2 * ivR34_n3c4 y1 y2 y3 < 2 ^ 135 := by omega
    rw [Nat.mod_eq_of_lt this]
    exact Nat.mul_div_right _ (by norm_num)
  have h12a : ivR34_n3c4 y1 y2 y3 % 2 ^ 132 = (2 ^ 132 - 3 * iv_c4 y1 y2 y3) % 2 ^ 132 := by
    unfold ivR34_n3c4
    set c4 := iv_c4 y1 y2 y3
    have hl := F.l11
    have h1 : ((2 ^ 134 - 3 * c4) % 2 ^ 134) % 2 ^ 132 = (2 ^ 134 - 3 * c4) % 2 ^ 132 :=
      Nat.mod_mod_of_dvd _ (by norm_num : (2 ^ 132 : Nat) ∣ 2 ^ 134)
    rw [h1]
    have h2 : 2 ^ 134 - 3 * c4 = 3 * 2 ^ 132 + (2 ^ 132 - 3 * c4) := by omega
    rw [h2, Nat.add_comm, Nat.add_mul_mod_self_right]
  have hnc4_lt : ivR34_nc4_132 y1 y2 y3 < 2 ^ 132 := by unfold ivR34_nc4_132; omega
  have h12u : ∀ q, q < 2 ^ 132 → (3 * q) % 2 ^ 132 = ivR34_n3c4 y1 y2 y3 % 2 ^ 132 →
      q = ivR34_nc4_132 y1 y2 y3 := by
    intro q hq hmod
    rw [h12a] at hmod
    have hl := F.l12
    have hsum : (3 * ((q + iv_c4 y1 y2 y3) % 2 ^ 132)) % 2 ^ 132 = 0 := by
      set c4 := iv_c4 y1 y2 y3
      have h3c4_lt : 3 * c4 < 2 ^ 132 := F.l11
      have : (3 * ((q + c4) % 2 ^ 132)) % 2 ^ 132 = (3 * q + 3 * c4) % 2 ^ 132 := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]; congr 1; ring
      rw [this, Nat.add_mod, hmod, ← Nat.add_mod]
      have hcancel : 2 ^ 132 - 3 * c4 + 3 * c4 = 2 ^ 132 := Nat.sub_add_cancel (Nat.le_of_lt h3c4_lt)
      rw [hcancel, Nat.mod_self]
    have hz : (q + iv_c4 y1 y2 y3) % 2 ^ 132 = 0 :=
      W4_Toom4_L2.l2_mul_mod_unique 3 132 ((q + iv_c4 y1 y2 y3) % 2 ^ 132) 0 (by norm_num)
        (Nat.mod_lt _ (by norm_num)) (by norm_num) (by simpa using hsum)
    unfold ivR34_nc4_132
    set c4 := iv_c4 y1 y2 y3
    set M := (2 ^ 132 : Nat)
    have hc4_lt : c4 < M := by have := F.l12; omega
    rcases Nat.eq_zero_or_pos c4 with hc0 | hcpos
    · rw [hc0] at hz ⊢
      simpa [Nat.mod_eq_of_lt hq] using hz
    · have hsum_lt : q + c4 < 2 * M := by omega
      have hdiv : q + c4 = M * ((q + c4) / M) := by
        have := Nat.div_add_mod (q + c4) M; omega
      have hq_pos : 0 < (q + c4) / M := by
        by_contra h0; push_neg at h0
        have : (q + c4) / M = 0 := by omega
        rw [this, Nat.mul_zero] at hdiv; omega
      have hq_lt : (q + c4) / M < 2 := Nat.div_lt_of_lt_mul (by omega)
      have hq1 : (q + c4) / M = 1 := by omega
      rw [hq1, Nat.mul_one] at hdiv
      rw [Nat.mod_eq_of_lt (by omega : M - c4 < M)]; omega
  have h13 : (ivR34_nc4_131 y1 y2 y3 + W4_Toom4_L2.ivL2_e1 y0r y1 y2 y3) % 2 ^ 131 = iv_c2 y0r y1 y2 := by
    unfold ivR34_nc4_131
    set c4 := iv_c4 y1 y2 y3
    set e1 := W4_Toom4_L2.ivL2_e1 y0r y1 y2 y3
    set c2 := iv_c2 y0r y1 y2
    have hl12 : c4 < 2 ^ 131 := by have := F.l12; omega
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hadd : (2 ^ 131 - c4) + e1 = e1 + 2 ^ 131 - c4 := by omega
    rw [hadd]
    exact F.f13
  exact ⟨⟨h02, hS2_ev, hS2_lt⟩, hnr3_lt, h07, h08, ⟨h09, hnb9_lt⟩, h10, ⟨h11a, h11b⟩,
    ⟨h12a, hnc4_lt, h12u⟩, h13⟩

/-! ### Static Counts for `toom4InterpFwdR34`, `toom4InterpRevR34`, `toom4CascadeFwdR34`, `toom4CascadeRevR34` -/

structure InterpKeptShapeR34 where
  k01 : List (Nat × Nat)
  k02 : List (Nat × Nat)
  k03 : List (Nat × Nat)
  k04 : List (Nat × Nat)
  k05 : List (Nat × Nat)
  k06 : List (Nat × Nat)
  k07 : List (Nat × Nat)
  k08 : List (Nat × Nat)
  k09 : List (Nat × Nat)
  k10 : List (Nat × Nat)
  k11 : List (Nat × Nat)
  k12 : List (Nat × Nat)
  k13 : List (Nat × Nat)
  k14 : List (Nat × Nat)
  k15 : List (Nat × Nat)
  k16 : List (Nat × Nat)
  k17 : List (Nat × Nat)
  k18 : List (Nat × Nat)
  k19 : List (Nat × Nat)
  k20 : List (Nat × Nat)
  k21 : List (Nat × Nat)
  deriving DecidableEq, Repr

def interpKeptShapeR34 (K : InterpKeptR34) : InterpKeptShapeR34 :=
  ⟨W4_Toom4_L2.bkShL2 K.k01, W4_Toom4_L2.bkShL2 K.k02, W4_Toom4_L2.bkShL2 K.k03, W4_Toom4_L2.bkShL2 K.k04,
   W4_Toom4_L2.bkShL2 K.k05, W4_Toom4_L2.bkShL2 K.k06, W4_Toom4_L2.bkShL2 K.k07, W4_Toom4_L2.bkShL2 K.k08,
   W4_Toom4_L2.bkShL2 K.k09, W4_Toom4_L2.bkShL2 K.k10, W4_Toom4_L2.bkShL2 K.k11, W4_Toom4_L2.bkShL2 K.k12,
   W4_Toom4_L2.bkShL2 K.k13, W4_Toom4_L2.bkShL2 K.k14, W4_Toom4_L2.bkShL2 K.k15, W4_Toom4_L2.bkShL2 K.k16,
   W4_Toom4_L2.bkShL2 K.k17, W4_Toom4_L2.bkShL2 K.k18, W4_Toom4_L2.bkShL2 K.k19, W4_Toom4_L2.bkShL2 K.k20,
   W4_Toom4_L2.bkShL2 K.k21⟩

def toom4InterpFwdR34Cnt (av : Nat) : Bool × Counts × InterpKeptShapeR34 × Nat :=
  let (ok01, c01, sh01, a01) := rsubKBCCnt 132 132 (av - 2)
  let (ok02, c02, sh02, a02) := subKBCCnt 133 133 false false (a01 + 1 + 1)
  let (ok03, c03, sh03, a03) := subKBCCnt 128 132 false false (a02 - 3)
  let (ok04, c04, sh04, a04) := subKBCCnt 128 132 false false (3 + a03 - 1)
  let (ok05, c05, sh05, a05) := subKBCCnt 132 132 false false (a04 + 1)
  let (ok06, c06, sh06, a06) := subKBCCnt 131 132 false false a05
  let (ok07, c07, sh07, a07) := addKBCCnt 131 134 false false (a06 + 1)
  let (ok08, c08, sh08, a08) := addKBCCnt 128 130 false false (a07 - 1)
  let (ok09, c09, sh09, a09) := addKBCCnt 125 133 false false (a08 + 1)
  let (ok10, c10, sh10, a10) := subKBCCnt 134 134 false false (a09 + 2)
  let (ok11, c11, sh11, a11) := addKBCCnt 134 135 false false (a10 - 1)
  let (ok12, c12, sh12, a12) := exactDiv2kp1KBCCnt 132 1 (a11 + 1 + 1)
  let (ok13, c13, sh13, a13) := addKBCCnt 131 131 false false (a12 + 2)
  let (ok14, c14, sh14, a14) := subKBCCnt 128 136 false false (a13 + 1 - 1)
  let (ok15, c15, sh15, a15) := subKBCCnt 128 130 false false (a14 + 1 - 3)
  let (ok16, c16, sh16, a16) := exactDiv2kp1KBCCnt 133 3 (3 + a15 + 2 + 1)
  let (ok17, c17, sh17, a17) := subKBCCnt 129 130 false false (a16 + 4)
  let (ok18, c18, sh18, a18) := subKBCCnt 130 132 false false (a17 + 1)
  let (ok19, c19, sh19, a19) := rsubKBCCnt 134 134 (a18 - 1 - 4)
  let (ok20, c20, sh20, a20) := exactDiv2km1KBCCnt 132 4 (a19 + 1 + 1)
  let (ok21, c21, sh21, a21) := subKBCCnt 128 129 false false (a20 + 4)
  let ok := decide (2 ≤ av) && ok01 && ok02 && decide (3 ≤ a02) && ok03 && decide (1 ≤ 3 + a03) &&
    ok04 && ok05 && ok06 && ok07 && decide (1 ≤ a07) && ok08 && ok09 && ok10 &&
    decide (1 ≤ a10) && ok11 && ok12 && ok13 && decide (1 ≤ a13 + 1) && ok14 &&
    decide (3 ≤ a14 + 1) && ok15 && ok16 && ok17 && ok18 && decide (1 ≤ a18) &&
    decide (4 ≤ a18 - 1) && ok19 && ok20 && ok21
  let c03f := ((⟨0, 0, 1⟩ : Counts).add c03).add ⟨0, 0, 1⟩
  let c15f := ((⟨0, 0, 1⟩ : Counts).add c15).add ⟨0, 0, 1⟩
  let cnt := (((((((((((((((((((((c01.add c02).add c03f).add c04).add c05).add c06).add c07).add c08).add c09).add c10).add c11).add ⟨0, 0, 1⟩).add c12).add ⟨0, 0, 2⟩).add c13).add c14).add c15f).add c16).add c17).add c18).add c19).add c20).add c21
  let sh : InterpKeptShapeR34 := ⟨sh01, sh02, sh03, sh04, sh05, sh06, sh07, sh08, sh09, sh10, sh11, sh12, sh13, sh14, sh15, sh16, sh17, sh18, sh19, sh20, sh21⟩
  (ok, cnt, sh, a21 + 5 + 1)

def toom4InterpRevR34Cnt (sh : InterpKeptShapeR34) (av : Nat) : Bool × Counts × Nat :=
  let (ok21, c21, a21) := subKBCRevCnt 128 129 sh.k21 false false (av - 1 - 5)
  let (ok20, c20, a20) := exactMul2km1KBCCnt 132 4 sh.k20 (a21 - 4)
  let (ok19, c19, a19) := rsubKBCRevCnt 134 134 sh.k19 (a20 - 1 - 1)
  let (ok18, c18, a18) := subKBCRevCnt 130 132 sh.k18 false false (a19 + 4 + 1)
  let (ok17, c17, a17) := subKBCRevCnt 129 130 sh.k17 false false (a18 - 1)
  let (ok16, c16, a16) := exactMul2kp1KBCCnt 133 3 sh.k16 (a17 - 4)
  let (ok15, c15, a15) := subKBCRevCnt 128 130 sh.k15 false false (a16 - 1 - 2 - 3)
  let (ok14, c14, a14) := subKBCRevCnt 128 136 sh.k14 false false (3 + a15 - 1)
  let (ok13, c13, a13) := addKBCRevCnt 131 131 sh.k13 false false (a14 + 1 - 1)
  let (ok12, c12, a12) := exactMul2kp1KBCCnt 132 1 sh.k12 (a13 - 2)
  let (ok11, c11, a11) := addKBCRevCnt 134 135 sh.k11 false false (a12 - 1 - 1)
  let (ok10, c10, a10) := subKBCRevCnt 134 134 sh.k10 false false (a11 + 1)
  let (ok09, c09, a09) := addKBCRevCnt 125 133 sh.k09 false false (a10 - 2)
  let (ok08, c08, a08) := addKBCRevCnt 128 130 sh.k08 false false (a09 - 1)
  let (ok07, c07, a07) := addKBCRevCnt 131 134 sh.k07 false false (a08 + 1)
  let (ok06, c06, a06) := subKBCRevCnt 131 132 sh.k06 false false (a07 - 1)
  let (ok05, c05, a05) := subKBCRevCnt 132 132 sh.k05 false false a06
  let (ok04, c04, a04) := subKBCRevCnt 128 132 sh.k04 false false (a05 - 1)
  let (ok03, c03, a03) := subKBCRevCnt 128 132 sh.k03 false false (a04 + 1 - 3)
  let (ok02, c02, a02) := subKBCRevCnt 133 133 sh.k02 false false (3 + a03)
  let (ok01, c01, a01) := rsubKBCRevCnt 132 132 sh.k01 (a02 - 1 - 1)
  let ok := decide (1 ≤ av) && decide (5 ≤ av - 1) && ok21 && decide (4 ≤ a21) && ok20 &&
    decide (1 ≤ a20) && decide (1 ≤ a20 - 1) && ok19 && ok18 && decide (1 ≤ a18) && ok17 &&
    decide (4 ≤ a17) && ok16 && decide (1 ≤ a16) && decide (2 ≤ a16 - 1) &&
    decide (3 ≤ a16 - 1 - 2) && ok15 && decide (1 ≤ 3 + a15) && ok14 && decide (1 ≤ a14 + 1) &&
    ok13 && decide (2 ≤ a13) && ok12 && decide (1 ≤ a12) && decide (1 ≤ a12 - 1) && ok11 && ok10 &&
    decide (2 ≤ a10) && ok09 && decide (1 ≤ a09) && ok08 && ok07 && decide (1 ≤ a07) && ok06 &&
    ok05 && decide (1 ≤ a05) && ok04 && decide (3 ≤ a04 + 1) && ok03 && ok02 &&
    decide (1 ≤ a02) && decide (1 ≤ a02 - 1) && ok01
  let c15f := ((⟨0, 0, 1⟩ : Counts).add c15).add ⟨0, 0, 1⟩
  let c03f := ((⟨0, 0, 1⟩ : Counts).add c03).add ⟨0, 0, 1⟩
  let cnt := (((((((((((((((((((((c21.add c20).add c19).add c18).add c17).add c16).add c15f).add c14).add c13).add ⟨0, 0, 2⟩).add c12).add ⟨0, 0, 1⟩).add c11).add c10).add c09).add c08).add c07).add c06).add c05).add c04).add c03f).add c02).add c01
  (ok, cnt, a01 + 2)

def toom4CascadeFwdR34Cnt (av : Nat) : Bool × Counts × CascadeShape × Nat :=
  let ok1 := decide (63 ≤ av)
  let c1 := addGidneyCnt 63 63 false true
  let av1 := av - 1
  let r2 := addKBCCnt 65 130 true false av1
  let r3 := addKBCCnt 66 130 false false r2.2.2.2
  let r4 := rsubKBCCnt 66 131 r3.2.2.2
  let r5 := addKBCCnt 65 128 false false (r4.2.2.2 + 1)
  let ok6 := decide (2 ≤ r5.2.2.2)
  let av6 := r5.2.2.2 - 2
  let r6 := addKBCCnt 65 128 false false av6
  let ok := ok1 && r2.1 && r3.1 && r4.1 && r5.1 && ok6 && r6.1
  let cnt := c1.add r2.2.1 |>.add r3.2.1 |>.add r4.2.1 |>.add r5.2.1 |>.add ⟨0, 0, 1⟩ |>.add r6.2.1
  (ok, cnt, ⟨r2.2.2.1, r3.2.2.1, r4.2.2.1, r5.2.2.1, r6.2.2.1⟩, r6.2.2.2)

def toom4CascadeRevR34Cnt (sh : CascadeShape) (av : Nat) : Bool × Counts × Nat :=
  let r6 := addKBCRevCnt 65 128 sh.kc6 false false av
  let av2 := 2 + r6.2.2
  let r5 := addKBCRevCnt 65 128 sh.kc5 false false av2
  let ok4g := decide (1 ≤ r5.2.2)
  let r4 := rsubKBCRevCnt 66 131 sh.kc4 (r5.2.2 - 1)
  let r3 := addKBCRevCnt 66 130 sh.kc3 false false r4.2.2
  let r2 := addKBCRevCnt 65 130 sh.kc2 true false r3.2.2
  let ok1 := decide (62 ≤ r2.2.2)
  let c1 := subGidneyCout0TCnt 63 63 false
  let av7 := r2.2.2 + 1
  let ok := r6.1 && r5.1 && ok4g && r4.1 && r3.1 && r2.1 && ok1
  let cnt := r6.2.1.add ⟨0, 0, 1⟩ |>.add r5.2.1 |>.add r4.2.1 |>.add r3.2.1 |>.add r2.2.1 |>.add c1
  (ok, cnt, av7)

section R34StatProofs

attribute [local irreducible]
  alloc alloc1 alloc2 alloc3 release release1
  grow shrinkTop rshiftRelease lshiftAlloc
  addGidney subGidneyCout0T addKBC addKBCRev subKBC subKBCRev rsubKBC rsubKBCRev
  exactDiv2kp1KBC exactMul2kp1KBC exactDiv2km1KBC exactMul2km1KBC
  addGidneyCnt subGidneyCout0TCnt addKBCCnt addKBCRevCnt subKBCCnt subKBCRevCnt
  rsubKBCCnt rsubKBCRevCnt exactDiv2kp1KBCCnt exactMul2kp1KBCCnt
  exactDiv2km1KBCCnt exactMul2km1KBCCnt
  ECDSAAdd.wires ECDSAAdd.toffoliCount ECDSAAdd.measurementCount Challenge.gateSlots

private theorem progStat_CX' {U : List Wire} {c t : Wire}
    (hc : c ∈ U) (ht : t ∈ U) (hne : c ≠ t) :
    ProgStat U [.CX c t] ⟨0, 0, 1⟩ :=
  ProgStat.CX hc ht hne

theorem toom4CascadeFwdR34_stat {U : List Wire} (y3_0 : Wire) (I : InterpRegs) (pool : Pool)
    (hctx : CtxOK U ([y3_0] ++ W4_Toom4_Square.interpRegsWires I ++ pool)) (hI : InterpRegsLenR34 I)
    (hok : (toom4CascadeFwdR34Cnt pool.length).1 = true) :
    let res := toom4CascadeFwdR34 y3_0 I pool
    let cnt := toom4CascadeFwdR34Cnt pool.length
    ProgStat U res.1 cnt.2.1 ∧
    res.2.1.length = 130 ∧
    W4_Toom4_Square.cascadeStateShape res.2.2.1 = cnt.2.2.1 ∧
    res.2.2.2.length = cnt.2.2.2 ∧
    W4_Toom4_Square.CascadeInv I res.2.2.1 ∧
    ∀ w, (W4_Toom4_Square.interpRegsWires { I with c4 := res.2.1 }).count w +
      (W4_Toom4_Square.cascadeStateWires res.2.2.1).count w + res.2.2.2.count w =
      (W4_Toom4_Square.interpRegsWires I).count w + pool.count w := by
  unfold toom4CascadeFwdR34Cnt at hok ⊢
  unfold toom4CascadeFwdR34
  dsimp (config := { etaStruct := .none }) only at hok ⊢
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨ok1, ok2⟩, ok3⟩, ok4⟩, ok5⟩, ok6⟩, ok7⟩ := hok
  have h63 : 63 ≤ pool.length := of_decide_eq_true ok1
  obtain ⟨hr0_l, hc1_l, hc2_l, hc3_l, hc4_l, hc5_l, hr6_l⟩ := hI
  have hIw : ∀ w, (W4_Toom4_Square.interpRegsWires I).count w =
      I.r0Hi.count w + I.c1Hi.count w + I.c2.count w + I.c3.count w +
      I.c4.count w + I.c5Hi.count w + I.r6Hi.count w := fun w => by
    simp only [W4_Toom4_Square.interpRegsWires, List.count_append]
  have hs1a : (W4_Toom4_Square.slice I.r0Hi 62 125).length = 63 := W4_Toom4_Square.slice_length_of_le _ 62 125 (by omega)
  have hs1b : (W4_Toom4_Square.slice I.c1Hi 0 63).length = 63 := W4_Toom4_Square.slice_length_of_le _ 0 63 (by omega)
  have hs2 : (W4_Toom4_Square.slice I.c1Hi 63 128).length = 65 := W4_Toom4_Square.slice_length_of_le _ 63 128 (by omega)
  have hs3 : (W4_Toom4_Square.slice I.c2 64 130).length = 66 := W4_Toom4_Square.slice_length_of_le _ 64 130 (by omega)
  have hs4 : (W4_Toom4_Square.slice I.c3 64 130).length = 66 := W4_Toom4_Square.slice_length_of_le _ 64 130 (by omega)
  have hs6 : (W4_Toom4_Square.slice I.c5Hi 63 128).length = 65 := W4_Toom4_Square.slice_length_of_le _ 63 128 (by omega)
  have ha1 := W4_Toom4_Square.alloc1_spec pool (by omega)
  rcases he1 : alloc1 pool with ⟨k1, p0⟩; rw [he1] at ha1; dsimp (config := { etaStruct := .none }) only at ha1 ⊢; clear he1
  have ha62 := W4_Toom4_Square.alloc_spec 62 p0 (by rw [ha1.1]; omega)
  rcases he62 : alloc 62 p0 with ⟨cs62, p0a⟩; rw [he62] at ha62; dsimp (config := { etaStruct := .none }) only at ha62 ⊢; clear he62
  have hr62 := W4_Toom4_Square.release_spec cs62 p0a
  obtain ⟨pool1, hpool1⟩ : ∃ z, release cs62 p0a = z := ⟨_, rfl⟩; rw [hpool1] at hr62 ⊢; clear hpool1
  have hp1_l : pool1.length = pool.length - 1 := by rw [hr62.1, ha62.1, ha62.2.1, ha1.1]; omega
  have hp1_c : ∀ w, [k1].count w + pool1.count w = pool.count w := fun w => by
    rw [hr62.2 w]; have ha1w := ha1.2 w; have ha62w := ha62.2.2 w; omega
  have h1 := W4_Toom4_Square.addGidney_stat (W4_Toom4_Square.slice I.r0Hi 62 125) (W4_Toom4_Square.slice I.c1Hi 0 63) cs62 none (some k1)
    (hctx.of_count_le fun w => by
      have hiw := hIw w; have hsl1 := W4_Toom4_Square.count_slice_le I.r0Hi 62 125 w
      have hsl2 := W4_Toom4_Square.count_slice_le I.c1Hi 0 63 w; have ha1w := ha1.2 w; have ha62w := ha62.2.2 w
      simp only [W4_Toom4_Square.optL_none, W4_Toom4_Square.optL_some, List.count_append, List.count_nil]; omega)
    (by rw [hs1b, ha62.1])
  rw [hs1a, hs1b, Option.isSome_none, Option.isSome_some] at h1
  have h2 := W4_Toom4_Square.addKBC_stat (W4_Toom4_Square.slice I.c1Hi 63 128) I.c2 (some k1) none pool1
    (hctx.of_count_le fun w => by
      have hiw := hIw w; have hsl := W4_Toom4_Square.count_slice_le I.c1Hi 63 128 w; have hp1w := hp1_c w
      simp only [W4_Toom4_Square.optL_none, W4_Toom4_Square.optL_some, List.count_append, List.count_nil]; omega)
    (by rw [hs2, hc2_l, hp1_l]; exact ok2)
  rcases he2 : addKBC (W4_Toom4_Square.slice I.c1Hi 63 128) I.c2 (some k1) none pool1 with ⟨p2, kc2, pool2⟩
  rw [he2, hs2, hc2_l, Option.isSome_some, Option.isSome_none, hp1_l] at h2; dsimp (config := { etaStruct := .none }) only at h2 ⊢; clear he2
  have h3 := W4_Toom4_Square.addKBC_stat (W4_Toom4_Square.slice I.c2 64 130) I.c3 none none pool2
    (hctx.of_count_le fun w => by
      have hiw := hIw w; have hsl := W4_Toom4_Square.count_slice_le I.c2 64 130 w; have hp1w := hp1_c w; have h2w := h2.2.2.2 w
      simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_nil]; omega)
    (by rw [hs3, hc3_l, h2.2.2.1]; exact ok3)
  rcases he3 : addKBC (W4_Toom4_Square.slice I.c2 64 130) I.c3 none none pool2 with ⟨p3, kc3, pool3⟩
  rw [he3, hs3, hc3_l, Option.isSome_none, h2.2.2.1] at h3; dsimp (config := { etaStruct := .none }) only at h3 ⊢; clear he3
  have h4 := W4_Toom4_Square.rsubKBC_stat (W4_Toom4_Square.slice I.c3 64 130) I.c4 pool3
    (hctx.of_count_le fun w => by
      have hiw := hIw w; have hsl := W4_Toom4_Square.count_slice_le I.c3 64 130 w; have hp1w := hp1_c w
      have h2w := h2.2.2.2 w; have h3w := h3.2.2.2 w; simp only [List.count_append]; omega)
    (by rw [hs4, hc4_l, h3.2.2.1]; exact ok4)
  rcases he4 : rsubKBC (W4_Toom4_Square.slice I.c3 64 130) I.c4 pool3 with ⟨p4, kc4, pool4⟩
  rw [he4, hs4, hc4_l, h3.2.2.1] at h4; dsimp (config := { etaStruct := .none }) only at h4 ⊢; clear he4
  have hsh := W4_Toom4_Square.shrinkTop_spec I.c4 1 pool4 (by omega)
  rcases hesh : shrinkTop I.c4 1 pool4 with ⟨c4_130, pool4a⟩
  rw [hesh] at hsh; dsimp (config := { etaStruct := .none }) only at hsh ⊢; clear hesh
  have hc4_130_l : c4_130.length = 130 := by omega
  have hp4a_l : pool4a.length = (rsubKBCCnt 66 131 (addKBCCnt 66 130 false false (addKBCCnt 65 130 true false (pool.length - 1)).2.2.2).2.2.2).2.2.2 + 1 := by
    rw [hsh.2.1, h4.2.2.1]
  have hs5 : (W4_Toom4_Square.slice c4_130 65 130).length = 65 := W4_Toom4_Square.slice_length_of_le _ 65 130 (by omega)
  have h5 := W4_Toom4_Square.addKBC_stat (W4_Toom4_Square.slice c4_130 65 130) I.c5Hi none none pool4a
    (hctx.of_count_le fun w => by
      have hiw := hIw w; have hsl := W4_Toom4_Square.count_slice_le c4_130 65 130 w; have hshw := hsh.2.2 w
      have hp1w := hp1_c w; have h2w := h2.2.2.2 w; have h3w := h3.2.2.2 w; have h4w := h4.2.2.2 w
      simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_nil]; omega)
    (by rw [hs5, hc5_l, hp4a_l]; exact ok5)
  rcases he5 : addKBC (W4_Toom4_Square.slice c4_130 65 130) I.c5Hi none none pool4a with ⟨p5, kc5, pool5⟩
  rw [he5, hs5, hc5_l, Option.isSome_none, hp4a_l] at h5; dsimp (config := { etaStruct := .none }) only at h5 ⊢; clear he5
  have ha6 := W4_Toom4_Square.alloc2_spec pool5 (by rw [h5.2.2.1]; exact of_decide_eq_true ok6)
  rcases he6a : alloc2 pool5 with ⟨c6_0, c6_1, pool6⟩; rw [he6a] at ha6; dsimp (config := { etaStruct := .none }) only at ha6 ⊢; clear he6a
  set c6 := c6_0 :: c6_1 :: I.r6Hi
  have hc6_l : c6.length = 128 := by simp [c6, hr6_l]
  have hc6_c : ∀ w, c6.count w = [c6_0].count w + [c6_1].count w + I.r6Hi.count w := fun w => by
    simp only [c6, List.count_cons, List.count_nil]; omega
  have h6 := W4_Toom4_Square.addKBC_stat (W4_Toom4_Square.slice I.c5Hi 63 128) c6 none none pool6
    (hctx.of_count_le fun w => by
      have hiw := hIw w; have hsl := W4_Toom4_Square.count_slice_le I.c5Hi 63 128 w; have hc6w := hc6_c w
      have hshw := hsh.2.2 w; have hp1w := hp1_c w; have h2w := h2.2.2.2 w; have h3w := h3.2.2.2 w
      have h4w := h4.2.2.2 w; have h5w := h5.2.2.2 w; have ha6w := ha6.2 w
      simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_nil]; omega)
    (by rw [hs6, hc6_l, ha6.1, h5.2.2.1]; exact ok7)
  rcases he6 : addKBC (W4_Toom4_Square.slice I.c5Hi 63 128) c6 none none pool6 with ⟨p6, kc6, pool7⟩
  rw [he6, hs6, hc6_l, Option.isSome_none, ha6.1, h5.2.2.1] at h6; dsimp (config := { etaStruct := .none }) only at h6 ⊢; clear he6
  have hCX : ProgStat U [.CX y3_0 c6_0] ⟨0, 0, 1⟩ :=
    progStat_CX'
      (hctx.mem_of_count_le fun w => by simp only [List.count_append]; omega)
      (hctx.mem_of_count_le fun w => by
        have hiw := hIw w; have hc6w := hc6_c w
        have hshw := hsh.2.2 w; have hp1w := hp1_c w; have h2w := h2.2.2.2 w; have h3w := h3.2.2.2 w
        have h4w := h4.2.2.2 w; have h5w := h5.2.2.2 w; have ha6w := ha6.2 w
        simp only [List.count_append, List.count_cons, List.count_nil] at *; omega)
      (hctx.ne_of_count_le fun w => by
        have hiw := hIw w; have hc6w := hc6_c w
        have hshw := hsh.2.2 w; have hp1w := hp1_c w; have h2w := h2.2.2.2 w; have h3w := h3.2.2.2 w
        have h4w := h4.2.2.2 w; have h5w := h5.2.2.2 w; have ha6w := ha6.2 w
        simp only [List.count_append, List.count_cons, List.count_nil] at *; omega)
  refine ⟨((((((h1.append h2.1).append h3.1).append h4.1).append h5.1).append hCX).append h6.1),
    hc4_130_l, ?_, h6.2.2.1, rfl, fun w => ?_⟩
  · simp only [W4_Toom4_Square.cascadeStateShape, h2.2.1, h3.2.1, h4.2.1, h5.2.1, h6.2.1]
  · have hshw := hsh.2.2 w; have hp1w := hp1_c w; have h2w := h2.2.2.2 w; have h3w := h3.2.2.2 w
    have h4w := h4.2.2.2 w; have h5w := h5.2.2.2 w; have ha6w := ha6.2 w; have h6w := h6.2.2.2 w
    simp only [W4_Toom4_Square.interpRegsWires, W4_Toom4_Square.cascadeStateWires,
      List.count_append, List.count_cons, List.count_nil] at *
    omega

theorem toom4CascadeRevR34_stat {U : List Wire} (y3_0 : Wire) (I : InterpRegs)
    (c4_130 : List Wire) (C : CascadeState) (pool : Pool)
    (hctx : CtxOK U ([y3_0] ++ W4_Toom4_Square.interpRegsWires { I with c4 := c4_130 } ++
      W4_Toom4_Square.cascadeStateWires C ++ pool))
    (hI : W4_Toom4_Square.InterpRegsLen { I with c4 := c4_130 })
    (hInv : W4_Toom4_Square.CascadeInv I C)
    (hok : (toom4CascadeRevR34Cnt (W4_Toom4_Square.cascadeStateShape C) pool.length).1 = true) :
    let res := toom4CascadeRevR34 y3_0 I c4_130 C pool
    let cnt := toom4CascadeRevR34Cnt (W4_Toom4_Square.cascadeStateShape C) pool.length
    ProgStat U res.1 cnt.2.1 ∧
    res.2.1.length = 131 ∧
    res.2.2.length = cnt.2.2 ∧
    ∀ w, res.2.1.count w + res.2.2.count w =
      c4_130.count w + (W4_Toom4_Square.cascadeStateWires C).count w + pool.count w := by
  unfold toom4CascadeRevR34Cnt W4_Toom4_Square.cascadeStateShape at hok ⊢
  unfold toom4CascadeRevR34
  dsimp (config := { etaStruct := .none }) only at hok ⊢
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨ok6, ok5⟩, ok4g⟩, ok4⟩, ok3⟩, ok2⟩, ok1⟩ := hok
  obtain ⟨hr0_l, hc1_l, hc2_l, hc3_l, hc4_l, hc5_l, hr6_l⟩ := hI
  dsimp only at hr0_l hc1_l hc2_l hc3_l hc4_l hc5_l hr6_l
  have hIw : ∀ w, (W4_Toom4_Square.interpRegsWires { I with c4 := c4_130 }).count w =
      I.r0Hi.count w + I.c1Hi.count w + I.c2.count w + I.c3.count w +
      c4_130.count w + I.c5Hi.count w + I.r6Hi.count w := fun w => by
    simp only [W4_Toom4_Square.interpRegsWires, List.count_append]
  have hCw : ∀ w, (W4_Toom4_Square.cascadeStateWires C).count w =
      [C.k1].count w + (C.kc2.map BankEntry.kc).count w + (C.kc3.map BankEntry.kc).count w +
      (C.kc4.map BankEntry.kc).count w + (C.kc5.map BankEntry.kc).count w +
      (C.kc6.map BankEntry.kc).count w + [C.c6_0].count w + [C.c6_1].count w := fun w => by
    simp only [W4_Toom4_Square.cascadeStateWires, List.count_append, List.count_cons, List.count_nil]; omega
  have hc6_l : C.c6.length = 128 := by rw [hInv]; simp [hr6_l]
  have hc6_c : ∀ w, C.c6.count w = [C.c6_0].count w + [C.c6_1].count w + I.r6Hi.count w := fun w => by
    rw [hInv]; simp only [List.count_cons, List.count_nil]; omega
  have hs1a : (W4_Toom4_Square.slice I.r0Hi 62 125).length = 63 := W4_Toom4_Square.slice_length_of_le _ 62 125 (by omega)
  have hs1b : (W4_Toom4_Square.slice I.c1Hi 0 63).length = 63 := W4_Toom4_Square.slice_length_of_le _ 0 63 (by omega)
  have hs2 : (W4_Toom4_Square.slice I.c1Hi 63 128).length = 65 := W4_Toom4_Square.slice_length_of_le _ 63 128 (by omega)
  have hs3 : (W4_Toom4_Square.slice I.c2 64 130).length = 66 := W4_Toom4_Square.slice_length_of_le _ 64 130 (by omega)
  have hs4 : (W4_Toom4_Square.slice I.c3 64 130).length = 66 := W4_Toom4_Square.slice_length_of_le _ 64 130 (by omega)
  have hs5 : (W4_Toom4_Square.slice c4_130 65 130).length = 65 := W4_Toom4_Square.slice_length_of_le _ 65 130 (by omega)
  have hs6 : (W4_Toom4_Square.slice I.c5Hi 63 128).length = 65 := W4_Toom4_Square.slice_length_of_le _ 63 128 (by omega)
  have h6 := W4_Toom4_Square.addKBCRev_stat (W4_Toom4_Square.slice I.c5Hi 63 128) C.c6 C.kc6 none none pool
    (hctx.of_count_le fun w => by
      have hiw := hIw w; have hcw := hCw w; have hc6w := hc6_c w; have hsl := W4_Toom4_Square.count_slice_le I.c5Hi 63 128 w
      simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_nil]; omega)
    (by rw [hs6, hc6_l]; exact ok6)
  rw [hs6, hc6_l, Option.isSome_none] at h6
  rcases he6 : addKBCRev (W4_Toom4_Square.slice I.c5Hi 63 128) C.c6 C.kc6 none none pool with ⟨p6, pool1⟩
  rw [he6] at h6; dsimp only at h6 ⊢; clear he6
  have hr2 := W4_Toom4_Square.release_spec [C.c6_0, C.c6_1] pool1
  set pool2 := release [C.c6_0, C.c6_1] pool1
  have hp2_l : pool2.length = 2 + (addKBCRevCnt 65 128 (C.kc6.map (fun e => (e.pos, e.bsz))) false false pool.length).2.2 := by
    rw [hr2.1, h6.2.1]; rfl
  have hCX : ProgStat U [.CX y3_0 C.c6_0] ⟨0, 0, 1⟩ :=
    progStat_CX'
      (hctx.mem_of_count_le fun w => by simp only [List.count_append]; omega)
      (hctx.mem_of_count_le fun w => by have h := hCw w; simp only [List.count_append]; omega)
      (hctx.ne_of_count_le fun w => by have h := hCw w; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega)
  have h5 := W4_Toom4_Square.addKBCRev_stat (W4_Toom4_Square.slice c4_130 65 130) I.c5Hi C.kc5 none none pool2
    (hctx.of_count_le fun w => by
      have hiw := hIw w; have hcw := hCw w; have hsl := W4_Toom4_Square.count_slice_le c4_130 65 130 w
      have h6w := h6.2.2 w; have hr2w := hr2.2 w
      simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by rw [hs5, hc5_l, hp2_l]; exact ok5)
  rw [hs5, hc5_l, Option.isSome_none, hp2_l] at h5
  rcases he5 : addKBCRev (W4_Toom4_Square.slice c4_130 65 130) I.c5Hi C.kc5 none none pool2 with ⟨p5, pool3⟩
  rw [he5] at h5; dsimp only at h5 ⊢; clear he5
  have hg4 := W4_Toom4_Square.grow_spec c4_130 1 pool3 (by rw [h5.2.1]; exact of_decide_eq_true ok4g)
  rcases he4g : grow c4_130 1 pool3 with ⟨c4_131, pool3a⟩
  rw [he4g] at hg4; dsimp only at hg4 ⊢; clear he4g
  have hc4_131_l : c4_131.length = 131 := by omega
  have hp3a_l : pool3a.length = (addKBCRevCnt 65 128 (C.kc5.map (fun e => (e.pos, e.bsz))) false false
      (2 + (addKBCRevCnt 65 128 (C.kc6.map (fun e => (e.pos, e.bsz))) false false pool.length).2.2)).2.2 - 1 := by
    rw [hg4.2.1, h5.2.1]
  have h4 := W4_Toom4_Square.rsubKBCRev_stat (W4_Toom4_Square.slice I.c3 64 130) c4_131 C.kc4 pool3a
    (hctx.of_count_le fun w => by
      have hiw := hIw w; have hcw := hCw w; have hsl := W4_Toom4_Square.count_slice_le I.c3 64 130 w
      have h6w := h6.2.2 w; have hr2w := hr2.2 w; have h5w := h5.2.2 w; have hgw := hg4.2.2 w
      simp only [List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by rw [hs4, hc4_131_l, hp3a_l]; exact ok4)
  rw [hs4, hc4_131_l, hp3a_l] at h4
  rcases he4 : rsubKBCRev (W4_Toom4_Square.slice I.c3 64 130) c4_131 C.kc4 pool3a with ⟨p4, pool4⟩
  rw [he4] at h4; dsimp only at h4 ⊢; clear he4
  have h3 := W4_Toom4_Square.addKBCRev_stat (W4_Toom4_Square.slice I.c2 64 130) I.c3 C.kc3 none none pool4
    (hctx.of_count_le fun w => by
      have hiw := hIw w; have hcw := hCw w; have hsl := W4_Toom4_Square.count_slice_le I.c2 64 130 w
      have h6w := h6.2.2 w; have hr2w := hr2.2 w; have h5w := h5.2.2 w; have hgw := hg4.2.2 w; have h4w := h4.2.2 w
      simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by rw [hs3, hc3_l, h4.2.1]; exact ok3)
  rw [hs3, hc3_l, Option.isSome_none, h4.2.1] at h3
  rcases he3 : addKBCRev (W4_Toom4_Square.slice I.c2 64 130) I.c3 C.kc3 none none pool4 with ⟨p3, pool5⟩
  rw [he3] at h3; dsimp only at h3 ⊢; clear he3
  have h2 := W4_Toom4_Square.addKBCRev_stat (W4_Toom4_Square.slice I.c1Hi 63 128) I.c2 C.kc2 (some C.k1) none pool5
    (hctx.of_count_le fun w => by
      have hiw := hIw w; have hcw := hCw w; have hsl := W4_Toom4_Square.count_slice_le I.c1Hi 63 128 w
      have h6w := h6.2.2 w; have hr2w := hr2.2 w; have h5w := h5.2.2 w; have hgw := hg4.2.2 w
      have h4w := h4.2.2 w; have h3w := h3.2.2 w
      simp only [W4_Toom4_Square.optL_none, W4_Toom4_Square.optL_some, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by rw [hs2, hc2_l, h3.2.1]; exact ok2)
  rw [hs2, hc2_l, Option.isSome_some, Option.isSome_none, h3.2.1] at h2
  rcases he2 : addKBCRev (W4_Toom4_Square.slice I.c1Hi 63 128) I.c2 C.kc2 (some C.k1) none pool5 with ⟨p2, pool6⟩
  rw [he2] at h2; dsimp only at h2 ⊢; clear he2
  have ha62 := W4_Toom4_Square.alloc_spec 62 pool6 (by rw [h2.2.1]; exact of_decide_eq_true ok1)
  rcases he62 : alloc 62 pool6 with ⟨cs62, pool6a⟩; rw [he62] at ha62; dsimp only at ha62 ⊢; clear he62
  have h1 := W4_Toom4_Square.subGidneyCout0T_stat (W4_Toom4_Square.slice I.r0Hi 62 125) (W4_Toom4_Square.slice I.c1Hi 0 63) cs62 none C.k1
    (hctx.of_count_le fun w => by
      have hiw := hIw w; have hcw := hCw w; have hsl1 := W4_Toom4_Square.count_slice_le I.r0Hi 62 125 w
      have hsl2 := W4_Toom4_Square.count_slice_le I.c1Hi 0 63 w; have h6w := h6.2.2 w; have hr2w := hr2.2 w
      have h5w := h5.2.2 w; have hgw := hg4.2.2 w; have h4w := h4.2.2 w; have h3w := h3.2.2 w
      have h2w := h2.2.2 w; have ha62w := ha62.2.2 w
      simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by rw [hs1b, ha62.1])
  rw [hs1a, hs1b, Option.isSome_none] at h1
  have hr62 := W4_Toom4_Square.release_spec cs62 pool6a
  have hrel1 := W4_Toom4_Square.release1_spec C.k1 (release cs62 pool6a)
  refine ⟨((((((h6.1.append hCX).append h5.1).append h4.1).append h3.1).append h2.1).append h1),
    hc4_131_l, ?_, fun w => ?_⟩
  · dsimp only
    have h62 : 62 ≤ pool6.length := by rw [h2.2.1]; exact of_decide_eq_true ok1
    rw [hrel1.1, hr62.1, ha62.1, ha62.2.1, h2.2.1]; omega
  · have hcw := hCw w; have h6w := h6.2.2 w; have hr2w := hr2.2 w; have h5w := h5.2.2 w
    have hgw := hg4.2.2 w; have h4w := h4.2.2 w; have h3w := h3.2.2 w; have h2w := h2.2.2 w
    have ha62w := ha62.2.2 w; have hr62w := hr62.2 w; have hrel1w := hrel1.2 w
    simp only [List.count_append, List.count_cons, List.count_nil] at hr2w hrel1w hcw ⊢
    omega

private theorem r4_split3 (r4 : List Wire) (hr4 : 3 ≤ r4.length) :
    r4 = r4.headD 0 :: (r4.drop 1).headD 0 :: (r4.drop 2).headD 0 :: r4.drop 3 := by
  rcases r4 with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;> simp at hr4 ⊢

private theorem split_top1 (l : List Wire) (n : Nat) (hl : l.length = n + 1) :
    l = l.take n ++ [(l.drop n).headD 0] := by
  have hd : (l.drop n).length = 1 := by simp [hl]
  rcases he : l.drop n with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · simp [he] at hd
  · have := List.take_append_drop n l; rw [he] at this; simpa using this.symm
  · simp [he] at hd

private theorem split_top2 (l : List Wire) (n : Nat) (hl : l.length = n + 2) :
    l = l.take n ++ [(l.drop n).headD 0, (l.drop (n + 1)).headD 0] := by
  have hd : (l.drop n).length = 2 := by simp [hl]
  rcases he : l.drop n with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · simp [he] at hd
  · simp [he] at hd
  · have h1 := List.take_append_drop n l
    have h2 : l.drop (n + 1) = [b] := by
      have : l.drop (n + 1) = (l.drop n).drop 1 := by rw [List.drop_drop]
      rw [this, he]; rfl
    rw [he] at h1; rw [h2]; simpa using h1.symm
  · simp [he] at hd

private theorem count_eq_zero_of_head_eq {a b : Wire} {l : List Wire} (h : a = b) :
    [a].count b = 1 := by simp [h]

private theorem progStat_X' {U : List Wire} {a : Wire} (ha : a ∈ U) :
    ProgStat U [.X a] ⟨0, 0, 1⟩ := ProgStat.X ha

private def InterpFwdPostR34_Static (U : List Wire) (L : LeafRegs) (pool : Pool)
    (res : Program × InterpRegs × InterpKeptR34 × Pool)
    (cnt : Bool × Counts × InterpKeptShapeR34 × Nat) : Prop :=
  ProgStat U res.1 cnt.2.1 ∧
  InterpRegsLenR34 res.2.1 ∧
  interpKeptShapeR34 res.2.2.1 = cnt.2.2.1 ∧
  res.2.2.2.length = cnt.2.2.2 ∧
  ∀ w, (W4_Toom4_Square.interpRegsWires res.2.1).count w +
    (interpKeptWiresR34 res.2.2.1).count w + res.2.2.2.count w =
    (W4_Toom4_Square.leafRegsWires L).count w + pool.count w

set_option maxHeartbeats 1000000 in
theorem toom4InterpFwdR34_stat {U : List Wire} (y3_0 : Wire) (L : LeafRegs) (pool : Pool)
    (hctx : CtxOK U ([y3_0] ++ W4_Toom4_Square.leafRegsWires L ++ pool)) (hL : W4_Toom4_Square.LeafRegsLen L)
    (hok : (toom4InterpFwdR34Cnt pool.length).1 = true) :
    let res := toom4InterpFwdR34 y3_0 L pool
    let cnt := toom4InterpFwdR34Cnt pool.length
    ProgStat U res.1 cnt.2.1 ∧
    InterpRegsLenR34 res.2.1 ∧
    interpKeptShapeR34 res.2.2.1 = cnt.2.2.1 ∧
    res.2.2.2.length = cnt.2.2.2 ∧
    ∀ w, (W4_Toom4_Square.interpRegsWires res.2.1).count w +
      (interpKeptWiresR34 res.2.2.1).count w + res.2.2.2.count w =
      (W4_Toom4_Square.leafRegsWires L).count w + pool.count w := by
  change InterpFwdPostR34_Static U L pool (toom4InterpFwdR34 y3_0 L pool) (toom4InterpFwdR34Cnt pool.length)
  unfold toom4InterpFwdR34Cnt at hok ⊢
  obtain ⟨_r, hs01⟩ : ∃ z, rsubKBCCnt 132 132 (pool.length - 2) = z := ⟨_, rfl⟩; rw [hs01] at hok ⊢; rcases _r with ⟨ok01, c01, sh01, a01⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs02⟩ : ∃ z, subKBCCnt 133 133 false false (a01 + 1 + 1) = z := ⟨_, rfl⟩; rw [hs02] at hok ⊢; rcases _r with ⟨ok02, c02, sh02, a02⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs03⟩ : ∃ z, subKBCCnt 128 132 false false (a02 - 3) = z := ⟨_, rfl⟩; rw [hs03] at hok ⊢; rcases _r with ⟨ok03, c03, sh03, a03⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs04⟩ : ∃ z, subKBCCnt 128 132 false false (3 + a03 - 1) = z := ⟨_, rfl⟩; rw [hs04] at hok ⊢; rcases _r with ⟨ok04, c04, sh04, a04⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs05⟩ : ∃ z, subKBCCnt 132 132 false false (a04 + 1) = z := ⟨_, rfl⟩; rw [hs05] at hok ⊢; rcases _r with ⟨ok05, c05, sh05, a05⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs06⟩ : ∃ z, subKBCCnt 131 132 false false a05 = z := ⟨_, rfl⟩; rw [hs06] at hok ⊢; rcases _r with ⟨ok06, c06, sh06, a06⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs07⟩ : ∃ z, addKBCCnt 131 134 false false (a06 + 1) = z := ⟨_, rfl⟩; rw [hs07] at hok ⊢; rcases _r with ⟨ok07, c07, sh07, a07⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs08⟩ : ∃ z, addKBCCnt 128 130 false false (a07 - 1) = z := ⟨_, rfl⟩; rw [hs08] at hok ⊢; rcases _r with ⟨ok08, c08, sh08, a08⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs09⟩ : ∃ z, addKBCCnt 125 133 false false (a08 + 1) = z := ⟨_, rfl⟩; rw [hs09] at hok ⊢; rcases _r with ⟨ok09, c09, sh09, a09⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs10⟩ : ∃ z, subKBCCnt 134 134 false false (a09 + 2) = z := ⟨_, rfl⟩; rw [hs10] at hok ⊢; rcases _r with ⟨ok10, c10, sh10, a10⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs11⟩ : ∃ z, addKBCCnt 134 135 false false (a10 - 1) = z := ⟨_, rfl⟩; rw [hs11] at hok ⊢; rcases _r with ⟨ok11, c11, sh11, a11⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs12⟩ : ∃ z, exactDiv2kp1KBCCnt 132 1 (a11 + 1 + 1) = z := ⟨_, rfl⟩; rw [hs12] at hok ⊢; rcases _r with ⟨ok12, c12, sh12, a12⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs13⟩ : ∃ z, addKBCCnt 131 131 false false (a12 + 2) = z := ⟨_, rfl⟩; rw [hs13] at hok ⊢; rcases _r with ⟨ok13, c13, sh13, a13⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs14⟩ : ∃ z, subKBCCnt 128 136 false false (a13 + 1 - 1) = z := ⟨_, rfl⟩; rw [hs14] at hok ⊢; rcases _r with ⟨ok14, c14, sh14, a14⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs15⟩ : ∃ z, subKBCCnt 128 130 false false (a14 + 1 - 3) = z := ⟨_, rfl⟩; rw [hs15] at hok ⊢; rcases _r with ⟨ok15, c15, sh15, a15⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs16⟩ : ∃ z, exactDiv2kp1KBCCnt 133 3 (3 + a15 + 2 + 1) = z := ⟨_, rfl⟩; rw [hs16] at hok ⊢; rcases _r with ⟨ok16, c16, sh16, a16⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs17⟩ : ∃ z, subKBCCnt 129 130 false false (a16 + 4) = z := ⟨_, rfl⟩; rw [hs17] at hok ⊢; rcases _r with ⟨ok17, c17, sh17, a17⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs18⟩ : ∃ z, subKBCCnt 130 132 false false (a17 + 1) = z := ⟨_, rfl⟩; rw [hs18] at hok ⊢; rcases _r with ⟨ok18, c18, sh18, a18⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs19⟩ : ∃ z, rsubKBCCnt 134 134 (a18 - 1 - 4) = z := ⟨_, rfl⟩; rw [hs19] at hok ⊢; rcases _r with ⟨ok19, c19, sh19, a19⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs20⟩ : ∃ z, exactDiv2km1KBCCnt 132 4 (a19 + 1 + 1) = z := ⟨_, rfl⟩; rw [hs20] at hok ⊢; rcases _r with ⟨ok20, c20, sh20, a20⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs21⟩ : ∃ z, subKBCCnt 128 129 false false (a20 + 4) = z := ⟨_, rfl⟩; rw [hs21] at hok ⊢; rcases _r with ⟨ok21, c21, sh21, a21⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨okc0, ok01⟩, ok02⟩, okc3⟩, ok03⟩, okc5⟩, ok04⟩, ok05⟩, ok06⟩, ok07⟩, okc10⟩, ok08⟩, ok09⟩, ok10⟩, okc14⟩, ok11⟩, ok12⟩, ok13⟩, okc18⟩, ok14⟩, okc20⟩, ok15⟩, ok16⟩, ok17⟩, ok18⟩, okc25⟩, okc26⟩, ok19⟩, ok20⟩, ok21⟩ := hok
  obtain ⟨hr0_l, hr1_l, hr2_l, hr3_l, hr4_l, hr5_l, hr6_l⟩ := hL
  unfold toom4InterpFwdR34 exactDiv3KBC exactDiv9KBC exactDiv15KBC
  dsimp (config := { etaStruct := .none }) only
  have hI0 : ∀ w, L.r0Hi.count w + L.r1.count w + L.r2.count w + L.r3.count w + L.r4.count w +
      L.r5.count w + L.r6Hi.count w + pool.count w = (W4_Toom4_Square.leafRegsWires L).count w + pool.count w := fun w => by
    simp only [W4_Toom4_Square.leafRegsWires, List.count_append]
  -- 01
  have hq1 := W4_Toom4_Square.grow_spec L.r2 2 pool (of_decide_eq_true okc0)
  rcases he : grow L.r2 2 pool with ⟨r2_1, p1⟩; rw [he] at hq1; dsimp (config := { etaStruct := .none }) only at hq1 ⊢; clear he
  have h01 := W4_Toom4_Square.rsubKBC_stat L.r1 r2_1 p1
    (hctx.of_count_le fun w => by have := hI0 w; have := hq1.2.2 w; simp only [List.count_append]; omega)
    (by rw [hr1_l, hq1.1, hr2_l, hq1.2.1, hs01]; exact ok01)
  rcases he : rsubKBC L.r1 r2_1 p1 with ⟨q01, k01, p2⟩; rw [he, hr1_l, hq1.1, hr2_l, hq1.2.1, hs01] at h01; dsimp (config := { etaStruct := .none }) only at h01 ⊢; clear he
  have hq3 := W4_Toom4_Square.rshiftRelease_spec r2_1 1 p2 (by omega)
  rcases he : rshiftRelease r2_1 1 p2 with ⟨r2_2, p3⟩; rw [he] at hq3; dsimp (config := { etaStruct := .none }) only at hq3 ⊢; clear he
  have hl_r2_2 : r2_2.length = 131 := by omega
  have hpl_p3 : p3.length = a01 + 1 := by omega
  have hI1 : ∀ w, L.r0Hi.count w + L.r1.count w + r2_2.count w + L.r3.count w + L.r4.count w + L.r5.count w + L.r6Hi.count w +
      (k01.map BankEntry.kc).count w + p3.count w = (W4_Toom4_Square.leafRegsWires L).count w + pool.count w := fun w => by
    have := hI0 w; have := hq1.2.2 w; have := h01.2.2.2 w; have := hq3.2.2 w; omega
  -- 02
  set r4_0 := L.r4.headD 0
  set s4 := (L.r4.drop 1).headD 0
  set r4_2 := (L.r4.drop 2).headD 0
  set r4_133 := L.r4.drop 3 ++ [s4]
  set r3_133 := L.r3.drop 3
  have hr4_sp := r4_split3 L.r4 (by omega)
  have hr4_cnt : ∀ w, [r4_0].count w + [s4].count w + [r4_2].count w + (L.r4.drop 3).count w = L.r4.count w := fun w => by
    conv_rhs => rw [hr4_sp]
    simp only [List.count_cons, List.count_nil, r4_0, s4, r4_2]; omega
  have hl_r4_133 : r4_133.length = 133 := by simp [r4_133, hr4_l]
  have hl_r3_133 : r3_133.length = 133 := by simp [r3_133, hr3_l]
  have hrp4 := W4_Toom4_Square.release1_spec r4_2 p3
  obtain ⟨p4, hp4⟩ : ∃ z, release1 r4_2 p3 = z := ⟨_, rfl⟩; rw [hp4] at hrp4 ⊢; clear hp4
  have hpl_p4 : p4.length = a01 + 1 + 1 := by omega
  have h02 := W4_Toom4_Square.subKBC_stat r3_133 r4_133 none none p4
    (hctx.of_count_le fun w => by
      have := hI1 w; have := hr4_cnt w; have := hrp4.2 w; have := W4_Toom4_Sem.count_drop_le L.r3 3 w
      simp only [W4_Toom4_Square.optL_none, r4_133, r3_133, List.count_append, List.count_nil] at *; omega)
    (by rw [hl_r3_133, hl_r4_133, hpl_p4, Option.isSome_none, hs02]; exact ok02)
  rcases he : subKBC r3_133 r4_133 none none p4 with ⟨q02, k02, p5⟩
  rw [he, hl_r3_133, hl_r4_133, Option.isSome_none, hpl_p4, hs02] at h02; dsimp (config := { etaStruct := .none }) only at h02 ⊢; clear he
  set r4_2s := r4_0 :: r4_133
  have hl_r4_2s : r4_2s.length = 134 := by simp [r4_2s, hl_r4_133]
  have hI2 : ∀ w, L.r0Hi.count w + L.r1.count w + r2_2.count w + L.r3.count w + r4_2s.count w + L.r5.count w + L.r6Hi.count w +
      ((k01.map BankEntry.kc).count w + (k02.map BankEntry.kc).count w) + p5.count w = (W4_Toom4_Square.leafRegsWires L).count w + pool.count w := fun w => by
    have := hI1 w; have := hr4_cnt w; have := hrp4.2 w; have := h02.2.2.2 w
    simp only [r4_2s, r4_133, List.count_cons, List.count_append, List.count_nil] at *; omega
  -- 03
  have ha03 := W4_Toom4_Square.alloc3_spec p5 (by rw [h02.2.2.1]; exact of_decide_eq_true okc3)
  rcases he : alloc3 p5 with ⟨w1, z1, z2, p7⟩; rw [he] at ha03; dsimp (config := { etaStruct := .none }) only at ha03 ⊢; clear he
  have hs03l : (w1 :: z1 :: z2 :: L.r0Hi).length = 128 := by simp [hr0_l]
  have h03 := W4_Toom4_Square.subKBC_stat (w1 :: z1 :: z2 :: L.r0Hi) L.r1 none none p7
    (hctx.of_count_le fun w => by
      have := hI2 w; have := ha03.2 w
      simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by rw [hs03l, hr1_l, ha03.1, h02.2.2.1, Option.isSome_none, hs03]; exact ok03)
  rcases he : subKBC (w1 :: z1 :: z2 :: L.r0Hi) L.r1 none none p7 with ⟨q03b, k03, p8⟩
  rw [he, hs03l, hr1_l, Option.isSome_none, ha03.1, h02.2.2.1, hs03] at h03; dsimp (config := { etaStruct := .none }) only at h03 ⊢; clear he
  have hX03 := progStat_X' (a := w1) (hctx.mem_of_count_le fun w => by
    have := hI2 w; have := ha03.2 w
    have hle : [w1].count w ≤ [w1, z1, z2].count w := (List.singleton_sublist.mpr (by simp)).count_le w
    simp only [List.count_append] at *; omega)
  have hP03 := (hX03.append h03.1).append hX03
  have hr03 := W4_Toom4_Square.release_spec [w1, z1, z2] p8
  obtain ⟨p9, he⟩ : ∃ z, release [w1, z1, z2] p8 = z := ⟨_, rfl⟩; rw [he] at hr03 ⊢; clear he
  have hpl_p9 : p9.length = 3 + a03 := by rw [hr03.1, h03.2.2.1]; rfl
  have hI3 : ∀ w, L.r0Hi.count w + L.r1.count w + r2_2.count w + L.r3.count w + r4_2s.count w + L.r5.count w + L.r6Hi.count w +
      ((k01.map BankEntry.kc).count w + (k02.map BankEntry.kc).count w + (k03.map BankEntry.kc).count w) + p9.count w =
      (W4_Toom4_Square.leafRegsWires L).count w + pool.count w := fun w => by
    have := hI2 w; have := ha03.2 w; have := h03.2.2.2 w; have := hr03.2 w
    simp only [List.count_cons, List.count_nil, List.count_append] at *; omega
  -- 04
  have ha04 := W4_Toom4_Square.alloc1_spec p9 (by rw [hpl_p9]; exact of_decide_eq_true okc5)
  rcases he : alloc1 p9 with ⟨z3, p10⟩; rw [he] at ha04; dsimp (config := { etaStruct := .none }) only at ha04 ⊢; clear he
  have hs04l : (y3_0 :: z3 :: L.r6Hi).length = 128 := by simp [hr6_l]
  have h04 := W4_Toom4_Square.subKBC_stat (y3_0 :: z3 :: L.r6Hi) L.r1 none none p10
    (hctx.of_count_le fun w => by
      have := hI3 w; have := ha04.2 w
      simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by rw [hs04l, hr1_l, ha04.1, hpl_p9, Option.isSome_none, hs04]; exact ok04)
  rcases he : subKBC (y3_0 :: z3 :: L.r6Hi) L.r1 none none p10 with ⟨q04, k04, p11⟩
  rw [he, hs04l, hr1_l, Option.isSome_none, ha04.1, hpl_p9, hs04] at h04; dsimp (config := { etaStruct := .none }) only at h04 ⊢; clear he
  have hr04 := W4_Toom4_Square.release1_spec z3 p11
  obtain ⟨p12, he⟩ : ∃ z, release1 z3 p11 = z := ⟨_, rfl⟩; rw [he] at hr04 ⊢; clear he
  have hpl_p12 : p12.length = a04 + 1 := by omega
  have hI4 : ∀ w, L.r0Hi.count w + L.r1.count w + r2_2.count w + L.r3.count w + r4_2s.count w + L.r5.count w + L.r6Hi.count w +
      ((k01.map BankEntry.kc).count w + (k02.map BankEntry.kc).count w + (k03.map BankEntry.kc).count w + (k04.map BankEntry.kc).count w) + p12.count w =
      (W4_Toom4_Square.leafRegsWires L).count w + pool.count w := fun w => by
    have := hI3 w; have := ha04.2 w; have := h04.2.2.2 w; have := hr04.2 w
    simp only [List.count_cons, List.count_nil, List.count_append] at *; omega
  -- 05
  have hd05 : (L.r5.drop 4).length = 132 := by simp [hr5_l]
  have h05 := W4_Toom4_Square.subKBC_stat L.r1 (L.r5.drop 4) none none p12
    (hctx.of_count_le fun w => by
      have := hI4 w; have := W4_Toom4_Sem.count_drop_le L.r5 4 w
      simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_nil] at *; omega)
    (by rw [hr1_l, hd05, hpl_p12, Option.isSome_none, hs05]; exact ok05)
  rcases he : subKBC L.r1 (L.r5.drop 4) none none p12 with ⟨q05, k05, p13⟩
  rw [he, hr1_l, hd05, Option.isSome_none, hpl_p12, hs05] at h05; dsimp (config := { etaStruct := .none }) only at h05 ⊢; clear he
  -- 06
  have h06 := W4_Toom4_Square.subKBC_stat r2_2 L.r1 none none p13
    (hctx.of_count_le fun w => by
      have := hI4 w; have := h05.2.2.2 w
      simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_nil] at *; omega)
    (by rw [hl_r2_2, hr1_l, h05.2.2.1, Option.isSome_none, hs06]; exact ok06)
  rcases he : subKBC r2_2 L.r1 none none p13 with ⟨q06, k06, p14⟩
  rw [he, hl_r2_2, hr1_l, Option.isSome_none, h05.2.2.1, hs06] at h06; dsimp (config := { etaStruct := .none }) only at h06 ⊢; clear he
  have hq15 := W4_Toom4_Square.shrinkTop_spec L.r1 1 p14 (by omega)
  rcases he : shrinkTop L.r1 1 p14 with ⟨r1_1, p15⟩; rw [he] at hq15; dsimp (config := { etaStruct := .none }) only at hq15 ⊢; clear he
  have hl_r1_1 : r1_1.length = 131 := by omega
  have hpl_p15 : p15.length = a06 + 1 := by omega
  have hI6 : ∀ w, L.r0Hi.count w + r1_1.count w + r2_2.count w + L.r3.count w + r4_2s.count w + L.r5.count w + L.r6Hi.count w +
      ((k01.map BankEntry.kc).count w + (k02.map BankEntry.kc).count w + (k03.map BankEntry.kc).count w +
       (k04.map BankEntry.kc).count w + (k05.map BankEntry.kc).count w + (k06.map BankEntry.kc).count w) + p15.count w =
      (W4_Toom4_Square.leafRegsWires L).count w + pool.count w := fun w => by
    have := hI4 w; have := h05.2.2.2 w; have := h06.2.2.2 w; have := hq15.2.2 w; omega
  -- 07
  have hd07 : (L.r3.drop 2).length = 134 := by simp [hr3_l]
  have h07 := W4_Toom4_Square.addKBC_stat r1_1 (L.r3.drop 2) none none p15
    (hctx.of_count_le fun w => by
      have := hI6 w; have := W4_Toom4_Sem.count_drop_le L.r3 2 w
      simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_nil] at *; omega)
    (by rw [hl_r1_1, hd07, hpl_p15, Option.isSome_none, hs07]; exact ok07)
  rcases he : addKBC r1_1 (L.r3.drop 2) none none p15 with ⟨q07, k07, p16⟩
  rw [he, hl_r1_1, hd07, Option.isSome_none, hpl_p15, hs07] at h07; dsimp (config := { etaStruct := .none }) only at h07 ⊢; clear he
  -- 08
  have ha08 := W4_Toom4_Square.alloc1_spec p16 (by rw [h07.2.2.1]; exact of_decide_eq_true okc10)
  rcases he : alloc1 p16 with ⟨z4, p17⟩; rw [he] at ha08; dsimp (config := { etaStruct := .none }) only at ha08 ⊢; clear he
  have hs08l : (y3_0 :: z4 :: L.r6Hi).length = 128 := by simp [hr6_l]
  have hd08 : (L.r3.drop 6).length = 130 := by simp [hr3_l]
  have h08 := W4_Toom4_Square.addKBC_stat (y3_0 :: z4 :: L.r6Hi) (L.r3.drop 6) none none p17
    (hctx.of_count_le fun w => by
      have := hI6 w; have := h07.2.2.2 w; have := ha08.2 w; have := W4_Toom4_Sem.count_drop_le L.r3 6 w
      simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by rw [hs08l, hd08, ha08.1, h07.2.2.1, Option.isSome_none, hs08]; exact ok08)
  rcases he : addKBC (y3_0 :: z4 :: L.r6Hi) (L.r3.drop 6) none none p17 with ⟨q08, k08, p18⟩
  rw [he, hs08l, hd08, Option.isSome_none, ha08.1, h07.2.2.1, hs08] at h08; dsimp (config := { etaStruct := .none }) only at h08 ⊢; clear he
  have hr08 := W4_Toom4_Square.release1_spec z4 p18
  obtain ⟨p19, he⟩ : ∃ z, release1 z4 p18 = z := ⟨_, rfl⟩; rw [he] at hr08 ⊢; clear he
  have hpl_p19 : p19.length = a08 + 1 := by omega
  -- 09 (NO alloc3!)
  have h09 := W4_Toom4_Square.addKBC_stat L.r0Hi (L.r3.drop 3) none none p19
    (hctx.of_count_le fun w => by
      have := hI6 w; have := h07.2.2.2 w; have := ha08.2 w; have := h08.2.2.2 w; have := hr08.2 w
      have := W4_Toom4_Sem.count_drop_le L.r3 3 w
      simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by rw [hr0_l, hl_r3_133, hpl_p19, Option.isSome_none, hs09]; exact ok09)
  rcases he : addKBC L.r0Hi (L.r3.drop 3) none none p19 with ⟨q09, k09, p22⟩
  rw [he, hr0_l, hl_r3_133, Option.isSome_none, hpl_p19, hs09] at h09; dsimp (config := { etaStruct := .none }) only at h09 ⊢; clear he
  have hq23 := W4_Toom4_Square.rshiftRelease_spec L.r3 2 p22 (by omega)
  rcases he : rshiftRelease L.r3 2 p22 with ⟨r3_1, p23⟩; rw [he] at hq23; dsimp (config := { etaStruct := .none }) only at hq23 ⊢; clear he
  have hl_r3_1 : r3_1.length = 134 := by omega
  have hpl_p23 : p23.length = a09 + 2 := by omega
  have hI9 : ∀ w, L.r0Hi.count w + r1_1.count w + r2_2.count w + r3_1.count w + r4_2s.count w + L.r5.count w + L.r6Hi.count w +
      ((k01.map BankEntry.kc).count w + (k02.map BankEntry.kc).count w + (k03.map BankEntry.kc).count w +
       (k04.map BankEntry.kc).count w + (k05.map BankEntry.kc).count w + (k06.map BankEntry.kc).count w +
       (k07.map BankEntry.kc).count w + (k08.map BankEntry.kc).count w + (k09.map BankEntry.kc).count w) + p23.count w =
      (W4_Toom4_Square.leafRegsWires L).count w + pool.count w := fun w => by
    have := hI6 w; have := h07.2.2.2 w; have := ha08.2 w; have := h08.2.2.2 w; have := hr08.2 w
    have := h09.2.2.2 w; have := hq23.2.2 w; simp only [List.count_cons, List.count_nil] at *; omega
  -- 10
  have hd10 : (L.r5.drop 2).length = 134 := by simp [hr5_l]
  have h10 := W4_Toom4_Square.subKBC_stat r3_1 (L.r5.drop 2) none none p23
    (hctx.of_count_le fun w => by
      have := hI9 w; have := W4_Toom4_Sem.count_drop_le L.r5 2 w
      simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_nil] at *; omega)
    (by rw [hl_r3_1, hd10, hpl_p23, Option.isSome_none, hs10]; exact ok10)
  rcases he : subKBC r3_1 (L.r5.drop 2) none none p23 with ⟨q10, k10, p24⟩
  rw [he, hl_r3_1, hd10, Option.isSome_none, hpl_p23, hs10] at h10; dsimp (config := { etaStruct := .none }) only at h10 ⊢; clear he
  -- 11
  have hq25 := W4_Toom4_Square.lshiftAlloc_spec r3_1 1 p24 (by rw [h10.2.2.1]; exact of_decide_eq_true okc14)
  rcases he : lshiftAlloc r3_1 1 p24 with ⟨r3_2, p25⟩; rw [he] at hq25; dsimp (config := { etaStruct := .none }) only at hq25 ⊢; clear he
  have hl_r3_2 : r3_2.length = 135 := by omega
  have hpl_p25 : p25.length = a10 - 1 := by omega
  have h11 := W4_Toom4_Square.addKBC_stat r4_2s r3_2 none none p25
    (hctx.of_count_le fun w => by
      have := hI9 w; have := h10.2.2.2 w; have := hq25.2.2 w
      simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_nil] at *; omega)
    (by rw [hl_r4_2s, hl_r3_2, hpl_p25, Option.isSome_none, hs11]; exact ok11)
  rcases he : addKBC r4_2s r3_2 none none p25 with ⟨q11, k11, p26⟩
  rw [he, hl_r4_2s, hl_r3_2, Option.isSome_none, hpl_p25, hs11] at h11; dsimp (config := { etaStruct := .none }) only at h11 ⊢; clear he
  have hq27 := W4_Toom4_Square.rshiftRelease_spec r3_2 1 p26 (by omega)
  rcases he : rshiftRelease r3_2 1 p26 with ⟨r3_3, p27⟩; rw [he] at hq27; dsimp (config := { etaStruct := .none }) only at hq27 ⊢; clear he
  have hl_r3_3 : r3_3.length = 134 := by omega
  have hI11 : ∀ w, L.r0Hi.count w + r1_1.count w + r2_2.count w + r3_3.count w + r4_2s.count w + L.r5.count w + L.r6Hi.count w +
      ((k01.map BankEntry.kc).count w + (k02.map BankEntry.kc).count w + (k03.map BankEntry.kc).count w +
       (k04.map BankEntry.kc).count w + (k05.map BankEntry.kc).count w + (k06.map BankEntry.kc).count w +
       (k07.map BankEntry.kc).count w + (k08.map BankEntry.kc).count w + (k09.map BankEntry.kc).count w +
       (k10.map BankEntry.kc).count w + (k11.map BankEntry.kc).count w) + p27.count w =
      (W4_Toom4_Square.leafRegsWires L).count w + pool.count w := fun w => by
    have := hI9 w; have := h10.2.2.2 w; have := hq25.2.2 w; have := h11.2.2.2 w; have := hq27.2.2 w; omega
  set b132 := (r3_3.drop 132).headD 0
  set b133 := (r3_3.drop 133).headD 0
  set r3_132 := r3_3.take 132
  have hr3_3_sp := split_top2 r3_3 132 hl_r3_3
  have hr3_3_cnt : ∀ w, r3_132.count w + [b132].count w + [b133].count w = r3_3.count w := fun w => by
    conv_rhs => rw [hr3_3_sp]
    simp only [r3_132, b132, b133, List.count_append, List.count_cons, List.count_nil, Nat.add_zero]
    rw [show 132 + 1 = 133 by rfl]; omega
  have hq11s : ProgStat U [.CX b132 b133] ⟨0, 0, 1⟩ :=
    progStat_CX'
      (hctx.mem_of_count_le fun w => by have := hI11 w; have := hr3_3_cnt w; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega)
      (hctx.mem_of_count_le fun w => by have := hI11 w; have := hr3_3_cnt w; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega)
      (hctx.ne_of_count_le fun w => by have := hI11 w; have := hr3_3_cnt w; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega)
  have hrp28 := W4_Toom4_Square.release1_spec b133 p27
  obtain ⟨p28, he⟩ : ∃ z, release1 b133 p27 = z := ⟨_, rfl⟩; rw [he] at hrp28 ⊢; clear he
  have hpl_p28 : p28.length = a11 + 1 + 1 := by omega
  have hl_r3_132 : r3_132.length = 132 := by simp [r3_132, hl_r3_3]
  -- 12
  have h12 := W4_Toom4_Square.exactDiv2kp1KBC_stat r3_132 1 p28
    (hctx.of_count_le fun w => by have := hI11 w; have := hr3_3_cnt w; have := hrp28.2 w; simp only [List.count_append]; omega)
    (le_refl 1) (by rw [hl_r3_132, hpl_p28, hs12]; exact ok12)
  rcases he : exactDiv2kp1KBC r3_132 1 p28 with ⟨q12a, k12, p29⟩
  rw [he, hl_r3_132, hpl_p28, hs12] at h12; dsimp (config := { etaStruct := .none }) only at h12 ⊢; clear he
  set b130 := (r3_132.drop 130).headD 0
  set b131 := (r3_132.drop 131).headD 0
  set r3_131 := r3_132.take 131
  have hr3_132_sp := split_top2 r3_132 130 hl_r3_132
  have hr3_132_cnt : ∀ w, (r3_132.take 130).count w + [b130].count w + [b131].count w = r3_132.count w := fun w => by
    conv_rhs => rw [hr3_132_sp]
    simp only [b130, b131, List.count_append, List.count_cons, List.count_nil, Nat.add_zero]
    rw [show 130 + 1 = 131 by rfl]; omega
  have hr3_131_cnt : ∀ w, r3_131.count w + [b131].count w = r3_132.count w := fun w => by
    have := split_top1 r3_132 131 hl_r3_132
    conv_rhs => rw [this]
    simp only [r3_131, b131, List.count_append, List.count_cons, List.count_nil]
  have hl_r3_131 : r3_131.length = 131 := by simp [r3_131, hl_r3_132]
  have hI12a : ∀ w, r3_132.count w + [b132].count w + p29.count w ≤ (W4_Toom4_Square.leafRegsWires L).count w + pool.count w := fun w => by
    have := hI11 w; have := hr3_3_cnt w; have := hrp28.2 w; have := h12.2.2.2 w; omega
  have hq12s : ProgStat U [.CX b131 b132, .CX b130 b131] ⟨0, 0, 2⟩ := by
    have hcx1 : ProgStat U [.CX b131 b132] ⟨0, 0, 1⟩ := progStat_CX'
      (hctx.mem_of_count_le fun w => by have := hI12a w; have := hr3_132_cnt w; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega)
      (hctx.mem_of_count_le fun w => by have := hI12a w; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega)
      (hctx.ne_of_count_le fun w => by have := hI12a w; have := hr3_132_cnt w; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega)
    have hcx2 : ProgStat U [.CX b130 b131] ⟨0, 0, 1⟩ := progStat_CX'
      (hctx.mem_of_count_le fun w => by have := hI12a w; have := hr3_132_cnt w; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega)
      (hctx.mem_of_count_le fun w => by have := hI12a w; have := hr3_132_cnt w; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega)
      (hctx.ne_of_count_le fun w => by have := hI12a w; have := hr3_132_cnt w; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega)
    exact hcx1.append hcx2
  have hrp30 := W4_Toom4_Square.release_spec [b132, b131] p29
  obtain ⟨p30, he⟩ : ∃ z, release [b132, b131] p29 = z := ⟨_, rfl⟩; rw [he] at hrp30 ⊢; clear he
  have hpl_p30 : p30.length = a12 + 2 := by rw [hrp30.1, h12.2.2.1]; simp; omega
  have hI12 : ∀ w, L.r0Hi.count w + r1_1.count w + r2_2.count w + r3_131.count w + r4_2s.count w + L.r5.count w + L.r6Hi.count w +
      ((k01.map BankEntry.kc).count w + (k02.map BankEntry.kc).count w + (k03.map BankEntry.kc).count w +
       (k04.map BankEntry.kc).count w + (k05.map BankEntry.kc).count w + (k06.map BankEntry.kc).count w +
       (k07.map BankEntry.kc).count w + (k08.map BankEntry.kc).count w + (k09.map BankEntry.kc).count w +
       (k10.map BankEntry.kc).count w + (k11.map BankEntry.kc).count w + (k12.map BankEntry.kc).count w) + p30.count w =
      (W4_Toom4_Square.leafRegsWires L).count w + pool.count w := fun w => by
    have := hI11 w; have := hr3_3_cnt w; have := hrp28.2 w; have := h12.2.2.2 w; have := hr3_131_cnt w; have := hrp30.2 w
    simp only [List.count_cons, List.count_nil] at *; omega
  -- 13
  have h13 := W4_Toom4_Square.addKBC_stat r3_131 r1_1 none none p30
    (hctx.of_count_le fun w => by have := hI12 w; simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_nil]; omega)
    (by rw [hl_r3_131, hl_r1_1, hpl_p30, Option.isSome_none, hs13]; exact ok13)
  rcases he : addKBC r3_131 r1_1 none none p30 with ⟨q13, k13, p31⟩
  rw [he, hl_r3_131, hl_r1_1, Option.isSome_none, hpl_p30, hs13] at h13; dsimp (config := { etaStruct := .none }) only at h13 ⊢; clear he
  have hq32 := W4_Toom4_Square.shrinkTop_spec r1_1 1 p31 (by omega)
  rcases he : shrinkTop r1_1 1 p31 with ⟨r1_2, p32⟩; rw [he] at hq32; dsimp (config := { etaStruct := .none }) only at hq32 ⊢; clear he
  have hl_r1_2 : r1_2.length = 130 := by omega
  have hpl_p32 : p32.length = a13 + 1 := by omega
  have hI13 : ∀ w, L.r0Hi.count w + r1_2.count w + r2_2.count w + r3_131.count w + r4_2s.count w + L.r5.count w + L.r6Hi.count w +
      ((k01.map BankEntry.kc).count w + (k02.map BankEntry.kc).count w + (k03.map BankEntry.kc).count w +
       (k04.map BankEntry.kc).count w + (k05.map BankEntry.kc).count w + (k06.map BankEntry.kc).count w +
       (k07.map BankEntry.kc).count w + (k08.map BankEntry.kc).count w + (k09.map BankEntry.kc).count w +
       (k10.map BankEntry.kc).count w + (k11.map BankEntry.kc).count w + (k12.map BankEntry.kc).count w +
       (k13.map BankEntry.kc).count w) + p32.count w =
      (W4_Toom4_Square.leafRegsWires L).count w + pool.count w := fun w => by
    have := hI12 w; have := h13.2.2.2 w; have := hq32.2.2 w; omega
  -- 14
  have ha14 := W4_Toom4_Square.alloc1_spec p32 (by rw [hpl_p32]; exact of_decide_eq_true okc18)
  rcases he : alloc1 p32 with ⟨z7, p33⟩; rw [he] at ha14; dsimp (config := { etaStruct := .none }) only at ha14 ⊢; clear he
  have hs14l : (y3_0 :: z7 :: L.r6Hi).length = 128 := by simp [hr6_l]
  have h14 := W4_Toom4_Square.subKBC_stat (y3_0 :: z7 :: L.r6Hi) L.r5 none none p33
    (hctx.of_count_le fun w => by
      have := hI13 w; have := ha14.2 w
      simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by rw [hs14l, hr5_l, ha14.1, hpl_p32, Option.isSome_none, hs14]; exact ok14)
  rcases he : subKBC (y3_0 :: z7 :: L.r6Hi) L.r5 none none p33 with ⟨q14, k14, p34⟩
  rw [he, hs14l, hr5_l, Option.isSome_none, ha14.1, hpl_p32, hs14] at h14; dsimp (config := { etaStruct := .none }) only at h14 ⊢; clear he
  have hr14 := W4_Toom4_Square.release1_spec z7 p34
  obtain ⟨p35, he⟩ : ∃ z, release1 z7 p34 = z := ⟨_, rfl⟩; rw [he] at hr14 ⊢; clear he
  have hpl_p35 : p35.length = a14 + 1 := by omega
  -- 15
  have ha15 := W4_Toom4_Square.alloc3_spec p35 (by rw [hpl_p35]; exact of_decide_eq_true okc20)
  rcases he : alloc3 p35 with ⟨w1c, z8, z9, p36⟩; rw [he] at ha15; dsimp (config := { etaStruct := .none }) only at ha15 ⊢; clear he
  have hs15l : (w1c :: z8 :: z9 :: L.r0Hi).length = 128 := by simp [hr0_l]
  have hd15 : (L.r5.drop 6).length = 130 := by simp [hr5_l]
  have h15 := W4_Toom4_Square.subKBC_stat (w1c :: z8 :: z9 :: L.r0Hi) (L.r5.drop 6) none none p36
    (hctx.of_count_le fun w => by
      have := hI13 w; have := ha14.2 w; have := h14.2.2.2 w; have := hr14.2 w; have := ha15.2 w
      have := W4_Toom4_Sem.count_drop_le L.r5 6 w
      simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by rw [hs15l, hd15, ha15.1, hpl_p35, Option.isSome_none, hs15]; exact ok15)
  rcases he : subKBC (w1c :: z8 :: z9 :: L.r0Hi) (L.r5.drop 6) none none p36 with ⟨q15b, k15, p37⟩
  rw [he, hs15l, hd15, Option.isSome_none, ha15.1, hpl_p35, hs15] at h15; dsimp (config := { etaStruct := .none }) only at h15 ⊢; clear he
  have hX15 := progStat_X' (a := w1c) (hctx.mem_of_count_le fun w => by
    have := hI13 w; have := ha14.2 w; have := h14.2.2.2 w; have := hr14.2 w; have := ha15.2 w
    have hle : [w1c].count w ≤ [w1c, z8, z9].count w := (List.singleton_sublist.mpr (by simp)).count_le w
    simp only [List.count_append] at *; omega)
  have hP15 := (hX15.append h15.1).append hX15
  have hr15 := W4_Toom4_Square.release_spec [w1c, z8, z9] p37
  obtain ⟨p38, he⟩ : ∃ z, release [w1c, z8, z9] p37 = z := ⟨_, rfl⟩; rw [he] at hr15 ⊢; clear he
  have hpl_p38 : p38.length = 3 + a15 := by rw [hr15.1, h15.2.2.1]; rfl
  have hq39 := W4_Toom4_Square.rshiftRelease_spec L.r5 2 p38 (by omega)
  rcases he : rshiftRelease L.r5 2 p38 with ⟨r5_1, p39⟩; rw [he] at hq39; dsimp (config := { etaStruct := .none }) only at hq39 ⊢; clear he
  have hq40 := W4_Toom4_Square.shrinkTop_spec r5_1 1 p39 (by omega)
  rcases he : shrinkTop r5_1 1 p39 with ⟨r5_2, p40⟩; rw [he] at hq40; dsimp (config := { etaStruct := .none }) only at hq40 ⊢; clear he
  have hl_r5_2 : r5_2.length = 133 := by omega
  have hpl_p40 : p40.length = 3 + a15 + 2 + 1 := by omega
  -- 16
  have h16 := W4_Toom4_Square.exactDiv2kp1KBC_stat r5_2 3 p40
    (hctx.of_count_le fun w => by
      have := hI13 w; have := ha14.2 w; have := h14.2.2.2 w; have := hr14.2 w
      have := ha15.2 w; have := h15.2.2.2 w; have := hr15.2 w; have := hq39.2.2 w; have := hq40.2.2 w
      simp only [List.count_cons, List.count_nil, List.count_append] at *; omega)
    (by omega) (by rw [hl_r5_2, hpl_p40, hs16]; exact ok16)
  rcases he : exactDiv2kp1KBC r5_2 3 p40 with ⟨q16, k16, p41⟩
  rw [he, hl_r5_2, hpl_p40, hs16] at h16; dsimp (config := { etaStruct := .none }) only at h16 ⊢; clear he
  have hq42 := W4_Toom4_Square.shrinkTop_spec r5_2 4 p41 (by omega)
  rcases he : shrinkTop r5_2 4 p41 with ⟨r5_3, p42⟩; rw [he] at hq42; dsimp (config := { etaStruct := .none }) only at hq42 ⊢; clear he
  have hl_r5_3 : r5_3.length = 129 := by omega
  have hpl_p42 : p42.length = a16 + 4 := by omega
  have hI16 : ∀ w, L.r0Hi.count w + r1_2.count w + r2_2.count w + r3_131.count w + r4_2s.count w + r5_3.count w + L.r6Hi.count w +
      ((k01.map BankEntry.kc).count w + (k02.map BankEntry.kc).count w + (k03.map BankEntry.kc).count w +
       (k04.map BankEntry.kc).count w + (k05.map BankEntry.kc).count w + (k06.map BankEntry.kc).count w +
       (k07.map BankEntry.kc).count w + (k08.map BankEntry.kc).count w + (k09.map BankEntry.kc).count w +
       (k10.map BankEntry.kc).count w + (k11.map BankEntry.kc).count w + (k12.map BankEntry.kc).count w +
       (k13.map BankEntry.kc).count w + (k14.map BankEntry.kc).count w + (k15.map BankEntry.kc).count w +
       (k16.map BankEntry.kc).count w) + p42.count w =
      (W4_Toom4_Square.leafRegsWires L).count w + pool.count w := fun w => by
    have c1 := hI13 w; have c2 := ha14.2 w; have c3 := h14.2.2.2 w; have c4 := hr14.2 w; have c5 := ha15.2 w
    have c6 := h15.2.2.2 w; have c7 := hr15.2 w; have c8 := hq39.2.2 w; have c9 := hq40.2.2 w; have c10 := h16.2.2.2 w; have c11 := hq42.2.2 w
    simp only [List.count_cons, List.count_nil, List.count_append] at c2 c4 c5 c7; linarith only [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11]
  -- 17
  have hd17 : (r2_2.drop 1).length = 130 := by simp [hl_r2_2]
  have h17 := W4_Toom4_Square.subKBC_stat r5_3 (r2_2.drop 1) none none p42
    (hctx.of_count_le fun w => by
      have := hI16 w; have := W4_Toom4_Sem.count_drop_le r2_2 1 w
      simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_nil] at *; omega)
    (by rw [hl_r5_3, hd17, hpl_p42, Option.isSome_none, hs17]; exact ok17)
  rcases he : subKBC r5_3 (r2_2.drop 1) none none p42 with ⟨q17, k17, p43⟩
  rw [he, hl_r5_3, hd17, Option.isSome_none, hpl_p42, hs17] at h17; dsimp (config := { etaStruct := .none }) only at h17 ⊢; clear he
  have hq44 := W4_Toom4_Square.shrinkTop_spec r2_2 1 p43 (by omega)
  rcases he : shrinkTop r2_2 1 p43 with ⟨r2_3, p44⟩; rw [he] at hq44; dsimp (config := { etaStruct := .none }) only at hq44 ⊢; clear he
  have hl_r2_3 : r2_3.length = 130 := by omega
  have hpl_p44 : p44.length = a17 + 1 := by omega
  -- 18
  have hd18 : (r4_2s.drop 2).length = 132 := by simp [hl_r4_2s]
  have h18 := W4_Toom4_Square.subKBC_stat r2_3 (r4_2s.drop 2) none none p44
    (hctx.of_count_le fun w => by
      have := hI16 w; have := h17.2.2.2 w; have := hq44.2.2 w; have := W4_Toom4_Sem.count_drop_le r4_2s 2 w
      simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_nil] at *; omega)
    (by rw [hl_r2_3, hd18, hpl_p44, Option.isSome_none, hs18]; exact ok18)
  rcases he : subKBC r2_3 (r4_2s.drop 2) none none p44 with ⟨q18, k18, p45⟩
  rw [he, hl_r2_3, hd18, Option.isSome_none, hpl_p44, hs18] at h18; dsimp (config := { etaStruct := .none }) only at h18 ⊢; clear he
  -- 19
  have hq46 := W4_Toom4_Square.lshiftAlloc_spec r5_3 1 p45 (by rw [h18.2.2.1]; exact of_decide_eq_true okc25)
  rcases he : lshiftAlloc r5_3 1 p45 with ⟨r5_4, p46⟩; rw [he] at hq46; dsimp (config := { etaStruct := .none }) only at hq46 ⊢; clear he
  have hq47 := W4_Toom4_Square.grow_spec r5_4 4 p46 (by rw [hq46.2.1, h18.2.2.1]; exact of_decide_eq_true okc26)
  rcases he : grow r5_4 4 p46 with ⟨r5_5, p47⟩; rw [he] at hq47; dsimp (config := { etaStruct := .none }) only at hq47 ⊢; clear he
  have hl_r5_5 : r5_5.length = 134 := by omega
  have hpl_p47 : p47.length = a18 - 1 - 4 := by omega
  have h19 := W4_Toom4_Square.rsubKBC_stat r4_2s r5_5 p47
    (hctx.of_count_le fun w => by
      have := hI16 w; have := h17.2.2.2 w; have := hq44.2.2 w; have := h18.2.2.2 w; have := hq46.2.2 w; have := hq47.2.2 w
      simp only [List.count_append] at *; omega)
    (by rw [hl_r4_2s, hl_r5_5, hpl_p47, hs19]; exact ok19)
  rcases he : rsubKBC r4_2s r5_5 p47 with ⟨q19, k19, p48⟩
  rw [he, hl_r4_2s, hl_r5_5, hpl_p47, hs19] at h19; dsimp (config := { etaStruct := .none }) only at h19 ⊢; clear he
  have hq49 := W4_Toom4_Square.rshiftRelease_spec r5_5 1 p48 (by omega)
  rcases he : rshiftRelease r5_5 1 p48 with ⟨r5_6, p49⟩; rw [he] at hq49; dsimp (config := { etaStruct := .none }) only at hq49 ⊢; clear he
  have hq50 := W4_Toom4_Square.shrinkTop_spec r5_6 1 p49 (by omega)
  rcases he : shrinkTop r5_6 1 p49 with ⟨r5_7, p50⟩; rw [he] at hq50; dsimp (config := { etaStruct := .none }) only at hq50 ⊢; clear he
  have hl_r5_7 : r5_7.length = 132 := by omega
  have hpl_p50 : p50.length = a19 + 1 + 1 := by omega
  -- 20
  have h20 := W4_Toom4_Square.exactDiv2km1KBC_stat r5_7 4 p50
    (hctx.of_count_le fun w => by
      have := hI16 w; have := h17.2.2.2 w; have := hq44.2.2 w; have := h18.2.2.2 w
      have := hq46.2.2 w; have := hq47.2.2 w; have := h19.2.2.2 w; have := hq49.2.2 w; have := hq50.2.2 w
      simp only [List.count_append] at *; omega)
    (by omega) (by rw [hl_r5_7, hpl_p50, hs20]; exact ok20)
  rcases he : exactDiv2km1KBC r5_7 4 p50 with ⟨q20, k20, p51⟩
  rw [he, hl_r5_7, hpl_p50, hs20] at h20; dsimp (config := { etaStruct := .none }) only at h20 ⊢; clear he
  have hq52 := W4_Toom4_Square.shrinkTop_spec r5_7 4 p51 (by omega)
  rcases he : shrinkTop r5_7 4 p51 with ⟨r5_8, p52⟩; rw [he] at hq52; dsimp (config := { etaStruct := .none }) only at hq52 ⊢; clear he
  have hl_r5_8 : r5_8.length = 128 := by omega
  have hpl_p52 : p52.length = a20 + 4 := by omega
  -- 21
  have hd21 : (r4_2s.drop 5).length = 129 := by simp [hl_r4_2s]
  have h21 := W4_Toom4_Square.subKBC_stat r5_8 (r4_2s.drop 5) none none p52
    (hctx.of_count_le fun w => by
      have := hI16 w; have := h17.2.2.2 w; have := hq44.2.2 w; have := h18.2.2.2 w; have := hq46.2.2 w
      have := hq47.2.2 w; have := h19.2.2.2 w; have := hq49.2.2 w; have := hq50.2.2 w
      have := h20.2.2.2 w; have := hq52.2.2 w; have := W4_Toom4_Sem.count_drop_le r4_2s 5 w
      simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_nil] at *; omega)
    (by rw [hl_r5_8, hd21, hpl_p52, Option.isSome_none, hs21]; exact ok21)
  rcases he : subKBC r5_8 (r4_2s.drop 5) none none p52 with ⟨q21, k21, p53⟩
  rw [he, hl_r5_8, hd21, Option.isSome_none, hpl_p52, hs21] at h21; dsimp (config := { etaStruct := .none }) only at h21 ⊢; clear he
  have hq54 := W4_Toom4_Square.shrinkTop_spec r4_2s 5 p53 (by omega)
  rcases he : shrinkTop r4_2s 5 p53 with ⟨r4_3, p54⟩; rw [he] at hq54; dsimp (config := { etaStruct := .none }) only at hq54 ⊢; clear he
  have hq55 := W4_Toom4_Square.rshiftRelease_spec r4_3 1 p54 (by omega)
  rcases he : rshiftRelease r4_3 1 p54 with ⟨r4_4, p55⟩; rw [he] at hq55; dsimp (config := { etaStruct := .none }) only at hq55 ⊢; clear he
  dsimp only [InterpFwdPostR34_Static, InterpRegsLenR34]
  refine ⟨(((((((((((((((((((((h01.1.append h02.1).append hP03).append h04.1).append h05.1).append h06.1).append
    h07.1).append h08.1).append h09.1).append h10.1).append h11.1).append hq11s).append h12.1).append hq12s).append
    h13.1).append h14.1).append hP15).append h16.1).append h17.1).append h18.1).append h19.1).append h20.1).append h21.1,
    ⟨hr0_l, by omega, hl_r1_2, hl_r2_3, hl_r3_131, hl_r5_8, hr6_l⟩,
    ?_, by omega, fun w => ?_⟩
  · simp only [interpKeptShapeR34, W4_Toom4_L2.bkShL2, h01.2.1, h02.2.1, h03.2.1, h04.2.1, h05.2.1, h06.2.1,
      h07.2.1, h08.2.1, h09.2.1, h10.2.1, h11.2.1, h12.2.1, h13.2.1, h14.2.1, h15.2.1, h16.2.1,
      h17.2.1, h18.2.1, h19.2.1, h20.2.1, h21.2.1]
  · have c1 := hI16 w; have c2 := h17.2.2.2 w; have c3 := hq44.2.2 w; have c4 := h18.2.2.2 w; have c5 := hq46.2.2 w
    have c6 := hq47.2.2 w; have c7 := h19.2.2.2 w; have c8 := hq49.2.2 w; have c9 := hq50.2.2 w; have c10 := h20.2.2.2 w
    have c11 := hq52.2.2 w; have c12 := h21.2.2.2 w; have c13 := hq54.2.2 w; have c14 := hq55.2.2 w
    simp only [W4_Toom4_Square.interpRegsWires, interpKeptWiresR34, keptWires, List.count_append]
    linarith only [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14]

private def InterpRevPostR34_Static (U : List Wire) (I : InterpRegs) (K : InterpKeptR34) (pool : Pool)
    (res : Program × LeafRegs × Pool) (cnt : Bool × Counts × Nat) : Prop :=
  ProgStat U res.1 cnt.2.1 ∧
  W4_Toom4_Square.LeafRegsLen res.2.1 ∧
  res.2.2.length = cnt.2.2 ∧
  ∀ w, (W4_Toom4_Square.leafRegsWires res.2.1).count w + res.2.2.count w =
    (W4_Toom4_Square.interpRegsWires I).count w + (interpKeptWiresR34 K).count w + pool.count w

set_option maxHeartbeats 2000000 in
theorem toom4InterpRevR34_stat {U : List Wire} (y3_0 : Wire) (I : InterpRegs) (K : InterpKeptR34) (pool : Pool)
    (hctx : CtxOK U ([y3_0] ++ W4_Toom4_Square.interpRegsWires I ++ interpKeptWiresR34 K ++ pool))
    (hI : InterpRegsLenR34 I)
    (hok : (toom4InterpRevR34Cnt (interpKeptShapeR34 K) pool.length).1 = true) :
    let res := toom4InterpRevR34 y3_0 I K pool
    let cnt := toom4InterpRevR34Cnt (interpKeptShapeR34 K) pool.length
    ProgStat U res.1 cnt.2.1 ∧
    W4_Toom4_Square.LeafRegsLen res.2.1 ∧
    res.2.2.length = cnt.2.2 ∧
    ∀ w, (W4_Toom4_Square.leafRegsWires res.2.1).count w + res.2.2.count w =
      (W4_Toom4_Square.interpRegsWires I).count w + (interpKeptWiresR34 K).count w + pool.count w := by
  change InterpRevPostR34_Static U I K pool (toom4InterpRevR34 y3_0 I K pool) (toom4InterpRevR34Cnt (interpKeptShapeR34 K) pool.length)
  unfold toom4InterpRevR34Cnt interpKeptShapeR34 W4_Toom4_L2.bkShL2 at hok ⊢
  dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs21⟩ : ∃ z, subKBCRevCnt 128 129 (K.k21.map (fun e => (e.pos, e.bsz))) false false (pool.length - 1 - 5) = z := ⟨_, rfl⟩; rw [hs21] at hok ⊢; rcases _r with ⟨ok21, c21, a21⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs20⟩ : ∃ z, exactMul2km1KBCCnt 132 4 (K.k20.map (fun e => (e.pos, e.bsz))) (a21 - 4) = z := ⟨_, rfl⟩; rw [hs20] at hok ⊢; rcases _r with ⟨ok20, c20, a20⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs19⟩ : ∃ z, rsubKBCRevCnt 134 134 (K.k19.map (fun e => (e.pos, e.bsz))) (a20 - 1 - 1) = z := ⟨_, rfl⟩; rw [hs19] at hok ⊢; rcases _r with ⟨ok19, c19, a19⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs18⟩ : ∃ z, subKBCRevCnt 130 132 (K.k18.map (fun e => (e.pos, e.bsz))) false false (a19 + 4 + 1) = z := ⟨_, rfl⟩; rw [hs18] at hok ⊢; rcases _r with ⟨ok18, c18, a18⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs17⟩ : ∃ z, subKBCRevCnt 129 130 (K.k17.map (fun e => (e.pos, e.bsz))) false false (a18 - 1) = z := ⟨_, rfl⟩; rw [hs17] at hok ⊢; rcases _r with ⟨ok17, c17, a17⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs16⟩ : ∃ z, exactMul2kp1KBCCnt 133 3 (K.k16.map (fun e => (e.pos, e.bsz))) (a17 - 4) = z := ⟨_, rfl⟩; rw [hs16] at hok ⊢; rcases _r with ⟨ok16, c16, a16⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs15⟩ : ∃ z, subKBCRevCnt 128 130 (K.k15.map (fun e => (e.pos, e.bsz))) false false (a16 - 1 - 2 - 3) = z := ⟨_, rfl⟩; rw [hs15] at hok ⊢; rcases _r with ⟨ok15, c15, a15⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs14⟩ : ∃ z, subKBCRevCnt 128 136 (K.k14.map (fun e => (e.pos, e.bsz))) false false (3 + a15 - 1) = z := ⟨_, rfl⟩; rw [hs14] at hok ⊢; rcases _r with ⟨ok14, c14, a14⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs13⟩ : ∃ z, addKBCRevCnt 131 131 (K.k13.map (fun e => (e.pos, e.bsz))) false false (a14 + 1 - 1) = z := ⟨_, rfl⟩; rw [hs13] at hok ⊢; rcases _r with ⟨ok13, c13, a13⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs12⟩ : ∃ z, exactMul2kp1KBCCnt 132 1 (K.k12.map (fun e => (e.pos, e.bsz))) (a13 - 2) = z := ⟨_, rfl⟩; rw [hs12] at hok ⊢; rcases _r with ⟨ok12, c12, a12⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs11⟩ : ∃ z, addKBCRevCnt 134 135 (K.k11.map (fun e => (e.pos, e.bsz))) false false (a12 - 1 - 1) = z := ⟨_, rfl⟩; rw [hs11] at hok ⊢; rcases _r with ⟨ok11, c11, a11⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs10⟩ : ∃ z, subKBCRevCnt 134 134 (K.k10.map (fun e => (e.pos, e.bsz))) false false (a11 + 1) = z := ⟨_, rfl⟩; rw [hs10] at hok ⊢; rcases _r with ⟨ok10, c10, a10⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs09⟩ : ∃ z, addKBCRevCnt 125 133 (K.k09.map (fun e => (e.pos, e.bsz))) false false (a10 - 2) = z := ⟨_, rfl⟩; rw [hs09] at hok ⊢; rcases _r with ⟨ok09, c09, a09⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs08⟩ : ∃ z, addKBCRevCnt 128 130 (K.k08.map (fun e => (e.pos, e.bsz))) false false (a09 - 1) = z := ⟨_, rfl⟩; rw [hs08] at hok ⊢; rcases _r with ⟨ok08, c08, a08⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs07⟩ : ∃ z, addKBCRevCnt 131 134 (K.k07.map (fun e => (e.pos, e.bsz))) false false (a08 + 1) = z := ⟨_, rfl⟩; rw [hs07] at hok ⊢; rcases _r with ⟨ok07, c07, a07⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs06⟩ : ∃ z, subKBCRevCnt 131 132 (K.k06.map (fun e => (e.pos, e.bsz))) false false (a07 - 1) = z := ⟨_, rfl⟩; rw [hs06] at hok ⊢; rcases _r with ⟨ok06, c06, a06⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs05⟩ : ∃ z, subKBCRevCnt 132 132 (K.k05.map (fun e => (e.pos, e.bsz))) false false a06 = z := ⟨_, rfl⟩; rw [hs05] at hok ⊢; rcases _r with ⟨ok05, c05, a05⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs04⟩ : ∃ z, subKBCRevCnt 128 132 (K.k04.map (fun e => (e.pos, e.bsz))) false false (a05 - 1) = z := ⟨_, rfl⟩; rw [hs04] at hok ⊢; rcases _r with ⟨ok04, c04, a04⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs03⟩ : ∃ z, subKBCRevCnt 128 132 (K.k03.map (fun e => (e.pos, e.bsz))) false false (a04 + 1 - 3) = z := ⟨_, rfl⟩; rw [hs03] at hok ⊢; rcases _r with ⟨ok03, c03, a03⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs02⟩ : ∃ z, subKBCRevCnt 133 133 (K.k02.map (fun e => (e.pos, e.bsz))) false false (3 + a03) = z := ⟨_, rfl⟩; rw [hs02] at hok ⊢; rcases _r with ⟨ok02, c02, a02⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs01⟩ : ∃ z, rsubKBCRevCnt 132 132 (K.k01.map (fun e => (e.pos, e.bsz))) (a02 - 1 - 1) = z := ⟨_, rfl⟩; rw [hs01] at hok ⊢; rcases _r with ⟨ok01, c01, a01⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨okc0, okc1⟩, ok21⟩, okc3⟩, ok20⟩, okc5⟩, okc6⟩, ok19⟩, ok18⟩, okc9⟩, ok17⟩, okc11⟩, ok16⟩, okc13⟩, okc14⟩, okc15⟩, ok15⟩, okc17⟩, ok14⟩, okc19⟩, ok13⟩, okc21⟩, ok12⟩, okc23⟩, okc24⟩, ok11⟩, ok10⟩, okc27⟩, ok09⟩, okc29⟩, ok08⟩, ok07⟩, okc32⟩, ok06⟩, ok05⟩, okc35⟩, ok04⟩, okc37⟩, ok03⟩, ok02⟩, okc40⟩, okc41⟩, ok01⟩ := hok
  obtain ⟨hr0_l, hc1_l, hc2_l, hc3_l, hc4_l, hc5_l, hr6_l⟩ := hI
  unfold toom4InterpRevR34 exactMul3KBC exactMul9KBC exactMul15KBC
  dsimp (config := { etaStruct := .none }) only
  obtain ⟨totW, htotW⟩ : ∃ f : Wire → Nat, ∀ w, f w = (W4_Toom4_Square.interpRegsWires I).count w + (interpKeptWiresR34 K).count w + pool.count w := ⟨_, fun _ => rfl⟩
  have hI0 : ∀ w, I.r0Hi.count w + I.c1Hi.count w + I.c2.count w + I.c3.count w + I.c4.count w + I.c5Hi.count w + I.r6Hi.count w +
      (K.k01.map BankEntry.kc).count w + (K.k02.map BankEntry.kc).count w + (K.k03.map BankEntry.kc).count w +
      (K.k04.map BankEntry.kc).count w + (K.k05.map BankEntry.kc).count w + (K.k06.map BankEntry.kc).count w +
      (K.k07.map BankEntry.kc).count w + (K.k08.map BankEntry.kc).count w + (K.k09.map BankEntry.kc).count w +
      (K.k10.map BankEntry.kc).count w + (K.k11.map BankEntry.kc).count w + (K.k12.map BankEntry.kc).count w +
      (K.k13.map BankEntry.kc).count w + (K.k14.map BankEntry.kc).count w + (K.k15.map BankEntry.kc).count w +
      (K.k16.map BankEntry.kc).count w + (K.k17.map BankEntry.kc).count w + (K.k18.map BankEntry.kc).count w +
      (K.k19.map BankEntry.kc).count w + (K.k20.map BankEntry.kc).count w + (K.k21.map BankEntry.kc).count w +
      pool.count w = totW w := fun w => by
    rw [htotW]; simp only [W4_Toom4_Square.interpRegsWires, interpKeptWiresR34, keptWires, List.count_append]; omega
  -- 21..14
  have hq1 := W4_Toom4_Square.lshiftAlloc_spec I.c1Hi 1 pool (of_decide_eq_true okc0)
  rcases he : lshiftAlloc I.c1Hi 1 pool with ⟨r4_1, p1⟩; rw [he] at hq1; dsimp (config := { etaStruct := .none }) only at hq1 ⊢; clear he
  have hq2 := W4_Toom4_Square.grow_spec r4_1 5 p1 (by rw [hq1.2.1]; exact of_decide_eq_true okc1)
  rcases he : grow r4_1 5 p1 with ⟨r4_2, p2⟩; rw [he] at hq2; dsimp (config := { etaStruct := .none }) only at hq2 ⊢; clear he
  have hl_r4_2 : r4_2.length = 134 := by omega
  have hpl_p2 : p2.length = pool.length - 1 - 5 := by omega
  have hd21 : (r4_2.drop 5).length = 129 := by simp [hl_r4_2]
  have h21 := W4_Toom4_Square.subKBCRev_stat I.c5Hi (r4_2.drop 5) K.k21 none none p2
    (hctx.of_count_le fun w => by have := htotW w; have := hI0 w; simp only [List.count_append]; have := hq1.2.2 w; have := hq2.2.2 w; have := W4_Toom4_Sem.count_drop_le r4_2 5 w; simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_nil]; omega)
    (by rw [hc5_l, hd21, hpl_p2, Option.isSome_none, hs21]; exact ok21)
  rcases he : subKBCRev I.c5Hi (r4_2.drop 5) K.k21 none none p2 with ⟨q21, p3⟩; rw [he, hc5_l, hd21, Option.isSome_none, hpl_p2, hs21] at h21; dsimp (config := { etaStruct := .none }) only at h21 ⊢; clear he
  have hq4 := W4_Toom4_Square.grow_spec I.c5Hi 4 p3 (by rw [h21.2.1]; exact of_decide_eq_true okc3)
  rcases he : grow I.c5Hi 4 p3 with ⟨r5_1, p4⟩; rw [he] at hq4; dsimp (config := { etaStruct := .none }) only at hq4 ⊢; clear he
  have hl_r5_1 : r5_1.length = 132 := by omega
  have hpl_p4 : p4.length = a21 - 4 := by omega
  have h20 := W4_Toom4_Square.exactMul2km1KBC_stat r5_1 4 K.k20 p4
    (hctx.of_count_le fun w => by have := htotW w; have := hI0 w; have := hq1.2.2 w; have := hq2.2.2 w; have := h21.2.2 w; have := hq4.2.2 w; simp only [List.count_append]; omega)
    (by omega) (by rw [hl_r5_1, hpl_p4, hs20]; exact ok20)
  rcases he : exactMul2km1KBC r5_1 4 K.k20 p4 with ⟨q20, p5⟩; rw [he, hl_r5_1, hpl_p4, hs20] at h20; dsimp (config := { etaStruct := .none }) only at h20 ⊢; clear he
  have hq6 := W4_Toom4_Square.grow_spec r5_1 1 p5 (by rw [h20.2.1]; exact of_decide_eq_true okc5)
  rcases he : grow r5_1 1 p5 with ⟨r5_2, p6⟩; rw [he] at hq6; dsimp (config := { etaStruct := .none }) only at hq6 ⊢; clear he
  have hq7 := W4_Toom4_Square.lshiftAlloc_spec r5_2 1 p6 (by rw [hq6.2.1, h20.2.1]; exact of_decide_eq_true okc6)
  rcases he : lshiftAlloc r5_2 1 p6 with ⟨r5_3, p7⟩; rw [he] at hq7; dsimp (config := { etaStruct := .none }) only at hq7 ⊢; clear he
  have hl_r5_3 : r5_3.length = 134 := by omega
  have hpl_p7 : p7.length = a20 - 1 - 1 := by omega
  have h19 := W4_Toom4_Square.rsubKBCRev_stat r4_2 r5_3 K.k19 p7
    (hctx.of_count_le fun w => by have := htotW w; have := hI0 w; have := hq1.2.2 w; have := hq2.2.2 w; have := h21.2.2 w; have := hq4.2.2 w; have := h20.2.2 w; have := hq6.2.2 w; have := hq7.2.2 w; simp only [List.count_append]; omega)
    (by rw [hl_r4_2, hl_r5_3, hpl_p7, hs19]; exact ok19)
  rcases he : rsubKBCRev r4_2 r5_3 K.k19 p7 with ⟨q19, p8⟩; rw [he, hl_r4_2, hl_r5_3, hpl_p7, hs19] at h19; dsimp (config := { etaStruct := .none }) only at h19 ⊢; clear he
  have hq9 := W4_Toom4_Square.shrinkTop_spec r5_3 4 p8 (by omega)
  rcases he : shrinkTop r5_3 4 p8 with ⟨r5_4, p9⟩; rw [he] at hq9; dsimp (config := { etaStruct := .none }) only at hq9 ⊢; clear he
  have hq10 := W4_Toom4_Square.rshiftRelease_spec r5_4 1 p9 (by omega)
  rcases he : rshiftRelease r5_4 1 p9 with ⟨r5_5, p10⟩; rw [he] at hq10; dsimp (config := { etaStruct := .none }) only at hq10 ⊢; clear he
  have hl_r5_5 : r5_5.length = 129 := by omega
  have hpl_p10 : p10.length = a19 + 4 + 1 := by omega
  have hd18 : (r4_2.drop 2).length = 132 := by simp [hl_r4_2]
  have h18 := W4_Toom4_Square.subKBCRev_stat I.c3 (r4_2.drop 2) K.k18 none none p10
    (hctx.of_count_le fun w => by
      have := htotW w; have := hI0 w; simp only [List.count_append]; have := hq1.2.2 w; have := hq2.2.2 w; have := h21.2.2 w; have := hq4.2.2 w; have := h20.2.2 w
      have := hq6.2.2 w; have := hq7.2.2 w; have := h19.2.2 w; have := hq9.2.2 w; have := hq10.2.2 w
      have := W4_Toom4_Sem.count_drop_le r4_2 2 w; simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_nil]; omega)
    (by rw [hc3_l, hd18, hpl_p10, Option.isSome_none, hs18]; exact ok18)
  rcases he : subKBCRev I.c3 (r4_2.drop 2) K.k18 none none p10 with ⟨q18, p11⟩; rw [he, hc3_l, hd18, Option.isSome_none, hpl_p10, hs18] at h18; dsimp (config := { etaStruct := .none }) only at h18 ⊢; clear he
  have hq12 := W4_Toom4_Square.grow_spec I.c3 1 p11 (by rw [h18.2.1]; exact of_decide_eq_true okc9)
  rcases he : grow I.c3 1 p11 with ⟨r2_1, p12⟩; rw [he] at hq12; dsimp (config := { etaStruct := .none }) only at hq12 ⊢; clear he
  have hl_r2_1 : r2_1.length = 131 := by omega
  have hpl_p12 : p12.length = a18 - 1 := by omega
  have hd17 : (r2_1.drop 1).length = 130 := by simp [hl_r2_1]
  have h17 := W4_Toom4_Square.subKBCRev_stat r5_5 (r2_1.drop 1) K.k17 none none p12
    (hctx.of_count_le fun w => by
      have := htotW w; have := hI0 w; simp only [List.count_append]; have := hq1.2.2 w; have := hq2.2.2 w; have := h21.2.2 w; have := hq4.2.2 w; have := h20.2.2 w
      have := hq6.2.2 w; have := hq7.2.2 w; have := h19.2.2 w; have := hq9.2.2 w; have := hq10.2.2 w
      have := h18.2.2 w; have := hq12.2.2 w; have := W4_Toom4_Sem.count_drop_le r2_1 1 w
      simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_nil]; omega)
    (by rw [hl_r5_5, hd17, hpl_p12, Option.isSome_none, hs17]; exact ok17)
  rcases he : subKBCRev r5_5 (r2_1.drop 1) K.k17 none none p12 with ⟨q17, p13⟩; rw [he, hl_r5_5, hd17, Option.isSome_none, hpl_p12, hs17] at h17; dsimp (config := { etaStruct := .none }) only at h17 ⊢; clear he
  have hI17 : ∀ w, I.r0Hi.count w + r4_2.count w + I.c2.count w + r2_1.count w + I.c4.count w + r5_5.count w + I.r6Hi.count w +
      (K.k01.map BankEntry.kc).count w + (K.k02.map BankEntry.kc).count w + (K.k03.map BankEntry.kc).count w +
      (K.k04.map BankEntry.kc).count w + (K.k05.map BankEntry.kc).count w + (K.k06.map BankEntry.kc).count w +
      (K.k07.map BankEntry.kc).count w + (K.k08.map BankEntry.kc).count w + (K.k09.map BankEntry.kc).count w +
      (K.k10.map BankEntry.kc).count w + (K.k11.map BankEntry.kc).count w + (K.k12.map BankEntry.kc).count w +
      (K.k13.map BankEntry.kc).count w + (K.k14.map BankEntry.kc).count w + (K.k15.map BankEntry.kc).count w +
      (K.k16.map BankEntry.kc).count w + p13.count w = totW w := fun w => by
    have hA : I.c5Hi.count w + r4_2.count w + p2.count w = I.c1Hi.count w + I.c5Hi.count w + pool.count w := by
      have := hq1.2.2 w; have := hq2.2.2 w; omega
    have hB : r5_1.count w + p4.count w = I.c5Hi.count w + (K.k21.map BankEntry.kc).count w + p2.count w := by
      have := h21.2.2 w; have := hq4.2.2 w; omega
    have hC : r5_3.count w + p7.count w = r5_1.count w + (K.k20.map BankEntry.kc).count w + p4.count w := by
      have := h20.2.2 w; have := hq6.2.2 w; have := hq7.2.2 w; omega
    have hD : r5_5.count w + p10.count w = r5_3.count w + (K.k19.map BankEntry.kc).count w + p7.count w := by
      have := h19.2.2 w; have := hq9.2.2 w; have := hq10.2.2 w; omega
    have hE : r2_1.count w + p13.count w =
        I.c3.count w + (K.k18.map BankEntry.kc).count w + (K.k17.map BankEntry.kc).count w + p10.count w := by
      have := h18.2.2 w; have := hq12.2.2 w; have := h17.2.2 w; omega
    linarith only [hA, hB, hC, hD, hE, hI0 w]
  have hq14 := W4_Toom4_Square.grow_spec r5_5 4 p13 (by rw [h17.2.1]; exact of_decide_eq_true okc11)
  rcases he : grow r5_5 4 p13 with ⟨r5_6, p14⟩; rw [he] at hq14; dsimp (config := { etaStruct := .none }) only at hq14 ⊢; clear he
  have hl_r5_6 : r5_6.length = 133 := by omega
  have hpl_p14 : p14.length = a17 - 4 := by omega
  have h16 := W4_Toom4_Square.exactMul2kp1KBC_stat r5_6 3 K.k16 p14
    (hctx.of_count_le fun w => by have := htotW w; have := hI17 w; have := hq14.2.2 w; simp only [List.count_append]; omega)
    (by omega) (by rw [hl_r5_6, hpl_p14, hs16]; exact ok16)
  rcases he : exactMul2kp1KBC r5_6 3 K.k16 p14 with ⟨q16, p15⟩; rw [he, hl_r5_6, hpl_p14, hs16] at h16; dsimp (config := { etaStruct := .none }) only at h16 ⊢; clear he
  have hq16 := W4_Toom4_Square.grow_spec r5_6 1 p15 (by rw [h16.2.1]; exact of_decide_eq_true okc13)
  rcases he : grow r5_6 1 p15 with ⟨r5_7, p16⟩; rw [he] at hq16; dsimp (config := { etaStruct := .none }) only at hq16 ⊢; clear he
  have hq17 := W4_Toom4_Square.lshiftAlloc_spec r5_7 2 p16 (by rw [hq16.2.1, h16.2.1]; exact of_decide_eq_true okc14)
  rcases he : lshiftAlloc r5_7 2 p16 with ⟨r5_8, p17⟩; rw [he] at hq17; dsimp (config := { etaStruct := .none }) only at hq17 ⊢; clear he
  have ha15 := W4_Toom4_Square.alloc3_spec p17 (by rw [hq17.2.1, hq16.2.1, h16.2.1]; exact of_decide_eq_true okc15)
  rcases he : alloc3 p17 with ⟨w1, z1, z2, p18⟩; rw [he] at ha15; dsimp (config := { etaStruct := .none }) only at ha15 ⊢; clear he
  have hl_r5_8 : r5_8.length = 136 := by omega
  have hpl_p18 : p18.length = a16 - 1 - 2 - 3 := by omega
  have hs15l : (w1 :: z1 :: z2 :: I.r0Hi).length = 128 := by simp [hr0_l]
  have hd15 : (r5_8.drop 6).length = 130 := by simp [hl_r5_8]
  have h15 := W4_Toom4_Square.subKBCRev_stat (w1 :: z1 :: z2 :: I.r0Hi) (r5_8.drop 6) K.k15 none none p18
    (hctx.of_count_le fun w => by
      have := htotW w; have := hI17 w; simp only [List.count_append]; have := hq14.2.2 w; have := h16.2.2 w; have := hq16.2.2 w; have := hq17.2.2 w; have := ha15.2 w
      have := W4_Toom4_Sem.count_drop_le r5_8 6 w
      simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by rw [hs15l, hd15, hpl_p18, Option.isSome_none, hs15]; exact ok15)
  rcases he : subKBCRev (w1 :: z1 :: z2 :: I.r0Hi) (r5_8.drop 6) K.k15 none none p18 with ⟨q15b, p19⟩; rw [he, hs15l, hd15, Option.isSome_none, hpl_p18, hs15] at h15; dsimp (config := { etaStruct := .none }) only at h15 ⊢; clear he
  have hX15 := progStat_X' (a := w1) (hctx.mem_of_count_le fun w => by
    have c0 := htotW w; have c1 := hI17 w; have c2 := hq14.2.2 w; have c3 := h16.2.2 w; have c4 := hq16.2.2 w; have c5 := hq17.2.2 w; have c6 := ha15.2 w
    simp only [List.count_append, List.count_cons, List.count_nil] at c0 c1 c2 c3 c4 c5 c6 ⊢; omega)
  have hP15 := (hX15.append h15.1).append hX15
  have hr15 := W4_Toom4_Square.release_spec [w1, z1, z2] p19
  obtain ⟨p20, he⟩ : ∃ z, release [w1, z1, z2] p19 = z := ⟨_, rfl⟩; rw [he] at hr15 ⊢; clear he
  have ha14 := W4_Toom4_Square.alloc1_spec p20 (by rw [hr15.1, h15.2.1]; exact of_decide_eq_true okc17)
  rcases he : alloc1 p20 with ⟨z3, p21⟩; rw [he] at ha14; dsimp (config := { etaStruct := .none }) only at ha14 ⊢; clear he
  have hs14l : (y3_0 :: z3 :: I.r6Hi).length = 128 := by simp [hr6_l]
  have hpl_p21 : p21.length = 3 + a15 - 1 := by rw [ha14.1, hr15.1, h15.2.1]; simp
  have h14 := W4_Toom4_Square.subKBCRev_stat (y3_0 :: z3 :: I.r6Hi) r5_8 K.k14 none none p21
    (hctx.of_count_le fun w => by
      have := htotW w; have := hI17 w; simp only [List.count_append]; have := hq14.2.2 w; have := h16.2.2 w; have := hq16.2.2 w; have := hq17.2.2 w; have := ha15.2 w
      have := h15.2.2 w; have := hr15.2 w; have := ha14.2 w
      simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by rw [hs14l, hl_r5_8, hpl_p21, Option.isSome_none, hs14]; exact ok14)
  rcases he : subKBCRev (y3_0 :: z3 :: I.r6Hi) r5_8 K.k14 none none p21 with ⟨q14, p22⟩; rw [he, hs14l, hl_r5_8, Option.isSome_none, hpl_p21, hs14] at h14; dsimp (config := { etaStruct := .none }) only at h14 ⊢; clear he
  have hr14 := W4_Toom4_Square.release1_spec z3 p22
  obtain ⟨p23, he⟩ : ∃ z, release1 z3 p22 = z := ⟨_, rfl⟩; rw [he] at hr14 ⊢; clear he
  have hI14 : ∀ w, I.r0Hi.count w + r4_2.count w + I.c2.count w + r2_1.count w + I.c4.count w + r5_8.count w + I.r6Hi.count w +
      (K.k01.map BankEntry.kc).count w + (K.k02.map BankEntry.kc).count w + (K.k03.map BankEntry.kc).count w +
      (K.k04.map BankEntry.kc).count w + (K.k05.map BankEntry.kc).count w + (K.k06.map BankEntry.kc).count w +
      (K.k07.map BankEntry.kc).count w + (K.k08.map BankEntry.kc).count w + (K.k09.map BankEntry.kc).count w +
      (K.k10.map BankEntry.kc).count w + (K.k11.map BankEntry.kc).count w + (K.k12.map BankEntry.kc).count w +
      (K.k13.map BankEntry.kc).count w + p23.count w = totW w := fun w => by
    have c1 := hI17 w; have c2 := hq14.2.2 w; have c3 := h16.2.2 w; have c4 := hq16.2.2 w; have c5 := hq17.2.2 w
    have c6 := ha15.2 w; have c7 := h15.2.2 w; have c8 := hr15.2 w; have c9 := ha14.2 w; have c10 := h14.2.2 w; have c11 := hr14.2 w
    simp only [List.count_cons, List.count_nil] at c6 c8 c9 c11; linarith only [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11]
  -- 13
  have hq24 := W4_Toom4_Square.grow_spec I.c2 1 p23 (by rw [hr14.1, h14.2.1]; exact of_decide_eq_true okc19)
  rcases he : grow I.c2 1 p23 with ⟨r1_1, p24⟩; rw [he] at hq24; dsimp (config := { etaStruct := .none }) only at hq24 ⊢; clear he
  have hl_r1_1 : r1_1.length = 131 := by omega
  have hpl_p24 : p24.length = a14 + 1 - 1 := by omega
  have h13 := W4_Toom4_Square.addKBCRev_stat I.c4 r1_1 K.k13 none none p24
    (hctx.of_count_le fun w => by have := htotW w; have := hI14 w; simp only [List.count_append]; have := hq24.2.2 w; simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_nil]; omega)
    (by rw [hc4_l, hl_r1_1, hpl_p24, Option.isSome_none, hs13]; exact ok13)
  rcases he : addKBCRev I.c4 r1_1 K.k13 none none p24 with ⟨q13, p25⟩; rw [he, hc4_l, hl_r1_1, Option.isSome_none, hpl_p24, hs13] at h13; dsimp (config := { etaStruct := .none }) only at h13 ⊢; clear he
  -- 12
  have ha26 := W4_Toom4_Square.alloc2_spec p25 (by rw [h13.2.1]; exact of_decide_eq_true okc21)
  rcases he : alloc2 p25 with ⟨b131, b132, p26⟩; rw [he] at ha26; dsimp (config := { etaStruct := .none }) only at ha26 ⊢; clear he
  set b130 := (I.c4.drop 130).headD 0
  set r3_132 := I.c4 ++ [b131]
  have hl_r3_132 : r3_132.length = 132 := by simp [r3_132, hc4_l]
  have hpl_p26 : p26.length = a13 - 2 := by omega
  have hb130_le : ∀ w, [b130].count w ≤ I.c4.count w := fun w => W4_Toom4_Square.count_drop_headD_le (by omega) w
  have h12_sub : ∀ w, [b130].count w + [b131].count w + [b132].count w ≤ totW w := fun w => by
    have := htotW w; have := hI14 w; have := hq24.2.2 w; have := h13.2.2 w; have := ha26.2 w; have := hb130_le w; omega
  have hq12s : ProgStat U [.CX b130 b131, .CX b131 b132] ⟨0, 0, 2⟩ :=
    (progStat_CX'
      (hctx.mem_of_count_le fun w => by have := htotW w; have := h12_sub w; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega)
      (hctx.mem_of_count_le fun w => by have := htotW w; have := h12_sub w; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega)
      (hctx.ne_of_count_le fun w => by have := htotW w; have := h12_sub w; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega)).append
    (progStat_CX'
      (hctx.mem_of_count_le fun w => by have := htotW w; have := h12_sub w; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega)
      (hctx.mem_of_count_le fun w => by have := htotW w; have := h12_sub w; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega)
      (hctx.ne_of_count_le fun w => by have := htotW w; have := h12_sub w; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega))
  have h12 := W4_Toom4_Square.exactMul2kp1KBC_stat r3_132 1 K.k12 p26
    (hctx.of_count_le fun w => by
      have := htotW w; have := hI14 w; simp only [List.count_append]; have := hq24.2.2 w; have := h13.2.2 w; have := ha26.2 w
      simp only [r3_132, List.count_append]; omega)
    (le_refl 1) (by rw [hl_r3_132, hpl_p26, hs12]; exact ok12)
  rcases he : exactMul2kp1KBC r3_132 1 K.k12 p26 with ⟨q12a, p27⟩; rw [he, hl_r3_132, hpl_p26, hs12] at h12; dsimp (config := { etaStruct := .none }) only at h12 ⊢; clear he
  -- 11
  have ha28 := W4_Toom4_Square.alloc1_spec p27 (by rw [h12.2.1]; exact of_decide_eq_true okc23)
  rcases he : alloc1 p27 with ⟨b133, p28⟩; rw [he] at ha28; dsimp (config := { etaStruct := .none }) only at ha28 ⊢; clear he
  have hq11s : ProgStat U [.CX b132 b133] ⟨0, 0, 1⟩ :=
    progStat_CX'
      (hctx.mem_of_count_le fun w => by have := htotW w; have := hI14 w; simp only [List.count_append]; have := hq24.2.2 w; have := h13.2.2 w; have := ha26.2 w; have := h12.2.2 w; have := ha28.2 w; omega)
      (hctx.mem_of_count_le fun w => by have := htotW w; have := hI14 w; simp only [List.count_append]; have := hq24.2.2 w; have := h13.2.2 w; have := ha26.2 w; have := h12.2.2 w; have := ha28.2 w; omega)
      (hctx.ne_of_count_le fun w => by have c0 := htotW w; have c1 := hI14 w; have c2 := hq24.2.2 w; have c3 := h13.2.2 w; have c4 := ha26.2 w; have c5 := h12.2.2 w; have c6 := ha28.2 w; simp only [List.count_append, List.count_cons, List.count_nil] at c0 c1 c2 c3 c4 c5 c6 ⊢; omega)
  set r3_134 := r3_132 ++ [b132, b133]
  have hl_r3_134 : r3_134.length = 134 := by simp [r3_134, hl_r3_132]
  have hq29 := W4_Toom4_Square.lshiftAlloc_spec r3_134 1 p28 (by rw [ha28.1, h12.2.1]; exact of_decide_eq_true okc24)
  rcases he : lshiftAlloc r3_134 1 p28 with ⟨r3_135, p29⟩; rw [he] at hq29; dsimp (config := { etaStruct := .none }) only at hq29 ⊢; clear he
  have hl_r3_135 : r3_135.length = 135 := by omega
  have hpl_p29 : p29.length = a12 - 1 - 1 := by omega
  have h11 := W4_Toom4_Square.addKBCRev_stat r4_2 r3_135 K.k11 none none p29
    (hctx.of_count_le fun w => by
      have := htotW w; have := hI14 w; simp only [List.count_append]; have := hq24.2.2 w; have := h13.2.2 w; have := ha26.2 w; have := h12.2.2 w; have := ha28.2 w; have := hq29.2.2 w
      simp only [W4_Toom4_Square.optL_none, r3_134, r3_132, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by rw [hl_r4_2, hl_r3_135, hpl_p29, Option.isSome_none, hs11]; exact ok11)
  rcases he : addKBCRev r4_2 r3_135 K.k11 none none p29 with ⟨q11, p30⟩; rw [he, hl_r4_2, hl_r3_135, Option.isSome_none, hpl_p29, hs11] at h11; dsimp (config := { etaStruct := .none }) only at h11 ⊢; clear he
  have hq31 := W4_Toom4_Square.rshiftRelease_spec r3_135 1 p30 (by omega)
  rcases he : rshiftRelease r3_135 1 p30 with ⟨r3_134b, p31⟩; rw [he] at hq31; dsimp (config := { etaStruct := .none }) only at hq31 ⊢; clear he
  have hl_r3_134b : r3_134b.length = 134 := by omega
  have hpl_p31 : p31.length = a11 + 1 := by omega
  have hI11 : ∀ w, I.r0Hi.count w + r4_2.count w + r1_1.count w + r2_1.count w + r3_134b.count w + r5_8.count w + I.r6Hi.count w +
      (K.k01.map BankEntry.kc).count w + (K.k02.map BankEntry.kc).count w + (K.k03.map BankEntry.kc).count w +
      (K.k04.map BankEntry.kc).count w + (K.k05.map BankEntry.kc).count w + (K.k06.map BankEntry.kc).count w +
      (K.k07.map BankEntry.kc).count w + (K.k08.map BankEntry.kc).count w + (K.k09.map BankEntry.kc).count w +
      (K.k10.map BankEntry.kc).count w + p31.count w = totW w := fun w => by
    have c1 := hI14 w; have c2 := hq24.2.2 w; have c3 := h13.2.2 w; have c4 := ha26.2 w; have c5 := h12.2.2 w
    have c6 := ha28.2 w; have c7 := hq29.2.2 w; have c8 := h11.2.2 w; have c9 := hq31.2.2 w
    simp only [r3_134, r3_132, List.count_append, List.count_cons, List.count_nil] at c4 c5 c6 c7 c8 c9
    linarith only [c1, c2, c3, c4, c5, c6, c7, c8, c9]
  -- 10..07
  have hd10 : (r5_8.drop 2).length = 134 := by simp [hl_r5_8]
  have h10 := W4_Toom4_Square.subKBCRev_stat r3_134b (r5_8.drop 2) K.k10 none none p31
    (hctx.of_count_le fun w => by have := htotW w; have := hI11 w; simp only [List.count_append]; have := W4_Toom4_Sem.count_drop_le r5_8 2 w; simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_nil]; omega)
    (by rw [hl_r3_134b, hd10, hpl_p31, Option.isSome_none, hs10]; exact ok10)
  rcases he : subKBCRev r3_134b (r5_8.drop 2) K.k10 none none p31 with ⟨q10, p32⟩; rw [he, hl_r3_134b, hd10, Option.isSome_none, hpl_p31, hs10] at h10; dsimp (config := { etaStruct := .none }) only at h10 ⊢; clear he
  have hq33 := W4_Toom4_Square.lshiftAlloc_spec r3_134b 2 p32 (by rw [h10.2.1]; exact of_decide_eq_true okc27)
  rcases he : lshiftAlloc r3_134b 2 p32 with ⟨r3_136, p33⟩; rw [he] at hq33; dsimp (config := { etaStruct := .none }) only at hq33 ⊢; clear he
  have hl_r3_136 : r3_136.length = 136 := by omega
  have hpl_p33 : p33.length = a10 - 2 := by omega
  have hd09 : (r3_136.drop 3).length = 133 := by simp [hl_r3_136]
  have h09 := W4_Toom4_Square.addKBCRev_stat I.r0Hi (r3_136.drop 3) K.k09 none none p33
    (hctx.of_count_le fun w => by have := htotW w; have := hI11 w; simp only [List.count_append]; have := h10.2.2 w; have := hq33.2.2 w; have := W4_Toom4_Sem.count_drop_le r3_136 3 w; simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_nil]; omega)
    (by rw [hr0_l, hd09, hpl_p33, Option.isSome_none, hs09]; exact ok09)
  rcases he : addKBCRev I.r0Hi (r3_136.drop 3) K.k09 none none p33 with ⟨q09, p36⟩; rw [he, hr0_l, hd09, Option.isSome_none, hpl_p33, hs09] at h09; dsimp (config := { etaStruct := .none }) only at h09 ⊢; clear he
  have ha37 := W4_Toom4_Square.alloc1_spec p36 (by rw [h09.2.1]; exact of_decide_eq_true okc29)
  rcases he : alloc1 p36 with ⟨z6, p37⟩; rw [he] at ha37; dsimp (config := { etaStruct := .none }) only at ha37 ⊢; clear he
  have hs08l : (y3_0 :: z6 :: I.r6Hi).length = 128 := by simp [hr6_l]
  have hd08 : (r3_136.drop 6).length = 130 := by simp [hl_r3_136]
  have hpl_p37 : p37.length = a09 - 1 := by omega
  have h08 := W4_Toom4_Square.addKBCRev_stat (y3_0 :: z6 :: I.r6Hi) (r3_136.drop 6) K.k08 none none p37
    (hctx.of_count_le fun w => by
      have := htotW w; have := hI11 w; simp only [List.count_append]; have := h10.2.2 w; have := hq33.2.2 w; have := h09.2.2 w; have := ha37.2 w
      have := W4_Toom4_Sem.count_drop_le r3_136 6 w
      simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by rw [hs08l, hd08, hpl_p37, Option.isSome_none, hs08]; exact ok08)
  rcases he : addKBCRev (y3_0 :: z6 :: I.r6Hi) (r3_136.drop 6) K.k08 none none p37 with ⟨q08, p38⟩; rw [he, hs08l, hd08, Option.isSome_none, hpl_p37, hs08] at h08; dsimp (config := { etaStruct := .none }) only at h08 ⊢; clear he
  have hr39 := W4_Toom4_Square.release1_spec z6 p38
  obtain ⟨p39, he⟩ : ∃ z, release1 z6 p38 = z := ⟨_, rfl⟩; rw [he] at hr39 ⊢; clear he
  have hd07 : (r3_136.drop 2).length = 134 := by simp [hl_r3_136]
  have hpl_p39 : p39.length = a08 + 1 := by omega
  have h07 := W4_Toom4_Square.addKBCRev_stat r1_1 (r3_136.drop 2) K.k07 none none p39
    (hctx.of_count_le fun w => by
      have := htotW w; have := hI11 w; simp only [List.count_append]; have := h10.2.2 w; have := hq33.2.2 w; have := h09.2.2 w; have := ha37.2 w; have := h08.2.2 w; have := hr39.2 w
      have := W4_Toom4_Sem.count_drop_le r3_136 2 w
      simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by rw [hl_r1_1, hd07, hpl_p39, Option.isSome_none, hs07]; exact ok07)
  rcases he : addKBCRev r1_1 (r3_136.drop 2) K.k07 none none p39 with ⟨q07, p40⟩; rw [he, hl_r1_1, hd07, Option.isSome_none, hpl_p39, hs07] at h07; dsimp (config := { etaStruct := .none }) only at h07 ⊢; clear he
  have hI07 : ∀ w, I.r0Hi.count w + r4_2.count w + r1_1.count w + r2_1.count w + r3_136.count w + r5_8.count w + I.r6Hi.count w +
      (K.k01.map BankEntry.kc).count w + (K.k02.map BankEntry.kc).count w + (K.k03.map BankEntry.kc).count w +
      (K.k04.map BankEntry.kc).count w + (K.k05.map BankEntry.kc).count w + (K.k06.map BankEntry.kc).count w + p40.count w = totW w := fun w => by
    have c1 := hI11 w; have c2 := h10.2.2 w; have c3 := hq33.2.2 w; have c4 := h09.2.2 w; have c5 := ha37.2 w
    have c6 := h08.2.2 w; have c7 := hr39.2 w; have c8 := h07.2.2 w
    simp only [List.count_cons, List.count_nil] at c5 c7; linarith only [c1, c2, c3, c4, c5, c6, c7, c8]
  -- 06..01
  have hq41 := W4_Toom4_Square.grow_spec r1_1 1 p40 (by rw [h07.2.1]; exact of_decide_eq_true okc32)
  rcases he : grow r1_1 1 p40 with ⟨r1_2, p41⟩; rw [he] at hq41; dsimp (config := { etaStruct := .none }) only at hq41 ⊢; clear he
  have hl_r1_2 : r1_2.length = 132 := by omega
  have hpl_p41 : p41.length = a07 - 1 := by omega
  have h06 := W4_Toom4_Square.subKBCRev_stat r2_1 r1_2 K.k06 none none p41
    (hctx.of_count_le fun w => by have := htotW w; have := hI07 w; simp only [List.count_append]; have := hq41.2.2 w; simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_nil]; omega)
    (by rw [hl_r2_1, hl_r1_2, hpl_p41, Option.isSome_none, hs06]; exact ok06)
  rcases he : subKBCRev r2_1 r1_2 K.k06 none none p41 with ⟨q06, p42⟩; rw [he, hl_r2_1, hl_r1_2, Option.isSome_none, hpl_p41, hs06] at h06; dsimp (config := { etaStruct := .none }) only at h06 ⊢; clear he
  have hd05 : (r5_8.drop 4).length = 132 := by simp [hl_r5_8]
  have h05 := W4_Toom4_Square.subKBCRev_stat r1_2 (r5_8.drop 4) K.k05 none none p42
    (hctx.of_count_le fun w => by have := htotW w; have := hI07 w; simp only [List.count_append]; have := hq41.2.2 w; have := h06.2.2 w; have := W4_Toom4_Sem.count_drop_le r5_8 4 w; simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_nil]; omega)
    (by rw [hl_r1_2, hd05, h06.2.1, Option.isSome_none, hs05]; exact ok05)
  rcases he : subKBCRev r1_2 (r5_8.drop 4) K.k05 none none p42 with ⟨q05, p43⟩; rw [he, hl_r1_2, hd05, Option.isSome_none, h06.2.1, hs05] at h05; dsimp (config := { etaStruct := .none }) only at h05 ⊢; clear he
  have ha44 := W4_Toom4_Square.alloc1_spec p43 (by rw [h05.2.1]; exact of_decide_eq_true okc35)
  rcases he : alloc1 p43 with ⟨z7, p44⟩; rw [he] at ha44; dsimp (config := { etaStruct := .none }) only at ha44 ⊢; clear he
  have hs04l : (y3_0 :: z7 :: I.r6Hi).length = 128 := by simp [hr6_l]
  have hpl_p44 : p44.length = a05 - 1 := by omega
  have h04 := W4_Toom4_Square.subKBCRev_stat (y3_0 :: z7 :: I.r6Hi) r1_2 K.k04 none none p44
    (hctx.of_count_le fun w => by have := htotW w; have := hI07 w; simp only [List.count_append]; have := hq41.2.2 w; have := h06.2.2 w; have := h05.2.2 w; have := ha44.2 w; simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by rw [hs04l, hl_r1_2, hpl_p44, Option.isSome_none, hs04]; exact ok04)
  rcases he : subKBCRev (y3_0 :: z7 :: I.r6Hi) r1_2 K.k04 none none p44 with ⟨q04, p45⟩; rw [he, hs04l, hl_r1_2, Option.isSome_none, hpl_p44, hs04] at h04; dsimp (config := { etaStruct := .none }) only at h04 ⊢; clear he
  have hr46 := W4_Toom4_Square.release1_spec z7 p45
  obtain ⟨p46, he⟩ : ∃ z, release1 z7 p45 = z := ⟨_, rfl⟩; rw [he] at hr46 ⊢; clear he
  have ha47 := W4_Toom4_Square.alloc3_spec p46 (by rw [hr46.1, h04.2.1]; exact of_decide_eq_true okc37)
  rcases he : alloc3 p46 with ⟨w1c, z8, z9, p47⟩; rw [he] at ha47; dsimp (config := { etaStruct := .none }) only at ha47 ⊢; clear he
  have hs03l : (w1c :: z8 :: z9 :: I.r0Hi).length = 128 := by simp [hr0_l]
  have hpl_p47 : p47.length = a04 + 1 - 3 := by omega
  have h03 := W4_Toom4_Square.subKBCRev_stat (w1c :: z8 :: z9 :: I.r0Hi) r1_2 K.k03 none none p47
    (hctx.of_count_le fun w => by have := htotW w; have := hI07 w; simp only [List.count_append]; have := hq41.2.2 w; have := h06.2.2 w; have := h05.2.2 w; have := ha44.2 w; have := h04.2.2 w; have := hr46.2 w; have := ha47.2 w; simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by rw [hs03l, hl_r1_2, hpl_p47, Option.isSome_none, hs03]; exact ok03)
  rcases he : subKBCRev (w1c :: z8 :: z9 :: I.r0Hi) r1_2 K.k03 none none p47 with ⟨q03b, p48⟩; rw [he, hs03l, hl_r1_2, Option.isSome_none, hpl_p47, hs03] at h03; dsimp (config := { etaStruct := .none }) only at h03 ⊢; clear he
  have hX03 := progStat_X' (a := w1c) (hctx.mem_of_count_le fun w => by have c0 := htotW w; have c1 := hI07 w; have c2 := hq41.2.2 w; have c3 := h06.2.2 w; have c4 := h05.2.2 w; have c5 := ha44.2 w; have c6 := h04.2.2 w; have c7 := hr46.2 w; have c8 := ha47.2 w; simp only [List.count_append, List.count_cons, List.count_nil] at c0 c1 c2 c3 c4 c5 c6 c7 c8 ⊢; omega)
  have hP03 := (hX03.append h03.1).append hX03
  have hr49 := W4_Toom4_Square.release_spec [w1c, z8, z9] p48
  obtain ⟨p49, he⟩ : ∃ z, release [w1c, z8, z9] p48 = z := ⟨_, rfl⟩; rw [he] at hr49 ⊢; clear he
  set r4_0 := r4_2.headD 0
  set r4_133 := r4_2.tail
  have hr4_cons : r4_2 = r4_0 :: r4_133 := by cases r4_2 with | nil => simp at hl_r4_2 | cons a t => rfl
  have hl_r4_133 : r4_133.length = 133 := by simp [r4_133, hl_r4_2]
  have hpl_p49 : p49.length = 3 + a03 := by rw [hr49.1, h03.2.1]; rfl
  have h02 := W4_Toom4_Square.subKBCRev_stat (r3_136.drop 3) r4_133 K.k02 none none p49
    (hctx.of_count_le fun w => by
      have := htotW w; have := hI07 w; simp only [List.count_append]; have := hq41.2.2 w; have := h06.2.2 w; have := h05.2.2 w; have := ha44.2 w; have := h04.2.2 w
      have := hr46.2 w; have := ha47.2 w; have := h03.2.2 w; have := hr49.2 w
      have := W4_Toom4_Sem.count_drop_le r3_136 3 w; have := W4_Toom4_Square.count_tail_le r4_2 w
      simp only [W4_Toom4_Square.optL_none, r4_133, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by rw [hd09, hl_r4_133, hpl_p49, Option.isSome_none, hs02]; exact ok02)
  rcases he : subKBCRev (r3_136.drop 3) r4_133 K.k02 none none p49 with ⟨q02, p51⟩; rw [he, hd09, hl_r4_133, Option.isSome_none, hpl_p49, hs02] at h02; dsimp (config := { etaStruct := .none }) only at h02 ⊢; clear he
  have ha52 := W4_Toom4_Square.alloc1_spec p51 (by rw [h02.2.1]; exact of_decide_eq_true okc40)
  rcases he : alloc1 p51 with ⟨r4_2w, p52⟩; rw [he] at ha52; dsimp (config := { etaStruct := .none }) only at ha52 ⊢; clear he
  set s4 := (r4_133.drop 132).headD 0
  set r4_orig := r4_0 :: s4 :: r4_2w :: r4_133.take 132
  have hl_r4_orig : r4_orig.length = 135 := by simp [r4_orig, hl_r4_133]
  have hr4_orig_cnt : ∀ w, r4_orig.count w = r4_2.count w + [r4_2w].count w := fun w => by
    have hsp := split_top1 r4_133 132 hl_r4_133
    have h1 : r4_133.count w = (r4_133.take 132).count w + [s4].count w := by
      conv_lhs => rw [hsp]
      simp only [s4, List.count_append, List.count_cons, List.count_nil]
    have h2 : r4_2.count w = [r4_0].count w + r4_133.count w := by
      conv_lhs => rw [hr4_cons]
      simp only [List.count_cons, List.count_nil]; omega
    simp only [r4_orig, s4, List.count_cons, List.count_nil] at h1 h2 ⊢; omega
  have hq53 := W4_Toom4_Square.lshiftAlloc_spec r2_1 1 p52 (by rw [ha52.1, h02.2.1]; exact of_decide_eq_true okc41)
  rcases he : lshiftAlloc r2_1 1 p52 with ⟨r2_2, p53⟩; rw [he] at hq53; dsimp (config := { etaStruct := .none }) only at hq53 ⊢; clear he
  have hl_r2_2 : r2_2.length = 132 := by omega
  have hpl_p53 : p53.length = a02 - 1 - 1 := by omega
  have h01 := W4_Toom4_Square.rsubKBCRev_stat r1_2 r2_2 K.k01 p53
    (hctx.of_count_le fun w => by
      have := htotW w; have := hI07 w; simp only [List.count_append]; have := hq41.2.2 w; have := h06.2.2 w; have := h05.2.2 w; have := ha44.2 w; have := h04.2.2 w
      have := hr46.2 w; have := ha47.2 w; have := h03.2.2 w; have := hr49.2 w; have := h02.2.2 w; have := ha52.2 w; have := hq53.2.2 w
      simp only [List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by rw [hl_r1_2, hl_r2_2, hpl_p53, hs01]; exact ok01)
  rcases he : rsubKBCRev r1_2 r2_2 K.k01 p53 with ⟨q01, p54⟩; rw [he, hl_r1_2, hl_r2_2, hpl_p53, hs01] at h01; dsimp (config := { etaStruct := .none }) only at h01 ⊢; clear he
  have hq55 := W4_Toom4_Square.shrinkTop_spec r2_2 2 p54 (by omega)
  rcases he : shrinkTop r2_2 2 p54 with ⟨r2_3, p55⟩; rw [he] at hq55; dsimp (config := { etaStruct := .none }) only at hq55 ⊢; clear he
  dsimp only [InterpRevPostR34_Static, W4_Toom4_Square.LeafRegsLen]
  refine ⟨(((((((((((((((((((((h21.1.append h20.1).append h19.1).append h18.1).append h17.1).append h16.1).append
    hP15).append h14.1).append h13.1).append hq12s).append h12.1).append hq11s).append h11.1).append
    h10.1).append h09.1).append h08.1).append h07.1).append h06.1).append h05.1).append h04.1).append hP03).append h02.1).append h01.1,
    ⟨hr0_l, hl_r1_2, by omega, hl_r3_136, hl_r4_orig, hl_r5_8, hr6_l⟩,
    by omega, fun w => ?_⟩
  have c0 := htotW w; have c1 := hI07 w; have c2 := hq41.2.2 w; have c3 := h06.2.2 w; have c4 := h05.2.2 w
  have c5 := ha44.2 w; have c6 := h04.2.2 w; have c7 := hr46.2 w; have c8 := ha47.2 w; have c9 := h03.2.2 w
  have c10 := hr49.2 w; have c11 := h02.2.2 w; have c12 := ha52.2 w; have c13 := hq53.2.2 w; have c14 := h01.2.2 w
  have c15 := hq55.2.2 w; have c16 := hr4_orig_cnt w
  simp only [W4_Toom4_Square.leafRegsWires, List.count_append, List.count_cons, List.count_nil] at c0 c5 c7 c8 c10 c12 c16 ⊢
  linarith only [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16]

end R34StatProofs

/-! ## 2c. Cascade R34 Semantic Proofs -/

section CascadeR34Sem

attribute [local irreducible]
  alloc alloc1 alloc2 alloc3 release release1
  grow shrinkTop rshiftRelease lshiftAlloc
  addKBC addKBCRev subKBC subKBCRev rsubKBC rsubKBCRev
  addGidney subGidneyCout0T ECDSAAdd.run

private theorem perm_len_kept_r34 {ks : List BankEntry} {p1 p0 : Pool}
    (hp : List.Perm (keptWires ks ++ p1) p0) : ks.length + p1.length = p0.length := by
  have h := hp.length_eq; rw [List.length_append, keptWires, List.length_map] at h; exact h

private theorem perm_len_rev_r34 {p1 p0 : Pool} {ks : List BankEntry}
    (hp : List.Perm p1 (keptWires ks ++ p0)) : p1.length = ks.length + p0.length := by
  have h := hp.length_eq; rw [List.length_append, keptWires, List.length_map] at h; exact h

private theorem ne_of_nodup_count_r34 {L A : List Wire} {a w : Wire}
    (hnd : L.Nodup) (hle : ∀ u, A.count u + [a].count u ≤ L.count u) (hw : w ∈ A) : w ≠ a :=
  fun he => W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd hle hw (by simp [he])

private theorem regValue_slice_hi_r34 {r : List Wire} {lo hi : Nat} (hle : r.length ≤ hi) (b : BasisState) :
    regValue (W4_Toom4_Square.slice r lo hi) b = regValue r b / 2 ^ lo := by
  rw [slice_eq_drop r lo hi hle, regValue_drop_eq]

private theorem cascade_bounds_r34 {y0r y1 y2 y3 : Nat}
    (hy0r : y0r < 2 ^ 63) (hy1 : y1 < 2 ^ 64) (hy2 : y2 < 2 ^ 64) (hy3 : y3 < 2 ^ 64) :
    cv_k1 y0r y1 < 2 ^ 128 ∧ cv_k2 y0r y1 y2 < 2 ^ 130 ∧ cv_k3 y0r y1 y2 y3 < 2 ^ 130 ∧
    cv_k4 y0r y1 y2 y3 < 2 ^ 130 ∧ cv_k5 y0r y1 y2 y3 < 2 ^ 128 ∧ cv_k6 y0r y1 y2 y3 < 2 ^ 128 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, _, _, _⟩ :=
    cascade_exact hy0r hy1 hy2 hy3 (rfl : cv_r0Hi y0r = _)
      (rfl : cv_k1 y0r y1 = _) (rfl : cv_k2 y0r y1 y2 = _) (rfl : cv_k3 y0r y1 y2 y3 = _)
      (rfl : cv_k4 y0r y1 y2 y3 = _) (rfl : cv_k5 y0r y1 y2 y3 = _) (rfl : cv_k6 y0r y1 y2 y3 = _)
      rfl rfl
  exact ⟨h1, h2, h3, h4, h5, h6⟩

private theorem run_CX_spec_r34 (c t : Wire) (s : State) (m : List Bool) :
    (run [.CX c t] m s).phase = s.phase ∧
    (run [.CX c t] m s).basis t = (s.basis t ^^ s.basis c) ∧
    ∀ q, q ≠ t → (run [.CX c t] m s).basis q = s.basis q := by
  exact W4_Toom4_Sem7a.run_CX_spec c t s m

structure CascadeAvRelR34 (C : CascadeState) (avEnd : Nat) (av : CascadeAv) : Prop where
  hEnd : avEnd = av.a6
  h6   : av.a6 + C.kc6.length + 2 = av.a5
  h5   : av.a5 + C.kc5.length = av.a4 + 1
  h4   : av.a4 + C.kc4.length = av.a3
  h3   : av.a3 + C.kc3.length = av.a2
  h2   : av.a2 + C.kc2.length = av.a1
  h1_ge : 62 ≤ av.a1
  h4_pos : 1 ≤ av.a4

structure CascadeLayoutsR34 (C : CascadeState) (av : CascadeAv) : Prop where
  l2 : KbcLayout 0 130 av.a2 C.kc2
  l3 : KbcLayout 0 130 av.a3 C.kc3
  l4 : KbcLayout 0 131 (av.a4 - 1) C.kc4
  l5 : KbcLayout 0 128 av.a5 C.kc5
  l6 : KbcLayout 0 128 av.a6 C.kc6

structure CascadeKeptBitsR34 (y0r y1 y2 y3 : Nat) (C : CascadeState) (b : BasisState) : Prop where
  b1 : b C.k1 = decide (2 ^ 63 ≤ ((2 * y0r + 1) * y1) % 2 ^ 63 + cv_r0Hi y0r / 2 ^ 62)
  b2 : AddKbcKept (((2 * y0r + 1) * y1) / 2 ^ 63) (c2Of (2 * y0r + 1) y1 y2)
         (decide (2 ^ 63 ≤ ((2 * y0r + 1) * y1) % 2 ^ 63 + cv_r0Hi y0r / 2 ^ 62)) C.kc2 b
  b3 : AddKbcKept (cv_k2 y0r y1 y2 / 2 ^ 64) (c3Of (2 * y0r + 1) y1 y2 y3) false C.kc3 b
  b4 : RsubKbcKept (cv_k3 y0r y1 y2 y3 / 2 ^ 64) (ivR34_nc4_131 y1 y2 y3) C.kc4 b
  b5 : AddKbcKept (cv_k4 y0r y1 y2 y3 / 2 ^ 65) (y2 * y3) false C.kc5 b
  b6 : AddKbcKept (cv_k5 y0r y1 y2 y3 / 2 ^ 63) (c6Of y3) false C.kc6 b

theorem CascadeKeptBitsR34.congr {y0r y1 y2 y3 : Nat} {C : CascadeState} {b1 b2 : BasisState}
    (h : ∀ w ∈ cascadeExtraWires C, b2 w = b1 w) (hk : CascadeKeptBitsR34 y0r y1 y2 y3 C b1) :
    CascadeKeptBitsR34 y0r y1 y2 y3 C b2 := by
  have sub : ∀ {ks : List BankEntry}, (∀ w ∈ keptWires ks, w ∈ cascadeExtraWires C) →
      ∀ w ∈ keptWires ks, b2 w = b1 w := fun hs w hw => h w (hs w hw)
  exact ⟨
    (h C.k1 (by simp [cascadeExtraWires])).trans hk.b1,
    hk.b2.congr (sub fun w hw => by simp [cascadeExtraWires, hw]),
    hk.b3.congr (sub fun w hw => by simp [cascadeExtraWires, hw]),
    hk.b4.congr (sub fun w hw => by simp [cascadeExtraWires, hw]),
    hk.b5.congr (sub fun w hw => by simp [cascadeExtraWires, hw]),
    hk.b6.congr (sub fun w hw => by simp [cascadeExtraWires, hw])⟩

theorem toom4CascadeFwdR34_spec (y3_0 : Wire) (I : InterpRegs) (pool : Pool)
    (hnd : ([y3_0] ++ W4_Toom4_Sem7a.interpRegsWires I ++ pool).Nodup)
    (hI : InterpRegsLenR34 I) (hpoolLen : 78 ≤ pool.length)
    (y0r y1 y2 y3 : Nat) (hy0r : y0r < 2 ^ 63) (hy1 : y1 < 2 ^ 64) (hy2 : y2 < 2 ^ 64) (hy3 : y3 < 2 ^ 64)
    (s0 : State) (m : List Bool)
    (hy3_0 : (s0.basis y3_0).toNat = y3 % 2)
    (hIv : InterpValuesR34 y0r y1 y2 y3 I s0.basis)
    (hpool0 : AllZero pool s0.basis) :
    let res := toom4CascadeFwdR34 y3_0 I pool
    let c4_130 := res.2.1
    let C := res.2.2.1
    let p39 := res.2.2.2
    let out := run res.1 m s0
    c4_130.length = 130 ∧
    C.c6 = C.c6_0 :: C.c6_1 :: I.r6Hi ∧
    pool.length - 8 ≤ p39.length ∧
    List.Perm (c4_130 ++ cascadeExtraWires C ++ p39) (I.c4 ++ pool) ∧
    out.phase = s0.phase ∧
    CascadeValues y0r y1 y2 y3 { I with c4 := c4_130 } C out.basis ∧
    AllZero p39 out.basis ∧
    (∃ av : CascadeAv,
      CascadeAvRelR34 C p39.length av ∧
      CascadeLayoutsR34 C av ∧
      CascadeKeptBitsR34 y0r y1 y2 y3 C out.basis) ∧
    ∀ q, q ∉ W4_Toom4_Sem7a.interpRegsWires I ++ pool → out.basis q = s0.basis q := by
  obtain ⟨hr0_l, hc1_l, hc2_l, hc3_l, hc4_l, hc5_l, hr6_l⟩ := hI
  have hIw : ∀ w, (W4_Toom4_Sem7a.interpRegsWires I).count w =
      I.r0Hi.count w + I.c1Hi.count w + I.c2.count w + I.c3.count w +
      I.c4.count w + I.c5Hi.count w + I.r6Hi.count w := fun w => by
    simp only [W4_Toom4_Sem7a.interpRegsWires, List.count_append]
  have hsl1a_l : (W4_Toom4_Square.slice I.r0Hi 62 125).length = 63 := W4_Toom4_Square.slice_length_of_le I.r0Hi 62 125 (by omega)
  have hsl1b_l : (W4_Toom4_Square.slice I.c1Hi 0 63).length = 63 := W4_Toom4_Square.slice_length_of_le I.c1Hi 0 63 (by omega)
  have hsl2_l : (W4_Toom4_Square.slice I.c1Hi 63 128).length = 65 := W4_Toom4_Square.slice_length_of_le I.c1Hi 63 128 (by omega)
  have hsl3_l : (W4_Toom4_Square.slice I.c2 64 130).length = 66 := W4_Toom4_Square.slice_length_of_le I.c2 64 130 (by omega)
  have hsl4_l : (W4_Toom4_Square.slice I.c3 64 130).length = 66 := W4_Toom4_Square.slice_length_of_le I.c3 64 130 (by omega)
  have hsl6_l : (W4_Toom4_Square.slice I.c5Hi 63 128).length = 65 := W4_Toom4_Square.slice_length_of_le I.c5Hi 63 128 (by omega)
  unfold toom4CascadeFwdR34
  dsimp (config := { etaStruct := .none }) only
  -- Peel pool perms
  have ha1 := alloc1_perm pool (by omega)
  rcases h1a : alloc1 pool with ⟨k1, p0⟩; rw [h1a] at ha1; dsimp (config := { etaStruct := .none }) only at ha1 ⊢; clear h1a
  have ha62 := alloc_perm 62 p0 (by omega)
  rcases h1b : alloc 62 p0 with ⟨cs62, p0a⟩; rw [h1b] at ha62; dsimp (config := { etaStruct := .none }) only at ha62 ⊢; clear h1b
  have hr62 := release_perm cs62 p0a
  obtain ⟨pool1, hp1e⟩ : ∃ z, release cs62 p0a = z := ⟨_, rfl⟩; rw [hp1e] at hr62 ⊢; clear hp1e
  have hC1 : ∀ w, [k1].count w + pool1.count w = pool.count w := fun w => by
    have := ha1.2.count_eq (a := w); have := ha62.2.2.count_eq (a := w); have := hr62.2.count_eq (a := w)
    simp only [List.count_append, List.count_cons, List.count_nil] at *; omega
  have hC1a : ∀ w, [k1].count w + cs62.count w + p0a.count w = pool.count w := fun w => by
    have := ha1.2.count_eq (a := w); have := ha62.2.2.count_eq (a := w)
    simp only [List.count_append, List.count_cons, List.count_nil] at *; omega
  have hp1_l : pool1.length = pool.length - 1 := by
    have := hr62.1; have := ha62.2.1; have := ha62.1; have := ha1.1; omega
  have h2p := addKBC_pool_perm (W4_Toom4_Square.slice I.c1Hi 63 128) I.c2 (some k1) none pool1
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hC1 w; have := W4_Toom4_Square.count_slice_le I.c1Hi 63 128 w
      simp only [W4_Toom4_Sem.optL_some, W4_Toom4_Sem.optL_none, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by omega) (by omega) (le_kbcCap_of_le_two_mul (by omega))
  rcases h2 : addKBC (W4_Toom4_Square.slice I.c1Hi 63 128) I.c2 (some k1) none pool1 with ⟨p2, kc2, pool2⟩
  rw [h2] at h2p; dsimp (config := { etaStruct := .none }) only at h2p ⊢
  have hkc2_le := addKBC_kept_le_one (W4_Toom4_Square.slice I.c1Hi 63 128) I.c2 (some k1) none pool1 (by omega) (by omega) (by omega)
  rw [h2] at hkc2_le; dsimp only at hkc2_le
  have hp2_l : kc2.length + pool2.length = pool1.length := perm_len_kept_r34 h2p.2
  have hC2 : ∀ w, [k1].count w + (keptWires kc2).count w + pool2.count w = pool.count w := fun w => by
    have := hC1 w; have := h2p.2.count_eq (a := w); simp only [List.count_append] at *; omega
  have h3p := addKBC_pool_perm (W4_Toom4_Square.slice I.c2 64 130) I.c3 none none pool2
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hC2 w; have := W4_Toom4_Square.count_slice_le I.c2 64 130 w
      simp only [W4_Toom4_Sem.optL_none, List.count_append, List.count_nil] at *; omega)
    (by omega) (by omega) (le_kbcCap_of_le_two_mul (by omega))
  rcases h3 : addKBC (W4_Toom4_Square.slice I.c2 64 130) I.c3 none none pool2 with ⟨p3, kc3, pool3⟩
  rw [h3] at h3p; dsimp (config := { etaStruct := .none }) only at h3p ⊢
  have hkc3_le := addKBC_kept_le_one (W4_Toom4_Square.slice I.c2 64 130) I.c3 none none pool2 (by omega) (by omega) (by omega)
  rw [h3] at hkc3_le; dsimp only at hkc3_le
  have hp3_l : kc3.length + pool3.length = pool2.length := perm_len_kept_r34 h3p.2
  have hC3 : ∀ w, [k1].count w + (keptWires kc2).count w + (keptWires kc3).count w + pool3.count w = pool.count w := fun w => by
    have := hC2 w; have := h3p.2.count_eq (a := w); simp only [List.count_append] at *; omega
  have h4p := rsubKBC_pool_perm (W4_Toom4_Square.slice I.c3 64 130) I.c4 pool3
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hC3 w; have := W4_Toom4_Square.count_slice_le I.c3 64 130 w
      simp only [List.count_append] at *; omega)
    (by omega) (by omega) (by omega) (le_kbcCap_of_le_two_mul (by omega))
  rcases h4 : rsubKBC (W4_Toom4_Square.slice I.c3 64 130) I.c4 pool3 with ⟨p4, kc4, pool4⟩
  rw [h4] at h4p; dsimp (config := { etaStruct := .none }) only at h4p ⊢
  have hkc4_le := rsubKBC_kept_le_one (W4_Toom4_Square.slice I.c3 64 130) I.c4 pool3 (by omega) (by omega) (by omega)
  rw [h4] at hkc4_le; dsimp only at hkc4_le
  have hp4_l : kc4.length + pool4.length = pool3.length := perm_len_kept_r34 h4p.2.2
  have hsh := shrinkTop_perm I.c4 1 pool4 (by omega)
  rcases hshe : shrinkTop I.c4 1 pool4 with ⟨c4_130, pool4a⟩
  rw [hshe] at hsh; dsimp (config := { etaStruct := .none }) only at hsh ⊢
  have hc4_130_l : c4_130.length = 130 := by omega
  have hp4a_l : pool4a.length = pool4.length + 1 := by omega
  have hC4a : ∀ w, c4_130.count w + [k1].count w + (keptWires kc2).count w + (keptWires kc3).count w +
      (keptWires kc4).count w + pool4a.count w = I.c4.count w + pool.count w := fun w => by
    have := hC3 w; have := h4p.2.2.count_eq (a := w); have := hsh.2.2.count_eq (a := w)
    simp only [List.count_append] at *; omega
  have hsl5_l : (W4_Toom4_Square.slice c4_130 65 130).length = 65 := W4_Toom4_Square.slice_length_of_le c4_130 65 130 (by omega)
  have h5p := addKBC_pool_perm (W4_Toom4_Square.slice c4_130 65 130) I.c5Hi none none pool4a
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hC4a w; have := W4_Toom4_Square.count_slice_le c4_130 65 130 w
      simp only [W4_Toom4_Sem.optL_none, List.count_append, List.count_nil] at *; omega)
    (by omega) (by omega) (le_kbcCap_of_le_two_mul (by omega))
  rcases h5 : addKBC (W4_Toom4_Square.slice c4_130 65 130) I.c5Hi none none pool4a with ⟨p5, kc5, pool5⟩
  rw [h5] at h5p; dsimp (config := { etaStruct := .none }) only at h5p ⊢
  have hkc5_le := addKBC_kept_le_one (W4_Toom4_Square.slice c4_130 65 130) I.c5Hi none none pool4a (by omega) (by omega) (by omega)
  rw [h5] at hkc5_le; dsimp only at hkc5_le
  have hp5_l : kc5.length + pool5.length = pool4a.length := perm_len_kept_r34 h5p.2
  have ha6 := alloc2_perm pool5 (by omega)
  rcases h6a : alloc2 pool5 with ⟨c6_0, c6_1, pool6⟩; rw [h6a] at ha6; dsimp (config := { etaStruct := .none }) only at ha6 ⊢; clear h6a
  set c6 := c6_0 :: c6_1 :: I.r6Hi
  have hc6_l : c6.length = 128 := by simp [c6, hr6_l]
  have hCa : ∀ w, c4_130.count w + [k1].count w + (keptWires kc2).count w + (keptWires kc3).count w +
      (keptWires kc4).count w + (keptWires kc5).count w + [c6_0, c6_1].count w + pool6.count w =
      I.c4.count w + pool.count w := fun w => by
    have := hC4a w; have := h5p.2.count_eq (a := w); have := ha6.2.2.count_eq (a := w)
    simp only [List.count_append, List.count_cons, List.count_nil] at *; omega
  have h6p := addKBC_pool_perm (W4_Toom4_Square.slice I.c5Hi 63 128) c6 none none pool6
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hCa w; have := W4_Toom4_Square.count_slice_le I.c5Hi 63 128 w
      simp only [W4_Toom4_Sem.optL_none, c6, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by omega) (by omega) (le_kbcCap_of_le_two_mul (by omega))
  rcases h6 : addKBC (W4_Toom4_Square.slice I.c5Hi 63 128) c6 none none pool6 with ⟨p6, kc6, pool7⟩
  rw [h6] at h6p; dsimp (config := { etaStruct := .none }) only at h6p ⊢
  have hkc6_le := addKBC_kept_le_one (W4_Toom4_Square.slice I.c5Hi 63 128) c6 none none pool6 (by omega) (by omega) (by omega)
  rw [h6] at hkc6_le; dsimp only at hkc6_le
  have hp6_l : kc6.length + pool7.length = pool6.length := perm_len_kept_r34 h6p.2
  have hC6 : ∀ w, c4_130.count w + [k1].count w + (keptWires kc2).count w + (keptWires kc3).count w +
      (keptWires kc4).count w + (keptWires kc5).count w + (keptWires kc6).count w + [c6_0, c6_1].count w + pool7.count w =
      I.c4.count w + pool.count w := fun w => by
    have := hCa w; have := h6p.2.count_eq (a := w); simp only [List.count_append] at *; omega
  set C : CascadeState := ⟨k1, kc2, kc3, kc4, kc5, kc6, c6_0, c6_1, c6⟩
  have hPermAll : List.Perm (c4_130 ++ cascadeExtraWires C ++ pool7) (I.c4 ++ pool) :=
    W4_Toom4_Sem7a.perm_of_count_eq fun w => by
      have := hC6 w; simp only [cascadeExtraWires, C, List.count_append]; omega
  set av : CascadeAv := ⟨pool1.length, pool2.length, pool3.length, pool4.length, pool5.length, pool7.length⟩
  have havRel : CascadeAvRelR34 C pool7.length av :=
    ⟨rfl, by dsimp [av, C]; omega, by dsimp [av, C]; omega, by dsimp [av, C]; omega,
     by dsimp [av, C]; omega, by dsimp [av, C]; omega, by dsimp [av]; omega, by dsimp [av]; omega⟩
  have hLay : CascadeLayoutsR34 C av :=
    ⟨by simpa [hc2_l, av, C] using h2p.1,
     by simpa [hc3_l, av, C] using h3p.1,
     by simpa [hc4_l, av, C] using h4p.2.1,
     by simpa [hc5_l, av, C] using h5p.1,
     by simpa [hc6_l, av, C] using h6p.1⟩
  have hp7_ge : pool.length - 8 ≤ pool7.length := by omega
  -- Now trace `run`
  obtain ⟨hv_r0, hv_c1, hv_c2, hv_c3, hv_c4, hv_c4_top, hv_c5, hv_r6⟩ := hIv
  obtain ⟨hk1_lt, hk2_lt, hk3_lt, hk4_lt, hk5_lt, hk6_lt⟩ := cascade_bounds_r34 hy0r hy1 hy2 hy3
  have hm1 : (((2 * y0r + 1) * y1) % 2 ^ 63 + cv_r0Hi y0r / 2 ^ 62) % 2 ^ 63 = cv_k1 y0r y1 % 2 ^ 63 ∧
      ((2 * y0r + 1) * y1) / 2 ^ 63 + (decide (2 ^ 63 ≤ ((2 * y0r + 1) * y1) % 2 ^ 63 + cv_r0Hi y0r / 2 ^ 62)).toNat =
        cv_k1 y0r y1 / 2 ^ 63 := by
    unfold cv_k1
    have hq := Nat.div_add_mod ((2 * y0r + 1) * y1) (2 ^ 63)
    have hlt : cv_r0Hi y0r / 2 ^ 62 < 2 ^ 63 := by
      unfold cv_r0Hi
      have hsq : y0r * y0r + y0r < 2 ^ 126 := by
        have h1 : y0r + 1 ≤ 2 ^ 63 := Nat.succ_le_of_lt hy0r
        calc y0r * y0r + y0r = y0r * (y0r + 1) := by ring
          _ < 2 ^ 63 * 2 ^ 63 := Nat.mul_lt_mul_of_lt_of_le hy0r h1 (by norm_num)
          _ = 2 ^ 126 := by norm_num
      have hdiv : (y0r * y0r + y0r) / 2 < 2 ^ 125 := by omega
      omega
    by_cases hc : 2 ^ 63 ≤ ((2 * y0r + 1) * y1) % 2 ^ 63 + cv_r0Hi y0r / 2 ^ 62
    · simp only [decide_eq_true hc, Bool.toNat_true]; constructor <;> omega
    · simp only [decide_eq_false hc, Bool.toNat_false]; constructor <;> omega
  set p1 := addGidney (W4_Toom4_Square.slice I.r0Hi 62 125) (W4_Toom4_Square.slice I.c1Hi 0 63) cs62 none (some k1)
  simp only [List.append_assoc]
  obtain ⟨mA, mB, hrAB⟩ := run_append2 (p1 ++ p2 ++ p3 ++ p4) (p5 ++ [.CX y3_0 c6_0] ++ p6) m s0
  rw [show p1 ++ (p2 ++ (p3 ++ (p4 ++ (p5 ++ ([.CX y3_0 c6_0] ++ p6))))) = (p1 ++ p2 ++ p3 ++ p4) ++ (p5 ++ [.CX y3_0 c6_0] ++ p6) by simp [List.append_assoc]]
  rw [hrAB]; clear hrAB
  obtain ⟨m123, m4, hr4⟩ := run_append2 (p1 ++ p2 ++ p3) p4 mA s0; rw [hr4]; clear hr4
  obtain ⟨m12, m3, hr3⟩ := run_append2 (p1 ++ p2) p3 m123 s0; rw [hr3]; clear hr3
  obtain ⟨m1, m2, hr2⟩ := run_append2 p1 p2 m12 s0; rw [hr2]; clear hr2
  -- Step 1: addGidney
  have hcs62_0 : AllZero cs62 s0.basis := hpool0.sub cs62 fun w => by have := hC1a w; omega
  have hk1_0 : s0.basis k1 = false := hpool0.mem_of_count (by have := hC1a k1; simp at this; omega)
  have hc1_split_nd : (W4_Toom4_Square.slice I.c1Hi 0 63 ++ W4_Toom4_Square.slice I.c1Hi 63 128).Nodup := by
    have heq : W4_Toom4_Square.slice I.c1Hi 0 63 ++ W4_Toom4_Square.slice I.c1Hi 63 128 = I.c1Hi := by
      simp only [W4_Toom4_Square.slice, List.drop_zero]; rw [show 128 - 63 = (I.c1Hi.drop 63).length by simp [hc1_l], List.take_length]
      exact List.take_append_drop 63 I.c1Hi
    rw [heq]; exact nodup_of_count_le_local hnd fun w => by have := hIw w; simp only [List.count_append]; omega
  have hs0_c1_lo : regValue (W4_Toom4_Square.slice I.c1Hi 0 63) s0.basis = ((2 * y0r + 1) * y1) % 2 ^ 63 := by
    rw [regValue_slice_eq, Nat.pow_zero, Nat.div_one, Nat.sub_zero, hv_c1,
      (W4_Toom4_L2.interpL2_arith y0r y1 y2 y3 hy0r hy1 hy2 hy3).c1h]
  have hs0_c1_hi : regValue (W4_Toom4_Square.slice I.c1Hi 63 128) s0.basis = ((2 * y0r + 1) * y1) / 2 ^ 63 := by
    rw [regValue_slice_hi_r34 (by omega), hv_c1,
      (W4_Toom4_L2.interpL2_arith y0r y1 y2 y3 hy0r hy1 hy2 hy3).c1h]
  have hs0_sl1a : regValue (W4_Toom4_Square.slice I.r0Hi 62 125) s0.basis = cv_r0Hi y0r / 2 ^ 62 := by
    rw [regValue_slice_hi_r34 (by omega), hv_r0]; rfl
  have ho1 := addGidney_spec (W4_Toom4_Square.slice I.r0Hi 62 125) (W4_Toom4_Square.slice I.c1Hi 0 63) cs62 none (some k1)
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hC1a w; have := W4_Toom4_Square.count_slice_le I.r0Hi 62 125 w; have := W4_Toom4_Square.count_slice_le I.c1Hi 0 63 w
      simp only [W4_Toom4_Sem.optL_none, W4_Toom4_Sem.optL_some, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by omega) (by omega) (by rw [hsl1b_l, ha62.1]) s0 m1 hcs62_0
  obtain ⟨s1, hs1e⟩ : ∃ z, run p1 m1 s0 = z := ⟨_, rfl⟩; rw [hs1e] at ho1 ⊢; clear hs1e
  have ho1_fr : ∀ q, q ∉ W4_Toom4_Square.slice I.c1Hi 0 63 ++ [k1] → s1.basis q = s0.basis q := fun q hq =>
    ho1.2.2.2 q (by simpa [W4_Toom4_Sem.optL_none, W4_Toom4_Sem.optL_some] using hq)
  have ho1_fr_c1 : ∀ q, q ∉ I.c1Hi ++ [k1] → s1.basis q = s0.basis q := fun q hq =>
    ho1_fr q (W4_Toom4_Sem7a.not_mem_of_count_le (fun u => by have := W4_Toom4_Square.count_slice_le I.c1Hi 0 63 u; simp only [List.count_append]; omega) hq)
  have hs1_c1_lo : regValue (W4_Toom4_Square.slice I.c1Hi 0 63) s1.basis = cv_k1 y0r y1 % 2 ^ 63 := by
    rw [ho1.2.1, hsl1b_l, hs0_c1_lo, hs0_sl1a, optVal_none, Nat.add_zero]; exact hm1.1
  have hs1_c1_hi : regValue (W4_Toom4_Square.slice I.c1Hi 63 128) s1.basis = ((2 * y0r + 1) * y1) / 2 ^ 63 := by
    have hc1_eq_sp : W4_Toom4_Square.slice I.c1Hi 0 63 ++ W4_Toom4_Square.slice I.c1Hi 63 128 = I.c1Hi := by
      simp only [W4_Toom4_Square.slice, List.drop_zero]; rw [show 128 - 63 = (I.c1Hi.drop 63).length by simp [hc1_l], List.take_length]
      exact List.take_append_drop 63 I.c1Hi
    rw [regValue_congr (W4_Toom4_Square.slice I.c1Hi 63 128) _ _ (fun w hw => ho1_fr w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd
      (fun u => by
        have := hIw u; have := hC1 u
        have hsp : (W4_Toom4_Square.slice I.c1Hi 0 63).count u + (W4_Toom4_Square.slice I.c1Hi 63 128).count u = I.c1Hi.count u := by
          rw [← List.count_append, hc1_eq_sp]
        simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) hw)), hs0_c1_hi]
  have hs1_c1 : regValue I.c1Hi s1.basis = cv_k1 y0r y1 % 2 ^ 63 + 2 ^ 63 * (((2 * y0r + 1) * y1) / 2 ^ 63) := by
    rw [W4_Toom4_Sem7a.regValue_split_63 I.c1Hi hc1_l s1.basis, hs1_c1_lo, hs1_c1_hi]
  have hs1_k1 : s1.basis k1 = decide (2 ^ 63 ≤ ((2 * y0r + 1) * y1) % 2 ^ 63 + cv_r0Hi y0r / 2 ^ 62) := by
    rw [ho1.2.2.1 k1 rfl, hk1_0, Bool.false_xor, hsl1b_l, hs0_c1_lo, hs0_sl1a, optVal_none, Nat.add_zero]
  have hs1_p1_0 : AllZero pool1 s1.basis :=
    (hpool0.sub pool1 fun w => by have := hC1 w; omega).of_frame ho1_fr_c1
      (fun w hw => W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; have := hC1 u; simp only [List.count_append]; omega) hw)
  have hs1_c2 : regValue I.c2 s1.basis = c2Of (2 * y0r + 1) y1 y2 :=
    (regValue_congr I.c2 _ _ (fun w hw => ho1_fr_c1 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; have := hC1 u; simp only [List.count_append]; omega) hw))).trans hv_c2
  -- Step 2
  have ho2 := addKBC_spec (W4_Toom4_Square.slice I.c1Hi 63 128) I.c2 (some k1) none pool1
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hC1 w; have := W4_Toom4_Square.count_slice_le I.c1Hi 63 128 w
      simp only [W4_Toom4_Sem.optL_some, W4_Toom4_Sem.optL_none, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by omega) (by omega) (le_kbcCap_of_le_two_mul (by omega)) s1 m2 hs1_p1_0
  rw [h2] at ho2; dsimp only at ho2
  obtain ⟨s2, hs2e⟩ : ∃ z, run p2 m2 s1 = z := ⟨_, rfl⟩; rw [hs2e] at ho2 ⊢; clear hs2e
  have ho2_fr : ∀ q, q ∉ I.c2 ++ keptWires kc2 → s2.basis q = s1.basis q := fun q hq =>
    ho2.2.2.2.2.2.2 q (by simpa [W4_Toom4_Sem.optL_none] using hq)
  have hs2_c2 : regValue I.c2 s2.basis = cv_k2 y0r y1 y2 := by
    rw [ho2.2.1, hs1_c1_hi, hs1_c2, hc2_l, optBit_some, hs1_k1, Nat.add_assoc, hm1.2]
    exact Nat.mod_eq_of_lt hk2_lt
  have hs2_b2 : AddKbcKept (((2 * y0r + 1) * y1) / 2 ^ 63) (c2Of (2 * y0r + 1) y1 y2)
      (decide (2 ^ 63 ≤ ((2 * y0r + 1) * y1) % 2 ^ 63 + cv_r0Hi y0r / 2 ^ 62)) kc2 s2.basis := by
    simpa only [hs1_c1_hi, hs1_c2, optBit_some, hs1_k1] using ho2.2.2.2.1
  have hs2_p2_0 : AllZero pool2 s2.basis :=
    (hs1_p1_0.sub pool2 fun w => by have := hC1 w; have := hC2 w; omega).of_frame ho2_fr
      (fun w hw => W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; have := hC2 u; simp only [List.count_append]; omega) hw)
  have hs2_c3 : regValue I.c3 s2.basis = c3Of (2 * y0r + 1) y1 y2 y3 :=
    (regValue_congr I.c3 _ _ (fun w hw => (ho2_fr w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; have := hC2 u; simp only [List.count_append]; omega) hw)).trans
      (ho1_fr_c1 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; have := hC1 u; simp only [List.count_append]; omega) hw)))).trans hv_c3
  -- Step 3
  have ho3 := addKBC_spec (W4_Toom4_Square.slice I.c2 64 130) I.c3 none none pool2
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hC2 w; have := W4_Toom4_Square.count_slice_le I.c2 64 130 w
      simp only [W4_Toom4_Sem.optL_none, List.count_append, List.count_nil] at *; omega)
    (by omega) (by omega) (le_kbcCap_of_le_two_mul (by omega)) s2 m3 hs2_p2_0
  rw [h3] at ho3; dsimp only at ho3
  obtain ⟨s3, hs3e⟩ : ∃ z, run p3 m3 s2 = z := ⟨_, rfl⟩; rw [hs3e] at ho3 ⊢; clear hs3e
  have ho3_fr : ∀ q, q ∉ I.c3 ++ keptWires kc3 → s3.basis q = s2.basis q := fun q hq =>
    ho3.2.2.2.2.2.2 q (by simpa [W4_Toom4_Sem.optL_none] using hq)
  have hs2_sl3 : regValue (W4_Toom4_Square.slice I.c2 64 130) s2.basis = cv_k2 y0r y1 y2 / 2 ^ 64 := by
    rw [regValue_slice_hi_r34 (by omega), hs2_c2]
  have hs3_c3 : regValue I.c3 s3.basis = cv_k3 y0r y1 y2 y3 := by
    rw [ho3.2.1, hs2_sl3, hs2_c3, hc3_l, optBit_none, Bool.toNat_false, Nat.add_zero]
    exact Nat.mod_eq_of_lt hk3_lt
  have hs3_b3 : AddKbcKept (cv_k2 y0r y1 y2 / 2 ^ 64) (c3Of (2 * y0r + 1) y1 y2 y3) false kc3 s3.basis := by
    simpa only [hs2_sl3, hs2_c3, optBit_none] using ho3.2.2.2.1
  have hs3_p3_0 : AllZero pool3 s3.basis :=
    (hs2_p2_0.sub pool3 fun w => by have := hC2 w; have := hC3 w; omega).of_frame ho3_fr
      (fun w hw => W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; have := hC3 u; simp only [List.count_append]; omega) hw)
  have hs3_c4 : regValue I.c4 s3.basis = ivR34_nc4_131 y1 y2 y3 :=
    (regValue_congr I.c4 _ _ (fun w hw => ((ho3_fr w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; have := hC3 u; simp only [List.count_append]; omega) hw)).trans
      (ho2_fr w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; have := hC2 u; simp only [List.count_append]; omega) hw))).trans
      (ho1_fr_c1 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; have := hC1 u; simp only [List.count_append]; omega) hw)))).trans hv_c4
  -- Step 4: rsubKBC (W4_Toom4_Square.slice I.c3 64 130) I.c4 pool3
  have ho4 := rsubKBC_spec (W4_Toom4_Square.slice I.c3 64 130) I.c4 pool3
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hC3 w; have := W4_Toom4_Square.count_slice_le I.c3 64 130 w; simp only [List.count_append] at *; omega)
    (by omega) (by omega) (by omega) (le_kbcCap_of_le_two_mul (by omega)) s3 m4 hs3_p3_0
  rw [h4] at ho4; dsimp only at ho4
  obtain ⟨s4, hs4e⟩ : ∃ z, run p4 m4 s3 = z := ⟨_, rfl⟩; rw [hs4e] at ho4 ⊢; clear hs4e
  have ho4_fr : ∀ q, q ∉ I.c4 ++ keptWires kc4 → s4.basis q = s3.basis q := ho4.2.2.2.2.2.2
  have hs3_sl4 : regValue (W4_Toom4_Square.slice I.c3 64 130) s3.basis = cv_k3 y0r y1 y2 y3 / 2 ^ 64 := by
    rw [regValue_slice_hi_r34 (by omega), hs3_c3]
  have hs4_c4_131 : regValue I.c4 s4.basis = cv_k4 y0r y1 y2 y3 := by
    rw [ho4.2.1, hs3_sl4, hs3_c4, hc4_l]
    have hdef : cv_k4 y0r y1 y2 y3 = cv_k3 y0r y1 y2 y3 / 2 ^ 64 + iv_c4 y1 y2 y3 := by
      unfold cv_k4 iv_c4; exact Nat.add_comm _ _
    have hc4_lt : iv_c4 y1 y2 y3 < 2 ^ 130 := (W4_Toom4_L2.interpL2_arith y0r y1 y2 y3 hy0r hy1 hy2 hy3).l12
    unfold ivR34_nc4_131; omega
  have hs4_c4_130 : regValue c4_130 s4.basis = cv_k4 y0r y1 y2 y3 := by
    have hc4_def : c4_130 = I.c4.take 130 := by unfold shrinkTop at hshe; simp [hc4_l] at hshe; exact hshe.1.symm
    rw [hc4_def, regValue_take_eq, hs4_c4_131]; exact Nat.mod_eq_of_lt hk4_lt
  have hs4_top_0 : ∀ w ∈ (I.c4.drop 130), s4.basis w = false := by
    have hdrop_v : regValue (I.c4.drop 130) s4.basis = 0 := by
      rw [regValue_drop_eq, hs4_c4_131]; exact Nat.div_eq_of_lt hk4_lt
    exact (allZero_iff_regValue_zero (I.c4.drop 130) s4.basis).mpr hdrop_v
  have hs4_b4 : RsubKbcKept (cv_k3 y0r y1 y2 y3 / 2 ^ 64) (ivR34_nc4_131 y1 y2 y3) kc4 s4.basis := by
    simpa only [hs3_sl4, hs3_c4] using ho4.2.2.1
  have hs4_p4_0 : AllZero pool4 s4.basis :=
    (hs3_p3_0.sub pool4 fun w => by have := hC3 w; have := h4p.2.2.count_eq (a := w); simp only [List.count_append] at *; omega).of_frame ho4_fr
      (fun w hw => W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hIw u; have := hC3 u; have := h4p.2.2.count_eq (a := u); simp only [List.count_append] at *; omega) hw)
  have hs4_p4a_0 : AllZero pool4a s4.basis := fun w hw => by
    have hmem : w ∈ I.c4.drop 130 ∨ w ∈ pool4 := by
      have : pool4a = (I.c4.drop 130).reverse ++ pool4 := by unfold shrinkTop at hshe; simp [release, hc4_l] at hshe; exact hshe.2.symm
      rw [this] at hw; simpa using hw
    rcases hmem with hd | hp
    · exact hs4_top_0 w hd
    · exact hs4_p4_0 w hp
  -- Block B: p5 ++ [.CX y3_0 c6_0] ++ p6
  obtain ⟨m5, mCX, m6, hrunB⟩ := run_append3 p5 [.CX y3_0 c6_0] p6 mB s4; rw [hrunB]; clear hrunB
  have h40 : ∀ q, q ∉ I.c1Hi ++ I.c2 ++ I.c3 ++ I.c4 ++ [k1] ++ keptWires kc2 ++ keptWires kc3 ++ keptWires kc4 →
      s4.basis q = s0.basis q := fun q hq => by
    rw [ho4_fr q (W4_Toom4_Sem7a.not_mem_of_count_le (fun u => by simp only [List.count_append]; omega) hq),
      ho3_fr q (W4_Toom4_Sem7a.not_mem_of_count_le (fun u => by simp only [List.count_append]; omega) hq),
      ho2_fr q (W4_Toom4_Sem7a.not_mem_of_count_le (fun u => by simp only [List.count_append]; omega) hq),
      ho1_fr_c1 q (W4_Toom4_Sem7a.not_mem_of_count_le (fun u => by simp only [List.count_append]; omega) hq)]
  have hC4_tot : ∀ w, [k1].count w + (keptWires kc2).count w + (keptWires kc3).count w +
      (keptWires kc4).count w + pool4.count w = pool.count w := fun w => by
    have := hC3 w; have := h4p.2.2.count_eq (a := w); simp only [List.count_append] at *; omega
  have hs4_c5 : regValue I.c5Hi s4.basis = y2 * y3 :=
    (regValue_congr I.c5Hi _ _ (fun w hw => h40 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; have := hC4_tot u; simp only [List.count_append]; omega) hw))).trans
      (hv_c5.trans (W4_Toom4_L2.interpL2_arith y0r y1 y2 y3 hy0r hy1 hy2 hy3).c5h)
  -- Step 5
  have ho5 := addKBC_spec (W4_Toom4_Square.slice c4_130 65 130) I.c5Hi none none pool4a
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hC4a w; have := W4_Toom4_Square.count_slice_le c4_130 65 130 w
      simp only [W4_Toom4_Sem.optL_none, List.count_append, List.count_nil] at *; omega)
    (by omega) (by omega) (le_kbcCap_of_le_two_mul (by omega)) s4 m5 hs4_p4a_0
  rw [h5] at ho5; dsimp only at ho5
  obtain ⟨s5, hs5e⟩ : ∃ z, run p5 m5 s4 = z := ⟨_, rfl⟩; rw [hs5e] at ho5 ⊢; clear hs5e
  have ho5_fr : ∀ q, q ∉ I.c5Hi ++ keptWires kc5 → s5.basis q = s4.basis q := fun q hq =>
    ho5.2.2.2.2.2.2 q (by simpa [W4_Toom4_Sem.optL_none] using hq)
  have hs4_sl5 : regValue (W4_Toom4_Square.slice c4_130 65 130) s4.basis = cv_k4 y0r y1 y2 y3 / 2 ^ 65 := by
    rw [regValue_slice_hi_r34 (by omega), hs4_c4_130]
  have hs5_c5 : regValue I.c5Hi s5.basis = cv_k5 y0r y1 y2 y3 := by
    rw [ho5.2.1, hs4_sl5, hs4_c5, hc5_l, optBit_none, Bool.toNat_false, Nat.add_zero]
    exact Nat.mod_eq_of_lt hk5_lt
  have hs5_b5 : AddKbcKept (cv_k4 y0r y1 y2 y3 / 2 ^ 65) (y2 * y3) false kc5 s5.basis := by
    simpa only [hs4_sl5, hs4_c5, optBit_none] using ho5.2.2.2.1
  have hs5_p5_0 : AllZero pool5 s5.basis :=
    (hs4_p4a_0.sub pool5 fun w => by have := h5p.2.count_eq (a := w); simp only [List.count_append] at *; omega).of_frame ho5_fr
      (fun w hw => W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hIw u; have := hC4a u; have := h5p.2.count_eq (a := u); simp only [List.count_append] at *; omega) hw)
  have hs5_c6_0 : s5.basis c6_0 = false := hs5_p5_0.mem_of_count (by have := ha6.2.2.count_eq (a := c6_0); simp at this; omega)
  have hs5_c6_1 : s5.basis c6_1 = false := hs5_p5_0.mem_of_count (by have := ha6.2.2.count_eq (a := c6_1); simp only [List.count_cons, List.count_nil, beq_self_eq_true, ↓reduceIte] at this; omega)
  have hs5_p6_0 : AllZero pool6 s5.basis := hs5_p5_0.sub pool6 fun w => by have := ha6.2.2.count_eq (a := w); simp only [List.count_cons] at this; omega
  have hs5_y3_0 : (s5.basis y3_0).toNat = y3 % 2 := by
    rw [ho5_fr y3_0 (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; have := hCa u; simp only [List.count_append]; omega) (by simp : y3_0 ∈ [y3_0])),
      h40 y3_0 (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; have := hC4_tot u; simp only [List.count_append]; omega) (by simp : y3_0 ∈ [y3_0])), hy3_0]
  have hs5_r6 : regValue I.r6Hi s5.basis = (y3 * y3) / 4 :=
    (regValue_congr I.r6Hi _ _ (fun w hw => (ho5_fr w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; have := hCa u; simp only [List.count_append]; omega) hw)).trans
      (h40 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; have := hC4_tot u; simp only [List.count_append]; omega) hw)))).trans hv_r6
  -- Step CX + Step 6
  have hcx := run_CX_spec_r34 y3_0 c6_0 s5 mCX
  obtain ⟨s5b, hs5be⟩ : ∃ z, run [.CX y3_0 c6_0] mCX s5 = z := ⟨_, rfl⟩; rw [hs5be] at hcx ⊢; clear hs5be
  have hc6_ne : c6_1 ≠ c6_0 := by
    have hnd2 : [c6_0, c6_1].Nodup := nodup_of_count_le_local hnd fun u => by have := hIw u; have := hCa u; simp only [List.count_append]; omega
    rw [List.nodup_cons] at hnd2; intro he; exact hnd2.1 (by simp [he])
  have hs5b_c6_0 : (s5b.basis c6_0).toNat = y3 % 2 := by rw [hcx.2.1, hs5_c6_0, Bool.false_xor, hs5_y3_0]
  have hs5b_c6_1 : s5b.basis c6_1 = false := by rw [hcx.2.2 c6_1 hc6_ne, hs5_c6_1]
  have hs5b_r6 : regValue I.r6Hi s5b.basis = (y3 * y3) / 4 :=
    (regValue_congr I.r6Hi _ _ (fun w hw => hcx.2.2 w (ne_of_nodup_count_r34 hnd (fun u => by have := hIw u; have := hCa u; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) hw))).trans hs5_r6
  have hs5b_c6 : regValue c6 s5b.basis = c6Of y3 := regValue_r6_full hy3 hs5b_c6_0 hs5b_c6_1 hs5b_r6
  have hs5b_p6_0 : AllZero pool6 s5b.basis := fun w hw => by
    rw [hcx.2.2 w (ne_of_nodup_count_r34 hnd (fun u => by have := hIw u; have := hCa u; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) hw)]; exact hs5_p6_0 w hw
  have hs5b_c5 : regValue I.c5Hi s5b.basis = cv_k5 y0r y1 y2 y3 :=
    (regValue_congr I.c5Hi _ _ (fun w hw => hcx.2.2 w (ne_of_nodup_count_r34 hnd (fun u => by have := hIw u; have := hCa u; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) hw))).trans hs5_c5
  have ho6 := addKBC_spec (W4_Toom4_Square.slice I.c5Hi 63 128) c6 none none pool6
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hCa w; have := W4_Toom4_Square.count_slice_le I.c5Hi 63 128 w
      simp only [W4_Toom4_Sem.optL_none, c6, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by omega) (by omega) (le_kbcCap_of_le_two_mul (by omega)) s5b m6 hs5b_p6_0
  rw [h6] at ho6; dsimp only at ho6
  obtain ⟨s6, hs6e⟩ : ∃ z, run p6 m6 s5b = z := ⟨_, rfl⟩; rw [hs6e] at ho6 ⊢; clear hs6e
  have ho6_fr : ∀ q, q ∉ c6 ++ keptWires kc6 → s6.basis q = s5b.basis q := fun q hq =>
    ho6.2.2.2.2.2.2 q (by simpa [W4_Toom4_Sem.optL_none] using hq)
  have hs5b_sl6 : regValue (W4_Toom4_Square.slice I.c5Hi 63 128) s5b.basis = cv_k5 y0r y1 y2 y3 / 2 ^ 63 := by
    rw [regValue_slice_hi_r34 (by omega), hs5b_c5]
  have hs6_c6 : regValue c6 s6.basis = cv_k6 y0r y1 y2 y3 := by
    rw [ho6.2.1, hs5b_sl6, hs5b_c6, hc6_l, optBit_none, Bool.toNat_false, Nat.add_zero]
    exact Nat.mod_eq_of_lt hk6_lt
  have hs6_b6 : AddKbcKept (cv_k5 y0r y1 y2 y3 / 2 ^ 63) (c6Of y3) false kc6 s6.basis := by
    simpa only [hs5b_sl6, hs5b_c6, optBit_none] using ho6.2.2.2.1
  have hs6_p7_0 : AllZero pool7 s6.basis :=
    (hs5b_p6_0.sub pool7 fun w => by have := h6p.2.count_eq (a := w); simp only [List.count_append] at *; omega).of_frame ho6_fr
      (fun w hw => W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; have := hC6 u; simp only [c6, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)
  -- Frame helpers
  have h65 : ∀ q, q ∉ c6 ++ keptWires kc6 → s6.basis q = s5.basis q := fun q hq =>
    (ho6_fr q hq).trans (hcx.2.2 q (fun he => hq (by simp [c6, he])))
  have h64 : ∀ q, q ∉ I.c5Hi ++ c6 ++ keptWires kc5 ++ keptWires kc6 → s6.basis q = s4.basis q := fun q hq =>
    (h65 q (W4_Toom4_Sem7a.not_mem_of_count_le (fun u => by simp only [List.count_append]; omega) hq)).trans
    (ho5_fr q (W4_Toom4_Sem7a.not_mem_of_count_le (fun u => by simp only [List.count_append]; omega) hq))
  have h63 : ∀ q, q ∉ I.c4 → q ∉ I.c5Hi ++ c6 ++ keptWires kc4 ++ keptWires kc5 ++ keptWires kc6 → s6.basis q = s3.basis q := fun q hqc4 hq =>
    (h64 q (W4_Toom4_Sem7a.not_mem_of_count_le (fun u => by simp only [List.count_append]; omega) hq)).trans
    (ho4_fr q (by simp only [List.mem_append, not_or]; exact ⟨hqc4, fun hm => hq (by simp [hm])⟩))
  have h62 : ∀ q, q ∉ I.c4 → q ∉ I.c3 ++ I.c5Hi ++ c6 ++ keptWires kc3 ++ keptWires kc4 ++ keptWires kc5 ++ keptWires kc6 → s6.basis q = s2.basis q := fun q hqc4 hq =>
    (h63 q hqc4 (W4_Toom4_Sem7a.not_mem_of_count_le (fun u => by simp only [List.count_append]; omega) hq)).trans
    (ho3_fr q (W4_Toom4_Sem7a.not_mem_of_count_le (fun u => by simp only [List.count_append]; omega) hq))
  have h61 : ∀ q, q ∉ I.c4 → q ∉ I.c2 ++ I.c3 ++ I.c5Hi ++ c6 ++ keptWires kc2 ++ keptWires kc3 ++ keptWires kc4 ++ keptWires kc5 ++ keptWires kc6 → s6.basis q = s1.basis q := fun q hqc4 hq =>
    (h62 q hqc4 (W4_Toom4_Sem7a.not_mem_of_count_le (fun u => by simp only [List.count_append]; omega) hq)).trans
    (ho2_fr q (W4_Toom4_Sem7a.not_mem_of_count_le (fun u => by simp only [List.count_append]; omega) hq))
  have hfr_all : ∀ q, q ∉ W4_Toom4_Sem7a.interpRegsWires I ++ pool → s6.basis q = s0.basis q := fun q hq =>
    (h64 q (W4_Toom4_Sem7a.not_mem_of_count_le (fun u => by have := hIw u; have := hC6 u; simp only [c6, List.count_append, List.count_cons, List.count_nil] at *; omega) hq)).trans
    (h40 q (W4_Toom4_Sem7a.not_mem_of_count_le (fun u => by have := hIw u; have := hC4_tot u; simp only [List.count_append]; omega) hq))
  refine ⟨hc4_130_l, trivial, hp7_ge, (by simpa only [List.append_assoc] using hPermAll),
    by rw [ho6.1, hcx.1, ho5.1, ho4.1, ho3.1, ho2.1, ho1.1], ?_, hs6_p7_0, ⟨av, havRel, hLay, ?_⟩, hfr_all⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hs6_c6⟩
    · exact (regValue_congr I.r0Hi _ _ (fun w hw => h61 w
        (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; simp only [List.count_append]; omega) hw)
        (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; have := hC6 u; simp only [c6, List.count_append, List.count_cons, List.count_nil] at *; omega) hw))).trans
        ((regValue_congr I.r0Hi _ _ (fun w hw => ho1_fr_c1 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; have := hC1 u; simp only [List.count_append]; omega) hw))).trans hv_r0)
    · exact (regValue_congr I.c1Hi _ _ (fun w hw => h61 w
        (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; simp only [List.count_append]; omega) hw)
        (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; have := hC6 u; simp only [c6, List.count_append, List.count_cons, List.count_nil] at *; omega) hw))).trans hs1_c1
    · exact (regValue_congr I.c2 _ _ (fun w hw => h62 w
        (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; simp only [List.count_append]; omega) hw)
        (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; have := hC6 u; simp only [c6, List.count_append, List.count_cons, List.count_nil] at *; omega) hw))).trans hs2_c2
    · exact (regValue_congr I.c3 _ _ (fun w hw => h63 w
        (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; simp only [List.count_append]; omega) hw)
        (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; have := hC6 u; simp only [c6, List.count_append, List.count_cons, List.count_nil] at *; omega) hw))).trans hs3_c3
    · exact (regValue_congr c4_130 _ _ (fun w hw => h64 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; have := hC6 u; have := hsh.2.2.count_eq (a := u); simp only [c6, List.count_append, List.count_cons, List.count_nil] at *; omega) hw))).trans hs4_c4_130
    · exact (regValue_congr I.c5Hi _ _ (fun w hw => h65 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; have := hC6 u; simp only [c6, List.count_append, List.count_cons, List.count_nil] at *; omega) hw))).trans hs5_c5
  · exact ⟨
      (h61 k1
        (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; have := hC4_tot u; simp only [List.count_append]; omega) (by simp : k1 ∈ [k1]))
        (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; have := hC6 u; simp only [c6, List.count_append, List.count_cons, List.count_nil] at *; omega) (by simp : k1 ∈ [k1]))).trans hs1_k1,
      hs2_b2.congr (fun w hw => h62 w
        (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; have := hC4_tot u; simp only [C, List.count_append]; omega) hw)
        (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; have := hC6 u; simp only [C, c6, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)),
      hs3_b3.congr (fun w hw => h63 w
        (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; have := hC4_tot u; simp only [C, List.count_append]; omega) hw)
        (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; have := hC6 u; simp only [C, c6, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)),
      hs4_b4.congr (fun w hw => h64 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; have := hC6 u; simp only [C, c6, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)),
      hs5_b5.congr (fun w hw => h65 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; have := hC6 u; simp only [C, c6, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)),
      hs6_b6⟩

theorem toom4CascadeRevR34_spec (y3_0 : Wire) (I : InterpRegs) (c4_130 : List Wire)
    (C : CascadeState) (pool : Pool)
    (hnd : ([y3_0] ++ W4_Toom4_Sem7a.interpRegsWires { I with c4 := c4_130 } ++ cascadeExtraWires C ++ pool).Nodup)
    (hI : W4_Toom4_Sem7a.InterpRegsLen { I with c4 := c4_130 })
    (hc6_eq : C.c6 = C.c6_0 :: C.c6_1 :: I.r6Hi)
    (av : CascadeAv) (havRel : CascadeAvRelR34 C pool.length av) (hLay : CascadeLayoutsR34 C av)
    (y0r y1 y2 y3 : Nat) (hy0r : y0r < 2 ^ 63) (hy1 : y1 < 2 ^ 64) (hy2 : y2 < 2 ^ 64) (hy3 : y3 < 2 ^ 64)
    (s0 : State) (m : List Bool)
    (hy3_0 : (s0.basis y3_0).toNat = y3 % 2)
    (hCv : CascadeValues y0r y1 y2 y3 { I with c4 := c4_130 } C s0.basis)
    (hKb : CascadeKeptBitsR34 y0r y1 y2 y3 C s0.basis)
    (hpool0 : AllZero pool s0.basis) :
    let res := toom4CascadeRevR34 y3_0 I c4_130 C pool
    let c4_131 := res.2.1
    let p43 := res.2.2
    let out := run res.1 m s0
    c4_131.length = 131 ∧
    List.Perm (c4_131 ++ p43) (c4_130 ++ cascadeExtraWires C ++ pool) ∧
    out.phase = s0.phase ∧
    InterpValuesR34 y0r y1 y2 y3 { I with c4 := c4_131 } out.basis ∧
    AllZero p43 out.basis ∧
    ∀ q, q ∉ W4_Toom4_Sem7a.interpRegsWires { I with c4 := c4_130 } ++ cascadeExtraWires C ++ pool → out.basis q = s0.basis q := by
  obtain ⟨hr0_l, hc1_l, hc2_l, hc3_l, hc4_l, hc5_l, hr6_l⟩ := hI
  dsimp only at hr0_l hc1_l hc2_l hc3_l hc4_l hc5_l hr6_l
  have hc6_l : C.c6.length = 128 := by rw [hc6_eq]; simp [hr6_l]
  have hIw : ∀ w, (W4_Toom4_Sem7a.interpRegsWires { I with c4 := c4_130 }).count w =
      I.r0Hi.count w + I.c1Hi.count w + I.c2.count w + I.c3.count w + c4_130.count w + I.c5Hi.count w + I.r6Hi.count w := fun w => by
    simp only [W4_Toom4_Sem7a.interpRegsWires, List.count_append]
  have hCw : ∀ w, (cascadeExtraWires C).count w =
      [C.c6_0, C.c6_1].count w + [C.k1].count w + (keptWires C.kc2).count w +
      (keptWires C.kc3).count w + (keptWires C.kc4).count w + (keptWires C.kc5).count w +
      (keptWires C.kc6).count w := fun w => by
    simp only [cascadeExtraWires, List.count_append]
  have hsl1a_l : (W4_Toom4_Square.slice I.r0Hi 62 125).length = 63 := W4_Toom4_Square.slice_length_of_le I.r0Hi 62 125 (by omega)
  have hsl1b_l : (W4_Toom4_Square.slice I.c1Hi 0 63).length = 63 := W4_Toom4_Square.slice_length_of_le I.c1Hi 0 63 (by omega)
  have hsl2_l : (W4_Toom4_Square.slice I.c1Hi 63 128).length = 65 := W4_Toom4_Square.slice_length_of_le I.c1Hi 63 128 (by omega)
  have hsl3_l : (W4_Toom4_Square.slice I.c2 64 130).length = 66 := W4_Toom4_Square.slice_length_of_le I.c2 64 130 (by omega)
  have hsl4_l : (W4_Toom4_Square.slice I.c3 64 130).length = 66 := W4_Toom4_Square.slice_length_of_le I.c3 64 130 (by omega)
  have hsl5_l : (W4_Toom4_Square.slice c4_130 65 130).length = 65 := W4_Toom4_Square.slice_length_of_le c4_130 65 130 (by omega)
  have hsl6_l : (W4_Toom4_Square.slice I.c5Hi 63 128).length = 65 := W4_Toom4_Square.slice_length_of_le I.c5Hi 63 128 (by omega)
  have hp0_l : pool.length = av.a6 := havRel.hEnd
  unfold toom4CascadeRevR34
  dsimp (config := { etaStruct := .none }) only
  -- Peel pool perms
  have h6p := addKBCRev_pool_perm (W4_Toom4_Square.slice I.c5Hi 63 128) C.c6 C.kc6 none none pool
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hCw w; have := W4_Toom4_Square.count_slice_le I.c5Hi 63 128 w
      simp only [W4_Toom4_Sem.optL_none, hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by omega) (by omega) av.a6 (by rw [hc6_l]; exact hLay.l6) (by omega)
  rcases h6 : addKBCRev (W4_Toom4_Square.slice I.c5Hi 63 128) C.c6 C.kc6 none none pool with ⟨p6, pool1⟩
  rw [h6] at h6p; dsimp (config := { etaStruct := .none }) only at h6p ⊢
  have hp1_l : pool1.length = C.kc6.length + av.a6 := by have := perm_len_rev_r34 h6p; omega
  have hrp := release_perm [C.c6_0, C.c6_1] pool1
  obtain ⟨pool2, hr⟩ : ∃ z, release [C.c6_0, C.c6_1] pool1 = z := ⟨_, rfl⟩; rw [hr] at hrp ⊢
  have hp2_l : pool2.length = av.a5 := by have := hrp.1; have := havRel.h6; simp at *; omega
  have hR6 : ∀ w, pool2.count w = [C.c6_0, C.c6_1].count w + (keptWires C.kc6).count w + pool.count w := fun w => by
    have := h6p.count_eq (a := w); have := hrp.2.count_eq (a := w); simp only [List.count_append] at *; omega
  have h5p := addKBCRev_pool_perm (W4_Toom4_Square.slice c4_130 65 130) I.c5Hi C.kc5 none none pool2
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hCw w; have := hR6 w; have := W4_Toom4_Square.count_slice_le c4_130 65 130 w
      simp only [W4_Toom4_Sem.optL_none, List.count_append, List.count_nil] at *; omega)
    (by omega) (by omega) av.a5 (by rw [hc5_l]; exact hLay.l5) (by omega)
  rcases h5 : addKBCRev (W4_Toom4_Square.slice c4_130 65 130) I.c5Hi C.kc5 none none pool2 with ⟨p5, pool3⟩
  rw [h5] at h5p; dsimp (config := { etaStruct := .none }) only at h5p ⊢
  have hp3_l : pool3.length = av.a4 + 1 := by have := perm_len_rev_r34 h5p; have := havRel.h5; omega
  have hR5 : ∀ w, pool3.count w = [C.c6_0, C.c6_1].count w + (keptWires C.kc5).count w + (keptWires C.kc6).count w + pool.count w := fun w => by
    have := hR6 w; have := h5p.count_eq (a := w); simp only [List.count_append] at *; omega
  have hgp := grow_perm c4_130 1 pool3 (by omega)
  rcases hg : grow c4_130 1 pool3 with ⟨c4_131, pool3a⟩
  rw [hg] at hgp; dsimp (config := { etaStruct := .none }) only at hgp ⊢
  have hc4_131_l : c4_131.length = 131 := by omega
  have hp3a_l : pool3a.length = av.a4 := by omega
  have hR5a : ∀ w, c4_131.count w + pool3a.count w = c4_130.count w + [C.c6_0, C.c6_1].count w +
      (keptWires C.kc5).count w + (keptWires C.kc6).count w + pool.count w := fun w => by
    have := hR5 w; have := hgp.2.2.count_eq (a := w); simp only [List.count_append] at *; omega
  have h4p := rsubKBCRev_pool_perm (W4_Toom4_Square.slice I.c3 64 130) c4_131 C.kc4 pool3a
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hCw w; have := hR5a w; have := W4_Toom4_Square.count_slice_le I.c3 64 130 w
      simp only [List.count_append] at *; omega)
    (by omega) (by omega) (av.a4 - 1) (by rw [hc4_131_l]; exact hLay.l4) (by have := havRel.h4_pos; omega)
  rcases h4 : rsubKBCRev (W4_Toom4_Square.slice I.c3 64 130) c4_131 C.kc4 pool3a with ⟨p4, pool4⟩
  rw [h4] at h4p; dsimp (config := { etaStruct := .none }) only at h4p ⊢
  have hp4_l : pool4.length = av.a3 := by have := perm_len_rev_r34 h4p; have := havRel.h4; omega
  have hR4 : ∀ w, c4_131.count w + pool4.count w = c4_130.count w + [C.c6_0, C.c6_1].count w +
      (keptWires C.kc4).count w + (keptWires C.kc5).count w + (keptWires C.kc6).count w + pool.count w := fun w => by
    have := hR5a w; have := h4p.count_eq (a := w); simp only [List.count_append] at *; omega
  have h3p := addKBCRev_pool_perm (W4_Toom4_Square.slice I.c2 64 130) I.c3 C.kc3 none none pool4
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hCw w; have := hR4 w; have := W4_Toom4_Square.count_slice_le I.c2 64 130 w
      simp only [W4_Toom4_Sem.optL_none, List.count_append, List.count_nil] at *; omega)
    (by omega) (by omega) av.a3 (by rw [hc3_l]; exact hLay.l3) (by omega)
  rcases h3 : addKBCRev (W4_Toom4_Square.slice I.c2 64 130) I.c3 C.kc3 none none pool4 with ⟨p3, pool5⟩
  rw [h3] at h3p; dsimp (config := { etaStruct := .none }) only at h3p ⊢
  have hp5_l : pool5.length = av.a2 := by have := perm_len_rev_r34 h3p; have := havRel.h3; omega
  have hR3 : ∀ w, c4_131.count w + pool5.count w = c4_130.count w + [C.c6_0, C.c6_1].count w +
      (keptWires C.kc3).count w + (keptWires C.kc4).count w + (keptWires C.kc5).count w +
      (keptWires C.kc6).count w + pool.count w := fun w => by
    have := hR4 w; have := h3p.count_eq (a := w); simp only [List.count_append] at *; omega
  have h2p := addKBCRev_pool_perm (W4_Toom4_Square.slice I.c1Hi 63 128) I.c2 C.kc2 (some C.k1) none pool5
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hCw w; have := hR3 w; have := W4_Toom4_Square.count_slice_le I.c1Hi 63 128 w
      simp only [W4_Toom4_Sem.optL_some, W4_Toom4_Sem.optL_none, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by omega) (by omega) av.a2 (by rw [hc2_l]; exact hLay.l2) (by omega)
  rcases h2 : addKBCRev (W4_Toom4_Square.slice I.c1Hi 63 128) I.c2 C.kc2 (some C.k1) none pool5 with ⟨p2, pool6⟩
  rw [h2] at h2p; dsimp (config := { etaStruct := .none }) only at h2p ⊢
  have hp6_l : pool6.length = av.a1 := by have := perm_len_rev_r34 h2p; have := havRel.h2; omega
  have hR2 : ∀ w, c4_131.count w + pool6.count w = c4_130.count w + [C.c6_0, C.c6_1].count w +
      (keptWires C.kc2).count w + (keptWires C.kc3).count w + (keptWires C.kc4).count w +
      (keptWires C.kc5).count w + (keptWires C.kc6).count w + pool.count w := fun w => by
    have := hR3 w; have := h2p.count_eq (a := w); simp only [List.count_append] at *; omega
  have ha62 := alloc_perm 62 pool6 (by have := havRel.h1_ge; omega)
  rcases h1a : alloc 62 pool6 with ⟨cs62, pool6a⟩; rw [h1a] at ha62; dsimp (config := { etaStruct := .none }) only at ha62 ⊢; clear h1a
  have hrel62 := release_perm cs62 pool6a
  have hrelk1 := release1_perm C.k1 (release cs62 pool6a)
  have hPermAll : List.Perm (c4_131 ++ release1 C.k1 (release cs62 pool6a)) (c4_130 ++ cascadeExtraWires C ++ pool) :=
    W4_Toom4_Sem7a.perm_of_count_eq fun w => by
      have := hR2 w; have := ha62.2.2.count_eq (a := w); have := hrel62.2.count_eq (a := w)
      have := hrelk1.2.count_eq (a := w); have := hCw w
      simp only [List.count_append, List.count_cons, List.count_nil] at *; omega
  -- Now trace `run`
  obtain ⟨hv_r0, hv_c1, hv_c2, hv_c3, hv_c4, hv_c5, hv_c6⟩ := hCv
  obtain ⟨hk1_lt, hk2_lt, hk3_lt, hk4_lt, hk5_lt, hk6_lt⟩ := cascade_bounds_r34 hy0r hy1 hy2 hy3
  have hm1 : (((2 * y0r + 1) * y1) % 2 ^ 63 + cv_r0Hi y0r / 2 ^ 62) % 2 ^ 63 = cv_k1 y0r y1 % 2 ^ 63 ∧
      ((2 * y0r + 1) * y1) / 2 ^ 63 + (decide (2 ^ 63 ≤ ((2 * y0r + 1) * y1) % 2 ^ 63 + cv_r0Hi y0r / 2 ^ 62)).toNat =
        cv_k1 y0r y1 / 2 ^ 63 := by
    unfold cv_k1
    have hq := Nat.div_add_mod ((2 * y0r + 1) * y1) (2 ^ 63)
    have hlt : cv_r0Hi y0r / 2 ^ 62 < 2 ^ 63 := by
      unfold cv_r0Hi
      have hsq : y0r * y0r + y0r < 2 ^ 126 := by
        have h1 : y0r + 1 ≤ 2 ^ 63 := Nat.succ_le_of_lt hy0r
        calc y0r * y0r + y0r = y0r * (y0r + 1) := by ring
          _ < 2 ^ 63 * 2 ^ 63 := Nat.mul_lt_mul_of_lt_of_le hy0r h1 (by norm_num)
          _ = 2 ^ 126 := by norm_num
      have hdiv : (y0r * y0r + y0r) / 2 < 2 ^ 125 := by omega
      omega
    by_cases hc : 2 ^ 63 ≤ ((2 * y0r + 1) * y1) % 2 ^ 63 + cv_r0Hi y0r / 2 ^ 62
    · simp only [decide_eq_true hc, Bool.toNat_true]; constructor <;> omega
    · simp only [decide_eq_false hc, Bool.toNat_false]; constructor <;> omega
  simp only [List.append_assoc]
  obtain ⟨mA, mB, hrAB⟩ := run_append2 (p6 ++ [.CX y3_0 C.c6_0] ++ p5 ++ p4) (p3 ++ p2 ++ subGidneyCout0T (W4_Toom4_Square.slice I.r0Hi 62 125) (W4_Toom4_Square.slice I.c1Hi 0 63) cs62 none C.k1) m s0
  rw [show p6 ++ ([.CX y3_0 C.c6_0] ++ (p5 ++ (p4 ++ (p3 ++ (p2 ++ subGidneyCout0T (W4_Toom4_Square.slice I.r0Hi 62 125) (W4_Toom4_Square.slice I.c1Hi 0 63) cs62 none C.k1))))) =
      (p6 ++ [.CX y3_0 C.c6_0] ++ p5 ++ p4) ++ (p3 ++ p2 ++ subGidneyCout0T (W4_Toom4_Square.slice I.r0Hi 62 125) (W4_Toom4_Square.slice I.c1Hi 0 63) cs62 none C.k1) by simp [List.append_assoc]]
  rw [hrAB]; clear hrAB
  obtain ⟨m6CX5, m4, hr4⟩ := run_append2 (p6 ++ [.CX y3_0 C.c6_0] ++ p5) p4 mA s0; rw [hr4]; clear hr4
  obtain ⟨m6, mCX, m5, hr5⟩ := run_append3 p6 [.CX y3_0 C.c6_0] p5 m6CX5 s0; rw [hr5]; clear hr5
  obtain ⟨m3, m2, m1, hr1⟩ := run_append3 p3 p2 (subGidneyCout0T (W4_Toom4_Square.slice I.r0Hi 62 125) (W4_Toom4_Square.slice I.c1Hi 0 63) cs62 none C.k1) mB (run p4 m4 (run p5 m5 (run [.CX y3_0 C.c6_0] mCX (run p6 m6 s0)))); rw [hr1]; clear hr1
  -- Step 6 rev
  have ho6 := addKBCRev_spec (W4_Toom4_Square.slice I.c5Hi 63 128) C.c6 C.kc6 none none pool
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hCw w; have := W4_Toom4_Square.count_slice_le I.c5Hi 63 128 w
      simp only [W4_Toom4_Sem.optL_none, hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by omega) (by omega) av.a6 (by rw [hc6_l]; exact hLay.l6) (by omega)
    (cv_k5 y0r y1 y2 y3 / 2 ^ 63) (c6Of y3) false (by rw [hc6_l]; exact (leaf_r6_props y3 hy3).1)
    s0 m6 hpool0 (by rw [regValue_slice_hi_r34 (by omega), hv_c5])
    (by rw [hc6_l, Bool.toNat_false, Nat.add_zero, hv_c6]
        exact (Nat.mod_eq_of_lt hk6_lt).symm)
    rfl hKb.b6
  rw [h6] at ho6; dsimp only at ho6
  obtain ⟨s1, hs1e⟩ : ∃ z, run p6 m6 s0 = z := ⟨_, rfl⟩; rw [hs1e] at ho6 ⊢; clear hs1e
  have ho6_fr : ∀ q, q ∉ C.c6 ++ keptWires C.kc6 → s1.basis q = s0.basis q := fun q hq =>
    ho6.2.2.2.2.2 q (by simpa [W4_Toom4_Sem.optL_none] using hq)
  have hs1_c6 : regValue C.c6 s1.basis = c6Of y3 := ho6.2.1
  have hs1_y3_0 : (s1.basis y3_0).toNat = y3 % 2 := by
    rw [ho6_fr y3_0 (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hIw u; have := hCw u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) (by simp : y3_0 ∈ [y3_0])), hy3_0]
  have hs1_r6 : regValue I.r6Hi s1.basis = (y3 * y3) / 4 := by
    have hsplit : regValue C.c6 s1.basis = (s1.basis C.c6_0).toNat + 2 * (s1.basis C.c6_1).toNat + 4 * regValue I.r6Hi s1.basis := by
      rw [hc6_eq, regValue_cons_eq, regValue_cons_eq]; ring
    have heq : (s1.basis C.c6_0).toNat + 2 * (s1.basis C.c6_1).toNat + 4 * regValue I.r6Hi s1.basis = y3 * y3 := by
      simpa [c6Of] using hsplit.symm.trans hs1_c6
    obtain ⟨_, _, hr6_m2, hr6_d2m2, _⟩ := leaf_r6_props y3 hy3
    have hlt0 : (s1.basis C.c6_0).toNat < 2 := by cases s1.basis C.c6_0 <;> decide
    have hlt1 : (s1.basis C.c6_1).toNat < 2 := by cases s1.basis C.c6_1 <;> decide
    omega
  have hcx := run_CX_spec_r34 y3_0 C.c6_0 s1 mCX
  obtain ⟨s1b, hs1be⟩ : ∃ z, run [.CX y3_0 C.c6_0] mCX s1 = z := ⟨_, rfl⟩; rw [hs1be] at hcx ⊢; clear hs1be
  have hbit_c6 : s1.basis C.c6_0 = s1.basis y3_0 ∧ s1.basis C.c6_1 = false := by
    have hsplit : regValue C.c6 s1.basis = (s1.basis C.c6_0).toNat + 2 * (s1.basis C.c6_1).toNat + 4 * regValue I.r6Hi s1.basis := by
      rw [hc6_eq, regValue_cons_eq, regValue_cons_eq]; ring
    have heq : (s1.basis C.c6_0).toNat + 2 * (s1.basis C.c6_1).toNat + 4 * regValue I.r6Hi s1.basis = y3 * y3 := by
      simpa [c6Of] using hsplit.symm.trans hs1_c6
    obtain ⟨_, _, hr6_m2, hr6_d2m2, _⟩ := leaf_r6_props y3 hy3
    have hlt0 : (s1.basis C.c6_0).toNat < 2 := by cases s1.basis C.c6_0 <;> decide
    have hlt1 : (s1.basis C.c6_1).toNat < 2 := by cases s1.basis C.c6_1 <;> decide
    have h0 : (s1.basis C.c6_0).toNat = (s1.basis y3_0).toNat := by rw [hs1_y3_0]; omega
    have h1 : (s1.basis C.c6_1).toNat = 0 := by omega
    exact ⟨by cases h_a : s1.basis C.c6_0 <;> cases h_b : s1.basis y3_0 <;> simp [h_a, h_b] at h0 ⊢,
      by cases h_a : s1.basis C.c6_1 <;> simp [h_a] at h1 ⊢⟩
  have hs1b_c6_0 : s1b.basis C.c6_0 = false := by rw [hcx.2.1, hbit_c6.1, Bool.xor_self]
  have hc6_ne : C.c6_1 ≠ C.c6_0 := by
    have hnd2 : [C.c6_0, C.c6_1].Nodup := nodup_of_count_le_local hnd fun u => by have := hCw u; simp only [List.count_append]; omega
    rw [List.nodup_cons] at hnd2; intro he; exact hnd2.1 (by simp [he])
  have hs1b_c6_1 : s1b.basis C.c6_1 = false := by rw [hcx.2.2 C.c6_1 hc6_ne, hbit_c6.2]
  have h1b0 : ∀ q, q ∉ C.c6 ++ keptWires C.kc6 → s1b.basis q = s0.basis q := fun q hq =>
    (hcx.2.2 q (fun he => hq (by simp [hc6_eq, he]))).trans (ho6_fr q hq)
  have hs1b_p2_0 : AllZero pool2 s1b.basis := fun w hw => by
    have hmem := hrp.2.subset hw
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with (rfl | rfl) | hp1
    · exact hs1b_c6_0
    · exact hs1b_c6_1
    · rw [hcx.2.2 w (ne_of_nodup_count_r34 hnd (fun u => by
        have := hCw u; have := h6p.count_eq (a := u); simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) hp1)]
      have hmk := h6p.subset hp1
      simp only [List.mem_append] at hmk
      rcases hmk with hk | hp
      · exact ho6.2.2.2.1 w hk
      · rw [ho6_fr w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := hIw u; have := hCw u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hp)]
        exact hpool0 w hp
  -- Step 5 rev
  have ho5 := addKBCRev_spec (W4_Toom4_Square.slice c4_130 65 130) I.c5Hi C.kc5 none none pool2
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hCw w; have := hR6 w; have := W4_Toom4_Square.count_slice_le c4_130 65 130 w
      simp only [W4_Toom4_Sem.optL_none, List.count_append, List.count_nil] at *; omega)
    (by omega) (by omega) av.a5 (by rw [hc5_l]; exact hLay.l5) (by omega)
    (cv_k4 y0r y1 y2 y3 / 2 ^ 65) (y2 * y3) false
    (by rw [hc5_l]; calc y2 * y3 < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul_of_lt_of_lt hy2 hy3
      _ = 2 ^ 128 := by norm_num)
    s1b m5 hs1b_p2_0
    (by rw [regValue_slice_hi_r34 (by omega), regValue_congr c4_130 _ _ (fun w hw => h1b0 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := hIw u; have := hCw u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)), hv_c4])
    (by rw [hc5_l, Bool.toNat_false, Nat.add_zero, regValue_congr I.c5Hi _ _ (fun w hw => h1b0 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := hIw u; have := hCw u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)), hv_c5]; exact (Nat.mod_eq_of_lt hk5_lt).symm)
    rfl (hKb.b5.congr (fun w hw => h1b0 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hIw u; have := hCw u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)))
  rw [h5] at ho5; dsimp only at ho5
  obtain ⟨s2, hs2e⟩ : ∃ z, run p5 m5 s1b = z := ⟨_, rfl⟩; rw [hs2e] at ho5 ⊢; clear hs2e
  have ho5_fr : ∀ q, q ∉ I.c5Hi ++ keptWires C.kc5 → s2.basis q = s1b.basis q := fun q hq =>
    ho5.2.2.2.2.2 q (by simpa [W4_Toom4_Sem.optL_none] using hq)
  have h20 : ∀ q, q ∉ I.c5Hi ++ C.c6 ++ keptWires C.kc5 ++ keptWires C.kc6 → s2.basis q = s0.basis q := fun q hq =>
    (ho5_fr q (W4_Toom4_Sem7a.not_mem_of_count_le (fun u => by simp only [List.count_append]; omega) hq)).trans
    (h1b0 q (W4_Toom4_Sem7a.not_mem_of_count_le (fun u => by simp only [List.count_append]; omega) hq))
  have hs2_p3_0 : AllZero pool3 s2.basis := fun w hw => by
    have hm := h5p.subset hw; simp only [List.mem_append] at hm
    rcases hm with hk | hp
    · exact ho5.2.2.2.1 w hk
    · rw [ho5_fr w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hIw u; have := hCw u; have := hR6 u; simp only [List.count_append] at *; omega) hp)]
      exact hs1b_p2_0 w hp
  have hs2_c4_131 : regValue c4_131 s2.basis = cv_k4 y0r y1 y2 y3 := by
    have hgw : c4_131 = c4_130 ++ (alloc 1 pool3).1 := by unfold grow at hg; simp at hg; exact hg.1.symm
    have htop0 : AllZero (alloc 1 pool3).1 s2.basis :=
      hs2_p3_0.sub _ fun w => by have := (alloc_perm 1 pool3 (by omega)).2.2.count_eq (a := w); simp only [List.count_append] at *; omega
    rw [hgw, regValue_append_eq, (allZero_iff_regValue_zero _ _).mp htop0, Nat.mul_zero, Nat.add_zero,
      regValue_congr c4_130 _ _ (fun w hw => h20 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hIw u; have := hCw u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)), hv_c4]
  have hs2_p3a_0 : AllZero pool3a s2.basis :=
    hs2_p3_0.sub pool3a fun w => by
      have hpa : pool3a = (alloc 1 pool3).2 := by unfold grow at hg; simp at hg; exact hg.2.symm
      have := (alloc_perm 1 pool3 (by omega)).2.2.count_eq (a := w)
      rw [hpa]; simp only [List.count_append] at this; omega
  -- Step 4 rev: rsubKBCRev (W4_Toom4_Square.slice I.c3 64 130) c4_131 C.kc4 pool3a
  have hnc4_lt : ivR34_nc4_131 y1 y2 y3 < 2 ^ 131 := by unfold ivR34_nc4_131; omega
  have ho4 := rsubKBCRev_spec (W4_Toom4_Square.slice I.c3 64 130) c4_131 C.kc4 pool3a
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hCw w; have := hR5a w; have := W4_Toom4_Square.count_slice_le I.c3 64 130 w
      simp only [List.count_append] at *; omega)
    (by omega) (by omega) (av.a4 - 1) (by rw [hc4_131_l]; exact hLay.l4) (by have := havRel.h4_pos; omega)
    (cv_k3 y0r y1 y2 y3 / 2 ^ 64) (ivR34_nc4_131 y1 y2 y3) (by rw [hc4_131_l]; exact hnc4_lt)
    s2 m4 hs2_p3a_0
    (by rw [regValue_slice_hi_r34 (by omega), regValue_congr I.c3 _ _ (fun w hw => h20 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := hIw u; have := hCw u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)), hv_c3])
    (by rw [hc4_131_l, hs2_c4_131]
        have hdef : cv_k4 y0r y1 y2 y3 = cv_k3 y0r y1 y2 y3 / 2 ^ 64 + iv_c4 y1 y2 y3 := by
          unfold cv_k4 iv_c4; exact Nat.add_comm _ _
        have hc4_lt : iv_c4 y1 y2 y3 < 2 ^ 130 := (W4_Toom4_L2.interpL2_arith y0r y1 y2 y3 hy0r hy1 hy2 hy3).l12
        unfold ivR34_nc4_131; omega)
    (hKb.b4.congr (fun w hw => h20 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hIw u; have := hCw u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)))
  rw [h4] at ho4; dsimp only at ho4
  obtain ⟨s3, hs3e⟩ : ∃ z, run p4 m4 s2 = z := ⟨_, rfl⟩; rw [hs3e] at ho4 ⊢; clear hs3e
  have ho4_fr : ∀ q, q ∉ c4_131 ++ keptWires C.kc4 → s3.basis q = s2.basis q := ho4.2.2.2.2
  have hs3_c4_top : s3.basis ((c4_131.drop 130).headD 0) = decide (0 < iv_c4 y1 y2 y3) := by
    have hbit := congrArg (fun x => x / 2 ^ 130) ho4.2.1
    dsimp only at hbit
    rw [← regValue_drop_eq c4_131 130 s3.basis] at hbit
    have hd1 : (c4_131.drop 130).length = 1 := by simp [hc4_131_l]
    have hrc : regValue (c4_131.drop 130) s3.basis = (s3.basis ((c4_131.drop 130).headD 0)).toNat := by
      rcases he : c4_131.drop 130 with _ | ⟨a, _ | ⟨b, t⟩⟩ <;> simp [he] at hd1 ⊢; cases s3.basis a <;> rfl
    rw [hrc] at hbit
    have hc4_lt : iv_c4 y1 y2 y3 < 2 ^ 130 := (W4_Toom4_L2.interpL2_arith y0r y1 y2 y3 hy0r hy1 hy2 hy3).l12
    unfold ivR34_nc4_131 at hbit
    by_cases hpos : 0 < iv_c4 y1 y2 y3
    · rw [decide_eq_true hpos]
      have hmod : (2 ^ 131 - iv_c4 y1 y2 y3) % 2 ^ 131 = 2 ^ 131 - iv_c4 y1 y2 y3 := Nat.mod_eq_of_lt (by omega)
      rw [hmod] at hbit
      have hdiv1 : (2 ^ 131 - iv_c4 y1 y2 y3) / 2 ^ 130 = 1 := by
        have hlo : 1 ≤ (2 ^ 131 - iv_c4 y1 y2 y3) / 2 ^ 130 := (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
        have hhi : (2 ^ 131 - iv_c4 y1 y2 y3) / 2 ^ 130 < 2 := Nat.div_lt_of_lt_mul (by omega)
        omega
      rw [hdiv1] at hbit
      cases hb : s3.basis ((c4_131.drop 130).headD 0)
      · rw [hb] at hbit; simp at hbit
      · rfl
    · rw [decide_eq_false hpos]
      have hz : iv_c4 y1 y2 y3 = 0 := by omega
      rw [hz] at hbit
      simp only [Nat.sub_zero, Nat.mod_self, Nat.zero_div] at hbit
      cases hb : s3.basis ((c4_131.drop 130).headD 0)
      · rfl
      · rw [hb] at hbit; simp at hbit
  have hs3_p4_0 : AllZero pool4 s3.basis := fun w hw => by
    have hm := h4p.subset hw; simp only [List.mem_append] at hm
    rcases hm with hk | hp
    · exact ho4.2.2.1 w hk
    · rw [ho4_fr w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hIw u; have := hCw u; have := hR5a u; simp only [List.count_append] at *; omega) hp)]
      exact hs2_p3a_0 w hp
  have h30 : ∀ q, q ∉ c4_130 ++ I.c5Hi ++ C.c6 ++ keptWires C.kc4 ++ keptWires C.kc5 ++ keptWires C.kc6 ++ pool → s3.basis q = s0.basis q := fun q hq =>
    (ho4_fr q (W4_Toom4_Sem7a.not_mem_of_count_le (fun u => by have := hR5a u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hq)).trans
    (h20 q (W4_Toom4_Sem7a.not_mem_of_count_le (fun u => by simp only [List.count_append]; omega) hq))
  -- Step 3 rev
  have ho3 := addKBCRev_spec (W4_Toom4_Square.slice I.c2 64 130) I.c3 C.kc3 none none pool4
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hCw w; have := hR4 w; have := W4_Toom4_Square.count_slice_le I.c2 64 130 w
      simp only [W4_Toom4_Sem.optL_none, List.count_append, List.count_nil] at *; omega)
    (by omega) (by omega) av.a3 (by rw [hc3_l]; exact hLay.l3) (by omega)
    (cv_k2 y0r y1 y2 / 2 ^ 64) (c3Of (2 * y0r + 1) y1 y2 y3) false (by rw [hc3_l]; unfold cv_k3 at hk3_lt; omega)
    s3 m3 hs3_p4_0
    (by rw [regValue_slice_hi_r34 (by omega), regValue_congr I.c2 _ _ (fun w hw => h30 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := hIw u; have := hCw u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)), hv_c2])
    (by rw [hc3_l, Bool.toNat_false, Nat.add_zero, regValue_congr I.c3 _ _ (fun w hw => h30 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := hIw u; have := hCw u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)), hv_c3]; exact (Nat.mod_eq_of_lt hk3_lt).symm)
    rfl (hKb.b3.congr (fun w hw => h30 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hIw u; have := hCw u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)))
  rw [h3] at ho3; dsimp only at ho3
  obtain ⟨s4, hs4e⟩ : ∃ z, run p3 m3 s3 = z := ⟨_, rfl⟩; rw [hs4e] at ho3 ⊢; clear hs4e
  have ho3_fr : ∀ q, q ∉ I.c3 ++ keptWires C.kc3 → s4.basis q = s3.basis q := fun q hq =>
    ho3.2.2.2.2.2 q (by simpa [W4_Toom4_Sem.optL_none] using hq)
  have hs4_p5_0 : AllZero pool5 s4.basis := fun w hw => by
    have hm := h3p.subset hw; simp only [List.mem_append] at hm
    rcases hm with hk | hp
    · exact ho3.2.2.2.1 w hk
    · rw [ho3_fr w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hIw u; have := hCw u; have := hR4 u; simp only [List.count_append] at *; omega) hp)]
      exact hs3_p4_0 w hp
  have h40 : ∀ q, q ∉ I.c3 ++ c4_130 ++ I.c5Hi ++ C.c6 ++ keptWires C.kc3 ++ keptWires C.kc4 ++ keptWires C.kc5 ++ keptWires C.kc6 ++ pool → s4.basis q = s0.basis q := fun q hq =>
    (ho3_fr q (W4_Toom4_Sem7a.not_mem_of_count_le (fun u => by simp only [List.count_append]; omega) hq)).trans
    (h30 q (W4_Toom4_Sem7a.not_mem_of_count_le (fun u => by simp only [List.count_append]; omega) hq))
  -- Step 2 rev
  have ho2 := addKBCRev_spec (W4_Toom4_Square.slice I.c1Hi 63 128) I.c2 C.kc2 (some C.k1) none pool5
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hCw w; have := hR3 w; have := W4_Toom4_Square.count_slice_le I.c1Hi 63 128 w
      simp only [W4_Toom4_Sem.optL_some, W4_Toom4_Sem.optL_none, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by omega) (by omega) av.a2 (by rw [hc2_l]; exact hLay.l2) (by omega)
    (((2 * y0r + 1) * y1) / 2 ^ 63) (c2Of (2 * y0r + 1) y1 y2)
    (decide (2 ^ 63 ≤ ((2 * y0r + 1) * y1) % 2 ^ 63 + cv_r0Hi y0r / 2 ^ 62))
    (by rw [hc2_l]; unfold cv_k2 at hk2_lt; omega)
    s4 m2 hs4_p5_0
    (by rw [regValue_slice_hi_r34 (by omega), regValue_congr I.c1Hi _ _ (fun w hw => h40 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := hIw u; have := hCw u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)), hv_c1, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt (Nat.mod_lt _ (by decide)), Nat.zero_add])
    (by rw [hc2_l, regValue_congr I.c2 _ _ (fun w hw => h40 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := hIw u; have := hCw u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)),
          hv_c2, Nat.add_assoc, hm1.2]
        exact (Nat.mod_eq_of_lt hk2_lt).symm)
    (by rw [optBit_some, h40 C.k1 (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := hIw u; have := hCw u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) (by simp : C.k1 ∈ [C.k1])), hKb.b1])
    (hKb.b2.congr (fun w hw => h40 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hIw u; have := hCw u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)))
  rw [h2] at ho2; dsimp only at ho2
  obtain ⟨s5, hs5e⟩ : ∃ z, run p2 m2 s4 = z := ⟨_, rfl⟩; rw [hs5e] at ho2 ⊢; clear hs5e
  have ho2_fr : ∀ q, q ∉ I.c2 ++ keptWires C.kc2 → s5.basis q = s4.basis q := fun q hq =>
    ho2.2.2.2.2.2 q (by simpa [W4_Toom4_Sem.optL_some, W4_Toom4_Sem.optL_none] using hq)
  have hs5_p6_0 : AllZero pool6 s5.basis := fun w hw => by
    have hm := h2p.subset hw; simp only [List.mem_append] at hm
    rcases hm with hk | hp
    · exact ho2.2.2.2.1 w hk
    · rw [ho2_fr w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hIw u; have := hCw u; have := hR3 u; simp only [List.count_append] at *; omega) hp)]
      exact hs4_p5_0 w hp
  have h50 : ∀ q, q ∉ I.c2 ++ I.c3 ++ c4_130 ++ I.c5Hi ++ C.c6 ++ keptWires C.kc2 ++ keptWires C.kc3 ++ keptWires C.kc4 ++ keptWires C.kc5 ++ keptWires C.kc6 ++ pool → s5.basis q = s0.basis q := fun q hq =>
    (ho2_fr q (W4_Toom4_Sem7a.not_mem_of_count_le (fun u => by simp only [List.count_append]; omega) hq)).trans
    (h40 q (W4_Toom4_Sem7a.not_mem_of_count_le (fun u => by simp only [List.count_append]; omega) hq))
  -- Step 1 rev: subGidneyCout0T
  have hcs62_0 : AllZero cs62 s5.basis := hs5_p6_0.sub cs62 fun w => by have := ha62.2.2.count_eq (a := w); simp only [List.count_append] at *; omega
  have hr0_div_lt : cv_r0Hi y0r / 2 ^ 62 < 2 ^ 63 := by
    unfold cv_r0Hi
    have hsq : y0r * y0r + y0r < 2 ^ 126 := by
      have h1 : y0r + 1 ≤ 2 ^ 63 := Nat.succ_le_of_lt hy0r
      calc y0r * y0r + y0r = y0r * (y0r + 1) := by ring
        _ < 2 ^ 63 * 2 ^ 63 := Nat.mul_lt_mul_of_lt_of_le hy0r h1 (by norm_num)
        _ = 2 ^ 126 := by norm_num
    omega
  have hs5_sl1a : regValue (W4_Toom4_Square.slice I.r0Hi 62 125) s5.basis = cv_r0Hi y0r / 2 ^ 62 := by
    rw [regValue_congr (W4_Toom4_Square.slice I.r0Hi 62 125) _ _ (fun w hw => h50 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hIw u; have := hCw u; have := W4_Toom4_Square.count_slice_le I.r0Hi 62 125 u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)),
      regValue_slice_hi_r34 (by omega), hv_r0]
  have hs5_c1_lo : regValue (W4_Toom4_Square.slice I.c1Hi 0 63) s5.basis = (((2 * y0r + 1) * y1) % 2 ^ 63 + cv_r0Hi y0r / 2 ^ 62) % 2 ^ 63 := by
    rw [regValue_congr (W4_Toom4_Square.slice I.c1Hi 0 63) _ _ (fun w hw => h50 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hIw u; have := hCw u; have := W4_Toom4_Square.count_slice_le I.c1Hi 0 63 u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)),
      regValue_slice_eq, Nat.pow_zero, Nat.div_one, Nat.sub_zero, hv_c1, Nat.add_mul_mod_self_left, Nat.mod_mod_of_dvd _ (dvd_refl _), ← hm1.1]
  have hs5_k1_cond : s5.basis C.k1 =
      decide (regValue (W4_Toom4_Square.slice I.c1Hi 0 63) s5.basis < regValue (W4_Toom4_Square.slice I.r0Hi 62 125) s5.basis + optVal none s5.basis) := by
    rw [h50 C.k1 (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hIw u; have := hCw u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) (by simp : C.k1 ∈ [C.k1])), hKb.b1,
      hs5_c1_lo, hs5_sl1a, optVal_none, Nat.add_zero]
    by_cases hc : 2 ^ 63 ≤ ((2 * y0r + 1) * y1) % 2 ^ 63 + cv_r0Hi y0r / 2 ^ 62
    · rw [decide_eq_true hc, decide_eq_true (by omega)]
    · rw [decide_eq_false hc, decide_eq_false (by omega)]
  have ho1 := subGidneyCout0T_spec (W4_Toom4_Square.slice I.r0Hi 62 125) (W4_Toom4_Square.slice I.c1Hi 0 63) cs62 none C.k1
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hCw w; have := hR2 w; have := ha62.2.2.count_eq (a := w)
      have := W4_Toom4_Square.count_slice_le I.r0Hi 62 125 w; have := W4_Toom4_Square.count_slice_le I.c1Hi 0 63 w
      simp only [W4_Toom4_Sem.optL_none, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by omega) (by omega) (by rw [hsl1b_l, ha62.1]) s5 m1 hcs62_0 hs5_k1_cond
  obtain ⟨s6, hs6e⟩ : ∃ z, run (subGidneyCout0T (W4_Toom4_Square.slice I.r0Hi 62 125) (W4_Toom4_Square.slice I.c1Hi 0 63) cs62 none C.k1) m1 s5 = z := ⟨_, rfl⟩
  rw [hs6e] at ho1 ⊢; clear hs6e
  have ho1_fr : ∀ q, q ∉ W4_Toom4_Square.slice I.c1Hi 0 63 ++ [C.k1] → s6.basis q = s5.basis q := fun q hq =>
    ho1.2.2.2 q (by simpa [W4_Toom4_Sem.optL_none] using hq)
  have hc1_eq_sp : W4_Toom4_Square.slice I.c1Hi 0 63 ++ W4_Toom4_Square.slice I.c1Hi 63 128 = I.c1Hi := by
    simp only [W4_Toom4_Square.slice, List.drop_zero]; rw [show 128 - 63 = (I.c1Hi.drop 63).length by simp [hc1_l], List.take_length]
    exact List.take_append_drop 63 I.c1Hi
  have h60 : ∀ q, q ∉ W4_Toom4_Square.slice I.c1Hi 0 63 ++ I.c2 ++ I.c3 ++ c4_130 ++ I.c5Hi ++ I.r6Hi ++ cascadeExtraWires C ++ pool → s6.basis q = s0.basis q := fun q hq =>
    (ho1_fr q (W4_Toom4_Sem7a.not_mem_of_count_le (fun u => by have := hCw u; simp only [List.count_append]; omega) hq)).trans
    (h50 q (W4_Toom4_Sem7a.not_mem_of_count_le (fun u => by have := hCw u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hq))
  have hs6_p43_0 : AllZero (release1 C.k1 (release cs62 pool6a)) s6.basis := fun w hw => by
    have hm := (hrelk1.2.trans (hrel62.2.cons C.k1)).subset hw
    simp only [List.mem_cons, List.mem_append] at hm
    rcases hm with rfl | hcs | hp6a
    · exact ho1.2.2.1
    · rw [ho1_fr w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hIw u; have := hCw u; have := hR2 u; have := ha62.2.2.count_eq (a := u); have := W4_Toom4_Square.count_slice_le I.c1Hi 0 63 u
        simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) hcs)]
      exact hcs62_0 w hcs
    · rw [ho1_fr w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hIw u; have := hCw u; have := hR2 u; have := ha62.2.2.count_eq (a := u); have := W4_Toom4_Square.count_slice_le I.c1Hi 0 63 u
        simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) hp6a)]
      exact hs5_p6_0 w (ha62.2.2.subset (List.mem_append_right _ hp6a))
  have hs6_c1_lo : regValue (W4_Toom4_Square.slice I.c1Hi 0 63) s6.basis = ((2 * y0r + 1) * y1) % 2 ^ 63 := by
    rw [ho1.2.1, hsl1b_l, hs5_c1_lo, hs5_sl1a, optVal_none, Nat.add_zero]
    omega
  have hs6_c1 : regValue I.c1Hi s6.basis = iv_c1 y0r y1 / 2 := by
    rw [W4_Toom4_Sem7a.regValue_split_63 I.c1Hi hc1_l s6.basis, hs6_c1_lo,
      regValue_congr (W4_Toom4_Square.slice I.c1Hi 63 128) _ _ (fun w hw => h60 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hIw u; have := hCw u
        have hsp : (W4_Toom4_Square.slice I.c1Hi 0 63).count u + (W4_Toom4_Square.slice I.c1Hi 63 128).count u = I.c1Hi.count u := by rw [← List.count_append, hc1_eq_sp]
        simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)),
      regValue_slice_hi_r34 (by omega), hv_c1, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt (Nat.mod_lt _ (by decide)), Nat.zero_add]
    have hc1h := (W4_Toom4_L2.interpL2_arith y0r y1 y2 y3 hy0r hy1 hy2 hy3).c1h
    rw [hc1h]; omega
  refine ⟨hc4_131_l, (by simpa only [List.append_assoc] using hPermAll), by rw [ho1.1, ho2.1, ho3.1, ho4.1, ho5.1, hcx.1, ho6.1], ?_, hs6_p43_0, fun q hq => ?_⟩
  · refine ⟨?_, hs6_c1, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (regValue_congr I.r0Hi _ _ (fun w hw => h60 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hIw u; have := hCw u; have := W4_Toom4_Square.count_slice_le I.c1Hi 0 63 u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hw))).trans hv_r0
    · exact (regValue_congr I.c2 _ _ (fun w hw => ho1_fr w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hIw u; have := hCw u; have := W4_Toom4_Square.count_slice_le I.c1Hi 0 63 u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hw))).trans ho2.2.1
    · exact (regValue_congr I.c3 _ _ (fun w hw => (ho1_fr w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hIw u; have := hCw u; have := hR2 u; have := W4_Toom4_Square.count_slice_le I.c1Hi 0 63 u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)).trans
        (ho2_fr w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := hIw u; have := hCw u; have := hR3 u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)))).trans ho3.2.1
    · exact (regValue_congr c4_131 _ _ (fun w hw => (ho1_fr w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hIw u; have := hCw u; have := hR2 u; have := W4_Toom4_Square.count_slice_le I.c1Hi 0 63 u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)).trans
        ((ho2_fr w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := hIw u; have := hCw u; have := hR3 u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)).trans
        (ho3_fr w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := hIw u; have := hCw u; have := hR4 u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hw))))).trans ho4.2.1
    · rw [(ho1_fr _ (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hIw u; have := hCw u; have := hR2 u; have := W4_Toom4_Square.count_slice_le I.c1Hi 0 63 u; have := W4_Toom4_Square.count_drop_headD_le (l := c4_131) (k := 130) (by omega) u
        simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) (by simp : (c4_131.drop 130).headD 0 ∈ [(c4_131.drop 130).headD 0]))),
        (ho2_fr _ (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := hIw u; have := hCw u; have := hR3 u; have := W4_Toom4_Square.count_drop_headD_le (l := c4_131) (k := 130) (by omega) u
          simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) (by simp : (c4_131.drop 130).headD 0 ∈ [(c4_131.drop 130).headD 0]))),
        (ho3_fr _ (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := hIw u; have := hCw u; have := hR4 u; have := W4_Toom4_Square.count_drop_headD_le (l := c4_131) (k := 130) (by omega) u
          simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) (by simp : (c4_131.drop 130).headD 0 ∈ [(c4_131.drop 130).headD 0]))), hs3_c4_top]
    · exact (regValue_congr I.c5Hi _ _ (fun w hw => (ho1_fr w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hIw u; have := hCw u; have := hR2 u; have := W4_Toom4_Square.count_slice_le I.c1Hi 0 63 u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)).trans
        ((ho2_fr w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := hIw u; have := hCw u; have := hR3 u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)).trans
        ((ho3_fr w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := hIw u; have := hCw u; have := hR4 u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)).trans
        (ho4_fr w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := hIw u; have := hCw u; have := hR5a u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)))))).trans
        (by rw [ho5.2.1]; have := (W4_Toom4_L2.interpL2_arith y0r y1 y2 y3 hy0r hy1 hy2 hy3).c5h; omega)
    · exact (regValue_congr I.r6Hi _ _ (fun w hw => (ho1_fr w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hIw u; have := hCw u; have := hR2 u; have := W4_Toom4_Square.count_slice_le I.c1Hi 0 63 u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)).trans
        ((ho2_fr w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := hIw u; have := hCw u; have := hR3 u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)).trans
        ((ho3_fr w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := hIw u; have := hCw u; have := hR4 u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)).trans
        ((ho4_fr w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := hIw u; have := hCw u; have := hR5a u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)).trans
        ((ho5_fr w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := hIw u; have := hCw u; have := hR6 u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)).trans
        (hcx.2.2 w (ne_of_nodup_count_r34 hnd (fun u => by
          have := hIw u; have := hCw u; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) hw)))))))).trans hs1_r6
  · exact h60 q (W4_Toom4_Sem7a.not_mem_of_count_le (fun u => by
      have := hIw u; have := hCw u; have := hR2 u; have := W4_Toom4_Square.count_slice_le I.c1Hi 0 63 u
      simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hq)

end CascadeR34Sem

end ECDSAAdd.Entrant.OptSquareR34

end Consolidated_OptSquareR34Part3

-- ===== Consolidated OptSquareR34Part4 =====
section Consolidated_OptSquareR34Part4

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.OptSquareR34

open ECDSAAdd ECDSAAdd.Secp256k1 ECDSAAdd.Arithmetic ECDSAAdd.Entrant
open W4_Toom4_Square W4_Toom4_Sem W4_Toom4_Arith7 W4_Toom4_Sem7a


/-! ## 2d. Interpolation R34 Semantic Proofs (`toom4InterpFwdR34_spec`, `toom4InterpRevR34_spec`) -/

section InterpR34Sem

attribute [local irreducible]
  alloc alloc1 alloc2 alloc3 release release1
  grow shrinkTop rshiftRelease lshiftAlloc
  addKBC addKBCRev subKBC subKBCRev rsubKBC rsubKBCRev
  exactDiv3KBC exactMul3KBC exactDiv9KBC exactMul9KBC exactDiv15KBC exactMul15KBC
  ECDSAAdd.run

theorem regValue_drop_take_split (r : List Wire) (k : Nat) (b : BasisState) :
    regValue r b = regValue (r.take k) b + 2 ^ k * regValue (r.drop k) b := by
  by_cases h : k ≤ r.length
  · conv_lhs => rw [← List.take_append_drop k r]
    rw [regValue_append_eq, List.length_take, Nat.min_eq_left h]
  · rw [List.take_of_length_le (by omega), List.drop_eq_nil_of_le (by omega), regValue_nil_eq, Nat.mul_zero, Nat.add_zero]

private theorem top_bit_eq (r : List Wire) (n : Nat) (hl : r.length = n + 1) (b : BasisState) :
    (b ((r.drop n).headD 0)).toNat = regValue r b / 2 ^ n := by
  rw [regValue_drop_take_split r n b,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos n),
      Nat.div_eq_of_lt (by have := regValue_lt (r.take n) b; rw [List.length_take, Nat.min_eq_left (by omega)] at this; exact this),
      Nat.zero_add]
  have hd : (r.drop n).length = 1 := by simp [hl]
  rcases he : r.drop n with _ | ⟨a, _ | ⟨c, t⟩⟩ <;> simp [he] at hd ⊢
  cases b a <;> rfl

private theorem top2_bits_eq (r : List Wire) (n : Nat) (hl : r.length = n + 2) (b : BasisState) :
    (b ((r.drop n).headD 0)).toNat = (regValue r b / 2 ^ n) % 2 ∧
    (b ((r.drop (n + 1)).headD 0)).toNat = regValue r b / 2 ^ (n + 1) := by
  have hd : (r.drop n).length = 2 := by simp [hl]
  rcases he : r.drop n with _ | ⟨a, _ | ⟨c, _ | ⟨d, t⟩⟩⟩ <;> simp [he] at hd
  have hdrop1 : r.drop (n + 1) = [c] := by
    have : r.drop (n + 1) = (r.drop n).drop 1 := by rw [List.drop_drop]
    rw [this, he]; rfl
  rw [hdrop1]; dsimp only [List.headD_cons]
  have hv : regValue (r.drop n) b = (b a).toNat + 2 * (b c).toNat := by
    rw [he, regValue_cons_eq, regValue_cons_eq, regValue_nil_eq]; simp
  rw [regValue_drop_eq] at hv
  have h1 : (b a).toNat < 2 := by cases b a <;> decide
  have h2 : (b c).toNat < 2 := by cases b c <;> decide
  constructor
  · omega
  · rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, hv]; omega

private theorem perm_len_k_r34 {ks : List BankEntry} {p1 p0 : Pool}
    (hp : List.Perm (keptWires ks ++ p1) p0) : ks.length + p1.length = p0.length := by
  have h := hp.length_eq; rw [List.length_append, keptWires, List.length_map] at h; exact h

theorem perm_len_kr_r34 {p1 p0 : Pool} {ks : List BankEntry}
    (hp : List.Perm p1 (keptWires ks ++ p0)) : p1.length = ks.length + p0.length := by
  have h := hp.length_eq; rw [List.length_append, keptWires, List.length_map] at h; exact h

private theorem run_X_spec_r34 (w : Wire) (s : State) (m : List Bool) :
    (run [.X w] m s).phase = s.phase ∧
    (run [.X w] m s).basis w = !s.basis w ∧
    ∀ q, q ≠ w → (run [.X w] m s).basis q = s.basis q := by
  simp only [run, List.take_nil, List.drop_nil, writeBit_self]
  exact ⟨trivial, trivial, fun q hq => writeBit_of_ne _ _ hq⟩

private theorem run_X_sandwich_spec (w : Wire) (p : Program) (s : State) (m : List Bool) :
    let m0 := m.take (measurementCount p)
    let s1 := run [.X w] [] s
    let s2 := run p m0 s1
    let s3 := run [.X w] [] s2
    run ([.X w] ++ p ++ [.X w]) m s = s3 := by
  intro m0 s1 s2 s3
  have hm : measurementCount [.X w] = 0 := rfl
  rw [List.append_assoc, run_append, run_append]
  simp only [hm, List.take_zero, List.drop_zero]
  rw [← run_take [.X w] (m.drop (measurementCount p))]
  simp only [hm, List.take_zero]
  rfl

private theorem neg_r4_133_val {y0r y1 y2 y3 : Nat} {r4 : List Wire} {b : BasisState}
    (hy0r : y0r < 2 ^ 63) (hy1 : y1 < 2 ^ 64) (hy2 : y2 < 2 ^ 64) (hy3 : y3 < 2 ^ 64)
    (hr4 : r4.length = 135) (h : NegR4Val y0r y1 y2 y3 r4 b) :
    regValue (r4.drop 3 ++ [(r4.drop 1).headD 0]) b = ivR34_nr4 y0r y1 y2 y3 := by
  have hdl : (r4.drop 3).length = 132 := by simp [hr4]
  have hr4_lt : iv_r4 y0r y1 y2 y3 / 8 < 2 ^ 132 := by
    have h1 : (iv_y0 y0r : Int) + 4 * y2 < 5 * 2 ^ 64 := by unfold iv_y0; omega
    have h2 : 2 * (y1 : Int) + 8 * y3 < 10 * 2 ^ 64 := by omega
    have hab : |(iv_y0 y0r : Int) + 4 * y2 - 2 * (y1 + 4 * y3)| < 10 * 2 ^ 64 := abs_lt.mpr ⟨by omega, by omega⟩
    have h3 : iv_r4 y0r y1 y2 y3 < 2 ^ 135 := by
      unfold iv_r4; zify; nlinarith [abs_nonneg ((iv_y0 y0r : Int) + 4 * y2 - 2 * (y1 + 4 * y3))]
    omega
  have hlt3 : regValue (r4.drop 3) b < 2 ^ 132 := by
    have := regValue_lt (r4.drop 3) b; rw [hdl] at this; exact this
  rw [regValue_append_eq, hdl, regValue_cons_eq, regValue_nil_eq, Nat.mul_zero, Nat.add_zero]
  have hs := h.2.2
  unfold ivR34_nr4
  generalize hq : iv_r4 y0r y1 y2 y3 / 8 = q at hr4_lt hs ⊢
  by_cases h0 : q = 0
  · rw [h0] at hs ⊢; simp only [Nat.sub_zero, Nat.mod_self]
    cases hb : b ((r4.drop 1).headD 0) <;> (rw [hb] at hs; simp [OptSquareCore.b2n] at hs ⊢; omega)
  · rw [Nat.mod_eq_of_lt (by omega)]
    cases hb : b ((r4.drop 1).headD 0) <;> (rw [hb] at hs; simp [OptSquareCore.b2n] at hs ⊢; omega)

private theorem regValue_r0_full_r34 {w1 z1 z2 : Wire} {r0Hi : List Wire} {b : BasisState} {y0r : Nat}
    (hy0r : y0r < 2 ^ 63) (hw1 : b w1 = true) (hz1 : b z1 = false) (hz2 : b z2 = false)
    (hr0 : regValue r0Hi b = (y0r * y0r + y0r) / 2) :
    regValue (w1 :: z1 :: z2 :: r0Hi) b = iv_c0 y0r := by
  rw [regValue_cons_eq, regValue_cons_eq, regValue_cons_eq, hw1, hz1, hz2, hr0]
  have hc0e := (W4_Toom4_L2.interpL2_arith y0r 0 0 0 hy0r (by decide) (by decide) (by decide)).c0e
  simp only [Bool.toNat_true, Bool.toNat_false] at *; omega

private theorem subKBC_r0_wrap_spec (w1 z1 z2 : Wire) (r0Hi B : List Wire) (pool : Pool)
    (hnd : (w1 :: z1 :: z2 :: r0Hi ++ B ++ pool).Nodup)
    (hB : 1 ≤ B.length) (hAB : r0Hi.length + 3 ≤ B.length) (hcap : B.length ≤ kbcCap pool.length)
    (y0r : Nat) (hy0r : y0r < 2 ^ 63) (s : State) (m : List Bool)
    (hw1 : s.basis w1 = false) (hz1 : s.basis z1 = false) (hz2 : s.basis z2 = false)
    (hr0 : regValue r0Hi s.basis = (y0r * y0r + y0r) / 2) (hp0 : AllZero pool s.basis) :
    let res := subKBC (w1 :: z1 :: z2 :: r0Hi) B none none pool
    let out := run ([.X w1] ++ res.1 ++ [.X w1]) m s
    out.phase = s.phase ∧
    regValue B out.basis = (regValue B s.basis + 2 ^ B.length - iv_c0 y0r) % 2 ^ B.length ∧
    SubKbcKept (iv_c0 y0r) (regValue B s.basis) false res.2.1 out.basis ∧
    KbcLayout 0 B.length res.2.2.length res.2.1 ∧
    List.Perm (keptWires res.2.1 ++ res.2.2) pool ∧
    ∀ q, q ∉ B ++ keptWires res.2.1 → out.basis q = s.basis q := by
  dsimp only
  have h1 := run_X_spec_r34 w1 s []
  set s1 := run [.X w1] [] s
  have hnd' : ((w1 :: z1 :: z2 :: r0Hi) ++ B ++ W4_Toom4_Sem.optL none ++ W4_Toom4_Sem.optL none ++ pool).Nodup := by
    simpa [W4_Toom4_Sem.optL, List.append_assoc] using hnd
  have hw1_not : w1 ∉ B ++ keptWires (subKBC (w1 :: z1 :: z2 :: r0Hi) B none none pool).2.1 := by
    have hp := subKBC_pool_perm (w1 :: z1 :: z2 :: r0Hi) B none none pool hnd' hB (by simp; omega) hcap
    intro hm
    exact W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hp.2.count_eq (a := u); simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) (by simp : w1 ∈ [w1]) hm
  have hBv1 : regValue B s1.basis = regValue B s.basis :=
    regValue_congr B _ _ fun w hw => h1.2.2 w (fun he => hw1_not (by subst he; exact List.mem_append_left _ hw))
  have hA1 : regValue (w1 :: z1 :: z2 :: r0Hi) s1.basis = iv_c0 y0r := by
    have hnd_s : (w1 :: z1 :: z2 :: r0Hi).Nodup := nodup_of_count_le_local hnd fun u => by simp only [List.count_append, List.count_cons]; omega
    rw [List.nodup_cons] at hnd_s
    have hz1' : s1.basis z1 = false := by rw [h1.2.2 z1 (fun he => hnd_s.1 (by subst he; simp)), hz1]
    have hz2' : s1.basis z2 = false := by rw [h1.2.2 z2 (fun he => hnd_s.1 (by subst he; simp)), hz2]
    have hr0' : regValue r0Hi s1.basis = (y0r * y0r + y0r) / 2 :=
      (regValue_congr r0Hi _ _ fun w hw => h1.2.2 w (fun he => hnd_s.1 (by subst he; simp [hw]))).trans hr0
    exact regValue_r0_full_r34 hy0r (by rw [h1.2.1, hw1]; rfl) hz1' hz2' hr0'
  have hp1_0 : AllZero pool s1.basis := fun w hw => by
    rw [h1.2.2 w (fun he => by rw [he] at hw; exact W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by simp only [List.count_append, List.count_cons, List.count_nil]; omega) (by simp : w1 ∈ [w1]) hw)]
    exact hp0 w hw
  have hm := run_X_sandwich_spec w1 (subKBC (w1 :: z1 :: z2 :: r0Hi) B none none pool).1 s m
  set m0 := m.take (measurementCount (subKBC (w1 :: z1 :: z2 :: r0Hi) B none none pool).1)
  have ho := subKBC_spec (w1 :: z1 :: z2 :: r0Hi) B none none pool hnd' hB (by simp; omega) hcap s1 m0 hp1_0
  set s2 := run (subKBC (w1 :: z1 :: z2 :: r0Hi) B none none pool).1 m0 s1
  have h3 := run_X_spec_r34 w1 s2 []
  rw [hm]
  refine ⟨by rw [h3.1, ho.1, h1.1], ?_, ?_, ho.2.2.2.2.1, ho.2.2.2.2.2.1, ?_⟩
  · rw [regValue_congr B _ _ (fun w hw => h3.2.2 w (fun he => hw1_not (by subst he; exact List.mem_append_left _ hw))), ho.2.1, hBv1, hA1, optBit_none, Bool.toNat_false, Nat.add_zero]
  · simpa only [hBv1, hA1, optBit_none] using ho.2.2.2.1.congr (fun w hw => h3.2.2 w (fun he => hw1_not (by subst he; exact List.mem_append_right _ hw)))
  · intro q hq
    by_cases hqw : q = w1
    · subst hqw; rw [h3.2.1, ho.2.2.2.2.2.2 q (by simpa [W4_Toom4_Sem.optL] using hq), h1.2.1, Bool.not_not]
    · rw [h3.2.2 q hqw, ho.2.2.2.2.2.2 q (by simpa [W4_Toom4_Sem.optL] using hq), h1.2.2 q hqw]

theorem subKBCRev_r0_wrap_spec (w1 z1 z2 : Wire) (r0Hi B : List Wire) (kept : List BankEntry) (pool : Pool)
    (hnd : (w1 :: z1 :: z2 :: r0Hi ++ B ++ keptWires kept ++ pool).Nodup)
    (hB : 1 ≤ B.length) (hAB : r0Hi.length + 3 ≤ B.length)
    (avMin : Nat) (hlay : KbcLayout 0 B.length avMin kept) (hav : avMin ≤ pool.length)
    (y0r b0 : Nat) (hy0r : y0r < 2 ^ 63) (hb0 : b0 < 2 ^ B.length) (s : State) (m : List Bool)
    (hw1 : s.basis w1 = false) (hz1 : s.basis z1 = false) (hz2 : s.basis z2 = false)
    (hr0 : regValue r0Hi s.basis = (y0r * y0r + y0r) / 2)
    (hBv : regValue B s.basis = (b0 + 2 ^ B.length - iv_c0 y0r) % 2 ^ B.length)
    (hKept : SubKbcKept (iv_c0 y0r) b0 false kept s.basis) (hp0 : AllZero pool s.basis) :
    let res := subKBCRev (w1 :: z1 :: z2 :: r0Hi) B kept none none pool
    let out := run ([.X w1] ++ res.1 ++ [.X w1]) m s
    out.phase = s.phase ∧
    regValue B out.basis = b0 ∧
    AllZero (keptWires kept) out.basis ∧
    List.Perm res.2 (keptWires kept ++ pool) ∧
    ∀ q, q ∉ B ++ keptWires kept → out.basis q = s.basis q := by
  dsimp only
  have h1 := run_X_spec_r34 w1 s []
  set s1 := run [.X w1] [] s
  have hnd' : ((w1 :: z1 :: z2 :: r0Hi) ++ B ++ W4_Toom4_Sem.optL none ++ W4_Toom4_Sem.optL none ++ keptWires kept ++ pool).Nodup := by
    simpa [W4_Toom4_Sem.optL, List.append_assoc] using hnd
  have hw1_not : w1 ∉ B ++ keptWires kept := fun hm =>
    W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by simp only [List.count_append, List.count_cons, List.count_nil]; omega) (by simp : w1 ∈ [w1]) hm
  have hBv1 : regValue B s1.basis = regValue B s.basis :=
    regValue_congr B _ _ fun w hw => h1.2.2 w (fun he => hw1_not (by subst he; exact List.mem_append_left _ hw))
  have hA1 : regValue (w1 :: z1 :: z2 :: r0Hi) s1.basis = iv_c0 y0r := by
    have hnd_s : (w1 :: z1 :: z2 :: r0Hi).Nodup := nodup_of_count_le_local hnd fun u => by simp only [List.count_append, List.count_cons]; omega
    rw [List.nodup_cons] at hnd_s
    exact regValue_r0_full_r34 hy0r (by rw [h1.2.1, hw1]; rfl)
      (by rw [h1.2.2 z1 (fun he => hnd_s.1 (by subst he; simp)), hz1])
      (by rw [h1.2.2 z2 (fun he => hnd_s.1 (by subst he; simp)), hz2])
      ((regValue_congr r0Hi _ _ fun w hw => h1.2.2 w (fun he => hnd_s.1 (by subst he; simp [hw]))).trans hr0)
  have hp1_0 : AllZero pool s1.basis := fun w hw => by
    rw [h1.2.2 w (fun he => by rw [he] at hw; exact W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by simp only [List.count_append, List.count_cons, List.count_nil]; omega) (by simp : w1 ∈ [w1]) hw)]; exact hp0 w hw
  have hm := run_X_sandwich_spec w1 (subKBCRev (w1 :: z1 :: z2 :: r0Hi) B kept none none pool).1 s m
  set m0 := m.take (measurementCount (subKBCRev (w1 :: z1 :: z2 :: r0Hi) B kept none none pool).1)
  have ho := subKBCRev_spec (w1 :: z1 :: z2 :: r0Hi) B kept none none pool hnd' hB (by simp; omega) avMin hlay hav (iv_c0 y0r) b0 false hb0 s1 m0 hp1_0 hA1 (by rw [hBv1, hBv]; rfl) rfl
    (hKept.congr fun w hw => h1.2.2 w (fun he => hw1_not (by subst he; exact List.mem_append_right _ hw)))
  set s2 := run (subKBCRev (w1 :: z1 :: z2 :: r0Hi) B kept none none pool).1 m0 s1
  have h3 := run_X_spec_r34 w1 s2 []
  rw [hm]
  refine ⟨by rw [h3.1, ho.1, h1.1], ?_, ?_, ho.2.2.2.2.1, ?_⟩
  · rw [regValue_congr B _ _ (fun w hw => h3.2.2 w (fun he => hw1_not (by subst he; exact List.mem_append_left _ hw))), ho.2.1]
  · intro w hw; rw [h3.2.2 w (fun he => hw1_not (by subst he; exact List.mem_append_right _ hw))]; exact ho.2.2.2.1 w hw
  · intro q hq
    by_cases hqw : q = w1
    · subst hqw; rw [h3.2.1, ho.2.2.2.2.2 q (by simpa [W4_Toom4_Sem.optL] using hq), h1.2.1, Bool.not_not]
    · rw [h3.2.2 q hqw, ho.2.2.2.2.2 q (by simpa [W4_Toom4_Sem.optL] using hq), h1.2.2 q hqw]

theorem allZero_sub_r34 {l1 l2 : List Wire} {b : BasisState}
    (hle : ∀ w, l1.count w ≤ l2.count w) (h : AllZero l2 b) : AllZero l1 b :=
  fun w hw => h w (by
    have hpos : 0 < l1.count w := List.count_pos_iff.mpr hw
    have := hle w; exact List.count_pos_iff.mp (by omega))

private theorem allZero_frame_r34 {l S : List Wire} {b1 b2 : BasisState}
    (hfr : ∀ q, q ∉ S → b2 q = b1 q) (hdisj : ∀ w ∈ l, w ∉ S) (h : AllZero l b1) :
    AllZero l b2 :=
  fun w hw => (hfr w (hdisj w hw)).trans (h w hw)

theorem allZero_release1_r34 {x : Wire} {p p' : Pool} {b : BasisState}
    (hrel : release1 x p = p') (hx : b x = false) (hp : AllZero p b) : AllZero p' b := by
  have hperm := release1_perm x p; rw [hrel] at hperm
  intro w hw
  have hm := hperm.2.subset hw
  simp only [List.mem_cons] at hm
  rcases hm with rfl | hmp
  · exact hx
  · exact hp w hmp

theorem allZero_release_r34 {xs : List Wire} {p p' : Pool} {b : BasisState}
    (hrel : release xs p = p') (hxs : AllZero xs b) (hp : AllZero p b) : AllZero p' b := by
  have hperm := release_perm xs p; rw [hrel] at hperm
  intro w hw
  have hm := hperm.2.subset hw
  simp only [List.mem_append] at hm
  rcases hm with h1 | h2
  · exact hxs w h1
  · exact hp w h2

private theorem count_r4_split3 (r4 : List Wire) (hr4 : 3 ≤ r4.length) (w : Wire) :
    [r4.headD 0].count w + [(r4.drop 1).headD 0].count w + [(r4.drop 2).headD 0].count w +
      (r4.drop 3).count w = r4.count w := by
  rcases r4 with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩ <;> simp only [List.length_nil, List.length_cons] at hr4
  · omega
  · omega
  · omega
  · simp only [List.headD_cons, List.drop_succ_cons, List.drop_zero, List.count_cons, List.count_nil]; omega

theorem count_take_drop_eq (l : List Wire) (k : Nat) (w : Wire) :
    (l.take k).count w + (l.drop k).count w = l.count w := by
  rw [← List.count_append, List.take_append_drop]

private theorem count_top2_eq (l : List Wire) (n : Nat) (hl : l.length = n + 2) (w : Wire) :
    (l.take n).count w + [(l.drop n).headD 0].count w + [(l.drop (n + 1)).headD 0].count w = l.count w := by
  have hd : (l.drop n).length = 2 := by simp [hl]
  rcases he : l.drop n with _ | ⟨a, _ | ⟨c, _ | ⟨d, t⟩⟩⟩ <;> simp [he] at hd
  have hd1 : l.drop (n + 1) = [c] := by rw [show n + 1 = n + 1 from rfl, ← List.drop_drop, he]; rfl
  have hc := count_take_drop_eq l n w
  rw [he] at hc; rw [hd1]; simp only [List.headD_cons, List.count_cons, List.count_nil] at hc ⊢; omega

theorem count_top1_eq (l : List Wire) (n : Nat) (hl : l.length = n + 1) (w : Wire) :
    (l.take n).count w + [(l.drop n).headD 0].count w = l.count w := by
  have hd : (l.drop n).length = 1 := by simp [hl]
  rcases he : l.drop n with _ | ⟨a, _ | ⟨c, t⟩⟩ <;> simp [he] at hd
  have hc := count_take_drop_eq l n w
  rw [he] at hc; simp only [List.headD_cons, List.count_cons, List.count_nil] at hc ⊢; omega

private theorem headD_take_eq (l : List Wire) (n : Nat) (hl : n + 1 ≤ l.length) :
    ((l.take (n + 1)).drop n).headD 0 = (l.drop n).headD 0 := by
  rw [List.drop_take]
  have hd : (l.drop n).length ≥ 1 := by simp; omega
  rcases he : l.drop n with _ | ⟨a, t⟩ <;> simp [he] at hd ⊢

private theorem headD_drop_not_mem_drop (r : List Wire) (j k : Nat) (hnd : r.Nodup) (hjk : j < k) :
    (r.drop j).headD 0 ∉ r.drop k := by
  induction r generalizing j k with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    cases j with
    | zero =>
      cases k with
      | zero => omega
      | succ k' =>
        simp only [List.drop_zero, List.headD_cons, List.drop_succ_cons]
        exact fun hm => hnd.1 (List.mem_of_mem_drop hm)
    | succ j' =>
      cases k with
      | zero => omega
      | succ k' =>
        simp only [List.drop_succ_cons]
        exact ih j' k' hnd.2 (by omega)

theorem r34_run_CX (c t : Wire) (s : State) (m : List Bool) :
    (run [.CX c t] m s).phase = s.phase ∧
    (run [.CX c t] m s).basis t = (s.basis t ^^ s.basis c) ∧
    ∀ q, q ≠ t → (run [.CX c t] m s).basis q = s.basis q := by
  simp only [run, List.take_nil, List.drop_nil, writeBit_self]
  exact ⟨trivial, trivial, fun q hq => writeBit_of_ne _ _ hq⟩

theorem r34_r4_133_inv {y0r y1 y2 y3 : Nat} {r4_133 : List Wire} {s4 : Wire} {b : BasisState}
    (hy0r : y0r < 2 ^ 63) (hy1 : y1 < 2 ^ 64) (hy2 : y2 < 2 ^ 64) (hy3 : y3 < 2 ^ 64)
    (hl : r4_133.length = 133) (hs4 : s4 = (r4_133.drop 132).headD 0)
    (hv : regValue r4_133 b = ivR34_nr4 y0r y1 y2 y3) :
    (regValue (r4_133.take 132) b : Int) - (OptSquareCore.b2n (b s4) : Int) * (2 ^ 132 : Int) =
      -(((iv_r4 y0r y1 y2 y3) / 8 : Nat) : Int) := by
  have hr4_lt : iv_r4 y0r y1 y2 y3 / 8 < 2 ^ 132 := by
    have h1 : (iv_y0 y0r : Int) + 4 * y2 < 5 * 2 ^ 64 := by unfold iv_y0; omega
    have h2 : 2 * (y1 : Int) + 8 * y3 < 10 * 2 ^ 64 := by omega
    have hab : |(iv_y0 y0r : Int) + 4 * y2 - 2 * (y1 + 4 * y3)| < 10 * 2 ^ 64 := abs_lt.mpr ⟨by omega, by omega⟩
    have h3 : iv_r4 y0r y1 y2 y3 < 2 ^ 135 := by
      unfold iv_r4; zify; nlinarith [abs_nonneg ((iv_y0 y0r : Int) + 4 * y2 - 2 * (y1 + 4 * y3))]
    omega
  have hsp := regValue_drop_take_split r4_133 132 b
  have htb := top_bit_eq r4_133 132 (by omega) b
  rw [regValue_drop_eq, hv] at hsp
  rw [hv] at htb; rw [hs4]
  have hlo_lt : regValue (r4_133.take 132) b < 2 ^ 132 := by
    have := regValue_lt (r4_133.take 132) b
    rw [List.length_take, Nat.min_eq_left (by omega)] at this; exact this
  unfold ivR34_nr4 at hsp htb
  generalize hq : iv_r4 y0r y1 y2 y3 / 8 = q at hr4_lt hsp htb ⊢
  by_cases h0 : q = 0
  · rw [h0] at hsp htb ⊢; simp only [Nat.sub_zero, Nat.mod_self] at hsp htb
    cases hb : b ((r4_133.drop 132).headD 0) <;> (rw [hb] at htb; simp [OptSquareCore.b2n] at htb ⊢; try omega)
  · rw [Nat.mod_eq_of_lt (by omega)] at hsp htb
    cases hb : b ((r4_133.drop 132).headD 0) <;> (rw [hb] at htb; simp [OptSquareCore.b2n] at htb ⊢; try omega)

theorem c6_val_eq (y3 : Nat) : y3 % 2 + 2 * (2 * (y3 * y3 / 4)) = iv_c6 y3 := by
  unfold iv_c6 c6Of
  have h1 : y3 * y3 = 4 * (y3 * y3 / 4) + y3 * y3 % 4 := (Nat.div_add_mod (y3 * y3) 4).symm
  have h2 : y3 * y3 % 4 = y3 % 2 := by
    rw [Nat.mul_mod]
    have h4 : y3 % 4 = 0 ∨ y3 % 4 = 1 ∨ y3 % 4 = 2 ∨ y3 % 4 = 3 := by omega
    rcases h4 with h | h | h | h <;> simp [h] <;> omega
  omega

/-- Forward Block 1 (Ops 01–06) of `toom4InterpFwdR34`. -/
private theorem interpFwdR34_B1
    (y3_0 : Wire) (r0Hi r6Hi r1 r2 r3 r4 r5 : List Wire) (p0 : Pool)
    (r2_1 r2_2 r1_1 : List Wire)
    (w1 z1 z2 z3 : Wire)
    (p1 p2 p3 p4 p5 p7 p8 p9 p10 p11 p12 p13 p14 p15 : Pool)
    (q01 q02 q03b q04 q05 q06 : Program) (k01 k02 k03 k04 k05 k06 : List BankEntry)
    (hnd : ([y3_0] ++ r6Hi ++ r0Hi ++ r1 ++ r2 ++ r3 ++ r4 ++ r5 ++ p0).Nodup)
    (hr0 : r0Hi.length = 125) (hr6 : r6Hi.length = 126)
    (hr1 : r1.length = 132) (hr2 : r2.length = 130) (hr3 : r3.length = 136)
    (hr4 : r4.length = 135) (hr5 : r5.length = 136)
    (hlb_p0 : 78 ≤ p0.length)
    (he_r2_1 : grow r2 2 p0 = (r2_1, p1))
    (h01 : rsubKBC r1 r2_1 p1 = (q01, k01, p2))
    (he_r2_2 : rshiftRelease r2_1 1 p2 = (r2_2, p3))
    (hrp4 : release1 ((r4.drop 2).headD 0) p3 = p4)
    (h02 : subKBC (r3.drop 3) (r4.drop 3 ++ [(r4.drop 1).headD 0]) none none p4 = (q02, k02, p5))
    (ha03 : alloc3 p5 = (w1, z1, z2, p7))
    (h03 : subKBC (w1 :: z1 :: z2 :: r0Hi) r1 none none p7 = (q03b, k03, p8))
    (hrp9 : release [w1, z1, z2] p8 = p9)
    (ha04 : alloc1 p9 = (z3, p10))
    (h04 : subKBC (y3_0 :: z3 :: r6Hi) r1 none none p10 = (q04, k04, p11))
    (hrp12 : release1 z3 p11 = p12)
    (h05 : subKBC r1 (r5.drop 4) none none p12 = (q05, k05, p13))
    (h06 : subKBC r2_2 r1 none none p13 = (q06, k06, p14))
    (he_r1_1 : shrinkTop r1 1 p14 = (r1_1, p15))
    (y0r y1 y2 y3 : Nat) (hy0r : y0r < 2 ^ 63) (hy1 : y1 < 2 ^ 64) (hy2 : y2 < 2 ^ 64) (hy3 : y3 < 2 ^ 64)
    (F : W4_Toom4_L2.InterpL2Arith y0r y1 y2 y3)
    (s0 : State) (m : List Bool)
    (hy3_0 : (s0.basis y3_0).toNat = y3 % 2)
    (hv0 : regValue r0Hi s0.basis = (y0r * y0r + y0r) / 2)
    (hv1 : regValue r1 s0.basis = iv_r1 y0r y1 y2 y3)
    (hv2 : regValue r2 s0.basis = iv_r2 y0r y1 y2 y3)
    (hv3 : NegR3Val y0r y1 y2 y3 r3 s0.basis)
    (hv4 : NegR4Val y0r y1 y2 y3 r4 s0.basis)
    (hv5 : regValue r5 s0.basis = iv_r5 y0r y1 y2 y3)
    (hv6 : regValue r6Hi s0.basis = (y3 * y3) / 4)
    (hp0_0 : AllZero p0 s0.basis) :
    let r4_2s := r4.headD 0 :: (r4.drop 3 ++ [(r4.drop 1).headD 0])
    (∃ out : State,
      run (q01 ++ q02 ++ ([.X w1] ++ q03b ++ [.X w1]) ++ q04 ++ q05 ++ q06) m s0 = out ∧
      out.phase = s0.phase ∧
      regValue r1_1 out.basis = W4_Toom4_L2.ivL2_e1 y0r y1 y2 y3 ∧
      regValue r2_2 out.basis = iv_S1 y0r y1 y2 y3 ∧
      NegR3Val y0r y1 y2 y3 r3 out.basis ∧
      regValue r4_2s out.basis = iv_S2 y0r y1 y2 y3 ∧
      regValue r5 out.basis = W4_Toom4_L2.ivL2_r5s y0r y1 y2 y3 ∧
      RsubKbcKept (iv_r1 y0r y1 y2 y3) (iv_r2 y0r y1 y2 y3) k01 out.basis ∧
      SubKbcKept (ivR34_nr3 y0r y1 y2 y3) (ivR34_nr4 y0r y1 y2 y3) false k02 out.basis ∧
      SubKbcKept (iv_c0 y0r) (iv_r1 y0r y1 y2 y3) false k03 out.basis ∧
      SubKbcKept (iv_c6 y3) (W4_Toom4_L2.ivL2_a3 y0r y1 y2 y3) false k04 out.basis ∧
      SubKbcKept (W4_Toom4_L2.ivL2_a4 y0r y1 y2 y3) (iv_r5 y0r y1 y2 y3 / 2 ^ 4) false k05 out.basis ∧
      SubKbcKept (iv_S1 y0r y1 y2 y3) (W4_Toom4_L2.ivL2_a4 y0r y1 y2 y3) false k06 out.basis ∧
      AllZero p15 out.basis ∧
      ∀ q, q ∉ r1 ++ r2 ++ r3 ++ r4 ++ r5 ++ p0 → out.basis q = s0.basis q) ∧
    (1 ≤ p2.length ∧ p2.length + k01.length + 2 = p0.length ∧ KbcLayout 0 132 (p2.length - 1) k01 ∧ k01.length ≤ 1) ∧
    (p5.length + k02.length = p2.length + 2 ∧ KbcLayout 0 133 p5.length k02 ∧ k02.length ≤ 1) ∧
    (p8.length + k03.length + 3 = p5.length ∧ KbcLayout 0 132 p8.length k03 ∧ k03.length ≤ 1) ∧
    (p11.length + k04.length = p8.length + 2 ∧ KbcLayout 0 132 p11.length k04 ∧ k04.length ≤ 1) ∧
    (p13.length + k05.length = p11.length + 1 ∧ KbcLayout 0 132 p13.length k05 ∧ k05.length ≤ 1) ∧
    (p14.length + k06.length = p13.length ∧ KbcLayout 0 132 p14.length k06 ∧ k06.length ≤ 1) ∧
    (p15.length = p14.length + 1 ∧ r1_1.length = 131 ∧ r2_2.length = 131 ∧ r4_2s.length = 134) ∧
    (∀ w, r1_1.count w + r2_2.count w + r3.count w + r4_2s.count w + r5.count w +
      (keptWires k01).count w + (keptWires k02).count w + (keptWires k03).count w +
      (keptWires k04).count w + (keptWires k05).count w + (keptWires k06).count w + p15.count w =
      r1.count w + r2.count w + r3.count w + r4.count w + r5.count w + p0.count w) := by
  intro r4_2s
  have R34 := r34_arith_facts y0r y1 y2 y3 hy0r hy1 hy2 hy3
  obtain ⟨mx5, m06, hrun⟩ := run_append2 _ _ m s0; rw [hrun]; clear hrun
  obtain ⟨mx4, m05, hrun⟩ := run_append2 _ _ mx5 s0; rw [hrun]; clear hrun
  obtain ⟨mx3, m04, hrun⟩ := run_append2 _ _ mx4 s0; rw [hrun]; clear hrun
  obtain ⟨mx2, m03, hrun⟩ := run_append2 _ _ mx3 s0; rw [hrun]; clear hrun
  obtain ⟨m01, m02, hrun⟩ := run_append2 _ _ mx2 s0; rw [hrun]; clear hrun
  -- Op 01
  have hg1 := grow_perm r2 2 p0 (by omega); rw [he_r2_1] at hg1; dsimp only at hg1
  have hl_r2_1 : r2_1.length = 132 := by omega
  have hpl_p1 : p1.length = p0.length - 2 := by omega
  have hC_p1 : ∀ w, r2_1.count w + p1.count w = r2.count w + p0.count w := fun w => by
    have := hg1.2.2.count_eq (a := w); simp only [List.count_append] at *; omega
  obtain ⟨hv_r2_1, hp1_0⟩ := grow_val_allZero he_r2_1 (by omega) hp0_0
  have hk1_01 : k01.length ≤ 1 := by
    have := rsubKBC_kept_le_one r1 r2_1 p1 (by omega) (by omega) (by omega)
    rw [h01] at this; exact this
  have ho01 := rsubKBC_spec r1 r2_1 p1
    (nodup_of_count_le_local hnd fun w => by have := hC_p1 w; simp only [List.count_append]; omega)
    (by omega) (by omega) (by omega) (le_kbcCap_of_le_two_mul (by omega)) s0 m01 hp1_0
  rw [h01] at ho01; dsimp only at ho01
  generalize hs1e : run q01 m01 s0 = s1 at *
  have hpl_p2 : p2.length + k01.length + 2 = p0.length := by
    have := perm_len_k_r34 ho01.2.2.2.2.2.1; omega
  have hC_p2 : ∀ w, r2_1.count w + (keptWires k01).count w + p2.count w = r2.count w + p0.count w := fun w => by
    have := hC_p1 w; have := ho01.2.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at *; omega
  clear hC_p1
  have hs1_r2_1 : regValue r2_1 s1.basis = 2 ^ 1 * iv_S1 y0r y1 y2 y3 := by
    rw [ho01.2.1, hl_r2_1, regValue_congr r1 _ _ (fun _ _ => rfl), hv1, hv_r2_1, hv2]; exact F.f01
  have hrs1 := rshiftRelease_perm r2_1 1 p2 (by omega); rw [he_r2_2] at hrs1; dsimp only at hrs1
  have hl_r2_2 : r2_2.length = 131 := by omega
  have hpl_p3 : p3.length = p2.length + 1 := by omega
  have hC_p3 : ∀ w, r2_2.count w + (keptWires k01).count w + p3.count w = r2.count w + p0.count w := fun w => by
    have := hC_p2 w; have := hrs1.2.2.count_eq (a := w); simp only [List.count_append] at *; omega
  obtain ⟨hvr_r2_2, hs1_p3_0⟩ := rshiftRelease_val_allZero he_r2_2
    (by rw [hs1_r2_1]; exact (W4_Toom4_L2.l2_rsh 1 _).1)
    (allZero_sub_r34 (fun w => by have := ho01.2.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at *; omega) hp1_0
      |> fun h => allZero_frame_r34 ho01.2.2.2.2.2.2 (fun w hw hm =>
        W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := ho01.2.2.2.2.2.1.count_eq (a := u); have := hC_p2 u; simp only [List.count_append] at *; omega) hw hm) h)
  have hs1_r2_2 : regValue r2_2 s1.basis = iv_S1 y0r y1 y2 y3 := by
    rw [hvr_r2_2, hs1_r2_1]; exact (W4_Toom4_L2.l2_rsh 1 _).2
  have hdisj1 : ∀ sub : List Wire, (∀ w, sub.count w ≤ (r1 ++ r3 ++ r4 ++ r5 ++ r0Hi ++ r6Hi ++ [y3_0]).count w) →
      ∀ q ∈ sub, s1.basis q = s0.basis q := fun sub hle q hq =>
    ho01.2.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hle u; have := ho01.2.2.2.2.2.1.count_eq (a := u); have := hC_p2 u
      simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) hq)
  clear hC_p2
  have hs1_k01 : RsubKbcKept (iv_r1 y0r y1 y2 y3) (iv_r2 y0r y1 y2 y3) k01 s1.basis := by
    simpa [hv1, hv_r2_1, hv2] using ho01.2.2.1
  -- Op 02
  set r4_0 := r4.headD 0; set s4w := (r4.drop 1).headD 0; set r4_2 := (r4.drop 2).headD 0
  set r4_133 := r4.drop 3 ++ [s4w]; set r3_133 := r3.drop 3
  have hl_r4_133 : r4_133.length = 133 := by simp [r4_133, hr4]
  have hl_r3_133 : r3_133.length = 133 := by simp [r3_133, hr3]
  have hr4_cnt : ∀ w, [r4_0].count w + [s4w].count w + [r4_2].count w + (r4.drop 3).count w = r4.count w :=
    count_r4_split3 r4 (by omega)
  have hr4_2s_cnt : ∀ w, r4_2s.count w = [r4_0].count w + r4_133.count w := fun w => by
    simp only [r4_2s, r4_133, r4_0, s4w, List.count_cons, List.count_append, List.count_nil]; omega
  have hrel4 := release1_perm r4_2 p3; rw [hrp4] at hrel4
  have hpl_p4 : p4.length = p3.length + 1 := by omega
  have hC_p4 : ∀ w, r2_2.count w + (keptWires k01).count w + p4.count w =
      [r4_2].count w + r2.count w + p0.count w := fun w => by
    have := hC_p3 w; have := hrel4.2.count_eq (a := w); simp only [List.count_cons, List.count_nil] at *; omega
  clear hC_p3
  have hs1_r4_2 : s1.basis r4_2 = false := by
    rw [hdisj1 r4 (fun u => by simp only [List.count_append]; omega) r4_2 (headD_drop_mem r4 2 (by omega))]
    exact hv4.2.1
  have hs1_p4_0 : AllZero p4 s1.basis := allZero_release1_r34 hrp4 hs1_r4_2 hs1_p3_0
  have hk1_02 : k02.length ≤ 1 := by
    have := subKBC_kept_le_one r3_133 r4_133 none none p4 (by omega) (by omega) (by omega)
    rw [h02] at this; exact this
  have hnd02 : (r3_133 ++ r4_133 ++ W4_Toom4_Sem.optL none ++ W4_Toom4_Sem.optL none ++ p4).Nodup :=
    nodup_of_count_le_local hnd fun w => by
      have := hC_p4 w; have := hr4_cnt w; have := W4_Toom4_Square.count_drop_le r3 3 w
      simp only [W4_Toom4_Sem.optL, r4_133, r3_133, List.count_append, List.count_cons, List.count_nil] at *; omega
  have ho02 := subKBC_spec r3_133 r4_133 none none p4 hnd02 (by omega) (by omega)
    (le_kbcCap_of_le_two_mul (by omega)) s1 m02 hs1_p4_0
  rw [h02] at ho02; dsimp only at ho02
  generalize hs2e : run q02 m02 s1 = s2 at *
  have hpl_p5 : p5.length + k02.length = p2.length + 2 := by
    have := perm_len_k_r34 ho02.2.2.2.2.2.1; omega
  have hC_p5 : ∀ w, r2_2.count w + r4_2s.count w + (keptWires k01).count w + (keptWires k02).count w + p5.count w =
      r2.count w + r4.count w + p0.count w := fun w => by
    have := hC_p4 w; have := hr4_cnt w; have := hr4_2s_cnt w; have := ho02.2.2.2.2.2.1.count_eq (a := w)
    simp only [r4_133, List.count_append, List.count_cons, List.count_nil] at *; omega
  clear hC_p4
  have hs1_r3_val : regValue r3_133 s1.basis = ivR34_nr3 y0r y1 y2 y3 :=
    (regValue_congr r3_133 _ _ fun q hq => hdisj1 r3 (fun u => by simp only [List.count_append]; omega) q (List.mem_of_mem_drop hq)).trans hv3.2.2.2
  have hs1_r4_val : regValue r4_133 s1.basis = ivR34_nr4 y0r y1 y2 y3 := by
    have hv4_s1 : NegR4Val y0r y1 y2 y3 r4 s1.basis :=
      ⟨(hdisj1 r4 (fun u => by simp only [List.count_append]; omega) _ (headD_drop_mem r4 0 (by omega))).trans hv4.1,
       hs1_r4_2,
       by rw [regValue_congr (r4.drop 3) _ _ (fun q hq => hdisj1 r4 (fun u => by simp only [List.count_append]; omega) q (List.mem_of_mem_drop hq)),
              hdisj1 r4 (fun u => by simp only [List.count_append]; omega) _ (headD_drop_mem r4 1 (by omega))]; exact hv4.2.2⟩
    exact neg_r4_133_val hy0r hy1 hy2 hy3 hr4 hv4_s1
  have hfr2_not : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r6Hi ++ r0Hi ++ r1 ++ r2_2 ++ r3 ++ [r4_0] ++ r5 ++ keptWires k01).count w) →
      ∀ q ∈ sub, s2.basis q = s1.basis q := fun sub hle q hq =>
    ho02.2.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hle u; have := hC_p5 u; have := ho02.2.2.2.2.2.1.count_eq (a := u); have := hr4_2s_cnt u
      simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega) hq)
  have hs2_r4_0 : s2.basis r4_0 = false := by
    rw [hfr2_not [r4_0] (fun u => by simp only [List.count_append]; omega) r4_0 (by simp),
        hdisj1 r4 (fun u => by simp only [List.count_append]; omega) r4_0 (headD_drop_mem r4 0 (by omega))]
    exact hv4.1
  have hs2_r4_2s : regValue r4_2s s2.basis = iv_S2 y0r y1 y2 y3 := by
    show regValue (r4_0 :: r4_133) s2.basis = _
    rw [regValue_cons_eq, hs2_r4_0, Bool.toNat_false, Nat.zero_add,
        ho02.2.1, hl_r4_133, hs1_r4_val, hs1_r3_val, optBit_none, Bool.toNat_false, Nat.add_zero, R34.1.1]
    exact R34.1.2.1
  have hs2_k02 : SubKbcKept (ivR34_nr3 y0r y1 y2 y3) (ivR34_nr4 y0r y1 y2 y3) false k02 s2.basis := by
    simpa [hs1_r3_val, hs1_r4_val, optBit_none] using ho02.2.2.2.1
  have hs2_p5_0 : AllZero p5 s2.basis :=
    allZero_frame_r34 ho02.2.2.2.2.2.2 (fun w hw hm =>
      W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hC_p5 u; have := hr4_2s_cnt u; have := ho02.2.2.2.2.2.1.count_eq (a := u)
        simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega) hw hm)
      (allZero_sub_r34 (fun w => by have := ho02.2.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at *; omega) hs1_p4_0)
  have hfr2_r1 : ∀ q ∈ r1, s2.basis q = s0.basis q := fun q hq =>
    (hfr2_not r1 (fun u => by simp only [List.count_append]; omega) q hq).trans
      (hdisj1 r1 (fun u => by simp only [List.count_append]; omega) q hq)
  have hfr2_r0 : ∀ q ∈ r0Hi, s2.basis q = s0.basis q := fun q hq =>
    (hfr2_not r0Hi (fun u => by simp only [List.count_append]; omega) q hq).trans
      (hdisj1 r0Hi (fun u => by simp only [List.count_append]; omega) q hq)
  have hfr2_r3 : ∀ q ∈ r3, s2.basis q = s0.basis q := fun q hq =>
    (hfr2_not r3 (fun u => by simp only [List.count_append]; omega) q hq).trans
      (hdisj1 r3 (fun u => by simp only [List.count_append]; omega) q hq)
  have hfr2_r5 : ∀ q ∈ r5, s2.basis q = s0.basis q := fun q hq =>
    (hfr2_not r5 (fun u => by simp only [List.count_append]; omega) q hq).trans
      (hdisj1 r5 (fun u => by simp only [List.count_append]; omega) q hq)
  have hfr2_r6 : ∀ q ∈ r6Hi, s2.basis q = s0.basis q := fun q hq =>
    (hfr2_not r6Hi (fun u => by simp only [List.count_append]; omega) q hq).trans
      (hdisj1 r6Hi (fun u => by simp only [List.count_append]; omega) q hq)
  have hs2_y3 : (s2.basis y3_0).toNat = y3 % 2 := by
    rw [hfr2_not [y3_0] (fun u => by simp only [List.count_append]; omega) y3_0 (by simp),
        hdisj1 [y3_0] (fun u => by simp only [List.count_append]; omega) y3_0 (by simp), hy3_0]
  have hs2_r2_2 : regValue r2_2 s2.basis = iv_S1 y0r y1 y2 y3 :=
    (regValue_congr r2_2 _ _ (hfr2_not r2_2 (fun u => by simp only [List.count_append]; omega))).trans hs1_r2_2
  have hs2_k01 : RsubKbcKept (iv_r1 y0r y1 y2 y3) (iv_r2 y0r y1 y2 y3) k01 s2.basis :=
    hs1_k01.congr (hfr2_not (keptWires k01) (fun u => by simp only [List.count_append]; omega))
  -- Op 03
  have ha3p := alloc3_perm p5 (by omega); rw [ha03] at ha3p; dsimp only at ha3p
  have hC_p7 : ∀ w, r2_2.count w + r4_2s.count w + (keptWires k01).count w + (keptWires k02).count w +
      [w1, z1, z2].count w + p7.count w = r2.count w + r4.count w + p0.count w := fun w => by
    have := hC_p5 w; have := ha3p.2.count_eq (a := w); simp only [List.count_append, List.count_cons, List.count_nil] at *; omega
  clear hC_p5
  have hs2_w1z : AllZero [w1, z1, z2] s2.basis :=
    allZero_sub_r34 (fun w => by have := ha3p.2.count_eq (a := w); simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) hs2_p5_0
  have hs2_p7_0 : AllZero p7 s2.basis :=
    allZero_sub_r34 (fun w => by have := ha3p.2.count_eq (a := w); simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) hs2_p5_0
  have hk1_03 : k03.length ≤ 1 := by
    have := subKBC_kept_le_one (w1 :: z1 :: z2 :: r0Hi) r1 none none p7 (by omega) (by omega) (by omega)
    rw [h03] at this; exact this
  have hnd03 : (w1 :: z1 :: z2 :: r0Hi ++ r1 ++ p7).Nodup :=
    nodup_of_count_le_local hnd fun w => by
      have := hC_p7 w; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega
  have ho03 := subKBC_r0_wrap_spec w1 z1 z2 r0Hi r1 p7 hnd03 (by omega) (by omega)
    (le_kbcCap_of_le_two_mul (by omega)) y0r hy0r s2 m03
    (hs2_w1z w1 (by simp)) (hs2_w1z z1 (by simp)) (hs2_w1z z2 (by simp))
    ((regValue_congr r0Hi _ _ hfr2_r0).trans hv0) hs2_p7_0
  rw [h03] at ho03; dsimp only at ho03
  generalize hs3e : run ([.X w1] ++ q03b ++ [.X w1]) m03 s2 = s3 at *
  have hrel9 := release_perm [w1, z1, z2] p8; rw [hrp9] at hrel9
  have hpl_p8 : p8.length + k03.length + 3 = p5.length := by
    have := perm_len_k_r34 ho03.2.2.2.2.1; omega
  have hpl_p9 : p9.length = p8.length + 3 := by simp only [List.length_cons, List.length_nil] at hrel9; omega
  have hC_p9 : ∀ w, r2_2.count w + r4_2s.count w + (keptWires k01).count w + (keptWires k02).count w +
      (keptWires k03).count w + p9.count w = r2.count w + r4.count w + p0.count w := fun w => by
    have := hC_p7 w; have := ho03.2.2.2.2.1.count_eq (a := w); have := hrel9.2.count_eq (a := w)
    simp only [List.count_append, List.count_cons, List.count_nil] at *; omega
  clear hC_p7
  have hs3_r1 : regValue r1 s3.basis = W4_Toom4_L2.ivL2_a3 y0r y1 y2 y3 := by
    rw [ho03.2.1, hr1, regValue_congr r1 _ _ hfr2_r1, hv1]; exact F.f03
  have hs3_k03 : SubKbcKept (iv_c0 y0r) (iv_r1 y0r y1 y2 y3) false k03 s3.basis := by
    simpa [regValue_congr r1 _ _ hfr2_r1, hv1] using ho03.2.2.1
  have hs3_p9_0 : AllZero p9 s3.basis :=
    allZero_release_r34 hrp9
      (fun w hw => (ho03.2.2.2.2.2 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hC_p9 u; have := hrel9.2.count_eq (a := u); have := ho03.2.2.2.2.1.count_eq (a := u)
        simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) hw)).trans (hs2_w1z w hw))
      (allZero_frame_r34 ho03.2.2.2.2.2 (fun w hw hm =>
        W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := hC_p9 u; have := hrel9.2.count_eq (a := u)
          simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) hw hm)
        (allZero_sub_r34 (fun w => by have := ho03.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at *; omega) hs2_p7_0))
  have hfr3_not : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r6Hi ++ r0Hi ++ r2_2 ++ r3 ++ r4_2s ++ r5 ++ keptWires k01 ++ keptWires k02).count w) →
      ∀ q ∈ sub, s3.basis q = s2.basis q := fun sub hle q hq =>
    ho03.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hle u; have := hC_p9 u; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) hq)
  -- Op 04
  have ha4p := alloc1_perm p9 (by omega); rw [ha04] at ha4p; dsimp only at ha4p
  have hs3_z3 : s3.basis z3 = false := hs3_p9_0 z3 (ha4p.2.subset (by simp))
  have hs3_p10_0 : AllZero p10 s3.basis := fun w hw => hs3_p9_0 w (ha4p.2.subset (by simp [hw]))
  have hC_p10 : ∀ w, r2_2.count w + r4_2s.count w + (keptWires k01).count w + (keptWires k02).count w +
      (keptWires k03).count w + [z3].count w + p10.count w = r2.count w + r4.count w + p0.count w := fun w => by
    have := hC_p9 w; have := ha4p.2.count_eq (a := w); simp only [List.count_append, List.count_cons, List.count_nil] at *; omega
  clear hC_p9
  have hk1_04 : k04.length ≤ 1 := by
    have := subKBC_kept_le_one (y3_0 :: z3 :: r6Hi) r1 none none p10 (by omega) (by omega) (by omega)
    rw [h04] at this; exact this
  have hnd04 : (y3_0 :: z3 :: r6Hi ++ r1 ++ W4_Toom4_Sem.optL none ++ W4_Toom4_Sem.optL none ++ p10).Nodup :=
    nodup_of_count_le_local hnd fun w => by
      have := hC_p10 w; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega
  have ho04 := subKBC_spec (y3_0 :: z3 :: r6Hi) r1 none none p10 hnd04 (by omega) (by simp; omega)
    (le_kbcCap_of_le_two_mul (by omega)) s3 m04 hs3_p10_0
  rw [h04] at ho04; dsimp only at ho04
  generalize hs4e : run q04 m04 s3 = s4 at *
  have hs3_c6 : regValue (y3_0 :: z3 :: r6Hi) s3.basis = iv_c6 y3 := by
    rw [regValue_cons_eq, regValue_cons_eq, hfr3_not [y3_0] (fun u => by simp only [List.count_append]; omega) y3_0 (by simp), hs2_y3,
        hs3_z3, Bool.toNat_false, Nat.zero_add,
        regValue_congr r6Hi _ _ (fun q hq => (hfr3_not r6Hi (fun u => by simp only [List.count_append]; omega) q hq).trans (hfr2_r6 q hq)), hv6]
    exact c6_val_eq y3
  have hrel12 := release1_perm z3 p11; rw [hrp12] at hrel12
  have hpl_p11 : p11.length + k04.length = p8.length + 2 := by
    have := perm_len_k_r34 ho04.2.2.2.2.2.1; omega
  have hC_p12 : ∀ w, r2_2.count w + r4_2s.count w + (keptWires k01).count w + (keptWires k02).count w +
      (keptWires k03).count w + (keptWires k04).count w + p12.count w = r2.count w + r4.count w + p0.count w := fun w => by
    have := hC_p10 w; have := ho04.2.2.2.2.2.1.count_eq (a := w); have := hrel12.2.count_eq (a := w)
    simp only [List.count_append, List.count_cons, List.count_nil] at *; omega
  clear hC_p10
  have hs4_r1 : regValue r1 s4.basis = W4_Toom4_L2.ivL2_a4 y0r y1 y2 y3 := by
    rw [ho04.2.1, hr1, hs3_r1, hs3_c6, optBit_none, Bool.toNat_false, Nat.add_zero]; exact F.f04
  have hs4_k04 : SubKbcKept (iv_c6 y3) (W4_Toom4_L2.ivL2_a3 y0r y1 y2 y3) false k04 s4.basis := by
    simpa [hs3_c6, hs3_r1, optBit_none] using ho04.2.2.2.1
  have hs4_p12_0 : AllZero p12 s4.basis :=
    allZero_release1_r34 hrp12
      ((ho04.2.2.2.2.2.2 z3 (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hC_p12 u; have := hrel12.2.count_eq (a := u); have := ho04.2.2.2.2.2.1.count_eq (a := u)
        simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega) (by simp : z3 ∈ [z3]))).trans hs3_z3)
      (allZero_frame_r34 ho04.2.2.2.2.2.2 (fun w hw hm =>
        W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := hC_p12 u; have := hrel12.2.count_eq (a := u)
          simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega) hw hm)
        (allZero_sub_r34 (fun w => by have := ho04.2.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at *; omega) hs3_p10_0))
  have hfr4_not : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r6Hi ++ r0Hi ++ r2_2 ++ r3 ++ r4_2s ++ r5 ++ keptWires k01 ++ keptWires k02).count w) →
      ∀ q ∈ sub, s4.basis q = s2.basis q := fun sub hle q hq =>
    (ho04.2.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hle u; have := hC_p12 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega) hq)).trans
      (hfr3_not sub hle q hq)
  -- Op 05
  have hk1_05 : k05.length ≤ 1 := by
    have := subKBC_kept_le_one r1 (r5.drop 4) none none p12 (by simp [hr5]) (by omega) (by simp [hr5]; omega)
    rw [h05] at this; exact this
  have hnd05 : (r1 ++ r5.drop 4 ++ W4_Toom4_Sem.optL none ++ W4_Toom4_Sem.optL none ++ p12).Nodup :=
    nodup_of_count_le_local hnd fun w => by
      have := hC_p12 w; have := W4_Toom4_Square.count_drop_le r5 4 w; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at *; omega
  have ho05 := subKBC_spec r1 (r5.drop 4) none none p12 hnd05 (by simp; omega) (by simp; omega)
    (le_kbcCap_of_le_two_mul (by simp; omega)) s4 m05 hs4_p12_0
  rw [h05] at ho05; dsimp only at ho05
  generalize hs5e : run q05 m05 s4 = s5 at *
  have hpl_p13 : p13.length + k05.length = p11.length + 1 := by
    have := perm_len_k_r34 ho05.2.2.2.2.2.1; omega
  have hC_p13 : ∀ w, r2_2.count w + r4_2s.count w + (keptWires k01).count w + (keptWires k02).count w +
      (keptWires k03).count w + (keptWires k04).count w + (keptWires k05).count w + p13.count w =
      r2.count w + r4.count w + p0.count w := fun w => by
    have := hC_p12 w; have := ho05.2.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at *; omega
  clear hC_p12
  have hs4_r5_v : regValue r5 s4.basis = iv_r5 y0r y1 y2 y3 :=
    (regValue_congr r5 _ _ (fun q hq => (hfr4_not r5 (fun u => by simp only [List.count_append]; omega) q hq).trans (hfr2_r5 q hq))).trans hv5
  have hs5_r5 : regValue r5 s5.basis = W4_Toom4_L2.ivL2_r5s y0r y1 y2 y3 := by
    rw [regValue_drop_take_split r5 4 s5.basis,
        regValue_congr (r5.take 4) _ _ (fun q hq => ho05.2.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := hC_p13 u; have := count_take_drop_eq r5 4 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at *; omega) hq)),
        ho05.2.1, show (r5.drop 4).length = 132 by simp [hr5], regValue_drop_eq, hs4_r5_v, hs4_r1,
        optBit_none, Bool.toNat_false, Nat.add_zero]
    have hlo : regValue (r5.take 4) s4.basis = iv_r5 y0r y1 y2 y3 % 2 ^ 4 := by
      have hsp := regValue_drop_take_split r5 4 s4.basis
      have hlt : regValue (r5.take 4) s4.basis < 2 ^ 4 := by
        have := regValue_lt (r5.take 4) s4.basis
        rw [List.length_take, Nat.min_eq_left (by omega)] at this; exact this
      rw [hs4_r5_v] at hsp; omega
    rw [hlo]; exact F.f05
  have hs5_k05 : SubKbcKept (W4_Toom4_L2.ivL2_a4 y0r y1 y2 y3) (iv_r5 y0r y1 y2 y3 / 2 ^ 4) false k05 s5.basis := by
    simpa [hs4_r1, regValue_drop_eq, hs4_r5_v, optBit_none] using ho05.2.2.2.1
  have hs5_p13_0 : AllZero p13 s5.basis :=
    allZero_frame_r34 ho05.2.2.2.2.2.2 (fun w hw hm =>
      W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hC_p13 u; have := W4_Toom4_Square.count_drop_le r5 4 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at *; omega) hw hm)
      (allZero_sub_r34 (fun w => by have := ho05.2.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at *; omega) hs4_p12_0)
  have hfr5_not : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r6Hi ++ r0Hi ++ r1 ++ r2_2 ++ r3 ++ r4_2s ++ keptWires k01 ++ keptWires k02 ++ keptWires k03 ++ keptWires k04).count w) →
      ∀ q ∈ sub, s5.basis q = s4.basis q := fun sub hle q hq =>
    ho05.2.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hle u; have := hC_p13 u; have := W4_Toom4_Square.count_drop_le r5 4 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at *; omega) hq)
  -- Op 06
  have hk1_06 : k06.length ≤ 1 := by
    have := subKBC_kept_le_one r2_2 r1 none none p13 (by omega) (by omega) (by omega)
    rw [h06] at this; exact this
  have hnd06 : (r2_2 ++ r1 ++ W4_Toom4_Sem.optL none ++ W4_Toom4_Sem.optL none ++ p13).Nodup :=
    nodup_of_count_le_local hnd fun w => by
      have := hC_p13 w; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at *; omega
  have ho06 := subKBC_spec r2_2 r1 none none p13 hnd06 (by omega) (by omega)
    (le_kbcCap_of_le_two_mul (by omega)) s5 m06 hs5_p13_0
  rw [h06] at ho06; dsimp only at ho06
  generalize hs6e : run q06 m06 s5 = s6 at *
  have hpl_p14 : p14.length + k06.length = p13.length := by have := perm_len_k_r34 ho06.2.2.2.2.2.1; omega
  have hC_p14 : ∀ w, r2_2.count w + r4_2s.count w + (keptWires k01).count w + (keptWires k02).count w +
      (keptWires k03).count w + (keptWires k04).count w + (keptWires k05).count w +
      (keptWires k06).count w + p14.count w = r2.count w + r4.count w + p0.count w := fun w => by
    have := hC_p13 w; have := ho06.2.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at *; omega
  clear hC_p13
  have hs5_r1 : regValue r1 s5.basis = W4_Toom4_L2.ivL2_a4 y0r y1 y2 y3 :=
    (regValue_congr r1 _ _ (hfr5_not r1 (fun u => by simp only [List.count_append]; omega))).trans hs4_r1
  have hs5_r2_2 : regValue r2_2 s5.basis = iv_S1 y0r y1 y2 y3 :=
    (regValue_congr r2_2 _ _ (fun q hq => (hfr5_not r2_2 (fun u => by simp only [List.count_append]; omega) q hq).trans (hfr4_not r2_2 (fun u => by simp only [List.count_append]; omega) q hq))).trans hs2_r2_2
  have hs6_r1 : regValue r1 s6.basis = W4_Toom4_L2.ivL2_e1 y0r y1 y2 y3 := by
    rw [ho06.2.1, hr1, hs5_r1, hs5_r2_2, optBit_none, Bool.toNat_false, Nat.add_zero]; exact F.f06
  have hs6_k06 : SubKbcKept (iv_S1 y0r y1 y2 y3) (W4_Toom4_L2.ivL2_a4 y0r y1 y2 y3) false k06 s6.basis := by
    simpa [hs5_r2_2, hs5_r1, optBit_none] using ho06.2.2.2.1
  have hs6_p14_0 : AllZero p14 s6.basis :=
    allZero_frame_r34 ho06.2.2.2.2.2.2 (fun w hw hm =>
      W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hC_p14 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at *; omega) hw hm)
      (allZero_sub_r34 (fun w => by have := ho06.2.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at *; omega) hs5_p13_0)
  have hsh := shrinkTop_perm r1 1 p14 (by omega); rw [he_r1_1] at hsh; dsimp only at hsh
  have hl_r1_1 : r1_1.length = 131 := by omega
  have hpl_p15 : p15.length = p14.length + 1 := by omega
  obtain ⟨hvr_r1_1, hs6_p15_0⟩ := shrinkTop_val_allZero he_r1_1 (by omega)
    (by rw [hs6_r1, hr1]; exact F.l06) hs6_p14_0
  have hC_p15 : ∀ w, r1_1.count w + r2_2.count w + r3.count w + r4_2s.count w + r5.count w +
      (keptWires k01).count w + (keptWires k02).count w + (keptWires k03).count w +
      (keptWires k04).count w + (keptWires k05).count w + (keptWires k06).count w + p15.count w =
      r1.count w + r2.count w + r3.count w + r4.count w + r5.count w + p0.count w := fun w => by
    have := hC_p14 w; have := hsh.2.2.count_eq (a := w); simp only [List.count_append] at *; omega
  have hfr6_noR5 : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r6Hi ++ r0Hi ++ r2_2 ++ r3 ++ r4_2s ++ keptWires k01 ++ keptWires k02).count w) →
      ∀ q ∈ sub, s6.basis q = s2.basis q := fun sub hle q hq =>
    (ho06.2.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hle u; have := hC_p14 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at *; omega) hq)).trans
    ((hfr5_not sub (fun u => by have := hle u; simp only [List.count_append] at *; omega) q hq).trans
    (hfr4_not sub (fun u => by have := hle u; simp only [List.count_append] at *; omega) q hq))
  have hs6_r5 : regValue r5 s6.basis = W4_Toom4_L2.ivL2_r5s y0r y1 y2 y3 :=
    (regValue_congr r5 _ _ (fun q hq => ho06.2.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hC_p14 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at *; omega) hq))).trans hs5_r5
  have hs6_k05 : SubKbcKept (W4_Toom4_L2.ivL2_a4 y0r y1 y2 y3) (iv_r5 y0r y1 y2 y3 / 2 ^ 4) false k05 s6.basis :=
    hs5_k05.congr (fun q hq => ho06.2.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hC_p14 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at *; omega) hq))
  have hfr6_all : ∀ q, q ∉ r1 ++ r2 ++ r3 ++ r4 ++ r5 ++ p0 → s6.basis q = s0.basis q := fun q hq => by
    have hq' : ∀ sub : List Wire, (∀ w, sub.count w ≤ (r1 ++ r2 ++ r3 ++ r4 ++ r5 ++ p0).count w) → q ∉ sub :=
      fun sub hle hm => hq (List.count_pos_iff.mp (by have := List.count_pos_iff.mpr hm; have := hle q; omega))
    rw [ho06.2.2.2.2.2.2 q (hq' _ (fun u => by
          have := hC_p14 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at *; omega)),
        ho05.2.2.2.2.2.2 q (hq' _ (fun u => by
          have := hC_p14 u; have := ho06.2.2.2.2.2.1.count_eq (a := u); have := W4_Toom4_Square.count_drop_le r5 4 u
          simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at *; omega)),
        ho04.2.2.2.2.2.2 q (hq' _ (fun u => by
          have := hC_p14 u; have := ho06.2.2.2.2.2.1.count_eq (a := u); have := ho05.2.2.2.2.2.1.count_eq (a := u)
          have := ha4p.2.count_eq (a := u); have := hrel12.2.count_eq (a := u)
          simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega)),
        ho03.2.2.2.2.2 q (hq' _ (fun u => by
          have := hC_p14 u; have := ho06.2.2.2.2.2.1.count_eq (a := u); have := ho05.2.2.2.2.2.1.count_eq (a := u)
          have := ho04.2.2.2.2.2.1.count_eq (a := u); have := hrel12.2.count_eq (a := u); have := hrel9.2.count_eq (a := u)
          simp only [List.count_append, List.count_cons, List.count_nil] at *; omega)),
        ho02.2.2.2.2.2.2 q (hq' _ (fun u => by
          have := hC_p14 u; have := ho06.2.2.2.2.2.1.count_eq (a := u); have := ho05.2.2.2.2.2.1.count_eq (a := u)
          have := ho04.2.2.2.2.2.1.count_eq (a := u); have := hrel12.2.count_eq (a := u); have := hrel9.2.count_eq (a := u)
          have := ho03.2.2.2.2.1.count_eq (a := u); have := hr4_cnt u; have := W4_Toom4_Square.count_drop_le r3 3 u
          have := hr4_2s_cnt u
          simp only [W4_Toom4_Sem.optL, r4_133, r3_133, List.count_append, List.count_cons, List.count_nil] at *; omega)),
        ho01.2.2.2.2.2.2 q (hq' _ (fun u => by
          have := hC_p14 u; have := ho06.2.2.2.2.2.1.count_eq (a := u); have := ho05.2.2.2.2.2.1.count_eq (a := u)
          have := ho04.2.2.2.2.2.1.count_eq (a := u); have := ha4p.2.count_eq (a := u); have := hrel12.2.count_eq (a := u); have := hrel9.2.count_eq (a := u)
          have := ho03.2.2.2.2.1.count_eq (a := u); have := ha3p.2.count_eq (a := u); have := ho02.2.2.2.2.2.1.count_eq (a := u); have := hrel4.2.count_eq (a := u)
          have := hrs1.2.2.count_eq (a := u); have := hg1.2.2.count_eq (a := u); have := hr4_cnt u; have := hr4_2s_cnt u
          simp only [r4_133, List.count_append, List.count_cons, List.count_nil] at *; omega))]
  have hs6_r3 : NegR3Val y0r y1 y2 y3 r3 s6.basis :=
    ⟨(hfr6_noR5 r3 (fun u => by simp only [List.count_append]; omega) _ (headD_drop_mem r3 0 (by omega))).trans
       ((hfr2_r3 _ (headD_drop_mem r3 0 (by omega))).trans hv3.1),
     (hfr6_noR5 r3 (fun u => by simp only [List.count_append]; omega) _ (headD_drop_mem r3 1 (by omega))).trans
       ((hfr2_r3 _ (headD_drop_mem r3 1 (by omega))).trans hv3.2.1),
     (hfr6_noR5 r3 (fun u => by simp only [List.count_append]; omega) _ (headD_drop_mem r3 2 (by omega))).trans
       ((hfr2_r3 _ (headD_drop_mem r3 2 (by omega))).trans hv3.2.2.1),
     (regValue_congr (r3.drop 3) _ _ (fun q hq =>
       (hfr6_noR5 r3 (fun u => by simp only [List.count_append]; omega) q (List.mem_of_mem_drop hq)).trans
         (hfr2_r3 q (List.mem_of_mem_drop hq)))).trans hv3.2.2.2⟩
  refine ⟨⟨s6, rfl, by rw [ho06.1, ho05.1, ho04.1, ho03.1, ho02.1, ho01.1],
    hvr_r1_1.trans hs6_r1,
    (regValue_congr r2_2 _ _ (hfr6_noR5 r2_2 (fun u => by simp only [List.count_append]; omega))).trans hs2_r2_2,
    hs6_r3,
    (regValue_congr r4_2s _ _ (hfr6_noR5 r4_2s (fun u => by simp only [List.count_append]; omega))).trans hs2_r4_2s,
    hs6_r5,
    hs2_k01.congr (hfr6_noR5 _ (fun u => by simp only [List.count_append]; omega)),
    hs2_k02.congr (hfr6_noR5 _ (fun u => by simp only [List.count_append]; omega)),
    hs3_k03.congr (fun q hq => (ho06.2.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hC_p14 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at *; omega) hq)).trans
      ((hfr5_not _ (fun u => by simp only [List.count_append]; omega) q hq).trans
      (ho04.2.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hC_p14 u; have := ho06.2.2.2.2.2.1.count_eq (a := u); have := ho05.2.2.2.2.2.1.count_eq (a := u)
        simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at *; omega) hq)))),
    hs4_k04.congr (fun q hq => (ho06.2.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hC_p14 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at *; omega) hq)).trans
      (hfr5_not _ (fun u => by simp only [List.count_append]; omega) q hq)),
    hs6_k05, hs6_k06, hs6_p15_0, hfr6_all⟩,
    ⟨ho01.2.2.2.1, hpl_p2, by rw [← hl_r2_1]; exact ho01.2.2.2.2.1, hk1_01⟩,
    ⟨hpl_p5, by rw [← hl_r4_133]; exact ho02.2.2.2.2.1, hk1_02⟩,
    ⟨hpl_p8, by rw [← hr1]; exact ho03.2.2.2.1, hk1_03⟩,
    ⟨hpl_p11, by rw [← hr1]; exact ho04.2.2.2.2.1, hk1_04⟩,
    ⟨hpl_p13, by rw [← show (r5.drop 4).length = 132 by simp [hr5]]; exact ho05.2.2.2.2.1, hk1_05⟩,
    ⟨hpl_p14, by rw [← hr1]; exact ho06.2.2.2.2.1, hk1_06⟩,
    ⟨hpl_p15, hl_r1_1, hl_r2_2, by simp [r4_2s, hr4]⟩,
    hC_p15⟩

/-- Forward Block 2 (Ops 07–11 + `q11s`) of `toom4InterpFwdR34`. -/
private theorem interpFwdR34_B2
    (y3_0 : Wire) (r0Hi r6Hi r3 r1_1 r4_2 r5 : List Wire) (p0 : Pool)
    (r3_1 r3_2 r3_3 : List Wire) (z4 : Wire)
    (p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 : Pool)
    (q07 q08 q09 q10 q11 : Program) (k07 k08 k09 k10 k11 : List BankEntry)
    (hnd : ([y3_0] ++ r6Hi ++ r0Hi ++ r3 ++ r1_1 ++ r4_2 ++ r5 ++ p0).Nodup)
    (hr0 : r0Hi.length = 125) (hr6 : r6Hi.length = 126)
    (hr3 : r3.length = 136) (hr1_1 : r1_1.length = 131) (hr4_2 : r4_2.length = 134) (hr5 : r5.length = 136)
    (hlb_p0 : 73 ≤ p0.length)
    (h07 : addKBC r1_1 (r3.drop 2) none none p0 = (q07, k07, p1))
    (ha08 : alloc1 p1 = (z4, p2))
    (h08 : addKBC (y3_0 :: z4 :: r6Hi) (r3.drop 6) none none p2 = (q08, k08, p3))
    (hrp4 : release1 z4 p3 = p4)
    (h09 : addKBC r0Hi (r3.drop 3) none none p4 = (q09, k09, p5))
    (he_r3_1 : rshiftRelease r3 2 p5 = (r3_1, p6))
    (h10 : subKBC r3_1 (r5.drop 2) none none p6 = (q10, k10, p7))
    (he_r3_2 : lshiftAlloc r3_1 1 p7 = (r3_2, p8))
    (h11 : addKBC r4_2 r3_2 none none p8 = (q11, k11, p9))
    (he_r3_3 : rshiftRelease r3_2 1 p9 = (r3_3, p10))
    (hrp11 : release1 ((r3_3.drop 133).headD 0) p10 = p11)
    (y0r y1 y2 y3 : Nat) (hy0r : y0r < 2 ^ 63) (hy1 : y1 < 2 ^ 64) (hy2 : y2 < 2 ^ 64) (hy3 : y3 < 2 ^ 64)
    (s0 : State) (m : List Bool)
    (hy3_0 : (s0.basis y3_0).toNat = y3 % 2)
    (hv0 : regValue r0Hi s0.basis = (y0r * y0r + y0r) / 2)
    (hv6 : regValue r6Hi s0.basis = (y3 * y3) / 4)
    (hv3 : NegR3Val y0r y1 y2 y3 r3 s0.basis)
    (hv1_1 : regValue r1_1 s0.basis = W4_Toom4_L2.ivL2_e1 y0r y1 y2 y3)
    (hv4_2 : regValue r4_2 s0.basis = iv_S2 y0r y1 y2 y3)
    (hv5 : regValue r5 s0.basis = W4_Toom4_L2.ivL2_r5s y0r y1 y2 y3)
    (hp0_0 : AllZero p0 s0.basis) :
    let b132 := (r3_3.drop 132).headD 0
    let b133 := (r3_3.drop 133).headD 0
    let r3_132 := r3_3.take 132
    (∃ out : State,
      run (q07 ++ q08 ++ q09 ++ q10 ++ q11 ++ [.CX b132 b133]) m s0 = out ∧
      out.phase = s0.phase ∧
      regValue r3_132 out.basis = ivR34_n3c4 y1 y2 y3 % 2 ^ 132 ∧
      out.basis b132 = decide (0 < iv_c4 y1 y2 y3) ∧
      regValue r5 out.basis = W4_Toom4_L2.ivL2_r10 y0r y1 y2 y3 ∧
      AddKbcKept (W4_Toom4_L2.ivL2_e1 y0r y1 y2 y3) (2 * ivR34_nr3 y0r y1 y2 y3) false k07 out.basis ∧
      AddKbcKept (iv_c6 y3) (ivR34_nb7 y0r y1 y2 y3 / 2 ^ 4) false k08 out.basis ∧
      AddKbcKept ((y0r * y0r + y0r) / 2) (ivR34_nb8 y0r y1 y2 y3 / 2) false k09 out.basis ∧
      SubKbcKept (ivR34_nb9 y0r y1 y2 y3) (W4_Toom4_L2.ivL2_r5s y0r y1 y2 y3 / 2 ^ 2) false k10 out.basis ∧
      AddKbcKept (iv_S2 y0r y1 y2 y3) ((2 * ivR34_nb9 y0r y1 y2 y3) % 2 ^ 135) false k11 out.basis ∧
      AllZero p11 out.basis ∧
      ∀ q, q ∉ r3 ++ r5 ++ p0 → out.basis q = s0.basis q) ∧
    (p1.length + k07.length = p0.length ∧ KbcLayout 0 134 p1.length k07 ∧ k07.length ≤ 1) ∧
    (p3.length + k08.length + 1 = p1.length ∧ KbcLayout 0 130 p3.length k08 ∧ k08.length ≤ 1) ∧
    (p5.length + k09.length = p3.length + 1 ∧ KbcLayout 0 133 p5.length k09 ∧ k09.length ≤ 1) ∧
    (p7.length + k10.length = p5.length + 2 ∧ KbcLayout 0 134 p7.length k10 ∧ k10.length ≤ 1) ∧
    (p9.length + k11.length + 1 = p7.length ∧ KbcLayout 0 135 p9.length k11 ∧ k11.length ≤ 1) ∧
    (p11.length = p9.length + 2 ∧ r3_132.length = 132) ∧
    (∀ w, r3_132.count w + [b132].count w + r5.count w +
      (keptWires k07).count w + (keptWires k08).count w + (keptWires k09).count w +
      (keptWires k10).count w + (keptWires k11).count w + p11.count w =
      r3.count w + r5.count w + p0.count w) := by
  intro b132 b133 r3_132
  have F := W4_Toom4_L2.interpL2_arith y0r y1 y2 y3 hy0r hy1 hy2 hy3
  have R34 := r34_arith_facts y0r y1 y2 y3 hy0r hy1 hy2 hy3
  obtain ⟨mx5, mcx, hrun⟩ := run_append2 _ _ m s0; rw [hrun]; clear hrun
  obtain ⟨mx4, m11, hrun⟩ := run_append2 _ _ mx5 s0; rw [hrun]; clear hrun
  obtain ⟨mx3, m10, hrun⟩ := run_append2 _ _ mx4 s0; rw [hrun]; clear hrun
  obtain ⟨mx2, m09, hrun⟩ := run_append2 _ _ mx3 s0; rw [hrun]; clear hrun
  obtain ⟨m07, m08, hrun⟩ := run_append2 _ _ mx2 s0; rw [hrun]; clear hrun
  -- Op 07: addKBC r1_1 (r3.drop 2)
  have hk1_07 : k07.length ≤ 1 := by
    have := addKBC_kept_le_one r1_1 (r3.drop 2) none none p0 (by simp [hr3]) (by omega) (by simp [hr3]; omega)
    rw [h07] at this; exact this
  have hnd07 : (r1_1 ++ r3.drop 2 ++ W4_Toom4_Sem.optL none ++ W4_Toom4_Sem.optL none ++ p0).Nodup :=
    nodup_of_count_le_local hnd fun w => by
      have := W4_Toom4_Square.count_drop_le r3 2 w; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at *; omega
  have ho07 := addKBC_spec r1_1 (r3.drop 2) none none p0 hnd07 (by simp [hr3]) (by simp [hr3]; omega)
    (le_kbcCap_of_le_two_mul (by simp [hr3]; omega)) s0 m07 hp0_0
  rw [h07] at ho07; dsimp only at ho07
  generalize hs1e : run q07 m07 s0 = s1 at *
  have hpl_p1 : p1.length + k07.length = p0.length := by
    have := perm_len_k_r34 ho07.2.2.2.2.2.1; omega
  have hC_p1 : ∀ w, (keptWires k07).count w + p1.count w = p0.count w := fun w => by
    have := ho07.2.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at *; omega
  have hs0_r3d2 : regValue (r3.drop 2) s0.basis = 2 * ivR34_nr3 y0r y1 y2 y3 := by
    have hd : r3.drop 2 = (r3.drop 2).headD 0 :: r3.drop 3 := by
      rcases r3 with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩ <;> simp at hr3 ⊢
    rw [hd, regValue_cons_eq, hv3.2.2.1, Bool.toNat_false, Nat.zero_add, hv3.2.2.2]; rfl
  have hs1_r3d2 : regValue (r3.drop 2) s1.basis = ivR34_nb7 y0r y1 y2 y3 := by
    rw [ho07.2.1, show (r3.drop 2).length = 134 by simp [hr3], hs0_r3d2, hv1_1, optBit_none, Bool.toNat_false, Nat.add_zero]
    exact R34.2.2.1
  have hs1_k07 : AddKbcKept (W4_Toom4_L2.ivL2_e1 y0r y1 y2 y3) (2 * ivR34_nr3 y0r y1 y2 y3) false k07 s1.basis := by
    simpa [hv1_1, hs0_r3d2, optBit_none] using ho07.2.2.2.1
  have hs1_p1_0 : AllZero p1 s1.basis :=
    allZero_frame_r34 ho07.2.2.2.2.2.2 (fun w hw hm =>
      W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hC_p1 u; have := W4_Toom4_Square.count_drop_le r3 2 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at *; omega) hw hm)
      (allZero_sub_r34 (fun w => by have := ho07.2.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at *; omega) hp0_0)
  have hfr1_not : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r6Hi ++ r0Hi ++ r1_1 ++ r4_2 ++ r5).count w) →
      ∀ q ∈ sub, s1.basis q = s0.basis q := fun sub hle q hq =>
    ho07.2.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hle u; have := hC_p1 u; have := W4_Toom4_Square.count_drop_le r3 2 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at *; omega) hq)
  -- Op 08: addKBC (y3_0 :: z4 :: r6Hi) (r3.drop 6)
  have ha8p := alloc1_perm p1 (by omega); rw [ha08] at ha8p; dsimp only at ha8p
  have hs1_z4 : s1.basis z4 = false := hs1_p1_0 z4 (ha8p.2.subset (by simp))
  have hs1_p2_0 : AllZero p2 s1.basis := fun w hw => hs1_p1_0 w (ha8p.2.subset (by simp [hw]))
  have hC_p2 : ∀ w, (keptWires k07).count w + [z4].count w + p2.count w = p0.count w := fun w => by
    have := hC_p1 w; have := ha8p.2.count_eq (a := w); simp only [List.count_append, List.count_cons, List.count_nil] at *; omega
  clear hC_p1
  have hk1_08 : k08.length ≤ 1 := by
    have := addKBC_kept_le_one (y3_0 :: z4 :: r6Hi) (r3.drop 6) none none p2 (by simp [hr3]) (by omega) (by simp [hr3]; omega)
    rw [h08] at this; exact this
  have hnd08 : (y3_0 :: z4 :: r6Hi ++ r3.drop 6 ++ W4_Toom4_Sem.optL none ++ W4_Toom4_Sem.optL none ++ p2).Nodup :=
    nodup_of_count_le_local hnd fun w => by
      have := hC_p2 w; have := W4_Toom4_Square.count_drop_le r3 6 w; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega
  have ho08 := addKBC_spec (y3_0 :: z4 :: r6Hi) (r3.drop 6) none none p2 hnd08 (by simp [hr3]) (by simp [hr3]; omega)
    (le_kbcCap_of_le_two_mul (by simp [hr3]; omega)) s1 m08 hs1_p2_0
  rw [h08] at ho08; dsimp only at ho08
  generalize hs2e : run q08 m08 s1 = s2 at *
  have hrel4 := release1_perm z4 p3; rw [hrp4] at hrel4
  have hpl_p3 : p3.length + k08.length + 1 = p1.length := by
    have := perm_len_k_r34 ho08.2.2.2.2.2.1; omega
  have hpl_p4 : p4.length = p3.length + 1 := by omega
  have hC_p4 : ∀ w, (keptWires k07).count w + (keptWires k08).count w + p4.count w = p0.count w := fun w => by
    have := hC_p2 w; have := ho08.2.2.2.2.2.1.count_eq (a := w); have := hrel4.2.count_eq (a := w)
    simp only [List.count_append, List.count_cons, List.count_nil] at *; omega
  clear hC_p2
  have hs1_c6 : regValue (y3_0 :: z4 :: r6Hi) s1.basis = iv_c6 y3 := by
    rw [regValue_cons_eq, regValue_cons_eq, hfr1_not [y3_0] (fun u => by simp only [List.count_append]; omega) y3_0 (by simp), hy3_0,
        hs1_z4, Bool.toNat_false, Nat.zero_add,
        regValue_congr r6Hi _ _ (hfr1_not r6Hi (fun u => by simp only [List.count_append]; omega)), hv6]
    exact c6_val_eq y3
  have hd24 : (r3.drop 2).drop 4 = r3.drop 6 := by rw [List.drop_drop]
  have hs1_r3d6 : regValue (r3.drop 6) s1.basis = ivR34_nb7 y0r y1 y2 y3 / 2 ^ 4 := by
    rw [← hd24, regValue_drop_eq, hs1_r3d2]
  have hs2_r3d2 : regValue (r3.drop 2) s2.basis = ivR34_nb8 y0r y1 y2 y3 := by
    rw [regValue_drop_take_split (r3.drop 2) 4 s2.basis,
        regValue_congr ((r3.drop 2).take 4) _ _ (fun q hq => ho08.2.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := hC_p4 u; have := count_take_drop_eq (r3.drop 2) 4 u; rw [hd24] at this
          have := W4_Toom4_Square.count_drop_le r3 2 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega) hq)),
        hd24, ho08.2.1, show (r3.drop 6).length = 130 by simp [hr3], hs1_r3d6, hs1_c6, optBit_none, Bool.toNat_false, Nat.add_zero]
    have hlo : regValue ((r3.drop 2).take 4) s1.basis = ivR34_nb7 y0r y1 y2 y3 % 2 ^ 4 := by
      have hsp := regValue_drop_take_split (r3.drop 2) 4 s1.basis
      have hlt : regValue ((r3.drop 2).take 4) s1.basis < 2 ^ 4 := by
        have := regValue_lt ((r3.drop 2).take 4) s1.basis
        rw [List.length_take, Nat.min_eq_left (by simp [hr3])] at this; exact this
      rw [hs1_r3d2] at hsp; omega
    rw [hlo]; exact R34.2.2.2.1
  have hs2_k08 : AddKbcKept (iv_c6 y3) (ivR34_nb7 y0r y1 y2 y3 / 2 ^ 4) false k08 s2.basis := by
    simpa [hs1_c6, hs1_r3d6, optBit_none] using ho08.2.2.2.1
  have hs2_p4_0 : AllZero p4 s2.basis :=
    allZero_release1_r34 hrp4
      ((ho08.2.2.2.2.2.2 z4 (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hC_p4 u; have := hrel4.2.count_eq (a := u); have := ho08.2.2.2.2.2.1.count_eq (a := u)
        have := W4_Toom4_Square.count_drop_le r3 6 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega) (by simp : z4 ∈ [z4]))).trans hs1_z4)
      (allZero_frame_r34 ho08.2.2.2.2.2.2 (fun w hw hm =>
        W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := hC_p4 u; have := hrel4.2.count_eq (a := u); have := W4_Toom4_Square.count_drop_le r3 6 u
          simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega) hw hm)
        (allZero_sub_r34 (fun w => by have := ho08.2.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at *; omega) hs1_p2_0))
  have hfr2_not : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r6Hi ++ r0Hi ++ r1_1 ++ r4_2 ++ r5 ++ keptWires k07).count w) →
      ∀ q ∈ sub, s2.basis q = s1.basis q := fun sub hle q hq =>
    ho08.2.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hle u; have := hC_p4 u; have := W4_Toom4_Square.count_drop_le r3 6 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega) hq)
  -- Op 09: addKBC r0Hi (r3.drop 3)
  have hk1_09 : k09.length ≤ 1 := by
    have := addKBC_kept_le_one r0Hi (r3.drop 3) none none p4 (by simp [hr3]) (by omega) (by simp [hr3]; omega)
    rw [h09] at this; exact this
  have hnd09 : (r0Hi ++ r3.drop 3 ++ W4_Toom4_Sem.optL none ++ W4_Toom4_Sem.optL none ++ p4).Nodup :=
    nodup_of_count_le_local hnd fun w => by
      have := hC_p4 w; have := W4_Toom4_Square.count_drop_le r3 3 w; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at *; omega
  have ho09 := addKBC_spec r0Hi (r3.drop 3) none none p4 hnd09 (by simp; omega) (by simp; omega)
    (le_kbcCap_of_le_two_mul (by simp; omega)) s2 m09 hs2_p4_0
  rw [h09] at ho09; dsimp only at ho09
  generalize hs3e : run q09 m09 s2 = s3 at *
  have hpl_p5 : p5.length + k09.length = p3.length + 1 := by
    have := perm_len_k_r34 ho09.2.2.2.2.2.1; omega
  have hC_p5 : ∀ w, (keptWires k07).count w + (keptWires k08).count w + (keptWires k09).count w + p5.count w = p0.count w := fun w => by
    have := hC_p4 w; have := ho09.2.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at *; omega
  clear hC_p4
  have hd21 : (r3.drop 2).drop 1 = r3.drop 3 := by rw [List.drop_drop]
  have hs2_r3d3 : regValue (r3.drop 3) s2.basis = ivR34_nb8 y0r y1 y2 y3 / 2 := by
    rw [← hd21, regValue_drop_eq, hs2_r3d2]; rfl
  have hs2_r0 : regValue r0Hi s2.basis = (y0r * y0r + y0r) / 2 :=
    (regValue_congr r0Hi _ _ (fun q hq => (hfr2_not r0Hi (fun u => by simp only [List.count_append]; omega) q hq).trans (hfr1_not r0Hi (fun u => by simp only [List.count_append]; omega) q hq))).trans hv0
  have hs3_r3d2 : regValue (r3.drop 2) s3.basis = ivR34_nb9 y0r y1 y2 y3 := by
    rw [regValue_drop_take_split (r3.drop 2) 1 s3.basis,
        regValue_congr ((r3.drop 2).take 1) _ _ (fun q hq => ho09.2.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := hC_p5 u; have := count_take_drop_eq (r3.drop 2) 1 u; rw [hd21] at this
          have := W4_Toom4_Square.count_drop_le r3 2 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at *; omega) hq)),
        hd21, ho09.2.1, show (r3.drop 3).length = 133 by simp [hr3], hs2_r3d3, hs2_r0, optBit_none, Bool.toNat_false, Nat.add_zero]
    have hlo : regValue ((r3.drop 2).take 1) s2.basis = ivR34_nb8 y0r y1 y2 y3 % 2 := by
      have hsp := regValue_drop_take_split (r3.drop 2) 1 s2.basis
      have hlt : regValue ((r3.drop 2).take 1) s2.basis < 2 ^ 1 := by
        have := regValue_lt ((r3.drop 2).take 1) s2.basis
        rw [List.length_take, Nat.min_eq_left (by simp [hr3])] at this; exact this
      rw [hs2_r3d2] at hsp; omega
    rw [hlo, Nat.pow_one]; exact R34.2.2.2.2.1.1
  have hs3_k09 : AddKbcKept ((y0r * y0r + y0r) / 2) (ivR34_nb8 y0r y1 y2 y3 / 2) false k09 s3.basis := by
    simpa [hs2_r0, hs2_r3d3, optBit_none] using ho09.2.2.2.1
  have hs3_p5_0 : AllZero p5 s3.basis :=
    allZero_frame_r34 ho09.2.2.2.2.2.2 (fun w hw hm =>
      W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hC_p5 u; have := W4_Toom4_Square.count_drop_le r3 3 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at *; omega) hw hm)
      (allZero_sub_r34 (fun w => by have := ho09.2.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at *; omega) hs2_p4_0)
  have hfr3_not : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r6Hi ++ r0Hi ++ r1_1 ++ r4_2 ++ r5 ++ keptWires k07 ++ keptWires k08).count w) →
      ∀ q ∈ sub, s3.basis q = s2.basis q := fun sub hle q hq =>
    ho09.2.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hle u; have := hC_p5 u; have := W4_Toom4_Square.count_drop_le r3 3 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at *; omega) hq)
  -- rshiftRelease r3 2 p5 -> (r3_1, p6)
  have hs3_r3_low : ∀ j, j < 2 → s3.basis ((r3.drop j).headD 0) = false := fun j hj => by
    have hnd3 : r3.Nodup := nodup_of_count_le_local hnd fun u => by simp only [List.count_append]; omega
    have hm := headD_drop_mem r3 j (by omega)
    have hdj : (r3.drop j).headD 0 ∉ r3.drop 2 ∧ (r3.drop j).headD 0 ∉ r3.drop 3 ∧ (r3.drop j).headD 0 ∉ r3.drop 6 :=
      ⟨headD_drop_not_mem_drop r3 j 2 hnd3 (by omega), headD_drop_not_mem_drop r3 j 3 hnd3 (by omega), headD_drop_not_mem_drop r3 j 6 hnd3 (by omega)⟩
    have h32 : s3.basis ((r3.drop j).headD 0) = s2.basis ((r3.drop j).headD 0) :=
      ho09.2.2.2.2.2.2 _ (by simp only [W4_Toom4_Sem.optL, List.append_nil, List.mem_append, not_or]; exact ⟨hdj.2.1,
        W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hC_p5 u; simp only [List.count_append]; omega) hm⟩)
    have h21 : s2.basis ((r3.drop j).headD 0) = s1.basis ((r3.drop j).headD 0) :=
      ho08.2.2.2.2.2.2 _ (by simp only [W4_Toom4_Sem.optL, List.append_nil, List.mem_append, not_or]; exact ⟨hdj.2.2,
        W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := hC_p5 u; have := ho09.2.2.2.2.2.1.count_eq (a := u); simp only [List.count_append] at *; omega) hm⟩)
    have h10 : s1.basis ((r3.drop j).headD 0) = s0.basis ((r3.drop j).headD 0) :=
      ho07.2.2.2.2.2.2 _ (by simp only [W4_Toom4_Sem.optL, List.append_nil, List.mem_append, not_or]; exact ⟨hdj.1,
        W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := hC_p5 u; have := ho09.2.2.2.2.2.1.count_eq (a := u); have := ho08.2.2.2.2.2.1.count_eq (a := u)
          have := hrel4.2.count_eq (a := u); have := ha8p.2.count_eq (a := u)
          simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) hm⟩)
    rw [h32, h21, h10]
    interval_cases j
    · exact hv3.1
    · exact hv3.2.1
  have hs3_r3_full : regValue r3 s3.basis = 2 ^ 2 * ivR34_nb9 y0r y1 y2 y3 := by
    rw [regValue_drop_take_split r3 2 s3.basis, hs3_r3d2]
    have htk : regValue (r3.take 2) s3.basis = 0 := by
      rcases r3 with _ | ⟨a, _ | ⟨b, t⟩⟩ <;> simp at hr3 ⊢
      have h0 := hs3_r3_low 0 (by decide); have h1 := hs3_r3_low 1 (by decide)
      simp at h0 h1; exact ⟨h0, h1⟩
    rw [htk, Nat.zero_add]
  have hrs1 := rshiftRelease_perm r3 2 p5 (by omega); rw [he_r3_1] at hrs1; dsimp only at hrs1
  have hl_r3_1 : r3_1.length = 134 := by omega
  have hpl_p6 : p6.length = p5.length + 2 := by omega
  obtain ⟨hvr_r3_1, hs3_p6_0⟩ := rshiftRelease_val_allZero he_r3_1
    (by rw [hs3_r3_full]; exact (W4_Toom4_L2.l2_rsh 2 _).1) hs3_p5_0
  have hs3_r3_1 : regValue r3_1 s3.basis = ivR34_nb9 y0r y1 y2 y3 := by
    rw [hvr_r3_1, hs3_r3_full]; exact (W4_Toom4_L2.l2_rsh 2 _).2
  have hC_p6 : ∀ w, r3_1.count w + (keptWires k07).count w + (keptWires k08).count w +
      (keptWires k09).count w + p6.count w = r3.count w + p0.count w := fun w => by
    have := hC_p5 w; have := hrs1.2.2.count_eq (a := w); simp only [List.count_append] at *; omega
  clear hC_p5
  -- Op 10: subKBC r3_1 (r5.drop 2)
  have hk1_10 : k10.length ≤ 1 := by
    have := subKBC_kept_le_one r3_1 (r5.drop 2) none none p6 (by simp [hr5]) (by omega) (by simp [hr5]; omega)
    rw [h10] at this; exact this
  have hnd10 : (r3_1 ++ r5.drop 2 ++ W4_Toom4_Sem.optL none ++ W4_Toom4_Sem.optL none ++ p6).Nodup :=
    nodup_of_count_le_local hnd fun w => by
      have := hC_p6 w; have := W4_Toom4_Square.count_drop_le r5 2 w; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at *; omega
  have ho10 := subKBC_spec r3_1 (r5.drop 2) none none p6 hnd10 (by simp; omega) (by simp; omega)
    (le_kbcCap_of_le_two_mul (by simp; omega)) s3 m10 hs3_p6_0
  rw [h10] at ho10; dsimp only at ho10
  generalize hs4e : run q10 m10 s3 = s4 at *
  have hpl_p7 : p7.length + k10.length = p5.length + 2 := by
    have := perm_len_k_r34 ho10.2.2.2.2.2.1; omega
  have hC_p7 : ∀ w, r3_1.count w + (keptWires k07).count w + (keptWires k08).count w +
      (keptWires k09).count w + (keptWires k10).count w + p7.count w = r3.count w + p0.count w := fun w => by
    have := hC_p6 w; have := ho10.2.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at *; omega
  clear hC_p6
  have hs3_r5_v : regValue r5 s3.basis = W4_Toom4_L2.ivL2_r5s y0r y1 y2 y3 :=
    (regValue_congr r5 _ _ (fun q hq =>
      (hfr3_not r5 (fun u => by simp only [List.count_append]; omega) q hq).trans
      ((hfr2_not r5 (fun u => by simp only [List.count_append]; omega) q hq).trans
       (hfr1_not r5 (fun u => by simp only [List.count_append]; omega) q hq)))).trans hv5
  have hs4_r5 : regValue r5 s4.basis = W4_Toom4_L2.ivL2_r10 y0r y1 y2 y3 := by
    rw [regValue_drop_take_split r5 2 s4.basis,
        regValue_congr (r5.take 2) _ _ (fun q hq => ho10.2.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := hC_p7 u; have := count_take_drop_eq r5 2 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at *; omega) hq)),
        ho10.2.1, show (r5.drop 2).length = 134 by simp [hr5], regValue_drop_eq, hs3_r5_v, hs3_r3_1,
        optBit_none, Bool.toNat_false, Nat.add_zero]
    have hlo : regValue (r5.take 2) s3.basis = W4_Toom4_L2.ivL2_r5s y0r y1 y2 y3 % 2 ^ 2 := by
      have hsp := regValue_drop_take_split r5 2 s3.basis
      have hlt : regValue (r5.take 2) s3.basis < 2 ^ 2 := by
        have := regValue_lt (r5.take 2) s3.basis
        rw [List.length_take, Nat.min_eq_left (by omega)] at this; exact this
      rw [hs3_r5_v] at hsp; omega
    rw [hlo]; exact R34.2.2.2.2.2.1
  have hs4_k10 : SubKbcKept (ivR34_nb9 y0r y1 y2 y3) (W4_Toom4_L2.ivL2_r5s y0r y1 y2 y3 / 2 ^ 2) false k10 s4.basis := by
    simpa [hs3_r3_1, regValue_drop_eq, hs3_r5_v, optBit_none] using ho10.2.2.2.1
  have hs4_p7_0 : AllZero p7 s4.basis :=
    allZero_frame_r34 ho10.2.2.2.2.2.2 (fun w hw hm =>
      W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hC_p7 u; have := W4_Toom4_Square.count_drop_le r5 2 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at *; omega) hw hm)
      (allZero_sub_r34 (fun w => by have := ho10.2.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at *; omega) hs3_p6_0)
  have hfr4_not : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r6Hi ++ r0Hi ++ r1_1 ++ r3_1 ++ r4_2 ++ keptWires k07 ++ keptWires k08 ++ keptWires k09).count w) →
      ∀ q ∈ sub, s4.basis q = s3.basis q := fun sub hle q hq =>
    ho10.2.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hle u; have := hC_p7 u; have := W4_Toom4_Square.count_drop_le r5 2 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at *; omega) hq)
  -- lshiftAlloc r3_1 1 p7 -> (r3_2, p8)
  have hlsh := lshiftAlloc_perm r3_1 1 p7 (by omega); rw [he_r3_2] at hlsh; dsimp only at hlsh
  have hl_r3_2 : r3_2.length = 135 := by omega
  have hpl_p8 : p8.length = p7.length - 1 := by omega
  obtain ⟨hvl_r3_2, hs4_p8_0⟩ := lshiftAlloc_val_allZero he_r3_2 (by omega) hs4_p7_0
  have hs4_r3_2 : regValue r3_2 s4.basis = (2 * ivR34_nb9 y0r y1 y2 y3) % 2 ^ 135 := by
    rw [hvl_r3_2, regValue_congr r3_1 _ _ (hfr4_not r3_1 (fun u => by simp only [List.count_append]; omega)), hs3_r3_1]
    have hlt := R34.2.2.2.2.1.2
    rw [Nat.pow_one, Nat.mod_eq_of_lt (by omega)]
  have hC_p8 : ∀ w, r3_2.count w + (keptWires k07).count w + (keptWires k08).count w +
      (keptWires k09).count w + (keptWires k10).count w + p8.count w = r3.count w + p0.count w := fun w => by
    have := hC_p7 w; have := hlsh.2.2.count_eq (a := w); simp only [List.count_append] at *; omega
  clear hC_p7
  -- Op 11: addKBC r4_2 r3_2
  have hk1_11 : k11.length ≤ 1 := by
    have := addKBC_kept_le_one r4_2 r3_2 none none p8 (by omega) (by omega) (by omega)
    rw [h11] at this; exact this
  have hnd11 : (r4_2 ++ r3_2 ++ W4_Toom4_Sem.optL none ++ W4_Toom4_Sem.optL none ++ p8).Nodup :=
    nodup_of_count_le_local hnd fun w => by
      have := hC_p8 w; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at *; omega
  have ho11 := addKBC_spec r4_2 r3_2 none none p8 hnd11 (by omega) (by omega)
    (le_kbcCap_of_le_two_mul (by omega)) s4 m11 hs4_p8_0
  rw [h11] at ho11; dsimp only at ho11
  generalize hs5e : run q11 m11 s4 = s5 at *
  have hpl_p9 : p9.length + k11.length + 1 = p7.length := by
    have := perm_len_k_r34 ho11.2.2.2.2.2.1; omega
  have hC_p9 : ∀ w, r3_2.count w + (keptWires k07).count w + (keptWires k08).count w +
      (keptWires k09).count w + (keptWires k10).count w + (keptWires k11).count w + p9.count w =
      r3.count w + p0.count w := fun w => by
    have := hC_p8 w; have := ho11.2.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at *; omega
  clear hC_p8
  have hs4_r4_2 : regValue r4_2 s4.basis = iv_S2 y0r y1 y2 y3 :=
    (regValue_congr r4_2 _ _ (fun q hq =>
      (hfr4_not r4_2 (fun u => by simp only [List.count_append]; omega) q hq).trans
      ((hfr3_not r4_2 (fun u => by simp only [List.count_append]; omega) q hq).trans
      ((hfr2_not r4_2 (fun u => by simp only [List.count_append]; omega) q hq).trans
       (hfr1_not r4_2 (fun u => by simp only [List.count_append]; omega) q hq))))).trans hv4_2
  have hs5_r3_2 : regValue r3_2 s5.basis = 2 * ivR34_n3c4 y1 y2 y3 % 2 ^ 135 := by
    rw [ho11.2.1, hl_r3_2, hs4_r3_2, hs4_r4_2, optBit_none, Bool.toNat_false, Nat.add_zero]
    rw [Nat.add_comm]; exact R34.2.2.2.2.2.2.1.1
  have hs5_k11 : AddKbcKept (iv_S2 y0r y1 y2 y3) ((2 * ivR34_nb9 y0r y1 y2 y3) % 2 ^ 135) false k11 s5.basis := by
    simpa [hs4_r4_2, hs4_r3_2, optBit_none] using ho11.2.2.2.1
  have hs5_p9_0 : AllZero p9 s5.basis :=
    allZero_frame_r34 ho11.2.2.2.2.2.2 (fun w hw hm =>
      W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hC_p9 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at *; omega) hw hm)
      (allZero_sub_r34 (fun w => by have := ho11.2.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at *; omega) hs4_p8_0)
  -- rshiftRelease r3_2 1 p9 -> (r3_3, p10)
  have hrs2 := rshiftRelease_perm r3_2 1 p9 (by omega); rw [he_r3_3] at hrs2; dsimp only at hrs2
  have hl_r3_3 : r3_3.length = 134 := by omega
  have hpl_p10 : p10.length = p9.length + 1 := by omega
  have h_n3c4_lt : ivR34_n3c4 y1 y2 y3 < 2 ^ 134 := by unfold ivR34_n3c4; omega
  have hs5_r3_2_ev : regValue r3_2 s5.basis = 2 * ivR34_n3c4 y1 y2 y3 := by
    rw [hs5_r3_2, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨hvr_r3_3, hs5_p10_0⟩ := rshiftRelease_val_allZero he_r3_3
    (by rw [hs5_r3_2_ev]; exact (W4_Toom4_L2.l2_rsh 1 _).1) hs5_p9_0
  have hs5_r3_3 : regValue r3_3 s5.basis = ivR34_n3c4 y1 y2 y3 := by
    rw [hvr_r3_3, hs5_r3_2_ev]; exact (W4_Toom4_L2.l2_rsh 1 _).2
  have hC_p10 : ∀ w, r3_3.count w + (keptWires k07).count w + (keptWires k08).count w +
      (keptWires k09).count w + (keptWires k10).count w + (keptWires k11).count w + p10.count w =
      r3.count w + p0.count w := fun w => by
    have := hC_p9 w; have := hrs2.2.2.count_eq (a := w); simp only [List.count_append] at *; omega
  clear hC_p9
  -- CX b132 b133 and release1 b133
  have ht2 := top2_bits_eq r3_3 132 (by omega) s5.basis
  rw [hs5_r3_3] at ht2
  have hc4_lt : iv_c4 y1 y2 y3 < 2 ^ 130 := F.l12
  have hb132_val : s5.basis b132 = decide (0 < iv_c4 y1 y2 y3) := by
    have h1 : (s5.basis b132).toNat = ivR34_n3c4 y1 y2 y3 / 2 ^ 132 % 2 := ht2.1
    unfold ivR34_n3c4 at h1
    generalize hc : iv_c4 y1 y2 y3 = c at hc4_lt h1 ⊢
    by_cases h0 : c = 0
    · rw [h0] at h1 ⊢; cases hb : s5.basis b132 <;> simp [hb] at h1 ⊢
    · have hpos : 0 < c := by omega
      have hmod : (2 ^ 134 - 3 * c) % 2 ^ 134 = 2 ^ 134 - 3 * c := Nat.mod_eq_of_lt (by omega)
      have hdiv : (2 ^ 134 - 3 * c) / 2 ^ 132 = 3 := by omega
      rw [decide_eq_true hpos]; rw [hmod, hdiv] at h1
      cases hb : s5.basis b132 <;> simp [hb] at h1 ⊢
  have hb133_val : s5.basis b133 = decide (0 < iv_c4 y1 y2 y3) := by
    have h2 : (s5.basis b133).toNat = ivR34_n3c4 y1 y2 y3 / 2 ^ 133 := ht2.2
    unfold ivR34_n3c4 at h2
    generalize hc : iv_c4 y1 y2 y3 = c at hc4_lt h2 ⊢
    by_cases h0 : c = 0
    · rw [h0] at h2 ⊢; cases hb : s5.basis b133 <;> simp [hb] at h2 ⊢
    · have hpos : 0 < c := by omega
      have hmod : (2 ^ 134 - 3 * c) % 2 ^ 134 = 2 ^ 134 - 3 * c := Nat.mod_eq_of_lt (by omega)
      rw [decide_eq_true hpos]; rw [hmod] at h2
      cases hb : s5.basis b133 <;> simp [hb] at h2 ⊢; omega
  have hcx := r34_run_CX b132 b133 s5 mcx
  generalize hs6e : run [.CX b132 b133] mcx s5 = s6 at *
  have hs6_b133 : s6.basis b133 = false := by rw [hcx.2.1, hb132_val, hb133_val]; simp
  have hct2 : ∀ w, r3_132.count w + [b132].count w + [b133].count w = r3_3.count w :=
    count_top2_eq r3_3 132 (by omega)
  have hrel11 := release1_perm b133 p10; rw [hrp11] at hrel11
  have hpl_p11 : p11.length = p9.length + 2 := by omega
  have hC_p11 : ∀ w, r3_132.count w + [b132].count w + r5.count w +
      (keptWires k07).count w + (keptWires k08).count w + (keptWires k09).count w +
      (keptWires k10).count w + (keptWires k11).count w + p11.count w =
      r3.count w + r5.count w + p0.count w := fun w => by
    have := hC_p10 w; have := hct2 w; have := hrel11.2.count_eq (a := w)
    simp only [List.count_cons, List.count_nil] at *; omega
  have hb133_not : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r6Hi ++ r0Hi ++ r1_1 ++ r4_2 ++ r5 ++ r3_132 ++ [b132] ++ keptWires k07 ++ keptWires k08 ++ keptWires k09 ++ keptWires k10 ++ keptWires k11 ++ p10).count w) →
      ∀ q ∈ sub, q ≠ b133 := fun sub hle q hq he => by
    rw [he] at hq
    exact W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hle u; have := hC_p10 u; have := hct2 u; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) hq (by simp : b133 ∈ [b133])
  have hs6_p11_0 : AllZero p11 s6.basis :=
    allZero_release1_r34 hrp11 hs6_b133 (fun w hw => (hcx.2.2 w (fun he => by
      rw [he] at hw; exact W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hC_p10 u; have := hct2 u; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) hw (by simp : b133 ∈ [b133]))).trans (hs5_p10_0 w hw))
  have hs6_r3_132 : regValue r3_132 s6.basis = ivR34_n3c4 y1 y2 y3 % 2 ^ 132 := by
    rw [regValue_congr r3_132 _ _ (fun q hq => hcx.2.2 q (hb133_not r3_132 (fun u => by simp only [List.count_append]; omega) q hq))]
    have hsp := regValue_drop_take_split r3_3 132 s5.basis
    change regValue r3_3 s5.basis = regValue r3_132 s5.basis + 2 ^ 132 * regValue (r3_3.drop 132) s5.basis at hsp
    have hlt : regValue r3_132 s5.basis < 2 ^ 132 := by
      have := regValue_lt r3_132 s5.basis; rw [List.length_take, Nat.min_eq_left (by omega)] at this; exact this
    rw [regValue_drop_eq, hs5_r3_3] at hsp; omega
  have hfr11_not : ∀ sub : List Wire, (∀ w, sub.count w ≤ (r5 ++ keptWires k07 ++ keptWires k08 ++ keptWires k09 ++ keptWires k10).count w) →
      ∀ q ∈ sub, s5.basis q = s4.basis q := fun sub hle q hq =>
    ho11.2.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hle u; have := hC_p10 u; have := hrs2.2.2.count_eq (a := u); have := ho11.2.2.2.2.2.1.count_eq (a := u)
      simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega) hq)
  have hfr_all : ∀ q, q ∉ r3 ++ r5 ++ p0 → s6.basis q = s0.basis q := fun q hq => by
    have hq' : ∀ sub : List Wire, (∀ w, sub.count w ≤ (r3 ++ r5 ++ p0).count w) → q ∉ sub :=
      fun sub hle hm => hq (List.count_pos_iff.mp (by have := List.count_pos_iff.mpr hm; have := hle q; omega))
    rw [hcx.2.2 q (fun he => hq' [b133] (fun u => by
            have := hC_p10 u; have := hct2 u; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) (by simp [he])),
        ho11.2.2.2.2.2.2 q (hq' _ (fun u => by
          have := hC_p10 u; have := hrs2.2.2.count_eq (a := u); simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at *; omega)),
        ho10.2.2.2.2.2.2 q (hq' _ (fun u => by
          have := hC_p10 u; have := hrs2.2.2.count_eq (a := u); have := ho11.2.2.2.2.2.1.count_eq (a := u)
          have := hlsh.2.2.count_eq (a := u); have := W4_Toom4_Square.count_drop_le r5 2 u
          simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at *; omega)),
        ho09.2.2.2.2.2.2 q (hq' _ (fun u => by
          have := hC_p10 u; have := hrs2.2.2.count_eq (a := u); have := ho11.2.2.2.2.2.1.count_eq (a := u)
          have := hlsh.2.2.count_eq (a := u); have := ho10.2.2.2.2.2.1.count_eq (a := u)
          have := hrs1.2.2.count_eq (a := u); have := W4_Toom4_Square.count_drop_le r3 3 u
          simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at *; omega)),
        ho08.2.2.2.2.2.2 q (hq' _ (fun u => by
          have := hC_p10 u; have := hrs2.2.2.count_eq (a := u); have := ho11.2.2.2.2.2.1.count_eq (a := u)
          have := hlsh.2.2.count_eq (a := u); have := ho10.2.2.2.2.2.1.count_eq (a := u)
          have := hrs1.2.2.count_eq (a := u); have := ho09.2.2.2.2.2.1.count_eq (a := u)
          have := hrel4.2.count_eq (a := u); have := W4_Toom4_Square.count_drop_le r3 6 u
          simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega)),
        ho07.2.2.2.2.2.2 q (hq' _ (fun u => by
          have := hC_p10 u; have := hrs2.2.2.count_eq (a := u); have := ho11.2.2.2.2.2.1.count_eq (a := u)
          have := hlsh.2.2.count_eq (a := u); have := ho10.2.2.2.2.2.1.count_eq (a := u)
          have := hrs1.2.2.count_eq (a := u); have := ho09.2.2.2.2.2.1.count_eq (a := u)
          have := hrel4.2.count_eq (a := u); have := ho08.2.2.2.2.2.1.count_eq (a := u)
          have := ha8p.2.count_eq (a := u); have := W4_Toom4_Square.count_drop_le r3 2 u
          simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega))]
  have hk_keep : ∀ (ks : List BankEntry), (∀ w, (keptWires ks).count w ≤ (keptWires k07 ++ keptWires k08 ++ keptWires k09 ++ keptWires k10 ++ keptWires k11).count w) →
      ∀ q ∈ keptWires ks, q ≠ b133 := fun ks hle q hq he =>
    hb133_not (keptWires ks) (fun u => by have := hle u; simp only [List.count_append] at *; omega) q hq he
  refine ⟨⟨s6, rfl, by rw [hcx.1, ho11.1, ho10.1, ho09.1, ho08.1, ho07.1],
    hs6_r3_132,
    by rw [hcx.2.2 b132 (hb133_not [b132] (fun u => by simp only [List.count_append]; omega) b132 (by simp)), hb132_val],
    (regValue_congr r5 _ _ (fun q hq =>
      (hcx.2.2 q (hb133_not r5 (fun u => by simp only [List.count_append]; omega) q hq)).trans
      (hfr11_not r5 (fun u => by simp only [List.count_append]; omega) q hq))).trans hs4_r5,
    hs1_k07.congr (fun q hq =>
      (hcx.2.2 q (hk_keep k07 (fun u => by simp only [List.count_append]; omega) q hq)).trans
      ((hfr11_not _ (fun u => by simp only [List.count_append]; omega) q hq).trans
      ((hfr4_not _ (fun u => by simp only [List.count_append]; omega) q hq).trans
      ((hfr3_not _ (fun u => by simp only [List.count_append]; omega) q hq).trans
       (hfr2_not _ (fun u => by simp only [List.count_append]; omega) q hq))))),
    hs2_k08.congr (fun q hq =>
      (hcx.2.2 q (hk_keep k08 (fun u => by simp only [List.count_append]; omega) q hq)).trans
      ((hfr11_not _ (fun u => by simp only [List.count_append]; omega) q hq).trans
      ((hfr4_not _ (fun u => by simp only [List.count_append]; omega) q hq).trans
       (hfr3_not _ (fun u => by simp only [List.count_append]; omega) q hq)))),
    hs3_k09.congr (fun q hq =>
      (hcx.2.2 q (hk_keep k09 (fun u => by simp only [List.count_append]; omega) q hq)).trans
      ((hfr11_not _ (fun u => by simp only [List.count_append]; omega) q hq).trans
       (hfr4_not _ (fun u => by simp only [List.count_append]; omega) q hq))),
    hs4_k10.congr (fun q hq =>
      (hcx.2.2 q (hk_keep k10 (fun u => by simp only [List.count_append]; omega) q hq)).trans
       (hfr11_not _ (fun u => by simp only [List.count_append]; omega) q hq)),
    hs5_k11.congr (fun q hq => hcx.2.2 q (hk_keep k11 (fun u => by simp only [List.count_append]; omega) q hq)),
    hs6_p11_0, hfr_all⟩,
    ⟨hpl_p1, by rw [← show (r3.drop 2).length = 134 by simp [hr3]]; exact ho07.2.2.2.2.1, hk1_07⟩,
    ⟨hpl_p3, by rw [← show (r3.drop 6).length = 130 by simp [hr3]]; exact ho08.2.2.2.2.1, hk1_08⟩,
    ⟨hpl_p5, by rw [← show (r3.drop 3).length = 133 by simp [hr3]]; exact ho09.2.2.2.2.1, hk1_09⟩,
    ⟨hpl_p7, by rw [← show (r5.drop 2).length = 134 by simp [hr5]]; exact ho10.2.2.2.2.1, hk1_10⟩,
    ⟨hpl_p9, by rw [← hl_r3_2]; exact ho11.2.2.2.2.1, hk1_11⟩,
    ⟨hpl_p11, by simp [r3_132, hl_r3_3]⟩,
    hC_p11⟩

/-- Forward Block 3 (Ops 12 + `q12s` + 13–16) of `toom4InterpFwdR34`. -/
private theorem interpFwdR34_B3
    (y3_0 : Wire) (r0Hi r6Hi r3_132 : List Wire) (b132 : Wire) (r1_1 r5 : List Wire) (p0 : Pool)
    (r1_2 r5_1 r5_2 r5_3 : List Wire) (z7 w1c z8 z9 : Wire)
    (p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 : Pool)
    (q12a q13 q14 q15b q16 : Program) (k12 k13 k14 k15 k16 : List BankEntry)
    (hnd : ([y3_0] ++ r6Hi ++ r0Hi ++ r3_132 ++ [b132] ++ r1_1 ++ r5 ++ p0).Nodup)
    (hr0 : r0Hi.length = 125) (hr6 : r6Hi.length = 126)
    (hr3_132 : r3_132.length = 132) (hr1_1 : r1_1.length = 131) (hr5 : r5.length = 136)
    (hlb_p0 : 71 ≤ p0.length)
    (h12 : exactDiv3KBC r3_132 p0 = (q12a, k12, p1))
    (hrp2 : release [b132, (r3_132.drop 131).headD 0] p1 = p2)
    (h13 : addKBC (r3_132.take 131) r1_1 none none p2 = (q13, k13, p3))
    (he_r1_2 : shrinkTop r1_1 1 p3 = (r1_2, p4))
    (ha14 : alloc1 p4 = (z7, p5))
    (h14 : subKBC (y3_0 :: z7 :: r6Hi) r5 none none p5 = (q14, k14, p6))
    (hrp7 : release1 z7 p6 = p7)
    (ha15 : alloc3 p7 = (w1c, z8, z9, p8))
    (h15 : subKBC (w1c :: z8 :: z9 :: r0Hi) (r5.drop 6) none none p8 = (q15b, k15, p9))
    (hrp10 : release [w1c, z8, z9] p9 = p10)
    (he_r5_1 : rshiftRelease r5 2 p10 = (r5_1, p11))
    (he_r5_2 : shrinkTop r5_1 1 p11 = (r5_2, p12))
    (h16 : exactDiv9KBC r5_2 p12 = (q16, k16, p13))
    (he_r5_3 : shrinkTop r5_2 4 p13 = (r5_3, p14))
    (y0r y1 y2 y3 : Nat) (hy0r : y0r < 2 ^ 63) (hy1 : y1 < 2 ^ 64) (hy2 : y2 < 2 ^ 64) (hy3 : y3 < 2 ^ 64)
    (s0 : State) (m : List Bool)
    (hy3_0 : (s0.basis y3_0).toNat = y3 % 2)
    (hv0 : regValue r0Hi s0.basis = (y0r * y0r + y0r) / 2)
    (hv6 : regValue r6Hi s0.basis = (y3 * y3) / 4)
    (hv3_132 : regValue r3_132 s0.basis = ivR34_n3c4 y1 y2 y3 % 2 ^ 132)
    (hb132 : s0.basis b132 = decide (0 < iv_c4 y1 y2 y3))
    (hv1_1 : regValue r1_1 s0.basis = W4_Toom4_L2.ivL2_e1 y0r y1 y2 y3)
    (hv5 : regValue r5 s0.basis = W4_Toom4_L2.ivL2_r10 y0r y1 y2 y3)
    (hp0_0 : AllZero p0 s0.basis) :
    let b130 := (r3_132.drop 130).headD 0
    let b131 := (r3_132.drop 131).headD 0
    let r3_131 := r3_132.take 131
    (∃ out : State,
      run (q12a ++ [.CX b131 b132, .CX b130 b131] ++ q13 ++ q14 ++ ([.X w1c] ++ q15b ++ [.X w1c]) ++ q16) m s0 = out ∧
      out.phase = s0.phase ∧
      regValue r3_131 out.basis = ivR34_nc4_131 y1 y2 y3 ∧
      out.basis ((r3_131.drop 130).headD 0) = decide (0 < iv_c4 y1 y2 y3) ∧
      regValue r1_2 out.basis = iv_c2 y0r y1 y2 ∧
      regValue r5_3 out.basis = W4_Toom4_L2.ivL2_s y0r y1 y2 y3 / 2 ∧
      Div2kp1Kept 1 (ivR34_nc4_132 y1 y2 y3) k12 out.basis ∧
      AddKbcKept (ivR34_nc4_131 y1 y2 y3) (W4_Toom4_L2.ivL2_e1 y0r y1 y2 y3) false k13 out.basis ∧
      SubKbcKept (iv_c6 y3) (W4_Toom4_L2.ivL2_r10 y0r y1 y2 y3) false k14 out.basis ∧
      SubKbcKept (iv_c0 y0r) (W4_Toom4_L2.ivL2_r14 y0r y1 y2 y3 / 2 ^ 6) false k15 out.basis ∧
      Div2kp1Kept 3 (W4_Toom4_L2.ivL2_s y0r y1 y2 y3 / 2) k16 out.basis ∧
      AllZero p14 out.basis ∧
      ∀ q, q ∉ r3_132 ++ [b132] ++ r1_1 ++ r5 ++ p0 → out.basis q = s0.basis q) ∧
    (p1.length + k12.length = p0.length ∧ KbcLayout 1 132 p1.length k12 ∧ k12.length ≤ 1) ∧
    (p3.length + k13.length = p1.length + 2 ∧ KbcLayout 0 131 p3.length k13 ∧ k13.length ≤ 1) ∧
    (p6.length + k14.length = p3.length ∧ KbcLayout 0 136 p6.length k14 ∧ k14.length ≤ 1) ∧
    (p9.length + k15.length + 2 = p6.length ∧ KbcLayout 0 130 p9.length k15 ∧ k15.length ≤ 1) ∧
    (p13.length + k16.length = p9.length + 6 ∧ KbcLayout 3 133 p13.length k16 ∧ k16.length ≤ 1) ∧
    (p14.length = p13.length + 4 ∧ r3_131.length = 131 ∧ r1_2.length = 130 ∧ r5_3.length = 129) ∧
    (∀ w, r3_131.count w + r1_2.count w + r5_3.count w +
      (keptWires k12).count w + (keptWires k13).count w + (keptWires k14).count w +
      (keptWires k15).count w + (keptWires k16).count w + p14.count w =
      r3_132.count w + [b132].count w + r1_1.count w + r5.count w + p0.count w) := by
  intro b130 b131 r3_131
  have F := W4_Toom4_L2.interpL2_arith y0r y1 y2 y3 hy0r hy1 hy2 hy3
  have R34 := r34_arith_facts y0r y1 y2 y3 hy0r hy1 hy2 hy3
  obtain ⟨mx5, m16, hrun⟩ := run_append2 _ _ m s0; rw [hrun]; clear hrun
  obtain ⟨mx4, m15, hrun⟩ := run_append2 _ _ mx5 s0; rw [hrun]; clear hrun
  obtain ⟨mx3, m14, hrun⟩ := run_append2 _ _ mx4 s0; rw [hrun]; clear hrun
  obtain ⟨mx2, m13, hrun⟩ := run_append2 _ _ mx3 s0; rw [hrun]; clear hrun
  obtain ⟨m12, mcx, hrun⟩ := run_append2 _ _ mx2 s0; rw [hrun]; clear hrun
  -- Op 12: exactDiv3KBC r3_132
  have hk1_12 : k12.length ≤ 1 := by
    have := exactDiv3KBC_kept_le_one r3_132 p0 (by omega) (by omega) (by omega)
    rw [h12] at this; exact this
  have ho12 := exactDiv3KBC_spec r3_132 p0
    (nodup_of_count_le_local hnd fun w => by simp only [List.count_append]; omega)
    (by omega) (le_kbcCap_of_le_two_mul (by omega)) s0 m12 hp0_0
  rw [h12] at ho12; dsimp only at ho12
  generalize hs1e : run q12a m12 s0 = s1 at *
  have hpl_p1 : p1.length + k12.length = p0.length := by
    have := perm_len_k_r34 ho12.2.2.2.2.1; omega
  have hC_p1 : ∀ w, (keptWires k12).count w + p1.count w = p0.count w := fun w => by
    have := ho12.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at *; omega
  have hs1_r3_132 : regValue r3_132 s1.basis = ivR34_nc4_132 y1 y2 y3 :=
    R34.2.2.2.2.2.2.2.1.2.2 _ (by rw [← hr3_132]; exact regValue_lt r3_132 s1.basis)
      (by rw [← hr3_132, ho12.2.1, hv3_132, hr3_132])
  have hs1_k12 : Div2kp1Kept 1 (ivR34_nc4_132 y1 y2 y3) k12 s1.basis := by
    simpa [hs1_r3_132] using ho12.2.2.1
  have hs1_p1_0 : AllZero p1 s1.basis :=
    allZero_frame_r34 ho12.2.2.2.2.2 (fun w hw hm =>
      W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hC_p1 u; simp only [List.count_append]; omega) hw hm)
      (allZero_sub_r34 (fun w => by have := ho12.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at *; omega) hp0_0)
  have hfr1_not : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r6Hi ++ r0Hi ++ [b132] ++ r1_1 ++ r5).count w) →
      ∀ q ∈ sub, s1.basis q = s0.basis q := fun sub hle q hq =>
    ho12.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hle u; have := hC_p1 u; simp only [List.count_append] at *; omega) hq)
  -- CX b131 b132; CX b130 b131
  have ht2 := top2_bits_eq r3_132 130 (by omega) s1.basis
  rw [hs1_r3_132] at ht2
  have hc4_lt : iv_c4 y1 y2 y3 < 2 ^ 130 := F.l12
  have hb130_val : s1.basis b130 = decide (0 < iv_c4 y1 y2 y3) := by
    have h1 : (s1.basis b130).toNat = ivR34_nc4_132 y1 y2 y3 / 2 ^ 130 % 2 := ht2.1
    unfold ivR34_nc4_132 at h1
    generalize hc : iv_c4 y1 y2 y3 = c at hc4_lt h1 ⊢
    by_cases h0 : c = 0
    · rw [h0] at h1 ⊢; cases hb : s1.basis b130 <;> simp [hb] at h1 ⊢
    · have hpos : 0 < c := by omega
      have hmod : (2 ^ 132 - c) % 2 ^ 132 = 2 ^ 132 - c := Nat.mod_eq_of_lt (by omega)
      rw [decide_eq_true hpos]; rw [hmod] at h1
      cases hb : s1.basis b130 <;> simp [hb] at h1 ⊢; omega
  have hb131_val : s1.basis b131 = decide (0 < iv_c4 y1 y2 y3) := by
    have h2 : (s1.basis b131).toNat = ivR34_nc4_132 y1 y2 y3 / 2 ^ 131 := ht2.2
    unfold ivR34_nc4_132 at h2
    generalize hc : iv_c4 y1 y2 y3 = c at hc4_lt h2 ⊢
    by_cases h0 : c = 0
    · rw [h0] at h2 ⊢; cases hb : s1.basis b131 <;> simp [hb] at h2 ⊢
    · have hpos : 0 < c := by omega
      rw [decide_eq_true hpos]; rw [Nat.mod_eq_of_lt (by omega)] at h2
      cases hb : s1.basis b131 <;> simp [hb] at h2 ⊢; omega
  have hb132_s1 : s1.basis b132 = decide (0 < iv_c4 y1 y2 y3) :=
    (hfr1_not [b132] (fun u => by simp only [List.count_append]; omega) b132 (by simp)).trans hb132
  have hcx1 := r34_run_CX b131 b132 s1 []
  have hcx2 := r34_run_CX b130 b131 (run [.CX b131 b132] [] s1) []
  have hrun_cx : run [.CX b131 b132, .CX b130 b131] mcx s1 =
      run [.CX b130 b131] [] (run [.CX b131 b132] [] s1) := by
    show run ([.CX b131 b132] ++ [.CX b130 b131]) mcx s1 = _
    rw [run_append]; simp only [measurementCount, List.take_zero, List.drop_zero]
    rw [← run_take [.CX b130 b131] mcx]; simp [measurementCount]
  rw [hrun_cx]
  generalize hs1ae : run [.CX b131 b132] [] s1 = s1a at *
  generalize hs2e : run [.CX b130 b131] [] s1a = s2 at *
  have hct2 : ∀ w, (r3_132.take 130).count w + [b130].count w + [b131].count w = r3_132.count w :=
    count_top2_eq r3_132 130 (by omega)
  have hct1 : ∀ w, r3_131.count w + [b131].count w = r3_132.count w :=
    count_top1_eq r3_132 131 (by omega)
  have hne_131_132 : b131 ≠ b132 := fun he =>
    W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hct2 u; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) (by simp [he] : b132 ∈ [b131]) (by simp : b132 ∈ [b132])
  have hne_130_131 : b130 ≠ b131 := fun he =>
    W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hct2 u; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) (by simp [he] : b131 ∈ [b130]) (by simp : b131 ∈ [b131])
  have hne_130_132 : b130 ≠ b132 := fun he =>
    W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hct2 u; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) (by simp [he] : b132 ∈ [b130]) (by simp : b132 ∈ [b132])
  have hs2_b132 : s2.basis b132 = false := by
    rw [hcx2.2.2 b132 hne_131_132.symm, hcx1.2.1, hb132_s1, hb131_val]; simp
  have hs2_b131 : s2.basis b131 = false := by
    rw [hcx2.2.1, hcx1.2.2 b131 hne_131_132, hcx1.2.2 b130 hne_130_132, hb131_val, hb130_val]; simp
  have hs2_b130 : s2.basis b130 = decide (0 < iv_c4 y1 y2 y3) := by
    rw [hcx2.2.2 b130 hne_130_131, hcx1.2.2 b130 hne_130_132, hb130_val]
  have hfr2_not : ∀ q, q ≠ b132 → q ≠ b131 → s2.basis q = s1.basis q := fun q h1 h2 =>
    (hcx2.2.2 q h2).trans (hcx1.2.2 q h1)
  have hne_pair : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r6Hi ++ r0Hi ++ r3_131 ++ r1_1 ++ r5 ++ keptWires k12 ++ p1).count w) →
      ∀ q ∈ sub, q ≠ b132 ∧ q ≠ b131 := fun sub hle q hq =>
    ⟨fun he => by rw [he] at hq; exact W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hle u; have := hC_p1 u; have := hct1 u; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) hq (by simp : b132 ∈ [b132]),
     fun he => by rw [he] at hq; exact W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hle u; have := hC_p1 u; have := hct1 u; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) hq (by simp : b131 ∈ [b131])⟩
  have hrel2 := release_perm [b132, b131] p1; rw [hrp2] at hrel2
  have hpl_p2 : p2.length = p1.length + 2 := by simp only [List.length_cons, List.length_nil] at hrel2; omega
  have hC_p2 : ∀ w, r3_131.count w + (keptWires k12).count w + p2.count w =
      r3_132.count w + [b132].count w + p0.count w := fun w => by
    have := hC_p1 w; have := hct1 w; have := hrel2.2.count_eq (a := w)
    simp only [List.count_append, List.count_cons, List.count_nil] at *; omega
  clear hC_p1
  have hs2_p2_0 : AllZero p2 s2.basis :=
    allZero_release_r34 hrp2
      (fun w hw => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl; exact hs2_b132; exact hs2_b131)
      (fun w hw => (hfr2_not w (hne_pair p1 (fun u => by simp only [List.count_append]; omega) w hw).1
        (hne_pair p1 (fun u => by simp only [List.count_append]; omega) w hw).2).trans (hs1_p1_0 w hw))
  have hs2_r3_131 : regValue r3_131 s2.basis = ivR34_nc4_131 y1 y2 y3 := by
    rw [regValue_congr r3_131 _ _ (fun q hq => hfr2_not q
      (hne_pair r3_131 (fun u => by simp only [List.count_append]; omega) q hq).1
      (hne_pair r3_131 (fun u => by simp only [List.count_append]; omega) q hq).2)]
    have hsp := regValue_drop_take_split r3_132 131 s1.basis
    change regValue r3_132 s1.basis = regValue r3_131 s1.basis + 2 ^ 131 * regValue (r3_132.drop 131) s1.basis at hsp
    have hlt : regValue r3_131 s1.basis < 2 ^ 131 := by
      have := regValue_lt r3_131 s1.basis; rw [List.length_take, Nat.min_eq_left (by omega)] at this; exact this
    rw [regValue_drop_eq, hs1_r3_132] at hsp; unfold ivR34_nc4_132 at hsp; unfold ivR34_nc4_131
    generalize hc : iv_c4 y1 y2 y3 = c at hc4_lt hsp ⊢
    by_cases h0 : c = 0
    · rw [h0] at hsp ⊢; simp only [Nat.sub_zero, Nat.mod_self, Nat.zero_div, Nat.mul_zero, Nat.add_zero] at hsp ⊢; omega
    · have hmod1 : (2 ^ 132 - c) % 2 ^ 132 = 2 ^ 132 - c := Nat.mod_eq_of_lt (by omega)
      have hmod2 : (2 ^ 131 - c) % 2 ^ 131 = 2 ^ 131 - c := Nat.mod_eq_of_lt (by omega)
      rw [hmod1] at hsp; rw [hmod2]; omega
  -- Op 13: addKBC r3_131 r1_1
  have hk1_13 : k13.length ≤ 1 := by
    have := addKBC_kept_le_one r3_131 r1_1 none none p2 (by omega) (by omega) (by omega)
    rw [h13] at this; exact this
  have hnd13 : (r3_131 ++ r1_1 ++ W4_Toom4_Sem.optL none ++ W4_Toom4_Sem.optL none ++ p2).Nodup :=
    nodup_of_count_le_local hnd fun w => by
      have := hC_p2 w; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at *; omega
  have ho13 := addKBC_spec r3_131 r1_1 none none p2 hnd13 (by omega) (by simp [r3_131, hr3_132]; omega)
    (le_kbcCap_of_le_two_mul (by omega)) s2 m13 hs2_p2_0
  rw [h13] at ho13; dsimp only at ho13
  generalize hs3e : run q13 m13 s2 = s3 at *
  have hpl_p3 : p3.length + k13.length = p1.length + 2 := by
    have := perm_len_k_r34 ho13.2.2.2.2.2.1; omega
  have hC_p3 : ∀ w, r3_131.count w + (keptWires k12).count w + (keptWires k13).count w + p3.count w =
      r3_132.count w + [b132].count w + p0.count w := fun w => by
    have := hC_p2 w; have := ho13.2.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at *; omega
  clear hC_p2
  have hs2_r1_1 : regValue r1_1 s2.basis = W4_Toom4_L2.ivL2_e1 y0r y1 y2 y3 :=
    (regValue_congr r1_1 _ _ (fun q hq =>
      (hfr2_not q (hne_pair r1_1 (fun u => by simp only [List.count_append]; omega) q hq).1
        (hne_pair r1_1 (fun u => by simp only [List.count_append]; omega) q hq).2).trans
      (hfr1_not r1_1 (fun u => by simp only [List.count_append]; omega) q hq))).trans hv1_1
  have hs3_r1_1 : regValue r1_1 s3.basis = iv_c2 y0r y1 y2 := by
    rw [ho13.2.1, hr1_1, hs2_r1_1, hs2_r3_131, optBit_none, Bool.toNat_false, Nat.add_zero, Nat.add_comm]
    exact R34.2.2.2.2.2.2.2.2
  have hs3_k13 : AddKbcKept (ivR34_nc4_131 y1 y2 y3) (W4_Toom4_L2.ivL2_e1 y0r y1 y2 y3) false k13 s3.basis := by
    simpa [hs2_r3_131, hs2_r1_1, optBit_none] using ho13.2.2.2.1
  have hs3_p3_0 : AllZero p3 s3.basis :=
    allZero_frame_r34 ho13.2.2.2.2.2.2 (fun w hw hm =>
      W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hC_p3 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at *; omega) hw hm)
      (allZero_sub_r34 (fun w => by have := ho13.2.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at *; omega) hs2_p2_0)
  have hsh1 := shrinkTop_perm r1_1 1 p3 (by omega); rw [he_r1_2] at hsh1; dsimp only at hsh1
  have hl_r1_2 : r1_2.length = 130 := by omega
  have hpl_p4 : p4.length = p3.length + 1 := by omega
  obtain ⟨hvr_r1_2, hs3_p4_0⟩ := shrinkTop_val_allZero he_r1_2 (by omega)
    (by rw [hs3_r1_1, hr1_1]; exact F.l13) hs3_p3_0
  have hs3_r1_2 : regValue r1_2 s3.basis = iv_c2 y0r y1 y2 := hvr_r1_2.trans hs3_r1_1
  have hC_p4 : ∀ w, r3_131.count w + r1_2.count w + (keptWires k12).count w + (keptWires k13).count w + p4.count w =
      r3_132.count w + [b132].count w + r1_1.count w + p0.count w := fun w => by
    have := hC_p3 w; have := hsh1.2.2.count_eq (a := w); simp only [List.count_append] at *; omega
  clear hC_p3
  have hfr3_not : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r6Hi ++ r0Hi ++ r3_131 ++ r5 ++ keptWires k12).count w) →
      ∀ q ∈ sub, s3.basis q = s2.basis q := fun sub hle q hq =>
    ho13.2.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hle u; have := hC_p4 u; have := hsh1.2.2.count_eq (a := u)
      simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at *; omega) hq)
  -- Op 14: subKBC (y3_0 :: z7 :: r6Hi) r5
  have ha14p := alloc1_perm p4 (by omega); rw [ha14] at ha14p; dsimp only at ha14p
  have hs3_z7 : s3.basis z7 = false := hs3_p4_0 z7 (ha14p.2.subset (by simp))
  have hs3_p5_0 : AllZero p5 s3.basis := fun w hw => hs3_p4_0 w (ha14p.2.subset (by simp [hw]))
  have hC_p5 : ∀ w, r3_131.count w + r1_2.count w + (keptWires k12).count w + (keptWires k13).count w +
      [z7].count w + p5.count w = r3_132.count w + [b132].count w + r1_1.count w + p0.count w := fun w => by
    have := hC_p4 w; have := ha14p.2.count_eq (a := w); simp only [List.count_append, List.count_cons, List.count_nil] at *; omega
  clear hC_p4
  have hk1_14 : k14.length ≤ 1 := by
    have := subKBC_kept_le_one (y3_0 :: z7 :: r6Hi) r5 none none p5 (by omega) (by omega) (by omega)
    rw [h14] at this; exact this
  have hnd14 : (y3_0 :: z7 :: r6Hi ++ r5 ++ W4_Toom4_Sem.optL none ++ W4_Toom4_Sem.optL none ++ p5).Nodup :=
    nodup_of_count_le_local hnd fun w => by
      have := hC_p5 w; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega
  have ho14 := subKBC_spec (y3_0 :: z7 :: r6Hi) r5 none none p5 hnd14 (by omega) (by simp; omega)
    (le_kbcCap_of_le_two_mul (by omega)) s3 m14 hs3_p5_0
  rw [h14] at ho14; dsimp only at ho14
  generalize hs4e : run q14 m14 s3 = s4 at *
  have hrel7 := release1_perm z7 p6; rw [hrp7] at hrel7
  have hpl_p6 : p6.length + k14.length = p3.length := by
    have := perm_len_k_r34 ho14.2.2.2.2.2.1; omega
  have hpl_p7 : p7.length = p6.length + 1 := by omega
  have hC_p7 : ∀ w, r3_131.count w + r1_2.count w + (keptWires k12).count w + (keptWires k13).count w +
      (keptWires k14).count w + p7.count w = r3_132.count w + [b132].count w + r1_1.count w + p0.count w := fun w => by
    have := hC_p5 w; have := ho14.2.2.2.2.2.1.count_eq (a := w); have := hrel7.2.count_eq (a := w)
    simp only [List.count_append, List.count_cons, List.count_nil] at *; omega
  clear hC_p5
  have hs3_c6 : regValue (y3_0 :: z7 :: r6Hi) s3.basis = iv_c6 y3 := by
    have hq_s3_s0 : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r6Hi).count w) →
        ∀ q ∈ sub, s3.basis q = s0.basis q := fun sub hle q hq =>
      (hfr3_not sub (fun u => by have := hle u; simp only [List.count_append] at *; omega) q hq).trans
      ((hfr2_not q (hne_pair sub (fun u => by have := hle u; simp only [List.count_append] at *; omega) q hq).1
        (hne_pair sub (fun u => by have := hle u; simp only [List.count_append] at *; omega) q hq).2).trans
       (hfr1_not sub (fun u => by have := hle u; simp only [List.count_append] at *; omega) q hq))
    rw [regValue_cons_eq, regValue_cons_eq, hq_s3_s0 [y3_0] (fun u => by simp only [List.count_append]; omega) y3_0 (by simp), hy3_0,
        hs3_z7, Bool.toNat_false, Nat.zero_add,
        regValue_congr r6Hi _ _ (hq_s3_s0 r6Hi (fun u => by simp only [List.count_append]; omega)), hv6]
    exact c6_val_eq y3
  have hs3_r5 : regValue r5 s3.basis = W4_Toom4_L2.ivL2_r10 y0r y1 y2 y3 :=
    (regValue_congr r5 _ _ (fun q hq =>
      (hfr3_not r5 (fun u => by simp only [List.count_append]; omega) q hq).trans
      ((hfr2_not q (hne_pair r5 (fun u => by simp only [List.count_append]; omega) q hq).1
        (hne_pair r5 (fun u => by simp only [List.count_append]; omega) q hq).2).trans
       (hfr1_not r5 (fun u => by simp only [List.count_append]; omega) q hq)))).trans hv5
  have hs4_r5 : regValue r5 s4.basis = W4_Toom4_L2.ivL2_r14 y0r y1 y2 y3 := by
    rw [ho14.2.1, hr5, hs3_r5, hs3_c6, optBit_none, Bool.toNat_false, Nat.add_zero]; exact F.f14
  have hs4_k14 : SubKbcKept (iv_c6 y3) (W4_Toom4_L2.ivL2_r10 y0r y1 y2 y3) false k14 s4.basis := by
    simpa [hs3_c6, hs3_r5, optBit_none] using ho14.2.2.2.1
  have hs4_p7_0 : AllZero p7 s4.basis :=
    allZero_release1_r34 hrp7
      ((ho14.2.2.2.2.2.2 z7 (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hC_p7 u; have := hrel7.2.count_eq (a := u); have := ho14.2.2.2.2.2.1.count_eq (a := u)
        simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega) (by simp : z7 ∈ [z7]))).trans hs3_z7)
      (allZero_frame_r34 ho14.2.2.2.2.2.2 (fun w hw hm =>
        W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := hC_p7 u; have := hrel7.2.count_eq (a := u)
          simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega) hw hm)
        (allZero_sub_r34 (fun w => by have := ho14.2.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at *; omega) hs3_p5_0))
  have hfr4_not : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r6Hi ++ r0Hi ++ r3_131 ++ r1_2 ++ keptWires k12 ++ keptWires k13).count w) →
      ∀ q ∈ sub, s4.basis q = s3.basis q := fun sub hle q hq =>
    ho14.2.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hle u; have := hC_p7 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at *; omega) hq)
  -- Op 15: subKBC_r0_wrap_spec on (r5.drop 6)
  have ha15p := alloc3_perm p7 (by omega); rw [ha15] at ha15p; dsimp only at ha15p
  have hs4_w : AllZero [w1c, z8, z9] s4.basis :=
    allZero_sub_r34 (fun w => by have := ha15p.2.count_eq (a := w); simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) hs4_p7_0
  have hs4_p8_0 : AllZero p8 s4.basis :=
    allZero_sub_r34 (fun w => by have := ha15p.2.count_eq (a := w); simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) hs4_p7_0
  have hC_p8 : ∀ w, r3_131.count w + r1_2.count w + (keptWires k12).count w + (keptWires k13).count w +
      (keptWires k14).count w + [w1c, z8, z9].count w + p8.count w =
      r3_132.count w + [b132].count w + r1_1.count w + p0.count w := fun w => by
    have := hC_p7 w; have := ha15p.2.count_eq (a := w); simp only [List.count_append, List.count_cons, List.count_nil] at *; omega
  clear hC_p7
  have hk1_15 : k15.length ≤ 1 := by
    have := subKBC_kept_le_one (w1c :: z8 :: z9 :: r0Hi) (r5.drop 6) none none p8 (by simp [hr5]) (by omega) (by simp [hr5]; omega)
    rw [h15] at this; exact this
  have hnd15 : (w1c :: z8 :: z9 :: r0Hi ++ r5.drop 6 ++ p8).Nodup :=
    nodup_of_count_le_local hnd fun w => by
      have := hC_p8 w; have := W4_Toom4_Square.count_drop_le r5 6 w; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega
  have hs4_r0 : regValue r0Hi s4.basis = (y0r * y0r + y0r) / 2 :=
    (regValue_congr r0Hi _ _ (fun q hq =>
      (hfr4_not r0Hi (fun u => by simp only [List.count_append]; omega) q hq).trans
      ((hfr3_not r0Hi (fun u => by simp only [List.count_append]; omega) q hq).trans
      ((hfr2_not q (hne_pair r0Hi (fun u => by simp only [List.count_append]; omega) q hq).1
        (hne_pair r0Hi (fun u => by simp only [List.count_append]; omega) q hq).2).trans
       (hfr1_not r0Hi (fun u => by simp only [List.count_append]; omega) q hq))))).trans hv0
  have ho15 := subKBC_r0_wrap_spec w1c z8 z9 r0Hi (r5.drop 6) p8 hnd15 (by simp; omega) (by simp; omega)
    (le_kbcCap_of_le_two_mul (by simp; omega)) y0r hy0r s4 m15
    (hs4_w w1c (by simp)) (hs4_w z8 (by simp)) (hs4_w z9 (by simp)) hs4_r0 hs4_p8_0
  rw [h15] at ho15; dsimp only at ho15
  generalize hs5e : run ([.X w1c] ++ q15b ++ [.X w1c]) m15 s4 = s5 at *
  have hrel10 := release_perm [w1c, z8, z9] p9; rw [hrp10] at hrel10
  have hpl_p9 : p9.length + k15.length + 2 = p6.length := by
    have := perm_len_k_r34 ho15.2.2.2.2.1; omega
  have hpl_p10 : p10.length = p9.length + 3 := by simp only [List.length_cons, List.length_nil] at hrel10; omega
  have hC_p10 : ∀ w, r3_131.count w + r1_2.count w + (keptWires k12).count w + (keptWires k13).count w +
      (keptWires k14).count w + (keptWires k15).count w + p10.count w =
      r3_132.count w + [b132].count w + r1_1.count w + p0.count w := fun w => by
    have := hC_p8 w; have := ho15.2.2.2.2.1.count_eq (a := w); have := hrel10.2.count_eq (a := w)
    simp only [List.count_append, List.count_cons, List.count_nil] at *; omega
  clear hC_p8
  have hs5_r5 : regValue r5 s5.basis = 2 ^ 2 * (9 * (W4_Toom4_L2.ivL2_s y0r y1 y2 y3 / 2)) := by
    rw [regValue_drop_take_split r5 6 s5.basis,
        regValue_congr (r5.take 6) _ _ (fun q hq => ho15.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := hC_p10 u; have := count_take_drop_eq r5 6 u; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) hq)),
        ho15.2.1, show (r5.drop 6).length = 130 by simp [hr5], regValue_drop_eq, hs4_r5]
    have hlo : regValue (r5.take 6) s4.basis = W4_Toom4_L2.ivL2_r14 y0r y1 y2 y3 % 2 ^ 6 := by
      have hsp := regValue_drop_take_split r5 6 s4.basis
      have hlt : regValue (r5.take 6) s4.basis < 2 ^ 6 := by
        have := regValue_lt (r5.take 6) s4.basis
        rw [List.length_take, Nat.min_eq_left (by omega)] at this; exact this
      rw [hs4_r5] at hsp; omega
    rw [hlo]; exact F.f15
  have hs5_k15 : SubKbcKept (iv_c0 y0r) (W4_Toom4_L2.ivL2_r14 y0r y1 y2 y3 / 2 ^ 6) false k15 s5.basis := by
    simpa [regValue_drop_eq, hs4_r5] using ho15.2.2.1
  have hs5_p10_0 : AllZero p10 s5.basis :=
    allZero_release_r34 hrp10
      (fun w hw => (ho15.2.2.2.2.2 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hC_p10 u; have := hrel10.2.count_eq (a := u); have := ho15.2.2.2.2.1.count_eq (a := u)
        have := W4_Toom4_Square.count_drop_le r5 6 u; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) hw)).trans (hs4_w w hw))
      (allZero_frame_r34 ho15.2.2.2.2.2 (fun w hw hm =>
        W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := hC_p10 u; have := hrel10.2.count_eq (a := u); have := W4_Toom4_Square.count_drop_le r5 6 u
          simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) hw hm)
        (allZero_sub_r34 (fun w => by have := ho15.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at *; omega) hs4_p8_0))
  have hfr5_not : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r6Hi ++ r0Hi ++ r3_131 ++ r1_2 ++ keptWires k12 ++ keptWires k13 ++ keptWires k14).count w) →
      ∀ q ∈ sub, s5.basis q = s4.basis q := fun sub hle q hq =>
    ho15.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hle u; have := hC_p10 u; have := W4_Toom4_Square.count_drop_le r5 6 u; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) hq)
  -- rshiftRelease r5 2; shrinkTop r5_1 1; exactDiv9KBC r5_2; shrinkTop r5_2 4
  have hrs1 := rshiftRelease_perm r5 2 p10 (by omega); rw [he_r5_1] at hrs1; dsimp only at hrs1
  have hl_r5_1 : r5_1.length = 134 := by omega
  have hpl_p11 : p11.length = p10.length + 2 := by omega
  obtain ⟨hvr_r5_1, hs5_p11_0⟩ := rshiftRelease_val_allZero he_r5_1
    (by rw [hs5_r5]; exact (W4_Toom4_L2.l2_rsh 2 _).1) hs5_p10_0
  have hs5_r5_1 : regValue r5_1 s5.basis = 9 * (W4_Toom4_L2.ivL2_s y0r y1 y2 y3 / 2) := by
    rw [hvr_r5_1, hs5_r5]; exact (W4_Toom4_L2.l2_rsh 2 _).2
  have hsh2 := shrinkTop_perm r5_1 1 p11 (by omega); rw [he_r5_2] at hsh2; dsimp only at hsh2
  have hl_r5_2 : r5_2.length = 133 := by omega
  have hpl_p12 : p12.length = p11.length + 1 := by omega
  obtain ⟨hvr_r5_2, hs5_p12_0⟩ := shrinkTop_val_allZero he_r5_2 (by omega)
    (by rw [hs5_r5_1, hl_r5_1]; have := F.l16; omega) hs5_p11_0
  have hs5_r5_2 : regValue r5_2 s5.basis = 9 * (W4_Toom4_L2.ivL2_s y0r y1 y2 y3 / 2) := hvr_r5_2.trans hs5_r5_1
  have hC_p12 : ∀ w, r3_131.count w + r1_2.count w + r5_2.count w + (keptWires k12).count w +
      (keptWires k13).count w + (keptWires k14).count w + (keptWires k15).count w + p12.count w =
      r3_132.count w + [b132].count w + r1_1.count w + r5.count w + p0.count w := fun w => by
    have := hC_p10 w; have := hrs1.2.2.count_eq (a := w); have := hsh2.2.2.count_eq (a := w)
    simp only [List.count_append] at *; omega
  clear hC_p10
  have hk1_16 : k16.length ≤ 1 := by
    have := exactDiv9KBC_kept_le_one r5_2 p12 (by omega) (by omega) (by omega)
    rw [h16] at this; exact this
  have ho16 := exactDiv9KBC_spec r5_2 p12
    (nodup_of_count_le_local hnd fun w => by have := hC_p12 w; simp only [List.count_append]; omega)
    (by omega) (le_kbcCap_of_le_two_mul (by omega)) s5 m16 hs5_p12_0
  rw [h16] at ho16; dsimp only at ho16
  generalize hs6e : run q16 m16 s5 = s6 at *
  have hpl_p13 : p13.length + k16.length = p9.length + 6 := by
    have := perm_len_k_r34 ho16.2.2.2.2.1; omega
  have hC_p13 : ∀ w, r3_131.count w + r1_2.count w + r5_2.count w + (keptWires k12).count w +
      (keptWires k13).count w + (keptWires k14).count w + (keptWires k15).count w +
      (keptWires k16).count w + p13.count w =
      r3_132.count w + [b132].count w + r1_1.count w + r5.count w + p0.count w := fun w => by
    have := hC_p12 w; have := ho16.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at *; omega
  clear hC_p12
  have hs6_r5_2 : regValue r5_2 s6.basis = W4_Toom4_L2.ivL2_s y0r y1 y2 y3 / 2 :=
    W4_Toom4_L2.l2_mul_mod_unique 9 133 _ _ (by decide)
      (by rw [← hl_r5_2]; exact regValue_lt r5_2 s6.basis) (by have := F.l16; omega)
      (by rw [← hl_r5_2, ho16.2.1, hs5_r5_2])
  have hs6_k16 : Div2kp1Kept 3 (W4_Toom4_L2.ivL2_s y0r y1 y2 y3 / 2) k16 s6.basis := by
    simpa [hs6_r5_2] using ho16.2.2.1
  have hs6_p13_0 : AllZero p13 s6.basis :=
    allZero_frame_r34 ho16.2.2.2.2.2 (fun w hw hm =>
      W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hC_p13 u; simp only [List.count_append]; omega) hw hm)
      (allZero_sub_r34 (fun w => by have := ho16.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at *; omega) hs5_p12_0)
  have hsh3 := shrinkTop_perm r5_2 4 p13 (by omega); rw [he_r5_3] at hsh3; dsimp only at hsh3
  have hl_r5_3 : r5_3.length = 129 := by omega
  have hpl_p14 : p14.length = p13.length + 4 := by omega
  obtain ⟨hvr_r5_3, hs6_p14_0⟩ := shrinkTop_val_allZero he_r5_3 (by omega)
    (by rw [hs6_r5_2, hl_r5_2]; have := F.l16; omega) hs6_p13_0
  have hC_p14 : ∀ w, r3_131.count w + r1_2.count w + r5_3.count w +
      (keptWires k12).count w + (keptWires k13).count w + (keptWires k14).count w +
      (keptWires k15).count w + (keptWires k16).count w + p14.count w =
      r3_132.count w + [b132].count w + r1_1.count w + r5.count w + p0.count w := fun w => by
    have := hC_p13 w; have := hsh3.2.2.count_eq (a := w); simp only [List.count_append] at *; omega
  clear hC_p13
  have hfr6_not : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r6Hi ++ r0Hi ++ r3_131 ++ r1_2 ++ keptWires k12 ++ keptWires k13 ++ keptWires k14 ++ keptWires k15).count w) →
      ∀ q ∈ sub, s6.basis q = s5.basis q := fun sub hle q hq =>
    ho16.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hle u; have := hC_p14 u; have := hsh3.2.2.count_eq (a := u); simp only [List.count_append] at *; omega) hq)
  have hfr_all : ∀ q, q ∉ r3_132 ++ [b132] ++ r1_1 ++ r5 ++ p0 → s6.basis q = s0.basis q := fun q hq => by
    have hq' : ∀ sub : List Wire, (∀ w, sub.count w ≤ (r3_132 ++ [b132] ++ r1_1 ++ r5 ++ p0).count w) → q ∉ sub :=
      fun sub hle hm => hq (List.count_pos_iff.mp (by have := List.count_pos_iff.mpr hm; have := hle q; omega))
    rw [ho16.2.2.2.2.2 q (hq' _ (fun u => by
          have := hC_p14 u; have := hsh3.2.2.count_eq (a := u); simp only [List.count_append] at *; omega)),
        ho15.2.2.2.2.2 q (hq' _ (fun u => by
          have := hC_p14 u; have := hsh3.2.2.count_eq (a := u); have := ho16.2.2.2.2.1.count_eq (a := u)
          have := hsh2.2.2.count_eq (a := u); have := hrs1.2.2.count_eq (a := u); have := hrel10.2.count_eq (a := u)
          have := W4_Toom4_Square.count_drop_le r5 6 u; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega)),
        ho14.2.2.2.2.2.2 q (hq' _ (fun u => by
          have := hC_p14 u; have := hsh3.2.2.count_eq (a := u); have := ho16.2.2.2.2.1.count_eq (a := u)
          have := hsh2.2.2.count_eq (a := u); have := hrs1.2.2.count_eq (a := u); have := hrel10.2.count_eq (a := u)
          have := ho15.2.2.2.2.1.count_eq (a := u); have := ha15p.2.count_eq (a := u); have := hrel7.2.count_eq (a := u)
          simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega)),
        ho13.2.2.2.2.2.2 q (hq' _ (fun u => by
          have := hC_p14 u; have := hsh3.2.2.count_eq (a := u); have := ho16.2.2.2.2.1.count_eq (a := u)
          have := hsh2.2.2.count_eq (a := u); have := hrs1.2.2.count_eq (a := u); have := hrel10.2.count_eq (a := u)
          have := ho15.2.2.2.2.1.count_eq (a := u); have := ha15p.2.count_eq (a := u); have := hrel7.2.count_eq (a := u)
          have := ho14.2.2.2.2.2.1.count_eq (a := u); have := ha14p.2.count_eq (a := u); have := hsh1.2.2.count_eq (a := u)
          simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega)),
        hfr2_not q (fun he => hq' [b132] (fun u => by simp only [List.count_append]; omega) (by simp [he]))
          (fun he => hq' r3_132 (fun u => by simp only [List.count_append]; omega)
            (he ▸ headD_drop_mem r3_132 131 (by omega))),
        ho12.2.2.2.2.2 q (hq' _ (fun u => by
          have := hC_p14 u; have := hsh3.2.2.count_eq (a := u); have := ho16.2.2.2.2.1.count_eq (a := u)
          have := hsh2.2.2.count_eq (a := u); have := hrs1.2.2.count_eq (a := u); have := hrel10.2.count_eq (a := u)
          have := ho15.2.2.2.2.1.count_eq (a := u); have := ha15p.2.count_eq (a := u); have := hrel7.2.count_eq (a := u)
          have := ho14.2.2.2.2.2.1.count_eq (a := u); have := ha14p.2.count_eq (a := u); have := hsh1.2.2.count_eq (a := u)
          have := ho13.2.2.2.2.2.1.count_eq (a := u); have := hrel2.2.count_eq (a := u); have := hct1 u
          simp only [List.count_append, List.count_cons, List.count_nil] at *; omega))]
  have hfr62_not : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r6Hi ++ r0Hi ++ r3_131 ++ keptWires k12).count w) →
      ∀ q ∈ sub, s6.basis q = s2.basis q := fun sub hle q hq =>
    (hfr6_not sub (fun u => by have := hle u; simp only [List.count_append] at *; omega) q hq).trans
    ((hfr5_not sub (fun u => by have := hle u; simp only [List.count_append] at *; omega) q hq).trans
    ((hfr4_not sub (fun u => by have := hle u; simp only [List.count_append] at *; omega) q hq).trans
     (hfr3_not sub (fun u => by have := hle u; simp only [List.count_append] at *; omega) q hq)))
  have h_b130_mem : (r3_131.drop 130).headD 0 = b130 := headD_take_eq r3_132 130 (by omega)
  refine ⟨⟨s6, rfl, by rw [ho16.1, ho15.1, ho14.1, ho13.1, hcx2.1, hcx1.1, ho12.1],
    (regValue_congr r3_131 _ _ (hfr62_not r3_131 (fun u => by simp only [List.count_append]; omega))).trans hs2_r3_131,
    by rw [h_b130_mem, hfr62_not [b130] (fun u => by
        have := hct1 u; have := hct2 u; simp only [List.count_append] at *; omega) b130 (by simp), hs2_b130],
    (regValue_congr r1_2 _ _ (fun q hq =>
      (hfr6_not r1_2 (fun u => by simp only [List.count_append]; omega) q hq).trans
      ((hfr5_not r1_2 (fun u => by simp only [List.count_append]; omega) q hq).trans
       (hfr4_not r1_2 (fun u => by simp only [List.count_append]; omega) q hq)))).trans hs3_r1_2,
    hvr_r5_3.trans hs6_r5_2,
    hs1_k12.congr (fun q hq =>
      ((hfr62_not _ (fun u => by simp only [List.count_append]; omega) q hq).trans
       (hfr2_not q (hne_pair _ (fun u => by simp only [List.count_append]; omega) q hq).1
         (hne_pair _ (fun u => by simp only [List.count_append]; omega) q hq).2)).symm),
    hs3_k13.congr (fun q hq =>
      (hfr6_not _ (fun u => by simp only [List.count_append]; omega) q hq).trans
      ((hfr5_not _ (fun u => by simp only [List.count_append]; omega) q hq).trans
       (hfr4_not _ (fun u => by simp only [List.count_append]; omega) q hq))),
    hs4_k14.congr (fun q hq =>
      (hfr6_not _ (fun u => by simp only [List.count_append]; omega) q hq).trans
       (hfr5_not _ (fun u => by simp only [List.count_append]; omega) q hq)),
    hs5_k15.congr (hfr6_not _ (fun u => by simp only [List.count_append]; omega)),
    hs6_k16, hs6_p14_0, hfr_all⟩,
    ⟨hpl_p1, by rw [← hr3_132]; exact ho12.2.2.2.1, hk1_12⟩,
    ⟨hpl_p3, by rw [← hr1_1]; exact ho13.2.2.2.2.1, hk1_13⟩,
    ⟨hpl_p6, by rw [← hr5]; exact ho14.2.2.2.2.1, hk1_14⟩,
    ⟨hpl_p9, by rw [← show (r5.drop 6).length = 130 by simp [hr5]]; exact ho15.2.2.2.1, hk1_15⟩,
    ⟨hpl_p13, by rw [← hl_r5_2]; exact ho16.2.2.2.1, hk1_16⟩,
    ⟨hpl_p14, by simp [r3_131, hr3_132], hl_r1_2, hl_r5_3⟩,
    hC_p14⟩

/-- Complete forward 21-op interpolation spec for `toom4InterpFwdR34`,
    directly reusing `W4_Toom4_L2.interpFwdL2_B4` for Ops 17–21! -/
theorem toom4InterpFwdR34_spec (y3_0 : Wire) (L : LeafRegs) (pool : Pool)
    (hnd : ([y3_0] ++ W4_Toom4_Sem7a.leafRegsWires L ++ pool).Nodup)
    (hL : W4_Toom4_Sem7a.LeafRegsLen L) (hpoolLen : 79 ≤ pool.length)
    (y0r y1 y2 y3 : Nat) (hy0r : y0r < 2 ^ 63) (hy1 : y1 < 2 ^ 64) (hy2 : y2 < 2 ^ 64) (hy3 : y3 < 2 ^ 64)
    (s0 : State) (m : List Bool)
    (hy3_0 : (s0.basis y3_0).toNat = y3 % 2)
    (hLv : LeafValuesR34 y0r y1 y2 y3 L s0.basis)
    (hpool0 : AllZero pool s0.basis) :
    let res := toom4InterpFwdR34 y3_0 L pool
    let I := res.2.1
    let K := res.2.2.1
    let p38 := res.2.2.2
    let out := run res.1 m s0
    InterpRegsLenR34 I ∧
    pool.length ≤ p38.length ∧
    List.Perm (W4_Toom4_Sem7a.interpRegsWires I ++ interpKeptWiresR34 K ++ p38)
      (W4_Toom4_Sem7a.leafRegsWires L ++ pool) ∧
    out.phase = s0.phase ∧
    InterpValuesR34 y0r y1 y2 y3 I out.basis ∧
    AllZero p38 out.basis ∧
    (∃ av : InterpAvR34,
      InterpAvRelR34 K p38.length av ∧
      InterpKeptLayoutsR34 K av ∧
      InterpKeptBitsR34 y0r y1 y2 y3 K out.basis) ∧
    ∀ q, q ∉ W4_Toom4_Sem7a.leafRegsWires L ++ pool → out.basis q = s0.basis q := by
  obtain ⟨hr0_l, hr1_l, hr2_l, hr3_l, hr4_l, hr5_l, hr6_l⟩ := hL
  obtain ⟨hv0, hv1, hv2, hv3, hv4, hv5, hv6⟩ := hLv
  have F := W4_Toom4_L2.interpL2_arith y0r y1 y2 y3 hy0r hy1 hy2 hy3
  have hLw : ∀ w, (W4_Toom4_Sem7a.leafRegsWires L).count w =
      L.r0Hi.count w + L.r1.count w + L.r2.count w + L.r3.count w + L.r4.count w + L.r5.count w + L.r6Hi.count w := fun w => by
    simp only [W4_Toom4_Sem7a.leafRegsWires, List.count_append]
  unfold toom4InterpFwdR34
  dsimp (config := { etaStruct := .none }) only
  rcases he_r2_1 : grow L.r2 2 pool with ⟨r2_1, p1⟩; dsimp (config := { etaStruct := .none }) only
  rcases h01 : rsubKBC L.r1 r2_1 p1 with ⟨q01, k01, p2⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_r2_2 : rshiftRelease r2_1 1 p2 with ⟨r2_2, p3⟩; dsimp (config := { etaStruct := .none }) only
  generalize hrp4 : release1 ((L.r4.drop 2).headD 0) p3 = p4
  rcases h02 : subKBC (L.r3.drop 3) (L.r4.drop 3 ++ [(L.r4.drop 1).headD 0]) none none p4 with ⟨q02, k02, p5⟩; dsimp (config := { etaStruct := .none }) only
  rcases ha03 : alloc3 p5 with ⟨w1, z1, z2, p7⟩; dsimp (config := { etaStruct := .none }) only
  rcases h03 : subKBC (w1 :: z1 :: z2 :: L.r0Hi) L.r1 none none p7 with ⟨q03b, k03, p8⟩; dsimp (config := { etaStruct := .none }) only
  generalize hrp9 : release [w1, z1, z2] p8 = p9
  rcases ha04 : alloc1 p9 with ⟨z3, p10⟩; dsimp (config := { etaStruct := .none }) only
  rcases h04 : subKBC (y3_0 :: z3 :: L.r6Hi) L.r1 none none p10 with ⟨q04, k04, p11⟩; dsimp (config := { etaStruct := .none }) only
  generalize hrp12 : release1 z3 p11 = p12
  rcases h05 : subKBC L.r1 (L.r5.drop 4) none none p12 with ⟨q05, k05, p13⟩; dsimp (config := { etaStruct := .none }) only
  rcases h06 : subKBC r2_2 L.r1 none none p13 with ⟨q06, k06, p14⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_r1_1 : shrinkTop L.r1 1 p14 with ⟨r1_1, p15⟩; dsimp (config := { etaStruct := .none }) only
  rcases h07 : addKBC r1_1 (L.r3.drop 2) none none p15 with ⟨q07, k07, p16⟩; dsimp (config := { etaStruct := .none }) only
  rcases ha08 : alloc1 p16 with ⟨z4, p17⟩; dsimp (config := { etaStruct := .none }) only
  rcases h08 : addKBC (y3_0 :: z4 :: L.r6Hi) (L.r3.drop 6) none none p17 with ⟨q08, k08, p18⟩; dsimp (config := { etaStruct := .none }) only
  generalize hrp19 : release1 z4 p18 = p19
  rcases h09 : addKBC L.r0Hi (L.r3.drop 3) none none p19 with ⟨q09, k09, p22⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_r3_1 : rshiftRelease L.r3 2 p22 with ⟨r3_1, p23⟩; dsimp (config := { etaStruct := .none }) only
  rcases h10 : subKBC r3_1 (L.r5.drop 2) none none p23 with ⟨q10, k10, p24⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_r3_2 : lshiftAlloc r3_1 1 p24 with ⟨r3_2, p25⟩; dsimp (config := { etaStruct := .none }) only
  rcases h11 : addKBC (L.r4.headD 0 :: (L.r4.drop 3 ++ [(L.r4.drop 1).headD 0])) r3_2 none none p25 with ⟨q11, k11, p26⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_r3_3 : rshiftRelease r3_2 1 p26 with ⟨r3_3, p27⟩; dsimp (config := { etaStruct := .none }) only
  generalize hrp28 : release1 ((r3_3.drop 133).headD 0) p27 = p28
  rcases h12 : exactDiv3KBC (r3_3.take 132) p28 with ⟨q12a, k12, p29⟩; dsimp (config := { etaStruct := .none }) only
  generalize hrp30 : release [(r3_3.drop 132).headD 0, ((r3_3.take 132).drop 131).headD 0] p29 = p30
  rcases h13 : addKBC ((r3_3.take 132).take 131) r1_1 none none p30 with ⟨q13, k13, p31⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_r1_2 : shrinkTop r1_1 1 p31 with ⟨r1_2, p32⟩; dsimp (config := { etaStruct := .none }) only
  rcases ha14 : alloc1 p32 with ⟨z7, p33⟩; dsimp (config := { etaStruct := .none }) only
  rcases h14 : subKBC (y3_0 :: z7 :: L.r6Hi) L.r5 none none p33 with ⟨q14, k14, p34⟩; dsimp (config := { etaStruct := .none }) only
  generalize hrp35 : release1 z7 p34 = p35
  rcases ha15 : alloc3 p35 with ⟨w1c, z8, z9, p36⟩; dsimp (config := { etaStruct := .none }) only
  rcases h15 : subKBC (w1c :: z8 :: z9 :: L.r0Hi) (L.r5.drop 6) none none p36 with ⟨q15b, k15, p37⟩; dsimp (config := { etaStruct := .none }) only
  generalize hrp38 : release [w1c, z8, z9] p37 = p38
  rcases he_r5_1 : rshiftRelease L.r5 2 p38 with ⟨r5_1, p39⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_r5_2 : shrinkTop r5_1 1 p39 with ⟨r5_2, p40⟩; dsimp (config := { etaStruct := .none }) only
  rcases h16 : exactDiv9KBC r5_2 p40 with ⟨q16, k16, p41⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_r5_3 : shrinkTop r5_2 4 p41 with ⟨r5_3, p42⟩; dsimp (config := { etaStruct := .none }) only
  rcases h17 : subKBC r5_3 (r2_2.drop 1) none none p42 with ⟨q17, k17, p43⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_r2_3 : shrinkTop r2_2 1 p43 with ⟨r2_3, p44⟩; dsimp (config := { etaStruct := .none }) only
  rcases h18 : subKBC r2_3 ((L.r4.headD 0 :: (L.r4.drop 3 ++ [(L.r4.drop 1).headD 0])).drop 2) none none p44 with ⟨q18, k18, p45⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_r5_4 : lshiftAlloc r5_3 1 p45 with ⟨r5_4, p46⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_r5_5 : grow r5_4 4 p46 with ⟨r5_5, p47⟩; dsimp (config := { etaStruct := .none }) only
  rcases h19 : rsubKBC (L.r4.headD 0 :: (L.r4.drop 3 ++ [(L.r4.drop 1).headD 0])) r5_5 p47 with ⟨q19, k19, p48⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_r5_6 : rshiftRelease r5_5 1 p48 with ⟨r5_6, p49⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_r5_7 : shrinkTop r5_6 1 p49 with ⟨r5_7, p50⟩; dsimp (config := { etaStruct := .none }) only
  rcases h20 : exactDiv15KBC r5_7 p50 with ⟨q20, k20, p51⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_r5_8 : shrinkTop r5_7 4 p51 with ⟨r5_8, p52⟩; dsimp (config := { etaStruct := .none }) only
  rcases h21 : subKBC r5_8 ((L.r4.headD 0 :: (L.r4.drop 3 ++ [(L.r4.drop 1).headD 0])).drop 5) none none p52 with ⟨q21, k21, p53⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_r4_3 : shrinkTop (L.r4.headD 0 :: (L.r4.drop 3 ++ [(L.r4.drop 1).headD 0])) 5 p53 with ⟨r4_3, p54⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_r4_4 : rshiftRelease r4_3 1 p54 with ⟨r4_4, p55⟩; dsimp (config := { etaStruct := .none }) only
  set r4_2 := L.r4.headD 0 :: (L.r4.drop 3 ++ [(L.r4.drop 1).headD 0])
  set b132 := (r3_3.drop 132).headD 0; set b133 := (r3_3.drop 133).headD 0
  set r3_132 := r3_3.take 132
  set b130 := (r3_132.drop 130).headD 0; set b131 := (r3_132.drop 131).headD 0
  set r3_131 := r3_132.take 131
  set pB1 := q01 ++ q02 ++ ([.X w1] ++ q03b ++ [.X w1]) ++ q04 ++ q05 ++ q06
  set pB2 := q07 ++ q08 ++ q09 ++ q10 ++ q11 ++ [.CX b132 b133]
  set pB3 := q12a ++ [.CX b131 b132, .CX b130 b131] ++ q13 ++ q14 ++ ([.X w1c] ++ q15b ++ [.X w1c]) ++ q16
  set pB4 := q17 ++ q18 ++ q19 ++ q20 ++ q21
  have hprog_eq : q01 ++ q02 ++ ([.X w1] ++ q03b ++ [.X w1]) ++ q04 ++ q05 ++ q06 ++
      q07 ++ q08 ++ q09 ++ q10 ++ q11 ++ [.CX b132 b133] ++ q12a ++ [.CX b131 b132, .CX b130 b131] ++
      q13 ++ q14 ++ ([.X w1c] ++ q15b ++ [.X w1c]) ++ q16 ++ q17 ++ q18 ++ q19 ++ q20 ++ q21 =
      pB1 ++ pB2 ++ pB3 ++ pB4 := by
    simp only [pB1, pB2, pB3, pB4, List.append_assoc]
  rw [hprog_eq]
  obtain ⟨mx3, mB4, hr⟩ := run_append2 _ _ m s0; rw [hr]; clear hr
  obtain ⟨mx2, mB3, hr⟩ := run_append2 _ _ mx3 s0; rw [hr]; clear hr
  obtain ⟨mB1, mB2, hr⟩ := run_append2 _ _ mx2 s0; rw [hr]; clear hr
  -- B1
  obtain ⟨⟨sB1, hrB1, hphB1, hvB1_r1, hvB1_r2, hvB1_r3, hvB1_r4, hvB1_r5, hkB1_01, hkB1_02, hkB1_03, hkB1_04, hkB1_05, hkB1_06, hzB1, hfrB1⟩,
    ⟨h01_pos, hp2_l, hl01, hk1_01⟩, ⟨hp5_l, hl02, hk1_02⟩, ⟨hp8_l, hl03, hk1_03⟩,
    ⟨hp11_l, hl04, hk1_04⟩, ⟨hp13_l, hl05, hk1_05⟩, ⟨hp14_l, hl06, hk1_06⟩,
    ⟨hp15_l, hl_r1_1, hl_r2_2, hl_r4_2⟩, hCB1⟩ :=
    interpFwdR34_B1 y3_0 L.r0Hi L.r6Hi L.r1 L.r2 L.r3 L.r4 L.r5 pool
      r2_1 r2_2 r1_1 w1 z1 z2 z3 p1 p2 p3 p4 p5 p7 p8 p9 p10 p11 p12 p13 p14 p15
      q01 q02 q03b q04 q05 q06 k01 k02 k03 k04 k05 k06
      (nodup_of_count_le_local hnd fun w => by have := hLw w; simp only [List.count_append] at *; omega)
      hr0_l hr6_l hr1_l hr2_l hr3_l hr4_l hr5_l (by omega)
      he_r2_1 h01 he_r2_2 hrp4 h02 ha03 h03 hrp9 ha04 h04 hrp12 h05 h06 he_r1_1
      y0r y1 y2 y3 hy0r hy1 hy2 hy3 F s0 mB1 hy3_0 hv0 hv1 hv2 hv3 hv4 hv5 hv6 hpool0
  rw [hrB1]
  change ∀ w, r1_1.count w + r2_2.count w + L.r3.count w + r4_2.count w + L.r5.count w + (keptWires k01).count w + (keptWires k02).count w +
    (keptWires k03).count w + (keptWires k04).count w + (keptWires k05).count w + (keptWires k06).count w +
    p15.count w = L.r1.count w + L.r2.count w + L.r3.count w + L.r4.count w + L.r5.count w + pool.count w at hCB1
  have hfrB1_in : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ L.r0Hi ++ L.r6Hi).count w) →
      ∀ q ∈ sub, sB1.basis q = s0.basis q := fun sub hle q hq =>
    hfrB1 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hle u; have := hLw u; simp only [List.count_append] at *; omega) hq)
  -- B2
  obtain ⟨⟨sB2, hrB2, hphB2, hvB2_r3, hbB2_132, hvB2_r5, hkB2_07, hkB2_08, hkB2_09, hkB2_10, hkB2_11, hzB2, hfrB2⟩,
    ⟨hp16_l, hl07, hk1_07⟩, ⟨hp18_l, hl08, hk1_08⟩, ⟨hp22_l, hl09, hk1_09⟩,
    ⟨hp24_l, hl10, hk1_10⟩, ⟨hp26_l, hl11, hk1_11⟩, ⟨hp28_l, hl_r3_132⟩, hCB2⟩ :=
    interpFwdR34_B2 y3_0 L.r0Hi L.r6Hi L.r3 r1_1 r4_2 L.r5 p15
      r3_1 r3_2 r3_3 z4 p16 p17 p18 p19 p22 p23 p24 p25 p26 p27 p28
      q07 q08 q09 q10 q11 k07 k08 k09 k10 k11
      (nodup_of_count_le_local hnd fun w => by have := hLw w; have := hCB1 w; simp only [List.count_append] at *; omega)
      hr0_l hr6_l hr3_l hl_r1_1 hl_r4_2 hr5_l (by omega)
      h07 ha08 h08 hrp19 h09 he_r3_1 h10 he_r3_2 h11 he_r3_3 hrp28
      y0r y1 y2 y3 hy0r hy1 hy2 hy3 sB1 mB2
      (by rw [hfrB1_in [y3_0] (fun u => by simp only [List.count_append]; omega) y3_0 (by simp), hy3_0])
      ((regValue_congr L.r0Hi _ _ (hfrB1_in L.r0Hi (fun u => by simp only [List.count_append]; omega))).trans hv0)
      ((regValue_congr L.r6Hi _ _ (hfrB1_in L.r6Hi (fun u => by simp only [List.count_append]; omega))).trans hv6)
      hvB1_r3 hvB1_r1 hvB1_r4 hvB1_r5 hzB1
  rw [hrB2]
  change r3_132.length = 132 at hl_r3_132
  change ∀ w, r3_132.count w + [b132].count w + L.r5.count w +
    (keptWires k07).count w + (keptWires k08).count w + (keptWires k09).count w +
    (keptWires k10).count w + (keptWires k11).count w + p28.count w =
    L.r3.count w + L.r5.count w + p15.count w at hCB2
  have hfrB2_in : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ L.r0Hi ++ L.r6Hi ++ r1_1 ++ r2_2 ++ r4_2 ++ keptWires k01 ++ keptWires k02 ++ keptWires k03 ++ keptWires k04 ++ keptWires k05 ++ keptWires k06).count w) →
      ∀ q ∈ sub, sB2.basis q = sB1.basis q := fun sub hle q hq =>
    hfrB2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hle u; have := hLw u; have := hCB1 u; simp only [List.count_append] at *; omega) hq)
  -- B3
  obtain ⟨⟨sB3, hrB3, hphB3, hvB3_r3, hbB3_130, hvB3_r1, hvB3_r5, hkB3_12, hkB3_13, hkB3_14, hkB3_15, hkB3_16, hzB3, hfrB3⟩,
    ⟨hp29_l, hl12, hk1_12⟩, ⟨hp31_l, hl13, hk1_13⟩, ⟨hp34_l, hl14, hk1_14⟩,
    ⟨hp37_l, hl15, hk1_15⟩, ⟨hp41_l, hl16, hk1_16⟩, ⟨hp42_l, hl_r3_131, hl_r1_2, hl_r5_3⟩, hCB3⟩ :=
    interpFwdR34_B3 y3_0 L.r0Hi L.r6Hi r3_132 b132 r1_1 L.r5 p28
      r1_2 r5_1 r5_2 r5_3 z7 w1c z8 z9 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 p42
      q12a q13 q14 q15b q16 k12 k13 k14 k15 k16
      (nodup_of_count_le_local hnd fun w => by have := hLw w; have := hCB1 w; have := hCB2 w; simp only [List.count_append] at *; omega)
      hr0_l hr6_l hl_r3_132 hl_r1_1 hr5_l (by omega)
      h12 hrp30 h13 he_r1_2 ha14 h14 hrp35 ha15 h15 hrp38 he_r5_1 he_r5_2 h16 he_r5_3
      y0r y1 y2 y3 hy0r hy1 hy2 hy3 sB2 mB3
      (by rw [hfrB2_in [y3_0] (fun u => by simp only [List.count_append]; omega) y3_0 (by simp),
              hfrB1_in [y3_0] (fun u => by simp only [List.count_append]; omega) y3_0 (by simp), hy3_0])
      ((regValue_congr L.r0Hi _ _ (fun q hq =>
        (hfrB2_in L.r0Hi (fun u => by simp only [List.count_append]; omega) q hq).trans
        (hfrB1_in L.r0Hi (fun u => by simp only [List.count_append]; omega) q hq))).trans hv0)
      ((regValue_congr L.r6Hi _ _ (fun q hq =>
        (hfrB2_in L.r6Hi (fun u => by simp only [List.count_append]; omega) q hq).trans
        (hfrB1_in L.r6Hi (fun u => by simp only [List.count_append]; omega) q hq))).trans hv6)
      hvB2_r3 hbB2_132
      ((regValue_congr r1_1 _ _ (hfrB2_in r1_1 (fun u => by simp only [List.count_append]; omega))).trans hvB1_r1)
      hvB2_r5 hzB2
  rw [hrB3]
  change r3_131.length = 131 at hl_r3_131
  change ∀ w, r3_131.count w + r1_2.count w + r5_3.count w +
    (keptWires k12).count w + (keptWires k13).count w + (keptWires k14).count w +
    (keptWires k15).count w + (keptWires k16).count w + p42.count w =
    r3_132.count w + [b132].count w + r1_1.count w + L.r5.count w + p28.count w at hCB3
  have hfrB3_in : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ L.r0Hi ++ L.r6Hi ++ r2_2 ++ r4_2 ++ keptWires k01 ++ keptWires k02 ++ keptWires k03 ++ keptWires k04 ++ keptWires k05 ++ keptWires k06 ++ keptWires k07 ++ keptWires k08 ++ keptWires k09 ++ keptWires k10 ++ keptWires k11).count w) →
      ∀ q ∈ sub, sB3.basis q = sB2.basis q := fun sub hle q hq =>
    hfrB3 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hle u; have := hLw u; have := hCB1 u; have := hCB2 u; simp only [List.count_append] at *; omega) hq)
  -- B4: REUSE public W4_Toom4_L2.interpFwdL2_B4 VERBATIM!
  obtain ⟨⟨sB4, hrB4, hphB4, hvB4_r2, hvB4_r5, hvB4_r4, hkB4_17, hkB4_18, hkB4_19, hkB4_20, hkB4_21, hzB4, hfrB4⟩,
    hp43_l, hl17, hk1_17, hp45_l, hl18, hk1_18, h19_pos, hp48_l, hl19, hk1_19,
    hp51_l, hl20, hk1_20, hp53_l, hl21, hk1_21, hp55_l, hl_r2_3, hl_r5_8, hl_r4_4, hCB4⟩ :=
    W4_Toom4_L2.interpFwdL2_B4 y3_0 L.r0Hi L.r6Hi r5_3 r2_2 r4_2 p42
      r2_3 r5_4 r5_5 r5_6 r5_7 r5_8 r4_3 r4_4 p43 p44 p45 p46 p47 p48 p49 p50 p51 p52 p53 p54 p55
      q17 q18 q19 q20 q21 k17 k18 k19 k20 k21
      (nodup_of_count_le_local hnd fun w => by have := hLw w; have := hCB1 w; have := hCB2 w; have := hCB3 w; simp only [List.count_append] at *; omega)
      hr0_l hr6_l hl_r5_3 hl_r2_2 hl_r4_2 (by omega)
      h17 he_r2_3 h18 he_r5_4 he_r5_5 h19 he_r5_6 he_r5_7 h20 he_r5_8 h21 he_r4_3 he_r4_4
      y0r y1 y2 y3 hy3 F sB3 mB4
      (by rw [hfrB3_in [y3_0] (fun u => by simp only [List.count_append]; omega) y3_0 (by simp),
              hfrB2_in [y3_0] (fun u => by simp only [List.count_append]; omega) y3_0 (by simp),
              hfrB1_in [y3_0] (fun u => by simp only [List.count_append]; omega) y3_0 (by simp), hy3_0])
      ((regValue_congr L.r0Hi _ _ (fun q hq =>
        (hfrB3_in L.r0Hi (fun u => by simp only [List.count_append]; omega) q hq).trans
        ((hfrB2_in L.r0Hi (fun u => by simp only [List.count_append]; omega) q hq).trans
         (hfrB1_in L.r0Hi (fun u => by simp only [List.count_append]; omega) q hq)))).trans hv0)
      ((regValue_congr L.r6Hi _ _ (fun q hq =>
        (hfrB3_in L.r6Hi (fun u => by simp only [List.count_append]; omega) q hq).trans
        ((hfrB2_in L.r6Hi (fun u => by simp only [List.count_append]; omega) q hq).trans
         (hfrB1_in L.r6Hi (fun u => by simp only [List.count_append]; omega) q hq)))).trans hv6)
      hvB3_r5
      ((regValue_congr r2_2 _ _ (fun q hq =>
        (hfrB3_in r2_2 (fun u => by simp only [List.count_append]; omega) q hq).trans
        (hfrB2_in r2_2 (fun u => by simp only [List.count_append]; omega) q hq))).trans hvB1_r2)
      ((regValue_congr r4_2 _ _ (fun q hq =>
        (hfrB3_in r4_2 (fun u => by simp only [List.count_append]; omega) q hq).trans
        (hfrB2_in r4_2 (fun u => by simp only [List.count_append]; omega) q hq))).trans hvB1_r4)
      hzB3
  rw [hrB4]
  have hfrB4_in : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ L.r0Hi ++ L.r6Hi ++ r3_131 ++ r1_2 ++ keptWires k01 ++ keptWires k02 ++ keptWires k03 ++ keptWires k04 ++ keptWires k05 ++ keptWires k06 ++ keptWires k07 ++ keptWires k08 ++ keptWires k09 ++ keptWires k10 ++ keptWires k11 ++ keptWires k12 ++ keptWires k13 ++ keptWires k14 ++ keptWires k15 ++ keptWires k16).count w) →
      ∀ q ∈ sub, sB4.basis q = sB3.basis q := fun sub hle q hq =>
    hfrB4 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hle u; have := hLw u; have := hCB1 u; have := hCB2 u; have := hCB3 u; simp only [List.count_append] at *; omega) hq)
  have hfr432 : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ L.r0Hi ++ L.r6Hi ++ keptWires k01 ++ keptWires k02 ++ keptWires k03 ++ keptWires k04 ++ keptWires k05 ++ keptWires k06 ++ keptWires k07 ++ keptWires k08 ++ keptWires k09 ++ keptWires k10 ++ keptWires k11).count w) →
      ∀ q ∈ sub, sB4.basis q = sB2.basis q := fun sub hle q hq =>
    (hfrB4_in sub (fun u => by have := hle u; simp only [List.count_append] at *; omega) q hq).trans
    (hfrB3_in sub (fun u => by have := hle u; simp only [List.count_append] at *; omega) q hq)
  refine ⟨⟨hr0_l, hl_r4_4, hl_r1_2, hl_r2_3, hl_r3_131, hl_r5_8, hr6_l⟩,
    by omega,
    List.perm_iff_count.mpr (fun w => by
      have := hCB1 w; have := hCB2 w; have := hCB3 w; have := hCB4 w
      simp only [W4_Toom4_Sem7a.interpRegsWires, interpKeptWiresR34, W4_Toom4_Sem7a.leafRegsWires, List.count_append] at *; omega),
    by rw [hphB4, hphB3, hphB2, hphB1],
    ⟨(regValue_congr L.r0Hi _ _ (fun q hq =>
       (hfr432 L.r0Hi (fun u => by simp only [List.count_append]; omega) q hq).trans
       ((hfrB2_in L.r0Hi (fun u => by simp only [List.count_append]; omega) q hq).trans
        (hfrB1_in L.r0Hi (fun u => by simp only [List.count_append]; omega) q hq)))).trans hv0,
     hvB4_r4,
     (regValue_congr r1_2 _ _ (hfrB4_in r1_2 (fun u => by simp only [List.count_append]; omega))).trans hvB3_r1,
     hvB4_r2,
     (regValue_congr r3_131 _ _ (hfrB4_in r3_131 (fun u => by simp only [List.count_append]; omega))).trans hvB3_r3,
     by rw [hfrB4_in [(r3_131.drop 130).headD 0] (fun u => by
            have := List.count_pos_iff.mpr (headD_drop_mem r3_131 130 (by omega))
            simp only [List.count_append, List.count_cons, List.count_nil]
            by_cases he : u = (r3_131.drop 130).headD 0
            · subst he; simp only [beq_self_eq_true, ↓reduceIte]; omega
            · rw [beq_false_of_ne (Ne.symm he)]; simp) _ (by simp), hbB3_130],
     hvB4_r5,
     (regValue_congr L.r6Hi _ _ (fun q hq =>
       (hfr432 L.r6Hi (fun u => by simp only [List.count_append]; omega) q hq).trans
       ((hfrB2_in L.r6Hi (fun u => by simp only [List.count_append]; omega) q hq).trans
        (hfrB1_in L.r6Hi (fun u => by simp only [List.count_append]; omega) q hq)))).trans hv6⟩,
    hzB4,
    ⟨⟨p2.length, p5.length, p8.length, p11.length, p13.length, p14.length, p16.length, p18.length,
      p22.length, p24.length, p26.length, p29.length, p31.length, p34.length, p37.length, p41.length,
      p43.length, p45.length, p48.length, p51.length, p53.length⟩,
     ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
      by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
      by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩,
     ⟨hl01, hl02, hl03, hl04, hl05, hl06, hl07, hl08, hl09, hl10, hl11,
      hl12, hl13, hl14, hl15, hl16, hl17, hl18, hl19, hl20, hl21⟩,
     ⟨hkB1_01.congr (fun q hq => (hfr432 _ (fun u => by simp only [List.count_append]; omega) q hq).trans (hfrB2_in _ (fun u => by simp only [List.count_append]; omega) q hq)),
      hkB1_02.congr (fun q hq => (hfr432 _ (fun u => by simp only [List.count_append]; omega) q hq).trans (hfrB2_in _ (fun u => by simp only [List.count_append]; omega) q hq)),
      hkB1_03.congr (fun q hq => (hfr432 _ (fun u => by simp only [List.count_append]; omega) q hq).trans (hfrB2_in _ (fun u => by simp only [List.count_append]; omega) q hq)),
      hkB1_04.congr (fun q hq => (hfr432 _ (fun u => by simp only [List.count_append]; omega) q hq).trans (hfrB2_in _ (fun u => by simp only [List.count_append]; omega) q hq)),
      hkB1_05.congr (fun q hq => (hfr432 _ (fun u => by simp only [List.count_append]; omega) q hq).trans (hfrB2_in _ (fun u => by simp only [List.count_append]; omega) q hq)),
      hkB1_06.congr (fun q hq => (hfr432 _ (fun u => by simp only [List.count_append]; omega) q hq).trans (hfrB2_in _ (fun u => by simp only [List.count_append]; omega) q hq)),
      hkB2_07.congr (hfr432 _ (fun u => by simp only [List.count_append]; omega)),
      hkB2_08.congr (hfr432 _ (fun u => by simp only [List.count_append]; omega)),
      hkB2_09.congr (hfr432 _ (fun u => by simp only [List.count_append]; omega)),
      hkB2_10.congr (hfr432 _ (fun u => by simp only [List.count_append]; omega)),
      hkB2_11.congr (hfr432 _ (fun u => by simp only [List.count_append]; omega)),
      hkB3_12.congr (fun q hq => (hfrB4_in _ (fun u => by simp only [List.count_append]; omega) q hq).symm),
      hkB3_13.congr (hfrB4_in _ (fun u => by simp only [List.count_append]; omega)),
      hkB3_14.congr (hfrB4_in _ (fun u => by simp only [List.count_append]; omega)),
      hkB3_15.congr (hfrB4_in _ (fun u => by simp only [List.count_append]; omega)),
      hkB3_16.congr (fun q hq => (hfrB4_in _ (fun u => by simp only [List.count_append]; omega) q hq).symm),
      hkB4_17, hkB4_18, hkB4_19, hkB4_20, hkB4_21⟩⟩,
    fun q hq => by
      have hq1 : q ∉ L.r1 ++ L.r2 ++ L.r3 ++ L.r4 ++ L.r5 ++ pool :=
        fun hm => hq (List.count_pos_iff.mp (by have := List.count_pos_iff.mpr hm; have := hLw q; simp only [List.count_append] at *; omega))
      have hq2 : q ∉ L.r3 ++ L.r5 ++ p15 :=
        fun hm => hq (List.count_pos_iff.mp (by have := List.count_pos_iff.mpr hm; have := hLw q; have := hCB1 q; simp only [List.count_append] at *; omega))
      have hq3 : q ∉ r3_132 ++ [b132] ++ r1_1 ++ L.r5 ++ p28 :=
        fun hm => hq (List.count_pos_iff.mp (by have := List.count_pos_iff.mpr hm; have := hLw q; have := hCB1 q; have := hCB2 q; simp only [List.count_append] at *; omega))
      have hq4 : q ∉ r5_3 ++ r2_2 ++ r4_2 ++ p42 :=
        fun hm => hq (List.count_pos_iff.mp (by have := List.count_pos_iff.mpr hm; have := hLw q; have := hCB1 q; have := hCB2 q; have := hCB3 q; simp only [List.count_append] at *; omega))
      rw [hfrB4 q hq4, hfrB3 q hq3, hfrB2 q hq2, hfrB1 q hq1]⟩

end InterpR34Sem

end ECDSAAdd.Entrant.OptSquareR34

end Consolidated_OptSquareR34Part4

-- ===== Consolidated OptSquareR34Part5 =====
section Consolidated_OptSquareR34Part5

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.OptSquareR34

open ECDSAAdd ECDSAAdd.Secp256k1 ECDSAAdd.Arithmetic ECDSAAdd.Entrant
open W4_Toom4_Square W4_Toom4_Sem W4_Toom4_Arith7 W4_Toom4_Sem7a

theorem count_mem_of_le {α : Type} [DecidableEq α] {l₁ l₂ : List α} {x : α}
    (hle : ∀ u, l₁.count u ≤ l₂.count u) (hm : x ∈ l₁) : x ∈ l₂ :=
  List.count_pos_iff.mp (by have := List.count_pos_iff.mpr hm; have := hle x; omega)

section InterpR34Sem

attribute [local irreducible]
  alloc alloc1 alloc2 alloc3 release release1
  grow shrinkTop rshiftRelease lshiftAlloc
  addKBC addKBCRev subKBC subKBCRev rsubKBC rsubKBCRev
  exactDiv3KBC exactMul3KBC exactDiv9KBC exactMul9KBC exactDiv15KBC exactMul15KBC
  ECDSAAdd.run

theorem revR34_B3
    (y3_0 : Wire) (r0Hi r6Hi r3_131 r1 r5_5 : List Wire) (k12 k13 k14 k15 k16 : List BankEntry) (p13 : Pool)
    (r5_6 r5_7 r5_8 r1_1 : List Wire) (w1 z1 z2 z3 b131 b132 : Wire)
    (p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 : Pool)
    (q16 q15b q14 q13 q12a : Program)
    (hnd : ([y3_0] ++ r0Hi ++ r6Hi ++ r3_131 ++ r1 ++ r5_5 ++ keptWires k12 ++ keptWires k13 ++ keptWires k14 ++ keptWires k15 ++ keptWires k16 ++ p13).Nodup)
    (hr0 : r0Hi.length = 125) (hr6 : r6Hi.length = 126)
    (hr3_131 : r3_131.length = 131) (hr1 : r1.length = 130) (hr5_5 : r5_5.length = 129)
    (a11 a12 a13 a14 a15 a16 : Nat)
    (hl12 : KbcLayout 1 132 a12 k12) (hl13 : KbcLayout 0 131 a13 k13)
    (hl14 : KbcLayout 0 136 a14 k14) (hl15 : KbcLayout 0 130 a15 k15) (hl16 : KbcLayout 3 133 a16 k16)
    (hp13_l : p13.length = a16 + 4) (hp15_l : p15.length = a15 + 6)
    (hp20_l : p20.length = a14 + 1) (hp23_l : p23.length = a13 + 1)
    (hp25_l : p25.length = a12 + 2) (hp27_l : p27.length = a11 + 2)
    (he_p14 : grow r5_5 4 p13 = (r5_6, p14))
    (he_p15 : exactMul9KBC r5_6 k16 p14 = (q16, p15))
    (he_p16 : grow r5_6 1 p15 = (r5_7, p16))
    (he_p17 : lshiftAlloc r5_7 2 p16 = (r5_8, p17))
    (he_p18 : alloc3 p17 = (w1, z1, z2, p18))
    (he_p19 : subKBCRev (w1 :: z1 :: z2 :: r0Hi) (r5_8.drop 6) k15 none none p18 = (q15b, p19))
    (he_p20 : release [w1, z1, z2] p19 = p20)
    (he_p21 : alloc1 p20 = (z3, p21))
    (he_p22 : subKBCRev (y3_0 :: z3 :: r6Hi) r5_8 k14 none none p21 = (q14, p22))
    (he_p23 : release1 z3 p22 = p23)
    (he_p24 : grow r1 1 p23 = (r1_1, p24))
    (he_p25 : addKBCRev r3_131 r1_1 k13 none none p24 = (q13, p25))
    (he_p26 : alloc2 p25 = (b131, b132, p26))
    (he_p27 : exactMul3KBC (r3_131 ++ [b131]) k12 p26 = (q12a, p27))
    (y0r y1 y2 y3 : Nat) (hy0r : y0r < 2 ^ 63) (hy1 : y1 < 2 ^ 64) (hy2 : y2 < 2 ^ 64) (hy3 : y3 < 2 ^ 64)
    (s0 : State) (m : List Bool)
    (hy3_0 : (s0.basis y3_0).toNat = y3 % 2)
    (hv0 : regValue r0Hi s0.basis = (y0r * y0r + y0r) / 2)
    (hv6 : regValue r6Hi s0.basis = (y3 * y3) / 4)
    (hv3_131 : regValue r3_131 s0.basis = ivR34_nc4_131 y1 y2 y3)
    (hb130 : s0.basis ((r3_131.drop 130).headD 0) = decide (0 < iv_c4 y1 y2 y3))
    (hv1 : regValue r1 s0.basis = iv_c2 y0r y1 y2)
    (hv5 : regValue r5_5 s0.basis = W4_Toom4_L2.ivL2_s y0r y1 y2 y3 / 2)
    (hk12 : Div2kp1Kept 1 (ivR34_nc4_132 y1 y2 y3) k12 s0.basis)
    (hk13 : AddKbcKept (ivR34_nc4_131 y1 y2 y3) (W4_Toom4_L2.ivL2_e1 y0r y1 y2 y3) false k13 s0.basis)
    (hk14 : SubKbcKept (iv_c6 y3) (W4_Toom4_L2.ivL2_r10 y0r y1 y2 y3) false k14 s0.basis)
    (hk15 : SubKbcKept (iv_c0 y0r) (W4_Toom4_L2.ivL2_r14 y0r y1 y2 y3 / 2 ^ 6) false k15 s0.basis)
    (hk16 : Div2kp1Kept 3 (W4_Toom4_L2.ivL2_s y0r y1 y2 y3 / 2) k16 s0.basis)
    (hz_p13 : AllZero p13 s0.basis) :
    let b130 := (r3_131.drop 130).headD 0
    let r3_132 := r3_131 ++ [b131]
    ∃ out : State,
      run (q16 ++ ([.X w1] ++ q15b ++ [.X w1]) ++ q14 ++ q13 ++ [.CX b130 b131, .CX b131 b132] ++ q12a) m s0 = out ∧
      out.phase = s0.phase ∧
      regValue r3_132 out.basis = ivR34_n3c4 y1 y2 y3 % 2 ^ 132 ∧
      out.basis b132 = decide (0 < iv_c4 y1 y2 y3) ∧
      regValue r1_1 out.basis = W4_Toom4_L2.ivL2_e1 y0r y1 y2 y3 ∧
      regValue r5_8 out.basis = W4_Toom4_L2.ivL2_r10 y0r y1 y2 y3 ∧
      AllZero p27 out.basis ∧
      r3_132.length = 132 ∧ r1_1.length = 131 ∧ r5_8.length = 136 ∧
      (∀ w, r3_132.count w + [b132].count w + r1_1.count w + r5_8.count w + p27.count w =
        r3_131.count w + r1.count w + r5_5.count w + (keptWires k12).count w +
        (keptWires k13).count w + (keptWires k14).count w + (keptWires k15).count w +
        (keptWires k16).count w + p13.count w) ∧
      ∀ q, q ∉ r3_131 ++ r1 ++ r5_5 ++ keptWires k12 ++ keptWires k13 ++ keptWires k14 ++ keptWires k15 ++ keptWires k16 ++ p13 →
        out.basis q = s0.basis q := by
  intro b130 r3_132
  -- Pull arithmetic facts lazily so `omega` never scans large conjunctive facts (F, R34, revL2_ops).
  obtain ⟨mx5, m12, hr⟩ := run_append2 _ _ m s0; rw [hr]; clear hr
  obtain ⟨mx4, mcx, hr⟩ := run_append2 _ _ mx5 s0; rw [hr]; clear hr
  obtain ⟨mx3, m13, hr⟩ := run_append2 _ _ mx4 s0; rw [hr]; clear hr
  obtain ⟨mx2, m14, hr⟩ := run_append2 _ _ mx3 s0; rw [hr]; clear hr
  obtain ⟨m16, m15, hr⟩ := run_append2 _ _ mx2 s0; rw [hr]; clear hr
  -- rev16: grow 4; exactMul9KBC
  have hP14 := grow_perm r5_5 4 p13 (by omega); rw [he_p14] at hP14; dsimp only at hP14
  have hl_r5_6 : r5_6.length = 133 := by omega
  have hpl_p14 : p14.length = a16 := by omega
  obtain ⟨hv_r5_6, hz_p14⟩ := grow_val_allZero he_p14 (by omega) hz_p13
  have hC14 : ∀ w, r5_6.count w + p14.count w = r5_5.count w + p13.count w := fun w => by
    have := hP14.2.2.count_eq (a := w); simp only [List.count_append] at *; omega
  have ho16 := exactMul9KBC_spec r5_6 k16 p14
    (nodup_of_count_le_local hnd fun w => by have := hC14 w; simp only [List.count_append]; omega)
    (by omega) a16 (by rw [hl_r5_6]; exact hl16) (by omega) s0 m16 hz_p14 (by rw [hv_r5_6, hv5]; exact hk16)
  rw [he_p15] at ho16; dsimp only at ho16
  generalize hs1e : run q16 m16 s0 = s1 at *
  have hs1_r5_6 : regValue r5_6 s1.basis = 9 * (W4_Toom4_L2.ivL2_s y0r y1 y2 y3 / 2) := by
    have F16a := (W4_Toom4_L2.revL2_ops y0r y1 y2 y3 hy0r hy1 hy2 hy3).2.2.1.2.2.2.2.2.2
    rw [ho16.2.1, hl_r5_6, hv_r5_6, hv5, Nat.mod_eq_of_lt F16a]
  have hC15 : ∀ w, r5_6.count w + p15.count w = r5_5.count w + (keptWires k16).count w + p13.count w := fun w => by
    have := hC14 w; have := ho16.2.2.2.1.count_eq (a := w); simp only [List.count_append] at *; omega
  have hs1_p15_0 : AllZero p15 s1.basis := fun w hw => by
    have hm := ho16.2.2.2.1.subset hw
    simp only [List.mem_append] at hm
    rcases hm with h1 | h2
    · exact ho16.2.2.1 w h1
    · rw [ho16.2.2.2.2 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hC15 u; have := ho16.2.2.2.1.count_eq (a := u); simp only [List.count_append] at *; omega) h2)]
      exact hz_p14 w h2
  have hfr1_not : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r0Hi ++ r6Hi ++ r3_131 ++ r1 ++ keptWires k12 ++ keptWires k13 ++ keptWires k14 ++ keptWires k15).count w) →
      ∀ q ∈ sub, s1.basis q = s0.basis q := fun sub hle q hq =>
    ho16.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hle u; have := hC15 u; have := ho16.2.2.2.1.count_eq (a := u); simp only [List.count_append] at *; omega) hq)
  -- rev15: grow 1; lshiftAlloc 2; alloc3; subKBCRev_r0_wrap_spec; release
  have hP16 := grow_perm r5_6 1 p15 (by omega); rw [he_p16] at hP16; dsimp only at hP16
  have hl_r5_7 : r5_7.length = 134 := by omega
  have hpl_p16 : p16.length = a15 + 5 := by omega
  obtain ⟨hv_r5_7, hs1_p16_0⟩ := grow_val_allZero he_p16 (by omega) hs1_p15_0
  have hP17 := lshiftAlloc_perm r5_7 2 p16 (by omega); rw [he_p17] at hP17; dsimp only at hP17
  have hl_r5_8 : r5_8.length = 136 := by omega
  have hpl_p17 : p17.length = a15 + 3 := by omega
  obtain ⟨hv_r5_8, hs1_p17_0⟩ := lshiftAlloc_val_allZero he_p17 (by omega) hs1_p16_0
  have hs1_r5_8 : regValue r5_8 s1.basis = W4_Toom4_L2.ivL2_r14 y0r y1 y2 y3 - 2 ^ 6 * iv_c0 y0r := by
    have F15c := (W4_Toom4_L2.revL2_ops y0r y1 y2 y3 hy0r hy1 hy2 hy3).2.2.2.1.2.2.1
    rw [hv_r5_8, hv_r5_7, hs1_r5_6]; exact F15c.symm
  have hC17 : ∀ w, r5_8.count w + p17.count w = r5_5.count w + (keptWires k16).count w + p13.count w := fun w => by
    have := hC15 w; have := hP16.2.2.count_eq (a := w); have := hP17.2.2.count_eq (a := w)
    simp only [List.count_append] at *; omega
  clear hC15
  have ha18p := alloc3_perm p17 (by omega); rw [he_p18] at ha18p; dsimp only at ha18p
  have hpl_p18 : p18.length = a15 := by omega
  have hs1_w : AllZero [w1, z1, z2] s1.basis :=
    allZero_sub_r34 (fun w => by have := ha18p.2.count_eq (a := w); simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) hs1_p17_0
  have hs1_p18_0 : AllZero p18 s1.basis :=
    allZero_sub_r34 (fun w => by have := ha18p.2.count_eq (a := w); simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) hs1_p17_0
  have hC18 : ∀ w, r5_8.count w + [w1, z1, z2].count w + p18.count w =
      r5_5.count w + (keptWires k16).count w + p13.count w := fun w => by
    have := hC17 w; have := ha18p.2.count_eq (a := w); simp only [List.count_append, List.count_cons, List.count_nil] at *; omega
  clear hC17
  have hs1_r5d6 : regValue (r5_8.drop 6) s1.basis = (W4_Toom4_L2.ivL2_r14 y0r y1 y2 y3 / 2 ^ 6 + 2 ^ 130 - iv_c0 y0r) % 2 ^ 130 := by
    rw [regValue_drop_eq, hs1_r5_8]
    have haux : ∀ a b : Nat, a < 2 ^ 136 → 2 ^ 6 * b ≤ a → (a - 2 ^ 6 * b) / 2 ^ 6 = (a / 2 ^ 6 + 2 ^ 130 - b) % 2 ^ 130 := fun a b ha hb => by omega
    have hO := (W4_Toom4_L2.revL2_ops y0r y1 y2 y3 hy0r hy1 hy2 hy3).2.2.2.1
    exact haux _ _ hO.1 hO.2.1
  have hnd15 : (w1 :: z1 :: z2 :: r0Hi ++ r5_8.drop 6 ++ keptWires k15 ++ p18).Nodup :=
    nodup_of_count_le_local hnd fun w => by
      have := hC18 w; have := W4_Toom4_Sem.count_drop_le r5_8 6 w; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega
  have hs1_r0 : regValue r0Hi s1.basis = (y0r * y0r + y0r) / 2 :=
    (regValue_congr r0Hi _ _ (hfr1_not r0Hi (fun u => by simp only [List.count_append]; omega))).trans hv0
  have ho15 := subKBCRev_r0_wrap_spec w1 z1 z2 r0Hi (r5_8.drop 6) k15 p18 hnd15 (by simp; omega) (by simp; omega)
    a15 (by simp [hl_r5_8]; exact hl15) (by omega) y0r (W4_Toom4_L2.ivL2_r14 y0r y1 y2 y3 / 2 ^ 6) hy0r
    (by have hr14 := (W4_Toom4_L2.revL2_ops y0r y1 y2 y3 hy0r hy1 hy2 hy3).2.2.2.1.1; simp only [List.length_drop, hl_r5_8]; omega) s1 m15
    (hs1_w w1 (by simp)) (hs1_w z1 (by simp)) (hs1_w z2 (by simp)) hs1_r0
    (by simpa [show (r5_8.drop 6).length = 130 by simp [hl_r5_8]] using hs1_r5d6)
    (hk15.congr (hfr1_not _ (fun u => by simp only [List.count_append]; omega))) hs1_p18_0
  rw [he_p19] at ho15; dsimp only at ho15
  generalize hs2e : run ([.X w1] ++ q15b ++ [.X w1]) m15 s1 = s2 at *
  have hrel20 := release_perm [w1, z1, z2] p19; rw [he_p20] at hrel20
  have hC20 : ∀ w, r5_8.count w + p20.count w =
      r5_5.count w + (keptWires k15).count w + (keptWires k16).count w + p13.count w := fun w => by
    have := hC18 w; have := ho15.2.2.2.1.count_eq (a := w); have := hrel20.2.count_eq (a := w)
    simp only [List.count_append, List.count_cons, List.count_nil] at *; omega
  have hs2_r5_8 : regValue r5_8 s2.basis = W4_Toom4_L2.ivL2_r14 y0r y1 y2 y3 := by
    rw [regValue_drop_take_split r5_8 6 s2.basis,
        regValue_congr (r5_8.take 6) _ _ (fun q hq => ho15.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := hC18 u; have := count_take_drop_eq r5_8 6 u; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) hq)),
        ho15.2.1]
    have hlo : regValue (r5_8.take 6) s1.basis = W4_Toom4_L2.ivL2_r14 y0r y1 y2 y3 % 2 ^ 6 := by
      have hsp := regValue_drop_take_split r5_8 6 s1.basis
      have hlt : regValue (r5_8.take 6) s1.basis < 2 ^ 6 := by
        have := regValue_lt (r5_8.take 6) s1.basis; rw [List.length_take, Nat.min_eq_left (by omega)] at this; exact this
      rw [hs1_r5_8] at hsp; have := (W4_Toom4_L2.revL2_ops y0r y1 y2 y3 hy0r hy1 hy2 hy3).2.2.2.1.2.1; omega
    rw [hlo]; omega
  have hs2_p20_0 : AllZero p20 s2.basis :=
    allZero_release_r34 he_p20
      (fun w hw => (ho15.2.2.2.2 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hC20 u; have := hrel20.2.count_eq (a := u); have := ho15.2.2.2.1.count_eq (a := u)
        have := W4_Toom4_Sem.count_drop_le r5_8 6 u; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) hw)).trans (hs1_w w hw))
      (fun w hw => by
        have hm := ho15.2.2.2.1.subset hw
        simp only [List.mem_append] at hm
        rcases hm with h1 | h2
        · exact ho15.2.2.1 w h1
        · rw [ho15.2.2.2.2 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
            have := hC20 u; have := hrel20.2.count_eq (a := u); have := ho15.2.2.2.1.count_eq (a := u)
            have := W4_Toom4_Sem.count_drop_le r5_8 6 u; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) h2)]
          exact hs1_p18_0 w h2)
  have hfr2_not : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r0Hi ++ r6Hi ++ r3_131 ++ r1 ++ keptWires k12 ++ keptWires k13 ++ keptWires k14).count w) →
      ∀ q ∈ sub, s2.basis q = s1.basis q := fun sub hle q hq =>
    ho15.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hle u; have := hC18 u; have := W4_Toom4_Sem.count_drop_le r5_8 6 u; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) hq)
  -- rev14: alloc1; subKBCRev; release1
  have ha21p := alloc1_perm p20 (by omega); rw [he_p21] at ha21p; dsimp only at ha21p
  have hpl_p21 : p21.length = a14 := by omega
  have hs2_z3 : s2.basis z3 = false := hs2_p20_0 z3 (ha21p.2.subset (by simp))
  have hs2_p21_0 : AllZero p21 s2.basis := fun w hw => hs2_p20_0 w (ha21p.2.subset (by simp [hw]))
  have hC21 : ∀ w, r5_8.count w + [z3].count w + p21.count w =
      r5_5.count w + (keptWires k15).count w + (keptWires k16).count w + p13.count w := fun w => by
    have := hC20 w; have := ha21p.2.count_eq (a := w); simp only [List.count_append, List.count_cons, List.count_nil] at *; omega
  clear hC20
  have hs2_c6 : regValue (y3_0 :: z3 :: r6Hi) s2.basis = iv_c6 y3 := by
    rw [regValue_cons_eq, regValue_cons_eq,
        hfr2_not [y3_0] (fun u => by simp only [List.count_append]; omega) y3_0 (by simp),
        hfr1_not [y3_0] (fun u => by simp only [List.count_append]; omega) y3_0 (by simp), hy3_0,
        hs2_z3, Bool.toNat_false, Nat.zero_add,
        regValue_congr r6Hi _ _ (fun q hq =>
          (hfr2_not r6Hi (fun u => by simp only [List.count_append]; omega) q hq).trans
          (hfr1_not r6Hi (fun u => by simp only [List.count_append]; omega) q hq)), hv6]
    exact c6_val_eq y3
  have hnd14 : (y3_0 :: z3 :: r6Hi ++ r5_8 ++ W4_Toom4_Sem.optL none ++ W4_Toom4_Sem.optL none ++ keptWires k14 ++ p21).Nodup :=
    nodup_of_count_le_local hnd fun w => by
      have := hC21 w; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega
  have ho14 := subKBCRev_spec (y3_0 :: z3 :: r6Hi) r5_8 k14 none none p21 hnd14 (by omega) (by simp; omega)
    a14 (by rw [hl_r5_8]; exact hl14) (by omega) (iv_c6 y3) (W4_Toom4_L2.ivL2_r10 y0r y1 y2 y3) false
    (by rw [hl_r5_8]; exact (W4_Toom4_L2.revL2_ops y0r y1 y2 y3 hy0r hy1 hy2 hy3).2.2.2.1.2.2.2.2.1) s2 m14 hs2_p21_0 hs2_c6
    (by rw [hl_r5_8, hs2_r5_8, Bool.toNat_false, Nat.add_zero]; have hO := (W4_Toom4_L2.revL2_ops y0r y1 y2 y3 hy0r hy1 hy2 hy3).2.2.2.1.2.2.2; have := hO.1; have := hO.2.1; have := hO.2.2.1; omega)
    rfl (hk14.congr (fun q hq => (hfr2_not _ (fun u => by simp only [List.count_append]; omega) q hq).trans
      (hfr1_not _ (fun u => by simp only [List.count_append]; omega) q hq)))
  rw [he_p22] at ho14; dsimp only at ho14
  generalize hs3e : run q14 m14 s2 = s3 at *
  have hrel23 := release1_perm z3 p22; rw [he_p23] at hrel23
  have hC23 : ∀ w, r5_8.count w + p23.count w =
      r5_5.count w + (keptWires k14).count w + (keptWires k15).count w + (keptWires k16).count w + p13.count w := fun w => by
    have := hC21 w; have := ho14.2.2.2.2.1.count_eq (a := w); have := hrel23.2.count_eq (a := w)
    simp only [List.count_append, List.count_cons, List.count_nil] at *; omega
  have hs3_p23_0 : AllZero p23 s3.basis :=
    allZero_release1_r34 he_p23
      ((ho14.2.2.2.2.2 z3 (W4_Toom4_Sem7a.not_mem_of_nodup_add_count (sub1 := [z3]) hnd (fun u => by
        have := hC21 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega) (List.mem_cons_self))).trans hs2_z3)
      (fun w hw => by
        have hm := ho14.2.2.2.2.1.subset hw
        simp only [List.mem_append] at hm
        rcases hm with h1 | h2
        · exact ho14.2.2.2.1 w h1
        · rw [ho14.2.2.2.2.2 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
            have := hC21 u; have := hrel23.2.count_eq (a := u); have := ho14.2.2.2.2.1.count_eq (a := u)
            simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega) h2)]
          exact hs2_p21_0 w h2)
  have hfr3_not : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r0Hi ++ r6Hi ++ r3_131 ++ r1 ++ keptWires k12 ++ keptWires k13).count w) →
      ∀ q ∈ sub, s3.basis q = s2.basis q := fun sub hle q hq =>
    ho14.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hle u; have := hC21 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega) hq)
  -- rev13: grow r1 1; addKBCRev r3_131 r1_1 k13
  have hP24 := grow_perm r1 1 p23 (by omega); rw [he_p24] at hP24; dsimp only at hP24
  have hl_r1_1 : r1_1.length = 131 := by omega
  have hpl_p24 : p24.length = a13 := by omega
  obtain ⟨hv_r1_1, hs3_p24_0⟩ := grow_val_allZero he_p24 (by omega) hs3_p23_0
  have hC24 : ∀ w, r1_1.count w + r5_8.count w + p24.count w =
      r1.count w + r5_5.count w + (keptWires k14).count w + (keptWires k15).count w + (keptWires k16).count w + p13.count w := fun w => by
    have := hC23 w; have := hP24.2.2.count_eq (a := w); simp only [List.count_append] at *; omega
  clear hC23
  have hfr31 : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r0Hi ++ r6Hi ++ r3_131 ++ r1 ++ keptWires k12 ++ keptWires k13).count w) →
      ∀ q ∈ sub, s3.basis q = s0.basis q := fun sub hle q hq =>
    (hfr3_not sub hle q hq).trans ((hfr2_not sub (fun u => by have := hle u; simp only [List.count_append] at *; omega) q hq).trans
      (hfr1_not sub (fun u => by have := hle u; simp only [List.count_append] at *; omega) q hq))
  have hs3_r3 : regValue r3_131 s3.basis = ivR34_nc4_131 y1 y2 y3 :=
    (regValue_congr r3_131 _ _ (hfr31 r3_131 (fun u => by simp only [List.count_append]; omega))).trans hv3_131
  have hs3_r1_1 : regValue r1_1 s3.basis = (W4_Toom4_L2.ivL2_e1 y0r y1 y2 y3 + ivR34_nc4_131 y1 y2 y3) % 2 ^ 131 := by
    rw [hv_r1_1, regValue_congr r1 _ _ (hfr31 r1 (fun u => by simp only [List.count_append]; omega)), hv1]
    rw [Nat.add_comm]; exact (r34_arith_facts y0r y1 y2 y3 hy0r hy1 hy2 hy3).2.2.2.2.2.2.2.2.symm
  have hnd13 : (r3_131 ++ r1_1 ++ W4_Toom4_Sem.optL none ++ W4_Toom4_Sem.optL none ++ keptWires k13 ++ p24).Nodup :=
    nodup_of_count_le_local hnd fun w => by
      have := hC24 w; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at *; omega
  have ho13 := addKBCRev_spec r3_131 r1_1 k13 none none p24 hnd13 (by omega) (by omega)
    a13 (by rw [hl_r1_1]; exact hl13) (by omega) (ivR34_nc4_131 y1 y2 y3) (W4_Toom4_L2.ivL2_e1 y0r y1 y2 y3) false
    (by rw [hl_r1_1]; exact (W4_Toom4_L2.revL2_ops y0r y1 y2 y3 hy0r hy1 hy2 hy3).2.2.2.1.2.2.2.2.2.2.2.1) s3 m13 hs3_p24_0 hs3_r3
    (by rw [hl_r1_1, hs3_r1_1, Bool.toNat_false, Nat.add_zero])
    rfl (hk13.congr (hfr31 _ (fun u => by simp only [List.count_append]; omega)))
  rw [he_p25] at ho13; dsimp only at ho13
  generalize hs4e : run q13 m13 s3 = s4 at *
  have hC25 : ∀ w, r1_1.count w + r5_8.count w + p25.count w =
      r1.count w + r5_5.count w + (keptWires k13).count w + (keptWires k14).count w + (keptWires k15).count w + (keptWires k16).count w + p13.count w := fun w => by
    have := hC24 w; have := ho13.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at *; omega
  have hs4_p25_0 : AllZero p25 s4.basis := fun w hw => by
    have hm := ho13.2.2.2.2.1.subset hw
    simp only [List.mem_append] at hm
    rcases hm with h1 | h2
    · exact ho13.2.2.2.1 w h1
    · rw [ho13.2.2.2.2.2 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hC24 u; have := ho13.2.2.2.2.1.count_eq (a := u); simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at *; omega) h2)]
      exact hs3_p24_0 w h2
  have hfr4_not : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r0Hi ++ r6Hi ++ r3_131 ++ r5_8 ++ keptWires k12).count w) →
      ∀ q ∈ sub, s4.basis q = s3.basis q := fun sub hle q hq =>
    ho13.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hle u; have := hC24 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at *; omega) hq)
  -- rev12s: alloc2; CX b130 b131; CX b131 b132
  have ha26p := alloc2_perm p25 (by omega); rw [he_p26] at ha26p; dsimp only at ha26p
  have hpl_p26 : p26.length = a12 := by omega
  have hs4_b131 : s4.basis b131 = false := hs4_p25_0 b131 (ha26p.2.2.subset (by simp))
  have hs4_b132 : s4.basis b132 = false := hs4_p25_0 b132 (ha26p.2.2.subset (by simp))
  have hs4_p26_0 : AllZero p26 s4.basis := fun w hw => hs4_p25_0 w (ha26p.2.2.subset (by simp [hw]))
  have hC26 : ∀ w, r1_1.count w + r5_8.count w + [b131, b132].count w + p26.count w =
      r1.count w + r5_5.count w + (keptWires k13).count w + (keptWires k14).count w + (keptWires k15).count w + (keptWires k16).count w + p13.count w := fun w => by
    have := hC25 w; have := ha26p.2.2.count_eq (a := w); simp only [List.count_append, List.count_cons, List.count_nil] at *; omega
  clear hC25
  have hcx1 := r34_run_CX b130 b131 s4 []
  have hcx2 := r34_run_CX b131 b132 (run [.CX b130 b131] [] s4) mcx
  have hrun_cx : run [.CX b130 b131, .CX b131 b132] mcx s4 =
      run [.CX b131 b132] mcx (run [.CX b130 b131] [] s4) := by
    show run ([.CX b130 b131] ++ [.CX b131 b132]) mcx s4 = _
    rw [run_append]; simp [measurementCount]
  rw [hrun_cx]
  generalize hs4ae : run [.CX b130 b131] [] s4 = s4a at *
  generalize hs5e : run [.CX b131 b132] mcx s4a = s5 at *
  have hnd26 : (r3_131 ++ [b131, b132] ++ r1_1 ++ r5_8 ++ keptWires k12 ++ p26).Nodup :=
    nodup_of_count_le_local hnd fun w => by
      have := hC26 w; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega
  have hne_131_132 : b131 ≠ b132 := by
    have := nodup_of_count_le_local (l₁ := [b131, b132]) hnd26 fun u => by simp only [List.count_append]; omega
    exact (List.nodup_cons.mp this).1 ∘ fun h => by rw [h]; simp
  have hne_130_131 : b130 ≠ b131 := fun he =>
    W4_Toom4_Sem7a.not_mem_of_nodup_add_count (sub1 := r3_131) (sub2 := [b131, b132]) hnd26
      (fun u => by simp only [List.count_append]; omega)
      (headD_drop_mem r3_131 130 (by omega)) (by change b130 ∈ _; rw [he]; simp)
  have hne_130_132 : b130 ≠ b132 := fun he =>
    W4_Toom4_Sem7a.not_mem_of_nodup_add_count (sub1 := r3_131) (sub2 := [b131, b132]) hnd26
      (fun u => by simp only [List.count_append]; omega)
      (headD_drop_mem r3_131 130 (by omega)) (by change b130 ∈ _; rw [he]; simp)
  have hs4_b130 : s4.basis b130 = decide (0 < iv_c4 y1 y2 y3) := by
    have hb_mem : b130 ∈ r3_131 := headD_drop_mem r3_131 130 (by omega)
    rw [hfr4_not r3_131 (fun u => by simp only [List.count_append]; omega) b130 hb_mem,
        hfr31 r3_131 (fun u => by simp only [List.count_append]; omega) b130 hb_mem, hb130]
  have hs5_b131 : s5.basis b131 = decide (0 < iv_c4 y1 y2 y3) := by
    rw [hcx2.2.2 b131 hne_131_132, hcx1.2.1, hs4_b131, hs4_b130]; simp
  have hs5_b132 : s5.basis b132 = decide (0 < iv_c4 y1 y2 y3) := by
    rw [hcx2.2.1, hcx1.2.2 b132 hne_131_132.symm, hs4_b132, hcx1.2.1, hs4_b131, hs4_b130]; simp
  have hfr5_not : ∀ q, q ≠ b131 → q ≠ b132 → s5.basis q = s4.basis q := fun q h1 h2 =>
    (hcx2.2.2 q h2).trans (hcx1.2.2 q h1)
  have hne_pair : ∀ sub : List Wire, (∀ w, sub.count w ≤ (r3_131 ++ r1_1 ++ r5_8 ++ keptWires k12 ++ p26).count w) →
      ∀ q ∈ sub, q ≠ b131 ∧ q ≠ b132 := fun sub hle q hq =>
    ⟨fun he => W4_Toom4_Sem7a.not_mem_of_nodup_add_count (sub2 := [b131, b132]) hnd26 (fun u => by have := hle u; simp only [List.count_append] at *; omega) hq (by rw [he]; simp),
     fun he => W4_Toom4_Sem7a.not_mem_of_nodup_add_count (sub2 := [b131, b132]) hnd26 (fun u => by have := hle u; simp only [List.count_append] at *; omega) hq (by rw [he]; simp)⟩
  have hs5_r3_132 : regValue r3_132 s5.basis = ivR34_nc4_132 y1 y2 y3 := by
    show regValue (r3_131 ++ [b131]) s5.basis = _
    rw [regValue_append_eq, hr3_131, regValue_cons_eq, regValue_nil_eq, Nat.mul_zero, Nat.add_zero, hs5_b131,
        regValue_congr r3_131 _ _ (fun q hq =>
          (hfr5_not q (hne_pair r3_131 (fun u => by simp only [List.count_append]; omega) q hq).1
            (hne_pair r3_131 (fun u => by simp only [List.count_append]; omega) q hq).2).trans
          ((hfr4_not r3_131 (fun u => by simp only [List.count_append]; omega) q hq).trans
           (hfr31 r3_131 (fun u => by simp only [List.count_append]; omega) q hq))), hv3_131]
    have hc4_lt := (W4_Toom4_L2.interpL2_arith y0r y1 y2 y3 hy0r hy1 hy2 hy3).l12
    unfold ivR34_nc4_131 ivR34_nc4_132
    by_cases h0 : iv_c4 y1 y2 y3 = 0
    · rw [h0]; simp
    · have : decide (0 < iv_c4 y1 y2 y3) = true := decide_eq_true (by omega)
      rw [this]; simp only [Bool.toNat_true, Nat.mul_one]; omega
  -- rev12a: exactMul3KBC r3_132 k12 p26
  have hl_r3_132 : r3_132.length = 132 := by simp [r3_132, hr3_131]
  have hs5_p26_0 : AllZero p26 s5.basis := fun w hw =>
    (hfr5_not w (hne_pair p26 (fun u => by simp only [List.count_append]; omega) w hw).1
      (hne_pair p26 (fun u => by simp only [List.count_append]; omega) w hw).2).trans (hs4_p26_0 w hw)
  have hs5_k12 : Div2kp1Kept 1 (regValue r3_132 s5.basis) k12 s5.basis := by
    rw [hs5_r3_132]
    exact hk12.congr (fun q hq =>
      ((hfr5_not q (hne_pair _ (fun u => by simp only [List.count_append]; omega) q hq).1
        (hne_pair _ (fun u => by simp only [List.count_append]; omega) q hq).2).trans
       ((hfr4_not _ (fun u => by simp only [List.count_append]; omega) q hq).trans
        (hfr31 _ (fun u => by simp only [List.count_append]; omega) q hq))).symm)
  have ho12 := exactMul3KBC_spec r3_132 k12 p26
    (nodup_of_count_le_local hnd26 fun w => by simp only [r3_132, List.count_append, List.count_cons, List.count_nil]; omega)
    (by omega) a12 (by rw [hl_r3_132]; exact hl12) (by omega) s5 m12 hs5_p26_0 hs5_k12
  rw [he_p27] at ho12; dsimp only at ho12
  generalize hs6e : run q12a m12 s5 = s6 at *
  have hC27 : ∀ w, r3_132.count w + [b132].count w + r1_1.count w + r5_8.count w + p27.count w =
      r3_131.count w + r1.count w + r5_5.count w + (keptWires k12).count w +
      (keptWires k13).count w + (keptWires k14).count w + (keptWires k15).count w +
      (keptWires k16).count w + p13.count w := fun w => by
    have := hC26 w; have := ho12.2.2.2.1.count_eq (a := w)
    simp only [r3_132, List.count_append, List.count_cons, List.count_nil] at *; omega
  have hs6_r3_132 : regValue r3_132 s6.basis = ivR34_n3c4 y1 y2 y3 % 2 ^ 132 := by
    rw [ho12.2.1, hl_r3_132, hs5_r3_132, (r34_arith_facts y0r y1 y2 y3 hy0r hy1 hy2 hy3).2.2.2.2.2.2.2.1.1]
    unfold ivR34_nc4_132; have := (W4_Toom4_L2.interpL2_arith y0r y1 y2 y3 hy0r hy1 hy2 hy3).l12; omega
  have hs6_p27_0 : AllZero p27 s6.basis := fun w hw => by
    have hm := ho12.2.2.2.1.subset hw
    simp only [List.mem_append] at hm
    rcases hm with h1 | h2
    · exact ho12.2.2.1 w h1
    · rw [ho12.2.2.2.2 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd26 (fun u => by
        simp only [r3_132, List.count_append, List.count_cons, List.count_nil]; omega) h2)]
      exact hs5_p26_0 w h2
  have hfr6_not : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([b132] ++ r1_1 ++ r5_8).count w) →
      ∀ q ∈ sub, s6.basis q = s5.basis q := fun sub hle q hq =>
    ho12.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd26 (fun u => by
      have := hle u; simp only [r3_132, List.count_append, List.count_cons, List.count_nil] at *; omega) hq)
  have hfr_all : ∀ q, q ∉ r3_131 ++ r1 ++ r5_5 ++ keptWires k12 ++ keptWires k13 ++ keptWires k14 ++ keptWires k15 ++ keptWires k16 ++ p13 →
      s6.basis q = s0.basis q := fun q hq => by
    have hq' : ∀ sub : List Wire, (∀ w, sub.count w ≤ (r3_131 ++ r1 ++ r5_5 ++ keptWires k12 ++ keptWires k13 ++ keptWires k14 ++ keptWires k15 ++ keptWires k16 ++ p13).count w) → q ∉ sub :=
      fun sub hle hm => hq (count_mem_of_le hle hm)
    rw [ho12.2.2.2.2 q (hq' _ (fun u => by
          have := hC26 u; simp only [r3_132, List.count_append, List.count_cons, List.count_nil] at *; omega)),
        hfr5_not q (fun he => hq' [b131, b132] (fun u => by
          have := hC26 u; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) (by rw [he]; simp))
          (fun he => hq' [b131, b132] (fun u => by
          have := hC26 u; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) (by rw [he]; simp)),
        ho13.2.2.2.2.2 q (hq' _ (fun u => by
          have := hC24 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega)),
        ho14.2.2.2.2.2 q (hq' _ (fun u => by
          have := hC21 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega)),
        ho15.2.2.2.2 q (hq' _ (fun u => by
          have := hC18 u; have := W4_Toom4_Sem.count_drop_le r5_8 6 u; simp only [List.count_append] at *; omega)),
        ho16.2.2.2.2 q (hq' _ (fun u => by
          have := hC14 u; simp only [List.count_append] at *; omega))]
  exact ⟨s6, rfl, by rw [ho12.1, hcx2.1, hcx1.1, ho13.1, ho14.1, ho15.1, ho16.1],
    hs6_r3_132,
    by rw [hfr6_not [b132] (fun u => by simp only [List.count_append]; omega) b132 (by simp), hs5_b132],
    (regValue_congr r1_1 _ _ (fun q hq =>
      (hfr6_not r1_1 (fun u => by simp only [List.count_append]; omega) q hq).trans
      (hfr5_not q (hne_pair r1_1 (fun u => by simp only [List.count_append]; omega) q hq).1
        (hne_pair r1_1 (fun u => by simp only [List.count_append]; omega) q hq).2))).trans ho13.2.1,
    (regValue_congr r5_8 _ _ (fun q hq =>
      (hfr6_not r5_8 (fun u => by simp only [List.count_append]; omega) q hq).trans
      ((hfr5_not q (hne_pair r5_8 (fun u => by simp only [List.count_append]; omega) q hq).1
        (hne_pair r5_8 (fun u => by simp only [List.count_append]; omega) q hq).2).trans
       (hfr4_not r5_8 (fun u => by simp only [List.count_append]; omega) q hq)))).trans ho14.2.1,
    hs6_p27_0, hl_r3_132, hl_r1_1, hl_r5_8, hC27, hfr_all⟩


end InterpR34Sem

end ECDSAAdd.Entrant.OptSquareR34

end Consolidated_OptSquareR34Part5

-- ===== Consolidated OptSquareR34Part6 =====
section Consolidated_OptSquareR34Part6

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.OptSquareR34

open ECDSAAdd ECDSAAdd.Secp256k1 ECDSAAdd.Arithmetic ECDSAAdd.Entrant
open W4_Toom4_Square W4_Toom4_Sem W4_Toom4_Arith7 W4_Toom4_Sem7a

section InterpR34Sem

attribute [local irreducible]
  alloc alloc1 alloc2 alloc3 release release1
  grow shrinkTop rshiftRelease lshiftAlloc
  addKBC addKBCRev subKBC subKBCRev rsubKBC rsubKBCRev
  exactDiv3KBC exactMul3KBC exactDiv9KBC exactMul9KBC exactDiv15KBC exactMul15KBC
  ECDSAAdd.run

/-- Reverse Block 2 (Ops 11s, 11..07 rev) of `toom4InterpRevR34`. -/
theorem revR34_B2
    (y3_0 : Wire) (r0Hi r6Hi r3_132 : List Wire) (b132 : Wire) (r1_1 r4_2 r5_8 : List Wire)
    (k07 k08 k09 k10 k11 : List BankEntry) (p27 : Pool)
    (b133 z6 : Wire) (r3_135 r3_134b r3_136 : List Wire)
    (p28 p29 p30 p31 p32 p33 p36 p37 p38 p39 p40 : Pool)
    (q11 q10 q09 q08 q07 : Program)
    (hnd : ([y3_0] ++ r0Hi ++ r6Hi ++ r3_132 ++ [b132] ++ r1_1 ++ r4_2 ++ r5_8 ++
      keptWires k07 ++ keptWires k08 ++ keptWires k09 ++ keptWires k10 ++ keptWires k11 ++ p27).Nodup)
    (hr0 : r0Hi.length = 125) (hr6 : r6Hi.length = 126)
    (hr3_132 : r3_132.length = 132) (hr1_1 : r1_1.length = 131) (hr4_2 : r4_2.length = 134) (hr5_8 : r5_8.length = 136)
    (a06 a07 a08 a09 a10 a11 : Nat)
    (hl07 : KbcLayout 0 134 a07 k07) (hl08 : KbcLayout 0 130 a08 k08)
    (hl09 : KbcLayout 0 133 a09 k09) (hl10 : KbcLayout 0 134 a10 k10) (hl11 : KbcLayout 0 135 a11 k11)
    (hp27_l : p27.length = a11 + 2) (hp31_l : p31.length = a10)
    (hp32_l : p32.length = a09 + 2) (hp36_l : p36.length = a08 + 1)
    (hp39_l : p39.length = a07) (hp40_l : p40.length = a06 + 1)
    (he_p28 : alloc1 p27 = (b133, p28))
    (he_p29 : lshiftAlloc (r3_132 ++ [b132, b133]) 1 p28 = (r3_135, p29))
    (he_p30 : addKBCRev r4_2 r3_135 k11 none none p29 = (q11, p30))
    (he_p31 : rshiftRelease r3_135 1 p30 = (r3_134b, p31))
    (he_p32 : subKBCRev r3_134b (r5_8.drop 2) k10 none none p31 = (q10, p32))
    (he_p33 : lshiftAlloc r3_134b 2 p32 = (r3_136, p33))
    (he_p36 : addKBCRev r0Hi (r3_136.drop 3) k09 none none p33 = (q09, p36))
    (he_p37 : alloc1 p36 = (z6, p37))
    (he_p38 : addKBCRev (y3_0 :: z6 :: r6Hi) (r3_136.drop 6) k08 none none p37 = (q08, p38))
    (he_p39 : release1 z6 p38 = p39)
    (he_p40 : addKBCRev r1_1 (r3_136.drop 2) k07 none none p39 = (q07, p40))
    (y0r y1 y2 y3 : Nat) (hy0r : y0r < 2 ^ 63) (hy1 : y1 < 2 ^ 64) (hy2 : y2 < 2 ^ 64) (hy3 : y3 < 2 ^ 64)
    (s0 : State) (m : List Bool)
    (hy3_0 : (s0.basis y3_0).toNat = y3 % 2)
    (hv0 : regValue r0Hi s0.basis = (y0r * y0r + y0r) / 2)
    (hv6 : regValue r6Hi s0.basis = (y3 * y3) / 4)
    (hv3_132 : regValue r3_132 s0.basis = ivR34_n3c4 y1 y2 y3 % 2 ^ 132)
    (hb132 : s0.basis b132 = decide (0 < iv_c4 y1 y2 y3))
    (hv1_1 : regValue r1_1 s0.basis = W4_Toom4_L2.ivL2_e1 y0r y1 y2 y3)
    (hv4_2 : regValue r4_2 s0.basis = iv_S2 y0r y1 y2 y3)
    (hv5_8 : regValue r5_8 s0.basis = W4_Toom4_L2.ivL2_r10 y0r y1 y2 y3)
    (hk07 : AddKbcKept (W4_Toom4_L2.ivL2_e1 y0r y1 y2 y3) (2 * ivR34_nr3 y0r y1 y2 y3) false k07 s0.basis)
    (hk08 : AddKbcKept (iv_c6 y3) (ivR34_nb7 y0r y1 y2 y3 / 2 ^ 4) false k08 s0.basis)
    (hk09 : AddKbcKept ((y0r * y0r + y0r) / 2) (ivR34_nb8 y0r y1 y2 y3 / 2) false k09 s0.basis)
    (hk10 : SubKbcKept (ivR34_nb9 y0r y1 y2 y3) (W4_Toom4_L2.ivL2_r5s y0r y1 y2 y3 / 2 ^ 2) false k10 s0.basis)
    (hk11 : AddKbcKept (iv_S2 y0r y1 y2 y3) ((2 * ivR34_nb9 y0r y1 y2 y3) % 2 ^ 135) false k11 s0.basis)
    (hz_p27 : AllZero p27 s0.basis) :
    ∃ out : State,
      run ([.CX b132 b133] ++ q11 ++ q10 ++ q09 ++ q08 ++ q07) m s0 = out ∧
      out.phase = s0.phase ∧
      NegR3Val y0r y1 y2 y3 r3_136 out.basis ∧
      regValue r5_8 out.basis = W4_Toom4_L2.ivL2_r5s y0r y1 y2 y3 ∧
      AllZero p40 out.basis ∧
      r3_136.length = 136 ∧
      (∀ w, r3_136.count w + r5_8.count w + p40.count w =
        r3_132.count w + [b132].count w + r5_8.count w + (keptWires k07).count w +
        (keptWires k08).count w + (keptWires k09).count w + (keptWires k10).count w +
        (keptWires k11).count w + p27.count w) ∧
      ∀ q, q ∉ r3_132 ++ [b132] ++ r5_8 ++ keptWires k07 ++ keptWires k08 ++ keptWires k09 ++ keptWires k10 ++ keptWires k11 ++ p27 →
        out.basis q = s0.basis q := by
  obtain ⟨mx5, m07, hr⟩ := run_append2 _ _ m s0; rw [hr]; clear hr
  obtain ⟨mx4, m08, hr⟩ := run_append2 _ _ mx5 s0; rw [hr]; clear hr
  obtain ⟨mx3, m09, hr⟩ := run_append2 _ _ mx4 s0; rw [hr]; clear hr
  obtain ⟨mx2, m10, hr⟩ := run_append2 _ _ mx3 s0; rw [hr]; clear hr
  obtain ⟨mcx, m11, hr⟩ := run_append2 _ _ mx2 s0; rw [hr]; clear hr
  -- rev11s + rev11
  have ha28p := alloc1_perm p27 (by omega); rw [he_p28] at ha28p; dsimp only at ha28p
  have hs0_b133 : s0.basis b133 = false := hz_p27 b133 (ha28p.2.subset (by simp))
  have hs0_p28_0 : AllZero p28 s0.basis := fun w hw => hz_p27 w (ha28p.2.subset (by simp [hw]))
  have hcx := r34_run_CX b132 b133 s0 mcx
  generalize hs1e : run [.CX b132 b133] mcx s0 = s1 at *
  have hne_132_133 : b132 ≠ b133 := fun he =>
    W4_Toom4_Sem7a.not_mem_of_nodup_add_count (sub1 := [b132]) (sub2 := [b133]) hnd (fun u => by
      have := ha28p.2.count_eq (a := u); simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) (q := b132) (by simp) (by rw [he]; simp)
  have hs1_b133 : s1.basis b133 = decide (0 < iv_c4 y1 y2 y3) := by rw [hcx.2.1, hs0_b133, hb132]; simp
  have hs1_r3_134 : regValue (r3_132 ++ [b132, b133]) s1.basis = ivR34_n3c4 y1 y2 y3 := by
    rw [regValue_append_eq, hr3_132, regValue_cons_eq, regValue_cons_eq, regValue_nil_eq, Nat.mul_zero, Nat.add_zero,
        hs1_b133, hcx.2.2 b132 hne_132_133, hb132,
        regValue_congr r3_132 _ _ (fun q hq => hcx.2.2 q (fun he => by
          exact W4_Toom4_Sem7a.not_mem_of_nodup_add_count (sub1 := r3_132) (sub2 := [b133]) hnd (fun u => by
            have := ha28p.2.count_eq (a := u); simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) hq (by rw [he]; simp))),
        hv3_132]
    have h3c4_lt : 3 * iv_c4 y1 y2 y3 < 2 ^ 132 := (W4_Toom4_L2.interpL2_arith y0r y1 y2 y3 hy0r hy1 hy2 hy3).l11
    unfold ivR34_n3c4
    by_cases h0 : iv_c4 y1 y2 y3 = 0
    · rw [h0]; simp
    · have : decide (0 < iv_c4 y1 y2 y3) = true := decide_eq_true (by omega)
      rw [this]; simp only [Bool.toNat_true, Nat.mul_one]
      have hmod : (2 ^ 134 - 3 * iv_c4 y1 y2 y3) % 2 ^ 134 = 2 ^ 134 - 3 * iv_c4 y1 y2 y3 := Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      have hq : (2 ^ 134 - 3 * iv_c4 y1 y2 y3) / 2 ^ 132 = 3 := by omega
      have hdm := Nat.div_add_mod (2 ^ 134 - 3 * iv_c4 y1 y2 y3) (2 ^ 132)
      omega
  have hs1_p28_0 : AllZero p28 s1.basis := fun w hw =>
    (hcx.2.2 w (fun he => W4_Toom4_Sem7a.not_mem_of_nodup_add_count (sub1 := p28) (sub2 := [b133])
      (nodup_of_count_le_local (l₁ := p28 ++ [b133]) hnd fun u => by
        have := ha28p.2.count_eq (a := u); simp only [List.count_append, List.count_cons, List.count_nil] at *; omega)
      (fun u => by simp only [List.count_append, List.count_cons, List.count_nil]; omega) hw (by rw [he]; simp))).trans (hs0_p28_0 w hw)
  have hP29 := lshiftAlloc_perm (r3_132 ++ [b132, b133]) 1 p28 (by omega); rw [he_p29] at hP29; dsimp only at hP29
  have hl_r3_135 : r3_135.length = 135 := by simp at hP29; omega
  have hpl_p29 : p29.length = a11 := by omega
  obtain ⟨hv_r3_135, hs1_p29_0⟩ := lshiftAlloc_val_allZero he_p29 (by omega) hs1_p28_0
  have hC29 : ∀ w, r3_135.count w + p29.count w = r3_132.count w + [b132].count w + p27.count w := fun w => by
    have := ha28p.2.count_eq (a := w); have := hP29.2.2.count_eq (a := w)
    simp only [List.count_append, List.count_cons, List.count_nil] at *; omega
  have hfr1_not : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r0Hi ++ r6Hi ++ r1_1 ++ r4_2 ++ r5_8 ++ keptWires k07 ++ keptWires k08 ++ keptWires k09 ++ keptWires k10 ++ keptWires k11).count w) →
      ∀ q ∈ sub, s1.basis q = s0.basis q := fun sub hle q hq =>
    hcx.2.2 q (fun he => W4_Toom4_Sem7a.not_mem_of_nodup_add_count (sub1 := sub) (sub2 := [b133]) hnd (fun u => by
      have := hle u; have := ha28p.2.count_eq (a := u); simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) hq (by rw [he]; simp))
  have hs1_r4_2 : regValue r4_2 s1.basis = iv_S2 y0r y1 y2 y3 :=
    (regValue_congr r4_2 _ _ (hfr1_not r4_2 (fun u => by simp only [List.count_append, List.count_cons, List.count_nil]; omega))).trans hv4_2
  have hnd11 : (r4_2 ++ r3_135 ++ W4_Toom4_Sem.optL none ++ W4_Toom4_Sem.optL none ++ keptWires k11 ++ p29).Nodup :=
    nodup_of_count_le_local hnd fun w => by
      have := hC29 w; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega
  have ho11 := addKBCRev_spec r4_2 r3_135 k11 none none p29 hnd11 (by omega) (by omega)
    a11 (by rw [hl_r3_135]; exact hl11) (by omega) (iv_S2 y0r y1 y2 y3) ((2 * ivR34_nb9 y0r y1 y2 y3) % 2 ^ 135) false
    (by rw [hl_r3_135]; exact Nat.mod_lt _ (by decide)) s1 m11 hs1_p29_0 hs1_r4_2
    (by rw [hl_r3_135, hv_r3_135, hs1_r3_134, Bool.toNat_false, Nat.add_zero, Nat.add_comm]
        rw [Nat.pow_one, (r34_arith_facts y0r y1 y2 y3 hy0r hy1 hy2 hy3).2.2.2.2.2.2.1.1]; exact (Nat.mod_eq_of_lt (by unfold ivR34_n3c4; omega)).symm)
    rfl (hk11.congr (hfr1_not _ (fun u => by simp only [List.count_append, List.count_cons, List.count_nil]; omega)))
  rw [he_p30] at ho11; dsimp only at ho11
  generalize hs2e : run q11 m11 s1 = s2 at *
  have hC30 : ∀ w, r3_135.count w + p30.count w = r3_132.count w + [b132].count w + (keptWires k11).count w + p27.count w := fun w => by
    have := hC29 w; have := ho11.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at *; omega
  have hs2_p30_0 : AllZero p30 s2.basis := fun w hw => by
    have hm := ho11.2.2.2.2.1.subset hw
    simp only [List.mem_append] at hm
    rcases hm with h1 | h2
    · exact ho11.2.2.2.1 w h1
    · rw [ho11.2.2.2.2.2 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hC30 u; have := ho11.2.2.2.2.1.count_eq (a := u); simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega) h2)]
      exact hs1_p29_0 w h2
  have hP31 := rshiftRelease_perm r3_135 1 p30 (by omega); rw [he_p31] at hP31; dsimp only at hP31
  have hl_r3_134b : r3_134b.length = 134 := by omega
  have hnb9_lt := (r34_arith_facts y0r y1 y2 y3 hy0r hy1 hy2 hy3).2.2.2.2.1.2
  have hs2_r3_135 : regValue r3_135 s2.basis = 2 ^ 1 * ivR34_nb9 y0r y1 y2 y3 := by
    rw [ho11.2.1, Nat.pow_one, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨hv_r3_134b, hs2_p31_0⟩ := rshiftRelease_val_allZero he_p31
    (by rw [hs2_r3_135]; exact (W4_Toom4_L2.l2_rsh 1 _).1) hs2_p30_0
  have hs2_r3_134b : regValue r3_134b s2.basis = ivR34_nb9 y0r y1 y2 y3 := by
    rw [hv_r3_134b, hs2_r3_135]; exact (W4_Toom4_L2.l2_rsh 1 _).2
  have hC31 : ∀ w, r3_134b.count w + p31.count w = r3_132.count w + [b132].count w + (keptWires k11).count w + p27.count w := fun w => by
    have := hC30 w; have := hP31.2.2.count_eq (a := w); simp only [List.count_append] at *; omega
  have hfr2_not : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r0Hi ++ r6Hi ++ r1_1 ++ r5_8 ++ keptWires k07 ++ keptWires k08 ++ keptWires k09 ++ keptWires k10).count w) →
      ∀ q ∈ sub, s2.basis q = s0.basis q := fun sub hle q hq =>
    (ho11.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hle u; have := hC30 u; have := ho11.2.2.2.2.1.count_eq (a := u); simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega) hq)).trans
    (hfr1_not sub (fun u => by have := hle u; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) q hq)
  -- rev10: subKBCRev r3_134b (r5_8.drop 2) k10
  have hs2_r5_8 : regValue r5_8 s2.basis = W4_Toom4_L2.ivL2_r10 y0r y1 y2 y3 :=
    (regValue_congr r5_8 _ _ (hfr2_not r5_8 (fun u => by simp only [List.count_append, List.count_cons, List.count_nil]; omega))).trans hv5_8
  have hnd10 : (r3_134b ++ r5_8.drop 2 ++ W4_Toom4_Sem.optL none ++ W4_Toom4_Sem.optL none ++ keptWires k10 ++ p31).Nodup :=
    nodup_of_count_le_local hnd fun w => by
      have := hC31 w; have := W4_Toom4_Sem.count_drop_le r5_8 2 w; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega
  have ho10 := subKBCRev_spec r3_134b (r5_8.drop 2) k10 none none p31 hnd10 (by simp; omega) (by simp; omega)
    a10 (by simp [hr5_8]; exact hl10) (by omega) (ivR34_nb9 y0r y1 y2 y3) (W4_Toom4_L2.ivL2_r5s y0r y1 y2 y3 / 2 ^ 2) false
    (by have hlt : W4_Toom4_L2.ivL2_r5s y0r y1 y2 y3 < 2 ^ 136 := by
          have := (W4_Toom4_L2.interpL2_arith y0r y1 y2 y3 hy0r hy1 hy2 hy3).f05; unfold W4_Toom4_L2.ivL2_r5s; omega
        simp [hr5_8]; omega)
    s2 m10 hs2_p31_0 hs2_r3_134b
    (by rw [regValue_drop_eq, hs2_r5_8, show (r5_8.drop 2).length = 134 by simp [hr5_8], Bool.toNat_false, Nat.add_zero]
        have h := (r34_arith_facts y0r y1 y2 y3 hy0r hy1 hy2 hy3).2.2.2.2.2.1; omega)
    rfl (hk10.congr (hfr2_not _ (fun u => by simp only [List.count_append, List.count_cons, List.count_nil]; omega)))
  rw [he_p32] at ho10; dsimp only at ho10
  generalize hs3e : run q10 m10 s2 = s3 at *
  have hC32 : ∀ w, r3_134b.count w + p32.count w =
      r3_132.count w + [b132].count w + (keptWires k10).count w + (keptWires k11).count w + p27.count w := fun w => by
    have := hC31 w; have := ho10.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at *; omega
  have hs3_r5_8 : regValue r5_8 s3.basis = W4_Toom4_L2.ivL2_r5s y0r y1 y2 y3 := by
    rw [regValue_drop_take_split r5_8 2 s3.basis,
        regValue_congr (r5_8.take 2) _ _ (fun q hq => ho10.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := hC32 u; have := count_take_drop_eq r5_8 2 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega) hq)),
        ho10.2.1]
    have hlo : regValue (r5_8.take 2) s2.basis = W4_Toom4_L2.ivL2_r5s y0r y1 y2 y3 % 2 ^ 2 := by
      have hsp := regValue_drop_take_split r5_8 2 s2.basis
      have hlt : regValue (r5_8.take 2) s2.basis < 2 ^ 2 := by
        have := regValue_lt (r5_8.take 2) s2.basis; rw [List.length_take, Nat.min_eq_left (by omega)] at this; exact this
      rw [hs2_r5_8] at hsp; have := (r34_arith_facts y0r y1 y2 y3 hy0r hy1 hy2 hy3).2.2.2.2.2.1; omega
    rw [hlo]; omega
  have hs3_p32_0 : AllZero p32 s3.basis := fun w hw => by
    have hm := ho10.2.2.2.2.1.subset hw
    simp only [List.mem_append] at hm
    rcases hm with h1 | h2
    · exact ho10.2.2.2.1 w h1
    · rw [ho10.2.2.2.2.2 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hC32 u; have := ho10.2.2.2.2.1.count_eq (a := u); have := W4_Toom4_Sem.count_drop_le r5_8 2 u
        simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega) h2)]
      exact hs2_p31_0 w h2
  have hfr3_not : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r0Hi ++ r6Hi ++ r3_134b ++ r1_1 ++ keptWires k07 ++ keptWires k08 ++ keptWires k09).count w) →
      ∀ q ∈ sub, s3.basis q = s2.basis q := fun sub hle q hq =>
    ho10.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hle u; have := hC32 u; have := ho10.2.2.2.2.1.count_eq (a := u); have := W4_Toom4_Sem.count_drop_le r5_8 2 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega) hq)
  -- rev09: lshiftAlloc 2; addKBCRev r0Hi (r3_136.drop 3) k09
  have hP33 := lshiftAlloc_perm r3_134b 2 p32 (by omega); rw [he_p33] at hP33; dsimp only at hP33
  have hl_r3_136 : r3_136.length = 136 := by omega
  have hpl_p33 : p33.length = a09 := by omega
  obtain ⟨hv_r3_136, hs3_p33_0⟩ := lshiftAlloc_val_allZero he_p33 (by omega) hs3_p32_0
  have hC33 : ∀ w, r3_136.count w + p33.count w =
      r3_132.count w + [b132].count w + (keptWires k10).count w + (keptWires k11).count w + p27.count w := fun w => by
    have := hC32 w; have := hP33.2.2.count_eq (a := w); simp only [List.count_append] at *; omega
  have hs3_r3_136 : regValue r3_136 s3.basis = 2 ^ 2 * ivR34_nb9 y0r y1 y2 y3 := by
    rw [hv_r3_136, regValue_congr r3_134b _ _ (hfr3_not r3_134b (fun u => by simp only [List.count_append, List.count_cons, List.count_nil]; omega)), hs2_r3_134b]
  have hs3_r3_low : ∀ j, j < 2 → s3.basis ((r3_136.drop j).headD 0) = false := fun j hj => by
    have hsp := regValue_drop_take_split r3_136 2 s3.basis
    rw [hs3_r3_136] at hsp
    have hlt : regValue (r3_136.take 2) s3.basis < 4 := by
      have := regValue_lt (r3_136.take 2) s3.basis; rw [List.length_take, Nat.min_eq_left (by omega)] at this; exact this
    have hz2 : regValue (r3_136.take 2) s3.basis = 0 := by omega
    rcases r3_136 with _ | ⟨a, _ | ⟨b, t⟩⟩ <;> (simp only [List.length_cons, List.length_nil] at hl_r3_136; try omega)
    simp only [List.take_succ_cons, List.take_zero, regValue_cons_eq, regValue_nil_eq] at hz2
    simp only [List.drop_succ_cons, List.drop_zero, List.headD_cons] at *
    have ha : s3.basis a = false := by cases h : s3.basis a <;> simp [h] at hz2 ⊢
    have hb : s3.basis b = false := by cases h : s3.basis b <;> simp [h] at hz2 ⊢
    interval_cases j <;> first | exact ha | exact hb
  have hs3_r3d2 : regValue (r3_136.drop 2) s3.basis = ivR34_nb9 y0r y1 y2 y3 := by
    rw [regValue_drop_eq, hs3_r3_136]; exact (W4_Toom4_L2.l2_rsh 2 _).2
  have hd21 : (r3_136.drop 2).drop 1 = r3_136.drop 3 := by rw [List.drop_drop]
  have hs3_r3d3 : regValue (r3_136.drop 3) s3.basis = ((ivR34_nb8 y0r y1 y2 y3 / 2) + (y0r * y0r + y0r) / 2) % 2 ^ 133 := by
    rw [← hd21, regValue_drop_eq, hs3_r3d2]
    have h := (r34_arith_facts y0r y1 y2 y3 hy0r hy1 hy2 hy3).2.2.2.2.1.1; omega
  have hfr30 : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r0Hi ++ r6Hi ++ r1_1 ++ keptWires k07 ++ keptWires k08 ++ keptWires k09).count w) →
      ∀ q ∈ sub, s3.basis q = s0.basis q := fun sub hle q hq =>
    (hfr3_not sub (fun u => by have := hle u; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) q hq).trans
    (hfr2_not sub (fun u => by have := hle u; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) q hq)
  have hnd09 : (r0Hi ++ r3_136.drop 3 ++ W4_Toom4_Sem.optL none ++ W4_Toom4_Sem.optL none ++ keptWires k09 ++ p33).Nodup :=
    nodup_of_count_le_local hnd fun w => by
      have := hC33 w; have := W4_Toom4_Sem.count_drop_le r3_136 3 w; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega
  have ho09 := addKBCRev_spec r0Hi (r3_136.drop 3) k09 none none p33 hnd09 (by simp; omega) (by simp; omega)
    a09 (by simp [hl_r3_136]; exact hl09) (by omega) ((y0r * y0r + y0r) / 2) (ivR34_nb8 y0r y1 y2 y3 / 2) false
    (by unfold ivR34_nb8; simp [hl_r3_136]; omega) s3 m09 hs3_p33_0
    ((regValue_congr r0Hi _ _ (hfr30 r0Hi (fun u => by simp only [List.count_append, List.count_cons, List.count_nil]; omega))).trans hv0)
    (by simpa [show (r3_136.drop 3).length = 133 by simp [hl_r3_136]] using hs3_r3d3)
    rfl (hk09.congr (hfr30 _ (fun u => by simp only [List.count_append, List.count_cons, List.count_nil]; omega)))
  rw [he_p36] at ho09; dsimp only at ho09
  generalize hs4e : run q09 m09 s3 = s4 at *
  have hC36 : ∀ w, r3_136.count w + p36.count w =
      r3_132.count w + [b132].count w + (keptWires k09).count w + (keptWires k10).count w + (keptWires k11).count w + p27.count w := fun w => by
    have := hC33 w; have := ho09.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at *; omega
  have hs4_r3d2 : regValue (r3_136.drop 2) s4.basis = ivR34_nb8 y0r y1 y2 y3 := by
    rw [regValue_drop_take_split (r3_136.drop 2) 1 s4.basis,
        regValue_congr ((r3_136.drop 2).take 1) _ _ (fun q hq => ho09.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := hC36 u; have := ho09.2.2.2.2.1.count_eq (a := u); have := count_take_drop_eq (r3_136.drop 2) 1 u; rw [hd21] at this
          have := W4_Toom4_Sem.count_drop_le r3_136 2 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega) hq)),
        hd21, ho09.2.1, Nat.pow_one]
    have hlo : regValue ((r3_136.drop 2).take 1) s3.basis = ivR34_nb8 y0r y1 y2 y3 % 2 := by
      have hsp := regValue_drop_take_split (r3_136.drop 2) 1 s3.basis
      have hlt : regValue ((r3_136.drop 2).take 1) s3.basis < 2 := by
        have := regValue_lt ((r3_136.drop 2).take 1) s3.basis; rw [List.length_take, Nat.min_eq_left (by simp [hl_r3_136])] at this; exact this
      rw [hs3_r3d2] at hsp; have := (r34_arith_facts y0r y1 y2 y3 hy0r hy1 hy2 hy3).2.2.2.2.1.1; omega
    rw [hlo]; omega
  have hs4_p36_0 : AllZero p36 s4.basis := fun w hw => by
    have hm := ho09.2.2.2.2.1.subset hw
    simp only [List.mem_append] at hm
    rcases hm with h1 | h2
    · exact ho09.2.2.2.1 w h1
    · rw [ho09.2.2.2.2.2 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hC36 u; have := ho09.2.2.2.2.1.count_eq (a := u); have := W4_Toom4_Sem.count_drop_le r3_136 3 u
        simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega) h2)]
      exact hs3_p33_0 w h2
  have hfr4_not : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r0Hi ++ r6Hi ++ r1_1 ++ r5_8 ++ keptWires k07 ++ keptWires k08).count w) →
      ∀ q ∈ sub, s4.basis q = s3.basis q := fun sub hle q hq =>
    ho09.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hle u; have := hC36 u; have := ho09.2.2.2.2.1.count_eq (a := u); have := W4_Toom4_Sem.count_drop_le r3_136 3 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega) hq)
  -- rev08: alloc1; addKBCRev (y3_0 :: z6 :: r6Hi) (r3_136.drop 6) k08; release1
  have ha37p := alloc1_perm p36 (by omega); rw [he_p37] at ha37p; dsimp only at ha37p
  have hpl_p37 : p37.length = a08 := by omega
  have hs4_z6 : s4.basis z6 = false := hs4_p36_0 z6 (ha37p.2.subset (by simp))
  have hs4_p37_0 : AllZero p37 s4.basis := fun w hw => hs4_p36_0 w (ha37p.2.subset (by simp [hw]))
  have hC37 : ∀ w, r3_136.count w + [z6].count w + p37.count w =
      r3_132.count w + [b132].count w + (keptWires k09).count w + (keptWires k10).count w + (keptWires k11).count w + p27.count w := fun w => by
    have := hC36 w; have := ha37p.2.count_eq (a := w); simp only [List.count_append, List.count_cons, List.count_nil] at *; omega
  have hs4_c6 : regValue (y3_0 :: z6 :: r6Hi) s4.basis = iv_c6 y3 := by
    rw [regValue_cons_eq, regValue_cons_eq,
        hfr4_not [y3_0] (fun u => by simp only [List.count_append, List.count_cons, List.count_nil]; omega) y3_0 (by simp),
        hfr30 [y3_0] (fun u => by simp only [List.count_append, List.count_cons, List.count_nil]; omega) y3_0 (by simp), hy3_0,
        hs4_z6, Bool.toNat_false, Nat.zero_add,
        regValue_congr r6Hi _ _ (fun q hq =>
          (hfr4_not r6Hi (fun u => by simp only [List.count_append, List.count_cons, List.count_nil]; omega) q hq).trans
          (hfr30 r6Hi (fun u => by simp only [List.count_append, List.count_cons, List.count_nil]; omega) q hq)), hv6]
    exact c6_val_eq y3
  have hd24 : (r3_136.drop 2).drop 4 = r3_136.drop 6 := by rw [List.drop_drop]
  have hnd08 : (y3_0 :: z6 :: r6Hi ++ r3_136.drop 6 ++ W4_Toom4_Sem.optL none ++ W4_Toom4_Sem.optL none ++ keptWires k08 ++ p37).Nodup :=
    nodup_of_count_le_local hnd fun w => by
      have := hC37 w; have := W4_Toom4_Sem.count_drop_le r3_136 6 w; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega
  have ho08 := addKBCRev_spec (y3_0 :: z6 :: r6Hi) (r3_136.drop 6) k08 none none p37 hnd08 (by simp; omega) (by simp; omega)
    a08 (by simp [hl_r3_136]; exact hl08) (by omega) (iv_c6 y3) (ivR34_nb7 y0r y1 y2 y3 / 2 ^ 4) false
    (by unfold ivR34_nb7; simp [hl_r3_136]; omega) s4 m08 hs4_p37_0 hs4_c6
    (by rw [← hd24, regValue_drop_eq, hs4_r3d2, show ((r3_136.drop 2).drop 4).length = 130 by simp [hl_r3_136], Bool.toNat_false, Nat.add_zero]
        have h := (r34_arith_facts y0r y1 y2 y3 hy0r hy1 hy2 hy3).2.2.2.1; omega)
    rfl (hk08.congr (fun q hq => (hfr4_not _ (fun u => by simp only [List.count_append, List.count_cons, List.count_nil]; omega) q hq).trans
      (hfr30 _ (fun u => by simp only [List.count_append, List.count_cons, List.count_nil]; omega) q hq)))
  rw [he_p38] at ho08; dsimp only at ho08
  generalize hs5e : run q08 m08 s4 = s5 at *
  have hrel39 := release1_perm z6 p38; rw [he_p39] at hrel39
  have hC39 : ∀ w, r3_136.count w + p39.count w =
      r3_132.count w + [b132].count w + (keptWires k08).count w + (keptWires k09).count w + (keptWires k10).count w + (keptWires k11).count w + p27.count w := fun w => by
    have := hC37 w; have := ho08.2.2.2.2.1.count_eq (a := w); have := hrel39.2.count_eq (a := w)
    simp only [List.count_append, List.count_cons, List.count_nil] at *; omega
  have hs5_r3d2 : regValue (r3_136.drop 2) s5.basis = ivR34_nb7 y0r y1 y2 y3 := by
    rw [regValue_drop_take_split (r3_136.drop 2) 4 s5.basis,
        regValue_congr ((r3_136.drop 2).take 4) _ _ (fun q hq => ho08.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := hC39 u; have := hrel39.2.count_eq (a := u); have := ho08.2.2.2.2.1.count_eq (a := u); have := count_take_drop_eq (r3_136.drop 2) 4 u; rw [hd24] at this
          have := W4_Toom4_Sem.count_drop_le r3_136 2 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega) hq)),
        hd24, ho08.2.1]
    have hlo : regValue ((r3_136.drop 2).take 4) s4.basis = ivR34_nb7 y0r y1 y2 y3 % 2 ^ 4 := by
      have hsp := regValue_drop_take_split (r3_136.drop 2) 4 s4.basis
      have hlt : regValue ((r3_136.drop 2).take 4) s4.basis < 2 ^ 4 := by
        have := regValue_lt ((r3_136.drop 2).take 4) s4.basis; rw [List.length_take, Nat.min_eq_left (by simp [hl_r3_136])] at this; exact this
      rw [hs4_r3d2] at hsp; have := (r34_arith_facts y0r y1 y2 y3 hy0r hy1 hy2 hy3).2.2.2.1; omega
    rw [hlo]; omega
  have hs5_p39_0 : AllZero p39 s5.basis :=
    allZero_release1_r34 he_p39
      ((ho08.2.2.2.2.2 z6 (W4_Toom4_Sem7a.not_mem_of_nodup_add_count (sub1 := [z6]) hnd (fun u => by
        have := hC39 u; have := hrel39.2.count_eq (a := u); have := ho08.2.2.2.2.1.count_eq (a := u)
        have := W4_Toom4_Sem.count_drop_le r3_136 6 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega) (q := z6) (by simp))).trans hs4_z6)
      (fun w hw => by
        have hm := ho08.2.2.2.2.1.subset hw
        simp only [List.mem_append] at hm
        rcases hm with h1 | h2
        · exact ho08.2.2.2.1 w h1
        · rw [ho08.2.2.2.2.2 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
            have := hC39 u; have := hrel39.2.count_eq (a := u); have := ho08.2.2.2.2.1.count_eq (a := u)
            have := W4_Toom4_Sem.count_drop_le r3_136 6 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega) h2)]
          exact hs4_p37_0 w h2)
  have hfr5_not : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r0Hi ++ r6Hi ++ r1_1 ++ keptWires k07).count w) →
      ∀ q ∈ sub, s5.basis q = s0.basis q := fun sub hle q hq =>
    (ho08.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hle u; have := hC39 u; have := hrel39.2.count_eq (a := u); have := ho08.2.2.2.2.1.count_eq (a := u); have := W4_Toom4_Sem.count_drop_le r3_136 6 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega) hq)).trans
    ((hfr4_not sub (fun u => by have := hle u; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) q hq).trans
     (hfr30 sub (fun u => by have := hle u; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) q hq))
  -- rev07: addKBCRev r1_1 (r3_136.drop 2) k07
  have hnd07 : (r1_1 ++ r3_136.drop 2 ++ W4_Toom4_Sem.optL none ++ W4_Toom4_Sem.optL none ++ keptWires k07 ++ p39).Nodup :=
    nodup_of_count_le_local hnd fun w => by
      have := hC39 w; have := W4_Toom4_Sem.count_drop_le r3_136 2 w; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega
  have ho07 := addKBCRev_spec r1_1 (r3_136.drop 2) k07 none none p39 hnd07 (by simp; omega) (by simp; omega)
    a07 (by simp [hl_r3_136]; exact hl07) (by omega) (W4_Toom4_L2.ivL2_e1 y0r y1 y2 y3) (2 * ivR34_nr3 y0r y1 y2 y3) false
    (by have := (r34_arith_facts y0r y1 y2 y3 hy0r hy1 hy2 hy3).2.1; simp [hl_r3_136]; omega) s5 m07 hs5_p39_0
    ((regValue_congr r1_1 _ _ (hfr5_not r1_1 (fun u => by simp only [List.count_append, List.count_cons, List.count_nil]; omega))).trans hv1_1)
    (by rw [hs5_r3d2, show (r3_136.drop 2).length = 134 by simp [hl_r3_136], Bool.toNat_false, Nat.add_zero]
        exact (r34_arith_facts y0r y1 y2 y3 hy0r hy1 hy2 hy3).2.2.1.symm)
    rfl (hk07.congr (hfr5_not _ (fun u => by simp only [List.count_append, List.count_cons, List.count_nil]; omega)))
  rw [he_p40] at ho07; dsimp only at ho07
  generalize hs6e : run q07 m07 s5 = s6 at *
  have hC40 : ∀ w, r3_136.count w + r5_8.count w + p40.count w =
      r3_132.count w + [b132].count w + r5_8.count w + (keptWires k07).count w +
      (keptWires k08).count w + (keptWires k09).count w + (keptWires k10).count w +
      (keptWires k11).count w + p27.count w := fun w => by
    have := hC39 w; have := ho07.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at *; omega
  have hs6_p40_0 : AllZero p40 s6.basis := fun w hw => by
    have hm := ho07.2.2.2.2.1.subset hw
    simp only [List.mem_append] at hm
    rcases hm with h1 | h2
    · exact ho07.2.2.2.1 w h1
    · rw [ho07.2.2.2.2.2 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hC40 u; have := ho07.2.2.2.2.1.count_eq (a := u); have := W4_Toom4_Sem.count_drop_le r3_136 2 u
        simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega) h2)]
      exact hs5_p39_0 w h2
  have hs6_r3_low : ∀ j, j < 2 → s6.basis ((r3_136.drop j).headD 0) = false := fun j hj => by
    have hdisj : ∀ q, q = (r3_136.drop j).headD 0 → q ∉ r3_136.drop 2 ∧ q ∉ r3_136.drop 3 ∧ q ∉ r3_136.drop 6 := fun q hq => by
      rcases r3_136 with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, t⟩⟩⟩⟩⟩⟩ <;> simp only [List.length_cons, List.length_nil] at hl_r3_136 <;> try omega
      have hnd3 : (a :: b :: c :: d :: e :: f :: t).Nodup :=
        nodup_of_count_le_local hnd fun u => by have := hC40 u; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega
      interval_cases j <;> (simp only [List.drop_succ_cons, List.drop_zero, List.headD_cons, List.mem_cons, not_or] at hq ⊢; subst hq; simp only [List.nodup_cons, List.mem_cons, not_or] at hnd3)
      · exact ⟨hnd3.1.2, hnd3.1.2.2, hnd3.1.2.2.2.2.2⟩
      · exact ⟨hnd3.2.1, hnd3.2.1.2, hnd3.2.1.2.2.2.2⟩
    have hm := headD_drop_mem r3_136 j (by omega); have hd := hdisj _ rfl
    rw [ho07.2.2.2.2.2 _ (by simp only [W4_Toom4_Sem.optL, List.append_nil, List.mem_append, not_or]; exact ⟨hd.1,
          W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hC39 u; have := ho07.2.2.2.2.1.count_eq (a := u); simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) hm⟩),
        ho08.2.2.2.2.2 _ (by simp only [W4_Toom4_Sem.optL, List.append_nil, List.mem_append, not_or]; exact ⟨hd.2.2,
          W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
            have := hC39 u; have := hrel39.2.count_eq (a := u); have := ho08.2.2.2.2.1.count_eq (a := u); simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) hm⟩),
        ho09.2.2.2.2.2 _ (by simp only [W4_Toom4_Sem.optL, List.append_nil, List.mem_append, not_or]; exact ⟨hd.2.1,
          W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
            have := hC39 u; have := hrel39.2.count_eq (a := u); have := ho08.2.2.2.2.1.count_eq (a := u)
            have := ha37p.2.count_eq (a := u); have := ho09.2.2.2.2.1.count_eq (a := u); simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) hm⟩)]
    exact hs3_r3_low j hj
  have hs6_r3 : NegR3Val y0r y1 y2 y3 r3_136 s6.basis := by
    have hd2 : r3_136.drop 2 = (r3_136.drop 2).headD 0 :: r3_136.drop 3 := by
      rcases r3_136 with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩ <;> (simp only [List.length_cons, List.length_nil] at hl_r3_136; try omega)
      simp only [List.drop_succ_cons, List.drop_zero, List.headD_cons]
    have hv := ho07.2.1
    rw [hd2, regValue_cons_eq] at hv
    have hb2_lt : (s6.basis ((r3_136.drop 2).headD 0)).toNat < 2 := by cases s6.basis _ <;> decide
    have hb2 : s6.basis ((r3_136.drop 2).headD 0) = false := by
      cases hb : s6.basis ((r3_136.drop 2).headD 0) <;> simp only [hb, Bool.toNat_true, Bool.toNat_false, Nat.zero_add] at hv <;> first | rfl | omega
    refine ⟨hs6_r3_low 0 (by decide), hs6_r3_low 1 (by decide), hb2, ?_⟩
    unfold ivR34_nr3 at hv; rw [hb2, Bool.toNat_false, Nat.zero_add] at hv; omega
  have hfr_all : ∀ q, q ∉ r3_132 ++ [b132] ++ r5_8 ++ keptWires k07 ++ keptWires k08 ++ keptWires k09 ++ keptWires k10 ++ keptWires k11 ++ p27 →
      s6.basis q = s0.basis q := fun q hq => by
    have hq' : ∀ sub : List Wire, (∀ w, sub.count w ≤ (r3_132 ++ [b132] ++ r5_8 ++ keptWires k07 ++ keptWires k08 ++ keptWires k09 ++ keptWires k10 ++ keptWires k11 ++ p27).count w) → q ∉ sub :=
      fun sub hle hm => hq (count_mem_of_le hle hm)
    rw [ho07.2.2.2.2.2 q (hq' _ (fun u => by have := hC39 u; have := W4_Toom4_Sem.count_drop_le r3_136 2 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega)),
        ho08.2.2.2.2.2 q (hq' _ (fun u => by
          have := hC39 u; have := hrel39.2.count_eq (a := u); have := ho08.2.2.2.2.1.count_eq (a := u); have := W4_Toom4_Sem.count_drop_le r3_136 6 u
          simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega)),
        ho09.2.2.2.2.2 q (hq' _ (fun u => by
          have := hC39 u; have := hrel39.2.count_eq (a := u); have := ho08.2.2.2.2.1.count_eq (a := u); have := ha37p.2.count_eq (a := u)
          have := ho09.2.2.2.2.1.count_eq (a := u); have := W4_Toom4_Sem.count_drop_le r3_136 3 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega)),
        ho10.2.2.2.2.2 q (hq' _ (fun u => by
          have := hC39 u; have := hrel39.2.count_eq (a := u); have := ho08.2.2.2.2.1.count_eq (a := u); have := ha37p.2.count_eq (a := u)
          have := ho09.2.2.2.2.1.count_eq (a := u); have := hP33.2.2.count_eq (a := u); have := W4_Toom4_Sem.count_drop_le r5_8 2 u
          simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega)),
        ho11.2.2.2.2.2 q (hq' _ (fun u => by
          have := hC30 u; have := ho11.2.2.2.2.1.count_eq (a := u)
          simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega)),
        hcx.2.2 q (fun he => hq' [b133] (fun u => by
          have := ha28p.2.count_eq (a := u); simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) (by rw [he]; simp))]
  exact ⟨s6, rfl, by rw [ho07.1, ho08.1, ho09.1, ho10.1, ho11.1, hcx.1],
    hs6_r3,
    (regValue_congr r5_8 _ _ (fun q hq =>
      (ho07.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count (sub1 := r5_8) hnd (fun u => by
        have := hC39 u; have := ho07.2.2.2.2.1.count_eq (a := u); have := W4_Toom4_Sem.count_drop_le r3_136 2 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega) hq)).trans
      ((ho08.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count (sub1 := r5_8) hnd (fun u => by
        have := hC39 u; have := hrel39.2.count_eq (a := u); have := ho08.2.2.2.2.1.count_eq (a := u); have := W4_Toom4_Sem.count_drop_le r3_136 6 u
        simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega) hq)).trans
       (ho09.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count (sub1 := r5_8) hnd (fun u => by
        have := hC39 u; have := hrel39.2.count_eq (a := u); have := ho08.2.2.2.2.1.count_eq (a := u); have := ha37p.2.count_eq (a := u)
        have := ho09.2.2.2.2.1.count_eq (a := u); have := W4_Toom4_Sem.count_drop_le r3_136 3 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega) hq))))).trans hs3_r5_8,
    hs6_p40_0, hl_r3_136, hC40, hfr_all⟩


end InterpR34Sem

end ECDSAAdd.Entrant.OptSquareR34

end Consolidated_OptSquareR34Part6

-- ===== Consolidated OptSquareR34Part7 =====
section Consolidated_OptSquareR34Part7

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.OptSquareR34

open ECDSAAdd ECDSAAdd.Secp256k1 ECDSAAdd.Arithmetic ECDSAAdd.Entrant
open W4_Toom4_Square W4_Toom4_Sem W4_Toom4_Arith7 W4_Toom4_Sem7a

section InterpR34Sem

attribute [local irreducible]
  alloc alloc1 alloc2 alloc3 release release1
  grow shrinkTop rshiftRelease lshiftAlloc
  addKBC addKBCRev subKBC subKBCRev rsubKBC rsubKBCRev
  exactDiv3KBC exactMul3KBC exactDiv9KBC exactMul9KBC exactDiv15KBC exactMul15KBC
  ECDSAAdd.run

/-- Reverse Block 1 (Ops 06..01 rev) of `toom4InterpRevR34`. -/
theorem revR34_B1
    (y3_0 : Wire) (r0Hi r6Hi r1_1 r2_1 r3_136 r4_2 r5_8 : List Wire)
    (k01 k02 k03 k04 k05 k06 : List BankEntry) (p40 : Pool)
    (r1 r2_2 r2_orig : List Wire) (z7 w1c z8 z9 r4_2w : Wire)
    (p41 p42 p43 p44 p45 p46 p47 p48 p49 p51 p52 p53 p54 p55 : Pool)
    (q06 q05 q04 q03b q02 q01 : Program)
    (hnd : ([y3_0] ++ r0Hi ++ r6Hi ++ r1_1 ++ r2_1 ++ r3_136 ++ r4_2 ++ r5_8 ++
      keptWires k01 ++ keptWires k02 ++ keptWires k03 ++ keptWires k04 ++ keptWires k05 ++ keptWires k06 ++ p40).Nodup)
    (hr0 : r0Hi.length = 125) (hr6 : r6Hi.length = 126)
    (hr1_1 : r1_1.length = 131) (hr2_1 : r2_1.length = 131) (hr3_136 : r3_136.length = 136)
    (hr4_2 : r4_2.length = 134) (hr5_8 : r5_8.length = 136)
    (av0 a01 a02 a03 a04 a05 a06 : Nat)
    (hl01 : KbcLayout 0 132 (a01 - 1) k01) (h01_pos : 1 ≤ a01)
    (hl02 : KbcLayout 0 133 a02 k02) (hl03 : KbcLayout 0 132 a03 k03)
    (hl04 : KbcLayout 0 132 a04 k04) (hl05 : KbcLayout 0 132 a05 k05) (hl06 : KbcLayout 0 132 a06 k06)
    (hp40_l : p40.length = a06 + 1) (hp42_l : p42.length = a05) (hp43_l : p43.length = a04 + 1)
    (hp46_l : p46.length = a03 + 3) (hp49_l : p49.length = a02) (hp51_l : p51.length = a01 + 2)
    (hp54_l : p54.length = av0 - 2) (hav0_ge : 2 ≤ av0)
    (he_p41 : grow r1_1 1 p40 = (r1, p41))
    (he_p42 : subKBCRev r2_1 r1 k06 none none p41 = (q06, p42))
    (he_p43 : subKBCRev r1 (r5_8.drop 4) k05 none none p42 = (q05, p43))
    (he_p44 : alloc1 p43 = (z7, p44))
    (he_p45 : subKBCRev (y3_0 :: z7 :: r6Hi) r1 k04 none none p44 = (q04, p45))
    (he_p46 : release1 z7 p45 = p46)
    (he_p47 : alloc3 p46 = (w1c, z8, z9, p47))
    (he_p48 : subKBCRev (w1c :: z8 :: z9 :: r0Hi) r1 k03 none none p47 = (q03b, p48))
    (he_p49 : release [w1c, z8, z9] p48 = p49)
    (he_p51 : subKBCRev (r3_136.drop 3) r4_2.tail k02 none none p49 = (q02, p51))
    (he_p52 : alloc1 p51 = (r4_2w, p52))
    (he_p53 : lshiftAlloc r2_1 1 p52 = (r2_2, p53))
    (he_p54 : rsubKBCRev r1 r2_2 k01 p53 = (q01, p54))
    (he_p55 : shrinkTop r2_2 2 p54 = (r2_orig, p55))
    (y0r y1 y2 y3 : Nat) (hy0r : y0r < 2 ^ 63) (hy1 : y1 < 2 ^ 64) (hy2 : y2 < 2 ^ 64) (hy3 : y3 < 2 ^ 64)
    (s0 : State) (m : List Bool)
    (hy3_0 : (s0.basis y3_0).toNat = y3 % 2)
    (hv0 : regValue r0Hi s0.basis = (y0r * y0r + y0r) / 2)
    (hv6 : regValue r6Hi s0.basis = (y3 * y3) / 4)
    (hv1_1 : regValue r1_1 s0.basis = W4_Toom4_L2.ivL2_e1 y0r y1 y2 y3)
    (hv2_1 : regValue r2_1 s0.basis = iv_S1 y0r y1 y2 y3)
    (hv3_136 : NegR3Val y0r y1 y2 y3 r3_136 s0.basis)
    (hv4_2 : regValue r4_2 s0.basis = iv_S2 y0r y1 y2 y3)
    (hv5_8 : regValue r5_8 s0.basis = W4_Toom4_L2.ivL2_r5s y0r y1 y2 y3)
    (hk01 : RsubKbcKept (iv_r1 y0r y1 y2 y3) (iv_r2 y0r y1 y2 y3) k01 s0.basis)
    (hk02 : SubKbcKept (ivR34_nr3 y0r y1 y2 y3) (ivR34_nr4 y0r y1 y2 y3) false k02 s0.basis)
    (hk03 : SubKbcKept (iv_c0 y0r) (iv_r1 y0r y1 y2 y3) false k03 s0.basis)
    (hk04 : SubKbcKept (iv_c6 y3) (W4_Toom4_L2.ivL2_a3 y0r y1 y2 y3) false k04 s0.basis)
    (hk05 : SubKbcKept (W4_Toom4_L2.ivL2_a4 y0r y1 y2 y3) (iv_r5 y0r y1 y2 y3 / 2 ^ 4) false k05 s0.basis)
    (hk06 : SubKbcKept (iv_S1 y0r y1 y2 y3) (W4_Toom4_L2.ivL2_a4 y0r y1 y2 y3) false k06 s0.basis)
    (hz_p40 : AllZero p40 s0.basis) :
    let r4_orig := r4_2.headD 0 :: (r4_2.tail.drop 132).headD 0 :: r4_2w :: r4_2.tail.take 132
    ∃ out : State,
      run (q06 ++ q05 ++ q04 ++ ([.X w1c] ++ q03b ++ [.X w1c]) ++ q02 ++ q01) m s0 = out ∧
      out.phase = s0.phase ∧
      regValue r1 out.basis = iv_r1 y0r y1 y2 y3 ∧
      regValue r2_orig out.basis = iv_r2 y0r y1 y2 y3 ∧
      NegR3Val y0r y1 y2 y3 r3_136 out.basis ∧
      NegR4Val y0r y1 y2 y3 r4_orig out.basis ∧
      regValue r5_8 out.basis = iv_r5 y0r y1 y2 y3 ∧
      AllZero p55 out.basis ∧
      r1.length = 132 ∧ r2_orig.length = 130 ∧ r4_orig.length = 135 ∧
      (∀ w, r1.count w + r2_orig.count w + r4_orig.count w + p55.count w =
        r1_1.count w + r2_1.count w + r4_2.count w + (keptWires k01).count w +
        (keptWires k02).count w + (keptWires k03).count w + (keptWires k04).count w +
        (keptWires k05).count w + (keptWires k06).count w + p40.count w) ∧
      ∀ q, q ∉ r1_1 ++ r2_1 ++ r4_2 ++ r5_8 ++ keptWires k01 ++ keptWires k02 ++ keptWires k03 ++ keptWires k04 ++ keptWires k05 ++ keptWires k06 ++ p40 →
        out.basis q = s0.basis q := by
  intro r4_orig
  have hy0 : iv_y0 y0r < 2 ^ 64 := by unfold iv_y0; omega
  obtain ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6⟩ := coeff_bounds (iv_y0 y0r) y1 y2 y3 hy0 hy1 hy2 hy3
  have hr1_lt : iv_r1 y0r y1 y2 y3 < 2 ^ 132 := by
    have h : iv_y0 y0r + y1 + y2 + y3 < 4 * 2 ^ 64 := by omega
    unfold iv_r1
    calc (iv_y0 y0r + y1 + y2 + y3) * (iv_y0 y0r + y1 + y2 + y3)
        < (4 * 2 ^ 64) * (4 * 2 ^ 64) := Nat.mul_lt_mul_of_lt_of_lt h h
      _ = 2 ^ 132 := by norm_num
  have hr2_lt : iv_r2 y0r y1 y2 y3 < 2 ^ 130 := by
    have hdiff : ((iv_y0 y0r + y2 : Nat) - (y1 + y3 : Nat) : Int).natAbs < 2 * 2 ^ 64 := by omega
    unfold iv_r2
    calc ((iv_y0 y0r + y2 : Nat) - (y1 + y3 : Nat) : Int).natAbs * ((iv_y0 y0r + y2 : Nat) - (y1 + y3 : Nat) : Int).natAbs
        < (2 * 2 ^ 64) * (2 * 2 ^ 64) := Nat.mul_lt_mul_of_lt_of_lt hdiff hdiff
      _ = 2 ^ 130 := by norm_num
  have hr5_lt : iv_r5 y0r y1 y2 y3 < 2 ^ 136 := by
    have h : 8 * iv_y0 y0r + 4 * y1 + 2 * y2 + y3 < 15 * 2 ^ 64 := by omega
    unfold iv_r5
    calc (8 * iv_y0 y0r + 4 * y1 + 2 * y2 + y3) * (8 * iv_y0 y0r + 4 * y1 + 2 * y2 + y3)
        < (15 * 2 ^ 64) * (15 * 2 ^ 64) := Nat.mul_lt_mul_of_lt_of_lt h h
      _ ≤ 2 ^ 136 := by norm_num
  have ha3_lt : W4_Toom4_L2.ivL2_a3 y0r y1 y2 y3 < 2 ^ 132 := by unfold W4_Toom4_L2.ivL2_a3; omega
  have ha4_lt : W4_Toom4_L2.ivL2_a4 y0r y1 y2 y3 < 2 ^ 132 := by unfold W4_Toom4_L2.ivL2_a4; omega
  obtain ⟨mx5, m01, hr⟩ := run_append2 _ _ m s0; rw [hr]; clear hr
  obtain ⟨mx4, m02, hr⟩ := run_append2 _ _ mx5 s0; rw [hr]; clear hr
  obtain ⟨mx3, m03, hr⟩ := run_append2 _ _ mx4 s0; rw [hr]; clear hr
  obtain ⟨mx2, m04, hr⟩ := run_append2 _ _ mx3 s0; rw [hr]; clear hr
  obtain ⟨m06, m05, hr⟩ := run_append2 _ _ mx2 s0; rw [hr]; clear hr
  -- rev06: grow r1_1 1; subKBCRev r2_1 r1 k06
  have hP41 := grow_perm r1_1 1 p40 (by omega); rw [he_p41] at hP41; dsimp only at hP41
  have hl_r1 : r1.length = 132 := by omega
  have hpl_p41 : p41.length = a06 := by omega
  obtain ⟨hv_r1, hz_p41⟩ := grow_val_allZero he_p41 (by omega) hz_p40
  have hC41 : ∀ w, r1.count w + p41.count w = r1_1.count w + p40.count w := fun w => by
    have := hP41.2.2.count_eq (a := w); simp only [List.count_append] at *; omega
  have hnd06 : (r2_1 ++ r1 ++ W4_Toom4_Sem.optL none ++ W4_Toom4_Sem.optL none ++ keptWires k06 ++ p41).Nodup :=
    nodup_of_count_le_local hnd fun w => by have := hC41 w; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega
  have ho06 := subKBCRev_spec r2_1 r1 k06 none none p41 hnd06 (by omega) (by omega)
    a06 (by rw [hl_r1]; exact hl06) (by omega) (iv_S1 y0r y1 y2 y3) (W4_Toom4_L2.ivL2_a4 y0r y1 y2 y3) false
    (by rw [hl_r1]; exact ha4_lt) s0 m06 hz_p41 hv2_1
    (by rw [hl_r1, hv_r1, hv1_1, Bool.toNat_false, Nat.add_zero]; exact (W4_Toom4_L2.interpL2_arith y0r y1 y2 y3 hy0r hy1 hy2 hy3).f06.symm)
    rfl hk06
  rw [he_p42] at ho06; dsimp only at ho06
  generalize hs1e : run q06 m06 s0 = s1 at *
  have hC42 : ∀ w, r1.count w + p42.count w = r1_1.count w + (keptWires k06).count w + p40.count w := fun w => by
    have := hC41 w; have := ho06.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at *; omega
  have hs1_p42_0 : AllZero p42 s1.basis := fun w hw => by
    have hm := ho06.2.2.2.2.1.subset hw
    simp only [List.mem_append] at hm
    rcases hm with h1 | h2
    · exact ho06.2.2.2.1 w h1
    · rw [ho06.2.2.2.2.2 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hC42 u; have := ho06.2.2.2.2.1.count_eq (a := u); simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega) h2)]
      exact hz_p41 w h2
  have hfr1_not : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r0Hi ++ r6Hi ++ r2_1 ++ r3_136 ++ r4_2 ++ r5_8 ++ keptWires k01 ++ keptWires k02 ++ keptWires k03 ++ keptWires k04 ++ keptWires k05).count w) →
      ∀ q ∈ sub, s1.basis q = s0.basis q := fun sub hle q hq =>
    ho06.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hle u; have := hC42 u; have := ho06.2.2.2.2.1.count_eq (a := u); simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega) hq)
  -- rev05: subKBCRev r1 (r5_8.drop 4) k05
  have hs1_r5_8 : regValue r5_8 s1.basis = W4_Toom4_L2.ivL2_r5s y0r y1 y2 y3 :=
    (regValue_congr r5_8 _ _ (hfr1_not r5_8 (fun u => by simp only [List.count_append, List.count_cons, List.count_nil] at *; omega))).trans hv5_8
  have hnd05 : (r1 ++ r5_8.drop 4 ++ W4_Toom4_Sem.optL none ++ W4_Toom4_Sem.optL none ++ keptWires k05 ++ p42).Nodup :=
    nodup_of_count_le_local hnd fun w => by
      have := hC42 w; have := W4_Toom4_Sem.count_drop_le r5_8 4 w; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega
  have ho05 := subKBCRev_spec r1 (r5_8.drop 4) k05 none none p42 hnd05 (by simp; omega) (by simp; omega)
    a05 (by simp [hr5_8]; exact hl05) (by omega) (W4_Toom4_L2.ivL2_a4 y0r y1 y2 y3) (iv_r5 y0r y1 y2 y3 / 2 ^ 4) false
    (by simp [hr5_8]; omega) s1 m05 hs1_p42_0 ho06.2.1
    (by rw [regValue_drop_eq, hs1_r5_8, show (r5_8.drop 4).length = 132 by simp [hr5_8], Bool.toNat_false, Nat.add_zero]
        have := (W4_Toom4_L2.interpL2_arith y0r y1 y2 y3 hy0r hy1 hy2 hy3).f05; omega)
    rfl (hk05.congr (hfr1_not _ (fun u => by simp only [List.count_append, List.count_cons, List.count_nil] at *; omega)))
  rw [he_p43] at ho05; dsimp only at ho05
  generalize hs2e : run q05 m05 s1 = s2 at *
  have hC43 : ∀ w, r1.count w + p43.count w = r1_1.count w + (keptWires k05).count w + (keptWires k06).count w + p40.count w := fun w => by
    have := hC42 w; have := ho05.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at *; omega
  have hs2_r5_8 : regValue r5_8 s2.basis = iv_r5 y0r y1 y2 y3 := by
    rw [regValue_drop_take_split r5_8 4 s2.basis,
        regValue_congr (r5_8.take 4) _ _ (fun q hq => ho05.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := hC43 u; have := count_take_drop_eq r5_8 4 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega) hq)),
        ho05.2.1]
    have hlo : regValue (r5_8.take 4) s1.basis = iv_r5 y0r y1 y2 y3 % 2 ^ 4 := by
      have hsp := regValue_drop_take_split r5_8 4 s1.basis
      have hlt : regValue (r5_8.take 4) s1.basis < 2 ^ 4 := by
        have := regValue_lt (r5_8.take 4) s1.basis; rw [List.length_take, Nat.min_eq_left (by omega)] at this; exact this
      rw [hs1_r5_8] at hsp; have := (W4_Toom4_L2.interpL2_arith y0r y1 y2 y3 hy0r hy1 hy2 hy3).f05; omega
    rw [hlo]; omega
  have hs2_p43_0 : AllZero p43 s2.basis := fun w hw => by
    have hm := ho05.2.2.2.2.1.subset hw
    simp only [List.mem_append] at hm
    rcases hm with h1 | h2
    · exact ho05.2.2.2.1 w h1
    · rw [ho05.2.2.2.2.2 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hC43 u; have := ho05.2.2.2.2.1.count_eq (a := u); have := W4_Toom4_Sem.count_drop_le r5_8 4 u
        simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega) h2)]
      exact hs1_p42_0 w h2
  have hfr2_not : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r0Hi ++ r6Hi ++ r1 ++ r2_1 ++ r3_136 ++ r4_2 ++ keptWires k01 ++ keptWires k02 ++ keptWires k03 ++ keptWires k04).count w) →
      ∀ q ∈ sub, s2.basis q = s1.basis q := fun sub hle q hq =>
    ho05.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hle u; have := hC43 u; have := ho05.2.2.2.2.1.count_eq (a := u); have := W4_Toom4_Sem.count_drop_le r5_8 4 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega) hq)
  -- rev04: alloc1; subKBCRev (y3_0 :: z7 :: r6Hi) r1 k04; release1
  have ha44p := alloc1_perm p43 (by omega); rw [he_p44] at ha44p; dsimp only at ha44p
  have hpl_p44 : p44.length = a04 := by omega
  have hs2_z7 : s2.basis z7 = false := hs2_p43_0 z7 (ha44p.2.subset (by simp))
  have hs2_p44_0 : AllZero p44 s2.basis := fun w hw => hs2_p43_0 w (ha44p.2.subset (by simp [hw]))
  have hC44 : ∀ w, r1.count w + [z7].count w + p44.count w =
      r1_1.count w + (keptWires k05).count w + (keptWires k06).count w + p40.count w := fun w => by
    have := hC43 w; have := ha44p.2.count_eq (a := w); simp only [List.count_append, List.count_cons, List.count_nil] at *; omega
  have hs2_c6 : regValue (y3_0 :: z7 :: r6Hi) s2.basis = iv_c6 y3 := by
    rw [regValue_cons_eq, regValue_cons_eq,
        hfr2_not [y3_0] (fun u => by simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) y3_0 (by simp),
        hfr1_not [y3_0] (fun u => by simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) y3_0 (by simp), hy3_0,
        hs2_z7, Bool.toNat_false, Nat.zero_add,
        regValue_congr r6Hi _ _ (fun q hq =>
          (hfr2_not r6Hi (fun u => by simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) q hq).trans
          (hfr1_not r6Hi (fun u => by simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) q hq)), hv6]
    exact c6_val_eq y3
  have hnd04 : (y3_0 :: z7 :: r6Hi ++ r1 ++ W4_Toom4_Sem.optL none ++ W4_Toom4_Sem.optL none ++ keptWires k04 ++ p44).Nodup :=
    nodup_of_count_le_local hnd fun w => by
      have := hC44 w; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega
  have ho04 := subKBCRev_spec (y3_0 :: z7 :: r6Hi) r1 k04 none none p44 hnd04 (by omega) (by simp; omega)
    a04 (by rw [hl_r1]; exact hl04) (by omega) (iv_c6 y3) (W4_Toom4_L2.ivL2_a3 y0r y1 y2 y3) false
    (by rw [hl_r1]; exact ha3_lt) s2 m04 hs2_p44_0 hs2_c6
    (by rw [hl_r1, regValue_congr r1 _ _ (hfr2_not r1 (fun u => by simp only [List.count_append, List.count_cons, List.count_nil] at *; omega)), ho06.2.1, Bool.toNat_false, Nat.add_zero]; exact (W4_Toom4_L2.interpL2_arith y0r y1 y2 y3 hy0r hy1 hy2 hy3).f04.symm)
    rfl (hk04.congr (fun q hq =>
      (hfr2_not _ (fun u => by simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) q hq).trans
      (hfr1_not _ (fun u => by simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) q hq)))
  rw [he_p45] at ho04; dsimp only at ho04
  generalize hs3e : run q04 m04 s2 = s3 at *
  have hrel46 := release1_perm z7 p45; rw [he_p46] at hrel46
  have hC46 : ∀ w, r1.count w + p46.count w =
      r1_1.count w + (keptWires k04).count w + (keptWires k05).count w + (keptWires k06).count w + p40.count w := fun w => by
    have := hC44 w; have := ho04.2.2.2.2.1.count_eq (a := w); have := hrel46.2.count_eq (a := w)
    simp only [List.count_append, List.count_cons, List.count_nil] at *; omega
  have hs3_p46_0 : AllZero p46 s3.basis :=
    allZero_release1_r34 he_p46
      ((ho04.2.2.2.2.2 z7 (W4_Toom4_Sem7a.not_mem_of_nodup_add_count (sub1 := [z7]) hnd (fun u => by
        have := hC46 u; have := hrel46.2.count_eq (a := u); have := ho04.2.2.2.2.1.count_eq (a := u)
        simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega) (q := z7) (by simp))).trans hs2_z7)
      (fun w hw => by
        have hm := ho04.2.2.2.2.1.subset hw
        simp only [List.mem_append] at hm
        rcases hm with h1 | h2
        · exact ho04.2.2.2.1 w h1
        · rw [ho04.2.2.2.2.2 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
            have := hC46 u; have := hrel46.2.count_eq (a := u); have := ho04.2.2.2.2.1.count_eq (a := u)
            simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega) h2)]
          exact hs2_p44_0 w h2)
  have hfr3_not : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r0Hi ++ r6Hi ++ r2_1 ++ r3_136 ++ r4_2 ++ r5_8 ++ keptWires k01 ++ keptWires k02 ++ keptWires k03).count w) →
      ∀ q ∈ sub, s3.basis q = s2.basis q := fun sub hle q hq =>
    ho04.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hle u; have := hC46 u; have := hrel46.2.count_eq (a := u); have := ho04.2.2.2.2.1.count_eq (a := u); simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega) hq)
  -- rev03: alloc3; subKBCRev_r0_wrap_spec; release
  have ha47p := alloc3_perm p46 (by omega); rw [he_p47] at ha47p; dsimp only at ha47p
  have hpl_p47 : p47.length = a03 := by omega
  have hs3_w : AllZero [w1c, z8, z9] s3.basis :=
    allZero_sub_r34 (fun w => by have := ha47p.2.count_eq (a := w); simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) hs3_p46_0
  have hs3_p47_0 : AllZero p47 s3.basis :=
    allZero_sub_r34 (fun w => by have := ha47p.2.count_eq (a := w); simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) hs3_p46_0
  have hC47 : ∀ w, r1.count w + [w1c, z8, z9].count w + p47.count w =
      r1_1.count w + (keptWires k04).count w + (keptWires k05).count w + (keptWires k06).count w + p40.count w := fun w => by
    have := hC46 w; have := ha47p.2.count_eq (a := w); simp only [List.count_append, List.count_cons, List.count_nil] at *; omega
  have hfr30_noR5 : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r0Hi ++ r6Hi ++ r2_1 ++ r3_136 ++ r4_2 ++ keptWires k01 ++ keptWires k02 ++ keptWires k03).count w) →
      ∀ q ∈ sub, s3.basis q = s0.basis q := fun sub hle q hq =>
    (hfr3_not sub (fun u => by have := hle u; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) q hq).trans
    ((hfr2_not sub (fun u => by have := hle u; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) q hq).trans
     (hfr1_not sub (fun u => by have := hle u; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) q hq))
  have hnd03 : (w1c :: z8 :: z9 :: r0Hi ++ r1 ++ keptWires k03 ++ p47).Nodup :=
    nodup_of_count_le_local hnd fun w => by
      have := hC47 w; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega
  have ho03 := subKBCRev_r0_wrap_spec w1c z8 z9 r0Hi r1 k03 p47 hnd03 (by omega) (by omega)
    a03 (by rw [hl_r1]; exact hl03) (by omega) y0r (iv_r1 y0r y1 y2 y3) hy0r (by rw [hl_r1]; exact hr1_lt)
    s3 m03 (hs3_w w1c (by simp)) (hs3_w z8 (by simp)) (hs3_w z9 (by simp))
    ((regValue_congr r0Hi _ _ (hfr30_noR5 r0Hi (fun u => by simp only [List.count_append, List.count_cons, List.count_nil] at *; omega))).trans hv0)
    (by rw [hl_r1, ho04.2.1]; exact (W4_Toom4_L2.interpL2_arith y0r y1 y2 y3 hy0r hy1 hy2 hy3).f03.symm)
    (hk03.congr (hfr30_noR5 _ (fun u => by simp only [List.count_append, List.count_cons, List.count_nil] at *; omega))) hs3_p47_0
  rw [he_p48] at ho03; dsimp only at ho03
  generalize hs4e : run ([.X w1c] ++ q03b ++ [.X w1c]) m03 s3 = s4 at *
  have hrel49 := release_perm [w1c, z8, z9] p48; rw [he_p49] at hrel49
  have hC49 : ∀ w, r1.count w + p49.count w =
      r1_1.count w + (keptWires k03).count w + (keptWires k04).count w + (keptWires k05).count w + (keptWires k06).count w + p40.count w := fun w => by
    have := hC47 w; have := ho03.2.2.2.1.count_eq (a := w); have := hrel49.2.count_eq (a := w)
    simp only [List.count_append, List.count_cons, List.count_nil] at *; omega
  have hs4_p49_0 : AllZero p49 s4.basis :=
    allZero_release_r34 he_p49
      (fun w hw => (ho03.2.2.2.2 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hC49 u; have := hrel49.2.count_eq (a := u); have := ho03.2.2.2.1.count_eq (a := u)
        simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) hw)).trans (hs3_w w hw))
      (fun w hw => by
        have hm := ho03.2.2.2.1.subset hw
        simp only [List.mem_append] at hm
        rcases hm with h1 | h2
        · exact ho03.2.2.1 w h1
        · rw [ho03.2.2.2.2 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
            have := hC49 u; have := hrel49.2.count_eq (a := u); have := ho03.2.2.2.1.count_eq (a := u)
            simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) h2)]
          exact hs3_p47_0 w h2)
  have hfr40_noR5 : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r0Hi ++ r6Hi ++ r2_1 ++ r3_136 ++ r4_2 ++ keptWires k01 ++ keptWires k02).count w) →
      ∀ q ∈ sub, s4.basis q = s0.basis q := fun sub hle q hq =>
    (ho03.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hle u; have := hC47 u; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) hq)).trans
    (hfr30_noR5 sub (fun u => by have := hle u; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) q hq)
  -- rev02: subKBCRev (r3_136.drop 3) r4_2.tail k02
  rcases hr4_cons : r4_2 with _ | ⟨r4_0, r4_133⟩
  · simp [hr4_cons] at hr4_2
  simp only [hr4_cons, List.length_cons] at hr4_2
  have hr4_orig_eq : r4_orig = r4_0 :: (r4_133.drop 132).headD 0 :: r4_2w :: r4_133.take 132 := by
    dsimp only [r4_orig]; rw [hr4_cons]; simp only [List.headD_cons, List.tail_cons]
  simp only [hr4_cons, List.headD_cons, List.tail_cons] at *
  have hs4_r4_v : regValue (r4_0 :: r4_133) s4.basis = iv_S2 y0r y1 y2 y3 :=
    (regValue_congr (r4_0 :: r4_133) _ _ (hfr40_noR5 (r4_0 :: r4_133) (fun u => by simp only [List.count_append, List.count_cons, List.count_nil] at *; omega))).trans hv4_2
  have hs4_r4_0 : s4.basis r4_0 = false := by
    rw [regValue_cons_eq] at hs4_r4_v
    have hev := (r34_arith_facts y0r y1 y2 y3 hy0r hy1 hy2 hy3).1.2.1
    cases hb : s4.basis r4_0 <;> (simp [hb] at hs4_r4_v ⊢; try omega)
  have hs4_r4_133 : regValue r4_133 s4.basis = iv_S2 y0r y1 y2 y3 / 2 := by
    rw [regValue_cons_eq, hs4_r4_0, Bool.toNat_false, Nat.zero_add] at hs4_r4_v; omega
  have hs4_r3d3 : regValue (r3_136.drop 3) s4.basis = ivR34_nr3 y0r y1 y2 y3 :=
    (regValue_congr (r3_136.drop 3) _ _ (fun q hq => hfr40_noR5 r3_136 (fun u => by simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) q (List.mem_of_mem_drop hq))).trans hv3_136.2.2.2
  have hnd02 : (r3_136.drop 3 ++ r4_133 ++ W4_Toom4_Sem.optL none ++ W4_Toom4_Sem.optL none ++ keptWires k02 ++ p49).Nodup :=
    nodup_of_count_le_local hnd fun w => by
      have := hC49 w; have := W4_Toom4_Sem.count_drop_le r3_136 3 w; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega
  have ho02 := subKBCRev_spec (r3_136.drop 3) r4_133 k02 none none p49 hnd02 (by omega) (by simp; omega)
    a02 (by rw [show r4_133.length = 133 by omega]; exact hl02) (by omega) (ivR34_nr3 y0r y1 y2 y3) (ivR34_nr4 y0r y1 y2 y3) false
    (by rw [show r4_133.length = 133 by omega]; unfold ivR34_nr4; exact Nat.mod_lt _ (by decide)) s4 m02 hs4_p49_0 hs4_r3d3
    (by rw [show r4_133.length = 133 by omega, hs4_r4_133, Bool.toNat_false, Nat.add_zero]; exact (r34_arith_facts y0r y1 y2 y3 hy0r hy1 hy2 hy3).1.1.symm)
    rfl (hk02.congr (hfr40_noR5 _ (fun u => by simp only [List.count_append, List.count_cons, List.count_nil] at *; omega)))
  rw [he_p51] at ho02; dsimp only at ho02
  generalize hs5e : run q02 m02 s4 = s5 at *
  have hC51 : ∀ w, r1.count w + p51.count w =
      r1_1.count w + (keptWires k02).count w + (keptWires k03).count w + (keptWires k04).count w + (keptWires k05).count w + (keptWires k06).count w + p40.count w := fun w => by
    have := hC49 w; have := ho02.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at *; omega
  have hs5_p51_0 : AllZero p51 s5.basis := fun w hw => by
    have hm := ho02.2.2.2.2.1.subset hw
    simp only [List.mem_append] at hm
    rcases hm with h1 | h2
    · exact ho02.2.2.2.1 w h1
    · rw [ho02.2.2.2.2.2 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hC51 u; have := ho02.2.2.2.2.1.count_eq (a := u); have := W4_Toom4_Sem.count_drop_le r3_136 3 u
        simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega) h2)]
      exact hs4_p49_0 w h2
  have hfr5_not : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r0Hi ++ r6Hi ++ r1 ++ r2_1 ++ r3_136 ++ [r4_0] ++ keptWires k01).count w) →
      ∀ q ∈ sub, s5.basis q = s4.basis q := fun sub hle q hq =>
    ho02.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hle u; have := hC49 u; have := W4_Toom4_Sem.count_drop_le r3_136 3 u
      simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega) hq)
  -- rev01: alloc1 r4_2w; lshiftAlloc r2_1 1; rsubKBCRev r1 r2_2 k01; shrinkTop r2_2 2
  have ha52p := alloc1_perm p51 (by omega); rw [he_p52] at ha52p; dsimp only at ha52p
  have hpl_p52 : p52.length = a01 + 1 := by omega
  have hs5_r4_2w : s5.basis r4_2w = false := hs5_p51_0 r4_2w (ha52p.2.subset (by simp))
  have hs5_p52_0 : AllZero p52 s5.basis := fun w hw => hs5_p51_0 w (ha52p.2.subset (by simp [hw]))
  have hP53 := lshiftAlloc_perm r2_1 1 p52 (by omega); rw [he_p53] at hP53; dsimp only at hP53
  have hl_r2_2 : r2_2.length = 132 := by omega
  have hpl_p53 : p53.length = a01 := by omega
  obtain ⟨hv_r2_2, hs5_p53_0⟩ := lshiftAlloc_val_allZero he_p53 (by omega) hs5_p52_0
  have hC53 : ∀ w, r1.count w + r2_2.count w + [r4_2w].count w + p53.count w =
      r1_1.count w + r2_1.count w + (keptWires k02).count w + (keptWires k03).count w + (keptWires k04).count w + (keptWires k05).count w + (keptWires k06).count w + p40.count w := fun w => by
    have := hC51 w; have := ha52p.2.count_eq (a := w); have := hP53.2.2.count_eq (a := w)
    simp only [List.count_append, List.count_cons, List.count_nil] at *; omega
  have hs5_r1 : regValue r1 s5.basis = iv_r1 y0r y1 y2 y3 :=
    (regValue_congr r1 _ _ (hfr5_not r1 (fun u => by simp only [List.count_append, List.count_cons, List.count_nil] at *; omega))).trans ho03.2.1
  have hs5_r2_2 : regValue r2_2 s5.basis = (iv_r1 y0r y1 y2 y3 + 2 ^ 132 - iv_r2 y0r y1 y2 y3) % 2 ^ 132 := by
    rw [hv_r2_2, regValue_congr r2_1 _ _ (fun q hq =>
      (hfr5_not r2_1 (fun u => by simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) q hq).trans
      (hfr40_noR5 r2_1 (fun u => by simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) q hq)), hv2_1]
    exact (W4_Toom4_L2.interpL2_arith y0r y1 y2 y3 hy0r hy1 hy2 hy3).f01.symm
  have hnd01 : (r1 ++ r2_2 ++ keptWires k01 ++ p53).Nodup :=
    nodup_of_count_le_local hnd fun w => by have := hC53 w; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega
  have ho01 := rsubKBCRev_spec r1 r2_2 k01 p53 hnd01 (by omega) (by omega)
    (a01 - 1) (by rw [hl_r2_2]; exact hl01) (by omega) (iv_r1 y0r y1 y2 y3) (iv_r2 y0r y1 y2 y3)
    (by rw [hl_r2_2]; omega) s5 m01 hs5_p53_0 hs5_r1 (by rw [hl_r2_2]; exact hs5_r2_2)
    (hk01.congr (fun q hq =>
      (hfr5_not _ (fun u => by simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) q hq).trans
      (hfr40_noR5 _ (fun u => by simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) q hq)))
  rw [he_p54] at ho01; dsimp only at ho01
  generalize hs6e : run q01 m01 s5 = s6 at *
  have hC54 : ∀ w, r1.count w + r2_2.count w + [r4_2w].count w + p54.count w =
      r1_1.count w + r2_1.count w + (keptWires k01).count w + (keptWires k02).count w + (keptWires k03).count w + (keptWires k04).count w + (keptWires k05).count w + (keptWires k06).count w + p40.count w := fun w => by
    have := hC53 w; have := ho01.2.2.2.1.count_eq (a := w); simp only [List.count_append] at *; omega
  have hs6_p54_0 : AllZero p54 s6.basis := fun w hw => by
    have hm := ho01.2.2.2.1.subset hw
    simp only [List.mem_append] at hm
    rcases hm with h1 | h2
    · exact ho01.2.2.1 w h1
    · rw [ho01.2.2.2.2 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hC54 u; have := ho01.2.2.2.1.count_eq (a := u); simp only [List.count_append] at *; omega) h2)]
      exact hs5_p53_0 w h2
  have hsh := shrinkTop_perm r2_2 2 p54 (by omega); rw [he_p55] at hsh; dsimp only at hsh
  have hl_r2_orig : r2_orig.length = 130 := by omega
  obtain ⟨hvr_r2_orig, hs6_p55_0⟩ := shrinkTop_val_allZero he_p55 (by omega)
    (by rw [ho01.2.1, hl_r2_2]; exact hr2_lt) hs6_p54_0
  have hC55 : ∀ w, r1.count w + r2_orig.count w + r4_orig.count w + p55.count w =
      r1_1.count w + r2_1.count w + (r4_0 :: r4_133).count w + (keptWires k01).count w +
      (keptWires k02).count w + (keptWires k03).count w + (keptWires k04).count w +
      (keptWires k05).count w + (keptWires k06).count w + p40.count w := fun w => by
    have := hC54 w; have := hsh.2.2.count_eq (a := w); have := count_top1_eq r4_133 132 (by omega) w
    simp only [hr4_orig_eq, List.count_append, List.count_cons, List.count_nil] at *; omega
  have hfr6_not : ∀ sub : List Wire, (∀ w, sub.count w ≤ (r1 ++ r3_136 ++ (r4_0 :: r4_133) ++ [r4_2w]).count w) →
      ∀ q ∈ sub, s6.basis q = s5.basis q := fun sub hle q hq =>
    ho01.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hle u; have := hC53 u; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) hq)
  have hs6_r4 : NegR4Val y0r y1 y2 y3 r4_orig s6.basis := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [hr4_orig_eq, List.headD_cons]
      rw [hfr6_not [r4_0] (fun u => by simp only [List.count_append, List.count_cons, List.count_nil]; omega) r4_0 (by simp),
          hfr5_not [r4_0] (fun u => by simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) r4_0 (by simp), hs4_r4_0]
    · simp only [hr4_orig_eq, List.drop_succ_cons, List.drop_zero, List.headD_cons]
      rw [hfr6_not [r4_2w] (fun u => by simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) r4_2w (by simp), hs5_r4_2w]
    · simp only [hr4_orig_eq, List.drop_succ_cons, List.drop_zero, List.headD_cons]
      have h_inv := r34_r4_133_inv hy0r hy1 hy2 hy3 (by omega : r4_133.length = 133) rfl ho02.2.1
      rw [regValue_congr (r4_133.take 132) _ _ (fun q hq => hfr6_not r4_133 (fun u => by simp only [List.count_append, List.count_cons, List.count_nil]; omega) q (List.mem_of_mem_take hq)),
          hfr6_not r4_133 (fun u => by simp only [List.count_append, List.count_cons, List.count_nil]; omega) _ (headD_drop_mem r4_133 132 (by omega))]
      exact h_inv
  have hs6_r3 : NegR3Val y0r y1 y2 y3 r3_136 s6.basis := by
    have hr3_eq : ∀ q ∈ r3_136, s6.basis q = s0.basis q := fun q hq =>
      (hfr6_not r3_136 (fun u => by simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) q hq).trans
      ((hfr5_not r3_136 (fun u => by simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) q hq).trans
       (hfr40_noR5 r3_136 (fun u => by simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) q hq))
    exact ⟨(hr3_eq _ (headD_drop_mem r3_136 0 (by omega))).trans hv3_136.1,
           (hr3_eq _ (headD_drop_mem r3_136 1 (by omega))).trans hv3_136.2.1,
           (hr3_eq _ (headD_drop_mem r3_136 2 (by omega))).trans hv3_136.2.2.1,
           (regValue_congr (r3_136.drop 3) _ _ (fun q hq => hr3_eq q (List.mem_of_mem_drop hq))).trans hv3_136.2.2.2⟩
  have hfr_all : ∀ q, q ∉ r1_1 ++ r2_1 ++ (r4_0 :: r4_133) ++ r5_8 ++ keptWires k01 ++ keptWires k02 ++ keptWires k03 ++ keptWires k04 ++ keptWires k05 ++ keptWires k06 ++ p40 →
      s6.basis q = s0.basis q := fun q hq => by
    have hq' : ∀ sub : List Wire, (∀ w, sub.count w ≤ (r1_1 ++ r2_1 ++ (r4_0 :: r4_133) ++ r5_8 ++ keptWires k01 ++ keptWires k02 ++ keptWires k03 ++ keptWires k04 ++ keptWires k05 ++ keptWires k06 ++ p40).count w) → q ∉ sub :=
      fun sub hle hm => hq (count_mem_of_le hle hm)
    rw [ho01.2.2.2.2 q (hq' _ (fun u => by have := hC53 u; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega)),
        ho02.2.2.2.2.2 q (hq' _ (fun u => by have := hC49 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega)),
        ho03.2.2.2.2 q (hq' _ (fun u => by have := hC47 u; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega)),
        ho04.2.2.2.2.2 q (hq' _ (fun u => by have := hC44 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega)),
        ho05.2.2.2.2.2 q (hq' _ (fun u => by have := hC42 u; have := W4_Toom4_Sem.count_drop_le r5_8 4 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega)),
        ho06.2.2.2.2.2 q (hq' _ (fun u => by have := hC41 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega))]
  exact ⟨s6, rfl, by rw [ho01.1, ho02.1, ho03.1, ho04.1, ho05.1, ho06.1],
    (regValue_congr r1 _ _ (hfr6_not r1 (fun u => by simp only [List.count_append, List.count_cons, List.count_nil] at *; omega))).trans hs5_r1,
    hvr_r2_orig.trans ho01.2.1, hs6_r3, hs6_r4,
    (regValue_congr r5_8 _ _ (fun q hq =>
      (ho01.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hC53 u; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) hq)).trans
      ((ho02.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hC49 u; have := W4_Toom4_Sem.count_drop_le r3_136 3 u
        simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega) hq)).trans
       ((ho03.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hC47 u; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) hq)).trans
        (ho04.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hC44 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega) hq)))))).trans hs2_r5_8,
    hs6_p55_0, hl_r1, hl_r2_orig,
    by simp only [hr4_orig_eq, List.length_append, List.length_cons, List.length_take, List.length_nil]; omega,
    hC55, hfr_all⟩


end InterpR34Sem

end ECDSAAdd.Entrant.OptSquareR34

end Consolidated_OptSquareR34Part7

-- ===== Consolidated OptSquareR34Part8 =====
section Consolidated_OptSquareR34Part8

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.OptSquareR34

open ECDSAAdd ECDSAAdd.Secp256k1 ECDSAAdd.Arithmetic ECDSAAdd.Entrant
open W4_Toom4_Square W4_Toom4_Sem W4_Toom4_Arith7 W4_Toom4_Sem7a

section InterpR34Sem

attribute [local irreducible]
  alloc alloc1 alloc2 alloc3 release release1
  grow shrinkTop rshiftRelease lshiftAlloc
  addKBC addKBCRev subKBC subKBCRev rsubKBC rsubKBCRev
  exactDiv3KBC exactMul3KBC exactDiv9KBC exactMul9KBC exactDiv15KBC exactMul15KBC
  ECDSAAdd.run

/-- Complete reverse 21-op interpolation spec for `toom4InterpRevR34`,
    directly reusing `W4_Toom4_L2.revL2_B4` for Ops 21..17 rev! -/
theorem toom4InterpRevR34_spec (y3_0 : Wire) (I : InterpRegs) (K : InterpKeptR34) (pool : Pool)
    (hnd : ([y3_0] ++ W4_Toom4_Sem7a.interpRegsWires I ++ interpKeptWiresR34 K ++ pool).Nodup)
    (hI : InterpRegsLenR34 I)
    (av : InterpAvR34) (havRel : InterpAvRelR34 K pool.length av) (hLay : InterpKeptLayoutsR34 K av)
    (y0r y1 y2 y3 : Nat) (hy0r : y0r < 2 ^ 63) (hy1 : y1 < 2 ^ 64) (hy2 : y2 < 2 ^ 64) (hy3 : y3 < 2 ^ 64)
    (s0 : State) (m : List Bool)
    (hy3_0 : (s0.basis y3_0).toNat = y3 % 2)
    (hIv : InterpValuesR34 y0r y1 y2 y3 I s0.basis)
    (hKb : InterpKeptBitsR34 y0r y1 y2 y3 K s0.basis)
    (hpool0 : AllZero pool s0.basis) :
    let res := toom4InterpRevR34 y3_0 I K pool
    let L := res.2.1
    let p44 := res.2.2
    let out := run res.1 m s0
    W4_Toom4_Sem7a.LeafRegsLen L ∧
    List.Perm (W4_Toom4_Sem7a.leafRegsWires L ++ p44)
      (W4_Toom4_Sem7a.interpRegsWires I ++ interpKeptWiresR34 K ++ pool) ∧
    out.phase = s0.phase ∧
    LeafValuesR34 y0r y1 y2 y3 L out.basis ∧
    AllZero p44 out.basis ∧
    ∀ q, q ∉ W4_Toom4_Sem7a.interpRegsWires I ++ interpKeptWiresR34 K ++ pool → out.basis q = s0.basis q := by
  obtain ⟨hr0_l, hc1_l, hc2_l, hc3_l, hc4_l, hc5_l, hr6_l⟩ := hI
  obtain ⟨hv0, hv_c1, hv_c2, hv_c3, hv_c4, hb130, hv_c5, hv6⟩ := hIv
  have hIw : ∀ w, (W4_Toom4_Sem7a.interpRegsWires I).count w =
      I.r0Hi.count w + I.c1Hi.count w + I.c2.count w + I.c3.count w + I.c4.count w + I.c5Hi.count w + I.r6Hi.count w := fun w => by
    simp only [W4_Toom4_Sem7a.interpRegsWires, List.count_append]
  have hKw : ∀ w, (interpKeptWiresR34 K).count w =
      (keptWires K.k01).count w + (keptWires K.k02).count w + (keptWires K.k03).count w + (keptWires K.k04).count w +
      (keptWires K.k05).count w + (keptWires K.k06).count w + (keptWires K.k07).count w + (keptWires K.k08).count w +
      (keptWires K.k09).count w + (keptWires K.k10).count w + (keptWires K.k11).count w + (keptWires K.k12).count w +
      (keptWires K.k13).count w + (keptWires K.k14).count w + (keptWires K.k15).count w + (keptWires K.k16).count w +
      (keptWires K.k17).count w + (keptWires K.k18).count w + (keptWires K.k19).count w + (keptWires K.k20).count w +
      (keptWires K.k21).count w := fun w => by
    simp only [interpKeptWiresR34, List.count_append]
  have hp0_l : pool.length = av.a21 + 6 := havRel.hEnd
  have hF_c1 : regValue I.c1Hi s0.basis = (2 * y0r + 1) * y1 := by
    have h := (W4_Toom4_L2.revL2_inputs y0r y1 y2 y3).1; rw [hv_c1]; omega
  have hF_c5 : regValue I.c5Hi s0.basis = y2 * y3 := by
    rw [hv_c5]; exact (W4_Toom4_L2.revL2_inputs y0r y1 y2 y3).2.symm
  unfold toom4InterpRevR34
  dsimp (config := { etaStruct := .none }) only
  -- Peel all let-bindings cleanly
  rcases he_p1 : lshiftAlloc I.c1Hi 1 pool with ⟨r4_1, p1⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_p2 : grow r4_1 5 p1 with ⟨r4_2, p2⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_p3 : subKBCRev I.c5Hi (r4_2.drop 5) K.k21 none none p2 with ⟨q21, p3⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_p4 : grow I.c5Hi 4 p3 with ⟨r5_1, p4⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_p5 : exactMul15KBC r5_1 K.k20 p4 with ⟨q20, p5⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_p6 : grow r5_1 1 p5 with ⟨r5_2, p6⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_p7 : lshiftAlloc r5_2 1 p6 with ⟨r5_3, p7⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_p8 : rsubKBCRev r4_2 r5_3 K.k19 p7 with ⟨q19, p8⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_p9 : shrinkTop r5_3 4 p8 with ⟨r5_4, p9⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_p10 : rshiftRelease r5_4 1 p9 with ⟨r5_5, p10⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_p11 : subKBCRev I.c3 (r4_2.drop 2) K.k18 none none p10 with ⟨q18, p11⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_p12 : grow I.c3 1 p11 with ⟨r2_1, p12⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_p13 : subKBCRev r5_5 (r2_1.drop 1) K.k17 none none p12 with ⟨q17, p13⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_p14 : grow r5_5 4 p13 with ⟨r5_6, p14⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_p15 : exactMul9KBC r5_6 K.k16 p14 with ⟨q16, p15⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_p16 : grow r5_6 1 p15 with ⟨r5_7, p16⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_p17 : lshiftAlloc r5_7 2 p16 with ⟨r5_8, p17⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_p18 : alloc3 p17 with ⟨w1, z1, z2, p18⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_p19 : subKBCRev (w1 :: z1 :: z2 :: I.r0Hi) (r5_8.drop 6) K.k15 none none p18 with ⟨q15b, p19⟩; dsimp (config := { etaStruct := .none }) only
  generalize he_p20 : release [w1, z1, z2] p19 = p20
  rcases he_p21 : alloc1 p20 with ⟨z3, p21⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_p22 : subKBCRev (y3_0 :: z3 :: I.r6Hi) r5_8 K.k14 none none p21 with ⟨q14, p22⟩; dsimp (config := { etaStruct := .none }) only
  generalize he_p23 : release1 z3 p22 = p23
  rcases he_p24 : grow I.c2 1 p23 with ⟨r1_1, p24⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_p25 : addKBCRev I.c4 r1_1 K.k13 none none p24 with ⟨q13, p25⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_p26 : alloc2 p25 with ⟨b131, b132, p26⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_p27 : exactMul3KBC (I.c4 ++ [b131]) K.k12 p26 with ⟨q12a, p27⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_p28 : alloc1 p27 with ⟨b133, p28⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_p29 : lshiftAlloc (I.c4 ++ [b131] ++ [b132, b133]) 1 p28 with ⟨r3_135, p29⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_p30 : addKBCRev r4_2 r3_135 K.k11 none none p29 with ⟨q11, p30⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_p31 : rshiftRelease r3_135 1 p30 with ⟨r3_134b, p31⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_p32 : subKBCRev r3_134b (r5_8.drop 2) K.k10 none none p31 with ⟨q10, p32⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_p33 : lshiftAlloc r3_134b 2 p32 with ⟨r3_136, p33⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_p36 : addKBCRev I.r0Hi (r3_136.drop 3) K.k09 none none p33 with ⟨q09, p36⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_p37 : alloc1 p36 with ⟨z6, p37⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_p38 : addKBCRev (y3_0 :: z6 :: I.r6Hi) (r3_136.drop 6) K.k08 none none p37 with ⟨q08, p38⟩; dsimp (config := { etaStruct := .none }) only
  generalize he_p39 : release1 z6 p38 = p39
  rcases he_p40 : addKBCRev r1_1 (r3_136.drop 2) K.k07 none none p39 with ⟨q07, p40⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_p41 : grow r1_1 1 p40 with ⟨r1, p41⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_p42 : subKBCRev r2_1 r1 K.k06 none none p41 with ⟨q06, p42⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_p43 : subKBCRev r1 (r5_8.drop 4) K.k05 none none p42 with ⟨q05, p43⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_p44 : alloc1 p43 with ⟨z7, p44⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_p45 : subKBCRev (y3_0 :: z7 :: I.r6Hi) r1 K.k04 none none p44 with ⟨q04, p45⟩; dsimp (config := { etaStruct := .none }) only
  generalize he_p46 : release1 z7 p45 = p46
  rcases he_p47 : alloc3 p46 with ⟨w1c, z8, z9, p47⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_p48 : subKBCRev (w1c :: z8 :: z9 :: I.r0Hi) r1 K.k03 none none p47 with ⟨q03b, p48⟩; dsimp (config := { etaStruct := .none }) only
  generalize he_p49 : release [w1c, z8, z9] p48 = p49
  rcases he_p51 : subKBCRev (r3_136.drop 3) r4_2.tail K.k02 none none p49 with ⟨q02, p51⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_p52 : alloc1 p51 with ⟨r4_2w, p52⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_p53 : lshiftAlloc r2_1 1 p52 with ⟨r2_2, p53⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_p54 : rsubKBCRev r1 r2_2 K.k01 p53 with ⟨q01, p54⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_p55 : shrinkTop r2_2 2 p54 with ⟨r2_orig, p55⟩; dsimp (config := { etaStruct := .none }) only
  -- Compute exact pool lengths using `havRel` and `perm` lemmas
  have hl_p1 := lshiftAlloc_perm I.c1Hi 1 pool (by omega); rw [he_p1] at hl_p1; dsimp only at hl_p1
  have hl_p2 := grow_perm r4_1 5 p1 (by omega); rw [he_p2] at hl_p2; dsimp only at hl_p2
  have hQ3 := subKBCRev_pool_perm I.c5Hi (r4_2.drop 5) K.k21 none none p2
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hKw w; have := hl_p1.2.2.count_eq (a := w); have := hl_p2.2.2.count_eq (a := w)
      have := W4_Toom4_Sem.count_drop_le r4_2 5 w; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at *; omega)
    (by simp; omega) (by simp; omega) av.a21 (by rw [show (r4_2.drop 5).length = 129 by simp [hl_p2.1, hl_p1.1, hc1_l]]; exact hLay.l21) (by omega)
  rw [he_p3] at hQ3; dsimp only at hQ3
  have hpl_p3 : p3.length = av.a20 + 4 := by have := perm_len_kr_r34 hQ3; have := havRel.h21; omega
  have hl_p4 := grow_perm I.c5Hi 4 p3 (by omega); rw [he_p4] at hl_p4; dsimp only at hl_p4
  have hQ5 := exactMul15KBC_pool_perm r5_1 K.k20 p4
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hKw w; have := hl_p1.2.2.count_eq (a := w); have := hl_p2.2.2.count_eq (a := w)
      have := hQ3.count_eq (a := w); have := hl_p4.2.2.count_eq (a := w); simp only [List.count_append] at *; omega)
    (by omega) av.a20 (by rw [show r5_1.length = 132 by omega]; exact hLay.l20) (by omega)
  rw [he_p5] at hQ5; dsimp only at hQ5
  have hpl_p5 : p5.length = av.a19 + 2 := by have := perm_len_kr_r34 hQ5; have := havRel.h20; omega
  have hl_p6 := grow_perm r5_1 1 p5 (by omega); rw [he_p6] at hl_p6; dsimp only at hl_p6
  have hl_p7 := lshiftAlloc_perm r5_2 1 p6 (by omega); rw [he_p7] at hl_p7; dsimp only at hl_p7
  have hQ8 := rsubKBCRev_pool_perm r4_2 r5_3 K.k19 p7
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hKw w; have := hl_p1.2.2.count_eq (a := w); have := hl_p2.2.2.count_eq (a := w)
      have := hQ3.count_eq (a := w); have := hl_p4.2.2.count_eq (a := w); have := hQ5.count_eq (a := w)
      have := hl_p6.2.2.count_eq (a := w); have := hl_p7.2.2.count_eq (a := w); simp only [List.count_append] at *; omega)
    (by omega) (by omega) (av.a19 - 1) (by rw [show r5_3.length = 134 by omega]; exact hLay.l19) (by have := havRel.h19_pos; omega)
  rw [he_p8] at hQ8; dsimp only at hQ8
  have hpl_p8 : p8.length = av.a18 - 5 := by have := perm_len_kr_r34 hQ8; have := havRel.h19; omega
  have hl_p9 := shrinkTop_perm r5_3 4 p8 (by omega); rw [he_p9] at hl_p9; dsimp only at hl_p9
  have hl_p10 := rshiftRelease_perm r5_4 1 p9 (by omega); rw [he_p10] at hl_p10; dsimp only at hl_p10
  have hpl_p10 : p10.length = av.a18 := by have := havRel.h19; omega
  have hQ11 := subKBCRev_pool_perm I.c3 (r4_2.drop 2) K.k18 none none p10
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hKw w; have := hl_p1.2.2.count_eq (a := w); have := hl_p2.2.2.count_eq (a := w)
      have := hQ3.count_eq (a := w); have := hl_p4.2.2.count_eq (a := w); have := hQ5.count_eq (a := w)
      have := hl_p6.2.2.count_eq (a := w); have := hl_p7.2.2.count_eq (a := w); have := hQ8.count_eq (a := w)
      have := hl_p9.2.2.count_eq (a := w); have := hl_p10.2.2.count_eq (a := w); have := W4_Toom4_Sem.count_drop_le r4_2 2 w
      simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at *; omega)
    (by simp; omega) (by simp; omega) av.a18 (by rw [show (r4_2.drop 2).length = 132 by simp [hl_p2.1, hl_p1.1, hc1_l]]; exact hLay.l18) (by omega)
  rw [he_p11] at hQ11; dsimp only at hQ11
  have hpl_p11 : p11.length = av.a17 + 1 := by have := perm_len_kr_r34 hQ11; have := havRel.h18; omega
  have hl_p12 := grow_perm I.c3 1 p11 (by omega); rw [he_p12] at hl_p12; dsimp only at hl_p12
  have hQ13 := subKBCRev_pool_perm r5_5 (r2_1.drop 1) K.k17 none none p12
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hKw w; have := hl_p1.2.2.count_eq (a := w); have := hl_p2.2.2.count_eq (a := w)
      have := hQ3.count_eq (a := w); have := hl_p4.2.2.count_eq (a := w); have := hQ5.count_eq (a := w)
      have := hl_p6.2.2.count_eq (a := w); have := hl_p7.2.2.count_eq (a := w); have := hQ8.count_eq (a := w)
      have := hl_p9.2.2.count_eq (a := w); have := hl_p10.2.2.count_eq (a := w); have := hQ11.count_eq (a := w)
      have := hl_p12.2.2.count_eq (a := w); have := W4_Toom4_Sem.count_drop_le r2_1 1 w
      simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at *; omega)
    (by simp; omega) (by simp; omega) av.a17 (by rw [show (r2_1.drop 1).length = 130 by simp [hl_p12.1, hc3_l]]; exact hLay.l17) (by omega)
  rw [he_p13] at hQ13; dsimp only at hQ13
  have hpl_p13 : p13.length = av.a16 + 4 := by have := perm_len_kr_r34 hQ13; have := havRel.h17; omega
  have hCB4 : ∀ w, r4_2.count w + r2_1.count w + r5_5.count w + p13.count w =
      I.c1Hi.count w + I.c3.count w + I.c5Hi.count w + (keptWires K.k17).count w + (keptWires K.k18).count w +
      (keptWires K.k19).count w + (keptWires K.k20).count w + (keptWires K.k21).count w + pool.count w := fun w => by
    have := hl_p1.2.2.count_eq (a := w); have := hl_p2.2.2.count_eq (a := w)
    have := hQ3.count_eq (a := w); have := hl_p4.2.2.count_eq (a := w); have := hQ5.count_eq (a := w)
    have := hl_p6.2.2.count_eq (a := w); have := hl_p7.2.2.count_eq (a := w); have := hQ8.count_eq (a := w)
    have := hl_p9.2.2.count_eq (a := w); have := hl_p10.2.2.count_eq (a := w); have := hQ11.count_eq (a := w)
    have := hl_p12.2.2.count_eq (a := w); have := hQ13.count_eq (a := w); simp only [List.count_append] at *; omega
  -- Run B4 (reuse W4_Toom4_L2.revL2_B4!)
  have hprog_eq :
      q21 ++ q20 ++ q19 ++ q18 ++ q17 ++ q16 ++ ([.X w1] ++ q15b ++ [.X w1]) ++ q14 ++ q13 ++
      [.CX (I.c4.drop 130 |>.headD 0) b131, .CX b131 b132] ++ q12a ++
      [.CX b132 b133] ++ q11 ++ q10 ++ q09 ++ q08 ++ q07 ++
      q06 ++ q05 ++ q04 ++ ([.X w1c] ++ q03b ++ [.X w1c]) ++ q02 ++ q01 =
      (q21 ++ q20 ++ q19 ++ q18 ++ q17) ++
      (q16 ++ ([.X w1] ++ q15b ++ [.X w1]) ++ q14 ++ q13 ++ [.CX (I.c4.drop 130 |>.headD 0) b131, .CX b131 b132] ++ q12a) ++
      ([.CX b132 b133] ++ q11 ++ q10 ++ q09 ++ q08 ++ q07) ++
      (q06 ++ q05 ++ q04 ++ ([.X w1c] ++ q03b ++ [.X w1c]) ++ q02 ++ q01) := by
    simp only [List.append_assoc]
  rw [hprog_eq]
  obtain ⟨mx3, mB1, hr⟩ := run_append2 _ _ m s0; rw [hr]; clear hr
  obtain ⟨mx2, mB2, hr⟩ := run_append2 _ _ mx3 s0; rw [hr]; clear hr
  obtain ⟨mB4, mB3, hr⟩ := run_append2 _ _ mx2 s0; rw [hr]; clear hr
  obtain ⟨sB4, hrB4, hphB4, hvB4_r4, hvB4_r5, hvB4_r2, hzB4, hfrB4⟩ :=
    W4_Toom4_L2.revL2_B4 I.c1Hi I.c3 I.c5Hi K.k17 K.k18 K.k19 K.k20 K.k21 pool
      r4_1 r4_2 r5_1 r5_2 r5_3 r5_4 r5_5 r2_1
      p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 q21 q20 q19 q18 q17
      (nodup_of_count_le_local hnd fun w => by have := hIw w; have := hKw w; simp only [List.count_append]; omega)
      hc1_l hc3_l hc5_l av.a17 av.a18 av.a19 av.a20 av.a21
      hLay.l17 hLay.l18 hLay.l19 hLay.l20 hLay.l21 havRel.h19_pos
      hp0_l hpl_p3 hpl_p5 hpl_p10 hpl_p11
      he_p1 he_p2 he_p3 he_p4 he_p5 he_p6 he_p7 he_p8 he_p9 he_p10 he_p11 he_p12 he_p13
      y0r y1 y2 y3 hy0r hy1 hy2 hy3 s0 mB4
      hF_c1 hv_c3 hF_c5 hKb.b17 hKb.b18 hKb.b19 hKb.b20 hKb.b21 hpool0
  rw [hrB4]
  have hfrB4_in : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ I.r0Hi ++ I.r6Hi ++ I.c2 ++ I.c4 ++
      keptWires K.k01 ++ keptWires K.k02 ++ keptWires K.k03 ++ keptWires K.k04 ++ keptWires K.k05 ++ keptWires K.k06 ++
      keptWires K.k07 ++ keptWires K.k08 ++ keptWires K.k09 ++ keptWires K.k10 ++ keptWires K.k11 ++
      keptWires K.k12 ++ keptWires K.k13 ++ keptWires K.k14 ++ keptWires K.k15 ++ keptWires K.k16).count w) →
      ∀ q ∈ sub, sB4.basis q = s0.basis q := fun sub hle q hq =>
    hfrB4 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hle u; have := hIw u; have := hKw u; simp only [List.count_append] at *; omega) hq)
  -- Peel pool lengths for B3
  have hl_p14 := grow_perm r5_5 4 p13 (by omega); rw [he_p14] at hl_p14; dsimp only at hl_p14
  have hQ15 := exactMul9KBC_pool_perm r5_6 K.k16 p14
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hKw w; have := hCB4 w; have := hl_p14.2.2.count_eq (a := w); simp only [List.count_append] at *; omega)
    (by omega) av.a16 (by rw [show r5_6.length = 133 by omega]; exact hLay.l16) (by omega)
  rw [he_p15] at hQ15; dsimp only at hQ15
  have hpl_p15 : p15.length = av.a15 + 6 := by have := perm_len_kr_r34 hQ15; have := havRel.h16; omega
  have hl_p16 := grow_perm r5_6 1 p15 (by omega); rw [he_p16] at hl_p16; dsimp only at hl_p16
  have hl_p17 := lshiftAlloc_perm r5_7 2 p16 (by omega); rw [he_p17] at hl_p17; dsimp only at hl_p17
  have ha18p := alloc3_perm p17 (by omega); rw [he_p18] at ha18p; dsimp only at ha18p
  have hQ19 := subKBCRev_pool_perm (w1 :: z1 :: z2 :: I.r0Hi) (r5_8.drop 6) K.k15 none none p18
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hKw w; have := hCB4 w; have := hl_p14.2.2.count_eq (a := w)
      have := hQ15.count_eq (a := w); have := hl_p16.2.2.count_eq (a := w); have := hl_p17.2.2.count_eq (a := w)
      have := ha18p.2.count_eq (a := w); have := W4_Toom4_Sem.count_drop_le r5_8 6 w
      simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by simp; omega) (by simp; omega) av.a15 (by rw [show (r5_8.drop 6).length = 130 by simp [hl_p17.1, hl_p16.1, hl_p14.1, hl_p10.1, hl_p9.1, hl_p7.1, hl_p6.1, hl_p4.1, hc5_l]]; exact hLay.l15) (by omega)
  rw [he_p19] at hQ19; dsimp only at hQ19
  have hrel20 := release_perm [w1, z1, z2] p19; rw [he_p20] at hrel20
  have hpl_p20 : p20.length = av.a14 + 1 := by have := perm_len_kr_r34 hQ19; have := havRel.h15; have := hrel20.1; have := ha18p.1; simp only [List.length_cons, List.length_nil] at *; omega
  have ha21p := alloc1_perm p20 (by omega); rw [he_p21] at ha21p; dsimp only at ha21p
  have hQ22 := subKBCRev_pool_perm (y3_0 :: z3 :: I.r6Hi) r5_8 K.k14 none none p21
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hKw w; have := hCB4 w; have := hl_p14.2.2.count_eq (a := w)
      have := hQ15.count_eq (a := w); have := hl_p16.2.2.count_eq (a := w); have := hl_p17.2.2.count_eq (a := w)
      have := ha18p.2.count_eq (a := w); have := hQ19.count_eq (a := w); have := hrel20.2.count_eq (a := w)
      have := ha21p.2.count_eq (a := w); simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by omega) (by simp; omega) av.a14 (by rw [show r5_8.length = 136 by omega]; exact hLay.l14) (by omega)
  rw [he_p22] at hQ22; dsimp only at hQ22
  have hrel23 := release1_perm z3 p22; rw [he_p23] at hrel23
  have hpl_p23 : p23.length = av.a13 + 1 := by have := perm_len_kr_r34 hQ22; have := havRel.h14; have := hrel23.1; have := ha21p.1; omega
  have hl_p24 := grow_perm I.c2 1 p23 (by omega); rw [he_p24] at hl_p24; dsimp only at hl_p24
  have hQ25 := addKBCRev_pool_perm I.c4 r1_1 K.k13 none none p24
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hKw w; have := hCB4 w; have := hl_p14.2.2.count_eq (a := w)
      have := hQ15.count_eq (a := w); have := hl_p16.2.2.count_eq (a := w); have := hl_p17.2.2.count_eq (a := w)
      have := ha18p.2.count_eq (a := w); have := hQ19.count_eq (a := w); have := hrel20.2.count_eq (a := w)
      have := ha21p.2.count_eq (a := w); have := hQ22.count_eq (a := w); have := hrel23.2.count_eq (a := w)
      have := hl_p24.2.2.count_eq (a := w); simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by omega) (by omega) av.a13 (by rw [show r1_1.length = 131 by omega]; exact hLay.l13) (by omega)
  rw [he_p25] at hQ25; dsimp only at hQ25
  have hpl_p25 : p25.length = av.a12 + 2 := by have := perm_len_kr_r34 hQ25; have := havRel.h13; omega
  have ha26p := alloc2_perm p25 (by omega); rw [he_p26] at ha26p; dsimp only at ha26p
  have hQ27 := exactMul3KBC_pool_perm (I.c4 ++ [b131]) K.k12 p26
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hKw w; have := hCB4 w; have := hl_p14.2.2.count_eq (a := w)
      have := hQ15.count_eq (a := w); have := hl_p16.2.2.count_eq (a := w); have := hl_p17.2.2.count_eq (a := w)
      have := ha18p.2.count_eq (a := w); have := hQ19.count_eq (a := w); have := hrel20.2.count_eq (a := w)
      have := ha21p.2.count_eq (a := w); have := hQ22.count_eq (a := w); have := hrel23.2.count_eq (a := w)
      have := hl_p24.2.2.count_eq (a := w); have := hQ25.count_eq (a := w); have := ha26p.2.2.count_eq (a := w)
      simp only [List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by simp; omega) av.a12 (by rw [show (I.c4 ++ [b131]).length = 132 by simp [hc4_l]]; exact hLay.l12) (by omega)
  rw [he_p27] at hQ27; dsimp only at hQ27
  have hpl_p27 : p27.length = av.a11 + 2 := by have := perm_len_kr_r34 hQ27; have := havRel.h12; omega
  -- Run B3
  obtain ⟨sB3, hrB3, hphB3, hvB3_r3, hbB3_132, hvB3_r1, hvB3_r5, hzB3, hl_r3_132, hl_r1_1, hl_r5_8, hCB3, hfrB3⟩ :=
    revR34_B3 y3_0 I.r0Hi I.r6Hi I.c4 I.c2 r5_5 K.k12 K.k13 K.k14 K.k15 K.k16 p13
      r5_6 r5_7 r5_8 r1_1 w1 z1 z2 z3 b131 b132
      p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27
      q16 q15b q14 q13 q12a
      (nodup_of_count_le_local hnd fun w => by have := hIw w; have := hKw w; have := hCB4 w; simp only [List.count_append]; omega)
      hr0_l hr6_l hc4_l hc2_l (by omega)
      av.a11 av.a12 av.a13 av.a14 av.a15 av.a16
      hLay.l12 hLay.l13 hLay.l14 hLay.l15 hLay.l16
      hpl_p13 hpl_p15 hpl_p20 hpl_p23 hpl_p25 hpl_p27
      he_p14 he_p15 he_p16 he_p17 he_p18 he_p19 he_p20 he_p21 he_p22 he_p23 he_p24 he_p25 he_p26 he_p27
      y0r y1 y2 y3 hy0r hy1 hy2 hy3 sB4 mB3
      (by rw [hfrB4_in [y3_0] (fun u => by simp only [List.count_append]; omega) y3_0 (by simp), hy3_0])
      ((regValue_congr I.r0Hi _ _ (hfrB4_in I.r0Hi (fun u => by simp only [List.count_append]; omega))).trans hv0)
      ((regValue_congr I.r6Hi _ _ (hfrB4_in I.r6Hi (fun u => by simp only [List.count_append]; omega))).trans hv6)
      ((regValue_congr I.c4 _ _ (hfrB4_in I.c4 (fun u => by simp only [List.count_append]; omega))).trans hv_c4)
      (by rw [hfrB4_in I.c4 (fun u => by simp only [List.count_append]; omega) _ (headD_drop_mem I.c4 130 (by omega)), hb130])
      ((regValue_congr I.c2 _ _ (hfrB4_in I.c2 (fun u => by simp only [List.count_append]; omega))).trans hv_c2)
      hvB4_r5
      (hKb.b12.congr (fun q hq => (hfrB4_in _ (fun u => by simp only [List.count_append]; omega) q hq).symm))
      (hKb.b13.congr (hfrB4_in _ (fun u => by simp only [List.count_append]; omega)))
      (hKb.b14.congr (hfrB4_in _ (fun u => by simp only [List.count_append]; omega)))
      (hKb.b15.congr (hfrB4_in _ (fun u => by simp only [List.count_append]; omega)))
      (hKb.b16.congr (fun q hq => (hfrB4_in _ (fun u => by simp only [List.count_append]; omega) q hq).symm))
      hzB4
  rw [hrB3]
  have hfrB30 : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ I.r0Hi ++ I.r6Hi ++ r4_2 ++ r2_1 ++
      keptWires K.k01 ++ keptWires K.k02 ++ keptWires K.k03 ++ keptWires K.k04 ++ keptWires K.k05 ++ keptWires K.k06 ++
      keptWires K.k07 ++ keptWires K.k08 ++ keptWires K.k09 ++ keptWires K.k10 ++ keptWires K.k11).count w) →
      ∀ q ∈ sub, sB3.basis q = sB4.basis q := fun sub hle q hq =>
    hfrB3 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hle u; have := hIw u; have := hKw u; have := hCB4 u; simp only [List.count_append] at *; omega) hq)
  -- Peel pool lengths for B2
  have ha28p := alloc1_perm p27 (by omega); rw [he_p28] at ha28p; dsimp only at ha28p
  have hl_p29 := lshiftAlloc_perm (I.c4 ++ [b131] ++ [b132, b133]) 1 p28 (by omega); rw [he_p29] at hl_p29; dsimp only at hl_p29
  have hl_r3_135 : r3_135.length = 135 := by simp [hl_p29.1, hc4_l]
  have hQ30 := addKBCRev_pool_perm r4_2 r3_135 K.k11 none none p29
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hKw w; have := hCB4 w; have := hCB3 w
      have := ha28p.2.count_eq (a := w); have := hl_p29.2.2.count_eq (a := w)
      simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by omega) (by omega) av.a11 (by rw [show r3_135.length = 135 by simp [hl_p29.1, hc4_l]]; exact hLay.l11) (by omega)
  rw [he_p30] at hQ30; dsimp only at hQ30
  have hl_p31 := rshiftRelease_perm r3_135 1 p30 (by omega); rw [he_p31] at hl_p31; dsimp only at hl_p31
  have hl_r3_134b : r3_134b.length = 134 := by omega
  have hpl_p31 : p31.length = av.a10 := by have := perm_len_kr_r34 hQ30; have := havRel.h11; have := hl_p31.2.1; have := hl_p29.2.1; have := ha28p.1; omega
  have hQ32 := subKBCRev_pool_perm r3_134b (r5_8.drop 2) K.k10 none none p31
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hKw w; have := hCB4 w; have := hCB3 w
      have := ha28p.2.count_eq (a := w); have := hl_p29.2.2.count_eq (a := w); have := hQ30.count_eq (a := w)
      have := hl_p31.2.2.count_eq (a := w); have := W4_Toom4_Sem.count_drop_le r5_8 2 w
      simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by simp; omega) (by simp; omega) av.a10 (by rw [show (r5_8.drop 2).length = 134 by simp [hl_r5_8]]; exact hLay.l10) (by omega)
  rw [he_p32] at hQ32; dsimp only at hQ32
  have hpl_p32 : p32.length = av.a09 + 2 := by have := perm_len_kr_r34 hQ32; have := havRel.h10; omega
  have hl_p33 := lshiftAlloc_perm r3_134b 2 p32 (by omega); rw [he_p33] at hl_p33; dsimp only at hl_p33
  have hl_r3_136_l : r3_136.length = 136 := by omega
  have hQ36 := addKBCRev_pool_perm I.r0Hi (r3_136.drop 3) K.k09 none none p33
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hKw w; have := hCB4 w; have := hCB3 w
      have := ha28p.2.count_eq (a := w); have := hl_p29.2.2.count_eq (a := w); have := hQ30.count_eq (a := w)
      have := hl_p31.2.2.count_eq (a := w); have := hQ32.count_eq (a := w); have := hl_p33.2.2.count_eq (a := w)
      have := W4_Toom4_Sem.count_drop_le r3_136 3 w; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by simp; omega) (by simp; omega) av.a09 (by rw [show (r3_136.drop 3).length = 133 by simp [hl_p33.1, hl_p31.1, hl_p29.1, hc4_l]]; exact hLay.l09) (by omega)
  rw [he_p36] at hQ36; dsimp only at hQ36
  have hpl_p36 : p36.length = av.a08 + 1 := by have := perm_len_kr_r34 hQ36; have := havRel.h09; omega
  have ha37p := alloc1_perm p36 (by omega); rw [he_p37] at ha37p; dsimp only at ha37p
  have hQ38 := addKBCRev_pool_perm (y3_0 :: z6 :: I.r6Hi) (r3_136.drop 6) K.k08 none none p37
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hKw w; have := hCB4 w; have := hCB3 w
      have := ha28p.2.count_eq (a := w); have := hl_p29.2.2.count_eq (a := w); have := hQ30.count_eq (a := w)
      have := hl_p31.2.2.count_eq (a := w); have := hQ32.count_eq (a := w); have := hl_p33.2.2.count_eq (a := w)
      have := hQ36.count_eq (a := w); have := ha37p.2.count_eq (a := w); have := W4_Toom4_Sem.count_drop_le r3_136 6 w
      simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by simp; omega) (by simp; omega) av.a08 (by rw [show (r3_136.drop 6).length = 130 by simp [hl_p33.1, hl_p31.1, hl_p29.1, hc4_l]]; exact hLay.l08) (by omega)
  rw [he_p38] at hQ38; dsimp only at hQ38
  have hrel39 := release1_perm z6 p38; rw [he_p39] at hrel39
  have hpl_p39 : p39.length = av.a07 := by have := perm_len_kr_r34 hQ38; have := havRel.h08; have := hrel39.1; have := ha37p.1; omega
  have hQ40 := addKBCRev_pool_perm r1_1 (r3_136.drop 2) K.k07 none none p39
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hKw w; have := hCB4 w; have := hCB3 w
      have := ha28p.2.count_eq (a := w); have := hl_p29.2.2.count_eq (a := w); have := hQ30.count_eq (a := w)
      have := hl_p31.2.2.count_eq (a := w); have := hQ32.count_eq (a := w); have := hl_p33.2.2.count_eq (a := w)
      have := hQ36.count_eq (a := w); have := ha37p.2.count_eq (a := w); have := hQ38.count_eq (a := w)
      have := hrel39.2.count_eq (a := w); have := W4_Toom4_Sem.count_drop_le r3_136 2 w
      simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by simp; omega) (by simp; omega) av.a07 (by rw [show (r3_136.drop 2).length = 134 by simp [hl_p33.1, hl_p31.1, hl_p29.1, hc4_l]]; exact hLay.l07) (by omega)
  rw [he_p40] at hQ40; dsimp only at hQ40
  have hpl_p40 : p40.length = av.a06 + 1 := by have := perm_len_kr_r34 hQ40; have := havRel.h07; omega
  -- Run B2
  obtain ⟨sB2, hrB2, hphB2, hvB2_r3, hvB2_r5, hzB2, hl_r3_136, hCB2, hfrB2⟩ :=
    revR34_B2 y3_0 I.r0Hi I.r6Hi (I.c4 ++ [b131]) b132 r1_1 r4_2 r5_8
      K.k07 K.k08 K.k09 K.k10 K.k11 p27 b133 z6 r3_135 r3_134b r3_136
      p28 p29 p30 p31 p32 p33 p36 p37 p38 p39 p40 q11 q10 q09 q08 q07
      (nodup_of_count_le_local hnd fun w => by have := hIw w; have := hKw w; have := hCB4 w; have := hCB3 w; simp only [List.count_append] at *; omega)
      hr0_l hr6_l hl_r3_132 hl_r1_1 (by omega) hl_r5_8
      av.a06 av.a07 av.a08 av.a09 av.a10 av.a11
      hLay.l07 hLay.l08 hLay.l09 hLay.l10 hLay.l11
      hpl_p27 hpl_p31 hpl_p32 hpl_p36 hpl_p39 hpl_p40
      he_p28 he_p29 he_p30 he_p31 he_p32 he_p33 he_p36 he_p37 he_p38 he_p39 he_p40
      y0r y1 y2 y3 hy0r hy1 hy2 hy3 sB3 mB2
      (by rw [hfrB30 [y3_0] (fun u => by simp only [List.count_append]; omega) y3_0 (by simp),
              hfrB4_in [y3_0] (fun u => by simp only [List.count_append]; omega) y3_0 (by simp), hy3_0])
      ((regValue_congr I.r0Hi _ _ (fun q hq =>
        (hfrB30 I.r0Hi (fun u => by simp only [List.count_append]; omega) q hq).trans
        (hfrB4_in I.r0Hi (fun u => by simp only [List.count_append]; omega) q hq))).trans hv0)
      ((regValue_congr I.r6Hi _ _ (fun q hq =>
        (hfrB30 I.r6Hi (fun u => by simp only [List.count_append]; omega) q hq).trans
        (hfrB4_in I.r6Hi (fun u => by simp only [List.count_append]; omega) q hq))).trans hv6)
      hvB3_r3 hbB3_132 hvB3_r1
      ((regValue_congr r4_2 _ _ (hfrB30 r4_2 (fun u => by simp only [List.count_append]; omega))).trans hvB4_r4)
      hvB3_r5
      (hKb.b07.congr (fun q hq => (hfrB30 _ (fun u => by simp only [List.count_append]; omega) q hq).trans (hfrB4_in _ (fun u => by simp only [List.count_append]; omega) q hq)))
      (hKb.b08.congr (fun q hq => (hfrB30 _ (fun u => by simp only [List.count_append]; omega) q hq).trans (hfrB4_in _ (fun u => by simp only [List.count_append]; omega) q hq)))
      (hKb.b09.congr (fun q hq => (hfrB30 _ (fun u => by simp only [List.count_append]; omega) q hq).trans (hfrB4_in _ (fun u => by simp only [List.count_append]; omega) q hq)))
      (hKb.b10.congr (fun q hq => (hfrB30 _ (fun u => by simp only [List.count_append]; omega) q hq).trans (hfrB4_in _ (fun u => by simp only [List.count_append]; omega) q hq)))
      (hKb.b11.congr (fun q hq => (hfrB30 _ (fun u => by simp only [List.count_append]; omega) q hq).trans (hfrB4_in _ (fun u => by simp only [List.count_append]; omega) q hq)))
      hzB3
  rw [hrB2]
  have hfrB20 : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ I.r0Hi ++ I.r6Hi ++ r1_1 ++ r2_1 ++ r4_2 ++
      keptWires K.k01 ++ keptWires K.k02 ++ keptWires K.k03 ++ keptWires K.k04 ++ keptWires K.k05 ++ keptWires K.k06).count w) →
      ∀ q ∈ sub, sB2.basis q = sB3.basis q := fun sub hle q hq =>
    hfrB2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hle u; have := hIw u; have := hKw u; have := hCB4 u; have := hCB3 u; simp only [List.count_append] at *; omega) hq)
  -- Peel pool lengths for B1
  have hl_p41 := grow_perm r1_1 1 p40 (by omega); rw [he_p41] at hl_p41; dsimp only at hl_p41
  have hQ42 := subKBCRev_pool_perm r2_1 r1 K.k06 none none p41
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hKw w; have := hCB4 w; have := hCB3 w; have := hCB2 w
      have := hl_p41.2.2.count_eq (a := w); simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at *; omega)
    (by omega) (by omega) av.a06 (by rw [show r1.length = 132 by omega]; exact hLay.l06) (by omega)
  rw [he_p42] at hQ42; dsimp only at hQ42
  have hpl_p42 : p42.length = av.a05 := by have := perm_len_kr_r34 hQ42; have := havRel.h06; have := hl_p41.2.1; omega
  have hQ43 := subKBCRev_pool_perm r1 (r5_8.drop 4) K.k05 none none p42
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hKw w; have := hCB4 w; have := hCB3 w; have := hCB2 w
      have := hl_p41.2.2.count_eq (a := w); have := hQ42.count_eq (a := w); have := W4_Toom4_Sem.count_drop_le r5_8 4 w
      simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at *; omega)
    (by simp; omega) (by simp; omega) av.a05 (by rw [show (r5_8.drop 4).length = 132 by simp [hl_r5_8]]; exact hLay.l05) (by omega)
  rw [he_p43] at hQ43; dsimp only at hQ43
  have hpl_p43 : p43.length = av.a04 + 1 := by have := perm_len_kr_r34 hQ43; have := havRel.h05; omega
  have ha44p := alloc1_perm p43 (by omega); rw [he_p44] at ha44p; dsimp only at ha44p
  have hQ45 := subKBCRev_pool_perm (y3_0 :: z7 :: I.r6Hi) r1 K.k04 none none p44
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hKw w; have := hCB4 w; have := hCB3 w; have := hCB2 w
      have := hl_p41.2.2.count_eq (a := w); have := hQ42.count_eq (a := w); have := hQ43.count_eq (a := w)
      have := ha44p.2.count_eq (a := w); simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by omega) (by simp; omega) av.a04 (by rw [show r1.length = 132 by omega]; exact hLay.l04) (by omega)
  rw [he_p45] at hQ45; dsimp only at hQ45
  have hrel46 := release1_perm z7 p45; rw [he_p46] at hrel46
  have hpl_p46 : p46.length = av.a03 + 3 := by have := perm_len_kr_r34 hQ45; have := havRel.h04; have := hrel46.1; have := ha44p.1; omega
  have ha47p := alloc3_perm p46 (by omega); rw [he_p47] at ha47p; dsimp only at ha47p
  have hQ48 := subKBCRev_pool_perm (w1c :: z8 :: z9 :: I.r0Hi) r1 K.k03 none none p47
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hKw w; have := hCB4 w; have := hCB3 w; have := hCB2 w
      have := hl_p41.2.2.count_eq (a := w); have := hQ42.count_eq (a := w); have := hQ43.count_eq (a := w)
      have := ha44p.2.count_eq (a := w); have := hQ45.count_eq (a := w); have := hrel46.2.count_eq (a := w)
      have := ha47p.2.count_eq (a := w); simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by omega) (by simp; omega) av.a03 (by rw [show r1.length = 132 by omega]; exact hLay.l03) (by omega)
  rw [he_p48] at hQ48; dsimp only at hQ48
  have hrel49 := release_perm [w1c, z8, z9] p48; rw [he_p49] at hrel49
  have hpl_p49 : p49.length = av.a02 := by have := perm_len_kr_r34 hQ48; have := havRel.h03; have := hrel49.1; have := ha47p.1; simp only [List.length_cons, List.length_nil] at *; omega
  have hQ51 := subKBCRev_pool_perm (r3_136.drop 3) r4_2.tail K.k02 none none p49
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hKw w; have := hCB4 w; have := hCB3 w; have := hCB2 w
      have := hl_p41.2.2.count_eq (a := w); have := hQ42.count_eq (a := w); have := hQ43.count_eq (a := w)
      have := ha44p.2.count_eq (a := w); have := hQ45.count_eq (a := w); have := hrel46.2.count_eq (a := w)
      have := ha47p.2.count_eq (a := w); have := hQ48.count_eq (a := w); have := hrel49.2.count_eq (a := w)
      have := W4_Toom4_Sem.count_drop_le r3_136 3 w; have htail : ∀ u, r4_2.tail.count u ≤ r4_2.count u := fun u => by
        rcases r4_2 with _ | ⟨a, t⟩ <;> (simp only [List.tail_nil, List.tail_cons, List.count_cons]; omega)
      have := htail w; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by simp; omega) (by simp; omega) av.a02 (by rw [show r4_2.tail.length = 133 by simp [List.length_tail]; omega]; exact hLay.l02) (by omega)
  rw [he_p51] at hQ51; dsimp only at hQ51
  have hpl_p51 : p51.length = av.a01 + 2 := by have := perm_len_kr_r34 hQ51; have := havRel.h02; omega
  have ha52p := alloc1_perm p51 (by omega); rw [he_p52] at ha52p; dsimp only at ha52p
  have hl_p53 := lshiftAlloc_perm r2_1 1 p52 (by omega); rw [he_p53] at hl_p53; dsimp only at hl_p53
  have hQ54 := rsubKBCRev_pool_perm r1 r2_2 K.k01 p53
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hKw w; have := hCB4 w; have := hCB3 w; have := hCB2 w
      have := hl_p41.2.2.count_eq (a := w); have := hQ42.count_eq (a := w); have := hQ43.count_eq (a := w)
      have := ha44p.2.count_eq (a := w); have := hQ45.count_eq (a := w); have := hrel46.2.count_eq (a := w)
      have := ha47p.2.count_eq (a := w); have := hQ48.count_eq (a := w); have := hrel49.2.count_eq (a := w)
      have := hQ51.count_eq (a := w); have := ha52p.2.count_eq (a := w); have := hl_p53.2.2.count_eq (a := w)
      have htail : ∀ u, r4_2.tail.count u ≤ r4_2.count u := fun u => by
        rcases r4_2 with _ | ⟨a, t⟩ <;> (simp only [List.tail_nil, List.tail_cons, List.count_cons]; omega)
      have := htail w; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by omega) (by omega) (av.a01 - 1) (by rw [show r2_2.length = 132 by omega]; exact hLay.l01) (by have := havRel.h01_pos; omega)
  rw [he_p54] at hQ54; dsimp only at hQ54
  have hpl_p54 : p54.length = (av.a01 + K.k01.length + 2) - 2 := by
    have := perm_len_kr_r34 hQ54; have := hl_p53.2.1; have := ha52p.1; omega
  have h_hav0_ge : 2 ≤ av.a01 + K.k01.length + 2 := Nat.le_add_left 2 _
  -- Run B1
  obtain ⟨sB1, hrB1, hphB1, hvB1_r1, hvB1_r2, hvB1_r3, hvB1_r4, hvB1_r5, hzB1, hl_r1, hl_r2_orig, hl_r4_orig, hCB1, hfrB1⟩ :=
    revR34_B1 y3_0 I.r0Hi I.r6Hi r1_1 r2_1 r3_136 r4_2 r5_8
      K.k01 K.k02 K.k03 K.k04 K.k05 K.k06 p40 r1 r2_2 r2_orig z7 w1c z8 z9 r4_2w
      p41 p42 p43 p44 p45 p46 p47 p48 p49 p51 p52 p53 p54 p55 q06 q05 q04 q03b q02 q01
      (nodup_of_count_le_local hnd fun w => by have := hIw w; have := hKw w; have := hCB4 w; have := hCB3 w; have := hCB2 w; simp only [List.count_append] at *; omega)
      hr0_l hr6_l hl_r1_1 (by omega) hl_r3_136 (by omega) hl_r5_8
      (av.a01 + K.k01.length + 2) av.a01 av.a02 av.a03 av.a04 av.a05 av.a06
      hLay.l01 havRel.h01_pos hLay.l02 hLay.l03 hLay.l04 hLay.l05 hLay.l06
      hpl_p40 hpl_p42 hpl_p43 hpl_p46 hpl_p49 hpl_p51 hpl_p54 h_hav0_ge
      he_p41 he_p42 he_p43 he_p44 he_p45 he_p46 he_p47 he_p48 he_p49 he_p51 he_p52 he_p53 he_p54 he_p55
      y0r y1 y2 y3 hy0r hy1 hy2 hy3 sB2 mB1
      (by rw [hfrB20 [y3_0] (fun u => by simp only [List.count_append]; omega) y3_0 (by simp),
              hfrB30 [y3_0] (fun u => by simp only [List.count_append]; omega) y3_0 (by simp),
              hfrB4_in [y3_0] (fun u => by simp only [List.count_append]; omega) y3_0 (by simp), hy3_0])
      ((regValue_congr I.r0Hi _ _ (fun q hq =>
        (hfrB20 I.r0Hi (fun u => by simp only [List.count_append]; omega) q hq).trans
        ((hfrB30 I.r0Hi (fun u => by simp only [List.count_append]; omega) q hq).trans
         (hfrB4_in I.r0Hi (fun u => by simp only [List.count_append]; omega) q hq)))).trans hv0)
      ((regValue_congr I.r6Hi _ _ (fun q hq =>
        (hfrB20 I.r6Hi (fun u => by simp only [List.count_append]; omega) q hq).trans
        ((hfrB30 I.r6Hi (fun u => by simp only [List.count_append]; omega) q hq).trans
         (hfrB4_in I.r6Hi (fun u => by simp only [List.count_append]; omega) q hq)))).trans hv6)
      ((regValue_congr r1_1 _ _ (hfrB20 r1_1 (fun u => by simp only [List.count_append]; omega))).trans hvB3_r1)
      ((regValue_congr r2_1 _ _ (fun q hq =>
        (hfrB20 r2_1 (fun u => by simp only [List.count_append]; omega) q hq).trans
        (hfrB30 r2_1 (fun u => by simp only [List.count_append]; omega) q hq))).trans hvB4_r2)
      hvB2_r3
      ((regValue_congr r4_2 _ _ (fun q hq =>
        (hfrB20 r4_2 (fun u => by simp only [List.count_append]; omega) q hq).trans
        (hfrB30 r4_2 (fun u => by simp only [List.count_append]; omega) q hq))).trans hvB4_r4)
      hvB2_r5
      (hKb.b01.congr (fun q hq => (hfrB20 _ (fun u => by simp only [List.count_append]; omega) q hq).trans ((hfrB30 _ (fun u => by simp only [List.count_append]; omega) q hq).trans (hfrB4_in _ (fun u => by simp only [List.count_append]; omega) q hq))))
      (hKb.b02.congr (fun q hq => (hfrB20 _ (fun u => by simp only [List.count_append]; omega) q hq).trans ((hfrB30 _ (fun u => by simp only [List.count_append]; omega) q hq).trans (hfrB4_in _ (fun u => by simp only [List.count_append]; omega) q hq))))
      (hKb.b03.congr (fun q hq => (hfrB20 _ (fun u => by simp only [List.count_append]; omega) q hq).trans ((hfrB30 _ (fun u => by simp only [List.count_append]; omega) q hq).trans (hfrB4_in _ (fun u => by simp only [List.count_append]; omega) q hq))))
      (hKb.b04.congr (fun q hq => (hfrB20 _ (fun u => by simp only [List.count_append]; omega) q hq).trans ((hfrB30 _ (fun u => by simp only [List.count_append]; omega) q hq).trans (hfrB4_in _ (fun u => by simp only [List.count_append]; omega) q hq))))
      (hKb.b05.congr (fun q hq => (hfrB20 _ (fun u => by simp only [List.count_append]; omega) q hq).trans ((hfrB30 _ (fun u => by simp only [List.count_append]; omega) q hq).trans (hfrB4_in _ (fun u => by simp only [List.count_append]; omega) q hq))))
      (hKb.b06.congr (fun q hq => (hfrB20 _ (fun u => by simp only [List.count_append]; omega) q hq).trans ((hfrB30 _ (fun u => by simp only [List.count_append]; omega) q hq).trans (hfrB4_in _ (fun u => by simp only [List.count_append]; omega) q hq))))
      hzB2
  rw [hrB1]
  have hfrB10 : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ I.r0Hi ++ I.r6Hi).count w) →
      ∀ q ∈ sub, sB1.basis q = s0.basis q := fun sub hle q hq =>
    (hfrB1 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hle u; have := hIw u; have := hKw u; have := hCB4 u; have := hCB3 u; have := hCB2 u; simp only [List.count_append] at *; omega) hq)).trans
    ((hfrB20 sub (fun u => by have := hle u; simp only [List.count_append] at *; omega) q hq).trans
    ((hfrB30 sub (fun u => by have := hle u; simp only [List.count_append] at *; omega) q hq).trans
     (hfrB4_in sub (fun u => by have := hle u; simp only [List.count_append] at *; omega) q hq)))
  refine ⟨⟨hr0_l, hl_r1, hl_r2_orig, hl_r3_136, hl_r4_orig, hl_r5_8, hr6_l⟩,
    List.perm_iff_count.mpr (fun w => by
      simp only [W4_Toom4_Sem7a.leafRegsWires, W4_Toom4_Sem7a.interpRegsWires, interpKeptWiresR34, List.count_append]
      have := hCB4 w; have := hCB3 w; have := hCB2 w; have := hCB1 w; omega),
    by rw [hphB1, hphB2, hphB3, hphB4],
    ⟨(regValue_congr I.r0Hi _ _ (hfrB10 I.r0Hi (fun u => by simp only [List.count_append]; omega))).trans hv0,
     hvB1_r1, hvB1_r2, hvB1_r3, hvB1_r4, hvB1_r5,
     (regValue_congr I.r6Hi _ _ (hfrB10 I.r6Hi (fun u => by simp only [List.count_append]; omega))).trans hv6⟩,
    hzB1,
    fun q hq => by
      have hq4 : q ∉ I.c1Hi ++ I.c3 ++ I.c5Hi ++ keptWires K.k17 ++ keptWires K.k18 ++ keptWires K.k19 ++ keptWires K.k20 ++ keptWires K.k21 ++ pool :=
        fun hm => hq (count_mem_of_le (fun u => by have := hIw u; have := hKw u; simp only [List.count_append] at *; omega) hm)
      have hq3 : q ∉ I.c4 ++ I.c2 ++ r5_5 ++ keptWires K.k12 ++ keptWires K.k13 ++ keptWires K.k14 ++ keptWires K.k15 ++ keptWires K.k16 ++ p13 :=
        fun hm => hq (count_mem_of_le (fun u => by have := hIw u; have := hKw u; have := hCB4 u; simp only [List.count_append] at *; omega) hm)
      have hq2 : q ∉ (I.c4 ++ [b131]) ++ [b132] ++ r5_8 ++ keptWires K.k07 ++ keptWires K.k08 ++ keptWires K.k09 ++ keptWires K.k10 ++ keptWires K.k11 ++ p27 :=
        fun hm => hq (count_mem_of_le (fun u => by have := hIw u; have := hKw u; have := hCB4 u; have := hCB3 u; simp only [List.count_append] at *; omega) hm)
      have hq1 : q ∉ r1_1 ++ r2_1 ++ r4_2 ++ r5_8 ++ keptWires K.k01 ++ keptWires K.k02 ++ keptWires K.k03 ++ keptWires K.k04 ++ keptWires K.k05 ++ keptWires K.k06 ++ p40 :=
        fun hm => hq (count_mem_of_le (fun u => by have := hIw u; have := hKw u; have := hCB4 u; have := hCB3 u; have := hCB2 u; simp only [List.count_append] at *; omega) hm)
      rw [hfrB1 q hq1, hfrB2 q hq2, hfrB3 q hq3, hfrB4 q hq4]⟩

end InterpR34Sem

end ECDSAAdd.Entrant.OptSquareR34

end Consolidated_OptSquareR34Part8

-- ===== Consolidated OptSquareR34 =====
section Consolidated_OptSquareR34

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.OptSquareR34

open ECDSAAdd ECDSAAdd.Secp256k1 ECDSAAdd.Arithmetic ECDSAAdd.Entrant
open W4_Toom4_Square W4_Toom4_Sem W4_Toom4_Arith7 W4_Toom4_Sem7a

/-! ## 3. Complete `coreO24_R34_raw` Definition, Parametric `CoreToom4Spec`, & Static Certificate -/

section CoreR34

/-- Middle-stage wire-and-pool tuple for the negated-`R3`/`R4` Toom-4 pipeline. -/
def toom4BackTupleR34Of (out M : List Wire) (G : Wire) (pool : Pool) : LeafRegs × Pool :=
  let y3_0 := (M.drop 191).headD 0
  let (_, _, leafRegs, p37) := toom4LeavesMake M pool
  let (_, iRegs, iKept, p38) := toom4InterpFwdR34 y3_0 leafRegs p37
  let (_, c4_130, cSt, p39) := toom4CascadeFwdR34 y3_0 iRegs p38
  let iRegs130 := { iRegs with c4 := c4_130 }
  let (_, fSt, p40) := toom4FoldFwd iRegs130 cSt 4 true p39
  let (_, p41) := qprogTqCtrl G fSt.W_lo out p40
  let (_, p42) := toom4FoldRev fSt p41
  let (_, c4_131, p43) := toom4CascadeRevR34 y3_0 iRegs130 c4_130 cSt p42
  let (_, leafRegsBack, p44) := toom4InterpRevR34 y3_0 { iRegs with c4 := c4_131 } iKept p43
  (leafRegsBack, p44)

def toom4MidR34OriginalOf (out M : List Wire) (G : Wire) (pool : Pool) : Program :=
  let y3_0 := (M.drop 191).headD 0
  let (_, _, leafRegs, p37) := toom4LeavesMake M pool
  let (pIF, iRegs, iKept, p38) := toom4InterpFwdR34 y3_0 leafRegs p37
  let (pCF, c4_130, cSt, p39) := toom4CascadeFwdR34 y3_0 iRegs p38
  let iRegs130 := { iRegs with c4 := c4_130 }
  let (pFF, fSt, p40) := toom4FoldFwd iRegs130 cSt 4 true p39
  let (pQP, p41) := qprogTqCtrl G fSt.W_lo out p40
  let (pFR, p42) := toom4FoldRev fSt p41
  let (pCR, c4_131, p43) := toom4CascadeRevR34 y3_0 iRegs130 c4_130 cSt p42
  let (pIR, _, _) := toom4InterpRevR34 y3_0 { iRegs with c4 := c4_131 } iKept p43
  pIF ++ pCF ++ pFF ++ pQP ++ pFR ++ pCR ++ pIR

def toom4MidPreIRR34Of (out M : List Wire) (G : Wire) (pool : Pool) : Program × Pool :=
  let y3_0 := (M.drop 191).headD 0
  let (_, _, leafRegs, p37) := toom4LeavesMake M pool
  let (pIF, iRegs, _, p38) := toom4InterpFwdR34 y3_0 leafRegs p37
  let (pCF, c4_130, cSt, p39) := toom4CascadeFwdR34 y3_0 iRegs p38
  let iRegs130 := { iRegs with c4 := c4_130 }
  let (pFF, fSt, p40) := toom4FoldFwd iRegs130 cSt 4 true p39
  let (pQP, p41) := qprogTqCtrl G fSt.W_lo out p40
  let (pFR, p42) := toom4FoldRev fSt p41
  let (pCR, _, p43) := toom4CascadeRevR34 y3_0 iRegs130 c4_130 cSt p42
  (pIF ++ pCF ++ pFF ++ pQP ++ pFR ++ pCR, p43)

def toom4BackTupleR34 : LeafRegs × Pool :=
  toom4BackTupleR34Of toom4Out toom4M toom4G cleanPool1005

def leavesMakeR34 : Program :=
  toom4LeavesMakeR34 toom4M OptSquare.toom4LeafRegs OptSquare.toom4P37

def leavesClearR34 : Program :=
  toom4LeavesClearR34 toom4M toom4BackTupleR34.1 toom4BackTupleR34.2

def toom4MidR34Original : Program :=
  toom4MidR34OriginalOf toom4Out toom4M toom4G cleanPool1005

def coreO24_R34_raw : Program :=
  leavesMakeR34 ++ toom4MidR34Original ++ leavesClearR34

attribute [local irreducible] toom4LeavesMake toom4InterpFwdR34 toom4CascadeFwdR34
  toom4FoldFwd qprogTqCtrl toom4FoldRev toom4CascadeRevR34 toom4InterpRevR34
  toom4LeavesMakeR34 toom4LeavesClearR34 in
/-- Parametric end-to-end Hoare specification for the negated-`R3`/`R4` Toom-4 core;
    accepts any `midOpt` matching `toom4MidR34OriginalOf` on reachable leaf/pool states. -/
theorem coreO24_R34_spec_gen (out M : List Wire) (G : Wire) (pool : Pool)
    (midOpt : Program)
    (hMidSameRun : ∀ tape s (y0r y1 y2 y3 : Nat),
      W4_Toom4_Sem7a.LeafRegsLen (toom4LeavesMake M pool).2.2.1 →
      LeafValuesR34 y0r y1 y2 y3 (toom4LeavesMake M pool).2.2.1 s.basis →
      AllZero (toom4LeavesMake M pool).2.2.2 s.basis →
      (s.basis ((M.drop 191).headD 0)).toNat = y3 % 2 →
      AllZero (toom4MidPreIRR34Of out M G pool).2
        (run (toom4MidPreIRR34Of out M G pool).1
          (tape.take (measurementCount (toom4MidPreIRR34Of out M G pool).1)) s).basis →
      W4_Toom4_Sem7a.LeafRegsLen (toom4BackTupleR34Of out M G pool).1 →
      LeafValuesR34 y0r y1 y2 y3 (toom4BackTupleR34Of out M G pool).1
        (run (toom4MidR34OriginalOf out M G pool) tape s).basis →
      AllZero (toom4BackTupleR34Of out M G pool).2
        (run (toom4MidR34OriginalOf out M G pool) tape s).basis →
      ((run (toom4MidR34OriginalOf out M G pool) tape s).basis ((M.drop 191).headD 0)).toNat = y3 % 2 →
      run midOpt tape s = run (toom4MidR34OriginalOf out M G pool) tape s)
    (hnd : (out ++ M ++ [G] ++ pool).Nodup)
    (hout : out.length = 256) (hM : M.length = 255) (hpoolLen : pool.length = 1005) :
    ∀ (X Mval : Nat) (Bc : Bool) (_hX : X < p) (_hM : Mval < 2 ^ 255)
      (s0 : State) (m : List Bool),
      s0.basis G = Bc →
      regValue out s0.basis = X →
      regValue M s0.basis = Mval →
      (∀ q ∈ pool, s0.basis q = false) →
      let coreP := toom4LeavesMakeR34 M (toom4LeavesMake M pool).2.2.1 (toom4LeavesMake M pool).2.2.2 ++
        midOpt ++
        toom4LeavesClearR34 M (toom4BackTupleR34Of out M G pool).1 (toom4BackTupleR34Of out M G pool).2
      (run coreP m s0).phase = s0.phase ∧
      regValue out (run coreP m s0).basis =
        p - 1 - ((X + p - (if Bc then ((2 * Mval + 1) * (2 * Mval + 1) + foldDelta) % p else 0)) % p) ∧
      ∀ q, q ∉ out → (run coreP m s0).basis q = s0.basis q := by
  intro X Mval Bc hX _hM s0 m hG hOut hMval hPool0
  dsimp only
  set y3_0 := (M.drop 191).headD 0
  obtain ⟨leavesMakeFull, mkProgs, leafRegs, p37, hMk⟩ :
      ∃ a b c d, toom4LeavesMake M pool = (a, b, c, d) := by
    rcases toom4LeavesMake M pool with ⟨a, b, c, d⟩; exact ⟨a, b, c, d, rfl⟩
  obtain ⟨pInterpF, iRegs, iKept, p38, hIF⟩ :
      ∃ a b c d, toom4InterpFwdR34 y3_0 leafRegs p37 = (a, b, c, d) := by
    rcases toom4InterpFwdR34 y3_0 leafRegs p37 with ⟨a, b, c, d⟩; exact ⟨a, b, c, d, rfl⟩
  obtain ⟨pCascF, c4_130, cSt, p39, hCF⟩ :
      ∃ a b c d, toom4CascadeFwdR34 y3_0 iRegs p38 = (a, b, c, d) := by
    rcases toom4CascadeFwdR34 y3_0 iRegs p38 with ⟨a, b, c, d⟩; exact ⟨a, b, c, d, rfl⟩
  set iRegs130 : InterpRegs := { iRegs with c4 := c4_130 }
  obtain ⟨pFoldF, fSt, p40, hFF⟩ :
      ∃ a b c, toom4FoldFwd iRegs130 cSt 4 true p39 = (a, b, c) := by
    rcases toom4FoldFwd iRegs130 cSt 4 true p39 with ⟨a, b, c⟩; exact ⟨a, b, c, rfl⟩
  obtain ⟨pQp, p41, hQp⟩ :
      ∃ a b, qprogTqCtrl G fSt.W_lo out p40 = (a, b) := by
    rcases qprogTqCtrl G fSt.W_lo out p40 with ⟨a, b⟩; exact ⟨a, b, rfl⟩
  obtain ⟨pFoldR, p42, hFR⟩ :
      ∃ a b, toom4FoldRev fSt p41 = (a, b) := by
    rcases toom4FoldRev fSt p41 with ⟨a, b⟩; exact ⟨a, b, rfl⟩
  obtain ⟨pCascR, c4_131, p43, hCR⟩ :
      ∃ a b c, toom4CascadeRevR34 y3_0 iRegs130 c4_130 cSt p42 = (a, b, c) := by
    rcases toom4CascadeRevR34 y3_0 iRegs130 c4_130 cSt p42 with ⟨a, b, c⟩; exact ⟨a, b, c, rfl⟩
  obtain ⟨pInterpR, leafRegsBack, p44, hIR⟩ :
      ∃ a b c, toom4InterpRevR34 y3_0 { iRegs with c4 := c4_131 } iKept p43 = (a, b, c) := by
    rcases toom4InterpRevR34 y3_0 { iRegs with c4 := c4_131 } iKept p43 with ⟨a, b, c⟩; exact ⟨a, b, c, rfl⟩
  have hBack_eq : toom4BackTupleR34Of out M G pool = (leafRegsBack, p44) := by
    unfold toom4BackTupleR34Of; dsimp only; rw [hMk]; dsimp only; rw [hIF]; dsimp only
    rw [hCF]; dsimp only; rw [hFF]; dsimp only; rw [hQp]; dsimp only
    rw [hFR]; dsimp only; rw [hCR]; dsimp only; rw [hIR]
  have hMid_eq : toom4MidR34OriginalOf out M G pool =
      pInterpF ++ pCascF ++ (pFoldF ++ pQp ++ pFoldR) ++ pCascR ++ pInterpR := by
    unfold toom4MidR34OriginalOf; dsimp only; rw [hMk]; dsimp only; rw [hIF]; dsimp only
    rw [hCF]; dsimp only; rw [hFF]; dsimp only; rw [hQp]; dsimp only
    rw [hFR]; dsimp only; rw [hCR]; dsimp only; rw [hIR]; dsimp only
    simp only [List.append_assoc]
  have hPre_eq : toom4MidPreIRR34Of out M G pool =
      (pInterpF ++ pCascF ++ pFoldF ++ pQp ++ pFoldR ++ pCascR, p43) := by
    unfold toom4MidPreIRR34Of; dsimp only; rw [hMk]; dsimp only; rw [hIF]; dsimp only
    rw [hCF]; dsimp only; rw [hFF]; dsimp only; rw [hQp]; dsimp only
    rw [hFR]; dsimp only; rw [hCR]
  -- Extract layout facts from dummy zero state `sZ`
  let sZ : State := ⟨false, fun _ => false⟩
  have hzM : regValue M sZ.basis = 0 := (allZero_iff_regValue_zero M _).mp (fun _ _ => rfl)
  have hzP : AllZero pool sZ.basis := fun _ _ => rfl
  have hMkZ := W4_Toom4_Sem7a.toom4LeavesMake_spec M pool
    (nodup_of_count_le_local hnd (fun w => by simp only [List.count_append]; omega)) hM (by omega) sZ [] hzP
  rw [hMk] at hMkZ; dsimp only at hMkZ
  obtain ⟨hL_len, hp37_l, hPerm1, _, _, hp37_0Z, _⟩ := hMkZ
  have hy3_cnt : ∀ w, ([y3_0] : List Wire).count w ≤ M.count w :=
    (W4_Toom4_Sem7a.headD_drop_191_spec M hM sZ.basis).1
  -- Extract `iRegs`, `iKept`, `c4_130`, `cSt`, `p39` layout on `s1` (actual state after `leavesMakeR34`!)
  rw [hMk, hBack_eq]; dsimp only
  obtain ⟨mMk, mMid, mCl, hrun3⟩ := W4_Toom4_Sem.run_append3
    (toom4LeavesMakeR34 M leafRegs p37) midOpt
    (toom4LeavesClearR34 M leafRegsBack p44) m s0
  rw [hrun3]; clear hrun3
  -- Stage 1: `toom4LeavesMakeR34`
  set mVal := regValue M s0.basis
  have hmVal_lt : mVal < 2 ^ 255 := by rw [← hM]; exact regValue_lt M s0.basis
  obtain ⟨hy0r_lt, _, hy1_lt, hy2_lt, hy3_lt, hdecomp⟩ := W4_Toom4_Arith7.odd_limb_decomp mVal hmVal_lt
  have hy3_0_s0 : (s0.basis y3_0).toNat = W4_Toom4_Sem7a.y3Of mVal % 2 :=
    (W4_Toom4_Sem7a.headD_drop_191_spec M hM s0.basis).2
  have hMkOpt := toom4LeavesMakeR34_spec M leafRegs p37
    (nodup_of_count_le_local hnd (fun w => by have := hPerm1.count_eq (a := w); simp only [List.count_append] at *; omega))
    hM hL_len (by omega) s0 mMk
    (allZero_sub_r34 (fun w => by have := hPerm1.count_eq (a := w); simp only [List.count_append] at *; omega) hPool0)
    (allZero_sub_r34 (fun w => by have := hPerm1.count_eq (a := w); simp only [List.count_append] at *; omega) hPool0)
  generalize run (toom4LeavesMakeR34 M leafRegs p37) mMk s0 = s1 at *
  obtain ⟨hs1_ph, hs1_Lv, hs1_p37_0, hs1_fr_lp⟩ := hMkOpt
  have hs1_fr : ∀ q, q ∉ pool → s1.basis q = s0.basis q := fun q hq =>
    hs1_fr_lp q (fun hm => hq (hPerm1.subset hm))
  have hs1_y3_0 : (s1.basis y3_0).toNat = W4_Toom4_Sem7a.y3Of mVal % 2 := by
    rw [hs1_fr y3_0 (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by
      have := hy3_cnt w; simp only [List.count_append]; omega) (by simp : y3_0 ∈ [y3_0])), hy3_0_s0]
  -- Middle stages
  set pPreIR := pInterpF ++ pCascF ++ pFoldF ++ pQp ++ pFoldR ++ pCascR
  set m_preR := mMid.take (measurementCount pPreIR)
  set mIR := mMid.drop (measurementCount pPreIR)
  have hPreIR_assoc : pPreIR = pInterpF ++ pCascF ++ (pFoldF ++ pQp ++ pFoldR) ++ pCascR := by
    simp only [pPreIR, List.append_assoc]
  obtain ⟨m_preCR, mCR, hrCR⟩ := run_append2 (pInterpF ++ pCascF ++ (pFoldF ++ pQp ++ pFoldR)) pCascR m_preR s1
  obtain ⟨m_preF, mFold, hrF⟩ := run_append2 (pInterpF ++ pCascF) (pFoldF ++ pQp ++ pFoldR) m_preCR s1
  obtain ⟨mIF, mCF, hrIF⟩ := run_append2 pInterpF pCascF m_preF s1
  -- Stage 2: InterpFwdR34
  have hIFS := toom4InterpFwdR34_spec y3_0 leafRegs p37
    (nodup_of_count_le_local hnd (fun w => by
      have := hy3_cnt w; have := hPerm1.count_eq (a := w); simp only [List.count_append] at *; omega))
    hL_len (by omega)
    (W4_Toom4_Sem7a.y0rOf mVal) (W4_Toom4_Sem7a.y1Of mVal) (W4_Toom4_Sem7a.y2Of mVal) (W4_Toom4_Sem7a.y3Of mVal)
    hy0r_lt hy1_lt hy2_lt hy3_lt s1 mIF hs1_y3_0 hs1_Lv hs1_p37_0
  rw [hIF] at hIFS; dsimp only at hIFS
  generalize run pInterpF mIF s1 = s2 at *
  obtain ⟨hI_len, hp38_ge, hPerm2, hs2_ph, hs2_Iv, hs2_p38_0, ⟨avI, havI_rel, hLayI, hs2_KbI⟩, hs2_fr⟩ := hIFS
  have hs2_y3_0 : (s2.basis y3_0).toNat = W4_Toom4_Sem7a.y3Of mVal % 2 := by
    rw [hs2_fr y3_0 (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by
      have := hy3_cnt w; have := hPerm1.count_eq (a := w); simp only [List.count_append] at *; omega) (by simp : y3_0 ∈ [y3_0])), hs1_y3_0]
  -- Stage 3: CascadeFwdR34
  have hCFS := toom4CascadeFwdR34_spec y3_0 iRegs p38
    (nodup_of_count_le_local hnd (fun w => by
      have := hy3_cnt w; have := hPerm1.count_eq (a := w); have := hPerm2.count_eq (a := w)
      simp only [List.count_append] at *; omega))
    hI_len (by omega)
    (W4_Toom4_Sem7a.y0rOf mVal) (W4_Toom4_Sem7a.y1Of mVal) (W4_Toom4_Sem7a.y2Of mVal) (W4_Toom4_Sem7a.y3Of mVal)
    hy0r_lt hy1_lt hy2_lt hy3_lt s2 mCF hs2_y3_0 hs2_Iv hs2_p38_0
  rw [hCF] at hCFS; dsimp only at hCFS
  generalize run pCascF mCF s2 = s3 at *
  obtain ⟨hc4_130_l, hc6_eq, hp39_ge, hPerm3, hs3_ph, hs3_Cv, hs3_p39_0, ⟨avC, havC_rel, hLayC, hs3_KbC⟩, hs3_fr⟩ := hCFS
  have hI130_len : W4_Toom4_Sem7a.InterpRegsLen iRegs130 :=
    ⟨hI_len.1, hI_len.2.1, hI_len.2.2.1, hI_len.2.2.2.1, hc4_130_l, hI_len.2.2.2.2.2.1, hI_len.2.2.2.2.2.2⟩
  have hIw130_cnt : ∀ w, (W4_Toom4_Sem7a.interpRegsWires iRegs130).count w + (cascadeExtraWires cSt).count w + p39.count w =
      (W4_Toom4_Sem7a.interpRegsWires iRegs).count w + p38.count w := fun w => by
    have := hPerm3.count_eq (a := w)
    simp only [iRegs130, W4_Toom4_Sem7a.interpRegsWires, List.count_append] at *; omega
  have hPermPool : List.Perm (W4_Toom4_Sem7a.interpRegsWires iRegs130 ++ interpKeptWiresR34 iKept ++
      cascadeExtraWires cSt ++ p39) pool :=
    W4_Toom4_Sem7a.perm_of_count_eq (fun w => by
      have := hPerm1.count_eq (a := w); have := hPerm2.count_eq (a := w); have := hIw130_cnt w
      simp only [List.count_append] at *; omega)
  have hPermPool_i : List.Perm (W4_Toom4_Sem7a.interpRegsWires iRegs ++ interpKeptWiresR34 iKept ++ p38) pool :=
    W4_Toom4_Sem7a.perm_of_count_eq (fun w => by
      have := hPerm1.count_eq (a := w); have := hPerm2.count_eq (a := w)
      simp only [List.count_append] at *; omega)
  have hs3_fr0 : ∀ q, q ∉ pool → s3.basis q = s0.basis q := fun q hq => by
    rw [hs3_fr q (fun hm => hq (hPermPool_i.subset (by
          have := List.mem_append.mp hm; rcases this with h1 | h2
          · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl h1)))
          · exact List.mem_append.mpr (Or.inr h2)))),
        hs2_fr q (fun hm => hq (hPerm1.subset hm)),
        hs1_fr q hq]
  have hs3_KbI : InterpKeptBitsR34 (W4_Toom4_Sem7a.y0rOf mVal) (W4_Toom4_Sem7a.y1Of mVal)
      (W4_Toom4_Sem7a.y2Of mVal) (W4_Toom4_Sem7a.y3Of mVal) iKept s3.basis :=
    hs2_KbI.congr (fun w hw => hs3_fr w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hPermPool_i.count_eq (a := u); simp only [List.count_append] at *; omega) hw))
  have hs3_y3_0 : (s3.basis y3_0).toNat = W4_Toom4_Sem7a.y3Of mVal % 2 := by
    rw [hs3_fr0 y3_0 (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by
      have := hy3_cnt w; simp only [List.count_append]; omega) (by simp : y3_0 ∈ [y3_0])), hy3_0_s0]
  have hWhiH_s3 := W4_Toom4_Sem7a.whi_h_spec iRegs130 cSt hI130_len hc6_eq
    (W4_Toom4_Sem7a.y0rOf mVal) (W4_Toom4_Sem7a.y1Of mVal) (W4_Toom4_Sem7a.y2Of mVal) (W4_Toom4_Sem7a.y3Of mVal)
    hy0r_lt hy1_lt hy2_lt hy3_lt s3.basis hs3_Cv
  have hWhi_len : (W4_Toom4_Square.slice iRegs130.r0Hi 0 61 ++ [((iRegs130.r0Hi.drop 61).headD 0)] ++
      W4_Toom4_Square.slice iRegs130.c1Hi 0 63 ++ W4_Toom4_Square.slice iRegs130.c2 0 64 ++ W4_Toom4_Square.slice iRegs130.c3 0 64).length = 253 := hWhiH_s3.1
  have hH_len : (W4_Toom4_Square.slice iRegs130.c4 0 64 ++ [((iRegs130.c4.drop 64).headD 0)] ++
      W4_Toom4_Square.slice iRegs130.c5Hi 0 63 ++ W4_Toom4_Square.slice cSt.c6 0 128).length = 256 := hWhiH_s3.2.1
  have hWhiH_cnt := hWhiH_s3.2.2.1
  have hnd_fold : (out ++ [G] ++
      (W4_Toom4_Square.slice iRegs130.r0Hi 0 61 ++ [((iRegs130.r0Hi.drop 61).headD 0)] ++
        W4_Toom4_Square.slice iRegs130.c1Hi 0 63 ++ W4_Toom4_Square.slice iRegs130.c2 0 64 ++ W4_Toom4_Square.slice iRegs130.c3 0 64) ++
      (W4_Toom4_Square.slice iRegs130.c4 0 64 ++ [((iRegs130.c4.drop 64).headD 0)] ++
        W4_Toom4_Square.slice iRegs130.c5Hi 0 63 ++ W4_Toom4_Square.slice cSt.c6 0 128) ++ p39).Nodup :=
    nodup_of_count_le_local hnd (fun w => by
      have hCw : ([cSt.c6_0, cSt.c6_1] : List Wire).count w ≤ (cascadeExtraWires cSt).count w := by
        simp only [cascadeExtraWires, List.count_append, List.count_cons, List.count_nil]; omega
      have hW := hWhiH_cnt w; have hP := hPermPool.count_eq (a := w)
      simp only [List.count_append, List.count_cons, List.count_nil] at *; omega)
  have hsq_eq : 1 + 8 * regValue (W4_Toom4_Square.slice iRegs130.r0Hi 0 61 ++ [((iRegs130.r0Hi.drop 61).headD 0)] ++
      W4_Toom4_Square.slice iRegs130.c1Hi 0 63 ++ W4_Toom4_Square.slice iRegs130.c2 0 64 ++ W4_Toom4_Square.slice iRegs130.c3 0 64) s3.basis +
      2 ^ 256 * regValue (W4_Toom4_Square.slice iRegs130.c4 0 64 ++ [((iRegs130.c4.drop 64).headD 0)] ++
      W4_Toom4_Square.slice iRegs130.c5Hi 0 63 ++ W4_Toom4_Square.slice cSt.c6 0 128) s3.basis =
      (2 * mVal + 1) * (2 * mVal + 1) := by
    rw [hWhiH_s3.2.2.2]; unfold W4_Toom4_Sem7a.y0rOf W4_Toom4_Sem7a.y1Of W4_Toom4_Sem7a.y2Of W4_Toom4_Sem7a.y3Of
    rw [← hdecomp]
  -- Stages 4–6: FoldFwd ++ QprogTq ++ FoldRev
  have hout_disj : ∀ q ∈ out, q ∉ pool := fun q hq =>
    W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by simp only [List.count_append]; omega) hq
  have hout_s3 : ∀ q ∈ out, s3.basis q = s0.basis q := fun q hq => hs3_fr0 q (hout_disj q hq)
  have hG_not_pool : G ∉ pool :=
    W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by simp only [List.count_append]; omega) (by simp : G ∈ [G])
  have hG_s3 : s3.basis G = s0.basis G := hs3_fr0 G hG_not_pool
  have hXlt_s3 : regValue out s3.basis < p := by rw [regValue_congr out _ _ hout_s3, hOut]; exact hX
  have hMid := W4_Toom4_Sem7b.fold_qprog_roundtrip iRegs130 cSt out G 4 true p39
    hout hWhi_len hH_len (by decide) (by omega) hnd_fold s3 mFold hs3_p39_0 hXlt_s3
  dsimp only at hMid
  rw [hFF] at hMid; dsimp only at hMid
  rw [hQp] at hMid; dsimp only at hMid
  rw [hFR] at hMid; dsimp only at hMid
  generalize hs5_def : run (pFoldF ++ pQp ++ pFoldR) mFold s3 = s5 at *
  obtain ⟨hs5_ph, hPerm42, hp42_0, hs5_out, hfr53⟩ := hMid
  -- Stage 7: CascadeRevR34
  have hPermPool42 : List.Perm (W4_Toom4_Sem7a.interpRegsWires iRegs130 ++ interpKeptWiresR34 iKept ++
      cascadeExtraWires cSt ++ p42) pool :=
    W4_Toom4_Sem7a.perm_of_count_eq (fun w => by
      have := hPermPool.count_eq (a := w); have := hPerm42.count_eq (a := w); simp only [List.count_append] at *; omega)
  have hs5_y3_0 : (s5.basis y3_0).toNat = W4_Toom4_Sem7a.y3Of mVal % 2 := by
    rw [hfr53 y3_0 (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by
      have := hy3_cnt w; have := hPermPool.count_eq (a := w); simp only [List.count_append] at *; omega) (by simp : y3_0 ∈ [y3_0])), hs3_y3_0]
  have hs5_M : regValue M s5.basis = mVal :=
    regValue_congr M _ _ (fun w hw =>
      (hfr53 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hPermPool.count_eq (a := u); simp only [List.count_append] at *; omega) hw)).trans
      (hs3_fr0 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by simp only [List.count_append]; omega) hw)))
  have hs5_Cv : CascadeValues (W4_Toom4_Sem7a.y0rOf mVal) (W4_Toom4_Sem7a.y1Of mVal)
      (W4_Toom4_Sem7a.y2Of mVal) (W4_Toom4_Sem7a.y3Of mVal) iRegs130 cSt s5.basis := by
    have hI53 : ∀ w ∈ W4_Toom4_Sem7a.interpRegsWires iRegs130, s5.basis w = s3.basis w := fun w hw =>
      hfr53 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hPermPool.count_eq (a := u); simp only [List.count_append] at *; omega) hw)
    have hC53 : ∀ w ∈ cSt.c6, s5.basis w = s3.basis w := fun w hw =>
      hfr53 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have h1 : ([cSt.c6_0, cSt.c6_1] : List Wire).count u ≤ (cascadeExtraWires cSt).count u := by
          simp only [cascadeExtraWires, List.count_append, List.count_cons, List.count_nil]; omega
        have h2 : iRegs130.r6Hi.count u ≤ (W4_Toom4_Sem7a.interpRegsWires iRegs130).count u := by
          simp only [W4_Toom4_Sem7a.interpRegsWires, List.count_append]; omega
        rw [hc6_eq]; have := hPermPool.count_eq (a := u)
        simp only [iRegs130, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)
    exact ⟨
      (regValue_congr _ _ _ (fun w hw => hI53 w (by simp [W4_Toom4_Sem7a.interpRegsWires, hw]))).trans hs3_Cv.1,
      (regValue_congr _ _ _ (fun w hw => hI53 w (by simp [W4_Toom4_Sem7a.interpRegsWires, hw]))).trans hs3_Cv.2.1,
      (regValue_congr _ _ _ (fun w hw => hI53 w (by simp [W4_Toom4_Sem7a.interpRegsWires, hw]))).trans hs3_Cv.2.2.1,
      (regValue_congr _ _ _ (fun w hw => hI53 w (by simp [W4_Toom4_Sem7a.interpRegsWires, hw]))).trans hs3_Cv.2.2.2.1,
      (regValue_congr _ _ _ (fun w hw => hI53 w (by simp [W4_Toom4_Sem7a.interpRegsWires, hw]))).trans hs3_Cv.2.2.2.2.1,
      (regValue_congr _ _ _ (fun w hw => hI53 w (by simp [W4_Toom4_Sem7a.interpRegsWires, hw]))).trans hs3_Cv.2.2.2.2.2.1,
      (regValue_congr _ _ _ hC53).trans hs3_Cv.2.2.2.2.2.2⟩
  have hs5_KbC : CascadeKeptBitsR34 (W4_Toom4_Sem7a.y0rOf mVal) (W4_Toom4_Sem7a.y1Of mVal)
      (W4_Toom4_Sem7a.y2Of mVal) (W4_Toom4_Sem7a.y3Of mVal) cSt s5.basis :=
    hs3_KbC.congr (fun w hw => hfr53 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hPermPool.count_eq (a := u); simp only [List.count_append] at *; omega) hw))
  have hs5_KbI : InterpKeptBitsR34 (W4_Toom4_Sem7a.y0rOf mVal) (W4_Toom4_Sem7a.y1Of mVal)
      (W4_Toom4_Sem7a.y2Of mVal) (W4_Toom4_Sem7a.y3Of mVal) iKept s5.basis :=
    hs3_KbI.congr (fun w hw => hfr53 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hPermPool.count_eq (a := u); simp only [List.count_append] at *; omega) hw))
  have hCRS := toom4CascadeRevR34_spec y3_0 iRegs130 c4_130 cSt p42
    (nodup_of_count_le_local hnd (fun w => by
      have := hy3_cnt w; have := hPermPool42.count_eq (a := w); simp only [iRegs130, W4_Toom4_Sem7a.interpRegsWires, List.count_append] at *; omega))
    hI130_len hc6_eq avC (by rw [hPerm42.length_eq]; exact havC_rel) hLayC
    (W4_Toom4_Sem7a.y0rOf mVal) (W4_Toom4_Sem7a.y1Of mVal) (W4_Toom4_Sem7a.y2Of mVal) (W4_Toom4_Sem7a.y3Of mVal)
    hy0r_lt hy1_lt hy2_lt hy3_lt s5 mCR hs5_y3_0 hs5_Cv hs5_KbC hp42_0
  rw [hCR] at hCRS; dsimp only at hCRS
  generalize hs6_def : run pCascR mCR s5 = s6 at *
  obtain ⟨hc4_131_l, hPerm43, hs6_ph, hs6_Iv, hs6_p43_0, hs6_fr⟩ := hCRS
  set iRegs131 : InterpRegs := { iRegs with c4 := c4_131 }
  have hI131_len : InterpRegsLenR34 iRegs131 :=
    ⟨hI_len.1, hI_len.2.1, hI_len.2.2.1, hI_len.2.2.2.1, hc4_131_l, hI_len.2.2.2.2.2.1, hI_len.2.2.2.2.2.2⟩
  have hp43_len_eq : p43.length = p38.length := by
    have h1 := hPerm43.length_eq
    have h2 := hPerm42.length_eq
    have h3 := hPerm3.length_eq
    have h4 : c4_131.length = iRegs.c4.length := by rw [hc4_131_l, hI_len.2.2.2.2.1]
    simp only [List.length_append] at h1 h3; omega
  have hPermPool43 : List.Perm (W4_Toom4_Sem7a.interpRegsWires iRegs131 ++ interpKeptWiresR34 iKept ++ p43) pool :=
    W4_Toom4_Sem7a.perm_of_count_eq (fun w => by
      have := hPermPool42.count_eq (a := w); have := hPerm43.count_eq (a := w)
      simp only [iRegs131, iRegs130, W4_Toom4_Sem7a.interpRegsWires, List.count_append] at *; omega)
  have hs6_y3_0 : (s6.basis y3_0).toNat = W4_Toom4_Sem7a.y3Of mVal % 2 := by
    rw [hs6_fr y3_0 (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hy3_cnt u; have := hPermPool42.count_eq (a := u); simp only [iRegs130, W4_Toom4_Sem7a.interpRegsWires, List.count_append] at *; omega) (by simp : y3_0 ∈ [y3_0])), hs5_y3_0]
  have hs6_KbI : InterpKeptBitsR34 (W4_Toom4_Sem7a.y0rOf mVal) (W4_Toom4_Sem7a.y1Of mVal)
      (W4_Toom4_Sem7a.y2Of mVal) (W4_Toom4_Sem7a.y3Of mVal) iKept s6.basis :=
    hs5_KbI.congr (fun w hw => hs6_fr w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hPermPool42.count_eq (a := u); simp only [iRegs130, W4_Toom4_Sem7a.interpRegsWires, List.count_append] at *; omega) hw))
  -- Stage 8: InterpRevR34
  have hIRS := toom4InterpRevR34_spec y3_0 iRegs131 iKept p43
    (nodup_of_count_le_local hnd (fun w => by
      have := hy3_cnt w; have := hPermPool43.count_eq (a := w); simp only [List.count_append] at *; omega))
    hI131_len avI (by rw [hp43_len_eq]; exact havI_rel) hLayI
    (W4_Toom4_Sem7a.y0rOf mVal) (W4_Toom4_Sem7a.y1Of mVal) (W4_Toom4_Sem7a.y2Of mVal) (W4_Toom4_Sem7a.y3Of mVal)
    hy0r_lt hy1_lt hy2_lt hy3_lt s6 mIR hs6_y3_0 hs6_Iv hs6_KbI hs6_p43_0
  rw [hIR] at hIRS; dsimp only at hIRS
  generalize hs7_def : run pInterpR mIR s6 = s7 at *
  obtain ⟨hLb_len, hPerm44, hs7_ph, hs7_Lv, hs7_p44_0, hs7_fr⟩ := hIRS
  have hPermPool44 : List.Perm (W4_Toom4_Sem7a.leafRegsWires leafRegsBack ++ p44) pool :=
    W4_Toom4_Sem7a.perm_of_count_eq (fun w => by
      have := hPerm44.count_eq (a := w); have := hPermPool43.count_eq (a := w); simp only [List.count_append] at *; omega)
  have hp44_ge : 85 ≤ p44.length := by
    have hlen := hPermPool44.length_eq
    have hLw_len : (W4_Toom4_Sem7a.leafRegsWires leafRegsBack).length = 920 := by
      obtain ⟨a0, a1, a2, a3, a4, a5, a6⟩ := hLb_len
      simp only [W4_Toom4_Sem7a.leafRegsWires, List.length_append, a0, a1, a2, a3, a4, a5, a6]
    rw [List.length_append, hLw_len, hpoolLen] at hlen; omega
  have hs7_M : regValue M s7.basis = mVal :=
    (regValue_congr M _ _ (fun w hw =>
      (hs7_fr w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hPermPool43.count_eq (a := u); simp only [List.count_append] at *; omega) hw)).trans
      (hs6_fr w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hPermPool42.count_eq (a := u); simp only [iRegs130, W4_Toom4_Sem7a.interpRegsWires, List.count_append] at *; omega) hw)))).trans hs5_M
  -- Connect `run midOpt mMid s1 = s7` via `hMidSameRun`
  have hs6_orig : run pPreIR m_preR s1 = s6 := by
    rw [hPreIR_assoc, hrCR, hrF, hrIF, hs5_def, hs6_def]
  have hs7_orig : run (toom4MidR34OriginalOf out M G pool) mMid s1 = s7 := by
    rw [hMid_eq, ← hPreIR_assoc, run_append]
    exact (congrArg (run pInterpR mIR) hs6_orig).trans hs7_def
  have hs7_y3_0 : (s7.basis y3_0).toNat = W4_Toom4_Sem7a.y3Of mVal % 2 := by
    rw [hs7_fr y3_0 (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hy3_cnt u; have := hPermPool43.count_eq (a := u); simp only [List.count_append] at *; omega) (by simp : y3_0 ∈ [y3_0])), hs6_y3_0]
  have hMidRunEq : run midOpt mMid s1 = s7 := by
    rw [← hs7_orig]
    exact hMidSameRun mMid s1 (W4_Toom4_Sem7a.y0rOf mVal) (W4_Toom4_Sem7a.y1Of mVal) (W4_Toom4_Sem7a.y2Of mVal)
      (W4_Toom4_Sem7a.y3Of mVal)
      (by rw [hMk]; exact hL_len) (by rw [hMk]; exact hs1_Lv) (by rw [hMk]; exact hs1_p37_0) hs1_y3_0
      (by rw [hPre_eq]; dsimp only; rw [hs6_orig]; exact hs6_p43_0)
      (by rw [hBack_eq]; exact hLb_len)
      (by rw [hBack_eq, hs7_orig]; exact hs7_Lv)
      (by rw [hBack_eq, hs7_orig]; exact hs7_p44_0)
      (by rw [hs7_orig]; exact hs7_y3_0)
  rw [hMidRunEq]
  -- Stage 9: `toom4LeavesClearR34`
  have hLCOpt := toom4LeavesClearR34_spec M leafRegsBack p44
    (nodup_of_count_le_local hnd (fun w => by have := hPermPool44.count_eq (a := w); simp only [List.count_append] at *; omega))
    hM hLb_len hp44_ge s7 mCl (by rw [hs7_M]; exact hs7_Lv) hs7_p44_0
  generalize run (toom4LeavesClearR34 M leafRegsBack p44) mCl s7 = s8 at *
  obtain ⟨hs8_ph, hs8_lp0, hs8_fr⟩ := hLCOpt
  have hs8_pool0 : AllZero pool s8.basis := fun w hw => hs8_lp0 w (hPermPool44.symm.subset hw)
  have hs8_fr5 : ∀ q, q ∉ pool → s8.basis q = s5.basis q := fun q hq => by
    rw [hs8_fr q (fun hm => hq (hPermPool44.subset hm)),
        hs7_fr q (fun hm => hq (count_mem_of_le (fun u => by
          have := hPermPool43.count_eq (a := u); simp only [List.count_append] at *; omega) hm)),
        hs6_fr q (fun hm => hq (count_mem_of_le (fun u => by
          have := hPermPool42.count_eq (a := u); simp only [iRegs130, W4_Toom4_Sem7a.interpRegsWires, List.count_append] at *; omega) hm))]
  have hout_s8 : regValue out s8.basis = regValue out s5.basis :=
    regValue_congr out _ _ (fun q hq => hs8_fr5 q (hout_disj q hq))
  refine ⟨by rw [hs8_ph, hs7_ph, hs6_ph, hs5_ph, hs3_ph, hs2_ph, hs1_ph], ?_, ?_⟩
  · rw [hout_s8, hs5_out, regValue_congr out _ _ hout_s3, hG_s3, hsq_eq, hG, hOut, hMval]
  · intro q hq
    by_cases hqp : q ∈ pool
    · rw [hs8_pool0 q hqp, hPool0 q hqp]
    · have hs5_s3 : s5.basis q = s3.basis q := by
        by_cases hq39 : q ∈ p39
        · rw [hp42_0 q (hPerm42.symm.subset hq39), hs3_p39_0 q hq39]
        · exact hfr53 q (by simp [hq, hq39])
      rw [hs8_fr5 q hqp, hs5_s3, hs3_fr0 q hqp]

attribute [local irreducible] toom4Out toom4M cleanPool1005 toom4LeavesMake
  toom4InterpFwdR34 toom4CascadeFwdR34 toom4FoldFwd qprogTqCtrl toom4FoldRev
  toom4CascadeRevR34 toom4InterpRevR34 toom4LeavesMakeR34 toom4LeavesClearR34
  toom4BackTupleR34Of toom4MidPreIRR34Of in
/-- Exact Hoare specification `CoreToom4Spec coreO24_R34_raw`. -/
theorem coreO24_R34_raw_spec : W4_Toom4_Outer.CoreToom4Spec coreO24_R34_raw :=
  coreO24_R34_spec_gen toom4Out toom4M toom4G cleanPool1005 toom4MidR34Original
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl)
    toom4AllWires_nodup toom4Out_length toom4M_length cleanPool1005_length

/-! ### Static Certificate for `coreO24_R34_raw` -/

def buildToom4MidCntR34 (av1 propBanks : Nat) (keepBlocks : Bool) : Bool × W4_Toom4_Square.Counts × Nat :=
  let (okIF, cIF, shIF, av2) := toom4InterpFwdR34Cnt av1
  let (okCF, cCF, shCF, av3) := toom4CascadeFwdR34Cnt av2
  let (okFF, cFF, shFF, av4) := toom4FoldFwdCnt propBanks keepBlocks av3
  let (okQp, cQp, _) := qprogTqCtrlCnt av4
  let (okFR, cFR, av6) := toom4FoldRevCnt shFF av4
  let (okCR, cCR, av7) := toom4CascadeRevR34Cnt shCF av6
  let (okIR, cIR, av8) := toom4InterpRevR34Cnt shIF av7
  let ok := okIF && okCF && okFF && okQp && okFR && okCR && okIR
  let cnt := (((((cIF.add cCF).add cFF).add cQp).add cFR).add cCR).add cIR
  (ok, cnt, av8)

theorem buildToom4MidR34_stat {U : List Wire} (out M : List Wire) (G : Wire) (pool : Pool)
    (av1 : Nat) (hctx : CtxOK U (out ++ M ++ [G] ++ pool))
    (hOut : out.length = 256) (hM : M.length = 255)
    (hL_len : W4_Toom4_Square.LeafRegsLen (toom4LeavesMake M pool).2.2.1)
    (hp37_l : (toom4LeavesMake M pool).2.2.2.length = av1)
    (hPerm1_cnt : ∀ w, (W4_Toom4_Square.leafRegsWires (toom4LeavesMake M pool).2.2.1).count w +
      (toom4LeavesMake M pool).2.2.2.count w = pool.count w)
    (hok : (buildToom4MidCntR34 av1 4 true).1 = true) :
    ProgStat U (toom4MidR34OriginalOf out M G pool) (buildToom4MidCntR34 av1 4 true).2.1 ∧
    W4_Toom4_Square.LeafRegsLen (toom4BackTupleR34Of out M G pool).1 ∧
    (toom4BackTupleR34Of out M G pool).2.length = (buildToom4MidCntR34 av1 4 true).2.2 ∧
    ∀ w, (W4_Toom4_Square.leafRegsWires (toom4BackTupleR34Of out M G pool).1).count w +
      (toom4BackTupleR34Of out M G pool).2.count w = pool.count w := by
  unfold buildToom4MidCntR34 at hok ⊢
  obtain ⟨_r, hsIF⟩ : ∃ z, toom4InterpFwdR34Cnt av1 = z := ⟨_, rfl⟩; rw [hsIF] at hok ⊢; rcases _r with ⟨okIF, cIF, shIF, av2⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hsCF⟩ : ∃ z, toom4CascadeFwdR34Cnt av2 = z := ⟨_, rfl⟩; rw [hsCF] at hok ⊢; rcases _r with ⟨okCF, cCF, shCF, av3⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hsFF⟩ : ∃ z, toom4FoldFwdCnt 4 true av3 = z := ⟨_, rfl⟩; rw [hsFF] at hok ⊢; rcases _r with ⟨okFF, cFF, shFF, av4⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hsQp⟩ : ∃ z, qprogTqCtrlCnt av4 = z := ⟨_, rfl⟩; rw [hsQp] at hok ⊢; rcases _r with ⟨okQp, cQp, av5⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hsFR⟩ : ∃ z, toom4FoldRevCnt shFF av4 = z := ⟨_, rfl⟩; rw [hsFR] at hok ⊢; rcases _r with ⟨okFR, cFR, av6⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hsCR⟩ : ∃ z, toom4CascadeRevR34Cnt shCF av6 = z := ⟨_, rfl⟩; rw [hsCR] at hok ⊢; rcases _r with ⟨okCR, cCR, av7⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hsIR⟩ : ∃ z, toom4InterpRevR34Cnt shIF av7 = z := ⟨_, rfl⟩; rw [hsIR] at hok ⊢; rcases _r with ⟨okIR, cIR, av8⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨okIF, okCF⟩, okFF⟩, okQp⟩, okFR⟩, okCR⟩, okIR⟩ := hok
  unfold toom4MidR34OriginalOf toom4BackTupleR34Of; dsimp (config := { etaStruct := .none }) only
  set y3_0 := (M.drop 191).headD 0
  have hy3_le : ∀ w, [y3_0].count w ≤ M.count w := fun w =>
    W4_Toom4_Square.count_drop_headD_le (l := M) (k := 191) (by omega) w
  rcases he : toom4LeavesMake M pool with ⟨_, _, leafRegs, p37⟩
  rw [he] at hL_len hp37_l hPerm1_cnt; dsimp (config := { etaStruct := .none }) only at hL_len hp37_l hPerm1_cnt ⊢; clear he
  -- InterpFwdR34
  have hIF := toom4InterpFwdR34_stat y3_0 leafRegs p37
    (hctx.of_count_le fun w => by have := hy3_le w; have := hPerm1_cnt w; simp only [List.count_append]; omega)
    hL_len (by rw [hp37_l, hsIF]; exact okIF)
  rcases he : toom4InterpFwdR34 y3_0 leafRegs p37 with ⟨pIF, iRegs, iKept, p38⟩
  rw [he, hp37_l, hsIF] at hIF; dsimp (config := { etaStruct := .none }) only at hIF ⊢; clear he
  -- CascadeFwdR34
  have hCF := toom4CascadeFwdR34_stat y3_0 iRegs p38
    (hctx.of_count_le fun w => by have := hy3_le w; have := hPerm1_cnt w; have := hIF.2.2.2.2 w; simp only [List.count_append]; omega)
    hIF.2.1 (by rw [hIF.2.2.2.1, hsCF]; exact okCF)
  rcases he : toom4CascadeFwdR34 y3_0 iRegs p38 with ⟨pCF, c4_130, cSt, p39⟩
  rw [he, hIF.2.2.2.1, hsCF] at hCF; dsimp (config := { etaStruct := .none }) only at hCF ⊢; clear he
  set iRegs130 : InterpRegs := { iRegs with c4 := c4_130 }
  -- FoldFwd
  have hCF_I130 : W4_Toom4_Square.InterpRegsLen iRegs130 :=
    ⟨hIF.2.1.1, hIF.2.1.2.1, hIF.2.1.2.2.1, hIF.2.1.2.2.2.1, hCF.2.1, hIF.2.1.2.2.2.2.2.1, hIF.2.1.2.2.2.2.2.2⟩
  have hC130_cnt : ∀ w, (W4_Toom4_Square.interpRegsWires iRegs130).count w + (cascadeStateWires cSt).count w + p39.count w =
      (W4_Toom4_Square.interpRegsWires iRegs).count w + p38.count w := fun w => by
    have := hCF.2.2.2.2.2 w; simp only [iRegs130, W4_Toom4_Square.interpRegsWires, cascadeStateWires, List.count_append] at *; omega
  have hFF := toom4FoldFwd_stat iRegs130 cSt 4 true p39
    (hctx.of_count_le fun w => by
      have := hPerm1_cnt w; have := hIF.2.2.2.2 w; have := hC130_cnt w; simp only [List.count_append]; omega)
    hCF_I130 hCF.2.2.2.2.1 (by rw [hCF.2.2.2.1, hsFF]; exact okFF)
  rcases he : toom4FoldFwd iRegs130 cSt 4 true p39 with ⟨pFF, fSt, p40⟩
  rw [he, hCF.2.2.2.1, hsFF] at hFF; dsimp (config := { etaStruct := .none }) only at hFF ⊢; clear he
  -- qprogTqCtrl
  have hWlo_l : fSt.W_lo.length = 256 := by rw [hFF.2.2.2.1.2.2.1]; simp [hFF.2.2.2.1.1]
  have hQp := qprogTqCtrl_stat G fSt.W_lo out p40
    (hctx.of_count_le fun w => by
      have := hPerm1_cnt w; have := hIF.2.2.2.2 w; have := hC130_cnt w; have := hFF.2.2.2.2 w
      have hW_le : fSt.W_lo.count w ≤ (W4_Toom4_Square.interpRegsWires iRegs130).count w + (cascadeStateWires cSt).count w + (foldStateWires fSt).count w := by
        rw [hFF.2.2.2.1.2.2.1]
        have := hFF.2.2.2.1.2.2.2.2.1 w
        simp only [List.count_append, List.count_cons, List.count_nil, foldStateWires, W4_Toom4_Square.interpRegsWires, cascadeStateWires] at *; omega
      simp only [List.count_append, List.count_cons, List.count_nil]; omega)
    hWlo_l hOut (by rw [hFF.2.2.1, hsQp]; exact okQp)
  rcases he : qprogTqCtrl G fSt.W_lo out p40 with ⟨pQp, p41⟩
  rw [he, hFF.2.2.1, hsQp] at hQp; dsimp (config := { etaStruct := .none }) only at hQp ⊢; clear he
  -- FoldRev
  have hFR := toom4FoldRev_stat iRegs130 cSt fSt p41
    (hctx.of_count_le fun w => by
      have := hPerm1_cnt w; have := hIF.2.2.2.2 w; have := hC130_cnt w; have := hFF.2.2.2.2 w; have := hQp.2.2 w
      simp only [List.count_append]; omega)
    hFF.2.2.2.1 (by rw [hFF.2.1, hQp.2.1, hsFR]; exact okFR)
  rcases he : toom4FoldRev fSt p41 with ⟨pFR, p42⟩
  rw [he, hFF.2.1, hQp.2.1, hsFR] at hFR; dsimp (config := { etaStruct := .none }) only at hFR ⊢; clear he
  -- CascadeRevR34
  have hCR := toom4CascadeRevR34_stat y3_0 iRegs130 c4_130 cSt p42
    (hctx.of_count_le fun w => by
      have := hy3_le w; have := hPerm1_cnt w; have := hIF.2.2.2.2 w; have := hC130_cnt w
      have := hFF.2.2.2.2 w; have := hQp.2.2 w; have := hFR.2.2 w; simp only [iRegs130, W4_Toom4_Square.interpRegsWires, List.count_append] at *; omega)
    hCF_I130 hCF.2.2.2.2.1 (by rw [hCF.2.2.1, hFR.2.1, hsCR]; exact okCR)
  rcases he : toom4CascadeRevR34 y3_0 iRegs130 c4_130 cSt p42 with ⟨pCR, c4_131, p43⟩
  rw [he, hCF.2.2.1, hFR.2.1, hsCR] at hCR; dsimp (config := { etaStruct := .none }) only at hCR ⊢; clear he
  set iRegs131 : InterpRegs := { iRegs with c4 := c4_131 }
  have hI131_len : InterpRegsLenR34 iRegs131 :=
    ⟨hIF.2.1.1, hIF.2.1.2.1, hIF.2.1.2.2.1, hIF.2.1.2.2.2.1, hCR.2.1, hIF.2.1.2.2.2.2.2.1, hIF.2.1.2.2.2.2.2.2⟩
  have hC131_cnt : ∀ w, (W4_Toom4_Square.interpRegsWires iRegs131).count w + (interpKeptWiresR34 iKept).count w + p43.count w = pool.count w := fun w => by
    have := hPerm1_cnt w; have := hIF.2.2.2.2 w; have := hC130_cnt w; have := hFF.2.2.2.2 w
    have := hQp.2.2 w; have := hFR.2.2 w; have := hCR.2.2.2 w
    simp only [iRegs131, iRegs130, W4_Toom4_Square.interpRegsWires, List.count_append] at *; omega
  -- InterpRevR34
  have hIR := toom4InterpRevR34_stat y3_0 iRegs131 iKept p43
    (hctx.of_count_le fun w => by have := hy3_le w; have := hC131_cnt w; simp only [List.count_append]; omega)
    hI131_len (by rw [hIF.2.2.1, hCR.2.2.1, hsIR]; exact okIR)
  rcases he : toom4InterpRevR34 y3_0 iRegs131 iKept p43 with ⟨pIR, leafRegsBack, p44⟩
  rw [he, hIF.2.2.1, hCR.2.2.1, hsIR] at hIR; dsimp (config := { etaStruct := .none }) only at hIR ⊢; clear he
  refine ⟨(((((hIF.1.append hCF.1).append hFF.1).append hQp.1).append hFR.1).append hCR.1).append hIR.1,
    hIR.2.1, hIR.2.2.1, fun w => by
      have := hIR.2.2.2 w; have := hC131_cnt w; simp only [List.count_append] at *; omega⟩

attribute [local irreducible] toom4Out toom4M cleanPool1005 toom4LeavesMake
  toom4InterpFwdR34 toom4CascadeFwdR34 toom4FoldFwd qprogTqCtrl toom4FoldRev
  toom4CascadeRevR34 toom4InterpRevR34 toom4LeavesMakeR34 toom4LeavesClearR34
  toom4BackTupleR34Of toom4MidR34OriginalOf toom4U in
theorem coreO24_R34_raw_static :
    (∀ w ∈ wires coreO24_R34_raw, w ∈ toom4U) ∧
    GatePhysical coreO24_R34_raw ∧
    toffoliCount coreO24_R34_raw =
      (toom4LeavesMakeR34Cnt 85).tc + (buildToom4MidCntR34 85 4 true).2.1.tc + (toom4LeavesClearR34Cnt 85).tc ∧
    measurementCount coreO24_R34_raw =
      (toom4LeavesMakeR34Cnt 85).mc + (buildToom4MidCntR34 85 4 true).2.1.mc + (toom4LeavesClearR34Cnt 85).mc ∧
    Challenge.gateSlots coreO24_R34_raw ≤
      (toom4LeavesMakeR34Cnt 85).sl + (buildToom4MidCntR34 85 4 true).2.1.sl + (toom4LeavesClearR34Cnt 85).sl := by
  have hMkZ := W4_Toom4_Sem7a.toom4LeavesMake_spec toom4M cleanPool1005
    (nodup_of_count_le_local toom4AllWires_nodup (fun w => by simp only [toom4AllWires, List.count_append]; omega))
    toom4M_length (by rw [cleanPool1005_length]; decide) ⟨false, fun _ => false⟩ [] (fun _ _ => rfl)
  obtain ⟨hL_len, hp37_l, hPerm1, _, _, _, _⟩ := hMkZ
  have hPerm1_cnt : ∀ w, (W4_Toom4_Square.leafRegsWires OptSquare.toom4LeafRegs).count w + OptSquare.toom4P37.count w =
      cleanPool1005.count w := fun w => by
    have := hPerm1.count_eq (a := w); simp only [OptSquare.toom4LeafRegs, OptSquare.toom4P37, W4_Toom4_Sem7a.leafRegsWires, W4_Toom4_Square.leafRegsWires, List.count_append] at *; omega
  have hctx_mk : CtxOK toom4U (toom4M ++ W4_Toom4_Square.leafRegsWires OptSquare.toom4LeafRegs ++ OptSquare.toom4P37) :=
    toom4U_ctxOK.of_count_le (fun w => by have := hPerm1_cnt w; simp only [List.count_append]; omega)
  have hp37_85 : OptSquare.toom4P37.length = 85 := by
    change (toom4LeavesMake toom4M cleanPool1005).2.2.2.length = 85
    rw [hp37_l, cleanPool1005_length]
  have hMkStat := toom4LeavesMakeR34_stat toom4M OptSquare.toom4LeafRegs OptSquare.toom4P37 hctx_mk toom4M_length hL_len (by omega)
  rw [hp37_85] at hMkStat
  have hMidOk : (buildToom4MidCntR34 85 4 true).1 = true := by decide
  have hMidStat := buildToom4MidR34_stat toom4Out toom4M toom4G cleanPool1005 85
    toom4U_ctxOK toom4Out_length toom4M_length hL_len hp37_85 hPerm1_cnt hMidOk
  have hP44_85 : (buildToom4MidCntR34 85 4 true).2.2 = 85 := by decide
  have hCl_p44 : toom4BackTupleR34.2.length = 85 := hMidStat.2.2.1.trans hP44_85
  have hctx_cl : CtxOK toom4U (toom4M ++ W4_Toom4_Square.leafRegsWires toom4BackTupleR34.1 ++ toom4BackTupleR34.2) :=
    toom4U_ctxOK.of_count_le (fun w => by have := hMidStat.2.2.2 w; simp only [toom4BackTupleR34, List.count_append]; omega)
  have hClStat := toom4LeavesClearR34_stat toom4M toom4BackTupleR34.1 toom4BackTupleR34.2 hctx_cl toom4M_length hMidStat.2.1 (by omega)
  rw [hCl_p44] at hClStat
  have hValidToGP : ∀ {p : Program}, (∀ i ∈ p, Challenge.instructionValid i) → GatePhysical p := by
    intro p hp i hi
    have h := hp i hi
    cases i with
    | X _ | measureX _ _ _ => exact trivial
    | CX _ _ => exact h
    | CCX _ _ _ => exact ⟨h.2.1, h.2.2⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    simp only [coreO24_R34_raw, leavesMakeR34, toom4MidR34Original, leavesClearR34, wires_append, Finset.mem_union] at hw
    rcases hw with (h1 | h2) | h3
    · exact hMkStat.sub w h1
    · exact hMidStat.1.sub w h2
    · exact hClStat.sub w h3
  · rw [coreO24_R34_raw, gatePhysical_append, gatePhysical_append]
    exact ⟨⟨hValidToGP hMkStat.phys, hValidToGP hMidStat.1.phys⟩, hValidToGP hClStat.phys⟩
  · simp only [coreO24_R34_raw, leavesMakeR34, toom4MidR34Original, leavesClearR34, toffoliCount_append, hMkStat.tc, hMidStat.1.tc, hClStat.tc]
  · simp only [coreO24_R34_raw, leavesMakeR34, toom4MidR34Original, leavesClearR34, measurementCount_append, hMkStat.mc, hMidStat.1.mc, hClStat.mc]
  · simp only [coreO24_R34_raw, leavesMakeR34, toom4MidR34Original, leavesClearR34, Challenge.gateSlots_append, hMkStat.sl, hMidStat.1.sl, hClStat.sl]
    exact Nat.le_refl _

end CoreR34

end ECDSAAdd.Entrant.OptSquareR34

end Consolidated_OptSquareR34
