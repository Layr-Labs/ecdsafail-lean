import ECDSAAdd.Framework.RunAppendAgreement
import ECDSAAdd.Submission.Entrant.BOptimizations
import ECDSAAdd.Submission.Entrant.StairSideA
import ECDSAAdd.Submission.Entrant.QTop
import ECDSAAdd.Submission.Entrant.Stair44Stock
import Mathlib.Tactic
import ECDSAAdd.Framework.WireRenamePool
import ECDSAAdd.Submission.Entrant.CRT
import ECDSAAdd.Framework.RecordedPaths
import ECDSAAdd.Framework.MeasuredLocality
import ECDSAAdd.Submission.Entrant.MainP1
import ECDSAAdd.Challenge.Contract
import ECDSAAdd.Framework.Semantics
import ECDSAAdd.Framework.WireRename
import ECDSAAdd.Framework.WireRenameComposition
set_option linter.constructorNameAsVariable false

-- ==== begin: declarations continued from module CRT ====
section
set_option linter.unnecessarySeqFocus false
section
section
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

namespace ECDSAAdd.Entrant.StairPacket.LateResidue265
open ECDSAAdd CRTBarrel20 CRTBarrel20.Matrix20 CRTResidueEarlyLogic

namespace Inner

def factors : List (Nat × Nat) := [(11,1), (13,1), (19,1), (21,1), (25,1), (31,1), (67,1), (73,1), (87,1), (91,1), (257,1), (2047,1)]

def carryMasks : List Nat := [1868500282260514921, 3743685595221840091, 7469217136777617919]

def carryParityRows : List Nat := [18446744073709551617, 36893488147419103235, 73786976294838206471]

def outerRows : Rows := #[
  90635970881848505577, 96445969015300332858, 45317985440924252788, 87149972001777409209, 26725991413878405490,
  117361962295726911068, 20658641942467900817, 57922562463937142450, 115845124927874284900, 84116297266072156872,
  93697747675985024081, 39821542762293635234, 23424436918996256020, 46848873837992512040, 130522804040693750513,
  113471655491711088098, 79369358393745763268, 139048378315185081720, 57125401002455385649, 95209001670758976082,
  23802250417689744020, 28562700501227692824, 18255828490050148417, 19017238714023618754, 38034477428047237508,
  76068954856094475016, 4563957122512537104, 9127914245025074208, 10396599399664091713, 20793198799328183426,
  41586397598656366852, 75086551219796217928, 2599149849916022928, 5198299699832045856, 15214574171015399745,
  26908739129648700354, 41071440811124489924, 82142881622248979848, 3803643542753849936, 7607287085507699872,
  16222922084795629377, 20997381196741558722, 41994762393483117444, 81620387937024227400, 4055730521198907344,
  8111461042397814688, 147573952589676412927, 49191317529892137642, 88544371553805847756, 9838263505978427528,
  17361641481138401520, 11574427654092267680, 13889313184910721216, 9259542123273814144, 110734534038956018689,
  36983604141916951554, 37055696937515230212, 37199882528711787528, 37488253711104902160, 38064996075891131424,
  39218480805463589952, 41525450264608507008, 46139389182898341120, 55367267019478009344, 18446744073709551616,
  36893488147419103232, 73786976294838206464
]

def pivotPlan : List (Nat × Nat) := [(0,18085884218065992), (1,36242137180309648), (2,72413905616441632), (57,54970275811225331), (58,253844633462230342), (5,706264278169760839), (6,1681072227495088645), (7,2341792354468728321), (8,8623087975319733446), (63,6257006380668549443), (10,931543986891328476), (40,9494289658227650566), (26,10444738983896633279), (60,744048809443498086), (14,2847548210625423221), (61,5050228554177794458), (16,16747508325373722361), (19,10480102129877202844), (18,17279772588665503319), (36,4451137674152290738), (20,3611683627280362882), (21,9803369195219325469), (31,6542945067312177166), (23,16838514633875004441), (24,11580987895452256509), (27,8509741593078144947), (28,9258119983545902657), (38,14838129534821230317), (28,17725187575770501029), (43,12511810358810535517), (39,9234522358455688659), (55,464017095828611085), (37,2634392812761383789), (48,17047505079075064356), (34,13680764794027517773), (42,5413636216912790932), (36,1938599534154670662), (46,15907752687791099142), (50,14105299013159571207), (58,17997006679821563395), (40,10534546976065896107), (43,4316775614706241872), (42,18109809990361157820), (43,4491478716119442763), (46,1997634026182445147), (53,9945740038723126650), (46,1456796284607103885), (47,1918621964801233857), (60,3280531010271180248), (50,4224688588665304593), (50,15596014157251411959), (63,8759620763934138189), (52,7937323865500983805), (53,5895974045630353477), (54,1881509936383905962), (55,15133409362428476050), (59,11681846431131547736), (57,8384123817729105604), (58,4040499936862132072), (60,357175266416752909), (60,7092790406136454100), (61,5102361357026229221), (62,3592625768145077460), (63,149118760418507339), (64,3613319904355308003), (65,7226639808710616006), (66,14453279617421232012)]

private def reversePivot (row : Nat × Nat) (i : Nat) : List (Wire × Wire) :=
  (if row.1 = i then [] else [(i,row.1),(row.1,i),(i,row.1)]) ++
    (CRTBarrel20.selected 67 row.2).map (fun q => (i,q))

def outerOps : List (Wire × Wire) :=
  (pivotPlan.zipIdx.flatMap (fun (row,i) => reversePivot row i)).reverse

private def packedRowsWord : Nat := 0x400000000000000000000000000000000000200000000000000000000000000000000000100000000000000000000000000000000000300600c01803006000000000000000000000280500a0140280500000000000000000000024048090120240480000000000000000000022044088110220440000000000000000000021042084108210420000000000000000000020841082104208410000000000000000000020440881102204408000000000000000000020240480901202404000000000000000000020140280500a014020000000000000000000600c0180300600c0100000000000000000000808080808080808000000000000000000000c0c0c0c0c0c0c0c000000000000000000000a0a0a0a0a0a0a0a000000000000000000000f0f0f0f0f0f0f0f000000000000000000000888888888888888800000000000000000004cccccccccccccccc00000000000000000002aaaaaaaaaaaaaaaa00000000000000000007ffffffffffffffff000000000000000000007091b2d7798a9fa0000000000000000000003848d96bbcc54fd0000000000000000000046cb5de62a7e838480000000000000000000246cb5de62a7e8384000000000000000000012365aef3153f41c200000000000000000000e12365aef3153f41000000000000000000006992834c941a64a00000000000000000000034c941a64a0d32500000000000000000000473f6239fb11cfd880000000000000000000239fb11cfd88e7ec400000000000000000001756f0bab785d5bc200000000000000000000d32506992834c941000000000000000000004824120904824120000000000000000000002412090482412090000000000000000000041209048241209048000000000000000000024120904824120904000000000000000000012090482412090482000000000000000000009048241209048241000000000000000000007eacdda4e2f28c20000000000000000000003f566ed271794610000000000000000000041fab376938bca308000000000000000000020fd59bb49c5e51840000000000000000000107eacdda4e2f28c200000000000000000000fd59bb49c5e51841000000000000000000018c6318c6318c6318000000000000000000014a5294a5294a529400000000000000000005294a5294a5294a520000000000000000000318c6318c6318c6310000000000000000000789af135e26bc4d78000000000000000000044d789af135e26bc40000000000000000000626bc4d789af135e200000000000000000007135e26bc4d789af1000000000000000000028a28a28a28a28a280000000000000000000145145145145145140000000000000000000228a28a28a28a28a2000000000000000000051451451451451451000000000000000000048f591eb23d647ac80000000000000000000647ac8f591eb23d640000000000000000000323d647ac8f591eb2000000000000000000011eb23d647ac8f591000000000000000000065cb972e5cb972e5c0000000000000000000172e5cb972e5cb97200000000000000000004b972e5cb972e5cb90000000000000000000274e9d3a74e9d3a74000000000000000000053a74e9d3a74e9d3a00000000000000000004e9d3a74e9d3a74e9

set_option maxRecDepth 5000 in
private theorem pivot_bounds : ∀ v ∈ pivotPlan.zipIdx,
    v.1.1 < 67 ∧ v.2 < 67 ∧ v.1.2.testBit v.2 = false := by
  decide +kernel

namespace PackedBasis
open CRTBarrel20.Packed20

def steps (n : Nat) (v : (Nat × Nat) × Nat) : List ((Nat × Nat) × Nat) :=
  let ((j,mask),i) := v
  [((n,mask),i)] ++ (if i = j then [] else [((i,0),j),((j,0),i),((i,0),j)])

private def emit (n : Nat) (v : (Nat × Nat) × Nat) : List (Wire × Wire) :=
  (CRTBarrel20.elimStep n v.2 v.1).reverse

private def rowSteps : List ((Nat × Nat) × Nat) := pivotPlan.zipIdx.reverse.flatMap (steps 67)

private theorem emit_pivot (j mask i : Nat) (hj : j < 67) (hi : i < 67) :
    (steps 67 ((j,mask),i)).flatMap (emit 67) = (reversePivot (j,mask) i).reverse := by
  by_cases h : i = j
  · subst j; simp [steps,emit,reversePivot,CRTBarrel20.elimStep,CRTBarrel20.selected]
  · simp [steps,emit,reversePivot,CRTBarrel20.elimStep,CRTBarrel20.selected,h,Ne.symm h,hj,hi,List.append_assoc]

private theorem emit_rows : rowSteps.flatMap (emit 67) = outerOps := by
  have fold (xs : List ((Nat × Nat) × Nat)) (bounds : ∀ v ∈ xs, v.1.1 < 67 ∧ v.2 < 67) :
      (xs.flatMap (steps 67)).flatMap (emit 67) = xs.flatMap (fun (row,i) => (reversePivot row i).reverse) := by
    induction xs with
    | nil => rfl
    | cons v tail ih =>
      obtain ⟨⟨j,mask⟩,i⟩ := v
      obtain ⟨hj,hi⟩ := bounds ((j,mask),i) (List.mem_cons_self ..)
      rw [List.flatMap_cons,List.flatMap_append,List.flatMap_cons,emit_pivot j mask i hj hi]
      rw [ih (fun v hv => bounds v (List.mem_cons_of_mem _ hv))]
  unfold rowSteps outerOps
  rw [fold _ (fun v hv => ⟨(pivot_bounds v (List.mem_reverse.mp hv)).1,(pivot_bounds v (List.mem_reverse.mp hv)).2.1⟩)]
  exact (List.reverse_flatMap ..).symm

private theorem coordinates_steps (n : Nat) (xs : List ((Nat × Nat) × Nat))
    (good : ∀ v ∈ xs, v.2 < n ∧ v.1.2.testBit v.2 = false)
    (target : CRTBarrel20.Matrix20.Rows) (size : target.size = n) (narrow : n ≤ width) (word : Nat)
    (receipt : xs.foldl (quickStep n) (identityWord width n) = word)
    (rows : ∀ j : Fin n, digit width word j.val = CRTBarrel20.Matrix20.read target j.val) :
    CRTBarrel20.Matrix20.applyOps (xs.flatMap (emit n)) (CRTBarrel20.Matrix20.units n) = target := by
  have carry (xs : List ((Nat × Nat) × Nat)) (x : Nat) (r : CRTBarrel20.Matrix20.Rows)
      (size : r.size = n) (agree : Matches x r)
      (good : ∀ v ∈ xs, v.2 < n ∧ v.1.2.testBit v.2 = false) :
      Matches (xs.foldl (quickStep n) x) (CRTBarrel20.Matrix20.applyOps (xs.flatMap (emit n)) r) := by
    induction xs generalizing x r with
    | nil => exact agree
    | cons v xs ih =>
      obtain ⟨⟨donor,mask⟩,i⟩ := v
      have use := good ((donor,mask),i) (by simp)
      rw [List.foldl_cons,List.flatMap_cons]
      unfold CRTBarrel20.Matrix20.applyOps
      rw [List.foldl_append]
      change Matches (xs.foldl _ _) (CRTBarrel20.Matrix20.applyOps _
        (CRTBarrel20.Matrix20.applyOps (CRTBarrel20.elimStep n i (donor,mask)).reverse r))
      rw [CRTBarrel20.Packed20.backward_row n i donor mask r size use.2]
      apply ih _ _ ((pivotBack_size ..).trans size) _ (fun v hv => good v (List.mem_cons_of_mem _ hv))
      rw [CRTBarrel20.Packed20.quickStep_eq]
      exact matches_step n x r ((donor,mask),i) size use.1 agree
  have base : Matches (identityWord width n) (CRTBarrel20.Matrix20.units n) := by
    intro q hq
    have sq : q < n := by simpa [CRTBarrel20.Matrix20.units] using hq
    simpa [CRTBarrel20.Matrix20.units,CRTBarrel20.Matrix20.read,sq,identityWord] using
      (digit_units width n 0 q (by simpa using narrow) sq).symm
  have matched := carry xs (identityWord width n) (CRTBarrel20.Matrix20.units n)
    (by simp [CRTBarrel20.Matrix20.units]) base good
  rw [receipt] at matched
  have os : (CRTBarrel20.Matrix20.applyOps (xs.flatMap (emit n)) (CRTBarrel20.Matrix20.units n)).size = n := by
    simp [CRTBarrel20.Matrix20.units]
  apply Array.ext (os.trans size.symm)
  intro q ho ht
  have eq := (matched q ho).trans (rows ⟨q,os ▸ ho⟩)
  simpa only [CRTBarrel20.Matrix20.read,Array.getElem?_eq_getElem ho,Array.getElem?_eq_getElem ht,
    Option.getD_some] using eq

set_option maxRecDepth 5000 in
private theorem step_shape : ∀ v ∈ rowSteps, v.2 < 67 ∧ v.1.2.testBit v.2 = false := by
  decide +kernel

set_option maxRecDepth 8000 in
private theorem packed_receipt : rowSteps.foldl (quickStep 67) (identityWord width 67) = packedRowsWord := by
  decide +kernel

set_option maxRecDepth 8000 in
private theorem packed_digits : ∀ q : Fin 67,
    digit width packedRowsWord q.val = CRTBarrel20.Matrix20.read outerRows q.val := by
  decide +kernel

end PackedBasis

theorem basis_certificate : CRTBarrel20.Matrix20.applyOps outerOps (CRTBarrel20.Matrix20.units 67) = outerRows := by
  have proved := PackedBasis.coordinates_steps 67 PackedBasis.rowSteps PackedBasis.step_shape outerRows
    (by rfl) (by decide) packedRowsWord PackedBasis.packed_receipt PackedBasis.packed_digits
  rw [PackedBasis.emit_rows] at proved
  exact proved

theorem basis_bounds : ∀ pair ∈ outerOps, pair.1 < 67 ∧ pair.2 < 67 ∧ pair.1 ≠ pair.2 := by
  intro pair hp
  obtain ⟨⟨⟨j,mask⟩,i⟩,listed,step⟩ := List.mem_flatMap.mp (List.mem_reverse.mp hp)
  have ⟨hj,hi,clear⟩ := pivot_bounds _ listed
  change pair ∈ (if j = i then [] else [(i,j),(j,i),(i,j)]) ++
    (CRTBarrel20.selected 67 mask).map (fun q => (i,q)) at step
  rcases List.mem_append.mp step with swap | spill
  · by_cases same : j = i
    · simp [same] at swap
    · simp only [if_neg same, List.mem_cons, List.not_mem_nil, or_false] at swap
      rcases swap with rfl | rfl | rfl
      · exact ⟨hi,hj,Ne.symm same⟩
      · exact ⟨hj,hi,same⟩
      · exact ⟨hi,hj,Ne.symm same⟩
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp spill
    change q ∈ (List.range 67).filter mask.testBit at hq
    obtain ⟨within,bit⟩ := List.mem_filter.mp hq
    refine ⟨hi,List.mem_range.mp within,?_⟩
    intro eq; change i = q at eq; subst q
    change mask.testBit i = false at clear; simp [clear] at bit


def shiftPort (q : Wire) : Wire := [64, 65, 66, 68, 69, 96][q]?.getD 0

def shiftProgram (mirror : Bool) : Program := renameProgram shiftPort (LateQuotientShift.program false mirror)

def corrections (mirror : Bool) : Program :=
  (carryOrder 3 mirror).flatMap (carryStep 67 64 20 96 carryMasks)

def middle (mirror : Bool) : Program :=
  if mirror then corrections true ++ (shiftProgram true ++ components20 67 true 0 factors)
  else components20 67 false 0 factors ++ (shiftProgram false ++ corrections false)

def logical (mirror : Bool) : Program :=
  cnotProgram outerOps ++ (middle mirror ++ (cnotProgram outerOps).reverse)

private theorem factors_used : ∀ pair ∈ factors, UsedField20 pair.1 := by
  intro pair hp
  unfold UsedField20
  simp only [factors, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem factors_extent : extent20 factors = 64 := by decide +kernel
private theorem prefix_table : CRTBarrel20.Packed20.residueTable 67 outerRows 0 factors = true := by decide +kernel
private theorem taps_ne : ∀ i : Fin 3, carryTaps 64 carryMasks i.val ≠ [] := by decide +kernel

private theorem parity_cert : ∀ i : Fin 3,
    (carryTaps 64 carryMasks i.val).foldr (fun q z => Matrix20.read outerRows q ^^^ z) 0 =
      carryParityRows.getD i.val 0 := by
  decide +kernel

private theorem quot_cert : ∀ (slot : Fin 22) (i : Fin 3),
    (3 - (slot.val - 1) ≤ i.val →
      CRTBarrel20.clipShift (67 - (slot.val - 1)) 0 (Matrix20.read outerRows (64 + i.val)) = 0) ∧
    CRTBarrel20.clipShift (67 - (slot.val - 1)) (slot.val - 1) (Matrix20.read outerRows (64 + i.val)) =
      (if slot.val - 1 ≤ i.val then
        CRTBarrel20.clipShift (67 - (slot.val - 1)) 0 (Matrix20.read outerRows (64 + (i.val - (slot.val - 1))))
      else 0) ^^^
      (if i.val < slot.val - 1 then
        CRTBarrel20.clipShift (67 - (slot.val - 1)) (slot.val - 1) (carryParityRows.getD i.val 0)
      else 0) := by
  decide +kernel

theorem logical_run (slot : Fin 22) (mirror : Bool) (x : Nat → Bool) (ph : Bool) (t : List Bool) :
    run (logical mirror) t
      (frame20 (plain20 67 (67 - (slot.val - 1)) (entryShift mirror slot.val)) x (67 - (slot.val - 1)) slot.val ph) =
    frame20 (plain20 67 (67 - (slot.val - 1)) (exitShift mirror slot.val)) x (67 - (slot.val - 1)) slot.val ph := by
  exact TwoLevel20.run_oneLevelLate20 67 64 3 (by decide) (by decide) (by decide)
    outerRows (by rfl) factors factors_extent factors_used prefix_table
    outerOps basis_certificate basis_bounds carryMasks carryParityRows
    taps_ne parity_cert quot_cert shiftProgram (TwoLevel20.shift_run20_34 false 67 64 (by decide) outerRows (by rfl) (fun s i h => (quot_cert s i).1 h)) slot mirror x ph t

private theorem basis_fits : Fits (· < 98) (cnotProgram outerOps) := by
  intro instr h
  obtain ⟨⟨a,b⟩, mem, rfl⟩ := List.mem_map.mp h
  obtain ⟨ha, hb, sep⟩ := basis_bounds (a,b) mem
  refine ⟨sep, ?_⟩
  intro q hq
  simp only [Instr.wires, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl <;> (unfold Wire at *; omega)

private theorem shift_fits (mir : Bool) : Fits (· < 98) (shiftProgram mir) := by
  apply CRTBarrel20.lateResidueFits
  cases mir <;> decide +kernel

private theorem corr_fits (mir : Bool) : Fits (· < 98) (corrections mir) := by
  apply CRTBarrel20.lateResidueFits
  cases mir <;> decide +kernel

theorem program_fits (mir : Bool) : Fits (· < 98) (logical mir) := by
  have b := basis_fits
  have rv := CRTBarrel20.fits_reverse b
  have s := shift_fits mir
  have c := corr_fits mir
  have f := CRTBarrel20.fitsComponents 67 mir 0 factors (by decide +kernel) factors_used
  cases mir
  · exact CRTBarrel20.fits_append b (CRTBarrel20.fits_append (CRTBarrel20.fits_append f (CRTBarrel20.fits_append s c)) rv)
  · exact CRTBarrel20.fits_append b (CRTBarrel20.fits_append (CRTBarrel20.fits_append c (CRTBarrel20.fits_append s f)) rv)

theorem logical_scope (mir : Bool) : wires (logical mir) ⊆ Finset.range 98 :=
  fun q hq => Finset.mem_range.mpr (CRTBarrel20.support (program_fits mir) q hq)

private theorem shift_cost (mir : Bool) : count (shiftProgram mir) = ⟨2, 0, 10⟩ := by
  cases mir <;> decide +kernel

private theorem corr_cost (mir : Bool) : count (corrections mir) = ⟨3, 0, 337⟩ := by
  cases mir <;> decide +kernel

attribute [local irreducible] count components20 outerOps in
theorem inner_cost (mir : Bool) :
    count (logical mir) =
      cadd ⟨0, 0, 2092⟩
        (cadd (partsPrice20 mir factors)
          (cadd ⟨2, 0, 10⟩ (cadd ⟨3, 0, 337⟩ ⟨0, 0, 2092⟩))) := by
  have len : outerOps.length = 2092 := by decide +kernel
  have bp : count (cnotProgram outerOps) = ⟨0, 0, 2092⟩ :=
    (CRTBarrel20.count_map_cx Prod.fst Prod.snd outerOps).trans (congrArg (fun k => (⟨0, 0, k⟩ : CRTBarrel20.Count)) len)
  have brp : count (cnotProgram outerOps).reverse = ⟨0, 0, 2092⟩ :=
    (CRTBarrel20.count_map_cx_rev Prod.fst Prod.snd outerOps).trans (congrArg (fun k => (⟨0, 0, k⟩ : CRTBarrel20.Count)) len)
  have fp := CRTBarrel20.residueFieldPrice 67 mir factors factors_used
  have sp := shift_cost mir
  have cp := corr_cost mir
  cases mir
  · unfold logical middle
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [count_append, count_append, count_append, count_append, bp, brp, fp, sp, cp]
    decide +kernel
  · unfold logical middle
    simp only [↓reduceIte]
    rw [count_append, count_append, count_append, count_append, bp, brp, fp, sp, cp]
    decide +kernel

end Inner

def factors : List (Nat × Nat) := [(11,1), (13,1), (19,1), (21,1), (25,1), (31,1), (73,1), (257,1), (2047,1)]

def carryMasks : List Nat := [36882827052314, 3425904904764, 6842955633777, 13667385026787, 27263630725583, 54483774923734, 38524453226413, 6729290173274, 13449453278908, 26859178125681, 53640782861027, 36894571880847, 3417983665942, 6861195807341, 13648030799002, 27276470004028, 54475097657905, 38541458448483, 6705314333903, 13461094812118]

def carryParityRows : List Nat := [8064029150428885922447492892327937, 5743464583788116587833993126215682, 1102335450506577918606993593991172, 2204670901013155837213987187982344, 4409341802026311674427974375964689, 8818683604052623348855948751929378, 7252773491035591440650904845418564, 4120953265001527624240817032396937, 8241906530003055248481634064793875, 6099219342936455239902275471147559, 1813844968803255222743558283854926, 3627689937606510445487116567709852, 7255379875213020890974233135419705, 4126166033356386524887473612399219, 8252332066712773049774947224798439, 6120070416355890842488901791156687, 1855547115642126427916810923873182, 3711094231284252855833621847746365, 7422188462568505711667243695492731, 4459783208067356166273494732545271]

def middle (mirror : Bool) : Program :=
  twoLevelMiddle 46 (fun b => components20 113 b 0 factors) Inner.logical
    (carryProgram 113 46 20 142 carryMasks) mirror

theorem placement_inj (a b : Wire) (ha : a < 144) (hb : b < 144)
    (eq : Shadow20.place20 265 a = Shadow20.place20 265 b) : a = b := by
  let j : Fin 10 := ⟨5, by decide⟩
  have start : Shadow20.start20 j = 265 := rfl
  have bound : Shadow20.liveW20 (Shadow20.start20 j) + 31 = 144 := by rw [start]; decide
  exact Shadow20.place20_inj j a (by simpa only [bound] using ha) b (by simpa only [bound] using hb)
    (by simpa only [start] using eq)

end ECDSAAdd.Entrant.StairPacket.LateResidue265

namespace ECDSAAdd.Entrant.StairPacket.LateResidue265.Caller
open ECDSAAdd CRTBarrel20 CRTBarrel20.Matrix20 CRTResidueEarlyLogic

def outerRows : Rows := #[
  9485140717953385904087205892748521, 2371285179488346476021801473187130, 4742570358976692952043602946374260, 7522697810790616406689852949421241, 4660801904511577556318713240402290,
  3761348905395308203344926474710620, 5919158203488569330000554212521361, 7230265848604605701913189688090290, 4075937980139556146765386717740388, 8151875960279112293530773435480776,
  5604383910799496487937678577570897, 824174104529337718814364496701602, 6593392836234701750514915973612820, 2802191955399748243968839288785448, 9784659761980301413205392234158833,
  9184725806890947569349791809877474, 7984857896712239881638590961314756, 4892329880990150706602696117079416, 2009921364594126823947288901633585, 3349868940990211373245481502722642,
  6029764093782380471841866704900756, 1004960682297063411973644450816792, 365797821736308795747745338262081, 731595643472617591495490676524162, 1463191286945235182990981353048324,
  2641873156984452413733716331892808, 5283746313968904827467432663785616, 182898910868154397873872669131040, 10384593717069655257060992658440191, 3461531239023218419020330886146730,
  4153837486827862102824397063376076, 2769224991218574735216264708917384, 4886867631562190709205173015736560, 3257911754374793806136782010491040, 3909494105249752567364138412589248,
  2606329403499835044909425608392832, 1948062524355030590479443664309249, 3246770873925050984132406107182082, 5844187573065091771438330992927748, 654427254275518088989188105978888,
  659500333766025981151894990521360, 669646492747041765477308759606304, 689938810709073334128136297776192, 730523446633136471429791374115968, 811692718481262746033101526795520,
  974031262177515295239721832154624, 8064029150428885922447492892327936, 5743464583788116587833993126215680, 1102335450506577918606993593991168, 2204670901013155837213987187982336,
  4409341802026311674427974375964672, 8818683604052623348855948751929344, 7252773491035591440650904845418496, 4120953265001527624240817032396800, 8241906530003055248481634064793600,
  6099219342936455239902275471147008, 1813844968803255222743558283853824, 3627689937606510445487116567707648, 7255379875213020890974233135415296, 4126166033356386524887473612390400,
  8252332066712773049774947224780800, 6120070416355890842488901791121408, 1855547115642126427916810923802624, 3711094231284252855833621847605248, 7422188462568505711667243695210496,
  4459783208067356166273494731980800, 8919566416134712332546989463961600, 7454539115199769408032986269483008, 4524484513329883559004979880525824, 9048969026659767118009959761051648,
  7713344336249878978958926863663104, 5042094955430102700856861068886016, 10084189910860205401713722137772032, 9783786104650755546366451617103872, 9182978492231855835671910575767552,
  7981363267394056414282828493094912, 5578132817718457571504664327749632, 771671918367259885948335997059072, 1543343836734519771896671994118144, 3086687673469039543793343988236288,
  6173375346938079087586687976472576, 1962156976806502918112383294504960, 3924313953613005836224766589009920, 7848627907226011672449533178019840, 5312662097382368087838073697599488,
  240730477695080918615154736758784, 481460955390161837230309473517568, 962921910780323674460618947035136, 1925843821560647348921237894070272, 3851687643121294697842475788140544,
  7703375286242589395684951576281088, 5022156855415523534308910494121984, 10044313710831047068617820988243968, 9704033704592438880174649318047744, 9023473692115222503288305977655296,
  7662353667160789749515619296870400, 4940113617251924241970245935300608, 9880227234503848483940491870601216, 9375860751938041710819991082762240, 8367127786806428164578989507084288,
  6349661856543201072096986355728384, 2314729996016746887132980053016576, 4629459992033493774265960106033152, 9258919984066987548531920212066304, 8133246251064319840002847765692416,
  5881898785058984422944702872944640, 1379203853048313588828413087449088, 2758407706096627177656826174898176, 5516815412193254355313652349796352, 649037107316853453566312041152512,
  1298074214633706907132624082305024, 2596148429267413814265248164610048, 5192296858534827628530496329220096
]

def pivotPlan : List (Nat × Nat) := [(0,68992386120), (1,138253207696), (2,276237979936), (39,209697304307), (40,968341572934), (5,2694183597127), (6,6412706943493), (7,8933076209153), (8,32894590387398), (45,23868674275651), (10,3553683770332), (28,36217321353222), (14,39843364409279), (13,2579361239007), (14,50431161383114), (15,57554310277456), (40,33840596272691), (17,19551107516789), (18,26855636832564), (19,48063432714510), (23,32054670945039), (21,56947886627688), (22,26793610982594), (23,365108981274), (26,4241194398603), (25,64786642715706), (26,68027090926847), (35,40784790896461), (43,35697219185362), (43,43247100750488), (44,11687122976161), (34,61746278187782), (32,18279540626185), (36,63105813356276), (43,60418942982568), (39,31913684704436), (37,8582104396234), (37,39941909281951), (38,55172592936669), (39,49764534589448), (40,60135576385601), (43,52837349088273), (43,2596398568358), (43,5192797136716), (45,12534674693826), (45,16376808484897), (46,5095308468881), (47,10190616937762), (48,20381233875524), (49,40762467751048), (50,81524935502096), (51,163049871004192), (52,326099742008384), (53,652199484016768), (54,1304398968033536), (55,2608797936067072), (56,5217595872134144), (57,10435191744268288), (58,20870383488536576), (59,41740766977073152), (60,83481533954146304), (61,166963067908292608), (62,333926135816585216), (63,667852271633170432), (64,1335704543266340864), (65,2671409086532681728), (66,5342818173065363456), (67,10685636346130726912), (68,21371272692261453824), (69,42742545384522907648), (70,85485090769045815296), (71,170970181538091630592), (72,341940363076183261184), (73,683880726152366522368), (74,1367761452304733044736), (75,2735522904609466089472), (76,5471045809218932178944), (77,10942091618437864357888), (78,21884183236875728715776), (79,43768366473751457431552), (80,87536732947502914863104), (81,175073465895005829726208), (82,350146931790011659452416), (83,700293863580023318904832), (84,1400587727160046637809664), (85,2801175454320093275619328), (86,5602350908640186551238656), (87,11204701817280373102477312), (88,22409403634560746204954624), (89,44818807269121492409909248), (90,89637614538242984819818496), (91,179275229076485969639636992), (92,358550458152971939279273984), (93,717100916305943878558547968), (94,1434201832611887757117095936), (95,2868403665223775514234191872), (96,5736807330447551028468383744), (97,11473614660895102056936767488), (98,22947229321790204113873534976), (99,45894458643580408227747069952), (100,91788917287160816455494139904), (101,183577834574321632910988279808), (102,367155669148643265821976559616), (103,734311338297286531643953119232), (104,1468622676594573063287906238464), (105,2937245353189146126575812476928), (106,5874490706378292253151624953856), (107,11748981412756584506303249907712), (108,23497962825513169012606499815424), (109,46995925651026338025212999630848), (110,93991851302052676050425999261696), (111,187983702604105352100851998523392), (112,375967405208210704201703997046784)]

private def reversePivot (row : Nat × Nat) (i : Nat) : List (Wire × Wire) :=
  (if row.1 = i then [] else [(i,row.1),(row.1,i),(i,row.1)]) ++
    (CRTBarrel20.selected 113 row.2).map (fun q => (i,q))

def outerOps : List (Wire × Wire) :=
  (pivotPlan.zipIdx.flatMap (fun (row,i) => reversePivot row i)).reverse

abbrev BasisCertificate : Prop := applyOps outerOps (units 113) = outerRows

abbrev BasisBounds : Prop :=
  ∀ pair ∈ outerOps, pair.1 < 113 ∧ pair.2 < 113 ∧ pair.1 ≠ pair.2

private abbrev shift (slot : Fin 22) : Nat := slot.val - 1
private abbrev dim (slot : Fin 22) : Nat := 113 - shift slot

def logical (mirror : Bool) : Program :=
  cnotProgram outerOps ++ (middle mirror ++ (cnotProgram outerOps).reverse)

abbrev j265 : Fin 10 := ⟨5, by decide⟩

structure Admitted (mirror : Bool) (slot : Fin 22) (v : Nat) (s : State) : Prop where
  small : v < 2 ^ (113 - (slot.val - 1))
  bank : HighBankBarrel.holds (Shadow20.bankW20 265) 113 (v <<< entryShift mirror slot.val) s
  tags : ∀ k < 21, s.basis (Shadow20.tagsP20.getD k 0) = decide (slot.val = k + 1)
  scratch : ∀ k < 10, s.basis (Shadow20.poolW20 265 (22 + k)) = false

abbrev Scope (mirror : Bool) : Prop := wires (logical mirror) ⊆ Finset.range 144

def physical (mirror : Bool) : Program := renameProgram (Shadow20.place20 265) (logical mirror)

private def packedRowsWord : Nat := 0x1000000000000000000000000000000000000800000000000000000000000000000000000400000000000000000000000000000000000200000000000000000000000000000000001100000000000000000000000000000000000880000000000000000000000000000000000440000000000000000000000000000000001220000000000000000000000000000000001910000000000000000000000000000000001c88000000000000000000000000000000000e440000000000000000000000000000000007220000000000000000000000000000000013910000000000000000000000000000000019c8800000000000000000000000000000001ce4400000000000000000000000000000001e72200000000000000000000000000000000f3910000000000000000000000000000000179c880000000000000000000000000000001bce440000000000000000000000000000001de7220000000000000000000000000000001ef3910000000000000000000000000000000f79c880000000000000000000000000000017bce44000000000000000000000000000000bde7220000000000000000000000000000005ef3910000000000000000000000000000002f79c880000000000000000000000000000017bce44000000000000000000000000000000bde7220000000000000000000000000000105ef3910000000000000000000000000000182f79c880000000000000000000000000000c17bce44000000000000000000000000000060bde7220000000000000000000000000001305ef3910000000000000000000000000000982f79c880000000000000000000000000004c17bce44000000000000000000000000000260bde7220000000000000000000000000011305ef3910000000000000000000000000018982f79c8800000000000000000000000001c4c17bce4400000000000000000000000001e260bde72200000000000000000000000001f1305ef39100000000000000000000000000f8982f79c8800000000000000000000000017c4c17bce440000000000000000000000001be260bde7220000000000000000000000000df1305ef39100000000000000000000000016f8982f79c88000000000000000000000001b7c4c17bce44000000000000000000000000dbe260bde7220000000000000000000000016df1305ef391000000000000000000000000b6f8982f79c88000000000000000000000005b7c4c17bce44000000000000000000000012dbe260bde7220000000000000000000000196df1305ef39100000000000000000000000cb6f8982f79c88000000000000000000000165b7c4c17bce440000000000000000000000b2dbe260bde7220000000000000000000000596df1305ef39100000000000000000000012cb6f8982f79c88000000000000000000001965b7c4c17bce44000000000000000000000cb2dbe260bde7220000000000000000000016596df1305ef391000000000000000000001b2cb6f8982f79c8800000000000000000000d965b7c4c17bce44000000000000000000006cb2dbe260bde7220000000000000000000036596df1305ef391000000000000000000011b2cb6f8982f79c8800000000000000000018d965b7c4c17bce440000000000000000000300600c0180300600c018030060000000000280500a0140280500a014028050000000000240480901202404809012024048000000000220440881102204408811022044000000000210420841082104208410821042000000000208410821042084108210420841000000000204408811022044088110220440800000001202404809012024048090120240400000000a0140280500a0140280500a0140200000000600c0180300600c0180300600c0100000000808080808080808080808080808000000000c0c0c0c0c0c0c0c0c0c0c0c0c0c000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f000000000888888888888888888888888888800000000cccccccccccccccccccccccccccc00000000aaaaaaaaaaaaaaaaaaaaaaaaaaaa00000001ffffffffffffffffffffffffffff00000000090482412090482412090482412000000001048241209048241209048241209000000000824120904824120904824120904800000000482412090482412090482412090400000000241209048241209048241209048200000000120904824120904824120904824100000000318c6318c6318c6318c6318c631800000001294a5294a5294a5294a5294a529400000000a5294a5294a5294a5294a5294a52000000006318c6318c6318c6318c6318c63100000000f135e26bc4d789af135e26bc4d780000000189af135e26bc4d789af135e26bc400000001c4d789af135e26bc4d789af135e200000001e26bc4d789af135e26bc4d789af1000000008a28a28a28a28a28a28a28a28a280000000145145145145145145145145145140000000028a28a28a28a28a28a28a28a28a20000000114514514514514514514514514510000000191eb23d647ac8f591eb23d647ac800000000c8f591eb23d647ac8f591eb23d6400000001647ac8f591eb23d647ac8f591eb20000000123d647ac8f591eb23d647ac8f59100000000b972e5cb972e5cb972e5cb972e5c00000000e5cb972e5cb972e5cb972e5cb9720000000172e5cb972e5cb972e5cb972e5cb900000000e9d3a74e9d3a74e9d3a74e9d3a740000000074e9d3a74e9d3a74e9d3a74e9d3a00000001d3a74e9d3a74e9d3a74e9d3a74e9

set_option maxRecDepth 5000 in
private theorem pivot_bounds : ∀ v ∈ pivotPlan.zipIdx,
    v.1.1 < 113 ∧ v.2 < 113 ∧ v.1.2.testBit v.2 = false := by
  decide +kernel

namespace PackedBasis
open CRTBarrel20.Packed20

def steps (n : Nat) (v : (Nat × Nat) × Nat) : List ((Nat × Nat) × Nat) :=
  let ((j,mask),i) := v
  [((n,mask),i)] ++ (if i = j then [] else [((i,0),j),((j,0),i),((i,0),j)])

private def emit (n : Nat) (v : (Nat × Nat) × Nat) : List (Wire × Wire) :=
  (CRTBarrel20.elimStep n v.2 v.1).reverse

private def rowSteps : List ((Nat × Nat) × Nat) := pivotPlan.zipIdx.reverse.flatMap (steps 113)

private theorem emit_pivot (j mask i : Nat) (hj : j < 113) (hi : i < 113) :
    (steps 113 ((j,mask),i)).flatMap (emit 113) = (reversePivot (j,mask) i).reverse := by
  by_cases h : i = j
  · subst j; simp [steps,emit,reversePivot,CRTBarrel20.elimStep,CRTBarrel20.selected]
  · simp [steps,emit,reversePivot,CRTBarrel20.elimStep,CRTBarrel20.selected,h,Ne.symm h,hj,hi,List.append_assoc]

private theorem emit_rows : rowSteps.flatMap (emit 113) = outerOps := by
  have fold (xs : List ((Nat × Nat) × Nat)) (bounds : ∀ v ∈ xs, v.1.1 < 113 ∧ v.2 < 113) :
      (xs.flatMap (steps 113)).flatMap (emit 113) = xs.flatMap (fun (row,i) => (reversePivot row i).reverse) := by
    induction xs with
    | nil => rfl
    | cons v tail ih =>
      obtain ⟨⟨j,mask⟩,i⟩ := v
      obtain ⟨hj,hi⟩ := bounds ((j,mask),i) (List.mem_cons_self ..)
      rw [List.flatMap_cons,List.flatMap_append,List.flatMap_cons,emit_pivot j mask i hj hi]
      rw [ih (fun v hv => bounds v (List.mem_cons_of_mem _ hv))]
  unfold rowSteps outerOps
  rw [fold _ (fun v hv => ⟨(pivot_bounds v (List.mem_reverse.mp hv)).1,(pivot_bounds v (List.mem_reverse.mp hv)).2.1⟩)]
  exact (List.reverse_flatMap ..).symm

private theorem coordinates_steps (n : Nat) (xs : List ((Nat × Nat) × Nat))
    (good : ∀ v ∈ xs, v.2 < n ∧ v.1.2.testBit v.2 = false)
    (target : CRTBarrel20.Matrix20.Rows) (size : target.size = n) (narrow : n ≤ width) (word : Nat)
    (receipt : xs.foldl (quickStep n) (identityWord width n) = word)
    (rows : ∀ j : Fin n, digit width word j.val = CRTBarrel20.Matrix20.read target j.val) :
    CRTBarrel20.Matrix20.applyOps (xs.flatMap (emit n)) (CRTBarrel20.Matrix20.units n) = target := by
  have carry (xs : List ((Nat × Nat) × Nat)) (x : Nat) (r : CRTBarrel20.Matrix20.Rows)
      (size : r.size = n) (agree : Matches x r)
      (good : ∀ v ∈ xs, v.2 < n ∧ v.1.2.testBit v.2 = false) :
      Matches (xs.foldl (quickStep n) x) (CRTBarrel20.Matrix20.applyOps (xs.flatMap (emit n)) r) := by
    induction xs generalizing x r with
    | nil => exact agree
    | cons v xs ih =>
      obtain ⟨⟨donor,mask⟩,i⟩ := v
      have use := good ((donor,mask),i) (by simp)
      rw [List.foldl_cons,List.flatMap_cons]
      unfold CRTBarrel20.Matrix20.applyOps
      rw [List.foldl_append]
      change Matches (xs.foldl _ _) (CRTBarrel20.Matrix20.applyOps _
        (CRTBarrel20.Matrix20.applyOps (CRTBarrel20.elimStep n i (donor,mask)).reverse r))
      rw [CRTBarrel20.Packed20.backward_row n i donor mask r size use.2]
      apply ih _ _ ((pivotBack_size ..).trans size) _ (fun v hv => good v (List.mem_cons_of_mem _ hv))
      rw [CRTBarrel20.Packed20.quickStep_eq]
      exact matches_step n x r ((donor,mask),i) size use.1 agree
  have base : Matches (identityWord width n) (CRTBarrel20.Matrix20.units n) := by
    intro q hq
    have sq : q < n := by simpa [CRTBarrel20.Matrix20.units] using hq
    simpa [CRTBarrel20.Matrix20.units,CRTBarrel20.Matrix20.read,sq,identityWord] using
      (digit_units width n 0 q (by simpa using narrow) sq).symm
  have matched := carry xs (identityWord width n) (CRTBarrel20.Matrix20.units n)
    (by simp [CRTBarrel20.Matrix20.units]) base good
  rw [receipt] at matched
  have os : (CRTBarrel20.Matrix20.applyOps (xs.flatMap (emit n)) (CRTBarrel20.Matrix20.units n)).size = n := by
    simp [CRTBarrel20.Matrix20.units]
  apply Array.ext (os.trans size.symm)
  intro q ho ht
  have eq := (matched q ho).trans (rows ⟨q,os ▸ ho⟩)
  simpa only [CRTBarrel20.Matrix20.read,Array.getElem?_eq_getElem ho,Array.getElem?_eq_getElem ht,
    Option.getD_some] using eq

set_option maxRecDepth 5000 in
private theorem step_shape : ∀ v ∈ rowSteps, v.2 < 113 ∧ v.1.2.testBit v.2 = false := by
  decide +kernel

set_option maxRecDepth 8000 in
private theorem packed_receipt : rowSteps.foldl (quickStep 113) (identityWord width 113) = packedRowsWord := by
  decide +kernel

set_option maxRecDepth 8000 in
private theorem packed_digits : ∀ q : Fin 113,
    digit width packedRowsWord q.val = CRTBarrel20.Matrix20.read outerRows q.val := by
  decide +kernel

end PackedBasis

theorem basis_certificate : CRTBarrel20.Matrix20.applyOps outerOps (CRTBarrel20.Matrix20.units 113) = outerRows := by
  have proved := PackedBasis.coordinates_steps 113 PackedBasis.rowSteps PackedBasis.step_shape outerRows
    (by rfl) (by decide) packedRowsWord PackedBasis.packed_receipt PackedBasis.packed_digits
  rw [PackedBasis.emit_rows] at proved
  exact proved

theorem basis_bounds : ∀ pair ∈ outerOps, pair.1 < 113 ∧ pair.2 < 113 ∧ pair.1 ≠ pair.2 := by
  intro pair hp
  obtain ⟨⟨⟨j,mask⟩,i⟩,listed,step⟩ := List.mem_flatMap.mp (List.mem_reverse.mp hp)
  have ⟨hj,hi,clear⟩ := pivot_bounds _ listed
  change pair ∈ (if j = i then [] else [(i,j),(j,i),(i,j)]) ++
    (CRTBarrel20.selected 113 mask).map (fun q => (i,q)) at step
  rcases List.mem_append.mp step with swap | spill
  · by_cases same : j = i
    · simp [same] at swap
    · simp only [if_neg same, List.mem_cons, List.not_mem_nil, or_false] at swap
      rcases swap with rfl | rfl | rfl
      · exact ⟨hi,hj,Ne.symm same⟩
      · exact ⟨hj,hi,same⟩
      · exact ⟨hi,hj,Ne.symm same⟩
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp spill
    change q ∈ (List.range 113).filter mask.testBit at hq
    obtain ⟨within,bit⟩ := List.mem_filter.mp hq
    refine ⟨hi,List.mem_range.mp within,?_⟩
    intro eq; change i = q at eq; subst q
    change mask.testBit i = false at clear; simp [clear] at bit


private theorem factors_used : ∀ pair ∈ factors, UsedField20 pair.1 := by
  intro pair hp
  unfold UsedField20
  simp only [factors, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem factors_extent : extent20 factors = 46 := by decide +kernel
private theorem prefix_table : CRTBarrel20.Packed20.residueTable 113 outerRows 0 factors = true := by decide +kernel
private theorem taps_ne : ∀ i : Fin 20, carryTaps 46 carryMasks i.val ≠ [] := by decide +kernel

private theorem parity_cert : ∀ i : Fin 20,
    (carryTaps 46 carryMasks i.val).foldr (fun q z => Matrix20.read outerRows q ^^^ z) 0 =
      carryParityRows.getD i.val 0 := by
  decide +kernel

private theorem quot_zero_cert : ∀ (slot : Fin 22) (i : Fin 67),
    dim slot - 46 ≤ i.val →
      CRTBarrel20.clipShift (dim slot) 0 (Matrix20.read outerRows (46 + i.val)) = 0 := by
  decide +kernel

private theorem quot_carry_cert : ∀ (slot : Fin 22) (i : Fin 20),
    CRTBarrel20.clipShift (dim slot) (slot.val - 1) (Matrix20.read outerRows (46 + i.val)) =
      (if slot.val - 1 ≤ i.val then
        CRTBarrel20.clipShift (dim slot) 0 (Matrix20.read outerRows (46 + (i.val - (slot.val - 1))))
      else 0) ^^^
      (if i.val < slot.val - 1 then
        CRTBarrel20.clipShift (dim slot) (slot.val - 1) (carryParityRows.getD i.val 0)
      else 0) := by
  decide +kernel

private theorem quot_high_cert : ∀ (slot : Fin 22) (i : Fin 47),
    CRTBarrel20.clipShift (dim slot) (slot.val - 1) (Matrix20.read outerRows (46 + 20 + i.val)) =
      CRTBarrel20.clipShift (dim slot) 0 (Matrix20.read outerRows (46 + (20 + i.val - (slot.val - 1)))) := by
  decide +kernel

theorem logical_run (slot : Fin 22) (mirror : Bool) (x : Nat → Bool) (ph : Bool) (t : List Bool) :
    run (logical mirror) t
      (frame20 (plain20 113 (dim slot) (entryShift mirror slot.val)) x (dim slot) slot.val ph) =
    frame20 (plain20 113 (dim slot) (exitShift mirror slot.val)) x (dim slot) slot.val ph := by
  exact TwoLevel20.run_twoLevel 113 46 (by decide) (by decide) outerRows (by rfl)
    factors factors_extent factors_used prefix_table outerOps basis_certificate basis_bounds
    carryMasks carryParityRows dim (fun s => ⟨by unfold dim shift; omega, Nat.le_refl _⟩)
    taps_ne parity_cert quot_zero_cert quot_carry_cert quot_high_cert
    Inner.logical Inner.logical_scope
    (fun s b y ph t => by
      have hdeq : dim s - 46 = 67 - (s.val - 1) := by unfold dim shift; omega
      rw [hdeq]; exact Inner.logical_run s b y ph t)
    slot mirror x ph t

def bounds (mir : Bool) : CRTBarrel20.Count :=
  if mir then ⟨254, 46, 16971⟩ else ⟨254, 46, 17027⟩

theorem width_at_start : Shadow20.liveW20 265 = 113 := by decide +kernel

private theorem basis_fits : Fits (· < 144) (cnotProgram outerOps) := by
  intro instr h
  obtain ⟨⟨a,b⟩, mem, rfl⟩ := List.mem_map.mp h
  obtain ⟨ha, hb, sep⟩ := basis_bounds (a,b) mem
  refine ⟨sep, ?_⟩
  intro q hq
  simp only [Instr.wires, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl <;> (unfold Wire at *; omega)

private theorem inner_fits (mir : Bool) :
    Fits (· < 144) (renameProgram (· + 46) (Inner.logical mir)) :=
  CRTBarrel20.fits_rename (Inner.program_fits mir)
    (fun _ hq => by unfold Wire at *; omega)
    (fun _ _ _ _ h => Nat.add_right_cancel h)

private theorem carry_fits (mir : Bool) :
    Fits (· < 144) (carryProgram 113 46 20 142 carryMasks mir) :=
  TwoLevel20.fits_of_placement
    (CRTBarrel.Placement.carryProgram_fits 113 46 20 142 144 carryMasks mir
      (by decide) (by decide) (by decide) taps_ne)

theorem program_fits (mir : Bool) : Fits (· < 144) (logical mir) := by
  have b := basis_fits
  have rv := CRTBarrel20.fits_reverse b
  have inn := inner_fits mir
  have c := carry_fits mir
  have f := CRTBarrel20.fitsComponents 113 mir 0 factors (by decide +kernel) factors_used
  cases mir
  · exact CRTBarrel20.fits_append b (CRTBarrel20.fits_append (CRTBarrel20.fits_append f (CRTBarrel20.fits_append inn c)) rv)
  · exact CRTBarrel20.fits_append b (CRTBarrel20.fits_append (CRTBarrel20.fits_append c (CRTBarrel20.fits_append inn f)) rv)

theorem logical_scope (mirror : Bool) : Scope mirror :=
  fun q hq => Finset.mem_range.mpr (CRTBarrel20.support (program_fits mirror) q hq)

private theorem carry_price (mir : Bool) :
    count (carryProgram 113 46 20 142 carryMasks mir) = ⟨20, 0, 1308⟩ := by
  rw [TwoLevel20.carryProgram_count20]
  have hc : carrySlotsCalc 46 20 carryMasks = 1308 := by decide +kernel
  rw [hc]

attribute [local irreducible] count components20 outerOps in
theorem costs (mir : Bool) : count (logical mir) = bounds mir := by
  have len : outerOps.length = 2043 := by decide +kernel
  have bp : count (cnotProgram outerOps) = ⟨0, 0, 2043⟩ :=
    (CRTBarrel20.count_map_cx Prod.fst Prod.snd outerOps).trans (congrArg (fun k => (⟨0, 0, k⟩ : CRTBarrel20.Count)) len)
  have brp : count (cnotProgram outerOps).reverse = ⟨0, 0, 2043⟩ :=
    (CRTBarrel20.count_map_cx_rev Prod.fst Prod.snd outerOps).trans (congrArg (fun k => (⟨0, 0, k⟩ : CRTBarrel20.Count)) len)
  have fp := CRTBarrel20.residueFieldPrice 113 mir factors factors_used
  have inr : count (renameProgram (· + 46) (Inner.logical mir)) = count (Inner.logical mir) :=
    CRTBarrel20.count_rename (· + 46) _
  have inc := Inner.inner_cost mir
  have cp := carry_price mir
  cases mir
  · unfold logical middle twoLevelMiddle
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [count_append, count_append, count_append, count_append, bp, brp, fp, inr, inc, cp]
    decide +kernel
  · unfold logical middle twoLevelMiddle
    simp only [↓reduceIte]
    rw [count_append, count_append, count_append, count_append, bp, brp, fp, inr, inc, cp]
    decide +kernel

private theorem bank_place : ∀ i : Fin 113, Shadow20.place20 265 i.val = Shadow20.bankW20 265 i.val := by
  decide +kernel

private theorem tag_place : ∀ i : Fin 21, Shadow20.place20 265 (113 + i.val) = Shadow20.tagsP20.getD i.val 0 := by
  decide +kernel

private theorem scratch_place : ∀ i : Fin 10,
    Shadow20.place20 265 (134 + i.val) = Shadow20.poolW20 265 (22 + i.val) := by
  decide +kernel

theorem placed_exact (mir : Bool) (slot : Fin 22) (v : Nat) (s : State) (tape : List Bool)
    (h : Admitted mir slot v s) :
    HighBankBarrel.Result (Shadow20.bankW20 265) 113 (v <<< exitShift mir slot.val) s
      (run (physical mir) tape s) := by
  let f := Shadow20.place20 265
  let pool : Finset Wire := Finset.range 144
  have inj : ∀ a ∈ pool, ∀ b ∈ pool, f a = f b → a = b :=
    fun a ha b hb => placement_inj a b (Finset.mem_range.mp ha) (Finset.mem_range.mp hb)
  have bankBit (k i : Nat) (ik : i < 113) :
      (frame20 (plain20 113 (dim slot) k) v.testBit (dim slot) slot.val s.phase).basis i = (v <<< k).testBit i := by
    simpa only [frame20, Matrix20.basis, plain20_size, if_pos ik] using plain20_bits 113 _ k v i h.small ik
  have other (k q : Nat) (above : 113 ≤ q) (high : q < 144) :
      (frame20 (plain20 113 (dim slot) k) v.testBit (dim slot) slot.val s.phase).basis q = s.basis (f q) := by
    simp only [frame20, Matrix20.basis, plain20_size, if_neg (Nat.not_lt_of_ge above)]
    by_cases tag : q < 134
    · have pos : q - 113 < 21 := by omega
      have hf : f q = Shadow20.tagsP20.getD (q - 113) 0 := by
        simpa only [f, show 113 + (q - 113) = q by omega] using tag_place ⟨q - 113, pos⟩
      rw [hf, h.tags _ pos]
      simp [flags20, above, show q < 113 + 21 by exact tag]
    · have pos : q - 134 < 10 := by omega
      have hf : f q = Shadow20.poolW20 265 (22 + (q - 134)) := by
        simpa only [f, show 134 + (q - 134) = q by omega] using scratch_place ⟨q - 134, pos⟩
      rw [hf, h.scratch _ pos]
      simp [flags20, show ¬ q < 113 + 21 from tag]
  let before := entryShift mir slot.val
  let after := exitShift mir slot.val
  let beforeFrame := frame20 (plain20 113 (dim slot) before) v.testBit (dim slot) slot.val s.phase
  let afterFrame := frame20 (plain20 113 (dim slot) after) v.testBit (dim slot) slot.val s.phase
  let out := run (physical mir) tape s
  have placeBank (q : Nat) (low : q < 113) : f q = Shadow20.bankW20 265 q := bank_place ⟨q, low⟩
  have agrees : ∀ q ∈ pool, beforeFrame.basis q = s.basis (f q) := by
    intro q hq
    by_cases low : q < 113
    · rw [placeBank q low]
      exact Eq.trans (bankBit before q low) (h.bank q low).symm
    · exact other before q (Nat.le_of_not_lt low) (Finset.mem_range.mp hq)
  have moved : out.phase = afterFrame.phase ∧ ∀ q ∈ pool, out.basis (f q) = afterFrame.basis q := by
    have result := run_rename_pool f pool inj (logical mir) (logical_scope mir) tape beforeFrame s rfl agrees
    rw [logical_run slot mir v.testBit s.phase tape] at result
    exact result
  refine ⟨?_, moved.1, ?_⟩
  · intro i low
    have within : i ∈ pool := Finset.mem_range.mpr (by omega)
    have bit : out.basis (f i) = (v <<< after).testBit i := Eq.trans (moved.2 i within) (bankBit after i low)
    rwa [placeBank i low] at bit
  · intro q free
    by_cases hit : q ∈ pool.image f
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hit
      have above : 113 ≤ a := by
        by_contra! low; exact free a low (placeBank a low)
      exact Eq.trans (moved.2 a ha) (other after a above (Finset.mem_range.mp ha))
    · exact run_rename_pool_outside f pool (logical mir) (logical_scope mir) tape s q hit

end ECDSAAdd.Entrant.StairPacket.LateResidue265.Caller

namespace ECDSAAdd.Entrant.StairPacket.LateResidue285
open ECDSAAdd CRTBarrel20 CRTBarrel20.Matrix20 CRTResidueEarlyLogic

namespace Inner

def factors : List (Nat × Nat) := [(11,1), (13,1), (19,1), (21,1), (25,1), (31,1), (73,1), (257,2), (2047,1)]

def carryMasks : List Nat := [3812504470392915, 7614816446537967, 15209805981844958, 12400466978229245]

def carryParityRows : List Nat := [18014398509481985, 36028797018963970, 72057594037927940, 144115188075855880]

def outerRows : Rows := #[
  131632770211017961, 177023380628610362, 65816385105508980, 104398403960462521, 208796807920925042,
  52199201980231260, 194285235696366993, 276487233594793650, 264744091037875556, 241257805924039368,
  22875426678707281, 45750853357414562, 77776450707604756, 155552901415209512, 242674020120042225,
  197117664088372706, 106004952025033668, 121337010060021112, 55786524416460337, 92977540694100562,
  167359573249381012, 27893262208230168, 20305858202468929, 40611716404937858, 81223432809875716,
  146653420351164488, 5076464550617232, 10152929101234464, 288230376151711743, 192153584101141162,
  57646075230342348, 38430716820228232, 67818912035696880, 45212608023797920, 54255129628557504,
  36170086419038336, 216453161857122048, 144302107904748032, 224303794670592, 149535863113728,
  263886817259520, 175924544839680, 211109453807616, 140739635871744, 54069596698708993,
  90115994497848322, 162208790096126980, 18164005140972552, 18304811382375440, 18586423865181216,
  19149648830792768, 20276098762015872, 22528998624462080, 27034798349354496, 18014398509481984,
  36028797018963968, 72057594037927936, 144115188075855872
]

def pivotPlan : List (Nat × Nat) := [(0,17592458953800), (1,35185186343056), (2,70370104250656), (47,52780097007347), (48,246296873520454), (5,686109379736647), (6,1636095097737733), (7,2269460263439873), (8,8409180329215174), (53,6104649012214083), (10,897731515059164), (39,9271565507293190), (12,1338570866927545), (13,10803957156565088), (42,12175275439358124), (15,8753699004574204), (16,14777909111817887), (32,16759581926083033), (21,12548146551982078), (19,1786248786214565), (20,3688796336475096), (21,17554801564510535), (35,5990167738515226), (28,7745306345735395), (33,4564657225081725), (52,11696518684863408), (26,4117215111284082), (42,3950606551999123), (28,6828261449671752), (39,5751586401283461), (30,14174651373300576), (31,3505700449418224), (32,6631047056539350), (44,14861623474889471), (34,12371928032867781), (35,1203514562716608), (41,13239830422544632), (40,1016334638068417), (38,6402710297038937), (40,2287168885883732), (44,1794503854161361), (41,7345715540939118), (42,13469995218522431), (43,9908851252970720), (45,7540299708156998), (51,10796395731353384), (46,7367285354112767), (50,15766270685835516), (50,9269988025608278), (49,3499761868317175), (51,5126301786837849), (51,1795003706293965), (52,12923725035855357), (53,1315262916013816), (54,1379862752244625), (55,2759725504489250), (56,5519451008978500), (57,11038902017957000)]

private def reversePivot (row : Nat × Nat) (i : Nat) : List (Wire × Wire) :=
  (if row.1 = i then [] else [(i,row.1),(row.1,i),(i,row.1)]) ++
    (CRTBarrel20.selected 58 row.2).map (fun q => (i,q))

def outerOps : List (Wire × Wire) :=
  (pivotPlan.zipIdx.flatMap (fun (row,i) => reversePivot row i)).reverse

private def packedRowsWord : Nat := 0x2000000000000000000000000000000000001000000000000000000000000000000000000800000000000000000000000000000000000400000000000000000000000000000000000600c01803006000000000000000000000000500a0140280500000000000000000000000048090120240480000000000000000000000044088110220440000000000000000000000042084108210420000000000000000000000041082104208410000000000000000000000040881102204408000000000000000000000240480901202404000000000000000000000140280500a014020000000000000000000000c0180300600c01000000000000000000000000800080008000000000000000000000000000c000c000c000000000000000000000000000a000a000a000000000000000000000000000f000f000f000000000000000000000000000880088008800000000000000000000000000cc00cc00cc00000000000000000000000200aa00aa00aa00000000000000000000000300ff00ff00ff000000000000000000000000808080808080800000000000000000000000c0c0c0c0c0c0c00000000000000000000000a0a0a0a0a0a0a00000000000000000000000f0f0f0f0f0f0f00000000000000000000000888888888888880000000000000000000000cccccccccccccc0000000000000000000002aaaaaaaaaaaaaa0000000000000000000003ffffffffffffff00000000000000000000002412090482412000000000000000000000001209048241209000000000000000000000020904824120904800000000000000000000012090482412090400000000000000000000009048241209048200000000000000000000004824120904824100000000000000000000006318c6318c631800000000000000000000025294a5294a529400000000000000000000014a5294a5294a520000000000000000000000c6318c6318c6310000000000000000000001af135e26bc4d780000000000000000000001789af135e26bc40000000000000000000002bc4d789af135e200000000000000000000035e26bc4d789af1000000000000000000000228a28a28a28a280000000000000000000001145145145145140000000000000000000000a28a28a28a28a20000000000000000000000514514514514510000000000000000000003591eb23d647ac80000000000000000000003ac8f591eb23d640000000000000000000003d647ac8f591eb20000000000000000000002b23d647ac8f5910000000000000000000000b972e5cb972e5c0000000000000000000002e5cb972e5cb972000000000000000000000172e5cb972e5cb90000000000000000000000e9d3a74e9d3a74000000000000000000000274e9d3a74e9d3a0000000000000000000001d3a74e9d3a74e9

set_option maxRecDepth 5000 in
private theorem pivot_bounds : ∀ v ∈ pivotPlan.zipIdx,
    v.1.1 < 58 ∧ v.2 < 58 ∧ v.1.2.testBit v.2 = false := by
  decide +kernel

namespace PackedBasis
open CRTBarrel20.Packed20

def steps (n : Nat) (v : (Nat × Nat) × Nat) : List ((Nat × Nat) × Nat) :=
  let ((j,mask),i) := v
  [((n,mask),i)] ++ (if i = j then [] else [((i,0),j),((j,0),i),((i,0),j)])

private def emit (n : Nat) (v : (Nat × Nat) × Nat) : List (Wire × Wire) :=
  (CRTBarrel20.elimStep n v.2 v.1).reverse

private def rowSteps : List ((Nat × Nat) × Nat) := pivotPlan.zipIdx.reverse.flatMap (steps 58)

private theorem emit_pivot (j mask i : Nat) (hj : j < 58) (hi : i < 58) :
    (steps 58 ((j,mask),i)).flatMap (emit 58) = (reversePivot (j,mask) i).reverse := by
  by_cases h : i = j
  · subst j; simp [steps,emit,reversePivot,CRTBarrel20.elimStep,CRTBarrel20.selected]
  · simp [steps,emit,reversePivot,CRTBarrel20.elimStep,CRTBarrel20.selected,h,Ne.symm h,hj,hi,List.append_assoc]

private theorem emit_rows : rowSteps.flatMap (emit 58) = outerOps := by
  have fold (xs : List ((Nat × Nat) × Nat)) (bounds : ∀ v ∈ xs, v.1.1 < 58 ∧ v.2 < 58) :
      (xs.flatMap (steps 58)).flatMap (emit 58) = xs.flatMap (fun (row,i) => (reversePivot row i).reverse) := by
    induction xs with
    | nil => rfl
    | cons v tail ih =>
      obtain ⟨⟨j,mask⟩,i⟩ := v
      obtain ⟨hj,hi⟩ := bounds ((j,mask),i) (List.mem_cons_self ..)
      rw [List.flatMap_cons,List.flatMap_append,List.flatMap_cons,emit_pivot j mask i hj hi]
      rw [ih (fun v hv => bounds v (List.mem_cons_of_mem _ hv))]
  unfold rowSteps outerOps
  rw [fold _ (fun v hv => ⟨(pivot_bounds v (List.mem_reverse.mp hv)).1,(pivot_bounds v (List.mem_reverse.mp hv)).2.1⟩)]
  exact (List.reverse_flatMap ..).symm

private theorem coordinates_steps (n : Nat) (xs : List ((Nat × Nat) × Nat))
    (good : ∀ v ∈ xs, v.2 < n ∧ v.1.2.testBit v.2 = false)
    (target : CRTBarrel20.Matrix20.Rows) (size : target.size = n) (narrow : n ≤ width) (word : Nat)
    (receipt : xs.foldl (quickStep n) (identityWord width n) = word)
    (rows : ∀ j : Fin n, digit width word j.val = CRTBarrel20.Matrix20.read target j.val) :
    CRTBarrel20.Matrix20.applyOps (xs.flatMap (emit n)) (CRTBarrel20.Matrix20.units n) = target := by
  have carry (xs : List ((Nat × Nat) × Nat)) (x : Nat) (r : CRTBarrel20.Matrix20.Rows)
      (size : r.size = n) (agree : Matches x r)
      (good : ∀ v ∈ xs, v.2 < n ∧ v.1.2.testBit v.2 = false) :
      Matches (xs.foldl (quickStep n) x) (CRTBarrel20.Matrix20.applyOps (xs.flatMap (emit n)) r) := by
    induction xs generalizing x r with
    | nil => exact agree
    | cons v xs ih =>
      obtain ⟨⟨donor,mask⟩,i⟩ := v
      have use := good ((donor,mask),i) (by simp)
      rw [List.foldl_cons,List.flatMap_cons]
      unfold CRTBarrel20.Matrix20.applyOps
      rw [List.foldl_append]
      change Matches (xs.foldl _ _) (CRTBarrel20.Matrix20.applyOps _
        (CRTBarrel20.Matrix20.applyOps (CRTBarrel20.elimStep n i (donor,mask)).reverse r))
      rw [CRTBarrel20.Packed20.backward_row n i donor mask r size use.2]
      apply ih _ _ ((pivotBack_size ..).trans size) _ (fun v hv => good v (List.mem_cons_of_mem _ hv))
      rw [CRTBarrel20.Packed20.quickStep_eq]
      exact matches_step n x r ((donor,mask),i) size use.1 agree
  have base : Matches (identityWord width n) (CRTBarrel20.Matrix20.units n) := by
    intro q hq
    have sq : q < n := by simpa [CRTBarrel20.Matrix20.units] using hq
    simpa [CRTBarrel20.Matrix20.units,CRTBarrel20.Matrix20.read,sq,identityWord] using
      (digit_units width n 0 q (by simpa using narrow) sq).symm
  have matched := carry xs (identityWord width n) (CRTBarrel20.Matrix20.units n)
    (by simp [CRTBarrel20.Matrix20.units]) base good
  rw [receipt] at matched
  have os : (CRTBarrel20.Matrix20.applyOps (xs.flatMap (emit n)) (CRTBarrel20.Matrix20.units n)).size = n := by
    simp [CRTBarrel20.Matrix20.units]
  apply Array.ext (os.trans size.symm)
  intro q ho ht
  have eq := (matched q ho).trans (rows ⟨q,os ▸ ho⟩)
  simpa only [CRTBarrel20.Matrix20.read,Array.getElem?_eq_getElem ho,Array.getElem?_eq_getElem ht,
    Option.getD_some] using eq

set_option maxRecDepth 5000 in
private theorem step_shape : ∀ v ∈ rowSteps, v.2 < 58 ∧ v.1.2.testBit v.2 = false := by
  decide +kernel

set_option maxRecDepth 8000 in
private theorem packed_receipt : rowSteps.foldl (quickStep 58) (identityWord width 58) = packedRowsWord := by
  decide +kernel

set_option maxRecDepth 8000 in
private theorem packed_digits : ∀ q : Fin 58,
    digit width packedRowsWord q.val = CRTBarrel20.Matrix20.read outerRows q.val := by
  decide +kernel

end PackedBasis

theorem basis_certificate : CRTBarrel20.Matrix20.applyOps outerOps (CRTBarrel20.Matrix20.units 58) = outerRows := by
  have proved := PackedBasis.coordinates_steps 58 PackedBasis.rowSteps PackedBasis.step_shape outerRows
    (by rfl) (by decide) packedRowsWord PackedBasis.packed_receipt PackedBasis.packed_digits
  rw [PackedBasis.emit_rows] at proved
  exact proved

theorem basis_bounds : ∀ pair ∈ outerOps, pair.1 < 58 ∧ pair.2 < 58 ∧ pair.1 ≠ pair.2 := by
  intro pair hp
  obtain ⟨⟨⟨j,mask⟩,i⟩,listed,step⟩ := List.mem_flatMap.mp (List.mem_reverse.mp hp)
  have ⟨hj,hi,clear⟩ := pivot_bounds _ listed
  change pair ∈ (if j = i then [] else [(i,j),(j,i),(i,j)]) ++
    (CRTBarrel20.selected 58 mask).map (fun q => (i,q)) at step
  rcases List.mem_append.mp step with swap | spill
  · by_cases same : j = i
    · simp [same] at swap
    · simp only [if_neg same, List.mem_cons, List.not_mem_nil, or_false] at swap
      rcases swap with rfl | rfl | rfl
      · exact ⟨hi,hj,Ne.symm same⟩
      · exact ⟨hj,hi,same⟩
      · exact ⟨hi,hj,Ne.symm same⟩
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp spill
    change q ∈ (List.range 58).filter mask.testBit at hq
    obtain ⟨within,bit⟩ := List.mem_filter.mp hq
    refine ⟨hi,List.mem_range.mp within,?_⟩
    intro eq; change i = q at eq; subst q
    change mask.testBit i = false at clear; simp [clear] at bit


def shiftPort (q : Wire) : Wire := [54, 55, 56, 57, 59, 60, 61, 87][q]?.getD 0

def shiftProgram (mirror : Bool) : Program := renameProgram shiftPort (LateQuotientShift.program true mirror)

def corrections (mirror : Bool) : Program :=
  (carryOrder 4 mirror).flatMap (carryStep 58 54 20 87 carryMasks)

def middle (mirror : Bool) : Program :=
  if mirror then corrections true ++ (shiftProgram true ++ components20 58 true 0 factors)
  else components20 58 false 0 factors ++ (shiftProgram false ++ corrections false)

def logical (mirror : Bool) : Program :=
  cnotProgram outerOps ++ (middle mirror ++ (cnotProgram outerOps).reverse)

private theorem factors_used : ∀ pair ∈ factors, UsedField20 pair.1 := by
  intro pair hp
  unfold UsedField20
  simp only [factors, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem factors_extent : extent20 factors = 54 := by decide +kernel
private theorem prefix_table : CRTBarrel20.Packed20.residueTable 58 outerRows 0 factors = true := by decide +kernel
private theorem taps_ne : ∀ i : Fin 4, carryTaps 54 carryMasks i.val ≠ [] := by decide +kernel

private theorem parity_cert : ∀ i : Fin 4,
    (carryTaps 54 carryMasks i.val).foldr (fun q z => Matrix20.read outerRows q ^^^ z) 0 =
      carryParityRows.getD i.val 0 := by
  decide +kernel

private theorem quot_cert : ∀ (slot : Fin 22) (i : Fin 4),
    (4 - (slot.val - 1) ≤ i.val →
      CRTBarrel20.clipShift (58 - (slot.val - 1)) 0 (Matrix20.read outerRows (54 + i.val)) = 0) ∧
    CRTBarrel20.clipShift (58 - (slot.val - 1)) (slot.val - 1) (Matrix20.read outerRows (54 + i.val)) =
      (if slot.val - 1 ≤ i.val then
        CRTBarrel20.clipShift (58 - (slot.val - 1)) 0 (Matrix20.read outerRows (54 + (i.val - (slot.val - 1))))
      else 0) ^^^
      (if i.val < slot.val - 1 then
        CRTBarrel20.clipShift (58 - (slot.val - 1)) (slot.val - 1) (carryParityRows.getD i.val 0)
      else 0) := by
  decide +kernel

theorem logical_run (slot : Fin 22) (mirror : Bool) (x : Nat → Bool) (ph : Bool) (t : List Bool) :
    run (logical mirror) t
      (frame20 (plain20 58 (58 - (slot.val - 1)) (entryShift mirror slot.val)) x (58 - (slot.val - 1)) slot.val ph) =
    frame20 (plain20 58 (58 - (slot.val - 1)) (exitShift mirror slot.val)) x (58 - (slot.val - 1)) slot.val ph := by
  exact TwoLevel20.run_oneLevelLate20 58 54 4 (by decide) (by decide) (by decide)
    outerRows (by rfl) factors factors_extent factors_used prefix_table
    outerOps basis_certificate basis_bounds carryMasks carryParityRows
    taps_ne parity_cert quot_cert shiftProgram (TwoLevel20.shift_run20_34 true 58 54 (by decide) outerRows (by rfl) (fun s i h => (quot_cert s i).1 h)) slot mirror x ph t

private theorem basis_fits : Fits (· < 89) (cnotProgram outerOps) := by
  intro instr h
  obtain ⟨⟨a,b⟩, mem, rfl⟩ := List.mem_map.mp h
  obtain ⟨ha, hb, sep⟩ := basis_bounds (a,b) mem
  refine ⟨sep, ?_⟩
  intro q hq
  simp only [Instr.wires, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl <;> (unfold Wire at *; omega)

private theorem shift_fits (mir : Bool) : Fits (· < 89) (shiftProgram mir) := by
  apply CRTBarrel20.lateResidueFits
  cases mir <;> decide +kernel

private theorem corr_fits (mir : Bool) : Fits (· < 89) (corrections mir) := by
  apply CRTBarrel20.lateResidueFits
  cases mir <;> decide +kernel

theorem program_fits (mir : Bool) : Fits (· < 89) (logical mir) := by
  have b := basis_fits
  have rv := CRTBarrel20.fits_reverse b
  have s := shift_fits mir
  have c := corr_fits mir
  have f := CRTBarrel20.fitsComponents 58 mir 0 factors (by decide +kernel) factors_used
  cases mir
  · exact CRTBarrel20.fits_append b (CRTBarrel20.fits_append (CRTBarrel20.fits_append f (CRTBarrel20.fits_append s c)) rv)
  · exact CRTBarrel20.fits_append b (CRTBarrel20.fits_append (CRTBarrel20.fits_append c (CRTBarrel20.fits_append s f)) rv)

theorem logical_scope (mir : Bool) : wires (logical mir) ⊆ Finset.range 89 :=
  fun q hq => Finset.mem_range.mpr (CRTBarrel20.support (program_fits mir) q hq)

private theorem shift_cost (mir : Bool) : count (shiftProgram mir) = ⟨4, 0, 20⟩ := by
  cases mir <;> decide +kernel

private theorem corr_cost (mir : Bool) : count (corrections mir) = ⟨4, 0, 366⟩ := by
  cases mir <;> decide +kernel

attribute [local irreducible] count components20 outerOps in
theorem inner_cost (mir : Bool) :
    count (logical mir) =
      cadd ⟨0, 0, 1522⟩
        (cadd (partsPrice20 mir factors)
          (cadd ⟨4, 0, 20⟩ (cadd ⟨4, 0, 366⟩ ⟨0, 0, 1522⟩))) := by
  have len : outerOps.length = 1522 := by decide +kernel
  have bp : count (cnotProgram outerOps) = ⟨0, 0, 1522⟩ :=
    (CRTBarrel20.count_map_cx Prod.fst Prod.snd outerOps).trans (congrArg (fun k => (⟨0, 0, k⟩ : CRTBarrel20.Count)) len)
  have brp : count (cnotProgram outerOps).reverse = ⟨0, 0, 1522⟩ :=
    (CRTBarrel20.count_map_cx_rev Prod.fst Prod.snd outerOps).trans (congrArg (fun k => (⟨0, 0, k⟩ : CRTBarrel20.Count)) len)
  have fp := CRTBarrel20.residueFieldPrice 58 mir factors factors_used
  have sp := shift_cost mir
  have cp := corr_cost mir
  cases mir
  · unfold logical middle
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [count_append, count_append, count_append, count_append, bp, brp, fp, sp, cp]
    decide +kernel
  · unfold logical middle
    simp only [↓reduceIte]
    rw [count_append, count_append, count_append, count_append, bp, brp, fp, sp, cp]
    decide +kernel

end Inner

def factors : List (Nat × Nat) := [(11,1), (13,1), (19,1), (21,1), (25,1), (31,1), (73,1), (257,1), (2047,1)]

def carryMasks : List Nat := [36882827052314, 3425904904764, 6842955633777, 13667385026787, 27263630725583, 54483774923734, 38524453226413, 6729290173274, 13449453278908, 26859178125681, 53640782861027, 36894571880847, 3417983665942, 6861195807341, 13648030799002, 27276470004028, 54475097657905, 38541458448483, 6705314333903, 13461094812118]

def carryParityRows : List Nat := [11912537779172764140434131779585, 3542665954693857856921012273154, 7085331909387715713842024546308, 14170663818775431427684049092616, 8058918033899192431420846899217, 16117836067798384862841693798434, 11953262531945099301736136310852, 3624115460238528179525021335689, 7248230920477056359050042671379, 14496461840954112718100085342759, 8710514078256555012252919399502, 17421028156513110024505838799004, 14559646709374549625064426311993, 8836883815097428826181601337971, 17673767630194857652363202675943, 15065125656738044880779154065871, 9847841709824419337611056845726, 19695683419648838675222113691453, 19108957235646006926496976096891, 17935504867640343429046700907767]

def middle (mirror : Bool) : Program :=
  twoLevelMiddle 46 (fun b => components20 104 b 0 factors) Inner.logical
    (carryProgram 104 46 20 133 carryMasks) mirror

theorem placement_inj (a b : Wire) (ha : a < 135) (hb : b < 135)
    (eq : Shadow20.place20 285 a = Shadow20.place20 285 b) : a = b := by
  let j : Fin 10 := ⟨6, by decide⟩
  have start : Shadow20.start20 j = 285 := rfl
  have bound : Shadow20.liveW20 (Shadow20.start20 j) + 31 = 135 := by rw [start]; decide
  exact Shadow20.place20_inj j a (by simpa only [bound] using ha) b (by simpa only [bound] using hb)
    (by simpa only [start] using eq)

end ECDSAAdd.Entrant.StairPacket.LateResidue285

namespace ECDSAAdd.Entrant.StairPacket.LateResidue285.Caller
open ECDSAAdd CRTBarrel20 CRTBarrel20.Matrix20 CRTResidueEarlyLogic

def outerRows : Rows := #[
  13255433048055816103839542179049, 18525665464752706843920324009274, 16768921325853743263893396732532, 18206257439498349829369973595321, 16130105275345029234792695904626,
  9103128719749174914684986797660, 16977008825933236631904088290705, 9728029704611030987968230268594, 19456059409222061975936460537188, 18629709214792453527925669788360,
  6438860191635450928237222630481, 12877720383270901856474445260962, 1609715047908862732059305657620, 3219430095817725464118611315240, 8538333020196268862817114299121,
  17076666040392537725634228598242, 13870922477133405027321205910468, 4269166510098134431408557149560, 1962813832611451976511024318001, 3271356387685753294185040530002,
  5888441497834355929533072954004, 11122611718131561200229137802008, 714448870578728116694815113793, 1428897741157456233389630227586, 2857795482314912466779260455172,
  5159908509735258620573664710728, 10319817019470517241147329421456, 357224435289364058347407556896, 20282409603651670423947251286015, 13521606402434446949298167524010,
  16225927682921336339157801028812, 10817285121947557559438534019208, 19089326685789807457832707092720, 12726217790526538305221804728480, 15271461348631845966266165674176,
  10180974232421230644177443782784, 951202404470229780507540851713, 1585337340783716300845901419522, 2853607213410689341522622555140, 5390146958664635422876064826376,
  10463226449172527585582949368848, 326975826536641487049467167776, 336884184916539713929754051648, 356700901676336167690327819392, 396334335195929075211475354880,
  475601202235114890253770425856, 11912537779172764140434131779584, 3542665954693857856921012273152, 7085331909387715713842024546304, 14170663818775431427684049092608,
  8058918033899192431420846899200, 16117836067798384862841693798400, 11953262531945099301736136310784, 3624115460238528179525021335552, 7248230920477056359050042671104,
  14496461840954112718100085342208, 8710514078256555012252919398400, 17421028156513110024505838796800, 14559646709374549625064426307584, 8836883815097428826181601329152,
  17673767630194857652363202658304, 15065125656738044880779154030592, 9847841709824419337611056775168, 19695683419648838675222113550336, 19108957235646006926496975814656,
  17935504867640343429046700343296, 15588600131629016434146149400576, 10894790659606362444345047515136, 1507171715561054464742843744256, 3014343431122108929485687488512,
  6028686862244217858971374977024, 12057373724488435717942749954048, 3832337845325201011938248622080, 7664675690650402023876497244160, 15329351381300804047752994488320,
  10376293158949937671558737690624, 470176714248204919170224095232, 940353428496409838340448190464, 1880706856992819676680896380928, 3761413713985639353361792761856,
  7522827427971278706723585523712, 15045654855942557413447171047424, 9808900108233444402947090808832, 19617800216466888805894181617664, 18953190829282107187841111949312,
  17623972054912543951734972612608, 14965534506173417479522693939200, 9648659408695164535098136592384, 19297318817390329070196273184768, 18312228031128987716445295083520,
  16342046458606305008943338881024, 12401683313560939593939426476032, 4520957023470208763931601666048, 9041914046940417527863203332096, 18083828093880835055726406664192,
  15885246584109999687505562042368, 11488083564568328951063872798720, 2693757525484987478180494311424, 5387515050969974956360988622848, 10775030101939949912721977245696,
  1267650600228229401496703205376, 2535301200456458802993406410752, 5070602400912917605986812821504, 10141204801825835211973625643008
]

def pivotPlan : List (Nat × Nat) := [(0,68992386120), (1,138253207696), (2,276237979936), (39,209697304307), (40,968341572934), (5,2694183597127), (6,6412706943493), (7,8933076209153), (8,32894590387398), (45,23868674275651), (10,3553683770332), (38,35942711881734), (14,39843364409279), (28,7236163131494), (14,52250267129621), (15,59377752016527), (16,32571913169388), (17,20687066080938), (18,8709657384711), (19,60649745154274), (20,1893854544611), (24,6881994520246), (41,57939772687525), (29,44784114575563), (43,18776093721291), (25,31749224591021), (26,29398715552009), (27,28154918708378), (28,52014310612958), (41,30790825772672), (45,17410688574650), (31,41147638646699), (32,35871726670601), (39,54049600163430), (34,64254188303784), (36,60218500986855), (36,1955110137979), (39,35462860666242), (41,17840775381967), (39,8995597662848), (40,11405225588785), (41,67432990926395), (43,54384096041565), (43,5192797136716), (44,48383587429649), (45,16376808484897), (46,5095308468881), (47,10190616937762), (48,20381233875524), (49,40762467751048), (50,81524935502096), (51,163049871004192), (52,326099742008384), (53,652199484016768), (54,1304398968033536), (55,2608797936067072), (56,5217595872134144), (57,10435191744268288), (58,20870383488536576), (59,41740766977073152), (60,83481533954146304), (61,166963067908292608), (62,333926135816585216), (63,667852271633170432), (64,1335704543266340864), (65,2671409086532681728), (66,5342818173065363456), (67,10685636346130726912), (68,21371272692261453824), (69,42742545384522907648), (70,85485090769045815296), (71,170970181538091630592), (72,341940363076183261184), (73,683880726152366522368), (74,1367761452304733044736), (75,2735522904609466089472), (76,5471045809218932178944), (77,10942091618437864357888), (78,21884183236875728715776), (79,43768366473751457431552), (80,87536732947502914863104), (81,175073465895005829726208), (82,350146931790011659452416), (83,700293863580023318904832), (84,1400587727160046637809664), (85,2801175454320093275619328), (86,5602350908640186551238656), (87,11204701817280373102477312), (88,22409403634560746204954624), (89,44818807269121492409909248), (90,89637614538242984819818496), (91,179275229076485969639636992), (92,358550458152971939279273984), (93,717100916305943878558547968), (94,1434201832611887757117095936), (95,2868403665223775514234191872), (96,5736807330447551028468383744), (97,11473614660895102056936767488), (98,22947229321790204113873534976), (99,45894458643580408227747069952), (100,91788917287160816455494139904), (101,183577834574321632910988279808), (102,367155669148643265821976559616), (103,734311338297286531643953119232)]

private def reversePivot (row : Nat × Nat) (i : Nat) : List (Wire × Wire) :=
  (if row.1 = i then [] else [(i,row.1),(row.1,i),(i,row.1)]) ++
    (CRTBarrel20.selected 104 row.2).map (fun q => (i,q))

def outerOps : List (Wire × Wire) :=
  (pivotPlan.zipIdx.flatMap (fun (row,i) => reversePivot row i)).reverse

abbrev BasisCertificate : Prop := applyOps outerOps (units 104) = outerRows

abbrev BasisBounds : Prop :=
  ∀ pair ∈ outerOps, pair.1 < 104 ∧ pair.2 < 104 ∧ pair.1 ≠ pair.2

private abbrev shift (slot : Fin 22) : Nat := slot.val - 1
private abbrev dim (slot : Fin 22) : Nat := 104 - shift slot

def logical (mirror : Bool) : Program :=
  cnotProgram outerOps ++ (middle mirror ++ (cnotProgram outerOps).reverse)

abbrev j285 : Fin 10 := ⟨6, by decide⟩

structure Admitted (mirror : Bool) (slot : Fin 22) (v : Nat) (s : State) : Prop where
  small : v < 2 ^ (104 - (slot.val - 1))
  bank : HighBankBarrel.holds (Shadow20.bankW20 285) 104 (v <<< entryShift mirror slot.val) s
  tags : ∀ k < 21, s.basis (Shadow20.tagsP20.getD k 0) = decide (slot.val = k + 1)
  scratch : ∀ k < 10, s.basis (Shadow20.poolW20 285 (22 + k)) = false

abbrev Scope (mirror : Bool) : Prop := wires (logical mirror) ⊆ Finset.range 135

def physical (mirror : Bool) : Program := renameProgram (Shadow20.place20 285) (logical mirror)

private def packedRowsWord : Nat := 0x800000000000000000000000000000000000400000000000000000000000000000000000200000000000000000000000000000000000100000000000000000000000000000000000880000000000000000000000000000000000440000000000000000000000000000000000220000000000000000000000000000000000910000000000000000000000000000000000c88000000000000000000000000000000000e440000000000000000000000000000000007220000000000000000000000000000000003910000000000000000000000000000000009c8800000000000000000000000000000000ce4400000000000000000000000000000000e72200000000000000000000000000000000f3910000000000000000000000000000000079c880000000000000000000000000000000bce440000000000000000000000000000000de7220000000000000000000000000000000ef3910000000000000000000000000000000f79c880000000000000000000000000000007bce44000000000000000000000000000000bde7220000000000000000000000000000005ef3910000000000000000000000000000002f79c880000000000000000000000000000017bce44000000000000000000000000000000bde7220000000000000000000000000000005ef3910000000000000000000000000000082f79c880000000000000000000000000000c17bce44000000000000000000000000000060bde7220000000000000000000000000000305ef3910000000000000000000000000000982f79c880000000000000000000000000004c17bce44000000000000000000000000000260bde7220000000000000000000000000001305ef3910000000000000000000000000008982f79c8800000000000000000000000000c4c17bce4400000000000000000000000000e260bde72200000000000000000000000000f1305ef39100000000000000000000000000f8982f79c8800000000000000000000000007c4c17bce440000000000000000000000000be260bde7220000000000000000000000000df1305ef39100000000000000000000000006f8982f79c88000000000000000000000000b7c4c17bce44000000000000000000000000dbe260bde7220000000000000000000000006df1305ef391000000000000000000000000b6f8982f79c88000000000000000000000005b7c4c17bce44000000000000000000000002dbe260bde7220000000000000000000000096df1305ef39100000000000000000000000cb6f8982f79c88000000000000000000000065b7c4c17bce440000000000000000000000b2dbe260bde7220000000000000000000000596df1305ef39100000000000000000000002cb6f8982f79c88000000000000000000000965b7c4c17bce440000000000000000000000600c0180300600c018030060000000000000500a0140280500a01402805000000000000048090120240480901202404800000000000044088110220440881102204400000000000042084108210420841082104200000000000841082104208410821042084100000000000440881102204408811022044080000000000240480901202404809012024040000000000140280500a0140280500a0140200000000000c0180300600c0180300600c010000000000808080808080808080808080800000000000c0c0c0c0c0c0c0c0c0c0c0c0c00000000000a0a0a0a0a0a0a0a0a0a0a0a0a00000000000f0f0f0f0f0f0f0f0f0f0f0f0f00000000000888888888888888888888888880000000000cccccccccccccccccccccccccc0000000000aaaaaaaaaaaaaaaaaaaaaaaaaa0000000000ffffffffffffffffffffffffff00000000000482412090482412090482412000000000008241209048241209048241209000000000004120904824120904824120904800000000002412090482412090482412090400000000001209048241209048241209048200000000000904824120904824120904824100000000008c6318c6318c6318c6318c631800000000004a5294a5294a5294a5294a52940000000000294a5294a5294a5294a5294a52000000000018c6318c6318c6318c6318c631000000000035e26bc4d789af135e26bc4d780000000000af135e26bc4d789af135e26bc40000000000d789af135e26bc4d789af135e200000000006bc4d789af135e26bc4d789af1000000000028a28a28a28a28a28a28a28a280000000000145145145145145145145145140000000000a28a28a28a28a28a28a28a28a20000000000514514514514514514514514510000000000eb23d647ac8f591eb23d647ac80000000000f591eb23d647ac8f591eb23d6400000000007ac8f591eb23d647ac8f591eb20000000000d647ac8f591eb23d647ac8f591000000000072e5cb972e5cb972e5cb972e5c0000000000cb972e5cb972e5cb972e5cb9720000000000e5cb972e5cb972e5cb972e5cb90000000000d3a74e9d3a74e9d3a74e9d3a740000000000e9d3a74e9d3a74e9d3a74e9d3a0000000000a74e9d3a74e9d3a74e9d3a74e9

set_option maxRecDepth 5000 in
private theorem pivot_bounds : ∀ v ∈ pivotPlan.zipIdx,
    v.1.1 < 104 ∧ v.2 < 104 ∧ v.1.2.testBit v.2 = false := by
  decide +kernel

namespace PackedBasis
open CRTBarrel20.Packed20

def steps (n : Nat) (v : (Nat × Nat) × Nat) : List ((Nat × Nat) × Nat) :=
  let ((j,mask),i) := v
  [((n,mask),i)] ++ (if i = j then [] else [((i,0),j),((j,0),i),((i,0),j)])

private def emit (n : Nat) (v : (Nat × Nat) × Nat) : List (Wire × Wire) :=
  (CRTBarrel20.elimStep n v.2 v.1).reverse

private def rowSteps : List ((Nat × Nat) × Nat) := pivotPlan.zipIdx.reverse.flatMap (steps 104)

private theorem emit_pivot (j mask i : Nat) (hj : j < 104) (hi : i < 104) :
    (steps 104 ((j,mask),i)).flatMap (emit 104) = (reversePivot (j,mask) i).reverse := by
  by_cases h : i = j
  · subst j; simp [steps,emit,reversePivot,CRTBarrel20.elimStep,CRTBarrel20.selected]
  · simp [steps,emit,reversePivot,CRTBarrel20.elimStep,CRTBarrel20.selected,h,Ne.symm h,hj,hi,List.append_assoc]

private theorem emit_rows : rowSteps.flatMap (emit 104) = outerOps := by
  have fold (xs : List ((Nat × Nat) × Nat)) (bounds : ∀ v ∈ xs, v.1.1 < 104 ∧ v.2 < 104) :
      (xs.flatMap (steps 104)).flatMap (emit 104) = xs.flatMap (fun (row,i) => (reversePivot row i).reverse) := by
    induction xs with
    | nil => rfl
    | cons v tail ih =>
      obtain ⟨⟨j,mask⟩,i⟩ := v
      obtain ⟨hj,hi⟩ := bounds ((j,mask),i) (List.mem_cons_self ..)
      rw [List.flatMap_cons,List.flatMap_append,List.flatMap_cons,emit_pivot j mask i hj hi]
      rw [ih (fun v hv => bounds v (List.mem_cons_of_mem _ hv))]
  unfold rowSteps outerOps
  rw [fold _ (fun v hv => ⟨(pivot_bounds v (List.mem_reverse.mp hv)).1,(pivot_bounds v (List.mem_reverse.mp hv)).2.1⟩)]
  exact (List.reverse_flatMap ..).symm

private theorem coordinates_steps (n : Nat) (xs : List ((Nat × Nat) × Nat))
    (good : ∀ v ∈ xs, v.2 < n ∧ v.1.2.testBit v.2 = false)
    (target : CRTBarrel20.Matrix20.Rows) (size : target.size = n) (narrow : n ≤ width) (word : Nat)
    (receipt : xs.foldl (quickStep n) (identityWord width n) = word)
    (rows : ∀ j : Fin n, digit width word j.val = CRTBarrel20.Matrix20.read target j.val) :
    CRTBarrel20.Matrix20.applyOps (xs.flatMap (emit n)) (CRTBarrel20.Matrix20.units n) = target := by
  have carry (xs : List ((Nat × Nat) × Nat)) (x : Nat) (r : CRTBarrel20.Matrix20.Rows)
      (size : r.size = n) (agree : Matches x r)
      (good : ∀ v ∈ xs, v.2 < n ∧ v.1.2.testBit v.2 = false) :
      Matches (xs.foldl (quickStep n) x) (CRTBarrel20.Matrix20.applyOps (xs.flatMap (emit n)) r) := by
    induction xs generalizing x r with
    | nil => exact agree
    | cons v xs ih =>
      obtain ⟨⟨donor,mask⟩,i⟩ := v
      have use := good ((donor,mask),i) (by simp)
      rw [List.foldl_cons,List.flatMap_cons]
      unfold CRTBarrel20.Matrix20.applyOps
      rw [List.foldl_append]
      change Matches (xs.foldl _ _) (CRTBarrel20.Matrix20.applyOps _
        (CRTBarrel20.Matrix20.applyOps (CRTBarrel20.elimStep n i (donor,mask)).reverse r))
      rw [CRTBarrel20.Packed20.backward_row n i donor mask r size use.2]
      apply ih _ _ ((pivotBack_size ..).trans size) _ (fun v hv => good v (List.mem_cons_of_mem _ hv))
      rw [CRTBarrel20.Packed20.quickStep_eq]
      exact matches_step n x r ((donor,mask),i) size use.1 agree
  have base : Matches (identityWord width n) (CRTBarrel20.Matrix20.units n) := by
    intro q hq
    have sq : q < n := by simpa [CRTBarrel20.Matrix20.units] using hq
    simpa [CRTBarrel20.Matrix20.units,CRTBarrel20.Matrix20.read,sq,identityWord] using
      (digit_units width n 0 q (by simpa using narrow) sq).symm
  have matched := carry xs (identityWord width n) (CRTBarrel20.Matrix20.units n)
    (by simp [CRTBarrel20.Matrix20.units]) base good
  rw [receipt] at matched
  have os : (CRTBarrel20.Matrix20.applyOps (xs.flatMap (emit n)) (CRTBarrel20.Matrix20.units n)).size = n := by
    simp [CRTBarrel20.Matrix20.units]
  apply Array.ext (os.trans size.symm)
  intro q ho ht
  have eq := (matched q ho).trans (rows ⟨q,os ▸ ho⟩)
  simpa only [CRTBarrel20.Matrix20.read,Array.getElem?_eq_getElem ho,Array.getElem?_eq_getElem ht,
    Option.getD_some] using eq

set_option maxRecDepth 5000 in
private theorem step_shape : ∀ v ∈ rowSteps, v.2 < 104 ∧ v.1.2.testBit v.2 = false := by
  decide +kernel

set_option maxRecDepth 8000 in
private theorem packed_receipt : rowSteps.foldl (quickStep 104) (identityWord width 104) = packedRowsWord := by
  decide +kernel

set_option maxRecDepth 8000 in
private theorem packed_digits : ∀ q : Fin 104,
    digit width packedRowsWord q.val = CRTBarrel20.Matrix20.read outerRows q.val := by
  decide +kernel

end PackedBasis

theorem basis_certificate : CRTBarrel20.Matrix20.applyOps outerOps (CRTBarrel20.Matrix20.units 104) = outerRows := by
  have proved := PackedBasis.coordinates_steps 104 PackedBasis.rowSteps PackedBasis.step_shape outerRows
    (by rfl) (by decide) packedRowsWord PackedBasis.packed_receipt PackedBasis.packed_digits
  rw [PackedBasis.emit_rows] at proved
  exact proved

theorem basis_bounds : ∀ pair ∈ outerOps, pair.1 < 104 ∧ pair.2 < 104 ∧ pair.1 ≠ pair.2 := by
  intro pair hp
  obtain ⟨⟨⟨j,mask⟩,i⟩,listed,step⟩ := List.mem_flatMap.mp (List.mem_reverse.mp hp)
  have ⟨hj,hi,clear⟩ := pivot_bounds _ listed
  change pair ∈ (if j = i then [] else [(i,j),(j,i),(i,j)]) ++
    (CRTBarrel20.selected 104 mask).map (fun q => (i,q)) at step
  rcases List.mem_append.mp step with swap | spill
  · by_cases same : j = i
    · simp [same] at swap
    · simp only [if_neg same, List.mem_cons, List.not_mem_nil, or_false] at swap
      rcases swap with rfl | rfl | rfl
      · exact ⟨hi,hj,Ne.symm same⟩
      · exact ⟨hj,hi,same⟩
      · exact ⟨hi,hj,Ne.symm same⟩
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp spill
    change q ∈ (List.range 104).filter mask.testBit at hq
    obtain ⟨within,bit⟩ := List.mem_filter.mp hq
    refine ⟨hi,List.mem_range.mp within,?_⟩
    intro eq; change i = q at eq; subst q
    change mask.testBit i = false at clear; simp [clear] at bit


private theorem factors_used : ∀ pair ∈ factors, UsedField20 pair.1 := by
  intro pair hp
  unfold UsedField20
  simp only [factors, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem factors_extent : extent20 factors = 46 := by decide +kernel
private theorem prefix_table : CRTBarrel20.Packed20.residueTable 104 outerRows 0 factors = true := by decide +kernel
private theorem taps_ne : ∀ i : Fin 20, carryTaps 46 carryMasks i.val ≠ [] := by decide +kernel

private theorem parity_cert : ∀ i : Fin 20,
    (carryTaps 46 carryMasks i.val).foldr (fun q z => Matrix20.read outerRows q ^^^ z) 0 =
      carryParityRows.getD i.val 0 := by
  decide +kernel

private theorem quot_zero_cert : ∀ (slot : Fin 22) (i : Fin 58),
    dim slot - 46 ≤ i.val →
      CRTBarrel20.clipShift (dim slot) 0 (Matrix20.read outerRows (46 + i.val)) = 0 := by
  decide +kernel

private theorem quot_carry_cert : ∀ (slot : Fin 22) (i : Fin 20),
    CRTBarrel20.clipShift (dim slot) (slot.val - 1) (Matrix20.read outerRows (46 + i.val)) =
      (if slot.val - 1 ≤ i.val then
        CRTBarrel20.clipShift (dim slot) 0 (Matrix20.read outerRows (46 + (i.val - (slot.val - 1))))
      else 0) ^^^
      (if i.val < slot.val - 1 then
        CRTBarrel20.clipShift (dim slot) (slot.val - 1) (carryParityRows.getD i.val 0)
      else 0) := by
  decide +kernel

private theorem quot_high_cert : ∀ (slot : Fin 22) (i : Fin 38),
    CRTBarrel20.clipShift (dim slot) (slot.val - 1) (Matrix20.read outerRows (46 + 20 + i.val)) =
      CRTBarrel20.clipShift (dim slot) 0 (Matrix20.read outerRows (46 + (20 + i.val - (slot.val - 1)))) := by
  decide +kernel

theorem logical_run (slot : Fin 22) (mirror : Bool) (x : Nat → Bool) (ph : Bool) (t : List Bool) :
    run (logical mirror) t
      (frame20 (plain20 104 (dim slot) (entryShift mirror slot.val)) x (dim slot) slot.val ph) =
    frame20 (plain20 104 (dim slot) (exitShift mirror slot.val)) x (dim slot) slot.val ph := by
  exact TwoLevel20.run_twoLevel 104 46 (by decide) (by decide) outerRows (by rfl)
    factors factors_extent factors_used prefix_table outerOps basis_certificate basis_bounds
    carryMasks carryParityRows dim (fun s => ⟨by unfold dim shift; omega, Nat.le_refl _⟩)
    taps_ne parity_cert quot_zero_cert quot_carry_cert quot_high_cert
    Inner.logical Inner.logical_scope
    (fun s b y ph t => by
      have hdeq : dim s - 46 = 58 - (s.val - 1) := by unfold dim shift; omega
      rw [hdeq]; exact Inner.logical_run s b y ph t)
    slot mirror x ph t

def bounds (mir : Bool) : CRTBarrel20.Count :=
  if mir then ⟨232, 28, 13396⟩ else ⟨232, 28, 13396⟩

theorem width_at_start : Shadow20.liveW20 285 = 104 := by decide +kernel

private theorem basis_fits : Fits (· < 135) (cnotProgram outerOps) := by
  intro instr h
  obtain ⟨⟨a,b⟩, mem, rfl⟩ := List.mem_map.mp h
  obtain ⟨ha, hb, sep⟩ := basis_bounds (a,b) mem
  refine ⟨sep, ?_⟩
  intro q hq
  simp only [Instr.wires, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl <;> (unfold Wire at *; omega)

private theorem inner_fits (mir : Bool) :
    Fits (· < 135) (renameProgram (· + 46) (Inner.logical mir)) :=
  CRTBarrel20.fits_rename (Inner.program_fits mir)
    (fun _ hq => by unfold Wire at *; omega)
    (fun _ _ _ _ h => Nat.add_right_cancel h)

private theorem carry_fits (mir : Bool) :
    Fits (· < 135) (carryProgram 104 46 20 133 carryMasks mir) :=
  TwoLevel20.fits_of_placement
    (CRTBarrel.Placement.carryProgram_fits 104 46 20 133 135 carryMasks mir
      (by decide) (by decide) (by decide) taps_ne)

theorem program_fits (mir : Bool) : Fits (· < 135) (logical mir) := by
  have b := basis_fits
  have rv := CRTBarrel20.fits_reverse b
  have inn := inner_fits mir
  have c := carry_fits mir
  have f := CRTBarrel20.fitsComponents 104 mir 0 factors (by decide +kernel) factors_used
  cases mir
  · exact CRTBarrel20.fits_append b (CRTBarrel20.fits_append (CRTBarrel20.fits_append f (CRTBarrel20.fits_append inn c)) rv)
  · exact CRTBarrel20.fits_append b (CRTBarrel20.fits_append (CRTBarrel20.fits_append c (CRTBarrel20.fits_append inn f)) rv)

theorem logical_scope (mirror : Bool) : Scope mirror :=
  fun q hq => Finset.mem_range.mpr (CRTBarrel20.support (program_fits mirror) q hq)

private theorem carry_price (mir : Bool) :
    count (carryProgram 104 46 20 133 carryMasks mir) = ⟨20, 0, 1308⟩ := by
  rw [TwoLevel20.carryProgram_count20]
  have hc : carrySlotsCalc 46 20 carryMasks = 1308 := by decide +kernel
  rw [hc]

attribute [local irreducible] count components20 outerOps in
theorem costs (mir : Bool) : count (logical mir) = bounds mir := by
  have len : outerOps.length = 1895 := by decide +kernel
  have bp : count (cnotProgram outerOps) = ⟨0, 0, 1895⟩ :=
    (CRTBarrel20.count_map_cx Prod.fst Prod.snd outerOps).trans (congrArg (fun k => (⟨0, 0, k⟩ : CRTBarrel20.Count)) len)
  have brp : count (cnotProgram outerOps).reverse = ⟨0, 0, 1895⟩ :=
    (CRTBarrel20.count_map_cx_rev Prod.fst Prod.snd outerOps).trans (congrArg (fun k => (⟨0, 0, k⟩ : CRTBarrel20.Count)) len)
  have fp := CRTBarrel20.residueFieldPrice 104 mir factors factors_used
  have inr : count (renameProgram (· + 46) (Inner.logical mir)) = count (Inner.logical mir) :=
    CRTBarrel20.count_rename (· + 46) _
  have inc := Inner.inner_cost mir
  have cp := carry_price mir
  cases mir
  · unfold logical middle twoLevelMiddle
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [count_append, count_append, count_append, count_append, bp, brp, fp, inr, inc, cp]
    decide +kernel
  · unfold logical middle twoLevelMiddle
    simp only [↓reduceIte]
    rw [count_append, count_append, count_append, count_append, bp, brp, fp, inr, inc, cp]
    decide +kernel

private theorem bank_place : ∀ i : Fin 104, Shadow20.place20 285 i.val = Shadow20.bankW20 285 i.val := by
  decide +kernel

private theorem tag_place : ∀ i : Fin 21, Shadow20.place20 285 (104 + i.val) = Shadow20.tagsP20.getD i.val 0 := by
  decide +kernel

private theorem scratch_place : ∀ i : Fin 10,
    Shadow20.place20 285 (125 + i.val) = Shadow20.poolW20 285 (22 + i.val) := by
  decide +kernel

theorem placed_exact (mir : Bool) (slot : Fin 22) (v : Nat) (s : State) (tape : List Bool)
    (h : Admitted mir slot v s) :
    HighBankBarrel.Result (Shadow20.bankW20 285) 104 (v <<< exitShift mir slot.val) s
      (run (physical mir) tape s) := by
  let f := Shadow20.place20 285
  let pool : Finset Wire := Finset.range 135
  have inj : ∀ a ∈ pool, ∀ b ∈ pool, f a = f b → a = b :=
    fun a ha b hb => placement_inj a b (Finset.mem_range.mp ha) (Finset.mem_range.mp hb)
  have bankBit (k i : Nat) (ik : i < 104) :
      (frame20 (plain20 104 (dim slot) k) v.testBit (dim slot) slot.val s.phase).basis i = (v <<< k).testBit i := by
    simpa only [frame20, Matrix20.basis, plain20_size, if_pos ik] using plain20_bits 104 _ k v i h.small ik
  have other (k q : Nat) (above : 104 ≤ q) (high : q < 135) :
      (frame20 (plain20 104 (dim slot) k) v.testBit (dim slot) slot.val s.phase).basis q = s.basis (f q) := by
    simp only [frame20, Matrix20.basis, plain20_size, if_neg (Nat.not_lt_of_ge above)]
    by_cases tag : q < 125
    · have pos : q - 104 < 21 := by omega
      have hf : f q = Shadow20.tagsP20.getD (q - 104) 0 := by
        simpa only [f, show 104 + (q - 104) = q by omega] using tag_place ⟨q - 104, pos⟩
      rw [hf, h.tags _ pos]
      simp [flags20, above, show q < 104 + 21 by exact tag]
    · have pos : q - 125 < 10 := by omega
      have hf : f q = Shadow20.poolW20 285 (22 + (q - 125)) := by
        simpa only [f, show 125 + (q - 125) = q by omega] using scratch_place ⟨q - 125, pos⟩
      rw [hf, h.scratch _ pos]
      simp [flags20, show ¬ q < 104 + 21 from tag]
  let before := entryShift mir slot.val
  let after := exitShift mir slot.val
  let beforeFrame := frame20 (plain20 104 (dim slot) before) v.testBit (dim slot) slot.val s.phase
  let afterFrame := frame20 (plain20 104 (dim slot) after) v.testBit (dim slot) slot.val s.phase
  let out := run (physical mir) tape s
  have placeBank (q : Nat) (low : q < 104) : f q = Shadow20.bankW20 285 q := bank_place ⟨q, low⟩
  have agrees : ∀ q ∈ pool, beforeFrame.basis q = s.basis (f q) := by
    intro q hq
    by_cases low : q < 104
    · rw [placeBank q low]
      exact Eq.trans (bankBit before q low) (h.bank q low).symm
    · exact other before q (Nat.le_of_not_lt low) (Finset.mem_range.mp hq)
  have moved : out.phase = afterFrame.phase ∧ ∀ q ∈ pool, out.basis (f q) = afterFrame.basis q := by
    have result := run_rename_pool f pool inj (logical mir) (logical_scope mir) tape beforeFrame s rfl agrees
    rw [logical_run slot mir v.testBit s.phase tape] at result
    exact result
  refine ⟨?_, moved.1, ?_⟩
  · intro i low
    have within : i ∈ pool := Finset.mem_range.mpr (by omega)
    have bit : out.basis (f i) = (v <<< after).testBit i := Eq.trans (moved.2 i within) (bankBit after i low)
    rwa [placeBank i low] at bit
  · intro q free
    by_cases hit : q ∈ pool.image f
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hit
      have above : 104 ≤ a := by
        by_contra! low; exact free a low (placeBank a low)
      exact Eq.trans (moved.2 a ha) (other after a above (Finset.mem_range.mp ha))
    · exact run_rename_pool_outside f pool (logical mir) (logical_scope mir) tape s q hit

end ECDSAAdd.Entrant.StairPacket.LateResidue285.Caller

namespace ECDSAAdd.Entrant.StairPacket.LateResidue305
open ECDSAAdd CRTBarrel20 CRTBarrel20.Matrix20 CRTResidueEarlyLogic

namespace Inner

def factors : List (Nat × Nat) := [(11,1), (13,1), (19,1), (21,1), (25,1), (31,1), (73,1), (257,1), (2047,1)]

def carryMasks : List Nat := [36882827052314, 3425904904764]

def carryParityRows : List Nat := [70368744177665, 140737488355330]

def outerRows : Rows := #[
  183956087141609, 257095254318394, 232715531926132, 252662577519801, 223850178328946,
  126331288759900, 67501766014353, 78806464929458, 157612929858916, 33750883007176,
  75953565144145, 151907130288290, 89357135463700, 178714270927400, 42590195456753,
  85180390913506, 170360781827012, 21295097728376, 54479027750449, 90798379584082,
  163437083251348, 27239513875224, 39659879301697, 79319758603394, 158639517206788,
  4957484912712, 9914969825424, 19829939650848, 281474976710655, 187649984473770,
  225179981368524, 150119987579016, 264917625139440, 176611750092960, 211934100111552,
  141289400074368, 26401170263041, 44001950438402, 79203510789124, 149606631490568,
  8937896182800, 9075402277920, 9350414468160, 9900438848640, 11000487609600,
  13200585131520, 70368744177664, 140737488355328
]

def pivotPlan : List (Nat × Nat) := [(0,68992386120), (1,138253207696), (2,276237979936), (39,209697304307), (40,968341572934), (5,2694183597127), (6,6412706943493), (7,8933076209153), (8,32894590387398), (45,23868674275651), (10,3553683770332), (31,36215442305030), (12,5275579295673), (13,42212221800544), (17,47593465381036), (15,57554310277456), (19,34940107376179), (25,39885716099050), (24,66316478811787), (19,10288009261539), (20,54127544489222), (21,47131809978889), (22,25039290376481), (45,30537101493393), (37,42706674778716), (37,12658551848742), (29,63488481496561), (27,24393886939211), (40,17966439704195), (44,44622597070709), (30,37905553229750), (42,55977819819754), (32,53894079126809), (33,17993730948076), (34,62103677517200), (36,5643359173291), (36,62427431995789), (37,3310492751041), (39,64956158242761), (40,20017449018573), (40,35390009132391), (41,24069843431442), (42,19485043827636), (44,7849086826654), (44,10385594273432), (45,20468912676607), (46,5095308468881), (47,10190616937762)]

private def reversePivot (row : Nat × Nat) (i : Nat) : List (Wire × Wire) :=
  (if row.1 = i then [] else [(i,row.1),(row.1,i),(i,row.1)]) ++
    (CRTBarrel20.selected 48 row.2).map (fun q => (i,q))

def outerOps : List (Wire × Wire) :=
  (pivotPlan.zipIdx.flatMap (fun (row,i) => reversePivot row i)).reverse

private def packedRowsWord : Nat := 0x8000000000000000000000000000000000004000000000000000000000000000000000000c01803006000000000000000000000000000a0140280500000000000000000000000000090120240480000000000000000000000000088110220440000000000000000000000000084108210420000000000000000000000000082104208410000000000000000000000000881102204408000000000000000000000000480901202404000000000000000000000000280500a01402000000000000000000000000180300600c01000000000000000000000000808080808080000000000000000000000000c0c0c0c0c0c0000000000000000000000000a0a0a0a0a0a0000000000000000000000000f0f0f0f0f0f0000000000000000000000000888888888888000000000000000000000000cccccccccccc000000000000000000000000aaaaaaaaaaaa000000000000000000000000ffffffffffff00000000000000000000000012090482412000000000000000000000000009048241209000000000000000000000000004824120904800000000000000000000000090482412090400000000000000000000000048241209048200000000000000000000000024120904824100000000000000000000000018c6318c631800000000000000000000000094a5294a52940000000000000000000000005294a5294a52000000000000000000000000318c6318c631000000000000000000000000135e26bc4d780000000000000000000000009af135e26bc40000000000000000000000004d789af135e200000000000000000000000026bc4d789af1000000000000000000000000a28a28a28a280000000000000000000000005145145145140000000000000000000000008a28a28a28a20000000000000000000000004514514514510000000000000000000000001eb23d647ac80000000000000000000000008f591eb23d6400000000000000000000000047ac8f591eb20000000000000000000000003d647ac8f59100000000000000000000000072e5cb972e5c000000000000000000000000cb972e5cb972000000000000000000000000e5cb972e5cb9000000000000000000000000d3a74e9d3a74000000000000000000000000e9d3a74e9d3a000000000000000000000000a74e9d3a74e9

set_option maxRecDepth 5000 in
private theorem pivot_bounds : ∀ v ∈ pivotPlan.zipIdx,
    v.1.1 < 48 ∧ v.2 < 48 ∧ v.1.2.testBit v.2 = false := by
  decide +kernel

namespace PackedBasis
open CRTBarrel20.Packed20

def steps (n : Nat) (v : (Nat × Nat) × Nat) : List ((Nat × Nat) × Nat) :=
  let ((j,mask),i) := v
  [((n,mask),i)] ++ (if i = j then [] else [((i,0),j),((j,0),i),((i,0),j)])

private def emit (n : Nat) (v : (Nat × Nat) × Nat) : List (Wire × Wire) :=
  (CRTBarrel20.elimStep n v.2 v.1).reverse

private def rowSteps : List ((Nat × Nat) × Nat) := pivotPlan.zipIdx.reverse.flatMap (steps 48)

private theorem emit_pivot (j mask i : Nat) (hj : j < 48) (hi : i < 48) :
    (steps 48 ((j,mask),i)).flatMap (emit 48) = (reversePivot (j,mask) i).reverse := by
  by_cases h : i = j
  · subst j; simp [steps,emit,reversePivot,CRTBarrel20.elimStep,CRTBarrel20.selected]
  · simp [steps,emit,reversePivot,CRTBarrel20.elimStep,CRTBarrel20.selected,h,Ne.symm h,hj,hi,List.append_assoc]

private theorem emit_rows : rowSteps.flatMap (emit 48) = outerOps := by
  have fold (xs : List ((Nat × Nat) × Nat)) (bounds : ∀ v ∈ xs, v.1.1 < 48 ∧ v.2 < 48) :
      (xs.flatMap (steps 48)).flatMap (emit 48) = xs.flatMap (fun (row,i) => (reversePivot row i).reverse) := by
    induction xs with
    | nil => rfl
    | cons v tail ih =>
      obtain ⟨⟨j,mask⟩,i⟩ := v
      obtain ⟨hj,hi⟩ := bounds ((j,mask),i) (List.mem_cons_self ..)
      rw [List.flatMap_cons,List.flatMap_append,List.flatMap_cons,emit_pivot j mask i hj hi]
      rw [ih (fun v hv => bounds v (List.mem_cons_of_mem _ hv))]
  unfold rowSteps outerOps
  rw [fold _ (fun v hv => ⟨(pivot_bounds v (List.mem_reverse.mp hv)).1,(pivot_bounds v (List.mem_reverse.mp hv)).2.1⟩)]
  exact (List.reverse_flatMap ..).symm

private theorem coordinates_steps (n : Nat) (xs : List ((Nat × Nat) × Nat))
    (good : ∀ v ∈ xs, v.2 < n ∧ v.1.2.testBit v.2 = false)
    (target : CRTBarrel20.Matrix20.Rows) (size : target.size = n) (narrow : n ≤ width) (word : Nat)
    (receipt : xs.foldl (quickStep n) (identityWord width n) = word)
    (rows : ∀ j : Fin n, digit width word j.val = CRTBarrel20.Matrix20.read target j.val) :
    CRTBarrel20.Matrix20.applyOps (xs.flatMap (emit n)) (CRTBarrel20.Matrix20.units n) = target := by
  have carry (xs : List ((Nat × Nat) × Nat)) (x : Nat) (r : CRTBarrel20.Matrix20.Rows)
      (size : r.size = n) (agree : Matches x r)
      (good : ∀ v ∈ xs, v.2 < n ∧ v.1.2.testBit v.2 = false) :
      Matches (xs.foldl (quickStep n) x) (CRTBarrel20.Matrix20.applyOps (xs.flatMap (emit n)) r) := by
    induction xs generalizing x r with
    | nil => exact agree
    | cons v xs ih =>
      obtain ⟨⟨donor,mask⟩,i⟩ := v
      have use := good ((donor,mask),i) (by simp)
      rw [List.foldl_cons,List.flatMap_cons]
      unfold CRTBarrel20.Matrix20.applyOps
      rw [List.foldl_append]
      change Matches (xs.foldl _ _) (CRTBarrel20.Matrix20.applyOps _
        (CRTBarrel20.Matrix20.applyOps (CRTBarrel20.elimStep n i (donor,mask)).reverse r))
      rw [CRTBarrel20.Packed20.backward_row n i donor mask r size use.2]
      apply ih _ _ ((pivotBack_size ..).trans size) _ (fun v hv => good v (List.mem_cons_of_mem _ hv))
      rw [CRTBarrel20.Packed20.quickStep_eq]
      exact matches_step n x r ((donor,mask),i) size use.1 agree
  have base : Matches (identityWord width n) (CRTBarrel20.Matrix20.units n) := by
    intro q hq
    have sq : q < n := by simpa [CRTBarrel20.Matrix20.units] using hq
    simpa [CRTBarrel20.Matrix20.units,CRTBarrel20.Matrix20.read,sq,identityWord] using
      (digit_units width n 0 q (by simpa using narrow) sq).symm
  have matched := carry xs (identityWord width n) (CRTBarrel20.Matrix20.units n)
    (by simp [CRTBarrel20.Matrix20.units]) base good
  rw [receipt] at matched
  have os : (CRTBarrel20.Matrix20.applyOps (xs.flatMap (emit n)) (CRTBarrel20.Matrix20.units n)).size = n := by
    simp [CRTBarrel20.Matrix20.units]
  apply Array.ext (os.trans size.symm)
  intro q ho ht
  have eq := (matched q ho).trans (rows ⟨q,os ▸ ho⟩)
  simpa only [CRTBarrel20.Matrix20.read,Array.getElem?_eq_getElem ho,Array.getElem?_eq_getElem ht,
    Option.getD_some] using eq

set_option maxRecDepth 5000 in
private theorem step_shape : ∀ v ∈ rowSteps, v.2 < 48 ∧ v.1.2.testBit v.2 = false := by
  decide +kernel

set_option maxRecDepth 8000 in
private theorem packed_receipt : rowSteps.foldl (quickStep 48) (identityWord width 48) = packedRowsWord := by
  decide +kernel

set_option maxRecDepth 8000 in
private theorem packed_digits : ∀ q : Fin 48,
    digit width packedRowsWord q.val = CRTBarrel20.Matrix20.read outerRows q.val := by
  decide +kernel

end PackedBasis

theorem basis_certificate : CRTBarrel20.Matrix20.applyOps outerOps (CRTBarrel20.Matrix20.units 48) = outerRows := by
  have proved := PackedBasis.coordinates_steps 48 PackedBasis.rowSteps PackedBasis.step_shape outerRows
    (by rfl) (by decide) packedRowsWord PackedBasis.packed_receipt PackedBasis.packed_digits
  rw [PackedBasis.emit_rows] at proved
  exact proved

theorem basis_bounds : ∀ pair ∈ outerOps, pair.1 < 48 ∧ pair.2 < 48 ∧ pair.1 ≠ pair.2 := by
  intro pair hp
  obtain ⟨⟨⟨j,mask⟩,i⟩,listed,step⟩ := List.mem_flatMap.mp (List.mem_reverse.mp hp)
  have ⟨hj,hi,clear⟩ := pivot_bounds _ listed
  change pair ∈ (if j = i then [] else [(i,j),(j,i),(i,j)]) ++
    (CRTBarrel20.selected 48 mask).map (fun q => (i,q)) at step
  rcases List.mem_append.mp step with swap | spill
  · by_cases same : j = i
    · simp [same] at swap
    · simp only [if_neg same, List.mem_cons, List.not_mem_nil, or_false] at swap
      rcases swap with rfl | rfl | rfl
      · exact ⟨hi,hj,Ne.symm same⟩
      · exact ⟨hj,hi,same⟩
      · exact ⟨hi,hj,Ne.symm same⟩
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp spill
    change q ∈ (List.range 48).filter mask.testBit at hq
    obtain ⟨within,bit⟩ := List.mem_filter.mp hq
    refine ⟨hi,List.mem_range.mp within,?_⟩
    intro eq; change i = q at eq; subst q
    change mask.testBit i = false at clear; simp [clear] at bit


def shiftPort (q : Wire) : Wire := [46, 47, 49, 77][q]?.getD 0

def shiftProgram (mirror : Bool) : Program := renameProgram shiftPort (LateQuotientShiftTwo.program false mirror)

def corrections (mirror : Bool) : Program :=
  (carryOrder 2 mirror).flatMap (carryStep 48 46 20 77 carryMasks)

def middle (mirror : Bool) : Program :=
  if mirror then corrections true ++ (shiftProgram true ++ components20 48 true 0 factors)
  else components20 48 false 0 factors ++ (shiftProgram false ++ corrections false)

def logical (mirror : Bool) : Program :=
  cnotProgram outerOps ++ (middle mirror ++ (cnotProgram outerOps).reverse)

private theorem factors_used : ∀ pair ∈ factors, UsedField20 pair.1 := by
  intro pair hp
  unfold UsedField20
  simp only [factors, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem factors_extent : extent20 factors = 46 := by decide +kernel
private theorem prefix_table : CRTBarrel20.Packed20.residueTable 48 outerRows 0 factors = true := by decide +kernel
private theorem taps_ne : ∀ i : Fin 2, carryTaps 46 carryMasks i.val ≠ [] := by decide +kernel

private theorem parity_cert : ∀ i : Fin 2,
    (carryTaps 46 carryMasks i.val).foldr (fun q z => Matrix20.read outerRows q ^^^ z) 0 =
      carryParityRows.getD i.val 0 := by
  decide +kernel

private theorem quot_cert : ∀ (slot : Fin 22) (i : Fin 2),
    (2 - (slot.val - 1) ≤ i.val →
      CRTBarrel20.clipShift (48 - (slot.val - 1)) 0 (Matrix20.read outerRows (46 + i.val)) = 0) ∧
    CRTBarrel20.clipShift (48 - (slot.val - 1)) (slot.val - 1) (Matrix20.read outerRows (46 + i.val)) =
      (if slot.val - 1 ≤ i.val then
        CRTBarrel20.clipShift (48 - (slot.val - 1)) 0 (Matrix20.read outerRows (46 + (i.val - (slot.val - 1))))
      else 0) ^^^
      (if i.val < slot.val - 1 then
        CRTBarrel20.clipShift (48 - (slot.val - 1)) (slot.val - 1) (carryParityRows.getD i.val 0)
      else 0) := by
  decide +kernel

theorem logical_run (slot : Fin 22) (mirror : Bool) (x : Nat → Bool) (ph : Bool) (t : List Bool) :
    run (logical mirror) t
      (frame20 (plain20 48 (48 - (slot.val - 1)) (entryShift mirror slot.val)) x (48 - (slot.val - 1)) slot.val ph) =
    frame20 (plain20 48 (48 - (slot.val - 1)) (exitShift mirror slot.val)) x (48 - (slot.val - 1)) slot.val ph := by
  exact TwoLevel20.run_oneLevelLate20 48 46 2 (by decide) (by decide) (by decide)
    outerRows (by rfl) factors factors_extent factors_used prefix_table
    outerOps basis_certificate basis_bounds carryMasks carryParityRows
    taps_ne parity_cert quot_cert shiftProgram (TwoLevel20.shift_run20_two 48 46 (by decide) outerRows (by rfl) (fun s i h => (quot_cert s i).1 h)) slot mirror x ph t

private theorem basis_fits : Fits (· < 79) (cnotProgram outerOps) := by
  intro instr h
  obtain ⟨⟨a,b⟩, mem, rfl⟩ := List.mem_map.mp h
  obtain ⟨ha, hb, sep⟩ := basis_bounds (a,b) mem
  refine ⟨sep, ?_⟩
  intro q hq
  simp only [Instr.wires, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl <;> (unfold Wire at *; omega)

private theorem shift_fits (mir : Bool) : Fits (· < 79) (shiftProgram mir) := by
  apply CRTBarrel20.lateResidueFits
  cases mir <;> decide +kernel

private theorem corr_fits (mir : Bool) : Fits (· < 79) (corrections mir) := by
  apply CRTBarrel20.lateResidueFits
  cases mir <;> decide +kernel

theorem program_fits (mir : Bool) : Fits (· < 79) (logical mir) := by
  have b := basis_fits
  have rv := CRTBarrel20.fits_reverse b
  have s := shift_fits mir
  have c := corr_fits mir
  have f := CRTBarrel20.fitsComponents 48 mir 0 factors (by decide +kernel) factors_used
  cases mir
  · exact CRTBarrel20.fits_append b (CRTBarrel20.fits_append (CRTBarrel20.fits_append f (CRTBarrel20.fits_append s c)) rv)
  · exact CRTBarrel20.fits_append b (CRTBarrel20.fits_append (CRTBarrel20.fits_append c (CRTBarrel20.fits_append s f)) rv)

theorem logical_scope (mir : Bool) : wires (logical mir) ⊆ Finset.range 79 :=
  fun q hq => Finset.mem_range.mpr (CRTBarrel20.support (program_fits mir) q hq)

private theorem shift_cost (mir : Bool) : count (shiftProgram mir) = ⟨1, 0, 3⟩ := by
  cases mir <;> decide +kernel

private theorem corr_cost (mir : Bool) : count (corrections mir) = ⟨2, 0, 162⟩ := by
  cases mir <;> decide +kernel

attribute [local irreducible] count components20 outerOps in
theorem inner_cost (mir : Bool) :
    count (logical mir) =
      cadd ⟨0, 0, 1038⟩
        (cadd (partsPrice20 mir factors)
          (cadd ⟨1, 0, 3⟩ (cadd ⟨2, 0, 162⟩ ⟨0, 0, 1038⟩))) := by
  have len : outerOps.length = 1038 := by decide +kernel
  have bp : count (cnotProgram outerOps) = ⟨0, 0, 1038⟩ :=
    (CRTBarrel20.count_map_cx Prod.fst Prod.snd outerOps).trans (congrArg (fun k => (⟨0, 0, k⟩ : CRTBarrel20.Count)) len)
  have brp : count (cnotProgram outerOps).reverse = ⟨0, 0, 1038⟩ :=
    (CRTBarrel20.count_map_cx_rev Prod.fst Prod.snd outerOps).trans (congrArg (fun k => (⟨0, 0, k⟩ : CRTBarrel20.Count)) len)
  have fp := CRTBarrel20.residueFieldPrice 48 mir factors factors_used
  have sp := shift_cost mir
  have cp := corr_cost mir
  cases mir
  · unfold logical middle
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [count_append, count_append, count_append, count_append, bp, brp, fp, sp, cp]
    decide +kernel
  · unfold logical middle
    simp only [↓reduceIte]
    rw [count_append, count_append, count_append, count_append, bp, brp, fp, sp, cp]
    decide +kernel

end Inner

def factors : List (Nat × Nat) := [(11,1), (13,1), (19,1), (21,1), (25,1), (31,1), (73,1), (257,1), (2047,1)]

def carryMasks : List Nat := [36882827052314, 3425904904764, 6842955633777, 13667385026787, 27263630725583, 54483774923734, 38524453226413, 6729290173274, 13449453278908, 26859178125681, 53640782861027, 36894571880847, 3417983665942, 6861195807341, 13648030799002, 27276470004028, 54475097657905, 38541458448483, 6705314333903, 13461094812118]

def carryParityRows : List Nat := [8506361404547417004153241601, 17012722809094834008306483202, 14218404989623583618226978820, 8629769350681082838067970056, 17259538701362165676135940113, 14712036774158246953885892642, 9617032919750409509385797700, 19234065839500819018771595401, 18661091050435553639157203219, 17515141472305022879928418855, 15223242316043961361470850126, 10639444003521838324555712668, 1471847378477592250725437753, 2943694756955184501450875507, 5887389513910369002901751015, 11774779027820738005803502031, 3742517427075391613221016478, 7485034854150783226442032957, 14970069708301566452884065915, 10133098788037048507382144247]

def middle (mirror : Bool) : Program :=
  twoLevelMiddle 46 (fun b => components20 94 b 0 factors) Inner.logical
    (carryProgram 94 46 20 123 carryMasks) mirror

theorem placement_inj (a b : Wire) (ha : a < 125) (hb : b < 125)
    (eq : Shadow20.place20 305 a = Shadow20.place20 305 b) : a = b := by
  let j : Fin 10 := ⟨7, by decide⟩
  have start : Shadow20.start20 j = 305 := rfl
  have bound : Shadow20.liveW20 (Shadow20.start20 j) + 31 = 125 := by rw [start]; decide
  exact Shadow20.place20_inj j a (by simpa only [bound] using ha) b (by simpa only [bound] using hb)
    (by simpa only [start] using eq)

end ECDSAAdd.Entrant.StairPacket.LateResidue305

namespace ECDSAAdd.Entrant.StairPacket.LateResidue305.Caller
open ECDSAAdd CRTBarrel20 CRTBarrel20.Matrix20 CRTResidueEarlyLogic

def outerRows : Rows := #[
  4522867545105641319316485353, 6082477043417931429425618234, 12164954086835862858851236468, 3587101846118267253251005625, 7174203692236534506502011250,
  11697071237342175825818496604, 2375007252102302487296931217, 2772755985083548360710364850, 5545511970167096721420729700, 11091023940334193442841459400,
  1571987351473498761776665681, 3143974702946997523553331362, 5344756995009895790040663316, 10689513990019791580081326632, 1498509284286487112753650417,
  2997018568572974225507300834, 5994037137145948451014601668, 10652774956426285755569819000, 1916810383409621070811547185, 3194683972349368451352578642,
  5750431150228863212434641556, 10861925505987852734598767384, 1395407950349078352919560769, 2790815900698156705839121538, 5581631801396313411678243076,
  10077946308076676993307938888, 348851987587269588229890192, 697703975174539176459780384, 19807040628566084398385987583, 13204693752377389598923991722,
  3961408125713216879677197516, 2640938750475477919784798344, 15146560480668182187001049328, 10097706987112121458000699552, 233024007394895110569246912,
  155349338263263407046164608, 464454299057729385013447681, 774090498429548975022412802, 1393362897173188155040343044, 2631907694660466515076203528,
  5108997289635023235147924496, 10063176479584136675291366432, 164494230916279157192262720, 174170362146648519380042880, 193522624607387243755603200,
  232227149528864692506723840, 8506361404547417004153241600, 17012722809094834008306483200, 14218404989623583618226978816, 8629769350681082838067970048,
  17259538701362165676135940096, 14712036774158246953885892608, 9617032919750409509385797632, 19234065839500819018771595264, 18661091050435553639157202944,
  17515141472305022879928418304, 15223242316043961361470849024, 10639444003521838324555710464, 1471847378477592250725433344, 2943694756955184501450866688,
  5887389513910369002901733376, 11774779027820738005803466752, 3742517427075391613220945920, 7485034854150783226441891840, 14970069708301566452883783680,
  10133098788037048507381579776, 459156947508012616377171968, 918313895016025232754343936, 1836627790032050465508687872, 3673255580064100931017375744,
  7346511160128201862034751488, 14693022320256403724069502976, 9579004011946723049753018368, 19158008023893446099506036736, 18508975419220807800626085888,
  17210910209875531202866184192, 14614779791184978007346380800, 9422518953803871616306774016, 18845037907607743232613548032, 17883035186649402066841108480,
  15959029744732719735296229376, 12111018860899355072206471168, 4414997093232625746026954752, 8829994186465251492053909504, 17659988372930502984107819008,
  15512936117294921569829650432, 11218831606023758741273313280, 2630622583481433084160638976, 5261245166962866168321277952, 10522490333925732336642555904,
  1237940039285380274899124224, 2475880078570760549798248448, 4951760157141521099596496896, 9903520314283042199192993792
]

def pivotPlan : List (Nat × Nat) := [(0,68992386120), (1,138253207696), (2,276237979936), (39,209697304307), (40,968341572934), (5,2694183597127), (6,6412706943493), (7,8933076209153), (8,32894590387398), (45,23868674275651), (10,3553683770332), (13,36217589780486), (36,39774644948927), (27,38174029760473), (41,45394442256556), (32,28125648736666), (16,57784878106271), (17,2944896155546), (18,26855502614836), (29,40233497479465), (23,63325857752139), (21,43794967837763), (41,49772077639928), (40,44118514363532), (24,39439456061594), (29,57239518165508), (41,40428931957683), (38,22030002938222), (28,16961366171153), (34,19518757328167), (32,1497866275022), (35,7315621878293), (32,4332632213704), (42,1102628887786), (34,41830939072104), (35,31778807214678), (36,25308490364629), (37,18234378324895), (42,2980142234996), (39,26519365257419), (40,46782133097314), (45,8883627970650), (42,37077229872052), (45,7849086826654), (45,10385594273432), (45,20771188546864), (46,5095308468881), (47,10190616937762), (48,20381233875524), (49,40762467751048), (50,81524935502096), (51,163049871004192), (52,326099742008384), (53,652199484016768), (54,1304398968033536), (55,2608797936067072), (56,5217595872134144), (57,10435191744268288), (58,20870383488536576), (59,41740766977073152), (60,83481533954146304), (61,166963067908292608), (62,333926135816585216), (63,667852271633170432), (64,1335704543266340864), (65,2671409086532681728), (66,5342818173065363456), (67,10685636346130726912), (68,21371272692261453824), (69,42742545384522907648), (70,85485090769045815296), (71,170970181538091630592), (72,341940363076183261184), (73,683880726152366522368), (74,1367761452304733044736), (75,2735522904609466089472), (76,5471045809218932178944), (77,10942091618437864357888), (78,21884183236875728715776), (79,43768366473751457431552), (80,87536732947502914863104), (81,175073465895005829726208), (82,350146931790011659452416), (83,700293863580023318904832), (84,1400587727160046637809664), (85,2801175454320093275619328), (86,5602350908640186551238656), (87,11204701817280373102477312), (88,22409403634560746204954624), (89,44818807269121492409909248), (90,89637614538242984819818496), (91,179275229076485969639636992), (92,358550458152971939279273984), (93,717100916305943878558547968)]

private def reversePivot (row : Nat × Nat) (i : Nat) : List (Wire × Wire) :=
  (if row.1 = i then [] else [(i,row.1),(row.1,i),(i,row.1)]) ++
    (CRTBarrel20.selected 94 row.2).map (fun q => (i,q))

def outerOps : List (Wire × Wire) :=
  (pivotPlan.zipIdx.flatMap (fun (row,i) => reversePivot row i)).reverse

abbrev BasisCertificate : Prop := applyOps outerOps (units 94) = outerRows

abbrev BasisBounds : Prop :=
  ∀ pair ∈ outerOps, pair.1 < 94 ∧ pair.2 < 94 ∧ pair.1 ≠ pair.2

private abbrev shift (slot : Fin 22) : Nat := slot.val - 1
private abbrev dim (slot : Fin 22) : Nat := 94 - shift slot

def logical (mirror : Bool) : Program :=
  cnotProgram outerOps ++ (middle mirror ++ (cnotProgram outerOps).reverse)

abbrev j305 : Fin 10 := ⟨7, by decide⟩

structure Admitted (mirror : Bool) (slot : Fin 22) (v : Nat) (s : State) : Prop where
  small : v < 2 ^ (94 - (slot.val - 1))
  bank : HighBankBarrel.holds (Shadow20.bankW20 305) 94 (v <<< entryShift mirror slot.val) s
  tags : ∀ k < 21, s.basis (Shadow20.tagsP20.getD k 0) = decide (slot.val = k + 1)
  scratch : ∀ k < 10, s.basis (Shadow20.poolW20 305 (22 + k)) = false

abbrev Scope (mirror : Bool) : Prop := wires (logical mirror) ⊆ Finset.range 125

def physical (mirror : Bool) : Program := renameProgram (Shadow20.place20 305) (logical mirror)

private def packedRowsWord : Nat := 0x2000000000000000000000000000000000001000000000000000000000000000000000000800000000000000000000000000000000000400000000000000000000000000000000002200000000000000000000000000000000001100000000000000000000000000000000000880000000000000000000000000000000002440000000000000000000000000000000003220000000000000000000000000000000003910000000000000000000000000000000001c88000000000000000000000000000000000e440000000000000000000000000000000027220000000000000000000000000000000033910000000000000000000000000000000039c8800000000000000000000000000000003ce4400000000000000000000000000000001e72200000000000000000000000000000002f3910000000000000000000000000000000379c880000000000000000000000000000003bce440000000000000000000000000000003de7220000000000000000000000000000001ef3910000000000000000000000000000002f79c880000000000000000000000000000017bce44000000000000000000000000000000bde7220000000000000000000000000000005ef3910000000000000000000000000000002f79c880000000000000000000000000000017bce44000000000000000000000000000020bde7220000000000000000000000000000305ef3910000000000000000000000000000182f79c880000000000000000000000000000c17bce44000000000000000000000000000260bde7220000000000000000000000000001305ef3910000000000000000000000000000982f79c880000000000000000000000000004c17bce44000000000000000000000000002260bde7220000000000000000000000000031305ef3910000000000000000000000000038982f79c8800000000000000000000000003c4c17bce4400000000000000000000000003e260bde72200000000000000000000000001f1305ef39100000000000000000000000002f8982f79c8800000000000000000000000037c4c17bce440000000000000000000000001be260bde7220000000000000000000000002df1305ef39100000000000000000000000036f8982f79c88000000000000000000000001b7c4c17bce440000000000000000000000000c0180300600c018030060000000000000000a0140280500a01402805000000000000000090120240480901202404800000000000000088110220440881102204400000000000002084108210420841082104200000000000001082104208410821042084100000000000000881102204408811022044080000000000000480901202404809012024040000000000000280500a0140280500a014020000000000000180300600c0180300600c0100000000000000808080808080808080808000000000000000c0c0c0c0c0c0c0c0c0c0c000000000000020a0a0a0a0a0a0a0a0a0a0a000000000000030f0f0f0f0f0f0f0f0f0f0f00000000000000888888888888888888888880000000000000ccccccccccccccccccccccc0000000000002aaaaaaaaaaaaaaaaaaaaaaa0000000000003fffffffffffffffffffffff0000000000000241209048241209048241200000000000000120904824120904824120900000000000002090482412090482412090480000000000001209048241209048241209040000000000000904824120904824120904820000000000000482412090482412090482410000000000002318c6318c6318c6318c63180000000000001294a5294a5294a5294a52940000000000000a5294a5294a5294a5294a5200000000000006318c6318c6318c6318c631000000000000226bc4d789af135e26bc4d78000000000000135e26bc4d789af135e26bc400000000000009af135e26bc4d789af135e200000000000004d789af135e26bc4d789af1000000000000228a28a28a28a28a28a28a280000000000001145145145145145145145140000000000000a28a28a28a28a28a28a28a200000000000005145145145145145145145100000000000023d647ac8f591eb23d647ac800000000000011eb23d647ac8f591eb23d6400000000000008f591eb23d647ac8f591eb200000000000007ac8f591eb23d647ac8f59100000000000025cb972e5cb972e5cb972e5c000000000000172e5cb972e5cb972e5cb9720000000000000b972e5cb972e5cb972e5cb9000000000000274e9d3a74e9d3a74e9d3a7400000000000013a74e9d3a74e9d3a74e9d3a0000000000000e9d3a74e9d3a74e9d3a74e9

set_option maxRecDepth 5000 in
private theorem pivot_bounds : ∀ v ∈ pivotPlan.zipIdx,
    v.1.1 < 94 ∧ v.2 < 94 ∧ v.1.2.testBit v.2 = false := by
  decide +kernel

namespace PackedBasis
open CRTBarrel20.Packed20

def steps (n : Nat) (v : (Nat × Nat) × Nat) : List ((Nat × Nat) × Nat) :=
  let ((j,mask),i) := v
  [((n,mask),i)] ++ (if i = j then [] else [((i,0),j),((j,0),i),((i,0),j)])

private def emit (n : Nat) (v : (Nat × Nat) × Nat) : List (Wire × Wire) :=
  (CRTBarrel20.elimStep n v.2 v.1).reverse

private def rowSteps : List ((Nat × Nat) × Nat) := pivotPlan.zipIdx.reverse.flatMap (steps 94)

private theorem emit_pivot (j mask i : Nat) (hj : j < 94) (hi : i < 94) :
    (steps 94 ((j,mask),i)).flatMap (emit 94) = (reversePivot (j,mask) i).reverse := by
  by_cases h : i = j
  · subst j; simp [steps,emit,reversePivot,CRTBarrel20.elimStep,CRTBarrel20.selected]
  · simp [steps,emit,reversePivot,CRTBarrel20.elimStep,CRTBarrel20.selected,h,Ne.symm h,hj,hi,List.append_assoc]

private theorem emit_rows : rowSteps.flatMap (emit 94) = outerOps := by
  have fold (xs : List ((Nat × Nat) × Nat)) (bounds : ∀ v ∈ xs, v.1.1 < 94 ∧ v.2 < 94) :
      (xs.flatMap (steps 94)).flatMap (emit 94) = xs.flatMap (fun (row,i) => (reversePivot row i).reverse) := by
    induction xs with
    | nil => rfl
    | cons v tail ih =>
      obtain ⟨⟨j,mask⟩,i⟩ := v
      obtain ⟨hj,hi⟩ := bounds ((j,mask),i) (List.mem_cons_self ..)
      rw [List.flatMap_cons,List.flatMap_append,List.flatMap_cons,emit_pivot j mask i hj hi]
      rw [ih (fun v hv => bounds v (List.mem_cons_of_mem _ hv))]
  unfold rowSteps outerOps
  rw [fold _ (fun v hv => ⟨(pivot_bounds v (List.mem_reverse.mp hv)).1,(pivot_bounds v (List.mem_reverse.mp hv)).2.1⟩)]
  exact (List.reverse_flatMap ..).symm

private theorem coordinates_steps (n : Nat) (xs : List ((Nat × Nat) × Nat))
    (good : ∀ v ∈ xs, v.2 < n ∧ v.1.2.testBit v.2 = false)
    (target : CRTBarrel20.Matrix20.Rows) (size : target.size = n) (narrow : n ≤ width) (word : Nat)
    (receipt : xs.foldl (quickStep n) (identityWord width n) = word)
    (rows : ∀ j : Fin n, digit width word j.val = CRTBarrel20.Matrix20.read target j.val) :
    CRTBarrel20.Matrix20.applyOps (xs.flatMap (emit n)) (CRTBarrel20.Matrix20.units n) = target := by
  have carry (xs : List ((Nat × Nat) × Nat)) (x : Nat) (r : CRTBarrel20.Matrix20.Rows)
      (size : r.size = n) (agree : Matches x r)
      (good : ∀ v ∈ xs, v.2 < n ∧ v.1.2.testBit v.2 = false) :
      Matches (xs.foldl (quickStep n) x) (CRTBarrel20.Matrix20.applyOps (xs.flatMap (emit n)) r) := by
    induction xs generalizing x r with
    | nil => exact agree
    | cons v xs ih =>
      obtain ⟨⟨donor,mask⟩,i⟩ := v
      have use := good ((donor,mask),i) (by simp)
      rw [List.foldl_cons,List.flatMap_cons]
      unfold CRTBarrel20.Matrix20.applyOps
      rw [List.foldl_append]
      change Matches (xs.foldl _ _) (CRTBarrel20.Matrix20.applyOps _
        (CRTBarrel20.Matrix20.applyOps (CRTBarrel20.elimStep n i (donor,mask)).reverse r))
      rw [CRTBarrel20.Packed20.backward_row n i donor mask r size use.2]
      apply ih _ _ ((pivotBack_size ..).trans size) _ (fun v hv => good v (List.mem_cons_of_mem _ hv))
      rw [CRTBarrel20.Packed20.quickStep_eq]
      exact matches_step n x r ((donor,mask),i) size use.1 agree
  have base : Matches (identityWord width n) (CRTBarrel20.Matrix20.units n) := by
    intro q hq
    have sq : q < n := by simpa [CRTBarrel20.Matrix20.units] using hq
    simpa [CRTBarrel20.Matrix20.units,CRTBarrel20.Matrix20.read,sq,identityWord] using
      (digit_units width n 0 q (by simpa using narrow) sq).symm
  have matched := carry xs (identityWord width n) (CRTBarrel20.Matrix20.units n)
    (by simp [CRTBarrel20.Matrix20.units]) base good
  rw [receipt] at matched
  have os : (CRTBarrel20.Matrix20.applyOps (xs.flatMap (emit n)) (CRTBarrel20.Matrix20.units n)).size = n := by
    simp [CRTBarrel20.Matrix20.units]
  apply Array.ext (os.trans size.symm)
  intro q ho ht
  have eq := (matched q ho).trans (rows ⟨q,os ▸ ho⟩)
  simpa only [CRTBarrel20.Matrix20.read,Array.getElem?_eq_getElem ho,Array.getElem?_eq_getElem ht,
    Option.getD_some] using eq

set_option maxRecDepth 5000 in
private theorem step_shape : ∀ v ∈ rowSteps, v.2 < 94 ∧ v.1.2.testBit v.2 = false := by
  decide +kernel

set_option maxRecDepth 8000 in
private theorem packed_receipt : rowSteps.foldl (quickStep 94) (identityWord width 94) = packedRowsWord := by
  decide +kernel

set_option maxRecDepth 8000 in
private theorem packed_digits : ∀ q : Fin 94,
    digit width packedRowsWord q.val = CRTBarrel20.Matrix20.read outerRows q.val := by
  decide +kernel

end PackedBasis

theorem basis_certificate : CRTBarrel20.Matrix20.applyOps outerOps (CRTBarrel20.Matrix20.units 94) = outerRows := by
  have proved := PackedBasis.coordinates_steps 94 PackedBasis.rowSteps PackedBasis.step_shape outerRows
    (by rfl) (by decide) packedRowsWord PackedBasis.packed_receipt PackedBasis.packed_digits
  rw [PackedBasis.emit_rows] at proved
  exact proved

theorem basis_bounds : ∀ pair ∈ outerOps, pair.1 < 94 ∧ pair.2 < 94 ∧ pair.1 ≠ pair.2 := by
  intro pair hp
  obtain ⟨⟨⟨j,mask⟩,i⟩,listed,step⟩ := List.mem_flatMap.mp (List.mem_reverse.mp hp)
  have ⟨hj,hi,clear⟩ := pivot_bounds _ listed
  change pair ∈ (if j = i then [] else [(i,j),(j,i),(i,j)]) ++
    (CRTBarrel20.selected 94 mask).map (fun q => (i,q)) at step
  rcases List.mem_append.mp step with swap | spill
  · by_cases same : j = i
    · simp [same] at swap
    · simp only [if_neg same, List.mem_cons, List.not_mem_nil, or_false] at swap
      rcases swap with rfl | rfl | rfl
      · exact ⟨hi,hj,Ne.symm same⟩
      · exact ⟨hj,hi,same⟩
      · exact ⟨hi,hj,Ne.symm same⟩
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp spill
    change q ∈ (List.range 94).filter mask.testBit at hq
    obtain ⟨within,bit⟩ := List.mem_filter.mp hq
    refine ⟨hi,List.mem_range.mp within,?_⟩
    intro eq; change i = q at eq; subst q
    change mask.testBit i = false at clear; simp [clear] at bit


private theorem factors_used : ∀ pair ∈ factors, UsedField20 pair.1 := by
  intro pair hp
  unfold UsedField20
  simp only [factors, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem factors_extent : extent20 factors = 46 := by decide +kernel
private theorem prefix_table : CRTBarrel20.Packed20.residueTable 94 outerRows 0 factors = true := by decide +kernel
private theorem taps_ne : ∀ i : Fin 20, carryTaps 46 carryMasks i.val ≠ [] := by decide +kernel

private theorem parity_cert : ∀ i : Fin 20,
    (carryTaps 46 carryMasks i.val).foldr (fun q z => Matrix20.read outerRows q ^^^ z) 0 =
      carryParityRows.getD i.val 0 := by
  decide +kernel

private theorem quot_zero_cert : ∀ (slot : Fin 22) (i : Fin 48),
    dim slot - 46 ≤ i.val →
      CRTBarrel20.clipShift (dim slot) 0 (Matrix20.read outerRows (46 + i.val)) = 0 := by
  decide +kernel

private theorem quot_carry_cert : ∀ (slot : Fin 22) (i : Fin 20),
    CRTBarrel20.clipShift (dim slot) (slot.val - 1) (Matrix20.read outerRows (46 + i.val)) =
      (if slot.val - 1 ≤ i.val then
        CRTBarrel20.clipShift (dim slot) 0 (Matrix20.read outerRows (46 + (i.val - (slot.val - 1))))
      else 0) ^^^
      (if i.val < slot.val - 1 then
        CRTBarrel20.clipShift (dim slot) (slot.val - 1) (carryParityRows.getD i.val 0)
      else 0) := by
  decide +kernel

private theorem quot_high_cert : ∀ (slot : Fin 22) (i : Fin 28),
    CRTBarrel20.clipShift (dim slot) (slot.val - 1) (Matrix20.read outerRows (46 + 20 + i.val)) =
      CRTBarrel20.clipShift (dim slot) 0 (Matrix20.read outerRows (46 + (20 + i.val - (slot.val - 1)))) := by
  decide +kernel

theorem logical_run (slot : Fin 22) (mirror : Bool) (x : Nat → Bool) (ph : Bool) (t : List Bool) :
    run (logical mirror) t
      (frame20 (plain20 94 (dim slot) (entryShift mirror slot.val)) x (dim slot) slot.val ph) =
    frame20 (plain20 94 (dim slot) (exitShift mirror slot.val)) x (dim slot) slot.val ph := by
  exact TwoLevel20.run_twoLevel 94 46 (by decide) (by decide) outerRows (by rfl)
    factors factors_extent factors_used prefix_table outerOps basis_certificate basis_bounds
    carryMasks carryParityRows dim (fun s => ⟨by unfold dim shift; omega, Nat.le_refl _⟩)
    taps_ne parity_cert quot_zero_cert quot_carry_cert quot_high_cert
    Inner.logical Inner.logical_scope
    (fun s b y ph t => by
      have hdeq : dim s - 46 = 48 - (s.val - 1) := by unfold dim shift; omega
      rw [hdeq]; exact Inner.logical_run s b y ph t)
    slot mirror x ph t

def bounds (mir : Bool) : CRTBarrel20.Count :=
  if mir then ⟨207, 28, 11505⟩ else ⟨207, 28, 11505⟩

theorem width_at_start : Shadow20.liveW20 305 = 94 := by decide +kernel

private theorem basis_fits : Fits (· < 125) (cnotProgram outerOps) := by
  intro instr h
  obtain ⟨⟨a,b⟩, mem, rfl⟩ := List.mem_map.mp h
  obtain ⟨ha, hb, sep⟩ := basis_bounds (a,b) mem
  refine ⟨sep, ?_⟩
  intro q hq
  simp only [Instr.wires, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl <;> (unfold Wire at *; omega)

private theorem inner_fits (mir : Bool) :
    Fits (· < 125) (renameProgram (· + 46) (Inner.logical mir)) :=
  CRTBarrel20.fits_rename (Inner.program_fits mir)
    (fun _ hq => by unfold Wire at *; omega)
    (fun _ _ _ _ h => Nat.add_right_cancel h)

private theorem carry_fits (mir : Bool) :
    Fits (· < 125) (carryProgram 94 46 20 123 carryMasks mir) :=
  TwoLevel20.fits_of_placement
    (CRTBarrel.Placement.carryProgram_fits 94 46 20 123 125 carryMasks mir
      (by decide) (by decide) (by decide) taps_ne)

theorem program_fits (mir : Bool) : Fits (· < 125) (logical mir) := by
  have b := basis_fits
  have rv := CRTBarrel20.fits_reverse b
  have inn := inner_fits mir
  have c := carry_fits mir
  have f := CRTBarrel20.fitsComponents 94 mir 0 factors (by decide +kernel) factors_used
  cases mir
  · exact CRTBarrel20.fits_append b (CRTBarrel20.fits_append (CRTBarrel20.fits_append f (CRTBarrel20.fits_append inn c)) rv)
  · exact CRTBarrel20.fits_append b (CRTBarrel20.fits_append (CRTBarrel20.fits_append c (CRTBarrel20.fits_append inn f)) rv)

theorem logical_scope (mirror : Bool) : Scope mirror :=
  fun q hq => Finset.mem_range.mpr (CRTBarrel20.support (program_fits mirror) q hq)

private theorem carry_price (mir : Bool) :
    count (carryProgram 94 46 20 123 carryMasks mir) = ⟨20, 0, 1308⟩ := by
  rw [TwoLevel20.carryProgram_count20]
  have hc : carrySlotsCalc 46 20 carryMasks = 1308 := by decide +kernel
  rw [hc]

attribute [local irreducible] count components20 outerOps in
theorem costs (mir : Bool) : count (logical mir) = bounds mir := by
  have len : outerOps.length = 1712 := by decide +kernel
  have bp : count (cnotProgram outerOps) = ⟨0, 0, 1712⟩ :=
    (CRTBarrel20.count_map_cx Prod.fst Prod.snd outerOps).trans (congrArg (fun k => (⟨0, 0, k⟩ : CRTBarrel20.Count)) len)
  have brp : count (cnotProgram outerOps).reverse = ⟨0, 0, 1712⟩ :=
    (CRTBarrel20.count_map_cx_rev Prod.fst Prod.snd outerOps).trans (congrArg (fun k => (⟨0, 0, k⟩ : CRTBarrel20.Count)) len)
  have fp := CRTBarrel20.residueFieldPrice 94 mir factors factors_used
  have inr : count (renameProgram (· + 46) (Inner.logical mir)) = count (Inner.logical mir) :=
    CRTBarrel20.count_rename (· + 46) _
  have inc := Inner.inner_cost mir
  have cp := carry_price mir
  cases mir
  · unfold logical middle twoLevelMiddle
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [count_append, count_append, count_append, count_append, bp, brp, fp, inr, inc, cp]
    decide +kernel
  · unfold logical middle twoLevelMiddle
    simp only [↓reduceIte]
    rw [count_append, count_append, count_append, count_append, bp, brp, fp, inr, inc, cp]
    decide +kernel

private theorem bank_place : ∀ i : Fin 94, Shadow20.place20 305 i.val = Shadow20.bankW20 305 i.val := by
  decide +kernel

private theorem tag_place : ∀ i : Fin 21, Shadow20.place20 305 (94 + i.val) = Shadow20.tagsP20.getD i.val 0 := by
  decide +kernel

private theorem scratch_place : ∀ i : Fin 10,
    Shadow20.place20 305 (115 + i.val) = Shadow20.poolW20 305 (22 + i.val) := by
  decide +kernel

theorem placed_exact (mir : Bool) (slot : Fin 22) (v : Nat) (s : State) (tape : List Bool)
    (h : Admitted mir slot v s) :
    HighBankBarrel.Result (Shadow20.bankW20 305) 94 (v <<< exitShift mir slot.val) s
      (run (physical mir) tape s) := by
  let f := Shadow20.place20 305
  let pool : Finset Wire := Finset.range 125
  have inj : ∀ a ∈ pool, ∀ b ∈ pool, f a = f b → a = b :=
    fun a ha b hb => placement_inj a b (Finset.mem_range.mp ha) (Finset.mem_range.mp hb)
  have bankBit (k i : Nat) (ik : i < 94) :
      (frame20 (plain20 94 (dim slot) k) v.testBit (dim slot) slot.val s.phase).basis i = (v <<< k).testBit i := by
    simpa only [frame20, Matrix20.basis, plain20_size, if_pos ik] using plain20_bits 94 _ k v i h.small ik
  have other (k q : Nat) (above : 94 ≤ q) (high : q < 125) :
      (frame20 (plain20 94 (dim slot) k) v.testBit (dim slot) slot.val s.phase).basis q = s.basis (f q) := by
    simp only [frame20, Matrix20.basis, plain20_size, if_neg (Nat.not_lt_of_ge above)]
    by_cases tag : q < 115
    · have pos : q - 94 < 21 := by omega
      have hf : f q = Shadow20.tagsP20.getD (q - 94) 0 := by
        simpa only [f, show 94 + (q - 94) = q by omega] using tag_place ⟨q - 94, pos⟩
      rw [hf, h.tags _ pos]
      simp [flags20, above, show q < 94 + 21 by exact tag]
    · have pos : q - 115 < 10 := by omega
      have hf : f q = Shadow20.poolW20 305 (22 + (q - 115)) := by
        simpa only [f, show 115 + (q - 115) = q by omega] using scratch_place ⟨q - 115, pos⟩
      rw [hf, h.scratch _ pos]
      simp [flags20, show ¬ q < 94 + 21 from tag]
  let before := entryShift mir slot.val
  let after := exitShift mir slot.val
  let beforeFrame := frame20 (plain20 94 (dim slot) before) v.testBit (dim slot) slot.val s.phase
  let afterFrame := frame20 (plain20 94 (dim slot) after) v.testBit (dim slot) slot.val s.phase
  let out := run (physical mir) tape s
  have placeBank (q : Nat) (low : q < 94) : f q = Shadow20.bankW20 305 q := bank_place ⟨q, low⟩
  have agrees : ∀ q ∈ pool, beforeFrame.basis q = s.basis (f q) := by
    intro q hq
    by_cases low : q < 94
    · rw [placeBank q low]
      exact Eq.trans (bankBit before q low) (h.bank q low).symm
    · exact other before q (Nat.le_of_not_lt low) (Finset.mem_range.mp hq)
  have moved : out.phase = afterFrame.phase ∧ ∀ q ∈ pool, out.basis (f q) = afterFrame.basis q := by
    have result := run_rename_pool f pool inj (logical mir) (logical_scope mir) tape beforeFrame s rfl agrees
    rw [logical_run slot mir v.testBit s.phase tape] at result
    exact result
  refine ⟨?_, moved.1, ?_⟩
  · intro i low
    have within : i ∈ pool := Finset.mem_range.mpr (by omega)
    have bit : out.basis (f i) = (v <<< after).testBit i := Eq.trans (moved.2 i within) (bankBit after i low)
    rwa [placeBank i low] at bit
  · intro q free
    by_cases hit : q ∈ pool.image f
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hit
      have above : 94 ≤ a := by
        by_contra! low; exact free a low (placeBank a low)
      exact Eq.trans (moved.2 a ha) (other after a above (Finset.mem_range.mp ha))
    · exact run_rename_pool_outside f pool (logical mir) (logical_scope mir) tape s q hit

end ECDSAAdd.Entrant.StairPacket.LateResidue305.Caller

namespace ECDSAAdd.Entrant.StairPacket.LateResidue325
open ECDSAAdd CRTBarrel20 CRTBarrel20.Matrix20 CRTResidueEarlyLogic

namespace Inner

def factors : List (Nat × Nat) := [(11,1), (13,1), (19,1), (21,1), (25,1), (31,1), (73,1), (257,1), (2047,1)]

def carryMasks : List Nat := [36882827052314, 3425904904764]

def carryParityRows : List Nat := [70368744177665, 140737488355330]

def outerRows : Rows := #[
  183956087141609, 257095254318394, 232715531926132, 252662577519801, 223850178328946,
  126331288759900, 67501766014353, 78806464929458, 157612929858916, 33750883007176,
  75953565144145, 151907130288290, 89357135463700, 178714270927400, 42590195456753,
  85180390913506, 170360781827012, 21295097728376, 54479027750449, 90798379584082,
  163437083251348, 27239513875224, 39659879301697, 79319758603394, 158639517206788,
  4957484912712, 9914969825424, 19829939650848, 281474976710655, 187649984473770,
  225179981368524, 150119987579016, 264917625139440, 176611750092960, 211934100111552,
  141289400074368, 26401170263041, 44001950438402, 79203510789124, 149606631490568,
  8937896182800, 9075402277920, 9350414468160, 9900438848640, 11000487609600,
  13200585131520, 70368744177664, 140737488355328
]

def pivotPlan : List (Nat × Nat) := [(0,68992386120), (1,138253207696), (2,276237979936), (39,209697304307), (40,968341572934), (5,2694183597127), (6,6412706943493), (7,8933076209153), (8,32894590387398), (45,23868674275651), (10,3553683770332), (31,36215442305030), (12,5275579295673), (13,42212221800544), (17,47593465381036), (15,57554310277456), (19,34940107376179), (25,39885716099050), (24,66316478811787), (19,10288009261539), (20,54127544489222), (21,47131809978889), (22,25039290376481), (45,30537101493393), (37,42706674778716), (37,12658551848742), (29,63488481496561), (27,24393886939211), (40,17966439704195), (44,44622597070709), (30,37905553229750), (42,55977819819754), (32,53894079126809), (33,17993730948076), (34,62103677517200), (36,5643359173291), (36,62427431995789), (37,3310492751041), (39,64956158242761), (40,20017449018573), (40,35390009132391), (41,24069843431442), (42,19485043827636), (44,7849086826654), (44,10385594273432), (45,20468912676607), (46,5095308468881), (47,10190616937762)]

private def reversePivot (row : Nat × Nat) (i : Nat) : List (Wire × Wire) :=
  (if row.1 = i then [] else [(i,row.1),(row.1,i),(i,row.1)]) ++
    (CRTBarrel20.selected 48 row.2).map (fun q => (i,q))

def outerOps : List (Wire × Wire) :=
  (pivotPlan.zipIdx.flatMap (fun (row,i) => reversePivot row i)).reverse

private def packedRowsWord : Nat := 0x8000000000000000000000000000000000004000000000000000000000000000000000000c01803006000000000000000000000000000a0140280500000000000000000000000000090120240480000000000000000000000000088110220440000000000000000000000000084108210420000000000000000000000000082104208410000000000000000000000000881102204408000000000000000000000000480901202404000000000000000000000000280500a01402000000000000000000000000180300600c01000000000000000000000000808080808080000000000000000000000000c0c0c0c0c0c0000000000000000000000000a0a0a0a0a0a0000000000000000000000000f0f0f0f0f0f0000000000000000000000000888888888888000000000000000000000000cccccccccccc000000000000000000000000aaaaaaaaaaaa000000000000000000000000ffffffffffff00000000000000000000000012090482412000000000000000000000000009048241209000000000000000000000000004824120904800000000000000000000000090482412090400000000000000000000000048241209048200000000000000000000000024120904824100000000000000000000000018c6318c631800000000000000000000000094a5294a52940000000000000000000000005294a5294a52000000000000000000000000318c6318c631000000000000000000000000135e26bc4d780000000000000000000000009af135e26bc40000000000000000000000004d789af135e200000000000000000000000026bc4d789af1000000000000000000000000a28a28a28a280000000000000000000000005145145145140000000000000000000000008a28a28a28a20000000000000000000000004514514514510000000000000000000000001eb23d647ac80000000000000000000000008f591eb23d6400000000000000000000000047ac8f591eb20000000000000000000000003d647ac8f59100000000000000000000000072e5cb972e5c000000000000000000000000cb972e5cb972000000000000000000000000e5cb972e5cb9000000000000000000000000d3a74e9d3a74000000000000000000000000e9d3a74e9d3a000000000000000000000000a74e9d3a74e9

set_option maxRecDepth 5000 in
private theorem pivot_bounds : ∀ v ∈ pivotPlan.zipIdx,
    v.1.1 < 48 ∧ v.2 < 48 ∧ v.1.2.testBit v.2 = false := by
  decide +kernel

namespace PackedBasis
open CRTBarrel20.Packed20

def steps (n : Nat) (v : (Nat × Nat) × Nat) : List ((Nat × Nat) × Nat) :=
  let ((j,mask),i) := v
  [((n,mask),i)] ++ (if i = j then [] else [((i,0),j),((j,0),i),((i,0),j)])

private def emit (n : Nat) (v : (Nat × Nat) × Nat) : List (Wire × Wire) :=
  (CRTBarrel20.elimStep n v.2 v.1).reverse

private def rowSteps : List ((Nat × Nat) × Nat) := pivotPlan.zipIdx.reverse.flatMap (steps 48)

private theorem emit_pivot (j mask i : Nat) (hj : j < 48) (hi : i < 48) :
    (steps 48 ((j,mask),i)).flatMap (emit 48) = (reversePivot (j,mask) i).reverse := by
  by_cases h : i = j
  · subst j; simp [steps,emit,reversePivot,CRTBarrel20.elimStep,CRTBarrel20.selected]
  · simp [steps,emit,reversePivot,CRTBarrel20.elimStep,CRTBarrel20.selected,h,Ne.symm h,hj,hi,List.append_assoc]

private theorem emit_rows : rowSteps.flatMap (emit 48) = outerOps := by
  have fold (xs : List ((Nat × Nat) × Nat)) (bounds : ∀ v ∈ xs, v.1.1 < 48 ∧ v.2 < 48) :
      (xs.flatMap (steps 48)).flatMap (emit 48) = xs.flatMap (fun (row,i) => (reversePivot row i).reverse) := by
    induction xs with
    | nil => rfl
    | cons v tail ih =>
      obtain ⟨⟨j,mask⟩,i⟩ := v
      obtain ⟨hj,hi⟩ := bounds ((j,mask),i) (List.mem_cons_self ..)
      rw [List.flatMap_cons,List.flatMap_append,List.flatMap_cons,emit_pivot j mask i hj hi]
      rw [ih (fun v hv => bounds v (List.mem_cons_of_mem _ hv))]
  unfold rowSteps outerOps
  rw [fold _ (fun v hv => ⟨(pivot_bounds v (List.mem_reverse.mp hv)).1,(pivot_bounds v (List.mem_reverse.mp hv)).2.1⟩)]
  exact (List.reverse_flatMap ..).symm

private theorem coordinates_steps (n : Nat) (xs : List ((Nat × Nat) × Nat))
    (good : ∀ v ∈ xs, v.2 < n ∧ v.1.2.testBit v.2 = false)
    (target : CRTBarrel20.Matrix20.Rows) (size : target.size = n) (narrow : n ≤ width) (word : Nat)
    (receipt : xs.foldl (quickStep n) (identityWord width n) = word)
    (rows : ∀ j : Fin n, digit width word j.val = CRTBarrel20.Matrix20.read target j.val) :
    CRTBarrel20.Matrix20.applyOps (xs.flatMap (emit n)) (CRTBarrel20.Matrix20.units n) = target := by
  have carry (xs : List ((Nat × Nat) × Nat)) (x : Nat) (r : CRTBarrel20.Matrix20.Rows)
      (size : r.size = n) (agree : Matches x r)
      (good : ∀ v ∈ xs, v.2 < n ∧ v.1.2.testBit v.2 = false) :
      Matches (xs.foldl (quickStep n) x) (CRTBarrel20.Matrix20.applyOps (xs.flatMap (emit n)) r) := by
    induction xs generalizing x r with
    | nil => exact agree
    | cons v xs ih =>
      obtain ⟨⟨donor,mask⟩,i⟩ := v
      have use := good ((donor,mask),i) (by simp)
      rw [List.foldl_cons,List.flatMap_cons]
      unfold CRTBarrel20.Matrix20.applyOps
      rw [List.foldl_append]
      change Matches (xs.foldl _ _) (CRTBarrel20.Matrix20.applyOps _
        (CRTBarrel20.Matrix20.applyOps (CRTBarrel20.elimStep n i (donor,mask)).reverse r))
      rw [CRTBarrel20.Packed20.backward_row n i donor mask r size use.2]
      apply ih _ _ ((pivotBack_size ..).trans size) _ (fun v hv => good v (List.mem_cons_of_mem _ hv))
      rw [CRTBarrel20.Packed20.quickStep_eq]
      exact matches_step n x r ((donor,mask),i) size use.1 agree
  have base : Matches (identityWord width n) (CRTBarrel20.Matrix20.units n) := by
    intro q hq
    have sq : q < n := by simpa [CRTBarrel20.Matrix20.units] using hq
    simpa [CRTBarrel20.Matrix20.units,CRTBarrel20.Matrix20.read,sq,identityWord] using
      (digit_units width n 0 q (by simpa using narrow) sq).symm
  have matched := carry xs (identityWord width n) (CRTBarrel20.Matrix20.units n)
    (by simp [CRTBarrel20.Matrix20.units]) base good
  rw [receipt] at matched
  have os : (CRTBarrel20.Matrix20.applyOps (xs.flatMap (emit n)) (CRTBarrel20.Matrix20.units n)).size = n := by
    simp [CRTBarrel20.Matrix20.units]
  apply Array.ext (os.trans size.symm)
  intro q ho ht
  have eq := (matched q ho).trans (rows ⟨q,os ▸ ho⟩)
  simpa only [CRTBarrel20.Matrix20.read,Array.getElem?_eq_getElem ho,Array.getElem?_eq_getElem ht,
    Option.getD_some] using eq

set_option maxRecDepth 5000 in
private theorem step_shape : ∀ v ∈ rowSteps, v.2 < 48 ∧ v.1.2.testBit v.2 = false := by
  decide +kernel

set_option maxRecDepth 8000 in
private theorem packed_receipt : rowSteps.foldl (quickStep 48) (identityWord width 48) = packedRowsWord := by
  decide +kernel

set_option maxRecDepth 8000 in
private theorem packed_digits : ∀ q : Fin 48,
    digit width packedRowsWord q.val = CRTBarrel20.Matrix20.read outerRows q.val := by
  decide +kernel

end PackedBasis

theorem basis_certificate : CRTBarrel20.Matrix20.applyOps outerOps (CRTBarrel20.Matrix20.units 48) = outerRows := by
  have proved := PackedBasis.coordinates_steps 48 PackedBasis.rowSteps PackedBasis.step_shape outerRows
    (by rfl) (by decide) packedRowsWord PackedBasis.packed_receipt PackedBasis.packed_digits
  rw [PackedBasis.emit_rows] at proved
  exact proved

theorem basis_bounds : ∀ pair ∈ outerOps, pair.1 < 48 ∧ pair.2 < 48 ∧ pair.1 ≠ pair.2 := by
  intro pair hp
  obtain ⟨⟨⟨j,mask⟩,i⟩,listed,step⟩ := List.mem_flatMap.mp (List.mem_reverse.mp hp)
  have ⟨hj,hi,clear⟩ := pivot_bounds _ listed
  change pair ∈ (if j = i then [] else [(i,j),(j,i),(i,j)]) ++
    (CRTBarrel20.selected 48 mask).map (fun q => (i,q)) at step
  rcases List.mem_append.mp step with swap | spill
  · by_cases same : j = i
    · simp [same] at swap
    · simp only [if_neg same, List.mem_cons, List.not_mem_nil, or_false] at swap
      rcases swap with rfl | rfl | rfl
      · exact ⟨hi,hj,Ne.symm same⟩
      · exact ⟨hj,hi,same⟩
      · exact ⟨hi,hj,Ne.symm same⟩
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp spill
    change q ∈ (List.range 48).filter mask.testBit at hq
    obtain ⟨within,bit⟩ := List.mem_filter.mp hq
    refine ⟨hi,List.mem_range.mp within,?_⟩
    intro eq; change i = q at eq; subst q
    change mask.testBit i = false at clear; simp [clear] at bit


def shiftPort (q : Wire) : Wire := [46, 47, 49, 77][q]?.getD 0

def shiftProgram (mirror : Bool) : Program := renameProgram shiftPort (LateQuotientShiftTwo.program false mirror)

def corrections (mirror : Bool) : Program :=
  (carryOrder 2 mirror).flatMap (carryStep 48 46 20 77 carryMasks)

def middle (mirror : Bool) : Program :=
  if mirror then corrections true ++ (shiftProgram true ++ components20 48 true 0 factors)
  else components20 48 false 0 factors ++ (shiftProgram false ++ corrections false)

def logical (mirror : Bool) : Program :=
  cnotProgram outerOps ++ (middle mirror ++ (cnotProgram outerOps).reverse)

private theorem factors_used : ∀ pair ∈ factors, UsedField20 pair.1 := by
  intro pair hp
  unfold UsedField20
  simp only [factors, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem factors_extent : extent20 factors = 46 := by decide +kernel
private theorem prefix_table : CRTBarrel20.Packed20.residueTable 48 outerRows 0 factors = true := by decide +kernel
private theorem taps_ne : ∀ i : Fin 2, carryTaps 46 carryMasks i.val ≠ [] := by decide +kernel

private theorem parity_cert : ∀ i : Fin 2,
    (carryTaps 46 carryMasks i.val).foldr (fun q z => Matrix20.read outerRows q ^^^ z) 0 =
      carryParityRows.getD i.val 0 := by
  decide +kernel

private theorem quot_cert : ∀ (slot : Fin 22) (i : Fin 2),
    (2 - (slot.val - 1) ≤ i.val →
      CRTBarrel20.clipShift (48 - (slot.val - 1)) 0 (Matrix20.read outerRows (46 + i.val)) = 0) ∧
    CRTBarrel20.clipShift (48 - (slot.val - 1)) (slot.val - 1) (Matrix20.read outerRows (46 + i.val)) =
      (if slot.val - 1 ≤ i.val then
        CRTBarrel20.clipShift (48 - (slot.val - 1)) 0 (Matrix20.read outerRows (46 + (i.val - (slot.val - 1))))
      else 0) ^^^
      (if i.val < slot.val - 1 then
        CRTBarrel20.clipShift (48 - (slot.val - 1)) (slot.val - 1) (carryParityRows.getD i.val 0)
      else 0) := by
  decide +kernel

theorem logical_run (slot : Fin 22) (mirror : Bool) (x : Nat → Bool) (ph : Bool) (t : List Bool) :
    run (logical mirror) t
      (frame20 (plain20 48 (48 - (slot.val - 1)) (entryShift mirror slot.val)) x (48 - (slot.val - 1)) slot.val ph) =
    frame20 (plain20 48 (48 - (slot.val - 1)) (exitShift mirror slot.val)) x (48 - (slot.val - 1)) slot.val ph := by
  exact TwoLevel20.run_oneLevelLate20 48 46 2 (by decide) (by decide) (by decide)
    outerRows (by rfl) factors factors_extent factors_used prefix_table
    outerOps basis_certificate basis_bounds carryMasks carryParityRows
    taps_ne parity_cert quot_cert shiftProgram (TwoLevel20.shift_run20_two 48 46 (by decide) outerRows (by rfl) (fun s i h => (quot_cert s i).1 h)) slot mirror x ph t

private theorem basis_fits : Fits (· < 79) (cnotProgram outerOps) := by
  intro instr h
  obtain ⟨⟨a,b⟩, mem, rfl⟩ := List.mem_map.mp h
  obtain ⟨ha, hb, sep⟩ := basis_bounds (a,b) mem
  refine ⟨sep, ?_⟩
  intro q hq
  simp only [Instr.wires, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl <;> (unfold Wire at *; omega)

private theorem shift_fits (mir : Bool) : Fits (· < 79) (shiftProgram mir) := by
  apply CRTBarrel20.lateResidueFits
  cases mir <;> decide +kernel

private theorem corr_fits (mir : Bool) : Fits (· < 79) (corrections mir) := by
  apply CRTBarrel20.lateResidueFits
  cases mir <;> decide +kernel

theorem program_fits (mir : Bool) : Fits (· < 79) (logical mir) := by
  have b := basis_fits
  have rv := CRTBarrel20.fits_reverse b
  have s := shift_fits mir
  have c := corr_fits mir
  have f := CRTBarrel20.fitsComponents 48 mir 0 factors (by decide +kernel) factors_used
  cases mir
  · exact CRTBarrel20.fits_append b (CRTBarrel20.fits_append (CRTBarrel20.fits_append f (CRTBarrel20.fits_append s c)) rv)
  · exact CRTBarrel20.fits_append b (CRTBarrel20.fits_append (CRTBarrel20.fits_append c (CRTBarrel20.fits_append s f)) rv)

theorem logical_scope (mir : Bool) : wires (logical mir) ⊆ Finset.range 79 :=
  fun q hq => Finset.mem_range.mpr (CRTBarrel20.support (program_fits mir) q hq)

private theorem shift_cost (mir : Bool) : count (shiftProgram mir) = ⟨1, 0, 3⟩ := by
  cases mir <;> decide +kernel

private theorem corr_cost (mir : Bool) : count (corrections mir) = ⟨2, 0, 162⟩ := by
  cases mir <;> decide +kernel

attribute [local irreducible] count components20 outerOps in
theorem inner_cost (mir : Bool) :
    count (logical mir) =
      cadd ⟨0, 0, 1038⟩
        (cadd (partsPrice20 mir factors)
          (cadd ⟨1, 0, 3⟩ (cadd ⟨2, 0, 162⟩ ⟨0, 0, 1038⟩))) := by
  have len : outerOps.length = 1038 := by decide +kernel
  have bp : count (cnotProgram outerOps) = ⟨0, 0, 1038⟩ :=
    (CRTBarrel20.count_map_cx Prod.fst Prod.snd outerOps).trans (congrArg (fun k => (⟨0, 0, k⟩ : CRTBarrel20.Count)) len)
  have brp : count (cnotProgram outerOps).reverse = ⟨0, 0, 1038⟩ :=
    (CRTBarrel20.count_map_cx_rev Prod.fst Prod.snd outerOps).trans (congrArg (fun k => (⟨0, 0, k⟩ : CRTBarrel20.Count)) len)
  have fp := CRTBarrel20.residueFieldPrice 48 mir factors factors_used
  have sp := shift_cost mir
  have cp := corr_cost mir
  cases mir
  · unfold logical middle
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [count_append, count_append, count_append, count_append, bp, brp, fp, sp, cp]
    decide +kernel
  · unfold logical middle
    simp only [↓reduceIte]
    rw [count_append, count_append, count_append, count_append, bp, brp, fp, sp, cp]
    decide +kernel

end Inner

def factors : List (Nat × Nat) := [(11,1), (13,1), (19,1), (21,1), (25,1), (31,1), (73,1), (257,1)]

def carryMasks : List Nat := [51574180718, 34428622493, 68588546426, 45640340212, 54769525153, 36524853003, 64463981143, 43028370606, 51692808477, 34393772602, 68519108724, 45769901281, 54768355787, 36517828567, 64441805742, 42988442461, 51616883386, 34514011508, 68486712033, 45701436811]

def carryParityRows : List Nat := [6965118465095269156388865, 13930236930190538312777731, 8517660746547009830256647, 17035321493094019660513295, 14727829872353972525727774, 10112846630873878256156732, 882880147913689717014648, 1765760295827379434029297, 3531520591654758868058594, 7063041183309517736117189, 14126082366619035472234379, 8909351619404004149169942, 17818703238808008298339885, 16294593363781949801380954, 13246373613729832807463093, 7149934113625598819627371, 14299868227251197639254743, 9256923340668328483210670, 18513846681336656966421340, 17684880248839247137543864]

def middle (mirror : Bool) : Program :=
  twoLevelMiddle 36 (fun b => components20 84 b 0 factors) Inner.logical
    (carryProgram 84 36 20 113 carryMasks) mirror

theorem placement_inj (a b : Wire) (ha : a < 115) (hb : b < 115)
    (eq : Shadow20.place20 325 a = Shadow20.place20 325 b) : a = b := by
  let j : Fin 10 := ⟨8, by decide⟩
  have start : Shadow20.start20 j = 325 := rfl
  have bound : Shadow20.liveW20 (Shadow20.start20 j) + 31 = 115 := by rw [start]; decide
  exact Shadow20.place20_inj j a (by simpa only [bound] using ha) b (by simpa only [bound] using hb)
    (by simpa only [start] using eq)

end ECDSAAdd.Entrant.StairPacket.LateResidue325

namespace ECDSAAdd.Entrant.StairPacket.LateResidue325.Caller
open ECDSAAdd CRTBarrel20 CRTBarrel20.Matrix20 CRTResidueEarlyLogic

def outerRows : Rows := #[
  15992089582303756011861225, 8833725674034455701790010, 17667451348068911403580020, 8681420058964896120724665, 17362840117929792241449330,
  14012116586399481458011740, 15184052214546338270475665, 6733709805276808982634162, 13467419610553617965268324, 7592026107273169135237832,
  5219489252939351357461585, 10438978505878702714923170, 6140575591693354538190100, 12281151183386709076380200, 9112674521263969515641585,
  18225349042527939031283170, 17107884971221811267267524, 14227743817549018155470200, 1871885140048458076964401, 3119808566747430128274002,
  5615655420145374230893204, 10607349126941262436131608, 2725406153025543658046017, 5450812306051087316092034, 10901624612102174632184068,
  340675769128192957255752, 681351538256385914511504, 1362703076512771829023008, 19342813113834066795298815, 12895208742556044530199210,
  15474250491067253436239052, 10316166994044835624159368, 1137812536107886282076400, 758541690738590854717600, 910250028886309025661120,
  606833352590872683774080, 6965118465095269156388864, 13930236930190538312777728, 8517660746547009830256640, 17035321493094019660513280,
  14727829872353972525727744, 10112846630873878256156672, 882880147913689717014528, 1765760295827379434029056, 3531520591654758868058112,
  7063041183309517736116224, 14126082366619035472232448, 8909351619404004149166080, 17818703238808008298332160, 16294593363781949801365504,
  13246373613729832807432192, 7149934113625598819565568, 14299868227251197639131136, 9256923340668328482963456, 18513846681336656965926912,
  17684880248839247136555008, 16026947383844427477811200, 12711081653854788160323584, 6079350193875509525348352, 12158700387751019050696704,
  4974587661667971306094592, 9949175323335942612189184, 555537532837818429079552, 1111075065675636858159104, 2222150131351273716318208,
  4444300262702547432636416, 8888600525405094865272832, 17777201050810189730545664, 16211588987786312665792512, 13080364861738558536286208,
  6817916609643050277273600, 13635833219286100554547200, 7928853324738134313795584, 15857706649476268627591168, 12372600185118470459883520,
  5402387256402874124468224, 10804774512805748248936448, 2266735911777429702574080, 4533471823554859405148160, 9066943647109718810296320,
  18133887294219437620592640, 16924961474604808445886464, 14507109835375550096474112, 9671406556917033397649408
]

def pivotPlan : List (Nat × Nat) := [(0,272909384), (1,814254224), (2,1360072992), (25,3505319667), (26,6235344198), (5,14124004423), (6,28087896233), (35,425266046), (8,28512899179), (9,63399797103), (10,47584014630), (12,61480026985), (12,52264355139), (13,37659006781), (31,514655816), (15,20250128551), (21,30712284723), (17,64301953427), (19,45842804634), (22,29932744198), (20,7801498222), (30,26298417084), (26,62277410047), (23,1297846602), (27,8632959777), (25,38258127854), (26,49440598637), (35,2548612186), (28,60705102691), (30,39023608025), (30,61016074671), (34,44551651067), (32,44505676152), (33,19311002828), (34,39404577720), (35,22593308000), (36,41874554803), (37,83749109606), (38,167498219212), (39,334996438424), (40,669992876848), (41,1339985753696), (42,2679971507392), (43,5359943014784), (44,10719886029568), (45,21439772059136), (46,42879544118272), (47,85759088236544), (48,171518176473088), (49,343036352946176), (50,686072705892352), (51,1372145411784704), (52,2744290823569408), (53,5488581647138816), (54,10977163294277632), (55,21954326588555264), (56,43908653177110528), (57,87817306354221056), (58,175634612708442112), (59,351269225416884224), (60,702538450833768448), (61,1405076901667536896), (62,2810153803335073792), (63,5620307606670147584), (64,11240615213340295168), (65,22481230426680590336), (66,44962460853361180672), (67,89924921706722361344), (68,179849843413444722688), (69,359699686826889445376), (70,719399373653778890752), (71,1438798747307557781504), (72,2877597494615115563008), (73,5755194989230231126016), (74,11510389978460462252032), (75,23020779956920924504064), (76,46041559913841849008128), (77,92083119827683698016256), (78,184166239655367396032512), (79,368332479310734792065024), (80,736664958621469584130048), (81,1473329917242939168260096), (82,2946659834485878336520192), (83,5893319668971756673040384)]

private def reversePivot (row : Nat × Nat) (i : Nat) : List (Wire × Wire) :=
  (if row.1 = i then [] else [(i,row.1),(row.1,i),(i,row.1)]) ++
    (CRTBarrel20.selected 84 row.2).map (fun q => (i,q))

def outerOps : List (Wire × Wire) :=
  (pivotPlan.zipIdx.flatMap (fun (row,i) => reversePivot row i)).reverse

abbrev BasisCertificate : Prop := applyOps outerOps (units 84) = outerRows

abbrev BasisBounds : Prop :=
  ∀ pair ∈ outerOps, pair.1 < 84 ∧ pair.2 < 84 ∧ pair.1 ≠ pair.2

private abbrev shift (slot : Fin 22) : Nat := slot.val - 1
private abbrev dim (slot : Fin 22) : Nat := 84 - shift slot

def logical (mirror : Bool) : Program :=
  cnotProgram outerOps ++ (middle mirror ++ (cnotProgram outerOps).reverse)

abbrev j325 : Fin 10 := ⟨8, by decide⟩

structure Admitted (mirror : Bool) (slot : Fin 22) (v : Nat) (s : State) : Prop where
  small : v < 2 ^ (84 - (slot.val - 1))
  bank : HighBankBarrel.holds (Shadow20.bankW20 325) 84 (v <<< entryShift mirror slot.val) s
  tags : ∀ k < 21, s.basis (Shadow20.tagsP20.getD k 0) = decide (slot.val = k + 1)
  scratch : ∀ k < 10, s.basis (Shadow20.poolW20 325 (22 + k)) = false

abbrev Scope (mirror : Bool) : Prop := wires (logical mirror) ⊆ Finset.range 115

def physical (mirror : Bool) : Program := renameProgram (Shadow20.place20 325) (logical mirror)

private def packedRowsWord : Nat := 0x800000000000000000000000000000000000c00000000000000000000000000000000000e00000000000000000000000000000000000f000000000000000000000000000000000007800000000000000000000000000000000003c00000000000000000000000000000000001e00000000000000000000000000000000008f0000000000000000000000000000000000478000000000000000000000000000000000a3c000000000000000000000000000000000d1e00000000000000000000000000000000068f000000000000000000000000000000000b478000000000000000000000000000000005a3c00000000000000000000000000000000ad1e00000000000000000000000000000000d68f00000000000000000000000000000000eb478000000000000000000000000000000075a3c00000000000000000000000000000003ad1e00000000000000000000000000000001d68f00000000000000000000000000000000eb478000000000000000000000000000000075a3c00000000000000000000000000000083ad1e00000000000000000000000000000041d68f000000000000000000000000000000a0eb478000000000000000000000000000005075a3c00000000000000000000000000000a83ad1e00000000000000000000000000000d41d68f00000000000000000000000000000ea0eb4780000000000000000000000000000f5075a3c00000000000000000000000000007a83ad1e0000000000000000000000000000bd41d68f00000000000000000000000000005ea0eb478000000000000000000000000000af5075a3c000000000000000000000000000d7a83ad1e000000000000000000000000000ebd41d68f00000000000000000000000000075ea0eb47800000000000000000000000000baf5075a3c000000000000000000000000005d7a83ad1e000000000000000000000000002ebd41d68f00000000000000000000000000175ea0eb47800000000000000000000000000baf5075a3c000000000000000000000000085d7a83ad1e0000000000000000000000000c2ebd41d68f0000000000000000000000000e175ea0eb47800000000000000000000000070baf5075a3c000000000000000000000000b85d7a83ad1e0000000000000000000000005c2ebd41d68f0000000000000000000000000808080808080808080800000000000000000c0c0c0c0c0c0c0c0c0c00000000000000000a0a0a0a0a0a0a0a0a0a00000000000000000f0f0f0f0f0f0f0f0f0f0000000000000000888888888888888888888000000000000000ccccccccccccccccccccc000000000000000aaaaaaaaaaaaaaaaaaaaa000000000000000fffffffffffffffffffff0000000000000001209048241209048241200000000000000000904824120904824120900000000000000000482412090482412090480000000000000009048241209048241209040000000000000004824120904824120904820000000000000002412090482412090482410000000000000008c6318c6318c6318c63180000000000000004a5294a5294a5294a5294000000000000000294a5294a5294a5294a5200000000000000018c6318c6318c6318c631000000000000000bc4d789af135e26bc4d78000000000000000e26bc4d789af135e26bc4000000000000000f135e26bc4d789af135e2000000000000000789af135e26bc4d789af1000000000000000a28a28a28a28a28a28a280000000000000005145145145145145145140000000000000008a28a28a28a28a28a28a2000000000000000451451451451451451451000000000000000647ac8f591eb23d647ac8000000000000000b23d647ac8f591eb23d64000000000000000591eb23d647ac8f591eb2000000000000000c8f591eb23d647ac8f591000000000000000b972e5cb972e5cb972e5c000000000000000e5cb972e5cb972e5cb97200000000000000072e5cb972e5cb972e5cb9000000000000000e9d3a74e9d3a74e9d3a7400000000000000074e9d3a74e9d3a74e9d3a000000000000000d3a74e9d3a74e9d3a74e9

set_option maxRecDepth 5000 in
private theorem pivot_bounds : ∀ v ∈ pivotPlan.zipIdx,
    v.1.1 < 84 ∧ v.2 < 84 ∧ v.1.2.testBit v.2 = false := by
  decide +kernel

namespace PackedBasis
open CRTBarrel20.Packed20

def steps (n : Nat) (v : (Nat × Nat) × Nat) : List ((Nat × Nat) × Nat) :=
  let ((j,mask),i) := v
  [((n,mask),i)] ++ (if i = j then [] else [((i,0),j),((j,0),i),((i,0),j)])

private def emit (n : Nat) (v : (Nat × Nat) × Nat) : List (Wire × Wire) :=
  (CRTBarrel20.elimStep n v.2 v.1).reverse

private def rowSteps : List ((Nat × Nat) × Nat) := pivotPlan.zipIdx.reverse.flatMap (steps 84)

private theorem emit_pivot (j mask i : Nat) (hj : j < 84) (hi : i < 84) :
    (steps 84 ((j,mask),i)).flatMap (emit 84) = (reversePivot (j,mask) i).reverse := by
  by_cases h : i = j
  · subst j; simp [steps,emit,reversePivot,CRTBarrel20.elimStep,CRTBarrel20.selected]
  · simp [steps,emit,reversePivot,CRTBarrel20.elimStep,CRTBarrel20.selected,h,Ne.symm h,hj,hi,List.append_assoc]

private theorem emit_rows : rowSteps.flatMap (emit 84) = outerOps := by
  have fold (xs : List ((Nat × Nat) × Nat)) (bounds : ∀ v ∈ xs, v.1.1 < 84 ∧ v.2 < 84) :
      (xs.flatMap (steps 84)).flatMap (emit 84) = xs.flatMap (fun (row,i) => (reversePivot row i).reverse) := by
    induction xs with
    | nil => rfl
    | cons v tail ih =>
      obtain ⟨⟨j,mask⟩,i⟩ := v
      obtain ⟨hj,hi⟩ := bounds ((j,mask),i) (List.mem_cons_self ..)
      rw [List.flatMap_cons,List.flatMap_append,List.flatMap_cons,emit_pivot j mask i hj hi]
      rw [ih (fun v hv => bounds v (List.mem_cons_of_mem _ hv))]
  unfold rowSteps outerOps
  rw [fold _ (fun v hv => ⟨(pivot_bounds v (List.mem_reverse.mp hv)).1,(pivot_bounds v (List.mem_reverse.mp hv)).2.1⟩)]
  exact (List.reverse_flatMap ..).symm

private theorem coordinates_steps (n : Nat) (xs : List ((Nat × Nat) × Nat))
    (good : ∀ v ∈ xs, v.2 < n ∧ v.1.2.testBit v.2 = false)
    (target : CRTBarrel20.Matrix20.Rows) (size : target.size = n) (narrow : n ≤ width) (word : Nat)
    (receipt : xs.foldl (quickStep n) (identityWord width n) = word)
    (rows : ∀ j : Fin n, digit width word j.val = CRTBarrel20.Matrix20.read target j.val) :
    CRTBarrel20.Matrix20.applyOps (xs.flatMap (emit n)) (CRTBarrel20.Matrix20.units n) = target := by
  have carry (xs : List ((Nat × Nat) × Nat)) (x : Nat) (r : CRTBarrel20.Matrix20.Rows)
      (size : r.size = n) (agree : Matches x r)
      (good : ∀ v ∈ xs, v.2 < n ∧ v.1.2.testBit v.2 = false) :
      Matches (xs.foldl (quickStep n) x) (CRTBarrel20.Matrix20.applyOps (xs.flatMap (emit n)) r) := by
    induction xs generalizing x r with
    | nil => exact agree
    | cons v xs ih =>
      obtain ⟨⟨donor,mask⟩,i⟩ := v
      have use := good ((donor,mask),i) (by simp)
      rw [List.foldl_cons,List.flatMap_cons]
      unfold CRTBarrel20.Matrix20.applyOps
      rw [List.foldl_append]
      change Matches (xs.foldl _ _) (CRTBarrel20.Matrix20.applyOps _
        (CRTBarrel20.Matrix20.applyOps (CRTBarrel20.elimStep n i (donor,mask)).reverse r))
      rw [CRTBarrel20.Packed20.backward_row n i donor mask r size use.2]
      apply ih _ _ ((pivotBack_size ..).trans size) _ (fun v hv => good v (List.mem_cons_of_mem _ hv))
      rw [CRTBarrel20.Packed20.quickStep_eq]
      exact matches_step n x r ((donor,mask),i) size use.1 agree
  have base : Matches (identityWord width n) (CRTBarrel20.Matrix20.units n) := by
    intro q hq
    have sq : q < n := by simpa [CRTBarrel20.Matrix20.units] using hq
    simpa [CRTBarrel20.Matrix20.units,CRTBarrel20.Matrix20.read,sq,identityWord] using
      (digit_units width n 0 q (by simpa using narrow) sq).symm
  have matched := carry xs (identityWord width n) (CRTBarrel20.Matrix20.units n)
    (by simp [CRTBarrel20.Matrix20.units]) base good
  rw [receipt] at matched
  have os : (CRTBarrel20.Matrix20.applyOps (xs.flatMap (emit n)) (CRTBarrel20.Matrix20.units n)).size = n := by
    simp [CRTBarrel20.Matrix20.units]
  apply Array.ext (os.trans size.symm)
  intro q ho ht
  have eq := (matched q ho).trans (rows ⟨q,os ▸ ho⟩)
  simpa only [CRTBarrel20.Matrix20.read,Array.getElem?_eq_getElem ho,Array.getElem?_eq_getElem ht,
    Option.getD_some] using eq

set_option maxRecDepth 5000 in
private theorem step_shape : ∀ v ∈ rowSteps, v.2 < 84 ∧ v.1.2.testBit v.2 = false := by
  decide +kernel

set_option maxRecDepth 8000 in
private theorem packed_receipt : rowSteps.foldl (quickStep 84) (identityWord width 84) = packedRowsWord := by
  decide +kernel

set_option maxRecDepth 8000 in
private theorem packed_digits : ∀ q : Fin 84,
    digit width packedRowsWord q.val = CRTBarrel20.Matrix20.read outerRows q.val := by
  decide +kernel

end PackedBasis

theorem basis_certificate : CRTBarrel20.Matrix20.applyOps outerOps (CRTBarrel20.Matrix20.units 84) = outerRows := by
  have proved := PackedBasis.coordinates_steps 84 PackedBasis.rowSteps PackedBasis.step_shape outerRows
    (by rfl) (by decide) packedRowsWord PackedBasis.packed_receipt PackedBasis.packed_digits
  rw [PackedBasis.emit_rows] at proved
  exact proved

theorem basis_bounds : ∀ pair ∈ outerOps, pair.1 < 84 ∧ pair.2 < 84 ∧ pair.1 ≠ pair.2 := by
  intro pair hp
  obtain ⟨⟨⟨j,mask⟩,i⟩,listed,step⟩ := List.mem_flatMap.mp (List.mem_reverse.mp hp)
  have ⟨hj,hi,clear⟩ := pivot_bounds _ listed
  change pair ∈ (if j = i then [] else [(i,j),(j,i),(i,j)]) ++
    (CRTBarrel20.selected 84 mask).map (fun q => (i,q)) at step
  rcases List.mem_append.mp step with swap | spill
  · by_cases same : j = i
    · simp [same] at swap
    · simp only [if_neg same, List.mem_cons, List.not_mem_nil, or_false] at swap
      rcases swap with rfl | rfl | rfl
      · exact ⟨hi,hj,Ne.symm same⟩
      · exact ⟨hj,hi,same⟩
      · exact ⟨hi,hj,Ne.symm same⟩
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp spill
    change q ∈ (List.range 84).filter mask.testBit at hq
    obtain ⟨within,bit⟩ := List.mem_filter.mp hq
    refine ⟨hi,List.mem_range.mp within,?_⟩
    intro eq; change i = q at eq; subst q
    change mask.testBit i = false at clear; simp [clear] at bit


private theorem factors_used : ∀ pair ∈ factors, UsedField20 pair.1 := by
  intro pair hp
  unfold UsedField20
  simp only [factors, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem factors_extent : extent20 factors = 36 := by decide +kernel
private theorem prefix_table : CRTBarrel20.Packed20.residueTable 84 outerRows 0 factors = true := by decide +kernel
private theorem taps_ne : ∀ i : Fin 20, carryTaps 36 carryMasks i.val ≠ [] := by decide +kernel

private theorem parity_cert : ∀ i : Fin 20,
    (carryTaps 36 carryMasks i.val).foldr (fun q z => Matrix20.read outerRows q ^^^ z) 0 =
      carryParityRows.getD i.val 0 := by
  decide +kernel

private theorem quot_zero_cert : ∀ (slot : Fin 22) (i : Fin 48),
    dim slot - 36 ≤ i.val →
      CRTBarrel20.clipShift (dim slot) 0 (Matrix20.read outerRows (36 + i.val)) = 0 := by
  decide +kernel

private theorem quot_carry_cert : ∀ (slot : Fin 22) (i : Fin 20),
    CRTBarrel20.clipShift (dim slot) (slot.val - 1) (Matrix20.read outerRows (36 + i.val)) =
      (if slot.val - 1 ≤ i.val then
        CRTBarrel20.clipShift (dim slot) 0 (Matrix20.read outerRows (36 + (i.val - (slot.val - 1))))
      else 0) ^^^
      (if i.val < slot.val - 1 then
        CRTBarrel20.clipShift (dim slot) (slot.val - 1) (carryParityRows.getD i.val 0)
      else 0) := by
  decide +kernel

private theorem quot_high_cert : ∀ (slot : Fin 22) (i : Fin 28),
    CRTBarrel20.clipShift (dim slot) (slot.val - 1) (Matrix20.read outerRows (36 + 20 + i.val)) =
      CRTBarrel20.clipShift (dim slot) 0 (Matrix20.read outerRows (36 + (20 + i.val - (slot.val - 1)))) := by
  decide +kernel

theorem logical_run (slot : Fin 22) (mirror : Bool) (x : Nat → Bool) (ph : Bool) (t : List Bool) :
    run (logical mirror) t
      (frame20 (plain20 84 (dim slot) (entryShift mirror slot.val)) x (dim slot) slot.val ph) =
    frame20 (plain20 84 (dim slot) (exitShift mirror slot.val)) x (dim slot) slot.val ph := by
  exact TwoLevel20.run_twoLevel 84 36 (by decide) (by decide) outerRows (by rfl)
    factors factors_extent factors_used prefix_table outerOps basis_certificate basis_bounds
    carryMasks carryParityRows dim (fun s => ⟨by unfold dim shift; omega, Nat.le_refl _⟩)
    taps_ne parity_cert quot_zero_cert quot_carry_cert quot_high_cert
    Inner.logical Inner.logical_scope
    (fun s b y ph t => by
      have hdeq : dim s - 36 = 48 - (s.val - 1) := by unfold dim shift; omega
      rw [hdeq]; exact Inner.logical_run s b y ph t)
    slot mirror x ph t

def bounds (mir : Bool) : CRTBarrel20.Count :=
  if mir then ⟨184, 28, 11251⟩ else ⟨184, 28, 11251⟩

theorem width_at_start : Shadow20.liveW20 325 = 84 := by decide +kernel

private theorem basis_fits : Fits (· < 115) (cnotProgram outerOps) := by
  intro instr h
  obtain ⟨⟨a,b⟩, mem, rfl⟩ := List.mem_map.mp h
  obtain ⟨ha, hb, sep⟩ := basis_bounds (a,b) mem
  refine ⟨sep, ?_⟩
  intro q hq
  simp only [Instr.wires, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl <;> (unfold Wire at *; omega)

private theorem inner_fits (mir : Bool) :
    Fits (· < 115) (renameProgram (· + 36) (Inner.logical mir)) :=
  CRTBarrel20.fits_rename (Inner.program_fits mir)
    (fun _ hq => by unfold Wire at *; omega)
    (fun _ _ _ _ h => Nat.add_right_cancel h)

private theorem carry_fits (mir : Bool) :
    Fits (· < 115) (carryProgram 84 36 20 113 carryMasks mir) :=
  TwoLevel20.fits_of_placement
    (CRTBarrel.Placement.carryProgram_fits 84 36 20 113 115 carryMasks mir
      (by decide) (by decide) (by decide) taps_ne)

theorem program_fits (mir : Bool) : Fits (· < 115) (logical mir) := by
  have b := basis_fits
  have rv := CRTBarrel20.fits_reverse b
  have inn := inner_fits mir
  have c := carry_fits mir
  have f := CRTBarrel20.fitsComponents 84 mir 0 factors (by decide +kernel) factors_used
  cases mir
  · exact CRTBarrel20.fits_append b (CRTBarrel20.fits_append (CRTBarrel20.fits_append f (CRTBarrel20.fits_append inn c)) rv)
  · exact CRTBarrel20.fits_append b (CRTBarrel20.fits_append (CRTBarrel20.fits_append c (CRTBarrel20.fits_append inn f)) rv)

theorem logical_scope (mirror : Bool) : Scope mirror :=
  fun q hq => Finset.mem_range.mpr (CRTBarrel20.support (program_fits mirror) q hq)

private theorem carry_price (mir : Bool) :
    count (carryProgram 84 36 20 113 carryMasks mir) = ⟨20, 0, 1012⟩ := by
  rw [TwoLevel20.carryProgram_count20]
  have hc : carrySlotsCalc 36 20 carryMasks = 1012 := by decide +kernel
  rw [hc]

attribute [local irreducible] count components20 outerOps in
theorem costs (mir : Bool) : count (logical mir) = bounds mir := by
  have len : outerOps.length = 1939 := by decide +kernel
  have bp : count (cnotProgram outerOps) = ⟨0, 0, 1939⟩ :=
    (CRTBarrel20.count_map_cx Prod.fst Prod.snd outerOps).trans (congrArg (fun k => (⟨0, 0, k⟩ : CRTBarrel20.Count)) len)
  have brp : count (cnotProgram outerOps).reverse = ⟨0, 0, 1939⟩ :=
    (CRTBarrel20.count_map_cx_rev Prod.fst Prod.snd outerOps).trans (congrArg (fun k => (⟨0, 0, k⟩ : CRTBarrel20.Count)) len)
  have fp := CRTBarrel20.residueFieldPrice 84 mir factors factors_used
  have inr : count (renameProgram (· + 36) (Inner.logical mir)) = count (Inner.logical mir) :=
    CRTBarrel20.count_rename (· + 36) _
  have inc := Inner.inner_cost mir
  have cp := carry_price mir
  cases mir
  · unfold logical middle twoLevelMiddle
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [count_append, count_append, count_append, count_append, bp, brp, fp, inr, inc, cp]
    decide +kernel
  · unfold logical middle twoLevelMiddle
    simp only [↓reduceIte]
    rw [count_append, count_append, count_append, count_append, bp, brp, fp, inr, inc, cp]
    decide +kernel

private theorem bank_place : ∀ i : Fin 84, Shadow20.place20 325 i.val = Shadow20.bankW20 325 i.val := by
  decide +kernel

private theorem tag_place : ∀ i : Fin 21, Shadow20.place20 325 (84 + i.val) = Shadow20.tagsP20.getD i.val 0 := by
  decide +kernel

private theorem scratch_place : ∀ i : Fin 10,
    Shadow20.place20 325 (105 + i.val) = Shadow20.poolW20 325 (22 + i.val) := by
  decide +kernel

theorem placed_exact (mir : Bool) (slot : Fin 22) (v : Nat) (s : State) (tape : List Bool)
    (h : Admitted mir slot v s) :
    HighBankBarrel.Result (Shadow20.bankW20 325) 84 (v <<< exitShift mir slot.val) s
      (run (physical mir) tape s) := by
  let f := Shadow20.place20 325
  let pool : Finset Wire := Finset.range 115
  have inj : ∀ a ∈ pool, ∀ b ∈ pool, f a = f b → a = b :=
    fun a ha b hb => placement_inj a b (Finset.mem_range.mp ha) (Finset.mem_range.mp hb)
  have bankBit (k i : Nat) (ik : i < 84) :
      (frame20 (plain20 84 (dim slot) k) v.testBit (dim slot) slot.val s.phase).basis i = (v <<< k).testBit i := by
    simpa only [frame20, Matrix20.basis, plain20_size, if_pos ik] using plain20_bits 84 _ k v i h.small ik
  have other (k q : Nat) (above : 84 ≤ q) (high : q < 115) :
      (frame20 (plain20 84 (dim slot) k) v.testBit (dim slot) slot.val s.phase).basis q = s.basis (f q) := by
    simp only [frame20, Matrix20.basis, plain20_size, if_neg (Nat.not_lt_of_ge above)]
    by_cases tag : q < 105
    · have pos : q - 84 < 21 := by omega
      have hf : f q = Shadow20.tagsP20.getD (q - 84) 0 := by
        simpa only [f, show 84 + (q - 84) = q by omega] using tag_place ⟨q - 84, pos⟩
      rw [hf, h.tags _ pos]
      simp [flags20, above, show q < 84 + 21 by exact tag]
    · have pos : q - 105 < 10 := by omega
      have hf : f q = Shadow20.poolW20 325 (22 + (q - 105)) := by
        simpa only [f, show 105 + (q - 105) = q by omega] using scratch_place ⟨q - 105, pos⟩
      rw [hf, h.scratch _ pos]
      simp [flags20, show ¬ q < 84 + 21 from tag]
  let before := entryShift mir slot.val
  let after := exitShift mir slot.val
  let beforeFrame := frame20 (plain20 84 (dim slot) before) v.testBit (dim slot) slot.val s.phase
  let afterFrame := frame20 (plain20 84 (dim slot) after) v.testBit (dim slot) slot.val s.phase
  let out := run (physical mir) tape s
  have placeBank (q : Nat) (low : q < 84) : f q = Shadow20.bankW20 325 q := bank_place ⟨q, low⟩
  have agrees : ∀ q ∈ pool, beforeFrame.basis q = s.basis (f q) := by
    intro q hq
    by_cases low : q < 84
    · rw [placeBank q low]
      exact Eq.trans (bankBit before q low) (h.bank q low).symm
    · exact other before q (Nat.le_of_not_lt low) (Finset.mem_range.mp hq)
  have moved : out.phase = afterFrame.phase ∧ ∀ q ∈ pool, out.basis (f q) = afterFrame.basis q := by
    have result := run_rename_pool f pool inj (logical mir) (logical_scope mir) tape beforeFrame s rfl agrees
    rw [logical_run slot mir v.testBit s.phase tape] at result
    exact result
  refine ⟨?_, moved.1, ?_⟩
  · intro i low
    have within : i ∈ pool := Finset.mem_range.mpr (by omega)
    have bit : out.basis (f i) = (v <<< after).testBit i := Eq.trans (moved.2 i within) (bankBit after i low)
    rwa [placeBank i low] at bit
  · intro q free
    by_cases hit : q ∈ pool.image f
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hit
      have above : 84 ≤ a := by
        by_contra! low; exact free a low (placeBank a low)
      exact Eq.trans (moved.2 a ha) (other after a above (Finset.mem_range.mp ha))
    · exact run_rename_pool_outside f pool (logical mir) (logical_scope mir) tape s q hit

end ECDSAAdd.Entrant.StairPacket.LateResidue325.Caller


section
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace ECDSAAdd.Entrant.StairPacket.LateResidue20_345

open ECDSAAdd CRTBarrel20 CRTBarrel20.Matrix20

def prep (tags taps : List Wire) (a b : Wire) : Program :=
  toggles tags a ++ toggles taps b

def coherentStep (tags taps : List Wire) (a b target : Wire) : Program :=
  prep tags taps a b ++ ([Instr.CCX a b target] ++ (prep tags taps a b).reverse)

private theorem xorAt_agree (u v : BasisState) (xs : List Wire)
    (h : ∀ q ∈ xs, u q = v q) : xorAt u xs = xorAt v xs := by
  induction xs with
  | nil => rfl
  | cons q qs ih =>
    rw [xorAt, xorAt, h q (by simp), ih (fun j hj => h j (List.mem_cons_of_mem _ hj))]

private theorem toggles_proper (xs : List Wire) (q : Wire) (fresh : q ∉ xs) :
    ProperProgram (toggles xs q) := by
  intro i hi
  change i ∈ xs.map (fun p => Instr.CX p q) at hi
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hi
  exact fun eq => fresh (eq ▸ hp)

def prepared (tags taps : List Wire) (a b : Wire) (bits : BasisState) : BasisState :=
  writeBit (writeBit bits a (bits a ^^ xorAt bits tags)) b (bits b ^^ xorAt bits taps)

private theorem prep_run (tags taps : List Wire) (a b : Wire)
    (ab : a ≠ b) (atags : a ∉ tags) (btaps : b ∉ taps) (ataps : a ∉ taps)
    (s : State) (m : List Bool) :
    run (prep tags taps a b) m s = ⟨s.phase, prepared tags taps a b s.basis⟩ := by
  cases s with
  | mk ph bits =>
    rw [prep, run_append, run_toggles _ _ atags, run_toggles _ _ btaps]
    have keep : xorAt (writeBit bits a (bits a ^^ xorAt bits tags)) taps = xorAt bits taps :=
      xorAt_agree _ _ _ (fun q hq => by
        have ne : q ≠ a := fun e => ataps (e ▸ hq)
        simp [writeBit, Function.update_of_ne ne])
    have pivotKeep : writeBit bits a (bits a ^^ xorAt bits tags) b = bits b := by
      simp [writeBit, Function.update_of_ne ab.symm]
    simp only [prepared, pivotKeep, keep]

/-- Compute the two parities, use a single Toffoli, and undo the preparation. -/
theorem coherent_run (tags taps : List Wire) (a b target : Wire)
    (ab : a ≠ b) (ta : target ≠ a) (tb : target ≠ b)
    (atags : a ∉ tags) (btaps : b ∉ taps) (ataps : a ∉ taps)
    (ttags : target ∉ tags) (ttaps : target ∉ taps) (s : State) (m : List Bool) :
    run (coherentStep tags taps a b target) m s =
      ⟨s.phase, writeBit s.basis target
        (s.basis target ^^ ((s.basis a ^^ xorAt s.basis tags) &&
          (s.basis b ^^ xorAt s.basis taps)))⟩ := by
  let selector := s.basis a ^^ xorAt s.basis tags
  let parity := s.basis b ^^ xorAt s.basis taps
  let value := s.basis target ^^ (selector && parity)
  let next : State := ⟨s.phase, writeBit s.basis target value⟩
  let ready : State := ⟨s.phase, prepared tags taps a b s.basis⟩
  let toggled : State := ⟨s.phase, writeBit ready.basis target value⟩
  have first (tape : List Bool) : run (prep tags taps a b) tape s = ready :=
    prep_run tags taps a b ab atags btaps ataps s tape
  have middle (tape : List Bool) : run [Instr.CCX a b target] tape ready = toggled := by
    have ha : ready.basis a = selector := by
      simp only [ready, prepared, writeBit, Function.update_of_ne ab, Function.update_self, selector]
    have hb : ready.basis b = parity := by
      simp only [ready, prepared, writeBit, Function.update_self, parity]
    have ht : ready.basis target = s.basis target := by
      simp only [ready, prepared, writeBit, Function.update_of_ne ta, Function.update_of_ne tb]
    change (⟨ready.phase, writeBit ready.basis target
      (ready.basis target ^^ (ready.basis a && ready.basis b))⟩ : State) = toggled
    rw [ha, hb, ht]
  have move : run (prep tags taps a b) [] next = toggled := by
    rw [prep_run tags taps a b ab atags btaps ataps]
    have same (xs : List Wire) (h : target ∉ xs) :
        xorAt next.basis xs = xorAt s.basis xs := by
      apply xorAt_agree
      intro q hq
      have ne : q ≠ target := fun e => h (e ▸ hq)
      simp [next, writeBit, Function.update_of_ne ne]
    rw [show next.phase = s.phase from rfl]
    apply congrArg (State.mk s.phase)
    unfold prepared
    rw [same tags ttags, same taps ttaps,
      show next.basis a = s.basis a by simp [next, writeBit, Function.update_of_ne ta.symm],
      show next.basis b = s.basis b by simp [next, writeBit, Function.update_of_ne tb.symm]]
    change Function.update (Function.update (Function.update s.basis target value) a selector) b parity =
      Function.update (Function.update (Function.update s.basis a selector) b parity) target value
    have firstSwap : Function.update (Function.update s.basis target value) a selector =
        Function.update (Function.update s.basis a selector) target value :=
      Function.update_comm ta value selector s.basis
    have secondSwap :
        Function.update (Function.update (Function.update s.basis a selector) target value) b parity =
          Function.update (Function.update (Function.update s.basis a selector) b parity) target value :=
      Function.update_comm tb value parity (Function.update s.basis a selector)
    exact (congrArg (fun bits : BasisState => Function.update bits b parity) firstSwap).trans secondSwap
  have proper : ProperProgram (prep tags taps a b) :=
    (properProgram_append _ _).mpr ⟨toggles_proper _ _ atags, toggles_proper _ _ btaps⟩
  have undo (tape : List Bool) : run (prep tags taps a b).reverse tape toggled = next := by
    rw [← move]
    exact run_reverse_proper _ proper next [] tape
  change run (coherentStep tags taps a b target) m s = next
  rw [coherentStep, run_append, run_append, first, middle, undo]

/-! The data below is the selected option for window 345 in `shared.json`. -/

def factors : List (Nat × Nat) :=
  [(257,2), (21,1), (11,1), (13,1), (19,1), (25,1), (31,1), (61,1), (73,1), (2047,1), (8191,1)]

def mask (i : Fin 3) : Nat :=
  if i.val = 0 then 2218693471257248709573
  else if i.val = 1 then 2076203700803663417990
  else 1791224168693787434235

def taps (i : Fin 3) : List Wire := selected 71 (mask i)
def tags (i : Fin 3) : List Wire := List.range' (75 + i.val) (20 - i.val)
def pivot (i : Fin 3) : Wire := (taps i).headD 0
def dest (i : Fin 3) : Wire := 71 + i.val

def correction (i : Fin 3) : Program := coherentStep (tags i) (taps i).tail 103 (pivot i) (dest i)

set_option maxRecDepth 4000 in
theorem separate : ∀ i : Fin 3,
    (103 : Wire) ≠ pivot i ∧ dest i ≠ 103 ∧ dest i ≠ pivot i ∧
    103 ∉ tags i ∧ pivot i ∉ (taps i).tail ∧ 103 ∉ (taps i).tail ∧
    dest i ∉ tags i ∧ dest i ∉ (taps i).tail := by decide +kernel

set_option maxRecDepth 4000 in
private theorem correction_tags : ∀ (slot : Fin 22) (i : Fin 3),
    xorAt (flags20 74 slot.val) (tags i) = decide (i.val < slot.val - 1) := by decide +kernel

def Flags (slot : Fin 22) (s : State) : Prop :=
  ∀ q, 74 ≤ q → s.basis q = flags20 74 slot.val q

def corrected (slot : Fin 22) (i : Fin 3) (s : State) : State :=
  ⟨s.phase, writeBit s.basis (dest i)
    (s.basis (dest i) ^^ (decide (i.val < slot.val - 1) && xorAt s.basis (taps i)))⟩

theorem correction_run (slot : Fin 22) (i : Fin 3) (s : State) (m : List Bool)
    (h : Flags slot s) : run (correction i) m s = corrected slot i s := by
  obtain ⟨ab, ta, tb, atags, btaps, ataps, ttags, ttaps⟩ := separate i
  have hot : xorAt s.basis (tags i) = decide (i.val < slot.val - 1) := by
    rw [← correction_tags slot i]
    apply xorAt_agree
    intro q hq
    change q ∈ List.range' (75 + i.val) (20 - i.val) at hq
    have lower : 75 + i.val ≤ q := (List.mem_range'_1.mp hq).1
    exact h q (le_trans (le_trans (by decide : 74 ≤ 75) (Nat.le_add_right 75 i.val)) lower)
  have size : ∀ j : Fin 3, taps j = pivot j :: (taps j).tail := by decide +kernel
  rw [correction, coherent_run _ _ _ _ _ ab ta tb atags btaps ataps ttags ttaps,
    h 103 (by decide), hot]
  have zero : flags20 74 slot.val 103 = false := by simp [flags20]
  have parity : xorAt s.basis (taps i) = (s.basis (pivot i) ^^ xorAt s.basis (taps i).tail) := by
    exact congrArg (xorAt s.basis) (size i)
  simp only [corrected, zero, Bool.false_xor, parity]

private theorem factors_used : ∀ pair ∈ factors, UsedField20 pair.1 := by
  intro pair hp
  unfold UsedField20
  simp only [factors, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem factors_extent : extent20 factors = 71 := by decide +kernel

theorem scalar_run (r : Rows) (size : r.size = 74) (mirror : Bool) (slot : Fin 22)
    (x : Nat → Bool) (dim : Nat) (ph : Bool) (m : List Bool) :
    run (components20 74 mirror 0 factors) m (frame20 r x dim slot.val ph) =
      frame20 (componentRows20 mirror slot.val 0 factors r) x dim slot.val ph := by
  rw [← size]
  exact frame_components20 r mirror 0 slot.val dim factors
    (lt_trans slot.isLt (by decide)) (by simp [size, factors_extent]) factors_used x ph m

def shiftPort (q : Wire) : Wire := [71,72,73,75,76,103][q]?.getD 0

def shiftProgram (mirror : Bool) : Program :=
  renameProgram shiftPort (LateQuotientShift.program false mirror)

abbrev QuotientFrame (mirror : Bool) (slot : Fin 22) (word : Fin 16) (s : State) : Prop :=
  LateQuotientShift.Frame false mirror shiftPort (LateQuotientShift.capShift (slot.val-1)) word s

private theorem shift_fit : ∀ a ∈ LateQuotientShift.ports false,
    ∀ b ∈ LateQuotientShift.ports false, shiftPort a = shiftPort b → a = b := by
  have finite : ∀ a b : Fin 6, shiftPort a.val = shiftPort b.val → a = b := by decide +kernel
  intro a ha b hb eq
  exact congrArg Fin.val (finite ⟨a, Finset.mem_range.mp ha⟩ ⟨b, Finset.mem_range.mp hb⟩ eq)

theorem shift_run (mirror : Bool) (slot : Fin 22) (word : Fin 16) (s : State) (m : List Bool)
    (input : QuotientFrame mirror slot word s) :
    let out := run (shiftProgram mirror) m s
    out.phase = s.phase ∧ QuotientFrame (!mirror) slot word out ∧
    ∀ q, q ∉ (LateQuotientShift.ports false).image shiftPort → out.basis q = s.basis q :=
  LateQuotientShift.placed_run false mirror shiftPort shift_fit _ _ s m input

theorem shift_eq_of_frames (mirror : Bool) (slot : Fin 22) (word : Fin 16)
    (s t : State) (m : List Bool) (input : QuotientFrame mirror slot word s)
    (out : QuotientFrame (!mirror) slot word t) (phase : t.phase = s.phase)
    (agree : ∀ q, q ∉ (LateQuotientShift.ports false).image shiftPort → t.basis q = s.basis q) :
    run (shiftProgram mirror) m s = t := by
  obtain ⟨hp, result, outside⟩ := shift_run mirror slot word s m input
  apply State.extensionality
  · exact hp.trans phase.symm
  · funext q
    by_cases inside : q ∈ (LateQuotientShift.ports false).image shiftPort
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp inside
      exact (result i hi).trans (out i hi).symm
    · exact (outside q inside).trans (agree q inside).symm

def order (mirror : Bool) : List (Fin 3) := if mirror then [2,1,0] else [0,1,2]
def corrections (mirror : Bool) : Program := (order mirror).flatMap correction

private theorem correction_reverse (i : Fin 3) : (correction i).reverse = correction i := by
  simp [correction, coherentStep, List.reverse_append, List.append_assoc]

theorem corrections_reverse : (corrections false).reverse = corrections true := by
  simp [corrections, order, List.flatMap_cons, List.reverse_append, correction_reverse, List.append_assoc]

private theorem corrected_flags (slot : Fin 22) (i : Fin 3) (s : State) (h : Flags slot s) :
    Flags slot (corrected slot i s) := by
  intro q hq
  have below : dest i < (74 : Nat) := by
    change 71 + i.val < 74
    exact Nat.add_lt_add_left i.isLt 71
  have ne : q ≠ dest i := Nat.ne_of_gt (lt_of_lt_of_le below hq)
  simpa [corrected, writeBit, Function.update_of_ne ne] using h q hq

private theorem correction_list (xs : List (Fin 3)) (slot : Fin 22) (s : State) (m : List Bool)
    (flags : Flags slot s) : run (xs.flatMap correction) m s =
      xs.foldl (fun u i => corrected slot i u) s := by
  induction xs generalizing s m with
  | nil => rfl
  | cons i tail ih =>
    rw [List.flatMap_cons, run_append, correction_run slot i s _ flags]
    exact ih _ _ (corrected_flags slot i s flags)

theorem corrections_run (mirror : Bool) (slot : Fin 22) (s : State) (m : List Bool)
    (flags : Flags slot s) : run (corrections mirror) m s =
      (order mirror).foldl (fun u i => corrected slot i u) s :=
  correction_list _ slot s m flags

/-- The middle omits only the outer basis changes. The inverse uses the existing inverse scalar emitter. -/
def middle (mirror : Bool) : Program :=
  if mirror then corrections true ++ (shiftProgram true ++ components20 74 true 0 factors)
  else components20 74 false 0 factors ++ (shiftProgram false ++ corrections false)

end ECDSAAdd.Entrant.StairPacket.LateResidue20_345

namespace ECDSAAdd.Entrant.StairPacket.LateResidue20_345.Caller

open ECDSAAdd CRTBarrel20 CRTBarrel20.Matrix20

/-- Exact coordinate rows of the fixed 3,386-CNOT window-345 plan. -/
def outerRows : Rows := #[
  18889465931478580854783, 12592977287652387236522, 3777893186295716170956, 2518595457530477447304, 4444580219171430789360,
  2963053479447620526240, 3555664175337144631488, 2370442783558096420992, 14185474415468350603008, 9456982943645567068672,
  14699973487531969536, 9799982325021313024, 17294086455919964160, 11529390970613309440, 13835269164735971328,
  9223512776490647552, 5996655851263041541201, 11993311702526083082402, 1499163962815760385300, 2998327925631520770600,
  11601404272876608713961, 12345084033958442605882, 5800702136438304356980, 11155196416227508378809, 3420926900976435902834,
  15022331173853044616796, 15811071569037844084113, 9059933670434198331058, 18119867340868396662116, 17350268750258212469448,
  7951942291293543635697, 15903884582587087271394, 12918303233695593688004, 3975971145646771817848, 1828012832078572340785,
  3046688053464287234642, 5484038496235717022356, 10358739381778576597784, 2810430526101550658145, 5620861052203101316290,
  14041481984504427592676, 6682037143243584013736, 10849948228790065756464, 5323058892628014957121, 10646117785256029914242,
  2402769639033478973700, 665382361578501869640, 1330764723157003739280, 2661529446314007478560, 110734534038956018689,
  184557556731593364482, 332203602116868056068, 627495692887417439240, 1218079874428516205584, 2399248237510713738272,
  4761584963675108803648, 9486258416003898934400, 46139389182898341120, 55367267019478009344, 55346988445304107009,
  92244980742173511682, 166040965335912321028, 313632934523389939720, 608816872898345177104, 1199184749648255651872,
  2379920503148076601408, 4741392010147718500480, 9464335024147002298624, 20755120666989040128, 23061245185543377920,
  27673494222652053504, 11805916207174113034240, 4722366482869645213696, 9444732965739290427392
]

def pivotPlan : List (Nat × Nat) := [(0,577032791557996544), (1,1731098374673989633), (2,2885163957789982721), (3,8655491873249361927), (4,9809557394172411905), (5,29428661489010212883), (6,49047266071609933845), (7,147141363885011042431), (8,148295425077932261377), (9,444885615916550652163), (10,741181347868065399045), (11,2222392260488450541327), (12,2203388349739945754897), (13,1889524196247779611443), (14,1572963393713206531413), (15,4053153371320713215), (18,5206894048749551617), (19,10413788097464500226), (18,26033822906098712581), (19,52067629070246084618), (22,109341227425657585685), (21,218274316109428162602), (22,472547639397563695211), (23,617743758791301070999), (24,1836226169632422691257), (25,1050131890227798737778), (26,1487851156980328760947), (29,258271640698016303765), (29,1229613356756616616396), (29,2262653596661011985304), (30,86000163360994586021), (31,171999698952389319498), (32,578655484156510339195), (33,946013352109077673497), (36,1981485175773112883933), (37,759577321250816636346), (36,296489614655877678099), (37,1389242293418569028347), (39,37066682302038376235), (39,74132865425797742166), (40,184755951228904833927), (41,480134338015484934879), (42,1070007922333069117551), (43,2250674460752766004495), (46,2102829757892725946129), (47,517282915613100174882), (48,1034565831226200349764), (47,852631909286148007905), (48,68548321926609116978), (49,791952396457189263031), (50,2347089831024689531865), (51,800246402773831438597), (52,1600492805547662877194), (53,1521755439635453133844), (54,2164724215446325897345), (55,392797953412572795138), (56,785595906825145590276), (57,1266876844347648513959), (58,1902553956435314310369), (60,593151930549496031853), (61,1186303861098992063706), (61,1753677227015390299097), (63,1734876300897772261553), (63,1833922253025655150695), (64,664213985880102027549), (65,1328427971760204055098), (66,177471079794834924555), (67,354942159589669849110), (68,709884319179339698220), (69,1419768638358679396440), (70,355829032688239732953), (71,815141699285921036763), (72,1630283398571842073526), (73,3260566797143684147052)]

private def reversePivot (row : Nat × Nat) (i : Nat) : List (Wire × Wire) :=
  (if row.1 = i then [] else [(i,row.1),(row.1,i),(i,row.1)]) ++
    (selected 74 row.2).map (fun q => (i,q))

def outerOps : List (Wire × Wire) :=
  (pivotPlan.zipIdx.flatMap (fun (row,i) => reversePivot row i)).reverse

/-- Supply this equality from a packed receipt for the same gate order. -/
abbrev BasisCertificate : Prop := applyOps outerOps (units 74) = outerRows

abbrev BasisBounds : Prop :=
  ∀ pair ∈ outerOps, pair.1 < 74 ∧ pair.2 < 74 ∧ pair.1 ≠ pair.2

private abbrev shift (slot : Fin 22) : Nat := slot.val - 1
private abbrev dim (slot : Fin 22) : Nat := 74 - shift slot
private abbrev clip (slot : Fin 22) (k q : Nat) : Nat :=
  clipShift (dim slot) k (read outerRows q)

private def coded (slot : Fin 22) (k : Nat) : Rows :=
  outerRows.map (clipShift (dim slot) k)

private def scalarFrame (slot : Fin 22) : Rows :=
  Array.ofFn (fun q : Fin 74 => clip slot (if q.val < 71 then shift slot else 0) q.val)

/-- The shared wide primary action supplies these exact row equalities. -/
abbrev ScalarAction : Prop := ∀ slot : Fin 22,
  componentRows20 false slot.val 0 factors (coded slot 0) = scalarFrame slot ∧
  componentRows20 true slot.val 0 factors (scalarFrame slot) = coded slot 0

def logical (mirror : Bool) : Program :=
  cnotProgram outerOps ++ middle mirror ++ (cnotProgram outerOps).reverse

abbrev CoordinateAction : Prop := BasisCertificate → BasisBounds → ScalarAction →
  ∀ (slot : Fin 22) (mirror : Bool) (x : Nat → Bool) (ph : Bool) (t : List Bool),
    run (logical mirror) t
      (frame20 (plain20 74 (dim slot) (entryShift mirror slot.val)) x (dim slot) slot.val ph) =
      frame20 (plain20 74 (dim slot) (exitShift mirror slot.val)) x (dim slot) slot.val ph


/-- The old caller supplies all four fields immediately before the barrel. -/
structure Admitted (mirror : Bool) (slot : Fin 22) (v : Nat) (s : State) : Prop where
  small : v < 2 ^ (74 - (slot.val - 1))
  bank : HighBankBarrel.holds (Shadow20.bankW20 345) 74 (v <<< entryShift mirror slot.val) s
  tags : ∀ k < 21, s.basis (Shadow20.tagsP20.getD k 0) = decide (slot.val = k + 1)
  scratch : ∀ k < 10, s.basis (Shadow20.poolW20 345 (22 + k)) = false

abbrev Scope (mirror : Bool) : Prop := wires (logical mirror) ⊆ Finset.range 105

def physical (mirror : Bool) : Program := renameProgram (Shadow20.place20 345) (logical mirror)

private def packedRowsWord : Nat := 0x200000000000000000000000000000000000100000000000000000000000000000000000280000000000000000000000000000000000001800c00600300180000000000000000000001400a00500280140000000000000000000001200900480240120000000000000000000201100880440220110000000000000000000101080840420210108000000000000000000081040820410208104000000000000000000041020810408204102000000000000000000021010808404202101000000000000000000011008804402201100800000000000000000009004802401200900400000000000000000005002801400a00500200000000000000000003001800c0060030010000000000000000000300600c01803006000000000000000000000280500a01402805000000000000000000020240480901202404800000000000000000010220440881102204400000000000000000008210420841082104200000000000000000004208410821042084100000000000000000002204408811022044080000000000000000001202404809012024040000000000000000000a0140280500a014020000000000000000000600c0180300600c010000000000000000009048241209048241200000000000000000004824120904824120900000000000000000002412090482412090480000000000000000008241209048241209040000000000000000024120904824120904820000000000000000012090482412090482410000000000000000024c2d477c985a8ef9300000000000000000016a3be4c2d477c985a8000000000000000002f930b51df2616a3be400000000000000000130b51df2616a3be4c2000000000000000000985a8ef930b51df261000000000000000002318c6318c6318c6318000000000000000001294a5294a5294a5294000000000000000000a5294a5294a5294a520000000000000000006318c6318c6318c631000000000000000000d789af135e26bc4d78000000000000000002bc4d789af135e26bc40000000000000000035e26bc4d789af135e2000000000000000001af135e26bc4d789af1000000000000000003ac8f591eb23d647ac8000000000000000003d647ac8f591eb23d64000000000000000001eb23d647ac8f591eb2000000000000000003591eb23d647ac8f5910000000000000000032e5cb972e5cb972e5c000000000000000000b972e5cb972e5cb9720000000000000000025cb972e5cb972e5cb90000000000000000013a74e9d3a74e9d3a740000000000000000029d3a74e9d3a74e9d3a00000000000000000274e9d3a74e9d3a74e9000000000000000000a28a28a28a28a28a280000000000000000005145145145145145140000000000000000028a28a28a28a28a28a200000000000000000145145145145145145100000000000000000000800080008000800000000000000000000000c000c000c000c00000000000000000000000a000a000a000a00000000000000000000000f000f000f000f00000000000000000000000880088008800880000000000000000000000cc00cc00cc00cc0000000000000000000200aa00aa00aa00aa0000000000000000000300ff00ff00ff00ff00000000000000000000808080808080808080000000000000000000c0c0c0c0c0c0c0c0c0000000000000000000a0a0a0a0a0a0a0a0a0000000000000000000f0f0f0f0f0f0f0f0f0000000000000000000888888888888888888000000000000000000cccccccccccccccccc000000000000000002aaaaaaaaaaaaaaaaaa000000000000000003ffffffffffffffffff

set_option maxRecDepth 5000 in
private theorem pivot_bounds : ∀ v ∈ pivotPlan.zipIdx,
    v.1.1 < 74 ∧ v.2 < 74 ∧ v.1.2.testBit v.2 = false := by
  decide +kernel

namespace PackedBasis

open CRTBarrel20.Packed20

/-- One spill followed by the three CNOTs of the original swap, if required. -/
def steps (n : Nat) (v : (Nat × Nat) × Nat) : List ((Nat × Nat) × Nat) :=
  let ((j,mask),i) := v
  [((n,mask),i)] ++ (if i = j then [] else [((i,0),j),((j,0),i),((i,0),j)])

private def emit (n : Nat) (v : (Nat × Nat) × Nat) : List (Wire × Wire) :=
  (CRTBarrel20.elimStep n v.2 v.1).reverse

private def rowSteps : List ((Nat × Nat) × Nat) := pivotPlan.zipIdx.reverse.flatMap (steps 74)

private theorem emit_pivot (j mask i : Nat) (hj : j < 74) (hi : i < 74) :
    (steps 74 ((j,mask),i)).flatMap (emit 74) = (reversePivot (j,mask) i).reverse := by
  by_cases h : i = j
  · subst j
    simp [steps,emit,reversePivot,CRTBarrel20.elimStep,CRTBarrel20.selected]
  · simp [steps,emit,reversePivot,CRTBarrel20.elimStep,CRTBarrel20.selected,
      h,Ne.symm h,hj,hi,List.append_assoc]

private theorem emit_rows : rowSteps.flatMap (emit 74) = outerOps := by
  have fold (xs : List ((Nat × Nat) × Nat))
      (bounds : ∀ v ∈ xs, v.1.1 < 74 ∧ v.2 < 74) :
      (xs.flatMap (steps 74)).flatMap (emit 74) =
        xs.flatMap (fun (row,i) => (reversePivot row i).reverse) := by
    induction xs with
    | nil => rfl
    | cons v tail ih =>
      obtain ⟨⟨j,mask⟩,i⟩ := v
      obtain ⟨hj,hi⟩ := bounds ((j,mask),i) (List.mem_cons_self ..)
      rw [List.flatMap_cons,List.flatMap_append,List.flatMap_cons,emit_pivot j mask i hj hi]
      rw [ih (fun v hv => bounds v (List.mem_cons_of_mem _ hv))]
  unfold rowSteps outerOps
  rw [fold _ (fun v hv => ⟨(pivot_bounds v (List.mem_reverse.mp hv)).1,
    (pivot_bounds v (List.mem_reverse.mp hv)).2.1⟩)]
  exact (List.reverse_flatMap ..).symm

/-- The grouped packed reflection, generalized from a zip-indexed plan to exact row steps. -/
private theorem coordinates_steps (n : Nat) (xs : List ((Nat × Nat) × Nat))
    (good : ∀ v ∈ xs, v.2 < n ∧ v.1.2.testBit v.2 = false)
    (target : CRTBarrel20.Matrix20.Rows) (size : target.size = n) (narrow : n ≤ width) (word : Nat)
    (receipt : xs.foldl (quickStep n) (identityWord width n) = word)
    (rows : ∀ j : Fin n, digit width word j.val = CRTBarrel20.Matrix20.read target j.val) :
    CRTBarrel20.Matrix20.applyOps (xs.flatMap (emit n)) (CRTBarrel20.Matrix20.units n) = target := by
  have carry (xs : List ((Nat × Nat) × Nat)) (x : Nat) (r : CRTBarrel20.Matrix20.Rows)
      (size : r.size = n) (agree : Matches x r)
      (good : ∀ v ∈ xs, v.2 < n ∧ v.1.2.testBit v.2 = false) :
      Matches (xs.foldl (quickStep n) x) (CRTBarrel20.Matrix20.applyOps (xs.flatMap (emit n)) r) := by
    induction xs generalizing x r with
    | nil => exact agree
    | cons v xs ih =>
      obtain ⟨⟨donor,mask⟩,i⟩ := v
      have use := good ((donor,mask),i) (by simp)
      rw [List.foldl_cons,List.flatMap_cons]
      unfold CRTBarrel20.Matrix20.applyOps
      rw [List.foldl_append]
      change Matches (xs.foldl _ _) (CRTBarrel20.Matrix20.applyOps _
        (CRTBarrel20.Matrix20.applyOps (CRTBarrel20.elimStep n i (donor,mask)).reverse r))
      rw [CRTBarrel20.Packed20.backward_row n i donor mask r size use.2]
      apply ih _ _ ((pivotBack_size ..).trans size) _
        (fun v hv => good v (List.mem_cons_of_mem _ hv))
      rw [CRTBarrel20.Packed20.quickStep_eq]
      exact matches_step n x r ((donor,mask),i) size use.1 agree
  have base : Matches (identityWord width n) (CRTBarrel20.Matrix20.units n) := by
    intro q hq
    have sq : q < n := by simpa [CRTBarrel20.Matrix20.units] using hq
    simpa [CRTBarrel20.Matrix20.units,CRTBarrel20.Matrix20.read,sq,identityWord] using
      (digit_units width n 0 q (by simpa using narrow) sq).symm
  have matched := carry xs (identityWord width n) (CRTBarrel20.Matrix20.units n)
    (by simp [CRTBarrel20.Matrix20.units]) base good
  rw [receipt] at matched
  have os : (CRTBarrel20.Matrix20.applyOps (xs.flatMap (emit n)) (CRTBarrel20.Matrix20.units n)).size = n := by
    simp [CRTBarrel20.Matrix20.units]
  apply Array.ext (os.trans size.symm)
  intro q ho ht
  have eq := (matched q ho).trans (rows ⟨q,os ▸ ho⟩)
  simpa only [CRTBarrel20.Matrix20.read,Array.getElem?_eq_getElem ho,Array.getElem?_eq_getElem ht,
    Option.getD_some] using eq

set_option maxRecDepth 5000 in
private theorem step_shape : ∀ v ∈ rowSteps, v.2 < 74 ∧ v.1.2.testBit v.2 = false := by
  decide +kernel

set_option maxRecDepth 8000 in
private theorem packed_receipt : rowSteps.foldl (quickStep 74) (identityWord width 74) = packedRowsWord := by
  decide +kernel

set_option maxRecDepth 8000 in
private theorem packed_digits : ∀ q : Fin 74,
    digit width packedRowsWord q.val = CRTBarrel20.Matrix20.read outerRows q.val := by
  decide +kernel

end PackedBasis

/-- Exact coordinates of the original swap and spill basis tape. -/
theorem basis_certificate : BasisCertificate := by
  have proved := PackedBasis.coordinates_steps 74 PackedBasis.rowSteps PackedBasis.step_shape outerRows
    (by rfl) (by decide) packedRowsWord PackedBasis.packed_receipt PackedBasis.packed_digits
  rw [PackedBasis.emit_rows] at proved
  exact proved

namespace ScalarPremise

open CRTBarrel20.Packed20

private theorem outer_size : outerRows.size = 74 := rfl

private theorem coded_size (slot : Fin 22) : (coded slot 0).size = 74 := by
  simp [coded,outer_size]

private theorem scalar_size (slot : Fin 22) : (scalarFrame slot).size = 74 := by
  simp [scalarFrame]

private theorem coded_read (slot : Fin 22) (q : Nat) (low : q < 74) :
    read (coded slot 0) q = clip slot 0 q := by
  simp [coded,clip,Matrix20.read,outer_size,low]

private theorem scalar_read (slot : Fin 22) (q : Nat) (low : q < 74) :
    read (scalarFrame slot) q = clip slot (if q < 71 then shift slot else 0) q := by
  simp [scalarFrame,Matrix20.read,low]

set_option maxRecDepth 5000 in
private theorem prefix_table : residueTable 74 outerRows 0 factors = true := by
  decide +kernel

private theorem extent : extent20 factors = 71 := by decide +kernel

private theorem scalar_direction (slot : Fin 22) (mirror : Bool) :
    let input := if mirror then scalarFrame slot else coded slot 0
    let output := if mirror then coded slot 0 else scalarFrame slot
    componentRows20 mirror slot.val 0 factors input = output := by
  intro input output
  have inputSize : input.size = 74 := by cases mirror <;> simp [input,coded_size,scalar_size]
  have outputSize : output.size = 74 := by cases mirror <;> simp [output,coded_size,scalar_size]
  apply componentRows_split 74 71 (dim slot) slot mirror outerRows input output outer_size
    inputSize outputSize (by decide) (Nat.le_refl _) (by decide) factors extent prefix_table
  · intro q hq
    cases mirror
    · simpa [input,entryShift] using coded_read slot q hq
    · exact scalar_read slot q hq
  · intro q hq
    cases mirror
    · exact scalar_read slot q hq
    · simpa [output,exitShift] using coded_read slot q hq

theorem scalar_action : ScalarAction := fun slot =>
  ⟨scalar_direction slot false,scalar_direction slot true⟩

end ScalarPremise

theorem basis_bounds : BasisBounds := by
  intro pair hp
  obtain ⟨⟨⟨j,mask⟩,i⟩,listed,step⟩ := List.mem_flatMap.mp (List.mem_reverse.mp hp)
  have ⟨hj,hi,clear⟩ := pivot_bounds _ listed
  change pair ∈ (if j = i then [] else [(i,j),(j,i),(i,j)]) ++
    (selected 74 mask).map (fun q => (i,q)) at step
  rcases List.mem_append.mp step with swap | spill
  · by_cases same : j = i
    · simp [same] at swap
    · simp only [if_neg same, List.mem_cons, List.not_mem_nil, or_false] at swap
      rcases swap with rfl | rfl | rfl
      · exact ⟨hi,hj,Ne.symm same⟩
      · exact ⟨hj,hi,same⟩
      · exact ⟨hi,hj,Ne.symm same⟩
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp spill
    change q ∈ (List.range 74).filter mask.testBit at hq
    obtain ⟨within,bit⟩ := List.mem_filter.mp hq
    refine ⟨hi,List.mem_range.mp within,?_⟩
    intro eq
    change i = q at eq
    subst q
    change mask.testBit i = false at clear
    simp [clear] at bit

private theorem append_scope {p q : Program}
    (hp : wires p ⊆ Finset.range 105) (hq : wires q ⊆ Finset.range 105) :
    wires (p ++ q) ⊆ Finset.range 105 := by
  rw [wires_append]
  exact Finset.union_subset hp hq

private theorem cnot_scope (pairs : List (Wire × Wire))
    (bounds : ∀ pair ∈ pairs, pair.1 < 74 ∧ pair.2 < 74 ∧ pair.1 ≠ pair.2) :
    wires (cnotProgram pairs) ⊆ Finset.range 105 := by
  have fits : Fits (· < 105) (cnotProgram pairs) := by
    intro gate hg
    obtain ⟨⟨a,b⟩,hpair,rfl⟩ := List.mem_map.mp hg
    obtain ⟨ha,hb,sep⟩ := bounds (a,b) hpair
    refine ⟨sep,?_⟩
    intro q hq
    simp only [Instr.wires,Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact Nat.lt_trans ha (by decide : 74 < 105)
    · exact Nat.lt_trans hb (by decide : 74 < 105)
  exact fun q hq => Finset.mem_range.mpr (CRTBarrel20.support fits q hq)

private theorem basis_scope : wires (cnotProgram outerOps) ⊆ Finset.range 105 :=
  cnot_scope outerOps basis_bounds

private theorem factors_used : ∀ pair ∈ factors, UsedField20 pair.1 := by
  intro pair hp
  unfold UsedField20
  simp only [factors, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem scalar_scope (mirror : Bool) : wires (components20 74 mirror 0 factors) ⊆ Finset.range 105 := by
  have fits := CRTBarrel20.fitsComponents 74 mirror 0 factors (by decide +kernel) factors_used
  exact fun q hq => Finset.mem_range.mpr (CRTBarrel20.support fits q hq)

private theorem shift_scope (mirror : Bool) : wires (shiftProgram mirror) ⊆ Finset.range 105 := by
  cases mirror <;> decide +kernel

set_option maxRecDepth 7000 in
private theorem correction_scope_forward : wires (corrections false) ⊆ Finset.range 105 := by
  intro q hq
  exact Finset.mem_range.mpr (of_decide_eq_true
    (StairWireCheck.allSites_sound (fun w => decide (w < 105)) _ (by decide +kernel) q hq))

private theorem correction_scope (mirror : Bool) : wires (corrections mirror) ⊆ Finset.range 105 := by
  cases mirror
  · exact correction_scope_forward
  · simpa only [← corrections_reverse, wires_reverse] using correction_scope_forward

/-- Scope of both emitted gate orders, including the scalar correction wires. -/
theorem logical_scope (mirror : Bool) : Scope mirror := by
  have rev : wires (cnotProgram outerOps).reverse ⊆ Finset.range 105 := by
    rw [wires_reverse]
    exact basis_scope
  have body : wires (middle mirror) ⊆ Finset.range 105 := by
    cases mirror
    · exact append_scope (scalar_scope false) (append_scope (shift_scope false) (correction_scope false))
    · exact append_scope (correction_scope true) (append_scope (shift_scope true) (scalar_scope true))
  change wires ((cnotProgram outerOps ++ middle mirror) ++ (cnotProgram outerOps).reverse) ⊆ Finset.range 105
  exact append_scope (append_scope basis_scope body) rev

private def parityRow (i : Fin 3) : Nat := [11805916207174113034241,4722366482869645213699,9444732965739290427399][i.val]?.getD 0

private def raised (slot : Fin 22) (i : Nat) : Nat :=
  if shift slot ≤ i then clip slot 0 (71 + (i - shift slot)) else 0

private def layer (slot : Fin 22) (done : Nat) : Rows :=
  Array.ofFn (fun q : Fin 74 =>
    if q.val < 71 ∨ q.val - 71 < done then clip slot (shift slot) q.val
    else raised slot (q.val - 71))

private theorem rows_size : outerRows.size = 74 := rfl
@[simp] private theorem coded_size (slot : Fin 22) (k : Nat) : (coded slot k).size = 74 := by
  simp [coded, rows_size]
@[simp] private theorem scalar_size (slot : Fin 22) : (scalarFrame slot).size = 74 := by
  simp [scalarFrame]
@[simp] private theorem layer_size (slot : Fin 22) (done : Nat) : (layer slot done).size = 74 := by
  simp [layer]

private theorem coded_read (slot : Fin 22) (k q : Nat) (h : q < 74) :
    read (coded slot k) q = clip slot k q := by
  simp [coded, clip, Matrix20.read, rows_size, h]

private theorem scalar_read (slot : Fin 22) (q : Nat) (h : q < 74) :
    read (scalarFrame slot) q = clip slot (if q < 71 then shift slot else 0) q := by
  simp [scalarFrame, Matrix20.read, h]

private theorem layer_read (slot : Fin 22) (done q : Nat) (h : q < 74) :
    read (layer slot done) q =
      if q < 71 ∨ q - 71 < done then clip slot (shift slot) q else raised slot (q - 71) := by
  simp [layer, Matrix20.read, h]

private theorem layer_done (slot : Fin 22) : layer slot 3 = coded slot (shift slot) := by
  apply Array.ext (by simp)
  intro q hq hc
  have inBank : q < 74 := by simpa only [layer_size] using hq
  have done : q < 71 ∨ q - 71 < 3 := Or.inr (by omega)
  have eq := (layer_read slot 3 q inBank).trans (by simp only [if_pos done]; exact (coded_read slot _ q inBank).symm)
  simpa only [Matrix20.read, Array.getElem?_eq_getElem hq, Array.getElem?_eq_getElem hc, Option.getD_some] using eq

set_option maxRecDepth 5000 in
private theorem parity_certificate : ∀ i : Fin 3,
    (taps i).foldr (fun q z => read outerRows q ^^^ z) 0 = parityRow i := by
  decide +kernel

set_option maxRecDepth 5000 in
private theorem quotient_certificate : ∀ (slot : Fin 22) (i : Fin 3),
    (3 - shift slot ≤ i.val → clip slot 0 (71 + i.val) = 0) ∧
    clip slot (shift slot) (71 + i.val) = raised slot i.val ^^^
      (if i.val < shift slot then clipShift (dim slot) (shift slot) (parityRow i) else 0) := by
  decide +kernel

theorem flags (rs : Rows) (sz : rs.size = 74) (slot : Fin 22)
    (x : Nat → Bool) (ph : Bool) : Flags slot (frame20 rs x (dim slot) slot.val ph) := by
  intro q hq
  simp [frame20, Matrix20.basis, sz, Nat.not_lt_of_ge hq]

private theorem taps_low (i : Fin 3) (q : Wire) (mem : q ∈ taps i) : q < 71 := by
  change q ∈ (List.range 71).filter (fun q => (mask i).testBit q) at mem
  exact List.mem_range.mp (List.mem_filter.mp mem).1

private theorem layer_parity (slot : Fin 22) (x : Nat → Bool) (ph : Bool) (done : Nat) (i : Fin 3) :
    xorAt (frame20 (layer slot done) x (dim slot) slot.val ph).basis (taps i) =
      rowValue x (clipShift (dim slot) (shift slot) (parityRow i)) (dim slot) := by
  have eval (xs : List Wire) (low : ∀ q ∈ xs, q < 71) :
      xorAt (frame20 (layer slot done) x (dim slot) slot.val ph).basis xs =
        rowValue x (clipShift (dim slot) (shift slot) (xs.foldr (fun q z => read outerRows q ^^^ z) 0)) (dim slot) := by
    induction xs with
    | nil => simp [xorAt, clip_zero, rowValue_zero]
    | cons q qs ih =>
      have hlow : q < (71 : Nat) := low q (by simp)
      have hbank : q < (74 : Nat) := Nat.lt_trans hlow (by decide : 71 < 74)
      rw [xorAt, List.foldr_cons, clip_xor, rowValue_xor, ih (fun r hr => low r (List.mem_cons_of_mem _ hr))]
      simp only [frame20, Matrix20.basis, layer_size, if_pos hbank, layer_read slot done q hbank,
        if_pos (Or.inl hlow)]
  exact (eval (taps i) (taps_low i)).trans
    (congrArg (fun z => rowValue x (clipShift (dim slot) (shift slot) z) (dim slot)) (parity_certificate i))

private theorem adjacent_layers (q i : Nat) (apart : q ≠ 71 + i) :
    (q < 71 ∨ q - 71 < i) ↔ (q < 71 ∨ q - 71 < i + 1) := by
  omega

private theorem layer_step (mirror : Bool) (slot : Fin 22) (i : Fin 3) (x : Nat → Bool) (ph : Bool) :
    corrected slot i (frame20 (layer slot (if mirror then i.val + 1 else i.val)) x (dim slot) slot.val ph) =
      frame20 (layer slot (if mirror then i.val else i.val + 1)) x (dim slot) slot.val ph := by
  let current := if mirror then i.val + 1 else i.val
  let next := if mirror then i.val else i.val + 1
  have target : dest i = 71 + i.val := rfl
  apply State.extensionality
  · rfl
  · funext q
    by_cases hit : q = dest i
    · subst q
      have bank : dest i < 74 := Nat.add_lt_add_left i.isLt 71
      have low : ¬ dest i < 71 := Nat.not_lt_of_ge (Nat.le_add_right 71 i.val)
      have index : dest i - 71 = i.val := Nat.add_sub_cancel_left 71 i.val
      have bit (done : Nat) : (frame20 (layer slot done) x (dim slot) slot.val ph).basis (dest i) =
          rowValue x (if i.val < done then clip slot (shift slot) (dest i) else raised slot i.val) (dim slot) := by
        simp only [frame20, Matrix20.basis, layer_size, if_pos bank, layer_read slot done _ bank, low,
          false_or, index]
      have row := (quotient_certificate slot i).2
      change writeBit (frame20 (layer slot current) x (dim slot) slot.val ph).basis (dest i) _ (dest i) =
        (frame20 (layer slot next) x (dim slot) slot.val ph).basis (dest i)
      rw [writeBit, Function.update_self, layer_parity, bit current, bit next, target, row]
      by_cases active : i.val < shift slot
      · cases mirror <;>
          simp [current, next, active, rowValue_xor]
      · cases mirror <;>
          simp [current, next, active]
    · change writeBit (frame20 (layer slot current) x (dim slot) slot.val ph).basis (dest i) _ q =
        (frame20 (layer slot next) x (dim slot) slot.val ph).basis q
      rw [writeBit, Function.update_of_ne hit]
      by_cases bank : q < 74
      · have apart : q ≠ 71 + i.val := fun eq => hit (eq.trans target.symm)
        have adjacent := adjacent_layers q i.val apart
        have same : (q < 71 ∨ q - 71 < current) ↔ (q < 71 ∨ q - 71 < next) := by
          cases mirror
          · exact adjacent
          · exact adjacent.symm
        simp only [frame20, Matrix20.basis, layer_size, if_pos bank, layer_read slot current q bank,
          layer_read slot next q bank, same]
      · simp only [frame20, Matrix20.basis, layer_size, if_neg bank]

private theorem layer_step_forward (slot : Fin 22) (i : Fin 3) (x : Nat → Bool) (ph : Bool) :
    corrected slot i (frame20 (layer slot i.val) x (dim slot) slot.val ph) =
      frame20 (layer slot (i.val + 1)) x (dim slot) slot.val ph :=
  layer_step false slot i x ph

private theorem layer_step_inverse (slot : Fin 22) (i : Fin 3) (x : Nat → Bool) (ph : Bool) :
    corrected slot i (frame20 (layer slot (i.val + 1)) x (dim slot) slot.val ph) =
      frame20 (layer slot i.val) x (dim slot) slot.val ph :=
  layer_step true slot i x ph

private theorem correction_forward (slot : Fin 22) (x : Nat → Bool) (ph : Bool) (t : List Bool) :
    run (corrections false) t (frame20 (layer slot 0) x (dim slot) slot.val ph) =
      frame20 (coded slot (shift slot)) x (dim slot) slot.val ph := by
  rw [corrections_run _ _ _ _ (flags _ (layer_size ..) _ _ _)]
  change corrected slot ⟨2, by decide⟩ (corrected slot ⟨1, by decide⟩
    (corrected slot ⟨0, by decide⟩ _)) = _
  rw [layer_step_forward slot ⟨0, by decide⟩ x ph, layer_step_forward slot ⟨1, by decide⟩ x ph,
    layer_step_forward slot ⟨2, by decide⟩ x ph, layer_done]

private theorem correction_inverse (slot : Fin 22) (x : Nat → Bool) (ph : Bool) (t : List Bool) :
    run (corrections true) t (frame20 (coded slot (shift slot)) x (dim slot) slot.val ph) =
      frame20 (layer slot 0) x (dim slot) slot.val ph := by
  rw [← layer_done, corrections_run _ _ _ _ (flags _ (layer_size ..) _ _ _)]
  change corrected slot ⟨0, by decide⟩ (corrected slot ⟨1, by decide⟩
    (corrected slot ⟨2, by decide⟩ _)) = _
  rw [layer_step_inverse slot ⟨2, by decide⟩ x ph, layer_step_inverse slot ⟨1, by decide⟩ x ph,
    layer_step_inverse slot ⟨0, by decide⟩ x ph]

private def quotientWord (slot : Fin 22) (x : Nat → Bool) : Fin 16 :=
  ⟨fieldWord (3 - shift slot) (fun i => rowValue x (clip slot 0 (71 + i)) (dim slot)),
    lt_of_lt_of_le (fieldWord_small ..) (by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 - shift slot ≤ 4 by omega))⟩

private theorem word_small (slot : Fin 22) (x : Nat → Bool) :
    (quotientWord slot x).val < 2 ^ (3 - shift slot) :=
  fieldWord_small ..

private theorem word_bit (slot : Fin 22) (x : Nat → Bool) (i : Nat) (hi : i < 3) :
    (quotientWord slot x).val.testBit i = rowValue x (clip slot 0 (71 + i)) (dim slot) := by
  by_cases low : i < 3 - shift slot
  · exact fieldWord_bit _ _ _ low
  · have high : 3 - shift slot ≤ i := Nat.le_of_not_lt low
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (word_small slot x)
      (Nat.pow_le_pow_right (by decide : 0 < 2) high)), (quotient_certificate slot ⟨i,hi⟩).1 high]
    exact (rowValue_zero ..).symm

private theorem word_raised (slot : Fin 22) (x : Nat → Bool) (i : Nat) (hi : i < 3) :
    ((quotientWord slot x).val <<< (LateQuotientShift.capShift (shift slot)).val).testBit i =
      rowValue x (raised slot i) (dim slot) := by
  have uncapped : ((quotientWord slot x).val <<< (LateQuotientShift.capShift (shift slot)).val) =
      (quotientWord slot x).val <<< shift slot := by
    by_cases within : shift slot ≤ 4
    · simp [LateQuotientShift.capShift, Nat.min_eq_left within]
    · have z : 3 - shift slot = 0 := by omega
      have small := word_small slot x
      rw [z, Nat.pow_zero] at small
      rw [show (quotientWord slot x).val = 0 by omega]
      simp
  rw [uncapped, Nat.testBit_shiftLeft]
  by_cases moved : shift slot ≤ i
  · simp only [raised, moved, decide_true, Bool.true_and]
    exact word_bit slot x _ (by omega)
  · simp [raised, moved, rowValue_zero]

private theorem shiftPort_low : ∀ i : Fin 3, shiftPort i.val = 71 + i.val := by decide

private theorem selector_projection : ∀ (slot : Fin 22) (q : Fin 6), 3 ≤ q.val →
    74 ≤ shiftPort q.val ∧
    flags20 74 slot.val (shiftPort q.val) =
      LateQuotientShift.admittedBit false false (LateQuotientShift.capShift (shift slot)) 0 q.val := by
  decide +kernel

private theorem quotient_admission (shifted : Bool) (slot : Fin 22) (rs : Rows) (sz : rs.size = 74)
    (x : Nat → Bool) (ph : Bool)
    (qRows : ∀ i : Fin 3, read rs (71 + i.val) =
      if shifted then raised slot i.val else clip slot 0 (71 + i.val)) :
    QuotientFrame shifted slot (quotientWord slot x) (frame20 rs x (dim slot) slot.val ph) := by
  have small : (quotientWord slot x).val <
      2 ^ (LateQuotientShift.quotientWidth false - (LateQuotientShift.capShift (shift slot)).val) := by
    rw [LateQuotientShift.capShift_width]
    exact word_small ..
  apply (LateQuotientShift.frame_iff false shifted shiftPort _ _ _ small).mpr
  intro q hq
  have bound : q < 6 := Finset.mem_range.mp hq
  by_cases low : q < 3
  · have bank : 71 + q < 74 := Nat.add_lt_add_left low 71
    rw [shiftPort_low ⟨q,low⟩]
    simp only [frame20, Matrix20.basis, sz, if_pos bank, qRows ⟨q,low⟩,
      LateQuotientShift.admittedBit, LateQuotientShift.quotientWidth, Bool.false_eq_true, if_false,
      if_pos low]
    cases shifted
    · exact (word_bit slot x q low).symm
    · exact (word_raised slot x q low).symm
  · have projection := selector_projection slot ⟨q,bound⟩ (Nat.le_of_not_lt low)
    have independent : LateQuotientShift.admittedBit false shifted
        (LateQuotientShift.capShift (shift slot)) (quotientWord slot x) q =
        LateQuotientShift.admittedBit false false (LateQuotientShift.capShift (shift slot)) 0 q := by
      simp only [LateQuotientShift.admittedBit, LateQuotientShift.quotientWidth,
        Bool.false_eq_true, if_false, if_neg low]
    exact (flags rs sz slot x ph (shiftPort q) projection.1).trans
      (projection.2.trans independent.symm)

private theorem shift_pair (slot : Fin 22) (x : Nat → Bool) (ph : Bool) (t : List Bool) :
    let left := frame20 (scalarFrame slot) x (dim slot) slot.val ph
    let right := frame20 (layer slot 0) x (dim slot) slot.val ph
    run (shiftProgram false) t left = right ∧ run (shiftProgram true) t right = left := by
  intro left right
  have l : QuotientFrame false slot (quotientWord slot x) left := by
    apply quotient_admission false slot _ (scalar_size slot)
    intro i
    change read (scalarFrame slot) (71 + i.val) = clip slot 0 (71 + i.val)
    rw [scalar_read slot _ (Nat.add_lt_add_left i.isLt 71),
      if_neg (Nat.not_lt_of_ge (Nat.le_add_right 71 i.val))]
  have r : QuotientFrame true slot (quotientWord slot x) right := by
    apply quotient_admission true slot _ (layer_size slot 0)
    intro i
    change read (layer slot 0) (71 + i.val) = raised slot i.val
    have non : ¬ (71 + i.val < 71 ∨ 71 + i.val - 71 < 0) := by omega
    rw [layer_read slot 0 _ (Nat.add_lt_add_left i.isLt 71), if_neg non, Nat.add_sub_cancel_left]
  have agree : ∀ q, q ∉ (LateQuotientShift.ports false).image shiftPort → right.basis q = left.basis q := by
    intro q free
    by_cases known : q < 74
    · have below : q < 71 := by
        by_contra! above
        have eq : 71 + (q - 71) = q := Nat.add_sub_of_le above
        have within : 71 + (q - 71) < 71 + 3 := eq.symm ▸ known
        have high : q - 71 < 3 := Nat.lt_of_add_lt_add_left within
        have port : q - 71 ∈ LateQuotientShift.ports false :=
          Finset.mem_range.mpr (Nat.lt_trans high (by decide : 3 < 6))
        exact free (Finset.mem_image.mpr ⟨q - 71, port, (shiftPort_low ⟨q - 71,high⟩).trans eq⟩)
      simp only [right, left, frame20, Matrix20.basis, layer_size, scalar_size, if_pos known,
        layer_read slot 0 q known, scalar_read slot q known, if_pos below, if_pos (Or.inl below)]
    · have ge := Nat.le_of_not_lt known
      exact (flags _ (layer_size ..) _ _ _ q ge).trans ((flags _ (scalar_size ..) _ _ _ q ge).symm)
  have samePhase : right.phase = left.phase := by
    simp only [right, left, frame20]
  have forwardOut : QuotientFrame (!false) slot (quotientWord slot x) right := by
    change QuotientFrame true slot (quotientWord slot x) right
    exact r
  have inverseOut : QuotientFrame (!true) slot (quotientWord slot x) left := by
    change QuotientFrame false slot (quotientWord slot x) left
    exact l
  have forward : run (shiftProgram false) t left = right :=
    shift_eq_of_frames false slot (quotientWord slot x) left right t l forwardOut samePhase agree
  have inverse : run (shiftProgram true) t right = left :=
    shift_eq_of_frames true slot (quotientWord slot x) right left t r inverseOut samePhase.symm
      (fun q free => (agree q free).symm)
  exact ⟨forward,inverse⟩

private theorem middle_run (scalar : ScalarAction) (slot : Fin 22) (mirror : Bool)
    (x : Nat → Bool) (ph : Bool) (t : List Bool) :
    run (middle mirror) t (frame20 (coded slot (entryShift mirror slot.val)) x (dim slot) slot.val ph) =
      frame20 (coded slot (exitShift mirror slot.val)) x (dim slot) slot.val ph := by
  cases mirror
  · simp only [middle, Bool.false_eq_true, if_false, entryShift, exitShift, run_append]
    rw [scalar_run _ (coded_size ..), (scalar slot).1, (shift_pair slot x ph _).1,
      correction_forward]
  · simp only [middle, if_true, entryShift, exitShift, run_append]
    rw [correction_inverse, (shift_pair slot x ph _).2, scalar_run _ (scalar_size _),
      (scalar slot).2]

private theorem encode_run (coordinates : BasisCertificate) (bounds : BasisBounds) (slot : Fin 22)
    (k : Nat) (x : Nat → Bool) (ph : Bool) (t : List Bool) :
    run (cnotProgram outerOps) t (frame20 (plain20 74 (dim slot) k) x (dim slot) slot.val ph) =
      frame20 (coded slot k) x (dim slot) slot.val ph := by
  have mapped : applyOps outerOps (plain20 74 (dim slot) k) = coded slot k := by
    rw [plain20, apply_map outerOps (clipShift (dim slot) k) (clip_zero (dim slot) k)
      (clip_xor (dim slot) k) (units 74), coordinates, coded]
  have step := run_ops outerOps (plain20 74 (dim slot) k) x (dim slot) (flags20 74 slot.val) ph t
    (fun pair hp => by simpa only [plain20_size] using ⟨(bounds pair hp).1,(bounds pair hp).2.1⟩)
  rw [mapped] at step
  simpa only [frame20, plain20_size, coded_size] using step

private theorem decode_run (coordinates : BasisCertificate) (bounds : BasisBounds) (slot : Fin 22)
    (k : Nat) (x : Nat → Bool) (ph : Bool) (t : List Bool) :
    run (cnotProgram outerOps).reverse t (frame20 (coded slot k) x (dim slot) slot.val ph) =
      frame20 (plain20 74 (dim slot) k) x (dim slot) slot.val ph := by
  have step := reverse_cnots outerOps (fun pair hp => (bounds pair hp).2.2)
    (frame20 (plain20 74 (dim slot) k) x (dim slot) slot.val ph) [] t
  rw [show cnotProgram outerOps.reverse = (cnotProgram outerOps).reverse from List.map_reverse,
    encode_run coordinates bounds] at step
  exact step

/-- All measurement outcomes are allowed. The outer basis is the exact original 3,386-gate model. -/
theorem logical_run (coordinates : BasisCertificate) (bounds : BasisBounds) (scalar : ScalarAction)
    (slot : Fin 22) (mirror : Bool) (x : Nat → Bool) (ph : Bool) (t : List Bool) :
    run (logical mirror) t
      (frame20 (plain20 74 (dim slot) (entryShift mirror slot.val)) x (dim slot) slot.val ph) =
      frame20 (plain20 74 (dim slot) (exitShift mirror slot.val)) x (dim slot) slot.val ph := by
  rw [logical, run_append, run_append, encode_run coordinates bounds, middle_run scalar,
    decode_run coordinates bounds]

private theorem bank_place : ∀ i : Fin 74, Shadow20.place20 345 i.val = Shadow20.bankW20 345 i.val := by
  decide +kernel

private theorem tag_place : ∀ i : Fin 21, Shadow20.place20 345 (74 + i.val) = Shadow20.tagsP20.getD i.val 0 := by
  decide +kernel

private theorem scratch_place : ∀ i : Fin 10,
    Shadow20.place20 345 (95 + i.val) = Shadow20.poolW20 345 (22 + i.val) := by decide +kernel

/-- Transport a logical program over the fixed bank, selector, and scratch placement. -/
private theorem physical_result_program (program : Program) (mirror : Bool)
    (scope : wires program ⊆ Finset.range 105) (slot : Fin 22) (v : Nat) (s : State) (t : List Bool)
    (h : Admitted mirror slot v s)
    (action : run program t
      (frame20 (plain20 74 (dim slot) (entryShift mirror slot.val)) v.testBit (dim slot) slot.val s.phase) =
      frame20 (plain20 74 (dim slot) (exitShift mirror slot.val)) v.testBit (dim slot) slot.val s.phase) :
    HighBankBarrel.Result (Shadow20.bankW20 345) 74 (v <<< exitShift mirror slot.val) s
      (run (renameProgram (Shadow20.place20 345) program) t s) := by
  let f := Shadow20.place20 345
  let pool : Finset Wire := Finset.range 105
  have inj : ∀ a ∈ pool, ∀ b ∈ pool, f a = f b → a = b :=
    fun a ha b hb => placement_inj a b (Finset.mem_range.mp ha) (Finset.mem_range.mp hb)
  have bankBit (k i : Nat) (ik : i < 74) :
      (frame20 (plain20 74 (dim slot) k) v.testBit (dim slot) slot.val s.phase).basis i = (v <<< k).testBit i := by
    simpa only [frame20, Matrix20.basis, plain20_size, if_pos ik] using plain20_bits 74 _ k v i h.small ik
  have other (k q : Nat) (above : 74 ≤ q) (high : q < 105) :
      (frame20 (plain20 74 (dim slot) k) v.testBit (dim slot) slot.val s.phase).basis q = s.basis (f q) := by
    simp only [frame20, Matrix20.basis, plain20_size, if_neg (Nat.not_lt_of_ge above)]
    by_cases tag : q < 95
    · have pos : q - 74 < 21 := by omega
      have hf : f q = Shadow20.tagsP20.getD (q - 74) 0 := by
        simpa only [f, show 74 + (q - 74) = q by omega] using tag_place ⟨q - 74,pos⟩
      rw [hf, h.tags _ pos]
      simp [flags20, above, show q < 74 + 21 by exact tag]
    · have pos : q - 95 < 10 := by omega
      have hf : f q = Shadow20.poolW20 345 (22 + (q - 95)) := by
        simpa only [f, show 95 + (q - 95) = q by omega] using scratch_place ⟨q - 95,pos⟩
      rw [hf, h.scratch _ pos]
      simp [flags20, show ¬ q < 74 + 21 from tag]
  let before := entryShift mirror slot.val
  let after := exitShift mirror slot.val
  let beforeFrame := frame20 (plain20 74 (dim slot) before) v.testBit (dim slot) slot.val s.phase
  let afterFrame := frame20 (plain20 74 (dim slot) after) v.testBit (dim slot) slot.val s.phase
  let out := run (renameProgram f program) t s
  have placeBank (q : Nat) (low : q < 74) : f q = Shadow20.bankW20 345 q := bank_place ⟨q,low⟩
  have agrees : ∀ q ∈ pool, beforeFrame.basis q = s.basis (f q) := by
    intro q hq
    by_cases low : q < 74
    · rw [placeBank q low]
      have logicalBit : beforeFrame.basis q = (v <<< before).testBit q := bankBit before q low
      exact Eq.trans logicalBit (h.bank q low).symm
    · exact other before q (Nat.le_of_not_lt low) (Finset.mem_range.mp hq)
  have moved : out.phase = afterFrame.phase ∧ ∀ q ∈ pool, out.basis (f q) = afterFrame.basis q := by
    have result := run_rename_pool f pool inj program scope t beforeFrame s rfl agrees
    have afterAction : run program t beforeFrame = afterFrame := action
    rw [afterAction] at result
    exact result
  change HighBankBarrel.Result (Shadow20.bankW20 345) 74 (v <<< after) s out
  have phase : afterFrame.phase = s.phase := rfl
  refine ⟨?_,Eq.trans moved.1 phase,?_⟩
  · intro i low
    have within : i ∈ pool := Finset.mem_range.mpr (Nat.lt_trans low (by decide : 74 < 105))
    have bit : out.basis (f i) = (v <<< after).testBit i :=
      Eq.trans (moved.2 i within) (bankBit after i low)
    rwa [placeBank i low] at bit
  · intro q free
    by_cases hit : q ∈ pool.image f
    · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hit
      have above : 74 ≤ a := by
        by_contra! low
        exact free a low (placeBank a low)
      have placed : out.basis (f a) = afterFrame.basis a := moved.2 a ha
      have restored : afterFrame.basis a = s.basis (f a) := other after a above (Finset.mem_range.mp ha)
      exact Eq.trans placed restored
    · have preserved : out.basis q = s.basis q :=
        run_rename_pool_outside f pool program scope t s q hit
      exact preserved

/-- Exact bank result, phase, and frame for the stock window-345 placement. -/
theorem physical_result (logicalRun : CoordinateAction) (coordinates : BasisCertificate) (bounds : BasisBounds) (scalar : ScalarAction)
    (mirror : Bool) (scope : Scope mirror) (slot : Fin 22) (v : Nat) (s : State) (t : List Bool)
    (h : Admitted mirror slot v s) :
    HighBankBarrel.Result (Shadow20.bankW20 345) 74 (v <<< exitShift mirror slot.val) s
      (run (physical mirror) t s) := by
  unfold physical
  exact physical_result_program (logical mirror) mirror scope slot v s t h
    (logicalRun coordinates bounds scalar slot mirror v.testBit s.phase t)


def bounds (mir : Bool) : CRTBarrel20.Count :=
  if mir then ⟨160, 19, 8910⟩ else ⟨160, 19, 8903⟩

theorem width_at_start : Shadow20.liveW20 345 = 74 := by decide +kernel

private theorem basis_fits : Fits (· < 105) (cnotProgram outerOps) := by
  intro instr h
  change instr ∈ outerOps.map (fun (a, b) => Instr.CX a b) at h
  obtain ⟨⟨a,b⟩, member, rfl⟩ := List.mem_map.mp h
  obtain ⟨ha, hb, distinct⟩ := basis_bounds (a,b) member
  refine ⟨distinct, ?_⟩
  intro q hq
  simp only [Instr.wires, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl <;> (unfold Wire at *; omega)

private theorem shift_fits (mir : Bool) : Fits (· < 105) (shiftProgram mir) := by
  apply CRTBarrel20.lateResidueFits
  cases mir <;> decide +kernel

private theorem correction_fits (mir : Bool) : Fits (· < 105) (corrections mir) := by
  have forward : Fits (· < 105) (corrections false) := by
    apply CRTBarrel20.lateResidueFits
    decide +kernel
  cases mir
  · exact forward
  · rw [← corrections_reverse]
    exact CRTBarrel20.fits_reverse forward

theorem program_fits (mir : Bool) : Fits (· < 105) (logical mir) := by
  have b := basis_fits
  have r := CRTBarrel20.fits_reverse b
  have s := shift_fits mir
  have c := correction_fits mir
  have f := CRTBarrel20.fitsComponents 74 mir 0 factors (by decide +kernel) factors_used
  cases mir
  · exact CRTBarrel20.fits_append
      (CRTBarrel20.fits_append b (CRTBarrel20.fits_append f (CRTBarrel20.fits_append s c))) r
  · exact CRTBarrel20.fits_append
      (CRTBarrel20.fits_append b (CRTBarrel20.fits_append c (CRTBarrel20.fits_append s f))) r

private theorem shift_cost (mir : Bool) : count (shiftProgram mir) = ⟨2, 0, 10⟩ := by
  cases mir <;> decide +kernel

private theorem correction_cost (mir : Bool) : count (corrections mir) = ⟨3, 0, 331⟩ := by
  cases mir <;> decide +kernel

private theorem basis_prices :
    count (cnotProgram outerOps) = ⟨0, 0, 2455⟩ ∧
      count (cnotProgram outerOps).reverse = ⟨0, 0, 2455⟩ := by
  have len : outerOps.length = 2455 := by decide +kernel
  have padded := congrArg (fun n => (⟨0, 0, n⟩ : CRTBarrel20.Count)) len
  exact ⟨(CRTBarrel20.count_map_cx Prod.fst Prod.snd outerOps).trans padded,
    (CRTBarrel20.count_map_cx_rev Prod.fst Prod.snd outerOps).trans padded⟩


private theorem append_price {p q : Program} {a b : CRTBarrel20.Count}
    (hp : count p = a) (hq : count q = b) : count (p ++ q) = cadd a b :=
  (CRTBarrel20.count_append p q).trans (congrArg₂ cadd hp hq)

attribute [local irreducible] count cnotProgram components20 outerOps in
theorem costs (mir : Bool) : count (logical mir) = bounds mir := by
  have b := basis_prices.1
  have r := basis_prices.2
  have f := CRTBarrel20.residueFieldPrice 74 mir factors factors_used
  have s := shift_cost mir
  have c := correction_cost mir
  cases mir
  · unfold logical middle
    exact (append_price (append_price b (append_price f (append_price s c))) r).trans
      (by decide +kernel)
  · unfold logical middle
    exact (append_price (append_price b (append_price c (append_price s f))) r).trans
      (by decide +kernel)

theorem placed_exact (mir : Bool) (slot : Fin 22) (v : Nat) (s : State) (tape : List Bool)
    (h : Admitted mir slot v s) :
    HighBankBarrel.Result (Shadow20.bankW20 345) 74 (v <<< exitShift mir slot.val) s
      (run (physical mir) tape s) :=
  physical_result logical_run basis_certificate basis_bounds ScalarPremise.scalar_action
    mir (logical_scope mir) slot v s tape h

end ECDSAAdd.Entrant.StairPacket.LateResidue20_345.Caller
end

end

namespace ECDSAAdd.Entrant.StairPacket.Shadow20
open ECDSAAdd.Arithmetic ECDSAAdd.Arithmetic.MappedCompressed ECDSAAdd.Entrant.IntegerPacket
open ECDSAAdd.Entrant.StairPacket ECDSAAdd.Entrant.StairPacket.Partial ECDSAAdd.Entrant.StairPacket.GateMirror
open ECDSAAdd.Baselines ECDSAAdd.Challenge

def wideLogicalAt (s : Nat) (mir : Bool) : Program :=
  if s = 165 then CRTResidueEarly165.logicalProgram mir
  else if s = 185 then CRTResidueEarly185.logicalProgram mir
  else if s = 205 then CRTResidueEarly205.logicalProgram mir
  else if s = 225 then CRTResidueEarly225.logicalProgram mir
  else if s = 245 then CRTResidueEarly245.logicalProgram mir
  else if s = 265 then LateResidue265.Caller.logical mir
  else if s = 285 then LateResidue285.Caller.logical mir
  else if s = 305 then LateResidue305.Caller.logical mir
  else if s = 325 then LateResidue325.Caller.logical mir
  else if s = 345 then LateResidue20_345.Caller.logical mir
  else CRTBarrel20.logical20 (liveW20 s) mir

def widePriceAt (s : Nat) (mir : Bool) : CRTBarrel20.Count :=
  if s = 165 then CRTResidueEarly165.bounds mir
  else if s = 185 then CRTResidueEarly185.bounds mir
  else if s = 205 then CRTResidueEarly205.bounds mir
  else if s = 225 then CRTResidueEarly225.bounds mir
  else if s = 245 then CRTResidueEarly245.bounds mir
  else if s = 265 then LateResidue265.Caller.bounds mir
  else if s = 285 then LateResidue285.Caller.bounds mir
  else if s = 305 then LateResidue305.Caller.bounds mir
  else if s = 325 then LateResidue325.Caller.bounds mir
  else if s = 345 then LateResidue20_345.Caller.bounds mir
  else CRTBarrel20.listedPrice20 (liveW20 s) mir

def barrel20 (s : Nat) (mir : Bool) : Program := renameProgram (place20 s) (wideLogicalAt s mir)

def barrel20T (s : Nat) (mir : Bool) : Nat := (widePriceAt s mir).t
def barrel20M (s : Nat) (mir : Bool) : Nat := (widePriceAt s mir).m
def barrel20Slots (s : Nat) (mir : Bool) : Nat := (widePriceAt s mir).slots



theorem wideLogical_metrics (j : Fin 10) (mir : Bool) :
    CRTBarrel20.count (wideLogicalAt (start20 j) mir) = widePriceAt (start20 j) mir := by
  by_cases h165 : start20 j = 165
  · simp only [wideLogicalAt, widePriceAt, if_pos h165]
    exact CRTResidueEarly165.costs mir
  by_cases h185 : start20 j = 185
  · simp only [wideLogicalAt, widePriceAt, if_neg h165, if_pos h185]
    exact CRTResidueEarly185.costs mir
  by_cases h205 : start20 j = 205
  · simp only [wideLogicalAt, widePriceAt, if_neg h165, if_neg h185, if_pos h205]
    exact CRTResidueEarly205.costs mir
  by_cases h225 : start20 j = 225
  · simp only [wideLogicalAt, widePriceAt, if_neg h165, if_neg h185, if_neg h205, if_pos h225]
    exact CRTResidueEarly225.costs mir
  by_cases h245 : start20 j = 245
  · simp only [wideLogicalAt, widePriceAt, if_neg h165, if_neg h185, if_neg h205, if_neg h225, if_pos h245]
    exact CRTResidueEarly245.costs mir
  by_cases h265 : start20 j = 265
  · simp only [wideLogicalAt, widePriceAt, if_neg h165, if_neg h185, if_neg h205, if_neg h225, if_neg h245, if_pos h265]
    exact LateResidue265.Caller.costs mir
  by_cases h285 : start20 j = 285
  · simp only [wideLogicalAt, widePriceAt, if_neg h165, if_neg h185, if_neg h205, if_neg h225, if_neg h245, if_neg h265, if_pos h285]
    exact LateResidue285.Caller.costs mir
  by_cases h305 : start20 j = 305
  · simp only [wideLogicalAt, widePriceAt, if_neg h165, if_neg h185, if_neg h205, if_neg h225, if_neg h245, if_neg h265, if_neg h285, if_pos h305]
    exact LateResidue305.Caller.costs mir
  by_cases h325 : start20 j = 325
  · simp only [wideLogicalAt, widePriceAt, if_neg h165, if_neg h185, if_neg h205, if_neg h225, if_neg h245, if_neg h265, if_neg h285, if_neg h305, if_pos h325]
    exact LateResidue325.Caller.costs mir
  by_cases h345 : start20 j = 345
  · simp only [wideLogicalAt, widePriceAt, if_neg h165, if_neg h185, if_neg h205, if_neg h225, if_neg h245, if_neg h265, if_neg h285, if_neg h305, if_neg h325, if_pos h345]
    exact LateResidue20_345.Caller.costs mir
  exfalso; have := j.isLt; unfold start20 at *; omega

theorem barrel20_metrics (j : Fin 10) (mir : Bool) :
    toffoliCount (barrel20 (start20 j) mir) = barrel20T (start20 j) mir ∧
    measurementCount (barrel20 (start20 j) mir) = barrel20M (start20 j) mir ∧
    gateSlots (barrel20 (start20 j) mir) = barrel20Slots (start20 j) mir := by
  have h := (CRTBarrel20.count_rename (place20 (start20 j)) (wideLogicalAt (start20 j) mir)).trans
    (wideLogical_metrics j mir)
  exact ⟨congrArg CRTBarrel20.Count.t h, congrArg CRTBarrel20.Count.m h, congrArg CRTBarrel20.Count.slots h⟩

private theorem wideLogical_fits (j : Fin 10) (mir : Bool) :
    CRTBarrel20.Fits (· < liveW20 (start20 j) + 31) (wideLogicalAt (start20 j) mir) := by
  by_cases h165 : start20 j = 165
  · have width : liveW20 (start20 j) = 94 := (congrArg liveW20 h165).trans CRTResidueEarly165.width_at_start
    rw [wideLogicalAt, if_pos h165, width]
    exact CRTResidueEarly165.program_fits mir
  by_cases h185 : start20 j = 185
  · have width : liveW20 (start20 j) = 104 := (congrArg liveW20 h185).trans CRTResidueEarly185.width_at_start
    rw [wideLogicalAt, if_neg h165, if_pos h185, width]
    exact CRTResidueEarly185.program_fits mir
  by_cases h205 : start20 j = 205
  · have width : liveW20 (start20 j) = 113 := (congrArg liveW20 h205).trans CRTResidueEarly205.width_at_start
    rw [wideLogicalAt, if_neg h165, if_neg h185, if_pos h205, width]
    exact CRTResidueEarly205.program_fits mir
  by_cases h225 : start20 j = 225
  · have width : liveW20 (start20 j) = 123 := (congrArg liveW20 h225).trans CRTResidueEarly225.width_at_start
    rw [wideLogicalAt, if_neg h165, if_neg h185, if_neg h205, if_pos h225, width]
    exact CRTResidueEarly225.program_fits mir
  by_cases h245 : start20 j = 245
  · have width : liveW20 (start20 j) = 123 := (congrArg liveW20 h245).trans CRTResidueEarly245.width_at_start
    rw [wideLogicalAt, if_neg h165, if_neg h185, if_neg h205, if_neg h225, if_pos h245, width]
    exact CRTResidueEarly245.program_fits mir
  by_cases h265 : start20 j = 265
  · have width : liveW20 (start20 j) = 113 :=
      (congrArg liveW20 h265).trans LateResidue265.Caller.width_at_start
    rw [wideLogicalAt, if_neg h165, if_neg h185, if_neg h205, if_neg h225, if_neg h245, if_pos h265, width]
    exact LateResidue265.Caller.program_fits mir
  by_cases h285 : start20 j = 285
  · have width : liveW20 (start20 j) = 104 :=
      (congrArg liveW20 h285).trans LateResidue285.Caller.width_at_start
    rw [wideLogicalAt, if_neg h165, if_neg h185, if_neg h205, if_neg h225, if_neg h245, if_neg h265, if_pos h285, width]
    exact LateResidue285.Caller.program_fits mir
  by_cases h305 : start20 j = 305
  · have width : liveW20 (start20 j) = 94 :=
      (congrArg liveW20 h305).trans LateResidue305.Caller.width_at_start
    rw [wideLogicalAt, if_neg h165, if_neg h185, if_neg h205, if_neg h225, if_neg h245, if_neg h265, if_neg h285, if_pos h305, width]
    exact LateResidue305.Caller.program_fits mir
  by_cases h325 : start20 j = 325
  · have width : liveW20 (start20 j) = 84 :=
      (congrArg liveW20 h325).trans LateResidue325.Caller.width_at_start
    rw [wideLogicalAt, if_neg h165, if_neg h185, if_neg h205, if_neg h225, if_neg h245, if_neg h265, if_neg h285, if_neg h305, if_pos h325, width]
    exact LateResidue325.Caller.program_fits mir
  by_cases h345 : start20 j = 345
  · have width : liveW20 (start20 j) = 74 :=
      (congrArg liveW20 h345).trans LateResidue20_345.Caller.width_at_start
    rw [wideLogicalAt, if_neg h165, if_neg h185, if_neg h205, if_neg h225, if_neg h245, if_neg h265, if_neg h285, if_neg h305, if_neg h325, if_pos h345, width]
    exact LateResidue20_345.Caller.program_fits mir
  exfalso; have := j.isLt; unfold start20 at *; omega

theorem barrel20_phys (j : Fin 10) (mir : Bool) :
    GatePhysical (barrel20 (start20 j) mir) := by
  have hf := wideLogical_fits j mir
  have hr := CRTBarrel20.fits_rename (Q := fun _ => True) (f := place20 (start20 j)) hf
    (fun _ _ => trivial) (fun a ha b hb => place20_inj j a ha b hb)
  intro g hg
  exact (hr g hg).1

theorem barrel20_wires (j : Fin 10) (mir : Bool) (q : Wire)
    (hq : q ∈ wires (barrel20 (start20 j) mir)) :
    (∃ i < liveW20 (start20 j), q = bankW20 (start20 j) i) ∨
    (∃ k < 10, q = poolW20 (start20 j) (22 + k)) ∨
    q ∈ tagsP20 := by
  have hf := wideLogical_fits j mir
  rw [barrel20, renameProgram_support] at hq
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
  have hxlt : x < liveW20 (start20 j) + 31 := CRTBarrel20.support hf x hx
  unfold place20
  by_cases h1 : x < liveW20 (start20 j)
  · left; rw [if_pos h1]; exact ⟨x, h1, rfl⟩
  · by_cases h2 : x < liveW20 (start20 j) + 21
    · right; right
      rw [if_neg h1, if_pos h2, List.getD_eq_getElem _ _ (by rw [tagsP20_length]; unfold Wire at *; omega)]
      exact List.getElem_mem _
    · right; left
      rw [if_neg h1, if_neg h2]
      exact ⟨x - liveW20 (start20 j) - 21, by unfold Wire at *; omega, rfl⟩

theorem barrel20_cov (j : Fin 10) (mir : Bool) :
    WindowCovered.CoveredW (barrel20 (start20 j) mir) := by
  have hg := geom20_facts j
  have hbt : bTopP (start20 j) ≤ 1043 := by unfold bTopP railP; split_ifs <;> omega
  intro q hq
  rw [WindowCovered.dom_iff]
  rcases barrel20_wires j mir q hq with ⟨i, hi, rfl⟩ | ⟨k, hk, rfl⟩ | ht
  · rcases bank20_cases j (i := i) (by omega) with ⟨_, e⟩ | ⟨_, _, e, _, _⟩ | ⟨_, e, _, _⟩
    · rw [e]; unfold Wire at *; omega
    · have hb0 : b0P20 (start20 j) = 787 + sbP20 (start20 j) := rfl; unfold Wire at *; omega
    · unfold Wire at *; omega
  · rcases pool20_cases j (22 + k) with ⟨_, e⟩ | ⟨_, e⟩ <;> (rw [e]; unfold Wire at *; omega)
  · have := tagsP20_range q ht; unfold Wire at *; omega

end ECDSAAdd.Entrant.StairPacket.Shadow20

section
open ECDSAAdd ECDSAAdd.Entrant ECDSAAdd.Arithmetic ECDSAAdd.Entrant.StairPacket
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
namespace ECDSAAdd.Entrant.StairPacket.CRTResidueEarly165
open Arithmetic Shadow20 CRTBarrel20

def j : Fin 10 := 0

def placedProgram (program : Program) : Program := renameProgram (place20 (start20 j)) program

/-- Same placed frame as the active wide caller, with the adjusted high-word headroom. -/
theorem placed_result (program : Program) (mir : Bool) (slot : Fin 22) (v : Nat) (s : State) (tape : List Bool)
    (admitted : v < 2^(wpP20 (start20 j)-1)) (small : v < 2^(94-(slot.val-1)))
    (fit : CRTBarrel20.Fits (· < 125) program)
    (shift : run program tape
      (CRTBarrel20.frame20 (CRTBarrel20.plain20 94 (liveDim slot) (CRTBarrel20.entryShift mir slot.val)) v.testBit (liveDim slot) slot.val s.phase) =
      CRTBarrel20.frame20 (CRTBarrel20.plain20 94 (liveDim slot) (CRTBarrel20.exitShift mir slot.val)) v.testBit (liveDim slot) slot.val s.phase)
    (input : HighBankBarrel.holds (bankW20 (start20 j)) 94 (v <<< CRTBarrel20.entryShift mir slot.val) s)
    (tag : ∀ k < 21, s.basis (tagsP20.getD k 0) = decide (slot.val = k+1))
    (scratch : ∀ k < 10, s.basis (poolW20 (start20 j) (22+k)) = false) :
    HighBankBarrel.Result (bankW20 (start20 j)) 94 (v <<< CRTBarrel20.exitShift mir slot.val) s
      (run (placedProgram program) tape s) := by
  have live : v < 2^(liveDim slot) := by
    change v < 2^74 at admitted
    unfold liveDim
    by_cases bound : 74 ≤ 94-(slot.val-1)
    · rwa [Nat.min_eq_left bound]
    · rwa [Nat.min_eq_right (by omega)]
  have hw : liveW20 (start20 j) = 94 := by decide +kernel
  have hr := placed_from_rows20 94 program (liveDim slot) fit mir slot
    (bankW20 (start20 j)) (fun k => tagsP20.getD k 0) (fun k => poolW20 (start20 j) (22+k))
    (place20 (start20 j))
    (fun i hi => by
      unfold place20
      rw [hw, if_pos hi])
    (fun k hk => by
      unfold place20
      rw [hw, if_neg (by unfold Wire at *; omega), if_pos (by unfold Wire at *; omega)]
      simp only [Nat.add_sub_cancel_left])
    (fun k hk => by
      unfold place20
      rw [hw, if_neg (by unfold Wire at *; omega), if_neg (by unfold Wire at *; omega)]
      congr 1; unfold Wire at *; omega)
    (place20_inj j) v s tape live shift input tag scratch
  exact ⟨hr.1,hr.2.1,hr.2.2⟩


-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.CRTResidueEarly165.shape_layout
theorem placed_exact (mir : Bool) (slot : Fin 22) (v : Nat) (s : State) (tape : List Bool)
    (admitted : v < 2^(wpP20 (start20 j)-1)) (small : v < 2^(94-(slot.val-1)))
    (input : HighBankBarrel.holds (bankW20 (start20 j)) 94 (v <<< CRTBarrel20.entryShift mir slot.val) s)
    (tag : ∀ k < 21, s.basis (tagsP20.getD k 0) = decide (slot.val = k+1))
    (scratch : ∀ k < 10, s.basis (poolW20 (start20 j) (22+k)) = false) :
    HighBankBarrel.Result (bankW20 (start20 j)) 94 (v <<< CRTBarrel20.exitShift mir slot.val) s
      (run (placedProgram (logicalProgram mir)) tape s) :=
  placed_result (logicalProgram mir) mir slot v s tape admitted small (program_fits mir)
    (logical_run slot mir v.testBit s.phase tape) input tag scratch
end ECDSAAdd.Entrant.StairPacket.CRTResidueEarly165
end

section
open ECDSAAdd ECDSAAdd.Entrant ECDSAAdd.Arithmetic ECDSAAdd.Entrant.StairPacket
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
namespace ECDSAAdd.Entrant.StairPacket.CRTResidueEarly185
open Arithmetic Shadow20 CRTBarrel20

def j : Fin 10 := 1

def placedProgram (program : Program) : Program := renameProgram (place20 (start20 j)) program

/-- Same placed frame as the active wide caller, with the adjusted high-word headroom. -/
theorem placed_result (program : Program) (mir : Bool) (slot : Fin 22) (v : Nat) (s : State) (tape : List Bool)
    (admitted : v < 2^(wpP20 (start20 j)-1)) (small : v < 2^(104-(slot.val-1)))
    (fit : CRTBarrel20.Fits (· < 135) program)
    (shift : run program tape
      (CRTBarrel20.frame20 (CRTBarrel20.plain20 104 (liveDim slot) (CRTBarrel20.entryShift mir slot.val)) v.testBit (liveDim slot) slot.val s.phase) =
      CRTBarrel20.frame20 (CRTBarrel20.plain20 104 (liveDim slot) (CRTBarrel20.exitShift mir slot.val)) v.testBit (liveDim slot) slot.val s.phase)
    (input : HighBankBarrel.holds (bankW20 (start20 j)) 104 (v <<< CRTBarrel20.entryShift mir slot.val) s)
    (tag : ∀ k < 21, s.basis (tagsP20.getD k 0) = decide (slot.val = k+1))
    (scratch : ∀ k < 10, s.basis (poolW20 (start20 j) (22+k)) = false) :
    HighBankBarrel.Result (bankW20 (start20 j)) 104 (v <<< CRTBarrel20.exitShift mir slot.val) s
      (run (placedProgram program) tape s) := by
  have live : v < 2^(liveDim slot) := by
    change v < 2^84 at admitted
    unfold liveDim
    by_cases bound : 84 ≤ 104-(slot.val-1)
    · rwa [Nat.min_eq_left bound]
    · rwa [Nat.min_eq_right (by omega)]
  have hw : liveW20 (start20 j) = 104 := by decide +kernel
  have hr := placed_from_rows20 104 program (liveDim slot) fit mir slot
    (bankW20 (start20 j)) (fun k => tagsP20.getD k 0) (fun k => poolW20 (start20 j) (22+k))
    (place20 (start20 j))
    (fun i hi => by
      unfold place20
      rw [hw, if_pos hi])
    (fun k hk => by
      unfold place20
      rw [hw, if_neg (by unfold Wire at *; omega), if_pos (by unfold Wire at *; omega)]
      simp only [Nat.add_sub_cancel_left])
    (fun k hk => by
      unfold place20
      rw [hw, if_neg (by unfold Wire at *; omega), if_neg (by unfold Wire at *; omega)]
      congr 1; unfold Wire at *; omega)
    (place20_inj j) v s tape live shift input tag scratch
  exact ⟨hr.1,hr.2.1,hr.2.2⟩


-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.CRTResidueEarly185.shape_layout
theorem placed_exact (mir : Bool) (slot : Fin 22) (v : Nat) (s : State) (tape : List Bool)
    (admitted : v < 2^(wpP20 (start20 j)-1)) (small : v < 2^(104-(slot.val-1)))
    (input : HighBankBarrel.holds (bankW20 (start20 j)) 104 (v <<< CRTBarrel20.entryShift mir slot.val) s)
    (tag : ∀ k < 21, s.basis (tagsP20.getD k 0) = decide (slot.val = k+1))
    (scratch : ∀ k < 10, s.basis (poolW20 (start20 j) (22+k)) = false) :
    HighBankBarrel.Result (bankW20 (start20 j)) 104 (v <<< CRTBarrel20.exitShift mir slot.val) s
      (run (placedProgram (logicalProgram mir)) tape s) :=
  placed_result (logicalProgram mir) mir slot v s tape admitted small (program_fits mir)
    (logical_run slot mir v.testBit s.phase tape) input tag scratch
end ECDSAAdd.Entrant.StairPacket.CRTResidueEarly185
end

section
open ECDSAAdd ECDSAAdd.Entrant ECDSAAdd.Arithmetic ECDSAAdd.Entrant.StairPacket
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
namespace ECDSAAdd.Entrant.StairPacket.CRTResidueEarly205
open Arithmetic Shadow20 CRTBarrel20

def j : Fin 10 := 2

def placedProgram (program : Program) : Program := renameProgram (place20 (start20 j)) program

/-- Same placed frame as the active wide caller, with the adjusted high-word headroom. -/
theorem placed_result (program : Program) (mir : Bool) (slot : Fin 22) (v : Nat) (s : State) (tape : List Bool)
    (admitted : v < 2^(wpP20 (start20 j)-1)) (small : v < 2^(113-(slot.val-1)))
    (fit : CRTBarrel20.Fits (· < 144) program)
    (shift : run program tape
      (CRTBarrel20.frame20 (CRTBarrel20.plain20 113 (liveDim slot) (CRTBarrel20.entryShift mir slot.val)) v.testBit (liveDim slot) slot.val s.phase) =
      CRTBarrel20.frame20 (CRTBarrel20.plain20 113 (liveDim slot) (CRTBarrel20.exitShift mir slot.val)) v.testBit (liveDim slot) slot.val s.phase)
    (input : HighBankBarrel.holds (bankW20 (start20 j)) 113 (v <<< CRTBarrel20.entryShift mir slot.val) s)
    (tag : ∀ k < 21, s.basis (tagsP20.getD k 0) = decide (slot.val = k+1))
    (scratch : ∀ k < 10, s.basis (poolW20 (start20 j) (22+k)) = false) :
    HighBankBarrel.Result (bankW20 (start20 j)) 113 (v <<< CRTBarrel20.exitShift mir slot.val) s
      (run (placedProgram program) tape s) := by
  have live : v < 2^(liveDim slot) := by
    change v < 2^94 at admitted
    unfold liveDim
    by_cases bound : 94 ≤ 113-(slot.val-1)
    · rwa [Nat.min_eq_left bound]
    · rwa [Nat.min_eq_right (by omega)]
  have hw : liveW20 (start20 j) = 113 := by decide +kernel
  have hr := placed_from_rows20 113 program (liveDim slot) fit mir slot
    (bankW20 (start20 j)) (fun k => tagsP20.getD k 0) (fun k => poolW20 (start20 j) (22+k))
    (place20 (start20 j))
    (fun i hi => by
      unfold place20
      rw [hw, if_pos hi])
    (fun k hk => by
      unfold place20
      rw [hw, if_neg (by unfold Wire at *; omega), if_pos (by unfold Wire at *; omega)]
      simp only [Nat.add_sub_cancel_left])
    (fun k hk => by
      unfold place20
      rw [hw, if_neg (by unfold Wire at *; omega), if_neg (by unfold Wire at *; omega)]
      congr 1; unfold Wire at *; omega)
    (place20_inj j) v s tape live shift input tag scratch
  exact ⟨hr.1,hr.2.1,hr.2.2⟩


-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.CRTResidueEarly205.shape_layout
theorem placed_exact (mir : Bool) (slot : Fin 22) (v : Nat) (s : State) (tape : List Bool)
    (admitted : v < 2^(wpP20 (start20 j)-1)) (small : v < 2^(113-(slot.val-1)))
    (input : HighBankBarrel.holds (bankW20 (start20 j)) 113 (v <<< CRTBarrel20.entryShift mir slot.val) s)
    (tag : ∀ k < 21, s.basis (tagsP20.getD k 0) = decide (slot.val = k+1))
    (scratch : ∀ k < 10, s.basis (poolW20 (start20 j) (22+k)) = false) :
    HighBankBarrel.Result (bankW20 (start20 j)) 113 (v <<< CRTBarrel20.exitShift mir slot.val) s
      (run (placedProgram (logicalProgram mir)) tape s) :=
  placed_result (logicalProgram mir) mir slot v s tape admitted small (program_fits mir)
    (logical_run slot mir v.testBit s.phase tape) input tag scratch
end ECDSAAdd.Entrant.StairPacket.CRTResidueEarly205
end

section
open ECDSAAdd ECDSAAdd.Entrant ECDSAAdd.Arithmetic ECDSAAdd.Entrant.StairPacket
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
namespace ECDSAAdd.Entrant.StairPacket.CRTResidueEarly225
open Arithmetic Shadow20 CRTBarrel20

def j : Fin 10 := 3

def placedProgram (program : Program) : Program := renameProgram (place20 (start20 j)) program

/-- Same placed frame as the active wide caller, with the existing unshifted word bound. -/
theorem placed_result (program : Program) (mir : Bool) (slot : Fin 22) (v : Nat) (s : State) (tape : List Bool)
    (admitted : v < 2^wpP20 (start20 j)) (small : v < 2^(123-(slot.val-1)))
    (fit : CRTBarrel20.Fits (· < 154) program)
    (shift : run program tape
      (CRTBarrel20.frame20 (CRTBarrel20.plain20 123 (liveDim slot) (CRTBarrel20.entryShift mir slot.val)) v.testBit (liveDim slot) slot.val s.phase) =
      CRTBarrel20.frame20 (CRTBarrel20.plain20 123 (liveDim slot) (CRTBarrel20.exitShift mir slot.val)) v.testBit (liveDim slot) slot.val s.phase)
    (input : HighBankBarrel.holds (bankW20 (start20 j)) 123 (v <<< CRTBarrel20.entryShift mir slot.val) s)
    (tag : ∀ k < 21, s.basis (tagsP20.getD k 0) = decide (slot.val = k+1))
    (scratch : ∀ k < 10, s.basis (poolW20 (start20 j) (22+k)) = false) :
    HighBankBarrel.Result (bankW20 (start20 j)) 123 (v <<< CRTBarrel20.exitShift mir slot.val) s
      (run (placedProgram program) tape s) := by
  have live : v < 2^(liveDim slot) := by
    change v < 2^104 at admitted
    unfold liveDim
    by_cases bound : 104 ≤ 123-(slot.val-1)
    · rwa [Nat.min_eq_left bound]
    · rwa [Nat.min_eq_right (by omega)]
  have hw : liveW20 (start20 j) = 123 := by decide +kernel
  have hr := placed_from_rows20 123 program (liveDim slot) fit mir slot
    (bankW20 (start20 j)) (fun k => tagsP20.getD k 0) (fun k => poolW20 (start20 j) (22+k))
    (place20 (start20 j))
    (fun i hi => by
      unfold place20
      rw [hw, if_pos hi])
    (fun k hk => by
      unfold place20
      rw [hw, if_neg (by unfold Wire at *; omega), if_pos (by unfold Wire at *; omega)]
      simp only [Nat.add_sub_cancel_left])
    (fun k hk => by
      unfold place20
      rw [hw, if_neg (by unfold Wire at *; omega), if_neg (by unfold Wire at *; omega)]
      congr 1; unfold Wire at *; omega)
    (place20_inj j) v s tape live shift input tag scratch
  exact ⟨hr.1,hr.2.1,hr.2.2⟩


-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.CRTResidueEarly225.shape_layout
theorem placed_exact (mir : Bool) (slot : Fin 22) (v : Nat) (s : State) (tape : List Bool)
    (admitted : v < 2^wpP20 (start20 j)) (small : v < 2^(123-(slot.val-1)))
    (input : HighBankBarrel.holds (bankW20 (start20 j)) 123 (v <<< CRTBarrel20.entryShift mir slot.val) s)
    (tag : ∀ k < 21, s.basis (tagsP20.getD k 0) = decide (slot.val = k+1))
    (scratch : ∀ k < 10, s.basis (poolW20 (start20 j) (22+k)) = false) :
    HighBankBarrel.Result (bankW20 (start20 j)) 123 (v <<< CRTBarrel20.exitShift mir slot.val) s
      (run (placedProgram (logicalProgram mir)) tape s) :=
  placed_result (logicalProgram mir) mir slot v s tape admitted small (program_fits mir)
    (logical_run slot mir v.testBit s.phase tape) input tag scratch
end ECDSAAdd.Entrant.StairPacket.CRTResidueEarly225
end

section
open ECDSAAdd ECDSAAdd.Entrant ECDSAAdd.Arithmetic ECDSAAdd.Entrant.StairPacket
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
namespace ECDSAAdd.Entrant.StairPacket.CRTResidueEarly245
open Arithmetic Shadow20 CRTBarrel20

def j : Fin 10 := 4

def placedProgram (program : Program) : Program := renameProgram (place20 (start20 j)) program

/-- Same placed frame as the active wide caller, with the existing unshifted word bound. -/
theorem placed_result (program : Program) (mir : Bool) (slot : Fin 22) (v : Nat) (s : State) (tape : List Bool)
    (admitted : v < 2^wpP20 (start20 j)) (small : v < 2^(123-(slot.val-1)))
    (fit : CRTBarrel20.Fits (· < 154) program)
    (shift : run program tape
      (CRTBarrel20.frame20 (CRTBarrel20.plain20 123 (liveDim slot) (CRTBarrel20.entryShift mir slot.val)) v.testBit (liveDim slot) slot.val s.phase) =
      CRTBarrel20.frame20 (CRTBarrel20.plain20 123 (liveDim slot) (CRTBarrel20.exitShift mir slot.val)) v.testBit (liveDim slot) slot.val s.phase)
    (input : HighBankBarrel.holds (bankW20 (start20 j)) 123 (v <<< CRTBarrel20.entryShift mir slot.val) s)
    (tag : ∀ k < 21, s.basis (tagsP20.getD k 0) = decide (slot.val = k+1))
    (scratch : ∀ k < 10, s.basis (poolW20 (start20 j) (22+k)) = false) :
    HighBankBarrel.Result (bankW20 (start20 j)) 123 (v <<< CRTBarrel20.exitShift mir slot.val) s
      (run (placedProgram program) tape s) := by
  have live : v < 2^(liveDim slot) := by
    change v < 2^114 at admitted
    unfold liveDim
    by_cases bound : 114 ≤ 123-(slot.val-1)
    · rwa [Nat.min_eq_left bound]
    · rwa [Nat.min_eq_right (by omega)]
  have hw : liveW20 (start20 j) = 123 := by decide +kernel
  have hr := placed_from_rows20 123 program (liveDim slot) fit mir slot
    (bankW20 (start20 j)) (fun k => tagsP20.getD k 0) (fun k => poolW20 (start20 j) (22+k))
    (place20 (start20 j))
    (fun i hi => by
      unfold place20
      rw [hw, if_pos hi])
    (fun k hk => by
      unfold place20
      rw [hw, if_neg (by unfold Wire at *; omega), if_pos (by unfold Wire at *; omega)]
      simp only [Nat.add_sub_cancel_left])
    (fun k hk => by
      unfold place20
      rw [hw, if_neg (by unfold Wire at *; omega), if_neg (by unfold Wire at *; omega)]
      congr 1; unfold Wire at *; omega)
    (place20_inj j) v s tape live shift input tag scratch
  exact ⟨hr.1,hr.2.1,hr.2.2⟩


-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.CRTResidueEarly245.shape_layout
theorem placed_exact (mir : Bool) (slot : Fin 22) (v : Nat) (s : State) (tape : List Bool)
    (admitted : v < 2^wpP20 (start20 j)) (small : v < 2^(123-(slot.val-1)))
    (input : HighBankBarrel.holds (bankW20 (start20 j)) 123 (v <<< CRTBarrel20.entryShift mir slot.val) s)
    (tag : ∀ k < 21, s.basis (tagsP20.getD k 0) = decide (slot.val = k+1))
    (scratch : ∀ k < 10, s.basis (poolW20 (start20 j) (22+k)) = false) :
    HighBankBarrel.Result (bankW20 (start20 j)) 123 (v <<< CRTBarrel20.exitShift mir slot.val) s
      (run (placedProgram (logicalProgram mir)) tape s) :=
  placed_result (logicalProgram mir) mir slot v s tape admitted small (program_fits mir)
    (logical_run slot mir v.testBit s.phase tape) input tag scratch
end ECDSAAdd.Entrant.StairPacket.CRTResidueEarly245
end

namespace ECDSAAdd.Entrant.StairPacket.Shadow20
open ECDSAAdd.Arithmetic ECDSAAdd.Arithmetic.MappedCompressed ECDSAAdd.Entrant.IntegerPacket
open ECDSAAdd.Entrant.StairPacket ECDSAAdd.Entrant.StairPacket.Partial ECDSAAdd.Entrant.StairPacket.GateMirror
open ECDSAAdd.Baselines ECDSAAdd.Challenge

/-- Physical barrel semantics for all 9 20-tick blocks (`j : Fin 10`), returning `HighBankBarrel.Result`. -/
theorem barrel20_result (j : Fin 10) (mir : Bool) (slot : Fin 22) (v : Nat) (s : State) (tape : List Bool)
    (admitted : v < 2 ^ wpP20 (start20 j))
    (short : start20 j < 225 → v < 2 ^ (wpP20 (start20 j) - 1))
    (small : v < 2 ^ (liveW20 (start20 j) - (slot.val - 1)))
    (input : HighBankBarrel.holds (bankW20 (start20 j)) (liveW20 (start20 j))
      (v <<< CRTBarrel20.entryShift mir slot.val) s)
    (tag : ∀ k < 21, s.basis (tagsP20.getD k 0) = decide (slot.val = k + 1))
    (scratch : ∀ k < 10, s.basis (poolW20 (start20 j) (22 + k)) = false) :
    HighBankBarrel.Result (bankW20 (start20 j)) (liveW20 (start20 j))
      (v <<< CRTBarrel20.exitShift mir slot.val) s (run (barrel20 (start20 j) mir) tape s) := by
  by_cases h165 : start20 j = 165
  · have fixed : j = CRTResidueEarly165.j := Fin.ext (by
      change j.val = 0
      unfold start20 at h165
      omega)
    rw [barrel20, wideLogicalAt, if_pos h165]
    subst j
    exact CRTResidueEarly165.placed_exact mir slot v s tape (short (by decide)) small input tag scratch
  by_cases h185 : start20 j = 185
  · have fixed : j = CRTResidueEarly185.j := Fin.ext (by
      change j.val = 1
      unfold start20 at h185
      omega)
    rw [barrel20, wideLogicalAt, if_neg h165, if_pos h185]
    subst j
    exact CRTResidueEarly185.placed_exact mir slot v s tape (short (by decide)) small input tag scratch
  by_cases h205 : start20 j = 205
  · have fixed : j = CRTResidueEarly205.j := Fin.ext (by
      change j.val = 2
      unfold start20 at h205
      omega)
    rw [barrel20, wideLogicalAt, if_neg h165, if_neg h185, if_pos h205]
    subst j
    exact CRTResidueEarly205.placed_exact mir slot v s tape (short (by decide)) small input tag scratch
  by_cases h225 : start20 j = 225
  · have fixed : j = CRTResidueEarly225.j := Fin.ext (by
      change j.val = 3
      unfold start20 at h225
      omega)
    rw [barrel20, wideLogicalAt, if_neg h165, if_neg h185, if_neg h205, if_pos h225]
    subst j
    exact CRTResidueEarly225.placed_exact mir slot v s tape admitted small input tag scratch
  by_cases h245 : start20 j = 245
  · have fixed : j = CRTResidueEarly245.j := Fin.ext (by
      change j.val = 4
      unfold start20 at h245
      omega)
    rw [barrel20, wideLogicalAt, if_neg h165, if_neg h185, if_neg h205, if_neg h225, if_pos h245]
    subst j
    exact CRTResidueEarly245.placed_exact mir slot v s tape admitted small input tag scratch
  by_cases h265 : start20 j = 265
  · have fixed : j = LateResidue265.Caller.j265 := Fin.ext (by
      change j.val = 5
      unfold start20 at h265
      omega)
    rw [barrel20, wideLogicalAt, if_neg h165, if_neg h185, if_neg h205, if_neg h225, if_neg h245, if_pos h265]
    subst j
    exact LateResidue265.Caller.placed_exact mir slot v s tape ⟨small, input, tag, scratch⟩
  by_cases h285 : start20 j = 285
  · have fixed : j = LateResidue285.Caller.j285 := Fin.ext (by
      change j.val = 6
      unfold start20 at h285
      omega)
    rw [barrel20, wideLogicalAt, if_neg h165, if_neg h185, if_neg h205, if_neg h225, if_neg h245, if_neg h265, if_pos h285]
    subst j
    exact LateResidue285.Caller.placed_exact mir slot v s tape ⟨small, input, tag, scratch⟩
  by_cases h305 : start20 j = 305
  · have fixed : j = LateResidue305.Caller.j305 := Fin.ext (by
      change j.val = 7
      unfold start20 at h305
      omega)
    rw [barrel20, wideLogicalAt, if_neg h165, if_neg h185, if_neg h205, if_neg h225, if_neg h245, if_neg h265, if_neg h285, if_pos h305]
    subst j
    exact LateResidue305.Caller.placed_exact mir slot v s tape ⟨small, input, tag, scratch⟩
  by_cases h325 : start20 j = 325
  · have fixed : j = LateResidue325.Caller.j325 := Fin.ext (by
      change j.val = 8
      unfold start20 at h325
      omega)
    rw [barrel20, wideLogicalAt, if_neg h165, if_neg h185, if_neg h205, if_neg h225, if_neg h245, if_neg h265, if_neg h285, if_neg h305, if_pos h325]
    subst j
    exact LateResidue325.Caller.placed_exact mir slot v s tape ⟨small, input, tag, scratch⟩
  by_cases h345 : start20 j = 345
  · have fixed : j = ⟨9, by decide⟩ := Fin.ext (by
      change j.val = 9
      unfold start20 at h345
      omega)
    subst j
    rw [barrel20, wideLogicalAt, if_neg h165, if_neg h185, if_neg h205, if_neg h225, if_neg h245, if_neg h265, if_neg h285, if_neg h305, if_neg h325, if_pos h345]
    exact LateResidue20_345.Caller.placed_exact mir slot v s tape ⟨small, input, tag, scratch⟩
  exfalso; have := j.isLt; unfold start20 at *; omega

end ECDSAAdd.Entrant.StairPacket.Shadow20
end


end
-- ==== end: declarations continued from module CRT ====

namespace ECDSAAdd.Entrant.StairPacket
end ECDSAAdd.Entrant.StairPacket
section

/-! Join-word halves (`wordGM = wordPre ++ wordPost`), used by the reduced 20-tick and transition leaves. -/

namespace ECDSAAdd.Entrant.StairPacket.CRTBarrel
open ECDSAAdd.Entrant.StairPacket.Partial

/-- `Partial.wordGM`'s opening half: toggles and pairs, outermost column first. -/
def wordPre (a : Wire) : List HighBankJoin.Column → List GateMirror.Gate
  | [] => []
  | r :: rs => Partial.toggleG a r.hot ++ (Partial.pairGM r.low a r.shadow r.tube ++ wordPre a rs)

/-- `Partial.wordGM`'s closing toggles, innermost column first. -/
def wordPost (a : Wire) : List HighBankJoin.Column → List GateMirror.Gate
  | [] => []
  | r :: rs => wordPost a rs ++ Partial.toggleG a r.hot

end ECDSAAdd.Entrant.StairPacket.CRTBarrel

namespace ECDSAAdd.Entrant.StairPacket.CRTWindow

theorem wordGM_snoc (a : Wire) (r : HighBankJoin.Column) (hr : r.hot = none) :
    ∀ rs : List HighBankJoin.Column,
      Partial.wordGM a (rs ++ [r]) = CRTBarrel.wordPre a rs ++ (Partial.pairGM r.low a r.shadow r.tube ++ CRTBarrel.wordPost a rs)
  | [] => by simp [Partial.wordGM, CRTBarrel.wordPre, CRTBarrel.wordPost, hr, Partial.toggleG]
  | x :: rs => by
    simp only [List.cons_append, Partial.wordGM, CRTBarrel.wordPre, CRTBarrel.wordPost, wordGM_snoc a r hr rs, List.append_assoc]

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.CRTWindow.wordGM_split
end ECDSAAdd.Entrant.StairPacket.CRTWindow
end

section

/-!
20-tick shadow block circuits (`s ∈ {165, 185, ..., 325}`):
- `enterP20` / `enterInvP20` (reusing `enterFix17 s (sbP20 s + 5)`), exact counts, physicality & coverage.
- `leaveP20` / `leaveInvP20` with direct `CRTBarrel20` and 10-gate `kept10` pass, exact algebraic counts,
  physicality & coverage.
- `archiveLoadP20` / `archiveRestoreP20` (reusing the shared 63,145-row 10-tick codec), exact counts,
  physicality & coverage.
- `LeaveSelector20`: 23-mode symbolic selector certificates (`tags`, `controls`, `cleanup`) and `deadKept10`.
-/

namespace ECDSAAdd.Entrant.StairPacket.Shadow20
open ECDSAAdd.Arithmetic ECDSAAdd.Arithmetic.MappedCompressed ECDSAAdd.Entrant.StairPacket
open ECDSAAdd.Entrant.StairPacket.Partial ECDSAAdd.Entrant.StairPacket.GateMirror
open ECDSAAdd.Entrant.StairArchiveGates ECDSAAdd.Baselines ECDSAAdd.Challenge

set_option maxHeartbeats 2500000
set_option maxRecDepth 30000

/-! ### Section 1: 20-tick block entry (`enterFix17 s (sbP20 s + 5)`) -/

def enterOps20 (s : Nat) : List Gate := Shadow7.enterFix17p s (sbP20 s + 5)

def enterP20 (j : Fin 10) : Program :=
  let s := start20 j
  let h := sbP20 s + 5
  GateMirror.forward (Shadow7.enterFix17pA s h) ++
    Shadow7.enterErase h :: GateMirror.forward (Shadow7.enterFix17pB s h)

def enterInvP20 (j : Fin 10) : Program := inverse (enterOps20 (start20 j))

theorem enter20_counts (j : Fin 10) :
    toffoliCount (enterP20 j) = 6 ∧ toffoliCount (enterInvP20 j) = 6 ∧
    measurementCount (enterP20 j) = 2 ∧ measurementCount (enterInvP20 j) = 3 ∧
    gateSlots (enterP20 j) = 35 ∧ gateSlots (enterInvP20 j) = 36 := by
  have h : ∀ k : Fin 10,
      toffoliCount (enterP20 k) = 6 ∧ toffoliCount (enterInvP20 k) = 6 ∧
      measurementCount (enterP20 k) = 2 ∧ measurementCount (enterInvP20 k) = 3 ∧
      gateSlots (enterP20 k) = 35 ∧ gateSlots (enterInvP20 k) = 36 := by decide +kernel
  exact h j

private theorem enterOps20_proper : ∀ j : Fin 10, (enterOps20 (start20 j)).all proper = true := by
  decide +kernel

private theorem enterOps20_dom : ∀ j : Fin 10,
    (enterOps20 (start20 j)).all (fun g => g.wires.all WindowCovered.domainW) = true := by
  decide +kernel

theorem enter20_phys (j : Fin 10) :
    GatePhysical (enterP20 j) ∧ GatePhysical (enterInvP20 j) := by
  have good : ∀ k : Fin 10, (enterP20 k).all physicalGateCheck = true := by decide +kernel
  exact ⟨physicalGateCheck_correct _ (good j), (physical_of_proper _ (List.all_eq_true.mp (enterOps20_proper j))).2⟩

theorem enter20_cov (j : Fin 10) :
    WindowCovered.CoveredW (enterP20 j) ∧ WindowCovered.CoveredW (enterInvP20 j) := by
  have hfwd : ∀ k : Fin 10, ∀ q ∈ wires (enterP20 k), WindowCovered.domainW q = true := by decide +kernel
  have hall : AllW (fun q => WindowCovered.domainW q = true) (enterOps20 (start20 j)) := fun g hg q hq =>
    List.all_eq_true.mp (List.all_eq_true.mp (enterOps20_dom j) g hg) q hq
  exact ⟨hfwd j, (allW_programs hall).2⟩

/-! ### Section 2: 20-tick block leave (`leaveP20` / `leaveInvP20`) with direct `CRTBarrel20` + `kept10` -/

/-- Flip `make` ↔ `pop` (used for exact uncompute segments). -/
def flipGate : Gate → Gate
  | .make a b t => .pop a b t
  | .pop a b t => .make a b t
  | g => g

def uncomputeOps (gs : List Gate) : List Gate := (gs.map flipGate).reverse

/-- Segment 0 (margin 21): 22 rows (`-1..20`), signs at `a0P20+20 = s+h+57` and `b0P20+20 = h+807` → `e0P20+5 = h+1584`. -/
def fix0P20 (s h : Nat) : List Gate :=
  [.cx (s + h + 57) (h + 1584), .cx (h + 807) (h + 1584)] ++
  ((List.range 22).flatMap fun i =>
    [.cx (s + h + 36 + i) (h + 786 + i), .ccx (s + 35) (h + 786 + i) (s + h + 36 + i), .cx (s + h + 36 + i) (h + 786 + i)]) ++
  ((List.range 22).map fun i => .cx (h + 1584) (h + 786 + i))

/-- Segment 1: negate all 20 `g` parity wires `s+16..s+35`. -/
def leaveFix1_20 (s : Nat) : List Gate := (List.range 20).map (fun i => .x (s + 16 + i))

/-- Segment 2 (margin 21): long latch, mask, and companion erase over 20 register rows `h+786..h+805`.
The latch takes the far-and-farKey-0 glue: `latch ^= allzero ∧ (side ⊕ (far ∧ firstSwapRecord₀))`, with
`far = e0P20+3 = h+1582`, `side = e0P20+4 = h+1583` and the tick-0 swap record `OB5.sig (s+19) (s+1044)`.
The mask's first cell (`1557`, `1558`) is un-made here and re-made by `leaveLowStore20`. -/
def fix2P20 (s h : Nat) : List Gate :=
  let bs := (List.range 20).map (h + 786 + ·)
  let latchMake := .make (h + 786) (h + 787) 1557 ::
    ((List.range 18).map fun i => .make (1557 + i) (h + 788 + i) (1558 + i))
  let latchPop := ((List.range 18).map fun i => .pop (1557 + i) (h + 788 + i) (1558 + i)).reverse ++
    [.pop (h + 786) (h + 787) 1557]
  let glue : List Gate := [.ccx (h + 1583) 1575 1556, .make (h + 1582) (OB5.sig (s + 19) (s + 1044)) 1576,
    .ccx 1576 1575 1556, .pop (h + 1582) (OB5.sig (s + 19) (s + 1044)) 1576]
  let maskMake := (List.range 19).map fun i => .make (h + 786 + i) (1557 + i) (1558 + i)
  let maskPop := ((List.range 18).map fun i =>
    [.pop (h + 787 + i) (1558 + i) (1559 + i), .cx (1558 + i) (h + 787 + i)]).reverse.flatten
  let erasePop := (List.range 19).map fun i => .pop 1556 (s + h + 37 + i) (h + 787 + i)
  xsG bs ++ latchMake ++ [.cx 1575 1556, .x 1556] ++ glue ++ latchPop ++ xsG bs.reverse ++
  [.x 1557, .cx (s + h + 36) 1557] ++ maskMake ++ [.cx 1576 (h + 805)] ++ maskPop ++ erasePop ++
  [.pop (h + 786) 1557 1558, .cx (s + h + 36) 1557, .x 1557]

/-- Segment 3: split `far = e0P20+3` and `side = e0P20+4` into `1559` (left rail) and `1560` (right rail). -/
def leaveFix3_20 (h : Nat) : List Gate :=
  [.make (h + 1582) (h + 1583) 1559, .cx (h + 1582) 1560, .cx 1559 1560]

/-- Segment 4: 20 first-swap one-hot hits `1561..1580` (with `1560` holding wait = 20). -/
def leaveFix4_20 (s : Nat) : List Gate :=
  (List.range 20).flatMap fun i =>
    [.make 1560 (OB5.sig (s + 19) (s + 1044 + i)) (1561 + i), .cx (1561 + i) 1560]

/-- 21 `(tag, cell)` pairs for the crossing controlled-swap chain. -/
def moveRows20 (s : Nat) : List MoveChain.Row :=
  (List.range 21).map fun i => (tagsP20.getD i 0, a0P20 s - 1 + i)

/-- Segment 5 prefix: `u_after_10` (`e0P20+7`), tag 0 (`1581`), and 18-step rolling AND chain (`1582..1599`). -/
def leaveFix5Pre20 (s : Nat) : List Gate :=
  [.cx 1559 (e0P20 s + 7)] ++
  ((List.range 10).map fun i => .cx (1561 + i) (e0P20 s + 7)) ++
  [.cx 1559 1581, .cx 1561 1581,
   .make 1562 (s + 18) 1582, .make 1582 (s + 19) 1583, .cx 1563 1583,
   .make 1583 (s + 20) 1584, .make 1584 (s + 21) 1585, .cx 1564 1585,
   .make 1585 (s + 22) 1586, .make 1586 (s + 23) 1587, .cx 1565 1587,
   .make 1587 (s + 24) 1588, .make 1588 (s + 25) 1589, .cx 1566 1589,
   .make 1589 (s + 26) 1590, .make 1590 (s + 27) 1591, .cx 1567 1591,
   .make 1591 (s + 28) 1592, .make 1592 (s + 29) 1593, .cx 1568 1593,
   .make 1593 (s + 30) 1594, .make 1594 (s + 31) 1595, .cx 1569 1595,
   .make 1595 (s + 32) 1596, .make 1596 (s + 33) 1597, .cx 1570 1597,
   .make 1597 (s + 34) 1598, .make 1598 (s + 35) 1599]

/-- Segment 5 suffix: `signExpr` (`1601`) and `d0 ∧ signExpr` (`1602`). -/
def leaveFix5Post20 (s : Nat) : List Gate :=
  [.cx 1599 1601] ++
  ((List.range 10).map fun i => .cx (1571 + i) 1601) ++
  [.cx 1560 1601, .make (e0P20 s + 6) 1601 1602]

def leaveFix5Move20 (s : Nat) : List Gate :=
  leaveFix5Pre20 s ++ rowGates (e0P20 s + 6) (moveRows20 s) ++ leaveFix5Post20 s

/-- Segment 6: bank-wide high adjust (`±1` with carry-in `e0P20+3`, sign `1601`). -/
def leaveAdjustCore20 (s : Nat) : List Gate :=
  adjustG ((List.range (wpP20 s)).map (bankW20 s))
    ((List.range (wpP20 s - 1)).map (poolW20 s)) (e0P20 s + 3) 1601

def leaveAdjust20 (s : Nat) : List Gate :=
  [.cx (e0P20 s + 6) (e0P20 s + 3)] ++ leaveAdjustCore20 s

/-- All leave gates before `CRTBarrel20`. -/
def leaveBefore20 (s : Nat) : List Gate :=
  fix0P20 s (sbP20 s) ++ leaveFix1_20 s ++ fix2P20 s (sbP20 s) ++ leaveFix3_20 (sbP20 s) ++
  leaveFix4_20 s ++ leaveFix5Move20 s ++ leaveAdjust20 s

/-- Segment 8: load digit bit 1 onto `1623` and restore `e0P20+3` to `far`. -/
def fix8P20 (s : Nat) : List Gate :=
  [.cx (e0P20 s + 3) 1623, .cx 1601 1623, .cx 1602 1623, .cx (e0P20 s + 6) (e0P20 s + 3)]

/-- 22 join columns (`0..21`, first `lowsP20 s` stay on `a0P20+i`, rest move to `bankW20 i`). -/
def columnsP20 (s : Nat) : List HighBankJoin.Column :=
  (List.range 22).map fun i =>
    ⟨decide (i < lowsP20 s), if i < 21 then some (tagsP20.getD i 0) else none, a0P20 s - 1 + i, bankW20 s i⟩


/-! ### KeptParity20: 10->9 CCX parity reduction for 20-tick `keptG` -/

namespace KeptParity20
open ECDSAAdd.Arithmetic ECDSAAdd.Entrant.StairPacket.Partial ECDSAAdd.Entrant.StairPacket.GateMirror
set_option linter.unusedSimpArgs false

def old20 : List Gate :=
  [.ccx 1 0 11, .ccx 2 0 12, .ccx 3 0 13, .ccx 4 0 14, .ccx 5 0 15,
   .ccx 6 0 16, .ccx 7 0 17, .ccx 8 0 18, .ccx 9 0 19, .ccx 10 0 20]

def replacement20 : List Gate :=
  [.cx 0 11,
   .cx 12 11, .ccx 2 0 12, .cx 12 11,
   .cx 13 11, .ccx 3 0 13, .cx 13 11,
   .cx 14 11, .ccx 4 0 14, .cx 14 11,
   .cx 15 11, .ccx 5 0 15, .cx 15 11,
   .cx 16 11, .ccx 6 0 16, .cx 16 11,
   .cx 17 11, .ccx 7 0 17, .cx 17 11,
   .cx 18 11, .ccx 8 0 18, .cx 18 11,
   .cx 19 11, .ccx 9 0 19, .cx 19 11,
   .cx 20 11, .ccx 10 0 20, .cx 20 11]

def port20 (s : Nat) : Wire → Wire
  | 0 => 1623
  | i + 1 => if i < 10 then tagsP20.getD i 0 else a0P20 s - 1 + (i - 9)

def placed20 (s : Nat) : List Gate :=
  [.cx (port20 s 0) (port20 s 11),
   .cx (port20 s 12) (port20 s 11), .ccx (port20 s 2) (port20 s 0) (port20 s 12), .cx (port20 s 12) (port20 s 11),
   .cx (port20 s 13) (port20 s 11), .ccx (port20 s 3) (port20 s 0) (port20 s 13), .cx (port20 s 13) (port20 s 11),
   .cx (port20 s 14) (port20 s 11), .ccx (port20 s 4) (port20 s 0) (port20 s 14), .cx (port20 s 14) (port20 s 11),
   .cx (port20 s 15) (port20 s 11), .ccx (port20 s 5) (port20 s 0) (port20 s 15), .cx (port20 s 15) (port20 s 11),
   .cx (port20 s 16) (port20 s 11), .ccx (port20 s 6) (port20 s 0) (port20 s 16), .cx (port20 s 16) (port20 s 11),
   .cx (port20 s 17) (port20 s 11), .ccx (port20 s 7) (port20 s 0) (port20 s 17), .cx (port20 s 17) (port20 s 11),
   .cx (port20 s 18) (port20 s 11), .ccx (port20 s 8) (port20 s 0) (port20 s 18), .cx (port20 s 18) (port20 s 11),
   .cx (port20 s 19) (port20 s 11), .ccx (port20 s 9) (port20 s 0) (port20 s 19), .cx (port20 s 19) (port20 s 11),
   .cx (port20 s 20) (port20 s 11), .ccx (port20 s 10) (port20 s 0) (port20 s 20), .cx (port20 s 20) (port20 s 11)]

theorem counts_placed20 (s : Nat) : Counts (placed20 s) 9 0 0 28 := ⟨rfl, rfl, rfl, rfl⟩

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Shadow20.KeptParity20.noMake_placed20
theorem placed20_ok : ∀ j : Fin 10,
    (placed20 (start20 j)).all (fun g => proper g && g.wires.all WindowCovered.domainW) = true := by
  decide +kernel

def relation20 (v : BasisState) : Prop :=
  (v 1 && v 0) =
    (v 0 ^^ (v 2 && v 0) ^^ (v 3 && v 0) ^^ (v 4 && v 0) ^^ (v 5 && v 0) ^^
     (v 6 && v 0) ^^ (v 7 && v 0) ^^ (v 8 && v 0) ^^ (v 9 && v 0) ^^ (v 10 && v 0))

private theorem finiteKey10 : ∀ k : Fin 10,
    decide (0 = k.val) =
      (true ^^ decide (1 = k.val) ^^ decide (2 = k.val) ^^ decide (3 = k.val) ^^
       decide (4 = k.val) ^^ decide (5 = k.val) ^^ decide (6 = k.val) ^^
       decide (7 = k.val) ^^ decide (8 = k.val) ^^ decide (9 = k.val)) := by
  decide +kernel

theorem relation20_of_key (v : BasisState) (en : Bool) (key : Nat)
    (hact : v 0 = true → en = true ∧ key < 10)
    (hports : ∀ i, i < 10 → v (i + 1) = (en && decide (i = key))) : relation20 v := by
  unfold relation20
  cases hv0 : v 0
  · simp
  · obtain ⟨hen, hlt⟩ := hact hv0
    rw [hports 0 (by decide), hports 1 (by decide), hports 2 (by decide), hports 3 (by decide),
      hports 4 (by decide), hports 5 (by decide), hports 6 (by decide), hports 7 (by decide),
      hports 8 (by decide), hports 9 (by decide), hen]
    simp only [Bool.true_and, Bool.and_true]
    exact finiteKey10 ⟨key, hlt⟩

private def shifted20 (s : State) (x : Bool) : State :=
  ⟨s.phase, writeBit s.basis 11 (s.basis 11 ^^ x)⟩

private def bareStep20 (h y : Wire) (s : State) : State :=
  ⟨s.phase, writeBit s.basis y (s.basis y ^^ (s.basis h && s.basis 0))⟩

private theorem liftedStep20 (h y : Wire) (hn : h ≠ 11) (yn : y ≠ 11) (s : State) (x : Bool)
    (tail : Program) (m : List Bool) :
    run (.CX y 11 :: .CCX h 0 y :: .CX y 11 :: tail) m (shifted20 s x) =
      run tail m (shifted20 (bareStep20 h y s) (x ^^ (s.basis h && s.basis 0))) := by
  simp only [run]
  apply congrArg (run tail m)
  apply State.extensionality
  · rfl
  funext q
  by_cases endBit : q = 11
  · subst q
    simp [shifted20, bareStep20, writeBit, Function.update_of_ne, hn, yn, Ne.symm yn]
  · by_cases dataBit : q = y
    · subst q
      simp [shifted20, bareStep20, writeBit, Function.update_of_ne, hn, yn, Ne.symm yn]
    · simp [shifted20, bareStep20, writeBit, Function.update_of_ne, endBit, dataBit]

private def bare20 (i : Nat) : Nat → Program
  | 0 => []
  | n + 1 => .CCX (i + 2) 0 (i + 12) :: bare20 (i + 1) n

private def lifted20 (i : Nat) : Nat → Program
  | 0 => []
  | n + 1 => .CX (i + 12) 11 :: .CCX (i + 2) 0 (i + 12) :: .CX (i + 12) 11 :: lifted20 (i + 1) n

private def parity20 (v : BasisState) (i : Nat) : Nat → Bool → Bool
  | 0, x => x
  | n + 1, x => parity20 v (i + 1) n (x ^^ (v (i + 2) && v 0))

private theorem ladder20 (v : BasisState) (m : List Bool) (i n : Nat) (bound : i + n ≤ 9)
    (s : State) (keep : ∀ q : Nat, q ≤ 10 → s.basis q = v q) (x : Bool) :
    run (lifted20 i n) m (shifted20 s x) = shifted20 (run (bare20 i n) m s) (parity20 v i n x) := by
  induction n generalizing i s x with
  | zero => rfl
  | succ n ih =>
    have hn : (i + 2 : Wire) ≠ 11 := by unfold Wire at *; omega
    have yn : (i + 12 : Wire) ≠ 11 := by unfold Wire at *; omega
    simp only [lifted20, bare20, parity20, liftedStep20 _ _ hn yn, run]
    rw [← keep (i + 2) (by omega), ← keep 0 (by decide)]
    apply ih (i + 1) (by omega) (bareStep20 (i + 2) (i + 12) s)
    intro q hq
    have ne : (q : Wire) ≠ i + 12 := by unfold Wire at *; omega
    simpa [bareStep20, writeBit, Function.update_of_ne ne] using keep q hq

private theorem parity20_left (v : BasisState) (i n : Nat) (a b : Bool) :
    parity20 v i n (a ^^ b) = (a ^^ parity20 v i n b) := by
  induction n generalizing i b with
  | zero => rfl
  | succ n ih => simp only [parity20, Bool.xor_assoc, ih]

private theorem shift20_shift (s : State) (a b : Bool) : shifted20 (shifted20 s a) b = shifted20 s (a ^^ b) := by
  apply State.extensionality
  · rfl
  funext q
  by_cases h : q = 11
  · subst q; simp [shifted20, writeBit, Bool.xor_assoc]
  · simp [shifted20, writeBit, Function.update_of_ne h]

private theorem shift20_zero (s : State) : shifted20 s false = s := by
  apply State.extensionality
  · rfl
  funext q
  by_cases h : q = 11
  · subst q; simp [shifted20, writeBit]
  · simp [shifted20, writeBit, Function.update_of_ne h]

theorem same20 (s : State) (m : List Bool) (mode : relation20 s.basis) :
    run (GateMirror.forward replacement20) m s = run (GateMirror.forward old20) m s := by
  have newProgram : GateMirror.forward replacement20 = .CX 0 11 :: lifted20 0 9 := rfl
  have oldProgram : GateMirror.forward old20 = .CCX 1 0 11 :: bare20 0 9 := rfl
  rw [newProgram, oldProgram]
  let top := s.basis 1 && s.basis 0
  let t := shifted20 s top
  change run (lifted20 0 9) m (shifted20 s (s.basis 0)) = run (bare20 0 9) m t
  have prepared : shifted20 t (top ^^ s.basis 0) = shifted20 s (s.basis 0) := by
    rw [show shifted20 t _ = shifted20 s (top ^^ (top ^^ s.basis 0)) from shift20_shift _ _ _]
    congr 1
    cases top <;> cases s.basis 0 <;> rfl
  have keep (q : Nat) (hq : q ≤ 10) : t.basis q = s.basis q := by
    have ne : (q : Wire) ≠ 11 := by unfold Wire at *; omega
    simp [t, shifted20, writeBit, Function.update_of_ne ne]
  have parityEq : parity20 s.basis 0 9 (s.basis 0) = top := mode.symm
  rw [← prepared, ladder20 s.basis m 0 9 (by decide) t keep, parity20_left, parityEq, Bool.xor_self, shift20_zero]

private theorem geometry20 : ∀ (j : Fin 10) (a b : Fin 21), port20 (start20 j) a = port20 (start20 j) b → a = b := by
  decide +kernel

theorem placed20_run_eq (j : Fin 10) (s : State) (m : List Bool)
    (h : relation20 (fun q => s.basis (port20 (start20 j) q))) :
    run (GateMirror.forward (placed20 (start20 j))) m s =
      run (GateMirror.forward (keptG (tagsP20.getD · 0) (fun i => a0P20 (start20 j) - 1 + i) 1623 0 10)) m s := by
  let f := port20 (start20 j)
  let t : State := ⟨s.phase, fun q => s.basis (f q)⟩
  have inj (a : Wire) (ha : a ∈ Finset.range 21) (b : Wire) (hb : b ∈ Finset.range 21)
      (eq : f a = f b) : a = b :=
    congrArg Fin.val (geometry20 j ⟨a, Finset.mem_range.mp ha⟩ ⟨b, Finset.mem_range.mp hb⟩ eq)
  have eq : run (GateMirror.forward replacement20) m t = run (GateMirror.forward old20) m t := same20 t m h
  have boundedNew : wires (GateMirror.forward replacement20) ⊆ Finset.range 21 := by decide
  have boundedOld : wires (GateMirror.forward old20) ⊆ Finset.range 21 := by decide
  have hf_new : GateMirror.forward (placed20 (start20 j)) = renameProgram f (GateMirror.forward replacement20) := rfl
  have hf_old : GateMirror.forward (keptG (tagsP20.getD · 0) (fun i => a0P20 (start20 j) - 1 + i) 1623 0 10) =
      renameProgram f (GateMirror.forward old20) := rfl
  rw [hf_new, hf_old]
  exact run_rename_eq_of_eq f (Finset.range 21) inj _ _ boundedNew boundedOld m m t s rfl (fun _ _ => rfl) eq

end KeptParity20

/-- Segment 9: 9-CCX `KeptParity20.placed20` pass + `wordGM`. -/
def leaveJoinMove20 (s : Nat) : List Gate :=
  KeptParity20.placed20 s ++ wordGM 1624 (columnsP20 s)

/-- Segment 10: clear `1623`. -/
def fix10P20 (s : Nat) : List Gate :=
  [.cx (e0P20 s + 3) 1623, .cx (e0P20 s + 6) 1623, .cx 1601 1623, .cx 1602 1623]

/-- Segment 11: uncompute `1602, 1601, 1599..1582, 1581`. -/
def leaveFix11_20 (s : Nat) : List Gate :=
  uncomputeOps ((leaveFix5Pre20 s).drop 11 ++ leaveFix5Post20 s)

/-- Segment 12: uncompute first-swap hits `1580..1561`. -/
def leaveFix12_20 (s : Nat) : List Gate := uncomputeOps (leaveFix4_20 s)

/-- Segment 13: low-limb store and sign close. -/
def leaveLowStore20 (s : Nat) : List Gate :=
  let L := lowsP20 s - 1
  let bs := (List.range L).map (b0P20 s + ·)
  [.cx (e0P20 s + 3) 1560, .cx 1559 1560, .pop (e0P20 s + 3) (e0P20 s + 4) 1559] ++
  [.cx (a0P20 s - 1) 1557, .x 1557, .make (b0P20 s - 1) 1557 1558] ++
  ((List.range L).map fun i => .make 1556 (a0P20 s + i) (b0P20 s + i)) ++ xsG bs ++
  addG bs ((List.range (L - 1)).map (1559 + ·)) 1558 ++ xsG bs ++
  [.pop (b0P20 s - 1) 1557 1558, .cx (a0P20 s - 1) 1557, .x 1557]

/-- Store carries skipping `1603..1622` (zero-pad of `bankW20`) and `e0P20 s .. e0P20 s + 9`. -/
def storeWire20 (s i : Nat) : Wire :=
  let q := if 1558 + i < 1603 then 1558 + i else 1578 + i
  if q < e0P20 s then q else q + 10

/-- Segment 14: mapped high/low far-flag & side-flag store for the next block. -/
def leaveStoreMapped20 (s : Nat) : List Gate :=
  let L := lowsP20 s
  let top := a0P20 s + L - 2
  let H := liveW20 s - L
  let hi := (List.range H).map fun i => bankW20 s (L + i)
  let seq := fun i => if i = 0 then top else bankW20 s (L + i - 1)
  let seq2 := (List.range (L-1)).map (b0P20 s - 1 + ·)
  [.x 1558, .x top] ++ xsG hi ++
  chainG (storeWire20 s) seq [.cx (storeWire20 s (H + 1)) 1557, .x 1557] 0 (H + 1) ++
  xsG hi.reverse ++ [.x top, .x 1558, .make 1556 1557 1558, .x 1558] ++
  xsG seq2 ++ chainG (1558 + ·) (b0P20 s - 1 + ·) [.cx (1558 + (L-1)) 1556, .x 1556] 0 (L-1) ++
  xsG seq2.reverse ++ [.x 1558]

/-- Segment 15: restore `g` wires and close low A/B rails. -/
def leaveLowClose20 (s : Nat) : List Gate :=
  let L := lowsP20 s
  xsG ((List.range 20).map (s + 16 + ·)) ++
  ((List.range L).map fun i => .cx (e0P20 s + 5) (b0P20 s - 1 + i)) ++
  ((List.range L).flatMap fun i => cswapG (s + 35) (b0P20 s - 1 + i) (a0P20 s - 1 + i))

def nextE0_20 (s : Nat) : Nat := if s + 20 < 365 then e0P20 (s + 20) else Shadow7.e0P (s + 20)
def nextWp20 (s : Nat) : Nat := if s + 20 < 365 then wpP20 (s + 20) else Shadow7.wpP (s + 20)

def movesP20 (s : Nat) : List (Wire × Wire) :=
  ((List.range (nextWp20 s - 2)).map fun i => (bankW20 s (lowsP20 s + i), bTopP (s + 20) + 3 + i - nextWp20 s)) ++
  [(1557, nextE0_20 s + 3), (1558, nextE0_20 s + 4), (e0P20 s + 5, nextE0_20 s + 5),
   (e0P20 s + 3, nextE0_20 s + 6), (e0P20 s + 7, nextE0_20 s + 7), (e0P20 s + 6, nextE0_20 s + 8)]

/-- Segment 16: uncompute `e0P20+4` via 10 prefix swaps (`[s, s+10)`) and move bank + flags to next block. -/
def closeRecs20 (s : Nat) : List Wire :=
  (List.range 10).map fun i => OB5.sig (s + 19) (s + 1044 + i)

def closeFlag20 (s : Nat) : List Gate :=
  Shadow7.parityG (e0P20 s + 7) (e0P20 s + 4) 1556 (closeRecs20 s)

def leaveClose20 (s : Nat) : List Gate :=
  closeFlag20 s ++ swapsG (movesP20 s)

/-- G3 glue (margin 21): the far digit bit `e0P20+6` into bank bit 0 and back, with the tag-0 AND into `b0P20-1`. -/
def glueG3_20 (s : Nat) : List Gate :=
  [.cx (e0P20 s + 6) (bankW20 s 0), .ccx (tagsP20.getD 0 0) (bankW20 s 0) (b0P20 s - 1),
   .cx (e0P20 s + 6) (bankW20 s 0)]

/-- All leave gates after `CRTBarrel20`. -/
def leaveAfter20 (s : Nat) : List Gate :=
  fix8P20 s ++ glueG3_20 s ++ leaveJoinMove20 s ++ fix10P20 s ++ leaveFix11_20 s ++ leaveFix12_20 s ++
  leaveLowStore20 s ++ leaveStoreMapped20 s ++ leaveLowClose20 s ++ leaveClose20 s

/-- Full 20-tick forward & inverse leave programs with direct `CRTBarrel20`. -/
def leaveP20 (j : Fin 10) : Program :=
  GateMirror.forward (leaveBefore20 (start20 j)) ++ barrel20 (start20 j) false ++
    GateMirror.forward (leaveAfter20 (start20 j))

/-! ### Fast algebraic counts of `leaveBefore20`, `leaveAfter20`, and `leaveP20` -/

private theorem counts_uncomputeOps (gs : List Gate) {c m p n : Nat} (h : Counts gs c m p n) :
    Counts (uncomputeOps gs) c p m n := by
  have aux : ∀ l : List Gate,
      (l.map flipGate).countP isCCX = l.countP isCCX ∧
      (l.map flipGate).countP isMake = l.countP isPop ∧
      (l.map flipGate).countP isPop = l.countP isMake ∧
      (l.map flipGate).length = l.length := by
    intro l; induction l with
    | nil => exact ⟨rfl, rfl, rfl, rfl⟩
    | cons g l ih =>
      obtain ⟨h1, h2, h3, h4⟩ := ih
      cases g <;> simp [flipGate, isCCX, isMake, isPop, h1, h2, h3, h4]
  obtain ⟨h1, h2, h3, h4⟩ := aux gs
  exact ⟨by rw [uncomputeOps, List.countP_reverse, h1, h.ccx],
    by rw [uncomputeOps, List.countP_reverse, h2, h.pop],
    by rw [uncomputeOps, List.countP_reverse, h3, h.make],
    by rw [uncomputeOps, List.length_reverse, h4, h.len]⟩

theorem counts_leaveBefore20 (s : Nat) (hw : 1 ≤ wpP20 s) :
    Counts (leaveBefore20 s) 45 (wpP20 s + 78) (wpP20 s + 57) (5 * wpP20 s + 431) := by
  have c0 : Counts (fix0P20 s (sbP20 s)) 22 0 0 90 := ⟨rfl, rfl, rfl, rfl⟩
  have c1 : Counts (leaveFix1_20 s) 0 0 0 20 := ⟨rfl, rfl, rfl, rfl⟩
  have c2 : Counts (fix2P20 s (sbP20 s)) 2 39 58 164 := ⟨rfl, rfl, rfl, rfl⟩
  have c3 : Counts (leaveFix3_20 (sbP20 s)) 0 1 0 3 := ⟨rfl, rfl, rfl, rfl⟩
  have c4 : Counts (leaveFix4_20 s) 0 20 0 40 := ⟨rfl, rfl, rfl, rfl⟩
  have c5a : Counts (leaveFix5Pre20 s) 0 18 0 39 := ⟨rfl, rfl, rfl, rfl⟩
  have c5b : Counts (rowGates (e0P20 s + 6) (moveRows20 s)) 21 0 0 63 := by
    have r := counts_rowGates (e0P20 s + 6) (moveRows20 s)
    have hl : (moveRows20 s).length = 21 := by simp [moveRows20]
    rw [hl] at r; exact r
  have c5c : Counts (leaveFix5Post20 s) 0 1 0 13 := ⟨rfl, rfl, rfl, rfl⟩
  have c5 : Counts (leaveFix5Move20 s) 21 19 0 115 :=
    ((c5a.app c5b).app c5c).congr rfl rfl rfl rfl
  have c6core : Counts (leaveAdjustCore20 s) 0 (wpP20 s - 1) (wpP20 s - 1) (5 * wpP20 s - 2) := by
    unfold leaveAdjustCore20 adjustG
    exact ((counts_cxsG _ _).app ((counts_addG _ _ _ (by simp; omega)).app (counts_cxsG _ _))).congr
      (by simp) (by simp) (by simp) (by simp; omega)
  have c6 : Counts (leaveAdjust20 s) 0 (wpP20 s - 1) (wpP20 s - 1) (5 * wpP20 s - 1) :=
    ((⟨rfl, rfl, rfl, rfl⟩ : Counts [.cx (e0P20 s + 6) (e0P20 s + 3)] 0 0 0 1).app c6core).congr
      (by omega) (by omega) (by omega) (by omega)
  exact ((((((c0.app c1).app c2).app c3).app c4).app c5).app c6).congr
    (by omega) (by omega) (by omega) (by omega)

theorem counts_leaveAfter20 (s : Nat) (hL1 : 2 ≤ lowsP20 s) (hL2 : lowsP20 s ≤ 22)
    (hLW : lowsP20 s ≤ liveW20 s) (hn : 2 ≤ nextWp20 s) :
    Counts (leaveAfter20 s) (lowsP20 s + 10) (liveW20 s + 2 * lowsP20 s - 1)
      (liveW20 s + lowsP20 s + 62) (4 * liveW20 s + 9 * lowsP20 s + 293 + 3 * nextWp20 s) := by
  have c8 : Counts (fix8P20 s) 0 0 0 4 := ⟨rfl, rfl, rfl, rfl⟩
  have cg : Counts (glueG3_20 s) 1 0 0 3 := ⟨rfl, rfl, rfl, rfl⟩
  have c9 : Counts (leaveJoinMove20 s) 9 0 22 (136 - lowsP20 s) := by
    have hw := counts_wordGM 1624 (columnsP20 s)
    have e1 : (columnsP20 s).length = 22 := by simp [columnsP20]
    have e2 : (columnsP20 s).countP (fun r => r.hot.isSome) = 21 := by
      simp only [columnsP20, List.countP_map]
      show (List.range 22).countP (fun i => (if i < 21 then some (tagsP20.getD i 0) else none : Option Wire).isSome) = 21
      decide
    have e3 : (columnsP20 s).countP (fun r => r.low) = lowsP20 s := by
      simp only [columnsP20, List.countP_map]
      show (List.range 22).countP (fun i => decide (i < lowsP20 s)) = lowsP20 s
      rw [countP_range_lt]; omega
    rw [e1, e2, e3] at hw
    exact ((KeptParity20.counts_placed20 s).app hw).congr (by omega) rfl (by omega) (by omega)
  have c10 : Counts (fix10P20 s) 0 0 0 4 := ⟨rfl, rfl, rfl, rfl⟩
  have c11 : Counts (leaveFix11_20 s) 0 0 19 41 := by
    have hpre : Counts ((leaveFix5Pre20 s).drop 11) 0 18 0 28 := ⟨rfl, rfl, rfl, rfl⟩
    have hpost : Counts (leaveFix5Post20 s) 0 1 0 13 := ⟨rfl, rfl, rfl, rfl⟩
    exact counts_uncomputeOps _ ((hpre.app hpost).congr rfl rfl rfl rfl)
  have c12 : Counts (leaveFix12_20 s) 0 0 20 40 :=
    counts_uncomputeOps _ (⟨rfl, rfl, rfl, rfl⟩ : Counts (leaveFix4_20 s) 0 20 0 40)
  have c13 : Counts (leaveLowStore20 s) 0 (2 * lowsP20 s - 2) (lowsP20 s) (6 * lowsP20 s + 1) := by
    unfold leaveLowStore20
    have h1 : Counts [.cx (e0P20 s + 3) 1560, .cx 1559 1560, .pop (e0P20 s + 3) (e0P20 s + 4) 1559] 0 0 1 3 := ⟨rfl, rfl, rfl, rfl⟩
    have h1b : Counts [.cx (a0P20 s - 1) 1557, .x 1557, .make (b0P20 s - 1) 1557 1558] 0 1 0 3 := ⟨rfl, rfl, rfl, rfl⟩
    have h2 := counts_mapG (List.range (lowsP20 s - 1)) (fun i => Gate.make 1556 (a0P20 s + i) (b0P20 s + i))
      false true false (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    have h3 := counts_xsG ((List.range (lowsP20 s - 1)).map (b0P20 s + ·))
    have h4 := counts_addG ((List.range (lowsP20 s - 1 - 1)).map (1559 + ·)) ((List.range (lowsP20 s - 1)).map (b0P20 s + ·)) 1558 (by simp; omega)
    have h5 : Counts [.pop (b0P20 s - 1) 1557 1558, .cx (a0P20 s - 1) 1557, .x 1557] 0 0 1 3 := ⟨rfl, rfl, rfl, rfl⟩
    exact ((((((h1.app h1b).app h2).app h3).app h4).app h3).app h5).congr (by simp) (by simp; omega) (by simp; omega) (by simp; omega)
  have c14 : Counts (leaveStoreMapped20 s) 0 (liveW20 s + 1) (liveW20 s) (4 * liveW20 s + 9) := by
    unfold leaveStoreMapped20
    let L := lowsP20 s
    let H := liveW20 s - L
    have h1 : Counts [.x 1558, .x (a0P20 s + L - 2)] 0 0 0 2 := ⟨rfl, rfl, rfl, rfl⟩
    have h2 := counts_xsG ((List.range H).map fun i => bankW20 s (L + i))
    have h3 := counts_chainG (storeWire20 s) (fun i => if i = 0 then a0P20 s + L - 2 else bankW20 s (L + i - 1))
      (⟨rfl, rfl, rfl, rfl⟩ : Counts [.cx (storeWire20 s (H + 1)) 1557, .x 1557] 0 0 0 2) 0 (H + 1)
    have h4 := counts_xsG ((List.range H).map fun i => bankW20 s (L + i)).reverse
    have h5 : Counts [.x (a0P20 s + L - 2), .x 1558, .make 1556 1557 1558, .x 1558] 0 1 0 4 := ⟨rfl, rfl, rfl, rfl⟩
    have h6 := counts_xsG ((List.range (L-1)).map (b0P20 s - 1 + ·))
    have h7 := counts_chainG (1558 + ·) (b0P20 s - 1 + ·)
      (⟨rfl, rfl, rfl, rfl⟩ : Counts [.cx (1558 + (L-1)) 1556, .x 1556] 0 0 0 2) 0 (L-1)
    have h8 := counts_xsG ((List.range (L-1)).map (b0P20 s - 1 + ·)).reverse
    have h9 : Counts [.x 1558] 0 0 0 1 := ⟨rfl, rfl, rfl, rfl⟩
    have a1 := h1.app h2
    have a2 := a1.app h3
    have a3 := a2.app h4
    have a4 := a3.app h5
    have a5 := a4.app h6
    have a6 := a5.app h7
    have a7 := a6.app h8
    have a8 := a7.app h9
    exact a8.congr (by simp) (by simp [H, L]; omega) (by simp [H, L]; omega) (by simp [H, L]; omega)
  have c15 : Counts (leaveLowClose20 s) (lowsP20 s) 0 0 (4 * lowsP20 s + 20) := by
    unfold leaveLowClose20
    have h1 := counts_xsG ((List.range 20).map (s + 16 + ·))
    have h2 := counts_mapG (List.range (lowsP20 s)) (fun i => .cx (e0P20 s + 5) (b0P20 s - 1 + i))
      false false false (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    have h3 := counts_flatCswap (lowsP20 s) (s + 35) (fun i => b0P20 s - 1 + i) (fun i => a0P20 s - 1 + i)
    exact ((h1.app h2).app h3).congr (by simp) (by simp) (by simp) (by simp; omega)
  have c16 : Counts (leaveClose20 s) 0 0 1 (3 * nextWp20 s + 35) := by
    unfold leaveClose20 closeFlag20
    have h1 := Shadow7.counts_parityG (e0P20 s + 7) (e0P20 s + 4) 1556 (closeRecs20 s)
    have hrlen : (closeRecs20 s).length = 10 := by simp [closeRecs20]
    rw [hrlen] at h1
    have h2 := counts_swapsG (movesP20 s)
    have hlen : (movesP20 s).length = nextWp20 s + 4 := by simp [movesP20]; omega
    rw [hlen] at h2
    exact (h1.app h2).congr (by simp) (by simp) (by simp) (by simp; omega)
  exact (((((((((c8.app cg).app c9).app c10).app c11).app c12).app c13).app c14).app c15).app c16).congr
    (by omega) (by omega) (by omega) (by omega)

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Shadow20.leave20_counts
/-! ### Fast algebraic physicality & domain coverage of `leaveP20` / `leaveInvP20` -/

private theorem proper_flipGate (g : Gate) (h : proper g = true) : proper (flipGate g) = true := by
  cases g <;> exact h

private theorem wires_flipGate (g : Gate) : (flipGate g).wires = g.wires := by
  cases g <;> rfl

private theorem proper_uncomputeOps {gs : List Gate} (h : Proper gs) : Proper (uncomputeOps gs) := by
  intro g hg
  rw [uncomputeOps, List.mem_reverse, List.mem_map] at hg
  obtain ⟨x, hx, rfl⟩ := hg
  exact proper_flipGate x (h x hx)

private theorem allW_uncomputeOps {P : Wire → Prop} {gs : List Gate} (h : AllW P gs) : AllW P (uncomputeOps gs) := by
  intro g hg q hq
  rw [uncomputeOps, List.mem_reverse, List.mem_map] at hg
  obtain ⟨x, hx, rfl⟩ := hg
  rw [wires_flipGate] at hq
  exact h x hx q hq

private theorem fixed20_ok : ∀ j : Fin 10,
    let s := start20 j
    let h := sbP20 s
    (fix0P20 s h ++ leaveFix1_20 s ++ fix2P20 s h ++ leaveFix3_20 h ++ leaveFix4_20 s ++
     leaveFix5Move20 s ++ fix8P20 s ++ fix10P20 s).all
      (fun g => proper g && g.wires.all WindowCovered.domainW) = true := by
  decide +kernel

theorem next_geom20 : ∀ j : Fin 10,
    let s := start20 j
    1640 ≤ nextE0_20 s ∧ nextE0_20 s ≤ 1732 ∧
    66 ≤ nextWp20 s ∧ nextWp20 s ≤ 115 ∧
    lowsP20 s + nextWp20 s ≤ wpP20 s + 22 ∧
    bTopP (s + 20) ≤ 1043 ∧
    850 ≤ bTopP (s + 20) + 3 - nextWp20 s ∧
    bTopP s ≤ 1043 ∧
    liveW20 s - lowsP20 s + 1579 < e0P20 s ∧
    a0P20 s + 21 ≤ 529 ∧
    56 ≤ a0P20 s - 1 ∧
    b0P20 s + lowsP20 s ≤ 1045 ∧
    e0P20 s ≠ nextE0_20 s ∧
    e0P20 s + 5 ≠ nextE0_20 s + 5 ∧
    e0P20 s + 3 ≠ nextE0_20 s + 6 ∧
    e0P20 s + 7 ≠ nextE0_20 s + 7 ∧
    e0P20 s + 6 ≠ nextE0_20 s + 8 := by
  decide +kernel

private theorem domA {q : Wire} (h1 : 56 ≤ q) (h2 : q ≤ 529) : WindowCovered.domainW q = true := by
  rw [WindowCovered.dom_iff]; exact Or.inl ⟨h1, h2⟩

private theorem domB {q : Wire} (h1 : 786 ≤ q) (h2 : q ≤ 1045) : WindowCovered.domainW q = true := by
  rw [WindowCovered.dom_iff]; exact Or.inr (Or.inl ⟨h1, h2⟩)

theorem domC {q : Wire} (h1 : 1556 ≤ q) (h2 : q ≤ 1812) : WindowCovered.domainW q = true := by
  rw [WindowCovered.dom_iff]; exact Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))

theorem leaveBefore20_ok (j : Fin 10) :
    Proper (leaveBefore20 (start20 j)) ∧
    AllW (fun q => WindowCovered.domainW q = true) (leaveBefore20 (start20 j)) := by
  have hg := geom20_facts j
  have hn := next_geom20 j
  have hf := fixed20_ok j
  have hfp : ∀ g ∈ fix0P20 (start20 j) (sbP20 (start20 j)) ++ leaveFix1_20 (start20 j) ++
      fix2P20 (start20 j) (sbP20 (start20 j)) ++ leaveFix3_20 (sbP20 (start20 j)) ++
      leaveFix4_20 (start20 j) ++ leaveFix5Move20 (start20 j),
      proper g = true ∧ ∀ q ∈ g.wires, WindowCovered.domainW q = true := by
    intro g hg'
    have hmem := List.all_eq_true.mp hf g (List.mem_append_left _ (List.mem_append_left _ hg'))
    obtain ⟨hp, hd⟩ := Bool.and_eq_true_iff.mp hmem
    exact ⟨hp, fun q hq => List.all_eq_true.mp hd q hq⟩
  have hadj_p : Proper (leaveAdjust20 (start20 j)) := by
    unfold leaveAdjust20 leaveAdjustCore20
    refine proper_append (fun g hg' => by simp only [List.mem_singleton] at hg'; subst hg'; simp [proper]) ?_
    refine proper_adjustG _ _ _ _ ?_ ?_ ?_
    · intro y hy
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy; rw [List.mem_range] at hi
      have bc := bank20_cases j (i := i) (by omega)
      refine ⟨?_, ?_, ?_⟩
      · intro hmem; obtain ⟨k, hk, heq⟩ := List.mem_map.mp hmem; rw [List.mem_range] at hk
        rcases pool20_cases j k with ⟨_, ep⟩ | ⟨_, ep⟩ <;>
          rcases bc with ⟨_, eb⟩ | ⟨_, _, eb, _, _⟩ | ⟨_, eb, _, _⟩ <;>
          (rw [ep, eb] at heq; unfold Wire at *; omega)
      · rcases bc with ⟨_, eb⟩ | ⟨_, _, eb, _, _⟩ | ⟨_, eb, _, _⟩ <;> (rw [eb]; unfold Wire at *; omega)
      · rcases bc with ⟨_, eb⟩ | ⟨_, _, eb, _, _⟩ | ⟨_, eb, _, _⟩ <;> (rw [eb]; unfold Wire at *; omega)
    · intro hmem; obtain ⟨k, hk, heq⟩ := List.mem_map.mp hmem; rw [List.mem_range] at hk
      rcases pool20_cases j k with ⟨_, ep⟩ | ⟨_, ep⟩ <;> (rw [ep] at heq; unfold Wire at *; omega)
    · exact List.Nodup.map_on (fun a _ b _ e => by
        rcases pool20_cases j a with ⟨_, ea⟩ | ⟨_, ea⟩ <;>
          rcases pool20_cases j b with ⟨_, eb⟩ | ⟨_, eb⟩ <;>
          (rw [ea, eb] at e; unfold Wire at *; omega)) List.nodup_range
  have hadj_w : AllW (fun q => WindowCovered.domainW q = true) (leaveAdjust20 (start20 j)) := by
    unfold leaveAdjust20 leaveAdjustCore20
    refine allW_append (fun g hg' q hq => by
      simp only [List.mem_singleton] at hg'; subst hg'
      simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> exact domC (by unfold Wire; omega) (by unfold Wire; omega)) ?_
    refine allW_adjustG _ _ _ _ (fun y hy => ?_) (fun c hc => ?_)
      (domC (by unfold Wire; omega) (by unfold Wire; omega))
      (domC (by decide) (by decide))
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy; rw [List.mem_range] at hi
      rcases bank20_cases j (i := i) (by omega) with ⟨_, e⟩ | ⟨_, _, e, _, _⟩ | ⟨_, e, _, _⟩
      · rw [e]; exact domC (by unfold Wire at *; omega) (by unfold Wire at *; omega)
      · have hb0 : b0P20 (start20 j) = 787 + sbP20 (start20 j) := rfl
        exact domB (by unfold Wire at *; omega) (by unfold Wire at *; omega)
      · exact domC (by unfold Wire at *; omega) (by unfold Wire at *; omega)
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hc; rw [List.mem_range] at hk
      rcases pool20_cases j k with ⟨_, e⟩ | ⟨_, e⟩ <;>
        (rw [e]; exact domC (by unfold Wire at *; omega) (by unfold Wire at *; omega))
  unfold leaveBefore20
  exact ⟨proper_append (fun g hg' => (hfp g hg').1) hadj_p,
    allW_append (fun g hg' => (hfp g hg').2) hadj_w⟩

private theorem events20_ok : ∀ j : Fin 10,
    (closeFlag20 (start20 j)).all
      (fun g => proper g && g.wires.all WindowCovered.domainW) = true := by
  decide +kernel

private theorem moves20_ok : ∀ j : Fin 10,
    (movesP20 (start20 j)).all (fun p =>
      decide (p.1 ≠ p.2) && WindowCovered.domainW p.1 && WindowCovered.domainW p.2) = true := by
  decide +kernel

/-- replay relief (helper-field): `Partial.chainG` in accumulator form (its recursive call sits left of `++`, so
    the kernel peels one append per link for every gate: quadratic in the chain length). -/
private def fieldHM2_chainAcc (c seq : Nat → Wire) (body : List GateMirror.Gate) :
    Nat → Nat → List GateMirror.Gate → List GateMirror.Gate
  | _, 0, acc => body ++ acc
  | i, n + 1, acc => .make (c i) (seq i) (c (i + 1)) ::
      fieldHM2_chainAcc c seq body (i + 1) n (.pop (c i) (seq i) (c (i + 1)) :: acc)

private theorem fieldHM2_chainAcc_eq (c seq : Nat → Wire) (body : List GateMirror.Gate) :
    ∀ (n i : Nat) (acc : List GateMirror.Gate),
      fieldHM2_chainAcc c seq body i n acc = Partial.chainG c seq body i n ++ acc
  | 0, i, acc => by rw [fieldHM2_chainAcc, Partial.chainG]
  | n + 1, i, acc => by
      rw [fieldHM2_chainAcc, fieldHM2_chainAcc_eq c seq body n (i + 1), Partial.chainG]
      simp only [List.cons_append, List.append_assoc, List.nil_append]

private theorem fieldHM2_chainG_eq (c seq : Nat → Wire) (body : List GateMirror.Gate) (i n : Nat) :
    Partial.chainG c seq body i n = fieldHM2_chainAcc c seq body i n [] := by
  rw [fieldHM2_chainAcc_eq, List.append_nil]

private theorem after20_tail_ok : ∀ j : Fin 10,
    (glueG3_20 (start20 j) ++ leaveLowStore20 (start20 j) ++ leaveStoreMapped20 (start20 j) ++
      leaveLowClose20 (start20 j)).all (fun g => proper g && g.wires.all WindowCovered.domainW) = true := by
  simp only [leaveStoreMapped20, fieldHM2_chainG_eq]
  decide +kernel

theorem leaveAfter20_ok (j : Fin 10) :
    Proper (leaveAfter20 (start20 j)) ∧
    AllW (fun q => WindowCovered.domainW q = true) (leaveAfter20 (start20 j)) := by
  have hg := geom20_facts j
  have hn := next_geom20 j
  have hf := fixed20_ok j
  have ha0 : a0P20 (start20 j) = start20 j + sbP20 (start20 j) + 37 := rfl
  have hb0 : b0P20 (start20 j) = 787 + sbP20 (start20 j) := rfl
  have bankDom : ∀ i < wpP20 (start20 j) + 20, WindowCovered.domainW (bankW20 (start20 j) i) = true := by
    intro i hi
    rcases bank20_cases j (i := i) hi with ⟨_, e⟩ | ⟨_, _, e, _, _⟩ | ⟨_, e, _, _⟩
    · rw [e]; exact domC (by unfold Wire at *; omega) (by unfold Wire at *; omega)
    · exact domB (by unfold Wire at *; omega) (by unfold Wire at *; omega)
    · exact domC (by unfold Wire at *; omega) (by unfold Wire at *; omega)
  have hfixed_mem : ∀ g ∈ fix8P20 (start20 j) ++ fix10P20 (start20 j) ++
      (leaveFix5Pre20 (start20 j)).drop 11 ++ leaveFix5Post20 (start20 j) ++ leaveFix4_20 (start20 j),
      proper g = true ∧ ∀ q ∈ g.wires, WindowCovered.domainW q = true := by
    intro g hg'
    have hmem : g ∈ fix0P20 (start20 j) (sbP20 (start20 j)) ++ leaveFix1_20 (start20 j) ++
        fix2P20 (start20 j) (sbP20 (start20 j)) ++ leaveFix3_20 (sbP20 (start20 j)) ++
        leaveFix4_20 (start20 j) ++ leaveFix5Move20 (start20 j) ++
        fix8P20 (start20 j) ++ fix10P20 (start20 j) := by
      simp only [List.mem_append] at hg' ⊢
      rcases hg' with (((h | h) | h) | h) | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
      · exact Or.inl (Or.inl (Or.inr (by unfold leaveFix5Move20; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_of_mem_drop h)))))
      · exact Or.inl (Or.inl (Or.inr (by unfold leaveFix5Move20; exact List.mem_append_right _ h)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
    obtain ⟨hp, hd⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hf g hmem)
    exact ⟨hp, fun q hq => List.all_eq_true.mp hd q hq⟩
  have h8 : Proper (fix8P20 (start20 j)) ∧ AllW (fun q => WindowCovered.domainW q = true) (fix8P20 (start20 j)) :=
    ⟨fun g h => (hfixed_mem g (by simp [h])).1, fun g h => (hfixed_mem g (by simp [h])).2⟩
  have h10 : Proper (fix10P20 (start20 j)) ∧ AllW (fun q => WindowCovered.domainW q = true) (fix10P20 (start20 j)) :=
    ⟨fun g h => (hfixed_mem g (by simp [h])).1, fun g h => (hfixed_mem g (by simp [h])).2⟩
  have h11 : Proper (leaveFix11_20 (start20 j)) ∧ AllW (fun q => WindowCovered.domainW q = true) (leaveFix11_20 (start20 j)) :=
    ⟨proper_uncomputeOps (fun g h => (hfixed_mem g (by simp only [List.mem_append] at h ⊢; tauto)).1),
     allW_uncomputeOps (fun g h => (hfixed_mem g (by simp only [List.mem_append] at h ⊢; tauto)).2)⟩
  have h12 : Proper (leaveFix12_20 (start20 j)) ∧ AllW (fun q => WindowCovered.domainW q = true) (leaveFix12_20 (start20 j)) :=
    ⟨proper_uncomputeOps (fun g h => (hfixed_mem g (by simp [h])).1),
     allW_uncomputeOps (fun g h => (hfixed_mem g (by simp [h])).2)⟩
  have h9 : Proper (leaveJoinMove20 (start20 j)) ∧ AllW (fun q => WindowCovered.domainW q = true) (leaveJoinMove20 (start20 j)) := by
    unfold leaveJoinMove20
    have hkp := KeptParity20.placed20_ok j
    have hkept_p : Proper (KeptParity20.placed20 (start20 j)) :=
      fun g hg' => (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hkp g hg')).1
    have hkept_w : AllW (fun q => WindowCovered.domainW q = true) (KeptParity20.placed20 (start20 j)) :=
      fun g hg' q hq => List.all_eq_true.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hkp g hg')).2 q hq
    have hwm_p : Proper (wordGM 1624 (columnsP20 (start20 j))) := by
      refine proper_wordGM 1624 _ (fun r hr => ?_)
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr; rw [List.mem_range] at hi
      have bc := bank20_cases j (i := i) (by omega)
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro w hw; dsimp only at hw; split at hw
        · cases hw; have tr := tagsP20_getD_range (k := i) (by omega); unfold Wire at *; omega
        · cases hw
      · dsimp only; unfold Wire; omega
      · dsimp only; rcases bc with ⟨_, e⟩ | ⟨_, _, e, _, _⟩ | ⟨_, e, _, _⟩ <;> (rw [e]; unfold Wire at *; omega)
      · dsimp only; rcases bc with ⟨_, e⟩ | ⟨_, _, e, _, _⟩ | ⟨_, e, _, _⟩ <;> (rw [e]; unfold Wire at *; omega)
    have hwm_w : AllW (fun q => WindowCovered.domainW q = true) (wordGM 1624 (columnsP20 (start20 j))) := by
      refine allW_wordGM _ (domC (by decide) (by decide)) _ (fun r hr => ?_)
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr; rw [List.mem_range] at hi
      refine ⟨?_, domA (by dsimp only; unfold Wire at *; omega) (by dsimp only; unfold Wire at *; omega), bankDom i (by omega)⟩
      intro w hw; dsimp only at hw; split at hw
      · cases hw; have tr := tagsP20_getD_range (k := i) (by omega)
        exact domC (by unfold Wire at *; omega) (by unfold Wire at *; omega)
      · cases hw
    exact ⟨proper_append hkept_p hwm_p, allW_append hkept_w hwm_w⟩
  have htail := after20_tail_ok j
  have mkp : ∀ {gs : List Gate}, gs.all (fun g => proper g && g.wires.all WindowCovered.domainW) = true →
      Proper gs ∧ AllW (fun q => WindowCovered.domainW q = true) gs := fun hh =>
    ⟨fun g hg => (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hh g hg)).1,
     fun g hg q hq => List.all_eq_true.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hh g hg)).2 q hq⟩
  simp only [List.all_append, Bool.and_eq_true] at htail
  have hg3 := mkp htail.1.1.1
  have h13 := mkp htail.1.1.2
  have h14 := mkp htail.1.2
  have h15 := mkp htail.2
  have h16 : Proper (leaveClose20 (start20 j)) ∧ AllW (fun q => WindowCovered.domainW q = true) (leaveClose20 (start20 j)) := by
    unfold leaveClose20
    have hev := events20_ok j
    have hmv := moves20_ok j
    refine ⟨proper_append (fun g hg' => (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hev g hg')).1)
      (proper_swapsG _ (fun p hp => of_decide_eq_true (Bool.and_eq_true_iff.mp
        (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hmv p hp)).1).1)),
      allW_append (fun g hg' q hq => List.all_eq_true.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hev g hg')).2 q hq)
      (allW_swapsG _ (fun p hp => ⟨(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hmv p hp)).1).2,
        (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hmv p hp)).2⟩))⟩
  unfold leaveAfter20
  exact ⟨proper_append (proper_append (proper_append (proper_append (proper_append (proper_append (proper_append
    (proper_append (proper_append h8.1 hg3.1) h9.1) h10.1) h11.1) h12.1) h13.1) h14.1) h15.1) h16.1,
    allW_append (allW_append (allW_append (allW_append (allW_append (allW_append (allW_append
    (allW_append (allW_append h8.2 hg3.2) h9.2) h10.2) h11.2) h12.2) h13.2) h14.2) h15.2) h16.2⟩

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Shadow20.leave20_phys
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Shadow20.leave20_cov
/-! ### Stage 6B3: `beforeRow20` / `afterRow20` / `leaveP20Red` (`LeaveReductions` parity on `k = 20`) -/

def firstRows20 (s h : Nat) : List Gate := (fix0P20 s h).take 62

def cell21_20 (s h : Nat) : List Gate :=
  [.cx (s + h + 56) (h + 806), .ccx (s + 35) (h + 806) (s + h + 56), .cx (s + h + 56) (h + 806)]

def shortCell20 (s h : Nat) : List Gate :=
  let a := s + h + 56
  let b := h + 806
  let z := h + 1584
  [.cx a b, .cx b a, .cx z a, .pop (s + 35) b a, .cx z a, .cx b a, .cx a b]

def headEnd20 (s h : Nat) : List Gate := [.cx (s + h + 57) (h + 807)]

def headA1_20 (s : Nat) : List Gate :=
  let h := sbP20 s
  (fix0P20 s h).drop 67 ++ leaveFix1_20 s ++ fix2P20 s h

def headC0_20 (s : Nat) : List Gate :=
  let h := sbP20 s
  [.cx (h + 1582) 1560, .cx 1559 1560] ++ leaveFix4_20 s ++ leaveFix5Pre20 s

def headC1_20 (s : Nat) : List Gate :=
  rowGates (e0P20 s + 6) ((moveRows20 s).drop 1) ++ leaveFix5Post20 s ++ leaveAdjust20 s

def beforeRow20 (s : Nat) : List Gate :=
  let h := sbP20 s
  firstRows20 s h ++ shortCell20 s h ++ headEnd20 s h ++
  [.pop (s + 35) (h + 807) (s + h + 57)] ++ headA1_20 s ++
  [.cx (h + 1583) 1559] ++ headC0_20 s ++
  [.make (tagsP20.getD 0 0) (a0P20 s - 1) (e0P20 s + 6), .cx (e0P20 s + 6) (a0P20 s - 1)] ++
  headC1_20 s

def colsC20 (s : Nat) : List HighBankJoin.Column :=
  (List.range 21).map fun i =>
    ⟨decide (i < lowsP20 s), some (tagsP20.getD i 0), a0P20 s - 1 + i, bankW20 s i⟩

def tailD0_20 (s : Nat) : List Gate :=
  fix8P20 s ++ glueG3_20 s ++ KeptParity20.placed20 s ++ CRTBarrel.wordPre 1624 (colsC20 s)

def tailD1_20 (s : Nat) : List Gate :=
  CRTBarrel.wordPost 1624 (colsC20 s) ++ fix10P20 s ++ leaveFix11_20 s ++ leaveFix12_20 s ++
  [.cx (e0P20 s + 3) 1560, .cx 1559 1560]

def lowRest20_pub (s : Nat) : List Gate :=
  let L := lowsP20 s - 1
  let bs := (List.range L).map (b0P20 s + ·)
  [.cx (a0P20 s - 1) 1557, .x 1557, .make (b0P20 s - 1) 1557 1558] ++
  ((List.range L).map fun i => .make 1556 (a0P20 s + i) (b0P20 s + i)) ++ xsG bs ++
  addG bs ((List.range (L - 1)).map (1559 + ·)) 1558 ++ xsG bs ++
  [.pop (b0P20 s - 1) 1557 1558, .cx (a0P20 s - 1) 1557, .x 1557]

def storeHead20 (s : Nat) : List Gate :=
  let L := lowsP20 s
  let top := a0P20 s + L - 2
  let H := liveW20 s - L
  [.x 1558, .x top] ++ xsG ((List.range H).map fun i => bankW20 s (L + i))

def tailE0_20 (s : Nat) : List Gate := lowRest20_pub s ++ storeHead20 s

def chainMid20 (s : Nat) : List Gate :=
  let L := lowsP20 s
  let top := a0P20 s + L - 2
  let H := liveW20 s - L
  chainG (storeWire20 s) (fun i => if i = 0 then top else bankW20 s (L + i - 1))
    [.cx (storeWire20 s (H + 1)) 1557, .x 1557] 1 H

def tailE1_20 (s : Nat) : List Gate :=
  let L := lowsP20 s
  let top := a0P20 s + L - 2
  let H := liveW20 s - L
  let hi := (List.range H).map fun i => bankW20 s (L + i)
  let seq2 := (List.range (L-1)).map (b0P20 s - 1 + ·)
  xsG hi.reverse ++ [.x top, .x 1558, .make 1556 1557 1558, .x 1558] ++ xsG seq2 ++
  chainG (1558 + ·) (b0P20 s - 1 + ·) [.cx (1558 + (L-1)) 1556, .x 1556] 0 (L-1) ++
  xsG seq2.reverse ++ [.x 1558] ++ leaveLowClose20 s ++ leaveClose20 s

/-- Low chain top on the 20-tick leaves: `1556` is clean right after the innermost low link, so the
link `make; cx; x; pop` becomes `x; pop` straight on `1556` (one fewer make). -/
def lowHead20 (s : Nat) : List Gate := DeadJoin.chainPre7 (1558 + ·) (b0P20 s - 1 + ·) 0 (lowsP20 s - 2)

def lowTail20 (s : Nat) : List Gate := DeadJoin.chainPost7 (1558 + ·) (b0P20 s - 1 + ·) 0 (lowsP20 s - 2)

def lowOld20 (s : Nat) : List Gate :=
  [.make (1558 + (lowsP20 s - 2)) (b0P20 s - 1 + (lowsP20 s - 2)) (1558 + (lowsP20 s - 1)),
   .cx (1558 + (lowsP20 s - 1)) 1556, .x 1556,
   .pop (1558 + (lowsP20 s - 2)) (b0P20 s - 1 + (lowsP20 s - 2)) (1558 + (lowsP20 s - 1))]

def lowNew20 (s : Nat) : List Gate :=
  [.x 1556, .pop (1558 + (lowsP20 s - 2)) (b0P20 s - 1 + (lowsP20 s - 2)) 1556]

def lowPre20 (s : Nat) : List Gate :=
  let L := lowsP20 s
  let top := a0P20 s + L - 2
  let H := liveW20 s - L
  let hi := (List.range H).map fun i => bankW20 s (L + i)
  let seq2 := (List.range (L - 1)).map (b0P20 s - 1 + ·)
  xsG hi.reverse ++ [.x top, .x 1558, .make 1556 1557 1558, .x 1558] ++ xsG seq2 ++ lowHead20 s

def lowPost20 (s : Nat) : List Gate :=
  let seq2 := (List.range (lowsP20 s - 1)).map (b0P20 s - 1 + ·)
  lowTail20 s ++ (xsG seq2.reverse ++ [.x 1558])

def tailE1_20S (s : Nat) : List Gate :=
  lowPre20 s ++ (lowNew20 s ++ (lowPost20 s ++ (leaveLowClose20 s ++ leaveClose20 s)))

theorem tailE1_20_low_split : ∀ j : Fin 10, tailE1_20 (start20 j) =
    lowPre20 (start20 j) ++ (lowOld20 (start20 j) ++ (lowPost20 (start20 j) ++
      (leaveLowClose20 (start20 j) ++ leaveClose20 (start20 j)))) := by
  decide +kernel

theorem lowPost20_keeps : ∀ j : Fin 10,
    (lowPost20 (start20 j)).all (fun g => decide (GateMirror.target g ≠ 1556)) = true := by
  decide +kernel

theorem low20_dist : ∀ j : Fin 10,
    1558 + (lowsP20 (start20 j) - 2) ≠ 1556 ∧ b0P20 (start20 j) - 1 + (lowsP20 (start20 j) - 2) ≠ 1556 ∧
    1558 + (lowsP20 (start20 j) - 1) ≠ 1556 ∧ 1558 + (lowsP20 (start20 j) - 2) ≠ 1558 + (lowsP20 (start20 j) - 1) ∧
    b0P20 (start20 j) - 1 + (lowsP20 (start20 j) - 2) ≠ 1558 + (lowsP20 (start20 j) - 1) := by
  decide +kernel

def afterRow20 (s : Nat) : List Gate :=
  let top := a0P20 s + lowsP20 s - 2
  tailD0_20 s ++ tailD1_20 s ++ [.cx (e0P20 s + 4) 1559] ++ tailE0_20 s ++
  [.cx top 1559] ++ chainMid20 s ++ [.cx top 1559] ++ tailE1_20 s

namespace TrimHigh
open Arithmetic MappedCompressed IntegerPacket Partial GateMirror Shadow WideReference Shadow20
open SkywalkNat IntegerHigh
set_option exponentiation.threshold 650
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
theorem capped_half20 {bound k n d : Nat} (h : 2 ^ k * n < bound) (hd : d ≤ n) :
    2 ^ (k + 1) * (d / 2) < bound := by
  rw [pow_succ, Nat.mul_assoc]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (show 2 * (d / 2) ≤ n by omega)) h

theorem next_capped20 {bound : Nat} (z : SkywalkNat.State) (a b : Nat)
    (hu : 2 ^ a * z.u < bound) (hv : 2 ^ b * z.v < bound) :
    ∃ c d : Nat, c + d = a + b + 1 ∧ 2 ^ c * (step z).u < bound ∧ 2 ^ d * (step z).v < bound := by
  unfold step
  split_ifs with zero even order
  · exact ⟨a + 1, b, by omega, by have hc : 0 < bound := lt_of_le_of_lt (Nat.zero_le _) hu; simpa [zero] using hc, hv⟩
  · exact ⟨a + 1, b, by omega, capped_half20 hu (le_refl _), hv⟩
  · exact ⟨a + 1, b, by omega, capped_half20 hu (Nat.sub_le _ _), hv⟩
  · exact ⟨b + 1, a, by omega, capped_half20 hv (Nat.sub_le _ _), hu⟩

theorem capped_scales20 {bound : Nat} (x p t : Nat) (hx : x < bound) (hp : p < bound) :
    let z := step^[t] (init x p)
    ∃ a b : Nat, a + b = t ∧ 2 ^ a * z.u < bound ∧ 2 ^ b * z.v < bound := by
  induction t with
  | zero => exact ⟨0, 0, rfl, by simpa [init] using hx, by simpa [init] using hp⟩
  | succ i ih =>
    obtain ⟨a, b, count, hu, hv⟩ := ih
    obtain ⟨c, d, total, nu, nv⟩ := next_capped20 (step^[i] (init x p)) a b hu hv
    rw [Function.iterate_succ_apply']
    exact ⟨c, d, by omega, nu, nv⟩

theorem unscale20 {a u : Nat} (pos : 0 < u) (h : 2 ^ a * u < 2 ^ 256) :
    a < 256 ∧ u < 2 ^ (256 - a) := by
  have lt : a < 256 := by
    by_contra! lo
    have hp := Nat.pow_le_pow_right (by decide : 0 < 2) lo
    have hm := Nat.mul_le_mul_left (2 ^ a) pos
    rw [Nat.mul_one] at hm
    omega
  refine ⟨lt, Nat.lt_of_mul_lt_mul_left (a := 2 ^ a) ?_⟩
  rw [← pow_add, Nat.add_sub_of_le lt.le]
  exact h

theorem sum_late_tight (x p t : Nat) (good : WideReference.Bounds x p) (lo : 256 ≤ t) (hi : t ≤ 510) :
    (step^[t] (init x p)).u + (step^[t] (init x p)).v ≤ 2^(511-t) := by
  let z := step^[t] (init x p)
  change z.u+z.v ≤ 2^(511-t)
  have valid := iter_valid t (init x p) good.positive good.odd
  change 0<z.v ∧ z.v%2=1 ∧ z.u.gcd z.v=x.gcd p at valid
  by_cases empty : z.u=0
  · have hg := valid.2.2
    rw [empty,Nat.gcd_zero_left] at hg
    have one : z.v=1 := hg.trans good.coprime
    rw [empty,one,Nat.zero_add]
    have := Nat.one_le_two_pow (n := 511 - t)
    omega
  · obtain ⟨a,b,total,hu,hv⟩ := capped_scales20 x p t (lt_trans good.small good.cap) good.cap
    obtain ⟨aa,smallU⟩ := unscale20 (Nat.pos_of_ne_zero empty) (show 2^a*z.u < 2^256 from hu)
    obtain ⟨bb,smallV⟩ := unscale20 valid.1 (show 2^b*z.v < 2^256 from hv)
    by_cases ea : a=255
    · rw [ea] at smallU
      norm_num at smallU
      rw [show 511-t = 256-b by omega]
      omega
    by_cases eb : b=255
    · rw [eb] at smallV
      norm_num at smallV
      rw [show 511-t = 256-a by omega]
      omega
    have ub := smallU.trans_le (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 256-a ≤ 510-t))
    have vb := smallV.trans_le (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 256-b ≤ 510-t))
    rw [show 511-t=(510-t)+1 by omega,pow_succ]
    omega


abbrev eligible (j : Fin 10) : Prop := j.val < 3 ∨ 5 ≤ j.val

theorem geometry : ∀ j : Fin 10, eligible j →
    let s := start20 j
    let b := sbP20 s
    let w := wpP20 s
    2 ≤ w-1 ∧ 1 ≤ s ∧ s ≤ 510 ∧
    ((257 ≤ w-1 + (b+20) ∧ b+20 ≤ 254) ∨
      (256 ≤ s ∧ w-1-1 + (b+20) = 511-s)) := by
  decide +kernel

theorem headroom (j : Fin 10) (hj : eligible j) (x p : Nat) (good : Bounds x p) :
    Shadow.high (sbP20 (start20 j)) 20 (step^[start20 j] (init x p)) + 1 <
      2^(wpP20 (start20 j)-1) := by
  obtain ⟨two, lo, hi, h⟩ := geometry j hj
  apply (env_room20 (e := sbP20 (start20 j)+20) (W := wpP20 (start20 j)-1) _).1
  rcases h with a | ⟨a,b⟩
  · exact Or.inl ⟨a.1,a.2,LeaveJ.sum_early x p _ (good.small.trans good.cap) good.cap lo⟩
  · exact Or.inr ⟨two, b ▸ sum_late_tight x p _ good a hi⟩

def short (s : Nat) := adjustG ((List.range (wpP20 s-1)).map (bankW20 s))
  ((List.range (wpP20 s-2)).map (poolW20 s)) (e0P20 s+3) 1601

private theorem shortGeometryMask : ∀ j : Fin 10,
    let s := start20 j
    let w := wpP20 s
    let ys := (List.range (w-1)).map (bankW20 s)
    let cs := (List.range (w-2)).map (poolW20 s)
    let y := bankW20 s (w-1)
    let c := poolW20 s (w-2)
    let cin := e0P20 s+3
    2 ≤ w ∧ StairLoan.nodupMask (cin :: ((ys++[y])++(cs++[c]))) 0 = true ∧
      (1601 : Wire) ∉ ys++[y] := by decide +kernel

theorem shortGeometry : ∀ j : Fin 10,
    let s := start20 j
    let w := wpP20 s
    let ys := (List.range (w-1)).map (bankW20 s)
    let cs := (List.range (w-2)).map (poolW20 s)
    let y := bankW20 s (w-1)
    let c := poolW20 s (w-2)
    let cin := e0P20 s+3
    2 ≤ w ∧ (cin :: ((ys++[y])++(cs++[c]))).Nodup ∧ (cin :: (ys++cs)).Nodup ∧
      (1601 : Wire) ∉ ys++[y] := by
  intro j
  obtain ⟨w, mask, neg⟩ := shortGeometryMask j
  have full := StairLoan.nodup_of_mask _ mask
  refine ⟨w, full, full.sublist ?_, neg⟩
  apply List.Sublist.cons₂
  exact List.Sublist.append (List.sublist_append_left _ _) (List.sublist_append_left _ _)

theorem runShort (j : Fin 10) (u : State) (hphys : Proper (short (start20 j)))
    (hclean : ∀ q ∈ (List.range (wpP20 (start20 j)-1)).map (poolW20 (start20 j)),u.basis q=false)
    (hsmall : regValue ((List.range (wpP20 (start20 j))).map (bankW20 (start20 j))) u.basis + 1 <
      2^(wpP20 (start20 j)-1))
    (hpos : u.basis (e0P20 (start20 j)+3)=true →
      1 ≤ regValue ((List.range (wpP20 (start20 j))).map (bankW20 (start20 j))) u.basis) :
    (∀ m, run (GateMirror.forward (short (start20 j))) m u =
      run (GateMirror.forward (leaveAdjustCore20 (start20 j))) [] u) ∧
    (∀ n, run (GateMirror.inverse (short (start20 j))) n
      (run (GateMirror.forward (leaveAdjustCore20 (start20 j))) [] u) = u) := by
  let s := start20 j
  let w := wpP20 s
  obtain ⟨two,nd,ns,neg⟩ := shortGeometry j
  change 2 ≤ w at two
  have ys : (List.range w).map (bankW20 s) =
      (List.range (w-1)).map (bankW20 s) ++ [bankW20 s (w-1)] := by
    conv_lhs => rw [show w = (w-1)+1 by omega]
    simp [List.range_succ]
  have cs : (List.range (w-1)).map (poolW20 s) =
      (List.range (w-2)).map (poolW20 s) ++ [poolW20 s (w-2)] := by
    conv_lhs => rw [show w-1 = (w-2)+1 by omega]
    simp [List.range_succ]
  change ∀ q ∈ (List.range (w-1)).map (poolW20 s),u.basis q=false at hclean
  change regValue ((List.range w).map (bankW20 s)) u.basis + 1 < 2^(w-1) at hsmall
  change u.basis (e0P20 s+3)=true → 1 ≤ regValue ((List.range w).map (bankW20 s)) u.basis at hpos
  rw [ys] at hsmall hpos
  rw [cs] at hclean
  have pair := TruncatedAdjust.adjustG_pair
    ((List.range (w-1)).map (bankW20 s)) ((List.range (w-2)).map (poolW20 s))
    (bankW20 s (w-1)) (poolW20 s (w-2)) (e0P20 s+3) 1601 hphys nd ns neg
    (by simp; omega) u hclean (by simpa using hsmall) hpos
  unfold leaveAdjustCore20
  change (∀ m, run (GateMirror.forward (short s)) m u =
    run (GateMirror.forward (adjustG ((List.range w).map (bankW20 s))
      ((List.range (w-1)).map (poolW20 s)) (e0P20 s+3) 1601)) [] u) ∧ _
  simpa only [← ys,← cs] using pair


def selected (s : Nat) : Bool := decide (s < 225 ∨ 257 ≤ s)

theorem selected_eligible : ∀ j : Fin 10, selected (start20 j) = true ↔ eligible j := by
  decide +kernel

def core (s : Nat) : List Gate :=
  if selected s then short s else leaveAdjustCore20 s

private theorem adjustCounts (s w : Nat) (positive : 1 ≤ w) :
    Counts (adjustG ((List.range w).map (bankW20 s))
      ((List.range (w-1)).map (poolW20 s)) (e0P20 s+3) 1601) 0 (w-1) (w-1) (5*w-2) := by
  unfold adjustG
  exact ((counts_cxsG _ _).app ((counts_addG _ _ _ (by simp; omega)).app (counts_cxsG _ _))).congr
    (by simp) (by simp) (by simp) (by simp; omega)

theorem core_counts (j : Fin 10) :
    let s := start20 j
    let saving := if selected s then 1 else 0
    toffoliCount (GateMirror.forward (core s)) + saving =
        toffoliCount (GateMirror.forward (leaveAdjustCore20 s)) ∧
    toffoliCount (inverse (core s)) + saving = toffoliCount (inverse (leaveAdjustCore20 s)) ∧
    measurementCount (GateMirror.forward (core s)) + saving =
        measurementCount (GateMirror.forward (leaveAdjustCore20 s)) ∧
    measurementCount (inverse (core s)) + saving = measurementCount (inverse (leaveAdjustCore20 s)) ∧
    Challenge.gateSlots (GateMirror.forward (core s)) + 6 * saving =
        Challenge.gateSlots (GateMirror.forward (leaveAdjustCore20 s)) ∧
    Challenge.gateSlots (inverse (core s)) + 6 * saving =
        Challenge.gateSlots (inverse (leaveAdjustCore20 s)) := by
  dsimp only
  by_cases pick : selected (start20 j) = true
  · have width : 2 ≤ wpP20 (start20 j) :=
      (show ∀ i : Fin 10, 2 ≤ wpP20 (start20 i) from by decide +kernel) j
    obtain ⟨a,b,c,d,e,f⟩ := (adjustCounts (start20 j) (wpP20 (start20 j)) (by omega)).programs
    obtain ⟨a',b',c',d',e',f'⟩ :=
      (adjustCounts (start20 j) (wpP20 (start20 j)-1) (by omega)).programs
    have shorterCarries : wpP20 (start20 j) - 1 - 1 = wpP20 (start20 j) - 2 := by omega
    rw [shorterCarries] at a' b' c' d' e' f'
    simp only [core,pick,if_true,short,leaveAdjustCore20,a,b,c,d,e,f,a',b',c',d',e',f']
    exact ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩
  · simp [core,pick]


theorem short_mem (j : Fin 10) (g : Gate) (h : g ∈ short (start20 j)) :
    g ∈ leaveAdjustCore20 (start20 j) := by
  let s := start20 j
  let w := wpP20 s
  have two : 2 ≤ w := (shortGeometry j).1
  have ys : (List.range w).map (bankW20 s) =
      (List.range (w-1)).map (bankW20 s) ++ [bankW20 s (w-1)] := by
    conv_lhs => rw [show w = (w-1)+1 by omega]
    simp [List.range_succ]
  have cs : (List.range (w-1)).map (poolW20 s) =
      (List.range (w-2)).map (poolW20 s) ++ [poolW20 s (w-2)] := by
    conv_lhs => rw [show w-1 = (w-2)+1 by omega]
    simp [List.range_succ]
  change g ∈ adjustG ((List.range w).map (bankW20 s))
    ((List.range (w-1)).map (poolW20 s)) (e0P20 s+3) 1601
  rw [ys, cs]
  exact TruncatedAdjust.adjustG_mem _ _ _ _ _ _ (by simp; omega) g h

open DeadJoin
theorem core_pair (j : Fin 10) (s : State)
    (v : RawValid s (leaveAdjustCore20 (start20 j)))
    (pre : selected (start20 j) = true →
      (∀ q ∈ (List.range (wpP20 (start20 j)-1)).map (poolW20 (start20 j)),s.basis q=false) ∧
      regValue ((List.range (wpP20 (start20 j))).map (bankW20 (start20 j))) s.basis + 1 <
        2^(wpP20 (start20 j)-1) ∧
      (s.basis (e0P20 (start20 j)+3)=true →
        1 ≤ regValue ((List.range (wpP20 (start20 j))).map (bankW20 (start20 j))) s.basis)) :
    (∀ m, run (GateMirror.forward (core (start20 j))) m s =
      run (GateMirror.forward (leaveAdjustCore20 (start20 j))) [] s) ∧
    (∀ n, run (inverse (core (start20 j))) n
      (run (GateMirror.forward (leaveAdjustCore20 (start20 j))) [] s) = s) := by
  by_cases h : selected (start20 j) = true
  · obtain ⟨clean,small,pos⟩ := pre h
    simpa only [core,h,if_true] using
      runShort j s (fun g hg => v.physical g (short_mem j g hg)) clean small pos
  · have hfalse : selected (start20 j) = false := Bool.eq_false_iff.mpr h
    simpa only [core,hfalse,Bool.false_eq_true,if_false] using
      And.intro v.default_run (fun n => v.undo_run [] n)

def beforeCore (s : Nat) : List Gate :=
  let h := sbP20 s
  firstRows20 s h ++ shortCell20 s h ++ headEnd20 s h ++
  [.pop (s + 35) (h + 807) (s + h + 57)] ++ headA1_20 s ++
  [.cx (h + 1583) 1559] ++ headC0_20 s ++
  [.make (tagsP20.getD 0 0) (a0P20 s - 1) (e0P20 s + 6), .cx (e0P20 s + 6) (a0P20 s - 1)] ++
  rowGates (e0P20 s + 6) ((moveRows20 s).drop 1) ++ leaveFix5Post20 s ++
  [.cx (e0P20 s+6) (e0P20 s+3)]


def beforeWideTrim (s : Nat) : List Gate := beforeCore s ++ core s

theorem before_split (s : Nat) :
    beforeRow20 s = beforeCore s ++ leaveAdjustCore20 s := by
  simp only [beforeRow20,beforeCore,headC1_20,leaveAdjust20,List.append_assoc,List.cons_append,List.nil_append]


attribute [local irreducible] run in
theorem before_pair (j : Fin 10) (s : State)
    (v : RawValid s (beforeRow20 (start20 j)))
    (pre : selected (start20 j) = true →
      let t := run (GateMirror.forward (beforeCore (start20 j))) [] s
      (∀ q ∈ (List.range (wpP20 (start20 j)-1)).map (poolW20 (start20 j)),t.basis q=false) ∧
      regValue ((List.range (wpP20 (start20 j))).map (bankW20 (start20 j))) t.basis + 1 <
        2^(wpP20 (start20 j)-1) ∧
      (t.basis (e0P20 (start20 j)+3)=true →
        1 ≤ regValue ((List.range (wpP20 (start20 j))).map (bankW20 (start20 j))) t.basis)) :
    (∀ m, run (GateMirror.forward (beforeWideTrim (start20 j))) m s =
      run (GateMirror.forward (beforeRow20 (start20 j))) m s) ∧
    (∀ m n, run (inverse (beforeWideTrim (start20 j))) n
      (run (GateMirror.forward (beforeWideTrim (start20 j))) m s) = s) := by
  rw [before_split] at v
  obtain ⟨same,back⟩ := core_pair j _ v.parts.2 pre
  have raw : RawValid s (beforeCore (start20 j) ++ (leaveAdjustCore20 (start20 j) ++ [])) := by
    simpa only [List.append_nil] using v
  have row := raw_replace _ _ [] _ _ s raw same back
  have fNil : GateMirror.forward [] = [] := rfl
  have rNil : inverse [] = [] := rfl
  simpa only [beforeWideTrim,before_split,forward_app,DeadJoin.inverse_append,
    fNil,rNil,List.append_nil,List.nil_append] using row

def adjustWidth (s : Nat) : Nat := wpP20 s - (if selected s then 1 else 0)

theorem widthDeltas : ∀ j : Fin 10,
    let s := start20 j
    let price := if selected s then 1 else 0
    adjustWidth s + price = wpP20 s ∧ 6 * adjustWidth s + 6 * price = 6 * wpP20 s := by
  decide +kernel

theorem before_mem (j : Fin 10) (g : Gate) (h : g ∈ beforeWideTrim (start20 j)) :
    g ∈ beforeRow20 (start20 j) := by
  rw [before_split]
  rcases List.mem_append.mp h with inPrefix | coreGate
  · exact List.mem_append_left _ inPrefix
  · apply List.mem_append_right
    by_cases takeShort : selected (start20 j) = true
    · exact short_mem j g (by simpa only [core,takeShort,if_true] using coreGate)
    · have full : selected (start20 j) = false := Bool.eq_false_iff.mpr takeShort
      simpa only [core,full,Bool.false_eq_true,if_false] using coreGate

end TrimHigh
end ECDSAAdd.Entrant.StairPacket.Shadow20
end
