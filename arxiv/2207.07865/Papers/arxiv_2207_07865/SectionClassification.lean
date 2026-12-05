module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Emily Frost, Dylan Helliwell, and Suki Shergill, "A new perspective on taxicab conic sections",
arXiv:2207.07865, https://arxiv.org/abs/2207.07865. Original paper copyright (c) 2022 Emily
Frost, Dylan Helliwell, and Suki Shergill, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2207_07865.SectionTopology
import Mathlib.Tactic.FinCases

/-!
# Section 4.4 (Part 3): Characterizing Strip and Conic Section Classification

This module formalizes the characterizing strip `Q_{A, κ}`, its closure `\overline{Q}_{A, κ}` and
boundary `\partial Q_{A, κ}` in the slicing plane `S`, Lemma `\label{striplemma}`, and Theorem
`\label{coniccharacterizationthm}` of *A new perspective on taxicab conic sections*
(`arXiv:2207.07865`, Section `\ref{sectioncarsec}`).

## Main declarations

* `characterizingStrip`, `stripClosure`, `stripFrontier`: the characterizing strip `Q_{A, κ}` and
  its closure and frontier in the 2D topology of `S`, together with `mem_stripClosure_iff`,
  `mem_stripFrontier_iff`, `mem_slicingPlane_diff_stripClosure_iff`, and horizontal-plane
  degenerations.
* `unitSphereVertex`, `unitSphereSlice`: the unit taxicab circle `σ₁(0, 0, 1) ∩ S` and its four
  vertices `e^{0±} = (±1, 0, 1)` and `e^{1±} = (0, ±1, 1)`.
* `striplemma_unitSphereVertex_mem_strip`, `striplemma_center_mem_strip`,
  `striplemma_unitSphereVertex_mem_frontier`, `striplemma_center_mem_frontier`,
  `striplemma_unitSphereVertex_mem_compl`, `striplemma_center_mem_compl`:
  Lemma `\label{striplemma}`.
* `isEllipseSection_of_subset_characterizingStrip`, `isParabolaSection_of_subset_stripClosure`,
  `isHyperbolaSection_of_mem_compl_stripClosure`, `coniccharacterizationthm_fig13_witness`:
  Theorem `\label{coniccharacterizationthm}` and Figure 13 non-vacuity
  witnesses.

## Source correspondence

* Section 4.4: all declarations in this
  module.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2207_07865

open Metric Set

section CharacterizingStripAndClassification

/-- The characterizing strip `Q_{A, κ} = {x ∈ S | |A 0 * x 0 + A 1 * x 1| < M / κ}` in `S`. -/
noncomputable def characterizingStrip (A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (κ : ℝ) :
    Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :=
  {x ∈ slicingPlane | |A 0 * x 0 + A 1 * x 1| < planeMaxNorm A / κ}

theorem characterizingStrip_def (A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (κ : ℝ) :
    characterizingStrip A κ =
      {x ∈ slicingPlane | |A 0 * x 0 + A 1 * x 1| < planeMaxNorm A / κ} := by rfl

@[simp]
theorem mem_characterizingStrip_iff {A x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} {κ : ℝ} :
    x ∈ characterizingStrip A κ ↔
      x 2 = 1 ∧ |A 0 * x 0 + A 1 * x 1| < planeMaxNorm A / κ := by rfl

/-- Closure `\overline{Q}_{A, κ}` in the 2D topology of the slicing plane `S`. -/
noncomputable def stripClosure (A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (κ : ℝ) :
    Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :=
  liftS '' closure (sliceTo2D (characterizingStrip A κ))

theorem stripClosure_def (A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (κ : ℝ) :
    stripClosure A κ = liftS '' closure (sliceTo2D (characterizingStrip A κ)) := by rfl

/-- Boundary `\partial Q_{A, κ}` in the 2D topology of the slicing plane `S`. -/
noncomputable def stripFrontier (A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (κ : ℝ) :
    Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :=
  liftS '' frontier (sliceTo2D (characterizingStrip A κ))

theorem stripFrontier_def (A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (κ : ℝ) :
    stripFrontier A κ = liftS '' frontier (sliceTo2D (characterizingStrip A κ)) := by rfl

private lemma mem_image_liftS_iff {T : Set (PiLp 1 (fun _ : Fin 2 ↦ ℝ))}
    {x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} :
    x ∈ liftS '' T ↔ x ∈ slicingPlane ∧ dropCoord 2 x ∈ T :=
  ⟨fun ⟨u, hu, h⟩ ↦ h ▸ ⟨liftS_mem_slicingPlane u, by simpa using hu⟩,
   fun ⟨hxS, hxT⟩ ↦ ⟨dropCoord 2 x, hxT, liftS_dropCoord hxS⟩⟩

private lemma sliceTo2D_characterizingStrip_eq_image_equiv (A : PiLp 1 (fun _ : Fin 3 ↦ ℝ))
    (κ : ℝ) :
    (coordPlaneIsometryEquiv 2 1) ''
        ((Subtype.val : slicingPlane → PiLp 1 (fun _ : Fin 3 ↦ ℝ)) ⁻¹'
          characterizingStrip A κ) = sliceTo2D (characterizingStrip A κ) := by
  ext u; simp only [mem_image, mem_sliceTo2D_iff, Subtype.exists]
  exact ⟨fun ⟨x, hxS, hxQ, h⟩ ↦ h ▸ by change liftS (dropCoord 2 x) ∈ _; rwa [liftS_dropCoord hxS],
    fun hu ↦ ⟨liftS u, liftS_mem_slicingPlane u, hu, dropCoord_liftS u⟩⟩

private lemma liftS_image_equiv_image (s : Set slicingPlane) :
    liftS '' ((coordPlaneIsometryEquiv 2 1) '' s) = Subtype.val '' s := by
  ext x
  simp only [mem_image]
  constructor
  · rintro ⟨_, ⟨y, hys, rfl⟩, rfl⟩
    exact ⟨y, hys, (liftS_dropCoord y.2).symm⟩
  · rintro ⟨y, hys, rfl⟩
    exact ⟨coordPlaneIsometryEquiv 2 1 y, ⟨y, hys, rfl⟩, liftS_dropCoord y.2⟩

/-- Equivalence of `stripClosure A κ` with the subspace closure inside `↥slicingPlane` via
`coordPlaneIsometryEquiv 2 1`. -/
theorem stripClosure_eq_subtype_closure (A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (κ : ℝ) :
    stripClosure A κ = Subtype.val '' closure
        ((Subtype.val : slicingPlane → PiLp 1 (fun _ : Fin 3 ↦ ℝ)) ⁻¹'
          characterizingStrip A κ) := by
  let e := (coordPlaneIsometryEquiv 2 1).toHomeomorph
  rw [stripClosure_def, ← sliceTo2D_characterizingStrip_eq_image_equiv A κ]
  change liftS '' closure (e '' ((Subtype.val : slicingPlane → PiLp 1 (fun _ : Fin 3 ↦ ℝ)) ⁻¹'
    characterizingStrip A κ)) = _
  rw [← e.image_closure]; exact liftS_image_equiv_image _

/-- Equivalence of `stripFrontier A κ` with the subspace frontier inside `↥slicingPlane` via
`coordPlaneIsometryEquiv 2 1`. -/
theorem stripFrontier_eq_subtype_frontier (A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (κ : ℝ) :
    stripFrontier A κ = Subtype.val '' frontier
        ((Subtype.val : slicingPlane → PiLp 1 (fun _ : Fin 3 ↦ ℝ)) ⁻¹'
          characterizingStrip A κ) := by
  let e := (coordPlaneIsometryEquiv 2 1).toHomeomorph
  rw [stripFrontier_def, ← sliceTo2D_characterizingStrip_eq_image_equiv A κ]
  change liftS '' frontier (e '' ((Subtype.val : slicingPlane → PiLp 1 (fun _ : Fin 3 ↦ ℝ)) ⁻¹'
    characterizingStrip A κ)) = _
  rw [← e.image_frontier]; exact liftS_image_equiv_image _

private noncomputable def planeLinear2D (A : PiLp 1 (fun _ : Fin 3 ↦ ℝ))
    (u : PiLp 1 (fun _ : Fin 2 ↦ ℝ)) : ℝ := A 0 * u 0 + A 1 * u 1

private lemma continuous_planeLinear2D (A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    Continuous (planeLinear2D A) := by
  have h : planeLinear2D A = fun u ↦ A 0 * u 0 + A 1 * u 1 := rfl
  rw [h]; fun_prop

private lemma sliceTo2D_characterizingStrip_eq (A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (κ : ℝ) :
    sliceTo2D (characterizingStrip A κ) =
      {u : PiLp 1 (fun _ : Fin 2 ↦ ℝ) | |planeLinear2D A u| < planeMaxNorm A / κ} := by
  ext u; simp [planeLinear2D]

private lemma closure_sliceTo2D_characterizingStrip {A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (hA : A ≠ 0)
    {κ : ℝ} (hκ : 0 < κ) :
    closure (sliceTo2D (characterizingStrip A κ)) =
      {u : PiLp 1 (fun _ : Fin 2 ↦ ℝ) | |planeLinear2D A u| ≤ planeMaxNorm A / κ} := by
  have hq : 0 < planeMaxNorm A / κ := div_pos ((planeMaxNorm_pos_iff A).mpr hA) hκ
  rw [sliceTo2D_characterizingStrip_eq]
  refine subset_antisymm
    (closure_minimal (fun _ (h : |planeLinear2D A _| < _) ↦ le_of_lt h)
      (isClosed_le (continuous_planeLinear2D A).abs continuous_const))
    fun u hu ↦ Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
  let θ := min (1 / 2 : ℝ) (ε / (2 * (‖u‖ + 1)))
  have hθ0 : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ1 : θ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨(1 - θ) • u, ?_, ?_⟩
  · change |planeLinear2D A ((1 - θ) • u)| < planeMaxNorm A / κ
    rw [show planeLinear2D A ((1 - θ) • u) = (1 - θ) * planeLinear2D A u by
        simp only [planeLinear2D, PiLp.smul_apply, smul_eq_mul]; ring,
      abs_mul, abs_of_pos (sub_pos.mpr hθ1)]
    nlinarith [mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hθ1.le),
      mul_lt_mul_of_pos_right (by linarith : 1 - θ < 1) hq]
  · rw [dist_eq_norm, show u - (1 - θ) • u = θ • u by module, norm_smul, Real.norm_eq_abs,
      abs_of_pos hθ0]
    have h1 := mul_le_mul_of_nonneg_right (min_le_right (1 / 2 : ℝ) (ε / (2 * (‖u‖ + 1))))
      (norm_nonneg u)
    have h2 : (ε / (2 * (‖u‖ + 1))) * ‖u‖ < ε / 2 := by
      calc (ε / (2 * (‖u‖ + 1))) * ‖u‖ = (ε / 2) * (‖u‖ / (‖u‖ + 1)) := by field_simp
        _ < (ε / 2) * 1 := mul_lt_mul_of_pos_left
            ((div_lt_one (by positivity)).mpr (by linarith [norm_nonneg u])) (by positivity)
        _ = ε / 2 := mul_one _
    linarith

theorem mem_stripClosure_iff {A x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (hA : A ≠ 0) {κ : ℝ}
    (hκ : 0 < κ) :
    x ∈ stripClosure A κ ↔
      x ∈ slicingPlane ∧ |A 0 * x 0 + A 1 * x 1| ≤ planeMaxNorm A / κ := by
  rw [stripClosure_def, mem_image_liftS_iff, closure_sliceTo2D_characterizingStrip hA hκ]
  simp [planeLinear2D, Fin.succAbove]

theorem mem_stripFrontier_iff {A x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (hA : A ≠ 0) {κ : ℝ}
    (hκ : 0 < κ) :
    x ∈ stripFrontier A κ ↔
      x ∈ slicingPlane ∧ |A 0 * x 0 + A 1 * x 1| = planeMaxNorm A / κ := by
  have hU : IsOpen (sliceTo2D (characterizingStrip A κ)) := by
    rw [sliceTo2D_characterizingStrip_eq]
    exact isOpen_lt (continuous_planeLinear2D A).abs continuous_const
  rw [stripFrontier_def, mem_image_liftS_iff, hU.frontier_eq, mem_sdiff,
    closure_sliceTo2D_characterizingStrip hA hκ, sliceTo2D_characterizingStrip_eq]
  simp only [mem_ofPred_eq, not_lt, planeLinear2D, dropCoord_apply, Fin.succAbove]
  exact ⟨fun ⟨hxS, hle, hge⟩ ↦ ⟨hxS, le_antisymm hle hge⟩, fun ⟨hxS, heq⟩ ↦ ⟨hxS, heq.le, heq.ge⟩⟩

theorem mem_slicingPlane_diff_stripClosure_iff {A x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (hA : A ≠ 0)
    {κ : ℝ} (hκ : 0 < κ) :
    x ∈ slicingPlane \ stripClosure A κ ↔
      x ∈ slicingPlane ∧ planeMaxNorm A / κ < |A 0 * x 0 + A 1 * x 1| := by
  rw [mem_sdiff, mem_stripClosure_iff hA hκ]
  exact ⟨fun ⟨hxS, h⟩ ↦ ⟨hxS, lt_of_not_ge fun hle ↦ h ⟨hxS, hle⟩⟩,
    fun ⟨hxS, hlt⟩ ↦ ⟨hxS, fun ⟨_, hle⟩ ↦ absurd hle (not_le.mpr hlt)⟩⟩

theorem characterizingStrip_of_isHorizontalPlane {A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hh : IsHorizontalPlane A) {κ : ℝ} (hκ : 0 < κ) :
    characterizingStrip A κ = slicingPlane := by
  have hq : 0 < planeMaxNorm A / κ := div_pos ((planeMaxNorm_pos_iff A).mpr hh.1) hκ
  ext x; simp [hh.2.1, hh.2.2, hq]

theorem stripClosure_of_isHorizontalPlane {A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hh : IsHorizontalPlane A) {κ : ℝ} (hκ : 0 < κ) : stripClosure A κ = slicingPlane := by
  have hq : 0 < planeMaxNorm A / κ := div_pos ((planeMaxNorm_pos_iff A).mpr hh.1) hκ
  ext x; rw [mem_stripClosure_iff hh.1 hκ]; simp [hh.2.1, hh.2.2, hq.le]

theorem stripFrontier_of_isHorizontalPlane {A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hh : IsHorizontalPlane A) {κ : ℝ} (hκ : 0 < κ) : stripFrontier A κ = ∅ := by
  have hq : 0 < planeMaxNorm A / κ := div_pos ((planeMaxNorm_pos_iff A).mpr hh.1) hκ
  ext x; rw [mem_stripFrontier_iff hh.1 hκ]; simp [hh.2.1, hh.2.2, hq.ne]

/-- Vertices `e^{0±} = (±1, 0, 1)` and `e^{1±} = (0, ±1, 1)` of `σ₁(0, 0, 1) ∩ S`. -/
def unitSphereVertex (i : Fin 2) (s : Bool) : PiLp 1 (fun _ : Fin 3 ↦ ℝ) :=
  match i with | 0 => mkVec3 (signReal s) 0 1 | 1 => mkVec3 0 (signReal s) 1

theorem unitSphereVertex_def (i : Fin 2) (s : Bool) :
    unitSphereVertex i s =
      match i with | 0 => mkVec3 (signReal s) 0 1 | 1 => mkVec3 0 (signReal s) 1 := by rfl

@[simp]
theorem unitSphereVertex_zero (s : Bool) : unitSphereVertex 0 s = mkVec3 (signReal s) 0 1 := by rfl

@[simp]
theorem unitSphereVertex_one (s : Bool) : unitSphereVertex 1 s = mkVec3 0 (signReal s) 1 := by rfl

/-- The unit taxicab circle `σ₁(0, 0, 1) ∩ S` in the slicing plane `S`. -/
noncomputable def unitSphereSlice : Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :=
  sphere (mkVec3 0 0 1) 1 ∩ slicingPlane

theorem unitSphereSlice_def : unitSphereSlice = sphere (mkVec3 0 0 1) 1 ∩ slicingPlane := by rfl

@[simp]
theorem mem_unitSphereSlice_iff {x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} :
    x ∈ unitSphereSlice ↔ dist x (mkVec3 0 0 1) = 1 ∧ x 2 = 1 := by rfl

theorem unitSphereVertex_mem_unitSphereSlice (i : Fin 2) (s : Bool) :
    unitSphereVertex i s ∈ unitSphereSlice := by
  rw [mem_unitSphereSlice_iff, dist_taxicab_fin3]; fin_cases i <;> simp [abs_signReal]

private lemma abs_coneLinearVal_unitSphereVertex (a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ))
    (i : Fin 2) (s : Bool) :
    |coneLinearVal A (refDirection a i.castSucc)| =
      |A 0 * unitSphereVertex i s 0 + A 1 * unitSphereVertex i s 1| := by
  fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.castSucc] <;>
    rw [coneLinearVal_refDirection] <;> simp [abs_mul, abs_signReal]

private lemma abs_lin_le_max_of_mem_unitSphereSlice (A : PiLp 1 (fun _ : Fin 3 ↦ ℝ))
    {x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (hx : x ∈ unitSphereSlice) :
    |A 0 * x 0 + A 1 * x 1| ≤ max (|A 0|) (|A 1|) := by
  rw [mem_unitSphereSlice_iff, dist_taxicab_fin3] at hx
  have hsum : |x 0| + |x 1| = 1 := by simpa [hx.2] using hx.1
  calc |A 0 * x 0 + A 1 * x 1|
    _ ≤ |A 0| * |x 0| + |A 1| * |x 1| := by
        simpa [abs_mul] using abs_add_le (A 0 * x 0) (A 1 * x 1)
    _ ≤ max (|A 0|) (|A 1|) * (|x 0| + |x 1|) := by
        nlinarith [le_max_left (|A 0|) (|A 1|), le_max_right (|A 0|) (|A 1|),
          abs_nonneg (x 0), abs_nonneg (x 1)]
    _ = max (|A 0|) (|A 1|) := by rw [hsum, mul_one]

theorem unitSphereSlice_subset_characterizingStrip_iff (A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (κ : ℝ) :
    unitSphereSlice ⊆ characterizingStrip A κ ↔
      ∀ (i : Fin 2) (s : Bool), unitSphereVertex i s ∈ characterizingStrip A κ := by
  refine ⟨fun h i s ↦ h (unitSphereVertex_mem_unitSphereSlice i s), fun hvert x hx ↦ ?_⟩
  have h0 : |A 0| < planeMaxNorm A / κ := by simpa [abs_mul, abs_signReal] using (hvert 0 true).2
  have h1 : |A 1| < planeMaxNorm A / κ := by simpa [abs_mul, abs_signReal] using (hvert 1 true).2
  exact ⟨(mem_unitSphereSlice_iff.mp hx).2,
    (abs_lin_le_max_of_mem_unitSphereSlice A hx).trans_lt (max_lt h0 h1)⟩

theorem unitSphereSlice_subset_stripClosure_iff {A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (hA : A ≠ 0)
    {κ : ℝ} (hκ : 0 < κ) :
    unitSphereSlice ⊆ stripClosure A κ ↔
      ∀ (i : Fin 2) (s : Bool), unitSphereVertex i s ∈ stripClosure A κ := by
  refine ⟨fun h i s ↦ h (unitSphereVertex_mem_unitSphereSlice i s), fun hvert x hx ↦ ?_⟩
  have h0 : |A 0| ≤ planeMaxNorm A / κ := by
    simpa [abs_mul, abs_signReal] using ((mem_stripClosure_iff hA hκ).mp (hvert 0 true)).2
  have h1 : |A 1| ≤ planeMaxNorm A / κ := by
    simpa [abs_mul, abs_signReal] using ((mem_stripClosure_iff hA hκ).mp (hvert 1 true)).2
  rw [mem_stripClosure_iff hA hκ]
  exact ⟨(mem_unitSphereSlice_iff.mp hx).2,
    (abs_lin_le_max_of_mem_unitSphereSlice A hx).trans (max_le h0 h1)⟩

private lemma striplemma_sameSide {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (hA : A ≠ 0) {κ : ℝ}
    (hκ : 0 < κ) (hdeg : IsNondegenerateCone A a) {i : Fin 3}
    (hlt : |coneLinearVal A (refDirection a i)| < planeMaxNorm A / κ) :
    IsFiniteVertex a A κ i true ∧ IsFiniteVertex a A κ i false ∧
      SameSideOfSlicePlane A (nonhorizontalVertex a A κ i true)
        (nonhorizontalVertex a A κ i false) := by
  obtain ⟨hT, hF⟩ := (isFiniteVertex_both_iff hA hκ i).mpr hlt.ne
  exact ⟨hT, hF, (sameSideOfSlicePlane_vertices_iff hA hκ hdeg hT hF).mpr hlt⟩

private lemma striplemma_oppSides {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (hA : A ≠ 0) {κ : ℝ}
    (hκ : 0 < κ) (hdeg : IsNondegenerateCone A a) {i : Fin 3}
    (hgt : planeMaxNorm A / κ < |coneLinearVal A (refDirection a i)|) :
    IsFiniteVertex a A κ i true ∧ IsFiniteVertex a A κ i false ∧
      OppositeSidesOfSlicePlane A (nonhorizontalVertex a A κ i true)
        (nonhorizontalVertex a A κ i false) := by
  obtain ⟨hT, hF⟩ := (isFiniteVertex_both_iff hA hκ i).mpr hgt.ne'
  exact ⟨hT, hF, (oppositeSidesOfSlicePlane_vertices_iff hA hκ hdeg hT hF).mpr hgt⟩

/-- Lemma `\label{striplemma}` (part 1a): if `e^{i±} ∈ Q_{A, κ}` (`i ∈ {0, 1}`), then `v^{i±}` are
finite and lie on the same side of `P^S`. -/
theorem striplemma_unitSphereVertex_mem_strip {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (hA : A ≠ 0)
    {κ : ℝ} (hκ : 0 < κ) (hdeg : IsNondegenerateCone A a) {i : Fin 2} {s : Bool}
    (hs : unitSphereVertex i s ∈ characterizingStrip A κ) :
    IsFiniteVertex a A κ i.castSucc true ∧ IsFiniteVertex a A κ i.castSucc false ∧
      SameSideOfSlicePlane A (nonhorizontalVertex a A κ i.castSucc true)
        (nonhorizontalVertex a A κ i.castSucc false) :=
  striplemma_sameSide hA hκ hdeg (by rw [abs_coneLinearVal_unitSphereVertex a A i s]; exact hs.2)

/-- Lemma `\label{striplemma}` (part 1b): if `a ∈ Q_{A, κ}`, then `v^{2±}` are finite and lie on
the same side of `P^S`. -/
theorem striplemma_center_mem_strip {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (hA : A ≠ 0) {κ : ℝ}
    (hκ : 0 < κ) (hdeg : IsNondegenerateCone A a) (haQ : a ∈ characterizingStrip A κ) :
    IsFiniteVertex a A κ 2 true ∧ IsFiniteVertex a A κ 2 false ∧
      SameSideOfSlicePlane A (nonhorizontalVertex a A κ 2 true)
        (nonhorizontalVertex a A κ 2 false) :=
  striplemma_sameSide hA hκ hdeg (by rw [coneLinearVal_refDirection]; exact haQ.2)

/-- Lemma `\label{striplemma}` (part 2a): if `e^{i±} ∈ ∂Q_{A, κ}` (`i ∈ {0, 1}`), then one of
`v^{i±}` lies at infinity. -/
theorem striplemma_unitSphereVertex_mem_frontier {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (hA : A ≠ 0)
    {κ : ℝ} (hκ : 0 < κ) {i : Fin 2} {s : Bool}
    (hs : unitSphereVertex i s ∈ stripFrontier A κ) :
    ∃ t : Bool, IsInfiniteVertex a A κ i.castSucc t :=
  (exists_isInfiniteVertex_iff hA hκ i.castSucc).mpr
    (by rw [abs_coneLinearVal_unitSphereVertex a A i s]
        exact ((mem_stripFrontier_iff hA hκ).mp hs).2)

/-- Lemma `\label{striplemma}` (part 2b): if `a ∈ ∂Q_{A, κ}`, then one of `v^{2±}` lies at
infinity. -/
theorem striplemma_center_mem_frontier {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (hA : A ≠ 0) {κ : ℝ}
    (hκ : 0 < κ) (haF : a ∈ stripFrontier A κ) :
    ∃ t : Bool, IsInfiniteVertex a A κ 2 t :=
  (exists_isInfiniteVertex_iff hA hκ 2).mpr
    (by rw [coneLinearVal_refDirection]; exact ((mem_stripFrontier_iff hA hκ).mp haF).2)

/-- Lemma `\label{striplemma}` (part 3a): if `e^{i±} ∈ S \ \overline{Q}_{A, κ}` (`i ∈ {0, 1}`),
then `v^{i±}` are finite and lie on opposite sides of `P^S`. -/
theorem striplemma_unitSphereVertex_mem_compl {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (hA : A ≠ 0)
    {κ : ℝ} (hκ : 0 < κ) (hdeg : IsNondegenerateCone A a) {i : Fin 2} {s : Bool}
    (hs : unitSphereVertex i s ∈ slicingPlane \ stripClosure A κ) :
    IsFiniteVertex a A κ i.castSucc true ∧ IsFiniteVertex a A κ i.castSucc false ∧
      OppositeSidesOfSlicePlane A (nonhorizontalVertex a A κ i.castSucc true)
        (nonhorizontalVertex a A κ i.castSucc false) :=
  striplemma_oppSides hA hκ hdeg
    (by rw [abs_coneLinearVal_unitSphereVertex a A i s]
        exact ((mem_slicingPlane_diff_stripClosure_iff hA hκ).mp hs).2)

/-- Lemma `\label{striplemma}` (part 3b): if `a ∈ S \ \overline{Q}_{A, κ}`, then `v^{2±}` are
finite and lie on opposite sides of `P^S`. -/
theorem striplemma_center_mem_compl {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (hA : A ≠ 0) {κ : ℝ}
    (hκ : 0 < κ) (hdeg : IsNondegenerateCone A a)
    (haC : a ∈ slicingPlane \ stripClosure A κ) :
    IsFiniteVertex a A κ 2 true ∧ IsFiniteVertex a A κ 2 false ∧
      OppositeSidesOfSlicePlane A (nonhorizontalVertex a A κ 2 true)
        (nonhorizontalVertex a A κ 2 false) :=
  striplemma_oppSides hA hκ hdeg
    (by rw [coneLinearVal_refDirection]
        exact ((mem_slicingPlane_diff_stripClosure_iff hA hκ).mp haC).2)

private lemma abs_le_max_of_one_add_le {x y z t : ℝ} (hle : 1 + |t| ≤ |z|) :
    |x| ≤ max (|y|) (|x * z + y * t|) := by
  have h1 : |x| * (1 + |t|) ≤ |x * z| := by rw [abs_mul]; nlinarith [abs_nonneg x]
  have h2 : |x * z| ≤ |x * z + y * t| + |y| * |t| := by
    simpa [abs_neg, abs_mul] using abs_add_le (x * z + y * t) (-(y * t))
  have h3 : |x * z + y * t| + |y| * |t| ≤ max (|y|) (|x * z + y * t|) * (1 + |t|) := by
    nlinarith [le_max_left (|y|) (|x * z + y * t|), le_max_right (|y|) (|x * z + y * t|),
      abs_nonneg t]
  exact le_of_mul_le_mul_right (h1.trans (h2.trans h3)) (by linarith [abs_nonneg t])

private lemma abs_coneLinearVal_refDirection_le_otherCoords {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (ha2 : a 2 = 1) {k : Fin 3} (hk : HasActiveDistCoord a k) :
    |coneLinearVal A (refDirection a k)| ≤
      max (|coneLinearVal A (refDirection a (otherCoords k).1)|)
        (|coneLinearVal A (refDirection a (otherCoords k).2)|) := by
  have hle_sum : ∑ m ∈ Finset.univ.erase k, |a m| ≤ |a k| :=
    (dominates_or_transitionallyDominates_of_hasActiveDistCoord hk).elim (·.le) (·.ge)
  fin_cases k <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hle_sum ⊢ <;>
    rw [coneLinearVal_refDirection, coneLinearVal_refDirection, coneLinearVal_refDirection]
  · have hf : Finset.univ.erase (0 : Fin 3) = {1, 2} := by ext m; fin_cases m <;> simp
    rw [hf, Finset.sum_pair (by decide), ha2, abs_one, add_comm] at hle_sum
    simpa using abs_le_max_of_one_add_le (x := A 0) (y := A 1) hle_sum
  · have hf : Finset.univ.erase (1 : Fin 3) = {0, 2} := by ext m; fin_cases m <;> simp
    rw [hf, Finset.sum_pair (by decide), ha2, abs_one, add_comm] at hle_sum
    simpa [add_comm (A 1 * a 1)] using abs_le_max_of_one_add_le (x := A 1) (y := A 0) hle_sum
  · have hf : Finset.univ.erase (2 : Fin 3) = {0, 1} := by ext m; fin_cases m <;> simp
    rw [hf, Finset.sum_pair (by decide), ha2, abs_one] at hle_sum
    simp only [otherCoords_two]
    calc |A 0 * a 0 + A 1 * a 1| ≤ |A 0| * |a 0| + |A 1| * |a 1| := by
          simpa [abs_mul] using abs_add_le (A 0 * a 0) (A 1 * a 1)
      _ ≤ max (|A 0|) (|A 1|) * (|a 0| + |a 1|) := by
          nlinarith [le_max_left (|A 0|) (|A 1|), le_max_right (|A 0|) (|A 1|),
            abs_nonneg (a 0), abs_nonneg (a 1)]
      _ ≤ max (|A 0|) (|A 1|) := by
          nlinarith [le_trans (abs_nonneg (A 0)) (le_max_left (|A 0|) (|A 1|))]

private lemma exists_active_ge_of_refDirection {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (ha2 : a 2 = 1) {m : Fin 3} :
    ∃ i : Fin 3, IsActiveRefLine a i ∧
      |coneLinearVal A (refDirection a m)| ≤ |coneLinearVal A (refDirection a i)| := by
  by_cases hm_act : IsActiveRefLine a m
  · exact ⟨m, hm_act, le_rfl⟩
  · have hex_k : ∃ k : Fin 3, HasActiveDistCoord a k := by
      by_contra hnot; push Not at hnot
      exact hm_act (isActiveRefLine_of_intermediate (by simp [ha2])
        ((not_hasActiveDistCoord_iff (fun hz ↦ by simp [hz] at ha2)).mp hnot) m)
    obtain ⟨k, hk⟩ := hex_k
    have hmk : m = k := by
      by_contra hne; exact hm_act ((isActiveRefLine_of_hasActiveDistCoord ha2 hk m).mpr hne)
    subst hmk
    rcases le_max_iff.mp (abs_coneLinearVal_refDirection_le_otherCoords ha2 hk) with h1 | h2
    · exact ⟨_, (isActiveRefLine_of_hasActiveDistCoord ha2 hk _).mpr
        (otherCoords_ne m).1.symm, h1⟩
    · exact ⟨_, (isActiveRefLine_of_hasActiveDistCoord ha2 hk _).mpr
        (otherCoords_ne m).2.1.symm, h2⟩

/-- Theorem `\label{coniccharacterizationthm}` (Ellipse case): if `σ₁(0,0,1) ∩ S ⊆ Q_{A, κ}`
and `a ∈ Q_{A, κ}`, then `C(ℓ_a, P_A, κ) ∩ S` is an ellipse. -/
theorem isEllipseSection_of_subset_characterizingStrip {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hA : A ≠ 0) {κ : ℝ} (hκ : 0 < κ) (hdeg : IsNondegenerateCone A a)
    (hunit : unitSphereSlice ⊆ characterizingStrip A κ) (haQ : a ∈ characterizingStrip A κ) :
    IsEllipseSection (taxicabCone a A κ ∩ slicingPlane) := by
  rw [isEllipseSection_iff_all_finite_sameSide haQ.1 hA hκ hdeg]
  have hv := (unitSphereSlice_subset_characterizingStrip_iff A κ).mp hunit
  intro i _; fin_cases i
  · exact striplemma_unitSphereVertex_mem_strip hA hκ hdeg (hv 0 true)
  · exact striplemma_unitSphereVertex_mem_strip hA hκ hdeg (hv 1 true)
  · exact striplemma_center_mem_strip hA hκ hdeg haQ

/-- Theorem `\label{coniccharacterizationthm}` (Parabola case): if
`σ₁(0,0,1) ∩ S ⊆ \overline{Q}_{A, κ}` and `a ∈ \overline{Q}_{A, κ}`, and at least one meets
`∂Q_{A, κ}`, then `C(ℓ_a, P_A, κ) ∩ S` is a parabola. -/
theorem isParabolaSection_of_subset_stripClosure {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hA : A ≠ 0) {κ : ℝ} (hκ : 0 < κ) (hdeg : IsNondegenerateCone A a)
    (hunit : unitSphereSlice ⊆ stripClosure A κ) (haC : a ∈ stripClosure A κ)
    (hbd : (unitSphereSlice ∩ stripFrontier A κ).Nonempty ∨ a ∈ stripFrontier A κ) :
    IsParabolaSection (taxicabCone a A κ ∩ slicingPlane) := by
  have ha2 : a 2 = 1 := ((mem_stripClosure_iff hA hκ).mp haC).1
  rw [isParabolaSection_iff ha2 hA hκ hdeg]
  have hle_all : ∀ m : Fin 3, |coneLinearVal A (refDirection a m)| ≤ planeMaxNorm A / κ := by
    have hv := (unitSphereSlice_subset_stripClosure_iff hA hκ).mp hunit
    intro m; fin_cases m
    · change |coneLinearVal A (refDirection a (0 : Fin 2).castSucc)| ≤ _
      rw [abs_coneLinearVal_unitSphereVertex a A 0 true]
      exact ((mem_stripClosure_iff hA hκ).mp (hv 0 true)).2
    · change |coneLinearVal A (refDirection a (1 : Fin 2).castSucc)| ≤ _
      rw [abs_coneLinearVal_unitSphereVertex a A 1 true]
      exact ((mem_stripClosure_iff hA hκ).mp (hv 1 true)).2
    · rw [coneLinearVal_refDirection]; exact ((mem_stripClosure_iff hA hκ).mp haC).2
  have hex_eq : ∃ m : Fin 3, |coneLinearVal A (refDirection a m)| = planeMaxNorm A / κ := by
    rcases hbd with ⟨x, hxU, hxF⟩ | haF
    · have hxq := ((mem_stripFrontier_iff hA hκ).mp hxF).2
      have h0 : |A 0| ≤ planeMaxNorm A / κ := by
        have h := hle_all 0; rwa [coneLinearVal_refDirection] at h
      have h1 : |A 1| ≤ planeMaxNorm A / κ := by
        have h := hle_all 1; rwa [coneLinearVal_refDirection] at h
      have hmax_eq : max (|A 0|) (|A 1|) = planeMaxNorm A / κ :=
        le_antisymm (max_le h0 h1) (hxq ▸ abs_lin_le_max_of_mem_unitSphereSlice A hxU)
      rcases max_choice (|A 0|) (|A 1|) with hm0 | hm1
      · exact ⟨0, by rw [coneLinearVal_refDirection]; linarith⟩
      · exact ⟨1, by rw [coneLinearVal_refDirection]; linarith⟩
    · exact ⟨2, by
        rw [coneLinearVal_refDirection]
        exact ((mem_stripFrontier_iff hA hκ).mp haF).2⟩
  refine ⟨fun i _ ⟨hT, hF, hopp⟩ ↦ by
      linarith [(oppositeSidesOfSlicePlane_vertices_iff hA hκ hdeg hT hF).mp hopp,
        hle_all i], ?_⟩
  obtain ⟨m, hm⟩ := hex_eq
  obtain ⟨i, hi, hle⟩ := exists_active_ge_of_refDirection ha2 (A := A) (m := m)
  exact ⟨i, hi, (exists_isInfiniteVertex_iff hA hκ i).mpr (le_antisymm (hle_all i) (hm ▸ hle))⟩

/-- Theorem `\label{coniccharacterizationthm}` (Hyperbola case): if any vertex `e^{i±}`
(`i ∈ {0, 1}`) or `a` lies in `S \ \overline{Q}_{A, κ}`, then `C(ℓ_a, P_A, κ) ∩ S` is a
hyperbola. -/
theorem isHyperbolaSection_of_mem_compl_stripClosure {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (ha2 : a 2 = 1) (hA : A ≠ 0) {κ : ℝ} (hκ : 0 < κ) (hdeg : IsNondegenerateCone A a)
    (hcompl :
      (∃ (i : Fin 2) (s : Bool), unitSphereVertex i s ∈ slicingPlane \ stripClosure A κ) ∨
      a ∈ slicingPlane \ stripClosure A κ) :
    IsHyperbolaSection (taxicabCone a A κ ∩ slicingPlane) := by
  rw [isHyperbolaSection_iff_exists_oppositeSides ha2 hA hκ hdeg]
  have hex_gt : ∃ m : Fin 3, planeMaxNorm A / κ < |coneLinearVal A (refDirection a m)| := by
    rcases hcompl with ⟨i, s, hi⟩ | haC
    · refine ⟨i.castSucc, ?_⟩
      rw [abs_coneLinearVal_unitSphereVertex a A i s]
      exact ((mem_slicingPlane_diff_stripClosure_iff hA hκ).mp hi).2
    · refine ⟨2, ?_⟩
      rw [coneLinearVal_refDirection]
      exact ((mem_slicingPlane_diff_stripClosure_iff hA hκ).mp haC).2
  obtain ⟨m, hm⟩ := hex_gt
  obtain ⟨i, hi, hle⟩ := exists_active_ge_of_refDirection ha2 (A := A) (m := m)
  have hgt := hm.trans_le hle
  obtain ⟨hT, hF⟩ := (isFiniteVertex_both_iff hA hκ i).mpr hgt.ne'
  exact ⟨i, hi, hT, hF, (oppositeSidesOfSlicePlane_vertices_iff hA hκ hdeg hT hF).mpr hgt⟩

/-- Non-vacuity witness instantiating the four panels of Figure 13 for
Theorem `\label{coniccharacterizationthm}` and Lemma `\label{striplemma}` with
`A = (2 / 3, 1 / 5, 1)`. -/
theorem coniccharacterizationthm_fig13_witness :
    let A := mkVec3 (2 / 3 : ℝ) (1 / 5) 1
    let a₁ := mkVec3 (9 / 10 : ℝ) (9 / 10) 1
    let κ₁ : ℝ := 1
    let a₂ := mkVec3 (31 / 40 : ℝ) (3 / 4) 1
    let κ₂ : ℝ := 3 / 2
    let a₃ := mkVec3 (3 / 2 : ℝ) (3 / 4) 1
    let κ₃ : ℝ := 3 / 2
    let a₄ := mkVec3 (1 : ℝ) 1 1
    let κ₄ : ℝ := 9 / 4
    (A ≠ 0 ∧ 0 < κ₁ ∧ IsNondegenerateCone A a₁ ∧
      unitSphereSlice ⊆ characterizingStrip A κ₁ ∧ a₁ ∈ characterizingStrip A κ₁ ∧
      IsEllipseSection (taxicabCone a₁ A κ₁ ∩ slicingPlane) ∧
      (IsFiniteVertex a₁ A κ₁ 0 true ∧ IsFiniteVertex a₁ A κ₁ 0 false ∧
        SameSideOfSlicePlane A (nonhorizontalVertex a₁ A κ₁ 0 true)
          (nonhorizontalVertex a₁ A κ₁ 0 false)) ∧
      (IsFiniteVertex a₁ A κ₁ 2 true ∧ IsFiniteVertex a₁ A κ₁ 2 false ∧
        SameSideOfSlicePlane A (nonhorizontalVertex a₁ A κ₁ 2 true)
          (nonhorizontalVertex a₁ A κ₁ 2 false))) ∧
    (A ≠ 0 ∧ 0 < κ₂ ∧ IsNondegenerateCone A a₂ ∧
      unitSphereSlice ⊆ stripClosure A κ₂ ∧ a₂ ∈ stripClosure A κ₂ ∧
      (unitSphereSlice ∩ stripFrontier A κ₂).Nonempty ∧ a₂ ∈ stripFrontier A κ₂ ∧
      IsParabolaSection (taxicabCone a₂ A κ₂ ∩ slicingPlane) ∧
      (∃ t : Bool, IsInfiniteVertex a₂ A κ₂ 0 t) ∧
      (∃ t : Bool, IsInfiniteVertex a₂ A κ₂ 2 t)) ∧
    (a₃ 2 = 1 ∧ A ≠ 0 ∧ 0 < κ₃ ∧ IsNondegenerateCone A a₃ ∧
      a₃ ∈ slicingPlane \ stripClosure A κ₃ ∧
      IsHyperbolaSection (taxicabCone a₃ A κ₃ ∩ slicingPlane)) ∧
    (a₄ 2 = 1 ∧ A ≠ 0 ∧ 0 < κ₄ ∧ IsNondegenerateCone A a₄ ∧
      unitSphereVertex 0 true ∈ slicingPlane \ stripClosure A κ₄ ∧
      a₄ ∈ slicingPlane \ stripClosure A κ₄ ∧
      IsHyperbolaSection (taxicabCone a₄ A κ₄ ∩ slicingPlane) ∧
      (IsFiniteVertex a₄ A κ₄ 0 true ∧ IsFiniteVertex a₄ A κ₄ 0 false ∧
        OppositeSidesOfSlicePlane A (nonhorizontalVertex a₄ A κ₄ 0 true)
          (nonhorizontalVertex a₄ A κ₄ 0 false)) ∧
      (IsFiniteVertex a₄ A κ₄ 2 true ∧ IsFiniteVertex a₄ A κ₄ 2 false ∧
        OppositeSidesOfSlicePlane A (nonhorizontalVertex a₄ A κ₄ 2 true)
          (nonhorizontalVertex a₄ A κ₄ 2 false))) := by
  intro A a₁ κ₁ a₂ κ₂ a₃ κ₃ a₄ κ₄
  have hA : A ≠ 0 := fun h ↦ by have h2 := congrArg (· 2) h; simp [A] at h2
  have hM : planeMaxNorm A = 1 := by rw [planeMaxNorm_def]; simp [A]; norm_num
  have hκ₁ : 0 < κ₁ := by dsimp [κ₁]; norm_num
  have hdeg₁ : IsNondegenerateCone A a₁ := by
    rw [isNondegenerateCone_def]; simp [A, a₁]; norm_num
  have hunit₁ : unitSphereSlice ⊆ characterizingStrip A κ₁ := by
    rw [unitSphereSlice_subset_characterizingStrip_iff]
    intro i s; rw [mem_characterizingStrip_iff, hM]
    fin_cases i <;> cases s <;> simp [A, κ₁] <;> norm_num
  have ha₁Q : a₁ ∈ characterizingStrip A κ₁ := by
    rw [mem_characterizingStrip_iff, hM]; simp [A, a₁, κ₁]; norm_num
  have hκ₂ : 0 < κ₂ := by dsimp [κ₂]; norm_num
  have hdeg₂ : IsNondegenerateCone A a₂ := by
    rw [isNondegenerateCone_def]; simp [A, a₂]; norm_num
  have hunit₂ : unitSphereSlice ⊆ stripClosure A κ₂ := by
    rw [unitSphereSlice_subset_stripClosure_iff hA hκ₂]
    intro i s; rw [mem_stripClosure_iff hA hκ₂, hM]
    fin_cases i <;> cases s <;> simp [A, κ₂, mem_slicingPlane_iff] <;> norm_num
  have ha₂C : a₂ ∈ stripClosure A κ₂ := by
    rw [mem_stripClosure_iff hA hκ₂, hM]; simp [A, a₂, κ₂, mem_slicingPlane_iff]; norm_num
  have h0F₂ : unitSphereVertex 0 true ∈ stripFrontier A κ₂ := by
    rw [mem_stripFrontier_iff hA hκ₂, hM]; simp [A, κ₂, mem_slicingPlane_iff]; norm_num
  have ha₂F : a₂ ∈ stripFrontier A κ₂ := by
    rw [mem_stripFrontier_iff hA hκ₂, hM]; simp [A, a₂, κ₂, mem_slicingPlane_iff]; norm_num
  have ha₃2 : a₃ 2 = 1 := rfl
  have hκ₃ : 0 < κ₃ := by dsimp [κ₃]; norm_num
  have hdeg₃ : IsNondegenerateCone A a₃ := by
    rw [isNondegenerateCone_def]; simp [A, a₃]; norm_num
  have ha₃C : a₃ ∈ slicingPlane \ stripClosure A κ₃ := by
    rw [mem_slicingPlane_diff_stripClosure_iff hA hκ₃, hM]
    simp [A, a₃, κ₃, mem_slicingPlane_iff]; norm_num
  have ha₄2 : a₄ 2 = 1 := rfl
  have hκ₄ : 0 < κ₄ := by dsimp [κ₄]; norm_num
  have hdeg₄ : IsNondegenerateCone A a₄ := by
    rw [isNondegenerateCone_def]; simp [A, a₄]; norm_num
  have h0C₄ : unitSphereVertex 0 true ∈ slicingPlane \ stripClosure A κ₄ := by
    rw [mem_slicingPlane_diff_stripClosure_iff hA hκ₄, hM]
    simp [A, κ₄, mem_slicingPlane_iff]; norm_num
  have ha₄C : a₄ ∈ slicingPlane \ stripClosure A κ₄ := by
    rw [mem_slicingPlane_diff_stripClosure_iff hA hκ₄, hM]
    simp [A, a₄, κ₄, mem_slicingPlane_iff]; norm_num
  refine ⟨⟨hA, hκ₁, hdeg₁, hunit₁, ha₁Q,
      isEllipseSection_of_subset_characterizingStrip hA hκ₁ hdeg₁ hunit₁ ha₁Q,
      striplemma_unitSphereVertex_mem_strip hA hκ₁ hdeg₁
        (hunit₁ (unitSphereVertex_mem_unitSphereSlice 0 true)),
      striplemma_center_mem_strip hA hκ₁ hdeg₁ ha₁Q⟩,
    ⟨hA, hκ₂, hdeg₂, hunit₂, ha₂C,
      ⟨unitSphereVertex 0 true, unitSphereVertex_mem_unitSphereSlice 0 true, h0F₂⟩, ha₂F,
      isParabolaSection_of_subset_stripClosure hA hκ₂ hdeg₂ hunit₂ ha₂C (Or.inr ha₂F),
      striplemma_unitSphereVertex_mem_frontier hA hκ₂ h0F₂,
      striplemma_center_mem_frontier hA hκ₂ ha₂F⟩,
    ⟨ha₃2, hA, hκ₃, hdeg₃, ha₃C,
      isHyperbolaSection_of_mem_compl_stripClosure ha₃2 hA hκ₃ hdeg₃ (Or.inr ha₃C)⟩,
    ⟨ha₄2, hA, hκ₄, hdeg₄, h0C₄, ha₄C,
      isHyperbolaSection_of_mem_compl_stripClosure ha₄2 hA hκ₄ hdeg₄ (Or.inr ha₄C),
      striplemma_unitSphereVertex_mem_compl hA hκ₄ hdeg₄ h0C₄,
      striplemma_center_mem_compl hA hκ₄ hdeg₄ ha₄C⟩⟩

end CharacterizingStripAndClassification

end Papers.arxiv_2207_07865
