module

/- Source paper attribution (adapted work):
   Adapted from: Ekaterina Pervova, "Finite-dimensional diffeological vector spaces being and not
   being coproducts", arXiv:2212.02297v1 (2022-12-05), https://arxiv.org/abs/2212.02297v1.
   Copyright (c) 2022 Ekaterina Pervova, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the preprint; no endorsement by
   the original author is implied.
-/

public import PaperLib.Analysis.Calculus.DenseDiffeomorphism
public import Papers.arxiv_2212_02297.Defs

import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# Section 2: A Maximal Isotropic Diffeological Vector Space That Is a Coproduct

Formalization of Section 2 from Ekaterina Pervova, *Finite-dimensional diffeological vector spaces
being and not being coproducts*, `arXiv:2212.02297` (`2022-12-05`), showing that
`V := (ℝ × ℝ, sec2Diffeology)` coincides with its maximal isotropic subspace yet splits as a
smooth direct sum of its coordinate axes `Span(e₁)` and `Span(e₂)`, with every nonzero subspace
carrying a non-standard subspace diffeology.

## Main declarations

* `Papers.«arxiv-2212.02297».sec2H1`, `Papers.«arxiv-2212.02297».exists_sec2H2_witness`,
  `Papers.«arxiv-2212.02297».sec2H2`, `Papers.«arxiv-2212.02297».sec2_abs_identity`,
  `Papers.«arxiv-2212.02297».exists_sec2_abs_deltaRat_identity`.
* `Papers.«arxiv-2212.02297».sec2Diffeology_example`.
* `Papers.«arxiv-2212.02297».dSmoothLinearMap_sec2Diffeology_eq_zero`,
  `Papers.«arxiv-2212.02297».maximalIsotropicSubspace_sec2Diffeology`.
* `Papers.«arxiv-2212.02297».isPlot_sec2Diffeology_abs_e1`,
  `Papers.«arxiv-2212.02297».isPlot_sec2Diffeology_abs_e2`,
  `Papers.«arxiv-2212.02297».isSmoothDirectSum_sec2Diffeology_axes`,
  `Papers.«arxiv-2212.02297».isSmoothDirectSum_sec2Diffeology_span_axes`.
* `Papers.«arxiv-2212.02297».subtype_sec2Diffeology_ker_snd_eq`,
  `Papers.«arxiv-2212.02297».subtype_sec2Diffeology_ker_fst_eq`,
  `Papers.«arxiv-2212.02297».subtype_sec2Diffeology_span_e1_eq`,
  `Papers.«arxiv-2212.02297».subtype_sec2Diffeology_span_e2_eq`,
  `Papers.«arxiv-2212.02297».sec2SpanE1Equiv`, `Papers.«arxiv-2212.02297».sec2SpanE2Equiv`,
  `Papers.«arxiv-2212.02297».absDiffeologyReal_le_deltaRatDiffeologyReal`,
  `Papers.«arxiv-2212.02297».dvsGen1Pair_abs_deltaRat_eq_deltaRatDiffeologyReal`.
* `Papers.«arxiv-2212.02297».sec2_piecewise_smooth_formula_at`,
  `Papers.«arxiv-2212.02297».sec2_piecewise_smooth_formula`,
  `Papers.«arxiv-2212.02297».isPlot_deltaRatDiffeologyReal_piecewise`.
* `Papers.«arxiv-2212.02297».sec2_not_isFine_submodule`,
  `Papers.«arxiv-2212.02297».sec2_subtype_ne_standard`.

## Source correspondence

* `main.tex` (`arXiv:2212.02297`, `2022-12-05`),
  Section 2 (lines 90–145):
  * Example (lines 94–100): `Papers.«arxiv-2212.02297».sec2Diffeology_example` (building on
    `Papers.«arxiv-2212.02297».sec2Diffeology` from `Papers.«arxiv-2212.02297».Defs`).
  * Lemma (lines 104–110): `Papers.«arxiv-2212.02297».dSmoothLinearMap_sec2Diffeology_eq_zero`,
    `Papers.«arxiv-2212.02297».maximalIsotropicSubspace_sec2Diffeology`.
  * Theorem (lines 114–130): `Papers.«arxiv-2212.02297».sec2H1`,
    `Papers.«arxiv-2212.02297».sec2H2`, `Papers.«arxiv-2212.02297».sec2_abs_identity`,
    `Papers.«arxiv-2212.02297».exists_sec2_abs_deltaRat_identity`,
    `Papers.«arxiv-2212.02297».isPlot_sec2Diffeology_abs_e1`,
    `Papers.«arxiv-2212.02297».isPlot_sec2Diffeology_abs_e2`,
    `Papers.«arxiv-2212.02297».isSmoothDirectSum_sec2Diffeology_axes`,
    `Papers.«arxiv-2212.02297».isSmoothDirectSum_sec2Diffeology_span_axes`,
    `Papers.«arxiv-2212.02297».subtype_sec2Diffeology_ker_snd_eq`,
    `Papers.«arxiv-2212.02297».subtype_sec2Diffeology_ker_fst_eq`,
    `Papers.«arxiv-2212.02297».sec2SpanE1Equiv`, `Papers.«arxiv-2212.02297».sec2SpanE2Equiv`.
  * Remark (lines 132–134): `Papers.«arxiv-2212.02297».sec2_piecewise_smooth_formula_at`,
    `Papers.«arxiv-2212.02297».sec2_piecewise_smooth_formula`,
    `Papers.«arxiv-2212.02297».isPlot_deltaRatDiffeologyReal_piecewise`.
  * Corollary (lines 138–144): `Papers.«arxiv-2212.02297».sec2_not_isFine_submodule`,
    `Papers.«arxiv-2212.02297».sec2_subtype_ne_standard`.

## Formalization notes

Minor formalization notes: the source writes `(0,\Delta_{\mathbb{Q}}(x)` missing a closing
parenthesis in lines 97 and 115, omits the upper endpoint `1` in `(\frac{1}{\sqrt2},)` on line 123,
writes `\delta_{\mathbb{Q}}` on line 133, and constructs `H₂` from a map analytic at `0`; here we
obtain a globally `C^∞` map `f : ℝ → ℝ` equal to the identity outside `(0, 1)` directly from
`Real.exists_contDiff_strictMono_image_eq_Ioo`, and formalize the non-standardness corollary for
every nonzero submodule `W ≠ ⊥`, including `W = ⊤`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2212_02297

open Diffeology Filter Function Real Set TauCeti.Diffeology
open scoped ContDiff Topology

/-! ### 1. Auxiliary smooth maps `H₁`, `H₂` and the `|x|` identity via `Δ_ℚ` -/

/-- The flat smooth transition function `H₁(x) = exp (-1 / x^2)` for `x > 0` and `0` for `x ≤ 0`. -/
def sec2H1 (x : ℝ) : ℝ := expNegInvSq x

/-- Definitional equality for `sec2H1`. -/
theorem sec2H1_def (x : ℝ) : sec2H1 x = expNegInvSq x := rfl

/-- `sec2H1` is infinitely smooth (`C^∞`) on `ℝ`. -/
@[fun_prop] theorem contDiff_sec2H1 : ContDiff ℝ ∞ sec2H1 := contDiff_expNegInvSq

/-- `sec2H1` vanishes identically on `(-∞, 0]`. -/
@[simp] theorem sec2H1_of_nonpos {x : ℝ} (hx : x ≤ 0) : sec2H1 x = 0 :=
  expNegInvSq_of_nonpos hx

/-- For `0 < x`, `sec2H1 x` lies strictly inside `(0, 1)`. -/
theorem sec2H1_mem_Ioo {x : ℝ} (hx : 0 < x) : sec2H1 x ∈ Set.Ioo (0 : ℝ) 1 :=
  expNegInvSq_mem_Ioo hx

/-- Existence of the smooth auxiliary map `H₂` matching the rationality of `sec2H1` on `(0, ∞)`
and equal to the irrational constant `1 / √2` on `(-∞, 0]`. -/
theorem exists_sec2H2_witness :
    ∃ H₂ : ℝ → ℝ,
      ContDiff ℝ ∞ H₂ ∧
      (∀ x : ℝ, x ≤ 0 → H₂ x = 1 / √2) ∧
      (∀ x : ℝ, 0 < x →
        (H₂ x ∈ Set.range ((↑) : ℚ → ℝ) ↔ sec2H1 x ∈ Set.range ((↑) : ℚ → ℝ))) := by
  let w : ℝ → ℝ := fun x ↦ ((√2 - 1) / √2) * x + 1 / √2
  have hsqrt_pos : 0 < √2 := Real.sqrt_pos.mpr zero_lt_two
  have hone_lt : (1 : ℝ) < √2 := (Real.lt_sqrt zero_le_one).mpr (by norm_num)
  have hslope_pos : 0 < (√2 - 1) / √2 := div_pos (sub_pos.mpr hone_lt) hsqrt_pos
  have hw_cd : ContDiff ℝ ∞ w := (contDiff_const.mul contDiff_id).add contDiff_const
  have hw_sm : StrictMono w := fun a b hab ↦ by
    dsimp only [w]
    gcongr
  have hw_zero : w 0 = 1 / √2 := by simp [w]
  let A : Set ℝ := Set.range ((↑) : ℚ → ℝ) ∩ Set.Ioo (0 : ℝ) 1
  let B : Set ℝ := Set.Ioo (0 : ℝ) 1 ∩ w ⁻¹' Set.range ((↑) : ℚ → ℝ)
  have hA_count : A.Countable := (Set.countable_range _).mono Set.inter_subset_left
  have hB_count : B.Countable :=
    ((Set.countable_range _).preimage hw_sm.injective).mono Set.inter_subset_right
  have hA_dense : ∀ u v : ℝ, (0 : ℝ) ≤ u → u < v → v ≤ 1 → (A ∩ Set.Ioo u v).Nonempty := by
    intro u v hu huv hv
    obtain ⟨q, hqu, hqv⟩ := exists_rat_btwn huv
    exact ⟨q, ⟨⟨q, rfl⟩, hu.trans_lt hqu, hqv.trans_le hv⟩, hqu, hqv⟩
  have hB_dense : ∀ u v : ℝ, (0 : ℝ) ≤ u → u < v → v ≤ 1 → (B ∩ Set.Ioo u v).Nonempty := by
    intro u v hu huv hv
    obtain ⟨q, hqu, hqv⟩ := exists_rat_btwn (hw_sm huv)
    let x : ℝ := ((q : ℝ) - 1 / √2) / ((√2 - 1) / √2)
    have hwx : w x = (q : ℝ) := by
      dsimp only [w, x]
      rw [mul_div_cancel₀ _ hslope_pos.ne']
      ring
    have hux : u < x := hw_sm.lt_iff_lt.mp (hwx ▸ hqu)
    have hxv : x < v := hw_sm.lt_iff_lt.mp (hwx ▸ hqv)
    exact ⟨x, ⟨⟨hu.trans_lt hux, hxv.trans_le hv⟩, ⟨q, hwx.symm⟩⟩, hux, hxv⟩
  obtain ⟨f, hf_cd, _, hf_sm, _, hf_out, _, hf_iff⟩ :=
    exists_contDiff_strictMono_image_eq_Ioo zero_lt_one
      Set.inter_subset_right Set.inter_subset_left hA_count hB_count hA_dense hB_dense
  have hf_zero : f 0 = 0 := hf_out 0 (fun h ↦ lt_irrefl 0 h.1)
  have hf_one : f 1 = 1 := hf_out 1 (fun h ↦ lt_irrefl 1 h.2)
  refine ⟨fun x ↦ w (f (sec2H1 x)), (hw_cd.comp hf_cd).comp contDiff_sec2H1, ?_, ?_⟩
  · intro x hx
    dsimp only
    rw [sec2H1_of_nonpos hx, hf_zero, hw_zero]
  · intro x hx
    have hH₁ : sec2H1 x ∈ Set.Ioo (0 : ℝ) 1 := sec2H1_mem_Ioo hx
    have hfH₁ : f (sec2H1 x) ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨hf_zero ▸ hf_sm hH₁.1, hf_one ▸ hf_sm hH₁.2⟩
    have hiff := hf_iff (sec2H1 x) hH₁
    simp only [Set.mem_inter_iff, Set.mem_preimage, hH₁, hfH₁, and_true, true_and] at hiff
    exact hiff

/-- Smooth function `H₂ = w ∘ f ∘ H₁`, where `w(x) = ((√2 - 1)/√2) x + 1/√2` and `f` is a
smooth diffeomorphism of `(0, 1)` matching `ℚ ∩ (0, 1)` with `w⁻¹(ℚ) ∩ (0, 1)`. -/
def sec2H2 : ℝ → ℝ := Classical.choose exists_sec2H2_witness

/-- Definitional equality for `sec2H2`. -/
theorem sec2H2_def : sec2H2 = Classical.choose exists_sec2H2_witness := rfl

/-- `sec2H2` is globally infinitely smooth (`C^∞`) on `ℝ`. -/
@[fun_prop] theorem contDiff_sec2H2 : ContDiff ℝ ∞ sec2H2 :=
  (Classical.choose_spec exists_sec2H2_witness).1

/-- On `(-∞, 0]`, `sec2H2` is constant with irrational value `1 / √2`. -/
@[simp] theorem sec2H2_of_nonpos {x : ℝ} (hx : x ≤ 0) : sec2H2 x = 1 / √2 :=
  (Classical.choose_spec exists_sec2H2_witness).2.1 x hx

/-- On `(-∞, 0]`, `deltaRat (sec2H1 x) = 0`. -/
theorem deltaRat_sec2H1_of_nonpos {x : ℝ} (hx : x ≤ 0) : deltaRat (sec2H1 x) = 0 := by
  simp [sec2H1_of_nonpos hx]

/-- On `(-∞, 0]`, `deltaRat (sec2H2 x) = 1`. -/
theorem deltaRat_sec2H2_of_nonpos {x : ℝ} (hx : x ≤ 0) : deltaRat (sec2H2 x) = 1 := by
  rw [sec2H2_of_nonpos hx, one_div]
  exact deltaRat_of_irrational irrational_sqrt_two.inv

/-- For `0 < x`, `sec2H2 x` is rational if and only if `sec2H1 x` is rational. -/
theorem sec2H2_rat_iff_sec2H1_rat {x : ℝ} (hx : 0 < x) :
    sec2H2 x ∈ Set.range ((↑) : ℚ → ℝ) ↔ sec2H1 x ∈ Set.range ((↑) : ℚ → ℝ) :=
  (Classical.choose_spec exists_sec2H2_witness).2.2 x hx

/-- For `0 < x`, `deltaRat (sec2H2 x) = deltaRat (sec2H1 x)`. -/
theorem deltaRat_sec2H2_eq_deltaRat_sec2H1_of_pos {x : ℝ} (hx : 0 < x) :
    deltaRat (sec2H2 x) = deltaRat (sec2H1 x) := by
  by_cases hq : sec2H1 x ∈ Set.range ((↑) : ℚ → ℝ)
  · have hq₂ : sec2H2 x ∈ Set.range ((↑) : ℚ → ℝ) := (sec2H2_rat_iff_sec2H1_rat hx).mpr hq
    rw [deltaRat_eq_zero_iff.mpr hq, deltaRat_eq_zero_iff.mpr hq₂]
  · have hi₁ : Irrational (sec2H1 x) := hq
    have hi₂ : Irrational (sec2H2 x) := fun hmem ↦ hq ((sec2H2_rat_iff_sec2H1_rat hx).mp hmem)
    rw [deltaRat_of_irrational hi₁, deltaRat_of_irrational hi₂]

/-- Exact representation of `|x|` for all `x : ℝ` in terms of `deltaRat ∘ sec2H1` and
`deltaRat ∘ sec2H2`. -/
theorem sec2_abs_identity (x : ℝ) :
    |x| = 2 * x * deltaRat (sec2H1 x) - 2 * x * deltaRat (sec2H2 x) + x := by
  rcases le_or_gt x 0 with hx | hx
  · rw [abs_of_nonpos hx, deltaRat_sec2H1_of_nonpos hx, deltaRat_sec2H2_of_nonpos hx]
    ring
  · rw [abs_of_pos hx, deltaRat_sec2H2_eq_deltaRat_sec2H1_of_pos hx]
    ring

/-- Existential form of the smooth-precomposition identity expressing `|x|` via `deltaRat`. -/
theorem exists_sec2_abs_deltaRat_identity :
    ∃ H₁ H₂ : ℝ → ℝ,
      ContDiff ℝ ∞ H₁ ∧ ContDiff ℝ ∞ H₂ ∧
      ∀ x : ℝ, |x| = 2 * x * deltaRat (H₁ x) - 2 * x * deltaRat (H₂ x) + x :=
  ⟨sec2H1, sec2H2, contDiff_sec2H1, contDiff_sec2H2, sec2_abs_identity⟩

/-! ### 2. Section 2 example, maximal isotropic subspace, smooth direct sum, and corollaries -/


private def e₀Curve : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ t • EuclideanSpace.single (𝕜 :=
  ℝ) (0 : Fin 1) 1
private lemma contDiff_e₀Curve : ContDiff ℝ ∞ e₀Curve := contDiff_id.smul contDiff_const
private lemma e₀Curve_apply (t : ℝ) : e₀Curve t 0 = t := by simp [e₀Curve]

private lemma not_contDiff_const_mul_abs {c : ℝ} (hc : c ≠ 0) :
    ¬ ContDiff ℝ ∞ (fun t : ℝ ↦ c * |t|) := by
  intro hcd
  have habs_eq : (fun t : ℝ ↦ (c * |t|) * c⁻¹) = abs := funext fun t ↦ by
    rw [mul_comm c |t|, mul_assoc, mul_inv_cancel₀ hc, mul_one]
  have hcd_abs : ContDiff ℝ ∞ (abs : ℝ → ℝ) := habs_eq ▸ hcd.mul contDiff_const
  exact not_differentiableAt_abs_zero (hcd_abs.differentiable (by simp) 0)

/-- The space `(ℝ × ℝ, sec2Diffeology)` is a diffeological real vector space containing both
generating plots `x ↦ (|x 0|, |x 0|)` and `x ↦ (0, deltaRat (x 0))`. -/
theorem sec2Diffeology_example :
    @IsDiffeologicalModule ℝ (ℝ × ℝ) _ _ _ _ sec2Diffeology ∧
      @IsPlot (ℝ × ℝ) sec2Diffeology 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦ (|x 0|, |x 0|)) ∧
      @IsPlot (ℝ × ℝ) sec2Diffeology 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦ (0, deltaRat (x 0))) :=
  ⟨isDiffeologicalModule_sec2Diffeology,
    isPlot_sec2Diffeology_left_self,
    isPlot_sec2Diffeology_right_self⟩

/-- Every smooth linear functional `(ℝ × ℝ, sec2Diffeology) → ℝ` is identically zero. -/
theorem dSmoothLinearMap_sec2Diffeology_eq_zero
    (f : @DSmoothLinearMap (ℝ × ℝ) ℝ _ _ sec2Diffeology _ _ _) : f = 0 := by
  let : DiffeologicalSpace (ℝ × ℝ) := sec2Diffeology
  obtain ⟨hf_abs, hf_delta⟩ := (dSmooth_sec2Diffeology_real_iff f.toLinearMap).mp f.dSmooth
  have ha₂ : f (0, 1) = 0 := by
    by_contra hne
    have hdelta_eq : deltaRat = fun x : ℝ ↦ f (0, deltaRat x) * (f (0, 1))⁻¹ := by
      ext x
      have hsmul : ((0 : ℝ), deltaRat x) = deltaRat x • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      rw [hsmul, map_smul f, smul_eq_mul, mul_assoc, mul_inv_cancel₀ hne, mul_one]
    exact deltaRat_not_contDiff (hdelta_eq ▸ hf_delta.mul contDiff_const)
  have ha₁₂ : f (1, 0) + f (0, 1) = 0 := by
    by_contra hne
    have heq : (fun x : ℝ ↦ (f (1, 0) + f (0, 1)) * |x|) = fun x : ℝ ↦ f (|x|, |x|) := by
      ext x
      have hdecomp : (|x|, |x|) = |x| • ((1 : ℝ), (0 : ℝ)) + |x| • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      rw [hdecomp, map_add f, map_smul f, map_smul f, smul_eq_mul, smul_eq_mul]
      ring
    exact not_contDiff_const_mul_abs hne (heq ▸ hf_abs)
  have ha₁ : f (1, 0) = 0 := by linarith
  ext ⟨x, y⟩
  have hv : (x, y) = x • ((1 : ℝ), (0 : ℝ)) + y • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  change f (x, y) = 0
  rw [hv, map_add f, map_smul f, map_smul f, smul_eq_mul, smul_eq_mul, ha₁, ha₂,
    mul_zero, mul_zero, add_zero]

/-- The maximal isotropic subspace of `(ℝ × ℝ, sec2Diffeology)` coincides with the whole space
`⊤`. -/
theorem maximalIsotropicSubspace_sec2Diffeology :
    @maximalIsotropicSubspace (ℝ × ℝ) _ _ sec2Diffeology = ⊤ := by
  let : DiffeologicalSpace (ℝ × ℝ) := sec2Diffeology
  rw [Submodule.eq_top_iff']
  intro v
  rw [mem_maximalIsotropicSubspace_iff]
  intro f
  rw [dSmoothLinearMap_sec2Diffeology_eq_zero f, DSmoothLinearMap.zero_apply]

/-- The absolute-value parametrization along the second axis `x ↦ (0, |x 0|)` is a plot of
`sec2Diffeology`. -/
theorem isPlot_sec2Diffeology_abs_e2 :
    @IsPlot (ℝ × ℝ) sec2Diffeology 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦ ((0 : ℝ), |x 0|)) := by
  have hproj : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
  have hp₃_fine : @IsPlot (ℝ × ℝ) (fineDiffeology (ℝ × ℝ)) 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦
    ((0 : ℝ), x 0)) := by
    rw [← fineDiffeology_eq_standard_of_finiteDimensional (ℝ × ℝ)]
    let : DiffeologicalSpace (ℝ × ℝ) := NormedSpace.toDiffeology (ℝ × ℝ)
    exact (contDiff_const.prodMk hproj).isPlot
  let : DiffeologicalSpace (ℝ × ℝ) := sec2Diffeology
  have : IsDiffeologicalModule ℝ (ℝ × ℝ) := isDiffeologicalModule_sec2Diffeology
  have hp₁ : IsPlot (fun x : EuclideanSpace ℝ (Fin 1) ↦ ((0 : ℝ), deltaRat (sec2H1 (x 0)))) :=
    isPlot_sec2Diffeology_right_comp_contDiff (contDiff_sec2H1.comp hproj)
  have hp₂ : IsPlot (fun x : EuclideanSpace ℝ (Fin 1) ↦ ((0 : ℝ), deltaRat (sec2H2 (x 0)))) :=
    isPlot_sec2Diffeology_right_comp_contDiff (contDiff_sec2H2.comp hproj)
  have hp₃ : IsPlot (fun x : EuclideanSpace ℝ (Fin 1) ↦ ((0 : ℝ), x 0)) :=
    DiffeologicalSpace.le_iff'.mp fineDiffeology_le_sec2Diffeology 1 _ hp₃_fine
  have hs₁ : DSmooth (fun x : EuclideanSpace ℝ (Fin 1) ↦
    (2 * x 0) • ((0 : ℝ), deltaRat (sec2H1 (x 0)))) :=
    (contDiff_const.mul hproj).dSmooth.smul_comp hp₁.dSmooth
  have hs₂ : DSmooth (fun x : EuclideanSpace ℝ (Fin 1) ↦
    (2 * x 0) • ((0 : ℝ), deltaRat (sec2H2 (x 0)))) :=
    (contDiff_const.mul hproj).dSmooth.smul_comp hp₂.dSmooth
  have heq : (fun x : EuclideanSpace ℝ (Fin 1) ↦
      (2 * x 0) • ((0 : ℝ), deltaRat (sec2H1 (x 0))) -
        (2 * x 0) • ((0 : ℝ), deltaRat (sec2H2 (x 0))) + ((0 : ℝ), x 0)) =
      fun x : EuclideanSpace ℝ (Fin 1) ↦ ((0 : ℝ), |x 0|) := by
    ext x <;> simp [sec2_abs_identity (x 0)]
  exact heq ▸ ((hs₁.sub_comp hs₂).add_comp hp₃.dSmooth).isPlot

/-- The absolute-value parametrization along the first axis `x ↦ (|x 0|, 0)` is a plot of
`sec2Diffeology`. -/
theorem isPlot_sec2Diffeology_abs_e1 :
    @IsPlot (ℝ × ℝ) sec2Diffeology 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦ (|x 0|, (0 : ℝ))) := by
  let : DiffeologicalSpace (ℝ × ℝ) := sec2Diffeology
  have : IsDiffeologicalModule ℝ (ℝ × ℝ) := isDiffeologicalModule_sec2Diffeology
  have heq : (fun x : EuclideanSpace ℝ (Fin 1) ↦ (|x 0|, |x 0|) - ((0 : ℝ), |x 0|)) =
      fun x : EuclideanSpace ℝ (Fin 1) ↦ (|x 0|, (0 : ℝ)) := by
    ext x <;> simp
  exact heq ▸ (isPlot_sec2Diffeology_left_self.dSmooth.sub_comp
    isPlot_sec2Diffeology_abs_e2.dSmooth).isPlot

private lemma isCompl_axes_prod_real :
    IsCompl (LinearMap.ker (LinearMap.snd ℝ ℝ ℝ)) (LinearMap.ker (LinearMap.fst ℝ ℝ ℝ)) := by
  refine ⟨disjoint_iff.mpr (eq_bot_iff.mpr fun p ⟨hp₁, hp₂⟩ ↦ Prod.ext hp₂ hp₁),
    codisjoint_iff.mpr (eq_top_iff.mpr fun p _ ↦ ?_)⟩
  have hp : (p.1, (0 : ℝ)) + ((0 : ℝ), p.2) = p := by simp
  exact hp ▸ Submodule.add_mem_sup (by simp) (by simp)

private lemma span_e1_eq_ker_snd :
    Submodule.span ℝ {((1 : ℝ), (0 : ℝ))} = LinearMap.ker (LinearMap.snd ℝ ℝ ℝ) := by
  ext ⟨x, y⟩
  simp only [Submodule.mem_span_singleton, LinearMap.mem_ker, LinearMap.snd_apply]
  constructor
  · rintro ⟨a, ha⟩
    simpa using (Prod.ext_iff.mp ha).2.symm
  · intro hy
    exact ⟨x, by ext <;> simp [hy]⟩

private lemma span_e2_eq_ker_fst :
    Submodule.span ℝ {((0 : ℝ), (1 : ℝ))} = LinearMap.ker (LinearMap.fst ℝ ℝ ℝ) := by
  ext ⟨x, y⟩
  simp only [Submodule.mem_span_singleton, LinearMap.mem_ker, LinearMap.fst_apply]
  constructor
  · rintro ⟨b, hb⟩
    simpa using (Prod.ext_iff.mp hb).1.symm
  · intro hx
    exact ⟨y, by ext <;> simp [hx]⟩

/-- The space `(ℝ × ℝ, sec2Diffeology)` decomposes as a smooth direct sum of the coordinate
axes `LinearMap.ker (LinearMap.snd ℝ ℝ ℝ)` and `LinearMap.ker (LinearMap.fst ℝ ℝ ℝ)`. -/
theorem isSmoothDirectSum_sec2Diffeology_axes :
    @IsSmoothDirectSum (ℝ × ℝ) _ _ sec2Diffeology
      (LinearMap.ker (LinearMap.snd ℝ ℝ ℝ)) (LinearMap.ker (LinearMap.fst ℝ ℝ ℝ)) := by
  let V₁ : Submodule ℝ (ℝ × ℝ) := LinearMap.ker (LinearMap.snd ℝ ℝ ℝ)
  let V₂ : Submodule ℝ (ℝ × ℝ) := LinearMap.ker (LinearMap.fst ℝ ℝ ℝ)
  let π₁ : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) := V₁.subtype.comp (V₁.projectionOnto V₂ isCompl_axes_prod_real)
  let : DiffeologicalSpace (ℝ × ℝ) := sec2Diffeology
  have : IsDiffeologicalModule ℝ (ℝ × ℝ) := isDiffeologicalModule_sec2Diffeology
  refine isSmoothDirectSum_of_dSmooth_projectionOnto isCompl_axes_prod_real ?_
  rw [dSmooth_inducedDiffeology_rng]
  change @DSmooth (ℝ × ℝ) (ℝ × ℝ) sec2Diffeology sec2Diffeology π₁
  rw [sec2Diffeology_def, dSmooth_dvsGen1Pair_iff]
  have hval : ⇑π₁ = fun v : ℝ × ℝ ↦ (v.1, (0 : ℝ)) := by
    ext v
    · have hv : v = (v.1, (0 : ℝ)) + ((0 : ℝ), v.2) := by simp
      change (V₁.projectionOnto V₂ isCompl_axes_prod_real v : ℝ × ℝ).1 = v.1
      conv_lhs => rw [hv]
      rw [map_add, Submodule.projectionOnto_apply_left isCompl_axes_prod_real ⟨(v.1, 0), rfl⟩,
        Submodule.projectionOnto_apply_right isCompl_axes_prod_real ⟨(0, v.2), rfl⟩, add_zero]
    · exact (Submodule.coe_mem _ : _ ∈ V₁)
  have h1 : (fun x : EuclideanSpace ℝ (Fin 1) ↦
    π₁ (|x 0|, |x 0|)) = fun x : EuclideanSpace ℝ (Fin 1) ↦ (|x 0|, (0 : ℝ)) := by
    ext x <;> simp [hval]
  have h2 : (fun x : EuclideanSpace ℝ (Fin 1) ↦ π₁ ((0 : ℝ), deltaRat (x 0))) =
      fun _ : EuclideanSpace ℝ (Fin 1) ↦ ((0 : ℝ), (0 : ℝ)) := by
    ext x <;> simp [hval]
  exact ⟨h1 ▸ isPlot_sec2Diffeology_abs_e1, h2 ▸ isPlot_const⟩

/-- Coordinate-span formulation of the smooth direct sum decomposition of `(ℝ × ℝ, sec2Diffeology)`
into `Span(e₁)` and `Span(e₂)`. -/
theorem isSmoothDirectSum_sec2Diffeology_span_axes :
    @IsSmoothDirectSum (ℝ × ℝ) _ _ sec2Diffeology
      (Submodule.span ℝ {((1 : ℝ), (0 : ℝ))}) (Submodule.span ℝ {((0 : ℝ), (1 : ℝ))}) := by
  rw [span_e1_eq_ker_snd, span_e2_eq_ker_fst]
  exact isSmoothDirectSum_sec2Diffeology_axes

/-- Smooth linear equivalence identifying `(ℝ, absDiffeologyReal)` with `Span(e₁)` carrying the
subspace diffeology inherited from `sec2Diffeology`. -/
def sec2SpanE1Equiv :
    @DSmoothLinearEquiv ℝ (LinearMap.ker (LinearMap.snd ℝ ℝ ℝ)) _ _
      absDiffeologyReal _ _
      (@instDiffeologicalSpaceSubtype (ℝ × ℝ) sec2Diffeology
        (· ∈ LinearMap.ker (LinearMap.snd ℝ ℝ ℝ))) :=
  @DSmoothLinearEquiv.mk ℝ (LinearMap.ker (LinearMap.snd ℝ ℝ ℝ)) _ _ absDiffeologyReal _ _
    (@instDiffeologicalSpaceSubtype (ℝ × ℝ) sec2Diffeology
      (· ∈ LinearMap.ker (LinearMap.snd ℝ ℝ ℝ)))
    { toFun := fun x ↦ ⟨(x, 0), rfl⟩
      invFun := fun v ↦ v.1.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, h⟩ ↦ Subtype.ext (Prod.ext rfl (Eq.symm h))
      map_add' := fun _ _ ↦ Subtype.ext (by ext <;> simp)
      map_smul' := fun _ _ ↦ Subtype.ext (by ext <;> simp) }
    (by
      let V₁ : Submodule ℝ (ℝ × ℝ) := LinearMap.ker (LinearMap.snd ℝ ℝ ℝ)
      let dSub : DiffeologicalSpace V₁ :=
        @instDiffeologicalSpaceSubtype (ℝ × ℝ) sec2Diffeology (· ∈ V₁)
      have hdSub_mod : @IsDiffeologicalModule ℝ V₁ _ _ _ _ dSub :=
        @instIsDiffeologicalModuleSubmodule ℝ (ℝ × ℝ) _ _ _ _ sec2Diffeology
          isDiffeologicalModule_sec2Diffeology V₁
      let f : ℝ →ₗ[ℝ] V₁ :=
        { toFun := fun x ↦ ⟨(x, 0), rfl⟩
          map_add' := fun _ _ ↦ Subtype.ext (by ext <;> simp)
          map_smul' := fun _ _ ↦ Subtype.ext (by ext <;> simp) }
      change @DSmooth ℝ V₁ absDiffeologyReal dSub f
      rw [absDiffeologyReal_def]
      exact (@dSmooth_dvsGen1_iff ℝ _ _ V₁ _ _ dSub hdSub_mod abs f).mpr
        ((@isPlot_subtype_iff (ℝ × ℝ) sec2Diffeology (· ∈ V₁) 1 _).mpr
          isPlot_sec2Diffeology_abs_e1))
    (by
      intro n p hp
      have hp' : @IsPlot (ℝ × ℝ) sec2Diffeology n (Subtype.val ∘ p) :=
        (@isPlot_subtype_iff (ℝ × ℝ) sec2Diffeology
          (· ∈ LinearMap.ker (LinearMap.snd ℝ ℝ ℝ)) n p).mp hp
      refine isPlot_absDiffeologyReal_iff.mpr fun z ↦ ?_
      obtain ⟨U, hU, hzU, r₁, _, c₁, _, H₁, _, α, hc₁, _, hH₁, _, hα, hpU⟩ :=
        isPlot_sec2Diffeology_iff.mp hp' z
      refine ⟨U, hU, hzU, r₁, c₁, H₁, fun w ↦ (α w).1, hc₁, hH₁, contDiff_fst.comp hα,
        fun w hw ↦ ?_⟩
      simpa [Prod.fst_sum] using congrArg Prod.fst (hpU w hw))

/-- Definitional formula for `sec2SpanE1Equiv`. -/
theorem sec2SpanE1Equiv_def (x : ℝ) :
    (sec2SpanE1Equiv x : LinearMap.ker (LinearMap.snd ℝ ℝ ℝ)) = ⟨(x, 0), rfl⟩ := rfl

@[simp, grind =] theorem sec2SpanE1Equiv_apply (x : ℝ) :
    ((sec2SpanE1Equiv x : LinearMap.ker (LinearMap.snd ℝ ℝ ℝ)) : ℝ × ℝ) = (x, 0) := rfl

@[simp, grind =] theorem sec2SpanE1Equiv_symm_apply
    (v : LinearMap.ker (LinearMap.snd ℝ ℝ ℝ)) :
    (@DSmoothLinearEquiv.symm ℝ (LinearMap.ker (LinearMap.snd ℝ ℝ ℝ)) _ _ absDiffeologyReal _ _
      (@instDiffeologicalSpaceSubtype (ℝ × ℝ) sec2Diffeology
        (· ∈ LinearMap.ker (LinearMap.snd ℝ ℝ ℝ))) sec2SpanE1Equiv) v = v.1.1 := rfl

/-- Smooth linear equivalence identifying `(ℝ, dvsGen1Pair ℝ abs deltaRat)` with `Span(e₂)`
carrying the subspace diffeology inherited from `sec2Diffeology`. -/
def sec2SpanE2Equiv :
    @DSmoothLinearEquiv ℝ (LinearMap.ker (LinearMap.fst ℝ ℝ ℝ)) _ _
      (dvsGen1Pair ℝ abs deltaRat) _ _
      (@instDiffeologicalSpaceSubtype (ℝ × ℝ) sec2Diffeology
        (· ∈ LinearMap.ker (LinearMap.fst ℝ ℝ ℝ))) :=
  @DSmoothLinearEquiv.mk ℝ (LinearMap.ker (LinearMap.fst ℝ ℝ ℝ)) _ _
    (dvsGen1Pair ℝ abs deltaRat) _ _
    (@instDiffeologicalSpaceSubtype (ℝ × ℝ) sec2Diffeology
      (· ∈ LinearMap.ker (LinearMap.fst ℝ ℝ ℝ)))
    { toFun := fun x ↦ ⟨(0, x), rfl⟩
      invFun := fun v ↦ v.1.2
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, h⟩ ↦ Subtype.ext (Prod.ext (Eq.symm h) rfl)
      map_add' := fun _ _ ↦ Subtype.ext (by ext <;> simp)
      map_smul' := fun _ _ ↦ Subtype.ext (by ext <;> simp) }
    (by
      let V₂ : Submodule ℝ (ℝ × ℝ) := LinearMap.ker (LinearMap.fst ℝ ℝ ℝ)
      let dSub : DiffeologicalSpace V₂ :=
        @instDiffeologicalSpaceSubtype (ℝ × ℝ) sec2Diffeology (· ∈ V₂)
      have hdSub_mod : @IsDiffeologicalModule ℝ V₂ _ _ _ _ dSub :=
        @instIsDiffeologicalModuleSubmodule ℝ (ℝ × ℝ) _ _ _ _ sec2Diffeology
          isDiffeologicalModule_sec2Diffeology V₂
      let f : ℝ →ₗ[ℝ] V₂ :=
        { toFun := fun x ↦ ⟨(0, x), rfl⟩
          map_add' := fun _ _ ↦ Subtype.ext (by ext <;> simp)
          map_smul' := fun _ _ ↦ Subtype.ext (by ext <;> simp) }
      change @DSmooth ℝ V₂ (dvsGen1Pair ℝ abs deltaRat) dSub f
      exact (@dSmooth_dvsGen1Pair_iff ℝ _ _ V₂ _ _ dSub hdSub_mod abs deltaRat f).mpr
        ⟨(@isPlot_subtype_iff (ℝ × ℝ) sec2Diffeology (· ∈ V₂) 1 _).mpr
            isPlot_sec2Diffeology_abs_e2,
          (@isPlot_subtype_iff (ℝ × ℝ) sec2Diffeology (· ∈ V₂) 1 _).mpr
            isPlot_sec2Diffeology_right_self⟩)
    (by
      intro n p hp
      have hp' : @IsPlot (ℝ × ℝ) sec2Diffeology n (Subtype.val ∘ p) :=
        (@isPlot_subtype_iff (ℝ × ℝ) sec2Diffeology
          (· ∈ LinearMap.ker (LinearMap.fst ℝ ℝ ℝ)) n p).mp hp
      refine isPlot_dvsGen1Pair_normedSpace_iff.mpr fun z ↦ ?_
      obtain ⟨U, hU, hzU, r₁, r₂, c₁, c₂, H₁, H₂, α, hc₁, hc₂, hH₁, hH₂, hα, hpU⟩ :=
        isPlot_sec2Diffeology_iff.mp hp' z
      refine ⟨U, hU, hzU, r₁, r₂, c₁, c₂, H₁, H₂, fun w ↦ (α w).2,
        hc₁, hc₂, hH₁, hH₂, contDiff_snd.comp hα, fun w hw ↦ ?_⟩
      simpa [Prod.snd_sum] using congrArg Prod.snd (hpU w hw))

/-- Definitional formula for `sec2SpanE2Equiv`. -/
theorem sec2SpanE2Equiv_def (x : ℝ) :
    (sec2SpanE2Equiv x : LinearMap.ker (LinearMap.fst ℝ ℝ ℝ)) = ⟨(0, x), rfl⟩ := rfl

@[simp, grind =] theorem sec2SpanE2Equiv_apply (x : ℝ) :
    ((sec2SpanE2Equiv x : LinearMap.ker (LinearMap.fst ℝ ℝ ℝ)) : ℝ × ℝ) = (0, x) := rfl

@[simp, grind =] theorem sec2SpanE2Equiv_symm_apply
    (v : LinearMap.ker (LinearMap.fst ℝ ℝ ℝ)) :
    (@DSmoothLinearEquiv.symm ℝ (LinearMap.ker (LinearMap.fst ℝ ℝ ℝ)) _ _
      (dvsGen1Pair ℝ abs deltaRat) _ _
      (@instDiffeologicalSpaceSubtype (ℝ × ℝ) sec2Diffeology
        (· ∈ LinearMap.ker (LinearMap.fst ℝ ℝ ℝ))) sec2SpanE2Equiv) v = v.1.2 := rfl

/-- The subspace diffeology inherited from `sec2Diffeology` on `Span(e₁)` coincides with the
vector-space diffeology generated by `x ↦ (|x|, 0)`. -/
theorem subtype_sec2Diffeology_ker_snd_eq :
    @instDiffeologicalSpaceSubtype (ℝ × ℝ) sec2Diffeology
        (· ∈ LinearMap.ker (LinearMap.snd ℝ ℝ ℝ)) =
      dvsGen1 _ (fun x : ℝ ↦ ⟨(|x|, 0), rfl⟩) := by
  let V₁ : Submodule ℝ (ℝ × ℝ) := LinearMap.ker (LinearMap.snd ℝ ℝ ℝ)
  let dSub : DiffeologicalSpace V₁ := @instDiffeologicalSpaceSubtype (ℝ × ℝ) sec2Diffeology (· ∈ V₁)
  let q₁ : ℝ → V₁ := fun x ↦ ⟨(|x|, 0), rfl⟩
  let dGen : DiffeologicalSpace V₁ := dvsGen1 V₁ q₁
  have hdSub_mod : @IsDiffeologicalModule ℝ V₁ _ _ _ _ dSub :=
    @instIsDiffeologicalModuleSubmodule ℝ (ℝ × ℝ) _ _ _ _ sec2Diffeology
      isDiffeologicalModule_sec2Diffeology V₁
  have hdGen_mod : @IsDiffeologicalModule ℝ V₁ _ _ _ _ dGen := isDiffeologicalModule_dvsGen1 q₁
  refine le_antisymm (DiffeologicalSpace.le_iff'.mpr fun n p hp ↦ ?_) ?_
  · let e : ℝ ≃ₗ[ℝ] V₁ :=
      (@DSmoothLinearEquiv.toLinearEquiv ℝ V₁ _ _ absDiffeologyReal _ _ dSub sec2SpanE1Equiv)
    have h_to : @DSmooth ℝ V₁ absDiffeologyReal dGen e.toLinearMap := by
      rw [absDiffeologyReal_def]
      exact (@dSmooth_dvsGen1_iff ℝ _ _ V₁ _ _ dGen hdGen_mod abs e.toLinearMap).mpr
        (@isPlot_dvsGen1_self V₁ _ _ q₁)
    have hinv : @DSmooth V₁ ℝ dSub absDiffeologyReal e.symm :=
      @DSmoothLinearEquiv.dSmooth_invFun ℝ V₁ _ _ absDiffeologyReal _ _ dSub sec2SpanE1Equiv
    have hcomp : (fun z : EuclideanSpace ℝ (Fin n) ↦ e (e.symm (p z))) = p :=
      funext fun z ↦ e.apply_symm_apply (p z)
    exact hcomp ▸ h_to n _ (hinv n p hp)
  · refine (@dvsGen1_le_iff V₁ _ _ q₁ dSub hdSub_mod).mpr ?_
    exact (@isPlot_subtype_iff (ℝ × ℝ) sec2Diffeology (· ∈ V₁) 1 _).mpr isPlot_sec2Diffeology_abs_e1

/-- The subspace diffeology inherited from `sec2Diffeology` on `Span(e₂)` coincides with the
vector-space diffeology generated by `x ↦ (0, |x|)` and `x ↦ (0, deltaRat x)`. -/
theorem subtype_sec2Diffeology_ker_fst_eq :
    @instDiffeologicalSpaceSubtype (ℝ × ℝ) sec2Diffeology
        (· ∈ LinearMap.ker (LinearMap.fst ℝ ℝ ℝ)) =
      dvsGen1Pair _ (fun x : ℝ ↦ ⟨(0, |x|), rfl⟩) (fun x : ℝ ↦ ⟨(0, deltaRat x), rfl⟩) := by
  let V₂ : Submodule ℝ (ℝ × ℝ) := LinearMap.ker (LinearMap.fst ℝ ℝ ℝ)
  let dSub : DiffeologicalSpace V₂ := @instDiffeologicalSpaceSubtype (ℝ × ℝ) sec2Diffeology (· ∈ V₂)
  let q₁ : ℝ → V₂ := fun x ↦ ⟨(0, |x|), rfl⟩
  let q₂ : ℝ → V₂ := fun x ↦ ⟨(0, deltaRat x), rfl⟩
  let dGen : DiffeologicalSpace V₂ := dvsGen1Pair V₂ q₁ q₂
  have hdSub_mod : @IsDiffeologicalModule ℝ V₂ _ _ _ _ dSub :=
    @instIsDiffeologicalModuleSubmodule ℝ (ℝ × ℝ) _ _ _ _ sec2Diffeology
      isDiffeologicalModule_sec2Diffeology V₂
  have hdGen_mod : @IsDiffeologicalModule ℝ V₂ _ _ _ _ dGen :=
    isDiffeologicalModule_dvsGen1Pair q₁ q₂
  refine le_antisymm (DiffeologicalSpace.le_iff'.mpr fun n p hp ↦ ?_) ?_
  · let e : ℝ ≃ₗ[ℝ] V₂ :=
      (@DSmoothLinearEquiv.toLinearEquiv ℝ V₂ _ _ (dvsGen1Pair ℝ abs deltaRat) _ _ dSub
        sec2SpanE2Equiv)
    have h_to : @DSmooth ℝ V₂ (dvsGen1Pair ℝ abs deltaRat) dGen e.toLinearMap :=
      (@dSmooth_dvsGen1Pair_iff ℝ _ _ V₂ _ _ dGen hdGen_mod abs deltaRat e.toLinearMap).mpr
        ⟨@isPlot_dvsGen1Pair_left_self V₂ _ _ q₁ q₂,
          @isPlot_dvsGen1Pair_right_self V₂ _ _ q₁ q₂⟩
    have hinv : @DSmooth V₂ ℝ dSub (dvsGen1Pair ℝ abs deltaRat) e.symm :=
      @DSmoothLinearEquiv.dSmooth_invFun ℝ V₂ _ _ (dvsGen1Pair ℝ abs deltaRat) _ _ dSub
        sec2SpanE2Equiv
    have hcomp : (fun z : EuclideanSpace ℝ (Fin n) ↦ e (e.symm (p z))) = p :=
      funext fun z ↦ e.apply_symm_apply (p z)
    exact hcomp ▸ h_to n _ (hinv n p hp)
  · refine (@dvsGen1Pair_le_iff V₂ _ _ q₁ q₂ dSub hdSub_mod).mpr ?_
    refine ⟨(@isPlot_subtype_iff (ℝ × ℝ) sec2Diffeology (· ∈ V₂) 1 _).mpr
        isPlot_sec2Diffeology_abs_e2,
      (@isPlot_subtype_iff (ℝ × ℝ) sec2Diffeology (· ∈ V₂) 1 _).mpr
        isPlot_sec2Diffeology_right_self⟩

/-- Direct `Span(e₁)` formulation of Theorem 2.3: the subset diffeology inherited from
`sec2Diffeology` on `Submodule.span ℝ {(1, 0)}` is generated by `x ↦ (|x|, 0)`. -/
theorem subtype_sec2Diffeology_span_e1_eq :
    let V₁ : Submodule ℝ (ℝ × ℝ) := Submodule.span ℝ {((1 : ℝ), (0 : ℝ))}
    @instDiffeologicalSpaceSubtype (ℝ × ℝ) sec2Diffeology (· ∈ V₁) =
      dvsGen1 V₁ (fun x : ℝ ↦ ⟨(|x|, 0), Submodule.mem_span_singleton.mpr ⟨|x|,
        by ext <;> simp⟩⟩) := by
  have h : ∀ (W : Submodule ℝ (ℝ × ℝ)) (hW : W = LinearMap.ker (LinearMap.snd ℝ ℝ ℝ)),
      @instDiffeologicalSpaceSubtype (ℝ × ℝ) sec2Diffeology (· ∈ W) =
        dvsGen1 W (fun x : ℝ ↦ ⟨(|x|, 0),
          hW ▸ (rfl : (|x|, (0 : ℝ)) ∈ LinearMap.ker (LinearMap.snd ℝ ℝ ℝ))⟩) := by
    rintro W rfl
    exact subtype_sec2Diffeology_ker_snd_eq
  exact h _ span_e1_eq_ker_snd

/-- Direct `Span(e₂)` formulation of Theorem 2.3: the subset diffeology inherited from
`sec2Diffeology` on `Submodule.span ℝ {(0, 1)}` is generated by `x ↦ (0, |x|)` and
`x ↦ (0, deltaRat x)`. -/
theorem subtype_sec2Diffeology_span_e2_eq :
    let V₂ : Submodule ℝ (ℝ × ℝ) := Submodule.span ℝ {((0 : ℝ), (1 : ℝ))}
    @instDiffeologicalSpaceSubtype (ℝ × ℝ) sec2Diffeology (· ∈ V₂) =
      dvsGen1Pair V₂
        (fun x : ℝ ↦ ⟨(0, |x|), Submodule.mem_span_singleton.mpr ⟨|x|, by ext <;> simp⟩⟩)
        (fun x : ℝ ↦
          ⟨(0, deltaRat x), Submodule.mem_span_singleton.mpr ⟨deltaRat x, by ext <;> simp⟩⟩) := by
  have h : ∀ (W : Submodule ℝ (ℝ × ℝ)) (hW : W = LinearMap.ker (LinearMap.fst ℝ ℝ ℝ)),
      @instDiffeologicalSpaceSubtype (ℝ × ℝ) sec2Diffeology (· ∈ W) =
        dvsGen1Pair W
          (fun x : ℝ ↦ ⟨(0, |x|),
            hW ▸ (rfl : ((0 : ℝ), |x|) ∈ LinearMap.ker (LinearMap.fst ℝ ℝ ℝ))⟩)
          (fun x : ℝ ↦ ⟨(0, deltaRat x),
            hW ▸ (rfl : ((0 : ℝ), deltaRat x) ∈ LinearMap.ker (LinearMap.fst ℝ ℝ ℝ))⟩) := by
    rintro W rfl
    exact subtype_sec2Diffeology_ker_fst_eq
  exact h _ span_e2_eq_ker_fst

/-! ### 3. Piecewise-smooth formula and non-standardness of nonzero subspaces -/

/-- Shifted piecewise-smooth representation: for any `x₀ : ℝ` and smooth maps `f, g : ℝ → ℝ`,
`x ↦ g x * Δ_ℚ(sec2H1 (x - x₀)) - g x * Δ_ℚ(sec2H2 (x - x₀)) + f x` agrees everywhere with
`if x₀ < x then f x else f x - g x`, and is therefore a plot of `deltaRatDiffeologyReal`. -/
theorem sec2_piecewise_smooth_formula_at (x₀ : ℝ) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    (∀ x : ℝ, g x * deltaRat (sec2H1 (x - x₀)) -
        g x * deltaRat (sec2H2 (x - x₀)) + f x =
      if x₀ < x then f x else f x - g x) ∧
    @IsPlot ℝ deltaRatDiffeologyReal 1
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ if x₀ < x 0 then f (x 0) else f (x 0) - g (x 0)) := by
  have heq : ∀ x : ℝ, g x * deltaRat (sec2H1 (x - x₀)) -
      g x * deltaRat (sec2H2 (x - x₀)) + f x =
      if x₀ < x then f x else f x - g x := fun x ↦ by
    by_cases hx : x₀ < x
    · have hpos : 0 < x - x₀ := sub_pos.mpr hx
      simp only [hx, ↓reduceIte, deltaRat_sec2H2_eq_deltaRat_sec2H1_of_pos hpos]
      ring
    · have hnonpos : x - x₀ ≤ 0 := sub_nonpos.mpr (not_lt.mp hx)
      simp only [hx, ↓reduceIte, deltaRat_sec2H1_of_nonpos hnonpos,
        deltaRat_sec2H2_of_nonpos hnonpos]
      ring
  refine ⟨heq, isPlot_deltaRatDiffeologyReal_iff.mpr fun z ↦ ?_⟩
  have hproj : ContDiff ℝ ∞ (fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
  let c : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := ![fun w ↦ g (w 0), fun w ↦ -g (w 0)]
  let H : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ :=
    ![fun w ↦ sec2H1 (w 0 - x₀), fun w ↦ sec2H2 (w 0 - x₀)]
  refine ⟨univ, isOpen_univ, mem_univ z, 2, c, H, fun w ↦ f (w 0), fun i ↦ ?_, fun i ↦ ?_,
    hf.comp hproj, fun w _ ↦ ?_⟩
  · fin_cases i
    · exact hg.comp hproj
    · exact (hg.comp hproj).neg
  · fin_cases i
    · exact contDiff_sec2H1.comp (hproj.sub contDiff_const)
    · exact contDiff_sec2H2.comp (hproj.sub contDiff_const)
  · simp [Fin.sum_univ_two, c, H, ← heq (w 0)]
    ring

/-- Piecewise-smooth representation at `0`: for any smooth `f, g : ℝ → ℝ`,
`x ↦ g x * Δ_ℚ(sec2H1 x) - g x * Δ_ℚ(sec2H2 x) + f x` equals `f` on `(0, ∞)` and `f - g` on
`(-∞, 0]`, and is a plot of `deltaRatDiffeologyReal`. -/
theorem sec2_piecewise_smooth_formula {f g : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    (∀ x : ℝ, g x * deltaRat (sec2H1 x) -
        g x * deltaRat (sec2H2 x) + f x =
      if 0 < x then f x else f x - g x) ∧
    @IsPlot ℝ deltaRatDiffeologyReal 1
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ if 0 < x 0 then f (x 0) else f (x 0) - g (x 0)) := by
  simpa only [sub_zero] using sec2_piecewise_smooth_formula_at 0 hf hg

/-- Any piecewise-smooth function with a single jump/kink at `x₀ : ℝ` built from smooth branches
`f₁, f₂ : ℝ → ℝ` is a plot of `deltaRatDiffeologyReal`. -/
theorem isPlot_deltaRatDiffeologyReal_piecewise (x₀ : ℝ) {f₁ f₂ : ℝ → ℝ}
    (hf₁ : ContDiff ℝ ∞ f₁) (hf₂ : ContDiff ℝ ∞ f₂) :
    @IsPlot ℝ deltaRatDiffeologyReal 1
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ if x₀ < x 0 then f₁ (x 0) else f₂ (x 0)) := by
  have hp := (sec2_piecewise_smooth_formula_at x₀ hf₁ (hf₁.sub hf₂)).2
  have heq : (fun x : EuclideanSpace ℝ (Fin 1) ↦
    if x₀ < x 0 then f₁ (x 0) else f₁ (x 0) - (f₁ (x 0) - f₂ (x 0))) =
      fun x : EuclideanSpace ℝ (Fin 1) ↦ if x₀ < x 0 then f₁ (x 0) else f₂ (x 0) := by
    ext x
    by_cases hx : x₀ < x 0 <;> simp [hx]
  exact heq ▸ hp

/-- Because `|x|` is expressible as a `C^∞`-linear combination of `deltaRat ∘ sec2H1` and
`deltaRat ∘ sec2H2`, `absDiffeologyReal` is finer than or equal to `deltaRatDiffeologyReal`. -/
theorem absDiffeologyReal_le_deltaRatDiffeologyReal :
    absDiffeologyReal ≤ deltaRatDiffeologyReal := by
  rw [absDiffeologyReal_le_iff _ isDiffeologicalModule_deltaRatDiffeologyReal]
  have hp := (sec2_piecewise_smooth_formula contDiff_id
    (contDiff_const (c := (2 : ℝ)).mul contDiff_id)).2
  have heq : (fun x : EuclideanSpace ℝ (Fin 1) ↦
    if 0 < x 0 then x 0 else x 0 - 2 * x 0) = fun x : EuclideanSpace ℝ (Fin 1) ↦ |x 0| := by
    ext x
    by_cases hx : 0 < x 0
    · simp [hx, abs_of_pos hx]
    · simp only [hx, ↓reduceIte, abs_of_nonpos (not_lt.mp hx)]
      ring
  exact heq ▸ hp

/-- Consequently, `dvsGen1Pair ℝ abs deltaRat` coincides with `deltaRatDiffeologyReal`. -/
theorem dvsGen1Pair_abs_deltaRat_eq_deltaRatDiffeologyReal :
    dvsGen1Pair ℝ abs deltaRat = deltaRatDiffeologyReal := by
  refine le_antisymm ?_ ?_
  · rw [@dvsGen1Pair_le_iff ℝ _ _ abs deltaRat deltaRatDiffeologyReal
      isDiffeologicalModule_deltaRatDiffeologyReal]
    refine ⟨?_, isPlot_deltaRatDiffeologyReal_self⟩
    exact DiffeologicalSpace.le_iff'.mp absDiffeologyReal_le_deltaRatDiffeologyReal 1 _
      isPlot_absDiffeologyReal_self
  · rw [deltaRatDiffeologyReal_le_iff (dvsGen1Pair ℝ abs deltaRat)
      (isDiffeologicalModule_dvsGen1Pair abs deltaRat)]
    exact isPlot_dvsGen1Pair_right_self

/-- Every nonzero subspace `W` of `(ℝ × ℝ, sec2Diffeology)` fails to be fine in its subspace
diffeology. -/
theorem sec2_not_isFine_submodule {W : Submodule ℝ (ℝ × ℝ)} (hW : W ≠ ⊥) :
    ¬ @IsFineDiffeologicalVectorSpace W _ _
      (@instDiffeologicalSpaceSubtype (ℝ × ℝ) sec2Diffeology (· ∈ W)) := by
  obtain ⟨⟨a, b⟩, hvW, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
  let dSub : DiffeologicalSpace W :=
    @instDiffeologicalSpaceSubtype (ℝ × ℝ) sec2Diffeology (· ∈ W)
  let p : EuclideanSpace ℝ (Fin 1) → W := fun x ↦ ⟨|x 0| • (a, b), W.smul_mem |x 0| hvW⟩
  have hp_plot : @IsPlot W dSub 1 p := by
    rw [@isPlot_subtype_iff (ℝ × ℝ) sec2Diffeology (· ∈ W)]
    let : DiffeologicalSpace (ℝ × ℝ) := sec2Diffeology
    have : IsDiffeologicalModule ℝ (ℝ × ℝ) := isDiffeologicalModule_sec2Diffeology
    have heq : (fun x : EuclideanSpace ℝ (Fin 1) ↦
      a • (|x 0|, (0 : ℝ)) + b • ((0 : ℝ), |x 0|)) = Subtype.val ∘ p := by
      ext x <;> simp [p, mul_comm]
    exact heq ▸ ((dSmooth_const.smul_comp isPlot_sec2Diffeology_abs_e1.dSmooth).add_comp
      (dSmooth_const.smul_comp isPlot_sec2Diffeology_abs_e2.dSmooth)).isPlot
  intro hfine
  have hcomp_plot : ∀ φ : W →ₗ[ℝ] ℝ, ContDiff ℝ ∞ (fun t : ℝ ↦ φ (p (e₀Curve t))) := fun φ ↦ by
    have hφ : @DSmooth W ℝ dSub _ φ := @IsFineDiffeologicalVectorSpace.dSmooth_linearMap
      W ℝ _ _ _ _ dSub hfine _ instIsDiffeologicalModuleRealOfIsContDiffCompatible φ
    have hplot_r : IsPlot (φ ∘ p) := hφ 1 p hp_plot
    exact hplot_r.contDiff.comp contDiff_e₀Curve
  have hab_ne : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! h0
    exact hv_ne (Prod.ext h0.1 h0.2)
  rcases hab_ne with ha | hb
  · have hcd := hcomp_plot ((LinearMap.fst ℝ ℝ ℝ).comp W.subtype)
    have heq : (fun t : ℝ ↦ ((LinearMap.fst ℝ ℝ ℝ).comp W.subtype) (p (e₀Curve t))) =
        fun t : ℝ ↦ a * |t| := by
      ext t
      simp [p, e₀Curve_apply, mul_comm]
    exact not_contDiff_const_mul_abs ha (heq ▸ hcd)
  · have hcd := hcomp_plot ((LinearMap.snd ℝ ℝ ℝ).comp W.subtype)
    have heq : (fun t : ℝ ↦ ((LinearMap.snd ℝ ℝ ℝ).comp W.subtype) (p (e₀Curve t))) =
        fun t : ℝ ↦ b * |t| := by
      ext t
      simp [p, e₀Curve_apply, mul_comm]
    exact not_contDiff_const_mul_abs hb (heq ▸ hcd)

/-- Every nonzero subspace `W` of `(ℝ × ℝ, sec2Diffeology)` carries a subspace diffeology distinct
from its standard Euclidean/normed diffeology `NormedSpace.toDiffeology W`. -/
theorem sec2_subtype_ne_standard {W : Submodule ℝ (ℝ × ℝ)} (hW : W ≠ ⊥) :
    @instDiffeologicalSpaceSubtype (ℝ × ℝ) sec2Diffeology (· ∈ W) ≠
      NormedSpace.toDiffeology W := by
  intro heq
  apply sec2_not_isFine_submodule hW
  exact @IsFineDiffeologicalVectorSpace.mk W _ _
    (@instDiffeologicalSpaceSubtype (ℝ × ℝ) sec2Diffeology (· ∈ W))
    (heq.trans (fineDiffeology_eq_standard_of_finiteDimensional W))

end Papers.arxiv_2212_02297
