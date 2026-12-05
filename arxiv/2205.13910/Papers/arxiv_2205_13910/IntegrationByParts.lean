module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arya Akhavan, Evgenii Chzhen, Massimiliano
   Pontil, Alexandre B. Tsybakov, "A gradient estimator via L1-randomization for online
   zero-order optimization with two point feedback", arXiv:2205.13910,
   https://arxiv.org/abs/2205.13910. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.ConvexPolyhedronSobolev.FacetStratification
public import PaperLib.Geometry.SmoothBoundary.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2205_13910.Defs
public import Papers.arxiv_2205_13910.L1Geometry
import PaperLib.Analysis.ConvexPolyhedronSobolev.FacetGaussGreen
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.Probability.Distributions.Dirichlet.ReferenceMeasure

/-!
# Integration by Parts on Smooth, Polyhedral, and $\ell_1$-Ball Domains

This module formalizes Appendix A of `arXiv:2205.13910`:
1. **Unbounded counterexamples and smooth bounded repair for `thm:ipp`**:
   `thm_ipp_unbounded_counterexample` constructs an unbounded open connected polyhedral cylinder
   `D = {u | ∀ j ≠ 0, |u j| < 1}` (`2 ≤ d`) and bounded smooth `g u = Real.arctan (u 0)` where
   `IntegrableOn (gradient g) D volume` holds with nonzero bulk integral while every outward
   boundary normal is orthogonal to `e₀`. `thm_ipp_univ_counterexample` complements this on
   `D = Set.univ` (`frontier D = ∅`). `thm_ipp_smooth_bounded` records the clean bounded $C^1$
   repair via `TauCeti.PDE.gaussGreen_outward`.
2. **Polyhedral stratification of $B_1^d$ and surface-Hausdorff coincidence**:
   identifies `l1OpenBall d` and `Optimization.l1Ball (d := Fin d) 1` as bounded open/closed
   convex polyhedra with unit outer normals `l1PolyNormal d σ` and proves
   `l1SphereSurfaceMeasure d = μHE[d - 1].restrict (l1Sphere d)`.
3. **Lipschitz Stokes' formula on $B_1^d$ (`thm:ipp2`)**:
   proves `integral_gradient_l1OpenBall`, `integral_gradient_l1OpenBall_hausdorff`, and
   `integral_gradient_uniformL1BallMeasure` under `IsLpLipschitz q L g` for any $q \in [1, \infty]$,
   using Rademacher's theorem, absolute continuity along coordinate lines, Fubini slicing, and
   Dirichlet facet chart invariance under standard Lean axioms only.

## Main declarations

- `thm_ipp_unbounded_counterexample`, `thm_ipp_univ_counterexample`, `thm_ipp_smooth_bounded`:
  counterexamples to the literal unbounded `thm:ipp` statement and smooth bounded Gauss--Green.
- `l1PolyNormal`, `l1PolyThreshold`, `l1OpenBall_eq_openPolyhedron`,
  `l1Ball_one_eq_closedPolyhedron`, `frontier_l1OpenBall_eq_l1Sphere`,
  `thm_ipp_openPolyhedron`, `thm_ipp_l1OpenBall_contDiff`: polyhedral structure of $B_1^d$.
- `l1SphereSurfaceMeasure_eq_euclideanHausdorffMeasure`: exact identification
  `l1SphereSurfaceMeasure d = μHE[d - 1].restrict (l1Sphere d)`.
- `lipschitzWith_intervalIntegral_deriv_eq_sub`, `ae_differentiableAt_of_isLpLipschitz`,
  `integrableOn_gradient_l1OpenBall`, `integrableOn_smul_signVec_l1Sphere`,
  `integral_gradient_l1OpenBall`, `integral_gradient_l1OpenBall_hausdorff`,
  `integral_gradient_uniformL1BallMeasure`: Theorem `thm:ipp2` for Lipschitz functions.

## Source correspondence

- `neurips_submission.tex` (`arXiv:2205.13910`):
  Appendix A, Theorem `thm:ipp` (`neurips_submission.tex:777-783`), and
  Theorem `thm:ipp2` (`neurips_submission.tex:816-823`).

## Formalization Notes

Theorem `thm:ipp` (`neurips_submission.tex:777-783`) omits boundedness (or integrability/decay
conditions at infinity); `thm_ipp_unbounded_counterexample` (`d ≥ 2`) and
`thm_ipp_univ_counterexample` (`d ≥ 1`) exhibit counterexamples. See
`README.md#formalization-notes`.
-/

open Bornology MeasureTheory Metric Set Filter Module
open scoped ContDiff ENNReal NNReal RealInnerProductSpace BigOperators Topology

namespace Papers.arxiv_2205_13910

public section

variable {d : ℕ}

/-! ### Section 1: Unbounded Counterexamples and Smooth Bounded Repair for `thm:ipp` -/

private theorem hasGradientAt_arctan_coord (i₀ : Fin d)
    (u : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.arctan (x i₀))
      ((1 + (u i₀) ^ 2)⁻¹ • EuclideanSpace.single i₀ (1 : ℝ)) u := by
  have hlin : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦ x i₀)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
        (EuclideanSpace.single i₀ (1 : ℝ))) u := by
    have hproj : (fun x : EuclideanSpace ℝ (Fin d) ↦ x i₀) =
        fun x ↦ ⟪EuclideanSpace.single i₀ (1 : ℝ), x⟫ := by
      ext x
      simp [EuclideanSpace.inner_single_left]
    rw [hproj]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
      (EuclideanSpace.single i₀ (1 : ℝ))).hasFDerivAt
  have harc : HasDerivAt Real.arctan (1 + (u i₀) ^ 2)⁻¹ (u i₀) := by
    simpa [one_div] using Real.hasDerivAt_arctan (u i₀)
  have hcomp := harc.comp_hasFDerivAt u hlin
  rw [hasGradientAt_iff_hasFDerivAt, map_smul]
  exact hcomp

/-- Unbounded counterexample to the literal statement of `thm:ipp` (`neurips_submission.tex:777`):
for every `d ≥ 2`, on the unbounded open connected convex polyhedral cylinder
`D = {u | ∀ j ≠ 0, |u j| < 1}` (which has `2(d - 1) ≥ 2` facets), the smooth bounded function
`g u = Real.arctan (u 0)` satisfies `IntegrableOn (gradient g) D volume` and
`∫ u in D, gradient g u = ((2 : ℝ) ^ (d - 1) * Real.pi) • EuclideanSpace.single ⟨0, _⟩ 1`
(strictly positive in coordinate `0`), whereas every outward facet normal of `D` is orthogonal to
`EuclideanSpace.single ⟨0, _⟩ 1`, so the `0`-th coordinate of the boundary integrand vanishes
identically and is integrable on every facet, yet disagrees with the `0`-th coordinate of the bulk
gradient integral. -/
theorem thm_ipp_unbounded_counterexample (hd : 2 ≤ d) :
    let i₀ : Fin d := ⟨0, lt_of_lt_of_le (by decide) hd⟩
    let ι := {j : Fin d // j ≠ i₀} ⊕ {j : Fin d // j ≠ i₀}
    let ν : ι → EuclideanSpace ℝ (Fin d) :=
      Sum.elim (fun j ↦ EuclideanSpace.single j.1 1) (fun j ↦ -EuclideanSpace.single j.1 1)
    let c : ι → ℝ := fun _ ↦ 1
    let D : Set (EuclideanSpace ℝ (Fin d)) := {u | ∀ j : Fin d, j ≠ i₀ → |u j| < 1}
    let g : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ Real.arctan (u i₀)
    D = TauCeti.openPolyhedron ν c ∧
      Nonempty ι ∧
      (∀ i, ‖ν i‖ = 1) ∧
      (Pairwise fun i j ↦ ν i ≠ ν j) ∧
      IsOpen D ∧ IsConnected D ∧ ¬ Bornology.IsBounded D ∧ ContDiff ℝ 1 g ∧
      IntegrableOn (gradient g) D volume ∧
      ∫ u in D, gradient g u = ((2 : ℝ) ^ (d - 1) * Real.pi) • EuclideanSpace.single i₀ 1 ∧
      0 < (∫ u in D, gradient g u) i₀ ∧
      (∀ i : ι, (∀ ζ ∈ TauCeti.polyhedronFacet ν c i, (g ζ • ν i) i₀ = 0) ∧
        IntegrableOn (fun ζ ↦ (g ζ • ν i) i₀) (TauCeti.polyhedronFacet ν c i) μHE[d - 1] ∧
        ∫ ζ in TauCeti.polyhedronFacet ν c i, (g ζ • ν i) i₀ ∂μHE[d - 1] = 0) ∧
      (∫ u in D, gradient g u) i₀ ≠
        ∑ i : ι, ∫ ζ in TauCeti.polyhedronFacet ν c i, (g ζ • ν i) i₀ ∂μHE[d - 1] := by
  intro i₀ ι ν c D g
  have hD_eq : D = TauCeti.openPolyhedron ν c := by
    ext u; simp only [D, TauCeti.mem_openPolyhedron_iff, mem_ofPred_eq, abs_lt]
    refine ⟨fun h i ↦ ?_, fun h j hj ↦ ?_⟩
    · rcases i with j | j
      · simpa [ν, c, EuclideanSpace.inner_single_right] using (h j.1 j.2).2
      · simpa [ν, c, EuclideanSpace.inner_single_right, inner_neg_right, neg_lt] using
          (h j.1 j.2).1
    · have h1 := h (Sum.inr ⟨j, hj⟩); have h2 := h (Sum.inl ⟨j, hj⟩)
      simp only [ν, c, Sum.elim_inr, Sum.elim_inl, inner_neg_right,
        EuclideanSpace.inner_single_right, one_mul, neg_lt] at h1 h2
      exact ⟨h1, h2⟩
  have hι_ne : Nonempty ι := ⟨Sum.inl ⟨⟨1, hd⟩, by simp [i₀, Fin.ext_iff]⟩⟩
  have hν : ∀ i, ‖ν i‖ = 1 := by rintro (j | j) <;> simp [ν]
  have hdist : Pairwise fun i j ↦ ν i ≠ ν j := by
    rintro (j | j) (k | k) hab heq
    · have hjk : j ≠ k := fun h ↦ hab (congrArg Sum.inl h)
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v j.1) heq
      simp [ν, show j.1 ≠ k.1 from fun h ↦ hjk (Subtype.ext h)] at h1
    · have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v j.1) heq
      by_cases hjk : j.1 = k.1 <;> simp [ν, hjk] at h1; norm_num at h1
    · have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v j.1) heq
      by_cases hjk : j.1 = k.1 <;> simp [ν, hjk] at h1; norm_num at h1
    · have hjk : j ≠ k := fun h ↦ hab (congrArg Sum.inr h)
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v j.1) heq
      simp [ν, show j.1 ≠ k.1 from fun h ↦ hjk (Subtype.ext h)] at h1
  have hD_open : IsOpen D := hD_eq ▸ TauCeti.isOpen_openPolyhedron ν c
  have hD_conv : Convex ℝ D := hD_eq ▸ TauCeti.convex_openPolyhedron ν c
  have hD_conn : IsConnected D := ⟨⟨0, fun j _ ↦ by simp⟩, hD_conv.isPreconnected⟩
  have hD_unbdd : ¬ Bornology.IsBounded D := by
    intro hbdd; obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hbdd
    let v : EuclideanSpace ℝ (Fin d) := (max R 0 + 1) • EuclideanSpace.single i₀ 1
    have hv_ball : ‖v‖ ≤ R := by simpa [mem_closedBall] using hR (fun j hj ↦ by simp [v, hj])
    have hv_norm : ‖v‖ = max R 0 + 1 := by
      simp [v, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ max R 0 + 1)]
    linarith [le_max_left R 0]
  have hg_cd : ContDiff ℝ 1 g :=
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) i₀).contDiff.of_le le_top).arctan
  have hgrad_eq : ∀ u : EuclideanSpace ℝ (Fin d),
      gradient g u = (1 + (u i₀) ^ 2)⁻¹ • EuclideanSpace.single i₀ (1 : ℝ) :=
    fun u ↦ (hasGradientAt_arctan_coord i₀ u).gradient
  let f : Fin d → ℝ → ℝ :=
    fun j t ↦ if j = i₀ then (1 + t ^ 2)⁻¹ else (Ioo (-1 : ℝ) 1).indicator (fun _ ↦ 1) t
  have hf_int : ∀ j : Fin d, Integrable (f j) volume := fun j ↦ by
    by_cases hj : j = i₀
    · simp only [f, hj, ↓reduceIte]; exact integrable_inv_one_add_sq
    · simp only [f, hj, ↓reduceIte]
      exact (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := (1 : ℝ))).integrable_indicator
        measurableSet_Ioo
  have hprod_int : Integrable (fun u : Fin d → ℝ ↦ ∏ j : Fin d, f j (u j)) volume :=
    Integrable.fintype_prod hf_int
  let Dpi : Set (Fin d → ℝ) := {u | ∀ j ≠ i₀, |u j| < 1}
  have hind_eq : ∀ u : Fin d → ℝ,
      Dpi.indicator (fun v ↦ (1 + (v i₀) ^ 2)⁻¹) u = ∏ j : Fin d, f j (u j) := fun u ↦ by
    rw [Fintype.prod_eq_mul_prod_subtype_ne (fun j ↦ f j (u j)) i₀]
    rw [show f i₀ (u i₀) = (1 + (u i₀) ^ 2)⁻¹ by simp [f]]
    by_cases hu : u ∈ Dpi
    · rw [indicator_of_mem hu]
      have hprod1 : ∏ j : {j : Fin d // j ≠ i₀}, f j.1 (u j.1) = 1 :=
        Finset.prod_eq_one fun j _ ↦ by
          have hmem : u j.1 ∈ Ioo (-1 : ℝ) 1 := abs_lt.mp (hu j.1 j.2); simp [f, j.2, hmem]
      rw [hprod1, mul_one]
    · rw [indicator_of_notMem hu]
      have hu' : ¬∀ j ≠ i₀, |u j| < 1 := hu; push Not at hu'; obtain ⟨k, hk, hkle⟩ := hu'
      have hnot : u k ∉ Ioo (-1 : ℝ) 1 := fun hmem ↦ not_lt.mpr hkle (abs_lt.mpr hmem)
      have hk0 : f k (u k) = 0 := by simp [f, hk, hnot]
      rw [Finset.prod_eq_zero (Finset.mem_univ ⟨k, hk⟩) hk0, mul_zero]
  let e : EuclideanSpace ℝ (Fin d) ≃ᵐ (Fin d → ℝ) := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have hmp : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  have he_coord : ∀ (u : EuclideanSpace ℝ (Fin d)) (j : Fin d), e u j = u j := fun _ _ ↦ rfl
  have hcomp : D.indicator (fun u : EuclideanSpace ℝ (Fin d) ↦ (1 + (u i₀) ^ 2)⁻¹) =
      (fun u : Fin d → ℝ ↦ ∏ j : Fin d, f j (u j)) ∘ e := by
    ext u; rw [Function.comp_apply, ← hind_eq (e u)]
    by_cases hu : u ∈ D
    · rw [indicator_of_mem hu, indicator_of_mem (fun j hj ↦ by simpa [he_coord] using hu j hj),
        he_coord]
    · rw [indicator_of_notMem hu,
        indicator_of_notMem (fun hmem ↦ hu fun j hj ↦ by simpa [he_coord] using hmem j hj)]
  have hscalar_int : IntegrableOn (fun u : EuclideanSpace ℝ (Fin d) ↦ (1 + (u i₀) ^ 2)⁻¹) D
      volume := by
    rw [← integrable_indicator_iff hD_open.measurableSet, hcomp]
    exact (hmp.integrable_comp_emb e.measurableEmbedding).mpr hprod_int
  have hscalar_val : ∫ u in D, (1 + (u i₀) ^ 2)⁻¹ = (2 : ℝ) ^ (d - 1) * Real.pi := by
    rw [← integral_indicator hD_open.measurableSet, hcomp]
    change (∫ u, (fun v : Fin d → ℝ ↦ ∏ j, f j (v j)) (e u)) = _
    rw [hmp.integral_comp' (fun v : Fin d → ℝ ↦ ∏ j, f j (v j)),
      integral_fintype_prod_volume_eq_prod,
      Fintype.prod_eq_mul_prod_subtype_ne (fun j ↦ ∫ t : ℝ, f j t) i₀]
    have hi₀ : ∫ t : ℝ, f i₀ t = Real.pi := by
      simp only [f, ↓reduceIte, integral_univ_inv_one_add_sq]
    have hother : ∀ j : {j : Fin d // j ≠ i₀}, ∫ t : ℝ, f j.1 t = 2 := fun j ↦ by
      simp only [f, j.2, ↓reduceIte, integral_indicator measurableSet_Ioo, setIntegral_const,
        Real.volume_real_Ioo_of_le (by norm_num : (-1 : ℝ) ≤ 1), smul_eq_mul, mul_one]; norm_num
    have hcard : Fintype.card {j : Fin d // j ≠ i₀} = d - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin]; simp
    rw [hi₀]; simp_rw [hother, Finset.prod_const, Finset.card_univ, hcard]; ring
  have hfn : gradient g = fun u ↦ (1 + (u i₀) ^ 2)⁻¹ • EuclideanSpace.single i₀ (1 : ℝ) :=
    funext hgrad_eq
  have hgrad_int : IntegrableOn (gradient g) D volume := by
    rw [hfn]; exact hscalar_int.smul_const (EuclideanSpace.single i₀ (1 : ℝ))
  have hgrad_val :
      ∫ u in D, gradient g u = ((2 : ℝ) ^ (d - 1) * Real.pi) • EuclideanSpace.single i₀ 1 := by
    rw [hfn, integral_smul_const, hscalar_val]
  have hcoord_pos : 0 < (∫ u in D, gradient g u) i₀ := by
    rw [hgrad_val, PiLp.smul_apply, smul_eq_mul,
      show (EuclideanSpace.single i₀ (1 : ℝ)) i₀ = 1 by simp, mul_one]; positivity
  have hfacet : ∀ i : ι, (∀ ζ ∈ TauCeti.polyhedronFacet ν c i, (g ζ • ν i) i₀ = 0) ∧
      IntegrableOn (fun ζ ↦ (g ζ • ν i) i₀) (TauCeti.polyhedronFacet ν c i) μHE[d - 1] ∧
      ∫ ζ in TauCeti.polyhedronFacet ν c i, (g ζ • ν i) i₀ ∂μHE[d - 1] = 0 := fun i ↦ by
    have hν0 : ν i i₀ = 0 := by rcases i with j | j <;> simp [ν, j.2.symm]
    have hzero : ∀ ζ, (g ζ • ν i) i₀ = 0 := fun ζ ↦ by simp [PiLp.smul_apply, hν0]
    refine ⟨fun ζ _ ↦ hzero ζ, ?_, ?_⟩
    · simp_rw [hzero]; exact integrableOn_zero
    · simp_rw [hzero]; exact integral_zero _ _
  have hne : (∫ u in D, gradient g u) i₀ ≠
      ∑ i : ι, ∫ ζ in TauCeti.polyhedronFacet ν c i, (g ζ • ν i) i₀ ∂μHE[d - 1] := by
    have hrhs0 :
        ∑ i : ι, ∫ ζ in TauCeti.polyhedronFacet ν c i, (g ζ • ν i) i₀ ∂μHE[d - 1] = 0 :=
      Finset.sum_eq_zero fun i _ ↦ (hfacet i).2.2
    linarith
  exact ⟨hD_eq, hι_ne, hν, hdist, hD_open, hD_conn, hD_unbdd, hg_cd, hgrad_int, hgrad_val,
    hcoord_pos, hfacet, hne⟩

/-- Complement to `thm_ipp_unbounded_counterexample` on `D = Set.univ` (`frontier D = ∅`):
for every `d ≥ 1`, `g u = Real.arctan (u 0) * ∏ j ∈ Finset.univ.erase 0, Real.exp (-(u j) ^ 2)`
is `C¹`, has integrable `0`-th partial derivative on `Set.univ` with positive integral
`Real.pi * (Real.sqrt Real.pi) ^ (d - 1)` while the boundary integral over `frontier Set.univ = ∅`
is `0` (and for `d = 1`, the full gradient vector is integrable on `Set.univ`). -/
theorem thm_ipp_univ_counterexample (hd : 0 < d) :
    let i₀ : Fin d := ⟨0, hd⟩
    let D : Set (EuclideanSpace ℝ (Fin d)) := Set.univ
    let g : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun u ↦ Real.arctan (u i₀) * ∏ j ∈ Finset.univ.erase i₀, Real.exp (-(u j) ^ 2)
    IsOpen D ∧ IsConnected D ∧ frontier D = ∅ ∧ ContDiff ℝ 1 g ∧
      IntegrableOn (fun u ↦ gradient g u i₀) D volume ∧
      ∫ u in D, gradient g u i₀ = Real.pi * (Real.sqrt Real.pi) ^ (d - 1) ∧
      0 < ∫ u in D, gradient g u i₀ ∧
      IntegrableOn (fun ζ ↦ g ζ • (0 : EuclideanSpace ℝ (Fin d))) (frontier D) μHE[d - 1] ∧
      ∫ ζ in frontier D, g ζ • (0 : EuclideanSpace ℝ (Fin d)) ∂μHE[d - 1] = 0 := by
  intro i₀ D g
  have hg_cd : ContDiff ℝ 1 g := by
    have hcoord : ∀ j : Fin d, ContDiff ℝ 1 (fun u : EuclideanSpace ℝ (Fin d) ↦ u j) :=
      fun j ↦ (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) j).contDiff.of_le le_top
    exact (hcoord i₀).arctan.mul (contDiff_prod fun j _ ↦ ((hcoord j).pow 2).neg.exp)
  have hgrad_coord : ∀ u : EuclideanSpace ℝ (Fin d),
      gradient g u i₀ =
        (1 + (u i₀) ^ 2)⁻¹ * ∏ j ∈ Finset.univ.erase i₀, Real.exp (-(u j) ^ 2) := by
    intro u; let C : ℝ := ∏ j ∈ Finset.univ.erase i₀, Real.exp (-(u j) ^ 2)
    let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ u + t • EuclideanSpace.single i₀ 1
    have hγ : HasDerivAt γ (EuclideanSpace.single i₀ 1) 0 := by
      simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const
        (EuclideanSpace.single i₀ (1 : ℝ))).const_add u
    have hcomp : HasDerivAt (g ∘ γ) (fderiv ℝ g u (EuclideanSpace.single i₀ 1)) 0 := by
      have hfd : HasFDerivAt g (fderiv ℝ g u) (γ 0) := by
        simpa [γ] using (hg_cd.differentiable one_ne_zero u).hasFDerivAt
      exact hfd.comp_hasDerivAt 0 hγ
    have hformula : (g ∘ γ) = fun t ↦ Real.arctan (u i₀ + t) * C := by
      ext t
      have hprod : ∏ j ∈ Finset.univ.erase i₀, Real.exp (-(γ t j) ^ 2) = C :=
        Finset.prod_congr rfl fun j hj ↦ by simp [γ, Finset.ne_of_mem_erase hj]
      simp only [Function.comp_apply, g, hprod, C]; congr 2; simp [γ]
    have hderiv_at : HasDerivAt (fun t : ℝ ↦ Real.arctan (u i₀ + t) * C)
        ((1 + (u i₀) ^ 2)⁻¹ * C) 0 := by
      have ha : HasDerivAt Real.arctan (1 + (u i₀ + 0) ^ 2)⁻¹ (u i₀ + 0) := by
        simpa [one_div] using Real.hasDerivAt_arctan (u i₀ + 0)
      have hc := ha.comp 0 ((hasDerivAt_id (0 : ℝ)).const_add (u i₀))
      have h1 : HasDerivAt (fun t : ℝ ↦ Real.arctan (u i₀ + t)) (1 + (u i₀) ^ 2)⁻¹ 0 := by
        simpa [Function.comp_def] using hc
      exact h1.mul_const C
    rw [hformula] at hcomp
    have h1 : ⟪gradient g u, EuclideanSpace.single i₀ (1 : ℝ)⟫ =
        fderiv ℝ g u (EuclideanSpace.single i₀ 1) := inner_gradient_left
    simp only [EuclideanSpace.inner_single_right, one_mul, conj_trivial] at h1
    exact h1.trans (hcomp.unique hderiv_at)
  let f : Fin d → ℝ → ℝ := fun j t ↦ if j = i₀ then (1 + t ^ 2)⁻¹ else Real.exp (-t ^ 2)
  have hf_int : ∀ j : Fin d, Integrable (f j) volume := fun j ↦ by
    by_cases hj : j = i₀
    · simp only [f, hj, ↓reduceIte]; exact integrable_inv_one_add_sq
    · simp only [f, hj, ↓reduceIte]; simpa using integrable_exp_neg_mul_sq zero_lt_one
  have hprod_int : Integrable (fun u : Fin d → ℝ ↦ ∏ j : Fin d, f j (u j)) volume :=
    Integrable.fintype_prod hf_int
  let e : EuclideanSpace ℝ (Fin d) ≃ᵐ (Fin d → ℝ) := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have hmp : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  have he_coord : ∀ (u : EuclideanSpace ℝ (Fin d)) (j : Fin d), e u j = u j := fun _ _ ↦ rfl
  have hfn_eq : (fun u : EuclideanSpace ℝ (Fin d) ↦ gradient g u i₀) =
      (fun u : Fin d → ℝ ↦ ∏ j : Fin d, f j (u j)) ∘ e := by
    ext u; rw [Function.comp_apply, hgrad_coord,
      Fintype.prod_eq_mul_prod_subtype_ne (fun j ↦ f j (e u j)) i₀,
      show f i₀ (e u i₀) = (1 + (u i₀) ^ 2)⁻¹ by simp [f, he_coord]]
    congr 1; rw [Finset.prod_subtype (p := fun j ↦ j ≠ i₀) (Finset.univ.erase i₀) (by simp)]
    exact Finset.prod_congr rfl fun j _ ↦ by simp [f, j.2, he_coord]
  have hint : IntegrableOn (fun u ↦ gradient g u i₀) D volume := by
    rw [IntegrableOn, Measure.restrict_univ, hfn_eq]
    exact (hmp.integrable_comp_emb e.measurableEmbedding).mpr hprod_int
  have hval : ∫ u in D, gradient g u i₀ = Real.pi * (Real.sqrt Real.pi) ^ (d - 1) := by
    rw [Measure.restrict_univ, hfn_eq]
    change (∫ u, (fun v : Fin d → ℝ ↦ ∏ j, f j (v j)) (e u)) = _
    rw [hmp.integral_comp' (fun v : Fin d → ℝ ↦ ∏ j, f j (v j)),
      integral_fintype_prod_volume_eq_prod,
      Fintype.prod_eq_mul_prod_subtype_ne (fun j ↦ ∫ t : ℝ, f j t) i₀]
    have hi₀ : ∫ t : ℝ, f i₀ t = Real.pi := by
      simp only [f, ↓reduceIte, integral_univ_inv_one_add_sq]
    have hother : ∀ j : {j : Fin d // j ≠ i₀}, ∫ t : ℝ, f j.1 t = Real.sqrt Real.pi := fun j ↦ by
      simp only [f, j.2, ↓reduceIte]; simpa using integral_gaussian (1 : ℝ)
    have hcard : Fintype.card {j : Fin d // j ≠ i₀} = d - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin]; simp
    rw [hi₀]; simp_rw [hother, Finset.prod_const, Finset.card_univ, hcard]
  refine ⟨isOpen_univ, isConnected_univ, frontier_univ, hg_cd, hint, hval, ?_,
    by rw [frontier_univ]; exact integrableOn_empty, by simp⟩
  rw [hval]; positivity

/-- Smooth bounded repair of `thm:ipp` (`neurips_submission.tex:777`) on any compact smooth-boundary
domain `Ω ⊆ ℝ^d` (`2 ≤ d`) and any `g` that is `C¹` on an open neighborhood `W` of `Ω`:
`∫ u in Ω, gradient g u = ∫ ζ in frontier Ω, g ζ • boundaryOutwardUnitNormal Ω ζ ∂surfaceMeasure Ω`.
-/
theorem thm_ipp_smooth_bounded (hd : 2 ≤ d)
    {Ω W : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsCompactSmoothDomain Ω)
    (hW : IsOpen W) (hsub : Ω ⊆ W) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContDiffOn ℝ 1 g W) :
    ∫ u in Ω, gradient g u =
      ∫ ζ in frontier Ω,
        g ζ • TauCeti.PDE.boundaryOutwardUnitNormal Ω ζ ∂TauCeti.PDE.surfaceMeasure Ω := by
  have hint_grad : IntegrableOn (gradient g) Ω volume := by
    have hcont : ContinuousOn (gradient g) W := by
      have hfd : ContinuousOn (fderiv ℝ g) W := hg.continuousOn_fderiv_of_isOpen hW le_rfl
      have hgrad_eq : gradient g =
          fun x ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm (fderiv ℝ g x) := by
        ext x i; rfl
      rw [hgrad_eq]
      exact (InnerProductSpace.toDual ℝ
        (EuclideanSpace ℝ (Fin d))).symm.continuous.comp_continuousOn hfd
    exact (hcont.mono hsub).integrableOn_compact hΩ.isCompact
  have hint_bdry : Integrable
      (fun ζ ↦ g ζ • TauCeti.PDE.boundaryOutwardUnitNormal Ω ζ)
      (TauCeti.PDE.surfaceMeasure Ω) := by
    have : IsFiniteMeasure (TauCeti.PDE.surfaceMeasure Ω) := by
      rw [← hΩ.surfaceMeasure_interior]
      exact TauCeti.PDE.isFiniteMeasure_surfaceMeasure hd hΩ.isSmoothBoundedDomain_interior
    obtain ⟨N, hN_cd, _, _, hN_eq⟩ :=
      TauCeti.PDE.exists_smoothOutwardNormalExtension hd hΩ.isSmoothBoundedDomain_interior
    have hae : (fun ζ ↦ g ζ • TauCeti.PDE.boundaryOutwardUnitNormal Ω ζ) =ᵐ[
        TauCeti.PDE.surfaceMeasure Ω] fun ζ ↦ g ζ • N ζ := by
      rw [← hΩ.surfaceMeasure_interior]
      filter_upwards [TauCeti.PDE.ae_surfaceMeasure_frontier (interior Ω)] with ζ hζ
      rw [hN_eq ζ hζ]
    have hg_cont : ContinuousOn g (frontier Ω) :=
      hg.continuousOn.mono (hΩ.frontier_subset.trans hsub)
    obtain ⟨M, hM⟩ := (hΩ.isCompact.of_isClosed_subset isClosed_frontier
      hΩ.frontier_subset).exists_bound_of_continuousOn hg_cont
    have hmeas_gN : AEStronglyMeasurable (fun ζ ↦ g ζ • N ζ) (TauCeti.PDE.surfaceMeasure Ω) := by
      rw [TauCeti.PDE.surfaceMeasure_def]
      exact (hg_cont.smul hN_cd.continuous.continuousOn).aestronglyMeasurable
        isClosed_frontier.measurableSet
    refine Integrable.mono' (integrable_const M) (hmeas_gN.congr hae.symm) ?_
    have hmem : ∀ᵐ ζ ∂TauCeti.PDE.surfaceMeasure Ω, ζ ∈ frontier Ω := by
      rw [← hΩ.surfaceMeasure_interior, ← hΩ.frontier_interior]
      exact TauCeti.PDE.ae_surfaceMeasure_frontier (interior Ω)
    filter_upwards [hmem] with ζ hζ
    have hnu : ‖TauCeti.PDE.boundaryOutwardUnitNormal Ω ζ‖ = 1 :=
      TauCeti.PDE.norm_boundaryOutwardUnitNormal hd hΩ.isSmoothBoundedDomain_interior
        (hΩ.frontier_interior.symm ▸ hζ)
    rw [norm_smul, hnu, mul_one]; exact hM ζ hζ
  ext j
  have hFj_cd : ContDiffOn ℝ 1
      (fun x : EuclideanSpace ℝ (Fin d) ↦ g x • EuclideanSpace.single j (1 : ℝ)) W :=
    hg.smul contDiffOn_const
  have hgg := TauCeti.PDE.gaussGreen_outward hd hΩ hW hsub hFj_cd
  have hlhs : ∫ x in Ω,
      TauCeti.PDE.divVec (fun y ↦ g y • EuclideanSpace.single j (1 : ℝ)) x =
      (∫ u in Ω, gradient g u) j := by
    have hcomm := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) j).integral_comp_comm hint_grad
    change ∫ x in Ω, _ = (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) j) (∫ u in Ω, gradient g u)
    rw [← hcomm]; refine setIntegral_congr_fun hΩ.isClosed.measurableSet fun x hx ↦ ?_
    have hdx : DifferentiableAt ℝ g x :=
      hg.differentiableOn one_ne_zero |>.differentiableAt (hW.mem_nhds (hsub hx))
    have hdiv0 : TauCeti.PDE.divVec (fun _ ↦ EuclideanSpace.single j (1 : ℝ)) x = 0 := by
      rw [TauCeti.PDE.divVec_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin d) ℝ)]; simp
    rw [TauCeti.PDE.divVec_smul_fun hdx (differentiableAt_const _), hdiv0, mul_zero, add_zero]
    simp only [EuclideanSpace.inner_single_right, one_mul, conj_trivial, PiLp.proj_apply]
  have hrhs : ∫ x, ⟪g x • EuclideanSpace.single j (1 : ℝ),
        TauCeti.PDE.boundaryOutwardUnitNormal Ω x⟫ ∂TauCeti.PDE.surfaceMeasure Ω =
      (∫ ζ in frontier Ω, g ζ • TauCeti.PDE.boundaryOutwardUnitNormal Ω ζ
        ∂TauCeti.PDE.surfaceMeasure Ω) j := by
    have hres : (TauCeti.PDE.surfaceMeasure Ω).restrict (frontier Ω) =
        TauCeti.PDE.surfaceMeasure Ω := by
      rw [TauCeti.PDE.surfaceMeasure_def, Measure.restrict_restrict isClosed_frontier.measurableSet,
        Set.inter_self]
    have hcomm := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) j).integral_comp_comm hint_bdry
    change _ = (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) j)
      (∫ ζ in frontier Ω, g ζ • TauCeti.PDE.boundaryOutwardUnitNormal Ω ζ
        ∂TauCeti.PDE.surfaceMeasure Ω)
    rw [hres, ← hcomm]; refine integral_congr_ae (Eventually.of_forall fun ζ ↦ ?_)
    dsimp only; rw [real_inner_smul_left, EuclideanSpace.inner_single_left, map_one, one_mul,
      PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul]
  rw [← hlhs, hgg, hrhs]

/-! ### Section 2: Polyhedral Stratification of $B_1^d$ and Surface Measure Coincidence -/

/-- Outward unit normal vector `(Real.sqrt d)⁻¹ • σ` to the `σ`-orthant facet of $B_1^d$. -/
noncomputable def l1PolyNormal (d : ℕ) (σ : Fin d → Bool) : EuclideanSpace ℝ (Fin d) :=
  (Real.sqrt d)⁻¹ • orthantSign σ (WithLp.toLp 2 fun _ ↦ (1 : ℝ))

theorem l1PolyNormal_def (d : ℕ) (σ : Fin d → Bool) :
    l1PolyNormal d σ = (Real.sqrt d)⁻¹ • orthantSign σ (WithLp.toLp 2 fun _ ↦ (1 : ℝ)) := by
  rfl

@[simp]
theorem l1PolyNormal_apply (d : ℕ) (σ : Fin d → Bool) (i : Fin d) :
    l1PolyNormal d σ i = (Real.sqrt d)⁻¹ * if σ i then (1 : ℝ) else -1 := by
  simp [l1PolyNormal, orthantSign_apply]

/-- Half-space threshold `(Real.sqrt d)⁻¹` for the polyhedral presentation of $B_1^d$. -/
noncomputable def l1PolyThreshold (d : ℕ) : (Fin d → Bool) → ℝ :=
  fun _ ↦ (Real.sqrt d)⁻¹

theorem l1PolyThreshold_def (d : ℕ) :
    l1PolyThreshold d = fun _ ↦ (Real.sqrt d)⁻¹ := by
  rfl

@[simp]
theorem l1PolyThreshold_apply (d : ℕ) (σ : Fin d → Bool) :
    l1PolyThreshold d σ = (Real.sqrt d)⁻¹ := by
  rfl

theorem norm_l1PolyNormal (hd : 0 < d) (σ : Fin d → Bool) :
    ‖l1PolyNormal d σ‖ = 1 := by
  have hsqrt : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  have hnorm : ‖orthantSign σ (WithLp.toLp 2 fun _ ↦ (1 : ℝ))‖ = Real.sqrt d := by
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin d, ‖orthantSign σ (WithLp.toLp 2 fun _ ↦ (1 : ℝ)) i‖ ^ 2 = d := by
      calc
        ∑ i : Fin d, ‖orthantSign σ (WithLp.toLp 2 fun _ ↦ (1 : ℝ)) i‖ ^ 2
            = ∑ _i : Fin d, (1 : ℝ) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              cases h : σ i <;> simp [orthantSign_apply, h]
        _ = d := by simp
    rw [hsum]
  rw [l1PolyNormal, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsqrt.le), hnorm,
    inv_mul_cancel₀ hsqrt.ne']

theorem pairwise_ne_l1PolyNormal (hd : 0 < d) :
    Pairwise fun σ τ : Fin d → Bool ↦ l1PolyNormal d σ ≠ l1PolyNormal d τ := by
  intro σ τ hne heq
  have hsqrt : (Real.sqrt d)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)).ne'
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) heq
  simp only [l1PolyNormal_apply] at h1
  have h2 := mul_left_cancel₀ hsqrt h1
  cases hσ : σ i <;> cases hτ : τ i <;> simp_all <;> norm_num at h2

private theorem inner_l1PolyNormal (x : EuclideanSpace ℝ (Fin d)) (σ : Fin d → Bool) :
    ⟪x, l1PolyNormal d σ⟫ =
      (Real.sqrt d)⁻¹ * ∑ i : Fin d, (if σ i then (1 : ℝ) else -1) * x i := by
  rw [l1PolyNormal, real_inner_smul_right]
  congr 1
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, orthantSign_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

theorem l1OpenBall_eq_openPolyhedron (hd : 0 < d) :
    l1OpenBall d = TauCeti.openPolyhedron (l1PolyNormal d) (l1PolyThreshold d) := by
  have hinv : 0 < (Real.sqrt d)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd))
  ext x
  simp only [mem_l1OpenBall_iff, Convex.lpNorm_one_eq, TauCeti.mem_openPolyhedron_iff,
    inner_l1PolyNormal, l1PolyThreshold_apply, mul_lt_iff_lt_one_right hinv]
  constructor
  · intro hx σ
    calc
      ∑ i : Fin d, (if σ i then (1 : ℝ) else -1) * x i ≤ ∑ i : Fin d, |x i| := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        cases σ i <;> simp [neg_le_abs, le_abs_self]
      _ < 1 := hx
  · intro hx
    let σ : Fin d → Bool := fun i ↦ decide (0 ≤ x i)
    have hsum : ∑ i : Fin d, |x i| = ∑ i : Fin d, (if σ i then (1 : ℝ) else -1) * x i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : 0 ≤ x i
      · simp [σ, hi, abs_of_nonneg hi]
      · simp [σ, hi, abs_of_neg (not_le.mp hi)]
    rw [hsum]
    exact hx σ

theorem l1Ball_one_eq_closedPolyhedron (hd : 0 < d) :
    Optimization.l1Ball (d := Fin d) 1 =
      TauCeti.closedPolyhedron (l1PolyNormal d) (l1PolyThreshold d) := by
  have hinv : 0 < (Real.sqrt d)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd))
  ext x
  simp only [Optimization.mem_l1Ball_iff, TauCeti.mem_closedPolyhedron_iff,
    inner_l1PolyNormal, l1PolyThreshold_apply, mul_le_iff_le_one_right hinv]
  constructor
  · intro hx σ
    calc
      ∑ i : Fin d, (if σ i then (1 : ℝ) else -1) * x i ≤ ∑ i : Fin d, |x i| := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        cases σ i <;> simp [neg_le_abs, le_abs_self]
      _ ≤ 1 := hx
  · intro hx
    let σ : Fin d → Bool := fun i ↦ decide (0 ≤ x i)
    have hsum : ∑ i : Fin d, |x i| = ∑ i : Fin d, (if σ i then (1 : ℝ) else -1) * x i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : 0 ≤ x i
      · simp [σ, hi, abs_of_nonneg hi]
      · simp [σ, hi, abs_of_neg (not_le.mp hi)]
    rw [hsum]
    exact hx σ

theorem frontier_l1OpenBall_eq_l1Sphere (hd : 0 < d) :
    frontier (l1OpenBall d) = l1Sphere d := by
  have hcl : closure (l1OpenBall d) = Optimization.l1Ball (d := Fin d) 1 := by
    rw [l1OpenBall_eq_openPolyhedron hd, l1Ball_one_eq_closedPolyhedron hd]
    exact TauCeti.closure_openPolyhedron_eq_closedPolyhedron
      ⟨0, l1OpenBall_eq_openPolyhedron hd ▸ zero_mem_l1OpenBall⟩
  rw [isOpen_l1OpenBall.frontier_eq, hcl]
  ext x
  simp only [Set.mem_sdiff, Optimization.mem_l1Ball_iff, ← Convex.lpNorm_one_eq,
    mem_l1OpenBall_iff, mem_l1Sphere_iff, not_lt]
  exact ⟨fun h ↦ le_antisymm h.1 h.2, fun h ↦ ⟨h.le, h.ge⟩⟩

/-- Polyhedral Gauss--Green integration by parts for any `C¹` function on a bounded open convex
polyhedron with pairwise distinct unit outer normals. -/
theorem thm_ipp_openPolyhedron {ι : Type*} [Fintype ι] {ν : ι → EuclideanSpace ℝ (Fin d)}
    (hν : ∀ i, ‖ν i‖ = 1) (hdist : Pairwise fun i j ↦ ν i ≠ ν j) (c : ι → ℝ)
    (hbdd : Bornology.IsBounded (TauCeti.openPolyhedron ν c))
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiff ℝ 1 g) :
    ∫ u in TauCeti.openPolyhedron ν c, gradient g u =
      ∑ i : ι, ∫ ζ in TauCeti.polyhedronFacet ν c i, g ζ • ν i ∂μHE[d - 1] := by
  have hint_grad : IntegrableOn (gradient g) (TauCeti.openPolyhedron ν c) volume := by
    have hgrad_cont : Continuous (gradient g) := by
      have hgrad_eq : gradient g =
          fun x ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm (fderiv ℝ g x) := by
        ext x i; rfl
      rw [hgrad_eq]
      exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
        (hg.continuous_fderiv one_ne_zero)
    exact (hgrad_cont.continuousOn.integrableOn_compact hbdd.isCompact_closure).mono_set
      subset_closure
  ext j
  have hcomm := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) j).integral_comp_comm hint_grad
  have hlhs : (∫ u in TauCeti.openPolyhedron ν c, gradient g u) j =
      ∫ u in TauCeti.openPolyhedron ν c, fderiv ℝ g u (EuclideanSpace.single j 1) := by
    change (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) j)
        (∫ u in TauCeti.openPolyhedron ν c, gradient g u) = _
    rw [← hcomm]
    refine setIntegral_congr_fun (TauCeti.isOpen_openPolyhedron ν c).measurableSet fun u _ ↦ ?_
    have h1 : ⟪gradient g u, EuclideanSpace.single j (1 : ℝ)⟫ =
        fderiv ℝ g u (EuclideanSpace.single j 1) := inner_gradient_left
    simp only [EuclideanSpace.inner_single_right, one_mul, conj_trivial] at h1
    exact h1
  have hgg := TauCeti.setIntegral_openPolyhedron_fderiv_apply hν hdist c hbdd hg
    (EuclideanSpace.single j 1)
  have hrhs : (∑ i : ι, ∫ ζ in TauCeti.polyhedronFacet ν c i, g ζ • ν i ∂μHE[d - 1]) j =
      ∑ i : ι, ⟪EuclideanSpace.single j (1 : ℝ), ν i⟫ *
        ∫ ζ in TauCeti.polyhedronFacet ν c i, g ζ
          ∂μHE[finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] := by
    change (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) j)
        (∑ i : ι, ∫ ζ in TauCeti.polyhedronFacet ν c i, g ζ • ν i ∂μHE[d - 1]) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_smul_const, finrank_euclideanSpace_fin]
    simp only [PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul,
      EuclideanSpace.inner_single_left, map_one, one_mul, mul_comm]
  rw [hlhs, hgg, hrhs]

private theorem mem_openPolyhedronFacet_l1_iff (hd : 0 < d) (σ : Fin d → Bool)
    (ζ : EuclideanSpace ℝ (Fin d)) :
    ζ ∈ TauCeti.openPolyhedronFacet (l1PolyNormal d) (l1PolyThreshold d) σ ↔
      (∀ i : Fin d, 0 < (if σ i then (1 : ℝ) else -1) * ζ i) ∧
        ∑ i : Fin d, (if σ i then (1 : ℝ) else -1) * ζ i = 1 := by
  have hne : (TauCeti.openPolyhedron (l1PolyNormal d) (l1PolyThreshold d)).Nonempty :=
    ⟨0, l1OpenBall_eq_openPolyhedron hd ▸ zero_mem_l1OpenBall⟩
  have hinv : 0 < (Real.sqrt d)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd))
  rw [TauCeti.openPolyhedronFacet_eq_of_nonempty hne σ, mem_ofPred_eq]
  simp only [inner_l1PolyNormal, l1PolyThreshold_apply, mul_lt_iff_lt_one_right hinv]
  have heq1 : (Real.sqrt d)⁻¹ * ∑ i : Fin d, (if σ i then (1 : ℝ) else -1) * ζ i =
      (Real.sqrt d)⁻¹ ↔ ∑ i : Fin d, (if σ i then (1 : ℝ) else -1) * ζ i = 1 := by
    constructor
    · intro h
      have h1 : (Real.sqrt d)⁻¹ * ∑ i : Fin d, (if σ i then (1 : ℝ) else -1) * ζ i =
          (Real.sqrt d)⁻¹ * 1 := by simpa using h
      exact mul_left_cancel₀ hinv.ne' h1
    · intro h; rw [h, mul_one]
  rw [heq1]
  constructor
  · rintro ⟨hsum, hlt⟩
    refine ⟨fun i ↦ ?_, hsum⟩
    let τ : Fin d → Bool := Function.update σ i (!(σ i))
    have hτ_ne : τ ≠ σ := by
      intro h
      have hi := congrFun h i
      cases hσ : σ i <;> simp [τ, hσ] at hi
    have hτ' : ∑ j : Fin d, (if τ j then (1 : ℝ) else -1) * ζ j <
        ∑ j : Fin d, (if σ j then (1 : ℝ) else -1) * ζ j :=
      (hlt τ hτ_ne).trans_eq hsum.symm
    rw [Fintype.sum_eq_add_sum_subtype_ne _ i,
      Fintype.sum_eq_add_sum_subtype_ne (fun j ↦ (if σ j then (1 : ℝ) else -1) * ζ j) i] at hτ'
    have hrest : ∑ j : {j : Fin d // j ≠ i}, (if τ j.1 then (1 : ℝ) else -1) * ζ j.1 =
        ∑ j : {j : Fin d // j ≠ i}, (if σ j.1 then (1 : ℝ) else -1) * ζ j.1 :=
      Finset.sum_congr rfl fun j _ ↦ by simp [τ, j.2]
    rw [hrest] at hτ'
    have hneg : (if τ i then (1 : ℝ) else -1) * ζ i = -((if σ i then (1 : ℝ) else -1) * ζ i) := by
      cases hσ : σ i <;> simp [τ, hσ]
    linarith
  · rintro ⟨hpos, hsum⟩
    refine ⟨hsum, fun τ hτ ↦ ?_⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hτ
    calc
      ∑ j : Fin d, (if τ j then (1 : ℝ) else -1) * ζ j
          < ∑ j : Fin d, (if σ j then (1 : ℝ) else -1) * ζ j := by
            refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨i, Finset.mem_univ i, ?_⟩
            · by_cases hj : τ j = σ j
              · simp [hj]
              · have hneg : (if τ j then (1 : ℝ) else -1) * ζ j =
                    -((if σ j then (1 : ℝ) else -1) * ζ j) := by
                  cases hτj : τ j <;> cases hσj : σ j <;> simp_all
                linarith [hpos j]
            · have hneg : (if τ i then (1 : ℝ) else -1) * ζ i =
                  -((if σ i then (1 : ℝ) else -1) * ζ i) := by
                cases hτi : τ i <;> cases hσi : σ i <;> simp_all
              linarith [hpos i]
      _ = 1 := hsum

private theorem signVec_eq_of_mem_openPolyhedronFacet_l1 (hd : 0 < d) {σ : Fin d → Bool}
    {ζ : EuclideanSpace ℝ (Fin d)}
    (hζ : ζ ∈ TauCeti.openPolyhedronFacet (l1PolyNormal d) (l1PolyThreshold d) σ) :
    signVec ζ = orthantSign σ (WithLp.toLp 2 fun _ ↦ (1 : ℝ)) := by
  obtain ⟨hpos, _⟩ := (mem_openPolyhedronFacet_l1_iff hd σ ζ).mp hζ
  ext i
  have hi := hpos i
  cases hσ : σ i
  · simp only [hσ, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul, neg_pos] at hi
    rw [signVec_apply, signReal_of_neg hi, orthantSign_apply, hσ]
    simp
  · simp only [hσ, ↓reduceIte, one_mul] at hi
    rw [signVec_apply, signReal_of_nonneg hi.le, orthantSign_apply, hσ]
    simp

private theorem measurableSet_openPolyhedronFacet {ι : Type*} [Finite ι]
    (ν : ι → EuclideanSpace ℝ (Fin d)) (c : ι → ℝ) (i : ι) :
    MeasurableSet (TauCeti.openPolyhedronFacet ν c i) := by
  have heq : TauCeti.openPolyhedronFacet ν c i =
      TauCeti.polyhedronFacet ν c i ∩ ⋂ j : {j : ι // j ≠ i}, {z | ⟪z, ν j.1⟫ < c j.1} := by
    ext z
    simp only [TauCeti.mem_openPolyhedronFacet_iff, Set.mem_inter_iff,
      TauCeti.mem_polyhedronFacet_iff, Set.mem_iInter, Set.mem_ofPred_eq, Subtype.forall, and_assoc]
  rw [heq]
  exact (TauCeti.measurableSet_polyhedronFacet ν c i).inter (MeasurableSet.iInter fun _ ↦
    (isOpen_lt (continuous_id.inner continuous_const) continuous_const).measurableSet)

private theorem iUnion_openPolyhedronFacet_l1_ae_eq_l1Sphere (hd : 0 < d) :
    (⋃ σ : Fin d → Bool,
      TauCeti.openPolyhedronFacet (l1PolyNormal d) (l1PolyThreshold d) σ) =ᵐ[μHE[d - 1]]
      l1Sphere d := by
  rw [ae_eq_set]
  have hsub : (⋃ σ : Fin d → Bool,
      TauCeti.openPolyhedronFacet (l1PolyNormal d) (l1PolyThreshold d) σ) ⊆ l1Sphere d := by
    intro ζ hζ
    obtain ⟨σ, hσ⟩ := Set.mem_iUnion.mp hζ
    exact frontier_l1OpenBall_eq_l1Sphere hd ▸ l1OpenBall_eq_openPolyhedron hd ▸ hσ.1
  have hdiff : l1Sphere d \
      (⋃ σ : Fin d → Bool, TauCeti.openPolyhedronFacet (l1PolyNormal d) (l1PolyThreshold d) σ) ⊆
      TauCeti.polyhedronRidgeLocus (l1PolyNormal d) (l1PolyThreshold d) := by
    intro ζ ⟨hζ1, hζ2⟩
    have hζ' : ζ ∈ (⋃ σ : Fin d → Bool,
          TauCeti.openPolyhedronFacet (l1PolyNormal d) (l1PolyThreshold d) σ) ∪
        TauCeti.polyhedronRidgeLocus (l1PolyNormal d) (l1PolyThreshold d) := by
      rwa [← TauCeti.frontier_openPolyhedron_eq_iUnion_openPolyhedronFacet_union_ridgeLocus,
        ← l1OpenBall_eq_openPolyhedron hd, frontier_l1OpenBall_eq_l1Sphere hd]
    exact hζ'.elim (fun h ↦ (hζ2 h).elim) id
  have hnull := TauCeti.euclideanHausdorffMeasure_polyhedronRidgeLocus_eq_zero
    (norm_l1PolyNormal hd) (pairwise_ne_l1PolyNormal hd) (l1PolyThreshold d)
  rw [finrank_euclideanSpace_fin] at hnull
  exact ⟨by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty], measure_mono_null hdiff hnull⟩

/-- Polyhedral Stokes' / integration-by-parts formula on $B_1^d$ for any `C¹` function `g`. -/
theorem thm_ipp_l1OpenBall_contDiff (hd : 0 < d) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContDiff ℝ 1 g) :
    ∫ u in l1OpenBall d, gradient g u =
      (Real.sqrt d)⁻¹ • ∫ ζ in l1Sphere d, g ζ • signVec ζ ∂μHE[d - 1] := by
  let ν := l1PolyNormal d
  let c := l1PolyThreshold d
  have hν : ∀ σ, ‖ν σ‖ = 1 := norm_l1PolyNormal hd
  have hdist : Pairwise fun σ τ ↦ ν σ ≠ ν τ := pairwise_ne_l1PolyNormal hd
  have hbdd : Bornology.IsBounded (TauCeti.openPolyhedron ν c) := by
    rw [← l1OpenBall_eq_openPolyhedron hd]
    exact isCompact_l1Ball_one.isBounded.subset l1OpenBall_subset_l1Ball_one
  have hpoly := thm_ipp_openPolyhedron hν hdist c hbdd hg
  rw [← l1OpenBall_eq_openPolyhedron hd] at hpoly
  have hfacet_int : ∀ σ : Fin d → Bool,
      IntegrableOn (fun ζ ↦ g ζ • signVec ζ) (TauCeti.openPolyhedronFacet ν c σ) μHE[d - 1] := by
    intro σ
    have hsub : TauCeti.openPolyhedronFacet ν c σ ⊆ TauCeti.polyhedronFacet ν c σ :=
      fun _ h ↦ ⟨h.1, h.2.1⟩
    have hfin : μHE[d - 1] (TauCeti.openPolyhedronFacet ν c σ) ≠ ⊤ := by
      have hlt : μHE[finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1]
          (TauCeti.polyhedronFacet ν c σ) < ⊤ :=
        TauCeti.euclideanHausdorffMeasure_polyhedronFacet_lt_top hν c hbdd σ
      rw [finrank_euclideanSpace_fin] at hlt
      exact ((measure_mono hsub).trans_lt hlt).ne
    have hm : AEStronglyMeasurable (fun ζ ↦ g ζ • signVec ζ) μHE[d - 1] :=
      (hg.continuous.measurable.smul measurable_signVec).aestronglyMeasurable
    obtain ⟨M, hM⟩ := isCompact_l1Sphere.exists_bound_of_continuousOn hg.continuous.continuousOn
    refine Measure.integrableOn_of_bounded hfin hm (M := M * Real.sqrt d)
      (ae_restrict_of_forall_mem (measurableSet_openPolyhedronFacet ν c σ) fun ζ hζ ↦ ?_)
    have hζ_sph : ζ ∈ l1Sphere d :=
      frontier_l1OpenBall_eq_l1Sphere hd ▸ l1OpenBall_eq_openPolyhedron hd ▸ hζ.1
    rw [norm_smul, norm_signVec]
    exact mul_le_mul_of_nonneg_right (hM ζ hζ_sph) (Real.sqrt_nonneg _)
  have hfacet_eq : ∀ σ : Fin d → Bool,
      ∫ ζ in TauCeti.polyhedronFacet ν c σ, g ζ • ν σ ∂μHE[d - 1] =
        (Real.sqrt d)⁻¹ •
          ∫ ζ in TauCeti.openPolyhedronFacet ν c σ, g ζ • signVec ζ ∂μHE[d - 1] := by
    intro σ
    have hsub : TauCeti.openPolyhedronFacet ν c σ ⊆ TauCeti.polyhedronFacet ν c σ :=
      fun _ h ↦ ⟨h.1, h.2.1⟩
    have hnull : μHE[d - 1] (TauCeti.polyhedronFacet ν c σ \ TauCeti.openPolyhedronFacet ν c σ) =
        0 := by
      have h := TauCeti.euclideanHausdorffMeasure_polyhedronFacet_diff_open_eq_zero hν hdist c σ
      rwa [finrank_euclideanSpace_fin] at h
    have hae : TauCeti.openPolyhedronFacet ν c σ =ᵐ[μHE[d - 1]] TauCeti.polyhedronFacet ν c σ := by
      rw [ae_eq_set]
      exact ⟨by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty], hnull⟩
    rw [← Measure.restrict_congr_set hae, ← integral_smul]
    refine setIntegral_congr_fun (measurableSet_openPolyhedronFacet ν c σ) fun ζ hζ ↦ ?_
    have hsv : ν σ = (Real.sqrt d)⁻¹ • signVec ζ := by
      rw [signVec_eq_of_mem_openPolyhedronFacet_l1 hd hζ]
      rfl
    rw [hsv, smul_comm]
  have hsum : ∑ σ : Fin d → Bool,
        ∫ ζ in TauCeti.openPolyhedronFacet ν c σ, g ζ • signVec ζ ∂μHE[d - 1] =
      ∫ ζ in l1Sphere d, g ζ • signVec ζ ∂μHE[d - 1] := by
    rw [← Measure.restrict_congr_set (iUnion_openPolyhedronFacet_l1_ae_eq_l1Sphere hd),
      Measure.restrict_iUnion (TauCeti.pairwise_disjoint_openPolyhedronFacet ν c)
        (measurableSet_openPolyhedronFacet ν c)]
    have hint_sum : Integrable (fun ζ ↦ g ζ • signVec ζ)
        (Measure.sum fun σ ↦ μHE[d - 1].restrict (TauCeti.openPolyhedronFacet ν c σ)) :=
      integrable_sum_measure hfacet_int (hasSum_fintype _).summable
    rw [integral_sum_measure hint_sum, tsum_fintype]
  rw [hpoly]
  simp_rw [hfacet_eq, ← Finset.smul_sum, hsum]

private noncomputable def l1FacetLin (d : ℕ) [NeZero d] :
    EuclideanSpace ℝ {i : Fin d // i ≠ 0} →ₗ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun u := WithLp.toLp 2 (fun i : Fin d ↦ if h : i = 0 then -∑ j, u j else u ⟨i, h⟩)
  map_add' u v := by
    ext i
    by_cases h : i = 0 <;> simp [h, Finset.sum_add_distrib, add_comm]
  map_smul' c u := by
    ext i
    by_cases h : i = 0 <;> simp [h, Finset.mul_sum]

private theorem normDet_l1FacetLin [NeZero d] :
    (l1FacetLin d).normDet = Real.sqrt d := by
  have hd : 0 < d := NeZero.pos d
  let b := EuclideanSpace.basisFun {i : Fin d // i ≠ 0} ℝ
  have hgram : Matrix.gram ℝ (fun j ↦ l1FacetLin d (b j)) =
      1 + Matrix.replicateCol Unit (1 : {i : Fin d // i ≠ 0} → ℝ) *
        Matrix.replicateRow Unit (1 : {i : Fin d // i ≠ 0} → ℝ) := by
    ext j k
    rw [Matrix.gram_apply, Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply]
    simp only [Matrix.replicateCol_apply, Matrix.replicateRow_apply, Pi.one_apply, mul_one,
      Finset.univ_unique, Finset.sum_singleton]
    rw [PiLp.inner_apply, Fintype.sum_eq_add_sum_subtype_ne _ (0 : Fin d)]
    have h0 : ∀ m : {i : Fin d // i ≠ 0}, (l1FacetLin d (b m)) 0 = -1 := fun m ↦ by
      simp [l1FacetLin, b, EuclideanSpace.basisFun_apply]
    have hother : ∀ (m : {i : Fin d // i ≠ 0}) (i : {i : Fin d // i ≠ 0}),
        (l1FacetLin d (b m)) i.1 = if i = m then 1 else 0 := fun m i ↦ by
      simp [l1FacetLin, b, EuclideanSpace.basisFun_apply, i.2, PiLp.single_apply]
    simp only [RCLike.inner_apply, conj_trivial, h0, hother]
    have hm1 : (-1 : ℝ) * -1 = 1 := by norm_num
    rw [hm1, add_comm]
    congr 1
    by_cases hjk : j = k
    · subst hjk
      simp [Finset.sum_ite_eq']
    · rw [ite_eq_right_iff.mpr fun h ↦ (hjk h).elim]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hik : i = k <;> simp [hik, Ne.symm hjk]
  have hsq : (l1FacetLin d).normDet ^ 2 = (d : ℝ) := by
    have h1 := LinearMap.normDet_sq_eq_det_gram (l1FacetLin d) b
    rw [hgram, Matrix.det_one_add_replicateCol_mul_replicateRow] at h1
    simp only [dotProduct, Pi.one_apply, mul_one, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul] at h1
    have hcard : Fintype.card {i : Fin d // i ≠ 0} = d - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin]
      simp
    rw [hcard] at h1
    have hd_real : (1 : ℝ) + ((d - 1 : ℕ) : ℝ) = (d : ℝ) := by
      have : 1 + (d - 1) = d := Nat.add_sub_of_le hd
      exact_mod_cast this
    simpa [hd_real] using h1
  rw [← Real.sqrt_sq (LinearMap.normDet_nonneg (l1FacetLin d)), hsq]

private theorem l1FacetChart_image_dirichletChartRegion [NeZero d] (σ : Fin d → Bool) :
    l1FacetChart d σ '' TauCeti.Probability.dirichletChartRegion (0 : Fin d) =
      TauCeti.openPolyhedronFacet (l1PolyNormal d) (l1PolyThreshold d) σ := by
  have hd : 0 < d := NeZero.pos d
  ext ζ
  rw [mem_openPolyhedronFacet_l1_iff hd σ ζ]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [TauCeti.Probability.mem_dirichletChartRegion_iff] at hy
    have hpos : ∀ i : Fin d, 0 < TauCeti.Probability.dirichletChart (0 : Fin d) y i := by
      intro i
      by_cases hi : i = 0
      · subst hi
        simp only [TauCeti.Probability.dirichletChart_apply_self, sub_pos]
        exact hy.2
      · simp only [TauCeti.Probability.dirichletChart_apply_of_ne 0 y hi]
        exact hy.1 ⟨i, hi⟩
    refine ⟨fun i ↦ ?_, ?_⟩
    · simp only [l1FacetChart_def, orthantSign_apply]
      have hs : (if σ i then (1 : ℝ) else -1) * (if σ i then (1 : ℝ) else -1) = 1 := by
        cases σ i <;> norm_num
      rw [← mul_assoc, hs, one_mul]
      exact hpos i
    · have hterm : ∀ i : Fin d, (if σ i then (1 : ℝ) else -1) * l1FacetChart d σ y i =
          TauCeti.Probability.dirichletChart (0 : Fin d) y i := fun i ↦ by
        simp only [l1FacetChart_def, orthantSign_apply]
        cases σ i <;> simp
      simp_rw [hterm]
      exact TauCeti.Probability.sum_dirichletChart 0 y
  · rintro ⟨hpos, hsum⟩
    let p : EuclideanSpace ℝ (Fin d) := orthantSign σ ζ
    have hp_pos : ∀ i : Fin d, 0 < p i := fun i ↦ by
      simpa [p, orthantSign_apply] using hpos i
    have hp_sum : ∑ i : Fin d, p i = 1 := by
      simpa [p, orthantSign_apply] using hsum
    let y : {i : Fin d // i ≠ 0} → ℝ := fun j ↦ p j.1
    refine ⟨y, (TauCeti.Probability.mem_dirichletChartRegion_iff).mpr ⟨fun j ↦ hp_pos j.1, ?_⟩, ?_⟩
    · have hsp := Fintype.sum_eq_add_sum_subtype_ne (fun i ↦ p i) (0 : Fin d)
      dsimp only [y]
      linarith [hp_pos 0]
    · have hchart : TauCeti.Probability.dirichletChart (0 : Fin d) y = p :=
        (TauCeti.Probability.dirichletChart_eq_self_iff 0 p).mpr hp_sum
      rw [l1FacetChart_def, hchart]
      exact orthantSign_orthantSign σ ζ

/-- Exact coincidence of the paper's `l1SphereSurfaceMeasure d` with the `(d - 1)`-dimensional
Euclidean Hausdorff measure restricted to `l1Sphere d`. -/
theorem l1SphereSurfaceMeasure_eq_euclideanHausdorffMeasure (hd : 0 < d) :
    l1SphereSurfaceMeasure d = μHE[d - 1].restrict (l1Sphere d) := by
  have : NeZero d := ⟨hd.ne'⟩
  let e : ({i : Fin d // i ≠ 0} → ℝ) ≃ᵐ EuclideanSpace ℝ {i : Fin d // i ≠ 0} :=
    MeasurableEquiv.toLp 2 ({i : Fin d // i ≠ 0} → ℝ)
  let R : Set ({i : Fin d // i ≠ 0} → ℝ) := TauCeti.Probability.dirichletChartRegion (0 : Fin d)
  let RU : Set (EuclideanSpace ℝ {i : Fin d // i ≠ 0}) := e '' R
  have hRU_pre : e ⁻¹' RU = R := e.preimage_image R
  have hmp_e : MeasurePreserving e volume volume :=
    PiLp.volume_preserving_toLp {i : Fin d // i ≠ 0}
  have hmap_R : (volume.restrict R).map e = volume.restrict RU := by
    rw [← hRU_pre]
    exact (hmp_e.restrict_preimage_emb e.measurableEmbedding RU).map_eq
  have hfinrank : finrank ℝ (EuclideanSpace ℝ {i : Fin d // i ≠ 0}) = d - 1 := by
    rw [finrank_euclideanSpace, Fintype.card_subtype_compl, Fintype.card_fin]
    simp
  have hfacet_meas : ∀ σ : Fin d → Bool,
      ENNReal.ofReal (Real.sqrt d) • (volume.restrict R).map (l1FacetChart d σ) =
        μHE[d - 1].restrict
          (TauCeti.openPolyhedronFacet (l1PolyNormal d) (l1PolyThreshold d) σ) := by
    intro σ
    let A : EuclideanSpace ℝ {i : Fin d // i ≠ 0} → EuclideanSpace ℝ (Fin d) :=
      fun u ↦ orthantSign σ (EuclideanSpace.single 0 (1 : ℝ) + l1FacetLin d u)
    have hcomp : l1FacetChart d σ = A ∘ e := by
      ext y i
      by_cases hi : i = 0
      · subst hi
        simp [A, e, l1FacetChart_def, orthantSign_apply, l1FacetLin, sub_eq_add_neg]
      · simp [A, e, l1FacetChart_def, orthantSign_apply, l1FacetLin, hi]
    have hA_cont : Continuous A := by
      refine (orthantSign_isometry σ).continuous.comp (continuous_const.add ?_)
      exact (l1FacetLin d).continuous_of_finiteDimensional
    have hA_img : A '' RU =
        TauCeti.openPolyhedronFacet (l1PolyNormal d) (l1PolyThreshold d) σ := by
      rw [← l1FacetChart_image_dirichletChartRegion σ, hcomp, Set.image_comp]
    have hA_hau : ∀ S : Set (EuclideanSpace ℝ {i : Fin d // i ≠ 0}),
        μHE[d - 1] (A '' S) = ENNReal.ofReal (Real.sqrt d) * volume S := fun S ↦ by
      have h1 : A '' S = orthantSign σ ''
          ((fun z ↦ EuclideanSpace.single (0 : Fin d) (1 : ℝ) + z) '' (l1FacetLin d '' S)) := by
        rw [← Set.image_comp, ← Set.image_comp]
        rfl
      rw [h1, (orthantSign_isometry σ).euclideanHausdorffMeasure_image,
        (isometry_add_left (EuclideanSpace.single (0 : Fin d) (1 : ℝ)))
          |>.euclideanHausdorffMeasure_image,
        ← hfinrank, LinearMap.euclideanHausdorffMeasure_image_eq_normDet_mul_volume,
        normDet_l1FacetLin]
    ext B hB
    rw [smul_apply, smul_eq_mul, hcomp, ← Measure.map_map hA_cont.measurable e.measurable, hmap_R,
      Measure.map_apply hA_cont.measurable hB,
      Measure.restrict_apply (hB.preimage hA_cont.measurable),
      Measure.restrict_apply hB, ← hA_img]
    have himg : A '' (A ⁻¹' B ∩ RU) = B ∩ A '' RU := by
      ext z
      simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage]
      constructor
      · rintro ⟨u, ⟨huB, huR⟩, rfl⟩
        exact ⟨huB, u, huR, rfl⟩
      · rintro ⟨hzB, u, huR, rfl⟩
        exact ⟨u, ⟨hzB, huR⟩, rfl⟩
    rw [← himg, hA_hau]
  rw [l1SphereSurfaceMeasure_of_neZero d, Finset.smul_sum]
  have hsum_meas : (∑ σ : Fin d → Bool,
      ENNReal.ofReal (Real.sqrt d) • (volume.restrict R).map (l1FacetChart d σ)) =
      ∑ σ : Fin d → Bool, μHE[d - 1].restrict
        (TauCeti.openPolyhedronFacet (l1PolyNormal d) (l1PolyThreshold d) σ) :=
    Finset.sum_congr rfl fun σ _ ↦ hfacet_meas σ
  change (∑ σ : Fin d → Bool,
      ENNReal.ofReal (Real.sqrt d) • (volume.restrict R).map (l1FacetChart d σ)) = _
  rw [hsum_meas, ← Measure.sum_fintype,
    ← Measure.restrict_iUnion (TauCeti.pairwise_disjoint_openPolyhedronFacet _ _)
      (measurableSet_openPolyhedronFacet _ _)]
  exact Measure.restrict_congr_set (iUnion_openPolyhedronFacet_l1_ae_eq_l1Sphere hd)

/-! ### Section 3: Lipschitz Stokes' Formula on $B_1^d$ (`thm:ipp2`) -/

/-- Fundamental theorem of calculus for Lipschitz functions on `ℝ`:
`∫ t in a..b, deriv f t = f b - f a`. -/
theorem lipschitzWith_intervalIntegral_deriv_eq_sub {K : ℝ≥0} {f : ℝ → ℝ}
    (hf : LipschitzWith K f) (a b : ℝ) :
    ∫ t in a..b, deriv f t = f b - f a :=
  hf.lipschitzOnWith.absolutelyContinuousOnInterval.integral_deriv_eq_sub

/-- Rademacher's theorem for `IsLpLipschitz`: every $\ell_q$-Lipschitz function
($q \in [1, \infty]$) on `EuclideanSpace ℝ (Fin d)` is Fréchet differentiable a.e. -/
theorem ae_differentiableAt_of_isLpLipschitz {q : ℝ≥0∞} [Fact (1 ≤ q)] {L : ℝ} (hL : 0 ≤ L)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : IsLpLipschitz q L g) :
    ∀ᵐ u ∂volume, DifferentiableAt ℝ g u :=
  (hg.lipschitzWith_euclidean hL).ae_differentiableAt

/-- The gradient of any $\ell_q$-Lipschitz function ($q \in [1, \infty]$) is Lebesgue-integrable
on $B_1^d$. -/
theorem integrableOn_gradient_l1OpenBall {q : ℝ≥0∞} [Fact (1 ≤ q)] {L : ℝ} (hL : 0 ≤ L)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : IsLpLipschitz q L g) :
    IntegrableOn (gradient g) (l1OpenBall d) volume := by
  have hfin : volume (l1OpenBall d) ≠ ⊤ := by rw [volume_l1OpenBall d]; exact ENNReal.ofReal_ne_top
  refine Measure.integrableOn_of_bounded hfin
    (TauCeti.measurable_gradient g).aestronglyMeasurable
    (M := (Real.toNNReal (L * (d : ℝ) ^ ((min q 2)⁻¹.toReal - (1 / 2 : ℝ))) : ℝ))
    (ae_of_all _ fun u ↦ ?_)
  rw [TauCeti.norm_gradient_eq_norm_fderiv]
  exact norm_fderiv_le_of_lipschitz ℝ (hg.lipschitzWith_euclidean hL)

/-- For any $\ell_q$-Lipschitz function $g$, $\zeta \mapsto g(\zeta)\,\mathrm{sign}(\zeta)$ is
integrable on $\partial B_1^d$ with respect to `l1SphereSurfaceMeasure d`. -/
theorem integrableOn_smul_signVec_l1Sphere (hd : 0 < d) {q : ℝ≥0∞} [Fact (1 ≤ q)] {L : ℝ}
    (hL : 0 ≤ L) {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : IsLpLipschitz q L g) :
    IntegrableOn (fun ζ ↦ g ζ • signVec ζ) (l1Sphere d) (l1SphereSurfaceMeasure d) := by
  have hfin : l1SphereSurfaceMeasure d (l1Sphere d) ≠ ⊤ := by
    have hle : l1SphereSurfaceMeasure d (l1Sphere d) ≤ l1SphereSurfaceMeasure d Set.univ :=
      measure_mono (Set.subset_univ _)
    rw [l1SphereSurfaceMeasure_univ hd] at hle
    exact (hle.trans_lt ENNReal.ofReal_lt_top).ne
  have hm : AEStronglyMeasurable (fun ζ ↦ g ζ • signVec ζ) (l1SphereSurfaceMeasure d) :=
    ((hg.continuous hL).measurable.smul measurable_signVec).aestronglyMeasurable
  obtain ⟨M, hM⟩ := isCompact_l1Sphere.exists_bound_of_continuousOn (hg.continuous hL).continuousOn
  refine Measure.integrableOn_of_bounded hfin hm (M := M * Real.sqrt d)
    (ae_restrict_of_forall_mem measurableSet_l1Sphere fun ζ hζ ↦ ?_)
  rw [norm_smul, norm_signVec]
  exact mul_le_mul_of_nonneg_right (hM ζ hζ) (Real.sqrt_nonneg _)

private theorem measurePreserving_orthantSignPi {ι : Type*} [Fintype ι] (τ : ι → Bool) :
    MeasurePreserving (fun y : ι → ℝ ↦ fun k ↦ (if τ k then (1 : ℝ) else -1) * y k)
      volume volume := by
  let T : (ι → ℝ) → (ι → ℝ) := fun y k ↦ (if τ k then (1 : ℝ) else -1) * y k
  have hT_meas : Measurable T :=
    Measurable.of_eval fun k ↦ measurable_const.mul (measurable_pi_apply k)
  refine ⟨hT_meas, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply hT_meas (MeasurableSet.univ_pi hs)]
  have hpre : T ⁻¹' Set.univ.pi s =
      Set.univ.pi fun k ↦ (fun t : ℝ ↦ (if τ k then (1 : ℝ) else -1) * t) ⁻¹' s k := by
    ext y; simp [T]
  rw [hpre, volume_pi, Measure.pi_pi]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  cases hk : τ k
  · simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul]
    exact (Measure.measurePreserving_neg (volume : Measure ℝ)).measure_preimage
      (hs k).nullMeasurableSet
  · simp

/-- Theorem `thm:ipp2` (`neurips_submission.tex:816-823`): Stokes' integration-by-parts formula
on $B_1^d$ for every $\ell_q$-Lipschitz function $g$ ($q \in [1, \infty]$), with boundary integral
over `l1SphereSurfaceMeasure d`. -/
theorem integral_gradient_l1OpenBall (hd : 0 < d) {q : ℝ≥0∞} [Fact (1 ≤ q)] {L : ℝ} (hL : 0 ≤ L)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : IsLpLipschitz q L g) :
    ∫ u in l1OpenBall d, gradient g u =
      (Real.sqrt d)⁻¹ • ∫ ζ in l1Sphere d, g ζ • signVec ζ ∂l1SphereSurfaceMeasure d := by
  rcases Nat.exists_eq_succ_of_ne_zero hd.ne' with ⟨n, rfl⟩
  ext j
  have hsqrt_pos : 0 < Real.sqrt (n + 1 : ℕ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  let K := Real.toNNReal (L * ((n + 1 : ℕ) : ℝ) ^ ((min q 2)⁻¹.toReal - (1 / 2 : ℝ)))
  have hlip : LipschitzWith K g := hg.lipschitzWith_euclidean hL
  let Φ : EuclideanSpace ℝ (Fin (n + 1)) ≃ᵐ (Fin n → ℝ) × ℝ :=
    ((MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).symm.trans
      (MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) j)).trans MeasurableEquiv.prodComm
  have hΦ_symm : ∀ z t, Φ.symm (z, t) = WithLp.toLp 2 (j.insertNth t z) := fun z t ↦ by
    change WithLp.toLp 2 ((MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) j).symm (t, z)) = _
    rw [MeasurableEquiv.piFinSuccAbove_symm_apply]; rfl
  have hmp_comm : MeasurePreserving
      (MeasurableEquiv.prodComm : ℝ × (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) × ℝ) volume volume := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod (Fin n → ℝ) ℝ]
    exact Measure.measurePreserving_swap
  have hmpΦ : MeasurePreserving Φ volume volume :=
    (hmp_comm.comp (volume_preserving_piFinSuccAbove (fun _ ↦ ℝ) j)).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (n + 1)))
  let S_Z : Set (Fin n → ℝ) := {z | ∑ k : Fin n, |z k| < 1}
  let r : (Fin n → ℝ) → ℝ := fun z ↦ 1 - ∑ k : Fin n, |z k|
  have hSZ_ms : MeasurableSet S_Z :=
    (isOpen_lt (by fun_prop : Continuous fun z : Fin n → ℝ ↦ ∑ k, |z k|)
      continuous_const).measurableSet
  have hSZ_fin : volume S_Z ≠ ⊤ := by
    have hsub : S_Z ⊆ Set.univ.pi fun _ : Fin n ↦ Ioo (-1 : ℝ) 1 := fun z hz k _ ↦
      abs_lt.mp ((Finset.single_le_sum (fun m _ ↦ abs_nonneg (z m))
        (Finset.mem_univ k)).trans_lt hz)
    have hbox : volume (Set.univ.pi fun _ : Fin n ↦ Ioo (-1 : ℝ) 1) < ⊤ := by
      rw [volume_pi, Measure.pi_pi, Real.volume_Ioo]; simp
    exact ((measure_mono hsub).trans_lt hbox).ne
  have hΦ_mem : ∀ z t, Φ.symm (z, t) ∈ l1OpenBall (n + 1) ↔
      z ∈ S_Z ∧ t ∈ Ioo (-r z) (r z) := fun z t ↦ by
    rw [mem_l1OpenBall_iff, Convex.lpNorm_one_eq, hΦ_symm, Fin.sum_univ_succAbove _ j]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    exact ⟨fun h ↦ ⟨lt_of_le_of_lt (le_add_of_nonneg_left (abs_nonneg t)) h,
        abs_lt.mp (by dsimp [r]; linarith)⟩,
      fun ⟨_, ht⟩ ↦ by have := abs_lt.mpr ht; dsimp [r] at this; linarith⟩
  obtain ⟨M, hM⟩ := isCompact_l1Sphere.exists_bound_of_continuousOn (hg.continuous hL).continuousOn
  let F : Bool → (Fin n → ℝ) → ℝ := fun b z ↦ g (Φ.symm (z, (if b then 1 else -1) * r z))
  have hF_cont : ∀ b : Bool, Continuous (F b) := fun b ↦ by
    have hc_r : Continuous r := by fun_prop
    refine (hg.continuous hL).comp ?_
    simp_rw [hΦ_symm]
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    rcases eq_or_ne i j with rfl | hij
    · cases b <;> [simpa using hc_r.neg; simpa using hc_r]
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij
      simpa using continuous_apply k
  have hF_sph : ∀ (b : Bool) {z : Fin n → ℝ}, z ∈ S_Z →
      Φ.symm (z, (if b then 1 else -1) * r z) ∈ l1Sphere (n + 1) := fun b z hz ↦ by
    rw [mem_l1Sphere_iff, Convex.lpNorm_one_eq, hΦ_symm, Fin.sum_univ_succAbove _ j]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    have hr_pos : 0 < r z := sub_pos.mpr (show ∑ k, |z k| < 1 from hz)
    have h1 : |(if b then (1 : ℝ) else -1) * r z| = r z := by cases b <;> simp [hr_pos.le]
    rw [h1]; dsimp [r]; ring
  have hF_int : ∀ b : Bool, IntegrableOn (F b) S_Z volume := fun b ↦
    Measure.integrableOn_of_bounded hSZ_fin (hF_cont b).aestronglyMeasurable (M := M)
      (ae_restrict_of_forall_mem hSZ_ms fun z hz ↦ by
        simpa [F, Real.norm_eq_abs] using hM _ (hF_sph b hz))
  have hlhs : (∫ u in l1OpenBall (n + 1), gradient g u) j =
      (∫ z in S_Z, F true z) - ∫ z in S_Z, F false z := by
    have hint_ball := integrableOn_gradient_l1OpenBall hL hg
    have hcomm := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (n + 1) ↦ ℝ) j).integral_comp_comm
      hint_ball
    change (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (n + 1) ↦ ℝ) j)
        (∫ u in l1OpenBall (n + 1), gradient g u) = _
    rw [← hcomm]
    change ∫ u in l1OpenBall (n + 1), gradient g u j = _
    have hint_p : Integrable (fun p : (Fin n → ℝ) × ℝ ↦
        ((l1OpenBall (n + 1)).indicator fun u ↦ gradient g u j) (Φ.symm p)) volume :=
      (hmpΦ.symm.integrable_comp_emb Φ.symm.measurableEmbedding).mpr
        ((integrable_indicator_iff measurableSet_l1OpenBall).mpr
          ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (n + 1) ↦ ℝ) j).integrable_comp hint_ball))
    rw [← integral_indicator measurableSet_l1OpenBall, ← hmpΦ.symm.integral_comp'
      ((l1OpenBall (n + 1)).indicator fun u ↦ gradient g u j)]
    have hprod : ∫ p : (Fin n → ℝ) × ℝ,
        ((l1OpenBall (n + 1)).indicator fun u ↦ gradient g u j) (Φ.symm p) =
        ∫ z : Fin n → ℝ, ∫ t : ℝ,
          ((l1OpenBall (n + 1)).indicator fun u ↦ gradient g u j) (Φ.symm (z, t)) := by
      rw [Measure.volume_eq_prod] at hint_p ⊢; exact integral_prod _ hint_p
    rw [hprod]
    have hae_prod : ∀ᵐ p : (Fin n → ℝ) × ℝ ∂volume, DifferentiableAt ℝ g (Φ.symm p) :=
      hmpΦ.symm.quasiMeasurePreserving.ae (ae_differentiableAt_of_isLpLipschitz hL hg)
    rw [Measure.volume_eq_prod] at hae_prod
    have hcongr : (fun z : Fin n → ℝ ↦ ∫ t : ℝ,
          ((l1OpenBall (n + 1)).indicator fun u ↦ gradient g u j) (Φ.symm (z, t))) =ᵐ[volume]
        S_Z.indicator (fun z ↦ F true z - F false z) := by
      filter_upwards [Measure.ae_ae_of_ae_prod hae_prod] with z hz_diff
      by_cases hz : z ∈ S_Z
      · rw [indicator_of_mem hz]
        have hind_z : (fun t : ℝ ↦
            ((l1OpenBall (n + 1)).indicator fun u ↦ gradient g u j) (Φ.symm (z, t))) =
            (Ioo (-r z) (r z)).indicator (fun t ↦ gradient g (Φ.symm (z, t)) j) := by
          ext t; by_cases ht : t ∈ Ioo (-r z) (r z)
          · rw [indicator_of_mem ((hΦ_mem z t).mpr ⟨hz, ht⟩), indicator_of_mem ht]
          · rw [indicator_of_notMem (fun h ↦ ht ((hΦ_mem z t).mp h).2), indicator_of_notMem ht]
        have hline_eq : ∀ s : ℝ,
            Φ.symm (z, s) = Φ.symm (z, 0) + s • EuclideanSpace.single j (1 : ℝ) := fun s ↦ by
          ext i; rw [hΦ_symm, hΦ_symm]
          rcases eq_or_ne i j with rfl | hij
          · simp
          · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij; simp
        have hae_line : ∀ᵐ t ∂volume.restrict (Ioo (-r z) (r z)),
            gradient g (Φ.symm (z, t)) j = deriv (fun s ↦ g (Φ.symm (z, s))) t := by
          filter_upwards [ae_restrict_of_ae hz_diff] with t hdt
          have hγ' : HasDerivAt (fun s : ℝ ↦ Φ.symm (z, 0) + s • EuclideanSpace.single j (1 : ℝ))
              (EuclideanSpace.single j (1 : ℝ)) t := by
            simpa using ((hasDerivAt_id t).smul_const
              (EuclideanSpace.single j (1 : ℝ))).const_add (Φ.symm (z, 0))
          have hγ : HasDerivAt (fun s : ℝ ↦ Φ.symm (z, s))
              (EuclideanSpace.single j (1 : ℝ)) t :=
            hγ'.congr_of_eventuallyEq (Eventually.of_forall hline_eq)
          have h1 : ⟪gradient g (Φ.symm (z, t)), EuclideanSpace.single j (1 : ℝ)⟫ =
              fderiv ℝ g (Φ.symm (z, t)) (EuclideanSpace.single j 1) := inner_gradient_left
          simp only [EuclideanSpace.inner_single_right, one_mul, conj_trivial] at h1
          rw [h1, ← (hdt.hasFDerivAt.comp_hasDerivAt t hγ).deriv]; rfl
        rw [hind_z, integral_indicator measurableSet_Ioo, integral_congr_ae hae_line,
          ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (by linarith [sub_pos.mpr hz] : -r z ≤ r z)]
        have hlip_line : LipschitzWith K (fun s : ℝ ↦ g (Φ.symm (z, s))) := by
          refine LipschitzWith.of_dist_le_mul fun s₁ s₂ ↦ ?_
          have hsub : Φ.symm (z, s₁) - Φ.symm (z, s₂) =
              (s₁ - s₂) • EuclideanSpace.single j (1 : ℝ) := by
            rw [hline_eq s₁, hline_eq s₂, add_sub_add_left_eq_sub, ← sub_smul]
          have hsingle : ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := by simp
          have hdist : dist (Φ.symm (z, s₁)) (Φ.symm (z, s₂)) = dist s₁ s₂ := by
            rw [dist_eq_norm, hsub, norm_smul, hsingle, mul_one, Real.norm_eq_abs, Real.dist_eq]
          exact (hlip.dist_le_mul _ _).trans_eq (by rw [hdist])
        simpa [F] using lipschitzWith_intervalIntegral_deriv_eq_sub hlip_line (-r z) (r z)
      · rw [indicator_of_notMem hz]
        have h0 : ∀ t : ℝ,
            ((l1OpenBall (n + 1)).indicator fun u ↦ gradient g u j) (Φ.symm (z, t)) = 0 :=
          fun t ↦ indicator_of_notMem (fun h ↦ hz ((hΦ_mem z t).mp h).1) _
        simp [h0]
    rw [integral_congr_ae hcongr, integral_indicator hSZ_ms,
      integral_sub (hF_int true) (hF_int false)]
  have hrhs : ((Real.sqrt (n + 1 : ℕ))⁻¹ •
        ∫ ζ in l1Sphere (n + 1), g ζ • signVec ζ ∂l1SphereSurfaceMeasure (n + 1)) j =
      (∫ z in S_Z, F true z) - ∫ z in S_Z, F false z := by
    have hres_eq : (l1SphereSurfaceMeasure (n + 1)).restrict (l1Sphere (n + 1)) =
        l1SphereSurfaceMeasure (n + 1) := by
      rw [l1SphereSurfaceMeasure_eq_euclideanHausdorffMeasure hd,
        Measure.restrict_restrict measurableSet_l1Sphere, Set.inter_self]
    have hint_sph : Integrable (fun ζ ↦ g ζ • signVec ζ) (l1SphereSurfaceMeasure (n + 1)) := by
      have h := integrableOn_smul_signVec_l1Sphere hd hL hg; rwa [IntegrableOn, hres_eq] at h
    have hcomm := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (n + 1) ↦ ℝ) j).integral_comp_comm hint_sph
    change (Real.sqrt (n + 1 : ℕ))⁻¹ *
        ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (n + 1) ↦ ℝ) j)
          (∫ ζ in l1Sphere (n + 1), g ζ • signVec ζ ∂l1SphereSurfaceMeasure (n + 1))) = _
    rw [hres_eq, ← hcomm]
    simp only [PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul]
    rw [l1SphereSurfaceMeasure_of_neZero (n + 1), integral_smul_measure,
      ENNReal.toReal_ofReal hsqrt_pos.le, smul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hsqrt_pos.ne', one_mul]
    let μfac : (Fin (n + 1) → Bool) → Measure (EuclideanSpace ℝ (Fin (n + 1))) := fun σ ↦
      (volume.restrict (TauCeti.Probability.dirichletChartRegion (0 : Fin (n + 1)))).map
        (l1FacetChart (n + 1) σ)
    have hμfac_int : ∀ σ, Integrable (fun ζ ↦ g ζ * signVec ζ j) (μfac σ) := fun σ ↦ by
      have hfin_μ : μfac σ Set.univ ≠ ⊤ := by
        rw [Measure.map_apply (measurable_l1FacetChart (n + 1) σ) MeasurableSet.univ,
          Set.preimage_univ, Measure.restrict_apply_univ]
        have hsub : TauCeti.Probability.dirichletChartRegion (0 : Fin (n + 1)) ⊆
            Set.univ.pi fun _ ↦ Ioo (0 : ℝ) 1 := fun y hy k _ ↦ by
          rw [TauCeti.Probability.mem_dirichletChartRegion_iff] at hy
          exact ⟨hy.1 k, (Finset.single_le_sum (fun m _ ↦ (hy.1 m).le)
            (Finset.mem_univ k)).trans_lt hy.2⟩
        have hbox : volume (Set.univ.pi fun _ : {i : Fin (n + 1) // i ≠ 0} ↦ Ioo (0 : ℝ) 1) <
            ⊤ := by rw [volume_pi, Measure.pi_pi, Real.volume_Ioo]; simp
        exact ((measure_mono hsub).trans_lt hbox).ne
      have hm_meas : Measurable (fun ζ ↦ g ζ * signVec ζ j) :=
        (hg.continuous hL).measurable.mul
          ((PiLp.continuous_apply 2 _ j).measurable.comp measurable_signVec)
      have hae_bd : ∀ᵐ ζ ∂(μfac σ).restrict Set.univ, ‖g ζ * signVec ζ j‖ ≤ M := by
        rw [Measure.restrict_univ, ae_map_iff (measurable_l1FacetChart (n + 1) σ).aemeasurable
          (measurableSet_le hm_meas.norm measurable_const)]
        refine ae_restrict_of_forall_mem
          (TauCeti.Probability.measurableSet_dirichletChartRegion 0) fun y hy ↦ ?_
        have hζ_sph : l1FacetChart (n + 1) σ y ∈ l1Sphere (n + 1) := by
          rw [mem_l1Sphere_iff, l1FacetChart_def, lpNorm_orthantSign, Convex.lpNorm_one_eq]
          simp_rw [fun i ↦ abs_of_pos (TauCeti.Probability.dirichletChart_pos hy i)]
          exact TauCeti.Probability.sum_dirichletChart 0 y
        rw [Real.norm_eq_abs, abs_mul, abs_signVec_apply _ j, mul_one]
        exact hM _ hζ_sph
      exact integrableOn_univ.mp
        (Measure.integrableOn_of_bounded hfin_μ hm_meas.aestronglyMeasurable hae_bd)
    change (∫ ζ, g ζ * signVec ζ j ∂(∑ σ, μfac σ)) = _
    rw [← Measure.sum_fintype, integral_sum_measure
      (integrable_sum_measure hμfac_int (hasSum_fintype _).summable), tsum_fintype]
    let ΔPos : Set (EuclideanSpace ℝ (Fin (n + 1))) := {p | (∀ i, 0 < p i) ∧ ∑ i, p i = 1}
    have hΔPos_ms : MeasurableSet ΔPos := by
      have heq : ΔPos = (⋂ i : Fin (n + 1), {p | 0 < p i}) ∩ {p | ∑ i, p i = 1} := by
        ext p; simp [ΔPos]
      rw [heq]
      exact (MeasurableSet.iInter fun i ↦ (isOpen_lt continuous_const
        (PiLp.continuous_apply 2 _ i)).measurableSet).inter
        (isClosed_eq (by fun_prop : Continuous fun p : EuclideanSpace ℝ (Fin (n + 1)) ↦ ∑ i, p i)
          continuous_const).measurableSet
    have hpre_Δ : ∀ r0 : Fin (n + 1),
        TauCeti.Probability.dirichletChart r0 ⁻¹' ΔPos =
          TauCeti.Probability.dirichletChartRegion r0 := fun r0 ↦ by
      ext y; rw [Set.mem_preimage]
      refine ⟨fun ⟨hpos, _⟩ ↦
          (TauCeti.Probability.mem_dirichletChartRegion_iff).mpr ⟨fun k ↦ ?_, ?_⟩,
        fun hy ↦ ⟨TauCeti.Probability.dirichletChart_pos hy,
          TauCeti.Probability.sum_dirichletChart r0 y⟩⟩
      · simpa [TauCeti.Probability.dirichletChart_apply_of_ne r0 y k.2] using hpos k.1
      · have hr := hpos r0; rw [TauCeti.Probability.dirichletChart_apply_self r0 y] at hr; linarith
    have hchart_eq :
        (volume.restrict (TauCeti.Probability.dirichletChartRegion (0 : Fin (n + 1)))).map
            (TauCeti.Probability.dirichletChart (0 : Fin (n + 1))) =
          (volume.restrict (TauCeti.Probability.dirichletChartRegion j)).map
            (TauCeti.Probability.dirichletChart j) := by
      rw [← hpre_Δ 0, ← hpre_Δ j,
        ← Measure.restrict_map TauCeti.Probability.measurable_dirichletChart hΔPos_ms,
        ← Measure.restrict_map TauCeti.Probability.measurable_dirichletChart hΔPos_ms,
        TauCeti.Probability.map_dirichletChart_volume_eq 0 j]
    let eJ : Fin n ≃ {i : Fin (n + 1) // i ≠ j} :=
      Equiv.ofBijective (fun k ↦ ⟨j.succAbove k, j.succAbove_ne k⟩)
        ⟨fun _ _ h ↦ j.succAbove_right_injective (congrArg Subtype.val h),
         fun ⟨_, hi⟩ ↦ let ⟨k, hk⟩ := Fin.exists_succAbove_eq hi; ⟨k, Subtype.ext hk⟩⟩
    let c : ({i : Fin (n + 1) // i ≠ j} → ℝ) ≃ᵐ (Fin n → ℝ) :=
      MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) eJ.symm
    have hc_symm : MeasurePreserving c.symm volume volume :=
      (volume_measurePreserving_piCongrLeft (fun _ : Fin n ↦ ℝ) eJ.symm).symm
    let Q : (Fin n → Bool) → Set (Fin n → ℝ) := fun τ ↦
      S_Z ∩ {u : Fin n → ℝ | ∀ k : Fin n, if τ k then 0 < u k else u k < 0}
    have hQ_ms : ∀ τ, MeasurableSet (Q τ) := fun τ ↦ by
      have heq : Q τ = S_Z ∩ ⋂ k : Fin n, {u : Fin n → ℝ | if τ k then 0 < u k else u k < 0} := by
        ext u; simp [Q]
      rw [heq]
      refine hSZ_ms.inter (MeasurableSet.iInter fun k ↦ ?_)
      cases τ k <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact (isOpen_lt (continuous_apply k) continuous_const).measurableSet
      · exact (isOpen_lt continuous_const (continuous_apply k)).measurableSet
    let Δn : Set (Fin n → ℝ) := Q (fun _ ↦ true)
    have hΔn_eq : Δn = {z | (∀ k : Fin n, 0 < z k) ∧ ∑ k : Fin n, z k < 1} := by
      ext z; simp only [Δn, Q, S_Z, Set.mem_inter_iff, mem_ofPred_eq, ↓reduceIte]
      exact ⟨fun ⟨hs, hp⟩ ↦ ⟨hp, by simpa [fun k ↦ abs_of_pos (hp k)] using hs⟩,
        fun ⟨hp, hs⟩ ↦ ⟨by simpa [fun k ↦ abs_of_pos (hp k)] using hs, hp⟩⟩
    have hc_apply : ∀ (z : Fin n → ℝ) (k : Fin n), c.symm z (eJ k) = z k := fun z k ↦ by
      have h1 := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin n ↦ ℝ) eJ.symm
        (c.symm z) (eJ k)
      change c (c.symm z) (eJ.symm (eJ k)) = (c.symm z) (eJ k) at h1; simpa using h1.symm
    have hpre_Δn : c.symm ⁻¹' TauCeti.Probability.dirichletChartRegion j = Δn := by
      ext z
      rw [hΔn_eq, Set.mem_preimage, TauCeti.Probability.mem_dirichletChartRegion_iff, mem_ofPred_eq]
      have hsum : ∑ i : {i : Fin (n + 1) // i ≠ j}, c.symm z i = ∑ k : Fin n, z k := by
        rw [← eJ.sum_comp]; exact Finset.sum_congr rfl fun k _ ↦ hc_apply z k
      rw [hsum]
      exact and_congr ⟨fun h k ↦ hc_apply z k ▸ h (eJ k),
        fun h i ↦ by obtain ⟨k, rfl⟩ := eJ.surjective i; rw [hc_apply]; exact h k⟩ Iff.rfl
    have hreg_j : volume.restrict (TauCeti.Probability.dirichletChartRegion j) =
        (volume.restrict Δn).map c.symm := by
      rw [← hpre_Δn]; exact (hc_symm.restrict_preimage_emb c.symm.measurableEmbedding _).map_eq.symm
    let splitBool : Bool × (Fin n → Bool) ≃ (Fin (n + 1) → Bool) :=
      { toFun := fun p ↦ j.insertNth p.1 p.2
        invFun := fun σ ↦ (σ j, fun k ↦ σ (j.succAbove k))
        left_inv := fun ⟨b, τ⟩ ↦ by ext <;> simp [Fin.insertNth_apply_same]
        right_inv := fun σ ↦ by
          ext i; rcases eq_or_ne i j with rfl | hij
          · simp
          · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij; simp }
    have hμfac_eq : ∀ σ : Fin (n + 1) → Bool, μfac σ =
        (volume.restrict Δn).map
          (fun z ↦ orthantSign σ (TauCeti.Probability.dirichletChart j (c.symm z))) := fun σ ↦ by
      dsimp [μfac]
      rw [show l1FacetChart (n + 1) σ = orthantSign σ ∘ TauCeti.Probability.dirichletChart 0 from
        funext fun y ↦ l1FacetChart_def _ _ _]
      rw [← Measure.map_map (measurable_orthantSign σ)
          TauCeti.Probability.measurable_dirichletChart,
        hchart_eq, hreg_j, Measure.map_map (measurable_orthantSign σ)
          TauCeti.Probability.measurable_dirichletChart,
        Measure.map_map ((measurable_orthantSign σ).comp
          TauCeti.Probability.measurable_dirichletChart) c.symm.measurable]; rfl
    have hterm_eq : ∀ (b : Bool) (τ : Fin n → Bool),
        ∫ ζ, g ζ * signVec ζ j ∂μfac (splitBool (b, τ)) =
          (if b then (1 : ℝ) else -1) * ∫ u in Q τ, F b u := fun b τ ↦ by
      let eτ : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) :=
        { toFun := fun z k ↦ (if τ k then (1 : ℝ) else -1) * z k
          invFun := fun z k ↦ (if τ k then (1 : ℝ) else -1) * z k
          left_inv := fun z ↦ by ext k; cases hk : τ k <;> simp [hk]
          right_inv := fun z ↦ by ext k; cases hk : τ k <;> simp [hk]
          measurable_toFun :=
            Measurable.of_eval fun k ↦ measurable_const.mul (measurable_pi_apply k)
          measurable_invFun :=
            Measurable.of_eval fun k ↦ measurable_const.mul (measurable_pi_apply k) }
      have hpre_Qτ : eτ ⁻¹' Q τ = Δn := by
        ext z; rw [hΔn_eq]
        change (∑ k : Fin n, |eτ z k| < 1 ∧ ∀ k : Fin n, if τ k then 0 < eτ z k else eτ z k < 0) ↔
          (∀ k : Fin n, 0 < z k) ∧ ∑ k : Fin n, z k < 1
        have habs_eq : (∀ k : Fin n, if τ k then 0 < eτ z k else eτ z k < 0) ↔
            (∀ k : Fin n, 0 < z k) :=
          forall_congr' fun k ↦ by cases hk : τ k <;> simp [eτ, hk]
        refine ⟨fun ⟨hsum, hpos⟩ ↦ ?_, fun ⟨hzpos, hsum⟩ ↦ ?_⟩
        · have hzpos := habs_eq.mp hpos
          have ht : ∀ k, |eτ z k| = z k := fun k ↦ by
            cases hk : τ k <;> simp [eτ, hk, abs_of_pos (hzpos k)]
          exact ⟨hzpos, by simpa [ht] using hsum⟩
        · have ht : ∀ k, |eτ z k| = z k := fun k ↦ by
            cases hk : τ k <;> simp [eτ, hk, abs_of_pos (hzpos k)]
          exact ⟨by simpa [ht] using hsum, habs_eq.mpr hzpos⟩
      have hQτ_eq : volume.restrict (Q τ) = (volume.restrict Δn).map eτ := by
        rw [← hpre_Qτ]
        exact ((measurePreserving_orthantSignPi τ).restrict_preimage_emb
          eτ.measurableEmbedding (Q τ)).map_eq.symm
      rw [hμfac_eq]
      have hφ_meas : Measurable
          (fun z ↦ orthantSign (splitBool (b, τ))
            (TauCeti.Probability.dirichletChart j (c.symm z))) :=
        (measurable_orthantSign _).comp
          (TauCeti.Probability.measurable_dirichletChart.comp c.symm.measurable)
      have hfn_meas : AEStronglyMeasurable (fun ζ ↦ g ζ * signVec ζ j)
          ((volume.restrict Δn).map (fun z ↦ orthantSign (splitBool (b, τ))
            (TauCeti.Probability.dirichletChart j (c.symm z)))) :=
        ((hg.continuous hL).measurable.mul
          ((PiLp.continuous_apply 2 _ j).measurable.comp measurable_signVec)).aestronglyMeasurable
      rw [integral_map hφ_meas.aemeasurable hfn_meas]
      have hcongr_Δn : EqOn
          (fun z ↦ g (orthantSign (splitBool (b, τ))
            (TauCeti.Probability.dirichletChart j (c.symm z))) *
            signVec (orthantSign (splitBool (b, τ))
              (TauCeti.Probability.dirichletChart j (c.symm z))) j)
          (fun z ↦ (if b then (1 : ℝ) else -1) * F b (eτ z)) Δn := fun z hz ↦ by
        have hz' : z ∈ {z : Fin n → ℝ | (∀ k, 0 < z k) ∧ ∑ k, z k < 1} := hΔn_eq ▸ hz
        have hζ_eq : orthantSign (splitBool (b, τ))
            (TauCeti.Probability.dirichletChart j (c.symm z)) =
            Φ.symm (eτ z, (if b then 1 else -1) * r (eτ z)) := by
          ext i; rw [orthantSign_apply, hΦ_symm]
          have hsum_abs : ∑ k : Fin n, |eτ z k| = ∑ k : Fin n, z k :=
            Finset.sum_congr rfl fun k _ ↦ by
              cases hk : τ k <;> simp [eτ, hk, abs_of_pos (hz'.1 k)]
          have hsb_j : splitBool (b, τ) j = b := by simp [splitBool]
          have hsb_k : ∀ k, splitBool (b, τ) (j.succAbove k) = τ k :=
            fun k ↦ by simp [splitBool]
          by_cases hij : i = j
          · have hsum_j : ∑ m : {m : Fin (n + 1) // m ≠ j}, c.symm z m = ∑ k : Fin n, z k := by
              rw [← eJ.sum_comp]; exact Finset.sum_congr rfl fun k _ ↦ hc_apply z k
            rw [hij, hsb_j, TauCeti.Probability.dirichletChart_apply_self, hsum_j,
              WithLp.ofLp_toLp, Fin.insertNth_apply_same]
            dsimp only [r]; rw [hsum_abs]
          · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij
            rw [hsb_k, TauCeti.Probability.dirichletChart_apply_of_ne j _ (j.succAbove_ne k),
              show c.symm z ⟨j.succAbove k, j.succAbove_ne k⟩ = z k from hc_apply z k,
              WithLp.ofLp_toLp, Fin.insertNth_apply_succAbove]
            cases hk : τ k <;> simp [eτ, hk]
        dsimp only; rw [hζ_eq]
        have hr_pos : 0 < r (eτ z) := sub_pos.mpr (hpre_Qτ ▸ hz).1
        have hsign : signVec (Φ.symm (eτ z, (if b then 1 else -1) * r (eτ z))) j =
            if b then 1 else -1 := by
          rw [signVec_apply, hΦ_symm, WithLp.ofLp_toLp, Fin.insertNth_apply_same]
          cases b
          · simp [signReal_of_neg (neg_lt_zero.mpr hr_pos)]
          · simp [signReal_of_nonneg hr_pos.le]
        rw [hsign, mul_comm]
      rw [setIntegral_congr_fun (hQ_ms _) hcongr_Δn, integral_const_mul]
      congr 1; rw [hQτ_eq]
      exact (integral_map eτ.measurable.aemeasurable (hF_cont b).aestronglyMeasurable).symm
    rw [← Equiv.sum_comp splitBool fun σ ↦ ∫ ζ, g ζ * signVec ζ j ∂μfac σ,
      Fintype.sum_prod_type]
    have hsum_b : ∀ b : Bool,
        (∑ τ : Fin n → Bool, ∫ ζ, g ζ * signVec ζ j ∂μfac (splitBool (b, τ))) =
          (if b then (1 : ℝ) else -1) * ∫ u in S_Z, F b u := fun b ↦ by
      simp_rw [hterm_eq b, ← Finset.mul_sum]; congr 1
      have hQ_disj : Pairwise (Function.onFun Disjoint Q) := fun τ₁ τ₂ hne ↦ by
        rw [Function.onFun, Set.disjoint_left]
        intro u hu₁ hu₂; obtain ⟨k, _⟩ := Function.ne_iff.mp hne
        have h1 := hu₁.2 k; have h2 := hu₂.2 k
        cases hτ₁ : τ₁ k <;> cases hτ₂ : τ₂ k <;> simp_all <;> linarith
      have hQ_ae : (⋃ τ : Fin n → Bool, Q τ) =ᵐ[volume] S_Z := by
        rw [ae_eq_set]
        have hsub : (⋃ τ : Fin n → Bool, Q τ) ⊆ S_Z :=
          Set.iUnion_subset fun _ ↦ Set.inter_subset_left
        have hdiff : S_Z \ (⋃ τ : Fin n → Bool, Q τ) ⊆
            ⋃ k : Fin n, {u : Fin n → ℝ | u k = 0} := by
          intro u ⟨huS, huQ⟩; by_contra hne0
          simp only [Set.mem_iUnion, mem_ofPred_eq, not_exists] at hne0
          apply huQ; refine Set.mem_iUnion.mpr ⟨fun k ↦ decide (0 < u k), huS, fun k ↦ ?_⟩
          by_cases hk : 0 < u k
          · simp [hk]
          · simp [hk, lt_of_le_of_ne (not_lt.mp hk) (hne0 k)]
        have hzero : volume (⋃ k : Fin n, {u : Fin n → ℝ | u k = 0}) = 0 :=
          measure_iUnion_null fun k ↦ by rw [volume_pi]; exact Measure.pi_hyperplane _ k 0
        exact ⟨by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty], measure_mono_null hdiff hzero⟩
      have hQ_int : ∀ τ, Integrable (F b) (volume.restrict (Q τ)) := fun τ ↦
        (hF_int b).mono_set Set.inter_subset_left
      rw [← Measure.restrict_congr_set hQ_ae, Measure.restrict_iUnion hQ_disj hQ_ms,
        integral_sum_measure (integrable_sum_measure hQ_int (hasSum_fintype _).summable),
        tsum_fintype]
    rw [Fintype.sum_bool, hsum_b true, hsum_b false]; norm_num; ring
  rw [hlhs, hrhs]

/-- Theorem `thm:ipp2` (`neurips_submission.tex:816-823`) expressed with $(d-1)$-dimensional
Euclidean Hausdorff measure `μHE[d - 1]` on $\partial B_1^d$. -/
theorem integral_gradient_l1OpenBall_hausdorff (hd : 0 < d) {q : ℝ≥0∞} [Fact (1 ≤ q)] {L : ℝ}
    (hL : 0 ≤ L) {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : IsLpLipschitz q L g) :
    ∫ u in l1OpenBall d, gradient g u =
      (Real.sqrt d)⁻¹ • ∫ ζ in l1Sphere d, g ζ • signVec ζ ∂μHE[d - 1] := by
  rw [integral_gradient_l1OpenBall hd hL hg,
    l1SphereSurfaceMeasure_eq_euclideanHausdorffMeasure hd,
    Measure.restrict_restrict measurableSet_l1Sphere, Set.inter_self]

/-- Distributional form of Theorem `thm:ipp2` (`neurips_submission.tex:816-823`, Lemma 1):
$\mathbb{E}_{U \sim \mathrm{Unif}(B_1^d)}[\nabla g(U)] =
d\,\mathbb{E}_{\zeta \sim \mathrm{Unif}(\partial B_1^d)}[g(\zeta)\,\mathrm{sign}(\zeta)]$. -/
theorem integral_gradient_uniformL1BallMeasure (hd : 0 < d) {q : ℝ≥0∞} [Fact (1 ≤ q)] {L : ℝ}
    (hL : 0 ≤ L) {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : IsLpLipschitz q L g) :
    ∫ u, gradient g u ∂uniformL1BallMeasure d =
      (d : ℝ) • ∫ ζ, g ζ • signVec ζ ∂uniformL1SphereMeasure d := by
  have hres : (l1SphereSurfaceMeasure d).restrict (l1Sphere d) = l1SphereSurfaceMeasure d := by
    rw [l1SphereSurfaceMeasure_eq_euclideanHausdorffMeasure hd,
      Measure.restrict_restrict measurableSet_l1Sphere, Set.inter_self]
  rw [integral_uniformL1BallMeasure d, integral_gradient_l1OpenBall hd hL hg, hres,
    uniformL1SphereMeasure_def, integral_smul_measure, l1SphereSurfaceMeasure_univ hd]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ d * Real.sqrt d / ((d - 1).factorial : ℝ) := by positivity
  rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hpos.le, smul_smul, smul_smul]
  congr 1
  have hfac : (d : ℝ) * ((d - 1).factorial : ℝ) = (d.factorial : ℝ) := by
    exact_mod_cast Nat.mul_factorial_pred hd.ne'
  have hsqrt_pos : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  field_simp [hsqrt_pos.ne']
  rw [← hfac]

end

end Papers.arxiv_2205_13910
