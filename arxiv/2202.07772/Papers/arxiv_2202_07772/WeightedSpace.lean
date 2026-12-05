module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joel M. Cohen, Mauro Pagliacci, Massimo A
   Picardello, "Universal properties of the isotropic Laplace operator on homogeneous trees",
   arXiv:2202.07772 (v2), https://arxiv.org/abs/2202.07772 (DOI:
   https://doi.org/10.1016/j.aim.2022.108311). Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.TreeBoundary
public import PaperLib.Dynamics.LinearDynamics.Chaos.GodefroyShapiro
public import PaperLib.MeasureTheory.VectorMeasure.BoundedVariation
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.VectorMeasure.Basic

import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Function.L1Space.AEEqFun
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.VectorMeasure.Variation.Basic
import Mathlib.MeasureTheory.VectorMeasure.WithDensity

/-!
# Weighted Factorial $\ell^1$ Space, Boundary Measures, and Exponential Hypercyclicity

This module formalizes Sections 3 and 4 of the paper on weighted factorial spaces of
$\lambda$-polyharmonic functions on homogeneous trees:

1. **Complex Banach space of complex Borel measures
   (`Papers.«arxiv_2202_07772».ComplexMeasureBanach`)**:
   equips `MeasureTheory.ComplexMeasure X` with the total-variation norm
   $\lVert \mu \rVert = |\mu|(X)$, establishes Banach-space completeness via an
   $\mathbb{R}$-linear isometric equivalence with
   `MeasureTheory.VectorMeasure.boundedVariationSubmodule X ℂ`, proves non-separability whenever
   `X` is uncountable with measurable singletons (via separated Dirac masses
   $\lVert \delta_x - \delta_y \rVert = 2$), and constructs the canonical $\mathbb{C}$-linear
   isometric embedding `Papers.«arxiv_2202_07772».lpOneToComplexMeasure` of
   `MeasureTheory.Lp ℂ 1 ν` via `MeasureTheory.Measure.withDensityᵥ`.
2. **Weighted factorial $\ell^1$ Banach space (`Papers.«arxiv_2202_07772».WeightedSeqSpace`)**:
   for any complex normed space $E$ and radius $R > 0$, models sequences
   $(\sigma_j)_{j \in \mathbb{N}}$ with $\lVert \sigma \rVert = \sum_{j=0}^\infty j!\, R^{-j}
   \lVert \sigma_j \rVert < \infty$, establishes a $\mathbb{C}$-linear isometric equivalence with
   $\ell^1(\mathbb{N}, E)$, transfers completeness and separability (showing both preservation of
   separability and failure of separability when $E$ is non-separable), and proves density of
   finitely supported sequences.
3. **Weighted shift and isometric right inverse (`Papers.«arxiv_2202_07772».weightedShift`,
   `Papers.«arxiv_2202_07772».weightedRightInv`)**: models $P - \lambda I$ on boundary-measure
   coefficients by $(S \sigma)_j = (j + 1) \sigma_{j+1}$, proves $\lVert S \rVert \le R$,
   characterizes $\ker(S^n)$, proves density of $\bigcup_{n \in \mathbb{N}} \ker(S^n)$, constructs
   the right inverse $(R_{\mathrm{inv}} \sigma)_{j+1} = (j + 1)^{-1} \sigma_j$ satisfying
   $S R_{\mathrm{inv}} = \mathrm{id}$ and $\lVert R_{\mathrm{inv}} \sigma \rVert = R^{-1}
   \lVert \sigma \rVert$, and deduces surjectivity of $S$.
4. **Hypercyclicity dichotomy (`Papers.«arxiv_2202_07772».not_isHypercyclic_weightedShift`,
   `Papers.«arxiv_2202_07772».isHypercyclic_exp_weightedShift`,
   `Papers.«arxiv_2202_07772».not_isHypercyclic_any_of_not_separableSpace`)**: proves that $S$ is
   never hypercyclic for $0 < R \le 1$ since $S^n \sigma \to 0$, that $\exp(t S)$ ($t \ne 0$) is
   topologically mixing on `WeightedSeqSpace E R` for any complex Banach space $E$ and hypercyclic
   whenever $E$ is separable, and applies this dichotomy to the non-separable full complex Borel
   measure space `ComplexMeasureBanach (hG.GeodesicRay o)` ($q \ge 2$) versus the separable
   isometric subspace `Lp ℂ 1 (hG.boundaryUniformMeasure ...)` ($q \ge 1$).

## Main declarations

- `Papers.«arxiv_2202_07772».ComplexMeasureBanach`,
  `Papers.«arxiv_2202_07772».lpOneToComplexMeasure`,
  `Papers.«arxiv_2202_07772».not_separableSpace_complexMeasureBanach_of_not_countable`
- `Papers.«arxiv_2202_07772».factorialWeight`, `Papers.«arxiv_2202_07772».WeightedSeqSpace`,
  `Papers.«arxiv_2202_07772».WeightedSeqSpace.toLpOne`,
  `Papers.«arxiv_2202_07772».WeightedSeqSpace.dense_finitelySupported`
- `Papers.«arxiv_2202_07772».weightedShift`, `Papers.«arxiv_2202_07772».weightedRightInv`,
  `Papers.«arxiv_2202_07772».surjective_weightedShift`,
  `Papers.«arxiv_2202_07772».dense_iUnion_ker_pow_weightedShift`
- `Papers.«arxiv_2202_07772».not_isHypercyclic_weightedShift`,
  `Papers.«arxiv_2202_07772».isTopologicallyMixing_exp_weightedShift`,
  `Papers.«arxiv_2202_07772».isHypercyclic_exp_weightedShift`,
  `Papers.«arxiv_2202_07772».not_isHypercyclic_any_of_not_separableSpace`
- `Papers.«arxiv_2202_07772».not_separableSpace_complexMeasureBanach_geodesicRay`,
  `Papers.«arxiv_2202_07772».not_isHypercyclic_weightedSeqSpace_complexMeasureBanach`,
  `Papers.«arxiv_2202_07772».isHypercyclic_exp_weightedShift_boundaryUniformLpOne`

## Source correspondence

- `def:the_p-norm_of_lambda-polyharmonic_functions`, `eq:the_norm_of_lambda-polyharmonic_functions`,
  `def:the_right_space`: `factorialWeight`, `WeightedSeqSpace`, `WeightedSeqSpace.norm_def`,
  `WeightedSeqSpace.norm_eq_sum_of_supp`, `WeightedSeqSpace.dense_finitelySupported`
- `prop:norm_convergence=>pointwise_convergence`,
  `rem:surjectivity_of_P-lambda_on_a_dense_subspace`:
  `WeightedSeqSpace.instCompleteSpace`, `WeightedSeqSpace.norm_coord_le`,
  `WeightedSeqSpace.coord_norm_le_inv_mul`
- `prop:continuity`: `opNorm_weightedShift_le`, `opNorm_weightedShift_le_one`
- `eq:P-lambda_is_open_on_a_suitable_subspace`, `lemma:surjectivity`: `weightedRightInv`,
  `weightedShift_weightedRightInv`, `norm_weightedRightInv_apply`, `surjective_weightedShift`
- Proposition 4.2: `tendsto_weightedShift_pow_zero`, `not_isHypercyclic_weightedShift`
- `theo:hypercyclicity`: `isTopologicallyMixing_exp_weightedShift`,
  `isHypercyclic_exp_weightedShift`, `not_isHypercyclic_weightedSeqSpace_complexMeasureBanach`,
  `isHypercyclic_exp_weightedShift_boundaryUniformLpOne`
-/

@[expose] public section

namespace Papers.«arxiv_2202_07772»

open MeasureTheory
open scoped ENNReal NNReal Topology

/-! ### Complex Banach space of complex Borel measures -/

section ComplexMeasureBanach

/-- Complex Banach space wrapper around `MeasureTheory.VectorMeasure X ℂ` equipped with the
total-variation norm $\lVert \mu \rVert = |\mu|(X)$. -/
@[ext]
structure ComplexMeasureBanach (X : Type*) [MeasurableSpace X] where
  /-- The underlying countably additive complex measure. -/
  toMeasure : MeasureTheory.VectorMeasure X ℂ

section ComplexMeasureOperations

variable {X : Type*} [MeasurableSpace X]

noncomputable instance : Zero (ComplexMeasureBanach X) := ⟨⟨0⟩⟩

noncomputable instance : Add (ComplexMeasureBanach X) :=
  ⟨fun μ ν ↦ ⟨μ.toMeasure + ν.toMeasure⟩⟩

noncomputable instance : Neg (ComplexMeasureBanach X) := ⟨fun μ ↦ ⟨-μ.toMeasure⟩⟩

noncomputable instance : Sub (ComplexMeasureBanach X) :=
  ⟨fun μ ν ↦ ⟨μ.toMeasure - ν.toMeasure⟩⟩

noncomputable instance : SMul ℂ (ComplexMeasureBanach X) :=
  ⟨fun c μ ↦ ⟨c • μ.toMeasure⟩⟩

@[simp]
theorem ComplexMeasureBanach.toMeasure_zero :
    (0 : ComplexMeasureBanach X).toMeasure = 0 := rfl

@[simp]
theorem ComplexMeasureBanach.toMeasure_add (μ ν : ComplexMeasureBanach X) :
    (μ + ν).toMeasure = μ.toMeasure + ν.toMeasure := rfl

@[simp]
theorem ComplexMeasureBanach.toMeasure_neg (μ : ComplexMeasureBanach X) :
    (-μ).toMeasure = -μ.toMeasure := rfl

@[simp]
theorem ComplexMeasureBanach.toMeasure_sub (μ ν : ComplexMeasureBanach X) :
    (μ - ν).toMeasure = μ.toMeasure - ν.toMeasure := rfl

@[simp]
theorem ComplexMeasureBanach.toMeasure_smul (c : ℂ) (μ : ComplexMeasureBanach X) :
    (c • μ).toMeasure = c • μ.toMeasure := rfl

noncomputable instance ComplexMeasureBanach.instAddCommGroup :
    AddCommGroup (ComplexMeasureBanach X) where
  add_assoc μ ν ρ := by ext s hs; simp [add_assoc]
  zero_add μ := by ext s hs; simp
  add_zero μ := by ext s hs; simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel μ := by ext s hs; simp
  add_comm μ ν := by ext s hs; simp [add_comm]
  sub_eq_add_neg μ ν := by ext s hs; simp [sub_eq_add_neg]

noncomputable instance ComplexMeasureBanach.instModuleComplex :
    Module ℂ (ComplexMeasureBanach X) where
  one_smul μ := by ext s hs; simp
  mul_smul c d μ := by ext s hs; simp [mul_smul]
  smul_zero c := by ext s hs; simp
  smul_add c μ ν := by ext s hs; simp [smul_add]
  add_smul c d μ := by ext s hs; simp [add_smul]
  zero_smul μ := by ext s hs; simp

noncomputable instance ComplexMeasureBanach.instNorm : Norm (ComplexMeasureBanach X) where
  norm μ := μ.toMeasure.variation.real Set.univ

/-- Definitional formula for the total-variation norm on `ComplexMeasureBanach X`. -/
theorem ComplexMeasureBanach.norm_def (μ : ComplexMeasureBanach X) :
    ‖μ‖ = μ.toMeasure.variation.real Set.univ := rfl

/-- `NormedSpace.Core` witness equipping `ComplexMeasureBanach X` with the total-variation norm
over $\mathbb{C}$. -/
theorem ComplexMeasureBanach.normedSpaceCore :
    NormedSpace.Core ℂ (ComplexMeasureBanach X) where
  norm_nonneg _ := measureReal_nonneg
  norm_smul c μ := by
    simp [ComplexMeasureBanach.norm_def, VectorMeasure.variation_smul, measureReal_def]
  norm_triangle μ ν := by
    simp only [ComplexMeasureBanach.norm_def, ComplexMeasureBanach.toMeasure_add,
      measureReal_def]
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ← add_apply]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (VectorMeasure.variation_add_le Set.univ)
  norm_eq_zero_iff μ := by
    rw [ComplexMeasureBanach.norm_def, measureReal_eq_zero_iff, Measure.measure_univ_eq_zero,
      VectorMeasure.variation_eq_zero, ComplexMeasureBanach.ext_iff,
      ComplexMeasureBanach.toMeasure_zero]

noncomputable instance ComplexMeasureBanach.instNormedAddCommGroup :
    NormedAddCommGroup (ComplexMeasureBanach X) :=
  .ofCore ComplexMeasureBanach.normedSpaceCore

noncomputable instance ComplexMeasureBanach.instNormedSpace :
    NormedSpace ℂ (ComplexMeasureBanach X) :=
  .ofCore ComplexMeasureBanach.normedSpaceCore

/-- $\mathbb{R}$-linear isometric equivalence identifying `ComplexMeasureBanach X` with
`MeasureTheory.VectorMeasure.boundedVariationSubmodule X ℂ`. -/
noncomputable def ComplexMeasureBanach.toBoundedVariationSubmodule :
    ComplexMeasureBanach X ≃ₗᵢ[ℝ] VectorMeasure.boundedVariationSubmodule X ℂ where
  toFun μ := ⟨μ.toMeasure, VectorMeasure.mem_boundedVariationSubmodule.mpr inferInstance⟩
  invFun μ := ⟨(μ : VectorMeasure X ℂ)⟩
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl
  map_add' _ _ := by ext; rfl
  map_smul' r μ := by
    ext s hs
    change ((r • μ).toMeasure) s = ((r : ℝ) • (μ.toMeasure)) s
    rw [show r • μ = (r : ℂ) • μ from rfl, ComplexMeasureBanach.toMeasure_smul,
      smul_apply, smul_apply, smul_eq_mul, Complex.real_smul]
  norm_map' _ := rfl

@[simp]
theorem ComplexMeasureBanach.toBoundedVariationSubmodule_apply (μ : ComplexMeasureBanach X) :
    ((ComplexMeasureBanach.toBoundedVariationSubmodule μ :
      VectorMeasure.boundedVariationSubmodule X ℂ) : VectorMeasure X ℂ) = μ.toMeasure := rfl

@[simp]
theorem ComplexMeasureBanach.toBoundedVariationSubmodule_symm_apply
    (μ : VectorMeasure.boundedVariationSubmodule X ℂ) :
    (ComplexMeasureBanach.toBoundedVariationSubmodule.symm μ).toMeasure =
      (μ : VectorMeasure X ℂ) := rfl

noncomputable instance ComplexMeasureBanach.instCompleteSpace :
    CompleteSpace (ComplexMeasureBanach X) :=
  (ComplexMeasureBanach.toBoundedVariationSubmodule (X := X)).toIsometryEquiv.completeSpace_iff.mpr
    inferInstance

/-- The complex Dirac measure $\delta_{x, c}$ in `ComplexMeasureBanach X`. -/
noncomputable def diracMeasure (x : X) (c : ℂ) : ComplexMeasureBanach X :=
  ⟨VectorMeasure.dirac x c⟩

theorem diracMeasure_def (x : X) (c : ℂ) :
    diracMeasure x c = ⟨VectorMeasure.dirac x c⟩ := rfl

@[simp]
theorem toMeasure_diracMeasure (x : X) (c : ℂ) :
    (diracMeasure x c).toMeasure = VectorMeasure.dirac x c := rfl

/-- The total-variation norm of the Dirac measure $\delta_{x, c}$ equals $\lVert c \rVert$. -/
theorem norm_diracMeasure (x : X) (c : ℂ) : ‖diracMeasure x c‖ = ‖c‖ := by
  rw [ComplexMeasureBanach.norm_def, toMeasure_diracMeasure, VectorMeasure.variation_dirac,
    measureReal_def]
  simp [toReal_eNorm]

/-- Distinct points carry Dirac measures at total-variation distance $2$. -/
theorem norm_diracMeasure_sub_of_ne [MeasurableSingletonClass X] {x y : X} (hxy : x ≠ y) :
    ‖diracMeasure x 1 - diracMeasure y 1‖ = 2 := by
  apply le_antisymm
  · calc
      ‖diracMeasure x 1 - diracMeasure y 1‖
          ≤ ‖diracMeasure x 1‖ + ‖diracMeasure y 1‖ := norm_sub_le _ _
      _ = ‖(1 : ℂ)‖ + ‖(1 : ℂ)‖ := by rw [norm_diracMeasure, norm_diracMeasure]
      _ = 2 := by norm_num
  · let P : Finset (Set X) := {{x}, {y}}
    have hxy_set : ({x} : Set X) ≠ {y} := fun h ↦ hxy (Set.singleton_eq_singleton_iff.mp h)
    have hP_disj : (P : Set (Set X)).PairwiseDisjoint id := by
      intro s hs t ht hst
      simp only [P, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hs ht
      rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
      · exact (hst rfl).elim
      · exact Set.disjoint_singleton.mpr hxy
      · exact Set.disjoint_singleton.mpr hxy.symm
      · exact (hst rfl).elim
    have h_enorm : (2 : ℝ≥0∞) ≤
        (VectorMeasure.dirac x (1 : ℂ) - VectorMeasure.dirac y (1 : ℂ)).variation Set.univ := by
      have hsum : ∑ p ∈ P, ‖(VectorMeasure.dirac x (1 : ℂ) -
          VectorMeasure.dirac y (1 : ℂ)) p‖ₑ = 2 := by
        rw [Finset.sum_pair hxy_set]
        simp [VectorMeasure.dirac_apply_of_mem, VectorMeasure.dirac_apply_of_notMem,
          hxy, hxy.symm, one_add_one_eq_two]
      rw [← hsum]
      exact VectorMeasure.le_variation _ MeasurableSet.univ (fun _ _ ↦ Set.subset_univ _) hP_disj
    rw [ComplexMeasureBanach.norm_def, ComplexMeasureBanach.toMeasure_sub,
      toMeasure_diracMeasure, toMeasure_diracMeasure, measureReal_def]
    simpa using ENNReal.toReal_mono (measure_ne_top _ _) h_enorm

instance ComplexMeasureBanach.instNontrivial [Nonempty X] :
    Nontrivial (ComplexMeasureBanach X) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  refine ⟨⟨diracMeasure x 1, 0, fun h ↦ ?_⟩⟩
  have h1 := congrArg norm h
  rw [norm_diracMeasure, norm_zero, norm_one] at h1
  norm_num at h1

/-- On any uncountable measurable space with measurable singletons, `ComplexMeasureBanach X` is
not separable. -/
theorem not_separableSpace_complexMeasureBanach_of_not_countable
    [MeasurableSingletonClass X] (hX : ¬ Countable X) :
    ¬ TopologicalSpace.SeparableSpace (ComplexMeasureBanach X) := by
  classical
  intro hsep
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (ComplexMeasureBanach X)
  have hpick : ∀ x : X, ∃ d : D, dist (diracMeasure x 1) (d : ComplexMeasureBanach X) < 1 := by
    intro x
    obtain ⟨d, hd_ball, hdD⟩ := hDd.inter_open_nonempty (Metric.ball (diracMeasure x 1) 1)
      Metric.isOpen_ball ⟨diracMeasure x 1, Metric.mem_ball_self zero_lt_one⟩
    exact ⟨⟨d, hdD⟩, by simpa [Metric.mem_ball, dist_comm] using hd_ball⟩
  choose f hf using hpick
  have hf_inj : Function.Injective f := fun x y hxy ↦ by
    by_contra hne
    have h2 : (2 : ℝ) = dist (diracMeasure x 1) (diracMeasure y 1) := by
      rw [dist_eq_norm, norm_diracMeasure_sub_of_ne hne]
    have htri : dist (diracMeasure x 1) (diracMeasure y 1) ≤
        dist (diracMeasure x 1) (f x : ComplexMeasureBanach X) +
          dist (f y : ComplexMeasureBanach X) (diracMeasure y 1) := by
      simpa [hxy] using dist_triangle (diracMeasure x 1) (f x : ComplexMeasureBanach X)
        (diracMeasure y 1)
    have hfy : dist (f y : ComplexMeasureBanach X) (diracMeasure y 1) < 1 := by
      rw [dist_comm]; exact hf y
    linarith [hf x]
  have _ : Countable D := hDc.to_subtype
  exact hX (Function.Injective.countable hf_inj)

/-- Canonical $\mathbb{C}$-linear isometric embedding of $L^1(\nu; \mathbb{C})$ into
`ComplexMeasureBanach X` via $g \mapsto \nu.\mathrm{withDensity}_v\,g$. -/
noncomputable def lpOneToComplexMeasure (ν : Measure X) :
    Lp ℂ 1 ν →ₗᵢ[ℂ] ComplexMeasureBanach X where
  toFun g := ⟨ν.withDensityᵥ (g : X → ℂ)⟩
  map_add' g₁ g₂ := by
    ext s hs
    have h1 := L1.integrable_coeFn g₁
    have h2 := L1.integrable_coeFn g₂
    rw [ComplexMeasureBanach.toMeasure_add, add_apply,
      WithDensityᵥEq.congr_ae (Lp.coeFn_add g₁ g₂),
      withDensityᵥ_add h1 h2, add_apply]
  map_smul' c g := by
    rw [RingHom.id_apply]
    ext s hs
    rw [ComplexMeasureBanach.toMeasure_smul, smul_apply,
      WithDensityᵥEq.congr_ae (Lp.coeFn_smul c g),
      withDensityᵥ_smul (g : X → ℂ) c, smul_apply]
  norm_map' g := by
    have hg := L1.integrable_coeFn g
    change (ν.withDensityᵥ (g : X → ℂ)).variation.real Set.univ = ‖g‖
    rw [measureReal_def, VectorMeasure.variation_withDensityᵥ_univ hg,
      ← ofReal_integral_norm_eq_lintegral_eNorm hg,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _),
      ← L1.norm_eq_integral_norm]

theorem lpOneToComplexMeasure_def (ν : Measure X) (g : Lp ℂ 1 ν) :
    lpOneToComplexMeasure ν g = ⟨ν.withDensityᵥ (g : X → ℂ)⟩ := rfl

@[simp]
theorem toMeasure_lpOneToComplexMeasure (ν : Measure X) (g : Lp ℂ 1 ν) :
    (lpOneToComplexMeasure ν g).toMeasure = ν.withDensityᵥ (g : X → ℂ) := rfl

/-- `lpOneToComplexMeasure ν` preserves norms isometrically. -/
theorem norm_lpOneToComplexMeasure (ν : Measure X) (g : Lp ℂ 1 ν) :
    ‖lpOneToComplexMeasure ν g‖ = ‖g‖ :=
  (lpOneToComplexMeasure ν).norm_map g

/-- `lpOneToComplexMeasure ν` is injective. -/
theorem injective_lpOneToComplexMeasure (ν : Measure X) :
    Function.Injective (lpOneToComplexMeasure ν) :=
  (lpOneToComplexMeasure ν).injective

/-- The isometric image of $L^1(\nu; \mathbb{C})$ in `ComplexMeasureBanach X` is closed. -/
theorem isClosed_range_lpOneToComplexMeasure (ν : Measure X) :
    IsClosed (Set.range (lpOneToComplexMeasure ν)) :=
  (lpOneToComplexMeasure ν).isometry.isUniformInducing.isComplete_range.isClosed

end ComplexMeasureOperations

end ComplexMeasureBanach

/-- For any separable normed group $E$, the sequence space $\ell^1(\mathbb{N}, E)$ is separable. -/
theorem separableSpace_lp_one_nat {E : Type*} [NormedAddCommGroup E]
    [TopologicalSpace.SeparableSpace E] :
    TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ E) 1) := by
  obtain ⟨D₀, hD₀_count, hD₀_dense⟩ := TopologicalSpace.exists_countable_dense E
  let D : Set E := insert 0 D₀
  have _ : Countable D := (hD₀_count.insert 0).to_subtype
  let enum : (Σ N : ℕ, Fin N → D) → lp (fun _ : ℕ ↦ E) 1 :=
    fun ⟨N, g⟩ ↦ ∑ i : Fin N, lp.single (E := fun _ : ℕ ↦ E) 1 (i : ℕ) (g i).1
  refine ⟨⟨Set.range enum, Set.countable_range enum, ?_⟩⟩
  rw [Metric.dense_iff]
  intro x ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_nhds.mp
    ((lp.hasSum_single ENNReal.one_ne_top x).tendsto_sum_nat) (ε / 2) (half_pos hε)).exists
  have hchoose : ∀ i : Fin N, ∃ d : D, dist (d : E) (x i) < ε / (2 * (N + 1 : ℝ)) :=
    fun i ↦ by
      obtain ⟨d, hd_ball, hd₀⟩ :=
        (hD₀_dense.mono (Set.subset_insert 0 D₀)).inter_open_nonempty
          (Metric.ball (x i) (ε / (2 * (N + 1 : ℝ)))) Metric.isOpen_ball
          ⟨x i, Metric.mem_ball_self (by positivity)⟩
      exact ⟨⟨d, hd₀⟩, hd_ball⟩
  choose g hg using hchoose
  refine ⟨enum ⟨N, g⟩, ?_, ⟨N, g⟩, rfl⟩
  rw [Metric.mem_ball, dist_comm]
  let Sx : lp (fun _ : ℕ ↦ E) 1 :=
    ∑ i : Fin N, lp.single (E := fun _ : ℕ ↦ E) 1 (i : ℕ) (x i)
  have hsub_eq : Sx - enum ⟨N, g⟩ =
      ∑ i : Fin N, lp.single (E := fun _ : ℕ ↦ E) 1 (i : ℕ) (x i - (g i).1) := by
    dsimp only [Sx, enum]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦
      (lp.single_sub (E := fun _ : ℕ ↦ E) 1 (i : ℕ) (x i) (g i).1).symm
  have hdiff : dist Sx (enum ⟨N, g⟩) < ε / 2 := by
    rw [dist_eq_norm, hsub_eq]
    calc
      ‖∑ i : Fin N, lp.single (E := fun _ : ℕ ↦ E) 1 (i : ℕ) (x i - (g i).1)‖
          ≤ ∑ i : Fin N, ‖lp.single (E := fun _ : ℕ ↦ E) 1 (i : ℕ) (x i - (g i).1)‖ :=
            norm_sum_le _ _
      _ = ∑ i : Fin N, dist (g i : E) (x i) := Finset.sum_congr rfl fun i _ ↦ by
            rw [lp.norm_single zero_lt_one, dist_comm, dist_eq_norm]
      _ ≤ ∑ _i : Fin N, ε / (2 * (N + 1 : ℝ)) := Finset.sum_le_sum fun i _ ↦ (hg i).le
      _ < ε / 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            rw [← mul_div_assoc, div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (N + 1 : ℝ))]
            nlinarith [Nat.cast_nonneg (α := ℝ) N]
  have h1 : dist x Sx < ε / 2 := by
    simpa only [Sx, ← Fin.sum_univ_eq_sum_range, dist_comm] using hN
  exact (dist_triangle x Sx (enum ⟨N, g⟩)).trans_lt (by linarith)

/-! ### Weighted factorial $\ell^1$ Banach space -/

section WeightedSeqSpace

/-- Positive factorial weight $j! \, R^{-j}$ for the weighted $\ell^1$ space at radius $R$. -/
noncomputable def factorialWeight (R : ℝ) (j : ℕ) : ℝ :=
  (j.factorial : ℝ) * R⁻¹ ^ j

theorem factorialWeight_def (R : ℝ) (j : ℕ) :
    factorialWeight R j = (j.factorial : ℝ) * R⁻¹ ^ j := rfl

/-- When $R > 0$, `factorialWeight R j` is strictly positive for all $j \in \mathbb{N}$. -/
theorem factorialWeight_pos {R : ℝ} (hR : 0 < R) (j : ℕ) :
    0 < factorialWeight R j := by
  rw [factorialWeight_def]
  positivity

theorem factorialWeight_ne_zero {R : ℝ} (hR : 0 < R) (j : ℕ) :
    factorialWeight R j ≠ 0 :=
  (factorialWeight_pos hR j).ne'

@[simp]
theorem factorialWeight_zero (R : ℝ) : factorialWeight R 0 = 1 := by
  simp [factorialWeight_def]

theorem factorialWeight_succ (R : ℝ) (j : ℕ) :
    factorialWeight R (j + 1) = (j + 1 : ℝ) * R⁻¹ * factorialWeight R j := by
  rw [factorialWeight_def, factorialWeight_def, Nat.factorial_succ, pow_succ']
  push_cast
  ring

@[simp]
theorem factorialWeight_one (j : ℕ) : factorialWeight 1 j = (j.factorial : ℝ) := by
  simp [factorialWeight_def]

/-- Weighted factorial $\ell^1$ sequence space consisting of sequences $\sigma : \mathbb{N} \to E$
satisfying $\sum_{j=0}^\infty |j! \, R^{-j}| \lVert \sigma_j \rVert < \infty$. -/
structure WeightedSeqSpace (E : Type*) [NormedAddCommGroup E] (R : ℝ) where
  /-- The underlying sequence of coefficients. -/
  toFun : ℕ → E
  /-- Summability of the weighted norm series. -/
  summable_weight : Summable fun j : ℕ ↦ |factorialWeight R j| * ‖toFun j‖

section WeightedSeqSpaceAlgebra

variable {E : Type*} [NormedAddCommGroup E] {R : ℝ}

instance : CoeFun (WeightedSeqSpace E R) (fun _ ↦ ℕ → E) :=
  ⟨WeightedSeqSpace.toFun⟩

@[ext]
theorem WeightedSeqSpace.ext {σ τ : WeightedSeqSpace E R} (h : ∀ j : ℕ, σ j = τ j) :
    σ = τ := by
  cases σ; cases τ
  simp only [WeightedSeqSpace.mk.injEq]
  exact funext h

@[simp]
theorem WeightedSeqSpace.coe_mk (f : ℕ → E)
    (hf : Summable fun j : ℕ ↦ |factorialWeight R j| * ‖f j‖) (j : ℕ) :
    (WeightedSeqSpace.mk f hf : ℕ → E) j = f j := rfl

instance : Zero (WeightedSeqSpace E R) :=
  ⟨⟨0, by simp⟩⟩

instance : Add (WeightedSeqSpace E R) :=
  ⟨fun σ τ ↦ ⟨fun j ↦ σ j + τ j, by
    refine Summable.of_nonneg_of_le (fun j ↦ by positivity) (fun j ↦ ?_)
      (σ.summable_weight.add τ.summable_weight)
    calc
      |factorialWeight R j| * ‖σ j + τ j‖
          ≤ |factorialWeight R j| * (‖σ j‖ + ‖τ j‖) :=
            mul_le_mul_of_nonneg_left (norm_add_le _ _) (abs_nonneg _)
      _ = |factorialWeight R j| * ‖σ j‖ + |factorialWeight R j| * ‖τ j‖ :=
            mul_add _ _ _⟩⟩

instance : Neg (WeightedSeqSpace E R) :=
  ⟨fun σ ↦ ⟨fun j ↦ -σ j, by simpa only [norm_neg] using σ.summable_weight⟩⟩

instance : Sub (WeightedSeqSpace E R) :=
  ⟨fun σ τ ↦ ⟨fun j ↦ σ j - τ j, by
    refine Summable.of_nonneg_of_le (fun j ↦ by positivity) (fun j ↦ ?_)
      (σ.summable_weight.add τ.summable_weight)
    calc
      |factorialWeight R j| * ‖σ j - τ j‖
          ≤ |factorialWeight R j| * (‖σ j‖ + ‖τ j‖) :=
            mul_le_mul_of_nonneg_left (norm_sub_le _ _) (abs_nonneg _)
      _ = |factorialWeight R j| * ‖σ j‖ + |factorialWeight R j| * ‖τ j‖ :=
            mul_add _ _ _⟩⟩

@[simp]
theorem WeightedSeqSpace.zero_apply (j : ℕ) : (0 : WeightedSeqSpace E R) j = 0 := rfl

@[simp]
theorem WeightedSeqSpace.add_apply (σ τ : WeightedSeqSpace E R) (j : ℕ) :
    (σ + τ) j = σ j + τ j := rfl

@[simp]
theorem WeightedSeqSpace.neg_apply (σ : WeightedSeqSpace E R) (j : ℕ) :
    (-σ) j = -σ j := rfl

@[simp]
theorem WeightedSeqSpace.sub_apply (σ τ : WeightedSeqSpace E R) (j : ℕ) :
    (σ - τ) j = σ j - τ j := rfl

instance WeightedSeqSpace.instAddCommGroup : AddCommGroup (WeightedSeqSpace E R) where
  add_assoc σ τ ρ := by ext j; simp [add_assoc]
  zero_add σ := by ext j; simp
  add_zero σ := by ext j; simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel σ := by ext j; simp
  add_comm σ τ := by ext j; simp [add_comm]
  sub_eq_add_neg σ τ := by ext j; simp [sub_eq_add_neg]

noncomputable instance WeightedSeqSpace.instNorm : Norm (WeightedSeqSpace E R) where
  norm σ := ∑' j : ℕ, factorialWeight R j * ‖σ j‖

/-- Definitional formula for the weighted factorial $\ell^1$ norm. -/
theorem WeightedSeqSpace.norm_def (σ : WeightedSeqSpace E R) :
    ‖σ‖ = ∑' j : ℕ, factorialWeight R j * ‖σ j‖ := rfl

variable [NormedSpace ℂ E]

instance : SMul ℂ (WeightedSeqSpace E R) :=
  ⟨fun c σ ↦ ⟨fun j ↦ c • σ j, by
    refine (σ.summable_weight.mul_left ‖c‖).congr fun j ↦ ?_
    rw [norm_smul]
    ring⟩⟩

@[simp]
theorem WeightedSeqSpace.smul_apply (c : ℂ) (σ : WeightedSeqSpace E R) (j : ℕ) :
    (c • σ) j = c • σ j := rfl

instance WeightedSeqSpace.instModuleComplex : Module ℂ (WeightedSeqSpace E R) where
  one_smul σ := by ext j; simp
  mul_smul c d σ := by ext j; simp [mul_smul]
  smul_zero c := by ext j; simp
  smul_add c σ τ := by ext j; simp [smul_add]
  add_smul c d σ := by ext j; simp [add_smul]
  zero_smul σ := by ext j; simp

end WeightedSeqSpaceAlgebra

section WeightedSeqSpaceNorm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {R : ℝ} [Fact (0 < R)]

omit [NormedSpace ℂ E] in
/-- When $R > 0$, the unsigned factorial weight series `factorialWeight R j * ‖σ j‖`
is summable. -/
theorem WeightedSeqSpace.summable_factorialWeight (σ : WeightedSeqSpace E R) :
    Summable fun j : ℕ ↦ factorialWeight R j * ‖σ j‖ := by
  have hR : 0 < R := Fact.out
  simpa only [abs_of_pos (factorialWeight_pos hR _)] using σ.summable_weight

/-- `NormedSpace.Core` witness for the weighted factorial $\ell^1$ norm on
`WeightedSeqSpace E R`. -/
theorem WeightedSeqSpace.normedSpaceCore :
    NormedSpace.Core ℂ (WeightedSeqSpace E R) where
  norm_nonneg σ := by
    have hR : 0 < R := Fact.out
    exact tsum_nonneg fun j ↦ mul_nonneg (factorialWeight_pos hR j).le (norm_nonneg _)
  norm_smul c σ := by
    simp only [WeightedSeqSpace.norm_def, WeightedSeqSpace.smul_apply, norm_smul]
    rw [← tsum_mul_left]
    exact tsum_congr fun j ↦ by ring
  norm_triangle σ τ := by
    simp only [WeightedSeqSpace.norm_def, WeightedSeqSpace.add_apply]
    have hle : (∑' j : ℕ, factorialWeight R j * ‖σ j + τ j‖) ≤
        ∑' j : ℕ, (factorialWeight R j * ‖σ j‖ + factorialWeight R j * ‖τ j‖) := by
      refine Summable.tsum_le_tsum (fun j ↦ ?_) (σ + τ).summable_factorialWeight
        (σ.summable_factorialWeight.add τ.summable_factorialWeight)
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (factorialWeight_pos Fact.out j).le
    exact hle.trans_eq (σ.summable_factorialWeight.tsum_add τ.summable_factorialWeight)
  norm_eq_zero_iff σ := by
    have hR : 0 < R := Fact.out
    refine ⟨fun h0 ↦ ?_, fun h0 ↦ by subst h0; simp [WeightedSeqSpace.norm_def]⟩
    ext j
    have hzero : factorialWeight R j * ‖σ j‖ = 0 :=
      le_antisymm
        ((σ.summable_factorialWeight.le_tsum j fun k _ ↦
          mul_nonneg (factorialWeight_pos hR k).le (norm_nonneg _)).trans_eq
            (by simpa [WeightedSeqSpace.norm_def] using h0))
        (mul_nonneg (factorialWeight_pos hR j).le (norm_nonneg _))
    exact norm_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left (factorialWeight_ne_zero hR j))

noncomputable instance WeightedSeqSpace.instNormedAddCommGroup :
    NormedAddCommGroup (WeightedSeqSpace E R) :=
  .ofCore WeightedSeqSpace.normedSpaceCore

noncomputable instance WeightedSeqSpace.instNormedSpace :
    NormedSpace ℂ (WeightedSeqSpace E R) :=
  .ofCore WeightedSeqSpace.normedSpaceCore

/-- Explicit $\mathbb{C}$-linear isometric equivalence identifying `WeightedSeqSpace E R` with
`lp (fun _ : ℕ ↦ E) 1` via $\sigma \mapsto (j!\,R^{-j}\,\sigma_j)_{j \in \mathbb{N}}$. -/
noncomputable def WeightedSeqSpace.toLpOne :
    WeightedSeqSpace E R ≃ₗᵢ[ℂ] lp (fun _ : ℕ ↦ E) 1 where
  toFun σ := ⟨(fun j ↦ (factorialWeight R j : ℂ) • σ j : PreLp (fun _ : ℕ ↦ E)), by
    change Memℓp (fun j : ℕ ↦ (factorialWeight R j : ℂ) • σ j) 1
    rw [memℓp_gen_iff (by norm_num)]
    have hR : 0 < R := Fact.out
    simpa only [ENNReal.toReal_one, Real.rpow_one, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (factorialWeight_pos hR _)] using σ.summable_factorialWeight⟩
  invFun x := ⟨fun j ↦ ((factorialWeight R j)⁻¹ : ℂ) • x j, by
    have hR : 0 < R := Fact.out
    have hx : Summable fun j : ℕ ↦ ‖x j‖ := by
      simpa using (memℓp_gen_iff (by norm_num)).mp x.2
    refine hx.congr fun j ↦ ?_
    have hw : 0 < factorialWeight R j := factorialWeight_pos hR j
    change ‖x j‖ = |factorialWeight R j| * ‖((factorialWeight R j : ℂ)⁻¹) • x j‖
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw,
      ← mul_assoc, mul_inv_cancel₀ hw.ne', one_mul]⟩
  left_inv σ := by
    have hR : 0 < R := Fact.out
    ext j
    change ((factorialWeight R j)⁻¹ : ℂ) • ((factorialWeight R j : ℂ) • σ j) = σ j
    rw [smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (factorialWeight_ne_zero hR j)),
      one_smul]
  right_inv x := by
    have hR : 0 < R := Fact.out
    ext j
    change (factorialWeight R j : ℂ) • (((factorialWeight R j)⁻¹ : ℂ) • x j) = x j
    rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (factorialWeight_ne_zero hR j)),
      one_smul]
  map_add' σ τ := by
    ext j
    rw [lp.coeFn_add, Pi.add_apply]
    exact smul_add _ _ _
  map_smul' c σ := by
    ext j
    rw [RingHom.id_apply, lp.coeFn_smul, Pi.smul_apply]
    exact smul_comm _ _ _
  norm_map' σ := by
    have hR : 0 < R := Fact.out
    dsimp only
    rw [lp.norm_eq_tsum_rpow (by norm_num), WeightedSeqSpace.norm_def]
    simp only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one]
    exact tsum_congr fun j ↦ by
      change ‖(factorialWeight R j : ℂ) • σ j‖ = factorialWeight R j * ‖σ j‖
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (factorialWeight_pos hR j)]

@[simp]
theorem WeightedSeqSpace.toLpOne_apply (σ : WeightedSeqSpace E R) (j : ℕ) :
    (WeightedSeqSpace.toLpOne σ) j = (factorialWeight R j : ℂ) • σ j := rfl

@[simp]
theorem WeightedSeqSpace.toLpOne_symm_apply (x : lp (fun _ : ℕ ↦ E) 1) (j : ℕ) :
    ((WeightedSeqSpace.toLpOne (E := E) (R := R)).symm x) j =
      ((factorialWeight R j)⁻¹ : ℂ) • x j := rfl

noncomputable instance WeightedSeqSpace.instCompleteSpace [CompleteSpace E] :
    CompleteSpace (WeightedSeqSpace E R) :=
  (WeightedSeqSpace.toLpOne (E := E) (R := R)).toIsometryEquiv.completeSpace_iff.mpr inferInstance

instance WeightedSeqSpace.instSeparableSpace [TopologicalSpace.SeparableSpace E] :
    TopologicalSpace.SeparableSpace (WeightedSeqSpace E R) :=
  let _ : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ E) 1) := separableSpace_lp_one_nat
  let h := (WeightedSeqSpace.toLpOne (E := E) (R := R)).symm
  h.surjective.denseRange.separableSpace h.continuous

omit [NormedSpace ℂ E] [Fact (0 < R)] in
/-- Single-coordinate element concentrated at index `j` with value `v`. -/
noncomputable def WeightedSeqSpace.single (R : ℝ) (j : ℕ) (v : E) : WeightedSeqSpace E R :=
  ⟨fun k ↦ if k = j then v else 0, by
    refine summable_of_ne_finset_zero (s := {j}) fun k hk ↦ ?_
    simp only [Finset.mem_singleton] at hk
    simp [hk]⟩

omit [NormedSpace ℂ E] [Fact (0 < R)] in
theorem WeightedSeqSpace.single_def (R : ℝ) (j : ℕ) (v : E) :
    (WeightedSeqSpace.single R j v : ℕ → E) = fun k ↦ if k = j then v else 0 := rfl

omit [NormedSpace ℂ E] [Fact (0 < R)] in
@[simp]
theorem WeightedSeqSpace.single_apply (R : ℝ) (j k : ℕ) (v : E) :
    (WeightedSeqSpace.single R j v : WeightedSeqSpace E R) k = if k = j then v else 0 := rfl

omit [NormedSpace ℂ E] [Fact (0 < R)] in
theorem WeightedSeqSpace.single_apply_self (R : ℝ) (j : ℕ) (v : E) :
    (WeightedSeqSpace.single R j v : WeightedSeqSpace E R) j = v := by
  simp

omit [NormedSpace ℂ E] [Fact (0 < R)] in
theorem WeightedSeqSpace.single_apply_ne (R : ℝ) {j k : ℕ} (hjk : k ≠ j) (v : E) :
    (WeightedSeqSpace.single R j v : WeightedSeqSpace E R) k = 0 := by
  simp [hjk]

omit [NormedSpace ℂ E] [Fact (0 < R)] in
/-- Norm of the single-coordinate sequence `WeightedSeqSpace.single R j v`. -/
theorem WeightedSeqSpace.norm_single (j : ℕ) (v : E) :
    ‖WeightedSeqSpace.single R j v‖ = factorialWeight R j * ‖v‖ := by
  rw [WeightedSeqSpace.norm_def, tsum_eq_single j]
  · simp
  · intro k hk
    simp [hk]

/-- Isometric embedding of the coefficient space $E$ into the $0$-th coordinate of
`WeightedSeqSpace E R`. -/
noncomputable def WeightedSeqSpace.singleZeroₗᵢ : E →ₗᵢ[ℂ] WeightedSeqSpace E R where
  toFun v := WeightedSeqSpace.single R 0 v
  map_add' u v := by
    ext k
    by_cases hk : k = 0
    · subst hk; simp
    · simp [hk]
  map_smul' c v := by
    ext k
    by_cases hk : k = 0
    · subst hk; simp
    · simp [hk]
  norm_map' v := by
    change ‖WeightedSeqSpace.single R 0 v‖ = ‖v‖
    rw [WeightedSeqSpace.norm_single, factorialWeight_zero, one_mul]

instance WeightedSeqSpace.instNontrivial [Nontrivial E] :
    Nontrivial (WeightedSeqSpace E R) :=
  (WeightedSeqSpace.singleZeroₗᵢ (E := E) (R := R)).injective.nontrivial

/-- If the coefficient space $E$ is not separable, then `WeightedSeqSpace E R` is not separable. -/
theorem not_separableSpace_weightedSeqSpace (hns : ¬ TopologicalSpace.SeparableSpace E) :
    ¬ TopologicalSpace.SeparableSpace (WeightedSeqSpace E R) := by
  intro hsep
  have _ : SecondCountableTopology (WeightedSeqSpace E R) :=
    UniformSpace.secondCountable_of_separable _
  have _ : SecondCountableTopology E :=
    (WeightedSeqSpace.singleZeroₗᵢ (E := E) (R := R)).isometry.isEmbedding
      |>.secondCountableTopology
  exact hns TopologicalSpace.SecondCountableTopology.to_separableSpace

omit [NormedSpace ℂ E] [Fact (0 < R)] in
/-- Predicate asserting that a sequence in `WeightedSeqSpace E R` vanishes from some index
onward. -/
def WeightedSeqSpace.isFinitelySupported (σ : WeightedSeqSpace E R) : Prop :=
  ∃ m : ℕ, ∀ j ≥ m, σ j = 0

omit [NormedSpace ℂ E] [Fact (0 < R)] in
theorem WeightedSeqSpace.isFinitelySupported_def (σ : WeightedSeqSpace E R) :
    σ.isFinitelySupported ↔ ∃ m : ℕ, ∀ j ≥ m, σ j = 0 := Iff.rfl

omit [NormedSpace ℂ E] [Fact (0 < R)] in
@[simp]
theorem WeightedSeqSpace.isFinitelySupported_iff (σ : WeightedSeqSpace E R) :
    σ.isFinitelySupported ↔ ∃ m : ℕ, ∀ j ≥ m, σ j = 0 := Iff.rfl

omit [NormedSpace ℂ E] [Fact (0 < R)] in
/-- Exact finite-sum norm formula for finitely supported sequences in `WeightedSeqSpace E R`. -/
theorem WeightedSeqSpace.norm_eq_sum_of_supp (σ : WeightedSeqSpace E R) {m : ℕ}
    (hm : ∀ j > m, σ j = 0) :
    ‖σ‖ = ∑ j ∈ Finset.range (m + 1), factorialWeight R j * ‖σ j‖ := by
  rw [WeightedSeqSpace.norm_def]
  refine tsum_eq_sum fun j hj ↦ ?_
  rw [Finset.mem_range, not_lt] at hj
  rw [hm j (Nat.lt_of_succ_le hj), norm_zero, mul_zero]

omit [NormedSpace ℂ E] [Fact (0 < R)] in
/-- Truncation of $\sigma \in \mathrm{WeightedSeqSpace}\;E\;R$ to indices $j < N$. -/
noncomputable def WeightedSeqSpace.trunc (σ : WeightedSeqSpace E R) (N : ℕ) :
    WeightedSeqSpace E R :=
  ⟨fun j ↦ if j < N then σ j else 0, by
    refine summable_of_ne_finset_zero (s := Finset.range N) fun j hj ↦ ?_
    rw [Finset.mem_range, not_lt] at hj
    simp [show ¬ j < N by omega]⟩

omit [NormedSpace ℂ E] [Fact (0 < R)] in
@[simp]
theorem WeightedSeqSpace.trunc_apply (σ : WeightedSeqSpace E R) (N j : ℕ) :
    σ.trunc N j = if j < N then σ j else 0 := rfl

omit [NormedSpace ℂ E] [Fact (0 < R)] in
theorem WeightedSeqSpace.isFinitelySupported_trunc (σ : WeightedSeqSpace E R) (N : ℕ) :
    (σ.trunc N).isFinitelySupported :=
  ⟨N, fun j hj ↦ by simp [show ¬ j < N by omega]⟩

/-- The finite truncations `σ.trunc N` converge to `σ` in the weighted $\ell^1$ norm. -/
theorem WeightedSeqSpace.tendsto_trunc (σ : WeightedSeqSpace E R) :
    Filter.Tendsto (fun N : ℕ ↦ σ.trunc N) Filter.atTop (nhds σ) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm : ∀ N : ℕ, ‖σ.trunc N - σ‖ =
      (∑' j : ℕ, factorialWeight R j * ‖σ j‖) -
        ∑ j ∈ Finset.range N, factorialWeight R j * ‖σ j‖ := fun N ↦ by
    rw [WeightedSeqSpace.norm_def]
    have hsum_diff : Summable fun j : ℕ ↦ factorialWeight R j * ‖(σ.trunc N - σ) j‖ :=
      (σ.trunc N - σ).summable_factorialWeight
    rw [← hsum_diff.sum_add_tsum_nat_add N]
    have hhead : ∑ j ∈ Finset.range N, factorialWeight R j * ‖(σ.trunc N - σ) j‖ = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [Finset.mem_range] at hj
        simp [hj]
    have htail : (∑' j : ℕ, factorialWeight R (j + N) * ‖(σ.trunc N - σ) (j + N)‖) =
        ∑' j : ℕ, factorialWeight R (j + N) * ‖σ (j + N)‖ := tsum_congr fun j ↦ by
      simp [show ¬ j + N < N by omega]
    rw [hhead, zero_add, htail]
    exact eq_sub_of_add_eq' (σ.summable_factorialWeight.sum_add_tsum_nat_add N)
  have hlim : Filter.Tendsto (fun N : ℕ ↦ (∑' j : ℕ, factorialWeight R j * ‖σ j‖) -
      ∑ j ∈ Finset.range N, factorialWeight R j * ‖σ j‖) Filter.atTop (nhds 0) := by
    simpa only [sub_self] using
      (tendsto_const_nhds (x := ∑' j : ℕ, factorialWeight R j * ‖σ j‖)).sub
        σ.summable_factorialWeight.hasSum.tendsto_sum_nat
  exact hlim.congr fun N ↦ (hnorm N).symm

/-- Finitely supported sequences are dense in `WeightedSeqSpace E R`. -/
theorem WeightedSeqSpace.dense_finitelySupported :
    Dense {σ : WeightedSeqSpace E R | σ.isFinitelySupported} := by
  intro σ
  rw [mem_closure_iff_seq_limit]
  exact ⟨fun N ↦ σ.trunc N, fun N ↦ σ.isFinitelySupported_trunc N, σ.tendsto_trunc⟩

omit [NormedSpace ℂ E] in
/-- Coordinatewise weighted norm bound
$j!\,R^{-j}\,\lVert \sigma_j \rVert \le \lVert \sigma \rVert$. -/
theorem WeightedSeqSpace.norm_coord_le (σ : WeightedSeqSpace E R) (j : ℕ) :
    factorialWeight R j * ‖σ j‖ ≤ ‖σ‖ := by
  have hR : 0 < R := Fact.out
  rw [WeightedSeqSpace.norm_def]
  exact σ.summable_factorialWeight.le_tsum j fun k _ ↦
    mul_nonneg (factorialWeight_pos hR k).le (norm_nonneg _)

omit [NormedSpace ℂ E] in
/-- Coordinatewise norm bound
$\lVert \sigma_j \rVert \le (j!\,R^{-j})^{-1}\,\lVert \sigma \rVert$. -/
theorem WeightedSeqSpace.coord_norm_le_inv_mul (σ : WeightedSeqSpace E R) (j : ℕ) :
    ‖σ j‖ ≤ (factorialWeight R j)⁻¹ * ‖σ‖ := by
  have hR : 0 < R := Fact.out
  have hw := factorialWeight_pos hR j
  calc
    ‖σ j‖ = (factorialWeight R j)⁻¹ * (factorialWeight R j * ‖σ j‖) := by
      rw [← mul_assoc, inv_mul_cancel₀ hw.ne', one_mul]
    _ ≤ (factorialWeight R j)⁻¹ * ‖σ‖ :=
      mul_le_mul_of_nonneg_left (σ.norm_coord_le j) (inv_pos.mpr hw).le

end WeightedSeqSpaceNorm

end WeightedSeqSpace

/-! ### Weighted shift operator and isometric right inverse -/

section WeightedOperators

private lemma factorialWeight_mul_succ (R : ℝ) [Fact (0 < R)] (j : ℕ) :
    factorialWeight R j * ((j + 1 : ℕ) : ℝ) = R * factorialWeight R (j + 1) := by
  have hR : 0 < R := Fact.out
  rw [factorialWeight_succ, Nat.cast_add, Nat.cast_one]
  have hcancel : R * ((j + 1 : ℝ) * R⁻¹ * factorialWeight R j) =
      (R * R⁻¹) * ((j + 1 : ℝ) * factorialWeight R j) := by ring
  rw [hcancel, mul_inv_cancel₀ hR.ne', one_mul, mul_comm]

private lemma factorialWeight_succ_mul_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (R : ℝ) (j : ℕ) (v : E) :
    factorialWeight R (j + 1) * ‖((j + 1 : ℂ))⁻¹ • v‖ =
      R⁻¹ * (factorialWeight R j * ‖v‖) := by
  rw [norm_smul, norm_inv,
    show (j : ℂ) + 1 = ((j + 1 : ℕ) : ℂ) by push_cast; rfl,
    Complex.norm_natCast, factorialWeight_succ]
  have hj1 : (j + 1 : ℝ) ≠ 0 := by positivity
  calc
    ((j + 1 : ℝ) * R⁻¹ * factorialWeight R j) * (((j + 1 : ℕ) : ℝ)⁻¹ * ‖v‖)
        = ((j + 1 : ℝ) * (j + 1 : ℝ)⁻¹) * (R⁻¹ * (factorialWeight R j * ‖v‖)) := by
          push_cast; ring
    _ = R⁻¹ * (factorialWeight R j * ‖v‖) := by rw [mul_inv_cancel₀ hj1, one_mul]

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] (R : ℝ) [Fact (0 < R)]

/-- Continuous $\mathbb{C}$-linear weighted backward shift $(S\sigma)_j = (j + 1)\,\sigma_{j+1}$
on `WeightedSeqSpace E R`, modeling $P - \lambda I$ on boundary-measure coefficients. -/
noncomputable def weightedShift :
    WeightedSeqSpace E R →L[ℂ] WeightedSeqSpace E R :=
  LinearMap.mkContinuous
    { toFun := fun σ ↦ ⟨fun j ↦ ((j + 1 : ℕ) : ℂ) • σ (j + 1), by
        have hR : 0 < R := Fact.out
        have h_eq :
            (fun j : ℕ ↦ |factorialWeight R j| * ‖((j + 1 : ℕ) : ℂ) • σ (j + 1)‖) =
            fun j : ℕ ↦ R * (factorialWeight R (j + 1) * ‖σ (j + 1)‖) := by
          ext j
          rw [abs_of_pos (factorialWeight_pos hR j), norm_smul, Complex.norm_natCast,
            ← mul_assoc, factorialWeight_mul_succ, mul_assoc]
        rw [h_eq]
        exact ((summable_nat_add_iff 1).mpr σ.summable_factorialWeight).mul_left R⟩
      map_add' := fun σ τ ↦ by
        ext j
        rw [WeightedSeqSpace.coe_mk, WeightedSeqSpace.add_apply, WeightedSeqSpace.coe_mk,
          WeightedSeqSpace.coe_mk, WeightedSeqSpace.add_apply, smul_add]
      map_smul' := fun c σ ↦ by
        ext j
        rw [RingHom.id_apply, WeightedSeqSpace.coe_mk, WeightedSeqSpace.smul_apply,
          WeightedSeqSpace.smul_apply, WeightedSeqSpace.coe_mk, smul_comm] }
    R
    fun σ ↦ by
      have hR : 0 < R := Fact.out
      rw [WeightedSeqSpace.norm_def, WeightedSeqSpace.norm_def]
      have h_eq :
          (fun j : ℕ ↦ factorialWeight R j * ‖((j + 1 : ℕ) : ℂ) • σ (j + 1)‖) =
          fun j : ℕ ↦ R * (factorialWeight R (j + 1) * ‖σ (j + 1)‖) := by
        ext j
        rw [norm_smul, Complex.norm_natCast, ← mul_assoc, factorialWeight_mul_succ, mul_assoc]
      change (∑' j : ℕ, factorialWeight R j * ‖((j + 1 : ℕ) : ℂ) • σ (j + 1)‖) ≤
        R * ∑' j : ℕ, factorialWeight R j * ‖σ j‖
      rw [h_eq, tsum_mul_left]
      refine mul_le_mul_of_nonneg_left ?_ hR.le
      rw [← σ.summable_factorialWeight.sum_add_tsum_nat_add 1, Finset.sum_range_one]
      exact le_add_of_nonneg_left (mul_nonneg (factorialWeight_pos hR 0).le (norm_nonneg _))

variable {E R}

theorem weightedShift_def (σ : WeightedSeqSpace E R) :
    (weightedShift E R σ : ℕ → E) = fun j ↦ ((j + 1 : ℕ) : ℂ) • σ (j + 1) :=
  funext fun _ ↦ rfl

@[simp]
theorem weightedShift_apply_coord (σ : WeightedSeqSpace E R) (j : ℕ) :
    weightedShift E R σ j = ((j + 1 : ℕ) : ℂ) • σ (j + 1) := rfl

/-- Operator norm bound $\lVert S \rVert \le R$ for `weightedShift E R`. -/
theorem opNorm_weightedShift_le : ‖weightedShift E R‖ ≤ R :=
  LinearMap.mkContinuous_norm_le _ (Fact.out : 0 < R).le _

/-- Norm bound $\lVert S\sigma \rVert \le R \lVert \sigma \rVert$ for `weightedShift E R`. -/
theorem norm_weightedShift_apply_le (σ : WeightedSeqSpace E R) :
    ‖weightedShift E R σ‖ ≤ R * ‖σ‖ :=
  (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right opNorm_weightedShift_le (norm_nonneg _))

/-- For $0 < R \le 1$, `weightedShift E R` is a contraction: $\lVert S \rVert \le 1$. -/
theorem opNorm_weightedShift_le_one (hR1 : R ≤ 1) : ‖weightedShift E R‖ ≤ 1 :=
  opNorm_weightedShift_le.trans hR1

/-- Coordinatewise formula for the $n$-th iterate of `weightedShift E R`. -/
theorem weightedShift_pow_apply_coord (n : ℕ) (σ : WeightedSeqSpace E R) (j : ℕ) :
    ((weightedShift E R ^ n) σ) j =
      (((j + n).factorial / j.factorial : ℕ) : ℂ) • σ (j + n) := by
  induction n generalizing j with
  | zero =>
    simp [Nat.div_self (Nat.factorial_pos j)]
  | succ n ih =>
    rw [Dynamics.clm_pow_apply_eq_iterate, Function.iterate_succ_apply',
      ← Dynamics.clm_pow_apply_eq_iterate, weightedShift_apply_coord, ih (j + 1), smul_smul]
    have hdvd : (j + 1).factorial ∣ (j + 1 + n).factorial :=
      Nat.factorial_dvd_factorial (by omega)
    have hmul : (j + 1) * ((j + 1 + n).factorial / (j + 1).factorial) =
        (j + (n + 1)).factorial / j.factorial := by
      apply Nat.eq_div_of_mul_eq_left (Nat.factorial_pos j).ne'
      calc
        (j + 1) * ((j + 1 + n).factorial / (j + 1).factorial) * j.factorial
            = ((j + 1 + n).factorial / (j + 1).factorial) * ((j + 1) * j.factorial) := by ring
        _ = ((j + 1 + n).factorial / (j + 1).factorial) * (j + 1).factorial := by
              rw [← Nat.factorial_succ]
        _ = (j + 1 + n).factorial := Nat.div_mul_cancel hdvd
        _ = (j + (n + 1)).factorial := by rw [add_assoc, add_comm 1 n]
    rw [← Nat.cast_mul, hmul, show j + 1 + n = j + (n + 1) by omega]

private lemma toLinearMap_pow_apply {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (A : Y →L[ℂ] Y) (n : ℕ) (y : Y) :
    (A.toLinearMap ^ n) y = (A ^ n) y := by
  induction n generalizing y with
  | zero => simp
  | succ n ih => simp [pow_succ', ih]

/-- Membership in $\ker(S^n)$ is equivalent to vanishing on all coordinates $j \ge n$. -/
theorem mem_ker_pow_weightedShift_iff (n : ℕ) (σ : WeightedSeqSpace E R) :
    σ ∈ LinearMap.ker ((weightedShift E R).toLinearMap ^ n) ↔ ∀ j ≥ n, σ j = 0 := by
  rw [LinearMap.mem_ker, toLinearMap_pow_apply]
  have hpow : (weightedShift E R ^ n) σ = 0 ↔ ∀ k : ℕ, ((weightedShift E R ^ n) σ) k = 0 :=
    ⟨fun h k ↦ by simp [h], fun h ↦ by ext k; exact h k⟩
  rw [hpow]
  constructor
  · intro h k hk
    have hk0 := h (k - n)
    rw [weightedShift_pow_apply_coord, Nat.sub_add_cancel hk] at hk0
    have hc_pos : 0 < (k.factorial / (k - n).factorial : ℕ) :=
      Nat.div_pos (Nat.factorial_le (by omega)) (Nat.factorial_pos _)
    have hc_ne : (((k.factorial / (k - n).factorial : ℕ) : ℂ)) ≠ 0 :=
      Nat.cast_ne_zero.mpr hc_pos.ne'
    exact (smul_eq_zero.mp hk0).resolve_left hc_ne
  · intro h k
    rw [weightedShift_pow_apply_coord, h (k + n) (by omega), smul_zero]

/-- The generalized kernel $\bigcup_{n \in \mathbb{N}} \ker(S^n)$ is dense in
`WeightedSeqSpace E R`. -/
theorem dense_iUnion_ker_pow_weightedShift :
    Dense (⋃ n : ℕ, (LinearMap.ker ((weightedShift E R).toLinearMap ^ n) :
      Set (WeightedSeqSpace E R))) := by
  have heq : (⋃ n : ℕ, (LinearMap.ker ((weightedShift E R).toLinearMap ^ n) :
      Set (WeightedSeqSpace E R))) = {σ : WeightedSeqSpace E R | σ.isFinitelySupported} := by
    ext σ
    simp only [Set.mem_iUnion, SetLike.mem_coe, mem_ker_pow_weightedShift_iff, Set.mem_ofPred_eq,
      WeightedSeqSpace.isFinitelySupported_iff]
  rw [heq]
  exact WeightedSeqSpace.dense_finitelySupported

variable (E R)

/-- Continuous $\mathbb{C}$-linear right inverse $R_{\mathrm{inv}}$ of `weightedShift E R`,
sending $\sigma$ to $(0, \sigma_0, \frac{1}{2}\sigma_1, \frac{1}{3}\sigma_2, \dots)$, with exact
norm scaling $\lVert R_{\mathrm{inv}} \sigma \rVert = R^{-1} \lVert \sigma \rVert$. -/
noncomputable def weightedRightInv :
    WeightedSeqSpace E R →L[ℂ] WeightedSeqSpace E R :=
  LinearMap.mkContinuous
    { toFun := fun σ ↦
        ⟨fun j ↦ match j with | 0 => 0 | j + 1 => ((j + 1 : ℂ))⁻¹ • σ j, by
          have hR : 0 < R := Fact.out
          rw [← summable_nat_add_iff 1]
          have h_eq : (fun j : ℕ ↦ |factorialWeight R (j + 1)| *
              ‖((j + 1 : ℂ))⁻¹ • σ j‖) =
              fun j : ℕ ↦ R⁻¹ * (factorialWeight R j * ‖σ j‖) := by
            ext j
            rw [abs_of_pos (factorialWeight_pos hR _), factorialWeight_succ_mul_inv]
          simpa [h_eq] using σ.summable_factorialWeight.mul_left R⁻¹⟩
      map_add' := fun σ τ ↦ by
        ext j
        cases j with
        | zero => simp
        | succ j =>
          change ((j + 1 : ℂ))⁻¹ • (σ + τ) j =
            ((j + 1 : ℂ))⁻¹ • σ j + ((j + 1 : ℂ))⁻¹ • τ j
          rw [WeightedSeqSpace.add_apply, smul_add]
      map_smul' := fun c σ ↦ by
        ext j
        cases j with
        | zero => simp
        | succ j =>
          change ((j + 1 : ℂ))⁻¹ • (c • σ) j = c • (((j + 1 : ℂ))⁻¹ • σ j)
          rw [WeightedSeqSpace.smul_apply, smul_comm] }
    R⁻¹
    fun σ ↦ by
      rw [WeightedSeqSpace.norm_def, WeightedSeqSpace.norm_def]
      have h_eq :
          (fun j : ℕ ↦ factorialWeight R (j + 1) * ‖((j + 1 : ℂ))⁻¹ • σ j‖) =
          fun j : ℕ ↦ R⁻¹ * (factorialWeight R j * ‖σ j‖) := by
        ext j; exact factorialWeight_succ_mul_inv R j (σ j)
      have hsum : Summable fun j : ℕ ↦ factorialWeight R j *
          ‖(match j with | 0 => (0 : E) | j + 1 => ((j + 1 : ℂ))⁻¹ • σ j)‖ := by
        rw [← summable_nat_add_iff 1]
        simpa [h_eq] using σ.summable_factorialWeight.mul_left R⁻¹
      change (∑' j : ℕ, factorialWeight R j *
        ‖(match j with | 0 => (0 : E) | j + 1 => ((j + 1 : ℂ))⁻¹ • σ j)‖) ≤
        R⁻¹ * ∑' j : ℕ, factorialWeight R j * ‖σ j‖
      rw [← hsum.sum_add_tsum_nat_add 1, Finset.sum_range_one]
      simp [h_eq, tsum_mul_left]

variable {E R}

theorem weightedRightInv_def (σ : WeightedSeqSpace E R) :
    (weightedRightInv E R σ : ℕ → E) =
      fun j ↦ match j with | 0 => 0 | j + 1 => ((j + 1 : ℂ))⁻¹ • σ j :=
  funext fun _ ↦ rfl

@[simp]
theorem weightedRightInv_apply_zero (σ : WeightedSeqSpace E R) :
    weightedRightInv E R σ 0 = 0 := rfl

@[simp]
theorem weightedRightInv_apply_succ (σ : WeightedSeqSpace E R) (j : ℕ) :
    weightedRightInv E R σ (j + 1) = ((j + 1 : ℂ))⁻¹ • σ j := rfl

/-- `weightedRightInv E R` is an exact right inverse of `weightedShift E R`. -/
@[simp]
theorem weightedShift_weightedRightInv (σ : WeightedSeqSpace E R) :
    weightedShift E R (weightedRightInv E R σ) = σ := by
  ext j
  rw [weightedShift_apply_coord, weightedRightInv_apply_succ, smul_smul]
  have hj1 : ((j + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
  rw [show (j : ℂ) + 1 = ((j + 1 : ℕ) : ℂ) by push_cast; rfl, mul_inv_cancel₀ hj1, one_smul]

/-- Operator norm bound $\lVert R_{\mathrm{inv}} \rVert \le R^{-1}$. -/
theorem opNorm_weightedRightInv_le : ‖weightedRightInv E R‖ ≤ R⁻¹ :=
  LinearMap.mkContinuous_norm_le _ (inv_pos.mpr Fact.out).le _

/-- Exact norm scaling $\lVert R_{\mathrm{inv}} \sigma \rVert = R^{-1} \lVert \sigma \rVert$ for
`weightedRightInv E R`. -/
theorem norm_weightedRightInv_apply (σ : WeightedSeqSpace E R) :
    ‖weightedRightInv E R σ‖ = R⁻¹ * ‖σ‖ := by
  have hle1 : ‖weightedRightInv E R σ‖ ≤ R⁻¹ * ‖σ‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right opNorm_weightedRightInv_le (norm_nonneg _))
  have hle2 : ‖σ‖ ≤ R * ‖weightedRightInv E R σ‖ := by
    calc
      ‖σ‖ = ‖weightedShift E R (weightedRightInv E R σ)‖ := by
        rw [weightedShift_weightedRightInv]
      _ ≤ R * ‖weightedRightInv E R σ‖ := norm_weightedShift_apply_le _
  have hR : 0 < R := Fact.out
  exact le_antisymm hle1 (by
    calc
      R⁻¹ * ‖σ‖ ≤ R⁻¹ * (R * ‖weightedRightInv E R σ‖) :=
        mul_le_mul_of_nonneg_left hle2 (inv_pos.mpr hR).le
      _ = (R⁻¹ * R) * ‖weightedRightInv E R σ‖ := by ring
      _ = ‖weightedRightInv E R σ‖ := by rw [inv_mul_cancel₀ hR.ne', one_mul])

/-- At $R = 1$, `weightedRightInv E 1` is an exact isometry. -/
theorem norm_weightedRightInv_apply_one (σ : WeightedSeqSpace E 1) :
    ‖weightedRightInv E 1 σ‖ = ‖σ‖ := by
  rw [norm_weightedRightInv_apply, inv_one, one_mul]

/-- `weightedShift E R` is surjective on `WeightedSeqSpace E R`. -/
theorem surjective_weightedShift : Function.Surjective (weightedShift E R) := fun σ ↦
  ⟨weightedRightInv E R σ, weightedShift_weightedRightInv σ⟩

end WeightedOperators

/-! ### Dynamics of `weightedShift` and `exp (t • weightedShift)` -/

section WeightedDynamics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {R : ℝ} [Fact (0 < R)]

/-- For $0 < R \le 1$, every forward orbit $(S^n \sigma)_{n \in \mathbb{N}}$ of `weightedShift E R`
converges to $0$ in norm. -/
theorem tendsto_weightedShift_pow_zero (hR1 : R ≤ 1) (σ : WeightedSeqSpace E R) :
    Filter.Tendsto (fun n : ℕ ↦ (weightedShift E R ^ n) σ) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_nhds.mp σ.tendsto_trunc ε hε).exists
  refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
  have htrunc_zero : (weightedShift E R ^ n) (σ.trunc N) = 0 := by
    rw [← toLinearMap_pow_apply, ← LinearMap.mem_ker, mem_ker_pow_weightedShift_iff]
    intro j hj
    simp [show ¬ j < N by omega]
  have hdiff : (weightedShift E R ^ n) σ = (weightedShift E R ^ n) (σ - σ.trunc N) := by
    rw [map_sub, htrunc_zero, sub_zero]
  rw [dist_zero_right, hdiff]
  have hpow_le : ‖weightedShift E R ^ n‖ ≤ 1 := by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp only [pow_zero]
      exact ContinuousLinearMap.norm_id_le
    · refine (norm_pow_le' _ (Nat.pos_of_ne_zero hn0)).trans ?_
      exact (pow_le_pow_left₀ (norm_nonneg _)
        (opNorm_weightedShift_le_one hR1) n).trans_eq (one_pow n)
  calc
    ‖(weightedShift E R ^ n) (σ - σ.trunc N)‖
        ≤ ‖weightedShift E R ^ n‖ * ‖σ - σ.trunc N‖ :=
          ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * ‖σ - σ.trunc N‖ :=
          mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _)
    _ = dist (σ.trunc N) σ := by rw [one_mul, dist_comm, dist_eq_norm]
    _ < ε := hN

/-- For $0 < R \le 1$ and nontrivial $E$, `weightedShift E R` is not hypercyclic. -/
theorem not_isHypercyclic_weightedShift [Nontrivial E] (hR1 : R ≤ 1) :
    ¬ Dynamics.IsHypercyclic (weightedShift E R) :=
  Dynamics.not_isHypercyclic_of_tendsto_zero (tendsto_weightedShift_pow_zero hR1)

/-- For any complex Banach space $E$ and $R > 0$, $\exp(t S)$ is topologically mixing on
`WeightedSeqSpace E R` for every $t \in \mathbb{C} \setminus \{0\}$. -/
theorem isTopologicallyMixing_exp_weightedShift [CompleteSpace E] {t : ℂ} (ht : t ≠ 0) :
    Dynamics.IsTopologicallyMixing (⇑(NormedSpace.exp (t • weightedShift E R))) :=
  Dynamics.isTopologicallyMixing_exp_of_surjective_dense_iUnion_ker_pow
    surjective_weightedShift dense_iUnion_ker_pow_weightedShift ht

/-- For any separable complex Banach space $E$ and $R > 0$, $\exp(t S)$ is hypercyclic on
`WeightedSeqSpace E R` for every $t \in \mathbb{C} \setminus \{0\}$. -/
theorem isHypercyclic_exp_weightedShift [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
    {t : ℂ} (ht : t ≠ 0) :
    Dynamics.IsHypercyclic (NormedSpace.exp (t • weightedShift E R)) :=
  Dynamics.isHypercyclic_exp_of_surjective_dense_iUnion_ker_pow
    surjective_weightedShift dense_iUnion_ker_pow_weightedShift ht

/-- If $E$ is not separable, no continuous $\mathbb{C}$-linear operator on `WeightedSeqSpace E R`
is hypercyclic. -/
theorem not_isHypercyclic_any_of_not_separableSpace
    (hns : ¬ TopologicalSpace.SeparableSpace E)
    (U : WeightedSeqSpace E R →L[ℂ] WeightedSeqSpace E R) :
    ¬ Dynamics.IsHypercyclic U :=
  Dynamics.not_isHypercyclic_of_not_separableSpace (not_separableSpace_weightedSeqSpace hns) U

end WeightedDynamics

/-! ### Homogeneous tree boundary coefficient spaces -/

section HomogeneousTreeBoundary

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] (hG : G.IsTree)

/-- The Banach space `ComplexMeasureBanach (hG.GeodesicRay o)` of all complex Borel measures on
the visual boundary of a $(q+1)$-regular tree with $q \ge 2$ is not separable. -/
theorem not_separableSpace_complexMeasureBanach_geodesicRay {q : ℕ}
    (hreg : G.IsRegularOfDegree (q + 1)) (hq : 2 ≤ q) (o : V) :
    ¬ TopologicalSpace.SeparableSpace (ComplexMeasureBanach (hG.GeodesicRay o)) :=
  not_separableSpace_complexMeasureBanach_of_not_countable
    (hG.not_countable_geodesicRay hreg hq o)

/-- For any $(q+1)$-regular tree with $q \ge 2$ and $R > 0$, the weighted sequence space over
`ComplexMeasureBanach (hG.GeodesicRay o)` is not separable. -/
theorem not_separableSpace_weightedSeqSpace_complexMeasureBanach {q : ℕ}
    (hreg : G.IsRegularOfDegree (q + 1)) (hq : 2 ≤ q) (o : V) (R : ℝ) [Fact (0 < R)] :
    ¬ TopologicalSpace.SeparableSpace
      (WeightedSeqSpace (ComplexMeasureBanach (hG.GeodesicRay o)) R) :=
  not_separableSpace_weightedSeqSpace
    (not_separableSpace_complexMeasureBanach_geodesicRay hG hreg hq o)

/-- On a $(q+1)$-regular tree with $q \ge 2$, no continuous $\mathbb{C}$-linear operator on
`WeightedSeqSpace (ComplexMeasureBanach (hG.GeodesicRay o)) R` is hypercyclic (including
$\exp(t S)$). -/
theorem not_isHypercyclic_weightedSeqSpace_complexMeasureBanach {q : ℕ}
    (hreg : G.IsRegularOfDegree (q + 1)) (hq : 2 ≤ q) (o : V) (R : ℝ) [Fact (0 < R)]
    (U : WeightedSeqSpace (ComplexMeasureBanach (hG.GeodesicRay o)) R →L[ℂ]
      WeightedSeqSpace (ComplexMeasureBanach (hG.GeodesicRay o)) R) :
    ¬ Dynamics.IsHypercyclic U :=
  not_isHypercyclic_any_of_not_separableSpace
    (not_separableSpace_complexMeasureBanach_geodesicRay hG hreg hq o) U

/-- On a $(q+1)$-regular tree ($q \ge 1$), the complex $L^1$ space of the uniform boundary
probability measure is nontrivial. -/
theorem nontrivial_lp_one_boundaryUniformMeasure {q : ℕ}
    (hreg : G.IsRegularOfDegree (q + 1)) (hq : 1 ≤ q) (o : V) :
    Nontrivial (Lp ℂ 1 (hG.boundaryUniformMeasure hreg hq o)) := by
  let ν := hG.boundaryUniformMeasure hreg hq o
  let f : Lp ℂ 1 ν := (memLp_const (1 : ℂ)).toLp (fun _ ↦ (1 : ℂ))
  refine ⟨⟨f, 0, fun hf0 ↦ ?_⟩⟩
  have h1 : (fun _ : hG.GeodesicRay o ↦ (1 : ℂ)) =ᵐ[ν] 0 :=
    (memLp_const (1 : ℂ)).coeFn_toLp.symm.trans (hf0 ▸ Lp.coeFn_zero ℂ 1 ν)
  have hnull : ν Set.univ = 0 := by
    have h0 : ∀ᵐ x ∂ν, (1 : ℂ) = 0 := h1
    rw [ae_iff] at h0
    simp at h0
  have huniv : ν Set.univ = 1 := measure_univ
  rw [hnull] at huniv
  exact zero_ne_one huniv

/-- On a $(q+1)$-regular tree ($q \ge 1$), the canonical $L^1$ subspace of boundary densities
embeds isometrically into `ComplexMeasureBanach (hG.GeodesicRay o)`. -/
noncomputable def boundaryUniformLpOneToComplexMeasure {q : ℕ}
    (hreg : G.IsRegularOfDegree (q + 1)) (hq : 1 ≤ q) (o : V) :
    Lp ℂ 1 (hG.boundaryUniformMeasure hreg hq o) →ₗᵢ[ℂ]
      ComplexMeasureBanach (hG.GeodesicRay o) :=
  lpOneToComplexMeasure (hG.boundaryUniformMeasure hreg hq o)

/-- On the separable $L^1$ boundary-measure coefficient space of a $(q+1)$-regular tree
($q \ge 1$), `weightedShift` is not hypercyclic for $0 < R \le 1$. -/
theorem not_isHypercyclic_weightedShift_boundaryUniformLpOne {q : ℕ}
    (hreg : G.IsRegularOfDegree (q + 1)) (hq : 1 ≤ q) (o : V) {R : ℝ} [Fact (0 < R)]
    (hR1 : R ≤ 1) :
    ¬ Dynamics.IsHypercyclic
      (weightedShift (Lp ℂ 1 (hG.boundaryUniformMeasure hreg hq o)) R) :=
  let _ : Nontrivial (Lp ℂ 1 (hG.boundaryUniformMeasure hreg hq o)) :=
    nontrivial_lp_one_boundaryUniformMeasure hG hreg hq o
  not_isHypercyclic_weightedShift hR1

/-- On the $L^1$ boundary-measure coefficient space of a $(q+1)$-regular tree ($q \ge 1$),
$\exp(t S)$ is topologically mixing for every $t \in \mathbb{C} \setminus \{0\}$. -/
theorem isTopologicallyMixing_exp_weightedShift_boundaryUniformLpOne {q : ℕ}
    (hreg : G.IsRegularOfDegree (q + 1)) (hq : 1 ≤ q) (o : V) (R : ℝ) [Fact (0 < R)]
    {t : ℂ} (ht : t ≠ 0) :
    Dynamics.IsTopologicallyMixing
      (⇑(NormedSpace.exp
        (t • weightedShift (Lp ℂ 1 (hG.boundaryUniformMeasure hreg hq o)) R))) :=
  isTopologicallyMixing_exp_weightedShift ht

/-- On the separable $L^1$ boundary-measure coefficient space of a $(q+1)$-regular tree
($q \ge 1$), $\exp(t S)$ is hypercyclic for every $t \in \mathbb{C} \setminus \{0\}$. -/
theorem isHypercyclic_exp_weightedShift_boundaryUniformLpOne {q : ℕ}
    (hreg : G.IsRegularOfDegree (q + 1)) (hq : 1 ≤ q) (o : V) (R : ℝ) [Fact (0 < R)]
    {t : ℂ} (ht : t ≠ 0) :
    Dynamics.IsHypercyclic
      (NormedSpace.exp
        (t • weightedShift (Lp ℂ 1 (hG.boundaryUniformMeasure hreg hq o)) R)) :=
  let _ : TopologicalSpace.SeparableSpace (Lp ℂ 1 (hG.boundaryUniformMeasure hreg hq o)) :=
    hG.separableSpace_Lp_boundaryUniformMeasure hreg hq o 1 ENNReal.one_ne_top
  isHypercyclic_exp_weightedShift ht

end HomogeneousTreeBoundary

end Papers.«arxiv_2202_07772»
