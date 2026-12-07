module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Wayne A. Johnson, "Exponential Hilbert series
and hierarchical log-linear models", arXiv:2211.03765 (v2), https://arxiv.org/abs/2211.03765v2.
Original paper copyright (c) 2022 Wayne A. Johnson, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.RealRowSpan
public import PaperLib.Statistics.ExponentialFamily.Basic
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.MeasureTheory.Measure.Count
public import TauCeti.Analysis.Convex.StdSimplex

/-!
# Discrete Log-Linear Models and Parametric Exponential Families

This module formalizes Section 1.1 of `arXiv:2211.03765v2`: discrete log-linear probability models
associated to integer design matrices, their equivalence with positive monomial parameterizations
and additive discrete exponential families, the canonical-carrier bridge to
`PaperLib.Statistics.ExponentialFamily.Basic`, and the degree-two interaction example, all under
standard Lean axioms.

Given finite index types `κ` and `Ω` and an integer matrix `A : Matrix κ Ω ℤ` whose real row span
`A.realRowSpan` (imported from `PaperLib.LinearAlgebra.Matrix.RealRowSpan`) contains the
all-ones vector `1 : Ω → ℝ`:

1. **Probability simplex and intrinsic relative interior**: `probSimplex Ω` is the range of weight
   vectors of `Convexity.StdSimplex ℝ Ω`, and `probSimplexInterior Ω` is its intrinsic interior
   `intrinsicInterior ℝ (probSimplex Ω)`. For finite `Ω`, `probSimplexInterior Ω` consists
   precisely of strictly positive probability distributions summing to `1`
   (`mem_probSimplexInterior_iff`) and coincides with
   `probSimplex Ω \ TauCeti.stdSimplexBoundary Ω` (`probSimplexInterior_eq_diff_boundary`).
2. **Log-linear models and positive monomial parameterizations**: `logLinearModel A` cuts out
   distributions `p ∈ probSimplexInterior Ω` with `(fun x ↦ Real.log (p x)) ∈ A.realRowSpan`.
   Under `(1 : Ω → ℝ) ∈ A.realRowSpan`, `logLinearModel A` equals the image of positive parameter
   vectors `θ : κ → ℝ` (`∀ j, 0 < θ j`) under the normalized monomial distribution
   `logLinearParamDist A θ` (`logLinearModel_eq_paramDist_image`).
3. **Additive exponential-family parameterization and canonical bridge**: `expFamilyCumulant A η`
   and `expFamilyDist A η` formalize `ϕ(η) = log (∑ x, exp ((ηᵀ A) x))` and
   `p_η(x) = exp ((ηᵀ A) x - ϕ(η))`. Under `θ_j = exp (η_j)`,
   `expFamilyDist A η = logLinearParamDist A (fun j ↦ Real.exp (η j))`
   (`expFamilyDist_eq_logLinearParamDist_exp`) and `logLinearModel A = Set.range (expFamilyDist A)`
   (`logLinearModel_eq_expFamilyDist_image`). On `MeasureTheory.Measure.count` with carrier `1`,
   they match `ProbabilityTheory.logPartition`, `ProbabilityTheory.expFamilyPDFReal`, and
   `ProbabilityTheory.expFamilyMeasure` (for `Fin q` and any `e : κ ≃ Fin q`).
4. **Degree-two interaction example**: `quadraticInteractionMatrix` formalizes the `2 × 3`
   degree-two interaction matrix with rows `(2, 1, 0)` and `(0, 1, 2)`, verifying rank `2` and
   interaction monomials `θ 0 ^ 2`, `θ 0 * θ 1`, `θ 1 ^ 2`.

## Main declarations

- `Papers.arxiv_2211_03765.probSimplex`, `Papers.arxiv_2211_03765.mem_probSimplex_iff`,
  `Papers.arxiv_2211_03765.probSimplexInterior`,
  `Papers.arxiv_2211_03765.mem_probSimplexInterior_iff`,
  `Papers.arxiv_2211_03765.probSimplexInterior_eq_diff_boundary`,
  `Papers.arxiv_2211_03765.probSimplexInterior_nonempty`.
- `Papers.arxiv_2211_03765.logLinearModel`, `Papers.arxiv_2211_03765.mem_logLinearModel_iff`,
  `Papers.arxiv_2211_03765.logLinearPartitionFn`,
  `Papers.arxiv_2211_03765.logLinearPartitionFn_pos`,
  `Papers.arxiv_2211_03765.logLinearParamDist`,
  `Papers.arxiv_2211_03765.log_logLinearParamDist_eq`,
  `Papers.arxiv_2211_03765.logLinearModel_eq_paramDist_image`,
  `Papers.arxiv_2211_03765.logLinearModel_nonempty`.
- `Papers.arxiv_2211_03765.expFamilyCumulant`, `Papers.arxiv_2211_03765.expFamilyDist`,
  `Papers.arxiv_2211_03765.log_expFamilyDist_eq`,
  `Papers.arxiv_2211_03765.expFamilyCumulant_eq_log_logLinearPartitionFn_exp`,
  `Papers.arxiv_2211_03765.expFamilyDist_eq_logLinearParamDist_exp`,
  `Papers.arxiv_2211_03765.expFamilyDist_mem_probSimplexInterior`,
  `Papers.arxiv_2211_03765.logLinearModel_eq_expFamilyDist_image`,
  `Papers.arxiv_2211_03765.expFamilyCumulant_eq_logPartition_count_equiv`,
  `Papers.arxiv_2211_03765.expFamilyDist_eq_expFamilyPDFReal_count_equiv`,
  `Papers.arxiv_2211_03765.isProbabilityMeasure_expFamilyMeasure_count_equiv`,
  `Papers.arxiv_2211_03765.expFamilyCumulant_eq_logPartition_count`,
  `Papers.arxiv_2211_03765.expFamilyDist_eq_expFamilyPDFReal_count`,
  `Papers.arxiv_2211_03765.isProbabilityMeasure_expFamilyMeasure_count`.
- `Papers.arxiv_2211_03765.quadraticInteractionMatrix`,
  `Papers.arxiv_2211_03765.one_mem_realRowSpan_quadraticInteractionMatrix`,
  `Papers.arxiv_2211_03765.rank_quadraticInteractionMatrix`,
  `Papers.arxiv_2211_03765.quadraticInteractionMatrix_monomial_zero`,
  `Papers.arxiv_2211_03765.quadraticInteractionMatrix_monomial_one`,
  `Papers.arxiv_2211_03765.quadraticInteractionMatrix_monomial_two`,
  `Papers.arxiv_2211_03765.logLinearPartitionFn_quadraticInteractionMatrix`,
  `Papers.arxiv_2211_03765.logLinearParamDist_mem_logLinearModel_quadraticInteractionMatrix`,
  `Papers.arxiv_2211_03765.sec1_cumulant_formula_mismatch`.

## Source correspondence

- `arXiv:2211.03765v2`, Section 1.1 (Definition of $\mathcal{M}_A$, Equation `(1.1)`, exponential
  family and monomial parameterizations): `logLinearModel`, `logLinearPartitionFn`,
  `logLinearParamDist`, `log_logLinearParamDist_eq`, `logLinearModel_eq_paramDist_image`,
  `expFamilyCumulant`, `expFamilyDist`, `log_expFamilyDist_eq`,
  `expFamilyCumulant_eq_log_logLinearPartitionFn_exp`,
  `expFamilyDist_eq_logLinearParamDist_exp`, `logLinearModel_eq_expFamilyDist_image`,
  `expFamilyCumulant_eq_logPartition_count_equiv`, `expFamilyDist_eq_expFamilyPDFReal_count_equiv`,
  `isProbabilityMeasure_expFamilyMeasure_count_equiv`, `expFamilyCumulant_eq_logPartition_count`,
  `expFamilyDist_eq_expFamilyPDFReal_count`, `isProbabilityMeasure_expFamilyMeasure_count`,
  and `sec1_cumulant_formula_mismatch`.
- `arXiv:2211.03765v2`, Section 1.1 (degree-two interaction example):
  `quadraticInteractionMatrix`, `one_mem_realRowSpan_quadraticInteractionMatrix`,
  `rank_quadraticInteractionMatrix`, `quadraticInteractionMatrix_monomial_zero`,
  `quadraticInteractionMatrix_monomial_one`, `quadraticInteractionMatrix_monomial_two`,
  `logLinearPartitionFn_quadraticInteractionMatrix`,
  `logLinearParamDist_mem_logLinearModel_quadraticInteractionMatrix`.

## Formalization notes

- In `arXiv:2211.03765v2` (`main.tex:74`), the displayed cumulant function for a general discrete
  exponential family is printed as $\log\bigl(1 + \sum_{x=1}^{r-1} e^{\eta_x}\bigr)$ (the standard
  multinomial cumulant with $k = r - 1$ canonical parameters), rather than the general normalizing
  log-partition function $\phi(\eta) = \log\bigl(\sum_{x \in \Omega} e^{\eta^t T(x)}\bigr)$.
  We formalize the true cumulant in `expFamilyCumulant` and verify the discrepancy concretely on
  `quadraticInteractionMatrix` at `η = ![1, 0]` in `sec1_cumulant_formula_mismatch`.
-/

public section

namespace Papers.arxiv_2211_03765

open Function Module Set Topology

/-! ### Probability simplex and relative interior -/

section Simplex

/-- The probability simplex on `Ω`, realized as the range of weight functions of
`Convexity.StdSimplex ℝ Ω` in `Ω → ℝ`. -/
def probSimplex (Ω : Type*) : Set (Ω → ℝ) :=
  Set.range (fun s : Convexity.StdSimplex ℝ Ω ↦ (s.weights : Ω → ℝ))

/-- Unfolding formula for `probSimplex`. -/
theorem probSimplex_def (Ω : Type*) :
    probSimplex Ω = Set.range (fun s : Convexity.StdSimplex ℝ Ω ↦ (s.weights : Ω → ℝ)) := by
  rw [probSimplex]

/-- On a finite state space `Ω`, a vector `p : Ω → ℝ` lies in `probSimplex Ω` if and only if its
coordinates are nonnegative and sum to `1`. -/
@[simp, grind =]
theorem mem_probSimplex_iff {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} :
    p ∈ probSimplex Ω ↔ (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1 := by
  rw [probSimplex_def, Convexity.StdSimplex.mem_range_toFun_comp_weights_iff]

/-- The relative interior of the probability simplex on `Ω`, defined via `intrinsicInterior ℝ`. -/
def probSimplexInterior (Ω : Type*) : Set (Ω → ℝ) :=
  intrinsicInterior ℝ (probSimplex Ω)

/-- Unfolding formula for `probSimplexInterior`. -/
theorem probSimplexInterior_def (Ω : Type*) :
    probSimplexInterior Ω = intrinsicInterior ℝ (probSimplex Ω) := by
  rw [probSimplexInterior]

/-- Every point of `probSimplexInterior Ω` belongs to `probSimplex Ω`. -/
theorem probSimplexInterior_subset_probSimplex (Ω : Type*) :
    probSimplexInterior Ω ⊆ probSimplex Ω :=
  intrinsicInterior_subset

private lemma mem_affineSpan_probSimplex_iff {Ω : Type*} [Fintype Ω] [Nonempty Ω] {p : Ω → ℝ} :
    p ∈ affineSpan ℝ (probSimplex Ω) ↔ ∑ x, p x = 1 := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty Ω›
  let e₀ : Ω → ℝ := Pi.single x₀ 1
  have hsingle (x : Ω) : (Pi.single x (1 : ℝ) : Ω → ℝ) ∈ probSimplex Ω := by
    rw [mem_probSimplex_iff]
    refine ⟨fun y ↦ ?_, by simp⟩
    rcases eq_or_ne y x with rfl | hy <;> simp [*]
  constructor
  · intro hp
    let sumLM : (Ω → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun q ↦ ∑ x, q x
        map_add' := fun q₁ q₂ ↦ Finset.sum_add_distrib
        map_smul' := fun c q ↦ by simp [Finset.mul_sum] }
    let H : AffineSubspace ℝ (Ω → ℝ) := AffineSubspace.mk' e₀ (LinearMap.ker sumLM)
    have hsub : probSimplex Ω ⊆ (H : Set (Ω → ℝ)) := by
      intro q hq
      rw [mem_probSimplex_iff] at hq
      rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.mem_ker]
      change ∑ x, (q x - e₀ x) = 0
      simp [e₀, Finset.sum_sub_distrib, hq.2]
    have hpH : p ∈ H := affineSpan_le.mpr hsub hp
    rw [AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.mem_ker] at hpH
    change ∑ x, (p x - e₀ x) = 0 at hpH
    rw [Finset.sum_sub_distrib, (mem_probSimplex_iff.mp (hsingle x₀)).2, sub_eq_zero] at hpH
    exact hpH
  · intro hsum
    let f : Ω → (Ω → ℝ) := fun x ↦ Pi.single x 1
    have hcomb : Finset.univ.affineCombination ℝ f p = p := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum]
      ext y
      simp [f, Pi.single_apply]
    rw [← hcomb]
    exact affineSpan_mono ℝ (Set.range_subset_iff.mpr hsingle)
      (affineCombination_mem_affineSpan hsum f)

/-- On a finite state space `Ω`, a vector `p : Ω → ℝ` lies in `probSimplexInterior Ω` if and only
if all its coordinates are strictly positive and sum to `1`. -/
@[simp, grind =]
theorem mem_probSimplexInterior_iff {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} :
    p ∈ probSimplexInterior Ω ↔ (∀ x, 0 < p x) ∧ ∑ x, p x = 1 := by
  rcases isEmpty_or_nonempty Ω with hEmpty | hNonempty
  · have hemp : probSimplex Ω = ∅ := by
      ext q
      simp [mem_probSimplex_iff]
    simp [probSimplexInterior_def, hemp]
  · classical
    rw [probSimplexInterior_def, mem_intrinsicInterior]
    let A := affineSpan ℝ (probSimplex Ω)
    constructor
    · rintro ⟨y, hy_int, rfl⟩
      have hy_mem : (y : Ω → ℝ) ∈ probSimplex Ω := Set.mem_preimage.mp (interior_subset hy_int)
      rw [mem_probSimplex_iff] at hy_mem
      refine ⟨fun x₀ ↦ ?_, hy_mem.2⟩
      by_contra hx₀_not_pos
      have hy0 : (y : Ω → ℝ) x₀ = 0 := le_antisymm (not_lt.mp hx₀_not_pos) (hy_mem.1 x₀)
      have hex_ne : ∃ x₁ : Ω, x₁ ≠ x₀ := by
        by_contra hall
        push Not at hall
        have hsum0 : ∑ x : Ω, (y : Ω → ℝ) x = (y : Ω → ℝ) x₀ := by
          rw [Finset.sum_eq_single x₀ (fun x _ hx ↦ False.elim (hx (hall x)))
            (fun h ↦ False.elim (h (Finset.mem_univ x₀)))]
        linarith [hy_mem.2]
      obtain ⟨x₁, hx₁⟩ := hex_ne
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy_int)
      let v : Ω → ℝ := Pi.single x₁ (ε / 2) - Pi.single x₀ (ε / 2)
      let q : Ω → ℝ := (y : Ω → ℝ) + v
      have hqA : q ∈ A := by
        rw [mem_affineSpan_probSimplex_iff]
        simp [q, v, Finset.sum_add_distrib, Finset.sum_sub_distrib, hy_mem.2]
      have hdist : dist (⟨q, hqA⟩ : A) y < ε := by
        change ‖q - (y : Ω → ℝ)‖ < ε
        have hqsub : q - (y : Ω → ℝ) = v := add_sub_cancel_left _ _
        rw [hqsub, pi_norm_lt_iff hε]
        intro x
        by_cases h0 : x = x₀
        · subst h0
          simp only [v, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne hx₁.symm, zero_sub,
            Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hε)]
          linarith
        · by_cases h1 : x = x₁
          · subst h1
            simp only [v, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne h0, sub_zero,
              Real.norm_eq_abs, abs_of_pos (half_pos hε)]
            linarith
          · simp [v, h0, h1, hε]
      have hq_mem : q ∈ probSimplex Ω := hball hdist
      have hq0_nonneg : 0 ≤ q x₀ := (mem_probSimplex_iff.mp hq_mem).1 x₀
      have hq0_val : q x₀ = -(ε / 2) := by
        simp [q, v, hy0, hx₁.symm]
      linarith
    · rintro ⟨hpos, hsum⟩
      have hpA : p ∈ A := mem_affineSpan_probSimplex_iff.mpr hsum
      refine ⟨⟨p, hpA⟩, ?_, rfl⟩
      let U : Set A := ⋂ x : Ω, {z : A | 0 < (z : Ω → ℝ) x}
      have hU_open : IsOpen U :=
        isOpen_iInter_of_finite fun x ↦
          isOpen_lt continuous_const ((continuous_apply x).comp continuous_subtype_val)
      have hU_sub : U ⊆ ((↑) : A → (Ω → ℝ)) ⁻¹' probSimplex Ω := by
        intro z hz
        rw [Set.mem_preimage, mem_probSimplex_iff]
        exact ⟨fun x ↦ (Set.mem_iInter.mp hz x).le, mem_affineSpan_probSimplex_iff.mp z.2⟩
      exact mem_interior.mpr ⟨U, hU_sub, hU_open, Set.mem_iInter.mpr hpos⟩

/-- On a finite state space `Ω`, the relative interior `probSimplexInterior Ω` equals
`probSimplex Ω` minus its relative boundary `TauCeti.stdSimplexBoundary Ω`. -/
theorem probSimplexInterior_eq_diff_boundary (Ω : Type*) [Finite Ω] :
    probSimplexInterior Ω = probSimplex Ω \ TauCeti.stdSimplexBoundary Ω := by
  cases nonempty_fintype Ω
  ext p
  simp only [mem_probSimplexInterior_iff, Set.mem_sdiff, TauCeti.mem_stdSimplexBoundary,
    ← probSimplex_def, mem_probSimplex_iff]
  constructor
  · rintro ⟨hpos, hsum⟩
    exact ⟨⟨fun x ↦ (hpos x).le, hsum⟩, fun ⟨_, x, hx⟩ ↦ (hpos x).ne' hx⟩
  · rintro ⟨⟨hnonneg, hsum⟩, hnot⟩
    refine ⟨fun x ↦ lt_of_le_of_ne (hnonneg x) fun hx ↦ hnot ⟨⟨hnonneg, hsum⟩, x, hx.symm⟩,
      hsum⟩

/-- On a nonempty finite state space `Ω`, `probSimplexInterior Ω` is nonempty (witnessed by the
uniform distribution). -/
theorem probSimplexInterior_nonempty (Ω : Type*) [Finite Ω] [Nonempty Ω] :
    (probSimplexInterior Ω).Nonempty := by
  cases nonempty_fintype Ω
  have hc : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨fun _ ↦ (Fintype.card Ω : ℝ)⁻¹, ?_⟩
  rw [mem_probSimplexInterior_iff]
  refine ⟨fun _ ↦ inv_pos.mpr hc, ?_⟩
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hc.ne']

end Simplex

/-! ### Log-linear models and positive monomial exponential family parameterization -/

section LogLinearModel

variable {κ Ω : Type*}

/-- The discrete log-linear model associated to an integer design matrix `A : Matrix κ Ω ℤ`:
the set of strictly positive probability distributions `p ∈ probSimplexInterior Ω` whose
componentwise logarithm lies in `A.realRowSpan`. -/
def logLinearModel (A : Matrix κ Ω ℤ) : Set (Ω → ℝ) :=
  {p ∈ probSimplexInterior Ω | (fun x ↦ Real.log (p x)) ∈ A.realRowSpan}

/-- Unfolding formula for `logLinearModel`. -/
theorem logLinearModel_def (A : Matrix κ Ω ℤ) :
    logLinearModel A = {p ∈ probSimplexInterior Ω | (fun x ↦ Real.log (p x)) ∈ A.realRowSpan} := by
  rw [logLinearModel]

/-- Membership characterization for `logLinearModel`. -/
@[simp, grind =]
theorem mem_logLinearModel_iff {A : Matrix κ Ω ℤ} {p : Ω → ℝ} :
    p ∈ logLinearModel A ↔
      p ∈ probSimplexInterior Ω ∧ (fun x ↦ Real.log (p x)) ∈ A.realRowSpan := by
  rw [logLinearModel_def]
  rfl

/-- Every distribution in `logLinearModel A` lies in `probSimplexInterior Ω`. -/
theorem logLinearModel_subset_probSimplexInterior (A : Matrix κ Ω ℤ) :
    logLinearModel A ⊆ probSimplexInterior Ω :=
  fun _ hp ↦ (mem_logLinearModel_iff.mp hp).1

/-- The normalizing constant (partition function) `Z(θ) = ∑ x : Ω, ∏ j : κ, θ j ^ (A j x)` of the
monomial parameterization associated to `A : Matrix κ Ω ℤ`. -/
noncomputable def logLinearPartitionFn [Fintype κ] [Fintype Ω] (A : Matrix κ Ω ℤ)
    (θ : κ → ℝ) : ℝ :=
  ∑ x : Ω, ∏ j : κ, θ j ^ (A j x)

/-- Unfolding formula for `logLinearPartitionFn`. -/
theorem logLinearPartitionFn_def [Fintype κ] [Fintype Ω] (A : Matrix κ Ω ℤ) (θ : κ → ℝ) :
    logLinearPartitionFn A θ = ∑ x : Ω, ∏ j : κ, θ j ^ (A j x) := by
  rw [logLinearPartitionFn]

/-- For positive parameters `θ` (`∀ j, 0 < θ j`) on a nonempty finite state space `Ω`, the
partition function `logLinearPartitionFn A θ` is strictly positive. -/
theorem logLinearPartitionFn_pos [Fintype κ] [Fintype Ω] [Nonempty Ω] (A : Matrix κ Ω ℤ)
    {θ : κ → ℝ} (hθ : ∀ j, 0 < θ j) : 0 < logLinearPartitionFn A θ := by
  rw [logLinearPartitionFn_def]
  exact Finset.sum_pos (fun x _ ↦ Finset.prod_pos fun j _ ↦ zpow_pos (hθ j) (A j x))
    Finset.univ_nonempty

/-- The normalized monomial probability distribution `p_θ(x) = (∏ j, θ j ^ (A j x)) / Z(θ)`
associated to `A : Matrix κ Ω ℤ` and parameter vector `θ : κ → ℝ`. -/
noncomputable def logLinearParamDist [Fintype κ] [Fintype Ω] (A : Matrix κ Ω ℤ)
    (θ : κ → ℝ) : Ω → ℝ :=
  fun x ↦ (∏ j : κ, θ j ^ (A j x)) / logLinearPartitionFn A θ

/-- Unfolding formula for `logLinearParamDist`. -/
theorem logLinearParamDist_def [Fintype κ] [Fintype Ω] (A : Matrix κ Ω ℤ) (θ : κ → ℝ) :
    logLinearParamDist A θ = fun x ↦ (∏ j : κ, θ j ^ (A j x)) / logLinearPartitionFn A θ := by
  ext x
  rw [logLinearParamDist]

/-- Pointwise evaluation of `logLinearParamDist`. -/
@[simp, grind =]
theorem logLinearParamDist_apply [Fintype κ] [Fintype Ω] (A : Matrix κ Ω ℤ) (θ : κ → ℝ) (x : Ω) :
    logLinearParamDist A θ x = (∏ j : κ, θ j ^ (A j x)) / logLinearPartitionFn A θ := by
  rw [logLinearParamDist]

/-- For positive parameters `θ` on a nonempty finite state space `Ω`, `logLinearParamDist A θ`
belongs to `probSimplexInterior Ω`. -/
theorem logLinearParamDist_mem_probSimplexInterior [Fintype κ] [Fintype Ω] [Nonempty Ω]
    (A : Matrix κ Ω ℤ) {θ : κ → ℝ} (hθ : ∀ j, 0 < θ j) :
    logLinearParamDist A θ ∈ probSimplexInterior Ω := by
  have hZ : 0 < logLinearPartitionFn A θ := logLinearPartitionFn_pos A hθ
  rw [mem_probSimplexInterior_iff]
  refine ⟨fun x ↦ ?_, ?_⟩
  · rw [logLinearParamDist_apply]
    exact div_pos (Finset.prod_pos fun j _ ↦ zpow_pos (hθ j) (A j x)) hZ
  · simp only [logLinearParamDist_apply, ← Finset.sum_div, ← logLinearPartitionFn_def]
    exact div_self hZ.ne'

/-- Logarithmic expansion of `logLinearParamDist A θ`: for positive parameters `θ` on a nonempty
finite state space `Ω`, `log (p_θ x) = ((log θ)ᵀ A) x - log Z(θ)`. -/
theorem log_logLinearParamDist_eq [Fintype κ] [Fintype Ω] [Nonempty Ω] (A : Matrix κ Ω ℤ)
    {θ : κ → ℝ} (hθ : ∀ j, 0 < θ j) (x : Ω) :
    Real.log (logLinearParamDist A θ x) =
      ((A.map (Int.castRingHom ℝ)).vecMul (fun j ↦ Real.log (θ j))) x -
        Real.log (logLinearPartitionFn A θ) := by
  have hprod : 0 < ∏ j : κ, θ j ^ (A j x) :=
    Finset.prod_pos fun j _ ↦ zpow_pos (hθ j) (A j x)
  have hZ : 0 < logLinearPartitionFn A θ := logLinearPartitionFn_pos A hθ
  rw [logLinearParamDist_apply, Real.log_div hprod.ne' hZ.ne',
    Real.log_prod fun j _ ↦ (zpow_pos (hθ j) (A j x)).ne']
  congr 1
  simp only [Real.log_zpow, Matrix.vecMul, dotProduct, Matrix.map_apply, eq_intCast, mul_comm]

/-- **Parametric characterization of discrete log-linear models.** When `Ω` is finite and nonempty
and the all-ones vector `1 : Ω → ℝ` lies in `A.realRowSpan`, `logLinearModel A` coincides with the
family of monomial distributions `logLinearParamDist A θ` indexed by positive parameter vectors
`θ : κ → ℝ`. -/
theorem logLinearModel_eq_paramDist_image [Fintype κ] [Fintype Ω] [Nonempty Ω]
    {A : Matrix κ Ω ℤ} (h1 : (1 : Ω → ℝ) ∈ A.realRowSpan) :
    logLinearModel A = {p | ∃ θ : κ → ℝ, (∀ j, 0 < θ j) ∧ p = logLinearParamDist A θ} := by
  ext p
  simp only [mem_logLinearModel_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hp_int, hlog⟩
    obtain ⟨hp_pos, hp_sum⟩ := mem_probSimplexInterior_iff.mp hp_int
    obtain ⟨η, hη⟩ := Matrix.mem_realRowSpan_iff_exists_vecMul.mp hlog
    let θ : κ → ℝ := fun j ↦ Real.exp (η j)
    have hθ : ∀ j, 0 < θ j := fun j ↦ Real.exp_pos (η j)
    have hmon (x : Ω) : (∏ j : κ, θ j ^ (A j x)) = p x := by
      have hterm (j : κ) : θ j ^ (A j x) = Real.exp (η j * (A j x : ℝ)) :=
        (Real.exp_log (zpow_pos (hθ j) (A j x))).symm.trans <| by
          rw [Real.log_zpow, Real.log_exp, mul_comm]
      calc
        (∏ j : κ, θ j ^ (A j x)) = ∏ j : κ, Real.exp (η j * (A j x : ℝ)) :=
          Finset.prod_congr rfl fun j _ ↦ hterm j
        _ = Real.exp (∑ j : κ, η j * (A j x : ℝ)) := (Real.exp_sum _ _).symm
        _ = Real.exp (((A.map (Int.castRingHom ℝ)).vecMul η) x) := by
          simp [Matrix.vecMul, dotProduct]
        _ = Real.exp (Real.log (p x)) := by rw [hη]
        _ = p x := Real.exp_log (hp_pos x)
    have hZ : logLinearPartitionFn A θ = 1 := by
      simp only [logLinearPartitionFn_def, hmon, hp_sum]
    refine ⟨θ, hθ, ?_⟩
    ext x
    rw [logLinearParamDist_apply, hmon, hZ, div_one]
  · rintro ⟨θ, hθ, rfl⟩
    refine ⟨logLinearParamDist_mem_probSimplexInterior A hθ, ?_⟩
    have hfun : (fun x ↦ Real.log (logLinearParamDist A θ x)) =
        (A.map (Int.castRingHom ℝ)).vecMul (fun j ↦ Real.log (θ j)) -
          Real.log (logLinearPartitionFn A θ) • (1 : Ω → ℝ) := by
      ext x
      rw [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
        log_logLinearParamDist_eq A hθ x]
    rw [hfun]
    exact Submodule.sub_mem _
      (Matrix.mem_realRowSpan_iff_exists_vecMul.mpr ⟨_, rfl⟩)
      (Submodule.smul_mem _ _ h1)

/-- Under `[Nonempty Ω]` and `(1 : Ω → ℝ) ∈ A.realRowSpan`, `logLinearModel A` is nonempty. -/
theorem logLinearModel_nonempty [Finite κ] [Finite Ω] [Nonempty Ω]
    {A : Matrix κ Ω ℤ} (h1 : (1 : Ω → ℝ) ∈ A.realRowSpan) :
    (logLinearModel A).Nonempty := by
  cases nonempty_fintype κ
  cases nonempty_fintype Ω
  rw [logLinearModel_eq_paramDist_image h1]
  exact ⟨logLinearParamDist A (fun _ ↦ 1), ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one, rfl⟩⟩

end LogLinearModel

/-! ### Additive exponential-family parameterization of discrete log-linear models -/

section ExpFamily

variable {κ Ω : Type*}

/-- Cumulant (log-partition) function `ϕ(η) = log (∑ x : Ω, exp ((ηᵀ A) x))` of the discrete
exponential family with integer sufficient-statistic matrix `A : Matrix κ Ω ℤ` and natural
parameter vector `η : κ → ℝ`. When `Ω` is nonempty, the sum of exponentials is strictly
positive. -/
noncomputable def expFamilyCumulant [Fintype κ] [Fintype Ω] (A : Matrix κ Ω ℤ) (η : κ → ℝ) : ℝ :=
  Real.log (∑ x : Ω, Real.exp (((A.map (Int.castRingHom ℝ)).vecMul η) x))

/-- Unfolding formula for `expFamilyCumulant`. -/
theorem expFamilyCumulant_def [Fintype κ] [Fintype Ω] (A : Matrix κ Ω ℤ) (η : κ → ℝ) :
    expFamilyCumulant A η =
      Real.log (∑ x : Ω, Real.exp (((A.map (Int.castRingHom ℝ)).vecMul η) x)) := by
  rw [expFamilyCumulant]

/-- Probability density `p_η(x) = exp ((ηᵀ A) x - ϕ(η))` of the discrete exponential family
associated to `A : Matrix κ Ω ℤ` and natural parameter vector `η : κ → ℝ`. -/
noncomputable def expFamilyDist [Fintype κ] [Fintype Ω] (A : Matrix κ Ω ℤ) (η : κ → ℝ) : Ω → ℝ :=
  fun x ↦ Real.exp (((A.map (Int.castRingHom ℝ)).vecMul η) x - expFamilyCumulant A η)

/-- Unfolding formula for `expFamilyDist`. -/
theorem expFamilyDist_def [Fintype κ] [Fintype Ω] (A : Matrix κ Ω ℤ) (η : κ → ℝ) :
    expFamilyDist A η =
      fun x ↦ Real.exp (((A.map (Int.castRingHom ℝ)).vecMul η) x - expFamilyCumulant A η) := by
  ext x
  rw [expFamilyDist]

/-- Pointwise evaluation of `expFamilyDist`. -/
@[simp, grind =]
theorem expFamilyDist_apply [Fintype κ] [Fintype Ω] (A : Matrix κ Ω ℤ) (η : κ → ℝ) (x : Ω) :
    expFamilyDist A η x =
      Real.exp (((A.map (Int.castRingHom ℝ)).vecMul η) x - expFamilyCumulant A η) := by
  rw [expFamilyDist]

/-- Logarithmic linear form of `expFamilyDist`: `log (p_η x) = (ηᵀ A) x - ϕ(η)`. -/
theorem log_expFamilyDist_eq [Fintype κ] [Fintype Ω] (A : Matrix κ Ω ℤ) (η : κ → ℝ) (x : Ω) :
    Real.log (expFamilyDist A η x) =
      ((A.map (Int.castRingHom ℝ)).vecMul η) x - expFamilyCumulant A η := by
  rw [expFamilyDist_apply, Real.log_exp]

private lemma exp_vecMul_eq_prod_exp_zpow [Fintype κ] (A : Matrix κ Ω ℤ) (η : κ → ℝ) (x : Ω) :
    Real.exp (((A.map (Int.castRingHom ℝ)).vecMul η) x) = ∏ j : κ, (Real.exp (η j)) ^ (A j x) := by
  have hterm (j : κ) : Real.exp (η j * (A j x : ℝ)) = (Real.exp (η j)) ^ (A j x) := by
    rw [← Real.exp_log (zpow_pos (Real.exp_pos (η j)) (A j x)), Real.log_zpow, Real.log_exp,
      mul_comm]
  calc
    Real.exp (((A.map (Int.castRingHom ℝ)).vecMul η) x) =
        Real.exp (∑ j : κ, η j * (A j x : ℝ)) := by simp [Matrix.vecMul, dotProduct]
    _ = ∏ j : κ, Real.exp (η j * (A j x : ℝ)) := Real.exp_sum _ _
    _ = ∏ j : κ, (Real.exp (η j)) ^ (A j x) := Finset.prod_congr rfl fun j _ ↦ hterm j

/-- Under the exponential reparameterization `θ_j = exp (η_j)`, the cumulant `expFamilyCumulant A η`
equals `log (logLinearPartitionFn A θ)`. -/
theorem expFamilyCumulant_eq_log_logLinearPartitionFn_exp [Fintype κ] [Fintype Ω]
    (A : Matrix κ Ω ℤ) (η : κ → ℝ) :
    expFamilyCumulant A η = Real.log (logLinearPartitionFn A (fun j ↦ Real.exp (η j))) := by
  rw [expFamilyCumulant_def, logLinearPartitionFn_def]
  exact congrArg Real.log (Finset.sum_congr rfl fun x _ ↦ exp_vecMul_eq_prod_exp_zpow A η x)

/-- Under the exponential reparameterization `θ_j = exp (η_j)`, the additive exponential-family
distribution `expFamilyDist A η` coincides with the monomial distribution
`logLinearParamDist A (fun j ↦ exp (η j))`. -/
theorem expFamilyDist_eq_logLinearParamDist_exp [Fintype κ] [Fintype Ω]
    (A : Matrix κ Ω ℤ) (η : κ → ℝ) :
    expFamilyDist A η = logLinearParamDist A (fun j ↦ Real.exp (η j)) := by
  ext x
  have : Nonempty Ω := ⟨x⟩
  have hZ : 0 < logLinearPartitionFn A (fun j ↦ Real.exp (η j)) :=
    logLinearPartitionFn_pos A (fun j ↦ Real.exp_pos (η j))
  rw [expFamilyDist_apply, expFamilyCumulant_eq_log_logLinearPartitionFn_exp, Real.exp_sub,
    Real.exp_log hZ, exp_vecMul_eq_prod_exp_zpow, logLinearParamDist_apply]

/-- On a nonempty finite state space `Ω`, `expFamilyDist A η` belongs to `probSimplexInterior Ω`
for every natural parameter vector `η : κ → ℝ`. -/
theorem expFamilyDist_mem_probSimplexInterior [Fintype κ] [Fintype Ω] [Nonempty Ω]
    (A : Matrix κ Ω ℤ) (η : κ → ℝ) : expFamilyDist A η ∈ probSimplexInterior Ω := by
  rw [expFamilyDist_eq_logLinearParamDist_exp]
  exact logLinearParamDist_mem_probSimplexInterior A (fun j ↦ Real.exp_pos (η j))

/-- When `Ω` is finite and nonempty and `(1 : Ω → ℝ) ∈ A.realRowSpan`, the discrete log-linear model
`logLinearModel A` equals the range of `expFamilyDist A` over all natural parameters `η : κ → ℝ`. -/
theorem logLinearModel_eq_expFamilyDist_image [Fintype κ] [Fintype Ω] [Nonempty Ω]
    {A : Matrix κ Ω ℤ} (h1 : (1 : Ω → ℝ) ∈ A.realRowSpan) :
    logLinearModel A = Set.range (expFamilyDist A) := by
  rw [logLinearModel_eq_paramDist_image h1]
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_range]
  refine ⟨?_, ?_⟩
  · rintro ⟨θ, hθ, rfl⟩
    refine ⟨fun j ↦ Real.log (θ j), ?_⟩
    rw [expFamilyDist_eq_logLinearParamDist_exp]
    exact congrArg (logLinearParamDist A) (funext fun j ↦ Real.exp_log (hθ j))
  · rintro ⟨η, rfl⟩
    exact ⟨fun j ↦ Real.exp (η j), fun j ↦ Real.exp_pos (η j),
      expFamilyDist_eq_logLinearParamDist_exp A η⟩

/-- Bridge equating `expFamilyCumulant` to `ProbabilityTheory.logPartition` via `e : κ ≃ Fin q`. -/
theorem expFamilyCumulant_eq_logPartition_count_equiv {q : ℕ} [Fintype κ] [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (e : κ ≃ Fin q)
    (A : Matrix κ Ω ℤ) (η : κ → ℝ) :
    expFamilyCumulant A η =
      ProbabilityTheory.logPartition MeasureTheory.Measure.count (fun _ ↦ (1 : ℝ))
        (fun x j ↦ (A (e.symm j) x : ℝ)) (fun j ↦ η (e.symm j)) := by
  rw [expFamilyCumulant_def, ProbabilityTheory.logPartition_def,
    ProbabilityTheory.partitionFn_def, MeasureTheory.integral_count]
  refine congrArg Real.log (Finset.sum_congr rfl fun x _ ↦ ?_)
  rw [ProbabilityTheory.expFamilyIntegrand_apply, one_mul]
  simpa [Matrix.vecMul, dotProduct] using
    congrArg Real.exp (Equiv.sum_comp e.symm (fun k ↦ η k * (A k x : ℝ))).symm

/-- Bridge equating `expFamilyDist` to `ProbabilityTheory.expFamilyPDFReal` via `e : κ ≃ Fin q`. -/
theorem expFamilyDist_eq_expFamilyPDFReal_count_equiv {q : ℕ} [Fintype κ] [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (e : κ ≃ Fin q)
    (A : Matrix κ Ω ℤ) (η : κ → ℝ) :
    expFamilyDist A η =
      ProbabilityTheory.expFamilyPDFReal MeasureTheory.Measure.count (fun _ ↦ (1 : ℝ))
        (fun x j ↦ (A (e.symm j) x : ℝ)) (fun j ↦ η (e.symm j)) := by
  ext x
  rw [expFamilyDist_apply, ProbabilityTheory.expFamilyPDFReal_apply, one_mul,
    expFamilyCumulant_eq_logPartition_count_equiv e]
  congr 2
  simpa [Matrix.vecMul, dotProduct] using
    (Equiv.sum_comp e.symm (fun k ↦ η k * (A k x : ℝ))).symm

/-- For `e : κ ≃ Fin q` on nonempty finite `Ω`, `expFamilyMeasure` on `Measure.count` is a
probability measure. -/
theorem isProbabilityMeasure_expFamilyMeasure_count_equiv {q : ℕ} [Finite Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Nonempty Ω] (e : κ ≃ Fin q)
    (A : Matrix κ Ω ℤ) (η : κ → ℝ) :
    MeasureTheory.IsProbabilityMeasure
      (ProbabilityTheory.expFamilyMeasure MeasureTheory.Measure.count (fun _ ↦ (1 : ℝ))
        (fun x j ↦ (A (e.symm j) x : ℝ)) (fun j ↦ η (e.symm j))) := by
  cases nonempty_fintype Ω
  have : MeasureTheory.IsFiniteMeasure (MeasureTheory.Measure.count : MeasureTheory.Measure Ω) :=
    ⟨by rw [MeasureTheory.Measure.count_apply_lt_top]; exact Set.finite_univ⟩
  refine ProbabilityTheory.isProbabilityMeasure_expFamilyMeasure (fun _ ↦ zero_le_one)
    ⟨MeasureTheory.Integrable.of_finite, ?_⟩
  rw [ProbabilityTheory.partitionFn_def, MeasureTheory.integral_count]
  exact Finset.sum_pos (fun x _ ↦ by
    rw [ProbabilityTheory.expFamilyIntegrand_apply, one_mul]; exact Real.exp_pos _)
    Finset.univ_nonempty

/-- Bridge equating `expFamilyCumulant` on `Fin q` to `ProbabilityTheory.logPartition`. -/
theorem expFamilyCumulant_eq_logPartition_count {q : ℕ} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (A : Matrix (Fin q) Ω ℤ) (η : Fin q → ℝ) :
    expFamilyCumulant A η =
      ProbabilityTheory.logPartition MeasureTheory.Measure.count (fun _ ↦ (1 : ℝ))
        (fun x j ↦ (A j x : ℝ)) η :=
  expFamilyCumulant_eq_logPartition_count_equiv (Equiv.refl (Fin q)) A η

/-- Bridge equating `expFamilyDist` on `Fin q` to `ProbabilityTheory.expFamilyPDFReal`. -/
theorem expFamilyDist_eq_expFamilyPDFReal_count {q : ℕ} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (A : Matrix (Fin q) Ω ℤ) (η : Fin q → ℝ) :
    expFamilyDist A η =
      ProbabilityTheory.expFamilyPDFReal MeasureTheory.Measure.count (fun _ ↦ (1 : ℝ))
        (fun x j ↦ (A j x : ℝ)) η :=
  expFamilyDist_eq_expFamilyPDFReal_count_equiv (Equiv.refl (Fin q)) A η

/-- On nonempty finite `Ω`, `expFamilyMeasure` on `Measure.count` is a probability measure. -/
theorem isProbabilityMeasure_expFamilyMeasure_count {q : ℕ} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Nonempty Ω] (A : Matrix (Fin q) Ω ℤ) (η : Fin q → ℝ) :
    MeasureTheory.IsProbabilityMeasure
      (ProbabilityTheory.expFamilyMeasure MeasureTheory.Measure.count (fun _ ↦ (1 : ℝ))
        (fun x j ↦ (A j x : ℝ)) η) :=
  isProbabilityMeasure_expFamilyMeasure_count_equiv (Equiv.refl (Fin q)) A η

end ExpFamily

/-! ### Degree-two interaction example -/

section QuadraticInteractionExample

/-- The `2 × 3` integer design matrix with rows `(2, 1, 0)` and `(0, 1, 2)` representing all
degree-two interaction factors between two variables. -/
def quadraticInteractionMatrix : Matrix (Fin 2) (Fin 3) ℤ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 2
    | 0, 1 => 1
    | 0, 2 => 0
    | 1, 0 => 0
    | 1, 1 => 1
    | 1, 2 => 2

/-- Unfolding formula for `quadraticInteractionMatrix`. -/
theorem quadraticInteractionMatrix_def :
    quadraticInteractionMatrix =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => 2
        | 0, 1 => 1
        | 0, 2 => 0
        | 1, 0 => 0
        | 1, 1 => 1
        | 1, 2 => 2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The all-ones vector `(1, 1, 1)` belongs to `quadraticInteractionMatrix.realRowSpan`
(as `(1 / 2) • row₀ + (1 / 2) • row₁`). -/
theorem one_mem_realRowSpan_quadraticInteractionMatrix :
    (1 : Fin 3 → ℝ) ∈ quadraticInteractionMatrix.realRowSpan := by
  rw [Matrix.mem_realRowSpan_iff_exists_vecMul]
  refine ⟨fun _ ↦ (1 / 2 : ℝ), ?_⟩
  ext j
  fin_cases j <;>
    norm_num [quadraticInteractionMatrix_def, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

/-- The degree-two interaction matrix `quadraticInteractionMatrix` has rank `2`. -/
theorem rank_quadraticInteractionMatrix : quadraticInteractionMatrix.rank = 2 := by
  rw [← Matrix.finrank_realRowSpan, Matrix.finrank_realRowSpan_eq_rank_map]
  have hli : LinearIndependent ℝ (quadraticInteractionMatrix.map (Int.castRingHom ℝ)).row := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 := congr_fun hc 0
    have h2 := congr_fun hc 2
    simp only [Fin.sum_univ_two, Fin.isValue, Pi.add_apply, Pi.smul_apply, Matrix.row_apply,
      Matrix.map_apply, quadraticInteractionMatrix_def, Matrix.of_apply, eq_intCast,
      Int.cast_ofNat, Int.cast_zero, smul_eq_mul, Pi.zero_apply] at h0 h2
    intro i
    fin_cases i
    · change c 0 = 0; linarith
    · change c 1 = 0; linarith
  simpa only [Fintype.card_fin] using hli.rank_matrix

/-- First interaction monomial (`j = 0`) of `quadraticInteractionMatrix`: `θ 0 ^ 2`. -/
theorem quadraticInteractionMatrix_monomial_zero (θ : Fin 2 → ℝ) :
    (∏ j : Fin 2, θ j ^ quadraticInteractionMatrix j 0) = θ 0 ^ 2 := by
  simp [Fin.prod_univ_two, quadraticInteractionMatrix_def]

/-- Second interaction monomial (`j = 1`) of `quadraticInteractionMatrix`: `θ 0 * θ 1`. -/
theorem quadraticInteractionMatrix_monomial_one (θ : Fin 2 → ℝ) :
    (∏ j : Fin 2, θ j ^ quadraticInteractionMatrix j 1) = θ 0 * θ 1 := by
  simp [Fin.prod_univ_two, quadraticInteractionMatrix_def]

/-- Third interaction monomial (`j = 2`) of `quadraticInteractionMatrix`: `θ 1 ^ 2`. -/
theorem quadraticInteractionMatrix_monomial_two (θ : Fin 2 → ℝ) :
    (∏ j : Fin 2, θ j ^ quadraticInteractionMatrix j 2) = θ 1 ^ 2 := by
  simp [Fin.prod_univ_two, quadraticInteractionMatrix_def]

/-- Partition function of `quadraticInteractionMatrix`: `θ 0 ^ 2 + θ 0 * θ 1 + θ 1 ^ 2`. -/
theorem logLinearPartitionFn_quadraticInteractionMatrix (θ : Fin 2 → ℝ) :
    logLinearPartitionFn quadraticInteractionMatrix θ = θ 0 ^ 2 + θ 0 * θ 1 + θ 1 ^ 2 := by
  rw [logLinearPartitionFn_def, Fin.sum_univ_three, quadraticInteractionMatrix_monomial_zero,
    quadraticInteractionMatrix_monomial_one, quadraticInteractionMatrix_monomial_two]

/-- For positive parameters `0 < θ 0` and `0 < θ 1`,
`logLinearParamDist quadraticInteractionMatrix θ` belongs to
`logLinearModel quadraticInteractionMatrix`. -/
theorem logLinearParamDist_mem_logLinearModel_quadraticInteractionMatrix {θ : Fin 2 → ℝ}
    (h0 : 0 < θ 0) (h1 : 0 < θ 1) :
    logLinearParamDist quadraticInteractionMatrix θ ∈
      logLinearModel quadraticInteractionMatrix := by
  rw [logLinearModel_eq_paramDist_image one_mem_realRowSpan_quadraticInteractionMatrix]
  refine ⟨θ, fun i ↦ ?_, rfl⟩
  fin_cases i
  · exact h0
  · exact h1

/-- Concrete counterexample showing that the standard multinomial cumulant formula
`log (1 + ∑ y : Fin 2, exp (η y))` differs from the true cumulant `expFamilyCumulant A η` for
`A = quadraticInteractionMatrix` at `η = ![1, 0]`, and consequently fails to normalize the
resulting weights to sum to `1`. -/
theorem sec1_cumulant_formula_mismatch :
    expFamilyCumulant quadraticInteractionMatrix ![(1 : ℝ), 0] ≠
        Real.log (1 + ∑ y : Fin 2, Real.exp (![(1 : ℝ), 0] y)) ∧
      ∑ x : Fin 3,
        Real.exp
          (((quadraticInteractionMatrix.map (Int.castRingHom ℝ)).vecMul ![(1 : ℝ), 0]) x -
            Real.log (1 + ∑ y : Fin 2, Real.exp (![(1 : ℝ), 0] y))) ≠ 1 := by
  let A := quadraticInteractionMatrix
  let η : Fin 2 → ℝ := ![(1 : ℝ), 0]
  have hsum_A :
      ∑ x : Fin 3, Real.exp (((A.map (Int.castRingHom ℝ)).vecMul η) x) =
        Real.exp 2 + Real.exp 1 + 1 := by
    simp [A, η, Fin.sum_univ_three, Fin.sum_univ_two, Matrix.vecMul, dotProduct,
      quadraticInteractionMatrix_def]
  have hsum_pr : (1 : ℝ) + ∑ y : Fin 2, Real.exp (η y) = Real.exp 1 + 2 := by
    simp [η, Fin.sum_univ_two]
    ring
  have hexp2 : (1 : ℝ) < Real.exp 2 := Real.one_lt_exp_iff.mpr (by norm_num)
  have hexp1 : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hpr_pos : (0 : ℝ) < Real.exp 1 + 2 := by linarith
  have hA_gt : Real.exp 1 + 2 < Real.exp 2 + Real.exp 1 + 1 := by linarith
  refine ⟨?_, ?_⟩
  · rw [expFamilyCumulant_def, hsum_A, hsum_pr]
    exact (Real.log_lt_log hpr_pos hA_gt).ne'
  · rw [hsum_pr]
    have hnorm :
        ∑ x : Fin 3,
            Real.exp (((A.map (Int.castRingHom ℝ)).vecMul η) x - Real.log (Real.exp 1 + 2)) =
          (Real.exp 2 + Real.exp 1 + 1) / (Real.exp 1 + 2) := by
      simp only [Real.exp_sub, Real.exp_log hpr_pos, ← Finset.sum_div, hsum_A]
    rw [hnorm, ne_eq, div_eq_one_iff_eq hpr_pos.ne']
    linarith

end QuadraticInteractionExample

end Papers.arxiv_2211_03765
