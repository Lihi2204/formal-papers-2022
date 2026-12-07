module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anand Rangarajan, Pan He, Jaemoon Lee,
   Tania Banerjee, Sanjay Ranka, "Expressing linear equality constraints in feedforward neural
   networks", arXiv:2211.04395 (v2), https://arxiv.org/abs/2211.04395. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_04395.BregmanDuality

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Constraint Satisfaction, Multiplier Uniqueness, Nullspace Weight Gradients, and Strong Duality

This module formalizes Corollary 4, weight-gradient nullspace properties, and saddle-point /
Bregman strong duality of `arXiv:2211.04395v2` (Section 2 and Section 3.3) for both
single-instance and multi-instance generalized-sigmoid objectives:

1. **Constraint satisfaction from dual optimality**:
   Local or global optimality of $\boldsymbol{\lambda}$ for `singleLayerLoss` (or of
   $\{\boldsymbol{\lambda}_n\}$ for `gensigTotalDual`) under $A\boldsymbol{y}_n = \boldsymbol{b}_n$
   is equivalent to $A\boldsymbol{\sigma}(W^T\boldsymbol{x}_n + A^T\boldsymbol{\lambda}_n) =
   \boldsymbol{b}_n$.
2. **Strict convexity, uniqueness, and existence of optimal multipliers**:
   When $A$ has full row rank (`Function.Injective Aᵀ.mulVec`), the single-instance dual loss is
   strictly convex in $\boldsymbol{\lambda}$ (`strictConvexOn_singleLayerLoss_lam`), optimal
   multipliers are unique in both the single-instance (`singleLayerLoss_optimal_lam_unique`) and
   multi-instance (`gensigTotalDual_optimal_lam_unique`) settings, and unique optimal multipliers
   exist whenever each $\boldsymbol{b}_n$ lies in $A((\mathrm{range}\,\sigma)^K)$
   (`exists_unique_optimal_lam_of_mem_sigRangeVec`, `exists_unique_optimal_lam_total`).
3. **Weight gradients in $\ker A$**:
   Fréchet differentiability of `singleLayerLoss` with respect to $W$ via `frobPairingCLM` and
   `weightGrad` (`hasFDerivAt_singleLayerLoss_weights`), together with the nullspace identities
   $A(\nabla_W \ell)^T = O$ (`mul_transpose_weightGrad_eq_zero`) and
   $A(\nabla_W E_{\mathrm{gensig}}^{(\mathrm{total})})^T = O$
   (`mul_transpose_gensigTotalWeightGrad_eq_zero`).
4. **Saddle-point optimality, constrained Bregman projection, and strong duality**:
   Dual optimality yields a primal-dual saddle point `(zStar, lamStar)` for `gensigLagrangian`
   (`gensigLagrangian_saddlePoint`), characterizes `zStar` as the constrained Bregman projection
   minimizing $B_{\mathrm{gensig}}(\boldsymbol{z} \| \boldsymbol{\sigma}(W^T\boldsymbol{x}))$
   over $\{ \boldsymbol{z} \in (\mathrm{range}\,\sigma)^K \mid A\boldsymbol{z} = \boldsymbol{b} \}$
   (`bregmanDivVec_isMinOn_constraint`), and establishes zero duality gap (`IsGreatest` /
   `IsLeast`) in both the single-instance (`gensigLagrangian_strong_duality`) and multi-instance
   (`gensigTotalDual_strong_duality`) settings.

## Main declarations

- `Papers.arxiv_2211_04395.singleLayerLoss_isLocalMin_constraint`,
  `Papers.arxiv_2211_04395.singleLayerLoss_isMinOn_iff_constraint`,
  `Papers.arxiv_2211_04395.gensigTotalDual_isMinOn_iff_constraint`.
- `Papers.arxiv_2211_04395.strictConvexOn_singleLayerLoss_lam`,
  `Papers.arxiv_2211_04395.singleLayerLoss_optimal_lam_unique`,
  `Papers.arxiv_2211_04395.gensigTotalDual_optimal_lam_unique`,
  `Papers.arxiv_2211_04395.exists_unique_optimal_lam_of_mem_sigRangeVec`,
  `Papers.arxiv_2211_04395.exists_unique_optimal_lam_total`.
- `Papers.arxiv_2211_04395.weightGrad`,
  `Papers.arxiv_2211_04395.frobPairingCLM`,
  `Papers.arxiv_2211_04395.hasFDerivAt_singleLayerLoss_weights`,
  `Papers.arxiv_2211_04395.mul_transpose_weightGrad_eq_zero`,
  `Papers.arxiv_2211_04395.gensigTotalWeightGrad`,
  `Papers.arxiv_2211_04395.mul_transpose_gensigTotalWeightGrad_eq_zero`.
- `Papers.arxiv_2211_04395.gensigLagrangian_saddlePoint`,
  `Papers.arxiv_2211_04395.bregmanDivVec_isMinOn_constraint`,
  `Papers.arxiv_2211_04395.gensigLagrangian_strong_duality`,
  `Papers.arxiv_2211_04395.gensigTotalDual_strong_duality`.

## Source correspondence

- `arXiv:2211.04395v2`, Section 2 & Section 3.3 (Corollary 4, weight gradient, and duality):
  - Single-instance optimality and constraint satisfaction:
    `singleLayerLoss_isLocalMin_constraint`, `singleLayerLoss_isMinOn_iff_constraint`,
    `strictConvexOn_singleLayerLoss_lam`, `singleLayerLoss_optimal_lam_unique`,
    `exists_unique_optimal_lam_of_mem_sigRangeVec`.
  - Multi-instance optimality, uniqueness, and existence:
    `gensigTotalDual_isMinOn_iff_constraint`, `gensigTotalDual_optimal_lam_unique`,
    `exists_unique_optimal_lam_total`.
  - Weight gradients in $\ker A$: `weightGrad`, `frobPairingCLM`,
    `hasFDerivAt_singleLayerLoss_weights`, `mul_transpose_weightGrad_eq_zero`,
    `gensigTotalWeightGrad`, `mul_transpose_gensigTotalWeightGrad_eq_zero`.
  - Saddle-point optimality, constrained Bregman projection, and strong duality:
    `gensigLagrangian_saddlePoint`, `bregmanDivVec_isMinOn_constraint`,
    `gensigLagrangian_strong_duality`, `gensigTotalDual_strong_duality`.
-/

@[expose] public section

open Filter InnerProductSpace Matrix Metric Set Topology
open scoped InnerProductSpace Matrix.Norms.Elementwise

namespace Papers.arxiv_2211_04395

section InnerHelpers

private lemma inner_eq_dotProduct_left {m : ℕ} (x y : EuclideanSpace ℝ (Fin m)) :
    ⟪x, y⟫_ℝ = x.ofLp ⬝ᵥ y.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

private lemma inner_toLp_right {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) (v : Fin m → ℝ) :
    ⟪x, WithLp.toLp 2 v⟫_ℝ = x.ofLp ⬝ᵥ v :=
  inner_eq_dotProduct_left x (WithLp.toLp 2 v)

private lemma inner_toLp_left {m : ℕ} (u : Fin m → ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    ⟪WithLp.toLp 2 u, y⟫_ℝ = u ⬝ᵥ y.ofLp :=
  inner_eq_dotProduct_left (WithLp.toLp 2 u) y

end InnerHelpers

/-! ### Constraint Satisfaction, Uniqueness, and Existence (Corollary 4) -/

section ConstraintOptimality

/-- **Corollary 4 (local optimality implies constraint satisfaction)**: if $A\boldsymbol{y} =
\boldsymbol{b}$ and $\boldsymbol{\lambda}$ is a local minimizer of
$\boldsymbol{\lambda} \mapsto \ell(W, \boldsymbol{\lambda})$, then
$A \boldsymbol{\sigma}(W^T \boldsymbol{x} + A^T \boldsymbol{\lambda}) = \boldsymbol{b}$. -/
theorem singleLayerLoss_isLocalMin_constraint {J K I : ℕ} {σ φ : ℝ → ℝ}
    (hφ : IsSigmoidIntegral σ φ) (W : Matrix (Fin J) (Fin K) ℝ)
    (A : Matrix (Fin I) (Fin K) ℝ) (x : EuclideanSpace ℝ (Fin J))
    (y : EuclideanSpace ℝ (Fin K)) (b : EuclideanSpace ℝ (Fin I))
    (hyb : A *ᵥ y.ofLp = b.ofLp) {lam : EuclideanSpace ℝ (Fin I)}
    (hmin : IsLocalMin (fun l ↦ singleLayerLoss φ W A x y l) lam) :
    A *ᵥ (sigVec σ (linearPredictor W A x lam)).ofLp = b.ofLp := by
  have hg := hasGradientAt_singleLayerLoss_lam hφ W A x y lam
  have hfd : fderiv ℝ (fun l ↦ singleLayerLoss φ W A x y l) lam =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin I)))
        (WithLp.toLp 2 (A *ᵥ (sigVec σ (linearPredictor W A x lam)).ofLp - A *ᵥ y.ofLp)) :=
    hg.hasFDerivAt.fderiv
  have hdual0 : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin I)))
      (WithLp.toLp 2 (A *ᵥ (sigVec σ (linearPredictor W A x lam)).ofLp - A *ᵥ y.ofLp)) = 0 := by
    rw [← hfd, hmin.fderiv_eq_zero]
  have hvec0 : WithLp.toLp 2
      (A *ᵥ (sigVec σ (linearPredictor W A x lam)).ofLp - A *ᵥ y.ofLp) = 0 :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin I))).injective
      (hdual0.trans (map_zero _).symm)
  have hsub0 : A *ᵥ (sigVec σ (linearPredictor W A x lam)).ofLp - A *ᵥ y.ofLp = 0 :=
    congrArg WithLp.ofLp hvec0
  exact (sub_eq_zero.mp hsub0).trans hyb

/-- **Corollary 4 (equivalence of global optimality and constraint satisfaction, single instance)**:
when $A\boldsymbol{y} = \boldsymbol{b}$, $\boldsymbol{\lambda}$ globally minimizes
$\ell(W, \cdot)$ on $\mathbb{R}^I$ if and only if
$A \boldsymbol{\sigma}(W^T \boldsymbol{x} + A^T \boldsymbol{\lambda}) = \boldsymbol{b}$. -/
theorem singleLayerLoss_isMinOn_iff_constraint {J K I : ℕ} {σ φ : ℝ → ℝ}
    (hσ : IsGeneralizedSigmoid σ) (hφ : IsSigmoidIntegral σ φ)
    (W : Matrix (Fin J) (Fin K) ℝ) (A : Matrix (Fin I) (Fin K) ℝ)
    (x : EuclideanSpace ℝ (Fin J)) (y : EuclideanSpace ℝ (Fin K))
    (b : EuclideanSpace ℝ (Fin I)) (hyb : A *ᵥ y.ofLp = b.ofLp)
    (lam : EuclideanSpace ℝ (Fin I)) :
    IsMinOn (fun l ↦ singleLayerLoss φ W A x y l) univ lam ↔
      A *ᵥ (sigVec σ (linearPredictor W A x lam)).ofLp = b.ofLp := by
  refine ⟨fun hmin ↦ singleLayerLoss_isLocalMin_constraint hφ W A x y b hyb
    (hmin.isLocalMin Filter.univ_mem), fun hAb l _ ↦ ?_⟩
  change singleLayerLoss φ W A x y lam ≤ singleLayerLoss φ W A x y l
  have htan := (convexOn_iff_tangent_le_of_hasFDerivWithinAt convex_univ
    (fun l' _ ↦ (hasGradientAt_singleLayerLoss_lam hφ W A x y l').hasFDerivAt.hasFDerivWithinAt)).mp
    (convexOn_singleLayerLoss_lam hσ hφ W A x y) l (mem_univ l) lam (mem_univ lam)
  have hzero : WithLp.toLp 2 (A *ᵥ (sigVec σ (linearPredictor W A x lam)).ofLp - A *ᵥ y.ofLp) =
      (0 : EuclideanSpace ℝ (Fin I)) := by
    ext i
    simp [hyb, hAb]
  rw [hzero, map_zero, zero_apply, add_zero] at htan
  exact htan

private lemma isMinOn_singleLayerLoss_of_gensigTotalDual {N J K I : ℕ} (φ : ℝ → ℝ)
    (W : Matrix (Fin J) (Fin K) ℝ) (A : Matrix (Fin I) (Fin K) ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin J)) (y : Fin N → EuclideanSpace ℝ (Fin K))
    {lam : Fin N → EuclideanSpace ℝ (Fin I)}
    (hmin : IsMinOn (fun l ↦ gensigTotalDual φ W A x y l) univ lam) (n : Fin N) :
    IsMinOn (fun l ↦ singleLayerLoss φ W A (x n) (y n) l) univ (lam n) := by
  classical
  intro l _
  change singleLayerLoss φ W A (x n) (y n) (lam n) ≤ singleLayerLoss φ W A (x n) (y n) l
  have hle := hmin (mem_univ (Function.update lam n l))
  change gensigTotalDual φ W A x y lam ≤
    gensigTotalDual φ W A x y (Function.update lam n l) at hle
  simp only [gensigTotalDual_def] at hle
  have h1 : ∑ m : Fin N, singleLayerLoss φ W A (x m) (y m) (lam m) =
      singleLayerLoss φ W A (x n) (y n) (lam n) +
      ∑ m ∈ Finset.univ.erase n, singleLayerLoss φ W A (x m) (y m) (lam m) :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ n)).symm
  have h2 : ∑ m : Fin N, singleLayerLoss φ W A (x m) (y m) (Function.update lam n l m) =
      singleLayerLoss φ W A (x n) (y n) l +
      ∑ m ∈ Finset.univ.erase n, singleLayerLoss φ W A (x m) (y m) (lam m) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ n), Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hm)]
  linarith

/-- **Corollary 4 (equivalence of global optimality and constraint satisfaction, multi-instance)**:
when $A\boldsymbol{y}_n = \boldsymbol{b}_n$ for all $n$, $\{\boldsymbol{\lambda}_n\}$ globally
minimizes $E_{\mathrm{gensig}}^{(\mathrm{total})}(W, \cdot)$ if and only if
$A \boldsymbol{\sigma}(W^T \boldsymbol{x}_n + A^T \boldsymbol{\lambda}_n) = \boldsymbol{b}_n$
for all $n \in \mathrm{Fin}\,N$. -/
theorem gensigTotalDual_isMinOn_iff_constraint {N J K I : ℕ} {σ φ : ℝ → ℝ}
    (hσ : IsGeneralizedSigmoid σ) (hφ : IsSigmoidIntegral σ φ)
    (W : Matrix (Fin J) (Fin K) ℝ) (A : Matrix (Fin I) (Fin K) ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin J)) (y : Fin N → EuclideanSpace ℝ (Fin K))
    (b : Fin N → EuclideanSpace ℝ (Fin I))
    (hyb : ∀ n : Fin N, A *ᵥ (y n).ofLp = (b n).ofLp)
    (lam : Fin N → EuclideanSpace ℝ (Fin I)) :
    IsMinOn (fun l ↦ gensigTotalDual φ W A x y l) univ lam ↔
      ∀ n : Fin N, A *ᵥ (sigVec σ (linearPredictor W A (x n) (lam n))).ofLp = (b n).ofLp := by
  constructor
  · intro hmin n
    exact (singleLayerLoss_isMinOn_iff_constraint hσ hφ W A (x n) (y n) (b n) (hyb n)
      (lam n)).mp (isMinOn_singleLayerLoss_of_gensigTotalDual φ W A x y hmin n)
  · intro hall l _
    change gensigTotalDual φ W A x y lam ≤ gensigTotalDual φ W A x y l
    rw [gensigTotalDual_def, gensigTotalDual_def]
    exact Finset.sum_le_sum fun n _ ↦
      (singleLayerLoss_isMinOn_iff_constraint hσ hφ W A (x n) (y n) (b n) (hyb n) (lam n)).mpr
        (hall n) (mem_univ (l n))

/-- Strict convexity of $\boldsymbol{\lambda} \mapsto \ell(W, \boldsymbol{\lambda})$ when $A$ has
full row rank (`Function.Injective Aᵀ.mulVec`). -/
theorem strictConvexOn_singleLayerLoss_lam {J K I : ℕ} {σ φ : ℝ → ℝ}
    (hσ : IsGeneralizedSigmoid σ) (hφ : IsSigmoidIntegral σ φ)
    (W : Matrix (Fin J) (Fin K) ℝ) (A : Matrix (Fin I) (Fin K) ℝ)
    (hA : Function.Injective Aᵀ.mulVec) (x : EuclideanSpace ℝ (Fin J))
    (y : EuclideanSpace ℝ (Fin K)) :
    StrictConvexOn ℝ univ (fun lam ↦ singleLayerLoss φ W A x y lam) := by
  refine ⟨convex_univ, fun lam₁ _ lam₂ _ hne a b ha hb hab ↦ ?_⟩
  dsimp only
  have hu_ne : linearPredictor W A x lam₁ ≠ linearPredictor W A x lam₂ := by
    intro heq
    have hAt : Aᵀ *ᵥ lam₁.ofLp = Aᵀ *ᵥ lam₂.ofLp := by
      ext k
      have hk := congrArg (fun u : EuclideanSpace ℝ (Fin K) ↦ u k) heq
      simp only [linearPredictor_apply] at hk
      have hk' : ∑ i : Fin I, A i k * lam₁ i = ∑ i : Fin I, A i k * lam₂ i := by linarith
      simpa [mulVec, dotProduct] using hk'
    exact hne (WithLp.ofLp_injective 2 (hA hAt))
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin K,
      linearPredictor W A x lam₁ k₀ ≠ linearPredictor W A x lam₂ k₀ := by
    by_contra! hall
    exact hu_ne (by ext k; exact hall k)
  have hlin : ∀ k : Fin K,
      linearPredictor W A x (a • lam₁ + b • lam₂) k =
        a * linearPredictor W A x lam₁ k + b * linearPredictor W A x lam₂ k := fun k ↦ by
    simp only [linearPredictor_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_add,
      Finset.sum_add_distrib]
    have hsum1 : ∑ i : Fin I, A i k * (a * lam₁ i) = a * ∑ i : Fin I, A i k * lam₁ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hsum2 : ∑ i : Fin I, A i k * (b * lam₂ i) = b * ∑ i : Fin I, A i k * lam₂ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hconst : (a + b) * ∑ j : Fin J, W j k * x j = ∑ j : Fin J, W j k * x j := by
      rw [hab, one_mul]
    linarith
  have hle : ∀ k : Fin K,
      (-y k * linearPredictor W A x (a • lam₁ + b • lam₂) k +
        φ (linearPredictor W A x (a • lam₁ + b • lam₂) k)) ≤
      a * (-y k * linearPredictor W A x lam₁ k + φ (linearPredictor W A x lam₁ k)) +
      b * (-y k * linearPredictor W A x lam₂ k + φ (linearPredictor W A x lam₂ k)) := fun k ↦ by
    rw [hlin k]
    have hc := (hφ.convexOn_univ hσ).2 (mem_univ (linearPredictor W A x lam₁ k))
      (mem_univ (linearPredictor W A x lam₂ k)) ha.le hb.le hab
    simp only [smul_eq_mul] at hc
    linarith
  have hlt :
      (-y k₀ * linearPredictor W A x (a • lam₁ + b • lam₂) k₀ +
        φ (linearPredictor W A x (a • lam₁ + b • lam₂) k₀)) <
      a * (-y k₀ * linearPredictor W A x lam₁ k₀ + φ (linearPredictor W A x lam₁ k₀)) +
      b * (-y k₀ * linearPredictor W A x lam₂ k₀ + φ (linearPredictor W A x lam₂ k₀)) := by
    rw [hlin k₀]
    have hsc := (hφ.strictConvexOn_univ hσ).2 (mem_univ (linearPredictor W A x lam₁ k₀))
      (mem_univ (linearPredictor W A x lam₂ k₀)) hk₀ ha hb hab
    simp only [smul_eq_mul] at hsc
    linarith
  simp only [singleLayerLoss_eq_sum, smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_lt_sum (fun k _ ↦ hle k) ⟨k₀, Finset.mem_univ k₀, hlt⟩

/-- Uniqueness of the optimal Lagrange multiplier vector when $A$ has full row rank. -/
theorem singleLayerLoss_optimal_lam_unique {J K I : ℕ} {σ φ : ℝ → ℝ}
    (hσ : IsGeneralizedSigmoid σ) (hφ : IsSigmoidIntegral σ φ)
    (W : Matrix (Fin J) (Fin K) ℝ) (A : Matrix (Fin I) (Fin K) ℝ)
    (hA : Function.Injective Aᵀ.mulVec) (x : EuclideanSpace ℝ (Fin J))
    (y : EuclideanSpace ℝ (Fin K)) {lam₁ lam₂ : EuclideanSpace ℝ (Fin I)}
    (h₁ : IsMinOn (fun l ↦ singleLayerLoss φ W A x y l) univ lam₁)
    (h₂ : IsMinOn (fun l ↦ singleLayerLoss φ W A x y l) univ lam₂) :
    lam₁ = lam₂ := by
  by_contra hne
  have hsc := (strictConvexOn_singleLayerLoss_lam hσ hφ W A hA x y).2
    (mem_univ lam₁) (mem_univ lam₂) hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hle1 : singleLayerLoss φ W A x y lam₁ ≤
      singleLayerLoss φ W A x y ((1 / 2 : ℝ) • lam₁ + (1 / 2 : ℝ) • lam₂) :=
    h₁ (mem_univ _)
  have heq : singleLayerLoss φ W A x y lam₁ = singleLayerLoss φ W A x y lam₂ :=
    le_antisymm (h₁ (mem_univ lam₂)) (h₂ (mem_univ lam₁))
  simp only [smul_eq_mul] at hsc
  linarith

/-- Uniqueness of the optimal multi-instance Lagrange multiplier family
$\{\boldsymbol{\lambda}_n\}$ minimizing $E_{\mathrm{gensig}}^{(\mathrm{total})}(W, \cdot)$
when $A$ has full row rank (`Function.Injective Aᵀ.mulVec`). -/
theorem gensigTotalDual_optimal_lam_unique {N J K I : ℕ} {σ φ : ℝ → ℝ}
    (hσ : IsGeneralizedSigmoid σ) (hφ : IsSigmoidIntegral σ φ)
    (W : Matrix (Fin J) (Fin K) ℝ) (A : Matrix (Fin I) (Fin K) ℝ)
    (hA : Function.Injective Aᵀ.mulVec) (x : Fin N → EuclideanSpace ℝ (Fin J))
    (y : Fin N → EuclideanSpace ℝ (Fin K)) {lam₁ lam₂ : Fin N → EuclideanSpace ℝ (Fin I)}
    (h₁ : IsMinOn (fun l ↦ gensigTotalDual φ W A x y l) univ lam₁)
    (h₂ : IsMinOn (fun l ↦ gensigTotalDual φ W A x y l) univ lam₂) :
    lam₁ = lam₂ := by
  funext n
  exact singleLayerLoss_optimal_lam_unique hσ hφ W A hA (x n) (y n)
    (isMinOn_singleLayerLoss_of_gensigTotalDual φ W A x y h₁ n)
    (isMinOn_singleLayerLoss_of_gensigTotalDual φ W A x y h₂ n)

private lemma scalar_potential_coercive {σ φ : ℝ → ℝ} (hσ : IsGeneralizedSigmoid σ)
    (hφ : IsSigmoidIntegral σ φ) (u₀ : ℝ) :
    ∃ m : ℝ, 0 < m ∧ ∀ m' : ℝ, 0 < m' → m' ≤ m → ∀ u : ℝ,
      φ u₀ - σ u₀ * u₀ + m' * (|u - u₀| - 1) ≤ φ u - σ u₀ * u := by
  let m : ℝ := min (σ (u₀ + 1) - σ u₀) (σ u₀ - σ (u₀ - 1))
  have hm_pos : 0 < m :=
    lt_min (sub_pos.mpr (hσ.strictMono (by linarith))) (sub_pos.mpr (hσ.strictMono (by linarith)))
  refine ⟨m, hm_pos, fun m' hm'_pos hm'_le u ↦ ?_⟩
  let h : ℝ → ℝ := fun t ↦ φ t - σ u₀ * t
  have hh_cont : Continuous h := hφ.continuous.sub (continuous_const.mul continuous_id)
  have hh_deriv : ∀ t : ℝ, HasDerivAt h (σ t - σ u₀) t := fun t ↦ by
    simpa only [h, id_eq, mul_one] using
      HasDerivAt.fun_sub (hφ t) ((hasDerivAt_id t).const_mul (σ u₀))
  have hh_min : ∀ t : ℝ, h u₀ ≤ h t := fun t ↦ by
    rcases lt_trichotomy t u₀ with hlt | rfl | hgt
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope h (fun s ↦ σ s - σ u₀) hlt
        hh_cont.continuousOn (fun s _ ↦ hh_deriv s)
      have hneg : σ c - σ u₀ < 0 := sub_neg.mpr (hσ.strictMono hc.2)
      have hpos_den : 0 < u₀ - t := sub_pos.mpr hlt
      have hmul := mul_lt_mul_of_pos_right (hslope ▸ hneg) hpos_den
      rw [div_mul_cancel₀ _ hpos_den.ne', zero_mul] at hmul
      linarith
    · exact le_rfl
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope h (fun s ↦ σ s - σ u₀) hgt
        hh_cont.continuousOn (fun s _ ↦ hh_deriv s)
      have hpos : 0 < σ c - σ u₀ := sub_pos.mpr (hσ.strictMono hc.1)
      have hpos_den : 0 < t - u₀ := sub_pos.mpr hgt
      have hmul := mul_lt_mul_of_pos_right (hslope ▸ hpos) hpos_den
      rw [div_mul_cancel₀ _ hpos_den.ne', zero_mul] at hmul
      linarith
  rcases le_total (u₀ + 1) u with hu_hi | hu_le_hi
  · have habs : |u - u₀| - 1 = u - (u₀ + 1) := by
      rw [abs_of_nonneg (by linarith)]; ring
    rw [habs]
    rcases eq_or_lt_of_le hu_hi with rfl | hlt
    · simp [h, hh_min]
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope h (fun s ↦ σ s - σ u₀) hlt
        hh_cont.continuousOn (fun s _ ↦ hh_deriv s)
      have hm_le : m' ≤ σ c - σ u₀ :=
        hm'_le.trans ((min_le_left _ _).trans (sub_le_sub_right (hσ.strictMono.monotone hc.1.le) _))
      have hpos_den : 0 < u - (u₀ + 1) := sub_pos.mpr hlt
      have hmul : m' * (u - (u₀ + 1)) ≤ h u - h (u₀ + 1) := by
        have h1 := mul_le_mul_of_nonneg_right hm_le hpos_den.le
        rw [hslope, div_mul_cancel₀ _ hpos_den.ne'] at h1
        exact h1
      linarith [hh_min (u₀ + 1)]
  · rcases le_total u (u₀ - 1) with hu_lo | hu_ge_lo
    · have habs : |u - u₀| - 1 = (u₀ - 1) - u := by
        rw [abs_of_nonpos (by linarith)]; ring
      rw [habs]
      rcases eq_or_lt_of_le hu_lo with rfl | hlt
      · simp [h, hh_min]
      · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope h (fun s ↦ σ s - σ u₀) hlt
          hh_cont.continuousOn (fun s _ ↦ hh_deriv s)
        have hm_le : m' ≤ σ u₀ - σ c := hm'_le.trans
          ((min_le_right _ _).trans (sub_le_sub_left (hσ.strictMono.monotone hc.2.le) _))
        have hpos_den : 0 < (u₀ - 1) - u := sub_pos.mpr hlt
        have hmul : m' * ((u₀ - 1) - u) ≤ h u - h (u₀ - 1) := by
          have h1 := mul_le_mul_of_nonneg_right hm_le hpos_den.le
          rw [← neg_sub (σ c), neg_mul, hslope, div_mul_cancel₀ _ hpos_den.ne', neg_sub] at h1
          exact h1
        linarith [hh_min (u₀ - 1)]
    · have habs_le : |u - u₀| - 1 ≤ 0 := by
        rw [sub_nonpos, abs_sub_le_iff]
        constructor <;> linarith
      have hm_nonpos : m' * (|u - u₀| - 1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hm'_pos.le habs_le
      linarith [hh_min u]

private lemma exists_lower_bound_transpose_mulVec {I K : ℕ}
    (A : Matrix (Fin I) (Fin K) ℝ) (hA : Function.Injective Aᵀ.mulVec) :
    ∃ c : ℝ, 0 < c ∧ ∀ lam : EuclideanSpace ℝ (Fin I),
      c * ‖lam‖ ≤ ‖WithLp.toLp 2 (Aᵀ *ᵥ lam.ofLp)‖ := by
  by_cases hI : Nonempty (Fin I)
  · obtain ⟨i₀⟩ := hI
    let f : EuclideanSpace ℝ (Fin I) → ℝ := fun lam ↦ ‖WithLp.toLp 2 (Aᵀ *ᵥ lam.ofLp)‖
    have hf_cont : Continuous f := by
      have hlin : Continuous (fun lam : EuclideanSpace ℝ (Fin I) ↦
          (WithLp.toLp 2 (Aᵀ *ᵥ lam.ofLp) : EuclideanSpace ℝ (Fin K))) :=
        (Matrix.toEuclideanLin Aᵀ).toContinuousLinearMap.continuous
      exact continuous_norm.comp hlin
    obtain ⟨lam₀, hlam₀S, hlam₀_min⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℝ (Fin I)) 1).exists_isMinOn
        ⟨EuclideanSpace.single i₀ (1 : ℝ), by simp⟩ hf_cont.continuousOn
    have hlam₀_norm : ‖lam₀‖ = 1 := by simpa using hlam₀S
    have hlam₀_ne : lam₀ ≠ 0 := fun h0 ↦ by simp [h0] at hlam₀_norm
    have hc_pos : 0 < f lam₀ := by
      refine norm_pos_iff.mpr fun h0 ↦ hlam₀_ne (WithLp.ofLp_injective 2 (hA ?_))
      simpa using congrArg WithLp.ofLp h0
    refine ⟨f lam₀, hc_pos, fun lam ↦ ?_⟩
    by_cases h0 : lam = 0
    · simp [h0]
    · have hnorm_pos : 0 < ‖lam‖ := norm_pos_iff.mpr h0
      have hunit : ‖lam‖⁻¹ • lam ∈ sphere (0 : EuclideanSpace ℝ (Fin I)) 1 := by
        simp [norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
      have hle : f lam₀ ≤ f (‖lam‖⁻¹ • lam) := hlam₀_min hunit
      have hscale : f (‖lam‖⁻¹ • lam) = ‖lam‖⁻¹ * f lam := by
        have heq : (WithLp.toLp 2 (Aᵀ *ᵥ (‖lam‖⁻¹ • lam).ofLp) : EuclideanSpace ℝ (Fin K)) =
            ‖lam‖⁻¹ • WithLp.toLp 2 (Aᵀ *ᵥ lam.ofLp) := by
          ext k
          simp [mulVec_smul, smul_eq_mul]
        change ‖WithLp.toLp 2 (Aᵀ *ᵥ (‖lam‖⁻¹ • lam).ofLp)‖ =
          ‖lam‖⁻¹ * ‖WithLp.toLp 2 (Aᵀ *ᵥ lam.ofLp)‖
        rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le)]
      rw [hscale] at hle
      have hmul := mul_le_mul_of_nonneg_left hle hnorm_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hnorm_pos.ne', one_mul, mul_comm] at hmul
  · rw [not_nonempty_iff] at hI
    refine ⟨1, one_pos, fun lam ↦ ?_⟩
    have h0 : lam = 0 := Subsingleton.elim lam 0
    simp [h0]

/-- **Corollary 4 (existence and uniqueness of optimal $\boldsymbol{\lambda}$)**:
if $A$ has full row rank (`Function.Injective Aᵀ.mulVec`), $A \boldsymbol{y} = \boldsymbol{b}$,
and $\boldsymbol{b}$ lies in the relative interior image $A((\mathrm{range}\,\sigma)^K)$
(for instance when $\boldsymbol{y} \in (\mathrm{range}\,\sigma)^K$), then there exists a unique
$\boldsymbol{\lambda}^* \in \mathbb{R}^I$ minimizing $\ell(W, \cdot)$ on $\mathbb{R}^I$, and
$A \boldsymbol{\sigma}(W^T \boldsymbol{x} + A^T \boldsymbol{\lambda}^*) = \boldsymbol{b}$. -/
theorem exists_unique_optimal_lam_of_mem_sigRangeVec {J K I : ℕ} {σ φ : ℝ → ℝ}
    (hσ : IsGeneralizedSigmoid σ) (hφ : IsSigmoidIntegral σ φ)
    (W : Matrix (Fin J) (Fin K) ℝ) (A : Matrix (Fin I) (Fin K) ℝ)
    (hA : Function.Injective Aᵀ.mulVec) (x : EuclideanSpace ℝ (Fin J))
    (y : EuclideanSpace ℝ (Fin K)) (b : EuclideanSpace ℝ (Fin I))
    (hyb : A *ᵥ y.ofLp = b.ofLp)
    (hfeas : ∃ z₀ ∈ sigRangeVec σ K, A *ᵥ z₀.ofLp = b.ofLp) :
    ∃! lam : EuclideanSpace ℝ (Fin I),
      IsMinOn (fun l ↦ singleLayerLoss φ W A x y l) univ lam ∧
        A *ᵥ (sigVec σ (linearPredictor W A x lam)).ofLp = b.ofLp := by
  by_cases hK : Nonempty (Fin K)
  · obtain ⟨z₀, hz₀, hAz₀⟩ := hfeas
    choose u₀ hu₀ using hz₀
    have hcoer_k : ∀ k : Fin K, ∃ m : ℝ, 0 < m ∧ ∀ m' : ℝ, 0 < m' → m' ≤ m → ∀ u : ℝ,
        φ (u₀ k) - z₀ k * u₀ k + m' * (|u - u₀ k| - 1) ≤ φ u - z₀ k * u := fun k ↦ by
      have hk := scalar_potential_coercive hσ hφ (u₀ k)
      rw [hu₀ k] at hk
      exact hk
    choose mk hmk_pos hmk using hcoer_k
    obtain ⟨k₀⟩ := hK
    obtain ⟨kMin, _, hkMin_le⟩ :=
      Finset.exists_min_image Finset.univ mk ⟨k₀, Finset.mem_univ k₀⟩
    let mMin : ℝ := mk kMin
    have hmMin_pos : 0 < mMin := hmk_pos kMin
    obtain ⟨cA, hcA_pos, hcA⟩ := exists_lower_bound_transpose_mulVec A hA
    let u₀Vec : EuclideanSpace ℝ (Fin K) := WithLp.toLp 2 u₀
    let wVec : EuclideanSpace ℝ (Fin K) := WithLp.toLp 2 (Wᵀ *ᵥ x.ofLp)
    let C₀ : ℝ := -⟪y, wVec⟫_ℝ + ⟪z₀, wVec⟫_ℝ +
      ∑ k : Fin K, (φ (u₀ k) - z₀ k * u₀ k) - (K : ℝ) * mMin
    let C₁ : ℝ := C₀ - mMin * ‖wVec - u₀Vec‖
    let R : ℝ := max 1 ((singleLayerLoss φ W A x y 0 - C₁ + 1) / (mMin * cA))
    have hR_pos : 0 < R := lt_of_lt_of_le one_pos (le_max_left _ _)
    have hloss_cont : Continuous (fun l : EuclideanSpace ℝ (Fin I) ↦
        singleLayerLoss φ W A x y l) := by
      rw [continuous_iff_continuousAt]
      intro l
      exact (hasGradientAt_singleLayerLoss_lam hφ W A x y l).continuousAt
    obtain ⟨lamStar, _, hlamStar_min⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin I)) R).exists_isMinOn
        ⟨0, mem_closedBall_self hR_pos.le⟩ hloss_cont.continuousOn
    have hlb : ∀ l : EuclideanSpace ℝ (Fin I),
        C₁ + mMin * cA * ‖l‖ ≤ singleLayerLoss φ W A x y l := by
      intro l
      have hb_eq : b = WithLp.toLp 2 (A *ᵥ z₀.ofLp) := WithLp.ofLp_injective 2 hAz₀.symm
      rw [singleLayerLoss_eq_split φ W A x y b hyb l, hb_eq]
      have hAz₀_l : ⟪WithLp.toLp 2 (A *ᵥ z₀.ofLp), l⟫_ℝ =
          ⟪z₀, linearPredictor W A x l⟫_ℝ - ⟪z₀, wVec⟫_ℝ := by
        rw [linearPredictor_eq_add, inner_add_right]
        have h1 : ⟪WithLp.toLp 2 (A *ᵥ z₀.ofLp), l⟫_ℝ =
            ⟪z₀, WithLp.toLp 2 (Aᵀ *ᵥ l.ofLp)⟫_ℝ := by
          rw [inner_toLp_left, inner_toLp_right, dotProduct_mulVec, vecMul_transpose,
            dotProduct_comm]
        linarith
      rw [hAz₀_l]
      have hsum_k : ∑ k : Fin K, (φ (u₀ k) - z₀ k * u₀ k +
            mMin * (|linearPredictor W A x l k - u₀ k| - 1)) ≤
          ∑ k : Fin K, (φ (linearPredictor W A x l k) - z₀ k * linearPredictor W A x l k) :=
        Finset.sum_le_sum fun k _ ↦
          hmk k mMin hmMin_pos (hkMin_le k (Finset.mem_univ k)) (linearPredictor W A x l k)
      have hinner_z₀ : ⟪z₀, linearPredictor W A x l⟫_ℝ =
          ∑ k : Fin K, z₀ k * linearPredictor W A x l k := by
        rw [inner_eq_dotProduct_left, dotProduct]
      have hnorm_sum : ‖linearPredictor W A x l - u₀Vec‖ ≤
          ∑ k : Fin K, |linearPredictor W A x l k - u₀ k| := by
        have hsq : ‖linearPredictor W A x l - u₀Vec‖ ^ 2 ≤
            (∑ k : Fin K, |linearPredictor W A x l k - u₀ k|) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          simp only [PiLp.sub_apply, Real.norm_eq_abs, u₀Vec]
          exact Finset.sum_sq_le_sq_sum_of_nonneg fun k _ ↦ abs_nonneg _
        exact (sq_le_sq₀ (norm_nonneg _)
          (Finset.sum_nonneg fun k _ ↦ abs_nonneg _)).mp hsq
      have htri : cA * ‖l‖ - ‖wVec - u₀Vec‖ ≤ ‖linearPredictor W A x l - u₀Vec‖ := by
        have heq : linearPredictor W A x l - u₀Vec =
            WithLp.toLp 2 (Aᵀ *ᵥ l.ofLp) + (wVec - u₀Vec) := by
          ext k
          simp [linearPredictor_apply, wVec, u₀Vec, mulVec, dotProduct]
          ring
        rw [heq]
        have hrev :=
          norm_sub_le (WithLp.toLp 2 (Aᵀ *ᵥ l.ofLp) + (wVec - u₀Vec)) (wVec - u₀Vec)
        rw [add_sub_cancel_right] at hrev
        linarith [hcA l]
      have hsum_split : ∑ k : Fin K, (φ (u₀ k) - z₀ k * u₀ k +
            mMin * (|linearPredictor W A x l k - u₀ k| - 1)) =
          ∑ k : Fin K, (φ (u₀ k) - z₀ k * u₀ k) +
            mMin * ∑ k : Fin K, |linearPredictor W A x l k - u₀ k| - (K : ℝ) * mMin := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        ring
      rw [hsum_split] at hsum_k
      have hm1 : mMin * ‖linearPredictor W A x l - u₀Vec‖ ≤
          mMin * ∑ k : Fin K, |linearPredictor W A x l k - u₀ k| :=
        mul_le_mul_of_nonneg_left hnorm_sum hmMin_pos.le
      have hm2 : mMin * (cA * ‖l‖ - ‖wVec - u₀Vec‖) ≤
          mMin * ‖linearPredictor W A x l - u₀Vec‖ :=
        mul_le_mul_of_nonneg_left htri hmMin_pos.le
      have hcombine : -⟪z₀, linearPredictor W A x l⟫_ℝ +
          ∑ k : Fin K, φ (linearPredictor W A x l k) =
          ∑ k : Fin K, (φ (linearPredictor W A x l k) - z₀ k * linearPredictor W A x l k) := by
        rw [hinner_z₀, neg_add_eq_sub, ← Finset.sum_sub_distrib]
      dsimp only [C₁, C₀]
      linarith
    have hglobal : IsMinOn (fun l ↦ singleLayerLoss φ W A x y l) univ lamStar := by
      intro l _
      change singleLayerLoss φ W A x y lamStar ≤ singleLayerLoss φ W A x y l
      rcases le_or_gt ‖l‖ R with hl_le | hl_gt
      · exact hlamStar_min (mem_closedBall_zero_iff.mpr hl_le)
      · have h0_le : singleLayerLoss φ W A x y lamStar ≤ singleLayerLoss φ W A x y 0 :=
          hlamStar_min (mem_closedBall_self hR_pos.le)
        have hR_ge : (singleLayerLoss φ W A x y 0 - C₁ + 1) / (mMin * cA) ≤ R := le_max_right _ _
        have hmc_pos : 0 < mMin * cA := mul_pos hmMin_pos hcA_pos
        have h1 : singleLayerLoss φ W A x y 0 - C₁ + 1 ≤ mMin * cA * R := by
          have := mul_le_mul_of_nonneg_left hR_ge hmc_pos.le
          rwa [mul_div_cancel₀ _ hmc_pos.ne'] at this
        have h2 : mMin * cA * R < mMin * cA * ‖l‖ :=
          mul_lt_mul_of_pos_left hl_gt hmc_pos
        linarith [hlb l, h0_le, h1, h2]
    have hcon := (singleLayerLoss_isMinOn_iff_constraint hσ hφ W A x y b hyb lamStar).mp hglobal
    refine ⟨lamStar, ⟨hglobal, hcon⟩, fun l hl ↦
      singleLayerLoss_optimal_lam_unique hσ hφ W A hA x y hl.1 hglobal⟩
  · rw [not_nonempty_iff] at hK
    have hI0 : Subsingleton (EuclideanSpace ℝ (Fin I)) := by
      refine ⟨fun l₁ l₂ ↦ WithLp.ofLp_injective 2 (hA ?_)⟩
      ext k
      exact (hK.false k).elim
    have hmin : IsMinOn (fun l ↦ singleLayerLoss φ W A x y l) univ 0 := fun l _ ↦ by
      change singleLayerLoss φ W A x y 0 ≤ singleLayerLoss φ W A x y l
      rw [Subsingleton.elim l 0]
    have hcon : A *ᵥ (sigVec σ (linearPredictor W A x 0)).ofLp = b.ofLp :=
      (singleLayerLoss_isMinOn_iff_constraint hσ hφ W A x y b hyb 0).mp hmin
    exact ⟨0, ⟨hmin, hcon⟩, fun l _ ↦ Subsingleton.elim l 0⟩

/-- **Corollary 4 (multi-instance existence and uniqueness of optimal
$\{\boldsymbol{\lambda}_n\}$)**:
if $A$ has full row rank (`Function.Injective Aᵀ.mulVec`), $A \boldsymbol{y}_n = \boldsymbol{b}_n$,
and $\boldsymbol{b}_n$ lies in $A((\mathrm{range}\,\sigma)^K)$ for every $n \in \mathrm{Fin}\,N$,
then there exists a unique multiplier family $\{\boldsymbol{\lambda}_n^*\}$ minimizing
$E_{\mathrm{gensig}}^{(\mathrm{total})}(W, \cdot)$ on $(\mathbb{R}^I)^N$, and
$A \boldsymbol{\sigma}(W^T \boldsymbol{x}_n + A^T \boldsymbol{\lambda}_n^*) = \boldsymbol{b}_n$
for every $n \in \mathrm{Fin}\,N$. -/
theorem exists_unique_optimal_lam_total {N J K I : ℕ} {σ φ : ℝ → ℝ}
    (hσ : IsGeneralizedSigmoid σ) (hφ : IsSigmoidIntegral σ φ)
    (W : Matrix (Fin J) (Fin K) ℝ) (A : Matrix (Fin I) (Fin K) ℝ)
    (hA : Function.Injective Aᵀ.mulVec) (x : Fin N → EuclideanSpace ℝ (Fin J))
    (y : Fin N → EuclideanSpace ℝ (Fin K)) (b : Fin N → EuclideanSpace ℝ (Fin I))
    (hyb : ∀ n : Fin N, A *ᵥ (y n).ofLp = (b n).ofLp)
    (hfeas : ∀ n : Fin N, ∃ z₀ ∈ sigRangeVec σ K, A *ᵥ z₀.ofLp = (b n).ofLp) :
    ∃! lam : Fin N → EuclideanSpace ℝ (Fin I),
      IsMinOn (fun l ↦ gensigTotalDual φ W A x y l) univ lam ∧
        ∀ n : Fin N, A *ᵥ (sigVec σ (linearPredictor W A (x n) (lam n))).ofLp = (b n).ofLp := by
  have hex : ∀ n : Fin N, ∃ lamn : EuclideanSpace ℝ (Fin I),
      IsMinOn (fun l ↦ singleLayerLoss φ W A (x n) (y n) l) univ lamn ∧
        A *ᵥ (sigVec σ (linearPredictor W A (x n) lamn)).ofLp = (b n).ofLp := fun n ↦
    (exists_unique_optimal_lam_of_mem_sigRangeVec hσ hφ W A hA (x n) (y n) (b n)
      (hyb n) (hfeas n)).exists
  choose lamStar _ hconStar using hex
  have hminTotal : IsMinOn (fun l ↦ gensigTotalDual φ W A x y l) univ lamStar :=
    (gensigTotalDual_isMinOn_iff_constraint hσ hφ W A x y b hyb lamStar).mpr hconStar
  refine ⟨lamStar, ⟨hminTotal, hconStar⟩, fun lam hl ↦
    gensigTotalDual_optimal_lam_unique hσ hφ W A hA x y hl.1 hminTotal⟩

end ConstraintOptimality

/-! ### Weight Gradient in the Nullspace of `A` -/

section WeightGradientNullspace

/-- Weight gradient matrix $\nabla_W \ell(W, \boldsymbol{\lambda}) \in \mathbb{R}^{J \times K}$
with entries $(\nabla_W \ell)_{jk} = x_j (\sigma((\boldsymbol{u})_k) - y_k)$, so that
$(\nabla_W \ell)^T = (\boldsymbol{z} - \boldsymbol{y}) \boldsymbol{x}^T$. -/
def weightGrad {J K I : ℕ} (σ : ℝ → ℝ) (W : Matrix (Fin J) (Fin K) ℝ)
    (A : Matrix (Fin I) (Fin K) ℝ) (x : EuclideanSpace ℝ (Fin J))
    (y : EuclideanSpace ℝ (Fin K)) (lam : EuclideanSpace ℝ (Fin I)) :
    Matrix (Fin J) (Fin K) ℝ :=
  Matrix.of fun j k ↦ x j * (sigVec σ (linearPredictor W A x lam) k - y k)

theorem weightGrad_def {J K I : ℕ} (σ : ℝ → ℝ) (W : Matrix (Fin J) (Fin K) ℝ)
    (A : Matrix (Fin I) (Fin K) ℝ) (x : EuclideanSpace ℝ (Fin J))
    (y : EuclideanSpace ℝ (Fin K)) (lam : EuclideanSpace ℝ (Fin I)) :
    weightGrad σ W A x y lam =
      Matrix.of fun j k ↦ x j * (sigVec σ (linearPredictor W A x lam) k - y k) :=
  rfl

@[simp, grind =]
theorem weightGrad_apply {J K I : ℕ} (σ : ℝ → ℝ) (W : Matrix (Fin J) (Fin K) ℝ)
    (A : Matrix (Fin I) (Fin K) ℝ) (x : EuclideanSpace ℝ (Fin J))
    (y : EuclideanSpace ℝ (Fin K)) (lam : EuclideanSpace ℝ (Fin I)) (j : Fin J) (k : Fin K) :
    weightGrad σ W A x y lam j k = x j * (sigVec σ (linearPredictor W A x lam) k - y k) :=
  rfl

/-- Frobenius pairing continuous linear functional on `Matrix (Fin J) (Fin K) ℝ` associated to
a gradient matrix `G : Matrix (Fin J) (Fin K) ℝ`. -/
noncomputable def frobPairingCLM {J K : ℕ} (G : Matrix (Fin J) (Fin K) ℝ) :
    Matrix (Fin J) (Fin K) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun dW ↦ ∑ j : Fin J, ∑ k : Fin K, G j k * dW j k
      map_add' := fun A B ↦ by
        simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c A ↦ by
        simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring }

@[simp, grind =]
theorem frobPairingCLM_apply {J K : ℕ} (G dW : Matrix (Fin J) (Fin K) ℝ) :
    frobPairingCLM G dW = ∑ j : Fin J, ∑ k : Fin K, G j k * dW j k :=
  rfl

@[simp]
theorem frobPairingCLM_add {J K : ℕ} (G₁ G₂ : Matrix (Fin J) (Fin K) ℝ) :
    frobPairingCLM (G₁ + G₂) = frobPairingCLM G₁ + frobPairingCLM G₂ := by
  ext dW
  simp only [frobPairingCLM_apply, add_apply, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

@[simp]
theorem frobPairingCLM_smul {J K : ℕ} (c : ℝ) (G : Matrix (Fin J) (Fin K) ℝ) :
    frobPairingCLM (c • G) = c • frobPairingCLM G := by
  ext dW
  simp only [frobPairingCLM_apply, smul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

/-- Fréchet derivative of $W \mapsto \ell(W, \boldsymbol{\lambda})$ with respect to the top-layer
weight matrix $W$, represented by `weightGrad σ W A x y lam`. -/
theorem hasFDerivAt_singleLayerLoss_weights {J K I : ℕ} {σ φ : ℝ → ℝ}
    (hφ : IsSigmoidIntegral σ φ) (W : Matrix (Fin J) (Fin K) ℝ)
    (A : Matrix (Fin I) (Fin K) ℝ) (x : EuclideanSpace ℝ (Fin J))
    (y : EuclideanSpace ℝ (Fin K)) (lam : EuclideanSpace ℝ (Fin I)) :
    HasFDerivAt (fun W' ↦ singleLayerLoss φ W' A x y lam)
      (frobPairingCLM (weightGrad σ W A x y lam)) W := by
  classical
  let Gk : Fin K → Matrix (Fin J) (Fin K) ℝ := fun k ↦
    Matrix.of fun j k' ↦
      if k' = k then x j * (sigVec σ (linearPredictor W A x lam) k - y k) else 0
  have hterm : ∀ k : Fin K,
      HasFDerivAt (fun W' : Matrix (Fin J) (Fin K) ℝ ↦
          -y k * (∑ j : Fin J, W' j k * x j + ∑ i : Fin I, A i k * lam i) +
            φ (∑ j : Fin J, W' j k * x j + ∑ i : Fin I, A i k * lam i))
        (frobPairingCLM (Gk k)) W := by
    intro k
    let L : Matrix (Fin J) (Fin K) ℝ →L[ℝ] ℝ :=
      frobPairingCLM (Matrix.of fun j k' ↦ if k' = k then x j else 0)
    have hL_apply : ∀ W' : Matrix (Fin J) (Fin K) ℝ, L W' = ∑ j : Fin J, W' j k * x j := fun W' ↦ by
      rw [frobPairingCLM_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [mul_comm]
    let aff : Matrix (Fin J) (Fin K) ℝ → ℝ :=
      fun W' ↦ L W' + ∑ i : Fin I, A i k * lam i
    have haff : HasFDerivAt aff L W :=
      L.hasFDerivAt.add_const (∑ i : Fin I, A i k * lam i)
    have hlin1 : HasFDerivAt (fun W' ↦ -y k * aff W') ((-y k) • L) W :=
      haff.const_mul (-y k)
    have hφk : HasDerivAt φ (sigVec σ (linearPredictor W A x lam) k) (aff W) := by
      have happ : aff W = linearPredictor W A x lam k := by
        dsimp only [aff]
        rw [hL_apply W, linearPredictor_apply]
      rw [happ, sigVec_apply]
      exact hφ (linearPredictor W A x lam k)
    have hcomp : HasFDerivAt (fun W' ↦ φ (aff W'))
        ((sigVec σ (linearPredictor W A x lam) k) • L) W := by
      have hc := (hφk.hasFDerivAt).comp W haff
      refine hc.congr_fderiv (DFunLike.coe_injective ?_)
      ext dW
      change L dW * _ = _ * L dW
      ring
    have hadd := hlin1.add hcomp
    have hterm_eq : ((fun W' ↦ -y k * aff W') + fun W' ↦ φ (aff W')) =
        fun W' : Matrix (Fin J) (Fin K) ℝ ↦
          -y k * (∑ j : Fin J, W' j k * x j + ∑ i : Fin I, A i k * lam i) +
            φ (∑ j : Fin J, W' j k * x j + ∑ i : Fin I, A i k * lam i) := by
      ext W'
      simp only [Pi.add_apply, aff, hL_apply W']
    have hclm : (-y k) • L + (sigVec σ (linearPredictor W A x lam) k) • L =
        frobPairingCLM (Gk k) := by
      dsimp only [L, Gk]
      rw [← frobPairingCLM_smul, ← frobPairingCLM_smul, ← frobPairingCLM_add]
      congr 1
      ext j k'
      by_cases hk' : k' = k <;> simp [hk']; ring
    rw [hterm_eq] at hadd
    exact hadd.congr_fderiv hclm
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ hterm k
  have hfun : (fun W' : Matrix (Fin J) (Fin K) ℝ ↦
      ∑ k ∈ Finset.univ, (-y k * (∑ j : Fin J, W' j k * x j + ∑ i : Fin I, A i k * lam i) +
        φ (∑ j : Fin J, W' j k * x j + ∑ i : Fin I, A i k * lam i))) =
      fun W' ↦ singleLayerLoss φ W' A x y lam := by
    ext W'; exact (singleLayerLoss_eq_sum φ W' A x y lam).symm
  have hclm_sum : (∑ k ∈ Finset.univ, frobPairingCLM (Gk k)) =
      frobPairingCLM (weightGrad σ W A x y lam) := by
    have hsum_lin : ∀ s : Finset (Fin K),
        (∑ k ∈ s, frobPairingCLM (Gk k)) = frobPairingCLM (∑ k ∈ s, Gk k) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty =>
        ext dW
        simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, frobPairingCLM_add]
    rw [hsum_lin Finset.univ]
    congr 1
    ext j k
    rw [Matrix.sum_apply]
    simp [Gk, weightGrad_apply]
  rw [hfun] at hsum
  exact hsum.congr_fderiv hclm_sum

/-- **Corollary 4 (weight gradient lies in $\ker A$)**: whenever the target satisfies
$A \boldsymbol{y} = \boldsymbol{b}$ and $\boldsymbol{\lambda}$ achieves constraint satisfaction
$A \boldsymbol{\sigma}(W^T \boldsymbol{x} + A^T \boldsymbol{\lambda}) = \boldsymbol{b}$
(in particular at any optimal $\boldsymbol{\lambda}$), the transposed weight gradient satisfies
$A (\nabla_W \ell)^T = O$, and every row of $\nabla_W \ell$ lies in $\ker A$. -/
theorem mul_transpose_weightGrad_eq_zero {J K I : ℕ} (σ : ℝ → ℝ)
    (W : Matrix (Fin J) (Fin K) ℝ) (A : Matrix (Fin I) (Fin K) ℝ)
    (x : EuclideanSpace ℝ (Fin J)) (y : EuclideanSpace ℝ (Fin K))
    (b : EuclideanSpace ℝ (Fin I)) (hyb : A *ᵥ y.ofLp = b.ofLp)
    (lam : EuclideanSpace ℝ (Fin I))
    (hAzb : A *ᵥ (sigVec σ (linearPredictor W A x lam)).ofLp = b.ofLp) :
    A * (weightGrad σ W A x y lam)ᵀ = 0 ∧
      ∀ j : Fin J, A *ᵥ (weightGrad σ W A x y lam j) = 0 := by
  have hdiff : ∀ i : Fin I,
      ∑ k : Fin K, A i k * (sigVec σ (linearPredictor W A x lam) k - y k) = 0 := fun i ↦ by
    have h1 := congrFun hAzb i
    have h2 := congrFun hyb i
    simp only [mulVec, dotProduct, sigVec_apply] at h1 h2
    simp only [mul_sub, Finset.sum_sub_distrib, sub_eq_zero]
    exact h1.trans h2.symm
  refine ⟨?_, fun j ↦ ?_⟩
  · ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, weightGrad_apply, Matrix.zero_apply]
    have hfactor : ∑ k : Fin K, A i k * (x j * (sigVec σ (linearPredictor W A x lam) k - y k)) =
        x j * ∑ k : Fin K, A i k * (sigVec σ (linearPredictor W A x lam) k - y k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hfactor, hdiff i, mul_zero]
  · ext i
    simp only [mulVec, dotProduct, weightGrad_apply, Pi.zero_apply]
    have hfactor : ∑ k : Fin K, A i k * (x j * (sigVec σ (linearPredictor W A x lam) k - y k)) =
        x j * ∑ k : Fin K, A i k * (sigVec σ (linearPredictor W A x lam) k - y k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hfactor, hdiff i, mul_zero]

/-- Multi-instance weight gradient matrix
$\nabla_W E_{\mathrm{gensig}}^{(\mathrm{total})}(W, \{\boldsymbol{\lambda}_n\}) =
\sum_{n=1}^N \boldsymbol{x}_n
(\boldsymbol{\sigma}(W^T \boldsymbol{x}_n + A^T \boldsymbol{\lambda}_n) - \boldsymbol{y}_n)^T \in
\mathbb{R}^{J \times K}$. -/
def gensigTotalWeightGrad {N J K I : ℕ} (σ : ℝ → ℝ) (W : Matrix (Fin J) (Fin K) ℝ)
    (A : Matrix (Fin I) (Fin K) ℝ) (x : Fin N → EuclideanSpace ℝ (Fin J))
    (y : Fin N → EuclideanSpace ℝ (Fin K)) (lam : Fin N → EuclideanSpace ℝ (Fin I)) :
    Matrix (Fin J) (Fin K) ℝ :=
  ∑ n : Fin N, weightGrad σ W A (x n) (y n) (lam n)

theorem gensigTotalWeightGrad_def {N J K I : ℕ} (σ : ℝ → ℝ) (W : Matrix (Fin J) (Fin K) ℝ)
    (A : Matrix (Fin I) (Fin K) ℝ) (x : Fin N → EuclideanSpace ℝ (Fin J))
    (y : Fin N → EuclideanSpace ℝ (Fin K)) (lam : Fin N → EuclideanSpace ℝ (Fin I)) :
    gensigTotalWeightGrad σ W A x y lam =
      ∑ n : Fin N, weightGrad σ W A (x n) (y n) (lam n) :=
  rfl

@[simp, grind =]
theorem gensigTotalWeightGrad_apply {N J K I : ℕ} (σ : ℝ → ℝ) (W : Matrix (Fin J) (Fin K) ℝ)
    (A : Matrix (Fin I) (Fin K) ℝ) (x : Fin N → EuclideanSpace ℝ (Fin J))
    (y : Fin N → EuclideanSpace ℝ (Fin K)) (lam : Fin N → EuclideanSpace ℝ (Fin I))
    (j : Fin J) (k : Fin K) :
    gensigTotalWeightGrad σ W A x y lam j k =
      ∑ n : Fin N, x n j * (sigVec σ (linearPredictor W A (x n) (lam n)) k - y n k) := by
  rw [gensigTotalWeightGrad_def, Matrix.sum_apply]
  simp only [weightGrad_apply]

/-- Fréchet derivative of $W \mapsto E_{\mathrm{gensig}}^{(\mathrm{total})}(W,
\{\boldsymbol{\lambda}_n\})$ with respect to the top-layer weight matrix $W$, represented by
`gensigTotalWeightGrad σ W A x y lam`. -/
theorem hasFDerivAt_gensigTotalDual_weights {N J K I : ℕ} {σ φ : ℝ → ℝ}
    (hφ : IsSigmoidIntegral σ φ) (W : Matrix (Fin J) (Fin K) ℝ)
    (A : Matrix (Fin I) (Fin K) ℝ) (x : Fin N → EuclideanSpace ℝ (Fin J))
    (y : Fin N → EuclideanSpace ℝ (Fin K)) (lam : Fin N → EuclideanSpace ℝ (Fin I)) :
    HasFDerivAt (fun W' ↦ gensigTotalDual φ W' A x y lam)
      (frobPairingCLM (gensigTotalWeightGrad σ W A x y lam)) W := by
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun n _ ↦
    hasFDerivAt_singleLayerLoss_weights hφ W A (x n) (y n) (lam n)
  have hfun : (fun W' ↦ ∑ n ∈ Finset.univ, singleLayerLoss φ W' A (x n) (y n) (lam n)) =
      fun W' ↦ gensigTotalDual φ W' A x y lam := by
    ext W'
    exact (gensigTotalDual_def φ W' A x y lam).symm
  have hclm : (∑ n ∈ Finset.univ, frobPairingCLM (weightGrad σ W A (x n) (y n) (lam n))) =
      frobPairingCLM (gensigTotalWeightGrad σ W A x y lam) := by
    rw [gensigTotalWeightGrad_def]
    induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
    | empty =>
      ext dW
      simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, frobPairingCLM_add]
  rw [hfun] at hsum
  exact hsum.congr_fderiv hclm

/-- **Corollary 4 (multi-instance weight gradient lies in $\ker A$)**: whenever the targets
satisfy $A \boldsymbol{y}_n = \boldsymbol{b}_n$ and $\{\boldsymbol{\lambda}_n\}$ achieves
constraint satisfaction
$A \boldsymbol{\sigma}(W^T \boldsymbol{x}_n + A^T \boldsymbol{\lambda}_n) = \boldsymbol{b}_n$
for all $n \in \mathrm{Fin}\,N$, the transposed total weight gradient satisfies
$A (\nabla_W E_{\mathrm{gensig}}^{(\mathrm{total})})^T = O$ and every row lies in $\ker A$. -/
theorem mul_transpose_gensigTotalWeightGrad_eq_zero {N J K I : ℕ} (σ : ℝ → ℝ)
    (W : Matrix (Fin J) (Fin K) ℝ) (A : Matrix (Fin I) (Fin K) ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin J)) (y : Fin N → EuclideanSpace ℝ (Fin K))
    (b : Fin N → EuclideanSpace ℝ (Fin I))
    (hyb : ∀ n : Fin N, A *ᵥ (y n).ofLp = (b n).ofLp)
    (lam : Fin N → EuclideanSpace ℝ (Fin I))
    (hAzb : ∀ n : Fin N, A *ᵥ (sigVec σ (linearPredictor W A (x n) (lam n))).ofLp = (b n).ofLp) :
    A * (gensigTotalWeightGrad σ W A x y lam)ᵀ = 0 ∧
      ∀ j : Fin J, A *ᵥ (gensigTotalWeightGrad σ W A x y lam j) = 0 := by
  have hterm : ∀ n : Fin N,
      A * (weightGrad σ W A (x n) (y n) (lam n))ᵀ = 0 ∧
        ∀ j : Fin J, A *ᵥ (weightGrad σ W A (x n) (y n) (lam n) j) = 0 := fun n ↦
    mul_transpose_weightGrad_eq_zero σ W A (x n) (y n) (b n) (hyb n) (lam n) (hAzb n)
  rw [gensigTotalWeightGrad_def, Matrix.transpose_sum, Matrix.mul_sum]
  refine ⟨Finset.sum_eq_zero fun n _ ↦ (hterm n).1, fun j ↦ ?_⟩
  have hrow : (∑ n : Fin N, weightGrad σ W A (x n) (y n) (lam n)) j =
      ∑ n : Fin N, weightGrad σ W A (x n) (y n) (lam n) j :=
    Finset.sum_apply j Finset.univ _
  rw [hrow, mulVec_sum]
  exact Finset.sum_eq_zero fun n _ ↦ (hterm n).2 j

end WeightGradientNullspace

/-! ### Saddle-Point Optimality, Constrained Bregman Projection, and Strong Duality -/

section SaddlePointAndStrongDuality

/-- **Saddle-point optimality for `gensigLagrangian`**: when $A\boldsymbol{y} = \boldsymbol{b}$
and $\boldsymbol{\lambda}^*$ minimizes `singleLayerLoss`, the pair
$(\boldsymbol{z}^*, \boldsymbol{\lambda}^*)$ with
$\boldsymbol{z}^* = \boldsymbol{\sigma}(W^T\boldsymbol{x} + A^T\boldsymbol{\lambda}^*)$
is feasible ($A\boldsymbol{z}^* = \boldsymbol{b}$) and forms a saddle point of
$\mathcal{L}_{\mathrm{gensig}}$ on $(\mathrm{range}\,\sigma)^K \times \mathbb{R}^I$. -/
theorem gensigLagrangian_saddlePoint {J K I : ℕ} {σ φ : ℝ → ℝ}
    (hσ : IsGeneralizedSigmoid σ) (hφ : IsSigmoidIntegral σ φ)
    (W : Matrix (Fin J) (Fin K) ℝ) (A : Matrix (Fin I) (Fin K) ℝ)
    (x : EuclideanSpace ℝ (Fin J)) (y : EuclideanSpace ℝ (Fin K))
    (b : EuclideanSpace ℝ (Fin I)) (hyb : A *ᵥ y.ofLp = b.ofLp)
    {lamStar : EuclideanSpace ℝ (Fin I)}
    (hmin : IsMinOn (fun l ↦ singleLayerLoss φ W A x y l) univ lamStar) :
    let zStar := sigVec σ (linearPredictor W A x lamStar)
    zStar ∈ sigRangeVec σ K ∧
      A *ᵥ zStar.ofLp = b.ofLp ∧
      (∀ z ∈ sigRangeVec σ K,
        gensigLagrangian σ φ W A x y b z lamStar ≤
          gensigLagrangian σ φ W A x y b zStar lamStar) ∧
      (∀ lam : EuclideanSpace ℝ (Fin I),
        gensigLagrangian σ φ W A x y b zStar lamStar ≤
          gensigLagrangian σ φ W A x y b zStar lam) := by
  intro zStar
  have hzStar_mem : zStar ∈ sigRangeVec σ K := sigVec_mem_sigRangeVec σ _
  have hAzStar : A *ᵥ zStar.ofLp = b.ofLp :=
    (singleLayerLoss_isMinOn_iff_constraint hσ hφ W A x y b hyb lamStar).mp hmin
  refine ⟨hzStar_mem, hAzStar,
    fun z hz ↦ gensigLagrangian_isMaxOn_sigVec hσ hφ W A x y b lamStar hz, fun lam ↦ ?_⟩
  simp only [gensigLagrangian_def, hAzStar, sub_self, dotProduct_zero, add_zero, le_rfl]

/-- **Constrained Bregman projection optimality**: under $A\boldsymbol{y} = \boldsymbol{b}$ and
dual optimality of $\boldsymbol{\lambda}^*$, the predictor
$\boldsymbol{z}^* = \boldsymbol{\sigma}(W^T\boldsymbol{x} + A^T\boldsymbol{\lambda}^*)$
lies in $S = \{ \boldsymbol{z} \in (\mathrm{range}\,\sigma)^K \mid A\boldsymbol{z} =
\boldsymbol{b} \}$, minimizes the generalized Bregman divergence
$B_{\mathrm{gensig}}(\boldsymbol{z} \| \boldsymbol{\sigma}(W^T\boldsymbol{x}))$ over $S$, and
maximizes the reduced primal objective
$(\boldsymbol{z} - \boldsymbol{y})^T W^T \boldsymbol{x} - \boldsymbol{\Psi}(\boldsymbol{z})$
over $S$. -/
theorem bregmanDivVec_isMinOn_constraint {J K I : ℕ} {σ φ : ℝ → ℝ}
    (hσ : IsGeneralizedSigmoid σ) (hφ : IsSigmoidIntegral σ φ)
    (W : Matrix (Fin J) (Fin K) ℝ) (A : Matrix (Fin I) (Fin K) ℝ)
    (x : EuclideanSpace ℝ (Fin J)) (y : EuclideanSpace ℝ (Fin K))
    (b : EuclideanSpace ℝ (Fin I)) (hyb : A *ᵥ y.ofLp = b.ofLp)
    {lamStar : EuclideanSpace ℝ (Fin I)}
    (hmin : IsMinOn (fun l ↦ singleLayerLoss φ W A x y l) univ lamStar) :
    let S : Set (EuclideanSpace ℝ (Fin K)) := {z | z ∈ sigRangeVec σ K ∧ A *ᵥ z.ofLp = b.ofLp}
    let zStar := sigVec σ (linearPredictor W A x lamStar)
    zStar ∈ S ∧
      IsMinOn (fun z ↦ bregmanDivergence (genNegEntropyVec σ φ) z
        (sigVec σ (WithLp.toLp 2 (Wᵀ *ᵥ x.ofLp)))) S zStar ∧
      IsMaxOn (fun z ↦ (z.ofLp - y.ofLp) ⬝ᵥ (Wᵀ *ᵥ x.ofLp) - genNegEntropyVec σ φ z)
        S zStar := by
  intro S zStar
  obtain ⟨hzStar_mem, hAzStar, hmaxL, _⟩ :=
    gensigLagrangian_saddlePoint hσ hφ W A x y b hyb hmin
  have hzStar_S : zStar ∈ S := ⟨hzStar_mem, hAzStar⟩
  have hmaxP : IsMaxOn
      (fun z ↦ (z.ofLp - y.ofLp) ⬝ᵥ (Wᵀ *ᵥ x.ofLp) - genNegEntropyVec σ φ z) S zStar := by
    intro z hzS
    have hle := hmaxL z hzS.1
    rw [gensigLagrangian_def, gensigLagrangian_def, hzS.2, hAzStar, sub_self, dotProduct_zero,
      add_zero, add_zero] at hle
    exact hle
  refine ⟨hzStar_S, fun z hzS ↦ ?_, hmaxP⟩
  change bregmanDivergence (genNegEntropyVec σ φ) zStar
      (sigVec σ (WithLp.toLp 2 (Wᵀ *ᵥ x.ofLp))) ≤
    bregmanDivergence (genNegEntropyVec σ φ) z (sigVec σ (WithLp.toLp 2 (Wᵀ *ᵥ x.ofLp)))
  have hsub_z := bregmanDivVec_sub_at_sigVec_transpose_mulVec hσ hφ W x y z
  have hsub_zStar := bregmanDivVec_sub_at_sigVec_transpose_mulVec hσ hφ W x y zStar
  have hle_primal : (z.ofLp - y.ofLp) ⬝ᵥ (Wᵀ *ᵥ x.ofLp) - genNegEntropyVec σ φ z ≤
      (zStar.ofLp - y.ofLp) ⬝ᵥ (Wᵀ *ᵥ x.ofLp) - genNegEntropyVec σ φ zStar := hmaxP hzS
  linarith

/-- **Single-instance strong duality (zero duality gap)**: when $A\boldsymbol{y} = \boldsymbol{b}$
and $\boldsymbol{\lambda}^*$ minimizes `singleLayerLoss`, the primal objective at
$\boldsymbol{z}^* = \boldsymbol{\sigma}(W^T\boldsymbol{x} + A^T\boldsymbol{\lambda}^*)$ equals
`singleLayerLoss φ W A x y lamStar`, which is both the greatest value of the constrained primal
objective on $S$ and the least value of the unconstrained dual objective. -/
theorem gensigLagrangian_strong_duality {J K I : ℕ} {σ φ : ℝ → ℝ}
    (hσ : IsGeneralizedSigmoid σ) (hφ : IsSigmoidIntegral σ φ)
    (W : Matrix (Fin J) (Fin K) ℝ) (A : Matrix (Fin I) (Fin K) ℝ)
    (x : EuclideanSpace ℝ (Fin J)) (y : EuclideanSpace ℝ (Fin K))
    (b : EuclideanSpace ℝ (Fin I)) (hyb : A *ᵥ y.ofLp = b.ofLp)
    {lamStar : EuclideanSpace ℝ (Fin I)}
    (hmin : IsMinOn (fun l ↦ singleLayerLoss φ W A x y l) univ lamStar) :
    let S : Set (EuclideanSpace ℝ (Fin K)) := {z | z ∈ sigRangeVec σ K ∧ A *ᵥ z.ofLp = b.ofLp}
    let zStar := sigVec σ (linearPredictor W A x lamStar)
    ((zStar.ofLp - y.ofLp) ⬝ᵥ (Wᵀ *ᵥ x.ofLp) - genNegEntropyVec σ φ zStar =
        singleLayerLoss φ W A x y lamStar) ∧
      IsGreatest
        ((fun z : EuclideanSpace ℝ (Fin K) ↦
          (z.ofLp - y.ofLp) ⬝ᵥ (Wᵀ *ᵥ x.ofLp) - genNegEntropyVec σ φ z) '' S)
        (singleLayerLoss φ W A x y lamStar) ∧
      IsLeast (Set.range (fun l ↦ singleLayerLoss φ W A x y l))
        (singleLayerLoss φ W A x y lamStar) := by
  intro S zStar
  obtain ⟨hzStar_S, _, hmaxP⟩ := bregmanDivVec_isMinOn_constraint hσ hφ W A x y b hyb hmin
  have heq : (zStar.ofLp - y.ofLp) ⬝ᵥ (Wᵀ *ᵥ x.ofLp) - genNegEntropyVec σ φ zStar =
      singleLayerLoss φ W A x y lamStar := by
    rw [← gensigLagrangian_at_sigVec_eq_singleLayerLoss hσ W A x y b hyb lamStar,
      gensigLagrangian_def, hzStar_S.2, sub_self, dotProduct_zero, add_zero]
  refine ⟨heq, ⟨⟨zStar, hzStar_S, heq⟩, ?_⟩, ⟨⟨lamStar, rfl⟩, ?_⟩⟩
  · rintro _ ⟨z, hzS, rfl⟩
    exact (hmaxP hzS).trans_eq heq
  · rintro _ ⟨l, rfl⟩
    exact hmin (mem_univ l)

/-- **Multi-instance strong duality (zero duality gap)**: when $A\boldsymbol{y}_n =
\boldsymbol{b}_n$ for all $n$ and $\{\boldsymbol{\lambda}_n^*\}$ minimizes `gensigTotalDual`,
the family $\boldsymbol{z}_n^* = \boldsymbol{\sigma}(W^T\boldsymbol{x}_n +
A^T\boldsymbol{\lambda}_n^*)$ satisfies the linear constraints, forms a saddle point of
`gensigTotalLagrangian`, minimizes the total constrained Bregman divergence over $S$, and
achieves zero duality gap (`IsGreatest` / `IsLeast`) between the constrained primal objective
and `gensigTotalDual`. -/
theorem gensigTotalDual_strong_duality {N J K I : ℕ} {σ φ : ℝ → ℝ}
    (hσ : IsGeneralizedSigmoid σ) (hφ : IsSigmoidIntegral σ φ)
    (W : Matrix (Fin J) (Fin K) ℝ) (A : Matrix (Fin I) (Fin K) ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin J)) (y : Fin N → EuclideanSpace ℝ (Fin K))
    (b : Fin N → EuclideanSpace ℝ (Fin I))
    (hyb : ∀ n : Fin N, A *ᵥ (y n).ofLp = (b n).ofLp)
    {lamStar : Fin N → EuclideanSpace ℝ (Fin I)}
    (hmin : IsMinOn (fun l ↦ gensigTotalDual φ W A x y l) univ lamStar) :
    let S : Set (Fin N → EuclideanSpace ℝ (Fin K)) :=
      {z | ∀ n : Fin N, z n ∈ sigRangeVec σ K ∧ A *ᵥ (z n).ofLp = (b n).ofLp}
    let zStar : Fin N → EuclideanSpace ℝ (Fin K) :=
      fun n ↦ sigVec σ (linearPredictor W A (x n) (lamStar n))
    let primalObj : (Fin N → EuclideanSpace ℝ (Fin K)) → ℝ := fun z ↦
      ∑ n : Fin N, (((z n).ofLp - (y n).ofLp) ⬝ᵥ (Wᵀ *ᵥ (x n).ofLp) - genNegEntropyVec σ φ (z n))
    zStar ∈ S ∧
      (∀ z : Fin N → EuclideanSpace ℝ (Fin K),
        (∀ n : Fin N, z n ∈ sigRangeVec σ K) →
          gensigTotalLagrangian σ φ W A x y b z lamStar ≤
            gensigTotalLagrangian σ φ W A x y b zStar lamStar) ∧
      (∀ lam : Fin N → EuclideanSpace ℝ (Fin I),
        gensigTotalLagrangian σ φ W A x y b zStar lamStar ≤
          gensigTotalLagrangian σ φ W A x y b zStar lam) ∧
      IsMinOn (fun z : Fin N → EuclideanSpace ℝ (Fin K) ↦
        ∑ n : Fin N, bregmanDivergence (genNegEntropyVec σ φ) (z n)
          (sigVec σ (WithLp.toLp 2 (Wᵀ *ᵥ (x n).ofLp)))) S zStar ∧
      IsMaxOn primalObj S zStar ∧
      primalObj zStar = gensigTotalDual φ W A x y lamStar ∧
      IsGreatest (primalObj '' S) (gensigTotalDual φ W A x y lamStar) ∧
      IsLeast (Set.range (fun l ↦ gensigTotalDual φ W A x y l))
        (gensigTotalDual φ W A x y lamStar) := by
  intro S zStar primalObj
  have hn : ∀ n : Fin N, IsMinOn (fun l ↦ singleLayerLoss φ W A (x n) (y n) l) univ (lamStar n) :=
    isMinOn_singleLayerLoss_of_gensigTotalDual φ W A x y hmin
  have hzStar_S : zStar ∈ S := fun n ↦
    (bregmanDivVec_isMinOn_constraint hσ hφ W A (x n) (y n) (b n) (hyb n) (hn n)).1
  have hmaxP : IsMaxOn primalObj S zStar := fun z hzS ↦ by
    change primalObj z ≤ primalObj zStar
    exact Finset.sum_le_sum fun n _ ↦
      (bregmanDivVec_isMinOn_constraint hσ hφ W A (x n) (y n) (b n) (hyb n) (hn n)).2.2 (hzS n)
  have heq : primalObj zStar = gensigTotalDual φ W A x y lamStar := by
    rw [gensigTotalDual_def]
    exact Finset.sum_congr rfl fun n _ ↦
      (gensigLagrangian_strong_duality hσ hφ W A (x n) (y n) (b n) (hyb n) (hn n)).1
  refine ⟨hzStar_S, fun z hz ↦ ?_, fun lam ↦ ?_, fun z hzS ↦ ?_, hmaxP, heq,
    ⟨⟨zStar, hzStar_S, heq⟩, ?_⟩, ⟨⟨lamStar, rfl⟩, ?_⟩⟩
  · rw [gensigTotalLagrangian_def, gensigTotalLagrangian_def]
    exact Finset.sum_le_sum fun n _ ↦
      (gensigLagrangian_saddlePoint hσ hφ W A (x n) (y n) (b n) (hyb n) (hn n)).2.2.1
        (z n) (hz n)
  · rw [gensigTotalLagrangian_def, gensigTotalLagrangian_def]
    exact Finset.sum_le_sum fun n _ ↦
      (gensigLagrangian_saddlePoint hσ hφ W A (x n) (y n) (b n) (hyb n) (hn n)).2.2.2 (lam n)
  · change (∑ n : Fin N, bregmanDivergence (genNegEntropyVec σ φ) (zStar n)
        (sigVec σ (WithLp.toLp 2 (Wᵀ *ᵥ (x n).ofLp)))) ≤
      ∑ n : Fin N, bregmanDivergence (genNegEntropyVec σ φ) (z n)
        (sigVec σ (WithLp.toLp 2 (Wᵀ *ᵥ (x n).ofLp)))
    exact Finset.sum_le_sum fun n _ ↦
      (bregmanDivVec_isMinOn_constraint hσ hφ W A (x n) (y n) (b n) (hyb n) (hn n)).2.1 (hzS n)
  · rintro _ ⟨z, hzS, rfl⟩
    exact (hmaxP hzS).trans_eq heq
  · rintro _ ⟨l, rfl⟩
    exact hmin (mem_univ l)

end SaddlePointAndStrongDuality

end Papers.arxiv_2211_04395

