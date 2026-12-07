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

public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2211_04395.GeneralizedSigmoid

import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Difference of Bregman Divergences Lagrangian and Dual Minimization

This module formalizes the core saddle-point Lagrangian and dual minimization theory of
`arXiv:2211.04395v2` (Section 2 and Section 3.3):

1. **Single-layer constraint-satisfaction dual objective**:
   `linearPredictor W A x lam = Wᵀ *ᵥ x + Aᵀ *ᵥ lam` and `singleLayerLoss φ W A x y lam`,
   together with its multi-instance counterpart `gensigTotalDual`.
2. **Difference of Bregman divergences and linearity in weights (Lemma 3 & Corollary 3)**:
   Exact decomposition of $B_{\mathrm{gensig}}(\boldsymbol{y} \| \boldsymbol{v}) -
   B_{\mathrm{gensig}}(\boldsymbol{z} \| \boldsymbol{v})$, linearity of the weight-dependent
   interaction $(\boldsymbol{z} - \boldsymbol{y})^T W^T \boldsymbol{x}$ in $W$ when
   $\boldsymbol{v} = \boldsymbol{\sigma}(W^T \boldsymbol{x})$, and recovery of the squared
   $\ell_2$ norm difference for $\phi(u) = u^2 / 2$.
3. **Saddle-point elimination and dual objective (Lemma 4)**:
   Strict concavity of the saddle-point Lagrangian $\mathcal{L}_{\mathrm{gensig}}$ in the
   auxiliary predictor $\boldsymbol{z} \in (\mathrm{range}\,\sigma)^K$, unique primal maximizer
   $\boldsymbol{z}^* = \boldsymbol{\sigma}(W^T \boldsymbol{x} + A^T \boldsymbol{\lambda})$,
   elimination of $\boldsymbol{z}$ to obtain $E_{\mathrm{gensig}}^{(\mathrm{total})}$, and joint
   convexity in $(W, \{\boldsymbol{\lambda}_n\})$.

Constraint satisfaction, uniqueness, existence, and weight-gradient nullspace results (Corollary 4)
are formalized in `Papers.arxiv_2211_04395.ConstraintOptimality`.

## Main declarations

- `Papers.arxiv_2211_04395.linearPredictor`,
  `Papers.arxiv_2211_04395.singleLayerLoss`,
  `Papers.arxiv_2211_04395.gensigLagrangian`,
  `Papers.arxiv_2211_04395.gensigTotalLagrangian`,
  `Papers.arxiv_2211_04395.gensigTotalDual`.
- `Papers.arxiv_2211_04395.bregmanDiv_sub_bregmanDiv`,
  `Papers.arxiv_2211_04395.bregmanDivVec_sub_bregmanDivVec`,
  `Papers.arxiv_2211_04395.isLinearMap_bregmanDivVec_diff_weightPart`,
  `Papers.arxiv_2211_04395.bregmanDivVec_sub_affine_in_weights`,
  `Papers.arxiv_2211_04395.bregmanDiv_l2_sub_eq`,
  `Papers.arxiv_2211_04395.bregmanDivVec_l2_sub_eq`.
- `Papers.arxiv_2211_04395.gensigLagrangian_isMaxOn_sigVec`,
  `Papers.arxiv_2211_04395.gensigTotalLagrangian_isMaxOn_sigVec`,
  `Papers.arxiv_2211_04395.gensigTotalLagrangian_at_sigVec_eq_gensigTotalDual`,
  `Papers.arxiv_2211_04395.convexOn_gensigTotalDual`.

## Source correspondence

- `arXiv:2211.04395v2`, Section 2 & Section 3.3:
  - Eq.  and stationarity: `linearPredictor`, `singleLayerLoss`,
    `hasGradientAt_singleLayerLoss_lam_eq_zero_iff`.
  - Eq. : `bregmanDiv_sub_bregmanDiv`,
    `bregmanDivVec_sub_bregmanDivVec`.
  - Lemma 3 & Eq. :
    `bregmanDivVec_sub_at_sigVec_transpose_mulVec`,
    `isLinearMap_bregmanDivVec_diff_weightPart`, `bregmanDivVec_sub_affine_in_weights`.
  - Corollary 3: `bregmanDiv_l2_sub_eq`, `bregmanDivVec_l2_sub_eq`.
  - Eq. , ,
    , , and Lemma 4:
    `gensigLagrangian`, `gensigTotalLagrangian`, `gensigTotalDual`,
    `gensigLagrangian_isMaxOn_sigVec`, `gensigTotalLagrangian_isMaxOn_sigVec`,
    `gensigTotalLagrangian_at_sigVec_eq_gensigTotalDual`, `convexOn_gensigTotalDual`.

## Formalization notes

- Lemma 3 states that the difference of Bregman divergences is "linear in $W$" after dropping the
  $W$-independent target term $\sum_k \psi(y_k)$ via $\propto$; we prove both exact linearity
  (`IsLinearMap`) of the $W$-dependent inner product and exact affinity of the unreduced Bregman
  divergence difference in $W$.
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

/-! ### Linear Predictor and Dual Objective Functions -/

section DualObjectives

/-- Top-layer pre-activation (linear predictor)
$\boldsymbol{u} = W^T \boldsymbol{x} + A^T \boldsymbol{\lambda} \in \mathbb{R}^K$
for weights $W \in \mathbb{R}^{J \times K}$, constraint matrix $A \in \mathbb{R}^{I \times K}$,
penultimate hidden vector $\boldsymbol{x} \in \mathbb{R}^J$, and multipliers
$\boldsymbol{\lambda} \in \mathbb{R}^I$. -/
def linearPredictor {J K I : ℕ} (W : Matrix (Fin J) (Fin K) ℝ) (A : Matrix (Fin I) (Fin K) ℝ)
    (x : EuclideanSpace ℝ (Fin J)) (lam : EuclideanSpace ℝ (Fin I)) :
    EuclideanSpace ℝ (Fin K) :=
  WithLp.toLp 2 (Wᵀ *ᵥ x.ofLp + Aᵀ *ᵥ lam.ofLp)

theorem linearPredictor_def {J K I : ℕ} (W : Matrix (Fin J) (Fin K) ℝ)
    (A : Matrix (Fin I) (Fin K) ℝ) (x : EuclideanSpace ℝ (Fin J))
    (lam : EuclideanSpace ℝ (Fin I)) :
    linearPredictor W A x lam = WithLp.toLp 2 (Wᵀ *ᵥ x.ofLp + Aᵀ *ᵥ lam.ofLp) :=
  rfl

@[simp, grind =]
theorem linearPredictor_apply {J K I : ℕ} (W : Matrix (Fin J) (Fin K) ℝ)
    (A : Matrix (Fin I) (Fin K) ℝ) (x : EuclideanSpace ℝ (Fin J))
    (lam : EuclideanSpace ℝ (Fin I)) (k : Fin K) :
    linearPredictor W A x lam k =
      ∑ j : Fin J, W j k * x j + ∑ i : Fin I, A i k * lam i := by
  simp [linearPredictor_def, mulVec, dotProduct]

/-- Additive decomposition of `linearPredictor`:
$W^T \boldsymbol{x} + A^T \boldsymbol{\lambda}$. -/
theorem linearPredictor_eq_add {J K I : ℕ} (W : Matrix (Fin J) (Fin K) ℝ)
    (A : Matrix (Fin I) (Fin K) ℝ) (x : EuclideanSpace ℝ (Fin J))
    (lam : EuclideanSpace ℝ (Fin I)) :
    linearPredictor W A x lam =
      WithLp.toLp 2 (Wᵀ *ᵥ x.ofLp) + WithLp.toLp 2 (Aᵀ *ᵥ lam.ofLp) := by
  ext k
  simp [linearPredictor_apply, mulVec, dotProduct]

/-- Single-instance constraint-satisfaction dual objective (`\label{eq:loss_func}` /
`\label{eq:Egensig_single}`):
$\ell(W, \boldsymbol{\lambda}) = -\boldsymbol{y}^T (W^T \boldsymbol{x} + A^T \boldsymbol{\lambda})
+ \boldsymbol{e}^T \boldsymbol{\phi}(W^T \boldsymbol{x} + A^T \boldsymbol{\lambda})$. -/
noncomputable def singleLayerLoss {J K I : ℕ} (φ : ℝ → ℝ) (W : Matrix (Fin J) (Fin K) ℝ)
    (A : Matrix (Fin I) (Fin K) ℝ) (x : EuclideanSpace ℝ (Fin J))
    (y : EuclideanSpace ℝ (Fin K)) (lam : EuclideanSpace ℝ (Fin I)) : ℝ :=
  -⟪y, linearPredictor W A x lam⟫_ℝ + ∑ k : Fin K, φ (linearPredictor W A x lam k)

theorem singleLayerLoss_def {J K I : ℕ} (φ : ℝ → ℝ) (W : Matrix (Fin J) (Fin K) ℝ)
    (A : Matrix (Fin I) (Fin K) ℝ) (x : EuclideanSpace ℝ (Fin J))
    (y : EuclideanSpace ℝ (Fin K)) (lam : EuclideanSpace ℝ (Fin I)) :
    singleLayerLoss φ W A x y lam =
      -⟪y, linearPredictor W A x lam⟫_ℝ + ∑ k : Fin K, φ (linearPredictor W A x lam k) :=
  rfl

/-- Inner-product expression of `singleLayerLoss` via `sigIntegralVec`:
$\ell(W, \boldsymbol{\lambda}) = -\langle \boldsymbol{y}, \boldsymbol{u} \rangle +
\langle \boldsymbol{e}, \boldsymbol{\phi}(\boldsymbol{u}) \rangle$. -/
theorem singleLayerLoss_eq_inner_sigIntegralVec {J K I : ℕ} (φ : ℝ → ℝ)
    (W : Matrix (Fin J) (Fin K) ℝ) (A : Matrix (Fin I) (Fin K) ℝ)
    (x : EuclideanSpace ℝ (Fin J)) (y : EuclideanSpace ℝ (Fin K))
    (lam : EuclideanSpace ℝ (Fin I)) :
    singleLayerLoss φ W A x y lam =
      -⟪y, linearPredictor W A x lam⟫_ℝ +
        ⟪WithLp.toLp 2 (fun _ : Fin K ↦ (1 : ℝ)),
          sigIntegralVec φ (linearPredictor W A x lam)⟫_ℝ := by
  rw [singleLayerLoss_def, inner_ones_sigIntegralVec]

/-- Componentwise expansion of `singleLayerLoss` matching . -/
theorem singleLayerLoss_eq_sum {J K I : ℕ} (φ : ℝ → ℝ) (W : Matrix (Fin J) (Fin K) ℝ)
    (A : Matrix (Fin I) (Fin K) ℝ) (x : EuclideanSpace ℝ (Fin J))
    (y : EuclideanSpace ℝ (Fin K)) (lam : EuclideanSpace ℝ (Fin I)) :
    singleLayerLoss φ W A x y lam =
      ∑ k : Fin K,
        (-y k * (∑ j : Fin J, W j k * x j + ∑ i : Fin I, A i k * lam i) +
          φ (∑ j : Fin J, W j k * x j + ∑ i : Fin I, A i k * lam i)) := by
  rw [singleLayerLoss_def, inner_eq_dotProduct_left, dotProduct]
  simp only [linearPredictor_apply, Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  ring_nf

/-- Splitting `singleLayerLoss` when the target satisfies $A \boldsymbol{y} = \boldsymbol{b}$:
$\ell(W, \boldsymbol{\lambda}) = -\boldsymbol{y}^T W^T \boldsymbol{x} -
\boldsymbol{b}^T \boldsymbol{\lambda} + \sum_k \phi(u_k)$. -/
theorem singleLayerLoss_eq_split {J K I : ℕ} (φ : ℝ → ℝ) (W : Matrix (Fin J) (Fin K) ℝ)
    (A : Matrix (Fin I) (Fin K) ℝ) (x : EuclideanSpace ℝ (Fin J))
    (y : EuclideanSpace ℝ (Fin K)) (b : EuclideanSpace ℝ (Fin I))
    (hyb : A *ᵥ y.ofLp = b.ofLp) (lam : EuclideanSpace ℝ (Fin I)) :
    singleLayerLoss φ W A x y lam =
      -⟪y, WithLp.toLp 2 (Wᵀ *ᵥ x.ofLp)⟫_ℝ - ⟪b, lam⟫_ℝ +
        ∑ k : Fin K, φ (linearPredictor W A x lam k) := by
  rw [singleLayerLoss_def, linearPredictor_eq_add, inner_add_right]
  have hAy : ⟪y, WithLp.toLp 2 (Aᵀ *ᵥ lam.ofLp)⟫_ℝ = ⟪b, lam⟫_ℝ := by
    rw [inner_toLp_right, inner_eq_dotProduct_left, dotProduct_mulVec, vecMul_transpose, hyb]
  linarith

/-- Euclidean gradient of $\boldsymbol{\lambda} \mapsto \ell(W, \boldsymbol{\lambda})$:
$\nabla_{\boldsymbol{\lambda}} \ell(W, \boldsymbol{\lambda}) =
A \boldsymbol{\sigma}(W^T \boldsymbol{x} + A^T \boldsymbol{\lambda}) - A \boldsymbol{y}$. -/
theorem hasGradientAt_singleLayerLoss_lam {J K I : ℕ} {σ φ : ℝ → ℝ}
    (hφ : IsSigmoidIntegral σ φ) (W : Matrix (Fin J) (Fin K) ℝ)
    (A : Matrix (Fin I) (Fin K) ℝ) (x : EuclideanSpace ℝ (Fin J))
    (y : EuclideanSpace ℝ (Fin K)) (lam : EuclideanSpace ℝ (Fin I)) :
    HasGradientAt (fun l ↦ singleLayerLoss φ W A x y l)
      (WithLp.toLp 2 (A *ᵥ (sigVec σ (linearPredictor W A x lam)).ofLp - A *ᵥ y.ofLp)) lam := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hterm : ∀ k : Fin K,
      HasFDerivAt (fun l : EuclideanSpace ℝ (Fin I) ↦
          -y k * (∑ j : Fin J, W j k * x j + ∑ i : Fin I, A i k * l i) +
            φ (∑ j : Fin J, W j k * x j + ∑ i : Fin I, A i k * l i))
        ((sigVec σ (linearPredictor W A x lam) k - y k) •
          ∑ i : Fin I, (A i k) • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin I) →L[ℝ] ℝ))
        lam := by
    intro k
    let L : EuclideanSpace ℝ (Fin I) →L[ℝ] ℝ :=
      ∑ i : Fin I, (A i k) • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin I) →L[ℝ] ℝ)
    have hL_apply : ∀ l : EuclideanSpace ℝ (Fin I), L l = ∑ i : Fin I, A i k * l i := fun l ↦ by
      simp [L, sum_apply, smul_apply, EuclideanSpace.proj, PiLp.proj_apply, smul_eq_mul]
    let aff : EuclideanSpace ℝ (Fin I) → ℝ :=
      fun l ↦ ∑ j : Fin J, W j k * x j + L l
    have haff : HasFDerivAt aff L lam :=
      L.hasFDerivAt.const_add (∑ j : Fin J, W j k * x j)
    have hlin1 : HasFDerivAt (fun l ↦ -y k * aff l) ((-y k) • L) lam :=
      haff.const_mul (-y k)
    have hφk : HasDerivAt φ (sigVec σ (linearPredictor W A x lam) k) (aff lam) := by
      have happ : aff lam = linearPredictor W A x lam k := by
        dsimp only [aff]
        rw [hL_apply lam, linearPredictor_apply]
      rw [happ, sigVec_apply]
      exact hφ (linearPredictor W A x lam k)
    have hcomp : HasFDerivAt (fun l ↦ φ (aff l))
        ((sigVec σ (linearPredictor W A x lam) k) • L) lam := by
      have hc := (hφk.hasFDerivAt).comp lam haff
      have hclm_eq : (ContinuousLinearMap.toSpanSingleton ℝ
          (sigVec σ (linearPredictor W A x lam) k)).comp L =
          (sigVec σ (linearPredictor W A x lam) k) • L := by
        ext v
        simp [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm]
      rwa [hclm_eq] at hc
    have hadd := hlin1.add hcomp
    have hterm_eq : ((fun l ↦ -y k * aff l) + fun l ↦ φ (aff l)) =
        fun l : EuclideanSpace ℝ (Fin I) ↦
          -y k * (∑ j : Fin J, W j k * x j + ∑ i : Fin I, A i k * l i) +
            φ (∑ j : Fin J, W j k * x j + ∑ i : Fin I, A i k * l i) := by
      ext l
      simp only [Pi.add_apply, aff, hL_apply l]
    have hclm : (-y k) • L + (sigVec σ (linearPredictor W A x lam) k) • L =
        (sigVec σ (linearPredictor W A x lam) k - y k) •
          ∑ i : Fin I, (A i k) • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin I) →L[ℝ] ℝ) := by
      rw [← add_smul, add_comm (-y k), ← sub_eq_add_neg]
    rw [hterm_eq, hclm] at hadd
    exact hadd
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ hterm k
  have hfun : (fun l : EuclideanSpace ℝ (Fin I) ↦
      ∑ k ∈ Finset.univ, (-y k * (∑ j : Fin J, W j k * x j + ∑ i : Fin I, A i k * l i) +
        φ (∑ j : Fin J, W j k * x j + ∑ i : Fin I, A i k * l i))) =
      fun l ↦ singleLayerLoss φ W A x y l := by
    ext l; exact (singleLayerLoss_eq_sum φ W A x y l).symm
  have hdual : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin I)))
      (WithLp.toLp 2 (A *ᵥ (sigVec σ (linearPredictor W A x lam)).ofLp - A *ᵥ y.ofLp)) =
      ∑ k ∈ Finset.univ, (sigVec σ (linearPredictor W A x lam) k - y k) •
        ∑ i : Fin I, (A i k) • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin I) →L[ℝ] ℝ) := by
    ext h
    rw [InnerProductSpace.toDual_apply_apply, inner_toLp_left, sum_apply]
    simp only [dotProduct, Pi.sub_apply, mulVec, smul_apply, sum_apply, EuclideanSpace.proj,
      PiLp.proj_apply, smul_eq_mul, sigVec_apply]
    calc
      ∑ i : Fin I, ((∑ k : Fin K, A i k * σ (linearPredictor W A x lam k)) -
          ∑ k : Fin K, A i k * y k) * h i
        = ∑ i : Fin I, (∑ k : Fin K, (A i k * σ (linearPredictor W A x lam k) - A i k * y k)) *
            h i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_sub_distrib]
      _ = ∑ i : Fin I, ∑ k : Fin K,
            (A i k * σ (linearPredictor W A x lam k) - A i k * y k) * h i := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_mul _ _ _
      _ = ∑ k : Fin K, ∑ i : Fin I,
            (A i k * σ (linearPredictor W A x lam k) - A i k * y k) * h i :=
          Finset.sum_comm
      _ = ∑ k ∈ Finset.univ,
            (σ (linearPredictor W A x lam k) - y k) * ∑ i : Fin I, A i k * h i := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hfun, ← hdual] at hsum
  exact hsum

/-- First-order stationarity of `singleLayerLoss` wrt $\boldsymbol{\lambda}$ when
$A \boldsymbol{y} = \boldsymbol{b}$:
$\nabla_{\boldsymbol{\lambda}} \ell(W, \boldsymbol{\lambda}) = \boldsymbol{0} \iff
A \boldsymbol{\sigma}(W^T \boldsymbol{x} + A^T \boldsymbol{\lambda}) = \boldsymbol{b}$. -/
theorem hasGradientAt_singleLayerLoss_lam_eq_zero_iff {J K I : ℕ} {σ φ : ℝ → ℝ}
    (hφ : IsSigmoidIntegral σ φ) (W : Matrix (Fin J) (Fin K) ℝ)
    (A : Matrix (Fin I) (Fin K) ℝ) (x : EuclideanSpace ℝ (Fin J))
    (y : EuclideanSpace ℝ (Fin K)) (b : EuclideanSpace ℝ (Fin I))
    (hyb : A *ᵥ y.ofLp = b.ofLp) (lam : EuclideanSpace ℝ (Fin I)) :
    HasGradientAt (fun l ↦ singleLayerLoss φ W A x y l) 0 lam ↔
      A *ᵥ (sigVec σ (linearPredictor W A x lam)).ofLp = b.ofLp := by
  have hg := hasGradientAt_singleLayerLoss_lam hφ W A x y lam
  rw [hyb] at hg
  constructor
  · intro h0
    have heq := hg.unique h0
    exact sub_eq_zero.mp (congrArg WithLp.ofLp heq)
  · intro hAb
    have hzero : WithLp.toLp 2 (A *ᵥ (sigVec σ (linearPredictor W A x lam)).ofLp - b.ofLp) =
        (0 : EuclideanSpace ℝ (Fin I)) := by
      ext i; simp [hAb]
    rwa [hzero] at hg

/-- Multi-instance dual objective:
$E_{\mathrm{gensig}}^{(\mathrm{total})}(W, \{\boldsymbol{\lambda}_n\}) =
\sum_{n=1}^N \ell_n(W, \boldsymbol{\lambda}_n)$. -/
noncomputable def gensigTotalDual {N J K I : ℕ} (φ : ℝ → ℝ) (W : Matrix (Fin J) (Fin K) ℝ)
    (A : Matrix (Fin I) (Fin K) ℝ) (x : Fin N → EuclideanSpace ℝ (Fin J))
    (y : Fin N → EuclideanSpace ℝ (Fin K)) (lam : Fin N → EuclideanSpace ℝ (Fin I)) : ℝ :=
  ∑ n : Fin N, singleLayerLoss φ W A (x n) (y n) (lam n)

theorem gensigTotalDual_def {N J K I : ℕ} (φ : ℝ → ℝ) (W : Matrix (Fin J) (Fin K) ℝ)
    (A : Matrix (Fin I) (Fin K) ℝ) (x : Fin N → EuclideanSpace ℝ (Fin J))
    (y : Fin N → EuclideanSpace ℝ (Fin K)) (lam : Fin N → EuclideanSpace ℝ (Fin I)) :
    gensigTotalDual φ W A x y lam =
      ∑ n : Fin N, singleLayerLoss φ W A (x n) (y n) (lam n) :=
  rfl

/-- Componentwise expansion of `gensigTotalDual`. -/
theorem gensigTotalDual_eq_sum_coords {N J K I : ℕ} (φ : ℝ → ℝ) (W : Matrix (Fin J) (Fin K) ℝ)
    (A : Matrix (Fin I) (Fin K) ℝ) (x : Fin N → EuclideanSpace ℝ (Fin J))
    (y : Fin N → EuclideanSpace ℝ (Fin K)) (lam : Fin N → EuclideanSpace ℝ (Fin I)) :
    gensigTotalDual φ W A x y lam =
      ∑ n : Fin N, ∑ k : Fin K,
        (-y n k * (∑ j : Fin J, W j k * x n j + ∑ i : Fin I, A i k * lam n i) +
          φ (∑ j : Fin J, W j k * x n j + ∑ i : Fin I, A i k * lam n i)) := by
  rw [gensigTotalDual_def]
  exact Finset.sum_congr rfl fun n _ ↦ singleLayerLoss_eq_sum φ W A (x n) (y n) (lam n)

end DualObjectives

/-! ### Difference of Bregman Divergences, Lemma 3, and Corollary 3 -/

section BregmanDifference

/-- **Scalar difference of Bregman divergences**:
for $y, z, v \in \mathrm{range}(\sigma)$,
$B_{\mathrm{gensig}}(y \| v) - B_{\mathrm{gensig}}(z \| v) =
(z - y) u(v) + \psi(y) - \psi(z)$. -/
theorem bregmanDiv_sub_bregmanDiv {σ φ : ℝ → ℝ} (hσ : IsGeneralizedSigmoid σ)
    (hφ : IsSigmoidIntegral σ φ) {y z v : ℝ} (hv : v ∈ Set.range σ) :
    bregmanDivergence (genNegEntropy σ φ) y v - bregmanDivergence (genNegEntropy σ φ) z v =
      (z - y) * invSigmoid σ v + genNegEntropy σ φ y - genNegEntropy σ φ z := by
  rw [bregmanDiv_genNegEntropy_eq hσ hφ hv, bregmanDiv_genNegEntropy_eq hσ hφ hv,
    genNegEntropy_def, genNegEntropy_def]
  ring

/-- **Vector difference of Bregman divergences**: for
$\boldsymbol{y}, \boldsymbol{z}, \boldsymbol{v} \in (\mathrm{range}\,\sigma)^K$,
$B_{\mathrm{gensig}}(\boldsymbol{y} \| \boldsymbol{v}) -
B_{\mathrm{gensig}}(\boldsymbol{z} \| \boldsymbol{v}) =
\langle \boldsymbol{z} - \boldsymbol{y}, \boldsymbol{u}(\boldsymbol{v}) \rangle +
\boldsymbol{\Psi}(\boldsymbol{y}) - \boldsymbol{\Psi}(\boldsymbol{z})$. -/
theorem bregmanDivVec_sub_bregmanDivVec {K : ℕ} {σ φ : ℝ → ℝ} (hσ : IsGeneralizedSigmoid σ)
    (hφ : IsSigmoidIntegral σ φ) {y z v : EuclideanSpace ℝ (Fin K)}
    (hv : v ∈ sigRangeVec σ K) :
    bregmanDivergence (genNegEntropyVec σ φ) y v -
        bregmanDivergence (genNegEntropyVec σ φ) z v =
      ⟪z - y, invSigVec σ v⟫_ℝ + genNegEntropyVec σ φ y - genNegEntropyVec σ φ z := by
  rw [bregmanDiv_genNegEntropyVec_eq_sum hσ hφ hv, bregmanDiv_genNegEntropyVec_eq_sum hσ hφ hv,
    ← Finset.sum_sub_distrib, inner_eq_dotProduct_left, dotProduct]
  simp_rw [bregmanDiv_sub_bregmanDiv hσ hφ (hv _)]
  simp only [PiLp.sub_apply, invSigVec_apply, genNegEntropyVec_def, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]

/-- **Lemma 3 (explicit formula)**: when
$\boldsymbol{v} = \boldsymbol{\sigma}(W^T \boldsymbol{x})$, the difference of vector Bregman
divergences depends on $W$ solely through
$(\boldsymbol{z} - \boldsymbol{y})^T W^T \boldsymbol{x}$. -/
theorem bregmanDivVec_sub_at_sigVec_transpose_mulVec {J K : ℕ} {σ φ : ℝ → ℝ}
    (hσ : IsGeneralizedSigmoid σ) (hφ : IsSigmoidIntegral σ φ)
    (W : Matrix (Fin J) (Fin K) ℝ) (x : EuclideanSpace ℝ (Fin J))
    (y z : EuclideanSpace ℝ (Fin K)) :
    bregmanDivergence (genNegEntropyVec σ φ) y (sigVec σ (WithLp.toLp 2 (Wᵀ *ᵥ x.ofLp))) -
        bregmanDivergence (genNegEntropyVec σ φ) z (sigVec σ (WithLp.toLp 2 (Wᵀ *ᵥ x.ofLp))) =
      (z.ofLp - y.ofLp) ⬝ᵥ (Wᵀ *ᵥ x.ofLp) + genNegEntropyVec σ φ y - genNegEntropyVec σ φ z := by
  have hv := sigVec_mem_sigRangeVec σ (WithLp.toLp 2 (Wᵀ *ᵥ x.ofLp))
  rw [bregmanDivVec_sub_bregmanDivVec hσ hφ hv, invSigVec_apply_sigVec hσ, inner_toLp_right]
  rfl

/-- **Lemma 3 (linear-map form)**: the weight-dependent part
$W \mapsto (\boldsymbol{z} - \boldsymbol{y})^T W^T \boldsymbol{x}$ of the difference of Bregman
divergences is a linear map in the weight matrix $W$. -/
theorem isLinearMap_bregmanDivVec_diff_weightPart {J K : ℕ}
    (x : EuclideanSpace ℝ (Fin J)) (y z : EuclideanSpace ℝ (Fin K)) :
    IsLinearMap ℝ (fun W : Matrix (Fin J) (Fin K) ℝ ↦ (z.ofLp - y.ofLp) ⬝ᵥ (Wᵀ *ᵥ x.ofLp)) := by
  constructor
  · intro W₁ W₂
    rw [Matrix.transpose_add, add_mulVec, dotProduct_add]
  · intro c W
    rw [Matrix.transpose_smul, smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- **Lemma 3 (affine combination in $W$)**: for any $\boldsymbol{y}, \boldsymbol{z}$,
the full difference of Bregman divergences $F(W) =
B_{\mathrm{gensig}}(\boldsymbol{y} \| \boldsymbol{\sigma}(W^T \boldsymbol{x})) -
B_{\mathrm{gensig}}(\boldsymbol{z} \| \boldsymbol{\sigma}(W^T \boldsymbol{x}))$ is affine in $W$:
$F(a W_1 + b W_2) = a F(W_1) + b F(W_2)$ whenever $a + b = 1$. -/
theorem bregmanDivVec_sub_affine_in_weights {J K : ℕ} {σ φ : ℝ → ℝ}
    (hσ : IsGeneralizedSigmoid σ) (hφ : IsSigmoidIntegral σ φ)
    (W₁ W₂ : Matrix (Fin J) (Fin K) ℝ) (x : EuclideanSpace ℝ (Fin J))
    (y z : EuclideanSpace ℝ (Fin K)) {a b : ℝ} (hab : a + b = 1) :
    let F := fun W : Matrix (Fin J) (Fin K) ℝ ↦
      bregmanDivergence (genNegEntropyVec σ φ) y (sigVec σ (WithLp.toLp 2 (Wᵀ *ᵥ x.ofLp))) -
      bregmanDivergence (genNegEntropyVec σ φ) z (sigVec σ (WithLp.toLp 2 (Wᵀ *ᵥ x.ofLp)))
    F (a • W₁ + b • W₂) = a * F W₁ + b * F W₂ := by
  intro F
  dsimp only [F]
  rw [bregmanDivVec_sub_at_sigVec_transpose_mulVec hσ hφ (a • W₁ + b • W₂) x y z,
    bregmanDivVec_sub_at_sigVec_transpose_mulVec hσ hφ W₁ x y z,
    bregmanDivVec_sub_at_sigVec_transpose_mulVec hσ hφ W₂ x y z]
  have hlin := isLinearMap_bregmanDivVec_diff_weightPart x y z
  rw [hlin.map_add, hlin.map_smul, hlin.map_smul, smul_eq_mul, smul_eq_mul]
  have hcy : (a + b) * genNegEntropyVec σ φ y = genNegEntropyVec σ φ y := by rw [hab, one_mul]
  have hcz : (a + b) * genNegEntropyVec σ φ z = genNegEntropyVec σ φ z := by rw [hab, one_mul]
  linarith

/-- The identity activation $\sigma(u) = u$ is a generalized sigmoid. -/
theorem isGeneralizedSigmoid_id : IsGeneralizedSigmoid (id : ℝ → ℝ) :=
  ⟨differentiable_id, fun u ↦ by simp⟩

/-- The quadratic potential $\phi(u) = u^2 / 2$ satisfies `IsSigmoidIntegral id`. -/
theorem isSigmoidIntegral_half_sq : IsSigmoidIntegral (id : ℝ → ℝ) (fun u : ℝ ↦ u ^ 2 / 2) := by
  intro u
  simpa [sq] using ((hasDerivAt_id u).mul (hasDerivAt_id u)).div_const 2

/-- **Corollary 3 (scalar)**: for $\phi(u) = u^2 / 2$, the difference of generalized Bregman
divergences reduces to the difference of squared errors
$\frac{1}{2}(y - v)^2 - \frac{1}{2}(z - v)^2$. -/
theorem bregmanDiv_l2_sub_eq (y z v : ℝ) :
    bregmanDivergence (genNegEntropy id (fun u : ℝ ↦ u ^ 2 / 2)) y v -
        bregmanDivergence (genNegEntropy id (fun u : ℝ ↦ u ^ 2 / 2)) z v =
      (1 / 2 : ℝ) * (y - v) ^ 2 - (1 / 2 : ℝ) * (z - v) ^ 2 := by
  have hv : v ∈ Set.range (id : ℝ → ℝ) := ⟨v, rfl⟩
  rw [bregmanDiv_genNegEntropy_eq isGeneralizedSigmoid_id isSigmoidIntegral_half_sq hv,
    bregmanDiv_genNegEntropy_eq isGeneralizedSigmoid_id isSigmoidIntegral_half_sq hv]
  have hid : ∀ t : ℝ, invSigmoid id t = t := fun t ↦ invSigmoid_apply_sig isGeneralizedSigmoid_id t
  rw [hid y, hid z, hid v]
  ring

/-- **Corollary 3 (vector)**: for $\phi(u) = u^2 / 2$, the difference of vector generalized
Bregman divergences reduces to the difference of squared Euclidean norms
$\frac{1}{2}\|\boldsymbol{y} - \boldsymbol{v}\|_2^2 -
\frac{1}{2}\|\boldsymbol{z} - \boldsymbol{v}\|_2^2$. -/
theorem bregmanDivVec_l2_sub_eq {K : ℕ} (y z v : EuclideanSpace ℝ (Fin K)) :
    bregmanDivergence (genNegEntropyVec id (fun u : ℝ ↦ u ^ 2 / 2)) y v -
        bregmanDivergence (genNegEntropyVec id (fun u : ℝ ↦ u ^ 2 / 2)) z v =
      (1 / 2 : ℝ) * ‖y - v‖ ^ 2 - (1 / 2 : ℝ) * ‖z - v‖ ^ 2 := by
  have hv : v ∈ sigRangeVec (id : ℝ → ℝ) K := fun k ↦ ⟨v k, rfl⟩
  rw [bregmanDiv_genNegEntropyVec_eq_sum isGeneralizedSigmoid_id isSigmoidIntegral_half_sq hv,
    bregmanDiv_genNegEntropyVec_eq_sum isGeneralizedSigmoid_id isSigmoidIntegral_half_sq hv,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact bregmanDiv_l2_sub_eq (y k) (z k) (v k)

end BregmanDifference

/-! ### Saddle-Point Lagrangian and Lemma 4 -/

section SaddlePointDuality

/-- Single-instance difference-of-Bregman-divergences saddle-point Lagrangian:
$\mathcal{L}_{\mathrm{gensig}}(W, \boldsymbol{z}, \boldsymbol{\lambda}) =
(\boldsymbol{z} - \boldsymbol{y})^T W^T \boldsymbol{x} -
\boldsymbol{e}^T \boldsymbol{\psi}(\boldsymbol{z}) +
\boldsymbol{\lambda}^T (A\boldsymbol{z} - \boldsymbol{b})$. -/
noncomputable def gensigLagrangian {J K I : ℕ} (σ φ : ℝ → ℝ)
    (W : Matrix (Fin J) (Fin K) ℝ) (A : Matrix (Fin I) (Fin K) ℝ)
    (x : EuclideanSpace ℝ (Fin J)) (y : EuclideanSpace ℝ (Fin K))
    (b : EuclideanSpace ℝ (Fin I)) (z : EuclideanSpace ℝ (Fin K))
    (lam : EuclideanSpace ℝ (Fin I)) : ℝ :=
  (z.ofLp - y.ofLp) ⬝ᵥ (Wᵀ *ᵥ x.ofLp) - genNegEntropyVec σ φ z +
    lam.ofLp ⬝ᵥ (A *ᵥ z.ofLp - b.ofLp)

theorem gensigLagrangian_def {J K I : ℕ} (σ φ : ℝ → ℝ) (W : Matrix (Fin J) (Fin K) ℝ)
    (A : Matrix (Fin I) (Fin K) ℝ) (x : EuclideanSpace ℝ (Fin J))
    (y : EuclideanSpace ℝ (Fin K)) (b : EuclideanSpace ℝ (Fin I))
    (z : EuclideanSpace ℝ (Fin K)) (lam : EuclideanSpace ℝ (Fin I)) :
    gensigLagrangian σ φ W A x y b z lam =
      (z.ofLp - y.ofLp) ⬝ᵥ (Wᵀ *ᵥ x.ofLp) - genNegEntropyVec σ φ z +
        lam.ofLp ⬝ᵥ (A *ᵥ z.ofLp - b.ofLp) :=
  rfl

/-- Multi-instance difference-of-Bregman-divergences saddle-point Lagrangian. -/
noncomputable def gensigTotalLagrangian {N J K I : ℕ} (σ φ : ℝ → ℝ)
    (W : Matrix (Fin J) (Fin K) ℝ) (A : Matrix (Fin I) (Fin K) ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin J)) (y : Fin N → EuclideanSpace ℝ (Fin K))
    (b : Fin N → EuclideanSpace ℝ (Fin I)) (z : Fin N → EuclideanSpace ℝ (Fin K))
    (lam : Fin N → EuclideanSpace ℝ (Fin I)) : ℝ :=
  ∑ n : Fin N, gensigLagrangian σ φ W A (x n) (y n) (b n) (z n) (lam n)

theorem gensigTotalLagrangian_def {N J K I : ℕ} (σ φ : ℝ → ℝ)
    (W : Matrix (Fin J) (Fin K) ℝ) (A : Matrix (Fin I) (Fin K) ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin J)) (y : Fin N → EuclideanSpace ℝ (Fin K))
    (b : Fin N → EuclideanSpace ℝ (Fin I)) (z : Fin N → EuclideanSpace ℝ (Fin K))
    (lam : Fin N → EuclideanSpace ℝ (Fin I)) :
    gensigTotalLagrangian σ φ W A x y b z lam =
      ∑ n : Fin N, gensigLagrangian σ φ W A (x n) (y n) (b n) (z n) (lam n) :=
  rfl

/-- Exact relation between the constrained difference of Bregman divergences and
`gensigLagrangian`:
$B_{\mathrm{gensig}}(\boldsymbol{y} \| \boldsymbol{\sigma}(W^T \boldsymbol{x})) -
B_{\mathrm{gensig}}(\boldsymbol{z} \| \boldsymbol{\sigma}(W^T \boldsymbol{x})) +
\boldsymbol{\lambda}^T (A\boldsymbol{z} - \boldsymbol{b}) =
\mathcal{L}_{\mathrm{gensig}}(W, \boldsymbol{z}, \boldsymbol{\lambda}) +
\boldsymbol{\Psi}(\boldsymbol{y})$. -/
theorem bregmanDivVec_lagrangian_eq {J K I : ℕ} {σ φ : ℝ → ℝ}
    (hσ : IsGeneralizedSigmoid σ) (hφ : IsSigmoidIntegral σ φ)
    (W : Matrix (Fin J) (Fin K) ℝ) (A : Matrix (Fin I) (Fin K) ℝ)
    (x : EuclideanSpace ℝ (Fin J)) (y z : EuclideanSpace ℝ (Fin K))
    (b lam : EuclideanSpace ℝ (Fin I)) :
    bregmanDivergence (genNegEntropyVec σ φ) y (sigVec σ (WithLp.toLp 2 (Wᵀ *ᵥ x.ofLp))) -
        bregmanDivergence (genNegEntropyVec σ φ) z (sigVec σ (WithLp.toLp 2 (Wᵀ *ᵥ x.ofLp))) +
        lam.ofLp ⬝ᵥ (A *ᵥ z.ofLp - b.ofLp) =
      gensigLagrangian σ φ W A x y b z lam + genNegEntropyVec σ φ y := by
  rw [bregmanDivVec_sub_at_sigVec_transpose_mulVec hσ hφ W x y z, gensigLagrangian_def]
  ring

/-- Inner-product identity separating the $\boldsymbol{z}$-dependent terms of `gensigLagrangian`:
$\mathcal{L}_{\mathrm{gensig}}(W, \boldsymbol{z}, \boldsymbol{\lambda}) =
\langle \boldsymbol{z}, W^T \boldsymbol{x} + A^T \boldsymbol{\lambda} \rangle -
\boldsymbol{\Psi}(\boldsymbol{z}) - \boldsymbol{y}^T W^T \boldsymbol{x} -
\boldsymbol{b}^T \boldsymbol{\lambda}$. -/
theorem gensigLagrangian_eq_inner {J K I : ℕ} (σ φ : ℝ → ℝ) (W : Matrix (Fin J) (Fin K) ℝ)
    (A : Matrix (Fin I) (Fin K) ℝ) (x : EuclideanSpace ℝ (Fin J))
    (y : EuclideanSpace ℝ (Fin K)) (b : EuclideanSpace ℝ (Fin I))
    (z : EuclideanSpace ℝ (Fin K)) (lam : EuclideanSpace ℝ (Fin I)) :
    gensigLagrangian σ φ W A x y b z lam =
      ⟪z, linearPredictor W A x lam⟫_ℝ - genNegEntropyVec σ φ z -
        ⟪y, WithLp.toLp 2 (Wᵀ *ᵥ x.ofLp)⟫_ℝ - ⟪b, lam⟫_ℝ := by
  rw [gensigLagrangian_def, inner_eq_dotProduct_left, inner_toLp_right, inner_eq_dotProduct_left]
  change (z.ofLp - y.ofLp) ⬝ᵥ (Wᵀ *ᵥ x.ofLp) - genNegEntropyVec σ φ z +
      lam.ofLp ⬝ᵥ (A *ᵥ z.ofLp - b.ofLp) =
    z.ofLp ⬝ᵥ (Wᵀ *ᵥ x.ofLp + Aᵀ *ᵥ lam.ofLp) - genNegEntropyVec σ φ z -
      y.ofLp ⬝ᵥ (Wᵀ *ᵥ x.ofLp) - b.ofLp ⬝ᵥ lam.ofLp
  have h1 : z.ofLp ⬝ᵥ (Aᵀ *ᵥ lam.ofLp) = lam.ofLp ⬝ᵥ (A *ᵥ z.ofLp) := by
    rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  rw [dotProduct_sub, sub_dotProduct, dotProduct_add, h1, dotProduct_comm b.ofLp lam.ofLp]
  ring

/-- Gradient of $\boldsymbol{z} \mapsto \mathcal{L}_{\mathrm{gensig}}(W, \boldsymbol{z},
\boldsymbol{\lambda})$ on $(\mathrm{range}\,\sigma)^K$:
$\nabla_{\boldsymbol{z}} \mathcal{L}_{\mathrm{gensig}} =
W^T \boldsymbol{x} + A^T \boldsymbol{\lambda} - \boldsymbol{u}(\boldsymbol{z})$. -/
theorem hasGradientAt_gensigLagrangian_z {J K I : ℕ} {σ φ : ℝ → ℝ}
    (hσ : IsGeneralizedSigmoid σ) (hφ : IsSigmoidIntegral σ φ)
    (W : Matrix (Fin J) (Fin K) ℝ) (A : Matrix (Fin I) (Fin K) ℝ)
    (x : EuclideanSpace ℝ (Fin J)) (y : EuclideanSpace ℝ (Fin K))
    (b : EuclideanSpace ℝ (Fin I)) {z : EuclideanSpace ℝ (Fin K)} (hz : z ∈ sigRangeVec σ K)
    (lam : EuclideanSpace ℝ (Fin I)) :
    HasGradientAt (fun w ↦ gensigLagrangian σ φ W A x y b w lam)
      (linearPredictor W A x lam - invSigVec σ z) z := by
  have hfun : (fun w ↦ gensigLagrangian σ φ W A x y b w lam) =
      fun w ↦ ⟪w, linearPredictor W A x lam⟫_ℝ - genNegEntropyVec σ φ w +
        (-⟪y, WithLp.toLp 2 (Wᵀ *ᵥ x.ofLp)⟫_ℝ - ⟪b, lam⟫_ℝ) := by
    ext w
    rw [gensigLagrangian_eq_inner]
    ring
  rw [hfun, hasGradientAt_iff_hasFDerivAt, map_sub]
  have hlin : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin K) ↦ ⟪w, linearPredictor W A x lam⟫_ℝ)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin K)) (linearPredictor W A x lam)) z := by
    have heq : (fun w : EuclideanSpace ℝ (Fin K) ↦ ⟪w, linearPredictor W A x lam⟫_ℝ) =
        ⇑(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin K)) (linearPredictor W A x lam)) := by
      ext w
      rw [InnerProductSpace.toDual_apply_apply, real_inner_comm]
    rw [heq]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin K))
      (linearPredictor W A x lam)).hasFDerivAt
  exact (hlin.sub (hasGradientAt_genNegEntropyVec hσ hφ hz).hasFDerivAt).add_const _

/-- Strict concavity of $\boldsymbol{z} \mapsto \mathcal{L}_{\mathrm{gensig}}(W, \boldsymbol{z},
\boldsymbol{\lambda})$ on $(\mathrm{range}\,\sigma)^K$. -/
theorem strictConcaveOn_gensigLagrangian_z {J K I : ℕ} {σ φ : ℝ → ℝ}
    (hσ : IsGeneralizedSigmoid σ) (hφ : IsSigmoidIntegral σ φ)
    (W : Matrix (Fin J) (Fin K) ℝ) (A : Matrix (Fin I) (Fin K) ℝ)
    (x : EuclideanSpace ℝ (Fin J)) (y : EuclideanSpace ℝ (Fin K))
    (b : EuclideanSpace ℝ (Fin I)) (lam : EuclideanSpace ℝ (Fin I)) :
    StrictConcaveOn ℝ (sigRangeVec σ K)
      (fun w ↦ gensigLagrangian σ φ W A x y b w lam) := by
  refine ⟨convex_sigRangeVec hσ K, fun z₁ hz₁ z₂ hz₂ hne a b' ha hb hab ↦ ?_⟩
  dsimp only
  have hsc := (strictConvexOn_genNegEntropyVec hσ hφ K).2 hz₁ hz₂ hne ha hb hab
  simp only [smul_eq_mul] at hsc
  rw [gensigLagrangian_eq_inner, gensigLagrangian_eq_inner, gensigLagrangian_eq_inner]
  simp only [smul_eq_mul, inner_add_left, real_inner_smul_left]
  have hc1 : (a + b') * ⟪y, WithLp.toLp 2 (Wᵀ *ᵥ x.ofLp)⟫_ℝ =
      ⟪y, WithLp.toLp 2 (Wᵀ *ᵥ x.ofLp)⟫_ℝ := by rw [hab, one_mul]
  have hc2 : (a + b') * ⟪b, lam⟫_ℝ = ⟪b, lam⟫_ℝ := by rw [hab, one_mul]
  linarith

/-- **Lemma 4 (primal maximizer, single instance)**: for fixed $(W, \boldsymbol{\lambda})$,
$\boldsymbol{z}^* = \boldsymbol{\sigma}(W^T \boldsymbol{x} + A^T \boldsymbol{\lambda})$ is the
unique global maximizer of $\boldsymbol{z} \mapsto \mathcal{L}_{\mathrm{gensig}}(W, \boldsymbol{z},
\boldsymbol{\lambda})$ on $(\mathrm{range}\,\sigma)^K$. -/
theorem gensigLagrangian_isMaxOn_sigVec {J K I : ℕ} {σ φ : ℝ → ℝ}
    (hσ : IsGeneralizedSigmoid σ) (hφ : IsSigmoidIntegral σ φ)
    (W : Matrix (Fin J) (Fin K) ℝ) (A : Matrix (Fin I) (Fin K) ℝ)
    (x : EuclideanSpace ℝ (Fin J)) (y : EuclideanSpace ℝ (Fin K))
    (b : EuclideanSpace ℝ (Fin I)) (lam : EuclideanSpace ℝ (Fin I)) :
    IsMaxOn (fun w ↦ gensigLagrangian σ φ W A x y b w lam)
      (sigRangeVec σ K) (sigVec σ (linearPredictor W A x lam)) := by
  set zStar := sigVec σ (linearPredictor W A x lam)
  have hzStar_mem : zStar ∈ sigRangeVec σ K := sigVec_mem_sigRangeVec σ _
  intro z hz
  change gensigLagrangian σ φ W A x y b z lam ≤ gensigLagrangian σ φ W A x y b zStar lam
  have hconv : ConvexOn ℝ (sigRangeVec σ K)
      (fun w ↦ -gensigLagrangian σ φ W A x y b w lam) :=
    (strictConcaveOn_gensigLagrangian_z hσ hφ W A x y b lam).concaveOn.neg
  have htan := (convexOn_iff_tangent_le_of_hasFDerivWithinAt (convex_sigRangeVec hσ K)
    (fun w hw ↦ (hasGradientAt_gensigLagrangian_z hσ hφ W A x y b hw lam
      ).hasFDerivAt.fun_neg.hasFDerivWithinAt)).mp hconv z hz zStar hzStar_mem
  rw [invSigVec_apply_sigVec hσ, sub_self, map_zero, neg_zero, zero_apply, add_zero] at htan
  linarith

/-- Uniqueness of the primal maximizer $\boldsymbol{z}^* =
\boldsymbol{\sigma}(W^T \boldsymbol{x} + A^T \boldsymbol{\lambda})$ on
$(\mathrm{range}\,\sigma)^K$. -/
theorem gensigLagrangian_isMaxOn_iff {J K I : ℕ} {σ φ : ℝ → ℝ}
    (hσ : IsGeneralizedSigmoid σ) (hφ : IsSigmoidIntegral σ φ)
    (W : Matrix (Fin J) (Fin K) ℝ) (A : Matrix (Fin I) (Fin K) ℝ)
    (x : EuclideanSpace ℝ (Fin J)) (y : EuclideanSpace ℝ (Fin K))
    (b : EuclideanSpace ℝ (Fin I)) (lam : EuclideanSpace ℝ (Fin I))
    {z : EuclideanSpace ℝ (Fin K)} (hz : z ∈ sigRangeVec σ K) :
    IsMaxOn (fun w ↦ gensigLagrangian σ φ W A x y b w lam) (sigRangeVec σ K) z ↔
      z = sigVec σ (linearPredictor W A x lam) := by
  refine ⟨fun hmax ↦ by_contra fun hne ↦ ?_,
    fun h ↦ h ▸ gensigLagrangian_isMaxOn_sigVec hσ hφ W A x y b lam⟩
  set zStar := sigVec σ (linearPredictor W A x lam)
  have hzStar : zStar ∈ sigRangeVec σ K := sigVec_mem_sigRangeVec σ _
  have hsc := (strictConcaveOn_gensigLagrangian_z hσ hφ W A x y b lam).2 hz hzStar hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hle1 : gensigLagrangian σ φ W A x y b z lam ≤
      gensigLagrangian σ φ W A x y b zStar lam :=
    gensigLagrangian_isMaxOn_sigVec hσ hφ W A x y b lam hz
  have hle2 : gensigLagrangian σ φ W A x y b zStar lam ≤
      gensigLagrangian σ φ W A x y b z lam := hmax hzStar
  have hmid : (1 / 2 : ℝ) • z + (1 / 2 : ℝ) • zStar ∈ sigRangeVec σ K :=
    convex_sigRangeVec hσ K hz hzStar (by norm_num) (by norm_num) (by norm_num)
  have hle3 : gensigLagrangian σ φ W A x y b ((1 / 2 : ℝ) • z + (1 / 2 : ℝ) • zStar) lam ≤
      gensigLagrangian σ φ W A x y b zStar lam :=
    gensigLagrangian_isMaxOn_sigVec hσ hφ W A x y b lam hmid
  simp only [smul_eq_mul] at hsc
  linarith

/-- Evaluation of `gensigLagrangian` at the optimal predictor
$\boldsymbol{z}^* = \boldsymbol{\sigma}(W^T \boldsymbol{x} + A^T \boldsymbol{\lambda})$:
$\mathcal{L}_{\mathrm{gensig}}(W, \boldsymbol{z}^*, \boldsymbol{\lambda}) =
-\boldsymbol{y}^T W^T \boldsymbol{x} - \boldsymbol{b}^T \boldsymbol{\lambda} +
\sum_k \phi((W^T \boldsymbol{x} + A^T \boldsymbol{\lambda})_k)$. -/
theorem gensigLagrangian_at_sigVec {J K I : ℕ} {σ φ : ℝ → ℝ}
    (hσ : IsGeneralizedSigmoid σ) (W : Matrix (Fin J) (Fin K) ℝ)
    (A : Matrix (Fin I) (Fin K) ℝ) (x : EuclideanSpace ℝ (Fin J))
    (y : EuclideanSpace ℝ (Fin K)) (b : EuclideanSpace ℝ (Fin I))
    (lam : EuclideanSpace ℝ (Fin I)) :
    gensigLagrangian σ φ W A x y b (sigVec σ (linearPredictor W A x lam)) lam =
      -⟪y, WithLp.toLp 2 (Wᵀ *ᵥ x.ofLp)⟫_ℝ - ⟪b, lam⟫_ℝ +
        ∑ k : Fin K, φ (linearPredictor W A x lam k) := by
  set u := linearPredictor W A x lam
  rw [gensigLagrangian_eq_inner, genNegEntropyVec_eq_inner_sub_sum, invSigVec_apply_sigVec hσ]
  have hcoord : ∀ k : Fin K, invSigmoid σ (sigVec σ u k) = u k := fun k ↦ by
    rw [sigVec_apply, invSigmoid_apply_sig hσ]
  simp only [hcoord]
  ring

/-- **Lemma 4 (single-instance reduction to `singleLayerLoss`)**:
when $A \boldsymbol{y} = \boldsymbol{b}$, eliminating $\boldsymbol{z}$ at
$\boldsymbol{z}^* = \boldsymbol{\sigma}(W^T \boldsymbol{x} + A^T \boldsymbol{\lambda})$ yields
`singleLayerLoss φ W A x y lam`. -/
theorem gensigLagrangian_at_sigVec_eq_singleLayerLoss {J K I : ℕ} {σ φ : ℝ → ℝ}
    (hσ : IsGeneralizedSigmoid σ) (W : Matrix (Fin J) (Fin K) ℝ)
    (A : Matrix (Fin I) (Fin K) ℝ) (x : EuclideanSpace ℝ (Fin J))
    (y : EuclideanSpace ℝ (Fin K)) (b : EuclideanSpace ℝ (Fin I))
    (hyb : A *ᵥ y.ofLp = b.ofLp) (lam : EuclideanSpace ℝ (Fin I)) :
    gensigLagrangian σ φ W A x y b (sigVec σ (linearPredictor W A x lam)) lam =
      singleLayerLoss φ W A x y lam := by
  rw [gensigLagrangian_at_sigVec hσ, singleLayerLoss_eq_split φ W A x y b hyb]

/-- **Lemma 4 (multi-instance primal elimination)**:
$\boldsymbol{z}_n^* = \boldsymbol{\sigma}(W^T \boldsymbol{x}_n + A^T \boldsymbol{\lambda}_n)$
globally maximizes the total Lagrangian over $\{ \boldsymbol{z} \mid \forall n, \boldsymbol{z}_n \in
(\mathrm{range}\,\sigma)^K \}$. -/
theorem gensigTotalLagrangian_isMaxOn_sigVec {N J K I : ℕ} {σ φ : ℝ → ℝ}
    (hσ : IsGeneralizedSigmoid σ) (hφ : IsSigmoidIntegral σ φ)
    (W : Matrix (Fin J) (Fin K) ℝ) (A : Matrix (Fin I) (Fin K) ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin J)) (y : Fin N → EuclideanSpace ℝ (Fin K))
    (b : Fin N → EuclideanSpace ℝ (Fin I)) (lam : Fin N → EuclideanSpace ℝ (Fin I)) :
    IsMaxOn (fun w ↦ gensigTotalLagrangian σ φ W A x y b w lam)
      {w | ∀ n : Fin N, w n ∈ sigRangeVec σ K}
      (fun n ↦ sigVec σ (linearPredictor W A (x n) (lam n))) := by
  intro w hw
  change gensigTotalLagrangian σ φ W A x y b w lam ≤
    gensigTotalLagrangian σ φ W A x y b (fun n ↦ sigVec σ (linearPredictor W A (x n) (lam n))) lam
  rw [gensigTotalLagrangian_def, gensigTotalLagrangian_def]
  exact Finset.sum_le_sum fun n _ ↦
    gensigLagrangian_isMaxOn_sigVec hσ hφ W A (x n) (y n) (b n) (lam n) (hw n)

/-- Uniqueness of the multi-instance primal maximizer
$\boldsymbol{z}_n^* = \boldsymbol{\sigma}(W^T \boldsymbol{x}_n + A^T \boldsymbol{\lambda}_n)$
for `gensigTotalLagrangian` on $\{ \boldsymbol{z} \mid \forall n, \boldsymbol{z}_n \in
(\mathrm{range}\,\sigma)^K \}$. -/
theorem gensigTotalLagrangian_isMaxOn_iff {N J K I : ℕ} {σ φ : ℝ → ℝ}
    (hσ : IsGeneralizedSigmoid σ) (hφ : IsSigmoidIntegral σ φ)
    (W : Matrix (Fin J) (Fin K) ℝ) (A : Matrix (Fin I) (Fin K) ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin J)) (y : Fin N → EuclideanSpace ℝ (Fin K))
    (b : Fin N → EuclideanSpace ℝ (Fin I)) (lam : Fin N → EuclideanSpace ℝ (Fin I))
    {z : Fin N → EuclideanSpace ℝ (Fin K)} (hz : ∀ n : Fin N, z n ∈ sigRangeVec σ K) :
    IsMaxOn (fun w ↦ gensigTotalLagrangian σ φ W A x y b w lam)
        {w | ∀ n : Fin N, w n ∈ sigRangeVec σ K} z ↔
      z = fun n ↦ sigVec σ (linearPredictor W A (x n) (lam n)) := by
  refine ⟨fun hmax ↦ funext fun n ↦ ?_,
    fun h ↦ h ▸ gensigTotalLagrangian_isMaxOn_sigVec hσ hφ W A x y b lam⟩
  refine (gensigLagrangian_isMaxOn_iff hσ hφ W A (x n) (y n) (b n) (lam n) (hz n)).mp ?_
  intro v hv
  change gensigLagrangian σ φ W A (x n) (y n) (b n) v (lam n) ≤
    gensigLagrangian σ φ W A (x n) (y n) (b n) (z n) (lam n)
  have hw_mem : Function.update z n v ∈ {w | ∀ m : Fin N, w m ∈ sigRangeVec σ K} := by
    intro m
    rcases eq_or_ne m n with rfl | hne
    · simpa using hv
    · simpa [Function.update_of_ne hne] using hz m
  have hle := hmax hw_mem
  change gensigTotalLagrangian σ φ W A x y b (Function.update z n v) lam ≤
    gensigTotalLagrangian σ φ W A x y b z lam at hle
  simp only [gensigTotalLagrangian_def] at hle
  have h1 : ∑ m : Fin N, gensigLagrangian σ φ W A (x m) (y m) (b m) (Function.update z n v m)
      (lam m) =
      gensigLagrangian σ φ W A (x n) (y n) (b n) v (lam n) +
      ∑ m ∈ Finset.univ.erase n,
        gensigLagrangian σ φ W A (x m) (y m) (b m) (z m) (lam m) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ n), Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hm)]
  have h2 : ∑ m : Fin N, gensigLagrangian σ φ W A (x m) (y m) (b m) (z m) (lam m) =
      gensigLagrangian σ φ W A (x n) (y n) (b n) (z n) (lam n) +
      ∑ m ∈ Finset.univ.erase n,
        gensigLagrangian σ φ W A (x m) (y m) (b m) (z m) (lam m) :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ n)).symm
  linarith

/-- **Lemma 4 (multi-instance dual objective)**:
when $A \boldsymbol{y}_n = \boldsymbol{b}_n$ for all $n$, evaluating `gensigTotalLagrangian` at the
optimal predictors $\boldsymbol{z}_n^* = \boldsymbol{\sigma}(W^T \boldsymbol{x}_n +
A^T \boldsymbol{\lambda}_n)$ yields `gensigTotalDual φ W A x y lam`. -/
theorem gensigTotalLagrangian_at_sigVec_eq_gensigTotalDual {N J K I : ℕ} {σ φ : ℝ → ℝ}
    (hσ : IsGeneralizedSigmoid σ) (W : Matrix (Fin J) (Fin K) ℝ)
    (A : Matrix (Fin I) (Fin K) ℝ) (x : Fin N → EuclideanSpace ℝ (Fin J))
    (y : Fin N → EuclideanSpace ℝ (Fin K)) (b : Fin N → EuclideanSpace ℝ (Fin I))
    (hyb : ∀ n : Fin N, A *ᵥ (y n).ofLp = (b n).ofLp)
    (lam : Fin N → EuclideanSpace ℝ (Fin I)) :
    gensigTotalLagrangian σ φ W A x y b
        (fun n ↦ sigVec σ (linearPredictor W A (x n) (lam n))) lam =
      gensigTotalDual φ W A x y lam := by
  rw [gensigTotalLagrangian_def, gensigTotalDual_def]
  exact Finset.sum_congr rfl fun n _ ↦
    gensigLagrangian_at_sigVec_eq_singleLayerLoss hσ W A (x n) (y n) (b n) (hyb n) (lam n)

/-- **Joint convexity of the dual objective**: $(W, \{\boldsymbol{\lambda}_n\}) \mapsto
E_{\mathrm{gensig}}^{(\mathrm{total})}(W, \{\boldsymbol{\lambda}_n\})$ is convex on the entire
product space. -/
theorem convexOn_gensigTotalDual {N J K I : ℕ} {σ φ : ℝ → ℝ}
    (hσ : IsGeneralizedSigmoid σ) (hφ : IsSigmoidIntegral σ φ)
    (A : Matrix (Fin I) (Fin K) ℝ) (x : Fin N → EuclideanSpace ℝ (Fin J))
    (y : Fin N → EuclideanSpace ℝ (Fin K)) :
    ConvexOn ℝ univ
      (fun p : Matrix (Fin J) (Fin K) ℝ × (Fin N → EuclideanSpace ℝ (Fin I)) ↦
        gensigTotalDual φ p.1 A x y p.2) := by
  refine ⟨convex_univ, fun p₁ _ p₂ _ a b ha hb hab ↦ ?_⟩
  rcases p₁ with ⟨W₁, lam₁⟩
  rcases p₂ with ⟨W₂, lam₂⟩
  simp only [gensigTotalDual_eq_sum_coords, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hlin : ∑ j : Fin J, (a * W₁ j k + b * W₂ j k) * x n j +
      ∑ i : Fin I, A i k * (a * lam₁ n i + b * lam₂ n i) =
      a * (∑ j : Fin J, W₁ j k * x n j + ∑ i : Fin I, A i k * lam₁ n i) +
      b * (∑ j : Fin J, W₂ j k * x n j + ∑ i : Fin I, A i k * lam₂ n i) := by
    simp only [add_mul, mul_add, Finset.sum_add_distrib]
    have hs1 : ∑ j : Fin J, a * W₁ j k * x n j = a * ∑ j : Fin J, W₁ j k * x n j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hs2 : ∑ j : Fin J, b * W₂ j k * x n j = b * ∑ j : Fin J, W₂ j k * x n j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hs3 : ∑ i : Fin I, A i k * (a * lam₁ n i) = a * ∑ i : Fin I, A i k * lam₁ n i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hs4 : ∑ i : Fin I, A i k * (b * lam₂ n i) = b * ∑ i : Fin I, A i k * lam₂ n i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    linarith
  simp only [Matrix.add_apply, Matrix.smul_apply, Pi.add_apply, Pi.smul_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul]
  change -(y n).ofLp k * (∑ j : Fin J, (a * W₁ j k + b * W₂ j k) * x n j +
      ∑ i : Fin I, A i k * (a * lam₁ n i + b * lam₂ n i)) +
    φ (∑ j : Fin J, (a * W₁ j k + b * W₂ j k) * x n j +
      ∑ i : Fin I, A i k * (a * lam₁ n i + b * lam₂ n i)) ≤
    a * (-(y n).ofLp k * (∑ j : Fin J, W₁ j k * x n j + ∑ i : Fin I, A i k * lam₁ n i) +
      φ (∑ j : Fin J, W₁ j k * x n j + ∑ i : Fin I, A i k * lam₁ n i)) +
    b * (-(y n).ofLp k * (∑ j : Fin J, W₂ j k * x n j + ∑ i : Fin I, A i k * lam₂ n i) +
      φ (∑ j : Fin J, W₂ j k * x n j + ∑ i : Fin I, A i k * lam₂ n i))
  rw [hlin]
  have hφ_conv := (hφ.convexOn_univ hσ).2
    (mem_univ (∑ j : Fin J, W₁ j k * x n j + ∑ i : Fin I, A i k * lam₁ n i))
    (mem_univ (∑ j : Fin J, W₂ j k * x n j + ∑ i : Fin I, A i k * lam₂ n i)) ha hb hab
  simp only [smul_eq_mul] at hφ_conv
  linarith

/-- Convexity of the single-instance dual loss $\boldsymbol{\lambda} \mapsto
\ell(W, \boldsymbol{\lambda})$ on $\mathbb{R}^I$. -/
theorem convexOn_singleLayerLoss_lam {J K I : ℕ} {σ φ : ℝ → ℝ}
    (hσ : IsGeneralizedSigmoid σ) (hφ : IsSigmoidIntegral σ φ)
    (W : Matrix (Fin J) (Fin K) ℝ) (A : Matrix (Fin I) (Fin K) ℝ)
    (x : EuclideanSpace ℝ (Fin J)) (y : EuclideanSpace ℝ (Fin K)) :
    ConvexOn ℝ univ (fun lam ↦ singleLayerLoss φ W A x y lam) := by
  refine ⟨convex_univ, fun lam₁ _ lam₂ _ a b ha hb hab ↦ ?_⟩
  simp only [singleLayerLoss_eq_sum, smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hlin : ∑ j : Fin J, W j k * x j + ∑ i : Fin I, A i k * ((a • lam₁ + b • lam₂) i) =
      a * (∑ j : Fin J, W j k * x j + ∑ i : Fin I, A i k * lam₁ i) +
      b * (∑ j : Fin J, W j k * x j + ∑ i : Fin I, A i k * lam₂ i) := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
    have hsum1 : ∑ i : Fin I, A i k * (a * lam₁ i) = a * ∑ i : Fin I, A i k * lam₁ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hsum2 : ∑ i : Fin I, A i k * (b * lam₂ i) = b * ∑ i : Fin I, A i k * lam₂ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hconst : (a + b) * ∑ j : Fin J, W j k * x j = ∑ j : Fin J, W j k * x j := by
      rw [hab, one_mul]
    linarith
  change -y k * (∑ j : Fin J, W j k * x j + ∑ i : Fin I, A i k * ((a • lam₁ + b • lam₂) i)) +
      φ (∑ j : Fin J, W j k * x j + ∑ i : Fin I, A i k * ((a • lam₁ + b • lam₂) i)) ≤
    a * (-y k * (∑ j : Fin J, W j k * x j + ∑ i : Fin I, A i k * lam₁ i) +
      φ (∑ j : Fin J, W j k * x j + ∑ i : Fin I, A i k * lam₁ i)) +
    b * (-y k * (∑ j : Fin J, W j k * x j + ∑ i : Fin I, A i k * lam₂ i) +
      φ (∑ j : Fin J, W j k * x j + ∑ i : Fin I, A i k * lam₂ i))
  rw [hlin]
  have hφ_conv := (hφ.convexOn_univ hσ).2
    (mem_univ (∑ j : Fin J, W j k * x j + ∑ i : Fin I, A i k * lam₁ i))
    (mem_univ (∑ j : Fin J, W j k * x j + ∑ i : Fin I, A i k * lam₂ i)) ha hb hab
  simp only [smul_eq_mul] at hφ_conv
  linarith

/-- Convexity of the multi-instance dual objective in the multipliers for fixed weights:
$\{\boldsymbol{\lambda}_n\} \mapsto E_{\mathrm{gensig}}^{(\mathrm{total})}(W,
\{\boldsymbol{\lambda}_n\})$ is convex on the whole space. -/
theorem convexOn_gensigTotalDual_lam {N J K I : ℕ} {σ φ : ℝ → ℝ}
    (hσ : IsGeneralizedSigmoid σ) (hφ : IsSigmoidIntegral σ φ)
    (W : Matrix (Fin J) (Fin K) ℝ) (A : Matrix (Fin I) (Fin K) ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin J)) (y : Fin N → EuclideanSpace ℝ (Fin K)) :
    ConvexOn ℝ univ
      (fun lam : Fin N → EuclideanSpace ℝ (Fin I) ↦ gensigTotalDual φ W A x y lam) := by
  refine ⟨convex_univ, fun lam₁ _ lam₂ _ a b ha hb hab ↦ ?_⟩
  simp only [gensigTotalDual_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
    (convexOn_singleLayerLoss_lam hσ hφ W A (x n) (y n)).2
      (mem_univ (lam₁ n)) (mem_univ (lam₂ n)) ha hb hab

end SaddlePointDuality

end Papers.arxiv_2211_04395
