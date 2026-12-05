module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Tarek, Yijiang Huang, "Simplifying
   deflation for non-convex optimization with applications in Bayesian inference and topology
   optimization", arXiv:2201.11926 (arXiv:2201.11926v1), https://arxiv.org/abs/2201.11926. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2201_11926.DeflationWeights

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Alternative Distance Measures for Deflation

Formalization of Section 4.6 of Mohamed Tarek and Yijiang Huang,
"Simplifying deflation for non-convex optimization with applications in Bayesian inference and
topology optimization", `arXiv:2201.11926v1`
(`arxiv_version.tex`):

1. **$\ell_q$-norm distance deflation**: `lpDeflationExt` on `PiLp q (fun _ : Fin n ↦ ℝ)` and its
   minimum-distance constraint equivalence `lpDeflationExt_le_iff_dist_ge`.
2. **Generalized $\ell_2$ quadratic-form distance and deflation**: quadratic-form distance
   `quadDist Q x₁ x = (x - x₁)ᵀ Q (x - x₁)` on `EuclideanSpace ℝ (Fin n)`, diagonal-matrix
   coordinate expansion `quadDist_diagonal`, nonnegativity under positive semidefiniteness,
   definiteness under positive definiteness, global smoothness, symmetric gradient formula, and
   extended-real weight `quadDeflationExt` with finite-bound root separation.
3. **Feature-space / symmetry-quotient deflation**: pullback weight `featDeflationExt` along a
   feature or pseudo-density map `ρ : E → F`, fiber blow-up `featDeflationExt_eq_top_iff`, fiber
   exclusion under finite bounds, and feature-space minimum-distance equivalence.
4. **Hyper-ball radius deflation**: single-point (`hyperballDeflation`, `hyperballDeflationExt`)
   and multi-point (`sumHyperballDeflation`, `sumHyperballDeflationExt`) radius-offset deflation
   weights, weak and strict finite-bound characterizations, `.toReal` and local `=ᶠ[𝓝 x]`
   coercions on the exterior, exterior smoothness, Fréchet derivative, gradient, and a concrete
   `EuclideanSpace ℝ (Fin 2)` non-vacuity witness covering both interior and exterior regimes.

All declarations in this module are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2201_11926.lpDeflationExt`,
  `Papers.arxiv_2201_11926.lpDeflationExt_le_iff_dist_ge`.
- `Papers.arxiv_2201_11926.quadDist`, `Papers.arxiv_2201_11926.quadDist_diagonal`,
  `Papers.arxiv_2201_11926.quadDist_nonneg`, `Papers.arxiv_2201_11926.quadDist_eq_zero_iff`,
  `Papers.arxiv_2201_11926.contDiff_quadDist`,
  `Papers.arxiv_2201_11926.hasGradientAt_quadDist`,
  `Papers.arxiv_2201_11926.quadDeflationExt`,
  `Papers.arxiv_2201_11926.quadDist_pos_of_quadDeflationExt_le`,
  `Papers.arxiv_2201_11926.ne_of_quadDeflationExt_le`.
- `Papers.arxiv_2201_11926.featDeflationExt`,
  `Papers.arxiv_2201_11926.featDeflationExt_eq_top_iff`,
  `Papers.arxiv_2201_11926.feat_ne_of_featDeflationExt_le`,
  `Papers.arxiv_2201_11926.featDeflationExt_le_iff_dist_ge`.
- `Papers.arxiv_2201_11926.hyperballDeflation`,
  `Papers.arxiv_2201_11926.hyperballDeflationExt`,
  `Papers.arxiv_2201_11926.hyperballDeflationExt_lt_coe_iff`,
  `Papers.arxiv_2201_11926.toReal_hyperballDeflationExt_of_gt`,
  `Papers.arxiv_2201_11926.eventuallyEq_toReal_hyperballDeflationExt`,
  `Papers.arxiv_2201_11926.hyperballDeflationExt_le_iff_dist_ge`.
- `Papers.arxiv_2201_11926.sumHyperballDeflation`,
  `Papers.arxiv_2201_11926.sumHyperballDeflationExt`,
  `Papers.arxiv_2201_11926.sumHyperballDeflationExt_le_coe_iff`,
  `Papers.arxiv_2201_11926.eventuallyEq_toReal_sumHyperballDeflationExt`,
  `Papers.arxiv_2201_11926.contDiffOn_hyperballDeflation`,
  `Papers.arxiv_2201_11926.contDiffOn_sumHyperballDeflation`,
  `Papers.arxiv_2201_11926.hasFDerivAt_hyperballDeflation`,
  `Papers.arxiv_2201_11926.hasGradientAt_hyperballDeflation`,
  `Papers.arxiv_2201_11926.witness_hyperballDeflationExt_fin2`.

## Source correspondence

Anchored to `arxiv_version.tex`, Section 4.6:

- Item 1 ($\ell_q$-norm distance): `lpDeflationExt`, `lpDeflationExt_le_iff_dist_ge`.
- Item 2 (positive-semidefinite quadratic distance and diagonal weighting): `quadDist`,
  `quadDist_diagonal`, `quadDist_nonneg`, `quadDist_eq_zero_iff`, `contDiff_quadDist`,
  `hasGradientAt_quadDist`, `quadDeflationExt`, `quadDist_pos_of_quadDeflationExt_le`,
  `ne_of_quadDeflationExt_le`.
- Item 3 (pseudo-density / feature-space symmetry detection, and Item 6 neuron-space symmetry):
  `featDeflationExt`, `featDeflationExt_eq_top_iff`, `feat_ne_of_featDeflationExt_le`,
  `featDeflationExt_le_iff_dist_ge`.
- Item 4 (hyper-ball radius deflation and multi-point sum from Section 5.3):
  `hyperballDeflation`, `hyperballDeflationExt`, `hyperballDeflationExt_le_iff_dist_ge`,
  `sumHyperballDeflation`, `sumHyperballDeflationExt`, `sumHyperballDeflationExt_le_coe_iff`,
  `contDiffOn_hyperballDeflation`, `contDiffOn_sumHyperballDeflation`,
  `hasFDerivAt_hyperballDeflation`, `hasGradientAt_hyperballDeflation`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Topology
open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2201_11926

/-! ### 1. $\ell_q$-Norm Distance Deflation -/

section LpDeflation

/-- Extended-real deflation weight using the `PiLp q` norm on `ℝ^n`. -/
def lpDeflationExt {n : ℕ} (q : ENNReal) [Fact (1 ≤ q)] (p σ : ℝ)
    (x₁ x : PiLp q (fun _ : Fin n ↦ ℝ)) : EReal :=
  powerDeflationExt p σ x₁ x

/-- Definitional expansion of `lpDeflationExt`. -/
lemma lpDeflationExt_def {n : ℕ} (q : ENNReal) [Fact (1 ≤ q)] (p σ : ℝ)
    (x₁ x : PiLp q (fun _ : Fin n ↦ ℝ)) :
    lpDeflationExt q p σ x₁ x = powerDeflationExt p σ x₁ x := by rfl

/-- Evaluation formula for `lpDeflationExt`. -/
@[simp, grind =] lemma lpDeflationExt_apply {n : ℕ} (q : ENNReal) [Fact (1 ≤ q)] (p σ : ℝ)
    (x₁ x : PiLp q (fun _ : Fin n ↦ ℝ)) :
    lpDeflationExt q p σ x₁ x = powerDeflationExt p σ x₁ x := by rfl

/-- Minimum-distance constraint equivalence for `lpDeflationExt` with `p > 0` and `σ < y`. -/
theorem lpDeflationExt_le_iff_dist_ge {n : ℕ} (q : ENNReal) [Fact (1 ≤ q)]
    {p σ y : ℝ} (hp : 0 < p) (hσy : σ < y) (x₁ x : PiLp q (fun _ : Fin n ↦ ℝ)) :
    lpDeflationExt q p σ x₁ x ≤ (y : EReal) ↔ (y - σ) ^ (-p⁻¹) ≤ ‖x - x₁‖ := by
  rw [lpDeflationExt_def]
  exact powerDeflationExt_le_iff_dist_ge hp hσy x₁ x

end LpDeflation

/-! ### 2. Generalized $\ell_2$ Quadratic-Form Distance Deflation -/

section QuadDeflation

/-- Generalized $\ell_2$ quadratic-form distance `(x - x₁)ᵀ Q (x - x₁)` on
`EuclideanSpace ℝ (Fin n)`. -/
def quadDist {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (x₁ x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (x - x₁).ofLp ⬝ᵥ (Q *ᵥ (x - x₁).ofLp)

/-- Definitional expansion of `quadDist`. -/
lemma quadDist_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (x₁ x : EuclideanSpace ℝ (Fin n)) :
    quadDist Q x₁ x = (x - x₁).ofLp ⬝ᵥ (Q *ᵥ (x - x₁).ofLp) := by rfl

/-- Evaluation formula for `quadDist`. -/
@[simp, grind =] lemma quadDist_apply {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (x₁ x : EuclideanSpace ℝ (Fin n)) :
    quadDist Q x₁ x = (x - x₁).ofLp ⬝ᵥ (Q *ᵥ (x - x₁).ofLp) := by rfl

/-- The quadratic-form distance from `x₁` to itself vanishes. -/
lemma quadDist_self {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (x₁ : EuclideanSpace ℝ (Fin n)) :
    quadDist Q x₁ x₁ = 0 := by
  simp [quadDist]

/-- For a diagonal weight matrix `Matrix.diagonal w`, `quadDist` reduces to the weighted sum of
squared coordinate deviations `∑ i, w i * (x i - x₁ i) ^ 2`. -/
theorem quadDist_diagonal {n : ℕ} (w : Fin n → ℝ) (x₁ x : EuclideanSpace ℝ (Fin n)) :
    quadDist (Matrix.diagonal w) x₁ x = ∑ i, w i * (x i - x₁ i) ^ 2 := by
  rw [quadDist_def, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mulVec_diagonal]
  change (x i - x₁ i) * (w i * (x i - x₁ i)) = w i * (x i - x₁ i) ^ 2
  ring

/-- For a positive-semidefinite matrix `Q`, `quadDist Q x₁ x ≥ 0`. -/
theorem quadDist_nonneg {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef)
    (x₁ x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ quadDist Q x₁ x := by
  simpa [quadDist] using hQ.dotProduct_mulVec_nonneg (x - x₁).ofLp

/-- For a positive-definite matrix `Q`, `quadDist Q x₁ x = 0` iff `x = x₁`. -/
theorem quadDist_eq_zero_iff {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef)
    (x₁ x : EuclideanSpace ℝ (Fin n)) :
    quadDist Q x₁ x = 0 ↔ x = x₁ := by
  constructor
  · intro h
    by_contra hne
    have hsub : (x - x₁).ofLp ≠ 0 := fun h0 ↦
      hne (sub_eq_zero.mp ((WithLp.ofLp_eq_zero (p := 2)).mp h0))
    have hpos : 0 < quadDist Q x₁ x := by simpa [quadDist] using hQ.dotProduct_mulVec_pos hsub
    linarith
  · intro heq
    rw [heq]
    exact quadDist_self Q x₁

private lemma quadDist_eq_inner {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (x₁ x : EuclideanSpace ℝ (Fin n)) :
    quadDist Q x₁ x = ⟪x - x₁, Q.toEuclideanLin (x - x₁)⟫ := by
  rw [quadDist_def, EuclideanSpace.inner_eq_star_dotProduct]
  change (x - x₁).ofLp ⬝ᵥ (Q *ᵥ (x - x₁).ofLp) = (Q *ᵥ (x - x₁).ofLp) ⬝ᵥ star (x - x₁).ofLp
  simp [dotProduct_comm]

/-- For any matrix `Q`, `x ↦ quadDist Q x₁ x` is smooth (order `⊤`) on
`EuclideanSpace ℝ (Fin n)`. -/
theorem contDiff_quadDist {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (x₁ : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ ⊤ (quadDist Q x₁) := by
  have hfun : quadDist Q x₁ = fun x ↦ ⟪x - x₁, Q.toEuclideanLin (x - x₁)⟫ := by
    ext x; exact quadDist_eq_inner Q x₁ x
  rw [hfun]
  have hsub : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin n) ↦ x - x₁) :=
    contDiff_id.sub contDiff_const
  exact hsub.inner ℝ ((Q.toEuclideanLin.toContinuousLinearMap).contDiff.comp hsub)

/-- For a symmetric matrix `Q`, the gradient of `quadDist Q x₁` at `x` is
`(2 : ℝ) • Q.toEuclideanLin (x - x₁)`. -/
theorem hasGradientAt_quadDist {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    (x₁ x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (quadDist Q x₁) ((2 : ℝ) • Q.toEuclideanLin (x - x₁)) x := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    Q.toEuclideanLin.toContinuousLinearMap
  have hfun : quadDist Q x₁ = fun y ↦ ⟪y - x₁, L (y - x₁)⟫ := by
    ext y; exact quadDist_eq_inner Q x₁ y
  rw [hfun, hasGradientAt_iff_hasFDerivAt]
  have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y - x₁)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) x :=
    (hasFDerivAt_id x).sub_const x₁
  have hL : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ L (y - x₁)) L x := by
    simpa [Function.comp_def, ContinuousLinearMap.comp_id] using L.hasFDerivAt.comp x hsub
  have hdual : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        ((2 : ℝ) • Q.toEuclideanLin (x - x₁)) =
      (fderivInnerCLM ℝ (x - x₁, L (x - x₁))).comp
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).prod L) := by
    ext v
    rw [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply]
    have hsymm : ⟪x - x₁, L v⟫ = ⟪L (x - x₁), v⟫ := by
      change ⟪x - x₁, Q.toEuclideanLin v⟫ = ⟪Q.toEuclideanLin (x - x₁), v⟫
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
      change (Q *ᵥ v.ofLp) ⬝ᵥ star (x - x₁).ofLp = v.ofLp ⬝ᵥ star (Q *ᵥ (x - x₁).ofLp)
      simp only [star_trivial]
      rw [dotProduct_comm _ (x - x₁).ofLp, Matrix.dotProduct_mulVec,
        dotProduct_comm v.ofLp, ← Matrix.vecMul_transpose, hQ.eq]
    have hsmul : ⟪(2 : ℝ) • Q.toEuclideanLin (x - x₁), v⟫ = 2 * ⟪L (x - x₁), v⟫ :=
      real_inner_smul_left (L (x - x₁)) v 2
    rw [hsmul, hsymm, real_inner_comm v (L (x - x₁))]
    ring
  rw [hdual]
  exact hsub.inner ℝ hL

/-- Extended-real deflation weight using the generalized $\ell_2$ quadratic-form distance
`quadDist Q x₁ x`, equal to `⊤` whenever `quadDist Q x₁ x ≤ 0`. -/
def quadDeflationExt {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (p σ : ℝ)
    (x₁ x : EuclideanSpace ℝ (Fin n)) : EReal :=
  if quadDist Q x₁ x ≤ 0 then ⊤ else (((quadDist Q x₁ x) ^ (-p) + σ : ℝ) : EReal)

/-- Definitional expansion of `quadDeflationExt`. -/
lemma quadDeflationExt_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (p σ : ℝ)
    (x₁ x : EuclideanSpace ℝ (Fin n)) :
    quadDeflationExt Q p σ x₁ x =
      if quadDist Q x₁ x ≤ 0 then ⊤ else (((quadDist Q x₁ x) ^ (-p) + σ : ℝ) : EReal) := by
  rfl

/-- `quadDeflationExt Q p σ x₁ x` equals `⊤` if and only if `quadDist Q x₁ x ≤ 0`. -/
@[simp, grind =] lemma quadDeflationExt_eq_top_iff {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (p σ : ℝ) (x₁ x : EuclideanSpace ℝ (Fin n)) :
    quadDeflationExt Q p σ x₁ x = ⊤ ↔ quadDist Q x₁ x ≤ 0 := by
  rw [quadDeflationExt_def]
  by_cases h : quadDist Q x₁ x ≤ 0
  · rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn h)]
    exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · rw [ite_eq_right_iff.mpr fun hy ↦ False.elim (h hy)]
    exact ⟨fun ht ↦ False.elim (EReal.coe_ne_top _ ht), fun hle ↦ False.elim (h hle)⟩

/-- Characterization of a finite upper bound on `quadDeflationExt`. -/
lemma quadDeflationExt_le_coe_iff {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (p σ y : ℝ)
    (x₁ x : EuclideanSpace ℝ (Fin n)) :
    quadDeflationExt Q p σ x₁ x ≤ (y : EReal) ↔
      0 < quadDist Q x₁ x ∧ (quadDist Q x₁ x) ^ (-p) + σ ≤ y := by
  rw [quadDeflationExt_def]
  by_cases h : quadDist Q x₁ x ≤ 0
  · rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn h)]
    exact ⟨fun htop ↦ False.elim (EReal.coe_ne_top y (top_unique htop)),
      fun hp ↦ False.elim ((not_lt.mpr h) hp.1)⟩
  · rw [ite_eq_right_iff.mpr fun hy ↦ False.elim (h hy), EReal.coe_le_coe_iff]
    exact ⟨fun hle ↦ ⟨lt_of_not_ge h, hle⟩, fun hp ↦ hp.2⟩

/-- A finite bound `quadDeflationExt Q p σ x₁ x ≤ y` forces strictly positive quadratic distance
`0 < quadDist Q x₁ x`. -/
theorem quadDist_pos_of_quadDeflationExt_le {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {p σ y : ℝ} {x₁ x : EuclideanSpace ℝ (Fin n)}
    (h : quadDeflationExt Q p σ x₁ x ≤ (y : EReal)) :
    0 < quadDist Q x₁ x :=
  ((quadDeflationExt_le_coe_iff Q p σ y x₁ x).mp h).1

/-- When `Q` is positive definite, a finite bound `quadDeflationExt Q p σ x₁ x ≤ y` forces
`x ≠ x₁`. -/
theorem ne_of_quadDeflationExt_le {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef)
    {p σ y : ℝ} {x₁ x : EuclideanSpace ℝ (Fin n)}
    (h : quadDeflationExt Q p σ x₁ x ≤ (y : EReal)) :
    x ≠ x₁ :=
  (quadDist_eq_zero_iff hQ x₁ x).not.mp (quadDist_pos_of_quadDeflationExt_le h).ne'

end QuadDeflation

/-! ### 3. Feature-Space / Symmetry-Quotient Deflation -/

section FeatureDeflation

variable {E F : Type*} [NormedAddCommGroup F]

/-- Extended-real deflation weight pulled back along a feature or symmetry-quotient map
`ρ : E → F`, equal to `⊤` on the entire fiber `{x | ρ x = ρ x₁}`. -/
def featDeflationExt (ρ : E → F) (p σ : ℝ) (x₁ x : E) : EReal :=
  powerDeflationExt p σ (ρ x₁) (ρ x)

/-- Definitional expansion of `featDeflationExt`. -/
lemma featDeflationExt_def (ρ : E → F) (p σ : ℝ) (x₁ x : E) :
    featDeflationExt ρ p σ x₁ x = powerDeflationExt p σ (ρ x₁) (ρ x) := by rfl

/-- Evaluation formula for `featDeflationExt`. -/
@[simp, grind =] lemma featDeflationExt_apply (ρ : E → F) (p σ : ℝ) (x₁ x : E) :
    featDeflationExt ρ p σ x₁ x = powerDeflationExt p σ (ρ x₁) (ρ x) := by rfl

/-- The feature-space deflation weight equals `⊤` precisely on the symmetry fiber
`{x | ρ x = ρ x₁}`. -/
theorem featDeflationExt_eq_top_iff (ρ : E → F) (p σ : ℝ) (x₁ x : E) :
    featDeflationExt ρ p σ x₁ x = ⊤ ↔ ρ x = ρ x₁ := by
  rw [featDeflationExt_def]
  exact powerDeflationExt_eq_top_iff p σ (ρ x₁) (ρ x)

/-- Characterization of a finite upper bound on `featDeflationExt`. -/
lemma featDeflationExt_le_coe_iff (ρ : E → F) (p σ y : ℝ) (x₁ x : E) :
    featDeflationExt ρ p σ x₁ x ≤ (y : EReal) ↔
      ρ x ≠ ρ x₁ ∧ powerDeflation p σ (ρ x₁) (ρ x) ≤ y := by
  rw [featDeflationExt_def]
  exact powerDeflationExt_le_coe_iff p σ y (ρ x₁) (ρ x)

/-- A finite feature-space deflation bound excludes the entire symmetry fiber
`{x | ρ x = ρ x₁}`. -/
theorem feat_ne_of_featDeflationExt_le {ρ : E → F} {p σ y : ℝ} {x₁ x : E}
    (h : featDeflationExt ρ p σ x₁ x ≤ (y : EReal)) :
    ρ x ≠ ρ x₁ :=
  ((featDeflationExt_le_coe_iff ρ p σ y x₁ x).mp h).1

/-- Minimum-distance equivalence in feature space for `featDeflationExt` with `p > 0` and
`σ < y`. -/
theorem featDeflationExt_le_iff_dist_ge (ρ : E → F) {p σ y : ℝ} (hp : 0 < p) (hσy : σ < y)
    (x₁ x : E) :
    featDeflationExt ρ p σ x₁ x ≤ (y : EReal) ↔ (y - σ) ^ (-p⁻¹) ≤ ‖ρ x - ρ x₁‖ := by
  rw [featDeflationExt_def]
  exact powerDeflationExt_le_iff_dist_ge hp hσy (ρ x₁) (ρ x)

end FeatureDeflation

/-! ### 4. Hyper-Ball Radius Deflation -/

section HyperballDeflation

variable {E : Type*} [NormedAddCommGroup E]

/-- Real-valued hyper-ball deflation scalar `m(x, x₁) = (max (‖x - x₁‖ - r) 0) ^ (-p)`. -/
def hyperballDeflation (r p : ℝ) (x₁ x : E) : ℝ :=
  (max (‖x - x₁‖ - r) 0) ^ (-p)

/-- Definitional expansion of `hyperballDeflation`. -/
lemma hyperballDeflation_def (r p : ℝ) (x₁ x : E) :
    hyperballDeflation r p x₁ x = (max (‖x - x₁‖ - r) 0) ^ (-p) := by rfl

/-- Evaluation formula for `hyperballDeflation`. -/
@[simp, grind =] lemma hyperballDeflation_apply (r p : ℝ) (x₁ x : E) :
    hyperballDeflation r p x₁ x = (max (‖x - x₁‖ - r) 0) ^ (-p) := by rfl

/-- Extended-real hyper-ball deflation scalar, equal to `⊤` on the closed ball
`{x | ‖x - x₁‖ ≤ r}` and `↑(hyperballDeflation r p x₁ x)` strictly outside the ball. -/
def hyperballDeflationExt (r p : ℝ) (x₁ x : E) : EReal :=
  if ‖x - x₁‖ ≤ r then ⊤ else (hyperballDeflation r p x₁ x : EReal)

/-- Definitional expansion of `hyperballDeflationExt`. -/
lemma hyperballDeflationExt_def (r p : ℝ) (x₁ x : E) :
    hyperballDeflationExt r p x₁ x =
      if ‖x - x₁‖ ≤ r then ⊤ else (hyperballDeflation r p x₁ x : EReal) := by rfl

/-- On the closed ball `‖x - x₁‖ ≤ r`, `hyperballDeflationExt r p x₁ x` equals `⊤`. -/
lemma hyperballDeflationExt_apply_of_le (r p : ℝ) {x₁ x : E}
    (h : ‖x - x₁‖ ≤ r) :
    hyperballDeflationExt r p x₁ x = ⊤ := by
  rw [hyperballDeflationExt_def, ite_eq_left_iff.mpr fun hn ↦ False.elim (hn h)]

/-- Strictly outside the ball (`r < ‖x - x₁‖`), `hyperballDeflationExt r p x₁ x` equals the
coerced real weight `hyperballDeflation r p x₁ x`. -/
lemma hyperballDeflationExt_apply_of_gt (r p : ℝ) {x₁ x : E}
    (h : r < ‖x - x₁‖) :
    hyperballDeflationExt r p x₁ x = (hyperballDeflation r p x₁ x : EReal) := by
  rw [hyperballDeflationExt_def, ite_eq_right_iff.mpr fun hle ↦ False.elim ((not_le.mpr h) hle)]

/-- `hyperballDeflationExt r p x₁ x` equals `⊤` if and only if `‖x - x₁‖ ≤ r`. -/
@[simp, grind =] lemma hyperballDeflationExt_eq_top_iff (r p : ℝ) (x₁ x : E) :
    hyperballDeflationExt r p x₁ x = ⊤ ↔ ‖x - x₁‖ ≤ r := by
  by_cases h : ‖x - x₁‖ ≤ r
  · rw [hyperballDeflationExt_apply_of_le r p h]
    exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · rw [hyperballDeflationExt_apply_of_gt r p (lt_of_not_ge h)]
    exact ⟨fun ht ↦ False.elim (EReal.coe_ne_top _ ht), fun hle ↦ False.elim (h hle)⟩

/-- Characterization of a finite upper bound on `hyperballDeflationExt`. -/
lemma hyperballDeflationExt_le_coe_iff (r p y : ℝ) (x₁ x : E) :
    hyperballDeflationExt r p x₁ x ≤ (y : EReal) ↔
      r < ‖x - x₁‖ ∧ hyperballDeflation r p x₁ x ≤ y := by
  by_cases h : ‖x - x₁‖ ≤ r
  · rw [hyperballDeflationExt_apply_of_le r p h]
    exact ⟨fun ht ↦ False.elim (EReal.coe_ne_top y (top_unique ht)),
      fun hp ↦ False.elim ((not_lt.mpr h) hp.1)⟩
  · have hgt : r < ‖x - x₁‖ := lt_of_not_ge h
    rw [hyperballDeflationExt_apply_of_gt r p hgt, EReal.coe_le_coe_iff]
    exact ⟨fun hle ↦ ⟨hgt, hle⟩, fun hp ↦ hp.2⟩

/-- Characterization of a strict finite upper bound on `hyperballDeflationExt`. -/
lemma hyperballDeflationExt_lt_coe_iff (r p y : ℝ) (x₁ x : E) :
    hyperballDeflationExt r p x₁ x < (y : EReal) ↔
      r < ‖x - x₁‖ ∧ hyperballDeflation r p x₁ x < y := by
  by_cases h : ‖x - x₁‖ ≤ r
  · rw [hyperballDeflationExt_apply_of_le r p h]
    exact ⟨fun ht ↦ False.elim (not_top_lt ht),
      fun hp ↦ False.elim ((not_lt.mpr h) hp.1)⟩
  · have hgt : r < ‖x - x₁‖ := lt_of_not_ge h
    rw [hyperballDeflationExt_apply_of_gt r p hgt, EReal.coe_lt_coe_iff]
    exact ⟨fun hlt ↦ ⟨hgt, hlt⟩, fun hp ↦ hp.2⟩

/-- Strictly outside the closed ball `{x | ‖x - x₁‖ ≤ r}`, converting
`hyperballDeflationExt r p x₁ x` to `ℝ` recovers `hyperballDeflation r p x₁ x`. -/
theorem toReal_hyperballDeflationExt_of_gt (r p : ℝ) {x₁ x : E} (hx : r < ‖x - x₁‖) :
    (hyperballDeflationExt r p x₁ x).toReal = hyperballDeflation r p x₁ x := by
  rw [hyperballDeflationExt_apply_of_gt r p hx, EReal.toReal_coe]

/-- Around any exterior point `x` with `r < ‖x - x₁‖`, the real coercion
`z ↦ (hyperballDeflationExt r p x₁ z).toReal` agrees locally with `hyperballDeflation r p x₁`. -/
theorem eventuallyEq_toReal_hyperballDeflationExt (r p : ℝ) {x₁ x : E} (hx : r < ‖x - x₁‖) :
    (fun z ↦ (hyperballDeflationExt r p x₁ z).toReal) =ᶠ[𝓝 x] hyperballDeflation r p x₁ := by
  have hopen : IsOpen {z : E | r < ‖z - x₁‖} :=
    isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))
  filter_upwards [hopen.mem_nhds hx] with z hz
  exact toReal_hyperballDeflationExt_of_gt r p hz

/-- The real-valued hyper-ball deflation scalar is nonnegative everywhere. -/
theorem zero_le_hyperballDeflation (r p : ℝ) (x₁ x : E) :
    0 ≤ hyperballDeflation r p x₁ x :=
  Real.rpow_nonneg (le_max_right _ _) (-p)

/-- The extended-real hyper-ball deflation scalar is nonnegative everywhere. -/
theorem zero_le_hyperballDeflationExt (r p : ℝ) (x₁ x : E) :
    (0 : EReal) ≤ hyperballDeflationExt r p x₁ x := by
  by_cases h : ‖x - x₁‖ ≤ r
  · rw [hyperballDeflationExt_apply_of_le r p h]; exact le_top
  · rw [hyperballDeflationExt_apply_of_gt r p (lt_of_not_ge h)]
    exact EReal.coe_nonneg.mpr (zero_le_hyperballDeflation r p x₁ x)

/-- For `p > 0` and `y > 0`, the extended-real hyper-ball deflation constraint
`hyperballDeflationExt r p x₁ x ≤ y` is equivalent to `r + y ^ (-p⁻¹) ≤ ‖x - x₁‖`. -/
theorem hyperballDeflationExt_le_iff_dist_ge {r p y : ℝ} (hp : 0 < p) (hy : 0 < y)
    (x₁ x : E) :
    hyperballDeflationExt r p x₁ x ≤ (y : EReal) ↔ r + y ^ (-p⁻¹) ≤ ‖x - x₁‖ := by
  rw [hyperballDeflationExt_le_coe_iff]
  have hy_pow_pos : 0 < y ^ (-p⁻¹) := Real.rpow_pos_of_pos hy (-p⁻¹)
  have hrhs : y ^ (-p⁻¹) = (y⁻¹) ^ p⁻¹ := by rw [Real.rpow_neg hy.le, Real.inv_rpow hy.le]
  constructor
  · rintro ⟨hgt, hle⟩
    rw [hyperballDeflation_def] at hle
    have hd_pos : 0 < ‖x - x₁‖ - r := sub_pos.mpr hgt
    rw [max_eq_left hd_pos.le, Real.rpow_neg hd_pos.le] at hle
    have hinv : y⁻¹ ≤ (‖x - x₁‖ - r) ^ p :=
      (inv_le_comm₀ hy (Real.rpow_pos_of_pos hd_pos p)).mpr hle
    have hge : y ^ (-p⁻¹) ≤ ‖x - x₁‖ - r := by
      rw [hrhs]; exact (Real.rpow_inv_le_iff_of_pos (inv_nonneg.mpr hy.le) hd_pos.le hp).mpr hinv
    linarith
  · intro hge
    have hgt : r < ‖x - x₁‖ := lt_of_lt_of_le (lt_add_of_pos_right r hy_pow_pos) hge
    refine ⟨hgt, ?_⟩
    rw [hyperballDeflation_def]
    have hd_pos : 0 < ‖x - x₁‖ - r := sub_pos.mpr hgt
    rw [max_eq_left hd_pos.le, Real.rpow_neg hd_pos.le]
    have hsub_ge : (y⁻¹) ^ p⁻¹ ≤ ‖x - x₁‖ - r := by rw [← hrhs]; linarith
    have hpow_ge : y⁻¹ ≤ (‖x - x₁‖ - r) ^ p :=
      (Real.rpow_inv_le_iff_of_pos (inv_nonneg.mpr hy.le) hd_pos.le hp).mp hsub_ge
    exact (inv_le_comm₀ hy (Real.rpow_pos_of_pos hd_pos p)).mp hpow_ge

/-- Real-valued sum of hyper-ball deflation weights over `k` known solutions. -/
def sumHyperballDeflation {k : ℕ} (r p : ℝ) (xs : Fin k → E) (x : E) : ℝ :=
  ∑ j, hyperballDeflation r p (xs j) x

/-- Definitional expansion of `sumHyperballDeflation`. -/
lemma sumHyperballDeflation_def {k : ℕ} (r p : ℝ) (xs : Fin k → E) (x : E) :
    sumHyperballDeflation r p xs x = ∑ j, hyperballDeflation r p (xs j) x := by rfl

/-- Evaluation formula for `sumHyperballDeflation`. -/
@[grind =] lemma sumHyperballDeflation_apply {k : ℕ} (r p : ℝ) (xs : Fin k → E) (x : E) :
    sumHyperballDeflation r p xs x = ∑ j, hyperballDeflation r p (xs j) x := by rfl

/-- Extended-real sum of hyper-ball deflation weights over `k` known solutions. -/
def sumHyperballDeflationExt {k : ℕ} (r p : ℝ) (xs : Fin k → E) (x : E) : EReal :=
  ∑ j, hyperballDeflationExt r p (xs j) x

/-- Definitional expansion of `sumHyperballDeflationExt`. -/
lemma sumHyperballDeflationExt_def {k : ℕ} (r p : ℝ) (xs : Fin k → E) (x : E) :
    sumHyperballDeflationExt r p xs x = ∑ j, hyperballDeflationExt r p (xs j) x := by rfl

/-- Evaluation formula for `sumHyperballDeflationExt`. -/
@[simp, grind =] lemma sumHyperballDeflationExt_apply {k : ℕ} (r p : ℝ) (xs : Fin k → E) (x : E) :
    sumHyperballDeflationExt r p xs x = ∑ j, hyperballDeflationExt r p (xs j) x := by rfl

private lemma finset_sum_eq_top_of_mem_eq_top {ι : Type*} (s : Finset ι) {f : ι → EReal}
    (hf : ∀ i ∈ s, (0 : EReal) ≤ f i) {j : ι} (hj : j ∈ s) (hjt : f j = ⊤) :
    ∑ i ∈ s, f i = ⊤ := by
  classical
  rw [← Finset.add_sum_erase s f hj, hjt]
  have hnonneg : (0 : EReal) ≤ ∑ i ∈ s.erase j, f i :=
    Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_of_mem_erase hi)
  refine EReal.top_add_of_ne_bot fun hbot ↦ ?_
  rw [hbot] at hnonneg
  exact not_le_of_gt EReal.bot_lt_zero hnonneg

/-- Characterization of a finite upper bound on the summed extended-real hyper-ball deflation
weight: `sumHyperballDeflationExt r p xs x ≤ y` holds iff `x` lies strictly outside every closed
ball `‖x - xs j‖ ≤ r` and `sumHyperballDeflation r p xs x ≤ y`. -/
theorem sumHyperballDeflationExt_le_coe_iff {k : ℕ} (r p y : ℝ) (xs : Fin k → E) (x : E) :
    sumHyperballDeflationExt r p xs x ≤ (y : EReal) ↔
      (∀ j, r < ‖x - xs j‖) ∧ sumHyperballDeflation r p xs x ≤ y := by
  constructor
  · intro hle
    have hall : ∀ j, r < ‖x - xs j‖ := fun j ↦ by
      by_contra hnot
      have htop : sumHyperballDeflationExt r p xs x = ⊤ := by
        rw [sumHyperballDeflationExt_def]
        exact finset_sum_eq_top_of_mem_eq_top Finset.univ
          (fun i _ ↦ zero_le_hyperballDeflationExt r p (xs i) x)
          (Finset.mem_univ j) (hyperballDeflationExt_apply_of_le r p (not_lt.mp hnot))
      rw [htop] at hle
      exact EReal.coe_ne_top y (top_unique hle)
    refine ⟨hall, ?_⟩
    have hsum_eq : sumHyperballDeflationExt r p xs x =
        (sumHyperballDeflation r p xs x : EReal) := by
      rw [sumHyperballDeflationExt_def, sumHyperballDeflation_def, EReal.coe_finsetSum]
      exact Finset.sum_congr rfl fun j _ ↦ hyperballDeflationExt_apply_of_gt r p (hall j)
    rwa [hsum_eq, EReal.coe_le_coe_iff] at hle
  · rintro ⟨hall, hle⟩
    have hsum_eq : sumHyperballDeflationExt r p xs x =
        (sumHyperballDeflation r p xs x : EReal) := by
      rw [sumHyperballDeflationExt_def, sumHyperballDeflation_def, EReal.coe_finsetSum]
      exact Finset.sum_congr rfl fun j _ ↦ hyperballDeflationExt_apply_of_gt r p (hall j)
    rw [hsum_eq]
    exact EReal.coe_le_coe_iff.mpr hle

/-- In the common exterior `∀ j, r < ‖x - xs j‖`, converting `sumHyperballDeflationExt r p xs x`
to `ℝ` recovers `sumHyperballDeflation r p xs x`. -/
theorem toReal_sumHyperballDeflationExt_of_gt {k : ℕ} (r p : ℝ) {xs : Fin k → E} {x : E}
    (hx : ∀ j, r < ‖x - xs j‖) :
    (sumHyperballDeflationExt r p xs x).toReal = sumHyperballDeflation r p xs x := by
  have hsum_eq : sumHyperballDeflationExt r p xs x =
      (sumHyperballDeflation r p xs x : EReal) := by
    rw [sumHyperballDeflationExt_def, sumHyperballDeflation_def, EReal.coe_finsetSum]
    exact Finset.sum_congr rfl fun j _ ↦ hyperballDeflationExt_apply_of_gt r p (hx j)
  rw [hsum_eq, EReal.toReal_coe]

/-- Around any point `x` in the common exterior `∀ j, r < ‖x - xs j‖`,
`z ↦ (sumHyperballDeflationExt r p xs z).toReal` agrees locally with
`sumHyperballDeflation r p xs`. -/
theorem eventuallyEq_toReal_sumHyperballDeflationExt {k : ℕ} (r p : ℝ) {xs : Fin k → E}
    {x : E} (hx : ∀ j, r < ‖x - xs j‖) :
    (fun z ↦ (sumHyperballDeflationExt r p xs z).toReal) =ᶠ[𝓝 x]
      sumHyperballDeflation r p xs := by
  have hmem : ∀ᶠ z in 𝓝 x, ∀ j, r < ‖z - xs j‖ :=
    Filter.eventually_all.mpr fun j ↦
      (isOpen_lt continuous_const
        (continuous_norm.comp (continuous_id.sub continuous_const))).mem_nhds (hx j)
  filter_upwards [hmem] with z hz
  exact toReal_sumHyperballDeflationExt_of_gt r p hz

end HyperballDeflation

section HyperballDeflationCalculus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- On the open exterior `{x | r < ‖x - x₁‖}` (with `r ≥ 0`), `hyperballDeflation r p x₁` agrees
locally with `(‖x - x₁‖ - r) ^ (-p)` and is smooth (order `⊤`). -/
theorem contDiffOn_hyperballDeflation {r : ℝ} (hr : 0 ≤ r) (p : ℝ) (x₁ : E) :
    ContDiffOn ℝ ⊤ (hyperballDeflation r p x₁) {x | r < ‖x - x₁‖} := by
  have hsub : ContDiffOn ℝ ⊤ (fun x : E ↦ x - x₁) {x | r < ‖x - x₁‖} :=
    (contDiff_id.sub contDiff_const).contDiffOn
  have hnorm : ContDiffOn ℝ ⊤ (fun x : E ↦ ‖x - x₁‖) {x | r < ‖x - x₁‖} :=
    hsub.norm ℝ fun _ hx ↦ norm_pos_iff.mp (lt_of_le_of_lt hr hx)
  have hrpow : ContDiffOn ℝ ⊤ (fun x : E ↦ (‖x - x₁‖ - r) ^ (-p)) {x | r < ‖x - x₁‖} :=
    (hnorm.sub contDiffOn_const).rpow_const_of_ne fun _ hx ↦ (sub_pos.mpr hx).ne'
  exact hrpow.congr fun _ hx ↦ by rw [hyperballDeflation_def, max_eq_left (sub_pos.mpr hx).le]

/-- On the common exterior `{x | ∀ j, r < ‖x - xs j‖}` (with `r ≥ 0`), the summed hyper-ball
deflation function `sumHyperballDeflation r p xs` is smooth (order `⊤`). -/
theorem contDiffOn_sumHyperballDeflation {k : ℕ} {r : ℝ} (hr : 0 ≤ r) (p : ℝ) (xs : Fin k → E) :
    ContDiffOn ℝ ⊤ (sumHyperballDeflation r p xs) {x | ∀ j, r < ‖x - xs j‖} := by
  have hfun : sumHyperballDeflation r p xs =
      fun x ↦ ∑ j, hyperballDeflation r p (xs j) x := rfl
  rw [hfun]
  exact ContDiffOn.sum fun j _ ↦ (contDiffOn_hyperballDeflation hr p (xs j)).mono fun _ hx ↦ hx j

/-- Exact Fréchet derivative of `hyperballDeflation r p x₁` at any exterior point `x` with
`r < ‖x - x₁‖` (and `0 ≤ r`) in a real inner product space. -/
theorem hasFDerivAt_hyperballDeflation {r : ℝ} (hr : 0 ≤ r) (p : ℝ) {x₁ x : E}
    (hx : r < ‖x - x₁‖) :
    HasFDerivAt (hyperballDeflation r p x₁)
      ((-p * (‖x - x₁‖ - r) ^ (-p - 1) * ‖x - x₁‖⁻¹) • innerSL ℝ (x - x₁)) x := by
  have hne : x ≠ x₁ := sub_ne_zero.mp (norm_pos_iff.mp (lt_of_le_of_lt hr hx))
  have hrpow : HasFDerivAt (fun y : E ↦ (‖y - x₁‖ - r) ^ (-p))
      ((-p * (‖x - x₁‖ - r) ^ (-p - 1)) • ((‖x - x₁‖⁻¹) • innerSL ℝ (x - x₁))) x :=
    ((hasFDerivAt_norm_sub hne).sub_const r).rpow_const (Or.inl (sub_pos.mpr hx).ne')
  have hev : (fun y : E ↦ (‖y - x₁‖ - r) ^ (-p)) =ᶠ[𝓝 x] hyperballDeflation r p x₁ := by
    have hopen : IsOpen {y : E | r < ‖y - x₁‖} :=
      isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))
    filter_upwards [hopen.mem_nhds hx] with y hy
    rw [hyperballDeflation_def, max_eq_left (sub_pos.mpr hy).le]
  convert hrpow.congr_of_eventuallyEq hev.symm using 1
  rw [smul_smul]

/-- Exact gradient of `hyperballDeflation r p x₁` at any exterior point `x` with `r < ‖x - x₁‖`
(and `0 ≤ r`) in a real Hilbert space. -/
theorem hasGradientAt_hyperballDeflation [CompleteSpace E] {r : ℝ} (hr : 0 ≤ r) (p : ℝ)
    {x₁ x : E} (hx : r < ‖x - x₁‖) :
    HasGradientAt (hyperballDeflation r p x₁)
      ((-p * (‖x - x₁‖ - r) ^ (-p - 1) * ‖x - x₁‖⁻¹) • (x - x₁)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hdual : InnerProductSpace.toDual ℝ E
        ((-p * (‖x - x₁‖ - r) ^ (-p - 1) * ‖x - x₁‖⁻¹) • (x - x₁)) =
      (-p * (‖x - x₁‖ - r) ^ (-p - 1) * ‖x - x₁‖⁻¹) • innerSL ℝ (x - x₁) := by
    ext v
    rw [InnerProductSpace.toDual_apply_apply, FunLike.coe_smul, Pi.smul_apply,
      innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]
  rw [hdual]
  exact hasFDerivAt_hyperballDeflation hr p hx

end HyperballDeflationCalculus

/-! ### 5. Concrete `EuclideanSpace ℝ (Fin 2)` Non-Vacuity Witness -/

section NonVacuityWitness

/-- Concrete `EuclideanSpace ℝ (Fin 2)` witness for `hyperballDeflationExt` in both the interior
ball regime (`= ⊤`) and the exterior smooth regime (`r < ‖x - x₁‖`). -/
theorem witness_hyperballDeflationExt_fin2 :
    let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
    let xIn : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let xOut : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 4]
    hyperballDeflationExt 2 2 x₁ xIn = ⊤ ∧
      hyperballDeflationExt 2 2 x₁ xOut = ((1 / 9 : ℝ) : EReal) ∧
      ContDiffAt ℝ ⊤ (hyperballDeflation 2 2 x₁) xOut := by
  intro x₁ xIn xOut
  have hnormIn : ‖xIn - x₁‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin 2, ‖(xIn - x₁) i‖ ^ 2 = 1 := by simp [xIn, x₁, Fin.sum_univ_two]
    rw [hsum, Real.sqrt_one]
  have hnormOut : ‖xOut - x₁‖ = 5 := by
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin 2, ‖(xOut - x₁) i‖ ^ 2 = 25 := by
      simp [xOut, x₁, Fin.sum_univ_two]; norm_num
    rw [hsum, show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hIn_le : ‖xIn - x₁‖ ≤ 2 := by linarith
  have hOut_gt : 2 < ‖xOut - x₁‖ := by linarith
  have hvalOut : hyperballDeflation 2 2 x₁ xOut = 1 / 9 := by
    rw [hyperballDeflation_def, hnormOut]; norm_num
  have hopen : IsOpen {y : EuclideanSpace ℝ (Fin 2) | (2 : ℝ) < ‖y - x₁‖} :=
    isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))
  refine ⟨hyperballDeflationExt_apply_of_le 2 2 hIn_le, ?_, ?_⟩
  · rw [hyperballDeflationExt_apply_of_gt 2 2 hOut_gt, hvalOut]
  · exact (contDiffOn_hyperballDeflation (by norm_num) 2 x₁).contDiffAt (hopen.mem_nhds hOut_gt)

end NonVacuityWitness

end Papers.arxiv_2201_11926
