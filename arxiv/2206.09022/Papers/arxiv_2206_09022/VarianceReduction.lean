module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sinnu Susan Thomas, Jacopo Palandri, Mohsen
   Lakehal-ayat, Punarjay Chakravarty, Friedrich Wolf-Monheim, Matthew B. Blaschko, "Designing
   MacPherson Suspension Architectures using Bayesian Optimization", arXiv:2206.09022 (v1),
   https://arxiv.org/abs/2206.09022. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.BlockBorder
public import Papers.arxiv_2206_09022.AcquisitionAndInverse

/-!
# Tier-1 Residual Convergence Criterion and GP Predictive Variance Reduction

This module formalizes the first half of Section 2.3 (Equations (9)–(12) and Theorem 1,
) of Sinnu Susan Thomas, Jacopo Palandri, Mohsen Lakehal-ayat,
Punarjay Chakravarty, Friedrich Wolf-Monheim, and Matthew B. Blaschko, *Designing MacPherson
Suspension Architectures using Bayesian Optimization* (`arXiv:2206.09022v1`), stated directly on
the canonical Gaussian process posterior carriers `ProbabilityTheory.gpPosteriorCov`,
`ProbabilityTheory.gpPosteriorVar`, and `ProbabilityTheory.gpPosteriorStd` from
`PaperLib.Statistics.GaussianProcess.Posterior`:

1. **Tier-1 Residual Tolerance Criterion: Feasible vs. Infeasible Targets
   (Section 2.3, Equations (9)–(11))**:
   - Target feasibility `IsFeasibleTarget g Y x` ($\inf_{\mathbf{y} \in \mathcal{Y}}
     \|g(\mathbf{y}) - \mathbf{x}\|^2 = 0$, Equation (9)) and Tier-1 residual termination predicate
     `SatisfiesResidualCriterion g x ε yPlus` ($\|g(\mathbf{y}^+) - \mathbf{x}\|^2 < \varepsilon$,
     Equation (10)).
   - Eventual Tier-1 termination whenever the incumbent best design residual converges to zero
     (`eventually_satisfiesResidualCriterion_of_tendsto_zero`).
   - Non-termination of the Tier-1 residual criterion in the infeasible regime
     $\inf_{\mathbf{y} \in \mathcal{Y}} \|g(\mathbf{y}) - \mathbf{x}\|^2 > \varepsilon$
     (Equation (11), `not_satisfiesResidualCriterion_of_infeasible`).
2. **Theorem 1 — Gaussian Process Predictive Variance and Standard Deviation Reduction
   (, Section 2.3, Equation (12), lines 221–227)**:
   - Exact one-step Schur-complement variance update formula for both noiseless
     ($\sigma_{\mathrm{noise}} = 0$) and noisy ($\sigma_{\mathrm{noise}} \ne 0$) GP regression
     when augmenting an $(n-1)$-point dataset by an $n$-th point (`gpPosteriorVar_sumElim_unit`,
     `gpPosteriorVar_fin_succ`):
     $$\sigma_n^2(f(y)) = \sigma_{n-1}^2(f(y)) -
       \frac{\mathrm{Cov}_{n-1}(f(y_n), f(y))^2}
            {\sigma_{n-1}^2(f(y_n)) + \sigma_{\mathrm{noise}}^2}.$$
   - **Theorem 1** (`gpPosteriorVar_sumElim_le`, `gpPosteriorStd_sumElim_le`,
     `gpPosteriorVar_fin_succ_le`, `gpPosteriorStd_fin_succ_le`, and the unconditional noisy
     versions `gpPosteriorVar_fin_succ_le_of_ne_zero`, `gpPosteriorStd_fin_succ_le_of_ne_zero`):
     $$\sigma_n^2(f(y)) \le \sigma_{n-1}^2(f(y)) \quad \text{and} \quad
       \sigma_n(f(y)) \le \sigma_{n-1}(f(y)).$$
   - Sharp strict-decrease characterization (`gpPosteriorVar_sumElim_lt_iff`,
     `gpPosteriorStd_sumElim_lt_iff`, `gpPosteriorVar_sumElim_lt_self_noiseless`) clarifying the
     remark on line 227, together with the single-site variance upper bound
     `gpPosteriorVar_le_single_site` used in the proof of Proposition 1.

## Main declarations

* `Papers.arxiv_2206_09022.IsFeasibleTarget`,
  `Papers.arxiv_2206_09022.SatisfiesResidualCriterion`
* `Papers.arxiv_2206_09022.eventually_satisfiesResidualCriterion_of_tendsto_zero`,
  `Papers.arxiv_2206_09022.not_satisfiesResidualCriterion_of_infeasible`
* `Papers.arxiv_2206_09022.gpPosteriorVar_sumElim_unit`,
  `Papers.arxiv_2206_09022.gpPosteriorVar_sumElim_le`,
  `Papers.arxiv_2206_09022.gpPosteriorStd_sumElim_le`,
  `Papers.arxiv_2206_09022.gpPosteriorVar_fin_succ`,
  `Papers.arxiv_2206_09022.gpPosteriorVar_fin_succ_le`,
  `Papers.arxiv_2206_09022.gpPosteriorStd_fin_succ_le`,
  `Papers.arxiv_2206_09022.gpPosteriorVar_fin_succ_le_of_ne_zero`,
  `Papers.arxiv_2206_09022.gpPosteriorStd_fin_succ_le_of_ne_zero`
* `Papers.arxiv_2206_09022.gpPosteriorVar_sumElim_lt_iff`,
  `Papers.arxiv_2206_09022.gpPosteriorStd_sumElim_lt_iff`,
  `Papers.arxiv_2206_09022.gpPosteriorVar_sumElim_lt_self_noiseless`,
  `Papers.arxiv_2206_09022.gpPosteriorVar_le_single_site`

## Source correspondence

* Section 2.3, Equations (9)–(11) (`main.tex`, lines 202–215):
  `IsFeasibleTarget`, `SatisfiesResidualCriterion`, `isFeasibleTarget_of_mem_image`,
  `eventually_satisfiesResidualCriterion_of_tendsto_zero`,
  `not_satisfiesResidualCriterion_of_infeasible`.
* Section 2.3, Theorem 1, , Equation (12), and line 227
  (`main.tex`, lines 221–227):
  `gpPosteriorVar_eq_schurComplementScalar`, `gpPosteriorVar_nonneg_of_posDef`,
  `gpPosteriorVar_sumElim_unit`, `gpPosteriorVar_sumElim_le`, `gpPosteriorStd_sumElim_le`,
  `gpPosteriorVar_fin_succ`, `gpPosteriorVar_fin_succ_le`, `gpPosteriorStd_fin_succ_le`,
  `gpPosteriorVar_fin_succ_le_of_ne_zero`, `gpPosteriorStd_fin_succ_le_of_ne_zero`,
  `gpPosteriorVar_sumElim_lt_iff`, `gpPosteriorStd_sumElim_lt_iff`,
  `gpPosteriorVar_sumElim_lt_self_noiseless`, `gpPosteriorVar_le_single_site`.

## Formalization Notes

* In Section 2.3, line 227 (`main.tex`, immediately following Theorem 1), the remark states that
  for a strictly positive definite covariance function, the predictive variance is strictly
  decreasing over a bounded domain $\mathcal{Y}$. Theorem `gpPosteriorVar_sumElim_lt_iff` proves
  that $\sigma_n^2(f(y)) < \sigma_{n-1}^2(f(y))$ holds if and only if the conditional
  cross-covariance $\mathrm{Cov}_{n-1}(f(y_n), f(y)) \ne 0$ (which holds at the new sample site
  $y = y_n$ in the noiseless regime by `gpPosteriorVar_sumElim_lt_self_noiseless`), whereas at
  any previously sampled noiseless training site $y = y_i$ ($1 \le i \le n-1$),
  $\sigma_n^2(f(y_i)) = \sigma_{n-1}^2(f(y_i)) = 0$ by
  `ProbabilityTheory.gpPosteriorVar_eval_of_posDef`.
-/

public section

namespace Papers.arxiv_2206_09022

open Filter Matrix MeasureTheory ProbabilityTheory Set WithLp
open scoped BigOperators InnerProductSpace Matrix MatrixOrder NNReal Topology

/-! ### 1. Tier-1 Residual Convergence Criterion: Feasible vs. Infeasible Targets (Section 2.3) -/

section TierOneResidualCriterion

variable {Y_space X_space : Type*} [SeminormedAddCommGroup X_space]

/-- Target feasibility predicate (`main.tex`, Section 2.3, Equation (9), line 205):
the infimum of the squared residual $\|g(\mathbf{y}) - \mathbf{x}\|^2$ over the design domain
$\mathcal{Y}$ equals $0$. (In `main.tex`, Equations (9) and (11) write $\arg\min$ where the
scalar comparison to $0$ and $\varepsilon$ refers to the minimum residual value $\inf / \min$.) -/
def IsFeasibleTarget (g : Y_space → X_space) (Y : Set Y_space) (x : X_space) : Prop :=
  Y.Nonempty ∧ sInf (inverseResidualObjective g x '' Y) = 0

/-- Unfolding equation for `IsFeasibleTarget`. -/
theorem isFeasibleTarget_def (g : Y_space → X_space) (Y : Set Y_space) (x : X_space) :
    IsFeasibleTarget g Y x = (Y.Nonempty ∧ sInf (inverseResidualObjective g x '' Y) = 0) := by rfl

/-- Any target $\mathbf{x} \in g(\mathcal{Y})$ in the image of $\mathcal{Y}$ under $g$ is feasible
in the sense of Equation (9) (`IsFeasibleTarget g Y x`). -/
theorem isFeasibleTarget_of_mem_image (g : Y_space → X_space) {Y : Set Y_space}
    {x : X_space} (hx : x ∈ g '' Y) :
    IsFeasibleTarget g Y x := by
  rcases hx with ⟨y₀, hy₀, rfl⟩
  refine ⟨⟨y₀, hy₀⟩, le_antisymm ?_ ?_⟩
  · refine csInf_le ⟨0, ?_⟩ ⟨y₀, hy₀, by simp [inverseResidualObjective_def]⟩
    rintro _ ⟨y, _, rfl⟩
    exact inverseResidualObjective_nonneg g (g y₀) y
  · refine le_csInf ⟨0, ⟨y₀, hy₀, by simp [inverseResidualObjective_def]⟩⟩ ?_
    rintro _ ⟨y, _, rfl⟩
    exact inverseResidualObjective_nonneg g (g y₀) y

/-- Tier-1 residual convergence criterion (`main.tex`, Section 2.3, Equation (10), line 209):
the optimization terminates when the best observed design $\mathbf{y}^+$ satisfies
$\|g(\mathbf{y}^+) - \mathbf{x}\|^2 < \varepsilon$. -/
def SatisfiesResidualCriterion (g : Y_space → X_space) (x : X_space) (ε : ℝ)
    (yPlus : Y_space) : Prop :=
  inverseResidualObjective g x yPlus < ε

/-- Unfolding equation for `SatisfiesResidualCriterion`. -/
@[simp, grind =]
theorem satisfiesResidualCriterion_iff {g : Y_space → X_space} {x : X_space} {ε : ℝ}
    {yPlus : Y_space} :
    SatisfiesResidualCriterion g x ε yPlus ↔ ‖g yPlus - x‖ ^ 2 < ε := by
  rw [SatisfiesResidualCriterion, inverseResidualObjective_def]

/-- **Tier-1 Termination for Feasible Targets** (`main.tex`, Section 2.3, Equations (9)–(10),
lines 203–210): if the incumbent residual sequence $\|g(\mathbf{y}_n^+) - \mathbf{x}\|^2$ converges
to $0$, then for every prespecified tolerance $\varepsilon > 0$ there exists an iteration $N$ such
that for all $n \ge N$, $\|g(\mathbf{y}_n^+) - \mathbf{x}\|^2 < \varepsilon$. -/
theorem eventually_satisfiesResidualCriterion_of_tendsto_zero
    {g : Y_space → X_space} {x : X_space} {yPlus : ℕ → Y_space}
    (htend : Tendsto (fun n ↦ inverseResidualObjective g x (yPlus n)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, SatisfiesResidualCriterion g x ε (yPlus n) := by
  have hev : ∀ᶠ n in atTop, inverseResidualObjective g x (yPlus n) < ε :=
    htend.eventually (gt_mem_nhds hε)
  exact eventually_atTop.mp hev

/-- **Tier-1 Non-Termination for Infeasible Targets** (`main.tex`, Section 2.3, Equation (11),
lines 211–215): if the minimum achievable residual on $\mathcal{Y}$ exceeds $\varepsilon$
(i.e. $\varepsilon < \inf_{\mathbf{y} \in \mathcal{Y}} \|g(\mathbf{y}) - \mathbf{x}\|^2$), then no
design $\mathbf{y}^+ \in \mathcal{Y}$ at any iteration satisfies the Tier-1 termination criterion
$\|g(\mathbf{y}^+) - \mathbf{x}\|^2 < \varepsilon$. -/
theorem not_satisfiesResidualCriterion_of_infeasible
    {g : Y_space → X_space} {Y : Set Y_space} {x : X_space} {ε : ℝ}
    (hinf : ε < sInf (inverseResidualObjective g x '' Y))
    {yPlus : Y_space} (hy : yPlus ∈ Y) :
    ¬ SatisfiesResidualCriterion g x ε yPlus := by
  intro hsat
  have hbdd : BddBelow (inverseResidualObjective g x '' Y) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨y, _, rfl⟩
    exact inverseResidualObjective_nonneg g x y
  have hle : sInf (inverseResidualObjective g x '' Y) ≤ inverseResidualObjective g x yPlus :=
    csInf_le hbdd ⟨yPlus, hy, rfl⟩
  exact not_lt_of_ge hle (hsat.trans hinf)

end TierOneResidualCriterion

/-! ### 2. Theorem 1: GP Predictive Variance Reduction -/

section TheoremOneVarianceReduction

variable {T : Type*}

/-- Cross-covariance vector on an augmented dataset `Sum.elim yObs (fun _ : Unit ↦ yNew)` splits
as `Sum.elim (gpCrossCov k yObs y) (fun _ : Unit ↦ k yNew y)`. -/
@[simp]
theorem gpCrossCov_sumElim_unit {m : Type*} (k : T → T → ℝ) (yObs : m → T) (yNew y : T) :
    gpCrossCov k (Sum.elim yObs (fun _ : Unit ↦ yNew)) y =
      Sum.elim (gpCrossCov k yObs y) (fun _ : Unit ↦ k yNew y) := by
  ext (i | _) <;> simp

/-- For a symmetric kernel $k$, the noisy Gram matrix
`nuggetMatrix (gpGramMatrix k (Sum.elim yObs (fun _ : Unit ↦ yNew))) (σNoise ^ 2)` equals the
block-bordered matrix with upper-left block `nuggetMatrix (gpGramMatrix k yObs) (σNoise ^ 2)`,
border vector `gpCrossCov k yObs yNew`, and lower-right entry `k yNew yNew + σNoise ^ 2`. -/
theorem nuggetMatrix_gpGramMatrix_sumElim_unit {m : Type*} [DecidableEq m] {k : T → T → ℝ}
    (hk_symm : ∀ a b, k a b = k b a) (yObs : m → T) (yNew : T) (σNoise : ℝ) :
    nuggetMatrix (gpGramMatrix k (Sum.elim yObs (fun _ : Unit ↦ yNew))) (σNoise ^ 2) =
      Matrix.blockBorder (nuggetMatrix (gpGramMatrix k yObs) (σNoise ^ 2))
        (gpCrossCov k yObs yNew) (k yNew yNew + σNoise ^ 2) := by
  ext (i | _) (j | _)
  · by_cases hij : i = j <;> simp [nuggetMatrix_def, hij]
  · simp [nuggetMatrix_def]
  · simp [nuggetMatrix_def, hk_symm yNew (yObs j)]
  · simp [nuggetMatrix_def]

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- Exact identification of `ProbabilityTheory.gpPosteriorVar` with the canonical scalar Schur
complement `Matrix.schurComplementScalar` from `PaperLib.LinearAlgebra.Matrix.BlockBorder`. -/
theorem gpPosteriorVar_eq_schurComplementScalar (k : T → T → ℝ) (yObs : m → T)
    (σNoise : ℝ) (y : T) :
    gpPosteriorVar k yObs σNoise y =
      Matrix.schurComplementScalar (nuggetMatrix (gpGramMatrix k yObs) (σNoise ^ 2))
        (gpCrossCov k yObs y) (k y y) := by
  rw [gpPosteriorVar_apply, gpPosteriorCov_apply, Matrix.schurComplementScalar_def]

omit [Fintype m] in
private lemma posSemidef_blockBorder_nugget_zero (σNoise : ℝ) :
    (Matrix.blockBorder (σNoise ^ 2 • (1 : Matrix m m ℝ)) (0 : m → ℝ) (0 : ℝ)).PosSemidef := by
  have heq : Matrix.blockBorder (σNoise ^ 2 • (1 : Matrix m m ℝ)) (0 : m → ℝ) (0 : ℝ) =
      Matrix.diagonal (Sum.elim (fun _ : m ↦ σNoise ^ 2) (fun _ : Unit ↦ (0 : ℝ))) := by
    ext (i | _) (j | _)
    · by_cases hij : i = j <;> simp [hij]
    · simp
    · simp
    · simp
  rw [heq, Matrix.posSemidef_diagonal_iff]
  rintro (i | _)
  · exact sq_nonneg σNoise
  · exact le_rfl

/-- When $k$ is a covariance kernel (`IsCovarianceKernel k`) and the regularized training Gram
matrix `nuggetMatrix (gpGramMatrix k yObs) (σNoise ^ 2)` is positive definite (covering both the
noiseless case $\sigma_{\mathrm{noise}} = 0$ with positive definite $\mathbf{K}$ and the noisy case
$\sigma_{\mathrm{noise}} \ne 0$ for any covariance kernel), the posterior predictive variance
`gpPosteriorVar k yObs σNoise y` is nonnegative at every test point $y \in T$. -/
theorem gpPosteriorVar_nonneg_of_posDef {k : T → T → ℝ} (hk : IsCovarianceKernel k)
    {yObs : m → T} {σNoise : ℝ}
    (hK : (nuggetMatrix (gpGramMatrix k yObs) (σNoise ^ 2)).PosDef) (y : T) :
    0 ≤ gpPosteriorVar k yObs σNoise y := by
  rw [gpPosteriorVar_eq_schurComplementScalar, ← Matrix.posSemidef_blockBorder_iff_of_posDef hK]
  have hdecomp : Matrix.blockBorder (nuggetMatrix (gpGramMatrix k yObs) (σNoise ^ 2))
      (gpCrossCov k yObs y) (k y y) =
      gpGramMatrix k (Sum.elim yObs (fun _ : Unit ↦ y)) +
        Matrix.blockBorder (σNoise ^ 2 • (1 : Matrix m m ℝ)) (0 : m → ℝ) (0 : ℝ) := by
    ext (i | _) (j | _)
    · by_cases hij : i = j <;> simp [nuggetMatrix_def, hij]
    · simp
    · simp [hk.symm y (yObs j)]
    · simp
  rw [hdecomp]
  exact (posSemidef_gpGramMatrix hk (Sum.elim yObs (fun _ : Unit ↦ y))).add
    (posSemidef_blockBorder_nugget_zero σNoise)

/-- When the augmented noisy Gram matrix on `Sum.elim yObs (fun _ : Unit ↦ yNew)` is positive
definite for a symmetric kernel $k$, both `nuggetMatrix (gpGramMatrix k yObs) (σNoise ^ 2)` and
the Schur complement `gpPosteriorVar k yObs σNoise yNew + σNoise ^ 2` are strictly positive. -/
theorem posDef_and_gpPosteriorVar_add_sq_pos_of_posDef_sumElim {k : T → T → ℝ}
    (hk_symm : ∀ a b, k a b = k b a) {yObs : m → T} {yNew : T} {σNoise : ℝ}
    (hAug : (nuggetMatrix (gpGramMatrix k (Sum.elim yObs (fun _ : Unit ↦ yNew)))
      (σNoise ^ 2)).PosDef) :
    (nuggetMatrix (gpGramMatrix k yObs) (σNoise ^ 2)).PosDef ∧
      0 < gpPosteriorVar k yObs σNoise yNew + σNoise ^ 2 := by
  rw [nuggetMatrix_gpGramMatrix_sumElim_unit hk_symm yObs yNew σNoise,
    Matrix.posDef_blockBorder_iff, Matrix.schurComplementScalar_add_right,
    ← gpPosteriorVar_eq_schurComplementScalar] at hAug
  exact hAug

/-- **Exact One-Step Schur-Complement Predictive Variance Update Formula** (Rasmussen & Williams
2006, Section 2.9, cited in `main.tex`, Theorem 1, , lines 221–226):
when the training dataset `yObs : m → T` is augmented by a new point `yNew : T` with invertible
symmetric regularized Gram matrix `nuggetMatrix (gpGramMatrix k yObs) (σNoise ^ 2)` and nonzero
Schur complement `gpPosteriorVar k yObs σNoise yNew + σNoise ^ 2 ≠ 0`, the updated predictive
variance at any test point $y \in T$ satisfies
$$\sigma_n^2(f(y)) = \sigma_{n-1}^2(f(y)) -
  \frac{\mathrm{Cov}_{n-1}(f(y_{\mathrm{new}}), f(y))^2}
       {\sigma_{n-1}^2(f(y_{\mathrm{new}})) + \sigma_{\mathrm{noise}}^2}.$$ -/
theorem gpPosteriorVar_sumElim_unit {k : T → T → ℝ} (hk_symm : ∀ a b, k a b = k b a)
    {yObs : m → T} {σNoise : ℝ}
    (hdet : IsUnit (nuggetMatrix (gpGramMatrix k yObs) (σNoise ^ 2)).det)
    {yNew : T} (hvar : gpPosteriorVar k yObs σNoise yNew + σNoise ^ 2 ≠ 0) (y : T) :
    gpPosteriorVar k (Sum.elim yObs (fun _ : Unit ↦ yNew)) σNoise y =
      gpPosteriorVar k yObs σNoise y -
        (gpPosteriorCov k yObs σNoise yNew y) ^ 2 /
          (gpPosteriorVar k yObs σNoise yNew + σNoise ^ 2) := by
  set A := nuggetMatrix (gpGramMatrix k yObs) (σNoise ^ 2)
  set u := gpCrossCov k yObs yNew
  set w := gpCrossCov k yObs y
  set s := k yNew yNew + σNoise ^ 2
  set c := k yNew y
  set v := Matrix.schurComplementScalar A u s
  have hv_eq : v = gpPosteriorVar k yObs σNoise yNew + σNoise ^ 2 := by
    rw [show v = Matrix.schurComplementScalar A u (k yNew yNew + σNoise ^ 2) from rfl,
      Matrix.schurComplementScalar_add_right, ← gpPosteriorVar_eq_schurComplementScalar]
  have hA_symm : A.IsSymm :=
    (isSymm_gpGramMatrix hk_symm yObs).add (Matrix.isSymm_one.smul (σNoise ^ 2))
  have hv_ne : v ≠ 0 := hv_eq ▸ hvar
  have hinv : (nuggetMatrix (gpGramMatrix k (Sum.elim yObs (fun _ : Unit ↦ yNew)))
      (σNoise ^ 2))⁻¹ =
      Matrix.blockBorder (A⁻¹ + v⁻¹ • vecMulVec (A⁻¹ *ᵥ u) (A⁻¹ *ᵥ u))
        (-(v⁻¹ • (A⁻¹ *ᵥ u))) v⁻¹ := by
    rw [nuggetMatrix_gpGramMatrix_sumElim_unit hk_symm yObs yNew σNoise]
    exact Matrix.inv_blockBorder_of_isSymm hA_symm hdet u hv_ne
  have hquad :
      gpCrossCov k (Sum.elim yObs (fun _ : Unit ↦ yNew)) y ⬝ᵥ
        ((nuggetMatrix (gpGramMatrix k (Sum.elim yObs (fun _ : Unit ↦ yNew)))
          (σNoise ^ 2))⁻¹ *ᵥ gpCrossCov k (Sum.elim yObs (fun _ : Unit ↦ yNew)) y) =
      w ⬝ᵥ (A⁻¹ *ᵥ w) + (c - u ⬝ᵥ (A⁻¹ *ᵥ w)) ^ 2 / v := by
    rw [gpCrossCov_sumElim_unit, hinv, Matrix.dotProduct_blockBorder_mulVec]
    have hsymm_dot₁ : w ⬝ᵥ (A⁻¹ *ᵥ u) = u ⬝ᵥ (A⁻¹ *ᵥ w) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA_symm.inv.eq, dotProduct_comm]
    have hsymm_dot₂ : (A⁻¹ *ᵥ u) ⬝ᵥ w = u ⬝ᵥ (A⁻¹ *ᵥ w) := by
      rw [dotProduct_comm, hsymm_dot₁]
    have h1 : w ⬝ᵥ ((A⁻¹ + v⁻¹ • vecMulVec (A⁻¹ *ᵥ u) (A⁻¹ *ᵥ u)) *ᵥ w) =
        w ⬝ᵥ (A⁻¹ *ᵥ w) + v⁻¹ * (u ⬝ᵥ (A⁻¹ *ᵥ w)) ^ 2 := by
      rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul,
        smul_eq_mul, vecMulVec_mulVec, dotProduct_smul, MulOpposite.smul_eq_mul_unop,
        MulOpposite.unop_op, hsymm_dot₁, hsymm_dot₂, sq]
    have h2 : -(v⁻¹ • (A⁻¹ *ᵥ u)) ⬝ᵥ w = -(v⁻¹ * (u ⬝ᵥ (A⁻¹ *ᵥ w))) := by
      rw [neg_dotProduct, smul_dotProduct, smul_eq_mul, hsymm_dot₂]
    rw [h1, h2, div_eq_mul_inv]
    ring
  rw [gpPosteriorVar_apply, gpPosteriorCov_apply, gpPosteriorVar_apply, gpPosteriorCov_apply,
    gpPosteriorCov_apply, hquad, ← hv_eq]
  change k y y - (w ⬝ᵥ (A⁻¹ *ᵥ w) + (c - u ⬝ᵥ (A⁻¹ *ᵥ w)) ^ 2 / v) =
    k y y - w ⬝ᵥ (A⁻¹ *ᵥ w) - (c - u ⬝ᵥ (A⁻¹ *ᵥ w)) ^ 2 / v
  ring

/-- **Theorem 1 (Predictive Variance Reduction under Dataset Augmentation)**
(`main.tex`, Section 2.3, , Equation (12), lines 221–226):
when augmenting a dataset `yObs : m → T` by a new point `yNew : T` such that the augmented
regularized Gram matrix is positive definite, the posterior predictive variance never increases:
$$\sigma_n^2(f(y)) \le \sigma_{n-1}^2(f(y)).$$ -/
theorem gpPosteriorVar_sumElim_le {k : T → T → ℝ} (hk_symm : ∀ a b, k a b = k b a)
    {yObs : m → T} {yNew : T} {σNoise : ℝ}
    (hAug : (nuggetMatrix (gpGramMatrix k (Sum.elim yObs (fun _ : Unit ↦ yNew)))
      (σNoise ^ 2)).PosDef) (y : T) :
    gpPosteriorVar k (Sum.elim yObs (fun _ : Unit ↦ yNew)) σNoise y ≤
      gpPosteriorVar k yObs σNoise y := by
  obtain ⟨hK, hvar_pos⟩ := posDef_and_gpPosteriorVar_add_sq_pos_of_posDef_sumElim hk_symm hAug
  have hdet : IsUnit (nuggetMatrix (gpGramMatrix k yObs) (σNoise ^ 2)).det :=
    (isUnit_iff_isUnit_det _).mp hK.isUnit
  rw [gpPosteriorVar_sumElim_unit hk_symm hdet hvar_pos.ne' y]
  have hdiv_nonneg :
      0 ≤ (gpPosteriorCov k yObs σNoise yNew y) ^ 2 /
        (gpPosteriorVar k yObs σNoise yNew + σNoise ^ 2) :=
    div_nonneg (sq_nonneg _) hvar_pos.le
  linarith

/-- **Theorem 1 (Predictive Standard Deviation Reduction under Dataset Augmentation)**
(`main.tex`, Section 2.3, , Equation (12), lines 221–226):
$$\sigma_n(f(y)) \le \sigma_{n-1}(f(y)).$$ -/
theorem gpPosteriorStd_sumElim_le {k : T → T → ℝ} (hk_symm : ∀ a b, k a b = k b a)
    {yObs : m → T} {yNew : T} {σNoise : ℝ}
    (hAug : (nuggetMatrix (gpGramMatrix k (Sum.elim yObs (fun _ : Unit ↦ yNew)))
      (σNoise ^ 2)).PosDef) (y : T) :
    gpPosteriorStd k (Sum.elim yObs (fun _ : Unit ↦ yNew)) σNoise y ≤
      gpPosteriorStd k yObs σNoise y := by
  rw [gpPosteriorStd_apply, gpPosteriorStd_apply]
  exact Real.sqrt_le_sqrt (gpPosteriorVar_sumElim_le hk_symm hAug y)

/-- **Sharp Strict Predictive Variance Reduction Criterion** (`main.tex`, Section 2.3, line 227):
when the augmented regularized Gram matrix is positive definite, the predictive variance at
$y \in T$ strictly decreases ($\sigma_n^2(f(y)) < \sigma_{n-1}^2(f(y))$) if and only if the
conditional cross-covariance $\mathrm{Cov}_{n-1}(f(y_{\mathrm{new}}), f(y)) \ne 0$. -/
theorem gpPosteriorVar_sumElim_lt_iff {k : T → T → ℝ} (hk_symm : ∀ a b, k a b = k b a)
    {yObs : m → T} {yNew : T} {σNoise : ℝ}
    (hAug : (nuggetMatrix (gpGramMatrix k (Sum.elim yObs (fun _ : Unit ↦ yNew)))
      (σNoise ^ 2)).PosDef) (y : T) :
    gpPosteriorVar k (Sum.elim yObs (fun _ : Unit ↦ yNew)) σNoise y <
      gpPosteriorVar k yObs σNoise y ↔ gpPosteriorCov k yObs σNoise yNew y ≠ 0 := by
  obtain ⟨hK, hvar_pos⟩ := posDef_and_gpPosteriorVar_add_sq_pos_of_posDef_sumElim hk_symm hAug
  have hdet : IsUnit (nuggetMatrix (gpGramMatrix k yObs) (σNoise ^ 2)).det :=
    (isUnit_iff_isUnit_det _).mp hK.isUnit
  rw [gpPosteriorVar_sumElim_unit hk_symm hdet hvar_pos.ne' y, sub_lt_self_iff,
    div_pos_iff_of_pos_right hvar_pos, sq_pos_iff]

/-- **Sharp Strict Predictive Standard Deviation Reduction Criterion** (`main.tex`, Section 2.3,
line 227): for a covariance kernel $k$, $\sigma_n(f(y)) < \sigma_{n-1}(f(y))$ if and only if
$\mathrm{Cov}_{n-1}(f(y_{\mathrm{new}}), f(y)) \ne 0$. -/
theorem gpPosteriorStd_sumElim_lt_iff {k : T → T → ℝ} (hk : IsCovarianceKernel k)
    {yObs : m → T} {yNew : T} {σNoise : ℝ}
    (hAug : (nuggetMatrix (gpGramMatrix k (Sum.elim yObs (fun _ : Unit ↦ yNew)))
      (σNoise ^ 2)).PosDef) (y : T) :
    gpPosteriorStd k (Sum.elim yObs (fun _ : Unit ↦ yNew)) σNoise y <
      gpPosteriorStd k yObs σNoise y ↔ gpPosteriorCov k yObs σNoise yNew y ≠ 0 := by
  have hnn : 0 ≤ gpPosteriorVar k (Sum.elim yObs (fun _ : Unit ↦ yNew)) σNoise y :=
    gpPosteriorVar_nonneg_of_posDef hk hAug y
  rw [gpPosteriorStd_apply, gpPosteriorStd_apply, Real.sqrt_lt_sqrt_iff hnn,
    gpPosteriorVar_sumElim_lt_iff hk.symm hAug y]

/-- In the noiseless regime ($\sigma_{\mathrm{noise}} = 0$), at the newly sampled point
$y = y_{\mathrm{new}}$, the predictive variance drops from $\sigma_{n-1}^2(f(y_{\mathrm{new}})) > 0$
to $\sigma_n^2(f(y_{\mathrm{new}})) = 0$, hence strictly decreases. -/
theorem gpPosteriorVar_sumElim_lt_self_noiseless {k : T → T → ℝ} (hk_symm : ∀ a b, k a b = k b a)
    {yObs : m → T} {yNew : T}
    (hAug : (gpGramMatrix k (Sum.elim yObs (fun _ : Unit ↦ yNew))).PosDef) :
    gpPosteriorVar k (Sum.elim yObs (fun _ : Unit ↦ yNew)) 0 yNew = 0 ∧
      gpPosteriorVar k (Sum.elim yObs (fun _ : Unit ↦ yNew)) 0 yNew <
        gpPosteriorVar k yObs 0 yNew := by
  have hAug' : (nuggetMatrix (gpGramMatrix k (Sum.elim yObs (fun _ : Unit ↦ yNew)))
      ((0 : ℝ) ^ 2)).PosDef := by
    simpa [nuggetMatrix_zero] using hAug
  obtain ⟨hK, hvar_pos⟩ := posDef_and_gpPosteriorVar_add_sq_pos_of_posDef_sumElim hk_symm hAug'
  have hdet : IsUnit (nuggetMatrix (gpGramMatrix k yObs) ((0 : ℝ) ^ 2)).det :=
    (isUnit_iff_isUnit_det _).mp hK.isUnit
  have hvar_pos' : 0 < gpPosteriorVar k yObs 0 yNew := by simpa using hvar_pos
  have hzero : gpPosteriorVar k (Sum.elim yObs (fun _ : Unit ↦ yNew)) 0 yNew = 0 := by
    rw [gpPosteriorVar_sumElim_unit hk_symm hdet hvar_pos.ne' yNew]
    simp only [sq, zero_mul, add_zero, ← gpPosteriorVar_apply]
    rw [mul_div_cancel_right₀ _ hvar_pos'.ne', sub_self]
  exact ⟨hzero, hzero.symm ▸ hvar_pos'⟩

end TheoremOneVarianceReduction

/-! ### 3. `Fin (n + 1)` Indexing, Noisy GP Monotonicity, and Single-Site Variance Bound -/

section TheoremOneFinIndexing

variable {T : Type*}

/-- Reindexing invariance of `ProbabilityTheory.gpPosteriorCov` along any equivalence `e : α ≃ β`
of finite training index types. -/
theorem gpPosteriorCov_comp_equiv {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (k : T → T → ℝ) (yObs : β → T) (σNoise : ℝ)
    (y y' : T) :
    gpPosteriorCov k (yObs ∘ e) σNoise y y' = gpPosteriorCov k yObs σNoise y y' := by
  rw [gpPosteriorCov_apply, gpPosteriorCov_apply]
  congr 1
  have hmat : nuggetMatrix (gpGramMatrix k (yObs ∘ e)) (σNoise ^ 2) =
      (nuggetMatrix (gpGramMatrix k yObs) (σNoise ^ 2)).submatrix e e := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [nuggetMatrix_def]
    · have hne : e i ≠ e j := fun h ↦ hij (e.injective h)
      simp [nuggetMatrix_def, hij, hne]
  have hvec (z : T) : gpCrossCov k (yObs ∘ e) z = (gpCrossCov k yObs z) ∘ e := by
    ext i
    simp
  rw [hmat, Matrix.inv_submatrix_equiv, hvec y, hvec y', Matrix.submatrix_mulVec_equiv,
    Function.comp_assoc, e.self_comp_symm, Function.comp_id]
  exact e.sum_comp (fun j ↦ gpCrossCov k yObs y j *
    ((nuggetMatrix (gpGramMatrix k yObs) (σNoise ^ 2))⁻¹ *ᵥ gpCrossCov k yObs y') j)

/-- Reindexing invariance of `ProbabilityTheory.gpPosteriorVar` along any equivalence `e : α ≃ β`.
-/
theorem gpPosteriorVar_comp_equiv {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (k : T → T → ℝ) (yObs : β → T) (σNoise : ℝ)
    (y : T) :
    gpPosteriorVar k (yObs ∘ e) σNoise y = gpPosteriorVar k yObs σNoise y := by
  rw [gpPosteriorVar_apply, gpPosteriorVar_apply]
  exact gpPosteriorCov_comp_equiv e k yObs σNoise y y

/-- Bridge identifying a `Fin (n + 1)` training dataset `yObs : Fin (n + 1) → T` with the
augmented dataset `Sum.elim (yObs ∘ Fin.castSucc) (fun _ : Unit ↦ yObs (Fin.last n))` along
`TauCeti.finSumUnitEquiv n`. -/
theorem gpPosteriorVar_fin_succ_eq_sumElim {n : ℕ} (k : T → T → ℝ)
    (yObs : Fin (n + 1) → T) (σNoise : ℝ) (y : T) :
    gpPosteriorVar k yObs σNoise y =
      gpPosteriorVar k
        (Sum.elim (yObs ∘ Fin.castSucc) (fun _ : Unit ↦ yObs (Fin.last n))) σNoise y := by
  have hcomp : yObs ∘ TauCeti.finSumUnitEquiv n =
      Sum.elim (yObs ∘ Fin.castSucc) (fun _ : Unit ↦ yObs (Fin.last n)) := by
    ext (i | _) <;> rfl
  rw [← hcomp, gpPosteriorVar_comp_equiv (TauCeti.finSumUnitEquiv n) k yObs σNoise y]

private lemma nuggetMatrix_gpGramMatrix_submatrix_equiv {α β : Type*} [DecidableEq α]
    [DecidableEq β] (e : α ≃ β) (k : T → T → ℝ) (yObs : β → T) (σNoise : ℝ) :
    nuggetMatrix (gpGramMatrix k (yObs ∘ e)) (σNoise ^ 2) =
      (nuggetMatrix (gpGramMatrix k yObs) (σNoise ^ 2)).submatrix e e := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [nuggetMatrix_def]
  · have hne : e i ≠ e j := fun h ↦ hij (e.injective h)
    simp [nuggetMatrix_def, hij, hne]

/-- **Exact `Fin (n + 1)` One-Step Predictive Variance Update Formula** (`main.tex`, Section 2.3,
Theorem 1, , lines 221–226): comparing the predictive variance using
all $n + 1$ training points `yObs : Fin (n + 1) → T` against the predictive variance using only
the first $n$ training points `yObs ∘ Fin.castSucc : Fin n → T`. -/
theorem gpPosteriorVar_fin_succ {n : ℕ} {k : T → T → ℝ} (hk_symm : ∀ a b, k a b = k b a)
    {yObs : Fin (n + 1) → T} {σNoise : ℝ}
    (hK : (nuggetMatrix (gpGramMatrix k yObs) (σNoise ^ 2)).PosDef) (y : T) :
    gpPosteriorVar k yObs σNoise y =
      gpPosteriorVar k (yObs ∘ Fin.castSucc) σNoise y -
        (gpPosteriorCov k (yObs ∘ Fin.castSucc) σNoise (yObs (Fin.last n)) y) ^ 2 /
          (gpPosteriorVar k (yObs ∘ Fin.castSucc) σNoise (yObs (Fin.last n)) + σNoise ^ 2) := by
  have hcomp : yObs ∘ TauCeti.finSumUnitEquiv n =
      Sum.elim (yObs ∘ Fin.castSucc) (fun _ : Unit ↦ yObs (Fin.last n)) := by
    ext (i | _) <;> rfl
  have hAug : (nuggetMatrix (gpGramMatrix k
      (Sum.elim (yObs ∘ Fin.castSucc) (fun _ : Unit ↦ yObs (Fin.last n))))
      (σNoise ^ 2)).PosDef := by
    rw [← hcomp, nuggetMatrix_gpGramMatrix_submatrix_equiv]
    exact hK.submatrix (TauCeti.finSumUnitEquiv n).injective
  obtain ⟨hKn, hvar_pos⟩ := posDef_and_gpPosteriorVar_add_sq_pos_of_posDef_sumElim hk_symm hAug
  have hdet : IsUnit (nuggetMatrix (gpGramMatrix k (yObs ∘ Fin.castSucc)) (σNoise ^ 2)).det :=
    (isUnit_iff_isUnit_det _).mp hKn.isUnit
  rw [gpPosteriorVar_fin_succ_eq_sumElim,
    gpPosteriorVar_sumElim_unit hk_symm hdet hvar_pos.ne' y]

/-- **Theorem 1 on `Fin (n + 1)` (, `main.tex`, Equation (12),
lines 221–226)**: the predictive variance using $n + 1$ training points never exceeds the
predictive variance using the first $n$ training points:
$$\sigma_{n+1}^2(f(y)) \le \sigma_n^2(f(y)).$$ -/
theorem gpPosteriorVar_fin_succ_le {n : ℕ} {k : T → T → ℝ} (hk_symm : ∀ a b, k a b = k b a)
    {yObs : Fin (n + 1) → T} {σNoise : ℝ}
    (hK : (nuggetMatrix (gpGramMatrix k yObs) (σNoise ^ 2)).PosDef) (y : T) :
    gpPosteriorVar k yObs σNoise y ≤ gpPosteriorVar k (yObs ∘ Fin.castSucc) σNoise y := by
  have hcomp : yObs ∘ TauCeti.finSumUnitEquiv n =
      Sum.elim (yObs ∘ Fin.castSucc) (fun _ : Unit ↦ yObs (Fin.last n)) := by
    ext (i | _) <;> rfl
  have hAug : (nuggetMatrix (gpGramMatrix k
      (Sum.elim (yObs ∘ Fin.castSucc) (fun _ : Unit ↦ yObs (Fin.last n))))
      (σNoise ^ 2)).PosDef := by
    rw [← hcomp, nuggetMatrix_gpGramMatrix_submatrix_equiv]
    exact hK.submatrix (TauCeti.finSumUnitEquiv n).injective
  rw [gpPosteriorVar_fin_succ_eq_sumElim]
  exact gpPosteriorVar_sumElim_le hk_symm hAug y

/-- **Theorem 1 on `Fin (n + 1)` for Predictive Standard Deviation (,
`main.tex`, Equation (12), lines 221–226)**:
$$\sigma_{n+1}(f(y)) \le \sigma_n(f(y)).$$ -/
theorem gpPosteriorStd_fin_succ_le {n : ℕ} {k : T → T → ℝ} (hk_symm : ∀ a b, k a b = k b a)
    {yObs : Fin (n + 1) → T} {σNoise : ℝ}
    (hK : (nuggetMatrix (gpGramMatrix k yObs) (σNoise ^ 2)).PosDef) (y : T) :
    gpPosteriorStd k yObs σNoise y ≤ gpPosteriorStd k (yObs ∘ Fin.castSucc) σNoise y := by
  rw [gpPosteriorStd_apply, gpPosteriorStd_apply]
  exact Real.sqrt_le_sqrt (gpPosteriorVar_fin_succ_le hk_symm hK y)

/-- **Theorem 1 (Noisy GP Regression, $\sigma_{\mathrm{noise}} \ne 0$)**: for any covariance kernel
$k$ (`IsCovarianceKernel k`), any nonzero observation noise scale $\sigma_{\mathrm{noise}} \ne 0$,
and any training points `yObs : Fin (n + 1) → T` (without requiring distinct sites),
$\sigma_{n+1}^2(f(y)) \le \sigma_n^2(f(y))$. -/
theorem gpPosteriorVar_fin_succ_le_of_ne_zero {n : ℕ} {k : T → T → ℝ}
    (hk : IsCovarianceKernel k) (yObs : Fin (n + 1) → T) {σNoise : ℝ} (hσ : σNoise ≠ 0) (y : T) :
    gpPosteriorVar k yObs σNoise y ≤ gpPosteriorVar k (yObs ∘ Fin.castSucc) σNoise y :=
  gpPosteriorVar_fin_succ_le hk.symm (posDef_nuggetMatrix_gpGramMatrix hk yObs hσ) y

/-- **Theorem 1 (Noisy GP Regression Standard Deviation, $\sigma_{\mathrm{noise}} \ne 0$)**:
$\sigma_{n+1}(f(y)) \le \sigma_n(f(y))$. -/
theorem gpPosteriorStd_fin_succ_le_of_ne_zero {n : ℕ} {k : T → T → ℝ}
    (hk : IsCovarianceKernel k) (yObs : Fin (n + 1) → T) {σNoise : ℝ} (hσ : σNoise ≠ 0) (y : T) :
    gpPosteriorStd k yObs σNoise y ≤ gpPosteriorStd k (yObs ∘ Fin.castSucc) σNoise y := by
  rw [gpPosteriorStd_apply, gpPosteriorStd_apply]
  exact Real.sqrt_le_sqrt (gpPosteriorVar_fin_succ_le_of_ne_zero hk yObs hσ y)

private lemma gpPosteriorVar_fin_one_zero (k : T → T → ℝ) (z y : T) (hkz : k z z ≠ 0) :
    gpPosteriorVar k (fun _ : Fin 1 ↦ z) 0 y = k y y - (k z y) ^ 2 / k z z := by
  rw [gpPosteriorVar_apply, gpPosteriorCov_apply, sq, zero_mul, nuggetMatrix_zero]
  set M := gpGramMatrix k (fun _ : Fin 1 ↦ z)
  have hdet : IsUnit M.det := by
    have hMdet : M.det = k z z := by simp [M]
    exact hMdet ▸ hkz.isUnit
  have hmul : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hdet
  have hinv00 : M⁻¹ 0 0 = (k z z)⁻¹ := by
    have h00 : (M * M⁻¹) 0 0 = (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 := congrFun (congrFun hmul 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply_eq] at h00
    have hM00 : M 0 0 = k z z := by simp [M]
    rw [hM00] at h00
    exact (eq_inv_of_mul_eq_one_right h00)
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, gpCrossCov_apply, hinv00]
  ring

private lemma gpPosteriorVar_le_first_site {k : T → T → ℝ} (hk_symm : ∀ a b, k a b = k b a) :
    ∀ {n : ℕ} {yObs : Fin (n + 1) → T}, (gpGramMatrix k yObs).PosDef → ∀ y : T,
      gpPosteriorVar k yObs 0 y ≤ gpPosteriorVar k (fun _ : Fin 1 ↦ yObs 0) 0 y
  | 0, yObs, _, y => by
    have hfun : yObs = fun _ : Fin 1 ↦ yObs 0 := by
      ext j
      rw [Fin.eq_zero j]
    rw [← hfun]
  | n + 1, yObs, hK, y => by
    have hK' : (nuggetMatrix (gpGramMatrix k yObs) ((0 : ℝ) ^ 2)).PosDef := by
      simpa [nuggetMatrix_zero] using hK
    have hstep := gpPosteriorVar_fin_succ_le hk_symm hK' y
    have hsub_eq : gpGramMatrix k (yObs ∘ Fin.castSucc) =
        (gpGramMatrix k yObs).submatrix Fin.castSucc Fin.castSucc := by
      ext i j; simp
    have hK_sub : (gpGramMatrix k (yObs ∘ Fin.castSucc)).PosDef := by
      rw [hsub_eq]
      exact hK.submatrix (Fin.castSucc_injective (n + 1))
    have hih := gpPosteriorVar_le_first_site hk_symm hK_sub y
    have h0 : (yObs ∘ Fin.castSucc) 0 = yObs 0 := rfl
    rw [h0] at hih
    exact hstep.trans hih

/-- **Single-Site Variance Upper Bound from Theorem 1**: for any noiseless GP with symmetric kernel
$k$ and positive definite Gram matrix on `yObs : Fin (n + 1) → T`, conditioning on all $n + 1$
training points yields posterior variance at $y$ no larger than conditioning on any single observed
site $y_i$:
$$\sigma_{n+1}^2(f(y)) \le k(y, y) - \frac{k(y_i, y)^2}{k(y_i, y_i)}.$$ -/
theorem gpPosteriorVar_le_single_site {n : ℕ} {k : T → T → ℝ} (hk_symm : ∀ a b, k a b = k b a)
    {yObs : Fin (n + 1) → T} (hK : (gpGramMatrix k yObs).PosDef) (i : Fin (n + 1)) (y : T) :
    gpPosteriorVar k yObs 0 y ≤ k y y - (k (yObs i) y) ^ 2 / k (yObs i) (yObs i) := by
  set e : Equiv.Perm (Fin (n + 1)) := Equiv.swap (0 : Fin (n + 1)) i
  have hsub_eq : gpGramMatrix k (yObs ∘ e) = (gpGramMatrix k yObs).submatrix e e := by
    ext a b; simp
  have hKe : (gpGramMatrix k (yObs ∘ e)).PosDef := by
    rw [hsub_eq]
    exact hK.submatrix e.injective
  have hle := gpPosteriorVar_le_first_site hk_symm hKe y
  rw [gpPosteriorVar_comp_equiv e k yObs 0 y] at hle
  have he0 : (yObs ∘ e) 0 = yObs i := by simp [e]
  rw [he0] at hle
  have hdiag_pos : 0 < k (yObs i) (yObs i) := by
    have hd := hK.diag_pos (i := i)
    simpa [gpGramMatrix_apply] using hd
  rwa [gpPosteriorVar_fin_one_zero k (yObs i) y hdiag_pos.ne'] at hle

end TheoremOneFinIndexing

end Papers.arxiv_2206_09022
