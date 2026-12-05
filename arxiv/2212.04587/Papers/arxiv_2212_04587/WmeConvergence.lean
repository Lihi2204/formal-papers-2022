module


/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Pilosov, Carlos
   del-Castillo-Negrete, Tian Yu Yen, Troy Butler, Clint Dawson, "Parameter Estimation with
   Maximal Updated Densities", arXiv:2212.04587, https://arxiv.org/abs/2212.04587, DOI:
   https://doi.org/10.1016/j.cma.2023.115906. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import Papers.arxiv_2212_04587.LinearGaussianMUD
public import Papers.arxiv_2212_04587.WmePredictability
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic

import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Linear WME Updated Covariance, MUD Point, and Decomposition (`arXiv:2212.04587`)

Formalization of the linear Weighted Mean Error (WME) updated covariance, MUD point estimator,
asymptotic null-space covariance, finite-sample decay term, and their exact decomposition,
positivity, and rank properties for Michael Pilosov, Carlos del-Castillo-Negrete, Tian Yu Yen,
Troy Butler, and Clint Dawson, *Parameter Estimation with Maximal Updated Densities*
(`arXiv:2212.04587`, `main.tex`). Corollary 4.1 and Section 4.4 live in
`Papers/arxiv_2212_04587/WmeSpectralDecay.lean`. All results in this module rely only on standard
Lean axioms.

## Main declarations

* **Core definitions**: `Papers.arxiv_2212_04587.wmeUpdatedCov`,
  `Papers.arxiv_2212_04587.wmeMudPoint`, `Papers.arxiv_2212_04587.wmeAsymptoticCov`,
  `Papers.arxiv_2212_04587.wmeDecayTerm` (with `_def`, `@[simp, grind =] _apply`, and
  `@[fun_prop]` continuity/measurability APIs).
* **Updated covariance decomposition, positivity, and rank**:
  `Papers.arxiv_2212_04587.wmeUpdatedCov_eq_add`,
  `Papers.arxiv_2212_04587.wmeAsymptoticCov_eq_proj_mul`,
  `Papers.arxiv_2212_04587.posSemidef_wmeAsymptoticCov`,
  `Papers.arxiv_2212_04587.posSemidef_wmeAsymptoticCov_of_rank_eq`,
  `Papers.arxiv_2212_04587.posSemidef_wmeDecayTerm`,
  `Papers.arxiv_2212_04587.isHermitian_wmeUpdatedCov`,
  `Papers.arxiv_2212_04587.posDef_wmeUpdatedCov`,
  `Papers.arxiv_2212_04587.rank_wmeAsymptoticCov`,
  `Papers.arxiv_2212_04587.mul_wmeAsymptoticCov`,
  `Papers.arxiv_2212_04587.mul_wmeDecayTerm_mul_transpose`,
  `Papers.arxiv_2212_04587.mul_wmeUpdatedCov_mul_transpose`.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_04587

open Filter MeasureTheory Matrix ProbabilityTheory Real TauCeti.Probability
open scoped BigOperators NNReal RealInnerProductSpace Topology

/-! ### 1. Core Definitions and Continuity/Measurability API -/

section Definitions

private lemma posDef_det_isUnit {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosDef) :
    IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit

private lemma posDef_gram_of_vecMul_injective {m p : ℕ} {M : Matrix (Fin m) (Fin p) ℝ}
    (hM : Function.Injective M.vecMul) {S_init : Matrix (Fin p) (Fin p) ℝ}
    (hS : S_init.PosDef) : (M * S_init * Mᵀ).PosDef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hS.mul_mul_conjTranspose_same hM

private lemma continuousAt_matrix_mul {l m n : ℕ} {X : Type*} [TopologicalSpace X]
    {A : X → Matrix (Fin l) (Fin m) ℝ} {B : X → Matrix (Fin m) (Fin n) ℝ} {x₀ : X}
    (hA : ContinuousAt A x₀) (hB : ContinuousAt B x₀) :
    ContinuousAt (fun x ↦ A x * B x) x₀ := by
  refine continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦ ?_
  simp only [Matrix.mul_apply]
  exact tendsto_finsetSum Finset.univ fun k _ ↦
    (continuousAt_pi.mp (continuousAt_pi.mp hA i) k).mul
      (continuousAt_pi.mp (continuousAt_pi.mp hB k) j)

private lemma continuousAt_matrix_transpose {m n : ℕ} {X : Type*} [TopologicalSpace X]
    {A : X → Matrix (Fin m) (Fin n) ℝ} {x₀ : X} (hA : ContinuousAt A x₀) :
    ContinuousAt (fun x ↦ (A x)ᵀ) x₀ :=
  continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦
    continuousAt_pi.mp (continuousAt_pi.mp hA j) i

private lemma continuousAt_matrix_inv {m : ℕ} {X : Type*} [TopologicalSpace X]
    {A : X → Matrix (Fin m) (Fin m) ℝ} {x₀ : X}
    (hA : ContinuousAt A x₀) (hdet : (A x₀).det ≠ 0) :
    ContinuousAt (fun x ↦ (A x)⁻¹) x₀ := by
  simp_rw [Matrix.inv_def, Ring.inverse_eq_inv]
  exact (((Continuous.matrix_det continuous_id).continuousAt.comp hA).inv₀ hdet).smul
    ((Continuous.matrix_adjugate continuous_id).continuousAt.comp hA)

private lemma wmeGain_transpose {m p : ℕ} (M : Matrix (Fin m) (Fin p) ℝ)
    {S_init : Matrix (Fin p) (Fin p) ℝ} (hS : S_init.IsHermitian) :
    (S_init * Mᵀ * (M * S_init * Mᵀ)⁻¹)ᵀ = (M * S_init * Mᵀ)⁻¹ * M * S_init := by
  have hS_symm : S_initᵀ = S_init := by simpa using hS.eq
  have hG_symm : (M * S_init * Mᵀ)ᵀ = M * S_init * Mᵀ := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hS_symm, Matrix.mul_assoc]
  have hGinv_symm : ((M * S_init * Mᵀ)⁻¹)ᵀ = (M * S_init * Mᵀ)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hG_symm]
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hGinv_symm,
    hS_symm, ← Matrix.mul_assoc]

private lemma measurable_matrix_mul_fn {l m n : ℕ} {α : Type*} [MeasurableSpace α]
    {A : α → Matrix (Fin l) (Fin m) ℝ} {B : α → Matrix (Fin m) (Fin n) ℝ}
    (hA : Measurable A) (hB : Measurable B) : Measurable (fun x ↦ A x * B x) := by
  rw [Matrix.measurable_iff]; intro i j; simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun _ _ ↦ hA.eval_matrix.mul hB.eval_matrix

private lemma measurable_matrix_sub_fn {m n : ℕ} {α : Type*} [MeasurableSpace α]
    {A B : α → Matrix (Fin m) (Fin n) ℝ}
    (hA : Measurable A) (hB : Measurable B) : Measurable (fun x ↦ A x - B x) := by
  rw [Matrix.measurable_iff]; intro i j; exact hA.eval_matrix.sub hB.eval_matrix

private lemma measurable_matrix_transpose_fn {m n : ℕ} {α : Type*} [MeasurableSpace α]
    {A : α → Matrix (Fin m) (Fin n) ℝ} (hA : Measurable A) : Measurable (fun x ↦ (A x)ᵀ) := by
  rw [Matrix.measurable_iff]; intro i j; exact hA.eval_matrix

private lemma measurable_updatedCov_comp {m p : ℕ} {α : Type*} [MeasurableSpace α]
    {A : α → Matrix (Fin m) (Fin p) ℝ} {S : α → Matrix (Fin p) (Fin p) ℝ}
    (hA : Measurable A) (hS : Measurable S) :
    Measurable (fun x ↦ updatedCov (A x) (S x) 1) := by
  have hpred : Measurable (fun x ↦ predCov (A x) (S x)) := by
    simp_rw [predCov_def]
    exact measurable_matrix_mul_fn (measurable_matrix_mul_fn hA hS)
      (measurable_matrix_transpose_fn hA)
  simp_rw [updatedCov_def]
  exact measurable_matrix_sub_fn hS (measurable_matrix_mul_fn (measurable_matrix_mul_fn
    (measurable_matrix_mul_fn (measurable_matrix_mul_fn (measurable_matrix_mul_fn
      (measurable_matrix_mul_fn hS (measurable_matrix_transpose_fn hA)) hpred.inv)
      (measurable_matrix_sub_fn hpred measurable_const)) hpred.inv) hA) hS)

private lemma measurable_asymptoticCov_comp {m p : ℕ} {α : Type*} [MeasurableSpace α]
    {M : α → Matrix (Fin m) (Fin p) ℝ} {S : α → Matrix (Fin p) (Fin p) ℝ}
    (hM : Measurable M) (hS : Measurable S) :
    Measurable (fun x ↦ S x - S x * (M x)ᵀ * (M x * S x * (M x)ᵀ)⁻¹ * M x * S x) := by
  have hgram : Measurable (fun x ↦ M x * S x * (M x)ᵀ) :=
    measurable_matrix_mul_fn (measurable_matrix_mul_fn hM hS) (measurable_matrix_transpose_fn hM)
  exact measurable_matrix_sub_fn hS (measurable_matrix_mul_fn (measurable_matrix_mul_fn
    (measurable_matrix_mul_fn (measurable_matrix_mul_fn hS (measurable_matrix_transpose_fn hM))
      hgram.inv) hM) hS)

/-- Updated covariance matrix `Σ_update(N) = updatedCov (wmeLinearMatrix M N σ) S_init 1` for a
linear WME map with measurement matrix `M`, initial covariance `S_init`, sample counts `N`, and
noise standard deviations `σ`. -/
def wmeUpdatedCov {m p : ℕ} (M : Matrix (Fin m) (Fin p) ℝ) (S_init : Matrix (Fin p) (Fin p) ℝ)
    (N : Fin m → ℕ) (σ : Fin m → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  updatedCov (wmeLinearMatrix M N σ) S_init 1

lemma wmeUpdatedCov_def {m p : ℕ} (M : Matrix (Fin m) (Fin p) ℝ)
    (S_init : Matrix (Fin p) (Fin p) ℝ) (N : Fin m → ℕ) (σ : Fin m → ℝ) :
    wmeUpdatedCov M S_init N σ = updatedCov (wmeLinearMatrix M N σ) S_init 1 := by rfl

@[simp, grind =] lemma wmeUpdatedCov_apply {m p : ℕ} (M : Matrix (Fin m) (Fin p) ℝ)
    (S_init : Matrix (Fin p) (Fin p) ℝ) (N : Fin m → ℕ) (σ : Fin m → ℝ) (i j : Fin p) :
    wmeUpdatedCov M S_init N σ i j =
      (S_init - S_init * (wmeLinearMatrix M N σ)ᵀ * (predCov (wmeLinearMatrix M N σ) S_init)⁻¹ *
        (predCov (wmeLinearMatrix M N σ) S_init - (1 : Matrix (Fin m) (Fin m) ℝ)) *
        (predCov (wmeLinearMatrix M N σ) S_init)⁻¹ * wmeLinearMatrix M N σ * S_init) i j := by
  rw [wmeUpdatedCov_def, updatedCov_apply]

@[fun_prop] lemma measurable_wmeUpdatedCov {m p : ℕ} (M : Matrix (Fin m) (Fin p) ℝ)
    (S_init : Matrix (Fin p) (Fin p) ℝ) (N : Fin m → ℕ) :
    Measurable (wmeUpdatedCov M S_init N) := by
  refine measurable_updatedCov_comp ?_ measurable_const
  rw [Matrix.measurable_iff]; intro j k; simp only [wmeLinearMatrix_apply]
  exact (measurable_const.div (measurable_pi_apply j)).mul measurable_const

@[fun_prop] lemma measurable_wmeUpdatedCov_matrix {m p : ℕ} (S_init : Matrix (Fin p) (Fin p) ℝ)
    (N : Fin m → ℕ) (σ : Fin m → ℝ) :
    Measurable (fun M : Matrix (Fin m) (Fin p) ℝ ↦ wmeUpdatedCov M S_init N σ) :=
  measurable_updatedCov_comp (measurable_wmeLinearMatrix N σ) measurable_const

@[fun_prop] lemma measurable_wmeUpdatedCov_init {m p : ℕ} (M : Matrix (Fin m) (Fin p) ℝ)
    (N : Fin m → ℕ) (σ : Fin m → ℝ) :
    Measurable (fun S_init : Matrix (Fin p) (Fin p) ℝ ↦ wmeUpdatedCov M S_init N σ) :=
  measurable_updatedCov_comp measurable_const measurable_id

/-- Continuity of `wmeUpdatedCov` in `σ` whenever `M` has linearly independent rows, `S_init` is
positive definite, `0 < N j`, and `σ j ≠ 0`. -/
lemma continuousAt_wmeUpdatedCov {m p : ℕ} {M : Matrix (Fin m) (Fin p) ℝ}
    (hM : Function.Injective M.vecMul) {S_init : Matrix (Fin p) (Fin p) ℝ}
    (hS : S_init.PosDef) {N : Fin m → ℕ} (hN : ∀ j, 0 < N j)
    {σ : Fin m → ℝ} (hσ : ∀ j, σ j ≠ 0) :
    ContinuousAt (wmeUpdatedCov M S_init N) σ := by
  have hlin : ContinuousAt (fun s : Fin m → ℝ ↦ wmeLinearMatrix M N s) σ := by
    refine continuousAt_pi.mpr fun j ↦ continuousAt_pi.mpr fun k ↦ ?_
    simp only [wmeLinearMatrix_apply]
    exact (continuousAt_const.div (continuous_apply j).continuousAt (hσ j)).mul continuousAt_const
  have hpred : ContinuousAt (fun s : Fin m → ℝ ↦ predCov (wmeLinearMatrix M N s) S_init) σ := by
    simp_rw [predCov_def]
    exact continuousAt_matrix_mul (continuousAt_matrix_mul hlin continuousAt_const)
      (continuousAt_matrix_transpose hlin)
  have hinv := continuousAt_matrix_inv hpred
    (by rw [predCov_def]; exact (posDef_wmePredCov hM hS hN hσ).det_pos.ne')
  rw [show wmeUpdatedCov M S_init N = fun s ↦ S_init - S_init * (wmeLinearMatrix M N s)ᵀ *
      (predCov (wmeLinearMatrix M N s) S_init)⁻¹ *
      (predCov (wmeLinearMatrix M N s) S_init - (1 : Matrix (Fin m) (Fin m) ℝ)) *
      (predCov (wmeLinearMatrix M N s) S_init)⁻¹ * wmeLinearMatrix M N s * S_init from
    funext fun s ↦ by rw [wmeUpdatedCov_def, updatedCov_def]]
  exact continuousAt_const.sub (continuousAt_matrix_mul (continuousAt_matrix_mul
    (continuousAt_matrix_mul (continuousAt_matrix_mul (continuousAt_matrix_mul
      (continuousAt_matrix_mul continuousAt_const (continuousAt_matrix_transpose hlin)) hinv)
      (hpred.sub continuousAt_const)) hinv) hlin) continuousAt_const)

/-- MUD point estimate
`λ_MUD(d) = mudPoint (wmeLinearMatrix M N σ) (wmeBiasVec N σ d) lam₀ S_init 0`
for a linear WME QoI map with observed data `d`. -/
def wmeMudPoint {m p : ℕ} (M : Matrix (Fin m) (Fin p) ℝ) (lam₀ : EuclideanSpace ℝ (Fin p))
    (S_init : Matrix (Fin p) (Fin p) ℝ) (N : Fin m → ℕ) (σ : Fin m → ℝ)
    (d : ∀ j : Fin m, Fin (N j) → ℝ) : EuclideanSpace ℝ (Fin p) :=
  mudPoint (wmeLinearMatrix M N σ) (wmeBiasVec N σ d) lam₀ S_init 0

lemma wmeMudPoint_def {m p : ℕ} (M : Matrix (Fin m) (Fin p) ℝ) (lam₀ : EuclideanSpace ℝ (Fin p))
    (S_init : Matrix (Fin p) (Fin p) ℝ) (N : Fin m → ℕ) (σ : Fin m → ℝ) :
    wmeMudPoint M lam₀ S_init N σ =
      fun d ↦ mudPoint (wmeLinearMatrix M N σ) (wmeBiasVec N σ d) lam₀ S_init 0 := by rfl

@[simp, grind =] lemma wmeMudPoint_apply {m p : ℕ} (M : Matrix (Fin m) (Fin p) ℝ)
    (lam₀ : EuclideanSpace ℝ (Fin p)) (S_init : Matrix (Fin p) (Fin p) ℝ)
    (N : Fin m → ℕ) (σ : Fin m → ℝ) (d : ∀ j : Fin m, Fin (N j) → ℝ) :
    wmeMudPoint M lam₀ S_init N σ d = lam₀ +
      (S_init * (wmeLinearMatrix M N σ)ᵀ *
        (predCov (wmeLinearMatrix M N σ) S_init)⁻¹).toEuclideanLin
          (-(wmeBiasVec N σ d) - (wmeLinearMatrix M N σ).toEuclideanLin lam₀) := by
  rw [wmeMudPoint_def]; dsimp only; rw [mudPoint_apply, zero_sub]

@[fun_prop] lemma continuous_wmeMudPoint {m p : ℕ} (M : Matrix (Fin m) (Fin p) ℝ)
    (lam₀ : EuclideanSpace ℝ (Fin p)) (S_init : Matrix (Fin p) (Fin p) ℝ)
    (N : Fin m → ℕ) (σ : Fin m → ℝ) : Continuous (wmeMudPoint M lam₀ S_init N σ) := by
  rw [show wmeMudPoint M lam₀ S_init N σ = fun d ↦ lam₀ +
      (S_init * (wmeLinearMatrix M N σ)ᵀ *
        (predCov (wmeLinearMatrix M N σ) S_init)⁻¹).toEuclideanLin
          (-(wmeBiasVec N σ d) - (wmeLinearMatrix M N σ).toEuclideanLin lam₀) from
    funext (wmeMudPoint_apply M lam₀ S_init N σ)]
  exact continuous_const.add (((S_init * (wmeLinearMatrix M N σ)ᵀ *
    (predCov (wmeLinearMatrix M N σ) S_init)⁻¹).toEuclideanLin.continuous_of_finiteDimensional).comp
      (((continuous_wmeBiasVec N σ).neg).sub continuous_const))

@[fun_prop] lemma measurable_wmeMudPoint {m p : ℕ} (M : Matrix (Fin m) (Fin p) ℝ)
    (lam₀ : EuclideanSpace ℝ (Fin p)) (S_init : Matrix (Fin p) (Fin p) ℝ)
    (N : Fin m → ℕ) (σ : Fin m → ℝ) : Measurable (wmeMudPoint M lam₀ S_init N σ) :=
  (continuous_wmeMudPoint M lam₀ S_init N σ).measurable

@[fun_prop] lemma continuous_wmeMudPoint_lam₀ {m p : ℕ} (M : Matrix (Fin m) (Fin p) ℝ)
    (S_init : Matrix (Fin p) (Fin p) ℝ) (N : Fin m → ℕ) (σ : Fin m → ℝ)
    (d : ∀ j : Fin m, Fin (N j) → ℝ) :
    Continuous (fun lam₀ : EuclideanSpace ℝ (Fin p) ↦ wmeMudPoint M lam₀ S_init N σ d) := by
  simp_rw [wmeMudPoint_apply]
  exact continuous_id.add (((S_init * (wmeLinearMatrix M N σ)ᵀ *
    (predCov (wmeLinearMatrix M N σ) S_init)⁻¹).toEuclideanLin.continuous_of_finiteDimensional).comp
      (continuous_const.sub (wmeLinearMatrix M N σ).toEuclideanLin.continuous_of_finiteDimensional))

@[fun_prop] lemma measurable_wmeMudPoint_lam₀ {m p : ℕ} (M : Matrix (Fin m) (Fin p) ℝ)
    (S_init : Matrix (Fin p) (Fin p) ℝ) (N : Fin m → ℕ) (σ : Fin m → ℝ)
    (d : ∀ j : Fin m, Fin (N j) → ℝ) :
    Measurable (fun lam₀ : EuclideanSpace ℝ (Fin p) ↦ wmeMudPoint M lam₀ S_init N σ d) :=
  (continuous_wmeMudPoint_lam₀ M S_init N σ d).measurable

/-- Asymptotic (infinite-sample) updated covariance matrix
`Σ_0 = Σ_init - Σ_init Mᵀ (M Σ_init Mᵀ)⁻¹ M Σ_init` retaining only variance in `ker M`. -/
def wmeAsymptoticCov {m p : ℕ} (M : Matrix (Fin m) (Fin p) ℝ)
    (S_init : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  S_init - S_init * Mᵀ * (M * S_init * Mᵀ)⁻¹ * M * S_init

lemma wmeAsymptoticCov_def {m p : ℕ} (M : Matrix (Fin m) (Fin p) ℝ)
    (S_init : Matrix (Fin p) (Fin p) ℝ) :
    wmeAsymptoticCov M S_init = S_init - S_init * Mᵀ * (M * S_init * Mᵀ)⁻¹ * M * S_init := by rfl

@[simp, grind =] lemma wmeAsymptoticCov_apply {m p : ℕ} (M : Matrix (Fin m) (Fin p) ℝ)
    (S_init : Matrix (Fin p) (Fin p) ℝ) (i j : Fin p) :
    wmeAsymptoticCov M S_init i j =
      (S_init - S_init * Mᵀ * (M * S_init * Mᵀ)⁻¹ * M * S_init) i j := by rfl

@[fun_prop] lemma measurable_wmeAsymptoticCov {m p : ℕ} (M : Matrix (Fin m) (Fin p) ℝ) :
    Measurable (wmeAsymptoticCov M) := by
  rw [show wmeAsymptoticCov M = fun S : Matrix (Fin p) (Fin p) ℝ ↦
    S - S * Mᵀ * (M * S * Mᵀ)⁻¹ * M * S from funext (wmeAsymptoticCov_def M)]
  exact measurable_asymptoticCov_comp measurable_const measurable_id

@[fun_prop] lemma measurable_wmeAsymptoticCov_matrix {m p : ℕ}
    (S_init : Matrix (Fin p) (Fin p) ℝ) :
    Measurable (fun M : Matrix (Fin m) (Fin p) ℝ ↦ wmeAsymptoticCov M S_init) :=
  measurable_asymptoticCov_comp measurable_id measurable_const

/-- Continuity of `wmeAsymptoticCov` in `S_init` at any positive-definite `S_init` when `M` has
linearly independent rows. -/
lemma continuousAt_wmeAsymptoticCov {m p : ℕ} {M : Matrix (Fin m) (Fin p) ℝ}
    (hM : Function.Injective M.vecMul) {S_init : Matrix (Fin p) (Fin p) ℝ}
    (hS : S_init.PosDef) : ContinuousAt (wmeAsymptoticCov M) S_init := by
  rw [show wmeAsymptoticCov M = fun S : Matrix (Fin p) (Fin p) ℝ ↦
      S - S * Mᵀ * (M * S * Mᵀ)⁻¹ * M * S from funext (wmeAsymptoticCov_def M)]
  have hgram : ContinuousAt (fun S : Matrix (Fin p) (Fin p) ℝ ↦ M * S * Mᵀ) S_init :=
    continuousAt_matrix_mul (continuousAt_matrix_mul continuousAt_const continuousAt_id)
      continuousAt_const
  have hinv := continuousAt_matrix_inv hgram (posDef_gram_of_vecMul_injective hM hS).det_pos.ne'
  exact continuousAt_id.sub (continuousAt_matrix_mul (continuousAt_matrix_mul
    (continuousAt_matrix_mul (continuousAt_matrix_mul continuousAt_id continuousAt_const) hinv)
    continuousAt_const) continuousAt_id)

/-- Finite-sample variance decay term in the WME updated covariance decomposition:
`(S_init * Mᵀ * (M * S_init * Mᵀ)⁻¹) * diag(σ_j^2 / N_j) * ((M * S_init * Mᵀ)⁻¹ * M * S_init)`. -/
def wmeDecayTerm {m p : ℕ} (M : Matrix (Fin m) (Fin p) ℝ) (S_init : Matrix (Fin p) (Fin p) ℝ)
    (N : Fin m → ℕ) (σ : Fin m → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  (S_init * Mᵀ * (M * S_init * Mᵀ)⁻¹) * Matrix.diagonal (fun j ↦ (σ j) ^ 2 / (N j : ℝ)) *
    ((M * S_init * Mᵀ)⁻¹ * M * S_init)

lemma wmeDecayTerm_def {m p : ℕ} (M : Matrix (Fin m) (Fin p) ℝ)
    (S_init : Matrix (Fin p) (Fin p) ℝ) (N : Fin m → ℕ) (σ : Fin m → ℝ) :
    wmeDecayTerm M S_init N σ =
      (S_init * Mᵀ * (M * S_init * Mᵀ)⁻¹) * Matrix.diagonal (fun j ↦ (σ j) ^ 2 / (N j : ℝ)) *
        ((M * S_init * Mᵀ)⁻¹ * M * S_init) := by rfl

@[simp, grind =] lemma wmeDecayTerm_apply {m p : ℕ} (M : Matrix (Fin m) (Fin p) ℝ)
    (S_init : Matrix (Fin p) (Fin p) ℝ) (N : Fin m → ℕ) (σ : Fin m → ℝ) (i j : Fin p) :
    wmeDecayTerm M S_init N σ i j =
      ((S_init * Mᵀ * (M * S_init * Mᵀ)⁻¹) * Matrix.diagonal (fun k ↦ (σ k) ^ 2 / (N k : ℝ)) *
        ((M * S_init * Mᵀ)⁻¹ * M * S_init)) i j := by rfl

@[fun_prop] lemma continuous_wmeDecayTerm {m p : ℕ} (M : Matrix (Fin m) (Fin p) ℝ)
    (S_init : Matrix (Fin p) (Fin p) ℝ) (N : Fin m → ℕ) :
    Continuous (wmeDecayTerm M S_init N) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  simp only [wmeDecayTerm_apply, Matrix.mul_apply, Matrix.diagonal_apply]
  refine continuous_finsetSum Finset.univ fun k _ ↦
    (continuous_finsetSum Finset.univ fun l _ ↦ Continuous.mul continuous_const ?_).mul
      continuous_const
  by_cases hlk : l = k
  · simp only [hlk, ↓reduceIte]; exact ((continuous_apply k).pow 2).div_const _
  · simp only [hlk, ↓reduceIte]; exact continuous_const

@[fun_prop] lemma measurable_wmeDecayTerm {m p : ℕ} (M : Matrix (Fin m) (Fin p) ℝ)
    (S_init : Matrix (Fin p) (Fin p) ℝ) (N : Fin m → ℕ) : Measurable (wmeDecayTerm M S_init N) :=
  (continuous_wmeDecayTerm M S_init N).measurable

@[fun_prop] lemma measurable_wmeDecayTerm_init {m p : ℕ} (M : Matrix (Fin m) (Fin p) ℝ)
    (N : Fin m → ℕ) (σ : Fin m → ℝ) :
    Measurable (fun S_init : Matrix (Fin p) (Fin p) ℝ ↦ wmeDecayTerm M S_init N σ) := by
  simp_rw [wmeDecayTerm_def]
  have hgram : Measurable (fun S_init : Matrix (Fin p) (Fin p) ℝ ↦ M * S_init * Mᵀ) :=
    measurable_matrix_mul_fn (measurable_matrix_mul_fn measurable_const measurable_id)
      measurable_const
  exact measurable_matrix_mul_fn (measurable_matrix_mul_fn
    (measurable_matrix_mul_fn (measurable_matrix_mul_fn measurable_id measurable_const) hgram.inv)
    measurable_const)
      (measurable_matrix_mul_fn (measurable_matrix_mul_fn hgram.inv measurable_const)
      measurable_id)

end Definitions

/-! ### 2. Covariance Decomposition, Positivity, and Rank -/

section CovarianceDecomposition

private lemma wmeDiagScale_mul_inv {m : ℕ} {N : Fin m → ℕ} (hN : ∀ j, 0 < N j)
    {σ : Fin m → ℝ} (hσ : ∀ j, σ j ≠ 0) :
    Matrix.diagonal (fun j ↦ Real.sqrt (N j : ℝ) / σ j) *
        Matrix.diagonal (fun j ↦ σ j / Real.sqrt (N j : ℝ)) = 1 ∧
      Matrix.diagonal (fun j ↦ σ j / Real.sqrt (N j : ℝ)) *
        Matrix.diagonal (fun j ↦ Real.sqrt (N j : ℝ) / σ j) = 1 ∧
      Matrix.diagonal (fun j ↦ σ j / Real.sqrt (N j : ℝ)) *
        Matrix.diagonal (fun j ↦ σ j / Real.sqrt (N j : ℝ)) =
        Matrix.diagonal (fun j ↦ (σ j) ^ 2 / (N j : ℝ)) := by
  have hsqrt : ∀ j : Fin m, Real.sqrt (N j : ℝ) ≠ 0 :=
    fun j ↦ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hN j))).ne'
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal (funext fun j ↦ by field_simp [hσ j, hsqrt j])
  · rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal (funext fun j ↦ by field_simp [hσ j, hsqrt j])
  · rw [Matrix.diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal (funext fun j ↦ by
      rw [div_mul_div_comm, ← sq, ← sq, Real.sq_sqrt (Nat.cast_nonneg _)])

private lemma wmePredCov_inv_eq {m p : ℕ} {M : Matrix (Fin m) (Fin p) ℝ}
    (hM : Function.Injective M.vecMul) {S_init : Matrix (Fin p) (Fin p) ℝ} (hS : S_init.PosDef)
    {N : Fin m → ℕ} (hN : ∀ j, 0 < N j) {σ : Fin m → ℝ} (hσ : ∀ j, σ j ≠ 0) :
    (predCov (wmeLinearMatrix M N σ) S_init)⁻¹ =
      Matrix.diagonal (fun j ↦ σ j / Real.sqrt (N j : ℝ)) * (M * S_init * Mᵀ)⁻¹ *
        Matrix.diagonal (fun j ↦ σ j / Real.sqrt (N j : ℝ)) := by
  obtain ⟨hD₁, _, _⟩ := wmeDiagScale_mul_inv hN hσ
  have hG_inv := Matrix.mul_nonsing_inv _
    (posDef_det_isUnit (posDef_gram_of_vecMul_injective hM hS))
  let D := Matrix.diagonal (fun j ↦ Real.sqrt (N j : ℝ) / σ j)
  let Dinv := Matrix.diagonal (fun j ↦ σ j / Real.sqrt (N j : ℝ))
  let G := M * S_init * Mᵀ
  refine Matrix.inv_eq_right_inv ?_
  rw [show predCov (wmeLinearMatrix M N σ) S_init = D * G * D by
    rw [predCov_def, wmeLinearMatrix_def, Matrix.transpose_mul, Matrix.diagonal_transpose]
    simp only [D, G, Matrix.mul_assoc]]
  calc (D * G * D) * (Dinv * G⁻¹ * Dinv)
      = D * G * (D * Dinv) * G⁻¹ * Dinv := by simp only [Matrix.mul_assoc]
    _ = D * (G * G⁻¹) * Dinv := by rw [hD₁, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hG_inv, Matrix.mul_one, hD₁]

private lemma wmeGain_eq {m p : ℕ} {M : Matrix (Fin m) (Fin p) ℝ}
    (hM : Function.Injective M.vecMul) {S_init : Matrix (Fin p) (Fin p) ℝ} (hS : S_init.PosDef)
    {N : Fin m → ℕ} (hN : ∀ j, 0 < N j) {σ : Fin m → ℝ} (hσ : ∀ j, σ j ≠ 0) :
    S_init * (wmeLinearMatrix M N σ)ᵀ * (predCov (wmeLinearMatrix M N σ) S_init)⁻¹ =
      (S_init * Mᵀ * (M * S_init * Mᵀ)⁻¹) *
        Matrix.diagonal (fun j ↦ σ j / Real.sqrt (N j : ℝ)) := by
  obtain ⟨hD₁, _, _⟩ := wmeDiagScale_mul_inv hN hσ
  let D := Matrix.diagonal (fun j ↦ Real.sqrt (N j : ℝ) / σ j)
  let Dinv := Matrix.diagonal (fun j ↦ σ j / Real.sqrt (N j : ℝ))
  rw [wmePredCov_inv_eq hM hS hN hσ, wmeLinearMatrix_def, Matrix.transpose_mul,
    Matrix.diagonal_transpose]
  calc S_init * (Mᵀ * D) * (Dinv * (M * S_init * Mᵀ)⁻¹ * Dinv)
      = S_init * Mᵀ * (D * Dinv) * (M * S_init * Mᵀ)⁻¹ * Dinv := by simp only [Matrix.mul_assoc]
    _ = (S_init * Mᵀ * (M * S_init * Mᵀ)⁻¹) * Dinv := by rw [hD₁, Matrix.mul_one]

/-- Exact finite-sample decomposition of the linear WME updated covariance into the asymptotic
null-space covariance `wmeAsymptoticCov` plus the `O(1/N)` decay term `wmeDecayTerm`. -/
theorem wmeUpdatedCov_eq_add {m p : ℕ} {M : Matrix (Fin m) (Fin p) ℝ}
    (hM : Function.Injective M.vecMul) {S_init : Matrix (Fin p) (Fin p) ℝ} (hS : S_init.PosDef)
    {N : Fin m → ℕ} (hN : ∀ j, 0 < N j) {σ : Fin m → ℝ} (hσ : ∀ j, σ j ≠ 0) :
    wmeUpdatedCov M S_init N σ = wmeAsymptoticCov M S_init + wmeDecayTerm M S_init N σ := by
  let A := wmeLinearMatrix M N σ; let P := predCov A S_init; let G := M * S_init * Mᵀ
  let D := Matrix.diagonal (fun j ↦ Real.sqrt (N j : ℝ) / σ j)
  let Dinv := Matrix.diagonal (fun j ↦ σ j / Real.sqrt (N j : ℝ))
  obtain ⟨_, hD₂, hDinv_sq⟩ := wmeDiagScale_mul_inv hN hσ
  have hP_inv_mul : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul _
    (posDef_det_isUnit (by simpa [P, predCov_def, A] using posDef_wmePredCov hM hS hN hσ))
  have hleft_gain : S_init * Aᵀ * P⁻¹ = S_init * Mᵀ * G⁻¹ * Dinv := wmeGain_eq hM hS hN hσ
  have hright_gain : P⁻¹ * A * S_init = Dinv * G⁻¹ * M * S_init := by
    rw [wmePredCov_inv_eq hM hS hN hσ]; dsimp only [A]; rw [wmeLinearMatrix_def]
    calc (Dinv * G⁻¹ * Dinv) * (D * M) * S_init
        = Dinv * G⁻¹ * (Dinv * D) * M * S_init := by simp only [Matrix.mul_assoc]
      _ = Dinv * G⁻¹ * M * S_init := by rw [hD₂, Matrix.mul_one]
  have hmid : P⁻¹ * (P - 1) * P⁻¹ = P⁻¹ - P⁻¹ * P⁻¹ := by
    rw [Matrix.mul_sub, Matrix.mul_one, hP_inv_mul, Matrix.sub_mul, Matrix.one_mul]
  have hfirst : S_init * Aᵀ * P⁻¹ * A * S_init = S_init * Mᵀ * G⁻¹ * M * S_init := by
    calc S_init * Aᵀ * P⁻¹ * A * S_init
        = (S_init * Aᵀ * P⁻¹) * (D * M) * S_init := by dsimp only [A]; rw [wmeLinearMatrix_def]
      _ = S_init * Mᵀ * G⁻¹ * (Dinv * D) * M * S_init := by rw [hleft_gain]; simp [Matrix.mul_assoc]
      _ = S_init * Mᵀ * G⁻¹ * M * S_init := by rw [hD₂, Matrix.mul_one]
  have hsecond : S_init * Aᵀ * (P⁻¹ * P⁻¹) * A * S_init = wmeDecayTerm M S_init N σ := by
    calc S_init * Aᵀ * (P⁻¹ * P⁻¹) * A * S_init
        = (S_init * Aᵀ * P⁻¹) * (P⁻¹ * A * S_init) := by simp only [Matrix.mul_assoc]
      _ = (S_init * Mᵀ * G⁻¹) * (Dinv * Dinv) * (G⁻¹ * M * S_init) := by
          rw [hleft_gain, hright_gain]; simp only [Matrix.mul_assoc]
      _ = wmeDecayTerm M S_init N σ := by rw [hDinv_sq, wmeDecayTerm_def]
  rw [wmeUpdatedCov_def, updatedCov_def]
  change S_init - S_init * Aᵀ * P⁻¹ * (P - 1) * P⁻¹ * A * S_init = _
  calc S_init - S_init * Aᵀ * P⁻¹ * (P - 1) * P⁻¹ * A * S_init
      = S_init - S_init * Aᵀ * (P⁻¹ - P⁻¹ * P⁻¹) * A * S_init := by
        rw [← hmid]; simp only [Matrix.mul_assoc]
    _ = S_init - S_init * Aᵀ * P⁻¹ * A * S_init + S_init * Aᵀ * (P⁻¹ * P⁻¹) * A * S_init := by
        simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
    _ = wmeAsymptoticCov M S_init + wmeDecayTerm M S_init N σ := by
        rw [hfirst, hsecond, wmeAsymptoticCov_def]

/-- Congruence presentation `Σ_0 = (1 - P) * S_init * (1 - P)ᵀ` with oblique projection
`P = S_init * Mᵀ * (M * S_init * Mᵀ)⁻¹ * M`. -/
theorem wmeAsymptoticCov_eq_proj_mul {m p : ℕ} {M : Matrix (Fin m) (Fin p) ℝ}
    (hM : Function.Injective M.vecMul) {S_init : Matrix (Fin p) (Fin p) ℝ} (hS : S_init.PosDef) :
    wmeAsymptoticCov M S_init =
      (1 - S_init * Mᵀ * (M * S_init * Mᵀ)⁻¹ * M) * S_init *
        (1 - S_init * Mᵀ * (M * S_init * Mᵀ)⁻¹ * M)ᵀ := by
  let G := M * S_init * Mᵀ; let P := S_init * Mᵀ * G⁻¹ * M
  have hG := posDef_gram_of_vecMul_injective hM hS
  have hG_inv := Matrix.mul_nonsing_inv _ (posDef_det_isUnit hG)
  have hS_symm : S_initᵀ = S_init := by simpa using hS.isHermitian.eq
  have hG_inv_symm : (G⁻¹)ᵀ = G⁻¹ := by simpa using hG.inv.isHermitian.eq
  have hPT : Pᵀ = Mᵀ * G⁻¹ * M * S_init := by
    simp only [P, Matrix.transpose_mul, Matrix.transpose_transpose, hG_inv_symm, hS_symm,
      Matrix.mul_assoc]
  have hPS : P * S_init = S_init * Mᵀ * G⁻¹ * M * S_init := by simp only [P, Matrix.mul_assoc]
  have hSPT : S_init * Pᵀ = S_init * Mᵀ * G⁻¹ * M * S_init := by rw [hPT]; simp [Matrix.mul_assoc]
  have hPSPT : P * S_init * Pᵀ = S_init * Mᵀ * G⁻¹ * M * S_init := by
    rw [hPS, hPT]
    calc (S_init * Mᵀ * G⁻¹ * M * S_init) * (Mᵀ * G⁻¹ * M * S_init)
        = S_init * Mᵀ * G⁻¹ * (G * G⁻¹) * M * S_init := by simp only [G, Matrix.mul_assoc]
      _ = S_init * Mᵀ * G⁻¹ * M * S_init := by rw [hG_inv, Matrix.mul_one]
  calc wmeAsymptoticCov M S_init
      = S_init - P * S_init - S_init * Pᵀ + P * S_init * Pᵀ := by
        rw [wmeAsymptoticCov_def, hPS, hSPT, hPSPT]; abel
    _ = (1 - P) * S_init * (1 - P)ᵀ := by
        rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_mul, Matrix.one_mul,
          Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
        simp only [Matrix.mul_assoc]; abel

/-- Positive semidefiniteness of the asymptotic null-space covariance `wmeAsymptoticCov`. -/
theorem posSemidef_wmeAsymptoticCov {m p : ℕ} {M : Matrix (Fin m) (Fin p) ℝ}
    (hM : Function.Injective M.vecMul) {S_init : Matrix (Fin p) (Fin p) ℝ} (hS : S_init.PosDef) :
    (wmeAsymptoticCov M S_init).PosSemidef := by
  rw [wmeAsymptoticCov_eq_proj_mul hM hS]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hS.posSemidef.mul_mul_conjTranspose_same (1 - S_init * Mᵀ * (M * S_init * Mᵀ)⁻¹ * M)

/-- Positive semidefiniteness of `wmeAsymptoticCov` under full row rank `M.rank = m`. -/
theorem posSemidef_wmeAsymptoticCov_of_rank_eq {m p : ℕ} {M : Matrix (Fin m) (Fin p) ℝ}
    (hM : M.rank = m) {S_init : Matrix (Fin p) (Fin p) ℝ} (hS : S_init.PosDef) :
    (wmeAsymptoticCov M S_init).PosSemidef :=
  posSemidef_wmeAsymptoticCov
    ((Matrix.rank_eq_card_iff_vecMul_injective M).mp (by simpa using hM)) hS

/-- Positive semidefiniteness of the finite-sample decay term `wmeDecayTerm`. -/
theorem posSemidef_wmeDecayTerm {m p : ℕ} (M : Matrix (Fin m) (Fin p) ℝ)
    {S_init : Matrix (Fin p) (Fin p) ℝ} (hS : S_init.IsHermitian)
    (N : Fin m → ℕ) (σ : Fin m → ℝ) : (wmeDecayTerm M S_init N σ).PosSemidef := by
  have hdiag : (Matrix.diagonal (fun j ↦ (σ j) ^ 2 / (N j : ℝ))).PosSemidef :=
    Matrix.PosSemidef.diagonal fun j ↦ by positivity
  rw [wmeDecayTerm_def, ← wmeGain_transpose M hS]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hdiag.mul_mul_conjTranspose_same (S_init * Mᵀ * (M * S_init * Mᵀ)⁻¹)

/-- `wmeUpdatedCov M S_init N σ` is Hermitian (symmetric) whenever `S_init` is Hermitian. -/
theorem isHermitian_wmeUpdatedCov {m p : ℕ} (M : Matrix (Fin m) (Fin p) ℝ)
    {S_init : Matrix (Fin p) (Fin p) ℝ} (hS : S_init.IsHermitian)
    (N : Fin m → ℕ) (σ : Fin m → ℝ) : (wmeUpdatedCov M S_init N σ).IsHermitian := by
  have hS_symm : S_initᵀ = S_init := by simpa using hS.eq
  let A := wmeLinearMatrix M N σ; let P := predCov A S_init
  have hP_symm : Pᵀ = P := by
    simp only [P, predCov_def, Matrix.transpose_mul, Matrix.transpose_transpose, hS_symm,
      Matrix.mul_assoc]
  have hPinv_symm : (P⁻¹)ᵀ = P⁻¹ := by rw [Matrix.transpose_nonsing_inv, hP_symm]
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, wmeUpdatedCov_def,
    updatedCov_def]
  change (S_init - S_init * Aᵀ * P⁻¹ * (P - 1) * P⁻¹ * A * S_init)ᵀ =
    S_init - S_init * Aᵀ * P⁻¹ * (P - 1) * P⁻¹ * A * S_init
  simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_one, hS_symm, hP_symm, hPinv_symm, Matrix.mul_assoc]

/-- Unconditional positive definiteness of `wmeUpdatedCov` whenever `M` has linearly independent
rows, `S_init` is positive definite, `0 < N j`, and `σ j ≠ 0`. -/
theorem posDef_wmeUpdatedCov {m p : ℕ} {M : Matrix (Fin m) (Fin p) ℝ}
    (hM : Function.Injective M.vecMul) {S_init : Matrix (Fin p) (Fin p) ℝ} (hS : S_init.PosDef)
    {N : Fin m → ℕ} (hN : ∀ j, 0 < N j) {σ : Fin m → ℝ} (hσ : ∀ j, σ j ≠ 0) :
    (wmeUpdatedCov M S_init N σ).PosDef := by
  have hrank : (wmeLinearMatrix M N σ).rank = m := by
    simpa using (Matrix.rank_eq_card_iff_vecMul_injective (wmeLinearMatrix M N σ)).mpr
      (wmeLinearMatrix_vecMul_injective hM hN hσ)
  rw [wmeUpdatedCov_def]; exact posDef_updatedCov hrank hS Matrix.PosDef.one

/-- Exact rank of the asymptotic covariance matrix: `(wmeAsymptoticCov M S_init).rank = p - m`. -/
theorem rank_wmeAsymptoticCov {m p : ℕ} {M : Matrix (Fin m) (Fin p) ℝ}
    (hM : Function.Injective M.vecMul) {S_init : Matrix (Fin p) (Fin p) ℝ} (hS : S_init.PosDef) :
    (wmeAsymptoticCov M S_init).rank = p - m := by
  let G := M * S_init * Mᵀ; let P := S_init * Mᵀ * G⁻¹ * M
  have hG := posDef_gram_of_vecMul_injective hM hS
  have hS_det : IsUnit S_init.det := posDef_det_isUnit hS
  have hrank_cov : (wmeAsymptoticCov M S_init).rank = (1 - P).rank := by
    rw [show wmeAsymptoticCov M S_init = (1 - P) * S_init by
        rw [wmeAsymptoticCov_def, Matrix.sub_mul, Matrix.one_mul],
      Matrix.rank_mul_eq_left_of_isUnit_det S_init (1 - P) hS_det]
  have hker_eq : LinearMap.ker (1 - P).mulVecLin = LinearMap.range (S_init * Mᵀ).mulVecLin := by
    ext x; simp only [LinearMap.mem_ker, LinearMap.mem_range, Matrix.mulVecLin_apply]
    constructor
    · intro hx; rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hx
      refine ⟨(G⁻¹ * M) *ᵥ x, ?_⟩
      calc (S_init * Mᵀ) *ᵥ ((G⁻¹ * M) *ᵥ x)
          = ((S_init * Mᵀ) * (G⁻¹ * M)) *ᵥ x := Matrix.mulVec_mulVec x (S_init * Mᵀ) (G⁻¹ * M)
        _ = P *ᵥ x := by simp only [P, Matrix.mul_assoc]
        _ = x := hx.symm
    · rintro ⟨y, rfl⟩
      rw [Matrix.mulVec_mulVec, show (1 - P) * (S_init * Mᵀ) = 0 by
        rw [Matrix.sub_mul, Matrix.one_mul, show P * (S_init * Mᵀ) = S_init * Mᵀ by
          calc (S_init * Mᵀ * G⁻¹ * M) * (S_init * Mᵀ)
              = S_init * Mᵀ * (G⁻¹ * G) := by simp only [G, Matrix.mul_assoc]
            _ = S_init * Mᵀ := by
                rw [Matrix.nonsing_inv_mul _ (posDef_det_isUnit hG), Matrix.mul_one], sub_self],
        Matrix.zero_mulVec]
  have hSMt_rank : (S_init * Mᵀ).rank = m := by
    rw [Matrix.rank_mul_eq_right_of_isUnit_det S_init Mᵀ hS_det, Matrix.rank_transpose]
    simpa using (Matrix.rank_eq_card_iff_vecMul_injective M).mpr hM
  have hrk := LinearMap.finrank_range_add_finrank_ker (1 - P).mulVecLin
  rw [hker_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrk
  have hfin_range : Module.finrank ℝ (LinearMap.range (1 - P).mulVecLin) = (1 - P).rank := rfl
  have hfin_ker : Module.finrank ℝ (LinearMap.range (S_init * Mᵀ).mulVecLin) =
      (S_init * Mᵀ).rank := rfl
  rw [hfin_range, hfin_ker, hSMt_rank] at hrk; omega

/-- Left-multiplication of `wmeAsymptoticCov` by `M` vanishes:
`M * wmeAsymptoticCov M S_init = 0`. -/
theorem mul_wmeAsymptoticCov {m p : ℕ} {M : Matrix (Fin m) (Fin p) ℝ}
    (hM : Function.Injective M.vecMul) {S_init : Matrix (Fin p) (Fin p) ℝ} (hS : S_init.PosDef) :
    M * wmeAsymptoticCov M S_init = 0 := by
  have hG_inv := Matrix.mul_nonsing_inv _
    (posDef_det_isUnit (posDef_gram_of_vecMul_injective hM hS))
  rw [wmeAsymptoticCov_def, Matrix.mul_sub]
  calc M * S_init - M * (S_init * Mᵀ * (M * S_init * Mᵀ)⁻¹ * M * S_init)
      = M * S_init - ((M * S_init * Mᵀ) * (M * S_init * Mᵀ)⁻¹) * M * S_init := by
        simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hG_inv, Matrix.one_mul, sub_self]

/-- Measurement-space projection of `wmeDecayTerm`:
`M * wmeDecayTerm M S_init N σ * Mᵀ = diag(σ_j^2 / N_j)`. -/
theorem mul_wmeDecayTerm_mul_transpose {m p : ℕ} {M : Matrix (Fin m) (Fin p) ℝ}
    (hM : Function.Injective M.vecMul) {S_init : Matrix (Fin p) (Fin p) ℝ}
    (hS : S_init.PosDef) (N : Fin m → ℕ) (σ : Fin m → ℝ) :
    M * wmeDecayTerm M S_init N σ * Mᵀ = Matrix.diagonal (fun j ↦ (σ j) ^ 2 / (N j : ℝ)) := by
  have hG_det := posDef_det_isUnit (posDef_gram_of_vecMul_injective hM hS)
  rw [wmeDecayTerm_def]
  calc M * ((S_init * Mᵀ * (M * S_init * Mᵀ)⁻¹) *
        Matrix.diagonal (fun j ↦ (σ j) ^ 2 / (N j : ℝ)) *
        ((M * S_init * Mᵀ)⁻¹ * M * S_init)) * Mᵀ
      = ((M * S_init * Mᵀ) * (M * S_init * Mᵀ)⁻¹) *
          Matrix.diagonal (fun j ↦ (σ j) ^ 2 / (N j : ℝ)) *
          ((M * S_init * Mᵀ)⁻¹ * (M * S_init * Mᵀ)) := by simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal (fun j ↦ (σ j) ^ 2 / (N j : ℝ)) := by
        rw [Matrix.mul_nonsing_inv _ hG_det, Matrix.nonsing_inv_mul _ hG_det,
          Matrix.one_mul, Matrix.mul_one]

/-- Exact measurement-space covariance of `wmeUpdatedCov`:
`M * wmeUpdatedCov M S_init N σ * Mᵀ = diag(σ_j^2 / N_j)`. -/
theorem mul_wmeUpdatedCov_mul_transpose {m p : ℕ} {M : Matrix (Fin m) (Fin p) ℝ}
    (hM : Function.Injective M.vecMul) {S_init : Matrix (Fin p) (Fin p) ℝ} (hS : S_init.PosDef)
    {N : Fin m → ℕ} (hN : ∀ j, 0 < N j) {σ : Fin m → ℝ} (hσ : ∀ j, σ j ≠ 0) :
    M * wmeUpdatedCov M S_init N σ * Mᵀ = Matrix.diagonal (fun j ↦ (σ j) ^ 2 / (N j : ℝ)) := by
  rw [wmeUpdatedCov_eq_add hM hS hN hσ, Matrix.mul_add, Matrix.add_mul,
    mul_wmeAsymptoticCov hM hS, Matrix.zero_mul, zero_add,
    mul_wmeDecayTerm_mul_transpose hM hS N σ]

end CovarianceDecomposition

end Papers.arxiv_2212_04587

end

end
