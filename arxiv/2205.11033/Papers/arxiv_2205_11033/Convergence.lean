module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Md Sarowar Morshed, "Augmented Newton
   Method for Optimization: Global Linear Rate and Momentum Interpretation", arXiv:2205.11033
   (v1), https://arxiv.org/abs/2205.11033. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2205_11033.Algorithms
public import Papers.arxiv_2205_11033.GeneralizedLinearModel
public import Papers.arxiv_2205_11033.SpecialCases
public import Papers.arxiv_2205_11033.SpectralBounds

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Global Linear Convergence of Penalty Newton Method (Theorem 1)

This module formalizes under standard Lean axioms the Lyapunov potential sequence, sublevel-set
compactness and positive conditioning bounds, and the global linear convergence rate and iterate
convergence for the Penalty Newton Method (Theorem 1) from Section 4 of Md Sarowar Morshed,
*Augmented Newton Method for Optimization: Global Linear Rate and Momentum Interpretation*
(`arXiv:2205.11033v1`). Theorem 2 (Augmented Newton Method) and Section 4 specializations appear in
`Papers.arxiv-2205.11033.AugmentedConvergence`.

## Main declarations

- `Papers.arxiv_2205_11033.lyapunovSeq`: the Lyapunov potential sequence
  $\mathcal{V}_k(\rho) = f(x_k) - f^* + \frac{L}{2\rho} \|x_k - x_{k-1}\|_G^2$.
- `Papers.arxiv_2205_11033.isCompact_levelSet` and `Papers.arxiv_2205_11033.condConst_pos`:
  compactness of the sublevel set $\mathcal{Q}_\rho$ and strict positivity $\xi > 0$ when
  $\mathbf{H}(x) \succ 0$ is continuous on $\mathcal{Q}_\rho$ in positive dimension `0 < n`.
- `Papers.arxiv_2205_11033.pnmBetaConst`, `Papers.arxiv_2205_11033.pnmRateConst`,
  `Papers.arxiv_2205_11033.pnmIter_sub_optVal_le`,
  `Papers.arxiv_2205_11033.tendsto_pnmIter_optVal`, and
  `Papers.arxiv_2205_11033.tendsto_pnmIter_of_posDef`: global linear suboptimality rate
  $f(x_{k+1}) - f^* \le (1 - \eta)^{k+1}[f(x_0) - f^*]$ and iterate convergence for PNM
  (Theorem 1).

## Source correspondence

- Section 4, Equation (38): `lyapunovSeq`,
  `lyapunovSeq_nonneg`, `sub_optVal_le_lyapunovSeq`,
  `half_mul_div_rho_quadNormSq_le_lyapunovSeq`.
- Section 4, Theorem 1 (`\label{als:an:thm:1}`, Equations (56)–(57) `\label{als:an:56}`):
  `pnmBetaConst`, `pnmRateConst`, `pnmIter_mem_levelSet`,
  `pnmIter_sub_optVal_succ_le`, `pnmIter_sub_optVal_le`, `tendsto_pnmIter_optVal`,
  `tendsto_pnmIter_of_posDef`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_11033

open Filter Topology
open scoped InnerProductSpace Matrix MatrixOrder

/-! ### 1. Lyapunov potential sequence (`lyapunovSeq`) and sublevel compactness -/

/-- The Augmented Newton Lyapunov potential sequence
$\mathcal{V}_k(\rho) = f(x_k) - f^* + \frac{L}{2\rho} \|x_k - x_{k-1}\|_G^2$. -/
noncomputable def lyapunovSeq {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (L ρ : ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) : ℝ :=
  f (x k) - optVal f + (L / (2 * ρ)) * quadNormSq G (x k - x (k - 1))

/-- Definitional unfolding of `lyapunovSeq`. -/
theorem lyapunovSeq_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (L ρ : ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    lyapunovSeq f G L ρ x k =
      f (x k) - optVal f + (L / (2 * ρ)) * quadNormSq G (x k - x (k - 1)) := rfl

/-- Nonnegativity `0 ≤ lyapunovSeq f G L ρ x k` when `Set.range f` is bounded below, `G.PosDef`,
`0 ≤ L`, and `0 < ρ`. -/
theorem lyapunovSeq_nonneg {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : Matrix (Fin n) (Fin n) ℝ} {L ρ : ℝ}
    (hbdd : BddBelow (Set.range f)) (hG : G.PosDef) (hL : 0 ≤ L) (hρ : 0 < ρ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    0 ≤ lyapunovSeq f G L ρ x k := by
  rw [lyapunovSeq_def]
  have hf : 0 ≤ f (x k) - optVal f := sub_nonneg.mpr (optVal_le_of_bddBelow hbdd (x k))
  have hq : 0 ≤ (L / (2 * ρ)) * quadNormSq G (x k - x (k - 1)) :=
    mul_nonneg (div_nonneg hL (by positivity))
      (quadNormSq_nonneg_of_posSemidef hG.posSemidef _)
  linarith

/-- Objective suboptimality gap `f (x k) - optVal f` is bounded above by `lyapunovSeq`. -/
theorem sub_optVal_le_lyapunovSeq {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : Matrix (Fin n) (Fin n) ℝ} {L ρ : ℝ}
    (hG : G.PosDef) (hL : 0 ≤ L) (hρ : 0 < ρ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    f (x k) - optVal f ≤ lyapunovSeq f G L ρ x k := by
  rw [lyapunovSeq_def]
  have hq : 0 ≤ (L / (2 * ρ)) * quadNormSq G (x k - x (k - 1)) :=
    mul_nonneg (div_nonneg hL (by positivity))
      (quadNormSq_nonneg_of_posSemidef hG.posSemidef _)
  linarith

/-- Step kinetic energy `(L / (2 * ρ)) * quadNormSq G (x k - x (k - 1))` is bounded above by
`lyapunovSeq`. -/
theorem half_mul_div_rho_quadNormSq_le_lyapunovSeq {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : Matrix (Fin n) (Fin n) ℝ} {L ρ : ℝ}
    (hbdd : BddBelow (Set.range f))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (L / (2 * ρ)) * quadNormSq G (x k - x (k - 1)) ≤ lyapunovSeq f G L ρ x k := by
  rw [lyapunovSeq_def]
  have hf : 0 ≤ f (x k) - optVal f := sub_nonneg.mpr (optVal_le_of_bddBelow hbdd (x k))
  linarith

/-- Monotonicity `lyapunovSeq f G L ρ x k ≤ lyapunovSeq f G L ρ x 1` implies pair membership
`(x k, x (k - 1)) ∈ levelPairSet f G L ρ (x 1) (x 0)`. -/
theorem mem_levelPairSet_of_lyapunovSeq_le {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : Matrix (Fin n) (Fin n) ℝ} {L ρ : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {k : ℕ}
    (hle : lyapunovSeq f G L ρ x k ≤ lyapunovSeq f G L ρ x 1) :
    (x k, x (k - 1)) ∈ levelPairSet f G L ρ (x 1) (x 0) := by
  rw [lyapunovSeq_def, lyapunovSeq_def] at hle
  rw [mem_levelPairSet_iff]
  dsimp only
  linarith

/-- Compactness of the sublevel set `levelSet f G L ρ x₀ y₀` when `f` is differentiable,
`G.PosDef`, `0 < L`, `0 < ρ`, `f` attains a global minimum, `IsRelSmoothConvexOn` holds on
`levelSet f G L ρ x₀ y₀`, and `hessianMatrix f` is positive definite on `levelSet f G L ρ x₀ y₀`.
-/
theorem isCompact_levelSet {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : Matrix (Fin n) (Fin n) ℝ} {μ L ρ : ℝ} {x₀ y₀ : EuclideanSpace ℝ (Fin n)}
    (hdf : Differentiable ℝ f) (hxStar : ∃ xStar, IsMinOn f Set.univ xStar)
    (hG : G.PosDef) (hL : 0 < L) (hρ : 0 < ρ)
    (hrel : IsRelSmoothConvexOn f (levelSet f G L ρ x₀ y₀) μ L)
    (hHpos : ∀ x ∈ levelSet f G L ρ x₀ y₀, (hessianMatrix f x).PosDef) :
    IsCompact (levelSet f G L ρ x₀ y₀) := by
  let C : ℝ := f x₀ + (L / (2 * ρ)) * quadNormSq G (x₀ - y₀)
  have heq : levelSet f G L ρ x₀ y₀ = {x | f x ≤ C} := by
    ext x; exact mem_levelSet_iff hG hL.le hρ
  have hclosed : IsClosed (levelSet f G L ρ x₀ y₀) := by
    rw [heq]; exact isClosed_le hdf.continuous continuous_const
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact (Set.toFinite (levelSet f G L ρ x₀ y₀)).isCompact
  · obtain ⟨xStar, hxMin⟩ := hxStar
    have hxStar_mem : xStar ∈ levelSet f G L ρ x₀ y₀ := min_mem_levelSet hxMin
    have hg0 : gradient f xStar = 0 := gradient_eq_zero_of_isMinOn hxMin (hdf xStar)
    have hlam_pos : 0 < minEigenvalue (hessianMatrix f xStar) :=
      minEigenvalue_pos_of_posDef (hHpos xStar hxStar_mem) hn
    have hmu_pos : 0 < μ := hrel.mu_pos
    have hden_pos : 0 < (μ / 2) * minEigenvalue (hessianMatrix f xStar) := by positivity
    let R : ℝ :=
      Real.sqrt (max 0 ((C - f xStar) / ((μ / 2) * minEigenvalue (hessianMatrix f xStar))))
    have hbounded : Bornology.IsBounded (levelSet f G L ρ x₀ y₀) := by
      refine isBounded_iff_forall_norm_le.mpr ⟨‖xStar‖ + R, fun x hx ↦ ?_⟩
      have hfx_le : f x ≤ C := by rw [heq] at hx; exact hx
      have hlow := hrel.lower_bound hx hxStar_mem
      rw [hg0, inner_zero_left, add_zero] at hlow
      have hray := minEigenvalue_mul_norm_sq_le (hHpos xStar hxStar_mem).isHermitian (x - xStar)
      have hmul_le : (μ / 2) * (minEigenvalue (hessianMatrix f xStar) * ‖x - xStar‖ ^ 2) ≤
          (μ / 2) * quadNormSq (hessianMatrix f xStar) (x - xStar) :=
        mul_le_mul_of_nonneg_left hray (by positivity)
      have hnorm_sq : ‖x - xStar‖ ^ 2 ≤
          (C - f xStar) / ((μ / 2) * minEigenvalue (hessianMatrix f xStar)) := by
        rw [le_div_iff₀ hden_pos]; linarith
      have hdist_le : ‖x - xStar‖ ≤ R := by
        have h1 : ‖x - xStar‖ ≤ Real.sqrt (‖x - xStar‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm.le
        exact h1.trans (Real.sqrt_le_sqrt (hnorm_sq.trans (le_max_right _ _)))
      calc ‖x‖ = ‖xStar + (x - xStar)‖ := by abel_nf
        _ ≤ ‖xStar‖ + ‖x - xStar‖ := norm_add_le _ _
        _ ≤ ‖xStar‖ + R := by linarith
    exact Metric.isCompact_of_isClosed_isBounded hclosed hbounded

private lemma continuous_quadNormSq_sandwiched_hessian {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (G : Matrix (Fin n) (Fin n) ℝ)
    (hHcont : Continuous (hessianMatrix f)) :
    Continuous fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      quadNormSq ((CFC.sqrt G)⁻¹ * hessianMatrix f p.1 * (CFC.sqrt G)⁻¹) p.2 := by
  have hmat : Continuous fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      (CFC.sqrt G)⁻¹ * hessianMatrix f p.1 * (CFC.sqrt G)⁻¹ :=
    (continuous_const.matrix_mul (hHcont.comp continuous_fst)).matrix_mul continuous_const
  have hclm : Continuous fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
        ((CFC.sqrt G)⁻¹ * hessianMatrix f p.1 * (CFC.sqrt G)⁻¹)) p.2 :=
    Continuous.clm_apply
      ((Matrix.continuous_toEuclideanCLM (ι := Fin n) (𝕜 := ℝ)).comp hmat) continuous_snd
  simpa only [quadNormSq_def, Matrix.toEuclideanCLM_apply] using continuous_snd.inner hclm

/-- Strict positivity `0 < condConst f G L ρ x₀ y₀` in positive dimension `0 < n` whenever
`levelSet f G L ρ x₀ y₀` is compact and `hessianMatrix f` is continuous and positive definite on
`levelSet f G L ρ x₀ y₀`. -/
theorem condConst_pos {n : ℕ} (hn : 0 < n) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : Matrix (Fin n) (Fin n) ℝ} {L ρ : ℝ} {x₀ y₀ : EuclideanSpace ℝ (Fin n)}
    (hcomp : IsCompact (levelSet f G L ρ x₀ y₀))
    (hHcont : Continuous (hessianMatrix f))
    (hHpos : ∀ x ∈ levelSet f G L ρ x₀ y₀, (hessianMatrix f x).PosDef)
    (hG : G.PosDef) (hρ : 0 < ρ) :
    0 < condConst f G L ρ x₀ y₀ := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := inferInstance
  let R := (CFC.sqrt G)⁻¹
  have hR_unit : IsUnit R := (posDef_cfcSqrt_of_posDef hG).inv.isUnit
  have hRt : Rᵀ = R := transpose_inv_cfcSqrt_of_posDef hG
  let Kprod := levelSet f G L ρ x₀ y₀ ×ˢ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
  have hKprod_comp : IsCompact Kprod := hcomp.prod (isCompact_sphere 0 1)
  obtain ⟨u₀, hu₀⟩ :=
    (NormedSpace.sphere_nonempty (x := (0 : EuclideanSpace ℝ (Fin n)))).mpr zero_le_one
  have hKprod_ne : Kprod.Nonempty := ⟨(x₀, u₀), ⟨self_mem_levelSet f G L ρ x₀ y₀, hu₀⟩⟩
  let φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ :=
    fun p ↦ quadNormSq (R * hessianMatrix f p.1 * R) p.2
  obtain ⟨pMin, hpMin_mem, hpMin_least⟩ :=
    hKprod_comp.exists_isMinOn hKprod_ne
      (continuous_quadNormSq_sandwiched_hessian G hHcont).continuousOn
  let δ : ℝ := φ pMin
  have hS_pd : ∀ x ∈ levelSet f G L ρ x₀ y₀, (R * hessianMatrix f x * R).PosDef := by
    intro x hx
    have hcongr : Rᵀ * hessianMatrix f x * R = R * hessianMatrix f x * R := by rw [hRt]
    rw [← hcongr]
    exact posDef_transpose_mul_mul_of_isUnit (hHpos x hx) hR_unit
  have hδ_pos : 0 < δ := by
    have hu_ne : pMin.2 ≠ 0 := by
      have hu1 : ‖pMin.2‖ = 1 := by simpa using hpMin_mem.2
      exact norm_ne_zero_iff.mp (by rw [hu1]; exact one_ne_zero)
    exact quadNormSq_pos_of_posDef (hS_pd pMin.1 hpMin_mem.1) hu_ne
  let c₀ : ℝ := (ρ * δ) / (1 + ρ * δ)
  have hc₀_pos : 0 < c₀ := div_pos (mul_pos hρ hδ_pos) (by linarith [mul_pos hρ hδ_pos])
  have hle : c₀ ≤ condConst f G L ρ x₀ y₀ := by
    rw [condConst_def]
    refine le_csInf ⟨condConstAt f G ρ x₀, ⟨x₀, self_mem_levelSet _ _ _ _ _ _, rfl⟩⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    have hSx_pd : (R * hessianMatrix f x * R).PosDef := hS_pd x hx
    have hmin_ge : δ ≤ minPosEigenvalue (R * hessianMatrix f x * R) := by
      rw [minPosEigenvalue_eq_minEigenvalue_of_posDef hSx_pd]
      have hmem := minEigenvalue_mem_spectrum hSx_pd.isHermitian hn
      rw [hSx_pd.isHermitian.spectrum_real_eq_range_eigenvalues] at hmem
      obtain ⟨i, hi⟩ := hmem
      let u := hSx_pd.isHermitian.eigenvectorBasis i
      have hu_norm : ‖u‖ = 1 := hSx_pd.isHermitian.eigenvectorBasis.norm_eq_one i
      have hu_sph : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by simp [hu_norm]
      have hφ_u : φ (x, u) = minEigenvalue (R * hessianMatrix f x * R) := by
        dsimp only [φ]
        rw [quadNormSq_def, ← hi]
        have h1 := hSx_pd.isHermitian.inner_toEuclideanLin_sum_smul_eigenvectorBasis
          (fun j ↦ if j = i then (1 : ℝ) else 0)
        simpa [u] using h1
      rw [← hφ_u]
      exact hpMin_least ⟨hx, hu_sph⟩
    rw [condConstAt_eq_div_minPosEigenvalue (hHpos x hx).posSemidef hG hρ]
    change c₀ ≤ (ρ * minPosEigenvalue (R * hessianMatrix f x * R)) /
      (1 + ρ * minPosEigenvalue (R * hessianMatrix f x * R))
    dsimp only [c₀]
    have hden2 : 0 < 1 + ρ * minPosEigenvalue (R * hessianMatrix f x * R) := by
      have : 0 ≤ ρ * minPosEigenvalue (R * hessianMatrix f x * R) :=
        mul_nonneg hρ.le (minPosEigenvalue_nonneg _)
      linarith
    rw [div_le_div_iff₀ (by linarith [mul_pos hρ hδ_pos]) hden2]
    nlinarith
  exact hc₀_pos.trans_le hle

/-! ### 2. Global linear convergence of Penalty Newton Method (Theorem 1) -/

/-- Uniform metric-sandwich eigenvalue constant
$\beta = \inf_{x \in \mathcal{Q}_\rho} \lambda_{\min}(\mathbf{K}^{1/2}(x) G \mathbf{K}^{1/2}(x))$
appearing in the Penalty Newton linear convergence rate (Theorem 1). -/
noncomputable def pnmBetaConst {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (L ρ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sInf ((fun x : EuclideanSpace ℝ (Fin n) ↦
    minEigenvalue (CFC.sqrt (regInvMatrix f G ρ x) * G * CFC.sqrt (regInvMatrix f G ρ x))) ''
    levelSet f G L ρ x₀ x₀)

/-- Definitional unfolding of `pnmBetaConst`. -/
theorem pnmBetaConst_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (L ρ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    pnmBetaConst f G L ρ x₀ =
      sInf ((fun x : EuclideanSpace ℝ (Fin n) ↦
        minEigenvalue (CFC.sqrt (regInvMatrix f G ρ x) * G * CFC.sqrt (regInvMatrix f G ρ x))) ''
        levelSet f G L ρ x₀ x₀) := rfl

/-- Linear contraction factor $\eta = \frac{\mu \xi (\beta + \rho)}{\rho L}$ of the Penalty
Newton Method (Theorem 1). -/
noncomputable def pnmRateConst {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (μ L ρ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (μ * condConst f G L ρ x₀ x₀ * (pnmBetaConst f G L ρ x₀ + ρ)) / (ρ * L)

/-- Definitional unfolding of `pnmRateConst`. -/
theorem pnmRateConst_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (μ L ρ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    pnmRateConst f G μ L ρ x₀ =
      (μ * condConst f G L ρ x₀ x₀ * (pnmBetaConst f G L ρ x₀ + ρ)) / (ρ * L) := rfl

/-- Nonnegativity `0 ≤ pnmBetaConst f G L ρ x₀` when `hessianMatrix f` is positive semidefinite on
`levelSet f G L ρ x₀ x₀`, `G.PosDef`, and `0 < ρ`. -/
theorem pnmBetaConst_nonneg {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : Matrix (Fin n) (Fin n) ℝ} {L ρ : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hH : ∀ z ∈ levelSet f G L ρ x₀ x₀, (hessianMatrix f z).PosSemidef)
    (hG : G.PosDef) (hρ : 0 < ρ) :
    0 ≤ pnmBetaConst f G L ρ x₀ := by
  rw [pnmBetaConst_def]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨z, hz, rfl⟩
  exact minEigenvalue_nonneg_of_posSemidef
    (posDef_sqrt_regInvMatrix_mul_mul_sqrt (hH z hz) hG hρ).posSemidef

/-- For any `x ∈ levelSet f G L ρ x₀ x₀`, `pnmBetaConst f G L ρ x₀` bounds
`minEigenvalue (CFC.sqrt (regInvMatrix f G ρ x) * G * CFC.sqrt (regInvMatrix f G ρ x))` from
below. -/
theorem pnmBetaConst_le_minEigenvalue {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : Matrix (Fin n) (Fin n) ℝ} {L ρ : ℝ} {x₀ x : EuclideanSpace ℝ (Fin n)}
    (hH : ∀ z ∈ levelSet f G L ρ x₀ x₀, (hessianMatrix f z).PosSemidef)
    (hG : G.PosDef) (hρ : 0 < ρ) (hx : x ∈ levelSet f G L ρ x₀ x₀) :
    pnmBetaConst f G L ρ x₀ ≤
      minEigenvalue (CFC.sqrt (regInvMatrix f G ρ x) * G * CFC.sqrt (regInvMatrix f G ρ x)) := by
  rw [pnmBetaConst_def]
  refine csInf_le ⟨0, ?_⟩ ⟨x, hx, rfl⟩
  rintro _ ⟨z, hz, rfl⟩
  exact minEigenvalue_nonneg_of_posSemidef
    (posDef_sqrt_regInvMatrix_mul_mul_sqrt (hH z hz) hG hρ).posSemidef

/-- Upper bound `pnmBetaConst f G L ρ x₀ ≤ ρ` from the pencil identity
$\rho^{-1}\mathbf{K}(x)^{1/2} G \mathbf{K}(x)^{1/2} + \mathbf{K}(x)^{1/2}\mathbf{H}(x)
\mathbf{K}(x)^{1/2} = I$. -/
theorem pnmBetaConst_le_rho {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : Matrix (Fin n) (Fin n) ℝ} {L ρ : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hH : ∀ z ∈ levelSet f G L ρ x₀ x₀, (hessianMatrix f z).PosSemidef)
    (hG : G.PosDef) (hρ : 0 < ρ) :
    pnmBetaConst f G L ρ x₀ ≤ ρ := by
  have hx₀ := self_mem_levelSet f G L ρ x₀ x₀
  refine (pnmBetaConst_le_minEigenvalue hH hG hρ hx₀).trans ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hemp : spectrum ℝ
        (CFC.sqrt (regInvMatrix f G ρ x₀) * G * CFC.sqrt (regInvMatrix f G ρ x₀)) = ∅ := by
      ext μ; simp only [spectrum.mem_iff, Set.mem_empty_iff_false, iff_false, not_not]
      exact isUnit_of_subsingleton _
    rw [minEigenvalue_def, hemp, Real.sInf_empty]; exact hρ.le
  · let M := CFC.sqrt (regInvMatrix f G ρ x₀) * G * CFC.sqrt (regInvMatrix f G ρ x₀)
    have hM_pd := posDef_sqrt_regInvMatrix_mul_mul_sqrt (hH x₀ hx₀) hG hρ
    have hM_herm : M.IsHermitian := hM_pd.isHermitian
    have hmem := minEigenvalue_mem_spectrum hM_herm hn
    rw [hM_herm.spectrum_real_eq_range_eigenvalues] at hmem
    obtain ⟨i, hi⟩ := hmem
    let u := hM_herm.eigenvectorBasis i
    have hu_norm : ‖u‖ = 1 := hM_herm.eigenvectorBasis.norm_eq_one i
    have hu_sq : ‖u‖ ^ 2 = 1 := by rw [hu_norm]; norm_num
    have hM_quad : quadNormSq M u = minEigenvalue M := by
      rw [quadNormSq_def, ← hi]
      have h1 := hM_herm.inner_toEuclideanLin_sum_smul_eigenvectorBasis
        (fun j ↦ if j = i then (1 : ℝ) else 0)
      simpa [u] using h1
    have hpencil := congrArg (fun A : Matrix (Fin n) (Fin n) ℝ ↦ quadNormSq A u)
      (inv_smul_sqrt_regInvMatrix_mul_add_hessian (hH x₀ hx₀) hG hρ)
    rw [quadNormSq_add_left, quadNormSq_smul_left, quadNormSq_one, hu_sq, hM_quad] at hpencil
    have hH_psd : (CFC.sqrt (regInvMatrix f G ρ x₀) * hessianMatrix f x₀ *
        CFC.sqrt (regInvMatrix f G ρ x₀)).PosSemidef := by
      have hR : (CFC.sqrt (regInvMatrix f G ρ x₀))ᴴ = CFC.sqrt (regInvMatrix f G ρ x₀) :=
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.eq
      conv => enter [1, 2]; rw [← hR]
      exact (hH x₀ hx₀).mul_mul_conjTranspose_same _
    have hH_nn : 0 ≤ quadNormSq (CFC.sqrt (regInvMatrix f G ρ x₀) * hessianMatrix f x₀ *
        CFC.sqrt (regInvMatrix f G ρ x₀)) u := quadNormSq_nonneg_of_posSemidef hH_psd u
    have hinv_le : ρ⁻¹ * minEigenvalue M ≤ 1 := by linarith
    calc minEigenvalue M = ρ * (ρ⁻¹ * minEigenvalue M) := by
          rw [← mul_assoc, mul_inv_cancel₀ hρ.ne', one_mul]
      _ ≤ ρ * 1 := mul_le_mul_of_nonneg_left hinv_le hρ.le
      _ = ρ := mul_one ρ

/-- Bounds `0 ≤ pnmRateConst f G μ L ρ x₀` and `pnmRateConst f G μ L ρ x₀ < 1`. -/
theorem pnmRateConst_nonneg_and_lt_one {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : Matrix (Fin n) (Fin n) ℝ} {μ L ρ : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hH : ∀ z ∈ levelSet f G L ρ x₀ x₀, (hessianMatrix f z).PosSemidef)
    (hG : G.PosDef) (hμ : 0 < μ) (hμL : μ ≤ L) (hρ : 0 < ρ) :
    0 ≤ pnmRateConst f G μ L ρ x₀ ∧ pnmRateConst f G μ L ρ x₀ < 1 := by
  have hL : 0 < L := hμ.trans_le hμL
  have hxi_nn := condConst_nonneg hH hG hρ
  have hxi_lt := condConst_lt_one hH hG hρ
  have hbeta_nn := pnmBetaConst_nonneg hH hG hρ
  have hbeta_le := pnmBetaConst_le_rho hH hG hρ
  rw [pnmRateConst_def]
  refine ⟨by positivity, ?_⟩
  rw [div_lt_one (by positivity)]
  have hx₀ := self_mem_levelSet f G L ρ x₀ x₀
  have hbeta_sharp : pnmBetaConst f G L ρ x₀ ≤ ρ * (1 - condConst f G L ρ x₀ x₀) := by
    by_cases hxi0 : condConst f G L ρ x₀ x₀ = 0
    · rw [hxi0, sub_zero, mul_one]; exact hbeta_le
    · have hxi_pos : 0 < condConst f G L ρ x₀ x₀ := lt_of_le_of_ne hxi_nn (Ne.symm hxi0)
      refine (pnmBetaConst_le_minEigenvalue hH hG hρ hx₀).trans ?_
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · have hemp : spectrum ℝ
            (CFC.sqrt (regInvMatrix f G ρ x₀) * G * CFC.sqrt (regInvMatrix f G ρ x₀)) = ∅ := by
          ext μ; simp only [spectrum.mem_iff, Set.mem_empty_iff_false, iff_false, not_not]
          exact isUnit_of_subsingleton _
        rw [minEigenvalue_def, hemp, Real.sInf_empty]; nlinarith
      · have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
        let R := CFC.sqrt (regInvMatrix f G ρ x₀)
        let S_H := CFC.sqrt (hessianMatrix f x₀)
        let M := R * G * R
        let B := R * hessianMatrix f x₀ * R
        have hM_pd := posDef_sqrt_regInvMatrix_mul_mul_sqrt (hH x₀ hx₀) hG hρ
        have hM_herm : M.IsHermitian := hM_pd.isHermitian
        have hB_psd : B.PosSemidef := by
          have hRt : Rᴴ = R :=
            (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.eq
          dsimp only [B]; conv => enter [1, 2]; rw [← hRt]
          exact (hH x₀ hx₀).mul_mul_conjTranspose_same _
        have hB_herm : B.IsHermitian := hB_psd.isHermitian
        have hRR : R * R = regInvMatrix f G ρ x₀ :=
          CFC.sqrt_mul_sqrt_self _ (posSemidef_regInvMatrix hG hρ (hH x₀ hx₀)).nonneg
        have hS_H : S_H * S_H = hessianMatrix f x₀ := CFC.sqrt_mul_sqrt_self _ (hH x₀ hx₀).nonneg
        have hchar :
            (S_H * regInvMatrix f G ρ x₀ * S_H).charpoly = B.charpoly := by
          have h1 : S_H * regInvMatrix f G ρ x₀ * S_H = (S_H * R) * (R * S_H) := by
            rw [← hRR]; simp only [Matrix.mul_assoc]
          have h2 : B = (R * S_H) * (S_H * R) := by
            dsimp only [B]; rw [← hS_H]; simp only [Matrix.mul_assoc]
          rw [h1, h2]
          exact Matrix.charpoly_mul_comm (S_H * R) (R * S_H)
        have hspec_eq :
            spectrum ℝ (S_H * regInvMatrix f G ρ x₀ * S_H) = spectrum ℝ B := by
          let hA_herm :=
            (posSemidef_sqrt_hessianMatrix_mul_regInvMatrix (hH x₀ hx₀) hG hρ).isHermitian
          have heig : hA_herm.eigenvalues = hB_herm.eigenvalues :=
            (hA_herm.eigenvalues_eq_eigenvalues_iff hB_herm).mpr hchar
          rw [hA_herm.spectrum_real_eq_range_eigenvalues,
            hB_herm.spectrum_real_eq_range_eigenvalues, heig]
        have hminPos_B : minPosEigenvalue B = condConstAt f G ρ x₀ := by
          rw [condConstAt_eq_minPosEigenvalue (hH x₀ hx₀) hG hρ,
            minPosEigenvalue_def, minPosEigenvalue_def, hspec_eq]
        have hminPos_B_pos : 0 < minPosEigenvalue B := by
          rw [hminPos_B]; exact hxi_pos.trans_le (condConst_le_condConstAt hH hG hρ hx₀)
        have hpos_ne : {c ∈ spectrum ℝ B | 0 < c}.Nonempty := by
          by_contra hemp
          rw [Set.not_nonempty_iff_eq_empty] at hemp
          rw [minPosEigenvalue_def, hemp, Real.sInf_empty] at hminPos_B_pos
          exact lt_irrefl 0 hminPos_B_pos
        obtain ⟨μ₀, hμ₀_spec, hμ₀_pos⟩ := hpos_ne
        rw [hB_herm.spectrum_real_eq_range_eigenvalues] at hμ₀_spec
        obtain ⟨i₀, rfl⟩ := hμ₀_spec
        let v₀ := hB_herm.eigenvectorBasis i₀
        have hv₀_norm : ‖v₀‖ = 1 := hB_herm.eigenvectorBasis.norm_eq_one i₀
        have hv₀_sq : ‖v₀‖ ^ 2 = 1 := by rw [hv₀_norm]; norm_num
        have hBv₀ : quadNormSq B v₀ = hB_herm.eigenvalues i₀ := by
          rw [quadNormSq_def]
          have h1 := hB_herm.inner_toEuclideanLin_sum_smul_eigenvectorBasis
            (fun j ↦ if j = i₀ then (1 : ℝ) else 0)
          simpa [v₀] using h1
        have hpencil_v₀ := congrArg (fun A : Matrix (Fin n) (Fin n) ℝ ↦ quadNormSq A v₀)
          (inv_smul_sqrt_regInvMatrix_mul_add_hessian (hH x₀ hx₀) hG hρ)
        rw [quadNormSq_add_left, quadNormSq_smul_left, quadNormSq_one, hv₀_sq, hBv₀] at hpencil_v₀
        have hMv₀ : minEigenvalue M ≤ quadNormSq M v₀ := by
          have hray := minEigenvalue_mul_norm_sq_le hM_herm v₀
          rwa [hv₀_sq, mul_one] at hray
        have hmem := minEigenvalue_mem_spectrum hM_herm hn
        rw [hM_herm.spectrum_real_eq_range_eigenvalues] at hmem
        obtain ⟨i, hi⟩ := hmem
        let u := hM_herm.eigenvectorBasis i
        have hu_norm : ‖u‖ = 1 := hM_herm.eigenvectorBasis.norm_eq_one i
        have hu_sq : ‖u‖ ^ 2 = 1 := by rw [hu_norm]; norm_num
        have hM_quad : quadNormSq M u = minEigenvalue M := by
          rw [quadNormSq_def, ← hi]
          have h1 := hM_herm.inner_toEuclideanLin_sum_smul_eigenvectorBasis
            (fun j ↦ if j = i then (1 : ℝ) else 0)
          simpa [u] using h1
        have hpencil := congrArg (fun A : Matrix (Fin n) (Fin n) ℝ ↦ quadNormSq A u)
          (inv_smul_sqrt_regInvMatrix_mul_add_hessian (hH x₀ hx₀) hG hρ)
        rw [quadNormSq_add_left, quadNormSq_smul_left, quadNormSq_one, hu_sq, hM_quad] at hpencil
        have hBu_eq : quadNormSq B u = 1 - ρ⁻¹ * minEigenvalue M := by
          dsimp only [B, R]; linarith
        have hBu_pos : 0 < 1 - ρ⁻¹ * minEigenvalue M := by
          have : ρ⁻¹ * minEigenvalue M ≤ ρ⁻¹ * quadNormSq M v₀ :=
            mul_le_mul_of_nonneg_left hMv₀ (inv_nonneg.mpr hρ.le)
          linarith
        have hspec_val : 1 - ρ⁻¹ * minEigenvalue M ∈ spectrum ℝ B := by
          rw [spectrum.mem_iff]
          intro hunit
          have hB_eq : B = (1 : Matrix (Fin n) (Fin n) ℝ) - ρ⁻¹ • M := by
            have hp := inv_smul_sqrt_regInvMatrix_mul_add_hessian (hH x₀ hx₀) hG hρ
            exact eq_sub_of_add_eq' hp
          have hu_vec :
              (B - (1 - ρ⁻¹ * minEigenvalue M) • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin u =
                0 := by
            have hMu : M.toEuclideanLin u = minEigenvalue M • u := by
              rw [← hi]
              exact hM_herm.toEuclideanLin_eigenvectorBasis i
            rw [hB_eq, Matrix.toEuclideanLin, map_sub, map_sub, map_smul, map_smul,
              Matrix.toLpLin_one, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.id_apply,
              LinearMap.smul_apply, LinearMap.smul_apply]
            change (u - ρ⁻¹ • M.toEuclideanLin u) - (1 - ρ⁻¹ * minEigenvalue M) • u = 0
            rw [hMu, smul_smul]
            module
          have hzero : u = 0 := by
            let Cmat := algebraMap ℝ (Matrix (Fin n) (Fin n) ℝ) (1 - ρ⁻¹ * minEigenvalue M) - B
            have hCu : Cmat.toEuclideanLin u = 0 := by
              have hneg :
                  Cmat = -(B - (1 - ρ⁻¹ * minEigenvalue M) • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
                dsimp only [Cmat]
                rw [Algebra.algebraMap_eq_smul_one]
                abel
              rw [hneg, Matrix.toEuclideanLin, map_neg, LinearMap.neg_apply]
              change -((B - (1 - ρ⁻¹ * minEigenvalue M) •
                (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin u) = 0
              rw [hu_vec, neg_zero]
            have hCdet : IsUnit Cmat.det := (Matrix.isUnit_iff_isUnit_det Cmat).mp hunit
            have h1 : (Cmat⁻¹ * Cmat).toEuclideanLin u = 0 := by
              simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply,
                hCu, map_zero]
            rwa [Cmat.nonsing_inv_mul hCdet, Matrix.toEuclideanLin, Matrix.toLpLin_one,
              LinearMap.id_apply] at h1
          rw [hzero, norm_zero] at hu_norm; norm_num at hu_norm
        have hxi_le_val : condConst f G L ρ x₀ x₀ ≤ 1 - ρ⁻¹ * minEigenvalue M := by
          refine (condConst_le_condConstAt hH hG hρ hx₀).trans ?_
          rw [← hminPos_B, minPosEigenvalue_def]
          exact csInf_le ⟨0, fun _ h ↦ h.2.le⟩ ⟨hspec_val, hBu_pos⟩
        have hmul_ρ := mul_le_mul_of_nonneg_left hxi_le_val hρ.le
        have hsimp : ρ * (1 - ρ⁻¹ * minEigenvalue M) = ρ - minEigenvalue M := by
          field_simp [hρ.ne']
        linarith
  have hbp : pnmBetaConst f G L ρ x₀ + ρ ≤ ρ * (2 - condConst f G L ρ x₀ x₀) := by linarith
  have hstep1 : μ * condConst f G L ρ x₀ x₀ * (pnmBetaConst f G L ρ x₀ + ρ) ≤
      L * condConst f G L ρ x₀ x₀ * (ρ * (2 - condConst f G L ρ x₀ x₀)) := by
    have h1 : μ * condConst f G L ρ x₀ x₀ ≤ L * condConst f G L ρ x₀ x₀ :=
      mul_le_mul_of_nonneg_right hμL hxi_nn
    have h2 : 0 ≤ L * condConst f G L ρ x₀ x₀ := by positivity
    have h3 : 0 ≤ pnmBetaConst f G L ρ x₀ + ρ := by positivity
    nlinarith
  have hxi_sq : 0 < (1 - condConst f G L ρ x₀ x₀) ^ 2 := sq_pos_of_pos (sub_pos.mpr hxi_lt)
  have hrhoL : 0 < ρ * L := mul_pos hρ hL
  have hident : L * condConst f G L ρ x₀ x₀ * (ρ * (2 - condConst f G L ρ x₀ x₀)) =
      ρ * L - (ρ * L) * (1 - condConst f G L ρ x₀ x₀) ^ 2 := by ring
  have hprod_pos : 0 < (ρ * L) * (1 - condConst f G L ρ x₀ x₀) ^ 2 := mul_pos hrhoL hxi_sq
  linarith

private lemma pnmStep_segment_bound {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : Matrix (Fin n) (Fin n) ℝ} {μ L ρ : ℝ} {x₀ x_k : EuclideanSpace ℝ (Fin n)}
    (hH : (hessianMatrix f x_k).PosSemidef) (hG : G.PosDef) (hρ : 0 < ρ)
    (hrel : IsRelSmoothConvexOn f (levelSet f G L ρ x₀ x₀) μ L)
    (hx_k : x_k ∈ levelSet f G L ρ x₀ x₀) {t : ℝ}
    (hxt : x_k + t • (pnmStep f G L ρ x_k - x_k) ∈ levelSet f G L ρ x₀ x₀) :
    f (x_k + t • (pnmStep f G L ρ x_k - x_k)) ≤
      f x_k - (t * (2 - t) / (2 * L)) * quadNormSq (regInvMatrix f G ρ x_k) (gradient f x_k) -
        (t ^ 2 / (2 * ρ * L)) *
          quadNormSq (regInvMatrix f G ρ x_k * G * regInvMatrix f G ρ x_k) (gradient f x_k) := by
  have hL : 0 < L := hrel.L_pos
  have hup := hrel.upper_bound hxt hx_k
  rw [add_sub_cancel_left] at hup
  rw [pnmStep_sub_self] at hup ⊢
  rw [real_inner_smul_right, inner_neg_right, real_inner_smul_right,
    quadNormSq_smul_right, quadNormSq_neg, quadNormSq_smul_right] at hup
  have hK_symm := (isHermitian_regInvMatrix hG hρ hH).eq
  have hKt : (regInvMatrix f G ρ x_k)ᵀ = regInvMatrix f G ρ x_k := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hK_symm]
  have hKHK : quadNormSq (hessianMatrix f x_k)
      ((regInvMatrix f G ρ x_k).toEuclideanLin (gradient f x_k)) =
      quadNormSq (regInvMatrix f G ρ x_k) (gradient f x_k) -
        ρ⁻¹ * quadNormSq (regInvMatrix f G ρ x_k * G * regInvMatrix f G ρ x_k)
          (gradient f x_k) := by
    rw [quadNormSq_toEuclideanLin, hKt,
      regInvMatrix_mul_hessianMatrix_mul_regInvMatrix hH hG hρ, quadNormSq_sub_left,
      quadNormSq_smul_left]
  rw [hKHK] at hup
  have hin : ⟪gradient f x_k, (regInvMatrix f G ρ x_k).toEuclideanLin (gradient f x_k)⟫_ℝ =
      quadNormSq (regInvMatrix f G ρ x_k) (gradient f x_k) := rfl
  rw [hin] at hup
  have hL0 : L ≠ 0 := hL.ne'
  have hρ0 : ρ ≠ 0 := hρ.ne'
  have halg : f x_k + t * -(L⁻¹ * quadNormSq (regInvMatrix f G ρ x_k) (gradient f x_k)) +
      (L / 2) * (t ^ 2 * ((L⁻¹) ^ 2 *
        (quadNormSq (regInvMatrix f G ρ x_k) (gradient f x_k) -
          ρ⁻¹ * quadNormSq (regInvMatrix f G ρ x_k * G * regInvMatrix f G ρ x_k)
            (gradient f x_k)))) =
      f x_k - (t * (2 - t) / (2 * L)) * quadNormSq (regInvMatrix f G ρ x_k) (gradient f x_k) -
        (t ^ 2 / (2 * ρ * L)) *
          quadNormSq (regInvMatrix f G ρ x_k * G * regInvMatrix f G ρ x_k) (gradient f x_k) := by
    field_simp [hL0, hρ0]; ring
  linarith

/-- Single-step level-set invariance and suboptimality contraction (Equation (57)) for `pnmStep`.
-/
theorem pnmStep_mem_levelSet_and_sub_optVal_le {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : Matrix (Fin n) (Fin n) ℝ} {μ L ρ : ℝ} {x₀ x_k : EuclideanSpace ℝ (Fin n)}
    (hconv : ConvexOn ℝ Set.univ f) (hdf : Differentiable ℝ f)
    (hdg : Differentiable ℝ (gradient f)) (hxStar : ∃ xStar, IsMinOn f Set.univ xStar)
    (hG : G.PosDef) (hρ : 0 < ρ)
    (hrel : IsRelSmoothConvexOn f (levelSet f G L ρ x₀ x₀) μ L)
    (hrange : IsGradInHessianRange f) (hx_k : x_k ∈ levelSet f G L ρ x₀ x₀) :
    pnmStep f G L ρ x_k ∈ levelSet f G L ρ x₀ x₀ ∧
      f (pnmStep f G L ρ x_k) - optVal f ≤
        (1 - pnmRateConst f G μ L ρ x₀) * (f x_k - optVal f) := by
  have hL : 0 < L := hrel.L_pos
  have hH_all : ∀ z ∈ levelSet f G L ρ x₀ x₀, (hessianMatrix f z).PosSemidef :=
    fun z _ ↦ posSemidef_hessianMatrix hconv hdf (hdg z)
  have hH : (hessianMatrix f x_k).PosSemidef := hH_all x_k hx_k
  let d := pnmStep f G L ρ x_k - x_k
  have hx1_mem : pnmStep f G L ρ x_k ∈ levelSet f G L ρ x₀ x₀ := by
    by_contra hnot
    have hfx_le : f x_k ≤ f x₀ := by
      simpa [mem_levelSet_iff hG hL.le hρ] using hx_k
    have hfx1_gt : f x₀ < f (pnmStep f G L ρ x_k) := by
      rw [mem_levelSet_iff hG hL.le hρ] at hnot
      simp only [sub_self, quadNormSq_zero_right, mul_zero, add_zero] at hnot
      exact not_le.mp hnot
    let ψ : ℝ → ℝ := fun t ↦ f (x_k + t • d)
    have hψ_cont : Continuous ψ :=
      hdf.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
    let S : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | ψ t ≤ f x₀}
    have hS_ne : S.Nonempty := ⟨0, ⟨⟨le_rfl, zero_le_one⟩, by simpa [ψ] using hfx_le⟩⟩
    have hS_bdd : BddAbove S := ⟨1, fun _ ht ↦ ht.1.2⟩
    let tStar : ℝ := sSup S
    have htStar_le1 : tStar ≤ 1 := csSup_le hS_ne fun _ ht ↦ ht.1.2
    have hS_closed : IsClosed S :=
      isClosed_Icc.inter (isClosed_le hψ_cont continuous_const)
    have htStar_mem : tStar ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
    have htStar_lt1 : tStar < 1 := by
      refine lt_of_le_of_ne htStar_le1 fun heq ↦ ?_
      have h1 := htStar_mem.2
      rw [heq] at h1
      have hψ1 : ψ 1 = f (pnmStep f G L ρ x_k) := by
        simp only [ψ, d, one_smul, add_sub_cancel]
      linarith
    have hxtStar_mem : x_k + tStar • d ∈ levelSet f G L ρ x₀ x₀ := by
      rw [mem_levelSet_iff hG hL.le hρ]
      simp only [sub_self, quadNormSq_zero_right, mul_zero, add_zero]
      exact htStar_mem.2
    have hseg := pnmStep_segment_bound hH hG hρ hrel hx_k hxtStar_mem
    have hKGK_psd : (regInvMatrix f G ρ x_k * G * regInvMatrix f G ρ x_k).PosSemidef := by
      have hKt : (regInvMatrix f G ρ x_k)ᴴ = regInvMatrix f G ρ x_k :=
        (isHermitian_regInvMatrix hG hρ hH).eq
      conv => enter [1, 2]; rw [← hKt]
      exact hG.posSemidef.mul_mul_conjTranspose_same _
    by_cases hg0 : gradient f x_k = 0
    · have hd0 : d = 0 := by simp [d, pnmStep_sub_self, hg0]
      have hx1_eq : pnmStep f G L ρ x_k = x_k := sub_eq_zero.mp hd0
      rw [hx1_eq] at hfx1_gt
      linarith
    · have hqK_pos : 0 < quadNormSq (regInvMatrix f G ρ x_k) (gradient f x_k) :=
        quadNormSq_pos_of_posDef (posDef_regInvMatrix hG hρ hH) hg0
      by_cases ht0 : tStar = 0
      · have hderiv0 : HasDerivAt ψ
            (-(L⁻¹ * quadNormSq (regInvMatrix f G ρ x_k) (gradient f x_k))) 0 := by
          have hline : HasDerivAt (fun s : ℝ ↦ x_k + s • d) d 0 :=
            (((hasDerivAt_id (0 : ℝ)).smul_const d).const_add x_k).congr_deriv (one_smul ℝ d)
          have hfd :=
            (hdf (x_k + (0 : ℝ) • d)).hasGradientAt.hasFDerivAt.comp_hasDerivAt 0 hline
          simp only [zero_smul, add_zero, InnerProductSpace.toDual_apply_apply] at hfd
          refine hfd.congr_deriv ?_
          simp only [d, pnmStep_sub_self, inner_neg_right, real_inner_smul_right, quadNormSq_def]
        have hneg : -(L⁻¹ * quadNormSq (regInvMatrix f G ρ x_k) (gradient f x_k)) < 0 := by
          have : 0 < L⁻¹ * quadNormSq (regInvMatrix f G ρ x_k) (gradient f x_k) := by positivity
          linarith
        have hloc : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
            t⁻¹ * (ψ t - ψ 0) < 0 := by
          simpa using (HasDerivAt.tendsto_slope_zero_right hderiv0).eventually (gt_mem_nhds hneg)
        obtain ⟨t₁, ⟨ht₁_pos, ht₁_lt1⟩, ht₁_quot⟩ :=
          (Filter.Eventually.and (Ioo_mem_nhdsGT zero_lt_one) hloc).exists
        have hψt₁_lt : ψ t₁ < ψ 0 := by
          rw [inv_mul_eq_div, div_lt_iff₀ ht₁_pos] at ht₁_quot; linarith
        have ht₁_mem : t₁ ∈ S :=
          ⟨⟨ht₁_pos.le, ht₁_lt1.le⟩, hψt₁_lt.le.trans (by simpa [ψ] using hfx_le)⟩
        linarith [le_csSup hS_bdd ht₁_mem]
      · have ht_pos : 0 < tStar := lt_of_le_of_ne htStar_mem.1.1 (Ne.symm ht0)
        have h2t_pos : 0 < 2 - tStar := by linarith [htStar_mem.1.2]
        have hterm1 : 0 < (tStar * (2 - tStar) / (2 * L)) *
            quadNormSq (regInvMatrix f G ρ x_k) (gradient f x_k) := by positivity
        have hterm2 : 0 ≤ (tStar ^ 2 / (2 * ρ * L)) *
            quadNormSq (regInvMatrix f G ρ x_k * G * regInvMatrix f G ρ x_k) (gradient f x_k) :=
          mul_nonneg (by positivity) (quadNormSq_nonneg_of_posSemidef hKGK_psd _)
        have hψt_lt : ψ tStar < f x₀ := by
          change f (x_k + tStar • d) < f x₀
          linarith
        obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
          Metric.continuousAt_iff.mp (hψ_cont.continuousAt (x := tStar)) (f x₀ - ψ tStar)
            (sub_pos.mpr hψt_lt)
        let t₂ := min 1 (tStar + δ / 2)
        have ht₂_gt : tStar < t₂ := lt_min htStar_lt1 (by linarith)
        have hdist : dist t₂ tStar < δ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht₂_gt)]
          have : t₂ ≤ tStar + δ / 2 := min_le_right _ _
          linarith
        have hψt₂ : ψ t₂ ≤ f x₀ := by
          have habs := hδ_ball hdist
          rw [Real.dist_eq] at habs
          linarith [le_abs_self (ψ t₂ - ψ tStar)]
        have ht₂_mem : t₂ ∈ S := ⟨⟨ht_pos.le.trans ht₂_gt.le, min_le_left _ _⟩, hψt₂⟩
        linarith [le_csSup hS_bdd ht₂_mem]
  refine ⟨hx1_mem, ?_⟩
  have h1 := pnmStep_segment_bound hH hG hρ hrel hx_k (t := 1)
    (by simpa only [one_smul, add_sub_cancel] using hx1_mem)
  rw [one_smul, add_sub_cancel] at h1
  have hray := quadNormSq_regInvMatrix_mul_ge_minEigenvalue hH hG hρ (gradient f x_k)
  have hbeta := pnmBetaConst_le_minEigenvalue hH_all hG hρ hx_k
  have hqK_nn : 0 ≤ quadNormSq (regInvMatrix f G ρ x_k) (gradient f x_k) :=
    quadNormSq_nonneg_of_posSemidef (posSemidef_regInvMatrix hG hρ hH) _
  have hbeta_mul : pnmBetaConst f G L ρ x₀ * quadNormSq (regInvMatrix f G ρ x_k) (gradient f x_k) ≤
      quadNormSq (regInvMatrix f G ρ x_k * G * regInvMatrix f G ρ x_k) (gradient f x_k) :=
    (mul_le_mul_of_nonneg_right hbeta hqK_nn).trans hray
  have hgrad_K := quadNormSq_regInvMatrix_gradient_ge_condConst hconv hdf hdg hG hρ hrange hx_k
  have hsub_opt :=
    sub_optVal_le_half_inv_quadNormSq_pinv hconv hdf hdg hxStar hG hρ hrel hrange hx_k
  have hxi_nn := condConst_nonneg hH_all hG hρ
  have hbeta_nn := pnmBetaConst_nonneg hH_all hG hρ
  have hstep1 : f (pnmStep f G L ρ x_k) ≤
      f x_k - ((pnmBetaConst f G L ρ x₀ + ρ) / (2 * ρ * L)) *
        quadNormSq (regInvMatrix f G ρ x_k) (gradient f x_k) := by
    have hcoeff : 0 ≤ 1 ^ 2 / (2 * ρ * L) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbeta_mul hcoeff
    have halg : (1 * (2 - 1) / (2 * L)) * quadNormSq (regInvMatrix f G ρ x_k) (gradient f x_k) +
        (1 ^ 2 / (2 * ρ * L)) *
          (pnmBetaConst f G L ρ x₀ * quadNormSq (regInvMatrix f G ρ x_k) (gradient f x_k)) =
        ((pnmBetaConst f G L ρ x₀ + ρ) / (2 * ρ * L)) *
          quadNormSq (regInvMatrix f G ρ x_k) (gradient f x_k) := by
      field_simp [hρ.ne', hL.ne']; ring
    linarith
  have hstep2 : f (pnmStep f G L ρ x_k) ≤
      f x_k - (condConst f G L ρ x₀ x₀ * (pnmBetaConst f G L ρ x₀ + ρ) / (2 * ρ * L)) *
        quadNormSq (hessianMatrix f x_k).pinv (gradient f x_k) := by
    have hcoeff : 0 ≤ (pnmBetaConst f G L ρ x₀ + ρ) / (2 * ρ * L) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hgrad_K hcoeff
    have halg : ((pnmBetaConst f G L ρ x₀ + ρ) / (2 * ρ * L)) *
        (condConst f G L ρ x₀ x₀ * quadNormSq (hessianMatrix f x_k).pinv (gradient f x_k)) =
        (condConst f G L ρ x₀ x₀ * (pnmBetaConst f G L ρ x₀ + ρ) / (2 * ρ * L)) *
          quadNormSq (hessianMatrix f x_k).pinv (gradient f x_k) := by ring
    linarith
  have hmu_pos : 0 < μ := hrel.mu_pos
  have hpinv_ge : 2 * μ * (f x_k - optVal f) ≤
      quadNormSq (hessianMatrix f x_k).pinv (gradient f x_k) := by
    have hmul := mul_le_mul_of_nonneg_left hsub_opt (by positivity : 0 ≤ 2 * μ)
    have halg : 2 * μ * ((1 / (2 * μ)) *
        quadNormSq (hessianMatrix f x_k).pinv (gradient f x_k)) =
        quadNormSq (hessianMatrix f x_k).pinv (gradient f x_k) := by
      field_simp [hmu_pos.ne']
    linarith
  have hcoeff3 :
      0 ≤ condConst f G L ρ x₀ x₀ * (pnmBetaConst f G L ρ x₀ + ρ) / (2 * ρ * L) := by
    positivity
  have hmul3 := mul_le_mul_of_nonneg_left hpinv_ge hcoeff3
  have halg3 : (condConst f G L ρ x₀ x₀ * (pnmBetaConst f G L ρ x₀ + ρ) / (2 * ρ * L)) *
      (2 * μ * (f x_k - optVal f)) =
      pnmRateConst f G μ L ρ x₀ * (f x_k - optVal f) := by
    rw [pnmRateConst_def]; field_simp [hρ.ne', hL.ne']
  linarith

/-- Invariance of `levelSet f G L ρ x₀ x₀` along the Penalty Newton iterate sequence `pnmIter`. -/
theorem pnmIter_mem_levelSet {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : Matrix (Fin n) (Fin n) ℝ} {μ L ρ : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hconv : ConvexOn ℝ Set.univ f) (hdf : Differentiable ℝ f)
    (hdg : Differentiable ℝ (gradient f)) (hxStar : ∃ xStar, IsMinOn f Set.univ xStar)
    (hG : G.PosDef) (hρ : 0 < ρ)
    (hrel : IsRelSmoothConvexOn f (levelSet f G L ρ x₀ x₀) μ L)
    (hrange : IsGradInHessianRange f) (k : ℕ) :
    pnmIter f G L ρ x₀ k ∈ levelSet f G L ρ x₀ x₀ := by
  induction k with
  | zero => exact self_mem_levelSet f G L ρ x₀ x₀
  | succ k ih =>
    rw [pnmIter_succ]
    exact (pnmStep_mem_levelSet_and_sub_optVal_le hconv hdf hdg hxStar hG hρ hrel hrange ih).1

/-- **Theorem 1 (`\label{als:an:thm:1}`, Equation (56))**: Global linear convergence rate of the
Penalty Newton Method,
$f(x_{k+1}) - f^* \le (1 - \eta)^{k+1} [f(x_0) - f^*]$ with
$\eta = \frac{\mu \xi (\beta + \rho)}{\rho L}$. -/
theorem pnmIter_sub_optVal_le {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : Matrix (Fin n) (Fin n) ℝ} {μ L ρ : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hconv : ConvexOn ℝ Set.univ f) (hdf : Differentiable ℝ f)
    (hdg : Differentiable ℝ (gradient f)) (hxStar : ∃ xStar, IsMinOn f Set.univ xStar)
    (hG : G.PosDef) (hρ : 0 < ρ)
    (hrel : IsRelSmoothConvexOn f (levelSet f G L ρ x₀ x₀) μ L)
    (hrange : IsGradInHessianRange f) (k : ℕ) :
    f (pnmIter f G L ρ x₀ (k + 1)) - optVal f ≤
      (1 - pnmRateConst f G μ L ρ x₀) ^ (k + 1) * (f x₀ - optVal f) := by
  have hH_all : ∀ z ∈ levelSet f G L ρ x₀ x₀, (hessianMatrix f z).PosSemidef :=
    fun z _ ↦ posSemidef_hessianMatrix hconv hdf (hdg z)
  obtain ⟨_, hrate_lt1⟩ := pnmRateConst_nonneg_and_lt_one hH_all hG hrel.mu_pos hrel.mu_le_L hρ
  have hbase_nn : 0 ≤ 1 - pnmRateConst f G μ L ρ x₀ := sub_nonneg.mpr hrate_lt1.le
  induction k with
  | zero =>
    rw [pow_one, pnmIter_succ, pnmIter_zero]
    exact (pnmStep_mem_levelSet_and_sub_optVal_le hconv hdf hdg hxStar hG hρ hrel hrange
      (self_mem_levelSet f G L ρ x₀ x₀)).2
  | succ k ih =>
    rw [pnmIter_succ]
    have hstep := (pnmStep_mem_levelSet_and_sub_optVal_le hconv hdf hdg hxStar hG hρ hrel hrange
      (pnmIter_mem_levelSet hconv hdf hdg hxStar hG hρ hrel hrange (k + 1))).2
    calc f (pnmStep f G L ρ (pnmIter f G L ρ x₀ (k + 1))) - optVal f
        ≤ (1 - pnmRateConst f G μ L ρ x₀) * (f (pnmIter f G L ρ x₀ (k + 1)) - optVal f) := hstep
      _ ≤ (1 - pnmRateConst f G μ L ρ x₀) *
            ((1 - pnmRateConst f G μ L ρ x₀) ^ (k + 1) * (f x₀ - optVal f)) :=
          mul_le_mul_of_nonneg_left ih hbase_nn
      _ = (1 - pnmRateConst f G μ L ρ x₀) ^ (k + 2) * (f x₀ - optVal f) := by
          rw [pow_succ']; ring

/-- Objective value convergence `f (pnmIter f G L ρ x₀ k) → optVal f` whenever
`0 < condConst f G L ρ x₀ x₀`. -/
theorem tendsto_pnmIter_optVal {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : Matrix (Fin n) (Fin n) ℝ} {μ L ρ : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hconv : ConvexOn ℝ Set.univ f) (hdf : Differentiable ℝ f)
    (hdg : Differentiable ℝ (gradient f)) (hxStar : ∃ xStar, IsMinOn f Set.univ xStar)
    (hG : G.PosDef) (hρ : 0 < ρ)
    (hrel : IsRelSmoothConvexOn f (levelSet f G L ρ x₀ x₀) μ L)
    (hrange : IsGradInHessianRange f) (hxi_pos : 0 < condConst f G L ρ x₀ x₀) :
    Tendsto (fun k : ℕ ↦ f (pnmIter f G L ρ x₀ k)) Filter.atTop (𝓝 (optVal f)) := by
  have hH_all : ∀ z ∈ levelSet f G L ρ x₀ x₀, (hessianMatrix f z).PosSemidef :=
    fun z _ ↦ posSemidef_hessianMatrix hconv hdf (hdg z)
  obtain ⟨_, hrate_lt1⟩ := pnmRateConst_nonneg_and_lt_one hH_all hG hrel.mu_pos hrel.mu_le_L hρ
  have hbeta_nn := pnmBetaConst_nonneg hH_all hG hρ
  have hmu_pos := hrel.mu_pos
  have hL_pos := hrel.L_pos
  have hrate_pos : 0 < pnmRateConst f G μ L ρ x₀ := by
    rw [pnmRateConst_def]; positivity
  have hgeom : Tendsto (fun k : ℕ ↦
      (1 - pnmRateConst f G μ L ρ x₀) ^ (k + 1) * (f x₀ - optVal f)) Filter.atTop (𝓝 0) := by
    simpa only [Function.comp_apply, zero_mul] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hrate_lt1.le)
        (sub_lt_self 1 hrate_pos)).comp (tendsto_add_atTop_nat 1)).mul_const (f x₀ - optVal f)
  obtain ⟨xStar, hxMin⟩ := hxStar
  have hsub_lim : Tendsto (fun k : ℕ ↦ f (pnmIter f G L ρ x₀ (k + 1)) - optVal f)
      Filter.atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgeom
      (fun k ↦ sub_nonneg.mpr (optVal_le_of_isMinOn hxMin _))
      (pnmIter_sub_optVal_le hconv hdf hdg ⟨xStar, hxMin⟩ hG hρ hrel hrange)
  have hshift : Tendsto (fun k : ℕ ↦ f (pnmIter f G L ρ x₀ (k + 1)))
      Filter.atTop (𝓝 (optVal f)) := by
    simpa only [sub_add_cancel, zero_add] using hsub_lim.add_const (optVal f)
  exact (tendsto_add_atTop_iff_nat 1).mp hshift

/-- Strong iterate convergence `Tendsto (pnmIter f G L ρ x₀) atTop (𝓝 xStar)` when `hessianMatrix f`
is continuous and positive definite on `levelSet f G L ρ x₀ x₀`. -/
theorem tendsto_pnmIter_of_posDef {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : Matrix (Fin n) (Fin n) ℝ} {μ L ρ : ℝ} {x₀ xStar : EuclideanSpace ℝ (Fin n)}
    (hconv : ConvexOn ℝ Set.univ f) (hdf : Differentiable ℝ f)
    (hdg : Differentiable ℝ (gradient f)) (hHcont : Continuous (hessianMatrix f))
    (hxMin : IsMinOn f Set.univ xStar) (hG : G.PosDef) (hρ : 0 < ρ)
    (hrel : IsRelSmoothConvexOn f (levelSet f G L ρ x₀ x₀) μ L)
    (hrange : IsGradInHessianRange f)
    (hHpos : ∀ x ∈ levelSet f G L ρ x₀ x₀, (hessianMatrix f x).PosDef) :
    Tendsto (pnmIter f G L ρ x₀) Filter.atTop (𝓝 xStar) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact tendsto_const_nhds.congr fun k ↦ Subsingleton.elim _ _
  · have hcomp := isCompact_levelSet hdf ⟨xStar, hxMin⟩ hG hrel.L_pos hρ hrel hHpos
    have hxi_pos := condConst_pos hn hcomp hHcont hHpos hG hρ
    have hf_lim := tendsto_pnmIter_optVal hconv hdf hdg ⟨xStar, hxMin⟩ hG hρ hrel hrange hxi_pos
    have hxStar_mem : xStar ∈ levelSet f G L ρ x₀ x₀ := min_mem_levelSet hxMin
    have hg0 : gradient f xStar = 0 := gradient_eq_zero_of_isMinOn hxMin (hdf xStar)
    have hlam_pos : 0 < minEigenvalue (hessianMatrix f xStar) :=
      minEigenvalue_pos_of_posDef (hHpos xStar hxStar_mem) hn
    have hmu_pos := hrel.mu_pos
    have hden_pos : 0 < (μ / 2) * minEigenvalue (hessianMatrix f xStar) := by positivity
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq_lim : Tendsto (fun k : ℕ ↦
        (f (pnmIter f G L ρ x₀ k) - optVal f) /
          ((μ / 2) * minEigenvalue (hessianMatrix f xStar))) Filter.atTop (𝓝 0) := by
      simpa only [sub_self, zero_div] using (hf_lim.sub_const (optVal f)).div_const _
    have hnorm_lim : Tendsto (fun k : ℕ ↦ Real.sqrt
        ((f (pnmIter f G L ρ x₀ k) - optVal f) /
          ((μ / 2) * minEigenvalue (hessianMatrix f xStar)))) Filter.atTop (𝓝 0) := by
      simpa only [Real.sqrt_zero] using hsq_lim.sqrt
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hnorm_lim
      (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    have hxk_mem := pnmIter_mem_levelSet hconv hdf hdg ⟨xStar, hxMin⟩ hG hρ hrel hrange k
    have hlow := hrel.lower_bound hxk_mem hxStar_mem
    rw [hg0, inner_zero_left, add_zero, ← optVal_eq_of_isMinOn hxMin] at hlow
    have hray := minEigenvalue_mul_norm_sq_le (hHpos xStar hxStar_mem).isHermitian
      (pnmIter f G L ρ x₀ k - xStar)
    have hmul_le : (μ / 2) * (minEigenvalue (hessianMatrix f xStar) *
        ‖pnmIter f G L ρ x₀ k - xStar‖ ^ 2) ≤
        (μ / 2) * quadNormSq (hessianMatrix f xStar) (pnmIter f G L ρ x₀ k - xStar) :=
      mul_le_mul_of_nonneg_left hray (by positivity)
    have hnorm_sq : ‖pnmIter f G L ρ x₀ k - xStar‖ ^ 2 ≤
        (f (pnmIter f G L ρ x₀ k) - optVal f) /
          ((μ / 2) * minEigenvalue (hessianMatrix f xStar)) := by
      rw [le_div_iff₀ hden_pos]; linarith
    exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt hnorm_sq)

end Papers.arxiv_2205_11033
