module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zdeněk Průša, Nicki Holighaus, Peter
   Balazs, "Fast Matching Pursuit with Multi-Gabor Dictionaries", arXiv:2202.12380 (v1),
   https://arxiv.org/abs/2202.12380, DOI: https://doi.org/10.1145/3447958. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_12380.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Convergence Analysis of Approximate CDMP and Reset Procedure

This module formalizes the convergence theory for approximate coefficient-domain matching pursuit
(CDMP) using the hard-thresholded Gram matrix `G_ε` and the nested reset procedure (Algorithm 2).

## Main declarations

- `singleStep_norm_sub_sq_le`, `singleStep_norm_sub_sq_le_quad`, `singleStep_norm_sub_sq_lt_quad`:
  single-step quadratic residual estimates shared by Theorems 1 and 2.
- `approx_cdmp_residual_decrease`: Theorem 1 (`thm:Resdecrease`, `eq:crit1a`), proving strict
  residual decrease for approximate CDMP without resets.
- `ResetCdmpState`, `totalCoeff`, `resetCdmpInit`, `resetCdmpDoReset`, `resetCdmpInnerStep`,
  `resetCdmpSeq`, `ResetCdmpInv`: state, transitions, sequence, and invariants of Algorithm 2
  (`alg:appCDMPwReinit`).
- `decayFactor`, `resetCritAccum`, `resetCritPrinted`, `resetCritTight`, `resetCritStep`,
  `resetCritTight_imp_resetCritPrinted`: decay rate `q = 1 - η (1 + δ)⁻¹ ^ 2 λ_min` (where `η`
  denotes the paper's decay parameter `\varepsilon`, distinct from the Gramian threshold `ε`) and
  reset criteria (`eq:crit1`, `eq:crit3`).
- `resetCdmp_residual_decrease_le`, `resetCdmp_residual_decrease_lt`,
  `resetCdmp_residual_exp_bound`, `resetCdmp_residual_decrease_printed_lt`: Theorem 2
  (`thm:Resdecrease2`), proving exponential residual decay with strict decrease for `r_k ≠ 0`.
- `resetCdmpInnerIter`, `alg2InnerLoop`, `alg2OuterStep`, `alg2OuterSeq`,
  `alg2_terminates_with_error_bound`, `resetCdmp_error_le_tol_of_gt`: Corollary 3
  (`cor:convergence`), proving finite termination of Algorithm 2 with the target error bound.

## Source correspondence

Formalizes Section 3 (`alg:appCDMPwReinit`, `thm:Resdecrease`, `thm:Resdecrease2`,
`cor:convergence`) and Appendix A (`app:proof1`) of `arXiv:2202.12380v1`.
-/

namespace Papers.arxiv_2202_12380

open scoped InnerProductSpace Matrix

public section

section SingleStepEstimate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Core single-step quadratic residual estimate from Appendix A.1: if `‖u‖ = 1` and the
coefficient `c` approximates `⟪u, r⟫_ℂ` within `e ≤ δ * ‖c‖` (`0 < δ < 1/2`), then
`‖r - c • u‖ ^ 2 ≤ ‖r‖ ^ 2 - (1 - δ) ^ 2 * ‖c‖ ^ 2 + 2 * e * ‖r - ⟪u, r⟫_ℂ • u‖ + e ^ 2`. -/
theorem singleStep_norm_sub_sq_le {r u : E} (hu : ‖u‖ = 1) {c : ℂ} {e δ : ℝ}
    (happrox : ‖⟪u, r⟫_ℂ - c‖ ≤ e) (hδ0 : 0 < δ) (hδhalf : δ < 1 / 2)
    (he_le : e ≤ δ * ‖c‖) :
    ‖r - c • u‖ ^ 2 ≤
      ‖r‖ ^ 2 - (1 - δ) ^ 2 * ‖c‖ ^ 2 + 2 * e * ‖r - ⟪u, r⟫_ℂ • u‖ + e ^ 2 := by
  have hrev : ‖c‖ - ‖⟪u, r⟫_ℂ‖ ≤ e := by
    have h1 : ‖c‖ - ‖⟪u, r⟫_ℂ‖ ≤ ‖c - ⟪u, r⟫_ℂ‖ := norm_sub_norm_le c ⟪u, r⟫_ℂ
    rw [norm_sub_rev] at h1
    exact le_trans h1 happrox
  have hinner_lb : (1 - δ) * ‖c‖ ≤ ‖⟪u, r⟫_ℂ‖ := by linarith
  have hinner_sq : (1 - δ) ^ 2 * ‖c‖ ^ 2 ≤ ‖⟪u, r⟫_ℂ‖ ^ 2 := by
    have hnonneg : 0 ≤ (1 - δ) * ‖c‖ := mul_nonneg (by linarith) (norm_nonneg c)
    have hsq := mul_self_le_mul_self hnonneg hinner_lb
    nlinarith
  have hproj : ‖r - ⟪u, r⟫_ℂ • u‖ ^ 2 ≤ ‖r‖ ^ 2 - (1 - δ) ^ 2 * ‖c‖ ^ 2 := by
    rw [norm_sub_inner_smul_sq hu]
    linarith
  have htri : ‖r - c • u‖ ≤ ‖r - ⟪u, r⟫_ℂ • u‖ + e := by
    have hsplit : r - c • u = (r - ⟪u, r⟫_ℂ • u) + (⟪u, r⟫_ℂ - c) • u := by
      rw [sub_smul]
      abel
    rw [hsplit]
    calc ‖(r - ⟪u, r⟫_ℂ • u) + (⟪u, r⟫_ℂ - c) • u‖
        ≤ ‖r - ⟪u, r⟫_ℂ • u‖ + ‖(⟪u, r⟫_ℂ - c) • u‖ := norm_add_le _ _
      _ = ‖r - ⟪u, r⟫_ℂ • u‖ + ‖⟪u, r⟫_ℂ - c‖ := by rw [norm_smul, hu, mul_one]
      _ ≤ ‖r - ⟪u, r⟫_ℂ • u‖ + e := add_le_add_right happrox _
  have hsq : ‖r - c • u‖ ^ 2 ≤ (‖r - ⟪u, r⟫_ℂ • u‖ + e) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith

/-- Quadratic single-step residual estimate bounding the approximation error by `δ * ‖c‖`:
`‖r - c • u‖ ^ 2 ≤ ‖r‖ ^ 2 - (1 - 2 * δ) * ‖c‖ ^ 2 + 2 * δ * ‖c‖ * ‖r‖`. -/
theorem singleStep_norm_sub_sq_le_quad {r u : E} (hu : ‖u‖ = 1) {c : ℂ} {e δ : ℝ}
    (he : 0 ≤ e) (happrox : ‖⟪u, r⟫_ℂ - c‖ ≤ e) (hδ0 : 0 < δ) (hδhalf : δ < 1 / 2)
    (he_le : e ≤ δ * ‖c‖) :
    ‖r - c • u‖ ^ 2 ≤ ‖r‖ ^ 2 - (1 - 2 * δ) * ‖c‖ ^ 2 + 2 * δ * ‖c‖ * ‖r‖ := by
  have hbase := singleStep_norm_sub_sq_le hu happrox hδ0 hδhalf he_le
  have hproj_le : ‖r - ⟪u, r⟫_ℂ • u‖ ≤ ‖r‖ := by
    have hsq : ‖r - ⟪u, r⟫_ℂ • u‖ ^ 2 ≤ ‖r‖ ^ 2 := by
      rw [norm_sub_inner_smul_sq hu]
      nlinarith [sq_nonneg ‖⟪u, r⟫_ℂ‖]
    nlinarith [norm_nonneg (r - ⟪u, r⟫_ℂ • u), norm_nonneg r]
  have he_sq : e ^ 2 ≤ δ ^ 2 * ‖c‖ ^ 2 := by nlinarith
  have hcross : 2 * e * ‖r - ⟪u, r⟫_ℂ • u‖ ≤ 2 * δ * ‖c‖ * ‖r‖ := by
    have h1 : e * ‖r - ⟪u, r⟫_ℂ • u‖ ≤ e * ‖r‖ := mul_le_mul_of_nonneg_left hproj_le he
    have h2 : e * ‖r‖ ≤ δ * ‖c‖ * ‖r‖ := mul_le_mul_of_nonneg_right he_le (norm_nonneg r)
    linarith
  linarith

/-- Strict quadratic single-step residual estimate when `r ≠ 0` and `0 < ‖c‖`. -/
theorem singleStep_norm_sub_sq_lt_quad {r u : E} (hu : ‖u‖ = 1) (hr : r ≠ 0) {c : ℂ}
    (hc : 0 < ‖c‖) {e δ : ℝ} (he : 0 ≤ e) (happrox : ‖⟪u, r⟫_ℂ - c‖ ≤ e)
    (hδ0 : 0 < δ) (hδhalf : δ < 1 / 2) (he_le : e ≤ δ * ‖c‖) :
    ‖r - c • u‖ ^ 2 < ‖r‖ ^ 2 - (1 - 2 * δ) * ‖c‖ ^ 2 + 2 * δ * ‖c‖ * ‖r‖ := by
  have hbase := singleStep_norm_sub_sq_le hu happrox hδ0 hδhalf he_le
  have hr_pos : 0 < ‖r‖ := norm_pos_iff.mpr hr
  rcases eq_or_lt_of_le he with rfl | he_pos
  · have hpos : 0 < 2 * δ * ‖c‖ * ‖r‖ + δ ^ 2 * ‖c‖ ^ 2 := by positivity
    nlinarith
  · have hrev : ‖c‖ - ‖⟪u, r⟫_ℂ‖ ≤ e := by
      have h1 : ‖c‖ - ‖⟪u, r⟫_ℂ‖ ≤ ‖c - ⟪u, r⟫_ℂ‖ := norm_sub_norm_le c ⟪u, r⟫_ℂ
      rw [norm_sub_rev] at h1
      exact le_trans h1 happrox
    have hinner_pos : 0 < ‖⟪u, r⟫_ℂ‖ := by nlinarith
    have hproj_lt : ‖r - ⟪u, r⟫_ℂ • u‖ < ‖r‖ := by
      have hsq : ‖r - ⟪u, r⟫_ℂ • u‖ ^ 2 < ‖r‖ ^ 2 := by
        rw [norm_sub_inner_smul_sq hu]
        nlinarith [sq_pos_of_pos hinner_pos]
      nlinarith [norm_nonneg (r - ⟪u, r⟫_ℂ • u)]
    have he_sq : e ^ 2 ≤ δ ^ 2 * ‖c‖ ^ 2 := by nlinarith
    have hcross : 2 * e * ‖r - ⟪u, r⟫_ℂ • u‖ < 2 * δ * ‖c‖ * ‖r‖ := by
      have h1 : e * ‖r - ⟪u, r⟫_ℂ • u‖ < e * ‖r‖ := mul_lt_mul_of_pos_left hproj_lt he_pos
      have h2 : e * ‖r‖ ≤ δ * ‖c‖ * ‖r‖ := mul_le_mul_of_nonneg_right he_le (norm_nonneg r)
      linarith
    nlinarith

end SingleStepEstimate

section Theorem1

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- **Theorem 1** (`thm:Resdecrease`, `eq:crit1a`): if `0 < ε`, `0 < δ < 1/2`, and at step `k`
of approximate CDMP without reset both
`ε / δ * ρ_k ≤ ‖ϱ_k(p_{k+1})‖` and `2 * δ / (1 - 2 * δ) * ‖r_k‖ < ‖ϱ_k(p_{k+1})‖` hold,
then the true squared residual norm strictly decreases: `‖r_{k+1}‖ ^ 2 < ‖r_k‖ ^ 2`. -/
theorem approx_cdmp_residual_decrease {d : ι → E} (hd : IsNormalizedDict d)
    (sel : EuclideanSpace ℂ ι → ι) (x : E) {ε δ : ℝ} (hε : 0 < ε)
    (hδ0 : 0 < δ) (hδhalf : δ < 1 / 2) (k : ℕ)
    (h1 : ε / δ * approxCdmpSumNorm ε d sel x k ≤ ‖approxCdmpStepCoeff ε d sel x k‖)
    (h2 : 2 * δ / (1 - 2 * δ) * ‖trueResidual d x (approxCdmpSeq ε d sel x k).coeff‖ <
      ‖approxCdmpStepCoeff ε d sel x k‖) :
    ‖trueResidual d x (approxCdmpSeq ε d sel x (k + 1)).coeff‖ ^ 2 <
      ‖trueResidual d x (approxCdmpSeq ε d sel x k).coeff‖ ^ 2 := by
  set r := trueResidual d x (approxCdmpSeq ε d sel x k).coeff
  set p := approxCdmpSelected ε d sel x k
  set c := approxCdmpStepCoeff ε d sel x k
  set e := ε * approxCdmpSumNorm ε d sel x k
  have h1m2δ : 0 < 1 - 2 * δ := by linarith
  have hc_pos : 0 < ‖c‖ := by
    have hnn : 0 ≤ 2 * δ / (1 - 2 * δ) * ‖r‖ := by positivity
    exact lt_of_le_of_lt hnn h2
  have he_nn : 0 ≤ e := mul_nonneg (le_of_lt hε) (approxCdmpSumNorm_nonneg ε d sel x k)
  have he_le : e ≤ δ * ‖c‖ := by
    have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt hδ0)
    have hsimp : δ * (ε / δ * approxCdmpSumNorm ε d sel x k) = e := by
      dsimp only [e]
      field_simp [ne_of_gt hδ0]
    linarith
  have happrox : ‖⟪d p, r⟫_ℂ - c‖ ≤ e := by
    simpa [r, p, c, e, approxCdmpStepCoeff_def] using
      approxCdmpSeq_norm_inner_sub_coeffRes_le (le_of_lt hε) d sel x k p
  have hquad := singleStep_norm_sub_sq_le_quad (hd.norm_eq_one p) he_nn happrox hδ0 hδhalf he_le
  have hstrict : 2 * δ * ‖r‖ < (1 - 2 * δ) * ‖c‖ := by
    have hmul := mul_lt_mul_of_pos_left h2 h1m2δ
    have hsimp : (1 - 2 * δ) * (2 * δ / (1 - 2 * δ) * ‖r‖) = 2 * δ * ‖r‖ := by
      field_simp [ne_of_gt h1m2δ]
    linarith
  have hterm : 2 * δ * ‖c‖ * ‖r‖ < (1 - 2 * δ) * ‖c‖ ^ 2 := by
    have hmul := mul_lt_mul_of_pos_left hstrict hc_pos
    nlinarith
  rw [approxCdmpSeq_trueResidual_succ]
  change ‖r - c • d p‖ ^ 2 < ‖r‖ ^ 2
  linarith

end Theorem1

section Algorithm2Defs

variable {ι E : Type*}

/-- State of Algorithm 2 (`alg:appCDMPwReinit`, Approximate CDMP with Reset). -/
structure ResetCdmpState (ι E : Type*) where
  /-- Total selection step counter `k`. -/
  step : ℕ
  /-- Selection step counter `k^{out}` at the most recent reset. -/
  kOut : ℕ
  /-- Committed outer coefficient vector `c^{out}`. -/
  coeffOut : EuclideanSpace ℂ ι
  /-- Inner-loop accumulated coefficient vector `c`. -/
  coeffIn : EuclideanSpace ℂ ι
  /-- True residual `r^{out} = x - D c^{out}` at the most recent reset. -/
  resOut : E
  /-- Exact squared residual energy `E^{out} = ‖r^{out}‖ ^ 2` at the most recent reset. -/
  errOut : ℝ
  /-- Approximate coefficient-domain residual `ϱ_k`. -/
  coeffRes : EuclideanSpace ℂ ι
  /-- Accumulated inner-loop coefficient magnitude sum `ρ_k = ∑_{l=k^{out}+1}^k ‖ϱ_{l-1}(p_l)‖`. -/
  sumNorm : ℝ

/-- Total accumulated coefficient vector `c_k = c^{out} + c`. -/
def totalCoeff (s : ResetCdmpState ι E) : EuclideanSpace ℂ ι :=
  s.coeffOut + s.coeffIn

theorem totalCoeff_def (s : ResetCdmpState ι E) :
    totalCoeff s = s.coeffOut + s.coeffIn := by rfl

/-- Initial state of Algorithm 2 (`alg:appCDMPwReinit`). -/
noncomputable def resetCdmpInit [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (d : ι → E) (x : E) : ResetCdmpState ι E where
  step := 0
  kOut := 0
  coeffOut := 0
  coeffIn := 0
  resOut := x
  errOut := ‖x‖ ^ 2
  coeffRes := TauCeti.analysisMap ℂ d x
  sumNorm := 0

@[simp]
theorem resetCdmpInit_step [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (d : ι → E) (x : E) : (resetCdmpInit d x).step = 0 := by rfl

@[simp]
theorem resetCdmpInit_kOut [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (d : ι → E) (x : E) : (resetCdmpInit d x).kOut = 0 := by rfl

@[simp]
theorem resetCdmpInit_coeffOut [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (d : ι → E) (x : E) : (resetCdmpInit d x).coeffOut = 0 := by rfl

@[simp]
theorem resetCdmpInit_coeffIn [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (d : ι → E) (x : E) : (resetCdmpInit d x).coeffIn = 0 := by rfl

@[simp]
theorem resetCdmpInit_resOut [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (d : ι → E) (x : E) : (resetCdmpInit d x).resOut = x := by rfl

@[simp]
theorem resetCdmpInit_errOut [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (d : ι → E) (x : E) : (resetCdmpInit d x).errOut = ‖x‖ ^ 2 := by rfl

@[simp]
theorem resetCdmpInit_coeffRes [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (d : ι → E) (x : E) : (resetCdmpInit d x).coeffRes = TauCeti.analysisMap ℂ d x := by rfl

@[simp]
theorem resetCdmpInit_sumNorm [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (d : ι → E) (x : E) : (resetCdmpInit d x).sumNorm = 0 := by rfl

@[simp]
theorem totalCoeff_resetCdmpInit [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (d : ι → E) (x : E) : totalCoeff (resetCdmpInit d x) = 0 := by
  simp [totalCoeff]

/-- Step 2 update and Step 1 re-initialization of Algorithm 2 (`alg:appCDMPwReinit`): commits
`coeffIn` into `coeffOut`, updates `resOut`, `errOut`, `kOut`, and re-initializes `coeffRes`
and `sumNorm`. -/
noncomputable def resetCdmpDoReset [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (d : ι → E) (s : ResetCdmpState ι E) : ResetCdmpState ι E :=
  let r' := s.resOut - TauCeti.synthesisMap ℂ d s.coeffIn
  { step := s.step
    kOut := s.step
    coeffOut := s.coeffOut + s.coeffIn
    coeffIn := 0
    resOut := r'
    errOut := ‖r'‖ ^ 2
    coeffRes := TauCeti.analysisMap ℂ d r'
    sumNorm := 0 }

@[simp]
theorem resetCdmpDoReset_step [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (d : ι → E) (s : ResetCdmpState ι E) : (resetCdmpDoReset d s).step = s.step := by rfl

@[simp]
theorem resetCdmpDoReset_kOut [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (d : ι → E) (s : ResetCdmpState ι E) : (resetCdmpDoReset d s).kOut = s.step := by rfl

@[simp]
theorem resetCdmpDoReset_coeffOut [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (d : ι → E) (s : ResetCdmpState ι E) :
    (resetCdmpDoReset d s).coeffOut = s.coeffOut + s.coeffIn := by rfl

@[simp]
theorem resetCdmpDoReset_coeffIn [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (d : ι → E) (s : ResetCdmpState ι E) : (resetCdmpDoReset d s).coeffIn = 0 := by rfl

@[simp]
theorem resetCdmpDoReset_resOut [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (d : ι → E) (s : ResetCdmpState ι E) :
    (resetCdmpDoReset d s).resOut = s.resOut - TauCeti.synthesisMap ℂ d s.coeffIn := by rfl

@[simp]
theorem resetCdmpDoReset_errOut [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (d : ι → E) (s : ResetCdmpState ι E) :
    (resetCdmpDoReset d s).errOut = ‖s.resOut - TauCeti.synthesisMap ℂ d s.coeffIn‖ ^ 2 := by rfl

@[simp]
theorem resetCdmpDoReset_coeffRes [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (d : ι → E) (s : ResetCdmpState ι E) :
    (resetCdmpDoReset d s).coeffRes =
      TauCeti.analysisMap ℂ d (s.resOut - TauCeti.synthesisMap ℂ d s.coeffIn) := by rfl

@[simp]
theorem resetCdmpDoReset_sumNorm [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (d : ι → E) (s : ResetCdmpState ι E) : (resetCdmpDoReset d s).sumNorm = 0 := by rfl

@[simp]
theorem totalCoeff_resetCdmpDoReset [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (d : ι → E) (s : ResetCdmpState ι E) :
    totalCoeff (resetCdmpDoReset d s) = totalCoeff s := by
  simp [totalCoeff]

/-- One inner selection-and-update iteration of Algorithm 2 (`alg:appCDMPwReinit`, Step 1). -/
noncomputable def resetCdmpInnerStep [Fintype ι] [Inner ℂ E]
    (ε : ℝ) (d : ι → E) (sel : EuclideanSpace ℂ ι → ι) (s : ResetCdmpState ι E) :
    ResetCdmpState ι E := by
  classical
  let p := sel s.coeffRes
  let a := s.coeffRes p
  exact
    { step := s.step + 1
      kOut := s.kOut
      coeffOut := s.coeffOut
      coeffIn := s.coeffIn + EuclideanSpace.single p a
      resOut := s.resOut
      errOut := s.errOut
      coeffRes := s.coeffRes - matMulEuclidean (hardThresholdGram ε d) (EuclideanSpace.single p a)
      sumNorm := s.sumNorm + ‖a‖ }

@[simp]
theorem resetCdmpInnerStep_step [Fintype ι] [Inner ℂ E] (ε : ℝ) (d : ι → E)
    (sel : EuclideanSpace ℂ ι → ι) (s : ResetCdmpState ι E) :
    (resetCdmpInnerStep ε d sel s).step = s.step + 1 := by
  classical
  simp [resetCdmpInnerStep]

@[simp]
theorem resetCdmpInnerStep_kOut [Fintype ι] [Inner ℂ E] (ε : ℝ) (d : ι → E)
    (sel : EuclideanSpace ℂ ι → ι) (s : ResetCdmpState ι E) :
    (resetCdmpInnerStep ε d sel s).kOut = s.kOut := by
  classical
  simp [resetCdmpInnerStep]

@[simp]
theorem resetCdmpInnerStep_coeffOut [Fintype ι] [Inner ℂ E] (ε : ℝ) (d : ι → E)
    (sel : EuclideanSpace ℂ ι → ι) (s : ResetCdmpState ι E) :
    (resetCdmpInnerStep ε d sel s).coeffOut = s.coeffOut := by
  classical
  simp [resetCdmpInnerStep]

@[simp]
theorem resetCdmpInnerStep_resOut [Fintype ι] [Inner ℂ E] (ε : ℝ) (d : ι → E)
    (sel : EuclideanSpace ℂ ι → ι) (s : ResetCdmpState ι E) :
    (resetCdmpInnerStep ε d sel s).resOut = s.resOut := by
  classical
  simp [resetCdmpInnerStep]

@[simp]
theorem resetCdmpInnerStep_errOut [Fintype ι] [Inner ℂ E] (ε : ℝ) (d : ι → E)
    (sel : EuclideanSpace ℂ ι → ι) (s : ResetCdmpState ι E) :
    (resetCdmpInnerStep ε d sel s).errOut = s.errOut := by
  classical
  simp [resetCdmpInnerStep]

@[simp]
theorem resetCdmpInnerStep_sumNorm [Fintype ι] [Inner ℂ E] (ε : ℝ) (d : ι → E)
    (sel : EuclideanSpace ℂ ι → ι) (s : ResetCdmpState ι E) :
    (resetCdmpInnerStep ε d sel s).sumNorm = s.sumNorm + ‖s.coeffRes (sel s.coeffRes)‖ := by
  classical
  simp [resetCdmpInnerStep]

theorem resetCdmpInnerStep_coeffIn [Fintype ι] [DecidableEq ι] [Inner ℂ E] (ε : ℝ) (d : ι → E)
    (sel : EuclideanSpace ℂ ι → ι) (s : ResetCdmpState ι E) :
    (resetCdmpInnerStep ε d sel s).coeffIn =
      s.coeffIn + EuclideanSpace.single (sel s.coeffRes) (s.coeffRes (sel s.coeffRes)) := by
  classical
  ext i
  simp [resetCdmpInnerStep, EuclideanSpace.single]

theorem resetCdmpInnerStep_coeffRes [Fintype ι] [DecidableEq ι] [Inner ℂ E] (ε : ℝ) (d : ι → E)
    (sel : EuclideanSpace ℂ ι → ι) (s : ResetCdmpState ι E) :
    (resetCdmpInnerStep ε d sel s).coeffRes =
      s.coeffRes - matMulEuclidean (hardThresholdGram ε d)
        (EuclideanSpace.single (sel s.coeffRes) (s.coeffRes (sel s.coeffRes))) := by
  classical
  ext i
  simp [resetCdmpInnerStep, EuclideanSpace.single]

theorem trueResidual_totalCoeff_innerStep [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (ε : ℝ) (d : ι → E) (sel : EuclideanSpace ℂ ι → ι) (x : E)
    (s : ResetCdmpState ι E) :
    trueResidual d x (totalCoeff (resetCdmpInnerStep ε d sel s)) =
      trueResidual d x (totalCoeff s) -
        s.coeffRes (sel s.coeffRes) • d (sel s.coeffRes) := by
  classical
  rw [totalCoeff_def, resetCdmpInnerStep_coeffOut, resetCdmpInnerStep_coeffIn, ← add_assoc,
    ← totalCoeff_def, trueResidual_add_single]

/-- Exponential decay factor `q = 1 - η * (1 + δ)⁻¹ ^ 2 * lam` from Theorem 2
(`thm:Resdecrease2`), where `η` represents the paper's decay parameter `\varepsilon` (distinct
from the Gramian threshold `ε`). -/
noncomputable def decayFactor (δ η lam : ℝ) : ℝ :=
  1 - η * (1 + δ)⁻¹ ^ 2 * lam

theorem decayFactor_def (δ η lam : ℝ) :
    decayFactor δ η lam = 1 - η * (1 + δ)⁻¹ ^ 2 * lam := by rfl

theorem decayFactor_lt_one {δ η lam : ℝ} (hδ0 : 0 < δ) (hη0 : 0 < η) (hlam0 : 0 < lam) :
    decayFactor δ η lam < 1 := by
  rw [decayFactor_def]
  have hpos : 0 < η * (1 + δ)⁻¹ ^ 2 * lam := by positivity
  linarith

theorem decayFactor_pos {δ η lam : ℝ} (hδ0 : 0 < δ) (hη0 : 0 < η) (hη : η < 1 - 2 * δ)
    (hlam1 : lam ≤ 1) :
    0 < decayFactor δ η lam := by
  rw [decayFactor_def]
  have hinv_lt : (1 + δ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hinv_nn : 0 ≤ (1 + δ)⁻¹ := inv_nonneg.mpr (by linarith)
  have hinv_sq : (1 + δ)⁻¹ ^ 2 ≤ 1 := by nlinarith
  have h1 : η * (1 + δ)⁻¹ ^ 2 ≤ η := by nlinarith
  have h2 : η * (1 + δ)⁻¹ ^ 2 * lam ≤ η * (1 + δ)⁻¹ ^ 2 :=
    mul_le_of_le_one_right (by positivity) hlam1
  linarith

/-- First reset condition in `eq:crit1`: accumulated approximation error bound
`‖ϱ_k(p_{k+1})‖ < (ε / δ) * ρ_k`. -/
def resetCritAccum (ε δ : ℝ) (sel : EuclideanSpace ℂ ι → ι) (s : ResetCdmpState ι E) : Prop :=
  ‖s.coeffRes (sel s.coeffRes)‖ < (ε / δ) * s.sumNorm

theorem resetCritAccum_def (ε δ : ℝ) (sel : EuclideanSpace ℂ ι → ι) (s : ResetCdmpState ι E) :
    resetCritAccum ε δ sel s = (‖s.coeffRes (sel s.coeffRes)‖ < (ε / δ) * s.sumNorm) := by rfl

/-- Verbatim printed second reset condition in `eq:crit1` (with exponent `(k^{out} - k) / 2`):
`‖ϱ_k(p_{k+1})‖ < (2 * δ * q ^ ((k^{out} - k) / 2) / (1 - (2 * δ + η))) * ‖r^{out}‖`. -/
def resetCritPrinted [Norm E] (δ η lam : ℝ) (sel : EuclideanSpace ℂ ι → ι)
    (s : ResetCdmpState ι E) : Prop :=
  ‖s.coeffRes (sel s.coeffRes)‖ <
    (2 * δ * (decayFactor δ η lam) ^ (((s.kOut : ℝ) - (s.step : ℝ)) / 2) /
      (1 - (2 * δ + η))) * ‖s.resOut‖

theorem resetCritPrinted_def [Norm E] (δ η lam : ℝ) (sel : EuclideanSpace ℂ ι → ι)
    (s : ResetCdmpState ι E) :
    resetCritPrinted δ η lam sel s =
      (‖s.coeffRes (sel s.coeffRes)‖ <
        (2 * δ * (decayFactor δ η lam) ^ (((s.kOut : ℝ) - (s.step : ℝ)) / 2) /
          (1 - (2 * δ + η))) * ‖s.resOut‖) := by rfl

/-- Tight second reset condition (with decaying exponent `(k - k^{out}) / 2`):
`‖ϱ_k(p_{k+1})‖ < (2 * δ * q ^ ((k - k^{out}) / 2) / (1 - (2 * δ + η))) * ‖r^{out}‖`. -/
def resetCritTight [Norm E] (δ η lam : ℝ) (sel : EuclideanSpace ℂ ι → ι)
    (s : ResetCdmpState ι E) : Prop :=
  ‖s.coeffRes (sel s.coeffRes)‖ <
    (2 * δ * (decayFactor δ η lam) ^ (((s.step : ℝ) - (s.kOut : ℝ)) / 2) /
      (1 - (2 * δ + η))) * ‖s.resOut‖

theorem resetCritTight_def [Norm E] (δ η lam : ℝ) (sel : EuclideanSpace ℂ ι → ι)
    (s : ResetCdmpState ι E) :
    resetCritTight δ η lam sel s =
      (‖s.coeffRes (sel s.coeffRes)‖ <
        (2 * δ * (decayFactor δ η lam) ^ (((s.step : ℝ) - (s.kOut : ℝ)) / 2) /
          (1 - (2 * δ + η))) * ‖s.resOut‖) := by rfl

/-- Step-count reset condition in `eq:crit3`:
`k > log tol / log q`. -/
def resetCritStep (δ η lam tol : ℝ) (s : ResetCdmpState ι E) : Prop :=
  (s.step : ℝ) > Real.log tol / Real.log (decayFactor δ η lam)

theorem resetCritStep_def (δ η lam tol : ℝ) (s : ResetCdmpState ι E) :
    resetCritStep δ η lam tol s =
      ((s.step : ℝ) > Real.log tol / Real.log (decayFactor δ η lam)) := by rfl

/-- Because `0 < q < 1` and `s.kOut ≤ s.step`, `q ^ ((k - k^{out}) / 2) ≤ q ^ ((k^{out} - k) / 2)`,
so the tight reset criterion implies the verbatim printed reset criterion from `eq:crit1`. -/
theorem resetCritTight_imp_resetCritPrinted [NormedAddCommGroup E] {δ η lam : ℝ}
    (hδ0 : 0 < δ) (hden : 0 < 1 - (2 * δ + η))
    (hq0 : 0 < decayFactor δ η lam) (hq1 : decayFactor δ η lam < 1)
    (sel : EuclideanSpace ℂ ι → ι) {s : ResetCdmpState ι E} (hle : s.kOut ≤ s.step) :
    resetCritTight δ η lam sel s → resetCritPrinted δ η lam sel s := by
  intro htight
  rw [resetCritTight_def] at htight
  rw [resetCritPrinted_def]
  have hcast : (s.kOut : ℝ) ≤ (s.step : ℝ) := Nat.cast_le.mpr hle
  have hexp : ((s.kOut : ℝ) - (s.step : ℝ)) / 2 ≤ ((s.step : ℝ) - (s.kOut : ℝ)) / 2 := by linarith
  have hrpow :
      (decayFactor δ η lam) ^ (((s.step : ℝ) - (s.kOut : ℝ)) / 2) ≤
        (decayFactor δ η lam) ^ (((s.kOut : ℝ) - (s.step : ℝ)) / 2) :=
    Real.rpow_le_rpow_of_exponent_ge hq0 (le_of_lt hq1) hexp
  have hcoeff :
      2 * δ * (decayFactor δ η lam) ^ (((s.step : ℝ) - (s.kOut : ℝ)) / 2) / (1 - (2 * δ + η)) ≤
        2 * δ * (decayFactor δ η lam) ^ (((s.kOut : ℝ) - (s.step : ℝ)) / 2) /
          (1 - (2 * δ + η)) := by
    apply div_le_div_of_nonneg_right _ (le_of_lt hden)
    exact mul_le_mul_of_nonneg_left hrpow (by linarith)
  exact lt_of_lt_of_le htight (mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _))

/-- Single combined transition of the reset-enabled CDMP sequence: if `shouldReset s` holds,
executes `resetCdmpDoReset` first, then executes one `resetCdmpInnerStep`. -/
noncomputable def resetCdmpStep [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (ε : ℝ) (d : ι → E) (sel : EuclideanSpace ℂ ι → ι)
    (shouldReset : ResetCdmpState ι E → Prop) (s : ResetCdmpState ι E) : ResetCdmpState ι E := by
  classical
  exact resetCdmpInnerStep ε d sel (if shouldReset s then resetCdmpDoReset d s else s)

theorem resetCdmpStep_of_reset [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (ε : ℝ) (d : ι → E) (sel : EuclideanSpace ℂ ι → ι)
    {shouldReset : ResetCdmpState ι E → Prop} {s : ResetCdmpState ι E} (h : shouldReset s) :
    resetCdmpStep ε d sel shouldReset s = resetCdmpInnerStep ε d sel (resetCdmpDoReset d s) := by
  classical
  simp [resetCdmpStep, h]

theorem resetCdmpStep_of_not_reset [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (ε : ℝ) (d : ι → E) (sel : EuclideanSpace ℂ ι → ι)
    {shouldReset : ResetCdmpState ι E → Prop} {s : ResetCdmpState ι E} (h : ¬ shouldReset s) :
    resetCdmpStep ε d sel shouldReset s = resetCdmpInnerStep ε d sel s := by
  classical
  simp [resetCdmpStep, h]

/-- Unstopped sequence of Algorithm 2 states indexed by selection step `k`: at each step, if
`shouldReset` holds, performs Step 2 reset and Step 1 re-initialization before executing one
inner selection-and-update step. -/
noncomputable def resetCdmpSeq [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (ε : ℝ) (d : ι → E) (sel : EuclideanSpace ℂ ι → ι)
    (shouldReset : ResetCdmpState ι E → Prop) (x : E) : ℕ → ResetCdmpState ι E
  | 0 => resetCdmpInit d x
  | k + 1 => resetCdmpStep ε d sel shouldReset (resetCdmpSeq ε d sel shouldReset x k)

@[simp]
theorem resetCdmpSeq_zero [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (ε : ℝ) (d : ι → E) (sel : EuclideanSpace ℂ ι → ι)
    (shouldReset : ResetCdmpState ι E → Prop) (x : E) :
    resetCdmpSeq ε d sel shouldReset x 0 = resetCdmpInit d x := by rfl

@[simp]
theorem resetCdmpSeq_succ [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (ε : ℝ) (d : ι → E) (sel : EuclideanSpace ℂ ι → ι)
    (shouldReset : ResetCdmpState ι E → Prop) (x : E) (k : ℕ) :
    resetCdmpSeq ε d sel shouldReset x (k + 1) =
      resetCdmpStep ε d sel shouldReset (resetCdmpSeq ε d sel shouldReset x k) := by rfl

/-- Structural invariants maintained across all reset and inner-step transitions of Algorithm 2. -/
structure ResetCdmpInv [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (ε : ℝ) (d : ι → E) (x : E) (s : ResetCdmpState ι E) : Prop where
  /-- Most recent reset step does not exceed the current step counter. -/
  kOut_le_step : s.kOut ≤ s.step
  /-- Outer residual equals the true signal-domain residual at `coeffOut`. -/
  resOut_eq : s.resOut = trueResidual d x s.coeffOut
  /-- Outer error equals the squared norm of `resOut`. -/
  errOut_eq : s.errOut = ‖s.resOut‖ ^ 2
  /-- Coefficient-domain residual tracks `D^* r^{out} - G_ε c`. -/
  coeffRes_eq :
    s.coeffRes =
      TauCeti.analysisMap ℂ d s.resOut - matMulEuclidean (hardThresholdGram ε d) s.coeffIn
  /-- `ℓ¹` norm of inner coefficients is bounded by `sumNorm`. -/
  l1_coeffIn_le : ∑ q, ‖s.coeffIn q‖ ≤ s.sumNorm

theorem resetCdmpInit_inv [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (ε : ℝ) (d : ι → E) (x : E) :
    ResetCdmpInv ε d x (resetCdmpInit d x) where
  kOut_le_step := le_rfl
  resOut_eq := by simp
  errOut_eq := by simp
  coeffRes_eq := by simp
  l1_coeffIn_le := by simp

theorem ResetCdmpInv.doReset [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {ε : ℝ} {d : ι → E} {x : E} {s : ResetCdmpState ι E} (h : ResetCdmpInv ε d x s) :
    ResetCdmpInv ε d x (resetCdmpDoReset d s) where
  kOut_le_step := le_rfl
  resOut_eq := by
    simp only [resetCdmpDoReset_resOut, resetCdmpDoReset_coeffOut, trueResidual_add, h.resOut_eq]
  errOut_eq := by simp
  coeffRes_eq := by simp
  l1_coeffIn_le := by simp

theorem ResetCdmpInv.innerStep [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {ε : ℝ} {d : ι → E} {x : E} (sel : EuclideanSpace ℂ ι → ι) {s : ResetCdmpState ι E}
    (h : ResetCdmpInv ε d x s) :
    ResetCdmpInv ε d x (resetCdmpInnerStep ε d sel s) where
  kOut_le_step := by
    rw [resetCdmpInnerStep_kOut, resetCdmpInnerStep_step]
    exact Nat.le_succ_of_le h.kOut_le_step
  resOut_eq := by simpa using h.resOut_eq
  errOut_eq := by simpa using h.errOut_eq
  coeffRes_eq := by
    classical
    rw [resetCdmpInnerStep_coeffRes, resetCdmpInnerStep_resOut, resetCdmpInnerStep_coeffIn,
      h.coeffRes_eq, matMulEuclidean_add, sub_sub]
  l1_coeffIn_le := by
    classical
    rw [resetCdmpInnerStep_coeffIn, resetCdmpInnerStep_sumNorm]
    set p := sel s.coeffRes
    set a := s.coeffRes p
    have hsum :
        ∑ q, ‖(s.coeffIn + EuclideanSpace.single p a) q‖ ≤
          ∑ q, ‖s.coeffIn q‖ + ∑ q, ‖(EuclideanSpace.single p a) q‖ := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun q _ ↦ norm_add_le _ _
    have hsingle : ∑ q, ‖(EuclideanSpace.single p a) q‖ = ‖a‖ := by
      simp [EuclideanSpace.single, apply_ite norm]
    linarith [h.l1_coeffIn_le, hsum, hsingle]

theorem ResetCdmpInv.sumNorm_nonneg [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {ε : ℝ} {d : ι → E} {x : E} {s : ResetCdmpState ι E} (h : ResetCdmpInv ε d x s) :
    0 ≤ s.sumNorm :=
  le_trans (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) h.l1_coeffIn_le

/-- Key approximation error estimate on any valid Algorithm 2 state:
`‖⟪d p, trueResidual d x (totalCoeff s)⟫_ℂ - s.coeffRes p‖ ≤ ε * s.sumNorm`. -/
theorem ResetCdmpInv.norm_inner_sub_coeffRes_le [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {ε : ℝ} (hε : 0 ≤ ε) {d : ι → E} {x : E}
    {s : ResetCdmpState ι E} (h : ResetCdmpInv ε d x s) (p : ι) :
    ‖⟪d p, trueResidual d x (totalCoeff s)⟫_ℂ - s.coeffRes p‖ ≤ ε * s.sumNorm := by
  have htr : trueResidual d x (totalCoeff s) = s.resOut - TauCeti.synthesisMap ℂ d s.coeffIn := by
    rw [totalCoeff_def, trueResidual_add, h.resOut_eq]
  have hgram :
      TauCeti.analysisMap ℂ d (TauCeti.synthesisMap ℂ d s.coeffIn) =
        TauCeti.gramOperator ℂ d s.coeffIn := by
    simp [TauCeti.gramOperator_def]
  have hdiff :
      ⟪d p, trueResidual d x (totalCoeff s)⟫_ℂ - s.coeffRes p =
        -(matMulEuclidean (Matrix.gram ℂ d - hardThresholdGram ε d) s.coeffIn p) := by
    have h1 : ⟪d p, trueResidual d x (totalCoeff s)⟫_ℂ =
        TauCeti.analysisMap ℂ d (trueResidual d x (totalCoeff s)) p := by
      simp [TauCeti.analysisMap_apply]
    rw [h1, htr, map_sub, hgram, ← matMulEuclidean_gram, h.coeffRes_eq, matMulEuclidean_sub_left]
    simp only [PiLp.sub_apply]
    ring
  rw [hdiff, norm_neg]
  calc ‖matMulEuclidean (Matrix.gram ℂ d - hardThresholdGram ε d) s.coeffIn p‖
      ≤ ε * ∑ q, ‖s.coeffIn q‖ := norm_matMulEuclidean_gram_sub_hardThreshold_le hε d _ p
    _ ≤ ε * s.sumNorm := mul_le_mul_of_nonneg_left h.l1_coeffIn_le hε

theorem resetCdmpSeq_step [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (ε : ℝ) (d : ι → E) (sel : EuclideanSpace ℂ ι → ι)
    (shouldReset : ResetCdmpState ι E → Prop) (x : E) (k : ℕ) :
    (resetCdmpSeq ε d sel shouldReset x k).step = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [resetCdmpSeq_succ]
    by_cases h : shouldReset (resetCdmpSeq ε d sel shouldReset x k)
    · rw [resetCdmpStep_of_reset _ _ _ h, resetCdmpInnerStep_step, resetCdmpDoReset_step, ih]
    · rw [resetCdmpStep_of_not_reset _ _ _ h, resetCdmpInnerStep_step, ih]

theorem resetCdmpSeq_inv [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (ε : ℝ) (d : ι → E) (sel : EuclideanSpace ℂ ι → ι)
    (shouldReset : ResetCdmpState ι E → Prop) (x : E) (k : ℕ) :
    ResetCdmpInv ε d x (resetCdmpSeq ε d sel shouldReset x k) := by
  induction k with
  | zero => exact resetCdmpInit_inv ε d x
  | succ k ih =>
    rw [resetCdmpSeq_succ]
    by_cases h : shouldReset (resetCdmpSeq ε d sel shouldReset x k)
    · rw [resetCdmpStep_of_reset _ _ _ h]
      exact (ih.doReset).innerStep sel
    · rw [resetCdmpStep_of_not_reset _ _ _ h]
      exact ih.innerStep sel

end Algorithm2Defs

section Theorem2Helpers

private theorem coeffIn_eq_zero_of_sumNorm_eq_zero {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] {ε : ℝ} {d : ι → E} {x : E}
    {s : ResetCdmpState ι E} (hinv : ResetCdmpInv ε d x s) (hsum : s.sumNorm = 0) :
    s.coeffIn = 0 := by
  have hle : ∑ q, ‖s.coeffIn q‖ ≤ 0 := by simpa [hsum] using hinv.l1_coeffIn_le
  have heq : ∑ q, ‖s.coeffIn q‖ = 0 := le_antisymm hle (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  ext q
  have hq : ‖s.coeffIn q‖ = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ norm_nonneg (s.coeffIn j))).mp heq q
      (Finset.mem_univ q)
  simpa using norm_eq_zero.mp hq

private theorem not_resetCritAccum_of_sumNorm_zero {ι E : Type*} (ε δ : ℝ)
    (sel : EuclideanSpace ℂ ι → ι) {s : ResetCdmpState ι E} (hsum : s.sumNorm = 0) :
    ¬ resetCritAccum ε δ sel s := by
  rw [resetCritAccum_def, hsum, mul_zero]
  exact not_lt.mpr (norm_nonneg _)

end Theorem2Helpers

section Theorem2

variable {ι E : Type*} [Fintype ι] [Nonempty ι]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private theorem not_resetCrit_after_reset {ε δ η : ℝ} {d : ι → E} {x : E}
    {sel : EuclideanSpace ℂ ι → ι} (hsel : ∀ ϱ, IsMaxCoeffIndex ϱ (sel ϱ))
    (hparam : 2 * δ / (1 - (2 * δ + η)) < Real.sqrt (dictLambdaMin d))
    {s : ResetCdmpState ι E} (hinv : ResetCdmpInv ε d x s)
    (hk : s.kOut = s.step) (hsum : s.sumNorm = 0) :
    ¬ resetCritTight δ η (dictLambdaMin d) sel s ∧
      ¬ resetCritPrinted δ η (dictLambdaMin d) sel s := by
  have hc0 : s.coeffIn = 0 := coeffIn_eq_zero_of_sumNorm_eq_zero hinv hsum
  have hres : s.coeffRes = TauCeti.analysisMap ℂ d s.resOut := by
    rw [hinv.coeffRes_eq, hc0, matMulEuclidean_zero, sub_zero]
  set a := s.coeffRes (sel s.coeffRes)
  have hmax : dictMaxInnerSq d s.resOut ≤ ‖a‖ ^ 2 := by
    obtain ⟨q, hq⟩ := exists_eq_dictMaxInnerSq d s.resOut
    rw [← hq]
    have hq_le : ‖s.coeffRes q‖ ≤ ‖a‖ := (isMaxCoeffIndex_iff.mp (hsel s.coeffRes)) q
    have hq_eq : ‖⟪d q, s.resOut⟫_ℂ‖ = ‖s.coeffRes q‖ := by
      rw [hres]
      simp [TauCeti.analysisMap_apply]
    rw [hq_eq]
    exact pow_le_pow_left₀ (norm_nonneg _) hq_le 2
  have hlam := dictLambdaMin_mul_norm_sq_le d s.resOut
  have hsqrt_le : Real.sqrt (dictLambdaMin d) * ‖s.resOut‖ ≤ ‖a‖ := by
    have hsq : (Real.sqrt (dictLambdaMin d) * ‖s.resOut‖) ^ 2 ≤ ‖a‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (dictLambdaMin_nonneg d)]
      exact le_trans hlam hmax
    have hnn : 0 ≤ Real.sqrt (dictLambdaMin d) * ‖s.resOut‖ :=
      mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    nlinarith [norm_nonneg a]
  have hbound : 2 * δ / (1 - (2 * δ + η)) * ‖s.resOut‖ ≤ ‖a‖ :=
    le_trans (mul_le_mul_of_nonneg_right (le_of_lt hparam) (norm_nonneg _)) hsqrt_le
  have hexp0 : ((s.step : ℝ) - (s.kOut : ℝ)) / 2 = 0 := by simp [hk]
  have hexp0' : ((s.kOut : ℝ) - (s.step : ℝ)) / 2 = 0 := by simp [hk]
  constructor
  · rw [resetCritTight_def, hexp0, Real.rpow_zero, mul_one]
    exact not_lt.mpr hbound
  · rw [resetCritPrinted_def, hexp0', Real.rpow_zero, mul_one]
    exact not_lt.mpr hbound

/-- Core single-step contraction of Algorithm 2 (strict inequality whenever `r ≠ 0`). -/
private theorem resetCdmpInnerStep_decay [FiniteDimensional ℂ E] [Nontrivial E]
    {d : ι → E} (hd : IsNormalizedDict d) (hspan : Submodule.span ℂ (Set.range d) = ⊤)
    {sel : EuclideanSpace ℂ ι → ι} (hsel : ∀ ϱ, IsMaxCoeffIndex ϱ (sel ϱ))
    {x : E} {ε δ η : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδhalf : δ < 1 / 2)
    (hη0 : 0 < η) (hη : η < 1 - 2 * δ)
    {s : ResetCdmpState ι E} (hinv : ResetCdmpInv ε d x s)
    (hnot1 : ¬ resetCritAccum ε δ sel s)
    (hnot2 : ¬ resetCritTight δ η (dictLambdaMin d) sel s)
    (hrel : ‖trueResidual d x (totalCoeff s)‖ ^ 2 ≤
      (decayFactor δ η (dictLambdaMin d)) ^ (s.step - s.kOut) * ‖s.resOut‖ ^ 2) :
    (‖trueResidual d x (totalCoeff (resetCdmpInnerStep ε d sel s))‖ ^ 2 ≤
      decayFactor δ η (dictLambdaMin d) * ‖trueResidual d x (totalCoeff s)‖ ^ 2) ∧
    (trueResidual d x (totalCoeff s) ≠ 0 →
      ‖trueResidual d x (totalCoeff (resetCdmpInnerStep ε d sel s))‖ ^ 2 <
        decayFactor δ η (dictLambdaMin d) * ‖trueResidual d x (totalCoeff s)‖ ^ 2) := by
  set lam := dictLambdaMin d
  set q := decayFactor δ η lam
  set r := trueResidual d x (totalCoeff s)
  set p := sel s.coeffRes
  set a := s.coeffRes p
  set e := ε * s.sumNorm
  have hlam0 : 0 < lam := dictLambdaMin_pos_of_span_eq_top hspan
  have hlam1 : lam ≤ 1 := dictLambdaMin_le_one hd
  have hq0 : 0 < q := decayFactor_pos hδ0 hη0 hη hlam1
  have hden : 0 < 1 - (2 * δ + η) := by linarith
  have he_nn : 0 ≤ e := mul_nonneg (le_of_lt hε) hinv.sumNorm_nonneg
  have h1 : (ε / δ) * s.sumNorm ≤ ‖a‖ := not_lt.mp hnot1
  have he_le : e ≤ δ * ‖a‖ := by
    have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt hδ0)
    have hsimp : δ * (ε / δ * s.sumNorm) = e := by
      dsimp only [e]
      field_simp [ne_of_gt hδ0]
    linarith
  have h2_raw :
      (2 * δ * q ^ (((s.step : ℝ) - (s.kOut : ℝ)) / 2) / (1 - (2 * δ + η))) * ‖s.resOut‖ ≤
        ‖a‖ := not_lt.mp hnot2
  have hnorm_rel : ‖r‖ ≤ q ^ (((s.step : ℝ) - (s.kOut : ℝ)) / 2) * ‖s.resOut‖ := by
    have hsq_eq : (q ^ (((s.step : ℝ) - (s.kOut : ℝ)) / 2)) ^ 2 = q ^ (s.step - s.kOut) := by
      rw [← Nat.cast_sub hinv.kOut_le_step, ← Real.rpow_natCast _ 2,
        ← Real.rpow_mul (le_of_lt hq0)]
      have hexp : ((s.step - s.kOut : ℕ) : ℝ) / 2 * (2 : ℕ) = ((s.step - s.kOut : ℕ) : ℝ) := by
        push_cast
        ring
      rw [hexp, Real.rpow_natCast]
    have hsq : ‖r‖ ^ 2 ≤ (q ^ (((s.step : ℝ) - (s.kOut : ℝ)) / 2) * ‖s.resOut‖) ^ 2 := by
      rw [mul_pow, hsq_eq]
      exact hrel
    have hnn : 0 ≤ q ^ (((s.step : ℝ) - (s.kOut : ℝ)) / 2) * ‖s.resOut‖ :=
      mul_nonneg (Real.rpow_nonneg (le_of_lt hq0) _) (norm_nonneg _)
    nlinarith [norm_nonneg r]
  have h2 : 2 * δ * ‖r‖ ≤ (1 - (2 * δ + η)) * ‖a‖ := by
    have hc : 2 * δ / (1 - (2 * δ + η)) * ‖r‖ ≤ ‖a‖ := by
      calc 2 * δ / (1 - (2 * δ + η)) * ‖r‖
          ≤ 2 * δ / (1 - (2 * δ + η)) *
              (q ^ (((s.step : ℝ) - (s.kOut : ℝ)) / 2) * ‖s.resOut‖) :=
            mul_le_mul_of_nonneg_left hnorm_rel (by positivity)
        _ = (2 * δ * q ^ (((s.step : ℝ) - (s.kOut : ℝ)) / 2) / (1 - (2 * δ + η))) * ‖s.resOut‖ :=
            by ring
        _ ≤ ‖a‖ := h2_raw
    have hmul := mul_le_mul_of_nonneg_left hc (le_of_lt hden)
    have hsimp : (1 - (2 * δ + η)) * (2 * δ / (1 - (2 * δ + η)) * ‖r‖) = 2 * δ * ‖r‖ := by
      field_simp [ne_of_gt hden]
    linarith
  have hmax_le : dictMaxInnerSq d r ≤ ((1 + δ) * ‖a‖) ^ 2 := by
    obtain ⟨j, hj⟩ := exists_eq_dictMaxInnerSq d r
    rw [← hj]
    have happrox_j : ‖⟪d j, r⟫_ℂ - s.coeffRes j‖ ≤ e :=
      hinv.norm_inner_sub_coeffRes_le (le_of_lt hε) j
    have htri : ‖⟪d j, r⟫_ℂ‖ ≤ (1 + δ) * ‖a‖ := by
      have hsub : ‖⟪d j, r⟫_ℂ‖ - ‖s.coeffRes j‖ ≤ ‖⟪d j, r⟫_ℂ - s.coeffRes j‖ :=
        norm_sub_norm_le _ _
      have hsel_j : ‖s.coeffRes j‖ ≤ ‖a‖ := (isMaxCoeffIndex_iff.mp (hsel s.coeffRes)) j
      linarith
    exact pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hlam_a : (1 + δ)⁻¹ ^ 2 * lam * ‖r‖ ^ 2 ≤ ‖a‖ ^ 2 := by
    have hlam_r := le_trans (dictLambdaMin_mul_norm_sq_le d r) hmax_le
    have h1pδ : (0 : ℝ) < 1 + δ := by linarith
    have hmul := mul_le_mul_of_nonneg_left hlam_r (sq_nonneg (1 + δ)⁻¹)
    have hcancel : (1 + δ)⁻¹ ^ 2 * ((1 + δ) * ‖a‖) ^ 2 = ‖a‖ ^ 2 := by
      field_simp [ne_of_gt h1pδ]
    linarith
  have happrox_p : ‖⟪d p, r⟫_ℂ - a‖ ≤ e := hinv.norm_inner_sub_coeffRes_le (le_of_lt hε) p
  have hstep_eq : trueResidual d x (totalCoeff (resetCdmpInnerStep ε d sel s)) = r - a • d p :=
    trueResidual_totalCoeff_innerStep ε d sel x s
  have hstrict : r ≠ 0 → ‖r - a • d p‖ ^ 2 < q * ‖r‖ ^ 2 := by
    intro hr
    have hr_sq_pos : 0 < ‖r‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hr)
    have ha_sq_pos : 0 < ‖a‖ ^ 2 := lt_of_lt_of_le (by positivity) hlam_a
    have ha_pos : 0 < ‖a‖ := by nlinarith [norm_nonneg a]
    have hquad :=
      singleStep_norm_sub_sq_lt_quad (hd.norm_eq_one p) hr ha_pos he_nn happrox_p hδ0 hδhalf he_le
    have hcross : 2 * δ * ‖a‖ * ‖r‖ ≤ (1 - (2 * δ + η)) * ‖a‖ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left h2 (norm_nonneg a)
      linarith
    have hη_bound : η * (1 + δ)⁻¹ ^ 2 * lam * ‖r‖ ^ 2 ≤ η * ‖a‖ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hlam_a (le_of_lt hη0)
      linarith
    have hq_exp : q * ‖r‖ ^ 2 = ‖r‖ ^ 2 - η * (1 + δ)⁻¹ ^ 2 * lam * ‖r‖ ^ 2 := by
      dsimp only [q]
      rw [decayFactor_def]
      ring
    linarith
  rw [hstep_eq]
  refine ⟨?_, hstrict⟩
  by_cases hr : r = 0
  · have ha0_norm : ‖a‖ = 0 := by
      have hzero : ‖a‖ ≤ e := by simpa [hr] using happrox_p
      nlinarith [norm_nonneg a]
    have ha0 : a = 0 := norm_eq_zero.mp ha0_norm
    simp [hr, ha0]
  · exact le_of_lt (hstrict hr)

/-- Helper transferring relative-bound and contraction hypotheses across `resetCdmpStep`. -/
private theorem resetCdmpStep_decay [FiniteDimensional ℂ E] [Nontrivial E]
    {d : ι → E} (hd : IsNormalizedDict d) (hspan : Submodule.span ℂ (Set.range d) = ⊤)
    {sel : EuclideanSpace ℂ ι → ι} (hsel : ∀ ϱ, IsMaxCoeffIndex ϱ (sel ϱ))
    {shouldReset : ResetCdmpState ι E → Prop} {x : E} {ε δ η : ℝ}
    (hε : 0 < ε) (hδ0 : 0 < δ) (hδhalf : δ < 1 / 2) (hη0 : 0 < η) (hη : η < 1 - 2 * δ)
    (hparam : 2 * δ / (1 - (2 * δ + η)) < Real.sqrt (dictLambdaMin d))
    (hcrit1 : ∀ s, resetCritAccum ε δ sel s → shouldReset s)
    (hcrit2 : ∀ s, resetCritTight δ η (dictLambdaMin d) sel s → shouldReset s)
    {s : ResetCdmpState ι E} (hinv : ResetCdmpInv ε d x s)
    (hrel : ‖trueResidual d x (totalCoeff s)‖ ^ 2 ≤
      (decayFactor δ η (dictLambdaMin d)) ^ (s.step - s.kOut) * ‖s.resOut‖ ^ 2) :
    let s1 := resetCdmpStep ε d sel shouldReset s
    (‖trueResidual d x (totalCoeff s1)‖ ^ 2 ≤
      decayFactor δ η (dictLambdaMin d) * ‖trueResidual d x (totalCoeff s)‖ ^ 2) ∧
    (trueResidual d x (totalCoeff s) ≠ 0 →
      ‖trueResidual d x (totalCoeff s1)‖ ^ 2 <
        decayFactor δ η (dictLambdaMin d) * ‖trueResidual d x (totalCoeff s)‖ ^ 2) ∧
    (‖trueResidual d x (totalCoeff s1)‖ ^ 2 ≤
      (decayFactor δ η (dictLambdaMin d)) ^ (s1.step - s1.kOut) * ‖s1.resOut‖ ^ 2) := by
  have hq0 : 0 ≤ decayFactor δ η (dictLambdaMin d) :=
    le_of_lt (decayFactor_pos hδ0 hη0 hη (dictLambdaMin_le_one hd))
  by_cases hres : shouldReset s
  · have hstep_eq : resetCdmpStep ε d sel shouldReset s =
        resetCdmpInnerStep ε d sel (resetCdmpDoReset d s) :=
      resetCdmpStep_of_reset ε d sel hres
    have hnot1 : ¬ resetCritAccum ε δ sel (resetCdmpDoReset d s) :=
      not_resetCritAccum_of_sumNorm_zero ε δ sel (resetCdmpDoReset_sumNorm d s)
    have hnot2 : ¬ resetCritTight δ η (dictLambdaMin d) sel (resetCdmpDoReset d s) :=
      (not_resetCrit_after_reset hsel hparam hinv.doReset rfl (resetCdmpDoReset_sumNorm d s)).1
    have hrel' : ‖trueResidual d x (totalCoeff (resetCdmpDoReset d s))‖ ^ 2 ≤
        (decayFactor δ η (dictLambdaMin d)) ^
          ((resetCdmpDoReset d s).step - (resetCdmpDoReset d s).kOut) *
          ‖(resetCdmpDoReset d s).resOut‖ ^ 2 := by
      rw [resetCdmpDoReset_step, resetCdmpDoReset_kOut, Nat.sub_self, pow_zero, one_mul,
        totalCoeff_resetCdmpDoReset, resetCdmpDoReset_resOut, totalCoeff_def, trueResidual_add,
        hinv.resOut_eq]
    have hdec := resetCdmpInnerStep_decay hd hspan hsel hε hδ0 hδhalf hη0 hη
      hinv.doReset hnot1 hnot2 hrel'
    dsimp only
    rw [hstep_eq, ← totalCoeff_resetCdmpDoReset d s]
    refine ⟨hdec.1, hdec.2, ?_⟩
    rw [resetCdmpInnerStep_step, resetCdmpInnerStep_kOut, resetCdmpInnerStep_resOut,
      resetCdmpDoReset_step, resetCdmpDoReset_kOut, Nat.add_sub_cancel_left, pow_one,
      resetCdmpDoReset_resOut]
    have heq : trueResidual d x (totalCoeff s) = s.resOut - TauCeti.synthesisMap ℂ d s.coeffIn := by
      rw [totalCoeff_def, trueResidual_add, hinv.resOut_eq]
    rw [← heq]
    simpa [totalCoeff_resetCdmpDoReset] using hdec.1
  · have hstep_eq : resetCdmpStep ε d sel shouldReset s = resetCdmpInnerStep ε d sel s :=
      resetCdmpStep_of_not_reset ε d sel hres
    have hnot1 : ¬ resetCritAccum ε δ sel s := fun h ↦ hres (hcrit1 s h)
    have hnot2 : ¬ resetCritTight δ η (dictLambdaMin d) sel s := fun h ↦ hres (hcrit2 s h)
    have hdec := resetCdmpInnerStep_decay hd hspan hsel hε hδ0 hδhalf hη0 hη hinv hnot1 hnot2 hrel
    dsimp only
    rw [hstep_eq]
    refine ⟨hdec.1, hdec.2, ?_⟩
    rw [resetCdmpInnerStep_step, resetCdmpInnerStep_kOut, resetCdmpInnerStep_resOut]
    have hsub : s.step + 1 - s.kOut = (s.step - s.kOut) + 1 := by
      have := hinv.kOut_le_step
      omega
    rw [hsub, pow_succ' (decayFactor δ η (dictLambdaMin d)) (s.step - s.kOut), mul_assoc]
    exact le_trans hdec.1 (mul_le_mul_of_nonneg_left hrel hq0)

/-- Relative residual bound from the most recent reset point in Algorithm 2 (`eq:exponentialEst`):
`‖r_k‖ ^ 2 ≤ q ^ (k - k^{out}) * ‖r^{out}‖ ^ 2`. -/
theorem resetCdmp_residual_rel_bound [FiniteDimensional ℂ E] [Nontrivial E]
    {d : ι → E} (hd : IsNormalizedDict d) (hspan : Submodule.span ℂ (Set.range d) = ⊤)
    {sel : EuclideanSpace ℂ ι → ι} (hsel : ∀ ϱ, IsMaxCoeffIndex ϱ (sel ϱ))
    {shouldReset : ResetCdmpState ι E → Prop} (x : E) {ε δ η : ℝ}
    (hε : 0 < ε) (hδ0 : 0 < δ) (hδhalf : δ < 1 / 2) (hη0 : 0 < η) (hη : η < 1 - 2 * δ)
    (hparam : 2 * δ / (1 - (2 * δ + η)) < Real.sqrt (dictLambdaMin d))
    (hcrit1 : ∀ s, resetCritAccum ε δ sel s → shouldReset s)
    (hcrit2 : ∀ s, resetCritTight δ η (dictLambdaMin d) sel s → shouldReset s) (k : ℕ) :
    ‖trueResidual d x (totalCoeff (resetCdmpSeq ε d sel shouldReset x k))‖ ^ 2 ≤
      (decayFactor δ η (dictLambdaMin d)) ^
        (k - (resetCdmpSeq ε d sel shouldReset x k).kOut) *
        ‖(resetCdmpSeq ε d sel shouldReset x k).resOut‖ ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hinv := resetCdmpSeq_inv ε d sel shouldReset x k
    have hstep := resetCdmpSeq_step ε d sel shouldReset x k
    have hrel : ‖trueResidual d x (totalCoeff (resetCdmpSeq ε d sel shouldReset x k))‖ ^ 2 ≤
        (decayFactor δ η (dictLambdaMin d)) ^
          ((resetCdmpSeq ε d sel shouldReset x k).step -
            (resetCdmpSeq ε d sel shouldReset x k).kOut) *
          ‖(resetCdmpSeq ε d sel shouldReset x k).resOut‖ ^ 2 := by
      simpa [hstep] using ih
    have h := (resetCdmpStep_decay hd hspan hsel hε hδ0 hδhalf hη0 hη hparam hcrit1 hcrit2
      hinv hrel).2.2
    have hstep1 := resetCdmpSeq_step ε d sel shouldReset x (k + 1)
    rw [resetCdmpSeq_succ] at hstep1 ⊢
    simpa [hstep1] using h

/-- **Theorem 2** (`thm:Resdecrease2`, non-strict form valid for all residuals including `r_k = 0`):
`‖r_{k+1}‖ ^ 2 ≤ q * ‖r_k‖ ^ 2` for all `k : ℕ`. -/
theorem resetCdmp_residual_decrease_le [FiniteDimensional ℂ E] [Nontrivial E]
    {d : ι → E} (hd : IsNormalizedDict d) (hspan : Submodule.span ℂ (Set.range d) = ⊤)
    {sel : EuclideanSpace ℂ ι → ι} (hsel : ∀ ϱ, IsMaxCoeffIndex ϱ (sel ϱ))
    {shouldReset : ResetCdmpState ι E → Prop} (x : E) {ε δ η : ℝ}
    (hε : 0 < ε) (hδ0 : 0 < δ) (hδhalf : δ < 1 / 2) (hη0 : 0 < η) (hη : η < 1 - 2 * δ)
    (hparam : 2 * δ / (1 - (2 * δ + η)) < Real.sqrt (dictLambdaMin d))
    (hcrit1 : ∀ s, resetCritAccum ε δ sel s → shouldReset s)
    (hcrit2 : ∀ s, resetCritTight δ η (dictLambdaMin d) sel s → shouldReset s) (k : ℕ) :
    ‖trueResidual d x (totalCoeff (resetCdmpSeq ε d sel shouldReset x (k + 1)))‖ ^ 2 ≤
      decayFactor δ η (dictLambdaMin d) *
        ‖trueResidual d x (totalCoeff (resetCdmpSeq ε d sel shouldReset x k))‖ ^ 2 := by
  have hinv := resetCdmpSeq_inv ε d sel shouldReset x k
  have hstep := resetCdmpSeq_step ε d sel shouldReset x k
  have hrel :=
    resetCdmp_residual_rel_bound hd hspan hsel x hε hδ0 hδhalf hη0 hη hparam hcrit1 hcrit2 k
  rw [resetCdmpSeq_succ]
  exact (resetCdmpStep_decay hd hspan hsel hε hδ0 hδhalf hη0 hη hparam hcrit1 hcrit2 hinv
    (by simpa [hstep] using hrel)).1

/-- **Theorem 2** (`thm:Resdecrease2`, sharp strict form): whenever `r_k ≠ 0`,
`‖r_{k+1}‖ ^ 2 < (1 - η * (1 + δ)⁻¹ ^ 2 * λ_min) * ‖r_k‖ ^ 2`. -/
theorem resetCdmp_residual_decrease_lt [FiniteDimensional ℂ E] [Nontrivial E]
    {d : ι → E} (hd : IsNormalizedDict d) (hspan : Submodule.span ℂ (Set.range d) = ⊤)
    {sel : EuclideanSpace ℂ ι → ι} (hsel : ∀ ϱ, IsMaxCoeffIndex ϱ (sel ϱ))
    {shouldReset : ResetCdmpState ι E → Prop} (x : E) {ε δ η : ℝ}
    (hε : 0 < ε) (hδ0 : 0 < δ) (hδhalf : δ < 1 / 2) (hη0 : 0 < η) (hη : η < 1 - 2 * δ)
    (hparam : 2 * δ / (1 - (2 * δ + η)) < Real.sqrt (dictLambdaMin d))
    (hcrit1 : ∀ s, resetCritAccum ε δ sel s → shouldReset s)
    (hcrit2 : ∀ s, resetCritTight δ η (dictLambdaMin d) sel s → shouldReset s) (k : ℕ)
    (hr : trueResidual d x (totalCoeff (resetCdmpSeq ε d sel shouldReset x k)) ≠ 0) :
    ‖trueResidual d x (totalCoeff (resetCdmpSeq ε d sel shouldReset x (k + 1)))‖ ^ 2 <
      decayFactor δ η (dictLambdaMin d) *
        ‖trueResidual d x (totalCoeff (resetCdmpSeq ε d sel shouldReset x k))‖ ^ 2 := by
  have hinv := resetCdmpSeq_inv ε d sel shouldReset x k
  have hstep := resetCdmpSeq_step ε d sel shouldReset x k
  have hrel :=
    resetCdmp_residual_rel_bound hd hspan hsel x hε hδ0 hδhalf hη0 hη hparam hcrit1 hcrit2 k
  rw [resetCdmpSeq_succ]
  exact (resetCdmpStep_decay hd hspan hsel hε hδ0 hδhalf hη0 hη hparam hcrit1 hcrit2 hinv
    (by simpa [hstep] using hrel)).2.1 hr

/-- Global exponential residual decay (`eq:exponentialEst`):
`‖r_k‖ ^ 2 ≤ q ^ k * ‖x‖ ^ 2` for all `k : ℕ`. -/
theorem resetCdmp_residual_exp_bound [FiniteDimensional ℂ E] [Nontrivial E]
    {d : ι → E} (hd : IsNormalizedDict d) (hspan : Submodule.span ℂ (Set.range d) = ⊤)
    {sel : EuclideanSpace ℂ ι → ι} (hsel : ∀ ϱ, IsMaxCoeffIndex ϱ (sel ϱ))
    {shouldReset : ResetCdmpState ι E → Prop} (x : E) {ε δ η : ℝ}
    (hε : 0 < ε) (hδ0 : 0 < δ) (hδhalf : δ < 1 / 2) (hη0 : 0 < η) (hη : η < 1 - 2 * δ)
    (hparam : 2 * δ / (1 - (2 * δ + η)) < Real.sqrt (dictLambdaMin d))
    (hcrit1 : ∀ s, resetCritAccum ε δ sel s → shouldReset s)
    (hcrit2 : ∀ s, resetCritTight δ η (dictLambdaMin d) sel s → shouldReset s) (k : ℕ) :
    ‖trueResidual d x (totalCoeff (resetCdmpSeq ε d sel shouldReset x k))‖ ^ 2 ≤
      (decayFactor δ η (dictLambdaMin d)) ^ k * ‖x‖ ^ 2 := by
  have hq0 : 0 ≤ decayFactor δ η (dictLambdaMin d) :=
    le_of_lt (decayFactor_pos hδ0 hη0 hη (dictLambdaMin_le_one hd))
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ' (decayFactor δ η (dictLambdaMin d)) k, mul_assoc]
    exact le_trans
      (resetCdmp_residual_decrease_le hd hspan hsel x hε hδ0 hδhalf hη0 hη hparam hcrit1 hcrit2 k)
      (mul_le_mul_of_nonneg_left ih hq0)

private theorem resetCdmpSeq_eq_printed_or_tight [FiniteDimensional ℂ E] [Nontrivial E]
    {d : ι → E} (hd : IsNormalizedDict d) (hspan : Submodule.span ℂ (Set.range d) = ⊤)
    (sel : EuclideanSpace ℂ ι → ι) (x : E) {ε δ η : ℝ}
    (hδ0 : 0 < δ) (hη0 : 0 < η) (hη : η < 1 - 2 * δ) (k : ℕ) :
    let printed : ResetCdmpState ι E → Prop :=
      fun s ↦ resetCritAccum ε δ sel s ∨ resetCritPrinted δ η (dictLambdaMin d) sel s
    resetCdmpSeq ε d sel printed x k =
      resetCdmpSeq ε d sel
        (fun s ↦ printed s ∨ resetCritTight δ η (dictLambdaMin d) sel s) x k := by
  intro printed
  have hlam0 := dictLambdaMin_pos_of_span_eq_top hspan
  have hq0 := decayFactor_pos hδ0 hη0 hη (dictLambdaMin_le_one hd)
  have hq1 := decayFactor_lt_one hδ0 hη0 hlam0
  have hden : 0 < 1 - (2 * δ + η) := by linarith
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [resetCdmpSeq_succ, resetCdmpSeq_succ, ← ih]
    set s := resetCdmpSeq ε d sel printed x k
    have hinv := resetCdmpSeq_inv ε d sel printed x k
    by_cases h : printed s
    · rw [resetCdmpStep_of_reset _ _ _ h, resetCdmpStep_of_reset _ _ _ (Or.inl h)]
    · have hnot : ¬ (printed s ∨ resetCritTight δ η (dictLambdaMin d) sel s) := by
        rintro (hp | ht)
        · exact h hp
        · exact h (Or.inr (resetCritTight_imp_resetCritPrinted hδ0 hden hq0 hq1 sel
            hinv.kOut_le_step ht))
      rw [resetCdmpStep_of_not_reset _ _ _ h, resetCdmpStep_of_not_reset _ _ _ hnot]

/-- Specialization of Theorem 2 (`thm:Resdecrease2`) to the verbatim printed reset criterion
`resetCritAccum ∨ resetCritPrinted` (`eq:crit1`). -/
theorem resetCdmp_residual_decrease_printed_lt [FiniteDimensional ℂ E] [Nontrivial E]
    {d : ι → E} (hd : IsNormalizedDict d) (hspan : Submodule.span ℂ (Set.range d) = ⊤)
    {sel : EuclideanSpace ℂ ι → ι} (hsel : ∀ ϱ, IsMaxCoeffIndex ϱ (sel ϱ))
    (x : E) {ε δ η : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδhalf : δ < 1 / 2)
    (hη0 : 0 < η) (hη : η < 1 - 2 * δ)
    (hparam : 2 * δ / (1 - (2 * δ + η)) < Real.sqrt (dictLambdaMin d)) (k : ℕ)
    (hr : trueResidual d x (totalCoeff (resetCdmpSeq ε d sel
      (fun s ↦ resetCritAccum ε δ sel s ∨ resetCritPrinted δ η (dictLambdaMin d) sel s) x k)) ≠
      0) :
    ‖trueResidual d x (totalCoeff (resetCdmpSeq ε d sel
      (fun s ↦ resetCritAccum ε δ sel s ∨ resetCritPrinted δ η (dictLambdaMin d) sel s)
      x (k + 1)))‖ ^ 2 <
      decayFactor δ η (dictLambdaMin d) *
        ‖trueResidual d x (totalCoeff (resetCdmpSeq ε d sel
          (fun s ↦ resetCritAccum ε δ sel s ∨ resetCritPrinted δ η (dictLambdaMin d) sel s)
          x k))‖ ^ 2 := by
  have heq := fun n ↦ resetCdmpSeq_eq_printed_or_tight hd hspan sel x (ε := ε) hδ0 hη0 hη n
  rw [heq (k + 1), heq k]
  exact resetCdmp_residual_decrease_lt hd hspan hsel x hε hδ0 hδhalf hη0 hη hparam
    (fun s h ↦ Or.inl (Or.inl h)) (fun s h ↦ Or.inr h) k (by rwa [← heq k])

/-- Global exponential bound for the verbatim printed reset criterion `eq:crit1`. -/
theorem resetCdmp_residual_exp_bound_printed [FiniteDimensional ℂ E] [Nontrivial E]
    {d : ι → E} (hd : IsNormalizedDict d) (hspan : Submodule.span ℂ (Set.range d) = ⊤)
    {sel : EuclideanSpace ℂ ι → ι} (hsel : ∀ ϱ, IsMaxCoeffIndex ϱ (sel ϱ))
    (x : E) {ε δ η : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδhalf : δ < 1 / 2)
    (hη0 : 0 < η) (hη : η < 1 - 2 * δ)
    (hparam : 2 * δ / (1 - (2 * δ + η)) < Real.sqrt (dictLambdaMin d)) (k : ℕ) :
    ‖trueResidual d x (totalCoeff (resetCdmpSeq ε d sel
      (fun s ↦ resetCritAccum ε δ sel s ∨ resetCritPrinted δ η (dictLambdaMin d) sel s) x k))‖ ^ 2 ≤
      (decayFactor δ η (dictLambdaMin d)) ^ k * ‖x‖ ^ 2 := by
  rw [resetCdmpSeq_eq_printed_or_tight hd hspan sel x (ε := ε) hδ0 hη0 hη k]
  exact resetCdmp_residual_exp_bound hd hspan hsel x hε hδ0 hδhalf hη0 hη hparam
    (fun s h ↦ Or.inl (Or.inl h)) (fun s h ↦ Or.inr h) k

end Theorem2

section Alg2OuterDefs

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Repeated application of `resetCdmpInnerStep` for `n` iterations starting from state `s`. -/
noncomputable def resetCdmpInnerIter (ε : ℝ) (d : ι → E) (sel : EuclideanSpace ℂ ι → ι)
    (s : ResetCdmpState ι E) : ℕ → ResetCdmpState ι E
  | 0 => s
  | n + 1 => resetCdmpInnerStep ε d sel (resetCdmpInnerIter ε d sel s n)

@[simp]
theorem resetCdmpInnerIter_zero (ε : ℝ) (d : ι → E) (sel : EuclideanSpace ℂ ι → ι)
    (s : ResetCdmpState ι E) : resetCdmpInnerIter ε d sel s 0 = s := by rfl

@[simp]
theorem resetCdmpInnerIter_succ (ε : ℝ) (d : ι → E) (sel : EuclideanSpace ℂ ι → ι)
    (s : ResetCdmpState ι E) (n : ℕ) :
    resetCdmpInnerIter ε d sel s (n + 1) =
      resetCdmpInnerStep ε d sel (resetCdmpInnerIter ε d sel s n) := by rfl

theorem resetCdmpInnerIter_step (ε : ℝ) (d : ι → E) (sel : EuclideanSpace ℂ ι → ι)
    (s : ResetCdmpState ι E) (n : ℕ) :
    (resetCdmpInnerIter ε d sel s n).step = s.step + n := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih, add_assoc]

theorem resetCdmpInnerIter_kOut (ε : ℝ) (d : ι → E) (sel : EuclideanSpace ℂ ι → ι)
    (s : ResetCdmpState ι E) (n : ℕ) :
    (resetCdmpInnerIter ε d sel s n).kOut = s.kOut := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih]

theorem resetCdmpInnerIter_resOut (ε : ℝ) (d : ι → E) (sel : EuclideanSpace ℂ ι → ι)
    (s : ResetCdmpState ι E) (n : ℕ) :
    (resetCdmpInnerIter ε d sel s n).resOut = s.resOut := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih]

theorem resetCdmpInnerIter_inv {ε : ℝ} {d : ι → E} {x : E} (sel : EuclideanSpace ℂ ι → ι)
    {s : ResetCdmpState ι E} (hinv : ResetCdmpInv ε d x s) (n : ℕ) :
    ResetCdmpInv ε d x (resetCdmpInnerIter ε d sel s n) := by
  induction n with
  | zero => exact hinv
  | succ n ih => exact ih.innerStep sel

/-- Inner `while` loop of Algorithm 2 (`alg:appCDMPwReinit`, Step 1): advances by
`resetCdmpInnerStep` until `shouldReset` holds (leaving `s` unchanged if `shouldReset` never
holds). -/
noncomputable def alg2InnerLoop (ε : ℝ) (d : ι → E) (sel : EuclideanSpace ℂ ι → ι)
    (shouldReset : ResetCdmpState ι E → Prop) (s : ResetCdmpState ι E) : ResetCdmpState ι E := by
  classical
  exact if h : ∃ n, shouldReset (resetCdmpInnerIter ε d sel s n) then
    resetCdmpInnerIter ε d sel s (Nat.find h)
  else s

theorem exists_alg2InnerLoop_eq (ε : ℝ) (d : ι → E) (sel : EuclideanSpace ℂ ι → ι)
    {shouldReset : ResetCdmpState ι E → Prop} {s : ResetCdmpState ι E}
    (h : ∃ n, shouldReset (resetCdmpInnerIter ε d sel s n)) :
    ∃ n, alg2InnerLoop ε d sel shouldReset s = resetCdmpInnerIter ε d sel s n ∧
      shouldReset (resetCdmpInnerIter ε d sel s n) ∧
      ∀ j < n, ¬ shouldReset (resetCdmpInnerIter ε d sel s j) := by
  classical
  refine ⟨Nat.find h, ?_, Nat.find_spec h, fun j hj ↦ Nat.find_min h hj⟩
  simp [alg2InnerLoop, h]

/-- One outer iteration of Algorithm 2 (`alg:appCDMPwReinit`): leaves `s` unchanged if
`shouldStop` holds, otherwise runs Step 1 (`alg2InnerLoop`) followed by Step 2
(`resetCdmpDoReset`). -/
noncomputable def alg2OuterStep (ε : ℝ) (d : ι → E) (sel : EuclideanSpace ℂ ι → ι)
    (shouldStop shouldReset : ResetCdmpState ι E → Prop) (s : ResetCdmpState ι E) :
    ResetCdmpState ι E := by
  classical
  exact if shouldStop s then s else resetCdmpDoReset d (alg2InnerLoop ε d sel shouldReset s)

theorem alg2OuterStep_of_stop (ε : ℝ) (d : ι → E) (sel : EuclideanSpace ℂ ι → ι)
    {shouldStop shouldReset : ResetCdmpState ι E → Prop} {s : ResetCdmpState ι E}
    (h : shouldStop s) :
    alg2OuterStep ε d sel shouldStop shouldReset s = s := by
  classical
  simp [alg2OuterStep, h]

theorem alg2OuterStep_of_not_stop (ε : ℝ) (d : ι → E) (sel : EuclideanSpace ℂ ι → ι)
    {shouldStop shouldReset : ResetCdmpState ι E → Prop} {s : ResetCdmpState ι E}
    (h : ¬ shouldStop s) :
    alg2OuterStep ε d sel shouldStop shouldReset s =
      resetCdmpDoReset d (alg2InnerLoop ε d sel shouldReset s) := by
  classical
  simp [alg2OuterStep, h]

/-- Sequence of outer-loop states of Algorithm 2 (`alg:appCDMPwReinit`), indexed by outer
iteration count `l`. -/
noncomputable def alg2OuterSeq (ε : ℝ) (d : ι → E) (sel : EuclideanSpace ℂ ι → ι)
    (shouldStop shouldReset : ResetCdmpState ι E → Prop) (x : E) : ℕ → ResetCdmpState ι E
  | 0 => resetCdmpInit d x
  | l + 1 => alg2OuterStep ε d sel shouldStop shouldReset
      (alg2OuterSeq ε d sel shouldStop shouldReset x l)

@[simp]
theorem alg2OuterSeq_zero (ε : ℝ) (d : ι → E) (sel : EuclideanSpace ℂ ι → ι)
    (shouldStop shouldReset : ResetCdmpState ι E → Prop) (x : E) :
    alg2OuterSeq ε d sel shouldStop shouldReset x 0 = resetCdmpInit d x := by rfl

@[simp]
theorem alg2OuterSeq_succ (ε : ℝ) (d : ι → E) (sel : EuclideanSpace ℂ ι → ι)
    (shouldStop shouldReset : ResetCdmpState ι E → Prop) (x : E) (l : ℕ) :
    alg2OuterSeq ε d sel shouldStop shouldReset x (l + 1) =
      alg2OuterStep ε d sel shouldStop shouldReset
        (alg2OuterSeq ε d sel shouldStop shouldReset x l) := by rfl

end Alg2OuterDefs

section Corollary3

/-- Logarithmic step bound (`eq:crit3`): if `0 < q < 1`, `0 < tol`, and
`k > log tol / log q`, then `q ^ k < tol`. -/
theorem pow_lt_of_gt_log_div_log {q tol : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (htol0 : 0 < tol)
    {k : ℕ} (hk : (k : ℝ) > Real.log tol / Real.log q) :
    q ^ k < tol := by
  have hlogq : Real.log q < 0 := Real.log_neg hq0 hq1
  have hmul : (k : ℝ) * Real.log q < Real.log tol := by
    have h1 := mul_lt_mul_of_neg_right hk hlogq
    have hsimp : Real.log tol / Real.log q * Real.log q = Real.log tol :=
      div_mul_cancel₀ _ (ne_of_lt hlogq)
    linarith
  have hexp := Real.exp_lt_exp.mpr hmul
  rw [Real.exp_log htol0, mul_comm, ← Real.rpow_def_of_pos hq0, Real.rpow_natCast] at hexp
  exact hexp

variable {ι E : Type*} [Fintype ι] [Nonempty ι]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Companion to Corollary 3 directly on `resetCdmpSeq`: once `k > log tol / log q`, the squared
true residual satisfies `‖r_k‖ ^ 2 ≤ tol * ‖x‖ ^ 2` (and strict `<` whenever `x ≠ 0`). -/
theorem resetCdmp_error_le_tol_of_gt [FiniteDimensional ℂ E] [Nontrivial E]
    {d : ι → E} (hd : IsNormalizedDict d) (hspan : Submodule.span ℂ (Set.range d) = ⊤)
    {sel : EuclideanSpace ℂ ι → ι} (hsel : ∀ ϱ, IsMaxCoeffIndex ϱ (sel ϱ))
    {shouldReset : ResetCdmpState ι E → Prop} (x : E) {ε δ η tol : ℝ}
    (hε : 0 < ε) (hδ0 : 0 < δ) (hδhalf : δ < 1 / 2) (hη0 : 0 < η) (hη : η < 1 - 2 * δ)
    (hparam : 2 * δ / (1 - (2 * δ + η)) < Real.sqrt (dictLambdaMin d))
    (htol0 : 0 < tol)
    (hcrit1 : ∀ s, resetCritAccum ε δ sel s → shouldReset s)
    (hcrit2 : ∀ s, resetCritTight δ η (dictLambdaMin d) sel s → shouldReset s)
    {k : ℕ} (hk : (k : ℝ) > Real.log tol / Real.log (decayFactor δ η (dictLambdaMin d))) :
    ‖trueResidual d x (totalCoeff (resetCdmpSeq ε d sel shouldReset x k))‖ ^ 2 ≤ tol * ‖x‖ ^ 2 ∧
      (x ≠ 0 →
        ‖trueResidual d x (totalCoeff (resetCdmpSeq ε d sel shouldReset x k))‖ ^ 2 <
          tol * ‖x‖ ^ 2) := by
  have hlam0 := dictLambdaMin_pos_of_span_eq_top hspan
  have hq0 := decayFactor_pos hδ0 hη0 hη (dictLambdaMin_le_one hd)
  have hq1 := decayFactor_lt_one hδ0 hη0 hlam0
  have hpow := pow_lt_of_gt_log_div_log hq0 hq1 htol0 hk
  have hexp :=
    resetCdmp_residual_exp_bound hd hspan hsel x hε hδ0 hδhalf hη0 hη hparam hcrit1 hcrit2 k
  refine ⟨le_trans hexp (mul_le_mul_of_nonneg_right (le_of_lt hpow) (sq_nonneg _)), fun hx ↦ ?_⟩
  exact lt_of_le_of_lt hexp (mul_lt_mul_of_pos_right hpow (sq_pos_of_pos (norm_pos_iff.mpr hx)))

/-- **Corollary 3** (`cor:convergence`, `eq:crit3`): under the hypotheses of Theorem 2 and
`0 < tol < 1`, Algorithm 2 with stopping criterion `s.errOut ≤ tol * ‖x‖ ^ 2` and reset
criterion `resetCritAccum ∨ resetCritPrinted ∨ resetCritStep` terminates within at most
`K = ⌊log tol / log q⌋₊ + 1` outer iterations and at most `K` total selection steps, achieving
`s.errOut ≤ tol * ‖x‖ ^ 2` with `s.errOut = ‖trueResidual d x s.coeffOut‖ ^ 2`. -/
theorem alg2_terminates_with_error_bound [FiniteDimensional ℂ E] [Nontrivial E]
    {d : ι → E} (hd : IsNormalizedDict d) (hspan : Submodule.span ℂ (Set.range d) = ⊤)
    {sel : EuclideanSpace ℂ ι → ι} (hsel : ∀ ϱ, IsMaxCoeffIndex ϱ (sel ϱ))
    (x : E) {ε δ η tol : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδhalf : δ < 1 / 2)
    (hη0 : 0 < η) (hη : η < 1 - 2 * δ)
    (hparam : 2 * δ / (1 - (2 * δ + η)) < Real.sqrt (dictLambdaMin d))
    (htol0 : 0 < tol) (htol1 : tol < 1) :
    let q := decayFactor δ η (dictLambdaMin d)
    let K := ⌊Real.log tol / Real.log q⌋₊ + 1
    let shouldStop : ResetCdmpState ι E → Prop := fun s ↦ s.errOut ≤ tol * ‖x‖ ^ 2
    let shouldReset : ResetCdmpState ι E → Prop :=
      fun s ↦
        resetCritAccum ε δ sel s ∨
          resetCritPrinted δ η (dictLambdaMin d) sel s ∨
          resetCritStep δ η (dictLambdaMin d) tol s
    ∃ l ≤ K,
      let s := alg2OuterSeq ε d sel shouldStop shouldReset x l
      s.errOut ≤ tol * ‖x‖ ^ 2 ∧
        s.step ≤ K ∧
        s.errOut = ‖trueResidual d x s.coeffOut‖ ^ 2 := by
  intro q K shouldStop shouldReset
  have hlam0 := dictLambdaMin_pos_of_span_eq_top hspan
  have hlam1 := dictLambdaMin_le_one hd
  have hq0 : 0 < q := decayFactor_pos hδ0 hη0 hη hlam1
  have hq1 : q < 1 := decayFactor_lt_one hδ0 hη0 hlam0
  have hden : 0 < 1 - (2 * δ + η) := by linarith
  have hlog_ratio_pos : 0 ≤ Real.log tol / Real.log q :=
    div_nonneg_of_nonpos (le_of_lt (Real.log_neg htol0 htol1)) (le_of_lt (Real.log_neg hq0 hq1))
  have hK_gt : (K : ℝ) > Real.log tol / Real.log q := by
    simpa [K] using Nat.lt_floor_add_one (Real.log tol / Real.log q)
  have hqK_lt : q ^ K < tol := pow_lt_of_gt_log_div_log hq0 hq1 htol0 hK_gt
  have hinv_loop : ∀ l : ℕ,
      let s := alg2OuterSeq ε d sel shouldStop shouldReset x l
      ResetCdmpInv ε d x s ∧
        s.kOut = s.step ∧
        s.sumNorm = 0 ∧
        s.errOut ≤ q ^ s.step * ‖x‖ ^ 2 ∧
        s.step ≤ K ∧
        (s.errOut ≤ tol * ‖x‖ ^ 2 ∨ l ≤ s.step) := by
    intro l
    induction l with
    | zero =>
      refine ⟨resetCdmpInit_inv ε d x, rfl, rfl, by simp, Nat.zero_le K, Or.inr le_rfl⟩
    | succ l ih =>
      rcases ih with ⟨hinv, hkOut, hsum, herr, hleK, hprog⟩
      set s := alg2OuterSeq ε d sel shouldStop shouldReset x l
      by_cases hstop : shouldStop s
      · rw [alg2OuterSeq_succ, alg2OuterStep_of_stop _ _ _ hstop]
        exact ⟨hinv, hkOut, hsum, herr, hleK, Or.inl hstop⟩
      · rw [alg2OuterSeq_succ, alg2OuterStep_of_not_stop _ _ _ hstop]
        have hstep_lt_K : s.step < K := by
          by_contra hge
          have hge' : K ≤ s.step := not_lt.mp hge
          have hpow_le : q ^ s.step ≤ q ^ K :=
            pow_le_pow_of_le_one (le_of_lt hq0) (le_of_lt hq1) hge'
          have herr_le : s.errOut ≤ tol * ‖x‖ ^ 2 :=
            le_trans herr (mul_le_mul_of_nonneg_right (le_trans hpow_le (le_of_lt hqK_lt))
              (sq_nonneg _))
          exact hstop herr_le
        have hstep_le_floor : s.step ≤ ⌊Real.log tol / Real.log q⌋₊ := Nat.lt_succ_iff.mp hstep_lt_K
        have hstep_K_reset : shouldReset (resetCdmpInnerIter ε d sel s (K - s.step)) := by
          refine Or.inr (Or.inr ?_)
          rw [resetCritStep_def, resetCdmpInnerIter_step,
            Nat.add_sub_of_le (le_of_lt hstep_lt_K)]
          exact hK_gt
        obtain ⟨nStop, hloop_eq, hspec, hmin⟩ :=
          exists_alg2InnerLoop_eq ε d sel ⟨K - s.step, hstep_K_reset⟩
        have hnStop_le : nStop ≤ K - s.step := by
          by_contra hgt
          exact hmin (K - s.step) (not_le.mp hgt) hstep_K_reset
        have hnot0 : ¬ shouldReset s := by
          rintro (h1 | h2 | h3)
          · exact not_resetCritAccum_of_sumNorm_zero ε δ sel hsum h1
          · exact (not_resetCrit_after_reset hsel hparam hinv hkOut hsum).2 h2
          · rw [resetCritStep_def] at h3
            have hle : (s.step : ℝ) ≤ Real.log tol / Real.log q :=
              le_trans (Nat.cast_le.mpr hstep_le_floor) (Nat.floor_le hlog_ratio_pos)
            linarith
        have hnStop_pos : 1 ≤ nStop := by
          by_contra hlt
          have h0 : nStop = 0 := Nat.lt_one_iff.mp (not_le.mp hlt)
          rw [h0, resetCdmpInnerIter_zero] at hspec
          exact hnot0 hspec
        have hinner_decay : ∀ j ≤ nStop,
            ‖trueResidual d x (totalCoeff (resetCdmpInnerIter ε d sel s j))‖ ^ 2 ≤
              q ^ j * ‖s.resOut‖ ^ 2 := by
          intro j hj
          induction j with
          | zero =>
            have hc0 := coeffIn_eq_zero_of_sumNorm_eq_zero hinv hsum
            simp [totalCoeff_def, hc0, hinv.resOut_eq]
          | succ j ihj =>
            have hj_lt : j < nStop := Nat.lt_of_succ_le hj
            have hnot_j : ¬ shouldReset (resetCdmpInnerIter ε d sel s j) := hmin j hj_lt
            have hinv_j := resetCdmpInnerIter_inv sel hinv j
            have hnot1_j : ¬ resetCritAccum ε δ sel (resetCdmpInnerIter ε d sel s j) :=
              fun h ↦ hnot_j (Or.inl h)
            have hnot2_j :
                ¬ resetCritTight δ η (dictLambdaMin d) sel (resetCdmpInnerIter ε d sel s j) :=
              fun h ↦ hnot_j (Or.inr (Or.inl
                (resetCritTight_imp_resetCritPrinted hδ0 hden hq0 hq1 sel hinv_j.kOut_le_step h)))
            have hsub_j : (resetCdmpInnerIter ε d sel s j).step -
                (resetCdmpInnerIter ε d sel s j).kOut = j := by
              rw [resetCdmpInnerIter_step, resetCdmpInnerIter_kOut, hkOut]
              omega
            have hrel_j :
                ‖trueResidual d x (totalCoeff (resetCdmpInnerIter ε d sel s j))‖ ^ 2 ≤
                  q ^ ((resetCdmpInnerIter ε d sel s j).step -
                    (resetCdmpInnerIter ε d sel s j).kOut) *
                    ‖(resetCdmpInnerIter ε d sel s j).resOut‖ ^ 2 := by
              rw [hsub_j, resetCdmpInnerIter_resOut]
              exact ihj (Nat.le_of_succ_le hj)
            have hdec := (resetCdmpInnerStep_decay hd hspan hsel hε hδ0 hδhalf hη0 hη hinv_j
              hnot1_j hnot2_j hrel_j).1
            rw [resetCdmpInnerIter_succ, pow_succ' q j, mul_assoc]
            exact le_trans hdec (mul_le_mul_of_nonneg_left (ihj (Nat.le_of_succ_le hj))
              (le_of_lt hq0))
        rw [hloop_eq]
        have hinv_stop := resetCdmpInnerIter_inv sel hinv nStop
        have herr_next :
            (resetCdmpDoReset d (resetCdmpInnerIter ε d sel s nStop)).errOut ≤
              q ^ (resetCdmpDoReset d (resetCdmpInnerIter ε d sel s nStop)).step * ‖x‖ ^ 2 := by
          rw [resetCdmpDoReset_step, resetCdmpInnerIter_step, pow_add, mul_comm (q ^ s.step),
            mul_assoc]
          have heq_r :
              (resetCdmpDoReset d (resetCdmpInnerIter ε d sel s nStop)).errOut =
                ‖trueResidual d x (totalCoeff (resetCdmpInnerIter ε d sel s nStop))‖ ^ 2 := by
            rw [hinv_stop.doReset.errOut_eq, hinv_stop.doReset.resOut_eq,
              resetCdmpDoReset_coeffOut, ← totalCoeff_def]
          rw [heq_r]
          calc ‖trueResidual d x (totalCoeff (resetCdmpInnerIter ε d sel s nStop))‖ ^ 2
              ≤ q ^ nStop * ‖s.resOut‖ ^ 2 := hinner_decay nStop le_rfl
            _ = q ^ nStop * s.errOut := by rw [hinv.errOut_eq]
            _ ≤ q ^ nStop * (q ^ s.step * ‖x‖ ^ 2) :=
                mul_le_mul_of_nonneg_left herr (pow_nonneg (le_of_lt hq0) _)
        have hstep_le_K : (resetCdmpDoReset d (resetCdmpInnerIter ε d sel s nStop)).step ≤ K := by
          rw [resetCdmpDoReset_step, resetCdmpInnerIter_step]
          omega
        have hl_le : l + 1 ≤ (resetCdmpDoReset d (resetCdmpInnerIter ε d sel s nStop)).step := by
          have hl : l ≤ s.step := hprog.resolve_left hstop
          rw [resetCdmpDoReset_step, resetCdmpInnerIter_step]
          omega
        exact ⟨hinv_stop.doReset, rfl, rfl, herr_next, hstep_le_K, Or.inr hl_le⟩
  refine ⟨K, le_rfl, ?_⟩
  rcases hinv_loop K with ⟨hinv, -, -, herr, hleK, hprog⟩
  have hdone : (alg2OuterSeq ε d sel shouldStop shouldReset x K).errOut ≤ tol * ‖x‖ ^ 2 := by
    rcases hprog with h | hge
    · exact h
    · have hpow_le : q ^ (alg2OuterSeq ε d sel shouldStop shouldReset x K).step ≤ q ^ K :=
        pow_le_pow_of_le_one (le_of_lt hq0) (le_of_lt hq1) hge
      exact le_trans herr (mul_le_mul_of_nonneg_right (le_trans hpow_le (le_of_lt hqK_lt))
        (sq_nonneg _))
  exact ⟨hdone, hleK, by rw [hinv.errOut_eq, hinv.resOut_eq]⟩

end Corollary3

end

end Papers.arxiv_2202_12380
