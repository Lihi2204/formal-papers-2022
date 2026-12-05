module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shihang Lu, Fan Liu, Lajos Hanzo, "The
   Degrees-of-Freedom in Monostatic ISAC Channels: NLoS Exploitation vs. Reduction",
   arXiv:2205.04010 (v1), https://arxiv.org/abs/2205.04010, DOI:
   https://doi.org/10.1109/TVT.2022.3210307. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2205_04010.ProblemFormulation
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import PaperLib.LinearAlgebra.Matrix.Woodbury

/-!
# Closed-Form Optimal Power Allocation for the Single-NLoS Link Case ($K = 2$)

This module formalizes Section III-B of Shihang Lu, Fan Liu, and Lajos Hanzo,
*The Degrees-of-Freedom in Monostatic ISAC Channels: NLoS Exploitation vs. Reduction*
(`arXiv:2205.04010v1`):
1. Rank-1 Woodbury / Sherman–Morrison inversion of
   $[\boldsymbol{\Sigma}(p_1) + \mathbf{I}_{N_R}]^{-1}$ from Eq. (20);
2. Quadratic reformulation $h(p_1) = A p_1^2 + B p_1 + C \le 0$ of the non-convex sensing SCNR
   constraint from Eq. (21);
3. Closed-form nonnegative root $P_A$ (covering both $b < 1$ quadratic and $b = 1$ linear cases)
   and equivalent feasible interval $0 \le p_1 \le \min\{P_A, P_T\}$ from Eq. (22);
4. Concavity of $f(p_1) = \sqrt{P_T - p_1} x_0 + \sqrt{p_1} x_1$, unconstrained maximizer
   $P_B = \frac{P_T x_1^2}{x_0^2 + x_1^2}$, and closed-form global optimality of
   $p_1^\star = \min\{P_A, P_B\}$ from Eqs. (23)–(25).

## Main declarations
- `inv_singleNLoSCov_add_one`: Sherman–Morrison rank-1 covariance inverse (Eq. (20)).
- `singleNLoSQuadPoly`, `singleNLoSScnr_iff_quadPoly_nonpos`: quadratic reduction (Eq. (21)).
- `singleNLoSRootPA`, `quadPoly_nonpos_iff_le_rootPA`: feasible interval $[0, P_A]$ (Eq. (22)).
- `singleNLoSObj`, `singleNLoSRootPB`, `singleNLoSOptimalAlloc`: closed-form solution (Eq. (25)).
- `singleNLoSOptimalAlloc_isMaxOn`: global optimality over all `(P1)`- and `(P3)`-feasible inputs.

## Source correspondence
- `arXiv:2205.04010v1`, Section III-B (`\label{One_NLoS_Model}`–`\label{Function Programming}`,
  Eqs. (19)–(25)).

## Formalization Notes
- None (generalizes Eq. (22) to cover both $b < 1$ quadratic and $b = 1$ degenerate linear cases).
-/

public section

namespace Papers.arxiv_2205_04010

open scoped Matrix ComplexOrder

/-! ### 1. Woodbury / Sherman–Morrison Inverse for Single NLoS ($K = 2$) -/

/-- Rank-1 Woodbury / Sherman–Morrison inverse identity
$[\boldsymbol{\Sigma}_{\mathrm{est}}(p) + \mathbf{I}_{N_R}]^{-1} =
\mathbf{I}_{N_R} - \frac{p_1 \gamma_1}{p_1 \gamma_1 + 1}\mathbf{b}(\theta_1)\mathbf{b}^H(\theta_1)$
for $K = 2$ (Eq. (20)). -/
theorem inv_singleNLoSCov_add_one {N_R : ℕ} (hN : 0 < N_R) {p γ : Fin 2 → ℝ}
    (hp1 : 0 ≤ p 1) (hγ1 : 0 ≤ γ 1) (θ : Fin 2 → ℝ) :
    (estClutterCov N_R p γ θ + 1)⁻¹ =
      (1 : Matrix (Fin N_R) (Fin N_R) ℂ) -
        (((p 1 * γ 1) / (p 1 * γ 1 + 1) : ℝ) : ℂ) •
          Matrix.vecMulVec (rxSteeringVec N_R (θ 1)) (star (rxSteeringVec N_R (θ 1))) := by
  have herase : Finset.univ.erase (0 : Fin 2) = {(1 : Fin 2)} := by decide
  have hcov : estClutterCov N_R p γ θ =
      ((p 1 * γ 1 : ℝ) : ℂ) •
        Matrix.vecMulVec (rxSteeringVec N_R (θ 1)) (star (rxSteeringVec N_R (θ 1))) := by
    rw [estClutterCov_def, herase, Finset.sum_singleton]
  have hden_pos : 0 < p 1 * γ 1 + 1 := by linarith [mul_nonneg hp1 hγ1]
  have hden_ne : (1 : ℂ) + ((p 1 * γ 1 : ℝ) : ℂ) *
      (star (rxSteeringVec N_R (θ 1)) ⬝ᵥ ((1 : Matrix (Fin N_R) (Fin N_R) ℂ)⁻¹ *ᵥ
        rxSteeringVec N_R (θ 1))) ≠ 0 := by
    rw [inv_one, Matrix.one_mulVec, rxSteeringVec_dot_self hN (θ 1), mul_one, add_comm]
    exact_mod_cast hden_pos.ne'
  rw [hcov, add_comm]
  rw [Matrix.sherman_morrison_inv_add_smul_vecMulVec isUnit_one ((p 1 * γ 1 : ℝ) : ℂ) hden_ne]
  rw [inv_one, Matrix.one_mulVec, rxSteeringVec_dot_self hN (θ 1), mul_one, Matrix.vecMul_one]
  congr 1
  rw [add_comm]
  push_cast
  rfl

/-- Closed-form quadratic form
$\mathrm{re}(\mathbf{b}^H(\theta_0)[\boldsymbol{\Sigma}_{\mathrm{est}}(p) +
\mathbf{I}_{N_R}]^{-1}\mathbf{b}(\theta_0)) = 1 - \frac{p_1 \gamma_1}{p_1 \gamma_1 + 1} b$
for $K = 2$. -/
theorem quadForm_inv_singleNLoS_eq {N_R : ℕ} (hN : 0 < N_R) {p γ : Fin 2 → ℝ}
    (hp1 : 0 ≤ p 1) (hγ1 : 0 ≤ γ 1) (θ : Fin 2 → ℝ) :
    (star (rxSteeringVec N_R (θ 0)) ⬝ᵥ
      ((estClutterCov N_R p γ θ + 1)⁻¹ *ᵥ rxSteeringVec N_R (θ 0))).re =
      1 - ((p 1 * γ 1) / (p 1 * γ 1 + 1)) * steeringCorr N_R (θ 0) (θ 1) := by
  set b₀ := rxSteeringVec N_R (θ 0)
  set b₁ := rxSteeringVec N_R (θ 1)
  have hmul : Matrix.vecMulVec b₁ (star b₁) *ᵥ b₀ = (star b₁ ⬝ᵥ b₀) • b₁ := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hconj : star b₀ ⬝ᵥ b₁ = starRingEnd ℂ (star b₁ ⬝ᵥ b₀) := by
    simp [dotProduct, Pi.star_apply, mul_comm]
  have hnorm_symm : Complex.normSq (star b₁ ⬝ᵥ b₀) = steeringCorr N_R (θ 0) (θ 1) := by
    rw [steeringCorr_def, hconj, Complex.normSq_conj]
  rw [inv_singleNLoSCov_add_one hN hp1 hγ1 θ, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, hmul, dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, hconj, Complex.mul_conj, hnorm_symm, rxSteeringVec_dot_self hN (θ 0),
    Complex.sub_re, Complex.one_re, ← Complex.ofReal_mul, Complex.ofReal_re]

/-! ### 2. Quadratic Reformulation and Feasible Interval $[0, P_A]$ -/

/-- Quadratic coefficient $A = (1 - b)\gamma_0 \gamma_1$ from Eq. (21). -/
def quadCoeffA (b γ₀ γ₁ : ℝ) : ℝ :=
  (1 - b) * γ₀ * γ₁

/-- Linear coefficient $B = \Gamma \gamma_1 + \gamma_0 + P_T(b - 1)\gamma_0 \gamma_1$
from Eq. (21). -/
def quadCoeffB (b γ₀ γ₁ P_T Γ : ℝ) : ℝ :=
  Γ * γ₁ + γ₀ + P_T * (b - 1) * γ₀ * γ₁

/-- Constant coefficient $C = \Gamma - P_T \gamma_0$ from Eq. (21). -/
def quadCoeffC (γ₀ P_T Γ : ℝ) : ℝ :=
  Γ - P_T * γ₀

/-- Quadratic polynomial $h(p_1) = A p_1^2 + B p_1 + C$ characterizing the single-NLoS
SCNR constraint (Eq. (21)). -/
def singleNLoSQuadPoly (b γ₀ γ₁ P_T Γ p₁ : ℝ) : ℝ :=
  quadCoeffA b γ₀ γ₁ * p₁ ^ 2 + quadCoeffB b γ₀ γ₁ P_T Γ * p₁ + quadCoeffC γ₀ P_T Γ

/-- Evaluation of $h(p_1)$ at $p_1 = 0$ equals $C = \Gamma - P_T \gamma_0$. -/
lemma singleNLoSQuadPoly_zero (b γ₀ γ₁ P_T Γ : ℝ) :
    singleNLoSQuadPoly b γ₀ γ₁ P_T Γ 0 = quadCoeffC γ₀ P_T Γ := by
  unfold singleNLoSQuadPoly
  ring

/-- Evaluation of $h(p_1)$ at $p_1 = P_T$ equals $\Gamma(P_T \gamma_1 + 1)$. -/
lemma singleNLoSQuadPoly_PT (b γ₀ γ₁ P_T Γ : ℝ) :
    singleNLoSQuadPoly b γ₀ γ₁ P_T Γ P_T = Γ * (P_T * γ₁ + 1) := by
  unfold singleNLoSQuadPoly quadCoeffA quadCoeffB quadCoeffC
  ring

/-- Exact equivalence between the non-convex SCNR constraint
$\mathrm{SCNR}_{\mathrm{est}}(p) \ge \Gamma$ (with $p_0 + p_1 = P_T$, $p_1 \ge 0$) and the
quadratic inequality $h(p_1) \le 0$ (Eq. (21)). -/
theorem singleNLoSScnr_iff_quadPoly_nonpos {N_R : ℕ} (hN : 0 < N_R) {p γ : Fin 2 → ℝ}
    {P_T : ℝ} (hp1 : 0 ≤ p 1) (hsum : p 0 + p 1 = P_T) (hγ1 : 0 ≤ γ 1)
    (θ : Fin 2 → ℝ) (Γ : ℝ) :
    Γ ≤ estimatedScnr N_R p γ θ ↔
      singleNLoSQuadPoly (steeringCorr N_R (θ 0) (θ 1)) (γ 0) (γ 1) P_T Γ (p 1) ≤ 0 := by
  set b := steeringCorr N_R (θ 0) (θ 1)
  have hden_pos : 0 < p 1 * γ 1 + 1 := by linarith [mul_nonneg hp1 hγ1]
  have hp0 : p 0 = P_T - p 1 := eq_sub_of_add_eq hsum
  rw [estimatedScnr_def, quadForm_inv_singleNLoS_eq hN hp1 hγ1 θ, hp0]
  have hid :
      (P_T - p 1) * γ 0 * (1 - ((p 1 * γ 1) / (p 1 * γ 1 + 1)) * b) =
        ((P_T - p 1) * γ 0 * (1 + (1 - b) * (p 1 * γ 1))) / (p 1 * γ 1 + 1) := by
    field_simp [hden_pos.ne']
    ring
  have hpoly :
      Γ * (p 1 * γ 1 + 1) - (P_T - p 1) * γ 0 * (1 + (1 - b) * (p 1 * γ 1)) =
        singleNLoSQuadPoly b (γ 0) (γ 1) P_T Γ (p 1) := by
    unfold singleNLoSQuadPoly quadCoeffA quadCoeffB quadCoeffC
    ring
  rw [hid, le_div_iff₀ hden_pos, ← sub_nonpos, hpoly]

/-- Nonnegative root $P_A$ of $h(p_1) = A p_1^2 + B p_1 + C = 0$ (Eq. (22)), handling both
the non-collinear quadratic case $A > 0$ ($b < 1, \gamma_1 > 0$) and the degenerate linear
case $A = 0$ ($b = 1$ or $\gamma_1 = 0$). -/
noncomputable def singleNLoSRootPA (b γ₀ γ₁ P_T Γ : ℝ) : ℝ :=
  let A := quadCoeffA b γ₀ γ₁
  let B := quadCoeffB b γ₀ γ₁ P_T Γ
  let C := quadCoeffC γ₀ P_T Γ
  if A = 0 then -C / B
  else (-B + Real.sqrt (B ^ 2 - 4 * A * C)) / (2 * A)

/-- Under feasibility $\Gamma \le P_T \gamma_0$ ($C \le 0$) with $b \in [0, 1]$, $\gamma_0 > 0$,
$\gamma_1 \ge 0$, and $\Gamma > 0$, the root $P_A$ satisfies $0 \le P_A < P_T$ and
$h(P_A) = 0$. -/
lemma singleNLoSRootPA_props {b γ₀ γ₁ P_T Γ : ℝ} (hb1 : b ≤ 1)
    (hγ0 : 0 < γ₀) (hγ1 : 0 ≤ γ₁) (hΓ : 0 < Γ) (hfeas : Γ ≤ P_T * γ₀) :
    0 ≤ singleNLoSRootPA b γ₀ γ₁ P_T Γ ∧
    singleNLoSRootPA b γ₀ γ₁ P_T Γ < P_T ∧
    singleNLoSQuadPoly b γ₀ γ₁ P_T Γ (singleNLoSRootPA b γ₀ γ₁ P_T Γ) = 0 := by
  set A := quadCoeffA b γ₀ γ₁
  set B := quadCoeffB b γ₀ γ₁ P_T Γ
  set C := quadCoeffC γ₀ P_T Γ
  have hA_nonneg : 0 ≤ A := mul_nonneg (mul_nonneg (sub_nonneg.mpr hb1) hγ0.le) hγ1
  have hC_nonpos : C ≤ 0 := sub_nonpos.mpr hfeas
  have hPT_pos : 0 < P_T := by
    by_contra hle
    push Not at hle
    nlinarith
  have hPT_poly : 0 < singleNLoSQuadPoly b γ₀ γ₁ P_T Γ P_T := by
    rw [singleNLoSQuadPoly_PT]
    exact mul_pos hΓ (by linarith [mul_nonneg hPT_pos.le hγ1])
  by_cases hA0 : A = 0
  · have hB_pos : 0 < B := by
      have hB_eq : B = Γ * γ₁ + γ₀ - P_T * A := by
        unfold B A quadCoeffB quadCoeffA
        ring
      rw [hB_eq, hA0]
      linarith [mul_nonneg hΓ.le hγ1]
    have hPA_eq : singleNLoSRootPA b γ₀ γ₁ P_T Γ = -C / B := by
      unfold singleNLoSRootPA
      simp [A, B, C, hA0]
    have hroot : singleNLoSQuadPoly b γ₀ γ₁ P_T Γ (-C / B) = 0 := by
      unfold singleNLoSQuadPoly
      change A * (-C / B) ^ 2 + B * (-C / B) + C = 0
      rw [hA0, zero_mul, zero_add, mul_div_cancel₀ _ hB_pos.ne']
      ring
    refine ⟨?_, ?_, ?_⟩
    · rw [hPA_eq]
      exact div_nonneg (neg_nonneg.mpr hC_nonpos) hB_pos.le
    · rw [hPA_eq]
      by_contra hge
      push Not at hge
      have hmono : singleNLoSQuadPoly b γ₀ γ₁ P_T Γ P_T ≤
          singleNLoSQuadPoly b γ₀ γ₁ P_T Γ (-C / B) := by
        unfold singleNLoSQuadPoly
        change A * P_T ^ 2 + B * P_T + C ≤ A * (-C / B) ^ 2 + B * (-C / B) + C
        rw [hA0]
        nlinarith
      linarith
    · rwa [hPA_eq]
  · have hA_pos : 0 < A := lt_of_le_of_ne hA_nonneg (Ne.symm hA0)
    have hdisc_ge : B ^ 2 ≤ B ^ 2 - 4 * A * C := by
      nlinarith [mul_nonneg hA_pos.le (neg_nonneg.mpr hC_nonpos)]
    have hdisc_nonneg : 0 ≤ B ^ 2 - 4 * A * C := (sq_nonneg B).trans hdisc_ge
    have hsqrt_ge : B ≤ Real.sqrt (B ^ 2 - 4 * A * C) := by
      calc
        B ≤ |B| := le_abs_self B
        _ = Real.sqrt (B ^ 2) := (Real.sqrt_sq_eq_abs B).symm
        _ ≤ Real.sqrt (B ^ 2 - 4 * A * C) := Real.sqrt_le_sqrt hdisc_ge
    have hPA_eq : singleNLoSRootPA b γ₀ γ₁ P_T Γ =
        (-B + Real.sqrt (B ^ 2 - 4 * A * C)) / (2 * A) := by
      unfold singleNLoSRootPA
      simp [A, B, C, hA0]
    have hroot : singleNLoSQuadPoly b γ₀ γ₁ P_T Γ
        ((-B + Real.sqrt (B ^ 2 - 4 * A * C)) / (2 * A)) = 0 := by
      unfold singleNLoSQuadPoly
      change A * ((-B + Real.sqrt (B ^ 2 - 4 * A * C)) / (2 * A)) ^ 2 +
        B * ((-B + Real.sqrt (B ^ 2 - 4 * A * C)) / (2 * A)) + C = 0
      have hsq : Real.sqrt (B ^ 2 - 4 * A * C) ^ 2 = B ^ 2 - 4 * A * C :=
        Real.sq_sqrt hdisc_nonneg
      field_simp [hA_pos.ne']
      ring_nf at hsq ⊢
      linarith [hsq]
    have hPA_nonneg : 0 ≤ singleNLoSRootPA b γ₀ γ₁ P_T Γ := by
      rw [hPA_eq]
      exact div_nonneg (by linarith) (by linarith)
    refine ⟨hPA_nonneg, ?_, ?_⟩
    · by_contra hge
      push Not at hge
      set PA := singleNLoSRootPA b γ₀ γ₁ P_T Γ
      have hfactor :
          singleNLoSQuadPoly b γ₀ γ₁ P_T Γ P_T - singleNLoSQuadPoly b γ₀ γ₁ P_T Γ PA =
            (P_T - PA) * (A * (P_T + PA) + B) := by
        unfold singleNLoSQuadPoly
        change A * P_T ^ 2 + B * P_T + C - (A * PA ^ 2 + B * PA + C) =
          (P_T - PA) * (A * (P_T + PA) + B)
        ring
      have hslope_pos : 0 < A * (P_T + PA) + B := by
        have hAPA : A * PA + B = (B + Real.sqrt (B ^ 2 - 4 * A * C)) / 2 := by
          rw [hPA_eq]
          field_simp [hA_pos.ne']
          ring
        have hBsqrt : 0 ≤ B + Real.sqrt (B ^ 2 - 4 * A * C) := by
          have habs : -B ≤ Real.sqrt (B ^ 2 - 4 * A * C) := by
            calc
              -B ≤ |B| := neg_le_abs B
              _ = Real.sqrt (B ^ 2) := (Real.sqrt_sq_eq_abs B).symm
              _ ≤ Real.sqrt (B ^ 2 - 4 * A * C) := Real.sqrt_le_sqrt hdisc_ge
          linarith
        nlinarith
      have hdiff_nonpos :
          singleNLoSQuadPoly b γ₀ γ₁ P_T Γ P_T - singleNLoSQuadPoly b γ₀ γ₁ P_T Γ PA ≤ 0 := by
        rw [hfactor]
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hge) hslope_pos.le
      rw [← hPA_eq] at hroot
      linarith
    · rwa [hPA_eq]

/-- Equivalent interval constraint (Eq. (22)): for $p_1 \ge 0$, $h(p_1) \le 0$ holds if and
only if $p_1 \le P_A$ (and hence $0 \le p_1 \le \min\{P_A, P_T\} = P_A$). -/
theorem quadPoly_nonpos_iff_le_rootPA {b γ₀ γ₁ P_T Γ p₁ : ℝ} (hb1 : b ≤ 1)
    (hγ0 : 0 < γ₀) (hγ1 : 0 ≤ γ₁) (hΓ : 0 < Γ) (hfeas : Γ ≤ P_T * γ₀) (hp1 : 0 ≤ p₁) :
    singleNLoSQuadPoly b γ₀ γ₁ P_T Γ p₁ ≤ 0 ↔ p₁ ≤ singleNLoSRootPA b γ₀ γ₁ P_T Γ := by
  set A := quadCoeffA b γ₀ γ₁
  set B := quadCoeffB b γ₀ γ₁ P_T Γ
  set C := quadCoeffC γ₀ P_T Γ
  set PA := singleNLoSRootPA b γ₀ γ₁ P_T Γ
  have ⟨hPA_nonneg, _, hroot⟩ := singleNLoSRootPA_props hb1 hγ0 hγ1 hΓ hfeas
  have hA_nonneg : 0 ≤ A := mul_nonneg (mul_nonneg (sub_nonneg.mpr hb1) hγ0.le) hγ1
  have hC_nonpos : C ≤ 0 := sub_nonpos.mpr hfeas
  have hfactor :
      singleNLoSQuadPoly b γ₀ γ₁ P_T Γ p₁ = (p₁ - PA) * (A * (p₁ + PA) + B) := by
    have hsub :
        singleNLoSQuadPoly b γ₀ γ₁ P_T Γ p₁ - singleNLoSQuadPoly b γ₀ γ₁ P_T Γ PA =
          (p₁ - PA) * (A * (p₁ + PA) + B) := by
      unfold singleNLoSQuadPoly
      change A * p₁ ^ 2 + B * p₁ + C - (A * PA ^ 2 + B * PA + C) =
        (p₁ - PA) * (A * (p₁ + PA) + B)
      ring
    linarith
  have hslope_nonneg : ∀ q : ℝ, 0 ≤ q → 0 ≤ A * (q + PA) + B := by
    intro q hq
    by_cases hA0 : A = 0
    · have hB_pos : 0 < B := by
        have hB_eq : B = Γ * γ₁ + γ₀ - P_T * A := by
          unfold B A quadCoeffB quadCoeffA
          ring
        rw [hB_eq, hA0]
        linarith [mul_nonneg hΓ.le hγ1]
      rw [hA0, zero_mul, zero_add]
      exact hB_pos.le
    · have hA_pos : 0 < A := lt_of_le_of_ne hA_nonneg (Ne.symm hA0)
      have hdisc_ge : B ^ 2 ≤ B ^ 2 - 4 * A * C := by
        nlinarith [mul_nonneg hA_pos.le (neg_nonneg.mpr hC_nonpos)]
      have hAPA : A * PA + B = (B + Real.sqrt (B ^ 2 - 4 * A * C)) / 2 := by
        have hPA_eq : PA = (-B + Real.sqrt (B ^ 2 - 4 * A * C)) / (2 * A) := by
          unfold PA singleNLoSRootPA
          simp [A, B, C, hA0]
        rw [hPA_eq]
        field_simp [hA_pos.ne']
        ring
      have hBsqrt_nonneg : 0 ≤ B + Real.sqrt (B ^ 2 - 4 * A * C) := by
        have habs : -B ≤ Real.sqrt (B ^ 2 - 4 * A * C) := by
          calc
            -B ≤ |B| := neg_le_abs B
            _ = Real.sqrt (B ^ 2) := (Real.sqrt_sq_eq_abs B).symm
            _ ≤ Real.sqrt (B ^ 2 - 4 * A * C) := Real.sqrt_le_sqrt hdisc_ge
        linarith
      have heq : A * (q + PA) + B = A * q + (A * PA + B) := by ring
      rw [heq, hAPA]
      nlinarith
  rw [hfactor]
  constructor
  · intro hle
    by_contra hgt
    push Not at hgt
    have hp1_pos : 0 < p₁ := hPA_nonneg.trans_lt hgt
    by_cases hA0 : A = 0
    · have hB_pos : 0 < B := by
        have hB_eq : B = Γ * γ₁ + γ₀ - P_T * A := by
          unfold B A quadCoeffB quadCoeffA
          ring
        rw [hB_eq, hA0]
        linarith [mul_nonneg hΓ.le hγ1]
      rw [hA0, zero_mul, zero_add] at hle
      nlinarith
    · have hA_pos : 0 < A := lt_of_le_of_ne hA_nonneg (Ne.symm hA0)
      have h0 := hslope_nonneg 0 le_rfl
      have hstrict : 0 < A * (p₁ + PA) + B := by
        have heq : A * (p₁ + PA) + B = A * p₁ + (A * (0 + PA) + B) := by ring
        rw [heq]
        nlinarith
      nlinarith
  · intro hle
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (hslope_nonneg p₁ hp1)

/-! ### 3. Concavity of $f(p_1)$ and Closed-Form Global Optimality -/

/-- One-dimensional single-NLoS communication objective
$f(p_1) = \sqrt{P_T - p_1} x_0 + \sqrt{p_1} x_1$ from Eq. (23). -/
noncomputable def singleNLoSObj (x₀ x₁ P_T p₁ : ℝ) : ℝ :=
  Real.sqrt (P_T - p₁) * x₀ + Real.sqrt p₁ * x₁

/-- Unconstrained stationary point $P_B = \frac{P_T x_1^2}{x_0^2 + x_1^2}$ of $f(p_1)$
from Eq. (25). -/
noncomputable def singleNLoSRootPB (x₀ x₁ P_T : ℝ) : ℝ :=
  P_T * x₁ ^ 2 / (x₀ ^ 2 + x₁ ^ 2)

/-- Bounds $0 \le P_B \le P_T$ when $P_T \ge 0$. -/
lemma singleNLoSRootPB_mem_Icc (x₀ x₁ : ℝ) {P_T : ℝ} (hPT : 0 ≤ P_T) :
    singleNLoSRootPB x₀ x₁ P_T ∈ Set.Icc 0 P_T := by
  unfold singleNLoSRootPB
  have hden : 0 ≤ x₀ ^ 2 + x₁ ^ 2 := by positivity
  refine ⟨div_nonneg (mul_nonneg hPT (sq_nonneg x₁)) hden, ?_⟩
  by_cases h0 : x₀ ^ 2 + x₁ ^ 2 = 0
  · simp [h0, hPT]
  · have hpos : 0 < x₀ ^ 2 + x₁ ^ 2 := lt_of_le_of_ne hden (Ne.symm h0)
    rw [div_le_iff₀ hpos]
    nlinarith [sq_nonneg x₀]

/-- Global maximum of $f(p_1)$ on $[0, P_T]$ is attained at $P_B$ (via 2-term Cauchy–Schwarz). -/
theorem singleNLoSObj_le_rootPB {x₀ x₁ P_T p₁ : ℝ} (hx0 : 0 ≤ x₀) (hx1 : 0 ≤ x₁)
    (hp1 : p₁ ∈ Set.Icc 0 P_T) :
    singleNLoSObj x₀ x₁ P_T p₁ ≤ singleNLoSObj x₀ x₁ P_T (singleNLoSRootPB x₀ x₁ P_T) := by
  have hPT : 0 ≤ P_T := hp1.1.trans hp1.2
  by_cases hx_zero : x₀ ^ 2 + x₁ ^ 2 = 0
  · have hx0' : x₀ = 0 := by nlinarith [sq_nonneg x₀, sq_nonneg x₁]
    have hx1' : x₁ = 0 := by nlinarith [sq_nonneg x₀, sq_nonneg x₁]
    simp [singleNLoSObj, hx0', hx1']
  · have hx_pos : 0 < x₀ ^ 2 + x₁ ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hx_zero)
    have hsq_le : (singleNLoSObj x₀ x₁ P_T p₁) ^ 2 ≤ P_T * (x₀ ^ 2 + x₁ ^ 2) := by
      unfold singleNLoSObj
      have hcs :
          (Real.sqrt (P_T - p₁) * x₀ + Real.sqrt p₁ * x₁) ^ 2 ≤
            ((Real.sqrt (P_T - p₁)) ^ 2 + (Real.sqrt p₁) ^ 2) * (x₀ ^ 2 + x₁ ^ 2) := by
        nlinarith [sq_nonneg (Real.sqrt (P_T - p₁) * x₁ - Real.sqrt p₁ * x₀)]
      rw [Real.sq_sqrt (sub_nonneg.mpr hp1.2), Real.sq_sqrt hp1.1, sub_add_cancel] at hcs
      exact hcs
    have hPB_val :
        singleNLoSObj x₀ x₁ P_T (singleNLoSRootPB x₀ x₁ P_T) =
          Real.sqrt (P_T * (x₀ ^ 2 + x₁ ^ 2)) := by
      unfold singleNLoSObj singleNLoSRootPB
      have hsub : P_T - P_T * x₁ ^ 2 / (x₀ ^ 2 + x₁ ^ 2) =
          (P_T / (x₀ ^ 2 + x₁ ^ 2)) * x₀ ^ 2 := by
        field_simp [hx_pos.ne']
        ring
      have hdiv : P_T * x₁ ^ 2 / (x₀ ^ 2 + x₁ ^ 2) =
          (P_T / (x₀ ^ 2 + x₁ ^ 2)) * x₁ ^ 2 := by
        ring
      rw [hsub, hdiv, Real.sqrt_mul (div_nonneg hPT hx_pos.le),
        Real.sqrt_mul (div_nonneg hPT hx_pos.le), Real.sqrt_sq hx0, Real.sqrt_sq hx1]
      calc
        Real.sqrt (P_T / (x₀ ^ 2 + x₁ ^ 2)) * x₀ * x₀ +
            Real.sqrt (P_T / (x₀ ^ 2 + x₁ ^ 2)) * x₁ * x₁
          = Real.sqrt (P_T / (x₀ ^ 2 + x₁ ^ 2)) * (x₀ ^ 2 + x₁ ^ 2) := by ring
        _ = Real.sqrt (P_T * (x₀ ^ 2 + x₁ ^ 2)) := by
          rw [Real.sqrt_div hPT, div_mul_eq_mul_div,
            div_eq_iff (Real.sqrt_ne_zero'.mpr hx_pos), Real.sqrt_mul hPT, mul_assoc,
            Real.mul_self_sqrt hx_pos.le]
    rw [hPB_val]
    exact Real.le_sqrt_of_sq_le hsq_le

/-- Concavity of $f(p_1) = \sqrt{P_T - p_1} x_0 + \sqrt{p_1} x_1$ on $[0, P_T]$
for $x_0, x_1 \ge 0$. -/
lemma concaveOn_singleNLoSObj {x₀ x₁ : ℝ} (hx0 : 0 ≤ x₀) (hx1 : 0 ≤ x₁) (P_T : ℝ) :
    ConcaveOn ℝ (Set.Icc 0 P_T) (singleNLoSObj x₀ x₁ P_T) := by
  have hsqrt : ConcaveOn ℝ (Set.Ici 0) Real.sqrt := Real.strictConcaveOn_sqrt.concaveOn
  refine ⟨convex_Icc 0 P_T, fun p hp q hq a b ha hb hab ↦ ?_⟩
  have hp0 : 0 ≤ P_T - p := sub_nonneg.mpr hp.2
  have hq0 : 0 ≤ P_T - q := sub_nonneg.mpr hq.2
  have hcomb1 : a * (P_T - p) + b * (P_T - q) = P_T - (a * p + b * q) := by
    calc
      a * (P_T - p) + b * (P_T - q) = (a + b) * P_T - (a * p + b * q) := by ring
      _ = P_T - (a * p + b * q) := by rw [hab, one_mul]
  have hs1 := hsqrt.2 hp0 hq0 ha hb hab
  have hs2 := hsqrt.2 hp.1 hq.1 ha hb hab
  simp only [smul_eq_mul] at hs1 hs2 ⊢
  rw [hcomb1] at hs1
  unfold singleNLoSObj
  nlinarith

/-- Constrained 1D optimality (Eq. (25)): for any $0 \le p_1 \le P_A \le P_T$,
$f(p_1) \le f(\min\{P_A, P_B\})$. -/
theorem singleNLoSObj_le_min_rootPA_rootPB {x₀ x₁ P_T P_A p₁ : ℝ} (hx0 : 0 ≤ x₀) (hx1 : 0 ≤ x₁)
    (hPA_PT : P_A ≤ P_T) (hp1_nonneg : 0 ≤ p₁) (hp1_le : p₁ ≤ P_A) :
    singleNLoSObj x₀ x₁ P_T p₁ ≤
      singleNLoSObj x₀ x₁ P_T (min P_A (singleNLoSRootPB x₀ x₁ P_T)) := by
  have hPT : 0 ≤ P_T := hp1_nonneg.trans (hp1_le.trans hPA_PT)
  have hp1_mem : p₁ ∈ Set.Icc 0 P_T := ⟨hp1_nonneg, hp1_le.trans hPA_PT⟩
  set PB := singleNLoSRootPB x₀ x₁ P_T
  have hPB_mem := singleNLoSRootPB_mem_Icc x₀ x₁ hPT
  by_cases hle : P_A ≤ PB
  · rw [min_eq_left hle]
    by_cases hgap : PB - p₁ = 0
    · have heq : p₁ = P_A := by linarith
      rw [heq]
    · have hgap_pos : 0 < PB - p₁ := lt_of_le_of_ne (by linarith) (Ne.symm hgap)
      set t : ℝ := (P_A - p₁) / (PB - p₁)
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hp1_le) hgap_pos.le
      have ht1 : t ≤ 1 := (div_le_one hgap_pos).mpr (by linarith)
      have hcomb : (1 - t) * p₁ + t * PB = P_A := by
        dsimp [t]
        field_simp [hgap_pos.ne']
        ring
      have hconc := (concaveOn_singleNLoSObj hx0 hx1 P_T).2 hp1_mem hPB_mem
        (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
      simp only [smul_eq_mul] at hconc
      rw [hcomb] at hconc
      have hf_le_PB := singleNLoSObj_le_rootPB hx0 hx1 hp1_mem
      nlinarith
  · push Not at hle
    rw [min_eq_right hle.le]
    exact singleNLoSObj_le_rootPB hx0 hx1 hp1_mem

/-- Closed-form optimal 2-path power allocation $\mathbf{p}^\star = [P_T - p_1^\star, p_1^\star]$
with $p_1^\star = \min\{P_A, P_B\}$ from Eq. (25). -/
noncomputable def singleNLoSOptimalAlloc (b γ₀ γ₁ x₀ x₁ P_T Γ : ℝ) : Fin 2 → ℝ :=
  let p₁_star := min (singleNLoSRootPA b γ₀ γ₁ P_T Γ) (singleNLoSRootPB x₀ x₁ P_T)
  ![P_T - p₁_star, p₁_star]

/-- Global optimality theorem for the single-NLoS link problem (Section III-B, Eq. (25)):
when $N_R > 0$, $\gamma_0 > 0$, $\gamma_1 \ge 0$, $x_0, x_1 \ge 0$, and
$0 < \Gamma \le P_T \gamma_0$, the closed-form allocation
$\mathbf{p}^\star = [P_T - \min\{P_A, P_B\}, \min\{P_A, P_B\}]$ is `(P3)`-feasible and globally
maximizes both the communication amplitude objective and the communication rate objective over all
`(P1)`-feasible power allocations. -/
theorem singleNLoSOptimalAlloc_isMaxOn {N_R : ℕ} (hN : 0 < N_R)
    {γ θ x : Fin 2 → ℝ} (hγ0 : 0 < γ 0) (hγ1 : 0 ≤ γ 1) (hx0 : 0 ≤ x 0) (hx1 : 0 ≤ x 1)
    {σ_c_sq P_T Γ : ℝ} (hσc : 0 < σ_c_sq) (hΓ : 0 < Γ) (hfeas : Γ ≤ P_T * γ 0) :
    let b := steeringCorr N_R (θ 0) (θ 1)
    let p_star := singleNLoSOptimalAlloc b (γ 0) (γ 1) (x 0) (x 1) P_T Γ
    IsFeasibleP3 N_R γ θ P_T Γ p_star ∧
    (∀ p : Fin 2 → ℝ, IsFeasibleP1 N_R γ θ P_T Γ p →
      commAmplitudeObj x p ≤ commAmplitudeObj x p_star) ∧
    (∀ p : Fin 2 → ℝ, IsFeasibleP1 N_R γ θ P_T Γ p →
      commRateObj σ_c_sq x p ≤ commRateObj σ_c_sq x p_star) := by
  intro b p_star
  have hb1 : b ≤ 1 := steeringCorr_le_one hN (θ 0) (θ 1)
  have ⟨hPA0, hPA_PT, _⟩ := singleNLoSRootPA_props hb1 hγ0 hγ1 hΓ hfeas
  have hPT : 0 ≤ P_T := hPA0.trans hPA_PT.le
  have hPB_mem := singleNLoSRootPB_mem_Icc (x 0) (x 1) hPT
  set p₁_star := min (singleNLoSRootPA b (γ 0) (γ 1) P_T Γ) (singleNLoSRootPB (x 0) (x 1) P_T)
  have hp₁_star_nonneg : 0 ≤ p₁_star := le_min hPA0 hPB_mem.1
  have hp₁_star_le_PA : p₁_star ≤ singleNLoSRootPA b (γ 0) (γ 1) P_T Γ := min_le_left _ _
  have hp₁_star_le_PT : p₁_star ≤ P_T := hp₁_star_le_PA.trans hPA_PT.le
  have hstar0 : p_star 0 = P_T - p₁_star := rfl
  have hstar1 : p_star 1 = p₁_star := rfl
  have hstar_nonneg : ∀ k : Fin 2, 0 ≤ p_star k := by
    intro k
    fin_cases k
    · exact sub_nonneg.mpr hp₁_star_le_PT
    · exact hp₁_star_nonneg
  have hstar_sum : ∑ k : Fin 2, p_star k = P_T := by
    rw [Fin.sum_univ_two, hstar0, hstar1]
    ring
  have hstar_sum2 : p_star 0 + p_star 1 = P_T := by
    rw [← Fin.sum_univ_two]
    exact hstar_sum
  have hstar_scnr : Γ ≤ estimatedScnr N_R p_star γ θ := by
    rw [singleNLoSScnr_iff_quadPoly_nonpos hN hp₁_star_nonneg hstar_sum2 hγ1 θ Γ, hstar1]
    exact (quadPoly_nonpos_iff_le_rootPA hb1 hγ0 hγ1 hΓ hfeas hp₁_star_nonneg).mpr
      hp₁_star_le_PA
  have hstar_feas : IsFeasibleP3 N_R γ θ P_T Γ p_star :=
    (isFeasibleP3_iff _ _ _ _ _ _).mpr ⟨hstar_nonneg, hstar_sum, hstar_scnr⟩
  have hx_all : ∀ k : Fin 2, 0 ≤ x k := by
    intro k
    fin_cases k <;> assumption
  have hmax_amp : ∀ p : Fin 2 → ℝ, IsFeasibleP1 N_R γ θ P_T Γ p →
      commAmplitudeObj x p ≤ commAmplitudeObj x p_star := by
    intro p hp
    rw [isFeasibleP1_iff] at hp
    have hp_sum : p 0 + p 1 ≤ P_T := by simpa [Fin.sum_univ_two] using hp.2.1
    set p' : Fin 2 → ℝ := ![P_T - p 1, p 1]
    have hp'0 : p' 0 = P_T - p 1 := rfl
    have hp'1 : p' 1 = p 1 := rfl
    have hp'_sum : p' 0 + p' 1 = P_T := by
      rw [hp'0, hp'1]
      ring
    have hcov_eq : estClutterCov N_R p' γ θ = estClutterCov N_R p γ θ := by
      have herase : Finset.univ.erase (0 : Fin 2) = {(1 : Fin 2)} := by decide
      rw [estClutterCov_def, estClutterCov_def, herase, Finset.sum_singleton, Finset.sum_singleton]
      rfl
    have hp'_scnr : Γ ≤ estimatedScnr N_R p' γ θ := by
      refine hp.2.2.trans ?_
      rw [estimatedScnr_def, estimatedScnr_def, hcov_eq, hp'0]
      have hγ_all : ∀ k : Fin 2, 0 ≤ γ k := by
        intro k
        fin_cases k
        · exact hγ0.le
        · exact hγ1
      have hq := (quadForm_inv_estClutterCov_pos hN hp.1 hγ_all θ).le
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) hγ0.le) hq
    have hp1_le_PA : p 1 ≤ singleNLoSRootPA b (γ 0) (γ 1) P_T Γ := by
      rw [← quadPoly_nonpos_iff_le_rootPA hb1 hγ0 hγ1 hΓ hfeas (hp.1 1)]
      dsimp only [b]
      rw [← hp'1, ← singleNLoSScnr_iff_quadPoly_nonpos (p := p') hN (hp.1 1) hp'_sum hγ1 θ Γ]
      exact hp'_scnr
    have hamp_le_f : commAmplitudeObj x p ≤ singleNLoSObj (x 0) (x 1) P_T (p 1) := by
      rw [commAmplitudeObj_def, Fin.sum_univ_two]
      unfold singleNLoSObj
      have hsqrt0 : Real.sqrt (p 0) ≤ Real.sqrt (P_T - p 1) := Real.sqrt_le_sqrt (by linarith)
      nlinarith
    have hf_le_star :
        singleNLoSObj (x 0) (x 1) P_T (p 1) ≤ commAmplitudeObj x p_star := by
      rw [commAmplitudeObj_def, Fin.sum_univ_two, hstar0, hstar1]
      exact singleNLoSObj_le_min_rootPA_rootPB hx0 hx1 hPA_PT.le (hp.1 1) hp1_le_PA
    exact hamp_le_f.trans hf_le_star
  refine ⟨hstar_feas, hmax_amp, fun p hp ↦ ?_⟩
  exact (commRateObj_le_iff hσc hx_all).mpr (hmax_amp p hp)

end Papers.arxiv_2205_04010
