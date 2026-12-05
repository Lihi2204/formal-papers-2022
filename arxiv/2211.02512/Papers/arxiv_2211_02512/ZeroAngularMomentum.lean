module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexei Tsygvintsev, "On some collinear
   configurations in the planar three-body problem", arXiv:2211.02512 (v1),
   https://arxiv.org/abs/2211.02512v1, DOI: https://doi.org/10.1088/1361-6544/ad073d. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Sturm
public import Papers.arxiv_2211_02512.PeriodicOrbits
public import Papers.arxiv_2211_02512.PotentialBound
public import Papers.arxiv_2211_02512.WintnerSystem

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Zero-Angular-Momentum Syzygy Theorem and Reduced Equations

Section 2 of Tsygvintsev's *On some collinear configurations in the planar three-body problem*:
the traceless zero-angular-momentum matrix $R$, the discriminant inequality
$\dot\Delta_1^2 - 4\Delta_1\Delta_2 \ge 0$, the critical syzygy time $T_1(m, \alpha)$, the
Sturm–Liouville formulation of $\delta = \sqrt{\sigma \Delta_1}$, and Tsygvintsev's
zero-angular-momentum syzygy theorem on $[0, T_1(m, \alpha)]$.

## Main declarations

- `wintnerTracelessR`, `wintnerTracelessR_def`, `wintnerTracelessR_zero_zero`,
  `wintnerTracelessR_zero_one`, `wintnerTracelessR_one_zero`, `wintnerTracelessR_one_one`,
  `trace_wintnerTracelessR`, `neg_det_wintnerTracelessR`, `det_wintnerTracelessR_nonpos`,
  `wintnerAdjMul_sub_half_trace_eq_wintnerTracelessR`: traceless zero-angular-momentum matrix $R$,
  quadratic-form determinant formula, nonpositivity $\det R \le 0$, and specialization from
  `wintnerAdjMul_sub_half_trace_eq_angularMomentumComplex`.
- `trace_sq_sub_four_det_eq`, `wintnerAdjMul_discriminant_nonneg`,
  `deriv_posAreaDet_sq_sub_nonneg`: $2 \times 2$ trace-determinant discriminant identity and
  discriminant nonnegativity $\dot\Delta_1^2 - 4\Delta_1\Delta_2 \ge 0$ under vanishing linear and
  planar complex angular momenta.
- `criticalTimeZeroAM`, `criticalTimeZeroAM_def`, `criticalTimeZeroAM_zero_mass`,
  `criticalTimeZeroAM_one`, `criticalTimeZeroAM_pos`, `criticalTimeZeroAM_ne_zero`,
  `freq_mul_criticalTimeZeroAM`, `freq_sq_eq`: critical time $T_1(m, \alpha)$ and its frequency
  identities.
- `isSturmLiouvilleSolOn_sqrt_posAreaDet`: Sturm–Liouville quasi-derivative system for
  $\delta = \sqrt{\sigma \Delta_1}$ along zero-linear-momentum Newtonian trajectories.
- `exists_mem_Icc_isSyzygy_of_zero_angularMomentum`: zero-angular-momentum syzygy theorem on
  $[0, T_1(m, \alpha)]$.
- `zeroAM_tracelessR_and_discriminant_witness`, `nonzero_angularMomentum_no_syzygy_witness`,
  `potentialBound_lagrange_trajectory_witness`, `zeroAM_negativeEnergy_initial_witness`:
  active non-collinear zero-angular-momentum witnesses, global non-syzygy Lagrange equilateral
  orbit sharpness witness, and trajectory potential-trace bound witness.

## Source correspondence

From `arxiv29sep.tex`:
- `\eqref{longer}`, `\eqref{alphab}`, `\eqref{qform}`: `wintnerTracelessR`,
  `wintnerAdjMul_sub_half_trace_eq_wintnerTracelessR`, `neg_det_wintnerTracelessR`,
  `det_wintnerTracelessR_nonpos`.
- `\eqref{deltain}`: `trace_sq_sub_four_det_eq`, `wintnerAdjMul_discriminant_nonneg`,
  `deriv_posAreaDet_sq_sub_nonneg`.
- `\eqref{eqq}`: `criticalTimeZeroAM`.
- `\eqref{rt1}`: `isSturmLiouvilleSolOn_sqrt_posAreaDet`.
- `Thm \ref{T2}`: `exists_mem_Icc_isSyzygy_of_zero_angularMomentum` (generalized to energy
  $H \le -\alpha$).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_02512

open Dynamics PaperLib.Dynamics

/-! ### Traceless zero-angular-momentum matrix and discriminant inequality -/

section TracelessZeroAM

/-- Traceless zero-angular-momentum matrix
$R(m, a, b) = \begin{bmatrix} \beta a + \gamma b & a \\ -b & -(\beta a + \gamma b) \end{bmatrix}$
with $\beta = \frac{1}{2}(m_2 / m_0 + 1)$ and $\gamma = \frac{1}{2}(m_2 / m_1 + 1)$. -/
noncomputable def wintnerTracelessR (m : Fin 3 → ℝ) (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let β := (m 2 / m 0 + 1) / 2
  let γ := (m 2 / m 1 + 1) / 2
  Matrix.of ![![β * a + γ * b, a], ![-b, -(β * a + γ * b)]]

lemma wintnerTracelessR_def (m : Fin 3 → ℝ) (a b : ℝ) :
    wintnerTracelessR m a b =
      let β := (m 2 / m 0 + 1) / 2
      let γ := (m 2 / m 1 + 1) / 2
      Matrix.of ![![β * a + γ * b, a], ![-b, -(β * a + γ * b)]] := by rfl

@[simp, grind =] lemma wintnerTracelessR_zero_zero (m : Fin 3 → ℝ) (a b : ℝ) :
    wintnerTracelessR m a b 0 0 =
      (m 2 / m 0 + 1) / 2 * a + (m 2 / m 1 + 1) / 2 * b := by rfl

@[simp, grind =] lemma wintnerTracelessR_zero_one (m : Fin 3 → ℝ) (a b : ℝ) :
    wintnerTracelessR m a b 0 1 = a := by rfl

@[simp, grind =] lemma wintnerTracelessR_one_zero (m : Fin 3 → ℝ) (a b : ℝ) :
    wintnerTracelessR m a b 1 0 = -b := by rfl

@[simp, grind =] lemma wintnerTracelessR_one_one (m : Fin 3 → ℝ) (a b : ℝ) :
    wintnerTracelessR m a b 1 1 =
      -((m 2 / m 0 + 1) / 2 * a + (m 2 / m 1 + 1) / 2 * b) := by rfl

@[simp, grind =] lemma trace_wintnerTracelessR (m : Fin 3 → ℝ) (a b : ℝ) :
    (wintnerTracelessR m a b).trace = 0 := by
  rw [Matrix.trace_fin_two, wintnerTracelessR_zero_zero, wintnerTracelessR_one_one, add_neg_cancel]

/-- Quadratic-form determinant formula
$-\det R(m, a, b) = \beta^2 a^2 + (2\beta\gamma - 1)ab + \gamma^2 b^2$
with $\beta = \frac{1}{2}(m_2 / m_0 + 1)$ and $\gamma = \frac{1}{2}(m_2 / m_1 + 1)$. -/
theorem neg_det_wintnerTracelessR (m : Fin 3 → ℝ) (a b : ℝ) :
    let β := (m 2 / m 0 + 1) / 2;
    let γ := (m 2 / m 1 + 1) / 2;
    -(wintnerTracelessR m a b).det =
      β ^ 2 * a ^ 2 + (2 * β * γ - 1) * a * b + γ ^ 2 * b ^ 2 := by
  intro β γ
  rw [Matrix.det_fin_two, wintnerTracelessR_zero_zero, wintnerTracelessR_zero_one,
    wintnerTracelessR_one_zero, wintnerTracelessR_one_one]
  dsimp only [β, γ]
  ring

/-- Nonpositivity $\det R(m, a, b) \le 0$ for $m_0 > 0$, $m_1 > 0$, and $m_2 \ge 0$. -/
theorem det_wintnerTracelessR_nonpos {m : Fin 3 → ℝ} (hm0 : 0 < m 0) (hm1 : 0 < m 1)
    (hm2 : 0 ≤ m 2) (a b : ℝ) : (wintnerTracelessR m a b).det ≤ 0 := by
  let β := (m 2 / m 0 + 1) / 2
  let γ := (m 2 / m 1 + 1) / 2
  have hβ : 1 / 2 ≤ β := by
    have hdiv : 0 ≤ m 2 / m 0 := div_nonneg hm2 hm0.le
    dsimp only [β]
    linarith
  have hγ : 1 / 2 ≤ γ := by
    have hdiv : 0 ≤ m 2 / m 1 := div_nonneg hm2 hm1.le
    dsimp only [γ]
    linarith
  have hβ_pos : 0 < β := by linarith
  have h4βγ : 0 ≤ 4 * β * γ - 1 := by nlinarith
  have hident : 4 * β ^ 2 * -(wintnerTracelessR m a b).det =
      (2 * β ^ 2 * a + (2 * β * γ - 1) * b) ^ 2 + (4 * β * γ - 1) * b ^ 2 := by
    have hdet := neg_det_wintnerTracelessR m a b
    dsimp only at hdet
    dsimp only [β, γ] at hdet ⊢
    rw [hdet]
    ring
  have hrhs : 0 ≤ (2 * β ^ 2 * a + (2 * β * γ - 1) * b) ^ 2 + (4 * β * γ - 1) * b ^ 2 :=
    add_nonneg (sq_nonneg _) (mul_nonneg h4βγ (sq_nonneg _))
  nlinarith [sq_pos_of_pos hβ_pos]

/-- Specialization of the deviatoric decomposition of
$X(v)\widetilde{X(z)} - \frac{1}{2}\mathrm{Tr}(X(v)\widetilde{X(z)}) I_2$
to `wintnerTracelessR` when all masses are nonzero and both linear and planar complex angular
momenta vanish. -/
theorem wintnerAdjMul_sub_half_trace_eq_wintnerTracelessR {m : Fin 3 → ℝ} (hm : ∀ k, m k ≠ 0)
    {z v : Fin 3 → ℂ} (hPz : linearMomentum m z = 0) (hPv : linearMomentum m v = 0)
    (hJ : angularMomentumComplex m z v = 0) :
    let M := wintnerMat m v * (wintnerMat m z).adjugate
    let a := m 0 ^ 2 * complexAreaCLM (z 0) (v 0)
    let b := m 1 ^ 2 * complexAreaCLM (z 1) (v 1)
    M - (M.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = wintnerTracelessR m a b := by
  intro M a b
  have heq := wintnerAdjMul_sub_half_trace_eq_angularMomentumComplex hm hPz hPv
  dsimp only at heq
  rw [hJ, zero_mul, zero_smul, sub_zero] at heq
  rw [heq, wintnerForceDevBasis_zero_eq, wintnerForceDevBasis_one_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, wintnerTracelessR_zero_zero, wintnerTracelessR_zero_one,
      wintnerTracelessR_one_zero, wintnerTracelessR_one_one] <;>
    field_simp [hm 0, hm 1] <;> ring

/-- Algebraic identity $\mathrm{Tr}(M)^2 - 4\det M = -4\det(M - \frac{\mathrm{Tr}(M)}{2} I_2)$
for any $2 \times 2$ real matrix $M$. -/
theorem trace_sq_sub_four_det_eq (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M.trace ^ 2 - 4 * M.det =
      -4 * (M - (M.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det := by
  rw [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq,
    Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]
  ring

/-- Discriminant nonnegativity $\mathrm{Tr}(M)^2 - 4\det M \ge 0$ for
$M = X(v)\widetilde{X(z)}$ when all masses are positive and both linear and planar complex angular
momenta vanish. -/
theorem wintnerAdjMul_discriminant_nonneg {m : Fin 3 → ℝ} (hm : ∀ k, 0 < m k)
    {z v : Fin 3 → ℂ} (hPz : linearMomentum m z = 0) (hPv : linearMomentum m v = 0)
    (hJ : angularMomentumComplex m z v = 0) :
    let M := wintnerMat m v * (wintnerMat m z).adjugate
    0 ≤ M.trace ^ 2 - 4 * M.det := by
  intro M
  have hM := wintnerAdjMul_sub_half_trace_eq_wintnerTracelessR (fun k ↦ (hm k).ne') hPz hPv hJ
  dsimp only at hM
  rw [trace_sq_sub_four_det_eq, hM]
  have hdet := det_wintnerTracelessR_nonpos (hm 0) (hm 1) (hm 2).le
    (m 0 ^ 2 * complexAreaCLM (z 0) (v 0)) (m 1 ^ 2 * complexAreaCLM (z 1) (v 1))
  linarith

/-- Trajectory discriminant inequality
$\dot\Delta_1(t)^2 - 4\Delta_1(t)\Delta_2(t) \ge 0$ at any time $t$ where $z_0, z_1$ are
differentiable and both linear and planar complex angular momenta vanish. -/
theorem deriv_posAreaDet_sq_sub_nonneg {m : Fin 3 → ℝ} (hm : ∀ k, 0 < m k)
    {z : ℝ → Fin 3 → ℂ} {t : ℝ} (hz0 : DifferentiableAt ℝ (fun s ↦ z s 0) t)
    (hz1 : DifferentiableAt ℝ (fun s ↦ z s 1) t) (hPz : linearMomentum m (z t) = 0)
    (hPv : linearMomentum m (fun k ↦ deriv (fun u ↦ z u k) t) = 0)
    (hJ : angularMomentumComplex m (z t) (fun k ↦ deriv (fun u ↦ z u k) t) = 0) :
    0 ≤ deriv (fun s ↦ posAreaDet m (z s)) t ^ 2 -
      4 * posAreaDet m (z t) * posAreaDet m (fun k ↦ deriv (fun u ↦ z u k) t) := by
  have htr := trace_wintnerAdjMul m hz0 hz1
  have hdet := det_wintnerAdjMul m z t
  rw [wintnerAdjMul_apply] at htr hdet
  rw [← htr, mul_assoc, ← hdet]
  exact wintnerAdjMul_discriminant_nonneg hm hPz hPv hJ

end TracelessZeroAM

/-! ### Critical time and reduced square-root Sturm–Liouville system -/

section CriticalTimeAndODE

/-- Critical syzygy time $T_1(m, \alpha) = \frac{\sqrt{2}\pi\Sigma(m)}{\alpha^{3/2}}$
for zero-angular-momentum planar three-body solutions with energy $H \le -\alpha < 0$. -/
noncomputable def criticalTimeZeroAM (m : Fin 3 → ℝ) (α : ℝ) : ℝ :=
  Real.sqrt 2 * Real.pi * sigmaMass m / α ^ (3 / 2 : ℝ)

lemma criticalTimeZeroAM_def (m : Fin 3 → ℝ) (α : ℝ) :
    criticalTimeZeroAM m α = Real.sqrt 2 * Real.pi * sigmaMass m / α ^ (3 / 2 : ℝ) := by rfl

@[simp, grind =]
lemma criticalTimeZeroAM_zero_mass (α : ℝ) : criticalTimeZeroAM 0 α = 0 := by
  simp [criticalTimeZeroAM_def]

@[simp, grind =]
lemma criticalTimeZeroAM_one : criticalTimeZeroAM (fun _ ↦ (1 : ℝ)) 1 = 3 * Real.pi := by
  rw [criticalTimeZeroAM_def, sigmaMass_one, Real.one_rpow, div_one]
  have hs : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
  field_simp [hs]

/-- Strict positivity of `criticalTimeZeroAM m α` when all masses and $\alpha$ are positive. -/
theorem criticalTimeZeroAM_pos {m : Fin 3 → ℝ} (hm : ∀ k, 0 < m k) {α : ℝ} (hα : 0 < α) :
    0 < criticalTimeZeroAM m α := by
  rw [criticalTimeZeroAM_def]
  exact div_pos (mul_pos (mul_pos (Real.sqrt_pos.mpr zero_lt_two) Real.pi_pos) (sigmaMass_pos hm))
    (Real.rpow_pos_of_pos hα _)

lemma criticalTimeZeroAM_ne_zero {m : Fin 3 → ℝ} (hm : ∀ k, 0 < m k) {α : ℝ} (hα : 0 < α) :
    criticalTimeZeroAM m α ≠ 0 :=
  (criticalTimeZeroAM_pos hm hα).ne'

/-- Product of the comparison frequency $\zeta = \alpha^{3/2} / (\sqrt{2}\Sigma(m))$ with the
critical time $T_1(m, \alpha)$ equals $\pi$. -/
lemma freq_mul_criticalTimeZeroAM {m : Fin 3 → ℝ} (hm : ∀ k, 0 < m k) {α : ℝ} (hα : 0 < α) :
    (α ^ (3 / 2 : ℝ) / (Real.sqrt 2 * sigmaMass m)) * criticalTimeZeroAM m α = Real.pi := by
  rw [criticalTimeZeroAM_def]
  have hs2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
  have hsig : sigmaMass m ≠ 0 := sigmaMass_ne_zero hm
  have hαp : α ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hα _).ne'
  field_simp [hs2, hsig, hαp]

/-- Squared comparison frequency identity
$(\alpha^{3/2} / (\sqrt{2}\Sigma(m)))^2 = \alpha^3 / (2\Sigma(m)^2)$ for $\alpha \ge 0$. -/
lemma freq_sq_eq {m : Fin 3 → ℝ} {α : ℝ} (hα : 0 ≤ α) :
    (α ^ (3 / 2 : ℝ) / (Real.sqrt 2 * sigmaMass m)) ^ 2 = α ^ 3 / (2 * sigmaMass m ^ 2) := by
  rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two, ← Real.rpow_natCast (α ^ (3 / 2 : ℝ)) 2,
    ← Real.rpow_mul hα, show (3 / 2 : ℝ) * (2 : ℕ) = 3 by norm_num, Real.rpow_ofNat]

/-- Reduced Sturm–Liouville formulation on $I$ for $\delta(s) = \sqrt{\sigma \Delta_1(s)}$
($\sigma^2 = 1$, $\sigma \Delta_1 > 0$) along a zero-linear-momentum Newtonian planar three-body
trajectory. -/
theorem isSturmLiouvilleSolOn_sqrt_posAreaDet {m : Fin 3 → ℝ} {z : ℝ → Fin 3 → ℂ} {I : Set ℝ}
    (hsol : IsNewtonianSolutionOn m z I) (hP : ∀ t ∈ I, linearMomentum m (z t) = 0)
    {σ : ℝ} (hσ : σ ^ 2 = 1) (hpos : ∀ t ∈ I, 0 < σ * posAreaDet m (z t)) :
    let δ : ℝ → ℝ := fun s ↦ Real.sqrt (σ * posAreaDet m (z s))
    let δ₁ : ℝ → ℝ := fun s ↦ σ * deriv (fun u ↦ posAreaDet m (z u)) s / (2 * δ s)
    ODE.IsSturmLiouvilleSolOn (fun _ ↦ 1)
      (fun t ↦ -((wintnerForceMat m (z t)).trace / 2 -
        (deriv (fun u ↦ posAreaDet m (z u)) t ^ 2 -
          4 * posAreaDet m (z t) * posAreaDet m (fun k ↦ deriv (fun u ↦ z u k) t)) /
        (4 * posAreaDet m (z t) ^ 2)))
      δ δ₁ I := by
  intro δ δ₁
  rw [ODE.isSturmLiouvilleSolOn_iff]
  intro t ht
  have hpos_t : 0 < σ * posAreaDet m (z t) := hpos t ht
  have hδ_pos : 0 < δ t := Real.sqrt_pos.mpr hpos_t
  have hδ_ne : δ t ≠ 0 := hδ_pos.ne'
  have hδ_sq : δ t ^ 2 = σ * posAreaDet m (z t) := Real.sq_sqrt hpos_t.le
  have hΔ_ne : posAreaDet m (z t) ≠ 0 := right_ne_zero_of_mul hpos_t.ne'
  have hΔ_deriv : HasDerivWithinAt (fun s ↦ posAreaDet m (z s))
      (deriv (fun u ↦ posAreaDet m (z u)) t) I t := by
    have hd := hasDerivAt_posAreaDet m (v := fun k ↦ deriv (fun u ↦ z u k) t)
      (hsol.differentiableAt ht 0).hasDerivAt (hsol.differentiableAt ht 1).hasDerivAt
    have htr := trace_wintnerAdjMul m (hsol.differentiableAt ht 0) (hsol.differentiableAt ht 1)
    rw [wintnerAdjMul_apply] at htr
    exact (hd.congr_deriv htr).hasDerivWithinAt
  have hδ_deriv : HasDerivWithinAt δ (δ₁ t / 1) I t := by
    have hsqrt := (hΔ_deriv.const_mul σ).sqrt hpos_t.ne'
    refine hsqrt.congr_deriv ?_
    dsimp only [δ₁, δ]
    rw [div_one]
  have hnum_deriv : HasDerivWithinAt (fun s ↦ σ * deriv (fun u ↦ posAreaDet m (z u)) s)
      (σ * ((wintnerForceMat m (z t)).trace * posAreaDet m (z t) +
        2 * posAreaDet m (fun k ↦ deriv (fun u ↦ z u k) t))) I t :=
    (hasDerivWithinAt_deriv_posAreaDet hsol ht (hP t ht)).const_mul σ
  have hden_deriv : HasDerivWithinAt (fun s ↦ 2 * δ s) (2 * (δ₁ t / 1)) I t :=
    hδ_deriv.const_mul 2
  have hδ₁_deriv : HasDerivWithinAt δ₁
      (-(-((wintnerForceMat m (z t)).trace / 2 -
        (deriv (fun u ↦ posAreaDet m (z u)) t ^ 2 -
          4 * posAreaDet m (z t) * posAreaDet m (fun k ↦ deriv (fun u ↦ z u k) t)) /
        (4 * posAreaDet m (z t) ^ 2)) * δ t)) I t := by
    refine (hnum_deriv.div hden_deriv (mul_ne_zero two_ne_zero hδ_ne)).congr_deriv ?_
    have hΔ_sq : posAreaDet m (z t) ^ 2 = δ t ^ 4 := by
      calc posAreaDet m (z t) ^ 2
          = σ ^ 2 * posAreaDet m (z t) ^ 2 := by rw [hσ, one_mul]
        _ = (σ * posAreaDet m (z t)) ^ 2 := by ring
        _ = (δ t ^ 2) ^ 2 := by rw [hδ_sq]
        _ = δ t ^ 4 := by ring
    have h1 : σ * δ t ^ 2 = posAreaDet m (z t) := by
      rw [hδ_sq, ← mul_assoc, ← sq, hσ, one_mul]
    calc (σ * ((wintnerForceMat m (z t)).trace * posAreaDet m (z t) +
            2 * posAreaDet m (fun k ↦ deriv (fun u ↦ z u k) t)) * (2 * δ t) -
          σ * deriv (fun u ↦ posAreaDet m (z u)) t * (2 * (δ₁ t / 1))) / (2 * δ t) ^ 2
        = (2 * (σ * δ t ^ 2) * ((wintnerForceMat m (z t)).trace * posAreaDet m (z t) +
              2 * posAreaDet m (fun k ↦ deriv (fun u ↦ z u k) t)) -
            σ ^ 2 * deriv (fun u ↦ posAreaDet m (z u)) t ^ 2) / (4 * δ t ^ 3) := by
          dsimp only [δ₁]
          field_simp [hδ_ne]
          ring
      _ = (2 * posAreaDet m (z t) * ((wintnerForceMat m (z t)).trace * posAreaDet m (z t) +
              2 * posAreaDet m (fun k ↦ deriv (fun u ↦ z u k) t)) -
            deriv (fun u ↦ posAreaDet m (z u)) t ^ 2) * δ t / (4 * δ t ^ 4) := by
          rw [h1, hσ, one_mul]
          field_simp [hδ_ne]
      _ = -(-((wintnerForceMat m (z t)).trace / 2 -
            (deriv (fun u ↦ posAreaDet m (z u)) t ^ 2 -
              4 * posAreaDet m (z t) * posAreaDet m (fun k ↦ deriv (fun u ↦ z u k) t)) /
            (4 * posAreaDet m (z t) ^ 2)) * δ t) := by
          rw [← hΔ_sq]
          field_simp [hΔ_ne]
          ring
  exact ⟨zero_lt_one, hδ_deriv, hδ₁_deriv⟩

end CriticalTimeAndODE

/-! ### Zero-angular-momentum syzygy theorem -/

section ZeroAMSyzygyTheorem

private lemma isSturmLiouvilleSolOn_harmonic {ζ : ℝ} (I : Set ℝ) :
    ODE.IsSturmLiouvilleSolOn (fun _ ↦ 1) (fun _ ↦ ζ ^ 2)
      (fun t ↦ Real.sin (ζ * t)) (fun t ↦ ζ * Real.cos (ζ * t)) I := by
  rw [ODE.isSturmLiouvilleSolOn_iff]
  intro t _
  have hlin : HasDerivAt (fun s : ℝ ↦ ζ * s) ζ t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul ζ
  have hsin : HasDerivWithinAt (fun s ↦ Real.sin (ζ * s)) ((ζ * Real.cos (ζ * t)) / 1) I t :=
    ((Real.hasDerivAt_sin (ζ * t)).comp t hlin).hasDerivWithinAt.congr_deriv (by ring)
  have hcos : HasDerivWithinAt (fun s ↦ ζ * Real.cos (ζ * s)) (-(ζ ^ 2 * Real.sin (ζ * t))) I t :=
    (((Real.hasDerivAt_cos (ζ * t)).comp t hlin).const_mul ζ).hasDerivWithinAt.congr_deriv
      (by ring)
  exact ⟨zero_lt_one, hsin, hcos⟩

private lemma continuousOn_posAreaDet_deriv {m : Fin 3 → ℝ} {z : ℝ → Fin 3 → ℂ} {I : Set ℝ}
    (hsol : IsNewtonianSolutionOn m z I) :
    ContinuousOn (fun s ↦ posAreaDet m (fun k ↦ deriv (fun u ↦ z u k) s)) I := by
  have hc0 : ContinuousOn (fun s ↦ deriv (fun u ↦ z u 0) s) I :=
    fun t ht ↦ (hsol.hasDerivAt_deriv ht 0).continuousAt.continuousWithinAt
  have hc1 : ContinuousOn (fun s ↦ deriv (fun u ↦ z u 1) s) I :=
    fun t ht ↦ (hsol.hasDerivAt_deriv ht 1).continuousAt.continuousWithinAt
  have hre0 : ContinuousOn (fun s ↦ (deriv (fun u ↦ z u 0) s).re) I :=
    Complex.continuous_re.comp_continuousOn hc0
  have him0 : ContinuousOn (fun s ↦ (deriv (fun u ↦ z u 0) s).im) I :=
    Complex.continuous_im.comp_continuousOn hc0
  have hre1 : ContinuousOn (fun s ↦ (deriv (fun u ↦ z u 1) s).re) I :=
    Complex.continuous_re.comp_continuousOn hc1
  have him1 : ContinuousOn (fun s ↦ (deriv (fun u ↦ z u 1) s).im) I :=
    Complex.continuous_im.comp_continuousOn hc1
  exact ((continuousOn_const (c := m 0 * m 1)).mul ((hre0.mul him1).sub (him0.mul hre1))).congr
    fun s _ ↦ by rw [posAreaDet_eq_complexAreaCLM, complexAreaCLM_apply]; rfl

/-- **Zero-angular-momentum syzygy theorem**: any collision-free planar three-body solution on
$[0, T_1(m, \alpha)]$ with positive masses, vanishing linear momentum, vanishing planar complex
angular momentum, and mechanical energy at most $-\alpha < 0$ encounters a syzygy at some
$t_0 \in [0, T_1(m, \alpha)]$. -/
theorem exists_mem_Icc_isSyzygy_of_zero_angularMomentum {m : Fin 3 → ℝ} (hm : ∀ k, 0 < m k)
    {α : ℝ} (hα : 0 < α) {z : ℝ → Fin 3 → ℂ}
    (hsol : IsNewtonianSolutionOn m z (Set.Icc 0 (criticalTimeZeroAM m α)))
    (hPz0 : linearMomentum m (z 0) = 0)
    (hPv0 : linearMomentum m (fun k ↦ deriv (fun u ↦ z u k) 0) = 0)
    (hJ0 : angularMomentumComplex m (z 0) (fun k ↦ deriv (fun u ↦ z u k) 0) = 0)
    (hH : newtonianEnergy m (z 0) (fun k ↦ deriv (fun u ↦ z u k) 0) ≤ -α) :
    ∃ t₀ ∈ Set.Icc 0 (criticalTimeZeroAM m α), IsSyzygy (z t₀) := by
  by_contra hno
  push Not at hno
  set T₁ : ℝ := criticalTimeZeroAM m α
  set I : Set ℝ := Set.Icc 0 T₁
  have hT₁ : 0 < T₁ := criticalTimeZeroAM_pos hm hα
  have h0_mem : (0 : ℝ) ∈ I := Set.left_mem_Icc.mpr hT₁.le
  have hPz : ∀ t ∈ I, linearMomentum m (z t) = 0 := fun t ht ↦
    linearMomentum_pos_eq_zero_of_isNewtonianSolutionOn Set.ordConnected_Icc hsol ht h0_mem
      hPz0 hPv0
  have hPv : ∀ t ∈ I, linearMomentum m (fun k ↦ deriv (fun u ↦ z u k) t) = 0 := fun t ht ↦ by
    rw [linearMomentum_eq_of_isNewtonianSolutionOn Set.ordConnected_Icc hsol ht h0_mem, hPv0]
  have hJ : ∀ t ∈ I,
      angularMomentumComplex m (z t) (fun k ↦ deriv (fun u ↦ z u k) t) = 0 := fun t ht ↦ by
    rw [angularMomentumComplex_eq_of_isNewtonianSolutionOn Set.ordConnected_Icc hsol ht h0_mem, hJ0]
  have hm_ne : ∀ k, m k ≠ 0 := fun k ↦ (hm k).ne'
  have hM_ne : totalMass m ≠ 0 := totalMass_ne_zero (by decide) hm
  have hΔ_ne : ∀ t ∈ I, posAreaDet m (z t) ≠ 0 := fun t ht ↦
    (posAreaDet_eq_zero_iff_isSyzygy hm_ne hM_ne (hPz t ht)).not.mpr (hno t ht)
  let σ : ℝ := if 0 < posAreaDet m (z 0) then 1 else -1
  have hσ : σ ^ 2 = 1 := by
    dsimp only [σ]
    split_ifs <;> norm_num
  have hσ_pos0 : 0 < σ * posAreaDet m (z 0) := by
    have h0_ne : posAreaDet m (z 0) ≠ 0 := hΔ_ne 0 h0_mem
    dsimp only [σ]
    split_ifs with h0
    · simpa only [one_mul] using h0
    · have h0_lt : posAreaDet m (z 0) < 0 := lt_of_le_of_ne (le_of_not_gt h0) h0_ne
      linarith
  have hσ_cont : ContinuousOn (fun s ↦ σ * posAreaDet m (z s)) I :=
    continuousOn_const.mul (continuousOn_posAreaDet_of_isNewtonianSolutionOn hsol)
  have hσ_pos : ∀ t ∈ I, 0 < σ * posAreaDet m (z t) := by
    intro t ht
    by_contra hle
    have hlt : σ * posAreaDet m (z t) < 0 :=
      lt_of_le_of_ne (le_of_not_gt hle) (mul_ne_zero (by intro hs; rw [hs] at hσ; norm_num at hσ)
        (hΔ_ne t ht))
    have hsub : Set.Icc 0 t ⊆ I := Set.Icc_subset_Icc_right ht.2
    have hzero_mem : (0 : ℝ) ∈ Set.Icc (σ * posAreaDet m (z t)) (σ * posAreaDet m (z 0)) :=
      ⟨hlt.le, hσ_pos0.le⟩
    obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' ht.1 (hσ_cont.mono hsub) hzero_mem
    have hc_ne : σ * posAreaDet m (z c) ≠ 0 :=
      mul_ne_zero (by intro hs; rw [hs] at hσ; norm_num at hσ) (hΔ_ne c (hsub hc))
    exact hc_ne hc0
  let δ : ℝ → ℝ := fun s ↦ Real.sqrt (σ * posAreaDet m (z s))
  let δ₁ : ℝ → ℝ := fun s ↦ σ * deriv (fun u ↦ posAreaDet m (z u)) s / (2 * δ s)
  let q₂ : ℝ → ℝ := fun t ↦ -((wintnerForceMat m (z t)).trace / 2 -
    (deriv (fun u ↦ posAreaDet m (z u)) t ^ 2 -
      4 * posAreaDet m (z t) * posAreaDet m (fun k ↦ deriv (fun u ↦ z u k) t)) /
    (4 * posAreaDet m (z t) ^ 2))
  have hv_sol : ODE.IsSturmLiouvilleSolOn (fun _ ↦ 1) q₂ δ δ₁ I :=
    isSturmLiouvilleSolOn_sqrt_posAreaDet hsol hPz hσ hσ_pos
  have hΔ_cont : ContinuousOn (fun s ↦ posAreaDet m (z s)) I :=
    continuousOn_posAreaDet_of_isNewtonianSolutionOn hsol
  have hΔ'_cont : ContinuousOn (fun s ↦ deriv (fun u ↦ posAreaDet m (z u)) s) I :=
    fun t ht ↦ (hasDerivWithinAt_deriv_posAreaDet hsol ht (hPz t ht)).continuousWithinAt
  have hΔ₂_cont : ContinuousOn (fun s ↦ posAreaDet m (fun k ↦ deriv (fun u ↦ z u k) s)) I :=
    continuousOn_posAreaDet_deriv hsol
  have htr_cont : ContinuousOn (fun s ↦ (wintnerForceMat m (z s)).trace) I :=
    continuousOn_wintnerForceMat_trace_of_isNewtonianSolutionOn hsol
  have hq₂_cont : ContinuousOn q₂ I := by
    have hden_ne : ∀ s ∈ I, 4 * posAreaDet m (z s) ^ 2 ≠ 0 :=
      fun s hs ↦ mul_ne_zero (by norm_num) (pow_ne_zero 2 (hΔ_ne s hs))
    have hnum_cont : ContinuousOn (fun s ↦ deriv (fun u ↦ posAreaDet m (z u)) s ^ 2 -
        4 * posAreaDet m (z s) * posAreaDet m (fun k ↦ deriv (fun u ↦ z u k) s)) I :=
      (hΔ'_cont.pow 2).sub ((continuousOn_const.mul hΔ_cont).mul hΔ₂_cont)
    exact ((htr_cont.div_const 2).sub
      (hnum_cont.div (continuousOn_const.mul (hΔ_cont.pow 2)) hden_ne)).neg
  let ζ : ℝ := α ^ (3 / 2 : ℝ) / (Real.sqrt 2 * sigmaMass m)
  let u : ℝ → ℝ := fun t ↦ Real.sin (ζ * t)
  let u₁ : ℝ → ℝ := fun t ↦ ζ * Real.cos (ζ * t)
  have hu_sol : ODE.IsSturmLiouvilleSolOn (fun _ ↦ 1) (fun _ ↦ ζ ^ 2) u u₁ I :=
    isSturmLiouvilleSolOn_harmonic I
  have hq_le : ∀ t ∈ I, ζ ^ 2 ≤ q₂ t := by
    intro t ht
    have htr_le := trace_wintnerForceMat_le_of_isNewtonianSolutionOn Set.ordConnected_Icc hm hsol
      h0_mem hα.le hH ht
    have hdisc := deriv_posAreaDet_sq_sub_nonneg hm (hsol.differentiableAt ht 0)
      (hsol.differentiableAt ht 1) (hPz t ht) (hPv t ht) (hJ t ht)
    have hdisc_div : 0 ≤ (deriv (fun u ↦ posAreaDet m (z u)) t ^ 2 -
        4 * posAreaDet m (z t) * posAreaDet m (fun k ↦ deriv (fun u ↦ z u k) t)) /
        (4 * posAreaDet m (z t) ^ 2) :=
      div_nonneg hdisc (mul_nonneg (by norm_num) (sq_nonneg _))
    have hζ_sq : ζ ^ 2 = α ^ 3 / (2 * sigmaMass m ^ 2) := freq_sq_eq hα.le
    have htr_div : α ^ 3 / (2 * sigmaMass m ^ 2) ≤ -((wintnerForceMat m (z t)).trace / 2) := by
      rw [show α ^ 3 / (2 * sigmaMass m ^ 2) = (α ^ 3 / sigmaMass m ^ 2) / 2 by ring]
      linarith
    dsimp only [q₂]
    linarith
  have hua : u 0 = 0 := by simp [u]
  have hub : u T₁ = 0 := by
    dsimp only [u, ζ, T₁]
    rw [freq_mul_criticalTimeZeroAM hm hα, Real.sin_pi]
  have hune : ∃ t ∈ I, u t ≠ 0 := by
    refine ⟨T₁ / 2, ⟨by linarith, by linarith⟩, ?_⟩
    dsimp only [u, ζ, T₁]
    rw [← mul_div_assoc, freq_mul_criticalTimeZeroAM hm hα, Real.sin_pi_div_two]
    exact one_ne_zero
  have hvend : δ 0 ≠ 0 ∨ δ T₁ ≠ 0 :=
    Or.inl (Real.sqrt_pos.mpr hσ_pos0).ne'
  obtain ⟨t₀, ht₀, hδt₀⟩ := ODE.exists_mem_Ioo_eq_zero_of_ne_zero_endpoint hT₁ continuousOn_const
    continuousOn_const continuousOn_const hq₂_cont (fun _ _ ↦ le_rfl) hq_le hu_sol hv_sol
    hua hub hune hvend
  have hδt₀_pos : 0 < δ t₀ := Real.sqrt_pos.mpr (hσ_pos t₀ (Set.Ioo_subset_Icc_self ht₀))
  exact hδt₀_pos.ne' hδt₀

end ZeroAMSyzygyTheorem

/-! ### Active zero-AM and hypothesis-sharpness Lagrange witnesses -/

section Witnesses

/-- Active positive zero-angular-momentum non-collinear configuration witness for
`wintnerTracelessR` and discriminant nonnegativity: on unit masses with
$z = (1, i, -1 - i)$ and $v = (i, 1, -1 - i)$, both linear and angular momenta vanish,
$\Delta_1 = 1 \ne 0$, $M - \frac{\mathrm{Tr}(M)}{2} I_2 = R(m, 1, -1) \ne 0$,
$\det R(m, 1, -1) \le 0$, and $\mathrm{Tr}(M)^2 - 4\det M \ge 0$. -/
theorem zeroAM_tracelessR_and_discriminant_witness :
    let m : Fin 3 → ℝ := fun _ ↦ 1
    let z : Fin 3 → ℂ := ![(1 : ℂ), Complex.I, -1 - Complex.I]
    let v : Fin 3 → ℂ := ![Complex.I, (1 : ℂ), -1 - Complex.I]
    let M : Matrix (Fin 2) (Fin 2) ℝ := wintnerMat m v * (wintnerMat m z).adjugate
    IsCollisionFree z ∧ linearMomentum m z = 0 ∧ linearMomentum m v = 0 ∧
      angularMomentumComplex m z v = 0 ∧ posAreaDet m z ≠ 0 ∧
      M - (M.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = wintnerTracelessR m 1 (-1) ∧
      wintnerTracelessR m 1 (-1) ≠ 0 ∧ (wintnerTracelessR m 1 (-1)).det ≤ 0 ∧
      0 ≤ M.trace ^ 2 - 4 * M.det := by
  intro m z v M
  have hcf : IsCollisionFree z := isCollisionFree_iff.mpr fun a b hab heq ↦ by
    fin_cases a <;> fin_cases b <;> simp [z, Complex.ext_iff] at hab heq
  have hPz : linearMomentum m z = 0 := by
    rw [linearMomentum_def, Fin.sum_univ_three]
    simp [m, z]
  have hPv : linearMomentum m v = 0 := by
    rw [linearMomentum_def, Fin.sum_univ_three, show v 0 = Complex.I from rfl,
      show v 1 = (1 : ℂ) from rfl, show v 2 = -1 - Complex.I from rfl]
    dsimp only [m]
    simp only [one_smul]
    ring
  have hJ : angularMomentumComplex m z v = 0 := by
    rw [angularMomentumComplex_apply, Fin.sum_univ_three]
    simp [m, z, v]
  have hdet : posAreaDet m z ≠ 0 := by
    rw [posAreaDet_eq_complexAreaCLM]
    simp [m, z, complexAreaCLM_apply]
  have hR : M - (M.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = wintnerTracelessR m 1 (-1) := by
    have h := wintnerAdjMul_sub_half_trace_eq_wintnerTracelessR (m := m) (fun _ ↦ one_ne_zero)
      hPz hPv hJ
    dsimp only at h
    simpa [m, z, v, complexAreaCLM_apply] using h
  have hR_ne : wintnerTracelessR m 1 (-1) ≠ 0 := by
    intro hzero
    have h01 := congr_fun (congr_fun hzero 0) 1
    simp at h01
  refine ⟨hcf, hPz, hPv, hJ, hdet, hR, hR_ne,
    det_wintnerTracelessR_nonpos zero_lt_one zero_lt_one zero_le_one 1 (-1),
    wintnerAdjMul_discriminant_nonneg (fun _ ↦ zero_lt_one) hPz hPv hJ⟩

/-- Hypothesis-sharpness witness for `exists_mem_Icc_isSyzygy_of_zero_angularMomentum`:
on equal masses $m_k = \sqrt{3}$, the rotating Lagrange equilateral orbit
$z(t) = e^{it}(1, -\tfrac{1}{2} + i\tfrac{\sqrt{3}}{2}, -\tfrac{1}{2} - i\tfrac{\sqrt{3}}{2})$
is a global Newtonian solution with zero linear momentum and negative energy
$H = -\frac{3\sqrt{3}}{2} < 0$, yet nonzero planar complex angular momentum
$J_{\mathbb{C}} = 3\sqrt{3} \ne 0$, and forms no syzygy at any time $t \in \mathbb{R}$. -/
theorem nonzero_angularMomentum_no_syzygy_witness :
    let m : Fin 3 → ℝ := fun _ ↦ Real.sqrt 3
    let z : ℝ → Fin 3 → ℂ :=
      fun t ↦ Complex.exp (Complex.I * (t : ℂ)) •
        ![(1 : ℂ), (-1 / 2 : ℝ) + (Real.sqrt 3 / 2 : ℝ) * Complex.I,
          (-1 / 2 : ℝ) - (Real.sqrt 3 / 2 : ℝ) * Complex.I]
    (∀ k, 0 < m k) ∧ IsNewtonianSolutionOn m z Set.univ ∧
      linearMomentum m (z 0) = 0 ∧
      linearMomentum m (fun k ↦ deriv (fun u ↦ z u k) 0) = 0 ∧
      newtonianEnergy m (z 0) (fun k ↦ deriv (fun u ↦ z u k) 0) = -(3 * Real.sqrt 3 / 2) ∧
      angularMomentumComplex m (z 0) (fun k ↦ deriv (fun u ↦ z u k) 0) = 3 * Real.sqrt 3 ∧
      angularMomentumComplex m (z 0) (fun k ↦ deriv (fun u ↦ z u k) 0) ≠ 0 ∧
      (∀ t : ℝ, ¬ IsSyzygy (z t)) ∧
      ¬ ∃ t₀ ∈ Set.Icc 0 (criticalTimeZeroAM m (3 * Real.sqrt 3 / 2)), IsSyzygy (z t₀) := by
  intro m z
  have hz : z = lagrangeEquilateralOrbit := by
    ext t k
    fin_cases k <;> simp [z, lagrangeEquilateralOrbit_apply]
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rw [hz]
  have hm_pos : ∀ k, 0 < m k := fun _ ↦ hs3_pos
  have hJ : angularMomentumComplex m (lagrangeEquilateralOrbit 0)
      (fun k ↦ deriv (fun u ↦ lagrangeEquilateralOrbit u k) 0) = 3 * Real.sqrt 3 :=
    angularMomentumComplex_lagrangeEquilateralOrbit 0
  have hJ_ne : angularMomentumComplex m (lagrangeEquilateralOrbit 0)
      (fun k ↦ deriv (fun u ↦ lagrangeEquilateralOrbit u k) 0) ≠ 0 := by
    rw [hJ]
    positivity
  exact ⟨hm_pos, isNewtonianSolutionOn_lagrangeEquilateralOrbit,
    linearMomentum_lagrangeEquilateralOrbit 0,
    linearMomentum_deriv_lagrangeEquilateralOrbit 0,
    newtonianEnergy_lagrangeEquilateralOrbit 0, hJ, hJ_ne,
    not_isSyzygy_lagrangeEquilateralOrbit,
    fun ⟨t₀, _, ht₀⟩ ↦ not_isSyzygy_lagrangeEquilateralOrbit t₀ ht₀⟩

/-- Joint-hypothesis non-vacuity witness for `Lem \ref{lemmm1}`
(`trace_wintnerForceMat_le_of_isNewtonianSolutionOn`): on `lagrangeEquilateralOrbit` with equal
masses $m_k = \sqrt{3}$ and $\alpha = \frac{3\sqrt{3}}{2}$, all trajectory hypotheses hold on
$\mathbb{R}$ and the trace upper bound $\mathrm{Tr}(A(z(t))) \le -\alpha^3 / \Sigma(m)^2$
holds for all $t \in \mathbb{R}$. -/
theorem potentialBound_lagrange_trajectory_witness :
    let m : Fin 3 → ℝ := fun _ ↦ Real.sqrt 3
    let α : ℝ := 3 * Real.sqrt 3 / 2
    (∀ k, 0 < m k) ∧ IsNewtonianSolutionOn m lagrangeEquilateralOrbit Set.univ ∧ 0 < α ∧
      newtonianEnergy m (lagrangeEquilateralOrbit 0)
        (fun k ↦ deriv (fun u ↦ lagrangeEquilateralOrbit u k) 0) ≤ -α ∧
      ∀ t : ℝ, (wintnerForceMat m (lagrangeEquilateralOrbit t)).trace ≤
        -(α ^ 3 / sigmaMass m ^ 2) := by
  intro m α
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hm_pos : ∀ k, 0 < m k := fun _ ↦ hs3_pos
  have hsol : IsNewtonianSolutionOn m lagrangeEquilateralOrbit Set.univ :=
    isNewtonianSolutionOn_lagrangeEquilateralOrbit
  have hα : 0 < α := by positivity
  have hH : newtonianEnergy m (lagrangeEquilateralOrbit 0)
      (fun k ↦ deriv (fun u ↦ lagrangeEquilateralOrbit u k) 0) ≤ -α :=
    (newtonianEnergy_lagrangeEquilateralOrbit 0).le
  exact ⟨hm_pos, hsol, hα, hH, fun t ↦
    trace_wintnerForceMat_le_of_isNewtonianSolutionOn Set.ordConnected_univ hm_pos hsol
      (Set.mem_univ 0) hα.le hH (Set.mem_univ t)⟩

/-- Active non-collinear, collision-free, zero-linear-momentum, zero-angular-momentum, strictly
negative energy initial configuration witness for
`exists_mem_Icc_isSyzygy_of_zero_angularMomentum`: on unit masses with
$z = (1, i, -1 - i)$ and $v = (\tfrac{i}{2}, \tfrac{1}{2}, -\tfrac{1}{2} - \tfrac{i}{2})$,
$P(z) = P(v) = 0$, $J_{\mathbb{C}}(z, v) = 0$, $z$ is non-collinear, and
$H(z, v) = \tfrac{1}{2} - U(z) < 0$. -/
theorem zeroAM_negativeEnergy_initial_witness :
    let m : Fin 3 → ℝ := fun _ ↦ (1 : ℝ)
    let z : Fin 3 → ℂ := ![(1 : ℂ), Complex.I, -1 - Complex.I]
    let v : Fin 3 → ℂ :=
      ![(1 / 2 : ℂ) * Complex.I, (1 / 2 : ℂ), -(1 / 2 : ℂ) - (1 / 2 : ℂ) * Complex.I]
    IsCollisionFree z ∧ linearMomentum m z = 0 ∧ linearMomentum m v = 0 ∧
      angularMomentumComplex m z v = 0 ∧ ¬ IsSyzygy z ∧ newtonianEnergy m z v < 0 := by
  intro m z v
  have hcf : IsCollisionFree z := isCollisionFree_iff.mpr fun a b hab heq ↦ by
    fin_cases a <;> fin_cases b <;> simp [z, Complex.ext_iff] at hab heq
  have hPz : linearMomentum m z = 0 := by
    rw [linearMomentum_def, Fin.sum_univ_three]
    simp [m, z]
  have hPv : linearMomentum m v = 0 := by
    rw [linearMomentum_def, Fin.sum_univ_three, show v 0 = (1 / 2 : ℂ) * Complex.I from rfl,
      show v 1 = (1 / 2 : ℂ) from rfl,
      show v 2 = -(1 / 2 : ℂ) - (1 / 2 : ℂ) * Complex.I from rfl]
    simp only [m, one_smul]
    ring
  have hJ : angularMomentumComplex m z v = 0 := by
    rw [angularMomentumComplex_apply, Fin.sum_univ_three]
    simp [m, z, v]
  have hnsyz : ¬ IsSyzygy z := by
    have hM : totalMass m ≠ 0 := by simp [totalMass_def, m]
    rw [← posAreaDet_eq_zero_iff_isSyzygy (fun _ ↦ one_ne_zero) hM hPz,
      posAreaDet_eq_complexAreaCLM]
    simp [z, complexAreaCLM_apply]
  have hv0 : ‖v 0‖ ^ 2 = 1 / 4 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [v]
    norm_num
  have hv1 : ‖v 1‖ ^ 2 = 1 / 4 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [v]
    norm_num
  have hv2 : ‖v 2‖ ^ 2 = 1 / 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [v]
    norm_num
  have hkin : massNormSq m v = 1 := by
    rw [massNormSq_eq_sum, Fin.sum_univ_three]
    simp only [m, one_mul, hv0, hv1, hv2]
    norm_num
  have h10_sq : ‖z 1 - z 0‖ ^ 2 = 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [z]
    norm_num
  have h10_pos : 0 < ‖z 1 - z 0‖ := hcf.norm_sub_pos (by decide)
  have h10_lt : ‖z 1 - z 0‖ < 2 := by
    rw [← sq_lt_sq₀ h10_pos.le (by norm_num), h10_sq]
    norm_num
  have hpot_gt : (1 / 2 : ℝ) < newtonianPotential m z := by
    rw [newtonianPotential_fin_three_eq]
    have h1 : 0 ≤ m 2 * m 1 / ‖z 2 - z 1‖ :=
      div_nonneg (mul_nonneg zero_le_one zero_le_one) (norm_nonneg _)
    have h2 : 0 ≤ m 0 * m 2 / ‖z 0 - z 2‖ :=
      div_nonneg (mul_nonneg zero_le_one zero_le_one) (norm_nonneg _)
    have h3 : (1 / 2 : ℝ) < m 1 * m 0 / ‖z 1 - z 0‖ := by
      simp only [m, mul_one]
      exact one_div_lt_one_div_of_lt h10_pos h10_lt
    linarith
  have hH : newtonianEnergy m z v < 0 := by
    rw [newtonianEnergy_def, hkin]
    linarith
  exact ⟨hcf, hPz, hPv, hJ, hnsyz, hH⟩

end Witnesses

end Papers.arxiv_2211_02512
