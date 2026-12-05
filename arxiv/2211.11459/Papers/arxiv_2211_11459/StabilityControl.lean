module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihai Ivan, "Dynamics analysis of the
   fractional-order Lagrange system", arXiv:2211.11459, https://arxiv.org/abs/2211.11459.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2211_11459.Defs

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Matignon Spectral Stability and Feedback Stabilization of the Fractional-Order Lagrange System

Formalizes the local spectral stability analysis and linear feedback stabilization results from
Sections 2 and 3 of Mihai Ivan, *Dynamics analysis of the fractional-order Lagrange system*,
`arXiv:2211.11459` (2022):

- **Proposition 2.3**: Matignon angular sector criterion $|\arg(\lambda)| > q\pi/2$, its mutual
  exclusion with spectral instability $|\arg(\lambda)| < q\pi/2$, and its dynamical equivalence with
  asymptotic decay of all linearized Caputo trajectories $D_0^q y(t) = M y(t)$ (plus algebraic
  rate $O((1 + t)^{-\beta})$ for $\beta < q$ and unstable Mittag-Leffler eigenmode trajectories
  whenever a nonnegative real eigenvalue exists).
- **Proposition 2.4**: exact characteristic polynomials of the uncontrolled Jacobian $J(x)$ at
  $e_0$ and along the equilibrium families $E_1, E_2, E_3$, establishing spectral instability of
  every equilibrium state for all fractional orders $q \in (0, 1)$.
- **Proposition 3.1**: spectral and linearized stabilization of the origin $e_0$ in the
  feedback-controlled system `(3.3)` for $c_1 < 0, c_2 < 0$, and instability when
  $c_1 > 0, c_2 > 0$ or $c_1 c_2 < 0$.
- **Proposition 3.2**: Matignon spectral Jacobian criterion for
  `controlledJacobian c₁ c₂ (eqPt1 m)` along $E_1$: spectral stability for $c_1 < 0, c_2 < 0$ and
  $m \in (c_2, -c_2)$, and spectral instability outside $[c_2, -c_2]$ or when
  $c_1 > 0, c_2 > 0$ or $c_1 c_2 < 0$ ($m \ne 0$). Dynamically, this governs the
  equilibrium-preserving shifted-feedback repair, whereas in literal `(3.3)` the points
  $e_1^m$ for $m \ne 0$ are not equilibria (see `DynamicalStability.lean` and `README.md`).
- **Proposition 3.3**: Matignon spectral Jacobian criterion for
  `controlledJacobian c₁ c₂ (eqPt2 m)` and `controlledJacobian c₁ c₂ (eqPt3 m)` along $E_2, E_3$:
  spectral stability for $c_1 < 0, c_2 < 0$ and $m \in (-\sqrt{c_1 c_2}, \sqrt{c_1 c_2})$, and
  spectral instability outside $[-\sqrt{c_1 c_2}, \sqrt{c_1 c_2}]$ or when $c_1 > 0, c_2 < 0$ or
  $c_2 > 0$ ($m \ne 0$). Dynamically, this governs the equilibrium-preserving shifted-feedback
  repair, whereas in literal `(3.3)` the points $e_2^m, e_3^m$ for $m \ne 0$ are not equilibria
  (see `DynamicalStability.lean` and `README.md`).
- **Example 3.1 and Table 3.1**: explicit spectral Jacobian stability/instability verifications
  and machine-checked discrepancy proofs for the decimal eigenvalue printing errors in Rows 3 and 4
  of Table 3.1.

## Main declarations

- `Papers.arxiv_2211_11459.isMatignonSpectrallyStable_iff`,
  `Papers.arxiv_2211_11459.IsMatignonSpectrallyUnstable.not_isMatignonSpectrallyStable`,
  `Papers.arxiv_2211_11459.linearized_tendsto_zero_of_isMatignonStable`,
  `Papers.arxiv_2211_11459.linearized_exists_rpow_decay_of_isMatignonStable`,
  `Papers.arxiv_2211_11459.linearized_exists_not_tendsto_zero_of_nonneg_eigenvector`,
  `Papers.arxiv_2211_11459.linearized_isMatignonStable_iff_all_tendsto_zero`,
  `Papers.arxiv_2211_11459.linearized_eqPt0_isMatignonStable_iff_all_tendsto_zero`:
  Proposition 2.3 spectral characterization and linearized Caputo trajectory stability.
- `Papers.arxiv_2211_11459.charpoly_lagrangeJacobian_eqPt0`,
  `Papers.arxiv_2211_11459.charpoly_lagrangeJacobian_eqPt1`,
  `Papers.arxiv_2211_11459.charpoly_lagrangeJacobian_eqPt2`,
  `Papers.arxiv_2211_11459.charpoly_lagrangeJacobian_eqPt3`: characteristic polynomials of the
  uncontrolled Jacobian along $E_1, E_2, E_3$.
- `Papers.arxiv_2211_11459.uncontrolled_eqPt1_unstable`,
  `Papers.arxiv_2211_11459.uncontrolled_eqPt2_unstable`,
  `Papers.arxiv_2211_11459.uncontrolled_eqPt3_unstable`,
  `Papers.arxiv_2211_11459.uncontrolled_equilibriumSet_unstable`: Proposition 2.4.
- `Papers.arxiv_2211_11459.charpoly_controlledJacobian_eqPt0`,
  `Papers.arxiv_2211_11459.charpoly_controlledJacobian_eqPt1`,
  `Papers.arxiv_2211_11459.charpoly_controlledJacobian_eqPt2`,
  `Papers.arxiv_2211_11459.charpoly_controlledJacobian_eqPt3`: characteristic polynomials of
  $J(x, c_1, c_2)$.
- `Papers.arxiv_2211_11459.controlled_eqPt0_stable_of_neg`,
  `Papers.arxiv_2211_11459.controlled_eqPt0_unstable_of_pos_or_opp`: Proposition 3.1.
- `Papers.arxiv_2211_11459.controlled_eqPt1_stable_of_mem_Ioo`,
  `Papers.arxiv_2211_11459.controlled_eqPt1_unstable_of_outside`,
  `Papers.arxiv_2211_11459.controlled_eqPt1_unstable_of_pos_or_opp`: Proposition 3.2.
- `Papers.arxiv_2211_11459.controlled_eqPt2_stable_of_mem_Ioo`,
  `Papers.arxiv_2211_11459.controlled_eqPt2_unstable_of_outside`,
  `Papers.arxiv_2211_11459.controlled_eqPt2_unstable_of_pos_or_opp`,
  `Papers.arxiv_2211_11459.controlled_eqPt3_stable_of_mem_Ioo`,
  `Papers.arxiv_2211_11459.controlled_eqPt3_unstable_of_outside`,
  `Papers.arxiv_2211_11459.controlled_eqPt3_unstable_of_pos_or_opp`: Proposition 3.3.
- `Papers.arxiv_2211_11459.example3_1_eqPt3_stable_of_mem_Ioo`,
  `Papers.arxiv_2211_11459.example3_1_eqPt3_stable_at_1_75`: Example 3.1.
- `Papers.arxiv_2211_11459.table3_1_row1_eqPt0_stable`,
  `Papers.arxiv_2211_11459.table3_1_row2_eqPt1_stable_at_1`,
  `Papers.arxiv_2211_11459.table3_1_row3_eqPt2_unstable_at_neg2`,
  `Papers.arxiv_2211_11459.table3_1_row4_eqPt3_stable_at_1_75`,
  `Papers.arxiv_2211_11459.erratum_table3_1_row3_eigenvalues`,
  `Papers.arxiv_2211_11459.erratum_table3_1_row4_eigenvalues`: Table 3.1 and eigenvalue
  discrepancy proofs.

## Source correspondence

* `MI-stability_fractional-order-Lagrange_system-2022.tex`:
  - Proposition 2.3 (lines 188–193): `isMatignonSpectrallyStable_iff`,
    `IsMatignonSpectrallyUnstable.not_isMatignonSpectrallyStable`,
    `linearized_tendsto_zero_of_isMatignonStable`,
    `linearized_exists_rpow_decay_of_isMatignonStable`,
    `linearized_exists_not_tendsto_zero_of_nonneg_eigenvector`,
    `linearized_isMatignonStable_iff_all_tendsto_zero`,
    `linearized_eqPt0_isMatignonStable_iff_all_tendsto_zero`.
  - Proposition 2.4 (lines 194–215): `charpoly_lagrangeJacobian_eqPt0`–`eqPt3`,
    `uncontrolled_eqPt0_unstable`–`eqPt3_unstable`, `uncontrolled_equilibriumSet_unstable`.
  - Proposition 3.1 (lines 263–277): `charpoly_controlledJacobian_eqPt0`,
    `controlled_eqPt0_stable_of_neg`, `controlled_eqPt0_unstable_of_pos_or_opp`.
  - Proposition 3.2 (lines 278–299): `charpoly_controlledJacobian_eqPt1`,
    `controlled_eqPt1_stable_of_mem_Ioo`, `controlled_eqPt1_unstable_of_outside`,
    `controlled_eqPt1_unstable_of_pos_or_opp`.
  - Proposition 3.3 (lines 300–323): `charpoly_controlledJacobian_eqPt2`,
    `charpoly_controlledJacobian_eqPt3`, `controlled_eqPt2_stable_of_mem_Ioo`,
    `controlled_eqPt2_unstable_of_outside`, `controlled_eqPt2_unstable_of_pos_or_opp`,
    `controlled_eqPt3_stable_of_mem_Ioo`, `controlled_eqPt3_unstable_of_outside`,
    `controlled_eqPt3_unstable_of_pos_or_opp`.
  - Example 3.1 (lines 324–330): `example3_1_eqPt3_stable_of_mem_Ioo`,
    `example3_1_eqPt3_stable_at_1_75`.
  - Table 3.1 (lines 331–347): `table3_1_row1_charpoly` through
    `table3_1_row4_eqPt3_stable_at_1_75`, `erratum_table3_1_row3_eigenvalues`,
    `erratum_table3_1_row4_eigenvalues`.

## Formalization notes

See `Papers/arxiv_2211_11459/README.md` (`## Formalization Notes` and `## Refuted Key Results`)
for documentation of source discrepancies; machine-checked checks of the decimal eigenvalue
printing errors in Table 3.1 (lines 341–345) are formalized in
`erratum_table3_1_row3_eigenvalues` and `erratum_table3_1_row4_eigenvalues`.
-/

public section

namespace Papers.arxiv_2211_11459

open Matrix Polynomial Set

/-! ### Section 1: Matignon Criterion and Linearized Caputo Stability (Proposition 2.3) -/

/-- Matignon spectral instability condition (Proposition 2.3): some complex root $\lambda$ of the
characteristic polynomial of $M$ satisfies $|\arg(\lambda)| < q \pi / 2$. -/
theorem isMatignonSpectrallyUnstable_iff (q : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) :
    IsMatignonSpectrallyUnstable q M ↔
      ∃ lam : ℂ, Polynomial.aeval lam (M.charpoly) = 0 ∧ |Complex.arg lam| < q * Real.pi / 2 :=
  Iff.rfl

/-- Matignon spectral instability excludes Matignon spectral stability. -/
theorem IsMatignonSpectrallyUnstable.not_isMatignonSpectrallyStable {q : ℝ}
    {M : Matrix (Fin 3) (Fin 3) ℝ} (hu : IsMatignonSpectrallyUnstable q M) :
    ¬ IsMatignonSpectrallyStable q M := by
  intro hs
  rw [isMatignonSpectrallyStable_iff] at hs
  obtain ⟨lam, hroot, hlt⟩ := hu
  exact not_lt_of_gt (hs lam hroot) hlt

/-- **Proposition 2.3** (linearized asymptotic stability): if $0 < q < 1$ and $M$ is Matignon
stable of order $q$, then every Euclidean Caputo solution $y$ of $D_0^q y(t) = M y(t)$ satisfies
$\lim_{t \to \infty} \|y(t)\| = 0$. -/
theorem linearized_tendsto_zero_of_isMatignonStable {q : ℝ} {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hM : M.IsMatignonStable q)
    {y : ℝ → EuclideanSpace ℝ (Fin 3)} (hy : M.IsCaputoEuclideanSol q 0 y) :
    Filter.Tendsto (fun t ↦ ‖y t‖) Filter.atTop (nhds 0) :=
  hM.tendsto_norm_euclidean_atTop_zero hq0 hq1 hy

/-- **Proposition 2.3** (linearized algebraic decay rate): if $0 < \beta < q < 1$ and $M$ is
Matignon stable of order $q$, then every Euclidean Caputo solution $y$ of $D_0^q y(t) = M y(t)$
decays as $\|y(t)\| \le C (1 + t)^{-\beta}$ for all $t \ge 0$. -/
theorem linearized_exists_rpow_decay_of_isMatignonStable {q β : ℝ} {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hM : M.IsMatignonStable q) (hβ0 : 0 < β) (hβq : β < q)
    {y : ℝ → EuclideanSpace ℝ (Fin 3)} (hy : M.IsCaputoEuclideanSol q 0 y) :
    ∃ C > 0, ∀ t ≥ (0 : ℝ), ‖y t‖ ≤ C * (1 + (t - 0)) ^ (-β) :=
  hM.exists_euclidean_rpow_decay hq0 hq1 hβ0 hβq hy

/-- **Proposition 2.3** (linearized instability from a nonnegative real eigenvalue): if
$0 < q < 1$ and $M v = \omega v$ for $\omega \ge 0$ and $v \ne 0$, then the Mittag-Leffler
eigenmode solution $y(t) = E_q(\omega t^q) v$ solves $D_0^q y(t) = M y(t)$ with $y(0) = v$ and
does not converge to $0$ as $t \to \infty$. -/
theorem linearized_exists_not_tendsto_zero_of_nonneg_eigenvector {q ω : ℝ}
    {M : Matrix (Fin 3) (Fin 3) ℝ} {v : Fin 3 → ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hω : 0 ≤ ω) (hv : v ≠ 0) (hmv : M *ᵥ v = ω • v) :
    ∃ y : ℝ → Fin 3 → ℝ, y 0 = v ∧ M.IsCaputoLinearSol q 0 y ∧
      ¬ Filter.Tendsto y Filter.atTop (nhds 0) :=
  Matrix.exists_isCaputoLinearSol_not_tendsto_zero_of_nonneg_eigenvector hq0 hq1 hω hv hmv

/-- **Proposition 2.3** (equivalence for real-spectrum $3 \times 3$ matrices): if every complex
root of `M.charpoly` is real and $q \in (0, 1)$, then `M.IsMatignonStable q` holds if and only
if every Caputo linear solution $y$ of $D_0^q y(t) = M y(t)$ satisfies
$\lim_{t \to \infty} y(t) = 0$. -/
theorem linearized_isMatignonStable_iff_all_tendsto_zero {q : ℝ} {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (hreal : ∀ lam : ℂ, Polynomial.aeval lam (M.charpoly) = 0 → ∃ r : ℝ, lam = (r : ℂ)) :
    M.IsMatignonStable q ↔
      ∀ y : ℝ → Fin 3 → ℝ, M.IsCaputoLinearSol q 0 y → Filter.Tendsto y Filter.atTop (nhds 0) := by
  constructor
  · intro hM y hy
    exact hM.tendsto_atTop_zero hq.1 hq.2 hy
  · intro hall
    rw [Matrix.isMatignonStable_iff]
    intro lam hlam
    obtain ⟨r, rfl⟩ := hreal lam hlam
    have hr_neg : r < 0 := by
      by_contra hr_nonneg
      push Not at hr_nonneg
      have hpoly : Polynomial.eval r M.charpoly = 0 := by
        apply Complex.ofReal_injective
        rw [← Complex.coe_algebraMap, ← Polynomial.eval₂_hom]
        simpa [Polynomial.aeval_def] using hlam
      rw [Matrix.eval_charpoly] at hpoly
      have hdiag : Matrix.scalar (Fin 3) r = r • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
        ext i j
        simp [Matrix.scalar_apply, Matrix.diagonal, Matrix.one_apply]
      have hdet : (r • (1 : Matrix (Fin 3) (Fin 3) ℝ) - M).det = 0 := by
        rwa [hdiag] at hpoly
      obtain ⟨v, hv, hmul⟩ := (Matrix.exists_mulVec_eq_zero_iff).mpr hdet
      have hmv : M *ᵥ v = r • v := by
        have hsub : (r • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ v - M *ᵥ v = 0 := by
          simpa [Matrix.sub_mulVec] using hmul
        rw [Matrix.smul_mulVec, Matrix.one_mulVec] at hsub
        exact (sub_eq_zero.mp hsub).symm
      obtain ⟨y, _, hysol, hnot⟩ :=
        linearized_exists_not_tendsto_zero_of_nonneg_eigenvector hq.1 hq.2 hr_nonneg hv hmv
      exact hnot (hall y hysol)
    have harg : Complex.arg (r : ℂ) = Real.pi :=
      Complex.arg_eq_pi_iff.mpr ⟨by simpa using hr_neg, by simp⟩
    rw [harg, abs_of_pos Real.pi_pos]
    nlinarith [hq.2, Real.pi_pos]

/-! ### Section 2: Uncontrolled Jacobian Characteristic Polynomials and Proposition 2.4 -/

/-- General determinant expansion for the characteristic polynomial $\det(X I - M)$ of a
$3 \times 3$ real matrix $M$ given its nine entries. -/
private lemma charpoly_fin3 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℝ)
    (M : Matrix (Fin 3) (Fin 3) ℝ)
    (h00 : M 0 0 = a00) (h01 : M 0 1 = a01) (h02 : M 0 2 = a02)
    (h10 : M 1 0 = a10) (h11 : M 1 1 = a11) (h12 : M 1 2 = a12)
    (h20 : M 2 0 = a20) (h21 : M 2 1 = a21) (h22 : M 2 2 = a22) :
    M.charpoly =
      (X - C a00) * ((X - C a11) * (X - C a22) - C (a12 * a21)) -
        C a01 * (C a10 * (X - C a22) + C (a12 * a20)) -
        C a02 * (C a10 * C a21 + (X - C a11) * C a20) := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp [Matrix.charmatrix, Matrix.scalar_apply, h00, h01, h02, h10, h11, h12, h20, h21, h22, C_mul]
  ring

/-- Characteristic polynomial of the uncontrolled Jacobian $J(e_0)$ at the origin:
$\det(X I - J(e_0)) = X^3$. -/
theorem charpoly_lagrangeJacobian_eqPt0 :
    (lagrangeJacobian eqPt0).charpoly = X ^ 3 := by
  rw [charpoly_fin3 0 0 0 0 0 0 0 0 0 _ rfl rfl rfl rfl rfl rfl rfl rfl rfl]
  simp [-mul_eq_mul_left_iff]
  ring

/-- Characteristic polynomial of the uncontrolled Jacobian $J(e_1^m)$ along $E_1$:
$\det(X I - J(e_1^m)) = X (X^2 - m^2)$. -/
theorem charpoly_lagrangeJacobian_eqPt1 (m : ℝ) :
    (lagrangeJacobian (eqPt1 m)).charpoly = X * (X ^ 2 - C (m ^ 2)) := by
  rw [charpoly_fin3 0 0 0 0 0 m 0 m 0 _ rfl rfl rfl rfl rfl rfl rfl rfl rfl]
  simp [C_pow]
  ring

/-- Characteristic polynomial of the uncontrolled Jacobian $J(e_2^m)$ along $E_2$:
$\det(X I - J(e_2^m)) = X (X^2 - m^2)$. -/
theorem charpoly_lagrangeJacobian_eqPt2 (m : ℝ) :
    (lagrangeJacobian (eqPt2 m)).charpoly = X * (X ^ 2 - C (m ^ 2)) := by
  rw [charpoly_fin3 0 0 m 0 0 0 m 0 0 _ rfl rfl rfl rfl rfl rfl rfl rfl rfl]
  simp [C_pow]
  ring

/-- Characteristic polynomial of the uncontrolled Jacobian $J(e_3^m)$ along $E_3$:
$\det(X I - J(e_3^m)) = X (X^2 - m^2)$. -/
theorem charpoly_lagrangeJacobian_eqPt3 (m : ℝ) :
    (lagrangeJacobian (eqPt3 m)).charpoly = X * (X ^ 2 - C (m ^ 2)) := by
  rw [charpoly_fin3 0 m 0 m 0 0 0 0 0 _ rfl rfl rfl rfl rfl rfl rfl rfl rfl]
  simp [C_pow]
  ring

/-- **Proposition 2.4** (origin case): the equilibrium $e_0 = (0, 0, 0)^T$ is spectrally unstable
for every $q \in (0, 1)$, because $\lambda = 0$ is a root of its characteristic polynomial. -/
theorem uncontrolled_eqPt0_unstable {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    IsMatignonSpectrallyUnstable q (lagrangeJacobian eqPt0) := by
  refine isMatignonSpectrallyUnstable_of_exists_nonneg_real_root hq.1 ⟨0, le_rfl, ?_⟩
  rw [charpoly_lagrangeJacobian_eqPt0]
  simp

/-- **Proposition 2.4** ($E_1$ family): every equilibrium $e_1^m = (m, 0, 0)^T \in E_1$ is
spectrally unstable for all $q \in (0, 1)$, because $\lambda_1 = 0$ is an eigenvalue of
$J(e_1^m)$. -/
theorem uncontrolled_eqPt1_unstable {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) (m : ℝ) :
    IsMatignonSpectrallyUnstable q (lagrangeJacobian (eqPt1 m)) := by
  refine isMatignonSpectrallyUnstable_of_exists_nonneg_real_root hq.1 ⟨0, le_rfl, ?_⟩
  rw [charpoly_lagrangeJacobian_eqPt1]
  simp

/-- **Proposition 2.4** ($E_2$ family): every equilibrium $e_2^m = (0, m, 0)^T \in E_2$ is
spectrally unstable for all $q \in (0, 1)$, because $\lambda_1 = 0$ is an eigenvalue of
$J(e_2^m)$. -/
theorem uncontrolled_eqPt2_unstable {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) (m : ℝ) :
    IsMatignonSpectrallyUnstable q (lagrangeJacobian (eqPt2 m)) := by
  refine isMatignonSpectrallyUnstable_of_exists_nonneg_real_root hq.1 ⟨0, le_rfl, ?_⟩
  rw [charpoly_lagrangeJacobian_eqPt2]
  simp

/-- **Proposition 2.4** ($E_3$ family): every equilibrium $e_3^m = (0, 0, m)^T \in E_3$ is
spectrally unstable for all $q \in (0, 1)$, because $\lambda_1 = 0$ is an eigenvalue of
$J(e_3^m)$. -/
theorem uncontrolled_eqPt3_unstable {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) (m : ℝ) :
    IsMatignonSpectrallyUnstable q (lagrangeJacobian (eqPt3 m)) := by
  refine isMatignonSpectrallyUnstable_of_exists_nonneg_real_root hq.1 ⟨0, le_rfl, ?_⟩
  rw [charpoly_lagrangeJacobian_eqPt3]
  simp

/-- **Proposition 2.4** (combined statement): every equilibrium state
$x_e \in E_1 \cup E_2 \cup E_3$ of the uncontrolled fractional-order Lagrange system is
spectrally unstable for all $q \in (0, 1)$. -/
theorem uncontrolled_equilibriumSet_unstable {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ equilibriumSet) :
    IsMatignonSpectrallyUnstable q (lagrangeJacobian x) := by
  rcases hx with (⟨m, rfl⟩ | ⟨m, rfl⟩) | ⟨m, rfl⟩
  · exact uncontrolled_eqPt1_unstable hq m
  · exact uncontrolled_eqPt2_unstable hq m
  · exact uncontrolled_eqPt3_unstable hq m

/-! ### Section 3: Characteristic Polynomials of Controlled Jacobians -/

/-- Characteristic polynomial of the controlled Jacobian $J(e_0, c_1, c_2)$ at the origin:
$\det(X I - J(e_0, c_1, c_2)) = (X - c_1)(X - c_2)^2$. -/
theorem charpoly_controlledJacobian_eqPt0 (c₁ c₂ : ℝ) :
    (controlledJacobian c₁ c₂ eqPt0).charpoly = (X - C c₁) * (X - C c₂) ^ 2 := by
  rw [charpoly_fin3 c₁ 0 0 0 c₂ 0 0 0 c₂ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl]
  simp [-mul_eq_mul_left_iff]
  ring

/-- Characteristic polynomial of the controlled Jacobian $J(e_1^m, c_1, c_2)$ along $E_1$:
$\det(X I - J(e_1^m, c_1, c_2)) = (X - c_1)\bigl((X - c_2)^2 - m^2\bigr)$. -/
theorem charpoly_controlledJacobian_eqPt1 (c₁ c₂ m : ℝ) :
    (controlledJacobian c₁ c₂ (eqPt1 m)).charpoly =
      (X - C c₁) * ((X - C c₂) ^ 2 - C (m ^ 2)) := by
  rw [charpoly_fin3 c₁ 0 0 0 c₂ m 0 m c₂ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl]
  simp [-mul_eq_mul_left_iff, C_pow]
  ring

/-- Characteristic polynomial of the controlled Jacobian $J(e_2^m, c_1, c_2)$ along $E_2$:
$\det(X I - J(e_2^m, c_1, c_2)) = (X - c_2)\bigl(X^2 - (c_1 + c_2)X + c_1 c_2 - m^2\bigr)$. -/
theorem charpoly_controlledJacobian_eqPt2 (c₁ c₂ m : ℝ) :
    (controlledJacobian c₁ c₂ (eqPt2 m)).charpoly =
      (X - C c₂) * (X ^ 2 - C (c₁ + c₂) * X + C (c₁ * c₂ - m ^ 2)) := by
  rw [charpoly_fin3 c₁ 0 m 0 c₂ 0 m 0 c₂ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl]
  simp [C_add, C_sub, C_mul, C_pow]
  ring

/-- Characteristic polynomial of the controlled Jacobian $J(e_3^m, c_1, c_2)$ along $E_3$:
$\det(X I - J(e_3^m, c_1, c_2)) = (X - c_2)\bigl(X^2 - (c_1 + c_2)X + c_1 c_2 - m^2\bigr)$. -/
theorem charpoly_controlledJacobian_eqPt3 (c₁ c₂ m : ℝ) :
    (controlledJacobian c₁ c₂ (eqPt3 m)).charpoly =
      (X - C c₂) * (X ^ 2 - C (c₁ + c₂) * X + C (c₁ * c₂ - m ^ 2)) := by
  rw [charpoly_fin3 c₁ m 0 m c₂ 0 0 0 c₂ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl]
  simp [C_add, C_sub, C_mul, C_pow]
  ring

/-! ### Section 4: Stabilization and Instability of $e_0$ (Proposition 3.1) -/

/-- **Proposition 2.3 / 3.1** (linearized trajectory equivalence at the origin): for $q \in (0, 1)$,
`controlledJacobian c₁ c₂ eqPt0` is Matignon stable of order $q$ if and only if every Caputo
solution of the linearized system $D_0^q y(t) = J(e_0, c_1, c_2) y(t)$ converges to $0$ as
$t \to \infty$. -/
theorem linearized_eqPt0_isMatignonStable_iff_all_tendsto_zero {c₁ c₂ q : ℝ}
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    (controlledJacobian c₁ c₂ eqPt0).IsMatignonStable q ↔
      ∀ y : ℝ → Fin 3 → ℝ,
        (controlledJacobian c₁ c₂ eqPt0).IsCaputoLinearSol q 0 y →
        Filter.Tendsto y Filter.atTop (nhds 0) := by
  refine linearized_isMatignonStable_iff_all_tendsto_zero hq fun lam hlam ↦ ?_
  rw [charpoly_controlledJacobian_eqPt0] at hlam
  simp only [map_mul, map_sub, map_pow, aeval_X, aeval_C, mul_eq_zero, sq_eq_zero_iff,
    sub_eq_zero] at hlam
  rcases hlam with rfl | rfl
  · exact ⟨c₁, rfl⟩
  · exact ⟨c₂, rfl⟩

/-- **Proposition 3.1(i)**: if $c_1 < 0$ and $c_2 < 0$, then the origin $e_0$ of the controlled
fractional-order Lagrange system `(3.3)` is Matignon spectrally stable for all $q \in (0, 1)$. -/
theorem controlled_eqPt0_stable_of_neg {c₁ c₂ q : ℝ} (hc₁ : c₁ < 0) (hc₂ : c₂ < 0)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    IsMatignonSpectrallyStable q (controlledJacobian c₁ c₂ eqPt0) := by
  refine isMatignonSpectrallyStable_of_all_roots_neg_real hq.2 fun lam hlam ↦ ?_
  rw [charpoly_controlledJacobian_eqPt0] at hlam
  simp only [map_mul, map_sub, map_pow, aeval_X, aeval_C, mul_eq_zero, sq_eq_zero_iff,
    sub_eq_zero] at hlam
  rcases hlam with rfl | rfl
  · exact ⟨c₁, hc₁, rfl⟩
  · exact ⟨c₂, hc₂, rfl⟩

/-- **Proposition 3.1(ii)**: if $c_1 > 0, c_2 > 0$ or $c_1 c_2 < 0$, then the origin $e_0$ of
`(3.3)` is Matignon spectrally unstable for all $q \in (0, 1)$. -/
theorem controlled_eqPt0_unstable_of_pos_or_opp {c₁ c₂ q : ℝ}
    (hc : (0 < c₁ ∧ 0 < c₂) ∨ c₁ * c₂ < 0) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    IsMatignonSpectrallyUnstable q (controlledJacobian c₁ c₂ eqPt0) := by
  have hpos : 0 < c₁ ∨ 0 < c₂ := by
    rcases hc with ⟨h1, _⟩ | hprod
    · exact Or.inl h1
    · by_cases h1 : 0 < c₁
      · exact Or.inl h1
      · refine Or.inr ?_
        by_contra h2
        push Not at h1 h2
        exact not_le_of_gt hprod (mul_nonneg_of_nonpos_of_nonpos h1 h2)
  rcases hpos with h1 | h2
  · refine isMatignonSpectrallyUnstable_of_exists_nonneg_real_root hq.1 ⟨c₁, h1.le, ?_⟩
    rw [charpoly_controlledJacobian_eqPt0]
    simp
  · refine isMatignonSpectrallyUnstable_of_exists_nonneg_real_root hq.1 ⟨c₂, h2.le, ?_⟩
    rw [charpoly_controlledJacobian_eqPt0]
    simp

/-! ### Section 5: Spectral Jacobian Criterion along $E_1$ (Proposition 3.2) -/

/-- Linear factorization of the controlled characteristic polynomial along $E_1$:
$(X - c_1)\bigl((X - c_2)^2 - m^2\bigr) = (X - c_1)(X - (c_2 + m))(X - (c_2 - m))$. -/
private lemma eqPt1_charpoly_factor (c₁ c₂ m : ℝ) :
    (X - C c₁) * ((X - C c₂) ^ 2 - C (m ^ 2)) =
      (X - C c₁) * ((X - C (c₂ + m)) * (X - C (c₂ - m))) := by
  simp only [C_add, C_sub, C_pow]
  ring

/-- **Proposition 3.2(i)** (spectral Jacobian stability along $E_1$): if $c_1 < 0$ and $c_2 < 0$,
then `controlledJacobian c₁ c₂ (eqPt1 m)` is Matignon spectrally stable for all
$m \in (c_2, -c_2)$ and all $q \in (0, 1)$. Dynamically, this applies to the shifted-feedback
repair around $e_1^m$, whereas in literal `(3.3)` the points $e_1^m$ for $m \ne 0$ are not
equilibria (see `DynamicalStability.lean` and `README.md`). -/
theorem controlled_eqPt1_stable_of_mem_Ioo {c₁ c₂ m q : ℝ} (hc₁ : c₁ < 0) (_hc₂ : c₂ < 0)
    (hm : m ∈ Set.Ioo c₂ (-c₂)) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    IsMatignonSpectrallyStable q (controlledJacobian c₁ c₂ (eqPt1 m)) := by
  refine isMatignonSpectrallyStable_of_all_roots_neg_real hq.2 fun lam hlam ↦ ?_
  rw [charpoly_controlledJacobian_eqPt1, eqPt1_charpoly_factor] at hlam
  simp only [map_mul, map_sub, aeval_X, aeval_C, mul_eq_zero, sub_eq_zero] at hlam
  rcases hlam with h1 | h2 | h3
  · exact ⟨c₁, hc₁, h1⟩
  · exact ⟨c₂ + m, by linarith [hm.2], by simp [h2]⟩
  · exact ⟨c₂ - m, by linarith [hm.1], by simp [h3]⟩

/-- **Proposition 3.2(i)** (spectral Jacobian instability along $E_1$): if $c_1 < 0$ and
$c_2 < 0$, then `controlledJacobian c₁ c₂ (eqPt1 m)` is Matignon spectrally unstable for all
$m \in (-\infty, c_2) \cup (-c_2, \infty)$ and all $q \in (0, 1)$. Dynamically, this applies to
the shifted-feedback repair around $e_1^m$, whereas in literal `(3.3)` the points $e_1^m$ for
$m \ne 0$ are not equilibria (see `DynamicalStability.lean` and `README.md`). -/
theorem controlled_eqPt1_unstable_of_outside {c₁ c₂ m q : ℝ} (_hc₁ : c₁ < 0) (_hc₂ : c₂ < 0)
    (hm : m < c₂ ∨ -c₂ < m) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    IsMatignonSpectrallyUnstable q (controlledJacobian c₁ c₂ (eqPt1 m)) := by
  rcases hm with hlt | hgt
  · refine isMatignonSpectrallyUnstable_of_exists_nonneg_real_root hq.1
      ⟨c₂ - m, by linarith, ?_⟩
    rw [charpoly_controlledJacobian_eqPt1, eqPt1_charpoly_factor]
    simp
  · refine isMatignonSpectrallyUnstable_of_exists_nonneg_real_root hq.1
      ⟨c₂ + m, by linarith, ?_⟩
    rw [charpoly_controlledJacobian_eqPt1, eqPt1_charpoly_factor]
    simp

/-- **Proposition 3.2(ii)** (spectral Jacobian instability along $E_1$): if $c_1 > 0, c_2 > 0$ or
$c_1 c_2 < 0$, then `controlledJacobian c₁ c₂ (eqPt1 m)` is Matignon spectrally unstable for all
$m \in \mathbb{R}^\ast$ and all $q \in (0, 1)$. Dynamically, this applies to the shifted-feedback
repair around $e_1^m$, whereas in literal `(3.3)` the points $e_1^m$ for $m \ne 0$ are not
equilibria (see `DynamicalStability.lean` and `README.md`). -/
theorem controlled_eqPt1_unstable_of_pos_or_opp {c₁ c₂ m q : ℝ}
    (hc : (0 < c₁ ∧ 0 < c₂) ∨ c₁ * c₂ < 0) (_hm : m ≠ 0) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    IsMatignonSpectrallyUnstable q (controlledJacobian c₁ c₂ (eqPt1 m)) := by
  have hpos : 0 < c₁ ∨ 0 < c₂ := by
    rcases hc with ⟨h1, _⟩ | hprod
    · exact Or.inl h1
    · by_cases h1 : 0 < c₁
      · exact Or.inl h1
      · refine Or.inr ?_
        by_contra h2
        push Not at h1 h2
        exact not_le_of_gt hprod (mul_nonneg_of_nonpos_of_nonpos h1 h2)
  rcases hpos with h1 | h2
  · refine isMatignonSpectrallyUnstable_of_exists_nonneg_real_root hq.1 ⟨c₁, h1.le, ?_⟩
    rw [charpoly_controlledJacobian_eqPt1]
    simp
  · by_cases hm0 : 0 ≤ m
    · refine isMatignonSpectrallyUnstable_of_exists_nonneg_real_root hq.1
        ⟨c₂ + m, by linarith, ?_⟩
      rw [charpoly_controlledJacobian_eqPt1, eqPt1_charpoly_factor]
      simp
    · refine isMatignonSpectrallyUnstable_of_exists_nonneg_real_root hq.1
        ⟨c₂ - m, by linarith, ?_⟩
      rw [charpoly_controlledJacobian_eqPt1, eqPt1_charpoly_factor]
      simp

/-! ### Section 6: Spectral Jacobian Criterion along $E_2$ and $E_3$ (Proposition 3.3) -/

/-- Product identity for the real roots $((c_1 + c_2) \pm \sqrt{\Delta})/2$ of
$X^2 - (c_1 + c_2)X + c_1 c_2 - m^2$. -/
private lemma quadratic_roots_mul (c₁ c₂ m : ℝ) :
    (((c₁ + c₂) + Real.sqrt ((c₁ - c₂) ^ 2 + 4 * m ^ 2)) / 2) *
      (((c₁ + c₂) - Real.sqrt ((c₁ - c₂) ^ 2 + 4 * m ^ 2)) / 2) = c₁ * c₂ - m ^ 2 := by
  set Δ := (c₁ - c₂) ^ 2 + 4 * m ^ 2
  have hΔ : 0 ≤ Δ := by positivity
  calc
    (((c₁ + c₂) + Real.sqrt Δ) / 2) * (((c₁ + c₂) - Real.sqrt Δ) / 2)
        = ((c₁ + c₂) ^ 2 - Real.sqrt Δ ^ 2) / 4 := by ring
    _ = ((c₁ + c₂) ^ 2 - Δ) / 4 := by rw [Real.sq_sqrt hΔ]
    _ = c₁ * c₂ - m ^ 2 := by dsimp [Δ]; ring

/-- Real factorization of the quadratic factor $X^2 - (c_1 + c_2)X + c_1 c_2 - m^2$ using the
nonnegative discriminant $\Delta = (c_1 - c_2)^2 + 4m^2 \ge 0$. -/
private lemma quadratic_factor_eq (c₁ c₂ m : ℝ) :
    X ^ 2 - C (c₁ + c₂) * X + C (c₁ * c₂ - m ^ 2) =
      (X - C (((c₁ + c₂) + Real.sqrt ((c₁ - c₂) ^ 2 + 4 * m ^ 2)) / 2)) *
        (X - C (((c₁ + c₂) - Real.sqrt ((c₁ - c₂) ^ 2 + 4 * m ^ 2)) / 2)) := by
  set Δ := (c₁ - c₂) ^ 2 + 4 * m ^ 2
  have hsum :
      ((c₁ + c₂) + Real.sqrt Δ) / 2 + ((c₁ + c₂) - Real.sqrt Δ) / 2 = c₁ + c₂ := by ring
  calc
    X ^ 2 - C (c₁ + c₂) * X + C (c₁ * c₂ - m ^ 2)
        = X ^ 2 - C (((c₁ + c₂) + Real.sqrt Δ) / 2 + ((c₁ + c₂) - Real.sqrt Δ) / 2) * X +
            C ((((c₁ + c₂) + Real.sqrt Δ) / 2) * (((c₁ + c₂) - Real.sqrt Δ) / 2)) := by
          rw [hsum, quadratic_roots_mul]
    _ = (X - C (((c₁ + c₂) + Real.sqrt Δ) / 2)) *
          (X - C (((c₁ + c₂) - Real.sqrt Δ) / 2)) := by
          simp only [C_add, C_mul]
          ring

/-- Whenever $c_1 c_2 - m^2 < 0$, the larger quadratic root
$r_1 = \bigl((c_1 + c_2) + \sqrt{(c_1 - c_2)^2 + 4m^2}\bigr) / 2$ is strictly positive, so
$(X - c_2)\bigl(X^2 - (c_1 + c_2)X + c_1 c_2 - m^2\bigr)$ has a positive real root. -/
private lemma eqPt23_exists_pos_root_of_det_neg {c₁ c₂ m : ℝ} (hdet : c₁ * c₂ - m ^ 2 < 0) :
    ∃ r : ℝ, 0 ≤ r ∧ Polynomial.aeval (r : ℂ)
      ((X - C c₂) * (X ^ 2 - C (c₁ + c₂) * X + C (c₁ * c₂ - m ^ 2))) = 0 := by
  set Δ := (c₁ - c₂) ^ 2 + 4 * m ^ 2
  set r₁ := ((c₁ + c₂) + Real.sqrt Δ) / 2
  set r₂ := ((c₁ + c₂) - Real.sqrt Δ) / 2
  have hr₂_le_r₁ : r₂ ≤ r₁ := by
    have := Real.sqrt_nonneg Δ
    dsimp [r₁, r₂]
    linarith
  have hr_prod : r₁ * r₂ = c₁ * c₂ - m ^ 2 := quadratic_roots_mul c₁ c₂ m
  have hr₁_pos : 0 < r₁ := by
    by_contra h1
    push Not at h1
    have hr₂_nonpos : r₂ ≤ 0 := le_trans hr₂_le_r₁ h1
    linarith [mul_nonneg_of_nonpos_of_nonpos h1 hr₂_nonpos]
  refine ⟨r₁, hr₁_pos.le, ?_⟩
  rw [quadratic_factor_eq]
  simp [r₁, Δ]

/-- Auxiliary criterion for Proposition 3.3(i) stability: when $c_1 < 0$, $c_2 < 0$, and
$m \in (-\sqrt{c_1 c_2}, \sqrt{c_1 c_2})$, every complex root of
$(X - c_2)\bigl(X^2 - (c_1 + c_2)X + c_1 c_2 - m^2\bigr)$ is a strictly negative real. -/
private lemma eqPt23_all_roots_neg_real {c₁ c₂ m : ℝ} (hc₁ : c₁ < 0) (hc₂ : c₂ < 0)
    (hm : m ∈ Set.Ioo (-Real.sqrt (c₁ * c₂)) (Real.sqrt (c₁ * c₂)))
    (lam : ℂ) (hlam : Polynomial.aeval lam
      ((X - C c₂) * (X ^ 2 - C (c₁ + c₂) * X + C (c₁ * c₂ - m ^ 2))) = 0) :
    ∃ r : ℝ, r < 0 ∧ lam = (r : ℂ) := by
  set Δ := (c₁ - c₂) ^ 2 + 4 * m ^ 2
  set r₁ := ((c₁ + c₂) + Real.sqrt Δ) / 2
  set r₂ := ((c₁ + c₂) - Real.sqrt Δ) / 2
  have hsqrt_nonneg : 0 ≤ Real.sqrt Δ := Real.sqrt_nonneg Δ
  have hr₂_le_r₁ : r₂ ≤ r₁ := by dsimp [r₁, r₂]; linarith
  have hr_sum : r₁ + r₂ = c₁ + c₂ := by dsimp [r₁, r₂]; ring
  have hr_prod : r₁ * r₂ = c₁ * c₂ - m ^ 2 := quadratic_roots_mul c₁ c₂ m
  have hprod_pos : 0 < c₁ * c₂ := mul_pos_of_neg_of_neg hc₁ hc₂
  have hm_sq : m ^ 2 < c₁ * c₂ := by
    have habs : |m| < Real.sqrt (c₁ * c₂) := abs_lt.mpr hm
    have h1 : |m| ^ 2 < Real.sqrt (c₁ * c₂) ^ 2 :=
      pow_lt_pow_left₀ habs (abs_nonneg m) (by decide)
    rw [sq_abs, Real.sq_sqrt hprod_pos.le] at h1
    exact h1
  have hr₁_neg : r₁ < 0 := by
    by_contra h1
    push Not at h1
    have hr₂_pos : 0 < r₂ := by
      by_contra h2
      push Not at h2
      linarith [mul_nonpos_of_nonneg_of_nonpos h1 h2]
    linarith
  have hr₂_neg : r₂ < 0 := lt_of_le_of_lt hr₂_le_r₁ hr₁_neg
  rw [quadratic_factor_eq] at hlam
  simp only [map_mul, map_sub, aeval_X, aeval_C, mul_eq_zero, sub_eq_zero] at hlam
  rcases hlam with rfl | rfl | rfl
  · exact ⟨c₂, hc₂, rfl⟩
  · exact ⟨r₁, hr₁_neg, rfl⟩
  · exact ⟨r₂, hr₂_neg, rfl⟩

/-- Auxiliary criterion for Proposition 3.3(i) instability: when $c_1 < 0$, $c_2 < 0$, and
$m \notin [-\sqrt{c_1 c_2}, \sqrt{c_1 c_2}]$, the polynomial
$(X - c_2)\bigl(X^2 - (c_1 + c_2)X + c_1 c_2 - m^2\bigr)$ has a positive real root. -/
private lemma eqPt23_exists_pos_root_of_outside {c₁ c₂ m : ℝ} (hc₁ : c₁ < 0) (hc₂ : c₂ < 0)
    (hm : m < -Real.sqrt (c₁ * c₂) ∨ Real.sqrt (c₁ * c₂) < m) :
    ∃ r : ℝ, 0 ≤ r ∧ Polynomial.aeval (r : ℂ)
      ((X - C c₂) * (X ^ 2 - C (c₁ + c₂) * X + C (c₁ * c₂ - m ^ 2))) = 0 := by
  have hprod_pos : 0 < c₁ * c₂ := mul_pos_of_neg_of_neg hc₁ hc₂
  have hm_sq : c₁ * c₂ < m ^ 2 := by
    have habs : Real.sqrt (c₁ * c₂) < |m| :=
      lt_abs.mpr (hm.elim (fun h ↦ Or.inr (by linarith)) Or.inl)
    have h1 : Real.sqrt (c₁ * c₂) ^ 2 < |m| ^ 2 :=
      pow_lt_pow_left₀ habs (Real.sqrt_nonneg _) (by decide)
    rw [sq_abs, Real.sq_sqrt hprod_pos.le] at h1
    exact h1
  exact eqPt23_exists_pos_root_of_det_neg (by linarith)

/-- Auxiliary criterion for Proposition 3.3(ii) instability: when $(c_1 > 0 \wedge c_2 < 0)$ or
$c_2 > 0$, and $m \ne 0$, the polynomial $(X - c_2)\bigl(X^2 - (c_1 + c_2)X + c_1 c_2 - m^2\bigr)$
has a positive real root. -/
private lemma eqPt23_exists_pos_root_of_pos_or_opp {c₁ c₂ m : ℝ}
    (hc : (0 < c₁ ∧ c₂ < 0) ∨ 0 < c₂) (hm : m ≠ 0) :
    ∃ r : ℝ, 0 ≤ r ∧ Polynomial.aeval (r : ℂ)
      ((X - C c₂) * (X ^ 2 - C (c₁ + c₂) * X + C (c₁ * c₂ - m ^ 2))) = 0 := by
  rcases hc with ⟨hc₁, hc₂⟩ | hc₂
  · have hprod_neg : c₁ * c₂ < 0 := mul_neg_of_pos_of_neg hc₁ hc₂
    have hm_sq : 0 < m ^ 2 := sq_pos_of_ne_zero hm
    exact eqPt23_exists_pos_root_of_det_neg (by linarith)
  · refine ⟨c₂, hc₂.le, ?_⟩
    simp

/-- **Proposition 3.3(i)** ($E_2$, spectral Jacobian stability): if $c_1 < 0$ and $c_2 < 0$, then
`controlledJacobian c₁ c₂ (eqPt2 m)` is Matignon spectrally stable for all
$m \in (-\sqrt{c_1 c_2}, \sqrt{c_1 c_2})$ and all $q \in (0, 1)$. Dynamically, this applies to
the shifted-feedback repair around $e_2^m$, whereas in literal `(3.3)` the points $e_2^m$ for
$m \ne 0$ are not equilibria (see `DynamicalStability.lean` and `README.md`). -/
theorem controlled_eqPt2_stable_of_mem_Ioo {c₁ c₂ m q : ℝ} (hc₁ : c₁ < 0) (hc₂ : c₂ < 0)
    (hm : m ∈ Set.Ioo (-Real.sqrt (c₁ * c₂)) (Real.sqrt (c₁ * c₂)))
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    IsMatignonSpectrallyStable q (controlledJacobian c₁ c₂ (eqPt2 m)) := by
  refine isMatignonSpectrallyStable_of_all_roots_neg_real hq.2 fun lam hlam ↦ ?_
  rw [charpoly_controlledJacobian_eqPt2] at hlam
  exact eqPt23_all_roots_neg_real hc₁ hc₂ hm lam hlam

/-- **Proposition 3.3(i)** ($E_2$, spectral Jacobian instability): if $c_1 < 0$ and $c_2 < 0$,
then `controlledJacobian c₁ c₂ (eqPt2 m)` is Matignon spectrally unstable for all
$m \in (-\infty, -\sqrt{c_1 c_2}) \cup (\sqrt{c_1 c_2}, \infty)$ and all $q \in (0, 1)$.
Dynamically, this applies to the shifted-feedback repair around $e_2^m$, whereas in literal `(3.3)`
the points $e_2^m$ for $m \ne 0$ are not equilibria (see `DynamicalStability.lean` and
`README.md`). -/
theorem controlled_eqPt2_unstable_of_outside {c₁ c₂ m q : ℝ} (hc₁ : c₁ < 0) (hc₂ : c₂ < 0)
    (hm : m < -Real.sqrt (c₁ * c₂) ∨ Real.sqrt (c₁ * c₂) < m)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    IsMatignonSpectrallyUnstable q (controlledJacobian c₁ c₂ (eqPt2 m)) := by
  refine isMatignonSpectrallyUnstable_of_exists_nonneg_real_root hq.1 ?_
  rw [charpoly_controlledJacobian_eqPt2]
  exact eqPt23_exists_pos_root_of_outside hc₁ hc₂ hm

/-- **Proposition 3.3(ii)** ($E_2$, spectral Jacobian instability): if $c_1 > 0, c_2 < 0$ or
$c_2 > 0$, then `controlledJacobian c₁ c₂ (eqPt2 m)` is Matignon spectrally unstable for all
$m \in \mathbb{R}^\ast$ and all $q \in (0, 1)$. Dynamically, this applies to the shifted-feedback
repair around $e_2^m$, whereas in literal `(3.3)` the points $e_2^m$ for $m \ne 0$ are not
equilibria (see `DynamicalStability.lean` and `README.md`). -/
theorem controlled_eqPt2_unstable_of_pos_or_opp {c₁ c₂ m q : ℝ}
    (hc : (0 < c₁ ∧ c₂ < 0) ∨ 0 < c₂) (hm : m ≠ 0) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    IsMatignonSpectrallyUnstable q (controlledJacobian c₁ c₂ (eqPt2 m)) := by
  refine isMatignonSpectrallyUnstable_of_exists_nonneg_real_root hq.1 ?_
  rw [charpoly_controlledJacobian_eqPt2]
  exact eqPt23_exists_pos_root_of_pos_or_opp hc hm

/-- **Proposition 3.3(i)** ($E_3$, spectral Jacobian stability): if $c_1 < 0$ and $c_2 < 0$, then
`controlledJacobian c₁ c₂ (eqPt3 m)` is Matignon spectrally stable for all
$m \in (-\sqrt{c_1 c_2}, \sqrt{c_1 c_2})$ and all $q \in (0, 1)$. Dynamically, this applies to
the shifted-feedback repair around $e_3^m$, whereas in literal `(3.3)` the points $e_3^m$ for
$m \ne 0$ are not equilibria (see `DynamicalStability.lean` and `README.md`). -/
theorem controlled_eqPt3_stable_of_mem_Ioo {c₁ c₂ m q : ℝ} (hc₁ : c₁ < 0) (hc₂ : c₂ < 0)
    (hm : m ∈ Set.Ioo (-Real.sqrt (c₁ * c₂)) (Real.sqrt (c₁ * c₂)))
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    IsMatignonSpectrallyStable q (controlledJacobian c₁ c₂ (eqPt3 m)) := by
  refine isMatignonSpectrallyStable_of_all_roots_neg_real hq.2 fun lam hlam ↦ ?_
  rw [charpoly_controlledJacobian_eqPt3] at hlam
  exact eqPt23_all_roots_neg_real hc₁ hc₂ hm lam hlam

/-- **Proposition 3.3(i)** ($E_3$, spectral Jacobian instability): if $c_1 < 0$ and $c_2 < 0$,
then `controlledJacobian c₁ c₂ (eqPt3 m)` is Matignon spectrally unstable for all
$m \in (-\infty, -\sqrt{c_1 c_2}) \cup (\sqrt{c_1 c_2}, \infty)$ and all $q \in (0, 1)$.
Dynamically, this applies to the shifted-feedback repair around $e_3^m$, whereas in literal `(3.3)`
the points $e_3^m$ for $m \ne 0$ are not equilibria (see `DynamicalStability.lean` and
`README.md`). -/
theorem controlled_eqPt3_unstable_of_outside {c₁ c₂ m q : ℝ} (hc₁ : c₁ < 0) (hc₂ : c₂ < 0)
    (hm : m < -Real.sqrt (c₁ * c₂) ∨ Real.sqrt (c₁ * c₂) < m)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    IsMatignonSpectrallyUnstable q (controlledJacobian c₁ c₂ (eqPt3 m)) := by
  refine isMatignonSpectrallyUnstable_of_exists_nonneg_real_root hq.1 ?_
  rw [charpoly_controlledJacobian_eqPt3]
  exact eqPt23_exists_pos_root_of_outside hc₁ hc₂ hm

/-- **Proposition 3.3(ii)** ($E_3$, spectral Jacobian instability): if $c_1 > 0, c_2 < 0$ or
$c_2 > 0$, then `controlledJacobian c₁ c₂ (eqPt3 m)` is Matignon spectrally unstable for all
$m \in \mathbb{R}^\ast$ and all $q \in (0, 1)$. Dynamically, this applies to the shifted-feedback
repair around $e_3^m$, whereas in literal `(3.3)` the points $e_3^m$ for $m \ne 0$ are not
equilibria (see `DynamicalStability.lean` and `README.md`). -/
theorem controlled_eqPt3_unstable_of_pos_or_opp {c₁ c₂ m q : ℝ}
    (hc : (0 < c₁ ∧ c₂ < 0) ∨ 0 < c₂) (hm : m ≠ 0) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    IsMatignonSpectrallyUnstable q (controlledJacobian c₁ c₂ (eqPt3 m)) := by
  refine isMatignonSpectrallyUnstable_of_exists_nonneg_real_root hq.1 ?_
  rw [charpoly_controlledJacobian_eqPt3]
  exact eqPt23_exists_pos_root_of_pos_or_opp hc hm

/-! ### Section 7: Example 3.1, Table 3.1, and Eigenvalue Discrepancies -/

/-- **Example 3.1** (spectral Jacobian stability interval): for $c_1 = -1.75$ and $c_2 = -2$, we
have $1.8708 < \sqrt{c_1 c_2} = \sqrt{3.5}$, so `controlledJacobian (-1.75) (-2) (eqPt3 m)` is
Matignon spectrally stable for every $m \in (-1.8708, 1.8708)$ and every $q \in (0, 1)$.
Dynamically, this applies to the shifted-feedback repair around $e_3^m$, whereas in literal `(3.3)`
the points $e_3^m$ for $m \ne 0$ are not equilibria (see `DynamicalStability.lean` and
`README.md`). -/
theorem example3_1_eqPt3_stable_of_mem_Ioo {m q : ℝ}
    (hm : m ∈ Set.Ioo (-1.8708 : ℝ) 1.8708) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    IsMatignonSpectrallyStable q (controlledJacobian (-1.75) (-2) (eqPt3 m)) := by
  have hsqrt : (1.8708 : ℝ) < Real.sqrt ((-1.75) * (-2)) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.8708)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact controlled_eqPt3_stable_of_mem_Ioo (by norm_num) (by norm_num)
    ⟨by linarith [hm.1], by linarith [hm.2]⟩ hq

/-- **Example 3.1** (spectral Jacobian stability at $m = 1.75$): for $c_1 = -1.75$, $c_2 = -2$,
and $m = 1.75$, `controlledJacobian (-1.75) (-2) (eqPt3 1.75)` is Matignon spectrally stable for
all $q \in (0, 1)$ (applying dynamically to the shifted-feedback repair; in literal `(3.3)`
$e_3^{1.75}$ is not an equilibrium). -/
theorem example3_1_eqPt3_stable_at_1_75 {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    IsMatignonSpectrallyStable q (controlledJacobian (-1.75) (-2) (eqPt3 1.75)) :=
  example3_1_eqPt3_stable_of_mem_Ioo ⟨by norm_num, by norm_num⟩ hq

/-- **Table 3.1, Row 1** (eigenvalues): for $c_1 = -0.2$ and $c_2 = -0.8$, the characteristic
polynomial at $e_0$ has eigenvalues $\lambda_1 = -0.2$ and $\lambda_{2,3} = -0.8$. -/
theorem table3_1_row1_charpoly :
    (controlledJacobian (-0.2) (-0.8) eqPt0).charpoly =
      (X - C (-0.2)) * (X - C (-0.8)) ^ 2 :=
  charpoly_controlledJacobian_eqPt0 (-0.2) (-0.8)

/-- **Table 3.1, Row 1** (stability): for $c_1 = -0.2$ and $c_2 = -0.8$, the origin $e_0$ is
Matignon spectrally stable for all $q \in (0, 1)$. -/
theorem table3_1_row1_eqPt0_stable {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    IsMatignonSpectrallyStable q (controlledJacobian (-0.2) (-0.8) eqPt0) :=
  controlled_eqPt0_stable_of_neg (by norm_num) (by norm_num) hq

/-- **Table 3.1, Row 2** (exact eigenvalues at $m = 1$): for $c_1 = -2$, $c_2 = -1.85$, and
$m = 1$, the characteristic polynomial of `controlledJacobian (-2) (-1.85) (eqPt1 1)` has
eigenvalues $\lambda_1 = -2$, $\lambda_2 = -0.85$, and $\lambda_3 = -2.85$. -/
theorem table3_1_row2_charpoly_at_1 :
    (controlledJacobian (-2) (-1.85) (eqPt1 1)).charpoly =
      (X - C (-2)) * ((X - C (-0.85)) * (X - C (-2.85))) := by
  rw [charpoly_controlledJacobian_eqPt1, eqPt1_charpoly_factor]
  have h1 : (-1.85 : ℝ) + 1 = -0.85 := by norm_num
  have h2 : (-1.85 : ℝ) - 1 = -2.85 := by norm_num
  rw [h1, h2]

/-- **Table 3.1, Row 2** (spectral Jacobian stability interval): for $c_1 = -2$ and $c_2 = -1.85$,
`controlledJacobian (-2) (-1.85) (eqPt1 m)` is Matignon spectrally stable for all
$m \in (-1.85, 1.85)$ and all $q \in (0, 1)$ (governing the shifted-feedback repair; in literal
`(3.3)` $e_1^m$ for $m \ne 0$ is not an equilibrium). -/
theorem table3_1_row2_eqPt1_stable_of_mem_Ioo {m q : ℝ}
    (hm : m ∈ Set.Ioo (-1.85 : ℝ) 1.85) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    IsMatignonSpectrallyStable q (controlledJacobian (-2) (-1.85) (eqPt1 m)) :=
  controlled_eqPt1_stable_of_mem_Ioo (by norm_num) (by norm_num)
    ⟨hm.1, by linarith [hm.2]⟩ hq

/-- **Table 3.1, Row 2** (spectral Jacobian stability at $m = 1$): for $c_1 = -2$, $c_2 = -1.85$,
and $m = 1$, `controlledJacobian (-2) (-1.85) (eqPt1 1)` is Matignon spectrally stable for all
$q \in (0, 1)$ (governing the shifted-feedback repair; in literal `(3.3)` $e_1^1$ is not an
equilibrium). -/
theorem table3_1_row2_eqPt1_stable_at_1 {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    IsMatignonSpectrallyStable q (controlledJacobian (-2) (-1.85) (eqPt1 1)) :=
  table3_1_row2_eqPt1_stable_of_mem_Ioo ⟨by norm_num, by norm_num⟩ hq

/-- **Table 3.1, Row 3** (spectral Jacobian instability region): for $c_1 = -7.2$ and
$c_2 = -0.2$, we have $\sqrt{c_1 c_2} = 1.2$, so `controlledJacobian (-7.2) (-0.2) (eqPt2 m)` is
Matignon spectrally unstable for all $m \in (-\infty, -1.2) \cup (1.2, \infty)$ and all
$q \in (0, 1)$ (governing the shifted-feedback repair; in literal `(3.3)` $e_2^m$ for $m \ne 0$
is not an equilibrium). -/
theorem table3_1_row3_eqPt2_unstable_of_outside {m q : ℝ}
    (hm : m < -1.2 ∨ (1.2 : ℝ) < m) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    IsMatignonSpectrallyUnstable q (controlledJacobian (-7.2) (-0.2) (eqPt2 m)) := by
  have hsqrt : Real.sqrt ((-7.2) * (-0.2)) = 1.2 := by
    rw [show (-7.2 : ℝ) * (-0.2) = 1.2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine controlled_eqPt2_unstable_of_outside (by norm_num) (by norm_num) ?_ hq
  rw [hsqrt]
  exact hm

/-- **Table 3.1, Row 3** (spectral Jacobian instability at $m = -2$): for $c_1 = -7.2$,
$c_2 = -0.2$, and $m = -2$, `controlledJacobian (-7.2) (-0.2) (eqPt2 (-2))` is Matignon
spectrally unstable for all $q \in (0, 1)$ (governing the shifted-feedback repair; in literal
`(3.3)` $e_2^{-2}$ is not an equilibrium). -/
theorem table3_1_row3_eqPt2_unstable_at_neg2 {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    IsMatignonSpectrallyUnstable q (controlledJacobian (-7.2) (-0.2) (eqPt2 (-2))) :=
  table3_1_row3_eqPt2_unstable_of_outside (Or.inl (by norm_num)) hq

/-- **Table 3.1, Row 4** (spectral Jacobian stability interval): for $c_1 = -1.75$ and
$c_2 = -2$, `controlledJacobian (-1.75) (-2) (eqPt3 m)` is Matignon spectrally stable for all
$m \in (-1.8708, 1.8708)$ and all $q \in (0, 1)$ (governing the shifted-feedback repair; in
literal `(3.3)` $e_3^m$ for $m \ne 0$ is not an equilibrium). -/
theorem table3_1_row4_eqPt3_stable_of_mem_Ioo {m q : ℝ}
    (hm : m ∈ Set.Ioo (-1.8708 : ℝ) 1.8708) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    IsMatignonSpectrallyStable q (controlledJacobian (-1.75) (-2) (eqPt3 m)) :=
  example3_1_eqPt3_stable_of_mem_Ioo hm hq

/-- **Table 3.1, Row 4** (spectral Jacobian stability at $m = 1.75$): for $c_1 = -1.75$,
$c_2 = -2$, and $m = 1.75$, `controlledJacobian (-1.75) (-2) (eqPt3 1.75)` is Matignon
spectrally stable for all $q \in (0, 1)$ (governing the shifted-feedback repair; in literal
`(3.3)` $e_3^{1.75}$ is not an equilibrium). -/
theorem table3_1_row4_eqPt3_stable_at_1_75 {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    IsMatignonSpectrallyStable q (controlledJacobian (-1.75) (-2) (eqPt3 1.75)) :=
  example3_1_eqPt3_stable_at_1_75 hq

/-- **Table 3.1, Row 3 Discrepancy** (`MI-stability_fractional-order-Lagrange_system-2022.tex`,
lines 341–345): for $(c_1, c_2, m) = (-7.2, -0.2, -2)$, the table's printed decimal eigenvalues
$0.4182$ and $-7.8182$ are not roots of the characteristic polynomial of
`controlledJacobian (-7.2) (-0.2) (eqPt2 (-2))`; the exact quadratic roots are
$r_{1,2} = (-7.4 \pm \sqrt{65})/2$, satisfying $0.331 < r_1 < 0.332$ and
$-7.732 < r_2 < -7.731$. -/
theorem erratum_table3_1_row3_eigenvalues :
    (Polynomial.aeval (0.4182 : ℝ) (controlledJacobian (-7.2) (-0.2) (eqPt2 (-2))).charpoly ≠ 0) ∧
    (Polynomial.aeval (-7.8182 : ℝ) (controlledJacobian (-7.2) (-0.2) (eqPt2 (-2))).charpoly ≠ 0) ∧
    (let r₁ := ((-7.2 + (-0.2)) + Real.sqrt ((-7.2 - (-0.2)) ^ 2 + 4 * (-2 : ℝ) ^ 2)) / 2;
     let r₂ := ((-7.2 + (-0.2)) - Real.sqrt ((-7.2 - (-0.2)) ^ 2 + 4 * (-2 : ℝ) ^ 2)) / 2;
     Polynomial.aeval r₁ (controlledJacobian (-7.2) (-0.2) (eqPt2 (-2))).charpoly = 0 ∧
     Polynomial.aeval r₂ (controlledJacobian (-7.2) (-0.2) (eqPt2 (-2))).charpoly = 0 ∧
     0.331 < r₁ ∧ r₁ < 0.332 ∧ -7.732 < r₂ ∧ r₂ < -7.731) := by
  have hchar :
      (controlledJacobian (-7.2) (-0.2) (eqPt2 (-2))).charpoly =
        (X - C (-0.2)) * (X ^ 2 - C (-7.2 + (-0.2)) * X + C ((-7.2) * (-0.2) - (-2) ^ 2)) :=
    charpoly_controlledJacobian_eqPt2 (-7.2) (-0.2) (-2)
  refine ⟨?_, ?_, ?_⟩
  · rw [hchar]
    simp only [map_mul, map_sub, map_add, map_pow, aeval_X, aeval_C]
    norm_num
  · rw [hchar]
    simp only [map_mul, map_sub, map_add, map_pow, aeval_X, aeval_C]
    norm_num
  · dsimp only
    have hΔ : (-7.2 - (-0.2)) ^ 2 + 4 * (-2 : ℝ) ^ 2 = 65 := by norm_num
    have hsqrt_lo : (8.062 : ℝ) < Real.sqrt 65 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8.062)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hsqrt_hi : Real.sqrt 65 < (8.064 : ℝ) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8.064)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hr₁ :
        Polynomial.aeval
          (((-7.2 + (-0.2)) + Real.sqrt ((-7.2 - (-0.2)) ^ 2 + 4 * (-2 : ℝ) ^ 2)) / 2)
          (controlledJacobian (-7.2) (-0.2) (eqPt2 (-2))).charpoly = 0 := by
      rw [hchar, quadratic_factor_eq]
      simp
    have hr₂ :
        Polynomial.aeval
          (((-7.2 + (-0.2)) - Real.sqrt ((-7.2 - (-0.2)) ^ 2 + 4 * (-2 : ℝ) ^ 2)) / 2)
          (controlledJacobian (-7.2) (-0.2) (eqPt2 (-2))).charpoly = 0 := by
      rw [hchar, quadratic_factor_eq]
      simp
    rw [hΔ] at hr₁ hr₂ ⊢
    exact ⟨hr₁, hr₂, by linarith, by linarith, by linarith, by linarith⟩

/-- **Table 3.1, Row 4 Discrepancy** (`MI-stability_fractional-order-Lagrange_system-2022.tex`,
lines 341–345): for $(c_1, c_2, m) = (-1.75, -2, 1.75)$, the table's printed decimal eigenvalues
$-0.9911$ and $-2.7588$ are not roots of the characteristic polynomial of
`controlledJacobian (-1.75) (-2) (eqPt3 1.75)`; the exact quadratic roots are
$r_{1,2} = (-3.75 \pm \sqrt{12.3125})/2$, satisfying $-0.121 < r_1 < -0.120$ and
$-3.630 < r_2 < -3.629$. -/
theorem erratum_table3_1_row4_eigenvalues :
    (Polynomial.aeval (-0.9911 : ℝ) (controlledJacobian (-1.75) (-2) (eqPt3 1.75)).charpoly ≠ 0) ∧
    (Polynomial.aeval (-2.7588 : ℝ) (controlledJacobian (-1.75) (-2) (eqPt3 1.75)).charpoly ≠ 0) ∧
    (let r₁ := ((-1.75 + (-2)) + Real.sqrt ((-1.75 - (-2)) ^ 2 + 4 * (1.75 : ℝ) ^ 2)) / 2;
     let r₂ := ((-1.75 + (-2)) - Real.sqrt ((-1.75 - (-2)) ^ 2 + 4 * (1.75 : ℝ) ^ 2)) / 2;
     Polynomial.aeval r₁ (controlledJacobian (-1.75) (-2) (eqPt3 1.75)).charpoly = 0 ∧
     Polynomial.aeval r₂ (controlledJacobian (-1.75) (-2) (eqPt3 1.75)).charpoly = 0 ∧
     -0.121 < r₁ ∧ r₁ < -0.120 ∧ -3.630 < r₂ ∧ r₂ < -3.629) := by
  have hchar :
      (controlledJacobian (-1.75) (-2) (eqPt3 1.75)).charpoly =
        (X - C (-2)) * (X ^ 2 - C (-1.75 + (-2)) * X + C ((-1.75) * (-2) - 1.75 ^ 2)) :=
    charpoly_controlledJacobian_eqPt3 (-1.75) (-2) 1.75
  refine ⟨?_, ?_, ?_⟩
  · rw [hchar]
    simp only [map_mul, map_sub, map_add, map_pow, aeval_X, aeval_C]
    norm_num
  · rw [hchar]
    simp only [map_mul, map_sub, map_add, map_pow, aeval_X, aeval_C]
    norm_num
  · dsimp only
    have hΔ : (-1.75 - (-2)) ^ 2 + 4 * (1.75 : ℝ) ^ 2 = 12.3125 := by norm_num
    have hsqrt_lo : (3.508 : ℝ) < Real.sqrt 12.3125 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3.508)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hsqrt_hi : Real.sqrt 12.3125 < (3.510 : ℝ) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3.510)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hr₁ :
        Polynomial.aeval
          (((-1.75 + (-2)) + Real.sqrt ((-1.75 - (-2)) ^ 2 + 4 * (1.75 : ℝ) ^ 2)) / 2)
          (controlledJacobian (-1.75) (-2) (eqPt3 1.75)).charpoly = 0 := by
      rw [hchar, quadratic_factor_eq]
      simp
    have hr₂ :
        Polynomial.aeval
          (((-1.75 + (-2)) - Real.sqrt ((-1.75 - (-2)) ^ 2 + 4 * (1.75 : ℝ) ^ 2)) / 2)
          (controlledJacobian (-1.75) (-2) (eqPt3 1.75)).charpoly = 0 := by
      rw [hchar, quadratic_factor_eq]
      simp
    rw [hΔ] at hr₁ hr₂ ⊢
    exact ⟨hr₁, hr₂, by linarith, by linarith, by linarith, by linarith⟩

end Papers.arxiv_2211_11459
