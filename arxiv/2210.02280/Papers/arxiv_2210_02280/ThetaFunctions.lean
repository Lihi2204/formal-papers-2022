module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minoru Wakimoto, "Mock theta functions and
   indefinite modular forms II", arXiv:2210.02280, https://arxiv.org/abs/2210.02280. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.NumberTheory.ModularForms.JacobiTheta.SimpleZero
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
public import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair

/-!
# Jacobi Theta Functions $\theta_{j,m}^{(\pm)}$ and $\vartheta_{11}$

This module defines Wakimoto's positive-definite Jacobi theta series $\theta_{j,m}$ and
$\theta_{j,m}^{(-)}$ (`thetaPlus`, `thetaMinus`) and the odd Jacobi theta function
$\vartheta_{11}$ (`vartheta11`) for Minoru Wakimoto, *Mock theta functions and indefinite modular
forms II* (`arXiv:2210.02280v1`).

By relating `thetaPlus` and `thetaMinus` to Mathlib's two-variable Jacobi theta function
`jacobiTheta₂`, we obtain absolute convergence, holomorphy in both $z$ and $\tau$, exact
periodicity and shift identities, and the exact lattice zero locus and $T$-transformation of
`vartheta11`. The shifted-theta identities of Notes 2.1--2.3 and Jacobi's derivative identity
$\partial_z \vartheta_{11}(\tau, 0) = -2\pi\eta(\tau)^3$ are proved in
`ThetaDerivative`.

## Main declarations

- `thetaPlus`, `thetaMinus`: Wakimoto's theta series $\theta_{j,m}(\tau, z)$ and
  $\theta_{j,m}^{(-)}(\tau, z)$.
- `thetaPlus_eq_mul_jacobiTheta₂`, `thetaMinus_eq_mul_jacobiTheta₂`: bridges to `jacobiTheta₂`.
- `summable_thetaPlus_term`, `summable_thetaMinus_term`: absolute convergence on $\mathbb{H}$.
- `thetaPlus_neg_index`, `thetaMinus_neg_index`, `thetaPlus_shift_index`,
  `thetaMinus_shift_index`, `thetaMinus_self_zero`: parity and index-shift identities.
- `vartheta11`, `vartheta11_eq_mul_jacobiTheta₂`, `vartheta11_eq_zero_iff`,
  `vartheta11_add_one_tau`: odd theta function, lattice zero locus, and $T$-transformation.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2210.02280v1`), Section 2.

## Formalization Notes

None.
-/

public section

open Complex Filter
open scoped Real UpperHalfPlane

namespace Papers.arxiv_2210_02280

/-! ### Core theta series and `jacobiTheta₂` bridges -/

/-- The `n`-th term of the positive-sign Jacobi theta series $\theta_{j,m}(\tau, z)$. -/
noncomputable def thetaPlusTerm (j m : ℝ) (τ z : ℂ) (n : ℤ) : ℂ :=
  cexp (2 * π * I * τ * m * (n + j / (2 * m)) ^ 2 + 2 * π * I * m * (n + j / (2 * m)) * z)

theorem thetaPlusTerm_def (j m : ℝ) (τ z : ℂ) (n : ℤ) :
    thetaPlusTerm j m τ z n =
      cexp (2 * π * I * τ * m * (n + j / (2 * m)) ^ 2 +
        2 * π * I * m * (n + j / (2 * m)) * z) := by rfl

/-- The `n`-th term of the alternating-sign Jacobi theta series $\theta_{j,m}^{(-)}(\tau, z)$. -/
noncomputable def thetaMinusTerm (j m : ℝ) (τ z : ℂ) (n : ℤ) : ℂ :=
  (-1 : ℂ) ^ n * thetaPlusTerm j m τ z n

theorem thetaMinusTerm_def (j m : ℝ) (τ z : ℂ) (n : ℤ) :
    thetaMinusTerm j m τ z n = (-1 : ℂ) ^ n * thetaPlusTerm j m τ z n := by rfl

/-- Wakimoto's Jacobi theta function $\theta_{j,m}(\tau, z) = \sum_{n \in \mathbb{Z}}
q^{m(n + j/(2m))^2} e^{2\pi i m (n + j/(2m)) z}$. -/
noncomputable def thetaPlus (j m : ℝ) (τ z : ℂ) : ℂ :=
  ∑' n : ℤ, thetaPlusTerm j m τ z n

theorem thetaPlus_def (j m : ℝ) (τ z : ℂ) :
    thetaPlus j m τ z = ∑' n : ℤ, thetaPlusTerm j m τ z n := by rfl

/-- Wakimoto's alternating Jacobi theta function $\theta_{j,m}^{(-)}(\tau, z) =
\sum_{n \in \mathbb{Z}} (-1)^n q^{m(n + j/(2m))^2} e^{2\pi i m (n + j/(2m)) z}$. -/
noncomputable def thetaMinus (j m : ℝ) (τ z : ℂ) : ℂ :=
  ∑' n : ℤ, thetaMinusTerm j m τ z n

theorem thetaMinus_def (j m : ℝ) (τ z : ℂ) :
    thetaMinus j m τ z = ∑' n : ℤ, thetaMinusTerm j m τ z n := by rfl

private lemma exp_pi_I_mul_int (n : ℤ) : cexp (2 * π * I * n * (1 / 2 : ℂ)) = (-1 : ℂ) ^ n := by
  rw [show (2 : ℂ) * π * I * n * (1 / 2 : ℂ) = n * (π * I) by ring, Complex.exp_int_mul,
    Complex.exp_pi_mul_I]

private lemma cexp_eq_cexp_of_add_int {a b : ℂ} (k : ℤ) (h : a = b + (k : ℂ) * (2 * π * I)) :
    cexp a = cexp b := by
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma thetaPlusTerm_eq_mul_jacobiTheta₂_term (j : ℝ) {m : ℝ} (hm : m ≠ 0)
    (τ z : ℂ) (n : ℤ) :
    thetaPlusTerm j m τ z n =
      cexp (π * I * j ^ 2 / (2 * m) * τ + π * I * j * z) *
        jacobiTheta₂_term n (m * z + j * τ) (2 * m * τ) := by
  have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
  rw [thetaPlusTerm_def, jacobiTheta₂_term, ← Complex.exp_add]
  congr 1
  field_simp [hmC]
  ring

private lemma thetaMinusTerm_eq_mul_jacobiTheta₂_term (j : ℝ) {m : ℝ} (hm : m ≠ 0)
    (τ z : ℂ) (n : ℤ) :
    thetaMinusTerm j m τ z n =
      cexp (π * I * j ^ 2 / (2 * m) * τ + π * I * j * z) *
        jacobiTheta₂_term n (m * z + j * τ + 1 / 2) (2 * m * τ) := by
  have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
  rw [thetaMinusTerm_def, thetaPlusTerm_def, jacobiTheta₂_term, ← exp_pi_I_mul_int n,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  field_simp [hmC]
  ring

/-- Bridge from `thetaPlus` to Mathlib's `jacobiTheta₂` for $m \neq 0$. -/
theorem thetaPlus_eq_mul_jacobiTheta₂ (j : ℝ) {m : ℝ} (hm : m ≠ 0) (τ z : ℂ) :
    thetaPlus j m τ z =
      cexp (π * I * j ^ 2 / (2 * m) * τ + π * I * j * z) *
        jacobiTheta₂ (m * z + j * τ) (2 * m * τ) := by
  rw [thetaPlus_def, jacobiTheta₂, ← tsum_mul_left]
  exact tsum_congr (thetaPlusTerm_eq_mul_jacobiTheta₂_term j hm τ z)

/-- Bridge from `thetaMinus` to Mathlib's `jacobiTheta₂` for $m \neq 0$. -/
theorem thetaMinus_eq_mul_jacobiTheta₂ (j : ℝ) {m : ℝ} (hm : m ≠ 0) (τ z : ℂ) :
    thetaMinus j m τ z =
      cexp (π * I * j ^ 2 / (2 * m) * τ + π * I * j * z) *
        jacobiTheta₂ (m * z + j * τ + 1 / 2) (2 * m * τ) := by
  rw [thetaMinus_def, jacobiTheta₂, ← tsum_mul_left]
  exact tsum_congr (thetaMinusTerm_eq_mul_jacobiTheta₂_term j hm τ z)

/-- Absolute summability of `thetaPlusTerm` for $m > 0$ and $\mathrm{Im}\,\tau > 0$. -/
theorem summable_thetaPlus_term (j : ℝ) {m : ℝ} (hm : 0 < m) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    Summable fun n : ℤ ↦ thetaPlusTerm j m τ z n := by
  have h2mτ : 0 < (2 * (m : ℂ) * τ).im := by
    rw [show (2 : ℂ) * m * τ = ((2 * m : ℝ) : ℂ) * τ by push_cast; ring, Complex.im_ofReal_mul]
    positivity
  have hs := ((summable_jacobiTheta₂_term_iff (m * z + j * τ) (2 * m * τ)).mpr h2mτ).mul_left
    (cexp (π * I * j ^ 2 / (2 * m) * τ + π * I * j * z))
  exact hs.congr fun n ↦ (thetaPlusTerm_eq_mul_jacobiTheta₂_term j hm.ne' τ z n).symm

/-- Absolute summability of `thetaMinusTerm` for $m > 0$ and $\mathrm{Im}\,\tau > 0$. -/
theorem summable_thetaMinus_term (j : ℝ) {m : ℝ} (hm : 0 < m) {τ : ℂ} (hτ : 0 < τ.im)
    (z : ℂ) : Summable fun n : ℤ ↦ thetaMinusTerm j m τ z n := by
  have h2mτ : 0 < (2 * (m : ℂ) * τ).im := by
    rw [show (2 : ℂ) * m * τ = ((2 * m : ℝ) : ℂ) * τ by push_cast; ring, Complex.im_ofReal_mul]
    positivity
  have hs :=
    ((summable_jacobiTheta₂_term_iff (m * z + j * τ + 1 / 2) (2 * m * τ)).mpr h2mτ).mul_left
      (cexp (π * I * j ^ 2 / (2 * m) * τ + π * I * j * z))
  exact hs.congr fun n ↦ (thetaMinusTerm_eq_mul_jacobiTheta₂_term j hm.ne' τ z n).symm

/-- Norm of `thetaPlusTerm`: $\|q^{m(n + j/(2m))^2} e^{2\pi i m (n + j/(2m)) z}\|$. -/
theorem norm_thetaPlusTerm (j m : ℝ) (τ z : ℂ) (n : ℤ) :
    ‖thetaPlusTerm j m τ z n‖ =
      Real.exp (-2 * π * τ.im * m * ((n : ℝ) + j / (2 * m)) ^ 2 -
        2 * π * m * ((n : ℝ) + j / (2 * m)) * z.im) := by
  rw [thetaPlusTerm_def, Complex.norm_exp]
  congr 1
  have h1 : (2 * π * I * τ * m * ((n : ℂ) + j / (2 * m)) ^ 2 +
      2 * π * I * m * ((n : ℂ) + j / (2 * m)) * z) =
      I * (2 * π * m * ((n : ℂ) + j / (2 * m)) ^ 2 * τ +
        2 * π * m * ((n : ℂ) + j / (2 * m)) * z) := by ring
  rw [h1, Complex.I_mul_re, Complex.add_im]
  have hre₁ : (((2 * π * m * ((n : ℝ) + j / (2 * m)) ^ 2 : ℝ) : ℂ) * τ).im =
      (2 * π * m * ((n : ℝ) + j / (2 * m)) ^ 2) * τ.im := Complex.im_ofReal_mul _ τ
  have hre₂ : (((2 * π * m * ((n : ℝ) + j / (2 * m)) : ℝ) : ℂ) * z).im =
      (2 * π * m * ((n : ℝ) + j / (2 * m))) * z.im := Complex.im_ofReal_mul _ z
  push_cast at hre₁ hre₂
  rw [hre₁, hre₂]
  ring

/-- Norm of `thetaMinusTerm` equals `norm_thetaPlusTerm`. -/
theorem norm_thetaMinusTerm (j m : ℝ) (τ z : ℂ) (n : ℤ) :
    ‖thetaMinusTerm j m τ z n‖ = ‖thetaPlusTerm j m τ z n‖ := by
  rw [thetaMinusTerm_def, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]

/-- Absolute summability of `‖thetaPlusTerm‖`. -/
theorem summable_norm_thetaPlusTerm (j : ℝ) {m : ℝ} (hm : 0 < m) {τ : ℂ} (hτ : 0 < τ.im)
    (z : ℂ) : Summable fun n : ℤ ↦ ‖thetaPlusTerm j m τ z n‖ := by
  have h2mτ : 0 < (2 * (m : ℂ) * τ).im := by
    rw [show (2 : ℂ) * m * τ = ((2 * m : ℝ) : ℂ) * τ by push_cast; ring, Complex.im_ofReal_mul]
    positivity
  have hs := (((summable_jacobiTheta₂_term_iff (m * z + j * τ) (2 * m * τ)).mpr h2mτ).mul_left
    (cexp (π * I * j ^ 2 / (2 * m) * τ + π * I * j * z))).norm
  exact hs.congr fun n ↦ by rw [← thetaPlusTerm_eq_mul_jacobiTheta₂_term j hm.ne' τ z n]

/-- Absolute summability of `‖thetaMinusTerm‖`. -/
theorem summable_norm_thetaMinusTerm (j : ℝ) {m : ℝ} (hm : 0 < m) {τ : ℂ} (hτ : 0 < τ.im)
    (z : ℂ) : Summable fun n : ℤ ↦ ‖thetaMinusTerm j m τ z n‖ := by
  simpa only [norm_thetaMinusTerm] using summable_norm_thetaPlusTerm j hm hτ z

/-! ### Holomorphy, parity, index shifts, and $z$-shifts -/

/-- For $m \neq 0$ and $\mathrm{Im}\,\tau > 0$, `z ↦ thetaPlus j m τ z` is entire. -/
theorem differentiable_thetaPlus_z (j : ℝ) {m : ℝ} (hm : m ≠ 0) {τ : ℂ} (hτ : 0 < τ.im) :
    Differentiable ℂ (thetaPlus j m τ) := by
  by_cases hmpos : 0 < m
  · have h2mτ : 0 < (2 * (m : ℂ) * τ).im := by
      rw [show (2 : ℂ) * m * τ = ((2 * m : ℝ) : ℂ) * τ by push_cast; ring, Complex.im_ofReal_mul]
      positivity
    intro z
    rw [show thetaPlus j m τ = fun w ↦
        cexp (π * I * j ^ 2 / (2 * m) * τ + π * I * j * w) *
          jacobiTheta₂ (m * w + j * τ) (2 * m * τ) by
        ext w; exact thetaPlus_eq_mul_jacobiTheta₂ j hm τ w]
    exact ((DifferentiableAt.cexp (by fun_prop)).mul
      ((differentiableAt_jacobiTheta₂_fst _ h2mτ).comp z
        ((differentiableAt_id.const_mul (m : ℂ)).add_const _)))
  · have hundef : (2 * (m : ℂ) * τ).im ≤ 0 := by
      have hle : m ≤ 0 := not_lt.mp hmpos
      rw [show (2 : ℂ) * m * τ = ((2 * m : ℝ) : ℂ) * τ by push_cast; ring, Complex.im_ofReal_mul]
      nlinarith
    intro z
    have hzero : thetaPlus j m τ = fun _ ↦ 0 := by
      ext w; rw [thetaPlus_eq_mul_jacobiTheta₂ j hm, jacobiTheta₂_undef _ hundef, mul_zero]
    rw [hzero]
    exact differentiableAt_const 0

/-- For $m \neq 0$ and $\mathrm{Im}\,\tau > 0$, `z ↦ thetaMinus j m τ z` is entire. -/
theorem differentiable_thetaMinus_z (j : ℝ) {m : ℝ} (hm : m ≠ 0) {τ : ℂ} (hτ : 0 < τ.im) :
    Differentiable ℂ (thetaMinus j m τ) := by
  by_cases hmpos : 0 < m
  · have h2mτ : 0 < (2 * (m : ℂ) * τ).im := by
      rw [show (2 : ℂ) * m * τ = ((2 * m : ℝ) : ℂ) * τ by push_cast; ring, Complex.im_ofReal_mul]
      positivity
    intro z
    rw [show thetaMinus j m τ = fun w ↦
        cexp (π * I * j ^ 2 / (2 * m) * τ + π * I * j * w) *
          jacobiTheta₂ (m * w + j * τ + 1 / 2) (2 * m * τ) by
        ext w; exact thetaMinus_eq_mul_jacobiTheta₂ j hm τ w]
    exact ((DifferentiableAt.cexp (by fun_prop)).mul
      ((differentiableAt_jacobiTheta₂_fst _ h2mτ).comp z
        (((differentiableAt_id.const_mul (m : ℂ)).add_const _).add_const _)))
  · have hundef : (2 * (m : ℂ) * τ).im ≤ 0 := by
      have hle : m ≤ 0 := not_lt.mp hmpos
      rw [show (2 : ℂ) * m * τ = ((2 * m : ℝ) : ℂ) * τ by push_cast; ring, Complex.im_ofReal_mul]
      nlinarith
    intro z
    have hzero : thetaMinus j m τ = fun _ ↦ 0 := by
      ext w; rw [thetaMinus_eq_mul_jacobiTheta₂ j hm, jacobiTheta₂_undef _ hundef, mul_zero]
    rw [hzero]
    exact differentiableAt_const 0

/-- For $m > 0$ and fixed $z$, `τ ↦ thetaPlus j m τ z` is holomorphic on $\mathbb{H}$. -/
theorem differentiableOn_thetaPlus_tau (j : ℝ) {m : ℝ} (hm : 0 < m) (z : ℂ) :
    DifferentiableOn ℂ (fun τ ↦ thetaPlus j m τ z) UpperHalfPlane.upperHalfPlaneSet := by
  intro τ hτ
  have h2mτ : 0 < (2 * (m : ℂ) * τ).im := by
    rw [show (2 : ℂ) * m * τ = ((2 * m : ℝ) : ℂ) * τ by push_cast; ring, Complex.im_ofReal_mul]
    exact mul_pos (by positivity) hτ
  have h1 : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ jacobiTheta₂ p.1 p.2)
      (m * z + j * τ, 2 * m * τ) :=
    (hasFDerivAt_jacobiTheta₂ (m * z + j * τ) h2mτ).differentiableAt
  have h2 : DifferentiableAt ℂ (fun w : ℂ ↦ (m * z + j * w, 2 * m * w)) τ := by fun_prop
  have hjac : DifferentiableAt ℂ (fun w ↦ jacobiTheta₂ (m * z + j * w) (2 * m * w)) τ := by
    simpa only [Function.comp_def] using h1.comp τ h2
  have heq : (fun w ↦ thetaPlus j m w z) = fun w ↦
      cexp (π * I * j ^ 2 / (2 * m) * w + π * I * j * z) *
        jacobiTheta₂ (m * z + j * w) (2 * m * w) := by
    ext w; exact thetaPlus_eq_mul_jacobiTheta₂ j hm.ne' w z
  rw [heq]
  exact ((DifferentiableAt.cexp (by fun_prop)).mul hjac).differentiableWithinAt

/-- For $m > 0$ and fixed $z$, `τ ↦ thetaMinus j m τ z` is holomorphic on $\mathbb{H}$. -/
theorem differentiableOn_thetaMinus_tau (j : ℝ) {m : ℝ} (hm : 0 < m) (z : ℂ) :
    DifferentiableOn ℂ (fun τ ↦ thetaMinus j m τ z) UpperHalfPlane.upperHalfPlaneSet := by
  intro τ hτ
  have h2mτ : 0 < (2 * (m : ℂ) * τ).im := by
    rw [show (2 : ℂ) * m * τ = ((2 * m : ℝ) : ℂ) * τ by push_cast; ring, Complex.im_ofReal_mul]
    exact mul_pos (by positivity) hτ
  have h1 : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ jacobiTheta₂ p.1 p.2)
      (m * z + j * τ + 1 / 2, 2 * m * τ) :=
    (hasFDerivAt_jacobiTheta₂ (m * z + j * τ + 1 / 2) h2mτ).differentiableAt
  have h2 : DifferentiableAt ℂ (fun w : ℂ ↦ (m * z + j * w + 1 / 2, 2 * m * w)) τ := by fun_prop
  have hjac :
      DifferentiableAt ℂ (fun w ↦ jacobiTheta₂ (m * z + j * w + 1 / 2) (2 * m * w)) τ := by
    simpa only [Function.comp_def] using h1.comp τ h2
  have heq : (fun w ↦ thetaMinus j m w z) = fun w ↦
      cexp (π * I * j ^ 2 / (2 * m) * w + π * I * j * z) *
        jacobiTheta₂ (m * z + j * w + 1 / 2) (2 * m * w) := by
    ext w; exact thetaMinus_eq_mul_jacobiTheta₂ j hm.ne' w z
  rw [heq]
  exact ((DifferentiableAt.cexp (by fun_prop)).mul hjac).differentiableWithinAt

/-- Parity in the index $j$ and argument $z$: $\theta_{-j,m}(\tau, z) = \theta_{j,m}(\tau, -z)$. -/
theorem thetaPlus_neg_index (j m : ℝ) (τ z : ℂ) :
    thetaPlus (-j) m τ z = thetaPlus j m τ (-z) := by
  rw [thetaPlus_def, thetaPlus_def, ← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  simp only [Equiv.neg_apply, Int.cast_neg, thetaPlusTerm_def, Complex.ofReal_neg]
  congr 1
  ring

/-- Parity in the index $j$ and argument $z$:
$\theta_{-j,m}^{(-)}(\tau, z) = \theta_{j,m}^{(-)}(\tau, -z)$. -/
theorem thetaMinus_neg_index (j m : ℝ) (τ z : ℂ) :
    thetaMinus (-j) m τ z = thetaMinus j m τ (-z) := by
  rw [thetaMinus_def, thetaMinus_def, ← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  simp only [Equiv.neg_apply, thetaMinusTerm_def, Int.cast_neg, thetaPlusTerm_def,
    Complex.ofReal_neg, zpow_neg, ← inv_zpow, inv_neg, inv_one]
  congr 2
  ring

/-- Index periodicity of `thetaPlus`: $\theta_{j + 2 k m, m}(\tau, z) = \theta_{j,m}(\tau, z)$
for $m \neq 0$ and $k \in \mathbb{Z}$. -/
theorem thetaPlus_shift_index (j : ℝ) {m : ℝ} (hm : m ≠ 0) (k : ℤ) (τ z : ℂ) :
    thetaPlus (j + 2 * k * m) m τ z = thetaPlus j m τ z := by
  rw [thetaPlus_def, thetaPlus_def, ← (Equiv.subRight k).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  simp only [Equiv.subRight_apply, thetaPlusTerm_def, Int.cast_sub, Complex.ofReal_add,
    Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_intCast]
  have h : ((n : ℂ) - k) + (j + 2 * k * m) / (2 * m) = (n : ℂ) + j / (2 * m) := by
    have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
    field_simp [hmC]
    ring
  rw [h]

/-- Index quasi-periodicity of `thetaMinus`:
$\theta_{j + 2 k m, m}^{(-)}(\tau, z) = (-1)^k \theta_{j,m}^{(-)}(\tau, z)$
for $m \neq 0$ and $k \in \mathbb{Z}$. -/
theorem thetaMinus_shift_index (j : ℝ) {m : ℝ} (hm : m ≠ 0) (k : ℤ) (τ z : ℂ) :
    thetaMinus (j + 2 * k * m) m τ z = (-1 : ℂ) ^ k * thetaMinus j m τ z := by
  rw [thetaMinus_def, thetaMinus_def, ← tsum_mul_left, ← (Equiv.subRight k).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  simp only [Equiv.subRight_apply, thetaMinusTerm_def, thetaPlusTerm_def, Int.cast_sub,
    Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_intCast]
  have h : ((n : ℂ) - k) + (j + 2 * k * m) / (2 * m) = (n : ℂ) + j / (2 * m) := by
    have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
    field_simp [hmC]
    ring
  rw [h, zpow_sub₀ (by norm_num : (-1 : ℂ) ≠ 0), div_eq_mul_inv, ← inv_zpow, inv_neg, inv_one]
  ring

/-- Vanishing at $j = m, z = 0$ for the alternating theta function:
$\theta_{m,m}^{(-)}(\tau, 0) = 0$ when $m \neq 0$. -/
theorem thetaMinus_self_zero {m : ℝ} (hm : m ≠ 0) (τ : ℂ) : thetaMinus m m τ 0 = 0 := by
  have h1 := thetaMinus_shift_index (-m) hm 1 τ 0
  rw [show (-m : ℝ) + 2 * ((1 : ℤ) : ℝ) * m = m by push_cast; ring, zpow_one] at h1
  have h2 := thetaMinus_neg_index m m τ 0
  rw [neg_zero] at h2
  rw [h2] at h1
  have hsum : (2 : ℂ) * thetaMinus m m τ 0 = 0 := by linear_combination h1
  exact (mul_eq_zero.mp hsum).resolve_left two_ne_zero

/-- Vanishing at $j = -m, z = 0$: $\theta_{-m,m}^{(-)}(\tau, 0) = 0$ when $m \neq 0$. -/
theorem thetaMinus_neg_self_zero {m : ℝ} (hm : m ≠ 0) (τ : ℂ) : thetaMinus (-m) m τ 0 = 0 := by
  rw [thetaMinus_neg_index, neg_zero, thetaMinus_self_zero hm]

/-- Shifting $z \mapsto z + x \tau$ with real $x$ shifts the index $j$ by $m x$ in `thetaPlus`. -/
theorem thetaPlus_add_real_mul_tau (j : ℝ) {m : ℝ} (hm : m ≠ 0) (x : ℝ) (τ z : ℂ) :
    thetaPlus j m τ (z + x * τ) =
      cexp (-π * I * m * x ^ 2 * τ / 2 - π * I * m * x * z) *
        thetaPlus (j + m * x) m τ z := by
  have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
  rw [thetaPlus_def, thetaPlus_def, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [thetaPlusTerm_def, thetaPlusTerm_def, ← Complex.exp_add]
  refine congrArg cexp ?_
  push_cast
  field_simp [hmC]
  ring

/-- Shifting $z \mapsto z + x \tau$ with real $x$ shifts the index $j$ by $m x$ in `thetaMinus`. -/
theorem thetaMinus_add_real_mul_tau (j : ℝ) {m : ℝ} (hm : m ≠ 0) (x : ℝ) (τ z : ℂ) :
    thetaMinus j m τ (z + x * τ) =
      cexp (-π * I * m * x ^ 2 * τ / 2 - π * I * m * x * z) *
        thetaMinus (j + m * x) m τ z := by
  have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
  rw [thetaMinus_def, thetaMinus_def, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [thetaMinusTerm_def, thetaMinusTerm_def, mul_left_comm, thetaPlusTerm_def, thetaPlusTerm_def,
    ← Complex.exp_add]
  refine congrArg (fun u ↦ (-1 : ℂ) ^ n * cexp u) ?_
  push_cast
  field_simp [hmC]
  ring

/-- Shifting $z \mapsto z + r / m$ with $r \in \mathbb{Z}$ preserves `thetaPlus`. -/
theorem thetaPlus_add_even_div (j : ℝ) {m : ℝ} (hm : m ≠ 0) (r : ℤ) (τ z : ℂ) :
    thetaPlus j m τ (z + (r : ℂ) / m) = cexp (π * I * j * r / m) * thetaPlus j m τ z := by
  have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
  rw [thetaPlus_def, thetaPlus_def, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [thetaPlusTerm_def, thetaPlusTerm_def, ← Complex.exp_add]
  exact cexp_eq_cexp_of_add_int (n * r) (by push_cast; field_simp [hmC]; ring)

/-- Shifting $z \mapsto z + (2r + 1) / (2m)$ in `thetaPlus` converts it to `thetaMinus`. -/
theorem thetaPlus_add_odd_div (j : ℝ) {m : ℝ} (hm : m ≠ 0) (r : ℤ) (τ z : ℂ) :
    thetaPlus j m τ (z + (2 * r + 1 : ℂ) / (2 * m)) =
      cexp (π * I * j * (2 * r + 1) / (2 * m)) * thetaMinus j m τ z := by
  have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
  rw [thetaPlus_def, thetaMinus_def, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [thetaPlusTerm_def, thetaMinusTerm_def, thetaPlusTerm_def, mul_left_comm, ← Complex.exp_add,
    ← exp_pi_I_mul_int n, ← Complex.exp_add]
  exact cexp_eq_cexp_of_add_int (n * r) (by push_cast; field_simp [hmC]; ring)

/-- Shifting $z \mapsto z + r / m$ with $r \in \mathbb{Z}$ preserves `thetaMinus`. -/
theorem thetaMinus_add_even_div (j : ℝ) {m : ℝ} (hm : m ≠ 0) (r : ℤ) (τ z : ℂ) :
    thetaMinus j m τ (z + (r : ℂ) / m) = cexp (π * I * j * r / m) * thetaMinus j m τ z := by
  have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
  rw [thetaMinus_def, thetaMinus_def, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [thetaMinusTerm_def, thetaMinusTerm_def, mul_left_comm, thetaPlusTerm_def, thetaPlusTerm_def,
    ← Complex.exp_add]
  congr 1
  exact cexp_eq_cexp_of_add_int (n * r) (by push_cast; field_simp [hmC]; ring)

/-- Shifting $z \mapsto z + (2r + 1) / (2m)$ in `thetaMinus` converts it to `thetaPlus`. -/
theorem thetaMinus_add_odd_div (j : ℝ) {m : ℝ} (hm : m ≠ 0) (r : ℤ) (τ z : ℂ) :
    thetaMinus j m τ (z + (2 * r + 1 : ℂ) / (2 * m)) =
      cexp (π * I * j * (2 * r + 1) / (2 * m)) * thetaPlus j m τ z := by
  have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
  rw [thetaMinus_def, thetaPlus_def, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [thetaMinusTerm_def, thetaPlusTerm_def, thetaPlusTerm_def, ← exp_pi_I_mul_int n,
    ← Complex.exp_add, ← Complex.exp_add]
  exact cexp_eq_cexp_of_add_int (n * r + n) (by push_cast; field_simp [hmC]; ring)

/-! ### The odd Jacobi theta function $\vartheta_{11}$ -/

/-- The odd Jacobi theta function $\vartheta_{11}(\tau, z) = i \, \theta_{1/2, 1/2}^{(-)}(\tau, 2z)
= \sum_{n \in \mathbb{Z}} e^{\pi i (n + 1/2)^2 \tau + 2\pi i (n + 1/2)(z + 1/2)}$. -/
noncomputable def vartheta11 (τ z : ℂ) : ℂ :=
  I * thetaMinus (1 / 2) (1 / 2) τ (2 * z)

theorem vartheta11_def (τ z : ℂ) :
    vartheta11 τ z = I * thetaMinus (1 / 2) (1 / 2) τ (2 * z) := by rfl

/-- Bridge from `vartheta11` to Mathlib's `jacobiTheta₂`. -/
theorem vartheta11_eq_mul_jacobiTheta₂ (τ z : ℂ) :
    vartheta11 τ z = I * cexp (π * I * τ / 4 + π * I * z) * jacobiTheta₂ (z + (1 + τ) / 2) τ := by
  rw [vartheta11_def, thetaMinus_eq_mul_jacobiTheta₂ (1 / 2) (by norm_num)]
  push_cast
  have h1 : (1 / 2 : ℂ) * (2 * z) + (1 / 2 : ℂ) * τ + 1 / 2 = z + (1 + τ) / 2 := by ring
  have h2 : π * I * (1 / 2 : ℂ) ^ 2 / (2 * (1 / 2)) * τ + π * I * (1 / 2) * (2 * z) =
      π * I * τ / 4 + π * I * z := by ring
  have h3 : (2 : ℂ) * (1 / 2 : ℂ) * τ = τ := by ring
  rw [h1, h2, h3]
  ring

/-- `vartheta11 τ` is entire for $\mathrm{Im}\,\tau > 0$. -/
theorem differentiable_vartheta11_snd {τ : ℂ} (hτ : 0 < τ.im) :
    Differentiable ℂ (vartheta11 τ) :=
  ((differentiable_thetaMinus_z (1 / 2) (by norm_num) hτ).comp
    (differentiable_id.const_mul 2)).const_mul I

/-- `vartheta11 τ` is odd in $z$: $\vartheta_{11}(\tau, -z) = -\vartheta_{11}(\tau, z)$. -/
theorem vartheta11_neg (τ z : ℂ) : vartheta11 τ (-z) = -vartheta11 τ z := by
  rw [vartheta11_def, vartheta11_def, mul_neg, ← thetaMinus_neg_index,
    show (-(1 / 2 : ℝ) : ℝ) = (1 / 2 : ℝ) + 2 * ((-1 : ℤ) : ℝ) * (1 / 2 : ℝ) by norm_num,
    thetaMinus_shift_index _ (by norm_num)]
  norm_num

/-- At $z = 0$, $\vartheta_{11}(\tau, 0) = 0$. -/
@[simp]
theorem vartheta11_zero (τ : ℂ) : vartheta11 τ 0 = 0 := by
  rw [vartheta11_def, mul_zero, thetaMinus_self_zero (by norm_num)]
  ring

/-- Translation $z \mapsto z + 1$ negates `vartheta11`:
$\vartheta_{11}(\tau, z + 1) = -\vartheta_{11}(\tau, z)$. -/
theorem vartheta11_add_one (τ z : ℂ) : vartheta11 τ (z + 1) = -vartheta11 τ z := by
  rw [vartheta11_def, vartheta11_def, mul_add, mul_one,
    show (2 : ℂ) = (((1 : ℤ) : ℂ)) / (1 / 2 : ℝ) by norm_num,
    thetaMinus_add_even_div (1 / 2) (by norm_num) 1]
  have hphase : cexp (π * I * ((1 / 2 : ℝ) : ℂ) * ((1 : ℤ) : ℂ) / ((1 / 2 : ℝ) : ℂ)) = -1 := by
    push_cast
    rw [show π * I * (1 / 2 : ℂ) * 1 / (1 / 2 : ℂ) = π * I by ring, Complex.exp_pi_mul_I]
  rw [hphase]
  ring

/-- Quasi-periodicity under $z \mapsto z + \tau$:
$\vartheta_{11}(\tau, z + \tau) = -e^{-\pi i (\tau + 2z)} \vartheta_{11}(\tau, z)$. -/
theorem vartheta11_add_tau (τ z : ℂ) :
    vartheta11 τ (z + τ) = -cexp (-π * I * (τ + 2 * z)) * vartheta11 τ z := by
  rw [vartheta11_def, vartheta11_def, mul_add,
    show (2 : ℂ) * τ = ((2 : ℝ) : ℂ) * τ by norm_cast,
    thetaMinus_add_real_mul_tau (1 / 2) (by norm_num) 2 τ (2 * z),
    show (1 / 2 : ℝ) + (1 / 2 : ℝ) * 2 = (1 / 2 : ℝ) + 2 * ((1 : ℤ) : ℝ) * (1 / 2 : ℝ) by
      norm_num,
    thetaMinus_shift_index (1 / 2) (by norm_num) 1, zpow_one]
  push_cast
  have h1 : cexp (-π * I * (1 / 2 : ℂ) * 2 ^ 2 * τ / 2 - π * I * (1 / 2) * 2 * (2 * z)) =
      cexp (-π * I * (τ + 2 * z)) := by
    congr 1; ring
  rw [h1]
  ring

/-- Exact zero locus of `vartheta11` on $\mathbb{H} \times \mathbb{C}$:
$\vartheta_{11}(\tau, z) = 0 \iff z \in \mathbb{Z}\tau + \mathbb{Z}$. -/
theorem vartheta11_eq_zero_iff {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    vartheta11 τ z = 0 ↔ z ∈ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice := by
  rw [vartheta11_eq_mul_jacobiTheta₂, mul_eq_zero, mul_eq_zero, or_iff_right I_ne_zero,
    or_iff_right (Complex.exp_ne_zero _), jacobiTheta₂_eq_zero_iff hτ]
  have h1τ : (1 + τ : ℂ) ∈ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice := by
    simpa [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂] using
      add_mem (UpperHalfPlane.periodPair ⟨τ, hτ⟩).ω₂_mem_lattice
        (UpperHalfPlane.periodPair ⟨τ, hτ⟩).ω₁_mem_lattice
  rw [show z + (1 + τ) / 2 + (1 + τ) / 2 = z + (1 + τ) by ring]
  exact (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice.add_mem_iff_left h1τ

/-- `T`-transformation of `vartheta11`: $\vartheta_{11}(\tau + 1, z) = e^{\pi i / 4}
\vartheta_{11}(\tau, z)$. -/
theorem vartheta11_add_one_tau (τ z : ℂ) :
    vartheta11 (τ + 1) z = cexp (π * I / 4) * vartheta11 τ z := by
  rw [vartheta11_def, vartheta11_def, thetaMinus_def, thetaMinus_def, ← tsum_mul_left,
    ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [thetaMinusTerm_def, thetaMinusTerm_def, thetaPlusTerm_def, thetaPlusTerm_def]
  have hper : cexp (2 * π * I * (1 / 2 : ℂ) * ((n : ℂ) + (1 / 2 : ℝ) / (2 * (1 / 2 : ℝ))) ^ 2) =
      cexp (π * I / 4) := by
    refine cexp_eq_cexp_of_add_int (n * (n + 1) / 2) ?_
    have hm : (n * (n + 1) : ℤ) = 2 * (n * (n + 1) / 2) := by
      obtain ⟨k, hk⟩ := Int.even_mul_succ_self n
      have h : n * (n + 1) = 2 * k := by linarith
      omega
    have hmC : ((n : ℂ) * ((n : ℂ) + 1)) = 2 * (((n * (n + 1) / 2 : ℤ) : ℂ)) := by
      exact_mod_cast hm
    push_cast
    linear_combination π * I * hmC
  calc
    I * ((-1 : ℂ) ^ n * cexp (2 * π * I * (τ + 1) * (1 / 2 : ℝ) *
        ((n : ℂ) + (1 / 2 : ℝ) / (2 * (1 / 2 : ℝ))) ^ 2 +
        2 * π * I * (1 / 2 : ℝ) * ((n : ℂ) + (1 / 2 : ℝ) / (2 * (1 / 2 : ℝ))) * (2 * z)))
      = I * ((-1 : ℂ) ^ n * (cexp (2 * π * I * (1 / 2 : ℂ) *
          ((n : ℂ) + (1 / 2 : ℝ) / (2 * (1 / 2 : ℝ))) ^ 2) *
          cexp (2 * π * I * τ * (1 / 2 : ℝ) *
            ((n : ℂ) + (1 / 2 : ℝ) / (2 * (1 / 2 : ℝ))) ^ 2 +
            2 * π * I * (1 / 2 : ℝ) *
              ((n : ℂ) + (1 / 2 : ℝ) / (2 * (1 / 2 : ℝ))) * (2 * z)))) := by
        congr 2; rw [← Complex.exp_add]; congr 1; push_cast; ring
    _ = cexp (π * I / 4) * (I * ((-1 : ℂ) ^ n * cexp (2 * π * I * τ * (1 / 2 : ℝ) *
        ((n : ℂ) + (1 / 2 : ℝ) / (2 * (1 / 2 : ℝ))) ^ 2 +
        2 * π * I * (1 / 2 : ℝ) * ((n : ℂ) + (1 / 2 : ℝ) / (2 * (1 / 2 : ℝ))) * (2 * z)))) := by
        rw [hper]; ring

end Papers.arxiv_2210_02280
