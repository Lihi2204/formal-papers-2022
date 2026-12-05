module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruihua Fan, Pengfei Zhang, Yingfei Gu,
   "Generalized Real-space Chern Number Formula and Entanglement Hamiltonian", arXiv:2211.04510
   (v1), https://arxiv.org/abs/2211.04510, DOI: https://doi.org/10.21468/SciPostPhys.15.6.249.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_04510.TknnFormula
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Qi-Wu-Zhang Chern Insulator Bloch Projector and Exponential Decay

Constructs the two-band Qi-Wu-Zhang (QWZ) Chern insulator Bloch vector
$d(q) = (\sin q_x, \sin q_y, 1 - \cos q_x - \cos q_y)$ and normalized spectral projector
$\tilde{P}(q) = \frac{1}{2}(I - \hat{d}(q) \cdot \sigma)$ over the two-torus $\mathbb{T}^2$.
Proves $2\pi$-periodicity, $C^2$ smoothness, pointwise idempotence and Hermiticity, and
exponential decay of the real-space inverse Fourier kernel $\hat{P}(u)$ by analytic continuation
to the complex strip $|\mathrm{Im}(z_x)|, |\mathrm{Im}(z_y)| \le \frac{1}{8}$ and contour
shifting via Cauchy's theorem.

## Main declarations

- `qwzD₁`, `qwzD₁_def`, `qwzD₂`, `qwzD₂_def`, `qwzD₃`, `qwzD₃_def`, `qwzNormSq`, `qwzNorm`:
  QWZ Bloch vector components, defining identities, and Euclidean norm.
- `qwzTildeP`, `qwzTildeP_def`: two-band QWZ momentum-space spectral projector.
- `qwz_fourierKernel_decay`: exponential decay $\|\hat{P}(u)_{ab}\| \le 6 e^{-\|u\|_1 / 8}$.
- `qwzBlochProjector`, `qwzProjector`: `BlochProjector (Fin 2)` and `GappedProjector (Fin 2)`
  instances for the QWZ Chern insulator.
-/

public section

noncomputable section

open Complex Filter Topology InnerProductSpace MeasureTheory
open scoped BigOperators Matrix ENNReal NNReal Interval

namespace Papers.arxiv_2211_04510

/-! ### Qi-Wu-Zhang Bloch vector and spectral projector -/

/-- First component $d_1(q) = \sin q_x$ of the QWZ Bloch vector. -/
def qwzD₁ (q : ℝ × ℝ) : ℝ := Real.sin q.1

theorem qwzD₁_def (q : ℝ × ℝ) : qwzD₁ q = Real.sin q.1 := by rw [qwzD₁]

/-- Second component $d_2(q) = \sin q_y$ of the QWZ Bloch vector. -/
def qwzD₂ (q : ℝ × ℝ) : ℝ := Real.sin q.2

theorem qwzD₂_def (q : ℝ × ℝ) : qwzD₂ q = Real.sin q.2 := by rw [qwzD₂]

/-- Third component $d_3(q) = 1 - \cos q_x - \cos q_y$ of the QWZ Bloch vector. -/
def qwzD₃ (q : ℝ × ℝ) : ℝ := 1 - Real.cos q.1 - Real.cos q.2

theorem qwzD₃_def (q : ℝ × ℝ) : qwzD₃ q = 1 - Real.cos q.1 - Real.cos q.2 := by rw [qwzD₃]

/-- Squared Euclidean norm $\|d(q)\|^2 = d_1(q)^2 + d_2(q)^2 + d_3(q)^2$. -/
def qwzNormSq (q : ℝ × ℝ) : ℝ := qwzD₁ q ^ 2 + qwzD₂ q ^ 2 + qwzD₃ q ^ 2

theorem qwzNormSq_def (q : ℝ × ℝ) :
    qwzNormSq q = qwzD₁ q ^ 2 + qwzD₂ q ^ 2 + qwzD₃ q ^ 2 := by
  rw [qwzNormSq]

/-- Exact trigonometric simplification $\|d(q)\|^2 = 1 + 2(1 - \cos q_x)(1 - \cos q_y)$. -/
theorem qwzNormSq_eq (q : ℝ × ℝ) :
    qwzNormSq q = 1 + 2 * (1 - Real.cos q.1) * (1 - Real.cos q.2) := by
  rw [qwzNormSq_def, qwzD₁_def, qwzD₂_def, qwzD₃_def, Real.sin_sq, Real.sin_sq]
  ring

/-- Uniform spectral gap lower bound $1 \le \|d(q)\|^2$ on $\mathbb{R}^2$. -/
theorem one_le_qwzNormSq (q : ℝ × ℝ) : 1 ≤ qwzNormSq q := by
  rw [qwzNormSq_eq]
  have h1 : 0 ≤ 1 - Real.cos q.1 := sub_nonneg.mpr (Real.cos_le_one q.1)
  have h2 : 0 ≤ 1 - Real.cos q.2 := sub_nonneg.mpr (Real.cos_le_one q.2)
  nlinarith

/-- Euclidean norm $\|d(q)\| = \sqrt{d_1(q)^2 + d_2(q)^2 + d_3(q)^2}$ of the QWZ Bloch vector. -/
def qwzNorm (q : ℝ × ℝ) : ℝ := Real.sqrt (qwzNormSq q)

theorem qwzNorm_def (q : ℝ × ℝ) : qwzNorm q = Real.sqrt (qwzNormSq q) := by rw [qwzNorm]

theorem one_le_qwzNorm (q : ℝ × ℝ) : 1 ≤ qwzNorm q := by
  rw [qwzNorm_def]
  exact Real.one_le_sqrt.mpr (one_le_qwzNormSq q)

theorem qwzNorm_pos (q : ℝ × ℝ) : 0 < qwzNorm q :=
  lt_of_lt_of_le zero_lt_one (one_le_qwzNorm q)

theorem qwzNorm_ne_zero (q : ℝ × ℝ) : qwzNorm q ≠ 0 :=
  (qwzNorm_pos q).ne'

theorem qwzNorm_sq (q : ℝ × ℝ) : qwzNorm q ^ 2 = qwzNormSq q := by
  rw [qwzNorm_def]
  exact Real.sq_sqrt (le_trans zero_le_one (one_le_qwzNormSq q))

/-- Momentum-space spectral projector $\tilde{P}(q) = \frac{1}{2}(I - \hat{d}(q) \cdot \sigma)$
for the two-band QWZ Chern insulator. -/
def qwzTildeP (q : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let n₁ : ℂ := ((qwzD₁ q / qwzNorm q : ℝ) : ℂ)
  let n₂ : ℂ := ((qwzD₂ q / qwzNorm q : ℝ) : ℂ)
  let n₃ : ℂ := ((qwzD₃ q / qwzNorm q : ℝ) : ℂ)
  Matrix.of fun a b : Fin 2 ↦ match a, b with
    | 0, 0 => (1 - n₃) / 2
    | 0, 1 => -(n₁ - Complex.I * n₂) / 2
    | 1, 0 => -(n₁ + Complex.I * n₂) / 2
    | 1, 1 => (1 + n₃) / 2

theorem qwzTildeP_def (q : ℝ × ℝ) :
    qwzTildeP q =
      let n₁ : ℂ := ((qwzD₁ q / qwzNorm q : ℝ) : ℂ)
      let n₂ : ℂ := ((qwzD₂ q / qwzNorm q : ℝ) : ℂ)
      let n₃ : ℂ := ((qwzD₃ q / qwzNorm q : ℝ) : ℂ)
      Matrix.of fun a b : Fin 2 ↦ match a, b with
        | 0, 0 => (1 - n₃) / 2
        | 0, 1 => -(n₁ - Complex.I * n₂) / 2
        | 1, 0 => -(n₁ + Complex.I * n₂) / 2
        | 1, 1 => (1 + n₃) / 2 := by
  rw [qwzTildeP]; ext a b; fin_cases a <;> fin_cases b <;> rfl

@[simp]
theorem qwzTildeP_00 (q : ℝ × ℝ) :
    qwzTildeP q 0 0 = (1 - ((qwzD₃ q / qwzNorm q : ℝ) : ℂ)) / 2 := by
  rw [qwzTildeP_def]; simp

@[simp]
theorem qwzTildeP_01 (q : ℝ × ℝ) :
    qwzTildeP q 0 1 =
      -(((qwzD₁ q / qwzNorm q : ℝ) : ℂ) - Complex.I * ((qwzD₂ q / qwzNorm q : ℝ) : ℂ)) / 2 := by
  rw [qwzTildeP_def]; simp

@[simp]
theorem qwzTildeP_10 (q : ℝ × ℝ) :
    qwzTildeP q 1 0 =
      -(((qwzD₁ q / qwzNorm q : ℝ) : ℂ) + Complex.I * ((qwzD₂ q / qwzNorm q : ℝ) : ℂ)) / 2 := by
  rw [qwzTildeP_def]; simp

@[simp]
theorem qwzTildeP_11 (q : ℝ × ℝ) :
    qwzTildeP q 1 1 = (1 + ((qwzD₃ q / qwzNorm q : ℝ) : ℂ)) / 2 := by
  rw [qwzTildeP_def]; simp

/-! ### Periodicity, smoothness, idempotence, and Hermiticity -/

private lemma qwzD₁_periodic_x (q : ℝ × ℝ) : qwzD₁ (q.1 + 2 * Real.pi, q.2) = qwzD₁ q := by
  simp [qwzD₁_def, Real.sin_add_two_pi]

private lemma qwzD₁_periodic_y (q : ℝ × ℝ) : qwzD₁ (q.1, q.2 + 2 * Real.pi) = qwzD₁ q := by
  simp [qwzD₁_def]

private lemma qwzD₂_periodic_x (q : ℝ × ℝ) : qwzD₂ (q.1 + 2 * Real.pi, q.2) = qwzD₂ q := by
  simp [qwzD₂_def]

private lemma qwzD₂_periodic_y (q : ℝ × ℝ) : qwzD₂ (q.1, q.2 + 2 * Real.pi) = qwzD₂ q := by
  simp [qwzD₂_def, Real.sin_add_two_pi]

private lemma qwzD₃_periodic_x (q : ℝ × ℝ) : qwzD₃ (q.1 + 2 * Real.pi, q.2) = qwzD₃ q := by
  simp [qwzD₃_def, Real.cos_add_two_pi]

private lemma qwzD₃_periodic_y (q : ℝ × ℝ) : qwzD₃ (q.1, q.2 + 2 * Real.pi) = qwzD₃ q := by
  simp [qwzD₃_def, Real.cos_add_two_pi]

theorem qwzNorm_periodic_x (q : ℝ × ℝ) : qwzNorm (q.1 + 2 * Real.pi, q.2) = qwzNorm q := by
  simp [qwzNorm_def, qwzNormSq_def, qwzD₁_periodic_x, qwzD₂_periodic_x, qwzD₃_periodic_x]

theorem qwzNorm_periodic_y (q : ℝ × ℝ) : qwzNorm (q.1, q.2 + 2 * Real.pi) = qwzNorm q := by
  simp [qwzNorm_def, qwzNormSq_def, qwzD₁_periodic_y, qwzD₂_periodic_y, qwzD₃_periodic_y]

theorem qwzTildeP_periodic_x (q : ℝ × ℝ) :
    qwzTildeP (q.1 + 2 * Real.pi, q.2) = qwzTildeP q := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [qwzD₁_periodic_x, qwzD₂_periodic_x, qwzD₃_periodic_x, qwzNorm_periodic_x]

theorem qwzTildeP_periodic_y (q : ℝ × ℝ) :
    qwzTildeP (q.1, q.2 + 2 * Real.pi) = qwzTildeP q := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [qwzD₁_periodic_y, qwzD₂_periodic_y, qwzD₃_periodic_y, qwzNorm_periodic_y]

theorem qwzD₁_contDiff {n : WithTop ℕ∞} : ContDiff ℝ n qwzD₁ := by
  rw [show qwzD₁ = fun q : ℝ × ℝ ↦ Real.sin q.1 from funext qwzD₁_def]
  exact contDiff_fst.sin

theorem qwzD₂_contDiff {n : WithTop ℕ∞} : ContDiff ℝ n qwzD₂ := by
  rw [show qwzD₂ = fun q : ℝ × ℝ ↦ Real.sin q.2 from funext qwzD₂_def]
  exact contDiff_snd.sin

theorem qwzD₃_contDiff {n : WithTop ℕ∞} : ContDiff ℝ n qwzD₃ := by
  rw [show qwzD₃ = fun q : ℝ × ℝ ↦ 1 - Real.cos q.1 - Real.cos q.2 from funext qwzD₃_def]
  exact (contDiff_const.sub contDiff_fst.cos).sub contDiff_snd.cos

theorem qwzNormSq_contDiff {n : WithTop ℕ∞} : ContDiff ℝ n qwzNormSq := by
  rw [show qwzNormSq = fun q : ℝ × ℝ ↦ qwzD₁ q ^ 2 + qwzD₂ q ^ 2 + qwzD₃ q ^ 2 from
    funext qwzNormSq_def]
  exact ((qwzD₁_contDiff.pow 2).add (qwzD₂_contDiff.pow 2)).add (qwzD₃_contDiff.pow 2)

theorem qwzNorm_contDiff {n : WithTop ℕ∞} : ContDiff ℝ n qwzNorm := by
  rw [show qwzNorm = fun q : ℝ × ℝ ↦ Real.sqrt (qwzNormSq q) from funext qwzNorm_def]
  exact ContDiff.sqrt qwzNormSq_contDiff fun q ↦
    (lt_of_lt_of_le zero_lt_one (one_le_qwzNormSq q)).ne'

theorem qwzTildeP_contDiff (a b : Fin 2) :
    ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ qwzTildeP q a b) := by
  have h1 : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ ((qwzD₁ q / qwzNorm q : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (qwzD₁_contDiff.div qwzNorm_contDiff qwzNorm_ne_zero)
  have h2 : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ ((qwzD₂ q / qwzNorm q : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (qwzD₂_contDiff.div qwzNorm_contDiff qwzNorm_ne_zero)
  have h3 : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ ((qwzD₃ q / qwzNorm q : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (qwzD₃_contDiff.div qwzNorm_contDiff qwzNorm_ne_zero)
  revert a b
  refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
    Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
  · simp_rw [qwzTildeP_00]
    exact (contDiff_const.sub h3).div_const _
  · simp_rw [qwzTildeP_01]
    exact (h1.sub (contDiff_const.mul h2)).neg.div_const _
  · simp_rw [qwzTildeP_10]
    exact (h1.add (contDiff_const.mul h2)).neg.div_const _
  · simp_rw [qwzTildeP_11]
    exact (contDiff_const.add h3).div_const _

theorem qwzTildeP_isIdempotent (q : ℝ × ℝ) : qwzTildeP q * qwzTildeP q = qwzTildeP q := by
  let n₁ : ℂ := ((qwzD₁ q / qwzNorm q : ℝ) : ℂ)
  let n₂ : ℂ := ((qwzD₂ q / qwzNorm q : ℝ) : ℂ)
  let n₃ : ℂ := ((qwzD₃ q / qwzNorm q : ℝ) : ℂ)
  have hnorm_real :
      (qwzD₁ q / qwzNorm q) ^ 2 + (qwzD₂ q / qwzNorm q) ^ 2 + (qwzD₃ q / qwzNorm q) ^ 2 = 1 := by
    have hne : qwzNorm q ≠ 0 := qwzNorm_ne_zero q
    rw [div_pow, div_pow, div_pow, ← add_div, ← add_div, ← qwzNormSq_def, ← qwzNorm_sq]
    exact div_self (pow_ne_zero 2 hne)
  have hnorm : n₁ ^ 2 + n₂ ^ 2 + n₃ ^ 2 = 1 := by
    dsimp only [n₁, n₂, n₃]
    exact_mod_cast hnorm_real
  have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
  rw [← Matrix.ext_iff]
  refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
    Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩ <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, qwzTildeP_00, qwzTildeP_01, qwzTildeP_10,
      qwzTildeP_11]
  · linear_combination (1 / 4 : ℂ) * hnorm - (n₂ ^ 2 / 4 : ℂ) * hI2
  · ring
  · ring
  · linear_combination (1 / 4 : ℂ) * hnorm - (n₂ ^ 2 / 4 : ℂ) * hI2

theorem qwzTildeP_isHermitian (q : ℝ × ℝ) : (qwzTildeP q).IsHermitian := by
  ext a b
  fin_cases a <;> fin_cases b <;> dsimp only [Fin.isValue] <;>
    simp [Matrix.conjTranspose_apply] <;> ring

/-! ### Holomorphic continuation and exponential Fourier decay -/

section AnalyticStrip

private def qwzGℂ (zx zy : ℂ) : ℂ :=
  1 + 2 * (1 - Complex.cos zx) * (1 - Complex.cos zy)

private def qwzInvNormℂ (zx zy : ℂ) : ℂ :=
  Complex.exp ((-1 / 2 : ℂ) * Complex.log (qwzGℂ zx zy))

private def qwzTildePℂ (zx zy : ℂ) (a b : Fin 2) : ℂ :=
  let n₁ := Complex.sin zx * qwzInvNormℂ zx zy
  let n₂ := Complex.sin zy * qwzInvNormℂ zx zy
  let n₃ := (1 - Complex.cos zx - Complex.cos zy) * qwzInvNormℂ zx zy
  match a, b with
  | 0, 0 => (1 - n₃) / 2
  | 0, 1 => -(n₁ - Complex.I * n₂) / 2
  | 1, 0 => -(n₁ + Complex.I * n₂) / 2
  | 1, 1 => (1 + n₃) / 2

private lemma exp_eighth_le : Real.exp (1 / 8 : ℝ) ≤ 8 / 7 := by
  have hneg : (7 / 8 : ℝ) ≤ Real.exp (-(1 / 8 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 8 : ℝ))]
  rw [Real.exp_neg] at hneg
  simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 7 / 8) hneg

private lemma exp_abs_le_of_abs_le {y : ℝ} (hy : |y| ≤ 1 / 8) :
    (7 / 8 : ℝ) ≤ Real.exp y ∧ Real.exp y ≤ 8 / 7 := by
  have hlo : -(1 / 8 : ℝ) ≤ y := (abs_le.mp hy).1
  have hhi : y ≤ 1 / 8 := (abs_le.mp hy).2
  have h1 : (7 / 8 : ℝ) ≤ Real.exp (-(1 / 8 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 8 : ℝ))]
  exact ⟨h1.trans (Real.exp_le_exp.mpr hlo), (Real.exp_le_exp.mpr hhi).trans exp_eighth_le⟩

private lemma abs_sinh_le_of_abs_le {y : ℝ} (hy : |y| ≤ 1 / 8) :
    |Real.sinh y| ≤ 15 / 112 := by
  have hy1 := exp_abs_le_of_abs_le hy
  have hy2 := exp_abs_le_of_abs_le (by simpa using hy : |-y| ≤ 1 / 8)
  rw [Real.sinh_eq]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma cosh_bounds_of_abs_le {y : ℝ} (hy : |y| ≤ 1 / 8) :
    1 ≤ Real.cosh y ∧ Real.cosh y ≤ 8 / 7 := by
  have hy1 := exp_abs_le_of_abs_le hy
  have hy2 := exp_abs_le_of_abs_le (by simpa using hy : |-y| ≤ 1 / 8)
  have hpos := Real.exp_pos y
  have hmul : Real.exp y * Real.exp (-y) = 1 := by
    rw [Real.exp_neg]; exact mul_inv_cancel₀ hpos.ne'
  have hsq : 0 ≤ (Real.exp y - 1) ^ 2 := sq_nonneg _
  have hsum2 : 2 ≤ Real.exp y + Real.exp (-y) := by
    have h1 : 2 * Real.exp y ≤ Real.exp y * Real.exp y + 1 := by nlinarith
    have h2 : Real.exp y * 2 ≤ Real.exp y * (Real.exp y + Real.exp (-y)) := by
      calc Real.exp y * 2 = 2 * Real.exp y := by ring
        _ ≤ Real.exp y * Real.exp y + 1 := h1
        _ = Real.exp y * Real.exp y + Real.exp y * Real.exp (-y) := by rw [hmul]
        _ = Real.exp y * (Real.exp y + Real.exp (-y)) := by ring
    exact le_of_mul_le_mul_left h2 hpos
  rw [Real.cosh_eq]
  exact ⟨by linarith, by linarith⟩

private lemma cosh_sq_sub_sinh_sq_real (y : ℝ) : Real.cosh y ^ 2 - Real.sinh y ^ 2 = 1 := by
  rw [Real.cosh_eq, Real.sinh_eq]
  have hmul : Real.exp y * Real.exp (-y) = 1 := by
    rw [Real.exp_neg]; exact mul_inv_cancel₀ (Real.exp_pos y).ne'
  linear_combination hmul

private lemma complex_sin_re_im (z : ℂ) :
    Complex.sin z =
      (Real.sin z.re * Real.cosh z.im : ℝ) +
        (Real.cos z.re * Real.sinh z.im : ℝ) * Complex.I := by
  conv_lhs => rw [← Complex.re_add_im z]
  rw [Complex.sin_add, Complex.sin_mul_I, Complex.cos_mul_I]
  simp only [← Complex.ofReal_sinh, ← Complex.ofReal_cosh, ← Complex.ofReal_sin,
    ← Complex.ofReal_cos]
  push_cast
  ring

private lemma complex_cos_re_im (z : ℂ) :
    Complex.cos z =
      (Real.cos z.re * Real.cosh z.im : ℝ) -
        (Real.sin z.re * Real.sinh z.im : ℝ) * Complex.I := by
  conv_lhs => rw [← Complex.re_add_im z]
  rw [Complex.cos_add, Complex.sin_mul_I, Complex.cos_mul_I]
  simp only [← Complex.ofReal_sinh, ← Complex.ofReal_cosh, ← Complex.ofReal_sin,
    ← Complex.ofReal_cos]
  push_cast
  ring

private lemma norm_complex_sin_le {z : ℂ} (hz : |z.im| ≤ 1 / 8) :
    ‖Complex.sin z‖ ≤ 2 := by
  rw [complex_sin_re_im]
  have hcosh := cosh_bounds_of_abs_le hz
  have hre : ‖((Real.sin z.re * Real.cosh z.im : ℝ) : ℂ)‖ ≤ 8 / 7 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
    calc |Real.sin z.re| * |Real.cosh z.im|
        ≤ 1 * (8 / 7) := mul_le_mul (Real.abs_sin_le_one _)
            (by rw [abs_of_nonneg (by linarith [hcosh.1])]; exact hcosh.2)
            (abs_nonneg _) zero_le_one
      _ = 8 / 7 := one_mul _
  have him : ‖((Real.cos z.re * Real.sinh z.im : ℝ) : ℂ) * Complex.I‖ ≤ 15 / 112 := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    calc |Real.cos z.re| * |Real.sinh z.im|
        ≤ 1 * (15 / 112) := mul_le_mul (Real.abs_cos_le_one _)
            (abs_sinh_le_of_abs_le hz) (abs_nonneg _) zero_le_one
      _ = 15 / 112 := one_mul _
  exact (norm_add_le _ _).trans (by linarith)

private lemma norm_complex_cos_le {z : ℂ} (hz : |z.im| ≤ 1 / 8) :
    ‖Complex.cos z‖ ≤ 2 := by
  rw [complex_cos_re_im]
  have hcosh := cosh_bounds_of_abs_le hz
  have hre : ‖((Real.cos z.re * Real.cosh z.im : ℝ) : ℂ)‖ ≤ 8 / 7 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
    calc |Real.cos z.re| * |Real.cosh z.im|
        ≤ 1 * (8 / 7) := mul_le_mul (Real.abs_cos_le_one _)
            (by rw [abs_of_nonneg (by linarith [hcosh.1])]; exact hcosh.2)
            (abs_nonneg _) zero_le_one
      _ = 8 / 7 := one_mul _
  have him : ‖((Real.sin z.re * Real.sinh z.im : ℝ) : ℂ) * Complex.I‖ ≤ 15 / 112 := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    calc |Real.sin z.re| * |Real.sinh z.im|
        ≤ 1 * (15 / 112) := mul_le_mul (Real.abs_sin_le_one _)
            (abs_sinh_le_of_abs_le hz) (abs_nonneg _) zero_le_one
      _ = 15 / 112 := one_mul _
  exact (norm_sub_le _ _).trans (by linarith)

private lemma qwzGℂ_re_ge_half {zx zy : ℂ} (hx : |zx.im| ≤ 1 / 8) (hy : |zy.im| ≤ 1 / 8) :
    (1 / 2 : ℝ) ≤ (qwzGℂ zx zy).re := by
  have hsub_cos : ∀ z : ℂ,
      (1 - Complex.cos z).re = 1 - Real.cos z.re * Real.cosh z.im ∧
        (1 - Complex.cos z).im = Real.sin z.re * Real.sinh z.im := fun z ↦ by
    have h := complex_cos_re_im z
    constructor
    · rw [Complex.sub_re, Complex.one_re, h, Complex.sub_re, Complex.ofReal_re,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    · rw [Complex.sub_im, Complex.one_im, h, Complex.sub_im, Complex.ofReal_im,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
  have hcx := (hsub_cos zx).1
  have hix := (hsub_cos zx).2
  have hcy := (hsub_cos zy).1
  have hiy := (hsub_cos zy).2
  have hprod_re :
      ((1 - Complex.cos zx) * (1 - Complex.cos zy)).re =
        (1 - Real.cos zx.re * Real.cosh zx.im) * (1 - Real.cos zy.re * Real.cosh zy.im) -
          (Real.sin zx.re * Real.sinh zx.im) * (Real.sin zy.re * Real.sinh zy.im) := by
    rw [Complex.mul_re, hcx, hcy, hix, hiy]
  have hcosh_x := cosh_bounds_of_abs_le hx
  have hcosh_y := cosh_bounds_of_abs_le hy
  have hreal_bd : ∀ θ y : ℝ, 1 ≤ Real.cosh y →
      -(Real.cosh y - 1) ≤ 1 - Real.cos θ * Real.cosh y ∧
        1 - Real.cos θ * Real.cosh y ≤ 1 + Real.cosh y := fun θ y hc ↦ by
    have hcpos : 0 ≤ Real.cosh y := by linarith
    have h1 := mul_le_mul_of_nonneg_right (Real.cos_le_one θ) hcpos
    have h2 := mul_le_mul_of_nonneg_right (Real.neg_one_le_cos θ) hcpos
    constructor <;> linarith
  have hx_bd := hreal_bd zx.re zx.im hcosh_x.1
  have hy_bd := hreal_bd zy.re zy.im hcosh_y.1
  have hsinh_sq_x : Real.sinh zx.im ^ 2 ≤ (15 / 112 : ℝ) ^ 2 := by
    have h1 := abs_sinh_le_of_abs_le hx
    rw [← sq_abs (Real.sinh zx.im)]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hsinh_sq_y : Real.sinh zy.im ^ 2 ≤ (15 / 112 : ℝ) ^ 2 := by
    have h1 := abs_sinh_le_of_abs_le hy
    rw [← sq_abs (Real.sinh zy.im)]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hcosh_sub_x : Real.cosh zx.im - 1 ≤ (15 / 112 : ℝ) ^ 2 := by
    have hid := cosh_sq_sub_sinh_sq_real zx.im
    nlinarith [hcosh_x.1]
  have hcosh_sub_y : Real.cosh zy.im - 1 ≤ (15 / 112 : ℝ) ^ 2 := by
    have hid := cosh_sq_sub_sinh_sq_real zy.im
    nlinarith [hcosh_y.1]
  have hAB : -(1 / 25 : ℝ) ≤
      (1 - Real.cos zx.re * Real.cosh zx.im) * (1 - Real.cos zy.re * Real.cosh zy.im) := by
    set A := 1 - Real.cos zx.re * Real.cosh zx.im
    set B := 1 - Real.cos zy.re * Real.cosh zy.im
    have hAx : -(1 / 50 : ℝ) ≤ A ∧ A ≤ 3 := ⟨by linarith, by linarith [hcosh_x.2]⟩
    have hBy : -(1 / 50 : ℝ) ≤ B ∧ B ≤ 3 := ⟨by linarith, by linarith [hcosh_y.2]⟩
    rcases le_or_gt 0 A with hA | hA <;> rcases le_or_gt 0 B with hB | hB
    · linarith [mul_nonneg hA hB]
    · nlinarith
    · nlinarith
    · nlinarith [mul_pos (neg_pos.mpr hA) (neg_pos.mpr hB)]
  have him_bd :
      (Real.sin zx.re * Real.sinh zx.im) * (Real.sin zy.re * Real.sinh zy.im) ≤ 1 / 50 := by
    have h1 : |Real.sin zx.re * Real.sinh zx.im| ≤ 15 / 112 := by
      rw [abs_mul]
      calc |Real.sin zx.re| * |Real.sinh zx.im| ≤ 1 * (15 / 112) :=
            mul_le_mul (Real.abs_sin_le_one _) (abs_sinh_le_of_abs_le hx) (abs_nonneg _)
              zero_le_one
        _ = 15 / 112 := one_mul _
    have h2 : |Real.sin zy.re * Real.sinh zy.im| ≤ 15 / 112 := by
      rw [abs_mul]
      calc |Real.sin zy.re| * |Real.sinh zy.im| ≤ 1 * (15 / 112) :=
            mul_le_mul (Real.abs_sin_le_one _) (abs_sinh_le_of_abs_le hy) (abs_nonneg _)
              zero_le_one
        _ = 15 / 112 := one_mul _
    have hmul := mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at hmul
    exact (le_abs_self _).trans (hmul.trans (by norm_num))
  rw [qwzGℂ, Complex.add_re, Complex.one_re, mul_assoc,
    show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul, hprod_re]
  linarith

private lemma qwzGℂ_mem_slitPlane {zx zy : ℂ} (hx : |zx.im| ≤ 1 / 8) (hy : |zy.im| ≤ 1 / 8) :
    qwzGℂ zx zy ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (lt_of_lt_of_le (by norm_num) (qwzGℂ_re_ge_half hx hy)))

private lemma norm_qwzInvNormℂ_le {zx zy : ℂ} (hx : |zx.im| ≤ 1 / 8) (hy : |zy.im| ≤ 1 / 8) :
    ‖qwzInvNormℂ zx zy‖ ≤ 2 := by
  have hre : (1 / 2 : ℝ) ≤ ‖qwzGℂ zx zy‖ :=
    (qwzGℂ_re_ge_half hx hy).trans (Complex.re_le_norm _)
  have hpos : 0 < ‖qwzGℂ zx zy‖ := lt_of_lt_of_le (by norm_num) hre
  rw [qwzInvNormℂ, Complex.norm_exp]
  have hlog_re : ((-1 / 2 : ℂ) * Complex.log (qwzGℂ zx zy)).re =
      (-1 / 2 : ℝ) * Real.log ‖qwzGℂ zx zy‖ := by
    have hdiv : (-1 / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) := by push_cast; norm_num
    rw [hdiv, Complex.re_ofReal_mul, Complex.log_re]
  rw [hlog_re, mul_comm (-1 / 2 : ℝ), ← Real.rpow_def_of_pos hpos,
    show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow]
  have hsqrt : (1 / 2 : ℝ) ≤ Real.sqrt ‖qwzGℂ zx zy‖ := by
    calc (1 / 2 : ℝ) = Real.sqrt (1 / 4 : ℝ) := by
          rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ ≤ Real.sqrt ‖qwzGℂ zx zy‖ := Real.sqrt_le_sqrt (by linarith)
  exact inv_le_of_inv_le₀ (by norm_num) (by linarith)

private lemma norm_qwzTildePℂ_le {zx zy : ℂ} (hx : |zx.im| ≤ 1 / 8) (hy : |zy.im| ≤ 1 / 8)
    (a b : Fin 2) : ‖qwzTildePℂ zx zy a b‖ ≤ 6 := by
  have hsx := norm_complex_sin_le hx
  have hsy := norm_complex_sin_le hy
  have hcx := norm_complex_cos_le hx
  have hcy := norm_complex_cos_le hy
  have hinv := norm_qwzInvNormℂ_le hx hy
  have hn1 : ‖Complex.sin zx * qwzInvNormℂ zx zy‖ ≤ 4 := by
    refine (norm_mul_le _ _).trans ?_
    nlinarith [norm_nonneg (Complex.sin zx), norm_nonneg (qwzInvNormℂ zx zy)]
  have hn2 : ‖Complex.sin zy * qwzInvNormℂ zx zy‖ ≤ 4 := by
    refine (norm_mul_le _ _).trans ?_
    nlinarith [norm_nonneg (Complex.sin zy), norm_nonneg (qwzInvNormℂ zx zy)]
  have hd3 : ‖1 - Complex.cos zx - Complex.cos zy‖ ≤ 5 := by
    have h1 := norm_sub_le (1 - Complex.cos zx) (Complex.cos zy)
    have h2 := norm_sub_le (1 : ℂ) (Complex.cos zx)
    rw [norm_one] at h2
    linarith
  have hn3 : ‖(1 - Complex.cos zx - Complex.cos zy) * qwzInvNormℂ zx zy‖ ≤ 10 := by
    refine (norm_mul_le _ _).trans ?_
    nlinarith [norm_nonneg (1 - Complex.cos zx - Complex.cos zy), norm_nonneg (qwzInvNormℂ zx zy)]
  fin_cases a <;> fin_cases b <;> dsimp only [Fin.isValue]
  · change ‖(1 - (1 - Complex.cos zx - Complex.cos zy) * qwzInvNormℂ zx zy) / 2‖ ≤ 6
    rw [norm_div, Complex.norm_ofNat]
    have := norm_sub_le (1 : ℂ) ((1 - Complex.cos zx - Complex.cos zy) * qwzInvNormℂ zx zy)
    rw [norm_one] at this
    linarith
  · change ‖-(Complex.sin zx * qwzInvNormℂ zx zy -
        Complex.I * (Complex.sin zy * qwzInvNormℂ zx zy)) / 2‖ ≤ 6
    rw [norm_div, norm_neg, Complex.norm_ofNat]
    have hsub := norm_sub_le (Complex.sin zx * qwzInvNormℂ zx zy)
      (Complex.I * (Complex.sin zy * qwzInvNormℂ zx zy))
    rw [norm_mul Complex.I, Complex.norm_I, one_mul] at hsub
    linarith
  · change ‖-(Complex.sin zx * qwzInvNormℂ zx zy +
        Complex.I * (Complex.sin zy * qwzInvNormℂ zx zy)) / 2‖ ≤ 6
    rw [norm_div, norm_neg, Complex.norm_ofNat]
    have hadd := norm_add_le (Complex.sin zx * qwzInvNormℂ zx zy)
      (Complex.I * (Complex.sin zy * qwzInvNormℂ zx zy))
    rw [norm_mul Complex.I, Complex.norm_I, one_mul] at hadd
    linarith
  · change ‖(1 + (1 - Complex.cos zx - Complex.cos zy) * qwzInvNormℂ zx zy) / 2‖ ≤ 6
    rw [norm_div, Complex.norm_ofNat]
    have := norm_add_le (1 : ℂ) ((1 - Complex.cos zx - Complex.cos zy) * qwzInvNormℂ zx zy)
    rw [norm_one] at this
    linarith

private lemma qwzInvNormℂ_ofReal (qx qy : ℝ) :
    qwzInvNormℂ qx qy = ((qwzNorm (qx, qy))⁻¹ : ℂ) := by
  have hsq : qwzGℂ qx qy = ((qwzNormSq (qx, qy) : ℝ) : ℂ) := by
    rw [qwzGℂ, qwzNormSq_eq]
    push_cast
    rfl
  have hpos : 0 < qwzNormSq (qx, qy) := lt_of_lt_of_le zero_lt_one (one_le_qwzNormSq (qx, qy))
  rw [qwzInvNormℂ, hsq, ← Complex.ofReal_log hpos.le,
    show (-1 / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) by push_cast; norm_num,
    ← Complex.ofReal_mul, ← Complex.ofReal_exp, mul_comm (-1 / 2 : ℝ),
    ← Real.rpow_def_of_pos hpos, show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num,
    Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow, ← qwzNorm_def, Complex.ofReal_inv]

private lemma qwzTildePℂ_ofReal (qx qy : ℝ) (a b : Fin 2) :
    qwzTildePℂ qx qy a b = qwzTildeP (qx, qy) a b := by
  have hd1 : Complex.sin (qx : ℂ) * qwzInvNormℂ qx qy =
      ((qwzD₁ (qx, qy) / qwzNorm (qx, qy) : ℝ) : ℂ) := by
    rw [qwzInvNormℂ_ofReal, qwzD₁_def, div_eq_mul_inv]
    push_cast
    rfl
  have hd2 : Complex.sin (qy : ℂ) * qwzInvNormℂ qx qy =
      ((qwzD₂ (qx, qy) / qwzNorm (qx, qy) : ℝ) : ℂ) := by
    rw [qwzInvNormℂ_ofReal, qwzD₂_def, div_eq_mul_inv]
    push_cast
    rfl
  have hd3 : (1 - Complex.cos (qx : ℂ) - Complex.cos (qy : ℂ)) * qwzInvNormℂ qx qy =
      ((qwzD₃ (qx, qy) / qwzNorm (qx, qy) : ℝ) : ℂ) := by
    rw [qwzInvNormℂ_ofReal, qwzD₃_def, div_eq_mul_inv]
    push_cast
    rfl
  fin_cases a <;> fin_cases b
  · change _ = qwzTildeP (qx, qy) 0 0; dsimp only [qwzTildePℂ]; rw [hd3, qwzTildeP_00]
  · change _ = qwzTildeP (qx, qy) 0 1; dsimp only [qwzTildePℂ]; rw [hd1, hd2, qwzTildeP_01]
  · change _ = qwzTildeP (qx, qy) 1 0; dsimp only [qwzTildePℂ]; rw [hd1, hd2, qwzTildeP_10]
  · change _ = qwzTildeP (qx, qy) 1 1; dsimp only [qwzTildePℂ]; rw [hd3, qwzTildeP_11]

private lemma qwzTildePℂ_periodic_x (zx zy : ℂ) (a b : Fin 2) :
    qwzTildePℂ (zx + 2 * Real.pi) zy a b = qwzTildePℂ zx zy a b := by
  have hs : Complex.sin (zx + 2 * Real.pi) = Complex.sin zx := by
    rw [show zx + 2 * (Real.pi : ℂ) = (zx + Real.pi) + Real.pi by ring,
      Complex.sin_add_pi, Complex.sin_add_pi, neg_neg]
  have hc : Complex.cos (zx + 2 * Real.pi) = Complex.cos zx := by
    rw [show zx + 2 * (Real.pi : ℂ) = (zx + Real.pi) + Real.pi by ring,
      Complex.cos_add_pi, Complex.cos_add_pi, neg_neg]
  have hg : qwzGℂ (zx + 2 * Real.pi) zy = qwzGℂ zx zy := by simp [qwzGℂ, hc]
  have hi : qwzInvNormℂ (zx + 2 * Real.pi) zy = qwzInvNormℂ zx zy := by simp [qwzInvNormℂ, hg]
  fin_cases a <;> fin_cases b <;> simp [qwzTildePℂ, hs, hc, hi]

private lemma qwzTildePℂ_periodic_y (zx zy : ℂ) (a b : Fin 2) :
    qwzTildePℂ zx (zy + 2 * Real.pi) a b = qwzTildePℂ zx zy a b := by
  have hs : Complex.sin (zy + 2 * Real.pi) = Complex.sin zy := by
    rw [show zy + 2 * (Real.pi : ℂ) = (zy + Real.pi) + Real.pi by ring,
      Complex.sin_add_pi, Complex.sin_add_pi, neg_neg]
  have hc : Complex.cos (zy + 2 * Real.pi) = Complex.cos zy := by
    rw [show zy + 2 * (Real.pi : ℂ) = (zy + Real.pi) + Real.pi by ring,
      Complex.cos_add_pi, Complex.cos_add_pi, neg_neg]
  have hg : qwzGℂ zx (zy + 2 * Real.pi) = qwzGℂ zx zy := by simp [qwzGℂ, hc]
  have hi : qwzInvNormℂ zx (zy + 2 * Real.pi) = qwzInvNormℂ zx zy := by simp [qwzInvNormℂ, hg]
  fin_cases a <;> fin_cases b <;> simp [qwzTildePℂ, hs, hc, hi]

private lemma qwzTildePℂ_differentiableOn_x {zy : ℂ} (hy : |zy.im| ≤ 1 / 8) (a b : Fin 2) :
    DifferentiableOn ℂ (fun zx ↦ qwzTildePℂ zx zy a b) {zx : ℂ | |zx.im| ≤ 1 / 8} := by
  have hG : DifferentiableOn ℂ (fun zx ↦ qwzGℂ zx zy) {zx : ℂ | |zx.im| ≤ 1 / 8} := fun zx _ ↦
    ((differentiable_const (1 : ℂ)).add
      (((differentiable_const (2 : ℂ)).mul
        ((differentiable_const (1 : ℂ)).sub Complex.differentiable_cos)).mul
        (differentiable_const (1 - Complex.cos zy)))).differentiableAt.differentiableWithinAt
  have hinv : DifferentiableOn ℂ (fun zx ↦ qwzInvNormℂ zx zy) {zx : ℂ | |zx.im| ≤ 1 / 8} := by
    have hlog := DifferentiableOn.clog hG fun zx hzx ↦ qwzGℂ_mem_slitPlane hzx hy
    exact (hlog.const_mul (-1 / 2 : ℂ)).cexp
  have h1 : DifferentiableOn ℂ (fun zx ↦ Complex.sin zx * qwzInvNormℂ zx zy)
      {zx : ℂ | |zx.im| ≤ 1 / 8} :=
    Complex.differentiable_sin.differentiableOn.mul hinv
  have h2 : DifferentiableOn ℂ (fun zx ↦ Complex.sin zy * qwzInvNormℂ zx zy)
      {zx : ℂ | |zx.im| ≤ 1 / 8} :=
    (differentiableOn_const _).mul hinv
  have h3 : DifferentiableOn ℂ
      (fun zx ↦ (1 - Complex.cos zx - Complex.cos zy) * qwzInvNormℂ zx zy)
      {zx : ℂ | |zx.im| ≤ 1 / 8} :=
    ((((differentiable_const (1 : ℂ)).sub Complex.differentiable_cos).sub
      (differentiable_const _)).differentiableOn).mul hinv
  fin_cases a <;> fin_cases b
  · exact ((differentiableOn_const _).sub h3).div_const _
  · exact (h1.sub ((differentiableOn_const _).mul h2)).neg.div_const _
  · exact (h1.add ((differentiableOn_const _).mul h2)).neg.div_const _
  · exact ((differentiableOn_const _).add h3).div_const _

private lemma qwzTildePℂ_differentiableOn_y {zx : ℂ} (hx : |zx.im| ≤ 1 / 8) (a b : Fin 2) :
    DifferentiableOn ℂ (fun zy ↦ qwzTildePℂ zx zy a b) {zy : ℂ | |zy.im| ≤ 1 / 8} := by
  have hG : DifferentiableOn ℂ (fun zy ↦ qwzGℂ zx zy) {zy : ℂ | |zy.im| ≤ 1 / 8} := fun zy _ ↦
    ((differentiable_const (1 : ℂ)).add
      ((differentiable_const (2 * (1 - Complex.cos zx))).mul
        ((differentiable_const (1 : ℂ)).sub
          Complex.differentiable_cos))).differentiableAt.differentiableWithinAt
  have hinv : DifferentiableOn ℂ (fun zy ↦ qwzInvNormℂ zx zy) {zy : ℂ | |zy.im| ≤ 1 / 8} := by
    have hlog := DifferentiableOn.clog hG fun zy hzy ↦ qwzGℂ_mem_slitPlane hx hzy
    exact (hlog.const_mul (-1 / 2 : ℂ)).cexp
  have h1 : DifferentiableOn ℂ (fun zy ↦ Complex.sin zx * qwzInvNormℂ zx zy)
      {zy : ℂ | |zy.im| ≤ 1 / 8} :=
    (differentiableOn_const _).mul hinv
  have h2 : DifferentiableOn ℂ (fun zy ↦ Complex.sin zy * qwzInvNormℂ zx zy)
      {zy : ℂ | |zy.im| ≤ 1 / 8} :=
    Complex.differentiable_sin.differentiableOn.mul hinv
  have h3 : DifferentiableOn ℂ
      (fun zy ↦ (1 - Complex.cos zx - Complex.cos zy) * qwzInvNormℂ zx zy)
      {zy : ℂ | |zy.im| ≤ 1 / 8} :=
    (((differentiable_const (1 - Complex.cos zx)).sub
      Complex.differentiable_cos).differentiableOn).mul hinv
  fin_cases a <;> fin_cases b
  · exact ((differentiableOn_const _).sub h3).div_const _
  · exact (h1.sub ((differentiableOn_const _).mul h2)).neg.div_const _
  · exact (h1.add ((differentiableOn_const _).mul h2)).neg.div_const _
  · exact ((differentiableOn_const _).add h3).div_const _

private lemma qwzTildePℂ_continuous_real_shifted (η₁ η₂ : ℝ) (h1 : |η₁| ≤ 1 / 8)
    (h2 : |η₂| ≤ 1 / 8) (a b : Fin 2) :
    Continuous fun q : ℝ × ℝ ↦ qwzTildePℂ (q.1 + η₁ * Complex.I) (q.2 + η₂ * Complex.I) a b := by
  have hGcont : Continuous fun q : ℝ × ℝ ↦
      qwzGℂ (q.1 + η₁ * Complex.I) (q.2 + η₂ * Complex.I) := by
    dsimp only [qwzGℂ]
    fun_prop
  have hGslit : ∀ q : ℝ × ℝ,
      qwzGℂ (q.1 + η₁ * Complex.I) (q.2 + η₂ * Complex.I) ∈ Complex.slitPlane := fun q ↦
    qwzGℂ_mem_slitPlane (by simpa using h1) (by simpa using h2)
  have hlog : Continuous fun q : ℝ × ℝ ↦
      Complex.log (qwzGℂ (q.1 + η₁ * Complex.I) (q.2 + η₂ * Complex.I)) :=
    continuous_iff_continuousAt.mpr fun q ↦ hGcont.continuousAt.clog (hGslit q)
  have hinv : Continuous fun q : ℝ × ℝ ↦
      qwzInvNormℂ (q.1 + η₁ * Complex.I) (q.2 + η₂ * Complex.I) := by
    dsimp only [qwzInvNormℂ]
    exact (continuous_const.mul hlog).cexp
  have hc1 : Continuous fun q : ℝ × ℝ ↦
      Complex.sin (q.1 + η₁ * Complex.I) *
        qwzInvNormℂ (q.1 + η₁ * Complex.I) (q.2 + η₂ * Complex.I) :=
    (Complex.continuous_sin.comp (by fun_prop)).mul hinv
  have hc2 : Continuous fun q : ℝ × ℝ ↦
      Complex.sin (q.2 + η₂ * Complex.I) *
        qwzInvNormℂ (q.1 + η₁ * Complex.I) (q.2 + η₂ * Complex.I) :=
    (Complex.continuous_sin.comp (by fun_prop)).mul hinv
  have hc3 : Continuous fun q : ℝ × ℝ ↦
      (1 - Complex.cos (q.1 + η₁ * Complex.I) - Complex.cos (q.2 + η₂ * Complex.I)) *
        qwzInvNormℂ (q.1 + η₁ * Complex.I) (q.2 + η₂ * Complex.I) :=
    (((continuous_const.sub (Complex.continuous_cos.comp (by fun_prop))).sub
      (Complex.continuous_cos.comp (by fun_prop))).mul hinv)
  fin_cases a <;> fin_cases b
  · exact (continuous_const.sub hc3).div_const _
  · exact (hc1.sub (continuous_const.mul hc2)).neg.div_const _
  · exact (hc1.add (continuous_const.mul hc2)).neg.div_const _
  · exact (continuous_const.add hc3).div_const _

private lemma integral_shift_im {f : ℂ → ℂ} {η : ℝ} (hη : |η| ≤ 1 / 8)
    (hf_diff : DifferentiableOn ℂ f {z : ℂ | |z.im| ≤ 1 / 8})
    (hf_per : ∀ z : ℂ, f (z + 2 * Real.pi) = f z) :
    (∫ x in (-Real.pi)..Real.pi, f x) =
      ∫ x in (-Real.pi)..Real.pi, f (x + η * Complex.I) := by
  let z : ℂ := (-Real.pi : ℝ)
  let w : ℂ := (Real.pi : ℝ) + η * Complex.I
  have hrect_sub : [[z.re, w.re]] ×ℂ [[z.im, w.im]] ⊆ {ζ : ℂ | |ζ.im| ≤ 1 / 8} := by
    intro ζ hζ
    have him : ζ.im ∈ [[(0 : ℝ), η]] := by simpa [z, w] using hζ.2
    have h1 : |ζ.im| ≤ |η| := by
      rw [abs_le]
      rcases le_or_gt 0 η with h | h
      · rw [Set.uIcc_of_le h, Set.mem_Icc] at him
        rw [abs_of_nonneg h]
        exact ⟨by linarith [him.1], him.2⟩
      · rw [Set.uIcc_of_ge h.le, Set.mem_Icc] at him
        rw [abs_of_neg h]
        exact ⟨by linarith [him.1], by linarith [him.2]⟩
    exact h1.trans hη
  have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f z w
    (hf_diff.mono hrect_sub)
  have hvert : (∫ y in (0 : ℝ)..η, f (w.re + y * Complex.I)) =
      ∫ y in (0 : ℝ)..η, f (z.re + y * Complex.I) :=
    intervalIntegral.integral_congr fun y _ ↦ by
      have hwz : (w.re : ℂ) + y * Complex.I = ((z.re : ℂ) + y * Complex.I) + 2 * Real.pi := by
        simp [z, w]; ring
      rw [hwz, hf_per]
  simp only [z, w, Complex.ofReal_neg, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.ofReal_zero, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add,
    zero_mul, neg_zero] at hcauchy hvert
  rw [hvert] at hcauchy
  have hrearr : (∫ x in (-Real.pi)..Real.pi, f x) -
      (∫ x in (-Real.pi)..Real.pi, f (x + η * Complex.I)) = 0 := by
    linear_combination hcauchy
  exact sub_eq_zero.mp hrearr

end AnalyticStrip

/-- Exponential decay of the QWZ real-space Fourier kernel:
$\|\hat{P}(u)_{ab}\| \le 6 e^{-\|u\|_1 / 8}$. -/
theorem qwz_fourierKernel_decay (u : ℤ × ℤ) (a b : Fin 2) :
    ‖fourierKernel qwzTildeP u a b‖ ≤ 6 * Real.exp (-latNorm u / 8) := by
  let η₁ : ℝ := if 0 ≤ u.1 then 1 / 8 else -(1 / 8)
  let η₂ : ℝ := if 0 ≤ u.2 then 1 / 8 else -(1 / 8)
  have hη₁ : |η₁| ≤ 1 / 8 := by dsimp only [η₁]; split_ifs <;> norm_num
  have hη₂ : |η₂| ≤ 1 / 8 := by dsimp only [η₂]; split_ifs <;> norm_num
  have hu₁ : (u.1 : ℝ) * η₁ = |(u.1 : ℝ)| / 8 := by
    dsimp only [η₁]
    split_ifs with h
    · rw [abs_of_nonneg (by exact_mod_cast h)]; ring
    · rw [abs_of_neg (by exact_mod_cast not_le.mp h)]; ring
  have hu₂ : (u.2 : ℝ) * η₂ = |(u.2 : ℝ)| / 8 := by
    dsimp only [η₂]
    split_ifs with h
    · rw [abs_of_nonneg (by exact_mod_cast h)]; ring
    · rw [abs_of_neg (by exact_mod_cast not_le.mp h)]; ring
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hswap1 :
      (∫ qx in (-Real.pi)..Real.pi, ∫ qy in (-Real.pi)..Real.pi,
        Complex.exp (Complex.I * ((qx : ℂ) * (u.1 : ℂ) + (qy : ℂ) * (u.2 : ℂ))) *
          qwzTildeP (qx, qy) a b) =
      ∫ qy in (-Real.pi)..Real.pi, ∫ qx in (-Real.pi)..Real.pi,
        Complex.exp (Complex.I * ((qx : ℂ) * (u.1 : ℂ) + (qy : ℂ) * (u.2 : ℂ))) *
          qwzTildePℂ qx qy a b := by
    have hcont0 : Continuous (fun q : ℝ × ℝ ↦
        Complex.exp (Complex.I * ((q.1 : ℂ) * (u.1 : ℂ) + (q.2 : ℂ) * (u.2 : ℂ))) *
          qwzTildeP q a b) :=
      (by fun_prop : Continuous fun q : ℝ × ℝ ↦
          Complex.exp (Complex.I * ((q.1 : ℂ) * (u.1 : ℂ) + (q.2 : ℂ) * (u.2 : ℂ)))).mul
        (qwzTildeP_contDiff a b).continuous
    have hint : Integrable (fun q : ℝ × ℝ ↦
        Complex.exp (Complex.I * ((q.1 : ℂ) * (u.1 : ℂ) + (q.2 : ℂ) * (u.2 : ℂ))) *
          qwzTildeP q a b)
        ((volume.restrict (Set.Ioc (-Real.pi) Real.pi)).prod
          (volume.restrict (Set.Ioc (-Real.pi) Real.pi))) := by
      rw [MeasureTheory.Measure.prod_restrict]
      exact (hcont0.continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    rw [intervalIntegral.integral_of_le hpi]
    simp_rw [intervalIntegral.integral_of_le hpi]
    rw [MeasureTheory.integral_integral_swap hint]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun qy _ ↦ ?_
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun qx _ ↦ by
      rw [qwzTildePℂ_ofReal]
  have hshift1 :
      (∫ qy in (-Real.pi)..Real.pi, ∫ qx in (-Real.pi)..Real.pi,
        Complex.exp (Complex.I * ((qx : ℂ) * (u.1 : ℂ) + (qy : ℂ) * (u.2 : ℂ))) *
          qwzTildePℂ qx qy a b) =
      ∫ qy in (-Real.pi)..Real.pi, ∫ qx in (-Real.pi)..Real.pi,
        Complex.exp (Complex.I *
          ((qx + η₁ * Complex.I) * (u.1 : ℂ) + (qy : ℂ) * (u.2 : ℂ))) *
          qwzTildePℂ (qx + η₁ * Complex.I) qy a b := by
    refine intervalIntegral.integral_congr fun qy _ ↦
      integral_shift_im (f := fun zx ↦
        Complex.exp (Complex.I * (zx * (u.1 : ℂ) + (qy : ℂ) * (u.2 : ℂ))) *
          qwzTildePℂ zx qy a b) hη₁ ?_ ?_
    · have hexp : DifferentiableOn ℂ
          (fun zx ↦ Complex.exp (Complex.I * (zx * (u.1 : ℂ) + (qy : ℂ) * (u.2 : ℂ))))
          {zx : ℂ | |zx.im| ≤ 1 / 8} :=
        ((differentiable_const Complex.I).mul
          ((differentiable_id.mul_const _).add_const _)).cexp.differentiableOn
      exact hexp.mul (qwzTildePℂ_differentiableOn_x (by simp) a b)
    · intro zx
      rw [qwzTildePℂ_periodic_x]
      congr 1
      rw [show Complex.I * ((zx + 2 * Real.pi) * (u.1 : ℂ) + (qy : ℂ) * (u.2 : ℂ)) =
          Complex.I * (zx * (u.1 : ℂ) + (qy : ℂ) * (u.2 : ℂ)) +
            (u.1 : ℂ) * (2 * Real.pi * Complex.I) by ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hcont_mid : Continuous (fun q : ℝ × ℝ ↦
      Complex.exp (Complex.I *
        ((q.1 + η₁ * Complex.I) * (u.1 : ℂ) + (q.2 : ℂ) * (u.2 : ℂ))) *
        qwzTildePℂ (q.1 + η₁ * Complex.I) q.2 a b) := by
    have hP := qwzTildePℂ_continuous_real_shifted η₁ 0 hη₁ (by norm_num) a b
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at hP
    exact (by fun_prop : Continuous fun q : ℝ × ℝ ↦
      Complex.exp (Complex.I *
        ((q.1 + η₁ * Complex.I) * (u.1 : ℂ) + (q.2 : ℂ) * (u.2 : ℂ)))).mul hP
  have hswap2 :
      (∫ qy in (-Real.pi)..Real.pi, ∫ qx in (-Real.pi)..Real.pi,
        Complex.exp (Complex.I *
          ((qx + η₁ * Complex.I) * (u.1 : ℂ) + (qy : ℂ) * (u.2 : ℂ))) *
          qwzTildePℂ (qx + η₁ * Complex.I) qy a b) =
      ∫ qx in (-Real.pi)..Real.pi, ∫ qy in (-Real.pi)..Real.pi,
        Complex.exp (Complex.I *
          ((qx + η₁ * Complex.I) * (u.1 : ℂ) + (qy : ℂ) * (u.2 : ℂ))) *
          qwzTildePℂ (qx + η₁ * Complex.I) qy a b := by
    have hint : Integrable (fun q : ℝ × ℝ ↦
        Complex.exp (Complex.I *
          ((q.1 + η₁ * Complex.I) * (u.1 : ℂ) + (q.2 : ℂ) * (u.2 : ℂ))) *
          qwzTildePℂ (q.1 + η₁ * Complex.I) q.2 a b)
        ((volume.restrict (Set.Ioc (-Real.pi) Real.pi)).prod
          (volume.restrict (Set.Ioc (-Real.pi) Real.pi))) := by
      rw [MeasureTheory.Measure.prod_restrict]
      exact (hcont_mid.continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    rw [intervalIntegral.integral_of_le hpi]
    simp_rw [intervalIntegral.integral_of_le hpi]
    exact (MeasureTheory.integral_integral_swap hint).symm
  have hshift2 :
      (∫ qx in (-Real.pi)..Real.pi, ∫ qy in (-Real.pi)..Real.pi,
        Complex.exp (Complex.I *
          ((qx + η₁ * Complex.I) * (u.1 : ℂ) + (qy : ℂ) * (u.2 : ℂ))) *
          qwzTildePℂ (qx + η₁ * Complex.I) qy a b) =
      ∫ qx in (-Real.pi)..Real.pi, ∫ qy in (-Real.pi)..Real.pi,
        Complex.exp (Complex.I *
          ((qx + η₁ * Complex.I) * (u.1 : ℂ) + (qy + η₂ * Complex.I) * (u.2 : ℂ))) *
          qwzTildePℂ (qx + η₁ * Complex.I) (qy + η₂ * Complex.I) a b := by
    refine intervalIntegral.integral_congr fun qx _ ↦
      integral_shift_im (f := fun zy ↦
        Complex.exp (Complex.I *
          ((qx + η₁ * Complex.I) * (u.1 : ℂ) + zy * (u.2 : ℂ))) *
          qwzTildePℂ (qx + η₁ * Complex.I) zy a b) hη₂ ?_ ?_
    · have hexp : DifferentiableOn ℂ
          (fun zy ↦ Complex.exp (Complex.I *
            ((qx + η₁ * Complex.I) * (u.1 : ℂ) + zy * (u.2 : ℂ))))
          {zy : ℂ | |zy.im| ≤ 1 / 8} :=
        ((differentiable_const Complex.I).mul
          ((differentiable_const _).add (differentiable_id.mul_const _))).cexp.differentiableOn
      exact hexp.mul (qwzTildePℂ_differentiableOn_y (by simpa using hη₁) a b)
    · intro zy
      rw [qwzTildePℂ_periodic_y]
      congr 1
      rw [show Complex.I * ((qx + η₁ * Complex.I) * (u.1 : ℂ) + (zy + 2 * Real.pi) * (u.2 : ℂ)) =
          Complex.I * ((qx + η₁ * Complex.I) * (u.1 : ℂ) + zy * (u.2 : ℂ)) +
            (u.2 : ℂ) * (2 * Real.pi * Complex.I) by ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hbd_pt : ∀ qx qy : ℝ,
      ‖Complex.exp (Complex.I *
        ((qx + η₁ * Complex.I) * (u.1 : ℂ) + (qy + η₂ * Complex.I) * (u.2 : ℂ))) *
        qwzTildePℂ (qx + η₁ * Complex.I) (qy + η₂ * Complex.I) a b‖ ≤
      6 * Real.exp (-latNorm u / 8) := fun qx qy ↦ by
    have hexp_norm :
        ‖Complex.exp (Complex.I *
          ((qx + η₁ * Complex.I) * (u.1 : ℂ) + (qy + η₂ * Complex.I) * (u.2 : ℂ)))‖ =
        Real.exp (-latNorm u / 8) := by
      rw [Complex.norm_exp]
      congr 1
      have hrew :
          Complex.I * ((qx + η₁ * Complex.I) * (u.1 : ℂ) +
            (qy + η₂ * Complex.I) * (u.2 : ℂ)) =
          ((-((u.1 : ℝ) * η₁ + (u.2 : ℝ) * η₂) : ℝ) : ℂ) +
            ((qx * (u.1 : ℝ) + qy * (u.2 : ℝ) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring_nf; rw [Complex.I_sq]; ring
      rw [hrew, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero,
        hu₁, hu₂, latNorm_def]
      ring
    have hP_norm : ‖qwzTildePℂ (qx + η₁ * Complex.I) (qy + η₂ * Complex.I) a b‖ ≤ 6 :=
      norm_qwzTildePℂ_le (by simpa using hη₁) (by simpa using hη₂) a b
    rw [norm_mul, hexp_norm, mul_comm (Real.exp _)]
    exact mul_le_mul_of_nonneg_right hP_norm (Real.exp_nonneg _)
  have hcont_end : Continuous (Function.uncurry fun qx qy : ℝ ↦
      Complex.exp (Complex.I *
        ((qx + η₁ * Complex.I) * (u.1 : ℂ) + (qy + η₂ * Complex.I) * (u.2 : ℂ))) *
        qwzTildePℂ (qx + η₁ * Complex.I) (qy + η₂ * Complex.I) a b) :=
    (by fun_prop : Continuous fun q : ℝ × ℝ ↦
      Complex.exp (Complex.I *
        ((q.1 + η₁ * Complex.I) * (u.1 : ℂ) + (q.2 + η₂ * Complex.I) * (u.2 : ℂ)))).mul
      (qwzTildePℂ_continuous_real_shifted η₁ η₂ hη₁ hη₂ a b)
  have hinner_bd : ∀ qx : ℝ,
      ‖∫ qy in (-Real.pi)..Real.pi,
        Complex.exp (Complex.I *
          ((qx + η₁ * Complex.I) * (u.1 : ℂ) + (qy + η₂ * Complex.I) * (u.2 : ℂ))) *
          qwzTildePℂ (qx + η₁ * Complex.I) (qy + η₂ * Complex.I) a b‖ ≤
      (2 * Real.pi) * (6 * Real.exp (-latNorm u / 8)) := fun qx ↦ by
    refine (intervalIntegral.norm_integral_le_integral_norm hpi).trans ?_
    refine (intervalIntegral.integral_mono_on hpi
      ((hcont_end.norm.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
      intervalIntegrable_const fun qy _ ↦ hbd_pt qx qy).trans_eq ?_
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    ring
  have houter_bd :
      ‖∫ qx in (-Real.pi)..Real.pi, ∫ qy in (-Real.pi)..Real.pi,
        Complex.exp (Complex.I *
          ((qx + η₁ * Complex.I) * (u.1 : ℂ) + (qy + η₂ * Complex.I) * (u.2 : ℂ))) *
          qwzTildePℂ (qx + η₁ * Complex.I) (qy + η₂ * Complex.I) a b‖ ≤
      (2 * Real.pi) ^ 2 * (6 * Real.exp (-latNorm u / 8)) := by
    refine (intervalIntegral.norm_integral_le_integral_norm hpi).trans ?_
    have hcont_outer : Continuous fun qx : ℝ ↦
        ‖∫ qy in (-Real.pi)..Real.pi,
          Complex.exp (Complex.I *
            ((qx + η₁ * Complex.I) * (u.1 : ℂ) + (qy + η₂ * Complex.I) * (u.2 : ℂ))) *
            qwzTildePℂ (qx + η₁ * Complex.I) (qy + η₂ * Complex.I) a b‖ :=
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        hcont_end (-Real.pi) Real.pi).norm
    refine (intervalIntegral.integral_mono_on hpi (hcont_outer.intervalIntegrable _ _)
      intervalIntegrable_const fun qx _ ↦ hinner_bd qx).trans_eq ?_
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [fourierKernel_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), hswap1, hshift1, hswap2, hshift2]
  calc (1 / (2 * Real.pi) ^ 2) *
        ‖∫ qx in (-Real.pi)..Real.pi, ∫ qy in (-Real.pi)..Real.pi,
          Complex.exp (Complex.I *
            ((qx + η₁ * Complex.I) * (u.1 : ℂ) + (qy + η₂ * Complex.I) * (u.2 : ℂ))) *
            qwzTildePℂ (qx + η₁ * Complex.I) (qy + η₂ * Complex.I) a b‖
      ≤ (1 / (2 * Real.pi) ^ 2) * ((2 * Real.pi) ^ 2 * (6 * Real.exp (-latNorm u / 8))) :=
        mul_le_mul_of_nonneg_left houter_bd (by positivity)
    _ = 6 * Real.exp (-latNorm u / 8) := by
        have h2pi : (2 * Real.pi) ^ 2 ≠ 0 := pow_ne_zero 2 Real.two_pi_pos.ne'
        field_simp [h2pi]

/-! ### Exported Bloch projector and real-space gapped projector -/

/-- `BlochProjector (Fin 2)` witness for the QWZ Chern insulator with `decayConst = 6`
and `corrLength = 8`. -/
def qwzBlochProjector : BlochProjector (Fin 2) where
  tildeP := qwzTildeP
  periodic_x := qwzTildeP_periodic_x
  periodic_y := qwzTildeP_periodic_y
  smooth := qwzTildeP_contDiff
  isIdempotent := qwzTildeP_isIdempotent
  isHermitian := qwzTildeP_isHermitian
  decayConst := 6
  corrLength := 8
  decayConst_pos := by norm_num
  corrLength_pos := by norm_num
  decay := qwz_fourierKernel_decay

@[simp]
theorem qwzBlochProjector_tildeP : qwzBlochProjector.tildeP = qwzTildeP := by
  rw [qwzBlochProjector]

@[simp]
theorem qwzBlochProjector_decayConst : qwzBlochProjector.decayConst = 6 := by
  rw [qwzBlochProjector]

@[simp]
theorem qwzBlochProjector_corrLength : qwzBlochProjector.corrLength = 8 := by
  rw [qwzBlochProjector]

/-- Real-space `GappedProjector (Fin 2)` for the two-band QWZ Chern insulator. -/
def qwzProjector : GappedProjector (Fin 2) :=
  qwzBlochProjector.toGappedProjector

theorem qwzProjector_def : qwzProjector = qwzBlochProjector.toGappedProjector := by
  rw [qwzProjector]

end Papers.arxiv_2211_04510
