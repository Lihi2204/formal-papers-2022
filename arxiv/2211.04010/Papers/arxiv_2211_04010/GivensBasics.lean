module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Weslley da Silva Pereira, Ali Lotfi, and Julien Langou, "Numerical analysis of Givens rotation",
arXiv:2211.04010 (v1), https://arxiv.org/abs/2211.04010. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.FloatingPoint.Gamma
public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact and Perturbed Givens Rotations (`arXiv:2211.04010v1`, Sections 1, 3.1, and 4.3)

Formalization of the algebraic and analytic properties of real and complex Givens rotations
from Sections 1, 3.1, and 4.3 of Weslley da Silva Pereira, Ali Lotfi, and Julien Langou,
*Numerical analysis of Givens rotation* (`arXiv:2211.04010v1`).

## Main declarations

- **Real Givens rotation formulas (Section 1.1)**:
  - `realGivensCos`, `realGivensSin`, `realGivensR`, `realGivensMatrix`: exact formulas
    $c = p f / \sqrt{f^2 + g^2}$, $s = p g / \sqrt{f^2 + g^2}$, $r = p \sqrt{f^2 + g^2}$ for
    $p \in \{-1, 1\}$.
  - `realGivensMatrix_mem_unitaryGroup`, `realGivensMatrix_mulVec`,
    `realGivensMatrix_neg_eq`, `realGivensMatrix_neg_mem_unitaryGroup`,
    `realGivensMatrix_neg_mulVec`: unitarity, annihilation of $g$, and sign ambiguity ($-Q$).
  - `realGivens_simple_c_error`, `realGivens_simple_s_error`, `realGivens_simple_r_error`:
    worst-case relative error bounds $\gamma_4$ for $\hat{c}, \hat{s}$ and $\gamma_3$ for $\hat{r}$
    using the simplest real algorithm.
- **Complex Givens rotation formulas (Sections 1 & 1.2)**:
  - `complexSign`, `complexGivensCos`, `complexGivensSin`, `complexGivensR`,
    `complexGivensMatrix`: canonical complex Givens rotation with real $c \ge 0$,
    $s = \mathrm{sign}(f) \overline{g} / \sqrt{|f|^2 + |g|^2}$, and
    $r = \mathrm{sign}(f) \sqrt{|f|^2 + |g|^2}$, plus boundary cases $f = 0$ and $g = 0$.
  - `complexGivensMatrix_mem_unitaryGroup`, `complexGivensMatrix_mulVec`,
    `infinite_complex_givens_of_zero_left`, `complexGivens_eq_realGivens_of_real`,
    `lapack39_real_ne_complex_of_neg`: exact unitarity, annihilation, non-uniqueness at
    $f = 0$, real-complex compatibility for $p = \mathrm{sign}(f)$ (LAPACK 3.10), and disagreement
    between LAPACK 3.9 ($p = +1$) and complex `clartg` when $f < 0$.
- **Perturbed $2 \times 2$ Givens rotations (Section 3.1 & Section 4.2)**:
  - `givens2x2`, `neg_givens2x2_eq`, `neg_givens2x2_mem_unitaryGroup`: the $2 \times 2$
    rotation matrix $\begin{bmatrix} c & s \\ -\overline{s} & c \end{bmatrix}$ for
    $c \in \mathbb{R}$, $s \in \mathbb{C}$, coinciding with `Matrix.givensMatrix 0 1 (c : ℂ) s`,
    and negation invariance.
  - `givens2x2_col_orthogonal`: exact column orthogonality $\hat{c} \hat{s} - \hat{s} \hat{c} = 0$.
  - `givens2x2_conjTranspose_mul_self`: $\hat{Q}^H \hat{Q} = \sigma^2 I_2$ where
    $\sigma = \sqrt{\hat{c}^2 + |\hat{s}|^2}$.
  - `givens2x2_eq_sigma_smul_unitary`: polar/SVD factorization $\hat{Q} = \sigma \tilde{Q}$ with
    $\tilde{Q} \in U(2)$ whenever $\sigma > 0$.
  - `givens2x2_sigma_error`, `exists_givens2x2_sigma_sub_one_not_le_neg_gamma`: singular-value
    bound $|\sigma - 1| \le \gamma_m$ under $m u \le 1/2$, together with the counterexample to the
    sign typo $\sigma - 1 \le -\gamma_m$ on line 353 of Section 3.1.
  - `givens2x2_backward_error_components`, `givens2x2_backward_error_norm`: componentwise and
    Euclidean backward error $\hat{Q}^H (\hat{r}, 0)^T - (f, g)^T$ bounded by
    $\gamma_{m + d} \|(f, g)\|_2$.
  - `prod_givens2x2_eq_prod_sigma_smul_unitary`, `frobeniusNorm_prod_givens2x2`: product of $M$
    finite-precision $2 \times 2$ rotations equals $(\prod_{i=1}^M \sigma_i) \tilde{Q}$ for a
    unitary $\tilde{Q}$ with Frobenius norm $\sqrt{2} \prod_{i=1}^M \sigma_i$.
- **Coordinate rotations in $3 \times 3$ matrices (Section 4.3)**:
  - `cyclicPlane3x3`, `givens3x3`, `iteratedGivens3x3`: cyclic $(1,2)$, $(2,3)$, $(1,3)$ planar
    rotations in $\mathbb{C}^{3 \times 3}$, non-orthogonality witness when $\sigma_i \ne 1$, and
    exact Frobenius-norm Taylor linearization `rpow_two_thirds_linearization` and quadratic error
    bound `rpow_two_thirds_linearization_error` around $x = 1$.

## Source correspondence

All references are to `main.tex` (`arXiv:2211.04010v1`):
- Section 1 (Introduction, lines 87–119): `neg_givens2x2_eq`, `neg_givens2x2_mem_unitaryGroup`,
  `infinite_complex_givens_of_zero_left`.
- Section 1.1 (`\label{eq:realGivensFormulas}`, lines 120–162): `realGivensCos`, `realGivensSin`,
  `realGivensR`, `realGivensMatrix`, `realGivensMatrix_neg_eq`,
  `realGivensMatrix_neg_mem_unitaryGroup`, `realGivensMatrix_neg_mulVec`,
  `lapack39_real_ne_complex_of_neg`, `realGivens_simple_c_error`, `realGivens_simple_s_error`,
  `realGivens_simple_r_error`.
- Section 1.2 (lines 163–179): `complexSign`, `complexGivensCos`, `complexGivensSin`,
  `complexGivensR`, `complexGivensMatrix`, `complexGivens_eq_realGivens_of_real`.
- Section 3.1 (lines 320–394): `givens2x2`, `givens2x2_col_orthogonal`,
  `givens2x2_conjTranspose_mul_self`, `givens2x2_eq_sigma_smul_unitary`,
  `givens2x2_sigma_error`, `exists_givens2x2_sigma_sub_one_not_le_neg_gamma`,
  `givens2x2_backward_error_components`, `givens2x2_backward_error_norm`,
  `prod_givens2x2_eq_prod_sigma_smul_unitary`.
- Section 4.2 (line 743): `frobeniusNorm_prod_givens2x2`.
- Section 4.3 (`\label{fig:estimateNormMat3x3}`, lines 768–796): `cyclicPlane3x3`, `givens3x3`,
  `iteratedGivens3x3`, `exists_iteratedGivens3x3_not_orthogonal`,
  `rpow_two_thirds_linearization`, `rpow_two_thirds_linearization_error`.
-/

public section

open Matrix FloatingPoint

namespace Papers.arxiv_2211_04010

/-! ### 2-by-2 Givens rotation matrix -/

section Givens2x2

/-- The $2 \times 2$ complex Givens-shaped matrix with real diagonal `c` and off-diagonal `s`:
`[[c, s], [-star s, c]]`. -/
def givens2x2 (c : ℝ) (s : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.givensMatrix (0 : Fin 2) 1 (c : ℂ) s

/-- Definitional expansion of `givens2x2`. -/
theorem givens2x2_def (c : ℝ) (s : ℂ) :
    givens2x2 c s = Matrix.givensMatrix (0 : Fin 2) 1 (c : ℂ) s := by rfl

@[simp, grind =] theorem givens2x2_apply_00 (c : ℝ) (s : ℂ) : givens2x2 c s 0 0 = (c : ℂ) := by
  simp [givens2x2_def]

@[simp, grind =] theorem givens2x2_apply_01 (c : ℝ) (s : ℂ) : givens2x2 c s 0 1 = s := by
  simp [givens2x2_def]

@[simp, grind =] theorem givens2x2_apply_10 (c : ℝ) (s : ℂ) :
    givens2x2 c s 1 0 = -star s := by
  simp [givens2x2_def]

@[simp, grind =] theorem givens2x2_apply_11 (c : ℝ) (s : ℂ) : givens2x2 c s 1 1 = (c : ℂ) := by
  simp [givens2x2_def]

/-- Exact singular value (column Euclidean norm) `σ = √(c^2 + ‖s‖^2)` of `givens2x2 c s`. -/
noncomputable def givensSigma (c : ℝ) (s : ℂ) : ℝ :=
  Real.sqrt (c ^ 2 + ‖s‖ ^ 2)

/-- Definitional expansion of `givensSigma`. -/
theorem givensSigma_def (c : ℝ) (s : ℂ) : givensSigma c s = Real.sqrt (c ^ 2 + ‖s‖ ^ 2) := by rfl

/-- `givensSigma c s ≥ 0`. -/
theorem givensSigma_nonneg (c : ℝ) (s : ℂ) : 0 ≤ givensSigma c s :=
  Real.sqrt_nonneg _

/-- `givensSigma c s ^ 2 = c ^ 2 + ‖s‖ ^ 2`. -/
@[simp, grind =] theorem givensSigma_sq (c : ℝ) (s : ℂ) :
    givensSigma c s ^ 2 = c ^ 2 + ‖s‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- **Orthogonality of columns** (Section 3.1): the two columns of any finite-precision Givens
matrix `givens2x2 c s` are always exactly orthogonal, i.e.,
`star (Q 0 0) * Q 0 1 + star (Q 1 0) * Q 1 1 = 0`. -/
theorem givens2x2_col_orthogonal (c : ℝ) (s : ℂ) :
    star (givens2x2 c s 0 0) * givens2x2 c s 0 1 +
      star (givens2x2 c s 1 0) * givens2x2 c s 1 1 = 0 := by
  simp only [givens2x2_apply_00, givens2x2_apply_01, givens2x2_apply_10, givens2x2_apply_11,
    Complex.star_def, Complex.conj_ofReal, map_neg, Complex.conj_conj]
  ring

/-- **Gram matrix identity** (Section 3.1):
`(givens2x2 c s)ᴴ * (givens2x2 c s) = (givensSigma c s ^ 2 : ℂ) • 1`. -/
theorem givens2x2_conjTranspose_mul_self (c : ℝ) (s : ℂ) :
    (givens2x2 c s)ᴴ * givens2x2 c s = ((givensSigma c s ^ 2 : ℝ) : ℂ) • (1 : Matrix _ _ ℂ) := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.one_apply, givensSigma_sq]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, conjTranspose_apply, givens2x2_apply_00,
      givens2x2_apply_01, givens2x2_apply_10, givens2x2_apply_11, ↓reduceIte, smul_eq_mul,
      mul_one, mul_zero, zero_ne_one, one_ne_zero, Complex.star_def, Complex.conj_ofReal,
      map_neg, Complex.conj_conj, neg_mul, mul_neg, neg_neg]
  · rw [Complex.mul_conj', Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_pow]
    ring
  · ring
  · ring
  · rw [Complex.conj_mul', Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_pow]
    ring

/-- **Polar / singular-value factorization** (Section 3.1): whenever `σ = givensSigma c s > 0`,
`givens2x2 c s = (σ : ℂ) • Q̃` where `Q̃ = givens2x2 (c / σ) (s / σ)` is unitary. -/
theorem givens2x2_eq_sigma_smul_unitary {c : ℝ} {s : ℂ} (hσ : 0 < givensSigma c s) :
    let σ := givensSigma c s
    let Qtilde := givens2x2 (c / σ) (s / (σ : ℂ))
    Qtilde ∈ unitaryGroup (Fin 2) ℂ ∧ givens2x2 c s = (σ : ℂ) • Qtilde := by
  dsimp only
  set σ := givensSigma c s
  have hσ_ne : σ ≠ 0 := hσ.ne'
  have hσC_ne : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ_ne
  constructor
  · rw [givens2x2_def]
    refine Matrix.givensMatrix_mem_unitaryGroup (by decide) ?_
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, norm_div, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hσ, div_pow, div_pow, ← add_div, ← givensSigma_sq,
      div_self (sq_pos_of_pos hσ).ne']
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [givens2x2_apply_00, givens2x2_apply_01, givens2x2_apply_10, givens2x2_apply_11,
        Complex.ofReal_div, mul_div_cancel₀ _ hσC_ne, Complex.conj_ofReal]

/-- **Product of multiple finite-precision $2 \times 2$ Givens rotations** (Section 3.1):
a product of $M$ rotations $\prod_{k=0}^{M-1} \hat{Q}_k$ factors as
$(\prod_{k=0}^{M-1} \sigma_k) \tilde{Q}$ for a unitary matrix $\tilde{Q} \in U(2)$. -/
theorem prod_givens2x2_eq_prod_sigma_smul_unitary {M : ℕ} (c : Fin M → ℝ) (s : Fin M → ℂ)
    (hσ : ∀ k, 0 < givensSigma (c k) (s k)) :
    ∃ Qtilde : Matrix (Fin 2) (Fin 2) ℂ,
      Qtilde ∈ unitaryGroup (Fin 2) ℂ ∧
        (List.ofFn fun k ↦ givens2x2 (c k) (s k)).prod =
          ((∏ k : Fin M, givensSigma (c k) (s k) : ℝ) : ℂ) • Qtilde := by
  induction M with
  | zero =>
    refine ⟨1, one_mem _, by simp⟩
  | succ m ih =>
    rcases ih (fun k ↦ c k.succ) (fun k ↦ s k.succ) (fun k ↦ hσ k.succ) with
      ⟨Qrest, hQrest_u, hQrest_eq⟩
    have h0 := givens2x2_eq_sigma_smul_unitary (hσ 0)
    refine ⟨givens2x2 (c 0 / givensSigma (c 0) (s 0))
        (s 0 / (givensSigma (c 0) (s 0) : ℂ)) * Qrest,
      mul_mem h0.1 hQrest_u, ?_⟩
    rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ, Complex.ofReal_mul, h0.2, hQrest_eq,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul]

/-- Frobenius norm squared of a $2 \times 2$ matrix. -/
noncomputable def frobeniusNorm (A : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  Real.sqrt (∑ i : Fin 2, ∑ j : Fin 2, ‖A i j‖ ^ 2)

/-- Definitional expansion of `frobeniusNorm`. -/
theorem frobeniusNorm_def (A : Matrix (Fin 2) (Fin 2) ℂ) :
    frobeniusNorm A = Real.sqrt (∑ i : Fin 2, ∑ j : Fin 2, ‖A i j‖ ^ 2) := by rfl

/-- Every unitary $2 \times 2$ complex matrix has Frobenius norm `√2`. -/
theorem frobeniusNorm_unitary {Q : Matrix (Fin 2) (Fin 2) ℂ} (hQ : Q ∈ unitaryGroup (Fin 2) ℂ) :
    frobeniusNorm Q = Real.sqrt 2 := by
  rw [frobeniusNorm_def]
  congr 1
  have hQ' : Qᴴ * Q = 1 := (Matrix.mem_unitaryGroup_iff').mp hQ
  have hdiag : ∀ j : Fin 2, ∑ i : Fin 2, ‖Q i j‖ ^ 2 = 1 := by
    intro j
    have hj := congr_fun (congr_fun hQ' j) j
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at hj
    have hC : ((∑ i : Fin 2, ‖Q i j‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [Complex.ofReal_sum]
      rw [← hj]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    exact Complex.ofReal_injective (by simpa using hC)
  rw [Finset.sum_comm]
  simp [hdiag]

/-- Scaling law for `frobeniusNorm`: for `α ≥ 0`,
`frobeniusNorm ((α : ℂ) • A) = α * frobeniusNorm A`. -/
theorem frobeniusNorm_smul_nonneg {α : ℝ} (hα : 0 ≤ α) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    frobeniusNorm ((α : ℂ) • A) = α * frobeniusNorm A := by
  rw [frobeniusNorm_def, frobeniusNorm_def]
  have hsum : ∑ i : Fin 2, ∑ j : Fin 2, ‖((α : ℂ) • A) i j‖ ^ 2 =
      α ^ 2 * ∑ i : Fin 2, ∑ j : Fin 2, ‖A i j‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs]
  rw [hsum, Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq hα]

/-- **Frobenius norm of a product of $M$ finite-precision rotations** (Section 4.2):
`‖∏_{k=0}^{M-1} Q_k‖_F = √2 * ∏_{k=0}^{M-1} σ_k`. -/
theorem frobeniusNorm_prod_givens2x2 {M : ℕ} (c : Fin M → ℝ) (s : Fin M → ℂ)
    (hσ : ∀ k, 0 < givensSigma (c k) (s k)) :
    frobeniusNorm (List.ofFn fun k ↦ givens2x2 (c k) (s k)).prod =
      Real.sqrt 2 * ∏ k : Fin M, givensSigma (c k) (s k) := by
  rcases prod_givens2x2_eq_prod_sigma_smul_unitary c s hσ with ⟨Qtilde, hQu, hprod⟩
  rw [hprod, frobeniusNorm_smul_nonneg (Finset.prod_nonneg fun k _ ↦ (hσ k).le),
    frobeniusNorm_unitary hQu, mul_comm]

/-- **Singular-value error bound** (Section 3.1): if `c^2 + ‖s‖^2 = 1`, `c_hat = c * (1 + θ_a)`,
`s_hat = s * (1 + θ_b)` with `|θ_a| ≤ γ_a`, `|θ_b| ≤ γ_b`, `m = max a b`, `0 ≤ u`, and
`m * u ≤ 1 / 2`, then `|givensSigma c_hat s_hat - 1| ≤ γ_m(u)`. -/
theorem givens2x2_sigma_error {u c c_hat θa θb : ℝ} {s s_hat : ℂ} {a b : ℕ}
    (hu : 0 ≤ u) (hmu : ((max a b : ℕ) : ℝ) * u ≤ 1 / 2)
    (hcs : c ^ 2 + ‖s‖ ^ 2 = 1)
    (hc : c_hat = c * (1 + θa)) (hs : s_hat = s * ((1 + θb : ℝ) : ℂ))
    (ha : |θa| ≤ highamGamma u a) (hb : |θb| ≤ highamGamma u b) :
    |givensSigma c_hat s_hat - 1| ≤ highamGamma u ((max a b : ℕ) : ℝ) := by
  set m := max a b
  have hmu_lt : (m : ℝ) * u < 1 := by linarith
  have hga : highamGamma u a ≤ highamGamma u m :=
    highamGamma_mono hu (by exact_mod_cast le_max_left a b) hmu_lt
  have hgb : highamGamma u b ≤ highamGamma u m :=
    highamGamma_mono hu (by exact_mod_cast le_max_right a b) hmu_lt
  have ha' : |θa| ≤ highamGamma u m := le_trans ha hga
  have hb' : |θb| ≤ highamGamma u m := le_trans hb hgb
  have hgm_le1 : highamGamma u m ≤ 1 := highamGamma_le_one hmu
  have hgm_nn : 0 ≤ highamGamma u m := highamGamma_nonneg (by positivity) hmu_lt
  have h1m_nn : 0 ≤ 1 - highamGamma u m := by linarith
  have h1a_lo : 1 - highamGamma u m ≤ 1 + θa := by linarith [(abs_le.mp ha').1]
  have h1a_hi : 1 + θa ≤ 1 + highamGamma u m := by linarith [(abs_le.mp ha').2]
  have h1b_lo : 1 - highamGamma u m ≤ 1 + θb := by linarith [(abs_le.mp hb').1]
  have h1b_hi : 1 + θb ≤ 1 + highamGamma u m := by linarith [(abs_le.mp hb').2]
  have hsq_eq : c_hat ^ 2 + ‖s_hat‖ ^ 2 =
      c ^ 2 * (1 + θa) ^ 2 + ‖s‖ ^ 2 * (1 + θb) ^ 2 := by
    rw [hc, hs, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs]
  have hsq_hi : c_hat ^ 2 + ‖s_hat‖ ^ 2 ≤ (1 + highamGamma u m) ^ 2 := by
    rw [hsq_eq]
    have ha2 : (1 + θa) ^ 2 ≤ (1 + highamGamma u m) ^ 2 :=
      pow_le_pow_left₀ (le_trans h1m_nn h1a_lo) h1a_hi 2
    have hb2 : (1 + θb) ^ 2 ≤ (1 + highamGamma u m) ^ 2 :=
      pow_le_pow_left₀ (le_trans h1m_nn h1b_lo) h1b_hi 2
    have h1 : c ^ 2 * (1 + θa) ^ 2 ≤ c ^ 2 * (1 + highamGamma u m) ^ 2 :=
      mul_le_mul_of_nonneg_left ha2 (sq_nonneg c)
    have h2 : ‖s‖ ^ 2 * (1 + θb) ^ 2 ≤ ‖s‖ ^ 2 * (1 + highamGamma u m) ^ 2 :=
      mul_le_mul_of_nonneg_left hb2 (sq_nonneg ‖s‖)
    nlinarith
  have hsq_lo : (1 - highamGamma u m) ^ 2 ≤ c_hat ^ 2 + ‖s_hat‖ ^ 2 := by
    rw [hsq_eq]
    have ha2 : (1 - highamGamma u m) ^ 2 ≤ (1 + θa) ^ 2 :=
      pow_le_pow_left₀ h1m_nn h1a_lo 2
    have hb2 : (1 - highamGamma u m) ^ 2 ≤ (1 + θb) ^ 2 :=
      pow_le_pow_left₀ h1m_nn h1b_lo 2
    have h1 : c ^ 2 * (1 - highamGamma u m) ^ 2 ≤ c ^ 2 * (1 + θa) ^ 2 :=
      mul_le_mul_of_nonneg_left ha2 (sq_nonneg c)
    have h2 : ‖s‖ ^ 2 * (1 - highamGamma u m) ^ 2 ≤ ‖s‖ ^ 2 * (1 + θb) ^ 2 :=
      mul_le_mul_of_nonneg_left hb2 (sq_nonneg ‖s‖)
    nlinarith
  have hhi : givensSigma c_hat s_hat ≤ 1 + highamGamma u m := by
    rw [givensSigma_def, ← Real.sqrt_sq (by linarith : 0 ≤ 1 + highamGamma u m)]
    exact Real.sqrt_le_sqrt hsq_hi
  have hlo : 1 - highamGamma u m ≤ givensSigma c_hat s_hat := by
    rw [givensSigma_def, ← Real.sqrt_sq h1m_nn]
    exact Real.sqrt_le_sqrt hsq_lo
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- **Counterexample to the reversed inequality sign in Section 3.1, line 353**:
for IEEE-754 single-precision `u = 2^-24`, unitary parameters `c = 1/√2, s = 1/√2` (from
`f = g = 1`), and `a = b = 1` with `c_hat = c`, `s_hat = s`, we have `σ = 1 ≥ 1 - γ_1`, yet
`σ - 1 = 0 > -γ_1`, disproving the implication `σ ≥ 1 - γ_m → σ - 1 ≤ -γ_m`. -/
theorem exists_givens2x2_sigma_sub_one_not_le_neg_gamma :
    ∃ (u c c_hat θa θb : ℝ) (s s_hat : ℂ) (a b : ℕ),
      0 < u ∧ ((max a b : ℕ) : ℝ) * u ≤ 1 / 2 ∧
      c ^ 2 + ‖s‖ ^ 2 = 1 ∧
      c_hat = c * (1 + θa) ∧ s_hat = s * ((1 + θb : ℝ) : ℂ) ∧
      |θa| ≤ highamGamma u a ∧ |θb| ≤ highamGamma u b ∧
      1 - highamGamma u (max a b : ℕ) ≤ givensSigma c_hat s_hat ∧
      ¬ (givensSigma c_hat s_hat - 1 ≤ -highamGamma u (max a b : ℕ)) := by
  let u : ℝ := 1 / 2 ^ 24
  let c : ℝ := 1 / Real.sqrt 2
  let s : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
  have hcs : c ^ 2 + ‖s‖ ^ 2 = 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp only [c, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hσ : givensSigma c s = 1 := by simp [givensSigma_def, hcs]
  have hg : 0 < highamGamma u 1 :=
    highamGamma_pos (u := u) (x := 1) (by norm_num [u]) (by norm_num [u])
  refine ⟨u, c, c, 0, 0, s, s, 1, 1, by norm_num [u], by norm_num [u], hcs, by simp, by simp,
    by simpa using hg.le, by simpa using hg.le, ?_, ?_⟩
  · simp only [max_self, Nat.cast_one, hσ]
    linarith
  · simp only [max_self, Nat.cast_one, hσ]
    linarith

/-- Negating a `2 × 2` Givens matrix negates its parameters `(c, s)` (Section 1):
`-givens2x2 c s = givens2x2 (-c) (-s)`. -/
theorem neg_givens2x2_eq (c : ℝ) (s : ℂ) :
    -givens2x2 c s = givens2x2 (-c) (-s) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [givens2x2_apply_00, givens2x2_apply_01, givens2x2_apply_10, givens2x2_apply_11]

/-- If `Q = givens2x2 c s` is unitary, then `-Q` is also unitary (Section 1). -/
theorem neg_givens2x2_mem_unitaryGroup {c : ℝ} {s : ℂ}
    (hQ : givens2x2 c s ∈ unitaryGroup (Fin 2) ℂ) :
    -givens2x2 c s ∈ unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff'] at hQ ⊢
  simpa [Matrix.conjTranspose_neg] using hQ

/-- **Componentwise backward error identity** (Section 3.1): if `c * r = f`, `star s * r = g`,
`c_hat = c * (1 + θ_a)`, `s_hat = s * (1 + θ_b)`, `r_hat = r * (1 + θ_d)`, then
`Q_hatᴴ *ᵥ ![r_hat, 0] = ![((1 + θ_a) * (1 + θ_d)) * f, ((1 + θ_b) * (1 + θ_d)) * g]`. -/
theorem givens2x2_backward_error_components {c c_hat θa θb θd : ℝ} {f g s s_hat r r_hat : ℂ}
    (hcr : (c : ℂ) * r = f) (hsr : star s * r = g)
    (hc : c_hat = c * (1 + θa)) (hs : s_hat = s * ((1 + θb : ℝ) : ℂ))
    (hr : r_hat = r * ((1 + θd : ℝ) : ℂ)) :
    let v := (givens2x2 c_hat s_hat)ᴴ *ᵥ ![r_hat, 0]
    v 0 = (((1 + θa) * (1 + θd) : ℝ) : ℂ) * f ∧
      v 1 = (((1 + θb) * (1 + θd) : ℝ) : ℂ) * g := by
  dsimp only
  constructor
  · simp only [mulVec, dotProduct, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      givens2x2_apply_00, givens2x2_apply_10, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_zero, add_zero, Complex.star_def, Complex.conj_ofReal, hc, hr]
    rw [← hcr]; push_cast; ring
  · simp only [mulVec, dotProduct, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      givens2x2_apply_01, givens2x2_apply_11, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_zero, add_zero, hs, hr]
    rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, ← hsr]
    push_cast; ring

/-- **Backward error bound** (Section 3.1): if `c * r = f`, `star s * r = g`,
`c_hat = c * (1 + θ_a)`, `s_hat = s * (1 + θ_b)`, `r_hat = r * (1 + θ_d)` with
`|θ_a| ≤ γ_a`, `|θ_b| ≤ γ_b`, `|θ_d| ≤ γ_d`, `m = max a b`, `0 ≤ u`, and `(m + d) * u < 1`,
then the Euclidean backward error `‖Q_hatᴴ *ᵥ ![r_hat, 0] - ![f, g]‖₂` is at most
`γ_{m+d}(u) * √(‖f‖^2 + ‖g‖^2)`. -/
theorem givens2x2_backward_error_norm {u c c_hat θa θb θd : ℝ} {f g s s_hat r r_hat : ℂ}
    {a b d : ℕ} (hu : 0 ≤ u) (hmd : (((max a b + d : ℕ) : ℝ)) * u < 1)
    (hcr : (c : ℂ) * r = f) (hsr : star s * r = g)
    (hc : c_hat = c * (1 + θa)) (hs : s_hat = s * ((1 + θb : ℝ) : ℂ))
    (hr : r_hat = r * ((1 + θd : ℝ) : ℂ))
    (ha : |θa| ≤ highamGamma u a) (hb : |θb| ≤ highamGamma u b) (hd : |θd| ≤ highamGamma u d) :
    let v := (givens2x2 c_hat s_hat)ᴴ *ᵥ ![r_hat, 0]
    Real.sqrt (‖v 0 - f‖ ^ 2 + ‖v 1 - g‖ ^ 2) ≤
      highamGamma u (max a b + d : ℕ) * Real.sqrt (‖f‖ ^ 2 + ‖g‖ ^ 2) := by
  dsimp only
  set m := max a b
  have hmd' : ((m : ℝ) + (d : ℝ)) * u < 1 := by exact_mod_cast hmd
  have hm_lt : (m : ℝ) * u < 1 := by nlinarith [Nat.cast_nonneg (α := ℝ) d]
  have hd_lt : (d : ℝ) * u < 1 := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have hga : highamGamma u a ≤ highamGamma u m :=
    highamGamma_mono hu (by exact_mod_cast le_max_left a b) hm_lt
  have hgb : highamGamma u b ≤ highamGamma u m :=
    highamGamma_mono hu (by exact_mod_cast le_max_right a b) hm_lt
  have ha' : |θa| ≤ highamGamma u m := le_trans ha hga
  have hb' : |θb| ≤ highamGamma u m := le_trans hb hgb
  have hcomb := highamGamma_add_le hu (Nat.cast_nonneg m) (Nat.cast_nonneg d) hmd'
  have hcomb' : highamGamma u m + highamGamma u d + highamGamma u m * highamGamma u d ≤
      highamGamma u (m + d : ℕ) := by
    simpa [Nat.cast_add] using hcomb
  have hprod_bound : ∀ {θ₁ θ₂ : ℝ}, |θ₁| ≤ highamGamma u m → |θ₂| ≤ highamGamma u d →
      |(1 + θ₁) * (1 + θ₂) - 1| ≤ highamGamma u (m + d : ℕ) := by
    intro θ₁ θ₂ h1 h2
    have hid : (1 + θ₁) * (1 + θ₂) - 1 = θ₁ + θ₂ + θ₁ * θ₂ := by ring
    rw [hid]
    calc |θ₁ + θ₂ + θ₁ * θ₂|
        ≤ |θ₁ + θ₂| + |θ₁ * θ₂| := abs_add_le _ _
      _ ≤ |θ₁| + |θ₂| + |θ₁| * |θ₂| := by
          rw [abs_mul]; linarith [abs_add_le θ₁ θ₂]
      _ ≤ highamGamma u m + highamGamma u d + highamGamma u m * highamGamma u d := by
          have hmul : |θ₁| * |θ₂| ≤ highamGamma u m * highamGamma u d :=
            mul_le_mul h1 h2 (abs_nonneg _) (highamGamma_nonneg (by positivity) hm_lt)
          linarith
      _ ≤ highamGamma u (m + d : ℕ) := hcomb'
  have hcomp := givens2x2_backward_error_components hcr hsr hc hs hr
  have hv0 : ((givens2x2 c_hat s_hat)ᴴ *ᵥ ![r_hat, 0]) 0 - f =
      (((1 + θa) * (1 + θd) - 1 : ℝ) : ℂ) * f := by
    rw [hcomp.1]; push_cast; ring
  have hv1 : ((givens2x2 c_hat s_hat)ᴴ *ᵥ ![r_hat, 0]) 1 - g =
      (((1 + θb) * (1 + θd) - 1 : ℝ) : ℂ) * g := by
    rw [hcomp.2]; push_cast; ring
  rw [hv0, hv1, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, mul_pow, mul_pow]
  have hgmd_nn : 0 ≤ highamGamma u (m + d : ℕ) := highamGamma_nonneg (by positivity) hmd
  have h1sq : |(1 + θa) * (1 + θd) - 1| ^ 2 ≤ highamGamma u (m + d : ℕ) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) (hprod_bound ha' hd) 2
  have h2sq : |(1 + θb) * (1 + θd) - 1| ^ 2 ≤ highamGamma u (m + d : ℕ) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) (hprod_bound hb' hd) 2
  have hsum : |(1 + θa) * (1 + θd) - 1| ^ 2 * ‖f‖ ^ 2 +
      |(1 + θb) * (1 + θd) - 1| ^ 2 * ‖g‖ ^ 2 ≤
      highamGamma u (m + d : ℕ) ^ 2 * (‖f‖ ^ 2 + ‖g‖ ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_right h1sq (sq_nonneg ‖f‖)
    have h2 := mul_le_mul_of_nonneg_right h2sq (sq_nonneg ‖g‖)
    linarith
  calc Real.sqrt (|(1 + θa) * (1 + θd) - 1| ^ 2 * ‖f‖ ^ 2 +
          |(1 + θb) * (1 + θd) - 1| ^ 2 * ‖g‖ ^ 2)
      ≤ Real.sqrt (highamGamma u (m + d : ℕ) ^ 2 * (‖f‖ ^ 2 + ‖g‖ ^ 2)) :=
        Real.sqrt_le_sqrt hsum
    _ = highamGamma u (m + d : ℕ) * Real.sqrt (‖f‖ ^ 2 + ‖g‖ ^ 2) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hgmd_nn]

end Givens2x2

/-! ### Exact real Givens rotations and Section 1.1 error analysis -/

section RealGivens

/-- Exact real Givens cosine `c = p * f / √(f^2 + g^2)` with sign choice `p` (Section 1.1). -/
noncomputable def realGivensCos (p f g : ℝ) : ℝ :=
  p * (f / Real.sqrt (f ^ 2 + g ^ 2))

/-- Exact real Givens sine `s = p * g / √(f^2 + g^2)` with sign choice `p` (Section 1.1). -/
noncomputable def realGivensSin (p f g : ℝ) : ℝ :=
  p * (g / Real.sqrt (f ^ 2 + g ^ 2))

/-- Exact real Givens radius `r = p * √(f^2 + g^2)` with sign choice `p` (Section 1.1). -/
noncomputable def realGivensR (p f g : ℝ) : ℝ :=
  p * Real.sqrt (f ^ 2 + g ^ 2)

/-- Definitional expansion of `realGivensCos`. -/
theorem realGivensCos_def (p f g : ℝ) :
    realGivensCos p f g = p * (f / Real.sqrt (f ^ 2 + g ^ 2)) := by rfl

/-- Definitional expansion of `realGivensSin`. -/
theorem realGivensSin_def (p f g : ℝ) :
    realGivensSin p f g = p * (g / Real.sqrt (f ^ 2 + g ^ 2)) := by rfl

/-- Definitional expansion of `realGivensR`. -/
theorem realGivensR_def (p f g : ℝ) :
    realGivensR p f g = p * Real.sqrt (f ^ 2 + g ^ 2) := by rfl

/-- Real $2 \times 2$ Givens matrix `[[c, s], [-s, c]]` for sign `p` and pair `(f, g)`. -/
noncomputable def realGivensMatrix (p f g : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.givensMatrix (0 : Fin 2) 1 (realGivensCos p f g) (realGivensSin p f g)

/-- Definitional expansion of `realGivensMatrix`. -/
theorem realGivensMatrix_def (p f g : ℝ) :
    realGivensMatrix p f g =
      Matrix.givensMatrix (0 : Fin 2) 1 (realGivensCos p f g) (realGivensSin p f g) := by rfl

/-- For `p^2 = 1` and `(f, g) ≠ (0, 0)`,
`realGivensCos p f g ^ 2 + realGivensSin p f g ^ 2 = 1`. -/
theorem realGivensCos_sq_add_sin_sq {p f g : ℝ} (hp : p ^ 2 = 1) (hfg : f ≠ 0 ∨ g ≠ 0) :
    realGivensCos p f g ^ 2 + realGivensSin p f g ^ 2 = 1 := by
  have hpos : 0 < f ^ 2 + g ^ 2 := by
    rcases hfg with hf | hg
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hf) (sq_nonneg g)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg f) (sq_pos_of_ne_zero hg)
  rw [realGivensCos_def, realGivensSin_def, mul_pow, mul_pow, hp, one_mul, one_mul,
    div_pow, div_pow, ← add_div, Real.sq_sqrt hpos.le, div_self hpos.ne']

/-- For `p^2 = 1` and `(f, g) ≠ (0, 0)`, `realGivensMatrix p f g` is orthogonal
(unitary over `ℝ`). -/
theorem realGivensMatrix_mem_unitaryGroup {p f g : ℝ} (hp : p ^ 2 = 1) (hfg : f ≠ 0 ∨ g ≠ 0) :
    realGivensMatrix p f g ∈ unitaryGroup (Fin 2) ℝ := by
  rw [realGivensMatrix_def]
  refine Matrix.givensMatrix_mem_unitaryGroup (by decide) ?_
  simpa [Real.norm_eq_abs, sq_abs] using realGivensCos_sq_add_sin_sq hp hfg

/-- For `(f, g) ≠ (0, 0)`, `realGivensMatrix p f g *ᵥ ![f, g] = ![r, 0]`. -/
theorem realGivensMatrix_mulVec {p f g : ℝ} (hfg : f ≠ 0 ∨ g ≠ 0) :
    realGivensMatrix p f g *ᵥ ![f, g] = ![realGivensR p f g, 0] := by
  have hpos : 0 < f ^ 2 + g ^ 2 := by
    rcases hfg with hf | hg
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hf) (sq_nonneg g)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg f) (sq_pos_of_ne_zero hg)
  have hsqrt_pos : 0 < Real.sqrt (f ^ 2 + g ^ 2) := Real.sqrt_pos.mpr hpos
  have hsq : Real.sqrt (f ^ 2 + g ^ 2) ^ 2 = f ^ 2 + g ^ 2 := Real.sq_sqrt hpos.le
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  ext i
  fin_cases i
  · simp only [mulVec, dotProduct, Fin.sum_univ_two, Fin.zero_eta, Fin.isValue,
      realGivensMatrix_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      realGivensCos_def, realGivensSin_def, realGivensR_def]
    rw [Matrix.givensMatrix_apply_pp, Matrix.givensMatrix_apply_pq h01]
    field_simp [hsqrt_pos.ne']
    rw [hsq]
  · simp only [mulVec, dotProduct, Fin.sum_univ_two, Fin.mk_one, Fin.isValue,
      realGivensMatrix_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      realGivensCos_def, realGivensSin_def]
    rw [Matrix.givensMatrix_apply_qp h01, Matrix.givensMatrix_apply_qq h01, star_trivial,
      star_trivial]
    ring

/-- Negating a real Givens rotation negates its sign choice `p` (Section 1):
`-realGivensMatrix p f g = realGivensMatrix (-p) f g`. -/
theorem realGivensMatrix_neg_eq (p f g : ℝ) :
    -realGivensMatrix p f g = realGivensMatrix (-p) f g := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.neg_apply, realGivensMatrix_def, Fin.zero_eta, Fin.mk_one, Fin.isValue]
  · rw [Matrix.givensMatrix_apply_pp, Matrix.givensMatrix_apply_pp, realGivensCos_def,
      realGivensCos_def]
    ring
  · rw [Matrix.givensMatrix_apply_pq h01, Matrix.givensMatrix_apply_pq h01, realGivensSin_def,
      realGivensSin_def]
    ring
  · rw [Matrix.givensMatrix_apply_qp h01, Matrix.givensMatrix_apply_qp h01, star_trivial,
      star_trivial, realGivensSin_def, realGivensSin_def]
    ring
  · rw [Matrix.givensMatrix_apply_qq h01, Matrix.givensMatrix_apply_qq h01, star_trivial,
      star_trivial, realGivensCos_def, realGivensCos_def]
    ring

/-- Sign ambiguity (Section 1): if `Q = realGivensMatrix p f g` is a real Givens rotation with
`p^2 = 1` and `(f, g) ≠ (0, 0)`, then `-Q` is also orthogonal (`∈ unitaryGroup (Fin 2) ℝ`). -/
theorem realGivensMatrix_neg_mem_unitaryGroup {p f g : ℝ} (hp : p ^ 2 = 1)
    (hfg : f ≠ 0 ∨ g ≠ 0) :
    -realGivensMatrix p f g ∈ unitaryGroup (Fin 2) ℝ := by
  rw [realGivensMatrix_neg_eq]
  exact realGivensMatrix_mem_unitaryGroup (by rw [neg_sq]; exact hp) hfg

/-- Action of `-realGivensMatrix p f g` on `![f, g]` yields `![-realGivensR p f g, 0]`. -/
theorem realGivensMatrix_neg_mulVec {p f g : ℝ} (hfg : f ≠ 0 ∨ g ≠ 0) :
    (-realGivensMatrix p f g) *ᵥ ![f, g] = ![-realGivensR p f g, 0] := by
  rw [realGivensMatrix_neg_eq, realGivensMatrix_mulVec hfg, realGivensR_def, realGivensR_def,
    neg_mul]

/-- **Simplest real Givens algorithm error bound for `c`** (Section 1.1):
if `c_hat = f / (√((f^2*(1+δ₁) + g^2*(1+δ₂))*(1+δ₃)) * (1+δ₄)) * (1+δ₅)` with `|δ_i| ≤ u`,
`0 ≤ u`, `6 * u ≤ 1 / 2`, and `(3 - 12 * u) * 16 * u ≤ 2`, then
`c_hat = realGivensCos 1 f g * (1 + θ)` with `|θ| ≤ γ_4(u)`. -/
theorem realGivens_simple_c_error {u f g δ₁ δ₂ δ₃ δ₄ δ₅ : ℝ}
    (hu : 0 ≤ u) (hu6 : 6 * u ≤ 1 / 2)
    (hcond : (3 - 12 * u) * 16 * u ≤ 2)
    (hfg : f ≠ 0 ∨ g ≠ 0)
    (h1 : |δ₁| ≤ u) (h2 : |δ₂| ≤ u) (h3 : |δ₃| ≤ u) (h4 : |δ₄| ≤ u) (h5 : |δ₅| ≤ u) :
    let c_hat := f / (Real.sqrt ((f ^ 2 * (1 + δ₁) + g ^ 2 * (1 + δ₂)) * (1 + δ₃)) * (1 + δ₄)) *
      (1 + δ₅)
    ∃ θ : ℝ, |θ| ≤ highamGamma u 4 ∧ c_hat = realGivensCos 1 f g * (1 + θ) := by
  dsimp only
  have hfg_pos : 0 < f ^ 2 + g ^ 2 := by
    rcases hfg with hf | hg
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hf) (sq_nonneg g)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg f) (sq_pos_of_ne_zero hg)
  have hu1 : u < 1 := by linarith
  set δ₆ : ℝ := (f ^ 2 * δ₁ + g ^ 2 * δ₂) / (f ^ 2 + g ^ 2)
  have h6 : |δ₆| ≤ u := by
    rw [abs_div, abs_of_pos hfg_pos, div_le_iff₀ hfg_pos]
    calc |f ^ 2 * δ₁ + g ^ 2 * δ₂|
        ≤ |f ^ 2 * δ₁| + |g ^ 2 * δ₂| := abs_add_le _ _
      _ = f ^ 2 * |δ₁| + g ^ 2 * |δ₂| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg f), abs_of_nonneg (sq_nonneg g)]
      _ ≤ f ^ 2 * u + g ^ 2 * u := by
          have := mul_le_mul_of_nonneg_left h1 (sq_nonneg f)
          have := mul_le_mul_of_nonneg_left h2 (sq_nonneg g)
          linarith
      _ = u * (f ^ 2 + g ^ 2) := by ring
  have hsum_eq : f ^ 2 * (1 + δ₁) + g ^ 2 * (1 + δ₂) = (f ^ 2 + g ^ 2) * (1 + δ₆) := by
    have : δ₆ * (f ^ 2 + g ^ 2) = f ^ 2 * δ₁ + g ^ 2 * δ₂ :=
      div_mul_cancel₀ _ hfg_pos.ne'
    linarith
  have hp3 : 0 < 1 + δ₃ := by linarith [(abs_le.mp h3).1]
  have hp4 : 0 < 1 + δ₄ := by linarith [(abs_le.mp h4).1]
  have hp5 : 0 < 1 + δ₅ := by linarith [(abs_le.mp h5).1]
  have hp6 : 0 < 1 + δ₆ := by linarith [(abs_le.mp h6).1]
  set ratio : ℝ := (1 + δ₅) ^ 2 / ((1 + δ₆) * (1 + δ₃) * (1 + δ₄) ^ 2)
  have htheta6 : IsThetaProd u 6 (ratio - 1) := by
    have ha := (isThetaProd_of_abs_le h5).mul (isThetaProd_of_abs_le h5)
    have hb := (isThetaProd_of_abs_le h6).mul (isThetaProd_of_abs_le h3)
    have hc := (isThetaProd_of_abs_le h4).mul (isThetaProd_of_abs_le h4)
    have hden := hb.mul hc
    have hdiv := ha.div hden
    convert hdiv using 2
    simp only [ratio]
    ring
  refine ⟨Real.sqrt ratio - 1, ?_, ?_⟩
  · have hbound := abs_sqrt_one_add_sub_one_le_highamGamma_half_succ
      (u := u) (n := 6) (θ := Real.sqrt ratio - 1) (θn := ratio - 1)
      hu (by simpa using hu6) (by norm_num; linarith)
      (by norm_num; linarith) htheta6 (by simp only [add_sub_cancel])
    simpa using hbound
  · rw [realGivensCos_def, one_mul, add_sub_cancel, hsum_eq, mul_assoc,
      Real.sqrt_mul hfg_pos.le]
    have hsqrt_ratio : Real.sqrt ratio =
        (1 + δ₅) / (Real.sqrt ((1 + δ₆) * (1 + δ₃)) * (1 + δ₄)) := by
      simp only [ratio]
      rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hp5.le,
        Real.sqrt_mul (by positivity), Real.sqrt_sq hp4.le]
    rw [hsqrt_ratio]
    have h1 : Real.sqrt (f ^ 2 + g ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hfg_pos).ne'
    have h2 : Real.sqrt ((1 + δ₆) * (1 + δ₃)) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hp6 hp3)).ne'
    field_simp [h1, h2, hp4.ne']

/-- **Simplest real Givens algorithm error bound for `s`** (Section 1.1):
symmetric to `realGivens_simple_c_error`, giving `|θ| ≤ γ_4(u)`. -/
theorem realGivens_simple_s_error {u f g δ₁ δ₂ δ₃ δ₄ δ₅ : ℝ}
    (hu : 0 ≤ u) (hu6 : 6 * u ≤ 1 / 2)
    (hcond : (3 - 12 * u) * 16 * u ≤ 2)
    (hfg : f ≠ 0 ∨ g ≠ 0)
    (h1 : |δ₁| ≤ u) (h2 : |δ₂| ≤ u) (h3 : |δ₃| ≤ u) (h4 : |δ₄| ≤ u) (h5 : |δ₅| ≤ u) :
    let s_hat := g / (Real.sqrt ((f ^ 2 * (1 + δ₁) + g ^ 2 * (1 + δ₂)) * (1 + δ₃)) * (1 + δ₄)) *
      (1 + δ₅)
    ∃ θ : ℝ, |θ| ≤ highamGamma u 4 ∧ s_hat = realGivensSin 1 f g * (1 + θ) := by
  have h := realGivens_simple_c_error (f := g) (g := f) (δ₁ := δ₂) (δ₂ := δ₁)
    hu hu6 hcond hfg.symm h2 h1 h3 h4 h5
  rcases h with ⟨θ, hθ, heq⟩
  refine ⟨θ, hθ, ?_⟩
  rw [realGivensSin_def, add_comm (f ^ 2)]
  rw [add_comm (f ^ 2 * (1 + δ₁))]
  simpa [realGivensCos_def] using heq

/-- **Simplest real Givens algorithm error bound for `r`** (Section 1.1):
`r_hat = √((f^2*(1+δ₁) + g^2*(1+δ₂))*(1+δ₃)) * (1+δ₄) = realGivensR 1 f g * (1 + θ)`
with `|θ| ≤ γ_3(u)`. -/
theorem realGivens_simple_r_error {u f g δ₁ δ₂ δ₃ δ₄ : ℝ}
    (hu : 0 ≤ u) (hu4 : 4 * u ≤ 1 / 2)
    (hcond : (3 - 8 * u) * 9 * u ≤ 2)
    (hfg : f ≠ 0 ∨ g ≠ 0)
    (h1 : |δ₁| ≤ u) (h2 : |δ₂| ≤ u) (h3 : |δ₃| ≤ u) (h4 : |δ₄| ≤ u) :
    let r_hat := Real.sqrt ((f ^ 2 * (1 + δ₁) + g ^ 2 * (1 + δ₂)) * (1 + δ₃)) * (1 + δ₄)
    ∃ θ : ℝ, |θ| ≤ highamGamma u 3 ∧ r_hat = realGivensR 1 f g * (1 + θ) := by
  dsimp only
  have hfg_pos : 0 < f ^ 2 + g ^ 2 := by
    rcases hfg with hf | hg
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hf) (sq_nonneg g)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg f) (sq_pos_of_ne_zero hg)
  set δ₆ : ℝ := (f ^ 2 * δ₁ + g ^ 2 * δ₂) / (f ^ 2 + g ^ 2)
  have h6 : |δ₆| ≤ u := by
    rw [abs_div, abs_of_pos hfg_pos, div_le_iff₀ hfg_pos]
    calc |f ^ 2 * δ₁ + g ^ 2 * δ₂|
        ≤ |f ^ 2 * δ₁| + |g ^ 2 * δ₂| := abs_add_le _ _
      _ = f ^ 2 * |δ₁| + g ^ 2 * |δ₂| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg f), abs_of_nonneg (sq_nonneg g)]
      _ ≤ f ^ 2 * u + g ^ 2 * u := by
          have := mul_le_mul_of_nonneg_left h1 (sq_nonneg f)
          have := mul_le_mul_of_nonneg_left h2 (sq_nonneg g)
          linarith
      _ = u * (f ^ 2 + g ^ 2) := by ring
  have hsum_eq : f ^ 2 * (1 + δ₁) + g ^ 2 * (1 + δ₂) = (f ^ 2 + g ^ 2) * (1 + δ₆) := by
    have : δ₆ * (f ^ 2 + g ^ 2) = f ^ 2 * δ₁ + g ^ 2 * δ₂ :=
      div_mul_cancel₀ _ hfg_pos.ne'
    linarith
  have hp3 : 0 < 1 + δ₃ := by linarith [(abs_le.mp h3).1]
  have hp4 : 0 < 1 + δ₄ := by linarith [(abs_le.mp h4).1]
  have hp6 : 0 < 1 + δ₆ := by linarith [(abs_le.mp h6).1]
  set prod4 : ℝ := (1 + δ₆) * (1 + δ₃) * (1 + δ₄) ^ 2
  have htheta4 : IsThetaProd u 4 (prod4 - 1) := by
    have ha := (isThetaProd_of_abs_le h6).mul (isThetaProd_of_abs_le h3)
    have hb := (isThetaProd_of_abs_le h4).mul (isThetaProd_of_abs_le h4)
    have hmul := ha.mul hb
    convert hmul using 2
    simp only [prod4]
    ring
  refine ⟨Real.sqrt prod4 - 1, ?_, ?_⟩
  · have hbound := abs_sqrt_one_add_sub_one_le_highamGamma_half_succ
      (u := u) (n := 4) (θ := Real.sqrt prod4 - 1) (θn := prod4 - 1)
      hu (by simpa using hu4) (by norm_num; linarith)
      (by norm_num; linarith) htheta4 (by simp only [add_sub_cancel])
    simpa using hbound
  · rw [realGivensR_def, one_mul, add_sub_cancel, hsum_eq, mul_assoc,
      Real.sqrt_mul hfg_pos.le]
    have hsqrt_prod4 : Real.sqrt prod4 = Real.sqrt ((1 + δ₆) * (1 + δ₃)) * (1 + δ₄) := by
      simp only [prod4]
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hp4.le]
    rw [hsqrt_prod4, mul_assoc]

end RealGivens

/-! ### Exact complex Givens rotations (Section 1.2) -/

section ComplexGivens

/-- Complex sign `sign(z) = z / |z|` for `z ≠ 0` (and `1` at `z = 0`). -/
noncomputable def complexSign (z : ℂ) : ℂ :=
  if z = 0 then 1 else z / (‖z‖ : ℂ)

/-- Definitional expansion of `complexSign`. -/
theorem complexSign_def (z : ℂ) :
    complexSign z = if z = 0 then 1 else z / (‖z‖ : ℂ) := by rfl

/-- `‖complexSign z‖ = 1` for every `z : ℂ`. -/
@[simp, grind =] theorem norm_complexSign (z : ℂ) : ‖complexSign z‖ = 1 := by
  rw [complexSign_def]
  split_ifs with hz
  · simp
  · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg z),
      div_self (norm_ne_zero_iff.mpr hz)]

/-- `complexSign z * star (complexSign z) = 1`. -/
theorem complexSign_mul_star (z : ℂ) : complexSign z * star (complexSign z) = 1 := by
  rw [Complex.star_def, Complex.mul_conj', norm_complexSign, Complex.ofReal_one, one_pow]

/-- `complexSign z * (‖z‖ : ℂ) = z`. -/
@[simp, grind =] theorem complexSign_mul_norm (z : ℂ) : complexSign z * (‖z‖ : ℂ) = z := by
  rw [complexSign_def]
  split_ifs with hz
  · simp [hz]
  · exact div_mul_cancel₀ z (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))

/-- `star (complexSign z) * z = (‖z‖ : ℂ)`. -/
theorem star_complexSign_mul (z : ℂ) :
    star (complexSign z) * z = (‖z‖ : ℂ) := by
  rw [complexSign_def]
  split_ifs with hz
  · simp [hz]
  · rw [Complex.star_def, map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div, Complex.conj_mul',
      sq, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))]

/-- Exact complex Givens cosine `c ∈ ℝ` (Section 1.2): `c = 1` if `g = 0`, `c = 0` if `f = 0` and
`g ≠ 0`, and `c = ‖f‖ / √(‖f‖^2 + ‖g‖^2)` otherwise. -/
noncomputable def complexGivensCos (f g : ℂ) : ℝ :=
  if g = 0 then 1
  else if f = 0 then 0
  else ‖f‖ / Real.sqrt (‖f‖ ^ 2 + ‖g‖ ^ 2)

/-- Exact complex Givens sine `s ∈ ℂ` (Section 1.2): `s = 0` if `g = 0`, `s = sign(star g)` if
`f = 0` and `g ≠ 0`, and `s = sign(f) * star g / √(‖f‖^2 + ‖g‖^2)` otherwise. -/
noncomputable def complexGivensSin (f g : ℂ) : ℂ :=
  if g = 0 then 0
  else if f = 0 then complexSign (star g)
  else complexSign f * star g / (Real.sqrt (‖f‖ ^ 2 + ‖g‖ ^ 2) : ℂ)

/-- Exact complex Givens radius `r ∈ ℂ` (Section 1.2): `r = f` if `g = 0`, `r = ‖g‖` if
`f = 0` and `g ≠ 0`, and `r = sign(f) * √(‖f‖^2 + ‖g‖^2)` otherwise. -/
noncomputable def complexGivensR (f g : ℂ) : ℂ :=
  if g = 0 then f
  else if f = 0 then (‖g‖ : ℂ)
  else complexSign f * (Real.sqrt (‖f‖ ^ 2 + ‖g‖ ^ 2) : ℂ)

/-- Definitional expansion of `complexGivensCos`. -/
theorem complexGivensCos_def (f g : ℂ) :
    complexGivensCos f g =
      if g = 0 then 1 else if f = 0 then 0 else ‖f‖ / Real.sqrt (‖f‖ ^ 2 + ‖g‖ ^ 2) := by rfl

/-- Definitional expansion of `complexGivensSin`. -/
theorem complexGivensSin_def (f g : ℂ) :
    complexGivensSin f g =
      if g = 0 then 0
      else if f = 0 then complexSign (star g)
      else complexSign f * star g / (Real.sqrt (‖f‖ ^ 2 + ‖g‖ ^ 2) : ℂ) := by rfl

/-- Definitional expansion of `complexGivensR`. -/
theorem complexGivensR_def (f g : ℂ) :
    complexGivensR f g =
      if g = 0 then f
      else if f = 0 then (‖g‖ : ℂ)
      else complexSign f * (Real.sqrt (‖f‖ ^ 2 + ‖g‖ ^ 2) : ℂ) := by rfl

/-- Canonical complex $2 \times 2$ Givens matrix
`givens2x2 (complexGivensCos f g) (complexGivensSin f g)`. -/
noncomputable def complexGivensMatrix (f g : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  givens2x2 (complexGivensCos f g) (complexGivensSin f g)

/-- Definitional expansion of `complexGivensMatrix`. -/
theorem complexGivensMatrix_def (f g : ℂ) :
    complexGivensMatrix f g = givens2x2 (complexGivensCos f g) (complexGivensSin f g) := by rfl

/-- Normalization `complexGivensCos f g ^ 2 + ‖complexGivensSin f g‖ ^ 2 = 1`
for all `f, g : ℂ`. -/
theorem complexGivensCos_sq_add_norm_sin_sq (f g : ℂ) :
    complexGivensCos f g ^ 2 + ‖complexGivensSin f g‖ ^ 2 = 1 := by
  rw [complexGivensCos_def, complexGivensSin_def]
  split_ifs with hg hf
  · simp
  · simp
  · have hpos : 0 < ‖f‖ ^ 2 + ‖g‖ ^ 2 :=
      add_pos (sq_pos_of_pos (norm_pos_iff.mpr hf)) (sq_pos_of_pos (norm_pos_iff.mpr hg))
    have hsqrt_pos : 0 < Real.sqrt (‖f‖ ^ 2 + ‖g‖ ^ 2) := Real.sqrt_pos.mpr hpos
    rw [norm_div, norm_mul, norm_complexSign, one_mul, norm_star, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hsqrt_pos, div_pow, div_pow, ← add_div,
      Real.sq_sqrt hpos.le, div_self hpos.ne']

/-- Unitarity of `complexGivensMatrix f g` for all `f, g : ℂ`. -/
theorem complexGivensMatrix_mem_unitaryGroup (f g : ℂ) :
    complexGivensMatrix f g ∈ unitaryGroup (Fin 2) ℂ := by
  rw [complexGivensMatrix_def, givens2x2_def]
  refine Matrix.givensMatrix_mem_unitaryGroup (by decide) ?_
  simpa [Complex.norm_real, Real.norm_eq_abs, sq_abs] using
    complexGivensCos_sq_add_norm_sin_sq f g

/-- Exact Givens annihilation `complexGivensMatrix f g *ᵥ ![f, g] = ![complexGivensR f g, 0]`
for all `f, g : ℂ`. -/
theorem complexGivensMatrix_mulVec (f g : ℂ) :
    complexGivensMatrix f g *ᵥ ![f, g] = ![complexGivensR f g, 0] := by
  ext i
  fin_cases i
  · simp only [mulVec, dotProduct, Fin.sum_univ_two, Fin.zero_eta, Fin.isValue,
      complexGivensMatrix_def, givens2x2_apply_00, givens2x2_apply_01,
      Matrix.cons_val_zero, Matrix.cons_val_one,
      complexGivensCos_def, complexGivensSin_def, complexGivensR_def]
    split_ifs with hg hf
    · simp [hg]
    · simp only [Complex.ofReal_zero, zero_mul, zero_add]
      rw [complexSign_def, ite_eq_right (star_ne_zero.mpr hg), norm_star, div_mul_eq_mul_div,
        Complex.star_def, Complex.conj_mul', sq,
        mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hg))]
    · have hpos : 0 < ‖f‖ ^ 2 + ‖g‖ ^ 2 :=
        add_pos (sq_pos_of_pos (norm_pos_iff.mpr hf)) (sq_pos_of_pos (norm_pos_iff.mpr hg))
      have hsqrt_pos : 0 < Real.sqrt (‖f‖ ^ 2 + ‖g‖ ^ 2) := Real.sqrt_pos.mpr hpos
      have hsqrt_ne : (Real.sqrt (‖f‖ ^ 2 + ‖g‖ ^ 2) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr hsqrt_pos.ne'
      have hnum : (‖f‖ : ℂ) * f + complexSign f * star g * g =
          complexSign f * ((‖f‖ ^ 2 + ‖g‖ ^ 2 : ℝ) : ℂ) := by
        have hf1 : (‖f‖ : ℂ) * f = complexSign f * (‖f‖ : ℂ) ^ 2 := by
          calc (‖f‖ : ℂ) * f = (‖f‖ : ℂ) * (complexSign f * (‖f‖ : ℂ)) := by
                rw [complexSign_mul_norm]
            _ = complexSign f * (‖f‖ : ℂ) ^ 2 := by ring
        have hg1 : star g * g = (‖g‖ : ℂ) ^ 2 := by
          rw [Complex.star_def, Complex.conj_mul']
        calc (‖f‖ : ℂ) * f + complexSign f * star g * g
            = complexSign f * (‖f‖ : ℂ) ^ 2 + complexSign f * (star g * g) := by
              rw [hf1, mul_assoc]
          _ = complexSign f * ((‖f‖ : ℂ) ^ 2 + (‖g‖ : ℂ) ^ 2) := by
              rw [hg1]; ring
          _ = complexSign f * ((‖f‖ ^ 2 + ‖g‖ ^ 2 : ℝ) : ℂ) := by
              push_cast; rfl
      rw [Complex.ofReal_div, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, hnum]
      have hsqC : ((‖f‖ ^ 2 + ‖g‖ ^ 2 : ℝ) : ℂ) =
          (Real.sqrt (‖f‖ ^ 2 + ‖g‖ ^ 2) : ℂ) * (Real.sqrt (‖f‖ ^ 2 + ‖g‖ ^ 2) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le]
      rw [hsqC, ← mul_assoc, mul_div_cancel_right₀ _ hsqrt_ne]
  · simp only [mulVec, dotProduct, Fin.sum_univ_two, Fin.mk_one, Fin.isValue,
      complexGivensMatrix_def, givens2x2_apply_10, givens2x2_apply_11,
      Matrix.cons_val_zero, Matrix.cons_val_one,
      complexGivensCos_def, complexGivensSin_def]
    split_ifs with hg hf
    · simp [hg]
    · simp [hf]
    · have hpos : 0 < ‖f‖ ^ 2 + ‖g‖ ^ 2 :=
        add_pos (sq_pos_of_pos (norm_pos_iff.mpr hf)) (sq_pos_of_pos (norm_pos_iff.mpr hg))
      have hsqrt_pos : 0 < Real.sqrt (‖f‖ ^ 2 + ‖g‖ ^ 2) := Real.sqrt_pos.mpr hpos
      have hsqrt_ne : (Real.sqrt (‖f‖ ^ 2 + ‖g‖ ^ 2) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr hsqrt_pos.ne'
      rw [Complex.ofReal_div, star_div₀, star_mul, star_star, Complex.star_def,
        Complex.conj_ofReal, ← Complex.star_def]
      have h1 : star (complexSign f) * f = (‖f‖ : ℂ) := star_complexSign_mul f
      calc -(g * star (complexSign f) / (Real.sqrt (‖f‖ ^ 2 + ‖g‖ ^ 2) : ℂ)) * f +
            (‖f‖ : ℂ) / (Real.sqrt (‖f‖ ^ 2 + ‖g‖ ^ 2) : ℂ) * g
          = (-g * (star (complexSign f) * f) + (‖f‖ : ℂ) * g) /
              (Real.sqrt (‖f‖ ^ 2 + ‖g‖ ^ 2) : ℂ) := by ring
        _ = 0 := by rw [h1]; ring

/-- **Real-complex compatibility** (Section 1.1, LAPACK 3.10 convention): for real `f, g` with
`f ≠ 0` and `g ≠ 0`, the complex Givens rotation outputs `(c, s, r)` coincide with the real
Givens rotation using sign choice `p = sign(f) = if 0 < f then 1 else -1`. -/
theorem complexGivens_eq_realGivens_of_real {f g : ℝ} (hf : f ≠ 0) (hg : g ≠ 0) :
    let p : ℝ := if 0 < f then 1 else -1
    complexGivensCos (f : ℂ) (g : ℂ) = realGivensCos p f g ∧
      complexGivensSin (f : ℂ) (g : ℂ) = (realGivensSin p f g : ℂ) ∧
      complexGivensR (f : ℂ) (g : ℂ) = (realGivensR p f g : ℂ) := by
  dsimp only
  set p : ℝ := if 0 < f then 1 else -1
  have hfc : (f : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hf
  have hgc : (g : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hg
  have hpf : p * f = |f| := by
    simp only [p]
    split_ifs with hpos
    · rw [one_mul, abs_of_pos hpos]
    · rw [neg_one_mul, abs_of_neg (lt_of_le_of_ne (not_lt.mp hpos) hf)]
  have hsign : complexSign (f : ℂ) = (p : ℂ) := by
    rw [complexSign_def, ite_eq_right hfc, Complex.norm_real, Real.norm_eq_abs]
    simp only [p]
    split_ifs with hpos
    · rw [abs_of_pos hpos, Complex.ofReal_one, div_self hfc]
    · have hneg : f < 0 := lt_of_le_of_ne (not_lt.mp hpos) hf
      rw [abs_of_neg hneg, Complex.ofReal_neg, div_neg, div_self hfc]
      simp
  have hnorm_sq : ‖(f : ℂ)‖ ^ 2 + ‖(g : ℂ)‖ ^ 2 = f ^ 2 + g ^ 2 := by
    simp [Complex.norm_real, Real.norm_eq_abs]
  refine ⟨?_, ?_, ?_⟩
  · rw [complexGivensCos_def, ite_eq_right hgc, ite_eq_right hfc, realGivensCos_def, hnorm_sq,
      Complex.norm_real, Real.norm_eq_abs, ← hpf]
    ring
  · rw [complexGivensSin_def, ite_eq_right hgc, ite_eq_right hfc, realGivensSin_def, hsign,
      hnorm_sq, Complex.star_def, Complex.conj_ofReal]
    push_cast
    ring
  · rw [complexGivensR_def, ite_eq_right hgc, ite_eq_right hfc, realGivensR_def, hsign, hnorm_sq]
    push_cast
    rfl

/-- **Discrepancy between LAPACK 3.9 and complex `clartg` on `f < 0`** (Section 1.1):
when `f < 0` and `g ≠ 0` (covering the region `|f| ≤ |g|`, `f < 0` where LAPACK 3.9 uses
`p = +1`), the real Givens outputs with `p = +1` differ in sign from the complex Givens
outputs (whereas LAPACK 3.10 chooses `p = sign(f) = -1` to match). -/
theorem lapack39_real_ne_complex_of_neg {f g : ℝ} (hf : f < 0) (hg : g ≠ 0) :
    realGivensCos 1 f g ≠ complexGivensCos (f : ℂ) (g : ℂ) ∧
      (realGivensSin 1 f g : ℂ) ≠ complexGivensSin (f : ℂ) (g : ℂ) ∧
      (realGivensR 1 f g : ℂ) ≠ complexGivensR (f : ℂ) (g : ℂ) := by
  have hcomp := complexGivens_eq_realGivens_of_real hf.ne hg
  have hp : (if 0 < f then (1 : ℝ) else -1) = -1 := ite_eq_right (not_lt.mpr hf.le)
  rw [hp] at hcomp
  have hpos : 0 < f ^ 2 + g ^ 2 := by positivity
  have hsqrt_pos : 0 < Real.sqrt (f ^ 2 + g ^ 2) := Real.sqrt_pos.mpr hpos
  refine ⟨?_, ?_, ?_⟩
  · rw [hcomp.1, realGivensCos_def, realGivensCos_def]
    intro h
    have hdiv : f / Real.sqrt (f ^ 2 + g ^ 2) = 0 := by linarith
    rcases div_eq_zero_iff.mp hdiv with h0 | h0
    · exact hf.ne h0
    · exact hsqrt_pos.ne' h0
  · rw [hcomp.2.1]
    intro h
    have hR : realGivensSin 1 f g = realGivensSin (-1) f g := Complex.ofReal_injective h
    rw [realGivensSin_def, realGivensSin_def] at hR
    have hdiv : g / Real.sqrt (f ^ 2 + g ^ 2) = 0 := by linarith
    rcases div_eq_zero_iff.mp hdiv with h0 | h0
    · exact hg h0
    · exact hsqrt_pos.ne' h0
  · rw [hcomp.2.2]
    intro h
    have hR : realGivensR 1 f g = realGivensR (-1) f g := Complex.ofReal_injective h
    rw [realGivensR_def, realGivensR_def] at hR
    linarith

/-- **Infinitely many complex Givens rotations when `f = 0`** (Section 1):
for every `g : ℂ`, there exist infinitely many unitary matrices `Q = givens2x2 0 s`
satisfying `Q *ᵥ ![0, g] = ![r, 0]`. -/
theorem infinite_complex_givens_of_zero_left (g : ℂ) :
    Set.Infinite {Q : Matrix (Fin 2) (Fin 2) ℂ |
      ∃ (c : ℝ) (s r : ℂ), Q = givens2x2 c s ∧ Q ∈ unitaryGroup (Fin 2) ℂ ∧
        Q *ᵥ ![0, g] = ![r, 0]} := by
  let s_seq : ℕ → ℂ := fun n ↦ ((n : ℂ) + Complex.I) / ((n : ℂ) - Complex.I)
  have hden_ne : ∀ n : ℕ, (n : ℂ) - Complex.I ≠ 0 := by
    intro n h
    have him := congrArg Complex.im h
    simp at him
  have hnorm : ∀ n : ℕ, ‖s_seq n‖ = 1 := by
    intro n
    simp only [s_seq, norm_div]
    have hconj : star ((n : ℂ) + Complex.I) = (n : ℂ) - Complex.I := by
      simp [sub_eq_add_neg]
    have heq : ‖(n : ℂ) + Complex.I‖ = ‖(n : ℂ) - Complex.I‖ := by
      rw [← hconj, norm_star]
    rw [heq, div_self (norm_ne_zero_iff.mpr (hden_ne n))]
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ givens2x2 0 (s_seq n)) ?_ ?_
  · intro m n hmn
    have h01 : s_seq m = s_seq n := by
      have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) hmn
      simpa [givens2x2_apply_01] using this
    have hcross : ((m : ℂ) + Complex.I) * ((n : ℂ) - Complex.I) =
        ((n : ℂ) + Complex.I) * ((m : ℂ) - Complex.I) := by
      simpa [s_seq] using (div_eq_div_iff (hden_ne m) (hden_ne n)).mp h01
    have hdiff : ((m : ℂ) - (n : ℂ)) * (2 * Complex.I) = 0 := by
      calc ((m : ℂ) - (n : ℂ)) * (2 * Complex.I)
          = ((n : ℂ) + Complex.I) * ((m : ℂ) - Complex.I) -
              ((m : ℂ) + Complex.I) * ((n : ℂ) - Complex.I) := by ring
        _ = 0 := sub_eq_zero.mpr hcross.symm
    rcases mul_eq_zero.mp hdiff with hmnC | h2i
    · have hmn' : (m : ℂ) = (n : ℂ) := sub_eq_zero.mp hmnC
      exact Nat.cast_injective hmn'
    · exfalso
      have him := congrArg Complex.im h2i
      simp at him
  · intro n
    refine ⟨0, s_seq n, s_seq n * g, rfl, ?_, ?_⟩
    · rw [givens2x2_def]
      refine Matrix.givensMatrix_mem_unitaryGroup (by decide) ?_
      simp [hnorm n]
    · ext i
      fin_cases i <;>
        simp [mulVec, dotProduct, Fin.sum_univ_two, givens2x2_apply_00, givens2x2_apply_01,
          givens2x2_apply_10, givens2x2_apply_11]

end ComplexGivens

/-! ### 3-by-3 coordinate rotations and Frobenius-norm Taylor linearization (Section 4.3) -/

section Rotations3x3

/-- Cyclic coordinate pair `(I_k, J_k)` for step `k` (0-indexed: `(0,1)`, `(1,2)`, `(0,2)`,
matching the 1-indexed `(1,2)`, `(2,3)`, `(1,3)` cycle of Section 4.3). -/
def cyclicPlane3x3 (k : ℕ) : Fin 3 × Fin 3 :=
  match k % 3 with
  | 0 => (0, 1)
  | 1 => (1, 2)
  | _ => (0, 2)

/-- The two coordinate indices in `cyclicPlane3x3 k` are always distinct. -/
theorem cyclicPlane3x3_ne (k : ℕ) : (cyclicPlane3x3 k).1 ≠ (cyclicPlane3x3 k).2 := by
  rw [cyclicPlane3x3]
  have h : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases h with h0 | h1 | h2
  · simp [h0]
  · simp [h1]
  · simp [h2]

/-- $3 \times 3$ planar Givens rotation in coordinate plane `(p, q)` with parameters `(c, s)`. -/
def givens3x3 (p q : Fin 3) (c : ℝ) (s : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.givensMatrix p q (c : ℂ) s

/-- Definitional expansion of `givens3x3`. -/
theorem givens3x3_def (p q : Fin 3) (c : ℝ) (s : ℂ) :
    givens3x3 p q c s = Matrix.givensMatrix p q (c : ℂ) s := by rfl

/-- Iterated application of $M$ cyclic $3 \times 3$ rotations to an initial matrix $V_0$. -/
def iteratedGivens3x3 : {M : ℕ} → (Fin M → ℝ) → (Fin M → ℂ) →
    Matrix (Fin 3) (Fin 3) ℂ → Matrix (Fin 3) (Fin 3) ℂ
  | 0, _, _, V0 => V0
  | m + 1, c, s, V0 =>
    let pair := cyclicPlane3x3 m
    givens3x3 pair.1 pair.2 (c (Fin.last m)) (s (Fin.last m)) *
      iteratedGivens3x3 (Fin.init c) (Fin.init s) V0

/-- **Loss of orthogonality in $3 \times 3$ rotations** (Section 4.3): unlike the $2 \times 2$ case
where columns stay exactly orthogonal for any `(c, s)`, applying two finite-precision rotations in
different coordinate planes `(0, 1)` and `(1, 2)` to `V_0 = I_3` can produce non-orthogonal columns
(nonzero off-diagonal entry in `V_2ᴴ * V_2`) when `σ_1 ≠ 1`. -/
theorem exists_iteratedGivens3x3_not_orthogonal :
    ∃ (c : Fin 2 → ℝ) (s : Fin 2 → ℂ),
      let V := iteratedGivens3x3 c s 1
      (Vᴴ * V) 0 1 ≠ 0 := by
  refine ⟨![1, 1], ![1, 1], ?_⟩
  dsimp only [iteratedGivens3x3, cyclicPlane3x3, givens3x3]
  set Q₁ : Matrix (Fin 3) (Fin 3) ℂ := Matrix.givensMatrix (0 : Fin 3) 1 (1 : ℂ) 1
  set Q₂ : Matrix (Fin 3) (Fin 3) ℂ := Matrix.givensMatrix (1 : Fin 3) 2 (1 : ℂ) 1
  set V : Matrix (Fin 3) (Fin 3) ℂ := Q₂ * (Q₁ * 1)
  have hval : (Vᴴ * V) 0 1 = -1 := by
    simp only [V, Q₁, Q₂, Matrix.mul_one, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.conjTranspose_apply, Matrix.givensMatrix_def, Matrix.of_apply]
    norm_num
  intro h
  have h0 : (Vᴴ * V) 0 1 = 0 := by
    simpa [V, Q₁, Q₂, Fin.init] using h
  rw [hval] at h0
  norm_num at h0

/-- **Quantitative Taylor remainder for the $3 \times 3$ Frobenius norm linearization**
(Section 4.3, `\label{fig:estimateNormMat3x3}`): for all `x > 0`,
`0 ≤ (x - 1) - (3 / 2) * (x^(2/3) - 1) ≤ (1 / 2) * (x - 1)^2`. -/
theorem rpow_two_thirds_linearization_error {x : ℝ} (hx : 0 < x) :
    0 ≤ (x - 1) - (3 : ℝ) / 2 * (x ^ ((2 : ℝ) / 3) - 1) ∧
      (x - 1) - (3 : ℝ) / 2 * (x ^ ((2 : ℝ) / 3) - 1) ≤ (1 : ℝ) / 2 * (x - 1) ^ 2 := by
  have h1 : (x ^ ((1 : ℝ) / 3)) ^ 3 = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
    norm_num
  have h2 : (x ^ ((1 : ℝ) / 3)) ^ 2 = x ^ ((2 : ℝ) / 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
    norm_num
  set t : ℝ := x ^ ((1 : ℝ) / 3)
  have ht : 0 < t := Real.rpow_pos_of_pos hx _
  rw [← h2, ← h1]
  have hfact : (t ^ 3 - 1) - (3 : ℝ) / 2 * (t ^ 2 - 1) =
      (t - 1) ^ 2 * (2 * t + 1) / 2 := by ring
  have hsq_diff : (1 : ℝ) / 2 * (t ^ 3 - 1) ^ 2 - ((t ^ 3 - 1) - (3 : ℝ) / 2 * (t ^ 2 - 1)) =
      (t - 1) ^ 2 * t ^ 2 * (t ^ 2 + 2 * t + 3) / 2 := by ring
  have hnn1 : 0 ≤ (t - 1) ^ 2 * (2 * t + 1) / 2 := by positivity
  have hnn2 : 0 ≤ (t - 1) ^ 2 * t ^ 2 * (t ^ 2 + 2 * t + 3) / 2 := by positivity
  exact ⟨by linarith, by linarith⟩

/-- **Taylor linearization of the $3 \times 3$ Frobenius norm formula** (Section 4.3, equation
`\label{fig:estimateNormMat3x3}`): for `x > 0`, `x^(2/3) ≤ 1 + (2/3) * (x - 1)` with equality
at `x = 1`. -/
theorem rpow_two_thirds_linearization {x : ℝ} (hx : 0 < x) :
    x ^ ((2 : ℝ) / 3) ≤ 1 + (2 : ℝ) / 3 * (x - 1) := by
  linarith [(rpow_two_thirds_linearization_error hx).1]

end Rotations3x3

end Papers.arxiv_2211_04010
