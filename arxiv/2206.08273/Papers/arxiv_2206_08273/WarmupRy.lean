module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangxi Li, Ruilin Ye, Xuanqiang Zhao, and
   Xin Wang, "Concentration of Data Encoding in Parameterized Quantum Circuits",
   arXiv:2206.08273 (v1), https://arxiv.org/abs/2206.08273, Advances in Neural Information
   Processing Systems (NeurIPS), 2022, 35: 19456-19469. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.Analysis.Matrix.Order
public import Papers.arxiv_2206_08273.GaussianTrig

/-!
# Concentration of $R_y$-Only Quantum Data Encoding

This module formalizes under standard Lean axioms the warm-up $R_y$-only data encoding circuit
and its exponential concentration toward the maximally mixed state under independent Gaussian
inputs from *Concentration of Data Encoding in Parameterized Quantum Circuits*
(`arXiv:2206.08273v1`, Section 2.1 and Supplementary Material Appendix A), building on
`Papers.«arxiv-2206.08273».GaussianTrig` and `Papers.«arxiv-2206.08273».Defs`.

## Main declarations

- `Papers.«arxiv-2206.08273».rotYDepthGate`,
  `Papers.«arxiv-2206.08273».list_prod_ofFn_rotY_eq_rotYDepthGate`,
  `Papers.«arxiv-2206.08273».list_prod_piKronecker_rotY`: depth-$D$ single- and multi-qubit $R_y$
  encoding gates and angle-additivity product identities.
- `Papers.«arxiv-2206.08273».singleRyEncodedState`,
  `Papers.«arxiv-2206.08273».singleRyEncodedState_eq_evolveState`,
  `Papers.«arxiv-2206.08273».singleRyEncodedState_eq_pauli`: single-qubit encoded pure state
  $\rho(\bm{x}_j) = R_y(\sum_d x_{j,d}) |0\rangle\langle 0| R_y^\dagger(\sum_d x_{j,d})$ and
  its Pauli basis expansion.
- `Papers.«arxiv-2206.08273».expectedSingleRyState`,
  `Papers.«arxiv-2206.08273».integral_singleRyEncodedState_eq`,
  `Papers.«arxiv-2206.08273».trace_expectedSingleRyState_sq`,
  `Papers.«arxiv-2206.08273».trace_expectedSingleRyState_sq_le`: expected single-qubit state
  $\mathbb{E}[\rho(\bm{x}_j)]$, Bochner integral identification, and purity bound
  $\frac{1}{2}(1 + \mathrm{e}^{-\sum_d \sigma_{j,d}^2}) \le
  \frac{1}{2}(1 + \mathrm{e}^{-D \sigma_0^2})$.
- `Papers.«arxiv-2206.08273».ryEncodedState`,
  `Papers.«arxiv-2206.08273».ryEncodedState_eq_evolveState`,
  `Papers.«arxiv-2206.08273».expectedRyEncodedState`,
  `Papers.«arxiv-2206.08273».integral_ryEncodedState_eq`,
  `Papers.«arxiv-2206.08273».trace_expectedRyEncodedState_sq`,
  `Papers.«arxiv-2206.08273».petzRenyiD2_expectedRyEncodedState_eq`: $n$-qubit depth-$D$
  $R_y$-encoded state via `Matrix.piKronecker`, Bochner expectation factorization, exact purity,
  and exact Petz-Rényi $2$-divergence.
- `Papers.«arxiv-2206.08273».petzRenyiD2_expectedRyEncodedState_le`,
  `Papers.«arxiv-2206.08273».petzRenyiD2_integral_ryEncodedState_le`,
  `Papers.«arxiv-2206.08273».petzRenyiD2_expectedRyEncodedState_eq_of_const`,
  `Papers.«arxiv-2206.08273».mul_log2_one_add_exp_neg_le`,
  `Papers.«arxiv-2206.08273».petzRenyiD2_expectedRyEncodedState_le_exp`,
  `Papers.«arxiv-2206.08273».linear_le_mul_log2_one_add_exp_neg`: upper bound
  $D_2(\bar{\rho} \| \mathbbm{1}) \le n \log_2(1 + \mathrm{e}^{-D \sigma_0^2})$, equal-variance
  tightness, large-depth exponential decay, and small-depth linear tangent lower bound.

## Source correspondence

- Section 2.1, Theorem 1 (`\label{thm:only_Ry}`, Eq. (2) `\label{eq:bound_only_ry}`) &
  Appendix A, Theorem 1 (`\label{thm:appendix:only_Ry}`, Eq. (S1)):
  `petzRenyiD2_expectedRyEncodedState_le`, `petzRenyiD2_integral_ryEncodedState_le`.
- Section 2.1, Eq. (3): `mul_log2_one_add_exp_neg_le`,
  `petzRenyiD2_expectedRyEncodedState_le_exp`, `one_sub_div_two_log_two_le_log2_one_add_exp_neg`,
  `linear_le_mul_log2_one_add_exp_neg`, `linear_le_petzRenyiD2_expectedRyEncodedState_of_const`.
- Section 2.1, Eq. (4) (`\label{eq:rho_x_j}`) & Appendix A, Eqs. (S2)–(S5):
  `singleRyEncodedState`, `singleRyEncodedState_eq_pauli`, `ryEncodedState`,
  `ryEncodedState_eq_evolveState`.
- Section 2.1, Eq. (5) (`\label{eq:trace_rho_bar}`) & Appendix A, Eqs. (S7)–(S13), Section 4.1:
  `expectedSingleRyState`, `integral_singleRyEncodedState_eq`, `trace_expectedSingleRyState_sq`,
  `trace_expectedSingleRyState_sq_le`, `expectedRyEncodedState`, `integral_ryEncodedState_eq`,
  `trace_expectedRyEncodedState_sq`, `petzRenyiD2_expectedRyEncodedState_eq`,
  `petzRenyiD2_expectedRyEncodedState_eq_of_const`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2206_08273

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal ComplexOrder MatrixOrder Matrix.Norms.L2Operator

/-! ### Single-Qubit $R_y$-Only Data Encoding and Expected State -/

/-- The depth-$D$ single-qubit $R_y$-only data encoding gate
$R_y(\sum_{d=0}^{D-1} x_d) = \prod_{d=0}^{D-1} R_y(x_d)$. -/
noncomputable def rotYDepthGate {D : ℕ} (x : Fin D → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  rotY (∑ d : Fin D, x d)

/-- Definitional expansion of `rotYDepthGate`. -/
theorem rotYDepthGate_def {D : ℕ} (x : Fin D → ℝ) :
    rotYDepthGate x = rotY (∑ d : Fin D, x d) := by rfl

@[simp, grind =] theorem rotYDepthGate_zero_zero {D : ℕ} (x : Fin D → ℝ) :
    rotYDepthGate x 0 0 = (Real.cos ((∑ d : Fin D, x d) / 2) : ℂ) := by
  rw [rotYDepthGate_def, rotY_zero_zero]
@[simp, grind =] theorem rotYDepthGate_zero_one {D : ℕ} (x : Fin D → ℝ) :
    rotYDepthGate x 0 1 = -(Real.sin ((∑ d : Fin D, x d) / 2) : ℂ) := by
  rw [rotYDepthGate_def, rotY_zero_one]
@[simp, grind =] theorem rotYDepthGate_one_zero {D : ℕ} (x : Fin D → ℝ) :
    rotYDepthGate x 1 0 = (Real.sin ((∑ d : Fin D, x d) / 2) : ℂ) := by
  rw [rotYDepthGate_def, rotY_one_zero]
@[simp, grind =] theorem rotYDepthGate_one_one {D : ℕ} (x : Fin D → ℝ) :
    rotYDepthGate x 1 1 = (Real.cos ((∑ d : Fin D, x d) / 2) : ℂ) := by
  rw [rotYDepthGate_def, rotY_one_one]

/-- By angle additivity of $R_y$, the ordered product of $D$ single-qubit $R_y(x_d)$ gates equals
`rotYDepthGate x`. -/
theorem list_prod_ofFn_rotY_eq_rotYDepthGate {D : ℕ} (x : Fin D → ℝ) :
    (List.ofFn (fun d : Fin D ↦ rotY (x d))).prod = rotYDepthGate x := by
  induction D with
  | zero => simp [rotYDepthGate_def]
  | succ D ih =>
    rw [List.ofFn_succ, List.prod_cons, ih (fun d ↦ x d.succ), rotYDepthGate_def,
      rotYDepthGate_def, rotY_add, Fin.sum_univ_succ]

/-- Unitarity of `rotYDepthGate`: $U(x) U(x)^\dagger = I$. -/
@[simp, grind =] theorem rotYDepthGate_mul_conjTranspose {D : ℕ} (x : Fin D → ℝ) :
    rotYDepthGate x * (rotYDepthGate x)ᴴ = 1 := by
  rw [rotYDepthGate_def]; exact rotY_mul_conjTranspose _

/-- Unitarity of `rotYDepthGate`: $U(x)^\dagger U(x) = I$. -/
@[simp, grind =] theorem conjTranspose_mul_rotYDepthGate {D : ℕ} (x : Fin D → ℝ) :
    (rotYDepthGate x)ᴴ * rotYDepthGate x = 1 := by
  rw [rotYDepthGate_def]; exact conjTranspose_mul_rotY _

/-- The single-qubit pure state density matrix encoded by a depth-$D$ $R_y$-only circuit acting
on $|0\rangle\langle 0|$:
$\rho(\bm{x}_j) = R_y(\sum_d x_{j,d}) |0\rangle\langle 0| R_y^\dagger(\sum_d x_{j,d})$. -/
noncomputable def singleRyEncodedState {D : ℕ} (x : Fin D → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  rotY (∑ d : Fin D, x d) * singleZeroState * (rotY (∑ d : Fin D, x d))ᴴ

/-- Definitional expansion of `singleRyEncodedState`. -/
theorem singleRyEncodedState_def {D : ℕ} (x : Fin D → ℝ) :
    singleRyEncodedState x =
      rotY (∑ d : Fin D, x d) * singleZeroState * (rotY (∑ d : Fin D, x d))ᴴ := by rfl

/-- The single-qubit $R_y$-encoded state is the unitary evolution of $|0\rangle\langle 0|$ under
`rotYDepthGate x`. -/
theorem singleRyEncodedState_eq_evolveState {D : ℕ} (x : Fin D → ℝ) :
    singleRyEncodedState x = evolveState (rotYDepthGate x) singleZeroState := by
  rw [singleRyEncodedState_def, rotYDepthGate_def, evolveState_def]

/-- Pauli basis decomposition of the single-qubit $R_y$-encoded state:
$\rho(\bm{x}_j) = \frac{1}{2}(I + \cos(\sum_d x_{j,d}) Z + \sin(\sum_d x_{j,d}) X)$. -/
theorem singleRyEncodedState_eq_pauli {D : ℕ} (x : Fin D → ℝ) :
    singleRyEncodedState x =
      ((1 / 2 : ℝ) : ℂ) •
        (pauliI + (Real.cos (∑ d : Fin D, x d) : ℂ) • pauliZ +
          (Real.sin (∑ d : Fin D, x d) : ℂ) • pauliX) := by
  rw [singleRyEncodedState_def]; exact rotY_singleZeroState_conjTranspose _

@[simp, grind =] theorem singleRyEncodedState_zero_zero {D : ℕ} (x : Fin D → ℝ) :
    singleRyEncodedState x 0 0 =
      ((1 / 2 : ℝ) : ℂ) * (1 + (Real.cos (∑ d : Fin D, x d) : ℂ)) := by
  rw [singleRyEncodedState_eq_pauli]; simp
@[simp, grind =] theorem singleRyEncodedState_zero_one {D : ℕ} (x : Fin D → ℝ) :
    singleRyEncodedState x 0 1 =
      ((1 / 2 : ℝ) : ℂ) * (Real.sin (∑ d : Fin D, x d) : ℂ) := by
  rw [singleRyEncodedState_eq_pauli]; simp
@[simp, grind =] theorem singleRyEncodedState_one_zero {D : ℕ} (x : Fin D → ℝ) :
    singleRyEncodedState x 1 0 =
      ((1 / 2 : ℝ) : ℂ) * (Real.sin (∑ d : Fin D, x d) : ℂ) := by
  rw [singleRyEncodedState_eq_pauli]; simp
@[simp, grind =] theorem singleRyEncodedState_one_one {D : ℕ} (x : Fin D → ℝ) :
    singleRyEncodedState x 1 1 =
      ((1 / 2 : ℝ) : ℂ) * (1 - (Real.cos (∑ d : Fin D, x d) : ℂ)) := by
  rw [singleRyEncodedState_eq_pauli]; simp [sub_eq_add_neg]

@[simp, grind =] theorem singleRyEncodedState_conjTranspose {D : ℕ} (x : Fin D → ℝ) :
    (singleRyEncodedState x)ᴴ = singleRyEncodedState x := by
  rw [singleRyEncodedState_def]; simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- The single-qubit $R_y$-encoded state is Hermitian. -/
theorem isHermitian_singleRyEncodedState {D : ℕ} (x : Fin D → ℝ) :
    (singleRyEncodedState x).IsHermitian :=
  singleRyEncodedState_conjTranspose x

/-- The trace of the single-qubit $R_y$-encoded state is $1$. -/
@[simp, grind =] theorem trace_singleRyEncodedState {D : ℕ} (x : Fin D → ℝ) :
    (singleRyEncodedState x).trace = 1 := by
  rw [singleRyEncodedState_eq_pauli]; simp

/-- Any single-qubit state of the form $R_y(\theta) |0\rangle\langle 0| R_y^\dagger(\theta)$ is
positive semidefinite. -/
theorem posSemidef_rotY_singleZeroState (θ : ℝ) :
    (rotY θ * singleZeroState * (rotY θ)ᴴ).PosSemidef :=
  posSemidef_singleZeroState.mul_mul_conjTranspose_same (rotY θ)

/-- Every single-qubit $R_y$-encoded state is a valid quantum density matrix. -/
theorem isDensityMatrix_singleRyEncodedState {D : ℕ} (x : Fin D → ℝ) :
    (singleRyEncodedState x).IsDensityMatrix :=
  Matrix.isDensityMatrix_iff.mpr
    ⟨by rw [singleRyEncodedState_def]; exact posSemidef_rotY_singleZeroState (∑ d : Fin D, x d),
      trace_singleRyEncodedState x⟩

/-- The expected single-qubit $R_y$-encoded state under independent Gaussian inputs
$x_d \sim \mathcal{N}(\mu_d, \sigma_d^2)$:
$\mathbb{E}[\rho(\bm{x}_j)] = \frac{1}{2}\left(I +
\mathrm{e}^{-\sum_d \sigma_d^2 / 2} \cos(\sum_d \mu_d) Z +
\mathrm{e}^{-\sum_d \sigma_d^2 / 2} \sin(\sum_d \mu_d) X\right)$. -/
noncomputable def expectedSingleRyState {D : ℕ} (μ σ : Fin D → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / 2 : ℝ) : ℂ) •
    (pauliI +
      (Real.exp (-(∑ d : Fin D, (σ d) ^ 2) / 2) * Real.cos (∑ d : Fin D, μ d) : ℂ) • pauliZ +
      (Real.exp (-(∑ d : Fin D, (σ d) ^ 2) / 2) * Real.sin (∑ d : Fin D, μ d) : ℂ) • pauliX)

/-- Definitional expansion of `expectedSingleRyState`. -/
theorem expectedSingleRyState_def {D : ℕ} (μ σ : Fin D → ℝ) :
    expectedSingleRyState μ σ =
      ((1 / 2 : ℝ) : ℂ) •
        (pauliI +
          (Real.exp (-(∑ d : Fin D, (σ d) ^ 2) / 2) *
            Real.cos (∑ d : Fin D, μ d) : ℂ) • pauliZ +
          (Real.exp (-(∑ d : Fin D, (σ d) ^ 2) / 2) *
            Real.sin (∑ d : Fin D, μ d) : ℂ) • pauliX) := by rfl

@[simp, grind =] theorem expectedSingleRyState_zero_zero {D : ℕ} (μ σ : Fin D → ℝ) :
    expectedSingleRyState μ σ 0 0 =
      ((1 / 2 : ℝ) : ℂ) *
        (1 + (Real.exp (-(∑ d : Fin D, (σ d) ^ 2) / 2) * Real.cos (∑ d : Fin D, μ d) : ℂ)) := by
  rw [expectedSingleRyState_def]; simp
@[simp, grind =] theorem expectedSingleRyState_zero_one {D : ℕ} (μ σ : Fin D → ℝ) :
    expectedSingleRyState μ σ 0 1 =
      ((1 / 2 : ℝ) : ℂ) *
        (Real.exp (-(∑ d : Fin D, (σ d) ^ 2) / 2) * Real.sin (∑ d : Fin D, μ d) : ℂ) := by
  rw [expectedSingleRyState_def]; simp
@[simp, grind =] theorem expectedSingleRyState_one_zero {D : ℕ} (μ σ : Fin D → ℝ) :
    expectedSingleRyState μ σ 1 0 =
      ((1 / 2 : ℝ) : ℂ) *
        (Real.exp (-(∑ d : Fin D, (σ d) ^ 2) / 2) * Real.sin (∑ d : Fin D, μ d) : ℂ) := by
  rw [expectedSingleRyState_def]; simp
@[simp, grind =] theorem expectedSingleRyState_one_one {D : ℕ} (μ σ : Fin D → ℝ) :
    expectedSingleRyState μ σ 1 1 =
      ((1 / 2 : ℝ) : ℂ) *
        (1 - (Real.exp (-(∑ d : Fin D, (σ d) ^ 2) / 2) * Real.cos (∑ d : Fin D, μ d) : ℂ)) := by
  rw [expectedSingleRyState_def]; simp [sub_eq_add_neg]

@[simp, grind =] theorem expectedSingleRyState_conjTranspose {D : ℕ} (μ σ : Fin D → ℝ) :
    (expectedSingleRyState μ σ)ᴴ = expectedSingleRyState μ σ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin, -Complex.ofReal_exp]

/-- The expected single-qubit $R_y$-encoded state is Hermitian. -/
theorem isHermitian_expectedSingleRyState {D : ℕ} (μ σ : Fin D → ℝ) :
    (expectedSingleRyState μ σ).IsHermitian :=
  expectedSingleRyState_conjTranspose μ σ

/-- The trace of the expected single-qubit $R_y$-encoded state is $1$. -/
@[simp, grind =] theorem trace_expectedSingleRyState {D : ℕ} (μ σ : Fin D → ℝ) :
    (expectedSingleRyState μ σ).trace = 1 := by
  rw [expectedSingleRyState_def]; simp

/-- The expected single-qubit $R_y$-encoded state is positive semidefinite. -/
theorem posSemidef_expectedSingleRyState {D : ℕ} (μ σ : Fin D → ℝ) :
    (expectedSingleRyState μ σ).PosSemidef := by
  set r : ℝ := Real.exp (-(∑ d : Fin D, (σ d) ^ 2) / 2)
  set θ : ℝ := ∑ d : Fin D, μ d
  have hdecomp :
      expectedSingleRyState μ σ =
        ((1 + r) / 2 : ℝ) • (rotY θ * singleZeroState * (rotY θ)ᴴ) +
          ((1 - r) / 2 : ℝ) •
            (rotY (θ + Real.pi) * singleZeroState * (rotY (θ + Real.pi))ᴴ) := by
    rw [rotY_singleZeroState_conjTranspose, rotY_singleZeroState_conjTranspose,
      Real.cos_add_pi, Real.sin_add_pi, expectedSingleRyState_def]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [r, θ, Complex.real_smul, -Complex.ofReal_cos, -Complex.ofReal_sin,
        -Complex.ofReal_exp] <;>
      ring
  have hr_pos : 0 ≤ r := Real.exp_nonneg _
  have hr_le_one : r ≤ 1 := by
    refine Real.exp_le_one_iff.mpr ?_
    have hsum : 0 ≤ ∑ d : Fin D, (σ d) ^ 2 := Finset.sum_nonneg fun d _ ↦ sq_nonneg (σ d)
    linarith
  rw [hdecomp]
  exact ((posSemidef_rotY_singleZeroState θ).smul (by linarith)).add
    ((posSemidef_rotY_singleZeroState (θ + Real.pi)).smul (by linarith))

/-- The expected single-qubit $R_y$-encoded state is a valid quantum density matrix. -/
theorem isDensityMatrix_expectedSingleRyState {D : ℕ} (μ σ : Fin D → ℝ) :
    (expectedSingleRyState μ σ).IsDensityMatrix :=
  Matrix.isDensityMatrix_iff.mpr
    ⟨posSemidef_expectedSingleRyState μ σ, trace_expectedSingleRyState μ σ⟩

private lemma continuous_singleRyEncodedState_entry {D : ℕ} (r c : Fin 2) :
    Continuous (fun x : Fin D → ℝ ↦ singleRyEncodedState x r c) := by
  fin_cases r <;> fin_cases c <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, singleRyEncodedState_zero_zero,
      singleRyEncodedState_zero_one, singleRyEncodedState_one_zero,
      singleRyEncodedState_one_one] <;>
    fun_prop

private lemma norm_singleRyEncodedState_entry_le_one {D : ℕ} (x : Fin D → ℝ) (r c : Fin 2) :
    ‖singleRyEncodedState x r c‖ ≤ 1 := by
  have hcos := abs_le.mp (Real.abs_cos_le_one (∑ d : Fin D, x d))
  have hsin := Real.abs_sin_le_one (∑ d : Fin D, x d)
  have habs (u : ℝ) (hu : |u| ≤ 2) : ‖((1 / 2 : ℝ) : ℂ) * (u : ℂ)‖ ≤ 1 := by
    rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by norm_num)]
    linarith
  fin_cases r <;> fin_cases c
  · simp only [Fin.zero_eta, Fin.isValue, singleRyEncodedState_zero_zero,
      ← Complex.ofReal_one, ← Complex.ofReal_add]
    exact habs _ (abs_le.mpr ⟨by linarith, by linarith⟩)
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, singleRyEncodedState_zero_one]
    exact habs _ (by linarith)
  · simp only [Fin.mk_one, Fin.zero_eta, Fin.isValue, singleRyEncodedState_one_zero]
    exact habs _ (by linarith)
  · simp only [Fin.mk_one, Fin.isValue, singleRyEncodedState_one_one,
      ← Complex.ofReal_one, ← Complex.ofReal_sub]
    exact habs _ (abs_le.mpr ⟨by linarith, by linarith⟩)

/-- For any a.e.-measurable random vector $X : \mathrm{Fin}\,D \to \Omega \to \mathbb{R}$ on a
finite measure space, each matrix entry of the single-qubit $R_y$-encoded state
`singleRyEncodedState (X · ω)` is Bochner integrable. -/
theorem integrable_singleRyEncodedState_apply {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {D : ℕ} {X : Fin D → Ω → ℝ}
    (hX : ∀ d : Fin D, AEMeasurable (X d) P) (r c : Fin 2) :
    Integrable (fun ω ↦ singleRyEncodedState (fun d ↦ X d ω) r c) P :=
  integrable_matrix_apply_of_norm_bound
    (M := fun ω ↦ singleRyEncodedState (fun d ↦ X d ω))
    (fun r' c' ↦ (continuous_singleRyEncodedState_entry r' c').aemeasurable.comp_aemeasurable
      (AEMeasurable.of_eval hX))
    (fun _ r' c' ↦ norm_singleRyEncodedState_entry_le_one _ r' c') r c

/-- For mutually independent Gaussian random variables
$X_d \sim \mathcal{N}(\mu_d, \sigma_d^2)$, the Bochner expectation of the single-qubit
$R_y$-encoded state is `expectedSingleRyState μ σ`. -/
theorem integral_singleRyEncodedState_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {D : ℕ} {X : Fin D → Ω → ℝ} {μ σ : Fin D → ℝ}
    (hX_indep : iIndepFun X P)
    (hX_law : ∀ d : Fin D, HasLaw (X d) (gaussianReal (μ d) ⟨(σ d) ^ 2, sq_nonneg (σ d)⟩) P) :
    ∫ ω, singleRyEncodedState (fun d ↦ X d ω) ∂P = expectedSingleRyState μ σ := by
  have : IsProbabilityMeasure P := hX_indep.isProbabilityMeasure
  let v : Fin D → ℝ≥0 := fun d ↦ ⟨(σ d) ^ 2, sq_nonneg (σ d)⟩
  have hsum_law := hasLaw_sum_gaussianReal_of_iIndepFun (v := v) hX_indep hX_law Finset.univ
  have hv : ((∑ d : Fin D, v d : ℝ≥0) : ℝ) = ∑ d : Fin D, (σ d) ^ 2 := by
    rw [NNReal.coe_sum]; rfl
  have hcos_int := HasLaw.integrable_cos_gaussianReal_nnreal hsum_law
  have hcos_eq : ∫ ω, Real.cos (∑ d : Fin D, X d ω) ∂P =
      Real.exp (-(∑ d : Fin D, (σ d) ^ 2) / 2) * Real.cos (∑ d : Fin D, μ d) := by
    rw [HasLaw.integral_cos_gaussianReal_nnreal hsum_law, hv]
  have hsin_eq : ∫ ω, Real.sin (∑ d : Fin D, X d ω) ∂P =
      Real.exp (-(∑ d : Fin D, (σ d) ^ 2) / 2) * Real.sin (∑ d : Fin D, μ d) := by
    rw [HasLaw.integral_sin_gaussianReal_nnreal hsum_law, hv]
  have hint := integrable_singleRyEncodedState_apply (fun d ↦ (hX_law d).aemeasurable)
  ext r c; rw [matrix_integral_apply hint r c]
  fin_cases r <;> fin_cases c
  · simp only [Fin.zero_eta, Fin.isValue, singleRyEncodedState_zero_zero,
      expectedSingleRyState_zero_zero]
    rw [integral_const_mul, integral_add (integrable_const _) hcos_int.ofReal,
      integral_const, probReal_univ, one_smul, integral_complex_ofReal, hcos_eq]
    push_cast; rfl
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, singleRyEncodedState_zero_one,
      expectedSingleRyState_zero_one]
    rw [integral_const_mul, integral_complex_ofReal, hsin_eq]; push_cast; rfl
  · simp only [Fin.mk_one, Fin.zero_eta, Fin.isValue, singleRyEncodedState_one_zero,
      expectedSingleRyState_one_zero]
    rw [integral_const_mul, integral_complex_ofReal, hsin_eq]; push_cast; rfl
  · simp only [Fin.mk_one, Fin.isValue, singleRyEncodedState_one_one,
      expectedSingleRyState_one_one]
    rw [integral_const_mul, integral_sub (integrable_const _) hcos_int.ofReal,
      integral_const, probReal_univ, one_smul, integral_complex_ofReal, hcos_eq]
    push_cast; rfl

private lemma trace_expectedSingleRyState_sq_complex {D : ℕ} (μ σ : Fin D → ℝ) :
    (expectedSingleRyState μ σ * expectedSingleRyState μ σ).trace =
      (((1 / 2 : ℝ) * (1 + Real.exp (-(∑ d : Fin D, (σ d) ^ 2))) : ℝ) : ℂ) := by
  let s : ℝ := ∑ d : Fin D, (σ d) ^ 2
  let θ : ℝ := ∑ d : Fin D, μ d
  have hexp : Real.exp (-s / 2) ^ 2 = Real.exp (-s) := by rw [sq, ← Real.exp_add]; ring_nf
  have halg :
      (1 / 2 : ℝ) * (1 / 2 : ℝ) *
          ((1 + Real.exp (-s / 2) * Real.cos θ) ^ 2 + 2 * (Real.exp (-s / 2) * Real.sin θ) ^ 2 +
            (1 - Real.exp (-s / 2) * Real.cos θ) ^ 2) =
        (1 / 2 : ℝ) * (1 + Real.exp (-s)) := by
    calc
      _ = (1 / 2 : ℝ) * (1 + Real.exp (-s / 2) ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2)) := by
        ring
      _ = (1 / 2 : ℝ) * (1 + Real.exp (-s)) := by
        rw [Real.cos_sq_add_sin_sq, mul_one, hexp]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
    expectedSingleRyState_zero_zero, expectedSingleRyState_zero_one,
    expectedSingleRyState_one_zero, expectedSingleRyState_one_one]
  dsimp only [s, θ] at halg
  rw [← halg]
  push_cast
  ring

/-- Exact purity formula for the expected single-qubit $R_y$-encoded state:
$\mathrm{Re}\,\mathrm{Tr}(\mathbb{E}[\rho(\bm{x}_j)]^2) =
\frac{1}{2}\left(1 + \mathrm{e}^{-\sum_{d=0}^{D-1} \sigma_d^2}\right)$. -/
theorem trace_expectedSingleRyState_sq {D : ℕ} (μ σ : Fin D → ℝ) :
    ((expectedSingleRyState μ σ * expectedSingleRyState μ σ).trace).re =
      (1 / 2 : ℝ) * (1 + Real.exp (-(∑ d : Fin D, (σ d) ^ 2))) := by
  rw [trace_expectedSingleRyState_sq_complex, Complex.ofReal_re]

/-- When all standard deviations satisfy $\sigma_d \ge \sigma_0 \ge 0$, the purity of the expected
single-qubit $R_y$-encoded state is upper-bounded by
$\frac{1}{2}(1 + \mathrm{e}^{-D \sigma_0^2})$. -/
theorem trace_expectedSingleRyState_sq_le {D : ℕ} (μ σ : Fin D → ℝ) {σ₀ : ℝ}
    (hσ₀ : 0 ≤ σ₀) (hσ : ∀ d : Fin D, σ₀ ≤ σ d) :
    ((expectedSingleRyState μ σ * expectedSingleRyState μ σ).trace).re ≤
      (1 / 2 : ℝ) * (1 + Real.exp (-(D : ℝ) * σ₀ ^ 2)) := by
  rw [trace_expectedSingleRyState_sq]
  have hsum : (D : ℝ) * σ₀ ^ 2 ≤ ∑ d : Fin D, (σ d) ^ 2 := by
    calc
      (D : ℝ) * σ₀ ^ 2 = ∑ _d : Fin D, σ₀ ^ 2 := by simp
      _ ≤ ∑ d : Fin D, (σ d) ^ 2 :=
        Finset.sum_le_sum fun d _ ↦ sq_le_sq' (by linarith [hσ d]) (hσ d)
  have hexp : Real.exp (-(∑ d : Fin D, (σ d) ^ 2)) ≤ Real.exp (-(D : ℝ) * σ₀ ^ 2) :=
    Real.exp_le_exp.mpr (by linarith)
  linarith

/-! ### Multi-Qubit $R_y$-Only Encoding Circuit and Concentration Bound -/

/-- The $n$-qubit, depth-$D$ $R_y$-only encoded pure state density matrix
$\rho(\bm{x}) = \bigotimes_{j=0}^{n-1} \rho(\bm{x}_j)$. -/
noncomputable def ryEncodedState {n D : ℕ} (x : Fin n → Fin D → ℝ) :
    Matrix (QubitIndex n) (QubitIndex n) ℂ :=
  Matrix.piKronecker (fun j ↦ singleRyEncodedState (x j))

/-- Definitional expansion of `ryEncodedState`. -/
theorem ryEncodedState_def {n D : ℕ} (x : Fin n → Fin D → ℝ) :
    ryEncodedState x = Matrix.piKronecker (fun j ↦ singleRyEncodedState (x j)) := by rfl

/-- Entrywise formula for `ryEncodedState`. -/
@[simp, grind =] theorem ryEncodedState_apply {n D : ℕ} (x : Fin n → Fin D → ℝ)
    (r c : QubitIndex n) :
    ryEncodedState x r c = ∏ j : Fin n, singleRyEncodedState (x j) (r j) (c j) := by
  rw [ryEncodedState_def, Matrix.piKronecker_apply]

/-- By angle additivity and multiplicativity of `Matrix.piKronecker`, the depth-$D$ circuit
product of $n$-qubit $R_y$-rotation layers equals
`Matrix.piKronecker (fun j ↦ rotYDepthGate (x j))`. -/
theorem list_prod_piKronecker_rotY {n D : ℕ} (x : Fin n → Fin D → ℝ) :
    (List.ofFn (fun d : Fin D ↦ Matrix.piKronecker (fun j : Fin n ↦ rotY (x j d)))).prod =
      Matrix.piKronecker (fun j : Fin n ↦ rotYDepthGate (x j)) := by
  induction D with
  | zero => simp [rotYDepthGate_def]
  | succ D ih =>
    rw [List.ofFn_succ, List.prod_cons, ih (fun j d ↦ x j d.succ), Matrix.piKronecker_mul]
    congr 1; funext j
    rw [rotYDepthGate_def, rotYDepthGate_def, rotY_add, Fin.sum_univ_succ]

/-- The $n$-qubit $R_y$-encoded state equals the unitary evolution of `zeroState n` under the
tensor product of single-qubit depth-$D$ $R_y$ gates. -/
theorem ryEncodedState_eq_evolveState {n D : ℕ} (x : Fin n → Fin D → ℝ) :
    ryEncodedState x =
      evolveState (Matrix.piKronecker (fun j ↦ rotYDepthGate (x j))) (zeroState n) := by
  rw [ryEncodedState_def, evolveState_def, zeroState_eq_piKronecker,
    Matrix.piKronecker_conjTranspose, Matrix.piKronecker_mul, Matrix.piKronecker_mul]
  simp_rw [singleRyEncodedState_def, rotYDepthGate_def]

/-- The average $n$-qubit, depth-$D$ $R_y$-only encoded state
$\bar{\rho} = \bigotimes_{j=0}^{n-1} \mathbb{E}[\rho(\bm{x}_j)]$ under independent Gaussian
inputs $x_{j,d} \sim \mathcal{N}(\mu_{j,d}, \sigma_{j,d}^2)$. -/
noncomputable def expectedRyEncodedState {n D : ℕ} (μ σ : Fin n → Fin D → ℝ) :
    Matrix (QubitIndex n) (QubitIndex n) ℂ :=
  Matrix.piKronecker (fun j ↦ expectedSingleRyState (μ j) (σ j))

/-- Definitional expansion of `expectedRyEncodedState`. -/
theorem expectedRyEncodedState_def {n D : ℕ} (μ σ : Fin n → Fin D → ℝ) :
    expectedRyEncodedState μ σ =
      Matrix.piKronecker (fun j ↦ expectedSingleRyState (μ j) (σ j)) := by rfl

/-- Entrywise formula for `expectedRyEncodedState`. -/
@[simp, grind =] theorem expectedRyEncodedState_apply {n D : ℕ} (μ σ : Fin n → Fin D → ℝ)
    (r c : QubitIndex n) :
    expectedRyEncodedState μ σ r c =
      ∏ j : Fin n, expectedSingleRyState (μ j) (σ j) (r j) (c j) := by
  rw [expectedRyEncodedState_def, Matrix.piKronecker_apply]

/-- Every $n$-qubit $R_y$-encoded state `ryEncodedState x` is a valid quantum density matrix. -/
theorem isDensityMatrix_ryEncodedState {n D : ℕ} (x : Fin n → Fin D → ℝ) :
    (ryEncodedState x).IsDensityMatrix := by
  rw [ryEncodedState_def]
  exact isDensityMatrix_piKronecker fun j ↦ isDensityMatrix_singleRyEncodedState (x j)

/-- The average $n$-qubit $R_y$-encoded state `expectedRyEncodedState μ σ` is a valid quantum
density matrix. -/
theorem isDensityMatrix_expectedRyEncodedState {n D : ℕ} (μ σ : Fin n → Fin D → ℝ) :
    (expectedRyEncodedState μ σ).IsDensityMatrix := by
  rw [expectedRyEncodedState_def]
  exact isDensityMatrix_piKronecker fun j ↦ isDensityMatrix_expectedSingleRyState (μ j) (σ j)

@[simp, grind =] theorem expectedRyEncodedState_conjTranspose {n D : ℕ}
    (μ σ : Fin n → Fin D → ℝ) :
    (expectedRyEncodedState μ σ)ᴴ = expectedRyEncodedState μ σ := by
  rw [expectedRyEncodedState_def, Matrix.piKronecker_conjTranspose]; simp

/-- The average $n$-qubit $R_y$-encoded state `expectedRyEncodedState μ σ` is Hermitian. -/
theorem isHermitian_expectedRyEncodedState {n D : ℕ} (μ σ : Fin n → Fin D → ℝ) :
    (expectedRyEncodedState μ σ).IsHermitian :=
  expectedRyEncodedState_conjTranspose μ σ

/-- The trace of the average $n$-qubit $R_y$-encoded state `expectedRyEncodedState μ σ` is $1$. -/
@[simp, grind =] theorem trace_expectedRyEncodedState {n D : ℕ} (μ σ : Fin n → Fin D → ℝ) :
    (expectedRyEncodedState μ σ).trace = 1 :=
  (isDensityMatrix_expectedRyEncodedState μ σ).trace

/-- For any a.e.-measurable random array of real-valued functions $X$ indexed by
$\mathrm{Fin}\,n \times \mathrm{Fin}\,D$ on a finite measure space, each matrix entry of the
$n$-qubit $R_y$-encoded state `ryEncodedState (fun j d ↦ X (j, d) ω)` is Bochner integrable. -/
theorem integrable_ryEncodedState_apply {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {n D : ℕ} {X : Fin n × Fin D → Ω → ℝ}
    (hX : ∀ p : Fin n × Fin D, AEMeasurable (X p) P) (r c : QubitIndex n) :
    Integrable (fun ω ↦ ryEncodedState (fun j d ↦ X (j, d) ω) r c) P := by
  simp only [ryEncodedState_apply]
  refine Integrable.of_bound
    (Finset.aestronglyMeasurable_fun_prod Finset.univ fun j _ ↦
      (integrable_singleRyEncodedState_apply (fun d ↦ hX (j, d))
        (r j) (c j)).aestronglyMeasurable)
    1 (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _)
    (fun j _ ↦ norm_singleRyEncodedState_entry_le_one _ (r j) (c j))

/-- For mutually independent Gaussian random variables
$X_{j,d} \sim \mathcal{N}(\mu_{j,d}, \sigma_{j,d}^2)$, the Bochner expectation of the $n$-qubit
$R_y$-encoded state `ryEncodedState` equals `expectedRyEncodedState μ σ`. -/
theorem integral_ryEncodedState_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {n D : ℕ} {X : Fin n × Fin D → Ω → ℝ} {μ σ : Fin n → Fin D → ℝ}
    (hX_indep : iIndepFun X P)
    (hX_law : ∀ j d, HasLaw (X (j, d))
      (gaussianReal (μ j d) ⟨(σ j d) ^ 2, sq_nonneg (σ j d)⟩) P) :
    ∫ ω, ryEncodedState (fun j d ↦ X (j, d) ω) ∂P = expectedRyEncodedState μ σ := by
  have : IsProbabilityMeasure P := hX_indep.isProbabilityMeasure
  have hmX : ∀ p, AEMeasurable (X p) P := fun p ↦ (hX_law p.1 p.2).aemeasurable
  ext r c
  rw [matrix_integral_apply (integrable_ryEncodedState_apply hmX) r c,
    expectedRyEncodedState_apply]
  simp only [ryEncodedState_apply]
  rw [integral_finset_prod_of_iIndepFun_fun hX_indep hmX
    (fun j y ↦ singleRyEncodedState y (r j) (c j))
    (fun j ↦ continuous_singleRyEncodedState_entry (r j) (c j)) Finset.univ]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hj_indep := hX_indep.precomp (fun d₁ d₂ h ↦ (Prod.mk.injEq j d₁ j d₂).mp h |>.2)
  have hj_int := integrable_singleRyEncodedState_apply (fun d ↦ (hX_law j d).aemeasurable)
  rw [← matrix_integral_apply hj_int (r j) (c j),
    integral_singleRyEncodedState_eq hj_indep (fun d ↦ hX_law j d)]

/-- Exact multi-qubit purity formula for the average $n$-qubit $R_y$-encoded state:
$\mathrm{Re}\,\mathrm{Tr}(\bar{\rho}^2) =
\prod_{j=0}^{n-1} \frac{1}{2}\left(1 + \mathrm{e}^{-\sum_{d=0}^{D-1} \sigma_{j,d}^2}\right)$. -/
theorem trace_expectedRyEncodedState_sq {n D : ℕ} (μ σ : Fin n → Fin D → ℝ) :
    ((expectedRyEncodedState μ σ * expectedRyEncodedState μ σ).trace).re =
      ∏ j : Fin n, ((1 / 2 : ℝ) * (1 + Real.exp (-(∑ d : Fin D, (σ j d) ^ 2)))) := by
  have htrace :
      (expectedRyEncodedState μ σ * expectedRyEncodedState μ σ).trace =
        ((∏ j : Fin n,
          ((1 / 2 : ℝ) * (1 + Real.exp (-(∑ d : Fin D, (σ j d) ^ 2)))) : ℝ) : ℂ) := by
    rw [expectedRyEncodedState_def, Matrix.piKronecker_mul, Matrix.trace_piKronecker]
    simp_rw [trace_expectedSingleRyState_sq_complex]; push_cast; rfl
  rw [htrace, Complex.ofReal_re]

/-- Exact formula for the Petz-Rényi $2$-divergence between the average $n$-qubit $R_y$-encoded
state $\bar{\rho}$ and the maximally mixed state $\mathbbm{1} = I / 2^n$:
$D_2(\bar{\rho} \| \mathbbm{1}) =
\log_2 \prod_{j=0}^{n-1} \left(1 + \mathrm{e}^{-\sum_{d=0}^{D-1} \sigma_{j,d}^2}\right)$. -/
theorem petzRenyiD2_expectedRyEncodedState_eq {n D : ℕ} (μ σ : Fin n → Fin D → ℝ) :
    petzRenyiD2 (expectedRyEncodedState μ σ) (maxMixedState n) =
      log2 (∏ j : Fin n, (1 + Real.exp (-(∑ d : Fin D, (σ j d) ^ 2)))) := by
  rw [petzRenyiD2_maxMixedState, trace_expectedRyEncodedState_sq]
  congr 1; rw [show (2 : ℝ) ^ n = ∏ _j : Fin n, (2 : ℝ) by simp, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ ↦ by ring

/-- The Petz-Rényi $2$-divergence between the average $n$-qubit $R_y$-encoded state $\bar{\rho}$
and the maximally mixed state $\mathbbm{1} = I / 2^n$ is nonnegative. -/
theorem petzRenyiD2_expectedRyEncodedState_nonneg {n D : ℕ} (μ σ : Fin n → Fin D → ℝ) :
    0 ≤ petzRenyiD2 (expectedRyEncodedState μ σ) (maxMixedState n) := by
  rw [petzRenyiD2_expectedRyEncodedState_eq, ← log2_one]
  exact log2_le_log2 zero_lt_one <|
    Finset.one_le_prod₀ fun _ _ ↦ le_add_of_nonneg_right (by positivity)

/-- Concentration bound for the $n$-qubit, depth-$D$ $R_y$-only data encoding circuit:
when each Gaussian input standard deviation satisfies $\sigma_{j,d} \ge \sigma_0 \ge 0$, the
Petz-Rényi $2$-divergence between the average encoded state $\bar{\rho}$ and the maximally mixed
state $\mathbbm{1} = I / 2^n$ satisfies
$D_2(\bar{\rho} \| \mathbbm{1}) \le n \log_2(1 + \mathrm{e}^{-D \sigma_0^2})$. -/
theorem petzRenyiD2_expectedRyEncodedState_le {n D : ℕ} (μ σ : Fin n → Fin D → ℝ) {σ₀ : ℝ}
    (hσ₀ : 0 ≤ σ₀) (hσ : ∀ j d, σ₀ ≤ σ j d) :
    petzRenyiD2 (expectedRyEncodedState μ σ) (maxMixedState n) ≤
      (n : ℝ) * log2 (1 + Real.exp (-(D : ℝ) * σ₀ ^ 2)) := by
  rw [petzRenyiD2_expectedRyEncodedState_eq]
  have hprod_pos : 0 < ∏ j : Fin n, (1 + Real.exp (-(∑ d : Fin D, (σ j d) ^ 2))) :=
    Finset.prod_pos fun _ _ ↦ by positivity
  have hle (j : Fin n) :
      1 + Real.exp (-(∑ d : Fin D, (σ j d) ^ 2)) ≤ 1 + Real.exp (-(D : ℝ) * σ₀ ^ 2) := by
    have h := trace_expectedSingleRyState_sq_le (μ j) (σ j) hσ₀ (hσ j)
    rw [trace_expectedSingleRyState_sq] at h
    linarith
  have hprod_le :
      ∏ j : Fin n, (1 + Real.exp (-(∑ d : Fin D, (σ j d) ^ 2))) ≤
        (1 + Real.exp (-(D : ℝ) * σ₀ ^ 2)) ^ n := by
    calc ∏ j : Fin n, (1 + Real.exp (-(∑ d : Fin D, (σ j d) ^ 2)))
        ≤ ∏ _j : Fin n, (1 + Real.exp (-(D : ℝ) * σ₀ ^ 2)) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦ hle j
      _ = (1 + Real.exp (-(D : ℝ) * σ₀ ^ 2)) ^ n := by simp
  calc log2 (∏ j : Fin n, (1 + Real.exp (-(∑ d : Fin D, (σ j d) ^ 2))))
      ≤ log2 ((1 + Real.exp (-(D : ℝ) * σ₀ ^ 2)) ^ n) := log2_le_log2 hprod_pos hprod_le
    _ = (n : ℝ) * log2 (1 + Real.exp (-(D : ℝ) * σ₀ ^ 2)) := by
      rw [log2_def, Real.logb_pow, ← log2_def]

/-- Bochner-integral formulation of the $R_y$-only data encoding concentration bound: for mutually
independent Gaussian random variables $X_{j,d} \sim \mathcal{N}(\mu_{j,d}, \sigma_{j,d}^2)$ with
$\sigma_{j,d} \ge \sigma_0 \ge 0$,
$D_2(\mathbb{E}[\rho(X)] \| \mathbbm{1}) \le n \log_2(1 + \mathrm{e}^{-D \sigma_0^2})$. -/
theorem petzRenyiD2_integral_ryEncodedState_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {n D : ℕ} {X : Fin n × Fin D → Ω → ℝ} {μ σ : Fin n → Fin D → ℝ} {σ₀ : ℝ}
    (hX_indep : iIndepFun X P)
    (hX_law : ∀ j d, HasLaw (X (j, d))
      (gaussianReal (μ j d) ⟨(σ j d) ^ 2, sq_nonneg (σ j d)⟩) P)
    (hσ₀ : 0 ≤ σ₀) (hσ : ∀ j d, σ₀ ≤ σ j d) :
    petzRenyiD2 (∫ ω, ryEncodedState (fun j d ↦ X (j, d) ω) ∂P) (maxMixedState n) ≤
      (n : ℝ) * log2 (1 + Real.exp (-(D : ℝ) * σ₀ ^ 2)) := by
  rw [integral_ryEncodedState_eq hX_indep hX_law]
  exact petzRenyiD2_expectedRyEncodedState_le μ σ hσ₀ hσ

/-- Tightness of the $R_y$-only concentration bound: when all Gaussian input standard deviations
are equal to $\sigma_0$, the Petz-Rényi $2$-divergence equals
$n \log_2(1 + \mathrm{e}^{-D \sigma_0^2})$. -/
theorem petzRenyiD2_expectedRyEncodedState_eq_of_const {n D : ℕ}
    (μ : Fin n → Fin D → ℝ) (σ₀ : ℝ) :
    petzRenyiD2 (expectedRyEncodedState μ (fun _ _ ↦ σ₀)) (maxMixedState n) =
      (n : ℝ) * log2 (1 + Real.exp (-(D : ℝ) * σ₀ ^ 2)) := by
  rw [petzRenyiD2_expectedRyEncodedState_eq,
    show (∏ _j : Fin n, (1 + Real.exp (-(∑ _d : Fin D, σ₀ ^ 2)))) =
      (1 + Real.exp (-(D : ℝ) * σ₀ ^ 2)) ^ n by simp [neg_mul],
    log2_def, Real.logb_pow, ← log2_def]

/-- Analytical upper bound for the $R_y$-only concentration rate:
$n \log_2(1 + \mathrm{e}^{-D \sigma_0^2}) \le
\frac{n}{\ln 2} \mathrm{e}^{-D \sigma_0^2}$. -/
theorem mul_log2_one_add_exp_neg_le (n D : ℕ) (σ₀ : ℝ) :
    (n : ℝ) * log2 (1 + Real.exp (-(D : ℝ) * σ₀ ^ 2)) ≤
      (n : ℝ) / Real.log 2 * Real.exp (-(D : ℝ) * σ₀ ^ 2) := by
  have hlog : Real.log (1 + Real.exp (-(D : ℝ) * σ₀ ^ 2)) ≤ Real.exp (-(D : ℝ) * σ₀ ^ 2) := by
    rw [← Real.exp_le_exp, Real.exp_log (by positivity)]
    linarith [Real.add_one_le_exp (Real.exp (-(D : ℝ) * σ₀ ^ 2))]
  have hdiv :
      log2 (1 + Real.exp (-(D : ℝ) * σ₀ ^ 2)) ≤ Real.exp (-(D : ℝ) * σ₀ ^ 2) / Real.log 2 := by
    rw [log2_def, Real.logb]
    exact div_le_div_of_nonneg_right hlog (Real.log_pos one_lt_two).le
  calc (n : ℝ) * log2 (1 + Real.exp (-(D : ℝ) * σ₀ ^ 2))
      ≤ (n : ℝ) * (Real.exp (-(D : ℝ) * σ₀ ^ 2) / Real.log 2) :=
        mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg n)
    _ = (n : ℝ) / Real.log 2 * Real.exp (-(D : ℝ) * σ₀ ^ 2) := by ring

/-- Combined exponential decay upper bound for the $R_y$-only data encoding circuit:
$D_2(\bar{\rho} \| \mathbbm{1}) \le \frac{n}{\ln 2} \mathrm{e}^{-D \sigma_0^2}$. -/
theorem petzRenyiD2_expectedRyEncodedState_le_exp {n D : ℕ} (μ σ : Fin n → Fin D → ℝ) {σ₀ : ℝ}
    (hσ₀ : 0 ≤ σ₀) (hσ : ∀ j d, σ₀ ≤ σ j d) :
    petzRenyiD2 (expectedRyEncodedState μ σ) (maxMixedState n) ≤
      (n : ℝ) / Real.log 2 * Real.exp (-(D : ℝ) * σ₀ ^ 2) :=
  (petzRenyiD2_expectedRyEncodedState_le μ σ hσ₀ hσ).trans (mul_log2_one_add_exp_neg_le n D σ₀)

/-- Tangent lower bound for $t \mapsto \log_2(1 + \mathrm{e}^{-t})$ at $t = 0$:
$1 - \frac{t}{2 \ln 2} \le \log_2(1 + \mathrm{e}^{-t})$ for all $t \in \mathbb{R}$. -/
theorem one_sub_div_two_log_two_le_log2_one_add_exp_neg (t : ℝ) :
    1 - t / (2 * Real.log 2) ≤ log2 (1 + Real.exp (-t)) := by
  have hexp_sq : Real.exp (-t / 2) ^ 2 = Real.exp (-t) := by rw [sq, ← Real.exp_add]; ring_nf
  have hle : 2 * Real.exp (-t / 2) ≤ 1 + Real.exp (-t) := by
    have hsq : 0 ≤ 1 - 2 * Real.exp (-t / 2) + Real.exp (-t) := by
      rw [← hexp_sq]; nlinarith [sq_nonneg (1 - Real.exp (-t / 2))]
    linarith
  have hlog_le : Real.log (2 * Real.exp (-t / 2)) ≤ Real.log (1 + Real.exp (-t)) :=
    Real.log_le_log (by positivity) hle
  rw [Real.log_mul two_ne_zero (Real.exp_ne_zero _), Real.log_exp] at hlog_le
  rw [log2_def, Real.logb, le_div_iff₀ (Real.log_pos one_lt_two)]
  calc (1 - t / (2 * Real.log 2)) * Real.log 2 = Real.log 2 + (-t / 2) := by field_simp; ring
    _ ≤ Real.log (1 + Real.exp (-t)) := hlog_le

/-- Small-depth linear tangent lower bound for the $R_y$-only upper bound:
$n\left(1 - \frac{D \sigma_0^2}{2 \ln 2}\right) \le n \log_2(1 + \mathrm{e}^{-D \sigma_0^2})$. -/
theorem linear_le_mul_log2_one_add_exp_neg (n D : ℕ) (σ₀ : ℝ) :
    (n : ℝ) * (1 - (D : ℝ) * σ₀ ^ 2 / (2 * Real.log 2)) ≤
      (n : ℝ) * log2 (1 + Real.exp (-(D : ℝ) * σ₀ ^ 2)) := by
  have h := one_sub_div_two_log_two_le_log2_one_add_exp_neg ((D : ℝ) * σ₀ ^ 2)
  rw [← neg_mul] at h
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n)

/-- For equal Gaussian standard deviations $\sigma_{j,d} = \sigma_0$, the exact Petz-Rényi
$2$-divergence is bounded below by its small-depth linear tangent approximation. -/
theorem linear_le_petzRenyiD2_expectedRyEncodedState_of_const {n D : ℕ}
    (μ : Fin n → Fin D → ℝ) (σ₀ : ℝ) :
    (n : ℝ) * (1 - (D : ℝ) * σ₀ ^ 2 / (2 * Real.log 2)) ≤
      petzRenyiD2 (expectedRyEncodedState μ (fun _ _ ↦ σ₀)) (maxMixedState n) := by
  rw [petzRenyiD2_expectedRyEncodedState_eq_of_const]
  exact linear_le_mul_log2_one_add_exp_neg n D σ₀

end Papers.arxiv_2206_08273
