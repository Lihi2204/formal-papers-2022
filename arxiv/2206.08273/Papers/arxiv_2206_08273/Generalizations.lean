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

public import Papers.arxiv_2206_08273.GeneralCircuit

/-!
# Eq. (7) Approximations and General Two-Axis Rotation Concentration

Formalizes under standard Lean axioms the two-sided analytical approximations to Theorem 2 in
Eq. (7), the $R_x$ Pauli transition matrix `rotXTransition`, and the full Generalization (I) /
Section 2.2 $U2$ concentration theorem covering all six ordered pairs of distinct Pauli rotation
axes from *Concentration of Data Encoding in Parameterized Quantum Circuits* (`arXiv:2206.08273v1`,
Section 2.2, Eq. (7), line 304, and Appendix B Generalization (I), line 1086).

## Main declarations

- Eq. (7) analytical bounds: `log2_one_add_two_pow_sub_one_mul_exp_neg_le`,
  `petzRenyiD2_expectedU3EtgState_le_exp`, `petzRenyiD2_integral_u3EtgEncodedState_le_exp`,
  `sub_div_log_two_le_log2_one_add_two_pow_sub_one_mul_exp_neg`.
- $R_x$ Pauli conjugation and transition matrix: `rotX_mul_pauliI_mul_conjTranspose`,
  `rotX_mul_pauliX_mul_conjTranspose`, `rotX_mul_pauliZ_mul_conjTranspose`,
  `rotX_mul_pauliY_mul_conjTranspose`, `rotXTransition`, `pauliTransition1_rotX`,
  `integral_pauliTransition1_rotX`.
- Unified two-distinct-Pauli-axis rotation layer (all 6 ordered pairs): `rotAxis`,
  `rotAxisTransition`, `twoRotGate`, `twoRotEtgUnitary`, `twoRotEtgEncodedState`,
  `twoRotTransitionMatrix`, `expectedTwoRotEtgState`, `integral_twoRotEtgEncodedState_eq`,
  `posSemidef_twoRotTransitionMatrix_subblock_le`, `petzRenyiD2_expectedTwoRotEtgState_le`,
  `petzRenyiD2_integral_twoRotEtgEncodedState_le`.
- Explicit two-rotation circuit specializations: `gateRzRy`, `gateRyRz`, `gateRxRy`, `gateRyRx`,
  `gateRxRz`, `gateRzRx`, and their corresponding `petzRenyiD2_integral_*EtgEncodedState_le`
  concentration theorems.

## Source correspondence

- Section 2.2, Eq. (7) (`arXiv_v1.tex` lines 295–302):
  `log2_one_add_two_pow_sub_one_mul_exp_neg_le`, `petzRenyiD2_expectedU3EtgState_le_exp`,
  `petzRenyiD2_integral_u3EtgEncodedState_le_exp`,
  `sub_div_log_two_le_log2_one_add_two_pow_sub_one_mul_exp_neg`.
- Section 2.2 (`U2` remark, `arXiv_v1.tex` line 304) & Appendix B Generalization (I)
  (`arXiv_v1.tex` line 1086): `rotXTransition`, `twoRotGate`, `twoRotEtgEncodedState`,
  `petzRenyiD2_expectedTwoRotEtgState_le`, `petzRenyiD2_integral_twoRotEtgEncodedState_le`, and
  the six ordered pair theorems (`rzRy`, `ryRz`, `rxRy`, `ryRx`, `rxRz`, `rzRx`).
-/

public section

namespace Papers.arxiv_2206_08273

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal ComplexOrder Matrix.Norms.L2Operator

/-! ### Analytical Approximations for Theorem 2 (Eq. (7)) -/

/-- Large-depth exponential decay upper bound for Theorem 2:
$\log_2(1 + (2^n - 1)\mathrm{e}^{-D \sigma_0^2}) \le
\frac{2^n - 1}{\ln 2}\mathrm{e}^{-D \sigma_0^2}$. -/
theorem log2_one_add_two_pow_sub_one_mul_exp_neg_le (n D : ℕ) (σ₀ : ℝ) :
    log2 (1 + ((2 : ℝ) ^ n - 1) * Real.exp (-(D : ℝ) * σ₀ ^ 2)) ≤
      ((2 : ℝ) ^ n - 1) / Real.log 2 * Real.exp (-(D : ℝ) * σ₀ ^ 2) := by
  have h2n : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have hy : 0 ≤ ((2 : ℝ) ^ n - 1) * Real.exp (-(D : ℝ) * σ₀ ^ 2) :=
    mul_nonneg (sub_nonneg.mpr h2n) (Real.exp_nonneg _)
  have hlog : Real.log (1 + ((2 : ℝ) ^ n - 1) * Real.exp (-(D : ℝ) * σ₀ ^ 2)) ≤
      ((2 : ℝ) ^ n - 1) * Real.exp (-(D : ℝ) * σ₀ ^ 2) := by
    rw [← Real.exp_le_exp, Real.exp_log (by linarith)]
    linarith [Real.add_one_le_exp (((2 : ℝ) ^ n - 1) * Real.exp (-(D : ℝ) * σ₀ ^ 2))]
  rw [log2_def, Real.logb]
  exact (div_le_div_of_nonneg_right hlog (Real.log_pos one_lt_two).le).trans_eq (by ring)

/-- Combined exponential decay upper bound for `expectedU3EtgState` (Eq. (7)):
$D_2(\bar{\rho} \| \mathbbm{1}) \le \frac{2^n - 1}{\ln 2} \mathrm{e}^{-D \sigma_0^2}$. -/
theorem petzRenyiD2_expectedU3EtgState_le_exp {n D : ℕ} (μ σ : Fin n → Fin D → Fin 3 → ℝ)
    {Etg : Fin (D - 1) → Matrix (QubitIndex n) (QubitIndex n) ℂ}
    (hEtg : ∀ i, (Etg i)ᴴ * Etg i = 1) {σ₀ : ℝ} (hσ₀ : 0 ≤ σ₀) (hσ : ∀ j d k, σ₀ ≤ σ j d k) :
    petzRenyiD2 (expectedU3EtgState n D μ σ Etg) (maxMixedState n) ≤
      ((2 : ℝ) ^ n - 1) / Real.log 2 * Real.exp (-(D : ℝ) * σ₀ ^ 2) :=
  (petzRenyiD2_expectedU3EtgState_le μ σ hEtg hσ₀ hσ).trans
    (log2_one_add_two_pow_sub_one_mul_exp_neg_le n D σ₀)

/-- Combined exponential decay upper bound for the Bochner-averaged $U3$-Etg state (Eq. (7)). -/
theorem petzRenyiD2_integral_u3EtgEncodedState_le_exp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {n D : ℕ} {X : Fin n × Fin D × Fin 3 → Ω → ℝ}
    {μ σ : Fin n → Fin D → Fin 3 → ℝ}
    {Etg : Fin (D - 1) → Matrix (QubitIndex n) (QubitIndex n) ℂ} (hX_indep : iIndepFun X P)
    (hX_law : ∀ j d k, HasLaw (X (j, d, k))
      (gaussianReal (μ j d k) ⟨(σ j d k) ^ 2, sq_nonneg (σ j d k)⟩) P)
    (hEtg : ∀ i, (Etg i)ᴴ * Etg i = 1) {σ₀ : ℝ} (hσ₀ : 0 ≤ σ₀) (hσ : ∀ j d k, σ₀ ≤ σ j d k) :
    petzRenyiD2 (∫ ω, u3EtgEncodedState (fun j d k ↦ X (j, d, k) ω) Etg ∂P) (maxMixedState n) ≤
      ((2 : ℝ) ^ n - 1) / Real.log 2 * Real.exp (-(D : ℝ) * σ₀ ^ 2) :=
  (petzRenyiD2_integral_u3EtgEncodedState_le hX_indep hX_law hEtg hσ₀ hσ).trans
    (log2_one_add_two_pow_sub_one_mul_exp_neg_le n D σ₀)

/-- Small-depth linear lower bound for Theorem 2's upper bound (Eq. (7)):
$n - \frac{D \sigma_0^2}{\ln 2} \le \log_2(1 + (2^n - 1)\mathrm{e}^{-D \sigma_0^2})$. -/
theorem sub_div_log_two_le_log2_one_add_two_pow_sub_one_mul_exp_neg (n D : ℕ) (σ₀ : ℝ) :
    (n : ℝ) - (D : ℝ) * σ₀ ^ 2 / Real.log 2 ≤
      log2 (1 + ((2 : ℝ) ^ n - 1) * Real.exp (-(D : ℝ) * σ₀ ^ 2)) := by
  have hexp1 : Real.exp (-(D : ℝ) * σ₀ ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg D)) (sq_nonneg σ₀))
  have hmul : (2 : ℝ) ^ n * Real.exp (-(D : ℝ) * σ₀ ^ 2) ≤
      1 + ((2 : ℝ) ^ n - 1) * Real.exp (-(D : ℝ) * σ₀ ^ 2) := by linarith
  have hlog : Real.log ((2 : ℝ) ^ n * Real.exp (-(D : ℝ) * σ₀ ^ 2)) ≤
      Real.log (1 + ((2 : ℝ) ^ n - 1) * Real.exp (-(D : ℝ) * σ₀ ^ 2)) :=
    Real.log_le_log (by positivity) hmul
  rw [Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_pow, Real.log_exp] at hlog
  rw [log2_def, Real.logb, le_div_iff₀ (Real.log_pos one_lt_two)]
  have hln2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  calc ((n : ℝ) - (D : ℝ) * σ₀ ^ 2 / Real.log 2) * Real.log 2
      = (n : ℝ) * Real.log 2 + -(D : ℝ) * σ₀ ^ 2 := by field_simp; ring
    _ ≤ Real.log (1 + ((2 : ℝ) ^ n - 1) * Real.exp (-(D : ℝ) * σ₀ ^ 2)) := hlog

/-! ### $R_x$ Pauli Conjugation and Transition Matrix -/

private lemma cos_half_sq_add_sin_half_sq_aux (θ : ℝ) :
    (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by
  exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)

private lemma cos_half_sq_sub_sin_half_sq_aux (θ : ℝ) :
    (Real.cos (θ / 2) : ℂ) ^ 2 - (Real.sin (θ / 2) : ℂ) ^ 2 = (Real.cos θ : ℂ) := by
  have h : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
    have h2 : θ = 2 * (θ / 2) := by ring
    conv_lhs => rw [h2, Real.cos_two_mul']
  exact_mod_cast h.symm

private lemma two_mul_sin_half_mul_cos_half_aux (θ : ℝ) :
    2 * (Real.sin (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ) = (Real.sin θ : ℂ) := by
  have h : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    have h2 : θ = 2 * (θ / 2) := by ring
    conv_lhs => rw [h2, Real.sin_two_mul]
  exact_mod_cast h.symm

/-- Conjugation of $I$ by $R_X(\theta)$ fixes $I$. -/
@[simp, grind =] theorem rotX_mul_pauliI_mul_conjTranspose (θ : ℝ) :
    rotX θ * pauliI * (rotX θ)ᴴ = pauliI := by
  rw [mul_pauliI, rotX_mul_conjTranspose, pauliI_eq_one]

/-- Conjugation of $X$ by $R_X(\theta)$ fixes $X$. -/
@[simp, grind =] theorem rotX_mul_pauliX_mul_conjTranspose (θ : ℝ) :
    rotX θ * pauliX * (rotX θ)ᴴ = pauliX := by
  have h1 := cos_half_sq_add_sin_half_sq_aux θ
  rw [rotX_conjTranspose]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, neg_div, -Complex.ofReal_cos, -Complex.ofReal_sin]
  · ring
  · linear_combination h1 - (Real.sin (θ / 2) : ℂ) ^ 2 * Complex.I_sq
  · linear_combination h1 - (Real.sin (θ / 2) : ℂ) ^ 2 * Complex.I_sq
  · ring

/-- Conjugation of $Z$ by $R_X(\theta)$:
$R_X(\theta) Z R_X(\theta)^\dagger = \cos(\theta) Z - \sin(\theta) Y$. -/
theorem rotX_mul_pauliZ_mul_conjTranspose (θ : ℝ) :
    rotX θ * pauliZ * (rotX θ)ᴴ =
      (Real.cos θ : ℂ) • pauliZ - (Real.sin θ : ℂ) • pauliY := by
  have hc := cos_half_sq_sub_sin_half_sq_aux θ
  have hs := two_mul_sin_half_mul_cos_half_aux θ
  rw [rotX_conjTranspose]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, neg_div, -Complex.ofReal_cos, -Complex.ofReal_sin]
  · linear_combination hc + (Real.sin (θ / 2) : ℂ) ^ 2 * Complex.I_sq
  · linear_combination Complex.I * hs
  · linear_combination -Complex.I * hs
  · linear_combination -hc - (Real.sin (θ / 2) : ℂ) ^ 2 * Complex.I_sq

/-- Conjugation of $Y$ by $R_X(\theta)$:
$R_X(\theta) Y R_X(\theta)^\dagger = \cos(\theta) Y + \sin(\theta) Z$. -/
theorem rotX_mul_pauliY_mul_conjTranspose (θ : ℝ) :
    rotX θ * pauliY * (rotX θ)ᴴ =
      (Real.cos θ : ℂ) • pauliY + (Real.sin θ : ℂ) • pauliZ := by
  have hc := cos_half_sq_sub_sin_half_sq_aux θ
  have hs := two_mul_sin_half_mul_cos_half_aux θ
  rw [rotX_conjTranspose]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, neg_div, -Complex.ofReal_cos, -Complex.ofReal_sin]
  · linear_combination hs -
      2 * (Real.cos (θ / 2) : ℂ) * (Real.sin (θ / 2) : ℂ) * Complex.I_sq
  · linear_combination -Complex.I * hc -
      Complex.I * (Real.sin (θ / 2) : ℂ) ^ 2 * Complex.I_sq
  · linear_combination Complex.I * hc +
      Complex.I * (Real.sin (θ / 2) : ℂ) ^ 2 * Complex.I_sq
  · linear_combination -hs +
      2 * (Real.cos (θ / 2) : ℂ) * (Real.sin (θ / 2) : ℂ) * Complex.I_sq

/-- Single-qubit Pauli transition matrix of a Gaussian $R_X$ rotation gate. -/
noncomputable def rotXTransition (μ σ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun
  | 0, 0 | 2, 2 => 1 | 3, 3 | 1, 1 => Real.exp (-σ ^ 2 / 2) * Real.cos μ
  | 3, 1 => Real.exp (-σ ^ 2 / 2) * Real.sin μ | 1, 3 => -(Real.exp (-σ ^ 2 / 2) * Real.sin μ)
  | _, _ => 0

theorem rotXTransition_def (μ σ : ℝ) : rotXTransition μ σ = Matrix.of fun
  | 0, 0 | 2, 2 => 1 | 3, 3 | 1, 1 => Real.exp (-σ ^ 2 / 2) * Real.cos μ
  | 3, 1 => Real.exp (-σ ^ 2 / 2) * Real.sin μ | 1, 3 => -(Real.exp (-σ ^ 2 / 2) * Real.sin μ)
  | _, _ => 0 := by rfl

@[simp, grind =] theorem rotXTransition_zero_row (μ σ : ℝ) (b : Fin 4) :
    rotXTransition μ σ 0 b = if b = 0 then 1 else 0 := by fin_cases b <;> rfl

@[simp, grind =] theorem rotXTransition_zero_col (μ σ : ℝ) (a : Fin 4) :
    rotXTransition μ σ a 0 = if a = 0 then 1 else 0 := by fin_cases a <;> rfl

/-- Deterministic Pauli transition matrix of `rotX θ`. -/
theorem pauliTransition1_rotX (θ : ℝ) : pauliTransition1 (rotX θ) = rotXTransition θ 0 := by
  ext a b; rw [pauliTransition1_apply]; fin_cases a <;> fin_cases b <;>
    simp [rotXTransition_def, rotX_mul_pauliZ_mul_conjTranspose,
      rotX_mul_pauliX_mul_conjTranspose, rotX_mul_pauliY_mul_conjTranspose, Matrix.add_mul,
      Matrix.sub_mul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, mul_pauliI,
      pauliZ_mul_pauliX, pauliZ_mul_pauliY, pauliX_mul_pauliZ, pauliX_mul_pauliY,
      pauliY_mul_pauliZ, pauliY_mul_pauliX, Complex.cos_ofReal_re, Complex.sin_ofReal_re] <;> ring

/-- Expected single-qubit Pauli transition matrix of a Gaussian $R_X$ rotation gate. -/
theorem integral_pauliTransition1_rotX {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X : Ω → ℝ} {μ σ : ℝ} (hX : HasLaw X (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P) (a b : Fin 4) :
    ∫ ω, pauliTransition1 (rotX (X ω)) a b ∂P = rotXTransition μ σ a b := by
  have : IsProbabilityMeasure P :=
    hX.isProbabilityMeasure_iff.mpr (ProbabilityTheory.instIsProbabilityMeasureGaussianReal _ _)
  simp_rw [pauliTransition1_rotX]
  fin_cases a <;> fin_cases b <;> simp [rotXTransition_def, integral_const, probReal_univ,
    HasLaw.integral_cos_gaussianReal hX, HasLaw.integral_sin_gaussianReal hX, integral_neg]

/-! ### General Two-Distinct-Axis Rotation Circuits (Generalization (I) and $U2$) -/

/-- Single-qubit Pauli rotation gate along axis `a : Fin 3` (`0 ↔ Z`, `1 ↔ X`, `2 ↔ Y`). -/
noncomputable def rotAxis (a : Fin 3) (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  match a with | 0 => rotZ θ | 1 => rotX θ | 2 => rotY θ

theorem rotAxis_def (a : Fin 3) (θ : ℝ) :
    rotAxis a θ = match a with | 0 => rotZ θ | 1 => rotX θ | 2 => rotY θ := by rfl

@[simp, grind =] theorem rotAxis_zero (θ : ℝ) : rotAxis 0 θ = rotZ θ := by rfl
@[simp, grind =] theorem rotAxis_one (θ : ℝ) : rotAxis 1 θ = rotX θ := by rfl
@[simp, grind =] theorem rotAxis_two (θ : ℝ) : rotAxis 2 θ = rotY θ := by rfl

@[simp, grind =] theorem conjTranspose_mul_rotAxis (a : Fin 3) (θ : ℝ) :
    (rotAxis a θ)ᴴ * rotAxis a θ = 1 := by
  fin_cases a <;> simp

private lemma continuous_rotAxis (a : Fin 3) : Continuous (rotAxis a) := by
  have hZ : Continuous rotZ := by simp_rw [funext rotZ_def]; fun_prop
  have hX : Continuous rotX := by simp_rw [funext rotX_def]; fun_prop
  have hY : Continuous rotY := by simp_rw [funext rotY_def]; fun_prop
  fin_cases a
  · exact hZ.congr fun θ ↦ (rotAxis_zero θ).symm
  · exact hX.congr fun θ ↦ (rotAxis_one θ).symm
  · exact hY.congr fun θ ↦ (rotAxis_two θ).symm

/-- Expected single-qubit Pauli transition matrix along axis `a : Fin 3`. -/
noncomputable def rotAxisTransition (a : Fin 3) (μ σ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  match a with
  | 0 => rotZTransition μ σ
  | 1 => rotXTransition μ σ
  | 2 => rotYTransition μ σ

theorem rotAxisTransition_def (a : Fin 3) (μ σ : ℝ) :
    rotAxisTransition a μ σ = match a with
      | 0 => rotZTransition μ σ
      | 1 => rotXTransition μ σ
      | 2 => rotYTransition μ σ := by rfl

@[simp, grind =] theorem rotAxisTransition_zero_row (a : Fin 3) (μ σ : ℝ) (b : Fin 4) :
    rotAxisTransition a μ σ 0 b = if b = 0 then 1 else 0 := by
  fin_cases a <;> simp [rotAxisTransition_def]

@[simp, grind =] theorem rotAxisTransition_zero_col (a : Fin 3) (μ σ : ℝ) (r : Fin 4) :
    rotAxisTransition a μ σ r 0 = if r = 0 then 1 else 0 := by
  fin_cases a <;> simp [rotAxisTransition_def]

theorem pauliTransition1_rotAxis (a : Fin 3) (θ : ℝ) :
    pauliTransition1 (rotAxis a θ) = rotAxisTransition a θ 0 := by
  fin_cases a
  · exact pauliTransition1_rotZ θ
  · exact pauliTransition1_rotX θ
  · exact pauliTransition1_rotY θ

theorem integral_pauliTransition1_rotAxis {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X : Ω → ℝ} (a : Fin 3) {μ σ : ℝ}
    (hX : HasLaw X (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P) (r c : Fin 4) :
    ∫ ω, pauliTransition1 (rotAxis a (X ω)) r c ∂P = rotAxisTransition a μ σ r c := by
  fin_cases a
  · exact integral_pauliTransition1_rotZ hX r c
  · exact integral_pauliTransition1_rotX hX r c
  · exact integral_pauliTransition1_rotY hX r c

private lemma continuous_rotAxisTransition (a : Fin 3) (r c : Fin 4) :
    Continuous fun θ : ℝ ↦ rotAxisTransition a θ 0 r c := by
  have heq : (fun θ : ℝ ↦ rotAxisTransition a θ 0 r c) = fun θ ↦
      (2 : ℝ)⁻¹ * ((rotAxis a θ * pauliBasis r * (rotAxis a θ)ᴴ * pauliBasis c).trace).re :=
    funext fun θ ↦ by rw [← pauliTransition1_rotAxis a θ, pauliTransition1_apply]
  rw [heq]
  have hG := continuous_rotAxis a
  exact continuous_const.mul (Complex.continuous_re.comp <|
    (((hG.matrix_mul continuous_const).matrix_mul hG.matrix_conjTranspose).matrix_mul
      continuous_const).matrix_trace)

private lemma abs_rotAxisTransition_le_one (a : Fin 3) (θ : ℝ) (r c : Fin 4) :
    |rotAxisTransition a θ 0 r c| ≤ 1 := by
  fin_cases a <;> fin_cases r <;> fin_cases c <;>
    simp [rotAxisTransition_def, rotZTransition_def, rotXTransition_def, rotYTransition_def,
      Real.abs_cos_le_one, Real.abs_sin_le_one]

/-- Two-rotation single-qubit gate $R_b(x_2) R_a(x_1)$ along Pauli axes `a, b : Fin 3`. -/
noncomputable def twoRotGate (a b : Fin 3) (x₁ x₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  rotAxis b x₂ * rotAxis a x₁

theorem twoRotGate_def (a b : Fin 3) (x₁ x₂ : ℝ) :
    twoRotGate a b x₁ x₂ = rotAxis b x₂ * rotAxis a x₁ := by rfl

@[simp, grind =] theorem conjTranspose_mul_twoRotGate (a b : Fin 3) (x₁ x₂ : ℝ) :
    (twoRotGate a b x₁ x₂)ᴴ * twoRotGate a b x₁ x₂ = 1 := by
  rw [twoRotGate_def, Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (rotAxis b x₂)ᴴ, conjTranspose_mul_rotAxis, Matrix.one_mul,
    conjTranspose_mul_rotAxis]

/-- Total $n$-qubit unitary of a depth-$D$ alternating `twoRotGate`-Etg encoding circuit. -/
noncomputable def twoRotEtgUnitary (a b : Fin 3) (n D : ℕ) (x : Fin n → Fin D → Fin 2 → ℝ)
    (Etg : Fin (D - 1) → Matrix (QubitIndex n) (QubitIndex n) ℂ) :
    Matrix (QubitIndex n) (QubitIndex n) ℂ :=
  etgCircuitUnitary (fun v ↦ twoRotGate a b (v 0) (v 1)) n D x Etg

theorem twoRotEtgUnitary_def (a b : Fin 3) (n D : ℕ) (x : Fin n → Fin D → Fin 2 → ℝ)
    (Etg : Fin (D - 1) → Matrix (QubitIndex n) (QubitIndex n) ℂ) :
    twoRotEtgUnitary a b n D x Etg =
      etgCircuitUnitary (fun v ↦ twoRotGate a b (v 0) (v 1)) n D x Etg := by rfl

/-- Pure state encoded by a depth-$D$ `twoRotGate`-Etg circuit on $|0\rangle^{\otimes n}$. -/
noncomputable def twoRotEtgEncodedState {n D : ℕ} (a b : Fin 3) (x : Fin n → Fin D → Fin 2 → ℝ)
    (Etg : Fin (D - 1) → Matrix (QubitIndex n) (QubitIndex n) ℂ) :
    Matrix (QubitIndex n) (QubitIndex n) ℂ :=
  evolveState (twoRotEtgUnitary a b n D x Etg) (zeroState n)

theorem twoRotEtgEncodedState_def {n D : ℕ} (a b : Fin 3) (x : Fin n → Fin D → Fin 2 → ℝ)
    (Etg : Fin (D - 1) → Matrix (QubitIndex n) (QubitIndex n) ℂ) :
    twoRotEtgEncodedState a b x Etg =
      evolveState (twoRotEtgUnitary a b n D x Etg) (zeroState n) := by rfl

/-- `twoRotEtgEncodedState` is a density matrix whenever all entangling layers are unitary. -/
theorem isDensityMatrix_twoRotEtgEncodedState {n D : ℕ} (a b : Fin 3)
    (x : Fin n → Fin D → Fin 2 → ℝ) {Etg : Fin (D - 1) → Matrix (QubitIndex n) (QubitIndex n) ℂ}
    (hEtg : ∀ i, (Etg i)ᴴ * Etg i = 1) : (twoRotEtgEncodedState a b x Etg).IsDensityMatrix :=
  isDensityMatrix_evolveState
    (etgCircuitUnitary_conjTranspose_mul_self (fun v ↦ conjTranspose_mul_twoRotGate a b (v 0) (v 1))
      n D x Etg hEtg)
    (isDensityMatrix_zeroState n)

/-- Expected single-qubit Pauli transition matrix of `twoRotGate a b`. -/
noncomputable def twoRotTransitionMatrix (a b : Fin 3) (μ σ : Fin 2 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  rotAxisTransition a (μ 0) (σ 0) * rotAxisTransition b (μ 1) (σ 1)

theorem twoRotTransitionMatrix_def (a b : Fin 3) (μ σ : Fin 2 → ℝ) :
    twoRotTransitionMatrix a b μ σ =
      rotAxisTransition a (μ 0) (σ 0) * rotAxisTransition b (μ 1) (σ 1) := by rfl

@[simp, grind =] theorem twoRotTransitionMatrix_zero_row (a b : Fin 3) (μ σ : Fin 2 → ℝ)
    (c : Fin 4) : twoRotTransitionMatrix a b μ σ 0 c = if c = 0 then 1 else 0 := by
  rw [twoRotTransitionMatrix_def, Matrix.mul_apply, Fintype.sum_eq_single 0] <;> simp_all

@[simp, grind =] theorem twoRotTransitionMatrix_zero_col (a b : Fin 3) (μ σ : Fin 2 → ℝ)
    (r : Fin 4) : twoRotTransitionMatrix a b μ σ r 0 = if r = 0 then 1 else 0 := by
  rw [twoRotTransitionMatrix_def, Matrix.mul_apply, Fintype.sum_eq_single 0] <;> simp_all

/-- Expected $n$-qubit density matrix of a depth-$D$ `twoRotGate`-Etg circuit via Pauli expansion.
-/
noncomputable def expectedTwoRotEtgState (a b : Fin 3) (n D : ℕ) (μ σ : Fin n → Fin D → Fin 2 → ℝ)
    (Etg : Fin (D - 1) → Matrix (QubitIndex n) (QubitIndex n) ℂ) :
    Matrix (QubitIndex n) (QubitIndex n) ℂ :=
  pauliExpand (vecMul (zeroStatePauliCoords n) (alternatingChain D
    (fun d ↦ Matrix.piKronecker (fun j ↦ twoRotTransitionMatrix a b (μ j d) (σ j d)))
    (fun i ↦ pauliTransition (Etg i))))

theorem expectedTwoRotEtgState_def (a b : Fin 3) (n D : ℕ) (μ σ : Fin n → Fin D → Fin 2 → ℝ)
    (Etg : Fin (D - 1) → Matrix (QubitIndex n) (QubitIndex n) ℂ) :
    expectedTwoRotEtgState a b n D μ σ Etg = pauliExpand (vecMul (zeroStatePauliCoords n)
      (alternatingChain D
        (fun d ↦ Matrix.piKronecker (fun j ↦ twoRotTransitionMatrix a b (μ j d) (σ j d)))
        (fun i ↦ pauliTransition (Etg i)))) := by rfl

/-- Bochner expectation of `twoRotEtgEncodedState` equals `expectedTwoRotEtgState`. -/
theorem integral_twoRotEtgEncodedState_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {n D : ℕ} (a b : Fin 3) {X : Fin n × Fin D × Fin 2 → Ω → ℝ}
    {μ σ : Fin n → Fin D → Fin 2 → ℝ}
    {Etg : Fin (D - 1) → Matrix (QubitIndex n) (QubitIndex n) ℂ} (hX_indep : iIndepFun X P)
    (hX_law : ∀ j d k, HasLaw (X (j, d, k))
      (gaussianReal (μ j d k) ⟨(σ j d k) ^ 2, sq_nonneg (σ j d k)⟩) P)
    (hEtg : ∀ i, (Etg i)ᴴ * Etg i = 1) :
    ∫ ω, twoRotEtgEncodedState a b (fun j d k ↦ X (j, d, k) ω) Etg ∂P =
      expectedTwoRotEtgState a b n D μ σ Etg := by
  have : IsProbabilityMeasure P := hX_indep.isProbabilityMeasure
  have hG_c : Continuous (fun v : Fin 2 → ℝ ↦ twoRotGate a b (v 0) (v 1)) := by
    simp_rw [twoRotGate_def]
    exact ((continuous_rotAxis b).comp (continuous_apply 1)).matrix_mul
      ((continuous_rotAxis a).comp (continuous_apply 0))
  have hFi c j d k r s : ∫ ω, rotAxisTransition c (X (j, d, k) ω) 0 r s ∂P =
      rotAxisTransition c (μ j d k) (σ j d k) r s := by
    simpa only [← pauliTransition1_rotAxis] using
      integral_pauliTransition1_rotAxis c (hX_law j d k) r s
  simp_rw [twoRotEtgEncodedState_def, twoRotEtgUnitary_def, zeroState_eq_pauliExpand,
    expectedTwoRotEtgState_def]
  exact integral_evolveState_etgCircuitUnitary_eq (fun v ↦ twoRotGate a b (v 0) (v 1))
    (twoRotTransitionMatrix a b) hG_c (fun v ↦ conjTranspose_mul_twoRotGate a b (v 0) (v 1)) D Etg
    hX_indep (fun p ↦ (hX_law p.1 p.2.1 p.2.2).aemeasurable) hEtg (fun j d r s ↦ by
      rw [show (fun ω ↦ pauliTransition1 (twoRotGate a b (X (j, d, 0) ω) (X (j, d, 1) ω)) r s) =
          fun ω ↦ (rotAxisTransition a (X (j, d, 0) ω) 0 *
            rotAxisTransition b (X (j, d, 1) ω) 0) r s from funext fun ω ↦ by
        simp only [twoRotGate_def, pauliTransition1_mul, pauliTransition1_rotAxis]]
      exact integral_rotTransition_mul_indep
        (hX_indep.indepFun (by simp : (j, d, (0 : Fin 2)) ≠ (j, d, (1 : Fin 2))))
        (hX_law j d 0).aemeasurable (hX_law j d 1).aemeasurable (rotAxisTransition a · 0)
        (rotAxisTransition b · 0) _ _ (fun p q ↦ (continuous_rotAxisTransition a p q).measurable)
        (fun p q ↦ (continuous_rotAxisTransition b p q).measurable)
        (abs_rotAxisTransition_le_one a) (abs_rotAxisTransition_le_one b)
        (hFi a j d 0) (hFi b j d 1) r s)
    (zeroStatePauliCoords n)

private lemma rotAxisSub3_mul_transpose_eq_one (a : Fin 3) (μ : ℝ) :
    let M := (rotAxisTransition a μ 0).submatrix Fin.succ Fin.succ
    M * Mᵀ = 1 := by
  have hsin : Real.sin μ ^ 2 = 1 - Real.cos μ ^ 2 := by linarith [Real.cos_sq_add_sin_sq μ]
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
      Fin.sum_univ_three] <;>
    simp [rotAxisTransition_def, rotZTransition_def, rotXTransition_def, rotYTransition_def] <;>
    ring_nf <;> rw [hsin] <;> ring

private lemma rotAxisSub3_eq_mul_diag (a : Fin 3) (μ σ : ℝ) :
    (rotAxisTransition a μ σ).submatrix Fin.succ Fin.succ =
      (rotAxisTransition a μ 0).submatrix Fin.succ Fin.succ *
        Matrix.diagonal (fun k : Fin 3 ↦ if k = a then 1 else Real.exp (-σ ^ 2 / 2)) := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [rotAxisTransition_def, rotZTransition_def, rotXTransition_def, rotYTransition_def,
      Matrix.mul_apply, Fin.sum_univ_three] <;> ring

private lemma rotAxisSub3_eq_diag_mul (a : Fin 3) (μ σ : ℝ) :
    (rotAxisTransition a μ σ).submatrix Fin.succ Fin.succ =
      Matrix.diagonal (fun k : Fin 3 ↦ if k = a then 1 else Real.exp (-σ ^ 2 / 2)) *
        (rotAxisTransition a μ 0).submatrix Fin.succ Fin.succ := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [rotAxisTransition_def, rotZTransition_def, rotXTransition_def, rotYTransition_def,
      Matrix.mul_apply, Fin.sum_univ_three]

/-- Uniform traceless subblock Loewner contraction for any pair of distinct Pauli rotation axes
`a ≠ b` (Generalization (I), `arXiv_v1.tex` line 1086). -/
theorem posSemidef_twoRotTransitionMatrix_subblock_le {a b : Fin 3} (hab : a ≠ b)
    {μ σ : Fin 2 → ℝ} {σ₀ : ℝ} (hσ₀ : 0 ≤ σ₀) (hσ₀_le : σ₀ ≤ σ 0) (hσ₁_le : σ₀ ≤ σ 1) :
    (Real.exp (-σ₀ ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) -
      (twoRotTransitionMatrix a b μ σ).submatrix Fin.succ Fin.succ *
        ((twoRotTransitionMatrix a b μ σ).submatrix Fin.succ Fin.succ)ᵀ).PosSemidef := by
  have hle {x : ℝ} (hx : σ₀ ≤ x) : Real.exp (-x ^ 2 / 2) ≤ Real.exp (-σ₀ ^ 2 / 2) :=
    Real.exp_le_exp.mpr (by nlinarith [sq_le_sq' (by linarith) hx])
  let e₁ := Real.exp (-σ 0 ^ 2 / 2); let e₂ := Real.exp (-σ 1 ^ 2 / 2)
  let d : Fin 3 → ℝ := fun k ↦ (if k = a then 1 else e₁) * (if k = b then 1 else e₂)
  let D := Matrix.diagonal d
  have hsub : (twoRotTransitionMatrix a b μ σ).submatrix Fin.succ Fin.succ =
      (rotAxisTransition a (μ 0) 0).submatrix Fin.succ Fin.succ *
        (D * (rotAxisTransition b (μ 1) 0).submatrix Fin.succ Fin.succ) := by
    rw [twoRotTransitionMatrix_def, submatrix_succ_mul_of_zero_row_col
        (fun r hr ↦ by simp [hr]) (fun c hc ↦ by simp [hc]),
      rotAxisSub3_eq_mul_diag a (μ 0) (σ 0), rotAxisSub3_eq_diag_mul b (μ 1) (σ 1),
      Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal _) (Matrix.diagonal _) _,
      Matrix.diagonal_mul_diagonal]
  have hD : (Real.exp (-σ₀ ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - D * D).PosSemidef := by
    rw [show Real.exp (-σ₀ ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - D * D =
        Matrix.diagonal (fun k ↦ Real.exp (-σ₀ ^ 2) - d k ^ 2) from by
      ext i j; fin_cases i <;> fin_cases j <;> simp [D, sq], posSemidef_diagonal_iff]
    intro k; rw [sub_nonneg, ← show Real.exp (-σ₀ ^ 2 / 2) ^ 2 = Real.exp (-σ₀ ^ 2) by
      rw [sq, ← Real.exp_add]; ring_nf]
    refine pow_le_pow_left₀ (by dsimp only [d]; split_ifs <;> positivity) ?_ 2
    by_cases hka : k = a
    · subst hka
      simp only [d, ↓reduceIte, hab, one_mul]; exact hle hσ₁_le
    · by_cases hkb : k = b
      · subst hkb
        simp only [d, hab.symm, ↓reduceIte, mul_one]; exact hle hσ₀_le
      · simp only [d, hka, ↓reduceIte, hkb]
        exact (mul_le_of_le_one_right (Real.exp_nonneg _)
          (Real.exp_le_one_iff.mpr (by linarith [sq_nonneg (σ 1)]))).trans (hle hσ₀_le)
  have hconj (A B : Matrix (Fin 3) (Fin 3) ℝ) :
      (A * B) * (A * B)ᵀ = A * (B * Bᵀ) * Aᴴ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul]; simp [Matrix.mul_assoc]
  have hDD : (D * (rotAxisTransition b (μ 1) 0).submatrix Fin.succ Fin.succ) *
      (D * (rotAxisTransition b (μ 1) 0).submatrix Fin.succ Fin.succ)ᵀ = D * D := by
    rw [hconj, rotAxisSub3_mul_transpose_eq_one b (μ 1), Matrix.mul_one,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.diagonal_transpose]
  rw [hsub, hconj, hDD, ← one_mul (Real.exp (-σ₀ ^ 2)), ← one_pow 2]
  exact posSemidef_sub_conj_of_posSemidef (Real.exp_nonneg _) hD (by
    rw [one_pow, one_smul, Matrix.conjTranspose_eq_transpose_of_trivial,
      rotAxisSub3_mul_transpose_eq_one a (μ 0), sub_self]; exact PosSemidef.zero)

/-- Concentration bound for `expectedTwoRotEtgState` along any two distinct Pauli rotation axes
`a ≠ b` (Generalization (I), `arXiv_v1.tex` line 1086; $U2$ remark line 304). -/
theorem petzRenyiD2_expectedTwoRotEtgState_le {n D : ℕ} {a b : Fin 3} (hab : a ≠ b)
    (μ σ : Fin n → Fin D → Fin 2 → ℝ)
    {Etg : Fin (D - 1) → Matrix (QubitIndex n) (QubitIndex n) ℂ}
    (hEtg : ∀ i, (Etg i)ᴴ * Etg i = 1) {σ₀ : ℝ} (hσ₀ : 0 ≤ σ₀) (hσ : ∀ j d k, σ₀ ≤ σ j d k) :
    petzRenyiD2 (expectedTwoRotEtgState a b n D μ σ Etg) (maxMixedState n) ≤
      log2 (1 + ((2 : ℝ) ^ n - 1) * Real.exp (-(D : ℝ) * σ₀ ^ 2)) := by
  have hts := trace_sq_le_of_piKronecker_chain
    (fun j d ↦ twoRotTransitionMatrix a b (μ j d) (σ j d)) Etg
    (fun _ _ c ↦ twoRotTransitionMatrix_zero_row a b _ _ c)
    (fun _ _ r ↦ twoRotTransitionMatrix_zero_col a b _ _ r) hEtg
    (posSemidef_chain_of_subblock_le (twoRotTransitionMatrix a b) μ σ hEtg
      (twoRotTransitionMatrix_zero_row a b) (twoRotTransitionMatrix_zero_col a b)
      fun j d ↦ posSemidef_twoRotTransitionMatrix_subblock_le hab hσ₀ (hσ j d 0) (hσ j d 1))
  exact petzRenyiD2_le_of_trace_sq_le hts.1 hts.2

/-- Concentration bound for any depth-$D$ two-distinct-Pauli-axis encoding circuit
`twoRotEtgEncodedState a b` (`a ≠ b`), covering all six ordered rotation pairs
$(R_z R_y, R_y R_z, R_x R_y, R_y R_x, R_x R_z, R_z R_x)$ (Generalization (I), `arXiv_v1.tex`
lines 304, 1086). -/
theorem petzRenyiD2_integral_twoRotEtgEncodedState_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {n D : ℕ} {a b : Fin 3} (hab : a ≠ b)
    {X : Fin n × Fin D × Fin 2 → Ω → ℝ} {μ σ : Fin n → Fin D → Fin 2 → ℝ}
    {Etg : Fin (D - 1) → Matrix (QubitIndex n) (QubitIndex n) ℂ} (hX_indep : iIndepFun X P)
    (hX_law : ∀ j d k, HasLaw (X (j, d, k))
      (gaussianReal (μ j d k) ⟨(σ j d k) ^ 2, sq_nonneg (σ j d k)⟩) P)
    (hEtg : ∀ i, (Etg i)ᴴ * Etg i = 1) {σ₀ : ℝ} (hσ₀ : 0 ≤ σ₀) (hσ : ∀ j d k, σ₀ ≤ σ j d k) :
    petzRenyiD2 (∫ ω, twoRotEtgEncodedState a b (fun j d k ↦ X (j, d, k) ω) Etg ∂P)
        (maxMixedState n) ≤
      log2 (1 + ((2 : ℝ) ^ n - 1) * Real.exp (-(D : ℝ) * σ₀ ^ 2)) := by
  rw [integral_twoRotEtgEncodedState_eq a b hX_indep hX_law hEtg]
  exact petzRenyiD2_expectedTwoRotEtgState_le hab μ σ hEtg hσ₀ hσ

/-! ### Explicit Two-Rotation Pair Specializations (All 6 Ordered Pairs) -/

/-- Two-rotation single-qubit gate $R_Z(x_2) R_Y(x_1)$. -/
noncomputable def gateRzRy (x₁ x₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := twoRotGate 2 0 x₁ x₂
theorem gateRzRy_def (x₁ x₂ : ℝ) : gateRzRy x₁ x₂ = rotZ x₂ * rotY x₁ := by rfl
@[simp, grind =] theorem conjTranspose_mul_gateRzRy (x₁ x₂ : ℝ) :
    (gateRzRy x₁ x₂)ᴴ * gateRzRy x₁ x₂ = 1 := conjTranspose_mul_twoRotGate 2 0 x₁ x₂
/-- Total $n$-qubit unitary of a depth-$D$ alternating $R_z R_y$-Etg encoding circuit. -/
noncomputable def rzRyEtgUnitary (n D : ℕ) (x : Fin n → Fin D → Fin 2 → ℝ)
    (Etg : Fin (D - 1) → Matrix (QubitIndex n) (QubitIndex n) ℂ) :
    Matrix (QubitIndex n) (QubitIndex n) ℂ := twoRotEtgUnitary 2 0 n D x Etg
theorem rzRyEtgUnitary_def (n D : ℕ) (x : Fin n → Fin D → Fin 2 → ℝ)
    (Etg : Fin (D - 1) → Matrix (QubitIndex n) (QubitIndex n) ℂ) :
    rzRyEtgUnitary n D x Etg = twoRotEtgUnitary 2 0 n D x Etg := by rfl
/-- Pure state encoded by a depth-$D$ $R_z R_y$-Etg circuit on $|0\rangle^{\otimes n}$. -/
noncomputable def rzRyEtgEncodedState {n D : ℕ} (x : Fin n → Fin D → Fin 2 → ℝ)
    (Etg : Fin (D - 1) → Matrix (QubitIndex n) (QubitIndex n) ℂ) :
    Matrix (QubitIndex n) (QubitIndex n) ℂ := twoRotEtgEncodedState 2 0 x Etg
theorem rzRyEtgEncodedState_def {n D : ℕ} (x : Fin n → Fin D → Fin 2 → ℝ)
    (Etg : Fin (D - 1) → Matrix (QubitIndex n) (QubitIndex n) ℂ) :
    rzRyEtgEncodedState x Etg = twoRotEtgEncodedState 2 0 x Etg := by rfl

/-- Concentration bound for the two-rotation $R_z R_y$-Etg encoding circuit. -/
theorem petzRenyiD2_integral_rzRyEtgEncodedState_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {n D : ℕ} {X : Fin n × Fin D × Fin 2 → Ω → ℝ}
    {μ σ : Fin n → Fin D → Fin 2 → ℝ}
    {Etg : Fin (D - 1) → Matrix (QubitIndex n) (QubitIndex n) ℂ} (hX_indep : iIndepFun X P)
    (hX_law : ∀ j d k, HasLaw (X (j, d, k))
      (gaussianReal (μ j d k) ⟨(σ j d k) ^ 2, sq_nonneg (σ j d k)⟩) P)
    (hEtg : ∀ i, (Etg i)ᴴ * Etg i = 1) {σ₀ : ℝ} (hσ₀ : 0 ≤ σ₀) (hσ : ∀ j d k, σ₀ ≤ σ j d k) :
    petzRenyiD2 (∫ ω, rzRyEtgEncodedState (fun j d k ↦ X (j, d, k) ω) Etg ∂P) (maxMixedState n) ≤
      log2 (1 + ((2 : ℝ) ^ n - 1) * Real.exp (-(D : ℝ) * σ₀ ^ 2)) :=
  petzRenyiD2_integral_twoRotEtgEncodedState_le (by decide : (2 : Fin 3) ≠ 0) hX_indep hX_law hEtg
    hσ₀ hσ

/-- Two-rotation single-qubit gate $R_Y(x_2) R_Z(x_1)$. -/
noncomputable def gateRyRz (x₁ x₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := twoRotGate 0 2 x₁ x₂
theorem gateRyRz_def (x₁ x₂ : ℝ) : gateRyRz x₁ x₂ = rotY x₂ * rotZ x₁ := by rfl
@[simp, grind =] theorem conjTranspose_mul_gateRyRz (x₁ x₂ : ℝ) :
    (gateRyRz x₁ x₂)ᴴ * gateRyRz x₁ x₂ = 1 := conjTranspose_mul_twoRotGate 0 2 x₁ x₂
/-- Total $n$-qubit unitary of a depth-$D$ alternating $R_y R_z$-Etg encoding circuit. -/
noncomputable def ryRzEtgUnitary (n D : ℕ) (x : Fin n → Fin D → Fin 2 → ℝ)
    (Etg : Fin (D - 1) → Matrix (QubitIndex n) (QubitIndex n) ℂ) :
    Matrix (QubitIndex n) (QubitIndex n) ℂ := twoRotEtgUnitary 0 2 n D x Etg
theorem ryRzEtgUnitary_def (n D : ℕ) (x : Fin n → Fin D → Fin 2 → ℝ)
    (Etg : Fin (D - 1) → Matrix (QubitIndex n) (QubitIndex n) ℂ) :
    ryRzEtgUnitary n D x Etg = twoRotEtgUnitary 0 2 n D x Etg := by rfl
/-- Pure state encoded by a depth-$D$ $R_y R_z$-Etg circuit on $|0\rangle^{\otimes n}$. -/
noncomputable def ryRzEtgEncodedState {n D : ℕ} (x : Fin n → Fin D → Fin 2 → ℝ)
    (Etg : Fin (D - 1) → Matrix (QubitIndex n) (QubitIndex n) ℂ) :
    Matrix (QubitIndex n) (QubitIndex n) ℂ := twoRotEtgEncodedState 0 2 x Etg
theorem ryRzEtgEncodedState_def {n D : ℕ} (x : Fin n → Fin D → Fin 2 → ℝ)
    (Etg : Fin (D - 1) → Matrix (QubitIndex n) (QubitIndex n) ℂ) :
    ryRzEtgEncodedState x Etg = twoRotEtgEncodedState 0 2 x Etg := by rfl

/-- Concentration bound for the two-rotation $R_y R_z$-Etg encoding circuit. -/
theorem petzRenyiD2_integral_ryRzEtgEncodedState_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {n D : ℕ} {X : Fin n × Fin D × Fin 2 → Ω → ℝ}
    {μ σ : Fin n → Fin D → Fin 2 → ℝ}
    {Etg : Fin (D - 1) → Matrix (QubitIndex n) (QubitIndex n) ℂ} (hX_indep : iIndepFun X P)
    (hX_law : ∀ j d k, HasLaw (X (j, d, k))
      (gaussianReal (μ j d k) ⟨(σ j d k) ^ 2, sq_nonneg (σ j d k)⟩) P)
    (hEtg : ∀ i, (Etg i)ᴴ * Etg i = 1) {σ₀ : ℝ} (hσ₀ : 0 ≤ σ₀) (hσ : ∀ j d k, σ₀ ≤ σ j d k) :
    petzRenyiD2 (∫ ω, ryRzEtgEncodedState (fun j d k ↦ X (j, d, k) ω) Etg ∂P) (maxMixedState n) ≤
      log2 (1 + ((2 : ℝ) ^ n - 1) * Real.exp (-(D : ℝ) * σ₀ ^ 2)) :=
  petzRenyiD2_integral_twoRotEtgEncodedState_le (by decide : (0 : Fin 3) ≠ 2) hX_indep hX_law hEtg
    hσ₀ hσ

/-- Two-rotation single-qubit gate $R_X(x_2) R_Y(x_1)$. -/
noncomputable def gateRxRy (x₁ x₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := twoRotGate 2 1 x₁ x₂
theorem gateRxRy_def (x₁ x₂ : ℝ) : gateRxRy x₁ x₂ = rotX x₂ * rotY x₁ := by rfl
@[simp, grind =] theorem conjTranspose_mul_gateRxRy (x₁ x₂ : ℝ) :
    (gateRxRy x₁ x₂)ᴴ * gateRxRy x₁ x₂ = 1 := conjTranspose_mul_twoRotGate 2 1 x₁ x₂
/-- Total $n$-qubit unitary of a depth-$D$ alternating $R_x R_y$-Etg encoding circuit. -/
noncomputable def rxRyEtgUnitary (n D : ℕ) (x : Fin n → Fin D → Fin 2 → ℝ)
    (Etg : Fin (D - 1) → Matrix (QubitIndex n) (QubitIndex n) ℂ) :
    Matrix (QubitIndex n) (QubitIndex n) ℂ := twoRotEtgUnitary 2 1 n D x Etg
theorem rxRyEtgUnitary_def (n D : ℕ) (x : Fin n → Fin D → Fin 2 → ℝ)
    (Etg : Fin (D - 1) → Matrix (QubitIndex n) (QubitIndex n) ℂ) :
    rxRyEtgUnitary n D x Etg = twoRotEtgUnitary 2 1 n D x Etg := by rfl
/-- Pure state encoded by a depth-$D$ $R_x R_y$-Etg circuit on $|0\rangle^{\otimes n}$. -/
noncomputable def rxRyEtgEncodedState {n D : ℕ} (x : Fin n → Fin D → Fin 2 → ℝ)
    (Etg : Fin (D - 1) → Matrix (QubitIndex n) (QubitIndex n) ℂ) :
    Matrix (QubitIndex n) (QubitIndex n) ℂ := twoRotEtgEncodedState 2 1 x Etg
theorem rxRyEtgEncodedState_def {n D : ℕ} (x : Fin n → Fin D → Fin 2 → ℝ)
    (Etg : Fin (D - 1) → Matrix (QubitIndex n) (QubitIndex n) ℂ) :
    rxRyEtgEncodedState x Etg = twoRotEtgEncodedState 2 1 x Etg := by rfl

/-- Concentration bound for the two-rotation $R_x R_y$-Etg encoding circuit. -/
theorem petzRenyiD2_integral_rxRyEtgEncodedState_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {n D : ℕ} {X : Fin n × Fin D × Fin 2 → Ω → ℝ}
    {μ σ : Fin n → Fin D → Fin 2 → ℝ}
    {Etg : Fin (D - 1) → Matrix (QubitIndex n) (QubitIndex n) ℂ} (hX_indep : iIndepFun X P)
    (hX_law : ∀ j d k, HasLaw (X (j, d, k))
      (gaussianReal (μ j d k) ⟨(σ j d k) ^ 2, sq_nonneg (σ j d k)⟩) P)
    (hEtg : ∀ i, (Etg i)ᴴ * Etg i = 1) {σ₀ : ℝ} (hσ₀ : 0 ≤ σ₀) (hσ : ∀ j d k, σ₀ ≤ σ j d k) :
    petzRenyiD2 (∫ ω, rxRyEtgEncodedState (fun j d k ↦ X (j, d, k) ω) Etg ∂P) (maxMixedState n) ≤
      log2 (1 + ((2 : ℝ) ^ n - 1) * Real.exp (-(D : ℝ) * σ₀ ^ 2)) :=
  petzRenyiD2_integral_twoRotEtgEncodedState_le (by decide : (2 : Fin 3) ≠ 1) hX_indep hX_law hEtg
    hσ₀ hσ

/-- Two-rotation single-qubit gate $R_Y(x_2) R_X(x_1)$. -/
noncomputable def gateRyRx (x₁ x₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := twoRotGate 1 2 x₁ x₂
theorem gateRyRx_def (x₁ x₂ : ℝ) : gateRyRx x₁ x₂ = rotY x₂ * rotX x₁ := by rfl
@[simp, grind =] theorem conjTranspose_mul_gateRyRx (x₁ x₂ : ℝ) :
    (gateRyRx x₁ x₂)ᴴ * gateRyRx x₁ x₂ = 1 := conjTranspose_mul_twoRotGate 1 2 x₁ x₂
/-- Total $n$-qubit unitary of a depth-$D$ alternating $R_y R_x$-Etg encoding circuit. -/
noncomputable def ryRxEtgUnitary (n D : ℕ) (x : Fin n → Fin D → Fin 2 → ℝ)
    (Etg : Fin (D - 1) → Matrix (QubitIndex n) (QubitIndex n) ℂ) :
    Matrix (QubitIndex n) (QubitIndex n) ℂ := twoRotEtgUnitary 1 2 n D x Etg
theorem ryRxEtgUnitary_def (n D : ℕ) (x : Fin n → Fin D → Fin 2 → ℝ)
    (Etg : Fin (D - 1) → Matrix (QubitIndex n) (QubitIndex n) ℂ) :
    ryRxEtgUnitary n D x Etg = twoRotEtgUnitary 1 2 n D x Etg := by rfl
/-- Pure state encoded by a depth-$D$ $R_y R_x$-Etg circuit on $|0\rangle^{\otimes n}$. -/
noncomputable def ryRxEtgEncodedState {n D : ℕ} (x : Fin n → Fin D → Fin 2 → ℝ)
    (Etg : Fin (D - 1) → Matrix (QubitIndex n) (QubitIndex n) ℂ) :
    Matrix (QubitIndex n) (QubitIndex n) ℂ := twoRotEtgEncodedState 1 2 x Etg
theorem ryRxEtgEncodedState_def {n D : ℕ} (x : Fin n → Fin D → Fin 2 → ℝ)
    (Etg : Fin (D - 1) → Matrix (QubitIndex n) (QubitIndex n) ℂ) :
    ryRxEtgEncodedState x Etg = twoRotEtgEncodedState 1 2 x Etg := by rfl

/-- Concentration bound for the two-rotation $R_y R_x$-Etg encoding circuit. -/
theorem petzRenyiD2_integral_ryRxEtgEncodedState_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {n D : ℕ} {X : Fin n × Fin D × Fin 2 → Ω → ℝ}
    {μ σ : Fin n → Fin D → Fin 2 → ℝ}
    {Etg : Fin (D - 1) → Matrix (QubitIndex n) (QubitIndex n) ℂ} (hX_indep : iIndepFun X P)
    (hX_law : ∀ j d k, HasLaw (X (j, d, k))
      (gaussianReal (μ j d k) ⟨(σ j d k) ^ 2, sq_nonneg (σ j d k)⟩) P)
    (hEtg : ∀ i, (Etg i)ᴴ * Etg i = 1) {σ₀ : ℝ} (hσ₀ : 0 ≤ σ₀) (hσ : ∀ j d k, σ₀ ≤ σ j d k) :
    petzRenyiD2 (∫ ω, ryRxEtgEncodedState (fun j d k ↦ X (j, d, k) ω) Etg ∂P) (maxMixedState n) ≤
      log2 (1 + ((2 : ℝ) ^ n - 1) * Real.exp (-(D : ℝ) * σ₀ ^ 2)) :=
  petzRenyiD2_integral_twoRotEtgEncodedState_le (by decide : (1 : Fin 3) ≠ 2) hX_indep hX_law hEtg
    hσ₀ hσ

/-- Two-rotation single-qubit gate $R_X(x_2) R_Z(x_1)$. -/
noncomputable def gateRxRz (x₁ x₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := twoRotGate 0 1 x₁ x₂
theorem gateRxRz_def (x₁ x₂ : ℝ) : gateRxRz x₁ x₂ = rotX x₂ * rotZ x₁ := by rfl
@[simp, grind =] theorem conjTranspose_mul_gateRxRz (x₁ x₂ : ℝ) :
    (gateRxRz x₁ x₂)ᴴ * gateRxRz x₁ x₂ = 1 := conjTranspose_mul_twoRotGate 0 1 x₁ x₂
/-- Total $n$-qubit unitary of a depth-$D$ alternating $R_x R_z$-Etg encoding circuit. -/
noncomputable def rxRzEtgUnitary (n D : ℕ) (x : Fin n → Fin D → Fin 2 → ℝ)
    (Etg : Fin (D - 1) → Matrix (QubitIndex n) (QubitIndex n) ℂ) :
    Matrix (QubitIndex n) (QubitIndex n) ℂ := twoRotEtgUnitary 0 1 n D x Etg
theorem rxRzEtgUnitary_def (n D : ℕ) (x : Fin n → Fin D → Fin 2 → ℝ)
    (Etg : Fin (D - 1) → Matrix (QubitIndex n) (QubitIndex n) ℂ) :
    rxRzEtgUnitary n D x Etg = twoRotEtgUnitary 0 1 n D x Etg := by rfl
/-- Pure state encoded by a depth-$D$ $R_x R_z$-Etg circuit on $|0\rangle^{\otimes n}$. -/
noncomputable def rxRzEtgEncodedState {n D : ℕ} (x : Fin n → Fin D → Fin 2 → ℝ)
    (Etg : Fin (D - 1) → Matrix (QubitIndex n) (QubitIndex n) ℂ) :
    Matrix (QubitIndex n) (QubitIndex n) ℂ := twoRotEtgEncodedState 0 1 x Etg
theorem rxRzEtgEncodedState_def {n D : ℕ} (x : Fin n → Fin D → Fin 2 → ℝ)
    (Etg : Fin (D - 1) → Matrix (QubitIndex n) (QubitIndex n) ℂ) :
    rxRzEtgEncodedState x Etg = twoRotEtgEncodedState 0 1 x Etg := by rfl

/-- Concentration bound for the two-rotation $R_x R_z$-Etg encoding circuit. -/
theorem petzRenyiD2_integral_rxRzEtgEncodedState_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {n D : ℕ} {X : Fin n × Fin D × Fin 2 → Ω → ℝ}
    {μ σ : Fin n → Fin D → Fin 2 → ℝ}
    {Etg : Fin (D - 1) → Matrix (QubitIndex n) (QubitIndex n) ℂ} (hX_indep : iIndepFun X P)
    (hX_law : ∀ j d k, HasLaw (X (j, d, k))
      (gaussianReal (μ j d k) ⟨(σ j d k) ^ 2, sq_nonneg (σ j d k)⟩) P)
    (hEtg : ∀ i, (Etg i)ᴴ * Etg i = 1) {σ₀ : ℝ} (hσ₀ : 0 ≤ σ₀) (hσ : ∀ j d k, σ₀ ≤ σ j d k) :
    petzRenyiD2 (∫ ω, rxRzEtgEncodedState (fun j d k ↦ X (j, d, k) ω) Etg ∂P) (maxMixedState n) ≤
      log2 (1 + ((2 : ℝ) ^ n - 1) * Real.exp (-(D : ℝ) * σ₀ ^ 2)) :=
  petzRenyiD2_integral_twoRotEtgEncodedState_le (by decide : (0 : Fin 3) ≠ 1) hX_indep hX_law hEtg
    hσ₀ hσ

/-- Two-rotation single-qubit gate $R_Z(x_2) R_X(x_1)$. -/
noncomputable def gateRzRx (x₁ x₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := twoRotGate 1 0 x₁ x₂
theorem gateRzRx_def (x₁ x₂ : ℝ) : gateRzRx x₁ x₂ = rotZ x₂ * rotX x₁ := by rfl
@[simp, grind =] theorem conjTranspose_mul_gateRzRx (x₁ x₂ : ℝ) :
    (gateRzRx x₁ x₂)ᴴ * gateRzRx x₁ x₂ = 1 := conjTranspose_mul_twoRotGate 1 0 x₁ x₂
/-- Total $n$-qubit unitary of a depth-$D$ alternating $R_z R_x$-Etg encoding circuit. -/
noncomputable def rzRxEtgUnitary (n D : ℕ) (x : Fin n → Fin D → Fin 2 → ℝ)
    (Etg : Fin (D - 1) → Matrix (QubitIndex n) (QubitIndex n) ℂ) :
    Matrix (QubitIndex n) (QubitIndex n) ℂ := twoRotEtgUnitary 1 0 n D x Etg
theorem rzRxEtgUnitary_def (n D : ℕ) (x : Fin n → Fin D → Fin 2 → ℝ)
    (Etg : Fin (D - 1) → Matrix (QubitIndex n) (QubitIndex n) ℂ) :
    rzRxEtgUnitary n D x Etg = twoRotEtgUnitary 1 0 n D x Etg := by rfl
/-- Pure state encoded by a depth-$D$ $R_z R_x$-Etg circuit on $|0\rangle^{\otimes n}$. -/
noncomputable def rzRxEtgEncodedState {n D : ℕ} (x : Fin n → Fin D → Fin 2 → ℝ)
    (Etg : Fin (D - 1) → Matrix (QubitIndex n) (QubitIndex n) ℂ) :
    Matrix (QubitIndex n) (QubitIndex n) ℂ := twoRotEtgEncodedState 1 0 x Etg
theorem rzRxEtgEncodedState_def {n D : ℕ} (x : Fin n → Fin D → Fin 2 → ℝ)
    (Etg : Fin (D - 1) → Matrix (QubitIndex n) (QubitIndex n) ℂ) :
    rzRxEtgEncodedState x Etg = twoRotEtgEncodedState 1 0 x Etg := by rfl

/-- Concentration bound for the two-rotation $R_z R_x$-Etg encoding circuit. -/
theorem petzRenyiD2_integral_rzRxEtgEncodedState_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {n D : ℕ} {X : Fin n × Fin D × Fin 2 → Ω → ℝ}
    {μ σ : Fin n → Fin D → Fin 2 → ℝ}
    {Etg : Fin (D - 1) → Matrix (QubitIndex n) (QubitIndex n) ℂ} (hX_indep : iIndepFun X P)
    (hX_law : ∀ j d k, HasLaw (X (j, d, k))
      (gaussianReal (μ j d k) ⟨(σ j d k) ^ 2, sq_nonneg (σ j d k)⟩) P)
    (hEtg : ∀ i, (Etg i)ᴴ * Etg i = 1) {σ₀ : ℝ} (hσ₀ : 0 ≤ σ₀) (hσ : ∀ j d k, σ₀ ≤ σ j d k) :
    petzRenyiD2 (∫ ω, rzRxEtgEncodedState (fun j d k ↦ X (j, d, k) ω) Etg ∂P) (maxMixedState n) ≤
      log2 (1 + ((2 : ℝ) ^ n - 1) * Real.exp (-(D : ℝ) * σ₀ ^ 2)) :=
  petzRenyiD2_integral_twoRotEtgEncodedState_le (by decide : (1 : Fin 3) ≠ 0) hX_indep hX_law hEtg
    hσ₀ hσ

end Papers.arxiv_2206_08273
