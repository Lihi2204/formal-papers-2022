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

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import Papers.arxiv_2206_08273.SampleConcentration

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Softmax Cross-Entropy Loss, Parameter-Shift Rule, and Gradient Concentration

Formalization under standard Lean axioms of the quantum classification loss, parameter-shift
gradient rule, counterexample to the unaveraged gradient bound of Proposition 4, and repaired
gradient concentration theorems from *Concentration of Data Encoding in Parameterized Quantum
Circuits* (`arXiv:2206.08273v1`, Section 3.1 and Supplementary Material Appendix D).

## Main declarations

- `qnnExpectation`, `softmaxCrossEntropySampleLoss`, `softmaxCrossEntropyLoss`,
  `classAveragedSoftmaxCrossEntropyLoss`: QNN expectation values and softmax cross-entropy loss
  functionals.
- `hasDerivAt_softmaxCrossEntropySampleLoss`, `abs_softmax_sub_pi_single_le_one`,
  `pauliGateRotation`, `paramShiftObs`, `isHermitian_paramShiftObs`, `trace_paramShiftObs`,
  `eigenvalues_paramShiftObs_abs_le_one`, `hasDerivAt_qnnExpectation_pauliGateRotation`: chain
  rule and parameter-shift derivative formula for Pauli rotation gates.
- `prop_bound_gradient_counterexample`: explicit 1-qubit, depth-1 counterexample showing that the
  sample-averaged softmax gradient bound of Proposition 4 does not hold as stated.
- `fixedWeight_gradient_concentration`, `classAveraged_softmax_gradient_concentration`: repaired
  gradient concentration bounds under class-level fixed weights and class-averaged density states.

## Source correspondence

- Section 3.1, Definition 3 (lines 325-333), Eqs. (9)–(10) (lines 347-354), and Proposition 4
  (Eq. (11), lines 359-366) of `arXiv_v1.tex`.
- Appendix D (Proposition 4, Eqs. (S71)–(S80), lines 1149-1196) of `arXiv_v1.tex`.

## Formalization notes

- **Proposition 4 (`arXiv_v1.tex` lines 359-366) and Appendix D (lines 1185-1192)**: Replacing
  the sample-dependent factor $\partial L^{(m)} / \partial h_l$ by $1$ inside the average over $m$
  before taking absolute values is not valid when $\partial L^{(m)} / \partial h_l$ correlates
  with $\mathrm{Tr}(\tilde{H}_l \rho(\bm{x}^{(m)}))$ (`prop_bound_gradient_counterexample`). The
  bound holds when weights depend only on class and observable
  (`fixedWeight_gradient_concentration`) or when the softmax cross-entropy loss is evaluated on
  class-averaged states (`classAveraged_softmax_gradient_concentration`).
-/

public section

namespace Papers.arxiv_2206_08273

open MeasureTheory ProbabilityTheory Matrix
open scoped ComplexOrder

/-! ### Quantum Neural Network Expectation and Cross-Entropy Softmax Loss -/

section ClassificationLossDefs

/-- Expectation value $\mathrm{Re}\,\mathrm{Tr}(H U \rho U^\dagger)$ of an observable `H` after
evolving a quantum state `ρ` by a unitary circuit `U`. -/
def qnnExpectation {ι : Type*} [Fintype ι] (H U ρ : Matrix ι ι ℂ) : ℝ :=
  observableExpectation H (evolveState U ρ)

theorem qnnExpectation_def {ι : Type*} [Fintype ι] (H U ρ : Matrix ι ι ℂ) :
    qnnExpectation H U ρ = observableExpectation H (evolveState U ρ) := by rfl

/-- Sample-wise cross-entropy loss with softmax logits `h` against label vector `y`. -/
noncomputable def softmaxCrossEntropySampleLoss {K : Type*} [Fintype K] (y h : K → ℝ) : ℝ :=
  -∑ k : K, y k * Real.log (Finset.univ.softmax h k)

theorem softmaxCrossEntropySampleLoss_def {K : Type*} [Fintype K] (y h : K → ℝ) :
    softmaxCrossEntropySampleLoss y h = -∑ k : K, y k * Real.log (Finset.univ.softmax h k) := by
  rfl

/-- For a one-hot label `Pi.single k 1`, `softmaxCrossEntropySampleLoss` reduces to
`Finset.univ.logSumExp h - h k`. -/
@[simp]
theorem softmaxCrossEntropySampleLoss_pi_single {K : Type*} [Fintype K] [DecidableEq K]
    [Nonempty K] (k : K) (h : K → ℝ) :
    softmaxCrossEntropySampleLoss (Pi.single k (1 : ℝ)) h = Finset.univ.logSumExp h - h k := by
  rw [softmaxCrossEntropySampleLoss_def, Fintype.sum_eq_single k ?_]
  · rw [Pi.single_eq_same, one_mul, Finset.log_softmax Finset.univ_nonempty h k]; ring
  · intro j hj; rw [Pi.single_eq_of_ne hj, zero_mul]

/-- Average softmax cross-entropy loss over `K` classes and `M` samples per class. -/
noncomputable def softmaxCrossEntropyLoss {K M ι : Type*} [Fintype K] [DecidableEq K]
    [Fintype M] [Fintype ι] (U : Matrix ι ι ℂ) (H : K → Matrix ι ι ℂ)
    (ρ : K → M → Matrix ι ι ℂ) : ℝ :=
  ((Fintype.card K : ℝ) * (Fintype.card M : ℝ))⁻¹ * ∑ k : K, ∑ m : M,
    softmaxCrossEntropySampleLoss (Pi.single k (1 : ℝ)) (fun l ↦ qnnExpectation (H l) U (ρ k m))

theorem softmaxCrossEntropyLoss_def {K M ι : Type*} [Fintype K] [DecidableEq K]
    [Fintype M] [Fintype ι] (U : Matrix ι ι ℂ) (H : K → Matrix ι ι ℂ)
    (ρ : K → M → Matrix ι ι ℂ) :
    softmaxCrossEntropyLoss U H ρ =
      ((Fintype.card K : ℝ) * (Fintype.card M : ℝ))⁻¹ * ∑ k : K, ∑ m : M,
        softmaxCrossEntropySampleLoss (Pi.single k (1 : ℝ))
          (fun l ↦ qnnExpectation (H l) U (ρ k m)) := by rfl

/-- Class-averaged softmax cross-entropy loss evaluated on one representative state `ρbar k` per
class `k`. -/
noncomputable def classAveragedSoftmaxCrossEntropyLoss {K ι : Type*} [Fintype K] [DecidableEq K]
    [Fintype ι] (U : Matrix ι ι ℂ) (H : K → Matrix ι ι ℂ) (ρbar : K → Matrix ι ι ℂ) : ℝ :=
  (Fintype.card K : ℝ)⁻¹ * ∑ k : K,
    softmaxCrossEntropySampleLoss (Pi.single k (1 : ℝ)) (fun l ↦ qnnExpectation (H l) U (ρbar k))

theorem classAveragedSoftmaxCrossEntropyLoss_def {K ι : Type*} [Fintype K] [DecidableEq K]
    [Fintype ι] (U : Matrix ι ι ℂ) (H : K → Matrix ι ι ℂ) (ρbar : K → Matrix ι ι ℂ) :
    classAveragedSoftmaxCrossEntropyLoss U H ρbar =
      (Fintype.card K : ℝ)⁻¹ * ∑ k : K,
        softmaxCrossEntropySampleLoss (Pi.single k (1 : ℝ))
          (fun l ↦ qnnExpectation (H l) U (ρbar k)) := by rfl

end ClassificationLossDefs

/-! ### Chain Rule and Parameter-Shift Rule for Pauli Rotation Gates -/

section ParameterShift

/-- Exact chain-rule derivative of `softmaxCrossEntropySampleLoss y` when `∑ k, y k = 1`. -/
theorem hasDerivAt_softmaxCrossEntropySampleLoss {K : Type*} [Fintype K] [Nonempty K]
    (y : K → ℝ) (hy : ∑ k : K, y k = 1) {h h' : K → ℝ → ℝ} {θ : ℝ}
    (hh : ∀ l, HasDerivAt (h l) (h' l θ) θ) :
    HasDerivAt (fun t ↦ softmaxCrossEntropySampleLoss y (fun l ↦ h l t))
      (∑ l : K, (Finset.univ.softmax (fun j ↦ h j θ) l - y l) * h' l θ) θ := by
  have heq (t : ℝ) : softmaxCrossEntropySampleLoss y (fun l ↦ h l t) =
      Finset.univ.logSumExp (fun l ↦ h l t) - ∑ l : K, y l * h l t := by
    simp_rw [softmaxCrossEntropySampleLoss_def,
      Finset.log_softmax Finset.univ_nonempty (fun l ↦ h l t), mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hy, one_mul, neg_sub]
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun l _ ↦ (hh l).exp
  have hlog : HasDerivAt (fun t ↦ Finset.univ.logSumExp (fun l ↦ h l t))
      (∑ l : K, Finset.univ.softmax (fun j ↦ h j θ) l * h' l θ) θ := by
    simpa only [Finset.logSumExp_def, Finset.sum_div, Finset.softmax_apply,
      mul_div_right_comm] using hsum.log (Finset.sum_exp_pos Finset.univ_nonempty _).ne'
  have hyh := HasDerivAt.fun_sum (u := Finset.univ) fun l _ ↦ (hh l).const_mul (y l)
  refine (hlog.sub hyh).congr_of_eventuallyEq (Filter.Eventually.of_forall heq) |>.congr_deriv ?_
  rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun l _ ↦ by ring

/-- Every component of `softmax h - Pi.single k 1` has absolute value at most `1`. -/
theorem abs_softmax_sub_pi_single_le_one {K : Type*} [Fintype K] [DecidableEq K]
    (k l : K) (h : K → ℝ) :
    |Finset.univ.softmax h l - (Pi.single k (1 : ℝ) : K → ℝ) l| ≤ 1 := by
  have h0 := Finset.softmax_nonneg Finset.univ h l
  have h1 := Finset.softmax_le_one h (Finset.mem_univ l)
  by_cases hlk : l = k
  · subst hlk; rw [Pi.single_eq_same]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [Pi.single_eq_of_ne hlk]; exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- General Pauli rotation gate $\exp(-i \theta P / 2) = \cos(\theta/2) I - i \sin(\theta/2) P$.
-/
noncomputable def pauliGateRotation {ι : Type*} [DecidableEq ι]
    (P : Matrix ι ι ℂ) (θ : ℝ) : Matrix ι ι ℂ :=
  (Real.cos (θ / 2) : ℂ) • 1 - (Complex.I * (Real.sin (θ / 2) : ℂ)) • P

theorem pauliGateRotation_def {ι : Type*} [DecidableEq ι]
    (P : Matrix ι ι ℂ) (θ : ℝ) :
    pauliGateRotation P θ =
      (Real.cos (θ / 2) : ℂ) • 1 - (Complex.I * (Real.sin (θ / 2) : ℂ)) • P := by rfl

@[simp, grind =]
theorem pauliGateRotation_zero {ι : Type*} [DecidableEq ι] (P : Matrix ι ι ℂ) :
    pauliGateRotation P 0 = 1 := by simp [pauliGateRotation_def]

theorem pauliGateRotation_conjTranspose {ι : Type*} [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hP : Pᴴ = P) (θ : ℝ) :
    (pauliGateRotation P θ)ᴴ = pauliGateRotation P (-θ) := by
  simp only [pauliGateRotation_def, conjTranspose_sub, conjTranspose_smul, conjTranspose_one, hP,
    star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I, neg_div, Real.cos_neg,
    Real.sin_neg, Complex.ofReal_neg, mul_neg, neg_mul]

private lemma pauliGateRotation_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hP2 : P * P = 1) (θ₁ θ₂ : ℝ) :
    pauliGateRotation P θ₁ * pauliGateRotation P θ₂ = pauliGateRotation P (θ₁ + θ₂) := by
  let c₁ : ℂ := Real.cos (θ₁ / 2); let s₁ : ℂ := Real.sin (θ₁ / 2)
  let c₂ : ℂ := Real.cos (θ₂ / 2); let s₂ : ℂ := Real.sin (θ₂ / 2)
  have h1 : (c₁ • 1 - (Complex.I * s₁) • P) * (c₂ • 1 - (Complex.I * s₂) • P) =
      (c₁ * c₂ - s₁ * s₂) • (1 : Matrix ι ι ℂ) - (Complex.I * (s₁ * c₂ + c₁ * s₂)) • P := by
    simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
      smul_smul, hP2]
    have hI : Complex.I * s₂ * (Complex.I * s₁) = -(s₁ * s₂) := by
      linear_combination s₁ * s₂ * Complex.I_sq
    rw [hI, mul_comm c₂ c₁, show c₂ * (Complex.I * s₁) = Complex.I * (s₁ * c₂) by ring,
      show Complex.I * s₂ * c₁ = Complex.I * (c₁ * s₂) by ring]; module
  have hcos : ((Real.cos ((θ₁ + θ₂) / 2) : ℝ) : ℂ) = c₁ * c₂ - s₁ * s₂ := by
    rw [add_div, Real.cos_add]; simp [c₁, c₂, s₁, s₂]
  have hsin : ((Real.sin ((θ₁ + θ₂) / 2) : ℝ) : ℂ) = s₁ * c₂ + c₁ * s₂ := by
    rw [add_div, Real.sin_add]; simp [c₁, c₂, s₁, s₂]
  simp_rw [pauliGateRotation_def]; rw [← hcos, ← hsin] at h1; exact h1

theorem pauliGateRotation_conjTranspose_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hP : Pᴴ = P) (hP2 : P * P = 1) (θ : ℝ) :
    (pauliGateRotation P θ)ᴴ * pauliGateRotation P θ = 1 := by
  rw [pauliGateRotation_conjTranspose hP, pauliGateRotation_add hP2, neg_add_cancel,
    pauliGateRotation_zero]

theorem pauliGateRotation_mul_conjTranspose {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hP : Pᴴ = P) (hP2 : P * P = 1) (θ : ℝ) :
    pauliGateRotation P θ * (pauliGateRotation P θ)ᴴ = 1 := by
  rw [pauliGateRotation_conjTranspose hP, pauliGateRotation_add hP2, add_neg_cancel,
    pauliGateRotation_zero]

theorem pauliGateRotation_pauliY_eq_rotY (θ : ℝ) : pauliGateRotation pauliY θ = rotY θ := by
  rw [pauliGateRotation_def, rotY_def, pauliI_eq_one]

/-- Parameter-shift effective observable $\tilde{H}(\theta)$ associated with a gate
$V_2 \exp(-i \theta P / 2) V_1$ and observable $H$. -/
noncomputable def paramShiftObs {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H V₁ V₂ P : Matrix ι ι ℂ) (θ : ℝ) : Matrix ι ι ℂ :=
  ((1 / 2 : ℝ) : ℂ) •
    ((V₂ * pauliGateRotation P (θ + Real.pi / 2) * V₁)ᴴ * H *
        (V₂ * pauliGateRotation P (θ + Real.pi / 2) * V₁) -
      (V₂ * pauliGateRotation P (θ - Real.pi / 2) * V₁)ᴴ * H *
        (V₂ * pauliGateRotation P (θ - Real.pi / 2) * V₁))

theorem paramShiftObs_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H V₁ V₂ P : Matrix ι ι ℂ) (θ : ℝ) :
    paramShiftObs H V₁ V₂ P θ =
      ((1 / 2 : ℝ) : ℂ) •
        ((V₂ * pauliGateRotation P (θ + Real.pi / 2) * V₁)ᴴ * H *
            (V₂ * pauliGateRotation P (θ + Real.pi / 2) * V₁) -
          (V₂ * pauliGateRotation P (θ - Real.pi / 2) * V₁)ᴴ * H *
            (V₂ * pauliGateRotation P (θ - Real.pi / 2) * V₁)) := by rfl

theorem isHermitian_paramShiftObs {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (V₁ V₂ P : Matrix ι ι ℂ) (θ : ℝ) :
    (paramShiftObs H V₁ V₂ P θ).IsHermitian := by
  have hconj (U : Matrix ι ι ℂ) : (Uᴴ * H * U).IsHermitian := by
    rw [IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hH.eq,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [IsHermitian, paramShiftObs_def, conjTranspose_smul, conjTranspose_sub,
    (hconj _).eq, (hconj _).eq, Complex.star_def, Complex.conj_ofReal]

private lemma unitary_prod_conjTranspose_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V₁ V₂ U : Matrix ι ι ℂ} (hV₁ : V₁ᴴ * V₁ = 1) (hV₂ : V₂ᴴ * V₂ = 1) (hU : Uᴴ * U = 1) :
    (V₂ * U * V₁)ᴴ * (V₂ * U * V₁) = 1 := by
  calc (V₂ * U * V₁)ᴴ * (V₂ * U * V₁)
      = V₁ᴴ * (Uᴴ * (V₂ᴴ * V₂) * U) * V₁ := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = 1 := by rw [hV₂, Matrix.mul_one, hU, Matrix.mul_one, hV₁]

theorem trace_paramShiftObs {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) {V₁ V₂ P : Matrix ι ι ℂ} (hP : Pᴴ = P) (hP2 : P * P = 1)
    (hV₁ : V₁ᴴ * V₁ = 1) (hV₂ : V₂ᴴ * V₂ = 1) (θ : ℝ) :
    (paramShiftObs H V₁ V₂ P θ).trace = 0 := by
  have htr (t : ℝ) : ((V₂ * pauliGateRotation P t * V₁)ᴴ * H *
      (V₂ * pauliGateRotation P t * V₁)).trace = H.trace := by
    have hW1 := unitary_prod_conjTranspose_mul_self hV₁ hV₂
      (pauliGateRotation_conjTranspose_mul_self hP hP2 t)
    rw [Matrix.trace_mul_cycle, (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl ι)).mp hW1,
      Matrix.one_mul]
  rw [paramShiftObs_def, Matrix.trace_smul, Matrix.trace_sub, htr, htr, sub_self, smul_zero]

private lemma isHermitian_posSemidef_add_iff_neg_le_eigenvalues {ι : Type*} [Fintype ι]
    [DecidableEq ι] {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (lam : ℝ) :
    (lam • (1 : Matrix ι ι ℂ) + H).PosSemidef ↔ ∀ i, -lam ≤ hH.eigenvalues i := by
  let U := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  have h1 : lam • (1 : Matrix ι ι ℂ) = U * diagonal (fun _ : ι ↦ (lam : ℂ)) * star U := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), ← Matrix.smul_one_eq_diagonal, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, Unitary.mul_star_self_of_mem hH.eigenvectorUnitary.2]; rfl
  have hH' := hH.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at hH'
  have hspec : lam • (1 : Matrix ι ι ℂ) + H =
      U * diagonal (fun i ↦ ((lam + hH.eigenvalues i : ℝ) : ℂ)) * star U := by
    conv_lhs => rw [h1, hH']; rw [← Matrix.add_mul, ← Matrix.mul_add, diagonal_add]
    congr 2; ext i; simp [Complex.ofReal_add]
  rw [hspec, Unitary.isUnit_coe.posSemidef_star_right_conjugate_iff, posSemidef_diagonal_iff]
  exact forall_congr' fun i ↦ by rw [Complex.zero_le_real, ← sub_neg_eq_add, sub_nonneg, neg_le]

theorem eigenvalues_paramShiftObs_abs_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H V₁ V₂ P : Matrix ι ι ℂ} (hH : H.IsHermitian) (hHeig : ∀ i, |hH.eigenvalues i| ≤ 1)
    (hP : Pᴴ = P) (hP2 : P * P = 1) (hV₁ : V₁ᴴ * V₁ = 1) (hV₂ : V₂ᴴ * V₂ = 1)
    (θ : ℝ) (i : ι) :
    |(isHermitian_paramShiftObs hH V₁ V₂ P θ).eigenvalues i| ≤ 1 := by
  have hsubH : ((1 : Matrix ι ι ℂ) - H).PosSemidef := by
    simpa only [one_smul] using
      (isHermitian_posSemidef_sub_iff_eigenvalues_le hH 1).mpr fun j ↦ (abs_le.mp (hHeig j)).2
  have haddH : ((1 : Matrix ι ι ℂ) + H).PosSemidef := by
    simpa only [one_smul] using
      (isHermitian_posSemidef_add_iff_neg_le_eigenvalues hH 1).mpr fun j ↦ (abs_le.mp (hHeig j)).1
  let W (t : ℝ) := V₂ * pauliGateRotation P t * V₁
  have hconj (t : ℝ) : (1 - (W t)ᴴ * H * W t).PosSemidef ∧ (1 + (W t)ᴴ * H * W t).PosSemidef := by
    have hW := unitary_prod_conjTranspose_mul_self hV₁ hV₂
      (pauliGateRotation_conjTranspose_mul_self hP hP2 t)
    have h1 := hsubH.conjTranspose_mul_mul_same (W t)
    have h2 := haddH.conjTranspose_mul_mul_same (W t)
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hW] at h1
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hW] at h2
    exact ⟨h1, h2⟩
  have hle1 : ((1 : Matrix ι ι ℂ) - paramShiftObs H V₁ V₂ P θ).PosSemidef := by
    rw [show (1 : Matrix ι ι ℂ) - paramShiftObs H V₁ V₂ P θ = ((1 / 2 : ℝ) : ℂ) •
        ((1 - (W (θ + Real.pi / 2))ᴴ * H * W (θ + Real.pi / 2)) +
          (1 + (W (θ - Real.pi / 2))ᴴ * H * W (θ - Real.pi / 2))) from by
        rw [paramShiftObs_def]; push_cast; module,
      ← RCLike.ofReal_eq_complex_ofReal, ← RCLike.real_smul_eq_coe_smul (K := ℂ)]
    exact ((hconj _).1.add (hconj _).2).smul (by norm_num)
  have hge1 : ((1 : Matrix ι ι ℂ) + paramShiftObs H V₁ V₂ P θ).PosSemidef := by
    rw [show (1 : Matrix ι ι ℂ) + paramShiftObs H V₁ V₂ P θ = ((1 / 2 : ℝ) : ℂ) •
        ((1 + (W (θ + Real.pi / 2))ᴴ * H * W (θ + Real.pi / 2)) +
          (1 - (W (θ - Real.pi / 2))ᴴ * H * W (θ - Real.pi / 2))) from by
        rw [paramShiftObs_def]; push_cast; module,
      ← RCLike.ofReal_eq_complex_ofReal, ← RCLike.real_smul_eq_coe_smul (K := ℂ)]
    exact ((hconj _).2.add (hconj _).1).smul (by norm_num)
  have hObs := isHermitian_paramShiftObs hH V₁ V₂ P θ
  exact abs_le.mpr
    ⟨((isHermitian_posSemidef_add_iff_neg_le_eigenvalues hObs 1).mp (by simpa using hge1)) i,
     ((isHermitian_posSemidef_sub_iff_eigenvalues_le hObs 1).mp (by simpa using hle1)) i⟩

private lemma evolveState_pauliGateRotation {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hP : Pᴴ = P) (A : Matrix ι ι ℂ) (t : ℝ) :
    evolveState (pauliGateRotation P t) A =
      ((1 / 2 : ℝ) : ℂ) • (A + P * A * P) +
      ((Real.cos t : ℂ)) • (((1 / 2 : ℝ) : ℂ) • (A - P * A * P)) +
      ((Real.sin t : ℂ)) • ((Complex.I * ((1 / 2 : ℝ) : ℂ)) • (A * P - P * A)) := by
  let c : ℂ := Real.cos (t / 2); let s : ℂ := Real.sin (t / 2)
  have h1 : (pauliGateRotation P t)ᴴ = c • 1 + (Complex.I * s) • P := by
    simp only [pauliGateRotation_def, conjTranspose_sub, conjTranspose_smul, conjTranspose_one, hP,
      star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I, neg_mul, c, s]
    rw [neg_smul, sub_neg_eq_add]
  have hexp : evolveState (pauliGateRotation P t) A =
      (c ^ 2) • A + (s ^ 2) • (P * A * P) + (Complex.I * (c * s)) • (A * P - P * A) := by
    rw [evolveState_def, h1, pauliGateRotation_def]
    simp only [sub_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, smul_smul, smul_sub]
    have hI : Complex.I * s * (Complex.I * s) = -s ^ 2 := by
      linear_combination s ^ 2 * Complex.I_sq
    rw [show c * (Complex.I * s) = Complex.I * (c * s) by ring,
      show Complex.I * s * c = Complex.I * (c * s) by ring, hI, neg_smul, ← sq c]; abel
  have ht2 : t = 2 * (t / 2) := by ring
  have hcos2 := Real.cos_two_mul (t / 2); rw [← ht2] at hcos2
  have hsin2 := Real.sin_two_mul (t / 2); rw [← ht2] at hsin2
  have hc2 : c ^ 2 = ((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * Real.cos t := by
    dsimp only [c]; exact_mod_cast (by linarith : Real.cos (t / 2) ^ 2 = 1 / 2 + 1 / 2 * Real.cos t)
  have hs2 : s ^ 2 = ((1 / 2 : ℝ) : ℂ) - ((1 / 2 : ℝ) : ℂ) * Real.cos t := by
    dsimp only [s]; exact_mod_cast (by linarith [Real.cos_sq_add_sin_sq (t / 2)] :
      Real.sin (t / 2) ^ 2 = 1 / 2 - 1 / 2 * Real.cos t)
  have hcs : c * s = ((1 / 2 : ℝ) : ℂ) * Real.sin t := by
    dsimp only [c, s]
    exact_mod_cast (by linarith : Real.cos (t / 2) * Real.sin (t / 2) = 1 / 2 * Real.sin t)
  rw [hexp, hc2, hs2, hcs]; module

/-- Parameter-shift differentiation rule for `qnnExpectation` with respect to a Pauli rotation
angle. -/
theorem hasDerivAt_qnnExpectation_pauliGateRotation {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H V₁ V₂ P ρ : Matrix ι ι ℂ} (hP : Pᴴ = P) (θ : ℝ) :
    HasDerivAt (fun t ↦ qnnExpectation H (V₂ * pauliGateRotation P t * V₁) ρ)
      (observableExpectation (paramShiftObs H V₁ V₂ P θ) ρ) θ := by
  let A := evolveState V₁ ρ
  let M₀ := ((1 / 2 : ℝ) : ℂ) • (A + P * A * P)
  let M₁ := ((1 / 2 : ℝ) : ℂ) • (A - P * A * P)
  let M₂ := (Complex.I * ((1 / 2 : ℝ) : ℂ)) • (A * P - P * A)
  let α₀ := (H * (V₂ * M₀ * V₂ᴴ)).trace.re
  let α₁ := (H * (V₂ * M₁ * V₂ᴴ)).trace.re
  let α₂ := (H * (V₂ * M₂ * V₂ᴴ)).trace.re
  have hval (t : ℝ) : qnnExpectation H (V₂ * pauliGateRotation P t * V₁) ρ =
      α₀ + α₁ * Real.cos t + α₂ * Real.sin t := by
    have hev : evolveState (V₂ * pauliGateRotation P t * V₁) ρ =
        V₂ * (M₀ + (Real.cos t : ℂ) • M₁ + (Real.sin t : ℂ) • M₂) * V₂ᴴ := by
      have h1 : evolveState (V₂ * pauliGateRotation P t * V₁) ρ =
          V₂ * evolveState (pauliGateRotation P t) A * V₂ᴴ := by
        simp only [evolveState_def, Matrix.conjTranspose_mul, Matrix.mul_assoc, A]
      rw [h1, evolveState_pauliGateRotation hP]
    rw [qnnExpectation_def, observableExpectation_def, hev]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul]
    change α₀ + Real.cos t * α₁ + Real.sin t * α₂ = _; ring
  have hderiv := (((hasDerivAt_const θ α₀).add ((Real.hasDerivAt_cos θ).const_mul α₁)).add
    ((Real.hasDerivAt_sin θ).const_mul α₂)).congr_deriv (by ring :
      0 + α₁ * -Real.sin θ + α₂ * Real.cos θ = -α₁ * Real.sin θ + α₂ * Real.cos θ)
  have hobs : observableExpectation (paramShiftObs H V₁ V₂ P θ) ρ =
      -α₁ * Real.sin θ + α₂ * Real.cos θ := by
    have htr (t : ℝ) : (((V₂ * pauliGateRotation P t * V₁)ᴴ * H *
        (V₂ * pauliGateRotation P t * V₁)) * ρ).trace =
        (H * evolveState (V₂ * pauliGateRotation P t * V₁) ρ).trace := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm]
      simp only [evolveState_def, Matrix.mul_assoc]
    rw [observableExpectation_def, paramShiftObs_def, Matrix.smul_mul, Matrix.sub_mul,
      Matrix.trace_smul, Matrix.trace_sub, htr, htr, smul_eq_mul, Complex.re_ofReal_mul,
      Complex.sub_re]
    simp_rw [← observableExpectation_def, ← qnnExpectation_def]
    rw [hval (θ + Real.pi / 2), hval (θ - Real.pi / 2), Real.cos_add_pi_div_two,
      Real.sin_add_pi_div_two, Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two]; ring
  rw [hobs]; exact hderiv.congr_of_eventuallyEq (Filter.Eventually.of_forall hval)

end ParameterShift

/-! ### Counterexample to Proposition 4 (`prop_bound_gradient_counterexample`) -/

section Counterexample

private lemma abs_sub_tanh_le (t : ℝ) : |t - Real.tanh t| ≤ |t| ^ 3 / 3 := by
  have hd_tanh : Differentiable ℝ Real.tanh := fun x ↦ (Real.hasDerivAt_tanh x).differentiableAt
  have hg : Monotone fun x : ℝ ↦ x - Real.tanh x :=
    monotone_of_deriv_nonneg (differentiable_id.sub hd_tanh) fun x ↦ by
      have hd : deriv (fun y ↦ y - Real.tanh y) x = 1 - 1 / Real.cosh x ^ 2 :=
        ((hasDerivAt_id' x).sub (Real.hasDerivAt_tanh x)).deriv
      rw [hd, ← Real.one_sub_tanh_sq x]; linarith [sq_nonneg (Real.tanh x)]
  have hsq (x : ℝ) : Real.tanh x ^ 2 ≤ x ^ 2 := by
    have hpos {y : ℝ} (hy : 0 ≤ y) : Real.tanh y ≤ y := by
      have := hg hy; simp only [Real.tanh_zero, sub_zero] at this; linarith
    rcases le_total 0 x with hx | hx
    · exact pow_le_pow_left₀ (Real.tanh_nonneg hx) (hpos hx) 2
    · simpa only [Real.tanh_neg, neg_sq] using
        pow_le_pow_left₀ (Real.tanh_nonneg (neg_nonneg.mpr hx)) (hpos (neg_nonneg.mpr hx)) 2
  have hh : Monotone fun x : ℝ ↦ x ^ 3 / 3 - (x - Real.tanh x) :=
    monotone_of_deriv_nonneg (((differentiable_pow 3).div_const 3).sub
      (differentiable_id.sub hd_tanh)) fun x ↦ by
        have hd : deriv (fun y ↦ y ^ 3 / 3 - (y - Real.tanh y)) x =
            (3 : ℝ) * x ^ (3 - 1) / 3 - (1 - 1 / Real.cosh x ^ 2) :=
          (((hasDerivAt_pow 3 x).div_const 3).sub
            ((hasDerivAt_id' x).sub (Real.hasDerivAt_tanh x))).deriv
        rw [hd, ← Real.one_sub_tanh_sq x]; have := hsq x; norm_num; linarith
  have hnn {x : ℝ} (hx : 0 ≤ x) : 0 ≤ x - Real.tanh x ∧ x - Real.tanh x ≤ x ^ 3 / 3 := by
    have h1 := hg hx; have h2 := hh hx
    simp only [Real.tanh_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div] at h1 h2
    exact ⟨h1, by linarith⟩
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg (hnn ht).1, abs_of_nonneg ht]; exact (hnn ht).2
  · obtain ⟨h1, h2⟩ := hnn (neg_nonneg.mpr ht)
    rw [show t - Real.tanh t = -((-t) - Real.tanh (-t)) by rw [Real.tanh_neg]; ring,
      abs_neg, abs_of_nonneg h1, abs_of_nonpos ht]; exact h2

private lemma integral_comp_mp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [TopologicalSpace β] [OpensMeasurableSpace β] {μ : Measure α} {ν : Measure β} {f : α → β}
    (hf : MeasurePreserving f μ ν) {g : β → ℝ} (hg : Continuous g) :
    ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  rw [← hf.map_eq, integral_map hf.measurable.aemeasurable
    (hf.map_eq.symm ▸ hg.aestronglyMeasurable)]

private lemma integral_cos_sq_pi_div_two :
    let ν := gaussianReal (Real.pi / 2) ⟨10 ^ 2, by norm_num⟩
    (∫ x, Real.cos x ^ 2 ∂ν = (1 - Real.exp (-200)) / 2) ∧
    (∫ x, Real.sin x ^ 2 ∂ν = (1 + Real.exp (-200)) / 2) := by
  intro ν
  have : IsProbabilityMeasure ν := ProbabilityTheory.instIsProbabilityMeasureGaussianReal _ _
  have h2x : HasLaw (fun x : ℝ ↦ x * 2) (gaussianReal Real.pi (400 : NNReal)) ν := by
    have hv : NNReal.mk (2 ^ 2) (sq_nonneg _) * ⟨10 ^ 2, by norm_num⟩ = (400 : NNReal) := by
      ext; change (2 ^ 2 : ℝ) * 10 ^ 2 = 400; norm_num
    simpa [hv, show 2 * (Real.pi / 2) = Real.pi by ring] using
      gaussianReal_mul_const (HasLaw.id (μ := ν)) 2
  have hcos2 : ∫ x, Real.cos (2 * x) ∂ν = -Real.exp (-200) := by
    have h := HasLaw.integral_cos_gaussianReal_nnreal h2x
    simp only [mul_comm _ (2 : ℝ), Real.cos_pi, mul_neg_one, NNReal.coe_ofNat] at h
    norm_num at h; exact h
  have hcsq : ∫ x, Real.cos x ^ 2 ∂ν = (1 - Real.exp (-200)) / 2 := by
    have hint : Integrable (fun x : ℝ ↦ Real.cos (2 * x)) ν :=
      Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun x ↦ by
        simpa [Real.norm_eq_abs] using Real.abs_cos_le_one _)
    rw [show (fun x : ℝ ↦ Real.cos x ^ 2) = fun x ↦ (1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.cos (2 * x)
        from funext fun x ↦ by have := Real.cos_two_mul x; linarith,
      integral_add (integrable_const _) (hint.const_mul _), integral_const, integral_const_mul,
      probReal_univ, smul_eq_mul, one_mul, hcos2]; ring
  have hssq : ∫ x, Real.sin x ^ 2 ∂ν = (1 + Real.exp (-200)) / 2 := by
    have hint : Integrable (fun x : ℝ ↦ Real.cos x ^ 2) ν :=
      Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact Real.cos_sq_le_one x)
    rw [show (fun x : ℝ ↦ Real.sin x ^ 2) = fun x ↦ (1 : ℝ) - Real.cos x ^ 2 from
        funext fun x ↦ by linarith [Real.cos_sq_add_sin_sq x],
      integral_sub (integrable_const _) hint, integral_const, probReal_univ, smul_eq_mul, one_mul,
      hcsq]; ring
  exact ⟨hcsq, hssq⟩

private lemma exp_div_add_exp_eq_tanh (x y : ℝ) :
    Real.exp y / (Real.exp x + Real.exp y) = (1 + Real.tanh ((y - x) / 2)) / 2 := by
  let t := (y - x) / 2
  have hc : 0 < Real.cosh t := Real.cosh_pos t
  have hsum : 2 * Real.cosh t = Real.exp t + Real.exp (-t) := by
    have h := congrArg (· * Real.cosh t) (by linarith [Real.one_add_tanh t, Real.one_sub_tanh t] :
      (2 : ℝ) = Real.exp t / Real.cosh t + Real.exp (-t) / Real.cosh t)
    field_simp [hc.ne'] at h ⊢; linarith
  have he : Real.exp ((x + y) / 2) ≠ 0 := Real.exp_ne_zero _
  calc Real.exp y / (Real.exp x + Real.exp y)
      = (Real.exp t * Real.exp ((x + y) / 2)) /
          ((Real.exp t + Real.exp (-t)) * Real.exp ((x + y) / 2)) := by
        rw [add_mul, ← Real.exp_add, ← Real.exp_add,
          show t + (x + y) / 2 = y by ring, show -t + (x + y) / 2 = x by ring, add_comm]
    _ = Real.exp t / (Real.exp t + Real.exp (-t)) := mul_div_mul_right _ _ he
    _ = (1 + Real.tanh t) / 2 := by
        rw [Real.one_add_tanh t, ← hsum, div_div, mul_comm (Real.cosh t) 2]

private noncomputable def cWeight (k : Fin 2) (q : ℝ × ℝ) : ℝ :=
  let a := Real.cos q.1; let b := Real.sin q.1 * Real.cos q.2
  if k = 0 then (Real.exp b / (Real.exp a + Real.exp b)) * (a + b)
  else -(Real.exp a / (Real.exp a + Real.exp b)) * (a + b)

private lemma continuous_cWeight (k : Fin 2) : Continuous (cWeight k) := by
  change Continuous fun q : ℝ × ℝ ↦
    if k = 0 then (Real.exp (Real.sin q.1 * Real.cos q.2) /
        (Real.exp (Real.cos q.1) + Real.exp (Real.sin q.1 * Real.cos q.2))) *
      (Real.cos q.1 + Real.sin q.1 * Real.cos q.2)
    else -(Real.exp (Real.cos q.1) /
        (Real.exp (Real.cos q.1) + Real.exp (Real.sin q.1 * Real.cos q.2))) *
      (Real.cos q.1 + Real.sin q.1 * Real.cos q.2)
  split_ifs <;> fun_prop (disch := intro q; exact (by positivity : Real.exp _ + Real.exp _ ≠ 0))

private lemma abs_cWeight_le_two (k : Fin 2) (q : ℝ × ℝ) : |cWeight k q| ≤ 2 := by
  dsimp only [cWeight]; set a := Real.cos q.1; set b := Real.sin q.1 * Real.cos q.2
  have hab : |a + b| ≤ 2 := by
    have hb : |b| ≤ 1 := by
      rw [abs_mul]; exact (mul_le_mul (Real.abs_sin_le_one _) (Real.abs_cos_le_one _)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    linarith [abs_add_le a b, Real.abs_cos_le_one q.1]
  have hden : 0 < Real.exp a + Real.exp b := by positivity
  have h0 : |Real.exp b / (Real.exp a + Real.exp b)| ≤ 1 := by
    rw [abs_of_nonneg (by positivity), div_le_one hden]; linarith [Real.exp_pos a]
  have h1 : |-(Real.exp a / (Real.exp a + Real.exp b))| ≤ 1 := by
    rw [abs_neg, abs_of_nonneg (by positivity), div_le_one hden]; linarith [Real.exp_pos b]
  split_ifs <;> rw [abs_mul]
  · exact (mul_le_mul h0 hab (abs_nonneg _) zero_le_one).trans_eq (one_mul 2)
  · exact (mul_le_mul h1 hab (abs_nonneg _) zero_le_one).trans_eq (one_mul 2)

private lemma four_avg_weight (k : Fin 2) (a b : ℝ) :
    let g : ℝ → ℝ → ℝ := fun x y ↦
      if k = 0 then (Real.exp y / (Real.exp x + Real.exp y)) * (x + y)
      else -(Real.exp x / (Real.exp x + Real.exp y)) * (x + y)
    (g a b + g (-a) (-b) + g (-a) b + g a (-b)) / 4 =
      (b ^ 2 - a ^ 2) / 4 +
        (1 / 2 : ℝ) * (((a + b) / 2) * ((a - b) / 2 - Real.tanh ((a - b) / 2)) +
          ((a - b) / 2) * ((a + b) / 2 - Real.tanh ((a + b) / 2))) := by
  intro g
  have h0 := exp_div_add_exp_eq_tanh
  have h1 (x y : ℝ) : -(Real.exp x / (Real.exp x + Real.exp y)) =
      (-1 + Real.tanh ((y - x) / 2)) / 2 := by
    have hsum : Real.exp x / (Real.exp x + Real.exp y) +
        Real.exp y / (Real.exp x + Real.exp y) = 1 := by
      rw [← add_div, div_self (by positivity)]
    linarith [h0 x y]
  have hneg (x y : ℝ) : (-y - -x) / 2 = -((y - x) / 2) := by ring
  have hpair (x y : ℝ) : g x y + g (-x) (-y) = (x + y) * Real.tanh ((y - x) / 2) := by
    by_cases hk : k = 0 <;> simp only [g, hk, ↓reduceIte, h0, h1, hneg, Real.tanh_neg] <;> ring
  have hp1 := hpair a b
  have hp2 := hpair (-a) b
  rw [neg_neg, show -a + b = b - a by ring, show b - -a = b + a by ring] at hp2
  rw [show g a b + g (-a) (-b) + g (-a) b + g a (-b) =
      (g a b + g (-a) (-b)) + (g (-a) b + g a (-b)) by ring, hp1, hp2,
    show Real.tanh ((b - a) / 2) = -Real.tanh ((a - b) / 2) by
      rw [show (b - a) / 2 = -((a - b) / 2) by ring, Real.tanh_neg],
    show (b + a) / 2 = (a + b) / 2 by ring]; ring

private lemma integral_cWeight_lt (k : Fin 2) :
    let ν := gaussianReal (Real.pi / 2) ⟨10 ^ 2, by norm_num⟩
    ∫ q, cWeight k q ∂(ν.prod ν) < -(0.04 : ℝ) := by
  intro ν
  have : IsProbabilityMeasure ν := ProbabilityTheory.instIsProbabilityMeasureGaussianReal _ _
  let T : ℝ → ℝ := fun x ↦ Real.pi - x
  have hT : MeasurePreserving T ν ν := by
    have h := gaussianReal_add_const (gaussianReal_neg (HasLaw.id (μ := ν))) Real.pi
    rw [show (fun ω ↦ (-id) ω + Real.pi) = T from funext fun x ↦ by
      simp only [Pi.neg_apply, id_eq, T]; ring,
      show -(Real.pi / 2) + Real.pi = Real.pi / 2 by ring] at h
    exact ⟨(continuous_const.sub continuous_id).measurable, h.map_eq⟩
  have hint0 : Integrable (cWeight k) (ν.prod ν) := Integrable.of_bound
    (continuous_cWeight k).aestronglyMeasurable 2 (Filter.Eventually.of_forall fun q ↦ by
      simpa [Real.norm_eq_abs] using abs_cWeight_le_two k q)
  have hI {φ : ℝ × ℝ → ℝ × ℝ} (hφ : MeasurePreserving φ (ν.prod ν) (ν.prod ν)) :
      Integrable (fun q ↦ cWeight k (φ q)) (ν.prod ν) ∧
        ∫ q, cWeight k (φ q) ∂(ν.prod ν) = ∫ q, cWeight k q ∂(ν.prod ν) :=
    ⟨hφ.integrable_comp_of_integrable hint0, integral_comp_mp hφ (continuous_cWeight k)⟩
  obtain ⟨hi12, he12⟩ := hI (hT.prod hT)
  obtain ⟨hi1, he1⟩ := hI (hT.prod (MeasurePreserving.id ν))
  obtain ⟨hi2, he2⟩ := hI ((MeasurePreserving.id ν).prod hT)
  let f₁ : ℝ × ℝ → ℝ := fun q ↦ ((Real.sin q.1 * Real.cos q.2) ^ 2 - Real.cos q.1 ^ 2) / 4
  let f₂ : ℝ × ℝ → ℝ := fun q ↦
    let a := Real.cos q.1; let b := Real.sin q.1 * Real.cos q.2
    let u := (a - b) / 2; let v := (a + b) / 2
    (1 / 2 : ℝ) * (v * (u - Real.tanh u) + u * (v - Real.tanh v))
  have havg (q : ℝ × ℝ) :
      (cWeight k q + cWeight k (T q.1, T q.2) + cWeight k (T q.1, q.2) + cWeight k (q.1, T q.2)) /
        4 = f₁ q + f₂ q := by
    simpa only [cWeight, Real.cos_pi_sub, Real.sin_pi_sub, mul_neg, neg_mul, f₁, f₂, T] using
      four_avg_weight k (Real.cos q.1) (Real.sin q.1 * Real.cos q.2)
  have hint_avg : ∫ q, cWeight k q ∂(ν.prod ν) = ∫ q, (f₁ q + f₂ q) ∂(ν.prod ν) := by
    have hsum : ∫ q, (cWeight k q + cWeight k (T q.1, T q.2) + cWeight k (T q.1, q.2) +
        cWeight k (q.1, T q.2)) ∂(ν.prod ν) = 4 * ∫ q, cWeight k q ∂(ν.prod ν) := by
      rw [integral_add
          (f := fun q ↦ cWeight k q + cWeight k (T q.1, T q.2) + cWeight k (T q.1, q.2))
          (g := fun q ↦ cWeight k (q.1, T q.2)) ((hint0.add hi12).add hi1) hi2,
        integral_add (f := fun q ↦ cWeight k q + cWeight k (T q.1, T q.2))
          (g := fun q ↦ cWeight k (T q.1, q.2)) (hint0.add hi12) hi1,
        integral_add (f := cWeight k) (g := fun q ↦ cWeight k (T q.1, T q.2)) hint0 hi12]
      change ∫ q, cWeight k (T q.1, T q.2) ∂(ν.prod ν) = _ at he12
      change ∫ q, cWeight k (T q.1, q.2) ∂(ν.prod ν) = _ at he1
      change ∫ q, cWeight k (q.1, T q.2) ∂(ν.prod ν) = _ at he2
      rw [he12, he1, he2]; ring
    rw [show ∫ q, cWeight k q ∂(ν.prod ν) = (∫ q, (cWeight k q + cWeight k (T q.1, T q.2) +
        cWeight k (T q.1, q.2) + cWeight k (q.1, T q.2)) ∂(ν.prod ν)) / 4 by linarith,
      ← integral_div]
    exact integral_congr_ae (Filter.Eventually.of_forall havg)
  have hf2_abs (q : ℝ × ℝ) : |f₂ q| ≤ 1 / 48 := by
    dsimp only [f₂]; set a := Real.cos q.1; set b := Real.sin q.1 * Real.cos q.2
    set u := (a - b) / 2; set v := (a + b) / 2
    have hle1 : |v * (u - Real.tanh u) + u * (v - Real.tanh v)| ≤
        |v| * (|u| ^ 3 / 3) + |u| * (|v| ^ 3 / 3) := by
      refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (abs_sub_tanh_le u) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (abs_sub_tanh_le v) (abs_nonneg _))
    have hab : a ^ 2 + b ^ 2 ≤ 1 := by
      have hb : b ^ 2 ≤ Real.sin q.1 ^ 2 := by
        nlinarith [Real.cos_sq_le_one q.2, sq_nonneg (Real.sin q.1)]
      linarith [Real.cos_sq_add_sin_sq q.1]
    have huv_sq : u ^ 2 + v ^ 2 ≤ 1 / 2 := by
      have : u ^ 2 + v ^ 2 = (a ^ 2 + b ^ 2) / 2 := by dsimp [u, v]; ring
      linarith
    have huv_prod : |u| * |v| ≤ 1 / 4 := by
      linarith [two_mul_le_add_sq |u| |v|, sq_abs u, sq_abs v]
    have hcub : |v| * (|u| ^ 3 / 3) + |u| * (|v| ^ 3 / 3) = (|u| * |v|) * (u ^ 2 + v ^ 2) / 3 := by
      rw [← sq_abs u, ← sq_abs v]; ring
    have hprod_le : (|u| * |v|) * (u ^ 2 + v ^ 2) / 3 ≤ 1 / 24 := by
      nlinarith [abs_nonneg u, abs_nonneg v]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
  have hint_b {g : ℝ × ℝ → ℝ} (hc : Continuous g) (hb : ∀ q, |g q| ≤ 1) :
      Integrable g (ν.prod ν) := Integrable.of_bound hc.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun q ↦ by simpa [Real.norm_eq_abs] using hb q)
  have hf1_int : Integrable f₁ (ν.prod ν) := hint_b (by fun_prop) fun q ↦ by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), div_le_one (by norm_num)]
    have h1 : (Real.sin q.1 * Real.cos q.2) ^ 2 ≤ 1 := by
      nlinarith [Real.sin_sq_le_one q.1, Real.cos_sq_le_one q.2, sq_nonneg (Real.sin q.1),
        sq_nonneg (Real.cos q.2)]
    rw [abs_le]; constructor <;>
      linarith [sq_nonneg (Real.sin q.1 * Real.cos q.2), Real.cos_sq_le_one q.1,
        sq_nonneg (Real.cos q.1)]
  have hf2_int : Integrable f₂ (ν.prod ν) := Integrable.of_bound (by fun_prop) (1 / 48)
    (Filter.Eventually.of_forall fun q ↦ by simpa [Real.norm_eq_abs] using hf2_abs q)
  have hcs := integral_cos_sq_pi_div_two
  have hf1_eq : ∫ q, f₁ q ∂(ν.prod ν) =
      ((1 + Real.exp (-200)) * (1 - Real.exp (-200)) / 4 - (1 - Real.exp (-200)) / 2) / 4 := by
    have hp1 : ∫ q, Real.sin q.1 ^ 2 * Real.cos q.2 ^ 2 ∂(ν.prod ν) =
        (1 + Real.exp (-200)) / 2 * ((1 - Real.exp (-200)) / 2) := by
      rw [integral_prod_mul (fun x ↦ Real.sin x ^ 2) (fun y ↦ Real.cos y ^ 2), hcs.2, hcs.1]
    have hp2 : ∫ q, Real.cos q.1 ^ 2 ∂(ν.prod ν) = (1 - Real.exp (-200)) / 2 := by
      have hm := integral_prod_mul (μ := ν) (ν := ν) (fun x ↦ Real.cos x ^ 2) (fun _ ↦ (1 : ℝ))
      simp only [mul_one, integral_const, probReal_univ, one_smul] at hm
      exact hm.trans hcs.1
    have hi1 : Integrable (fun q : ℝ × ℝ ↦ Real.sin q.1 ^ 2 * Real.cos q.2 ^ 2) (ν.prod ν) :=
      hint_b (by fun_prop) fun q ↦ by
        rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
        nlinarith [Real.sin_sq_le_one q.1, Real.cos_sq_le_one q.2, sq_nonneg (Real.sin q.1),
          sq_nonneg (Real.cos q.2)]
    have hi2 : Integrable (fun q : ℝ × ℝ ↦ Real.cos q.1 ^ 2) (ν.prod ν) :=
      hint_b (by fun_prop) fun q ↦ by
        rw [abs_of_nonneg (sq_nonneg _)]; exact Real.cos_sq_le_one _
    rw [show f₁ = fun q ↦ (Real.sin q.1 ^ 2 * Real.cos q.2 ^ 2 - Real.cos q.1 ^ 2) / 4 from
      funext fun q ↦ by dsimp only [f₁]; rw [mul_pow],
      integral_div, integral_sub hi1 hi2, hp1, hp2]; ring
  have hf2_le : ∫ q, f₂ q ∂(ν.prod ν) ≤ 1 / 48 := by
    simpa [integral_const, probReal_univ] using
      integral_mono hf2_int (integrable_const (1 / 48 : ℝ))
        fun q ↦ (le_abs_self _).trans (hf2_abs q)
  have hexp_le : Real.exp (-200 : ℝ) ≤ 1 / 10000 := by
    have h100 : (101 : ℝ) ≤ Real.exp 100 := by linarith [Real.add_one_le_exp (100 : ℝ)]
    have h200 : (10000 : ℝ) ≤ Real.exp 200 := by
      rw [show (200 : ℝ) = 100 + 100 by norm_num, Real.exp_add]; nlinarith
    rw [Real.exp_neg, inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) h200
  have hexp_pos : 0 < Real.exp (-200 : ℝ) := Real.exp_pos _
  rw [hint_avg, integral_add hf1_int hf2_int, hf1_eq]
  nlinarith [sq_nonneg (Real.exp (-200 : ℝ))]

private lemma counterexample_qnnExpectation (x : Fin 1 → Fin 1 → Fin 3 → ℝ) (θ : ℝ) :
    let H : Fin 2 → Matrix (QubitIndex 1) (QubitIndex 1) ℂ :=
      ![pauliString (fun _ ↦ 1), pauliString (fun _ ↦ 2)]
    let U := pauliGateRotation (pauliString (fun _ ↦ 3)) θ
    let ρ := u3EtgEncodedState x Fin.elim0
    qnnExpectation (H 0) U ρ =
      Real.cos θ * Real.cos (x 0 0 1) - Real.sin θ * Real.sin (x 0 0 1) * Real.cos (x 0 0 2) ∧
    qnnExpectation (H 1) U ρ =
      Real.sin θ * Real.cos (x 0 0 1) + Real.cos θ * Real.sin (x 0 0 1) * Real.cos (x 0 0 2) := by
  intro H U ρ
  have hU_kr : U = Matrix.piKronecker (fun _ : Fin 1 ↦ rotY θ) := by
    ext r c; dsimp only [U]
    rw [pauliGateRotation_def, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply,
      Matrix.one_apply, pauliString_apply, Fin.prod_univ_one, Matrix.piKronecker_apply,
      Fin.prod_univ_one, pauliBasis_three, rotY_def, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.smul_apply, pauliI_eq_one, Matrix.one_apply]
    simp only [funext_iff, Fin.forall_fin_one]
  have hρ_kr : ρ = Matrix.piKronecker (fun _ : Fin 1 ↦
      gateU3 (x 0 0 0) (x 0 0 1) (x 0 0 2) * singleZeroState *
        (gateU3 (x 0 0 0) (x 0 0 1) (x 0 0 2))ᴴ) := by
    dsimp only [ρ]
    rw [u3EtgEncodedState_def, u3EtgUnitary_one, u3LayerUnitary_def, zeroState_eq_piKronecker,
      evolveState_def, Matrix.piKronecker_conjTranspose, Matrix.piKronecker_mul,
      Matrix.piKronecker_mul]
    congr 1; funext i; fin_cases i; rfl
  have hexp (B : Matrix (Fin 2) (Fin 2) ℂ) :
      qnnExpectation (Matrix.piKronecker fun _ : Fin 1 ↦ B) U ρ =
        (B * (rotY θ * (gateU3 (x 0 0 0) (x 0 0 1) (x 0 0 2) * singleZeroState *
          (gateU3 (x 0 0 0) (x 0 0 1) (x 0 0 2))ᴴ) * (rotY θ)ᴴ)).trace.re := by
    rw [qnnExpectation_def, observableExpectation_def, evolveState_def, hU_kr, hρ_kr,
      Matrix.piKronecker_conjTranspose, Matrix.piKronecker_mul, Matrix.piKronecker_mul,
      Matrix.piKronecker_mul, Matrix.trace_piKronecker, Fin.prod_univ_one]
  have hH0 : H 0 = Matrix.piKronecker (fun _ : Fin 1 ↦ pauliBasis 1) := by
    ext r c; simp [H, pauliString_def]
  have hH1 : H 1 = Matrix.piKronecker (fun _ : Fin 1 ↦ pauliBasis 2) := by
    ext r c; simp [H, pauliString_def]
  have hrot : rotY θ * (gateU3 (x 0 0 0) (x 0 0 1) (x 0 0 2) * singleZeroState *
      (gateU3 (x 0 0 0) (x 0 0 1) (x 0 0 2))ᴴ) * (rotY θ)ᴴ =
      ((1 / 2 : ℝ) : ℂ) • (pauliBasis 0 +
        ((Real.cos θ * Real.cos (x 0 0 1) - Real.sin θ * Real.sin (x 0 0 1) * Real.cos (x 0 0 2) :
          ℝ) : ℂ) • pauliBasis 1 +
        ((Real.sin θ * Real.cos (x 0 0 1) + Real.cos θ * Real.sin (x 0 0 1) * Real.cos (x 0 0 2) :
          ℝ) : ℂ) • pauliBasis 2 +
        ((Real.sin (x 0 0 1) * Real.sin (x 0 0 2) : ℝ) : ℂ) • pauliBasis 3) := by
    rw [gateU3_singleZeroState_conjTranspose]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
      rotY_mul_pauliI_mul_conjTranspose, rotY_mul_pauliZ_mul_conjTranspose,
      rotY_mul_pauliX_mul_conjTranspose, rotY_mul_pauliY_mul_conjTranspose, smul_add, smul_smul]
    simp only [← pauliBasis_zero, ← pauliBasis_one, ← pauliBasis_two, ← pauliBasis_three]
    push_cast; module
  refine ⟨?_, ?_⟩ <;> [rw [hH0, hexp, hrot]; rw [hH1, hexp, hrot]] <;>
    simp [Matrix.mul_add, Matrix.trace_add, Matrix.trace_smul, trace_pauliBasis_mul,
      -pauliBasis_zero, -pauliBasis_one, -pauliBasis_two, -pauliBasis_three,
      -Complex.ofReal_cos, -Complex.ofReal_sin] <;> ring

private lemma abs_eigenvalues_le_one_of_sq_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (hsq : H * H = 1) (i : ι) :
    |hH.eigenvalues i| ≤ 1 := by
  have hsub : ((1 : Matrix ι ι ℂ) - H).PosSemidef := by
    have hid : ((2 : ℝ) : ℂ) • ((1 : Matrix ι ι ℂ) - H) = (1 - H)ᴴ * (1 - H) := by
      rw [conjTranspose_sub, conjTranspose_one, hH.eq]
      simp only [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, hsq]; push_cast; module
    have h2 := Matrix.posSemidef_conjTranspose_mul_self (1 - H)
    rw [← hid, ← RCLike.ofReal_eq_complex_ofReal, ← RCLike.real_smul_eq_coe_smul (K := ℂ)] at h2
    simpa [smul_smul] using h2.smul (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hadd : ((1 : Matrix ι ι ℂ) + H).PosSemidef := by
    have hid : ((2 : ℝ) : ℂ) • ((1 : Matrix ι ι ℂ) + H) = (1 + H)ᴴ * (1 + H) := by
      rw [conjTranspose_add, conjTranspose_one, hH.eq]
      simp only [add_mul, mul_add, Matrix.one_mul, Matrix.mul_one, hsq]; push_cast; module
    have h2 := Matrix.posSemidef_conjTranspose_mul_self (1 + H)
    rw [← hid, ← RCLike.ofReal_eq_complex_ofReal, ← RCLike.real_smul_eq_coe_smul (K := ℂ)] at h2
    simpa [smul_smul] using h2.smul (by norm_num : (0 : ℝ) ≤ 1 / 2)
  exact abs_le.mpr
    ⟨((isHermitian_posSemidef_add_iff_neg_le_eigenvalues hH 1).mp (by simpa using hadd)) i,
     ((isHermitian_posSemidef_sub_iff_eigenvalues_le hH 1).mp (by simpa using hsub)) i⟩

/-- Explicit 1-qubit, depth-1, 2-class counterexample showing that the unaveraged sample
softmax cross-entropy gradient bound in Proposition 4 does not hold as stated. -/
theorem prop_bound_gradient_counterexample :
    let n : ℕ := 1
    let D : ℕ := 1
    let K : ℕ := 2
    let M : ℕ := 1000000
    let σ₀ : ℝ := 10
    let ε : ℝ := 1 / 100
    let Ω := Fin 2 × Fin 1000000 × Fin 1 × Fin 1 × Fin 3 → ℝ
    let μ : Fin 2 → Fin 1 → Fin 1 → Fin 3 → ℝ := fun _ _ _ c ↦ if c = 0 then 0 else Real.pi / 2
    let P : Measure Ω := Measure.pi (fun p : Fin 2 × Fin 1000000 × Fin 1 × Fin 1 × Fin 3 ↦
      gaussianReal (μ p.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) ⟨10 ^ 2, by norm_num⟩)
    let Etg : Fin 0 → Matrix (QubitIndex 1) (QubitIndex 1) ℂ := Fin.elim0
    let H : Fin 2 → Matrix (QubitIndex 1) (QubitIndex 1) ℂ :=
      ![pauliString (fun _ ↦ 1), pauliString (fun _ ↦ 2)]
    let U : ℝ → Matrix (QubitIndex 1) (QubitIndex 1) ℂ :=
      fun θ ↦ pauliGateRotation (pauliString (fun _ ↦ 3)) θ
    (ε ∈ Set.Ioo 0 1 ∧ 0 < σ₀ ∧
      (σ₀ ^ 2)⁻¹ * (((n : ℝ) + 4) * Real.log 2 + 2 * Real.log (1 / ε)) ≤ (D : ℝ)) ∧
    iIndepFun (fun p (ω : Ω) ↦ ω p) P ∧
    (∀ k m j d c, HasLaw (fun ω : Ω ↦ ω (k, m, j, d, c))
      (gaussianReal (μ k j d c) ⟨10 ^ 2, by norm_num⟩) P) ∧
    (∀ k, (H k).IsHermitian) ∧
    (∀ k (hH : (H k).IsHermitian) i, |hH.eigenvalues i| ≤ 1) ∧
    (∀ θ, (U θ)ᴴ * U θ = 1) ∧
    P.real {ω | |deriv (fun θ ↦ softmaxCrossEntropyLoss (U θ) H
        (fun k m ↦ u3EtgEncodedState (fun j d c ↦ ω (k, m, j, d, c)) Etg)) 0| ≤
      (K : ℝ) * ε} < 1 - 2 * Real.exp (-(M : ℝ) * ε ^ 2 / 8) := by
  intro n D K M σ₀ ε Ω μ P Etg H U
  let νp : Fin 2 × Fin 1000000 × Fin 1 × Fin 1 × Fin 3 → Measure ℝ := fun p ↦
    gaussianReal (μ p.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) ⟨10 ^ 2, by norm_num⟩
  have : ∀ p, IsProbabilityMeasure (νp p) := fun _ ↦
    ProbabilityTheory.instIsProbabilityMeasureGaussianReal _ _
  have : IsProbabilityMeasure P := MeasureTheory.Measure.pi.instIsProbabilityMeasure νp
  have hD_cond : ε ∈ Set.Ioo 0 1 ∧ 0 < σ₀ ∧
      (σ₀ ^ 2)⁻¹ * (((n : ℝ) + 4) * Real.log 2 + 2 * Real.log (1 / ε)) ≤ (D : ℝ) := by
    refine ⟨⟨by norm_num [ε], by norm_num [ε]⟩, by norm_num [σ₀], ?_⟩
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos zero_lt_two]
    have hlog100 := Real.log_le_log (by norm_num : (0 : ℝ) < 100) (by norm_num : (100 : ℝ) ≤ 2 ^ 7)
    rw [Real.log_pow] at hlog100; norm_num at hlog100
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    norm_num [n, D, σ₀, ε]; linarith
  have hX_law : ∀ k m j d c, HasLaw (fun ω : Ω ↦ ω (k, m, j, d, c))
      (gaussianReal (μ k j d c) ⟨10 ^ 2, by norm_num⟩) P :=
    fun k m j d c ↦ (measurePreserving_eval νp (k, m, j, d, c)).hasLaw
  refine ⟨hD_cond, iIndepFun_pi fun _ ↦ aemeasurable_id, hX_law,
    fun k ↦ by fin_cases k <;> exact isHermitian_pauliString _,
    fun k hH i ↦ abs_eigenvalues_le_one_of_sq_eq_one hH
      (by fin_cases k <;> exact pauliString_mul_self _) i,
    fun θ ↦ pauliGateRotation_conjTranspose_mul_self (pauliString_conjTranspose _)
      (pauliString_mul_self _) θ, ?_⟩
  let W : Fin 2 × Fin M → Ω → ℝ := fun p ω ↦
    cWeight p.1 (ω (p.1, p.2, 0, 0, 1), ω (p.1, p.2, 0, 0, 2))
  have hderiv (ω : Ω) :
      deriv (fun θ ↦ softmaxCrossEntropyLoss (U θ) H
          (fun k m ↦ u3EtgEncodedState (fun j d c ↦ ω (k, m, j, d, c)) Etg)) 0 =
        ((2 * M : ℝ))⁻¹ * ∑ p : Fin 2 × Fin M, W p ω := by
    have hloss_k (k : Fin 2) (m : Fin M) :
        HasDerivAt (fun θ ↦ softmaxCrossEntropySampleLoss (Pi.single k (1 : ℝ))
          (fun l ↦ qnnExpectation (H l) (U θ)
            (u3EtgEncodedState (fun j d c ↦ ω (k, m, j, d, c)) Etg))) (W (k, m) ω) 0 := by
      let x := fun j d c ↦ ω (k, m, j, d, c)
      let a := Real.cos (x 0 0 1); let b := Real.sin (x 0 0 1) * Real.cos (x 0 0 2)
      let h : Fin 2 → ℝ → ℝ := fun l θ ↦ qnnExpectation (H l) (U θ) (u3EtgEncodedState x Etg)
      let h' : Fin 2 → ℝ → ℝ := ![fun _ ↦ -b, fun _ ↦ a]
      have hq (θ : ℝ) := counterexample_qnnExpectation x θ
      have hh (l : Fin 2) : HasDerivAt (h l) (h' l 0) 0 := by
        fin_cases l <;> dsimp [h, h', H, U, Etg]
        · exact (((Real.hasDerivAt_cos 0).const_mul a).sub
            ((Real.hasDerivAt_sin 0).const_mul b)).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun θ ↦ by
              have h0 : qnnExpectation (pauliString fun _ ↦ 1)
                  (pauliGateRotation (pauliString fun _ ↦ 3) θ)
                  (u3EtgEncodedState x Fin.elim0) = _ := (hq θ).1
              rw [h0]; dsimp [a, b]; ring)
            |>.congr_deriv (by simp)
        · exact (((Real.hasDerivAt_sin 0).const_mul a).add
            ((Real.hasDerivAt_cos 0).const_mul b)).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun θ ↦ by
              have h1 : qnnExpectation (pauliString fun _ ↦ 2)
                  (pauliGateRotation (pauliString fun _ ↦ 3) θ)
                  (u3EtgEncodedState x Fin.elim0) = _ := (hq θ).2
              rw [h1]; dsimp [a, b]; ring)
            |>.congr_deriv (by simp)
      refine (hasDerivAt_softmaxCrossEntropySampleLoss (Pi.single k 1) (by simp) hh).congr_deriv ?_
      have h0 : h 0 0 = a := by simpa [h, a, H, U, Etg] using (hq 0).1
      have h1 : h 1 0 = b := by simpa [h, b, H, U, Etg] using (hq 0).2
      have hden : Real.exp a + Real.exp b ≠ 0 := by positivity
      rw [Fin.sum_univ_two]
      fin_cases k <;> dsimp <;>
        simp [Finset.softmax_apply, Fin.sum_univ_two, h0, h1, h', W, cWeight, a, b, x] <;>
        field_simp [hden] <;> ring
    have hsum_k : HasDerivAt (fun θ ↦ ∑ k : Fin 2, ∑ m : Fin M,
        softmaxCrossEntropySampleLoss (Pi.single k (1 : ℝ))
          (fun l ↦ qnnExpectation (H l) (U θ)
            (u3EtgEncodedState (fun j d c ↦ ω (k, m, j, d, c)) Etg)))
        (∑ p : Fin 2 × Fin M, W p ω) 0 := by
      simpa only [Fintype.sum_prod_type] using
        HasDerivAt.fun_sum fun k _ ↦ HasDerivAt.fun_sum fun m _ ↦ hloss_k k m
    exact ((hsum_k.const_mul (((2 * M : ℝ))⁻¹)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun θ ↦ by
        rw [softmaxCrossEntropyLoss_def, Fintype.card_fin, Fintype.card_fin]; push_cast; rfl)).deriv
  let e : Fin (2 * M) ≃ Fin 2 × Fin M := finProdFinEquiv.symm
  let Y : Fin (2 * M) → Ω → ℝ := fun i ω ↦ W (e i) ω
  have hmX : ∀ p, AEMeasurable (fun ω : Ω ↦ ω p) P := fun p ↦ (hX_law _ _ _ _ _).aemeasurable
  have hY_indep : iIndepFun Y P := by
    let X' : Fin (2 * M) × (Fin 1 × Fin 1 × Fin 3) → Ω → ℝ := fun q ω ↦
      ω ((e q.1).1, (e q.1).2, q.2.1, q.2.2.1, q.2.2.2)
    have hX'_indep : iIndepFun X' P := (iIndepFun_pi fun _ ↦ aemeasurable_id).precomp
      fun p₁ p₂ hp ↦ by
        rcases p₁ with ⟨i₁, j₁, d₁, c₁⟩; rcases p₂ with ⟨i₂, j₂, d₂, c₂⟩
        simp only [Prod.mk.injEq] at hp
        simp [e.injective (Prod.ext hp.1 hp.2.1), hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2]
    exact iIndepFun_comp_blocks hX'_indep (fun _ ↦ hmX _) fun i ↦
      (continuous_cWeight (e i).1).measurable.comp
        ((measurable_pi_apply (0, 0, 1)).prodMk (measurable_pi_apply (0, 0, 2)))
  have hY_mean (i : Fin (2 * M)) : P[Y i] < -(0.04 : ℝ) := by
    let ν := gaussianReal (Real.pi / 2) ⟨10 ^ 2, by norm_num⟩
    have hne : ((e i).1, (e i).2, (0 : Fin 1), (0 : Fin 1), (1 : Fin 3)) ≠
        ((e i).1, (e i).2, (0 : Fin 1), (0 : Fin 1), (2 : Fin 3)) := fun h ↦ by
      have h12 : (1 : Fin 3) = 2 := congrArg (fun p ↦ p.2.2.2.2) h
      exact absurd h12 (by decide)
    have hmp : MeasurePreserving (fun ω : Ω ↦ (ω ((e i).1, (e i).2, 0, 0, 1),
        ω ((e i).1, (e i).2, 0, 0, 2))) P (ν.prod ν) := by
      simpa only [νp, μ, ν, Fin.reduceEq, ite_false] using
        TauCeti.measurePreserving_eval_pair νp hne
    rw [show P[Y i] = ∫ q, cWeight (e i).1 q ∂(ν.prod ν) from
      integral_comp_mp hmp (continuous_cWeight _)]
    exact integral_cWeight_lt (e i).1
  have hHoeff := hoeffding_abs_empiricalMean_sub_integral_le (M := 2 * M) (by norm_num [M])
    hY_indep (fun i ↦ (continuous_cWeight (e i).1).measurable.comp_aemeasurable
      ((hmX _).prodMk (hmX _)))
    (fun i ↦ Filter.Eventually.of_forall fun ω ↦ abs_le.mp (abs_cWeight_le_two _ _))
    (δ := 0.01) (by norm_num)
  let S_bad : Set Ω := {ω | |deriv (fun θ ↦ softmaxCrossEntropyLoss (U θ) H
    (fun k m ↦ u3EtgEncodedState (fun j d c ↦ ω (k, m, j, d, c)) Etg)) 0| ≤ (K : ℝ) * ε}
  let S_hoeff : Set Ω :=
    {ω | |((2 * M : ℕ) : ℝ)⁻¹ * ∑ i : Fin (2 * M), (Y i ω - P[Y i])| ≤ 0.01}
  have hdisj : Disjoint S_bad S_hoeff := by
    rw [Set.disjoint_left]; intro ω hω1 hω2
    simp only [S_bad, S_hoeff, Set.mem_ofPred_eq] at hω1 hω2; rw [hderiv ω] at hω1
    have hmean_lt : ((2 * M : ℕ) : ℝ)⁻¹ * ∑ i : Fin (2 * M), P[Y i] < -(0.04 : ℝ) := by
      rw [inv_mul_lt_iff₀ (by norm_num [M] : (0 : ℝ) < (2 * M : ℕ))]
      calc ∑ i : Fin (2 * M), P[Y i]
          < ∑ _i : Fin (2 * M), -(0.04 : ℝ) :=
            Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hY_mean i
        _ = (2 * M : ℕ) * -(0.04 : ℝ) := by simp
    have hdiff_eq : ((2 * M : ℕ) : ℝ)⁻¹ * ∑ i : Fin (2 * M), (Y i ω - P[Y i]) =
        ((2 * M : ℝ)⁻¹ * ∑ p : Fin 2 × Fin M, W p ω) -
          ((2 * M : ℕ) : ℝ)⁻¹ * ∑ i : Fin (2 * M), P[Y i] := by
      rw [Finset.sum_sub_distrib, mul_sub, Equiv.sum_comp e (fun p ↦ W p ω)]; push_cast; rfl
    rw [hdiff_eq] at hω2
    have h1 := (abs_le.mp hω1).1; have h2 := (abs_le.mp hω2).2
    norm_num [K, ε] at h1; linarith
  have hmeas_sum : Measurable (fun ω : Ω ↦
      |((2 * M : ℕ) : ℝ)⁻¹ * ∑ i : Fin (2 * M), (Y i ω - P[Y i])|) :=
    continuous_abs.measurable.comp (measurable_const.mul
      (Finset.measurable_sum Finset.univ fun i _ ↦
        ((continuous_cWeight (e i).1).measurable.comp ((measurable_pi_apply _).prodMk
          (measurable_pi_apply _))).sub measurable_const))
  have hcomp : P.real S_bad ≤ 2 * Real.exp (-25) := by
    have hH' : 1 - 2 * Real.exp (-25) ≤ P.real S_hoeff := by
      simpa only [S_hoeff, show -2 * ((2 * M : ℕ) : ℝ) * (0.01 : ℝ) ^ 2 / (2 - (-2 : ℝ)) ^ 2 =
        -25 by norm_num [M]] using hHoeff
    have hsum_le : P.real S_bad + P.real S_hoeff ≤ 1 := calc
      _ = P.real (S_bad ∪ S_hoeff) :=
          (measureReal_union hdisj (measurableSet_le hmeas_sum measurable_const)).symm
      _ ≤ P.real Set.univ := measureReal_mono (Set.subset_univ _)
      _ = 1 := probReal_univ
    linarith
  have hbound : 2 * Real.exp (-25) < 1 - 2 * Real.exp (-(M : ℝ) * ε ^ 2 / 8) := by
    have h1 : (26 : ℝ) ≤ Real.exp 25 := by linarith [Real.add_one_le_exp (25 : ℝ)]
    have h2 : (13.5 : ℝ) ≤ Real.exp (25 / 2 : ℝ) := by linarith [Real.add_one_le_exp (25 / 2 : ℝ)]
    have he25 : Real.exp (-25 : ℝ) ≤ 1 / 26 := by
      rw [Real.exp_neg, inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) h1
    have he12 : Real.exp (-(M : ℝ) * ε ^ 2 / 8) ≤ 1 / 13.5 := by
      rw [show -(M : ℝ) * ε ^ 2 / 8 = -(25 / 2 : ℝ) by norm_num [M, ε],
        Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) h2
    linarith
  exact hcomp.trans_lt hbound

end Counterexample

/-! ### Repaired Gradient Concentration Bounds (Proposition 4) -/

section RepairedConcentration

private lemma paramShiftObs_simultaneous_concentration {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {n D K M : ℕ} (hM : 0 < M)
    {X : Fin K × Fin M × Fin n × Fin D × Fin 3 → Ω → ℝ}
    {μ σ : Fin K → Fin n → Fin D → Fin 3 → ℝ}
    {Etg : Fin (D - 1) → Matrix (QubitIndex n) (QubitIndex n) ℂ}
    (hX_indep : iIndepFun X P)
    (hX_law : ∀ k m j d c, HasLaw (X (k, m, j, d, c))
      (gaussianReal (μ k j d c) ⟨(σ k j d c) ^ 2, sq_nonneg (σ k j d c)⟩) P)
    (hEtg : ∀ i, (Etg i)ᴴ * Etg i = 1)
    {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (hσ : ∀ k j d c, σ₀ ≤ σ k j d c)
    {H : Fin K → Matrix (QubitIndex n) (QubitIndex n) ℂ}
    (hH : ∀ l, (H l).IsHermitian) (hHeig : ∀ l i, |(hH l).eigenvalues i| ≤ 1)
    {V₁ V₂ G : Matrix (QubitIndex n) (QubitIndex n) ℂ}
    (hG : Gᴴ = G) (hG2 : G * G = 1) (hV₁ : V₁ᴴ * V₁ = 1) (hV₂ : V₂ᴴ * V₂ = 1)
    (θ : ℝ) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hD : (σ₀ ^ 2)⁻¹ * (((n : ℝ) + 4) * Real.log 2 + 2 * Real.log (1 / ε)) ≤ (D : ℝ)) :
    1 - 2 * (K : ℝ) ^ 2 * Real.exp (-(M : ℝ) * ε ^ 2 / 8) ≤
      P.real (⋂ p : Fin K × Fin K,
        {ω | |observableExpectation (paramShiftObs (H p.2) V₁ V₂ G θ)
          (empiricalAverageState fun m : Fin M ↦
            u3EtgEncodedState (fun j d c ↦ X (p.1, m, j, d, c) ω) Etg)| ≤ ε}) := by
  have : IsProbabilityMeasure P := hX_indep.isProbabilityMeasure
  let Htilde (l : Fin K) := paramShiftObs (H l) V₁ V₂ G θ
  let ρbar (k : Fin K) (ω : Ω) := empiricalAverageState fun m : Fin M ↦
    u3EtgEncodedState (fun j d c ↦ X (k, m, j, d, c) ω) Etg
  let f (p : Fin K × Fin K) (ω : Ω) : ℝ := |observableExpectation (Htilde p.2) (ρbar p.1 ω)|
  have hsingle (p : Fin K × Fin K) :
      1 - 2 * Real.exp (-(M : ℝ) * ε ^ 2 / 8) ≤ P.real {ω | f p ω ≤ ε} := by
    have hX_k := hX_indep.precomp
      (g := fun q : Fin M × Fin n × Fin D × Fin 3 ↦ (p.1, q.1, q.2.1, q.2.2.1, q.2.2.2))
      fun q₁ q₂ h ↦ by
        rcases q₁ with ⟨m₁, j₁, d₁, c₁⟩; rcases q₂ with ⟨m₂, j₂, d₂, c₂⟩
        simp only [Prod.mk.injEq] at h ⊢; exact ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
    have hcp := coro_probability hM hX_k (fun m j d c ↦ hX_law p.1 m j d c) hEtg hσ₀ (hσ p.1)
      (isHermitian_paramShiftObs (hH p.2) V₁ V₂ G θ)
      (eigenvalues_paramShiftObs_abs_le_one (hH p.2) (hHeig p.2) hG hG2 hV₁ hV₂ θ) hε hD
    refine hcp.trans_eq (congrArg P.real (Set.ext fun ω ↦ ?_))
    have htr0 : (Htilde p.2 * maxMixedState n).trace = 0 := by
      rw [maxMixedState_def, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul,
        trace_paramShiftObs (H p.2) hG hG2 hV₁ hV₂ θ, smul_zero]
    simp only [Set.mem_ofPred_eq, f, ρbar, Htilde, observableExpectation_def, Matrix.mul_sub,
      Matrix.trace_sub, htr0, sub_zero]
  have hm_f (p : Fin K × Fin K) : AEMeasurable (f p) P := by
    let g : (Fin M × Fin n × Fin D × Fin 3 → ℝ) → ℝ := fun u ↦
      |observableExpectation (Htilde p.2) (empiricalAverageState fun m : Fin M ↦
        u3EtgEncodedState (fun j d c ↦ u (m, j, d, c)) Etg)|
    have hc_u3 : Continuous fun x : Fin n → Fin D → Fin 3 → ℝ ↦ u3EtgEncodedState x Etg :=
      continuous_matrix fun r c ↦ continuous_u3EtgEncodedState_entry Etg r c
    have hc_emp : Continuous fun u : Fin M × Fin n × Fin D × Fin 3 → ℝ ↦
        empiricalAverageState fun m : Fin M ↦
          u3EtgEncodedState (fun j d c ↦ u (m, j, d, c)) Etg := by
      simp_rw [empiricalAverageState_def]
      refine (continuous_const_smul _).comp (continuous_finsetSum Finset.univ fun m _ ↦ ?_)
      exact hc_u3.comp (continuous_pi fun j ↦ continuous_pi fun d ↦ continuous_pi fun c ↦
        continuous_apply (m, j, d, c))
    have hg_cont : Continuous g := by
      simp_rw [g, observableExpectation_def]
      exact continuous_abs.comp (Complex.continuous_re.comp
        ((continuous_const.matrix_mul hc_emp).matrix_trace))
    exact hg_cont.measurable.comp_aemeasurable
      (f := fun ω q ↦ X (p.1, q.1, q.2.1, q.2.2.1, q.2.2.2) ω)
      (aemeasurable_pi_iff.mpr fun q ↦ (hX_law p.1 q.1 q.2.1 q.2.2.1 q.2.2.2).aemeasurable)
  have hnull (p : Fin K × Fin K) : NullMeasurableSet {ω | f p ω ≤ ε} P :=
    (hm_f p).nullMeasurable measurableSet_Iic
  have hbad_le (p : Fin K × Fin K) :
      P.real ({ω | f p ω ≤ ε}ᶜ) ≤ 2 * Real.exp (-(M : ℝ) * ε ^ 2 / 8) := by
    rw [measureReal_compl₀ (hnull p), probReal_univ]; linarith [hsingle p]
  have hcompl := measureReal_compl₀ (NullMeasurableSet.iInter hnull)
  rw [probReal_univ, Set.compl_iInter] at hcompl
  have hunion : P.real (⋃ p : Fin K × Fin K, ({ω | f p ω ≤ ε}ᶜ)) ≤
      2 * (K : ℝ) ^ 2 * Real.exp (-(M : ℝ) * ε ^ 2 / 8) :=
    (measureReal_iUnion_fintype_le _).trans <|
      (Finset.sum_le_sum fun p _ ↦ hbad_le p).trans_eq (by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_mul]; ring)
  linarith

private lemma abs_inv_card_sum_mul_le {K : ℕ} (hK : 0 < K) {ε : ℝ}
    {w a : Fin K → Fin K → ℝ} (hw : ∀ k l, |w k l| ≤ 1) (ha : ∀ k l, |a k l| ≤ ε) :
    |(K : ℝ)⁻¹ * ∑ k : Fin K, ∑ l : Fin K, w k l * a k l| ≤ (K : ℝ) * ε := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  rw [abs_mul, abs_of_pos (inv_pos.mpr hKpos)]
  calc (K : ℝ)⁻¹ * |∑ k : Fin K, ∑ l : Fin K, w k l * a k l|
      ≤ (K : ℝ)⁻¹ * ∑ k : Fin K, ∑ l : Fin K, |w k l * a k l| :=
        mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun k _ ↦ Finset.abs_sum_le_sum_abs _ _)) (by positivity)
    _ ≤ (K : ℝ)⁻¹ * ∑ _k : Fin K, ∑ _l : Fin K, (1 : ℝ) * ε := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦
          Finset.sum_le_sum fun l _ ↦ ?_) (by positivity)
        rw [abs_mul]; exact mul_le_mul (hw k l) (ha k l) (abs_nonneg _) zero_le_one
    _ = (K : ℝ) * ε := by simp [hKpos.ne']

/-- Repaired gradient concentration bound when classification weights `w k l` depend only on
class `k` and observable `l` (and not on individual samples `m`). -/
theorem fixedWeight_gradient_concentration {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {n D K M : ℕ} (hK : 0 < K) (hM : 0 < M)
    {X : Fin K × Fin M × Fin n × Fin D × Fin 3 → Ω → ℝ}
    {μ σ : Fin K → Fin n → Fin D → Fin 3 → ℝ}
    {Etg : Fin (D - 1) → Matrix (QubitIndex n) (QubitIndex n) ℂ}
    (hX_indep : iIndepFun X P)
    (hX_law : ∀ k m j d c, HasLaw (X (k, m, j, d, c))
      (gaussianReal (μ k j d c) ⟨(σ k j d c) ^ 2, sq_nonneg (σ k j d c)⟩) P)
    (hEtg : ∀ i, (Etg i)ᴴ * Etg i = 1)
    {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (hσ : ∀ k j d c, σ₀ ≤ σ k j d c)
    {H : Fin K → Matrix (QubitIndex n) (QubitIndex n) ℂ}
    (hH : ∀ l, (H l).IsHermitian) (hHeig : ∀ l i, |(hH l).eigenvalues i| ≤ 1)
    {V₁ V₂ G : Matrix (QubitIndex n) (QubitIndex n) ℂ}
    (hG : Gᴴ = G) (hG2 : G * G = 1) (hV₁ : V₁ᴴ * V₁ = 1) (hV₂ : V₂ᴴ * V₂ = 1)
    (θ : ℝ) (w : Fin K → Fin K → ℝ) (hw : ∀ k l, |w k l| ≤ 1)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hD : (σ₀ ^ 2)⁻¹ * (((n : ℝ) + 4) * Real.log 2 + 2 * Real.log (1 / ε)) ≤ (D : ℝ)) :
    1 - 2 * (K : ℝ) ^ 2 * Real.exp (-(M : ℝ) * ε ^ 2 / 8) ≤
      P.real {ω | |((K : ℝ) * (M : ℝ))⁻¹ * ∑ k : Fin K, ∑ m : Fin M, ∑ l : Fin K,
        w k l * observableExpectation (paramShiftObs (H l) V₁ V₂ G θ)
          (u3EtgEncodedState (fun j d c ↦ X (k, m, j, d, c) ω) Etg)| ≤ (K : ℝ) * ε} := by
  have : IsProbabilityMeasure P := hX_indep.isProbabilityMeasure
  refine (paramShiftObs_simultaneous_concentration hM hX_indep hX_law hEtg hσ₀ hσ hH hHeig hG hG2
    hV₁ hV₂ θ hε hD).trans (measureReal_mono fun ω hω ↦ ?_)
  simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hω ⊢
  have halg :
      ((K : ℝ) * (M : ℝ))⁻¹ * ∑ k : Fin K, ∑ m : Fin M, ∑ l : Fin K,
        w k l * observableExpectation (paramShiftObs (H l) V₁ V₂ G θ)
          (u3EtgEncodedState (fun j d c ↦ X (k, m, j, d, c) ω) Etg) =
      (K : ℝ)⁻¹ * ∑ k : Fin K, ∑ l : Fin K,
        w k l * observableExpectation (paramShiftObs (H l) V₁ V₂ G θ)
          (empiricalAverageState fun m : Fin M ↦
            u3EtgEncodedState (fun j d c ↦ X (k, m, j, d, c) ω) Etg) := by
    simp only [observableExpectation_empiricalAverageState, Fintype.card_fin]
    have hsum : ∑ k : Fin K, ∑ m : Fin M, ∑ l : Fin K, w k l * observableExpectation
          (paramShiftObs (H l) V₁ V₂ G θ)
          (u3EtgEncodedState (fun j d c ↦ X (k, m, j, d, c) ω) Etg) =
        ∑ k : Fin K, ∑ l : Fin K, w k l * ∑ m : Fin M, observableExpectation
          (paramShiftObs (H l) V₁ V₂ G θ)
          (u3EtgEncodedState (fun j d c ↦ X (k, m, j, d, c) ω) Etg) :=
      Finset.sum_congr rfl fun k _ ↦
        Finset.sum_comm.trans (Finset.sum_congr rfl fun l _ ↦ (Finset.mul_sum _ _ _).symm)
    rw [hsum, mul_inv, mul_assoc]; congr 1
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ mul_left_comm (M : ℝ)⁻¹ (w k l) _
  rw [halg]
  exact abs_inv_card_sum_mul_le hK hw fun k l ↦ hω (k, l)

/-- Repaired gradient concentration bound for `classAveragedSoftmaxCrossEntropyLoss`: evaluating
the softmax cross-entropy loss on class-averaged density states decouples the softmax weights
from individual samples `m`, yielding `1 - 2 * K ^ 2 * exp (-M * ε ^ 2 / 8)`. -/
theorem classAveraged_softmax_gradient_concentration {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {n D K M : ℕ} (hK : 0 < K) (hM : 0 < M)
    {X : Fin K × Fin M × Fin n × Fin D × Fin 3 → Ω → ℝ}
    {μ σ : Fin K → Fin n → Fin D → Fin 3 → ℝ}
    {Etg : Fin (D - 1) → Matrix (QubitIndex n) (QubitIndex n) ℂ}
    (hX_indep : iIndepFun X P)
    (hX_law : ∀ k m j d c, HasLaw (X (k, m, j, d, c))
      (gaussianReal (μ k j d c) ⟨(σ k j d c) ^ 2, sq_nonneg (σ k j d c)⟩) P)
    (hEtg : ∀ i, (Etg i)ᴴ * Etg i = 1)
    {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (hσ : ∀ k j d c, σ₀ ≤ σ k j d c)
    {H : Fin K → Matrix (QubitIndex n) (QubitIndex n) ℂ}
    (hH : ∀ l, (H l).IsHermitian) (hHeig : ∀ l i, |(hH l).eigenvalues i| ≤ 1)
    {V₁ V₂ G : Matrix (QubitIndex n) (QubitIndex n) ℂ}
    (hG : Gᴴ = G) (hG2 : G * G = 1) (hV₁ : V₁ᴴ * V₁ = 1) (hV₂ : V₂ᴴ * V₂ = 1)
    (θ : ℝ) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hD : (σ₀ ^ 2)⁻¹ * (((n : ℝ) + 4) * Real.log 2 + 2 * Real.log (1 / ε)) ≤ (D : ℝ)) :
    1 - 2 * (K : ℝ) ^ 2 * Real.exp (-(M : ℝ) * ε ^ 2 / 8) ≤
      P.real {ω | |deriv (fun t ↦ classAveragedSoftmaxCrossEntropyLoss
        (V₂ * pauliGateRotation G t * V₁) H
        (fun k ↦ empiricalAverageState fun m ↦
          u3EtgEncodedState (fun j d c ↦ X (k, m, j, d, c) ω) Etg)) θ| ≤ (K : ℝ) * ε} := by
  have : IsProbabilityMeasure P := hX_indep.isProbabilityMeasure
  have : Nonempty (Fin K) := Fin.pos_iff_nonempty.mp hK
  refine (paramShiftObs_simultaneous_concentration hM hX_indep hX_law hEtg hσ₀ hσ hH hHeig hG hG2
    hV₁ hV₂ θ hε hD).trans (measureReal_mono fun ω hω ↦ ?_)
  simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hω ⊢
  let ρbar (k : Fin K) := empiricalAverageState fun m : Fin M ↦
    u3EtgEncodedState (fun j d c ↦ X (k, m, j, d, c) ω) Etg
  have hk (k : Fin K) :=
    hasDerivAt_softmaxCrossEntropySampleLoss (Pi.single k (1 : ℝ)) (by simp)
      (h := fun l t ↦ qnnExpectation (H l) (V₂ * pauliGateRotation G t * V₁) (ρbar k))
      (h' := fun l _ ↦ observableExpectation (paramShiftObs (H l) V₁ V₂ G θ) (ρbar k))
      fun l ↦ hasDerivAt_qnnExpectation_pauliGateRotation hG θ
  have hd :=
    ((HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ hk k).const_mul (K : ℝ)⁻¹).deriv
  have heq : (fun t ↦ (K : ℝ)⁻¹ * ∑ k : Fin K, softmaxCrossEntropySampleLoss (Pi.single k (1 : ℝ))
      (fun l ↦ qnnExpectation (H l) (V₂ * pauliGateRotation G t * V₁) (ρbar k))) =
      fun t ↦ classAveragedSoftmaxCrossEntropyLoss (V₂ * pauliGateRotation G t * V₁) H ρbar :=
    funext fun t ↦ by rw [classAveragedSoftmaxCrossEntropyLoss_def, Fintype.card_fin]
  rw [heq] at hd
  rw [hd]
  exact abs_inv_card_sum_mul_le hK
    (fun k l ↦ abs_softmax_sub_pi_single_le_one k l _) fun k l ↦ hω (k, l)

end RepairedConcentration

end Papers.arxiv_2206_08273
