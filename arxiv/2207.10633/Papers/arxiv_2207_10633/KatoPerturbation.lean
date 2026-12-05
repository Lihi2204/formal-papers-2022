module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yusuke Higuchi, Mohamed Sabri, Etsuo
   Segawa, "Toward fixed point and pulsation quantum search on graphs driven by quantum walks
   with in- and out-flows: a trial to the complete graph", arXiv:2207.10633 (v1),
   https://arxiv.org/abs/2207.10633. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2207_10633.Reduction
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Kato Perturbation Matrices, Characteristic Polynomial, and Cayley–Hamilton Identity

Formalizes the algebraic core of Step 2 in Higuchi–Sabri–Segawa (`arXiv:2207.10633v1`,
`main01.tex:263-344`):

- The unperturbed symmetric operator `TZero`, perturbations `TOne` and `TTwo`, and entrywise
  $O(\epsilon^3)$ verification of $T(\epsilon) = T + \epsilon T^{(1)} + \epsilon^2 T^{(2)} +
  O(\epsilon^3)$ for $0 \le \epsilon \le 1$.
- Eigenprojections `PMinusOne`, `POne`, reduced resolvents `SMinusOne`, `SOne`, Kato trace
  formulas $\lambda_{-1}^{(1)} = 0$, $\lambda_{-1}^{(2)} = 1/2$, reduction matrix
  $\tilde{T}^{(1)} = P_1 T^{(1)} P_1$, skew-Hermitian eigenvectors $\bs{v}_{1,\pm i}$,
  eigenprojections $P_{1,\pm}$, and second-order Kato coefficient
  $\lambda_{1,\pm}^{(2)} = \tr(\tilde{T}^{(2)} P_{1,\pm}) = -5/4$ (recording and repairing the
  printed typos at `main01.tex:267,303,326,327,332,339`).
- Exact characteristic polynomial `TCharPoly ε x` and the `3 × 3` Cayley–Hamilton identity for
  `TMat ε` and `TMatC ε` whenever `ε ^ 2 ≤ 1`.
-/

namespace Papers.arxiv_2207_10633

public section

open scoped Matrix

@[elab_as_elim]
private lemma fin3_cases {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (i : Fin 3) :
    P i := by
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-! ### 1. Perturbation Expansion of `TMat ε` -/

/-- Unperturbed symmetric matrix $T = T(0)$ at $\epsilon = 0$. -/
noncomputable def TZero : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, -1, 0; -1, 0, 0; 0, 0, 1]

/-- First-order perturbation matrix $T^{(1)}$. -/
noncomputable def TOne : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, Real.sqrt 2; 0, 0, 0; 0, Real.sqrt 2, 0]

/-- Second-order perturbation matrix $T^{(2)}$. -/
noncomputable def TTwo : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 1, 0; 1, 0, 0; 0, 0, -2]

theorem TZero_def : TZero = !![0, -1, 0; -1, 0, 0; 0, 0, 1] := by rfl

theorem TOne_def : TOne = !![0, 0, Real.sqrt 2; 0, 0, 0; 0, Real.sqrt 2, 0] := by rfl

theorem TTwo_def : TTwo = !![0, 1, 0; 1, 0, 0; 0, 0, -2] := by rfl

private lemma sqrt_one_sub_sq_bound {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    0 ≤ 1 - Real.sqrt (1 - ε ^ 2) ∧ 1 - Real.sqrt (1 - ε ^ 2) ≤ ε ^ 2 := by
  have h1m : 0 ≤ 1 - ε ^ 2 := by nlinarith
  have hs0 : 0 ≤ Real.sqrt (1 - ε ^ 2) := Real.sqrt_nonneg _
  have hs1 : Real.sqrt (1 - ε ^ 2) ≤ 1 := by
    rw [Real.sqrt_le_one]; nlinarith
  have hsq : Real.sqrt (1 - ε ^ 2) ^ 2 = 1 - ε ^ 2 := Real.sq_sqrt h1m
  refine ⟨by linarith, ?_⟩
  have hfac : (1 - Real.sqrt (1 - ε ^ 2)) * (1 + Real.sqrt (1 - ε ^ 2)) = ε ^ 2 := by
    nlinarith [hsq]
  nlinarith

/-- Entrywise $O(\epsilon^3)$ verification of the Taylor expansion
$T(\epsilon) = T + \epsilon T^{(1)} + \epsilon^2 T^{(2)} + O(\epsilon^3)$ for
$0 \le \epsilon \le 1$. -/
theorem TMat_taylor_bound {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (i j : Fin 3) :
    |(TMat ε - (TZero + ε • TOne + ε ^ 2 • TTwo)) i j| ≤ 2 * ε ^ 3 := by
  have hsqrt : Real.sqrt (2 * ε ^ 2 * (1 - ε ^ 2)) =
      ε * Real.sqrt 2 * Real.sqrt (1 - ε ^ 2) := by
    have hmul : 2 * ε ^ 2 * (1 - ε ^ 2) = ε ^ 2 * (2 * (1 - ε ^ 2)) := by ring
    rw [hmul, Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε0,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have hb := sqrt_one_sub_sq_bound hε0 hε1
  have h2 : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_iff]; norm_num
  have hw_bound : |ε * Real.sqrt 2 * Real.sqrt (1 - ε ^ 2) - ε * Real.sqrt 2| ≤ 2 * ε ^ 3 := by
    have heq : ε * Real.sqrt 2 * Real.sqrt (1 - ε ^ 2) - ε * Real.sqrt 2 =
        -(ε * Real.sqrt 2 * (1 - Real.sqrt (1 - ε ^ 2))) := by ring
    rw [heq, abs_neg, abs_of_nonneg (mul_nonneg (mul_nonneg hε0 (Real.sqrt_nonneg _)) hb.1)]
    have h1 : ε * Real.sqrt 2 * (1 - Real.sqrt (1 - ε ^ 2)) ≤ ε * 2 * (1 - Real.sqrt (1 - ε ^ 2)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hε0) hb.1
    have h3 : ε * 2 * (1 - Real.sqrt (1 - ε ^ 2)) ≤ ε * 2 * ε ^ 2 :=
      mul_le_mul_of_nonneg_left hb.2 (by positivity)
    linarith
  have h02 : (TZero + ε • TOne + ε ^ 2 • TTwo) 0 2 = ε * Real.sqrt 2 := by
    simp [TZero_def, TOne_def, TTwo_def]
  have h21 : (TZero + ε • TOne + ε ^ 2 • TTwo) 2 1 = ε * Real.sqrt 2 := by
    simp [TZero_def, TOne_def, TTwo_def]
  rw [Matrix.sub_apply]
  have hnonneg : 0 ≤ 2 * ε ^ 3 := by positivity
  induction i using fin3_cases <;> induction j using fin3_cases
  · have h : TMat ε 0 0 - (TZero + ε • TOne + ε ^ 2 • TTwo) 0 0 = 0 := by
      simp [TMat_00, TZero_def, TOne_def, TTwo_def]
    rw [h, abs_zero]; exact hnonneg
  · have h : TMat ε 0 1 - (TZero + ε • TOne + ε ^ 2 • TTwo) 0 1 = 0 := by
      simp [TMat_01, TZero_def, TOne_def, TTwo_def]
    rw [h, abs_zero]; exact hnonneg
  · rw [TMat_02, h02, hsqrt]; exact hw_bound
  · have h : TMat ε 1 0 - (TZero + ε • TOne + ε ^ 2 • TTwo) 1 0 = 0 := by
      simp [TMat_10, TZero_def, TOne_def, TTwo_def]
    rw [h, abs_zero]; exact hnonneg
  · have h : TMat ε 1 1 - (TZero + ε • TOne + ε ^ 2 • TTwo) 1 1 = 0 := by
      simp [TMat_11, TZero_def, TOne_def, TTwo_def]
    rw [h, abs_zero]; exact hnonneg
  · have h : TMat ε 1 2 - (TZero + ε • TOne + ε ^ 2 • TTwo) 1 2 = 0 := by
      simp [TMat_12, TZero_def, TOne_def, TTwo_def]
    rw [h, abs_zero]; exact hnonneg
  · have h : TMat ε 2 0 - (TZero + ε • TOne + ε ^ 2 • TTwo) 2 0 = 0 := by
      simp [TMat_20, TZero_def, TOne_def, TTwo_def]
    rw [h, abs_zero]; exact hnonneg
  · rw [TMat_21, h21, hsqrt]; exact hw_bound
  · have h : TMat ε 2 2 - (TZero + ε • TOne + ε ^ 2 • TTwo) 2 2 = 0 := by
      simp [TMat_22, TZero_def, TOne_def, TTwo_def]; ring
    rw [h, abs_zero]; exact hnonneg

/-! ### 2. Kato Eigenprojections, Reduced Resolvents, and Reduction Process -/

/-- Eigenprojection $P_{-1}$ of $T$ onto the simple eigenspace at $-1$. -/
noncomputable def PMinusOne : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 / 2, 1 / 2, 0; 1 / 2, 1 / 2, 0; 0, 0, 0]

/-- Eigenprojection $P_1 = I - P_{-1}$ of $T$ at the semi-simple eigenvalue $+1$. -/
noncomputable def POne : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 / 2, -1 / 2, 0; -1 / 2, 1 / 2, 0; 0, 0, 1]

/-- Reduced resolvent $S_{-1} = \frac{1}{2}(I - P_{-1})$ of $T$ at $-1$. -/
noncomputable def SMinusOne : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 2 : ℝ) • POne

/-- Reduced resolvent $S_1 = -\frac{1}{2} P_{-1}$ at $+1$. -/
noncomputable def SOne : Matrix (Fin 3) (Fin 3) ℝ :=
  -(1 / 2 : ℝ) • PMinusOne

theorem PMinusOne_def : PMinusOne = !![1 / 2, 1 / 2, 0; 1 / 2, 1 / 2, 0; 0, 0, 0] := by rfl

theorem POne_def : POne = !![1 / 2, -1 / 2, 0; -1 / 2, 1 / 2, 0; 0, 0, 1] := by rfl

theorem PMinusOne_add_POne : PMinusOne + POne = 1 := by
  ext i j
  induction i using fin3_cases <;> induction j using fin3_cases <;>
    simp [PMinusOne_def, POne_def] <;> norm_num

theorem PMinusOne_mul_PMinusOne : PMinusOne * PMinusOne = PMinusOne := by
  ext i j
  induction i using fin3_cases <;> induction j using fin3_cases <;>
    simp [PMinusOne_def, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

theorem POne_mul_POne : POne * POne = POne := by
  ext i j
  induction i using fin3_cases <;> induction j using fin3_cases <;>
    simp [POne_def, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

theorem PMinusOne_mul_POne : PMinusOne * POne = 0 := by
  ext i j
  induction i using fin3_cases <;> induction j using fin3_cases <;>
    simp [PMinusOne_def, POne_def, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

theorem TZero_mul_PMinusOne : TZero * PMinusOne = -PMinusOne := by
  ext i j
  induction i using fin3_cases <;> induction j using fin3_cases <;>
    simp [TZero_def, PMinusOne_def, Matrix.mul_apply, Fin.sum_univ_three]

theorem TZero_mul_POne : TZero * POne = POne := by
  ext i j
  induction i using fin3_cases <;> induction j using fin3_cases <;>
    simp [TZero_def, POne_def, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

theorem TZero_add_one_mul_SMinusOne : (TZero + 1) * SMinusOne = 1 - PMinusOne := by
  ext i j
  induction i using fin3_cases <;> induction j using fin3_cases <;>
    simp [TZero_def, SMinusOne, POne_def, PMinusOne_def, Matrix.mul_apply, Fin.sum_univ_three] <;>
    norm_num

theorem TZero_sub_one_mul_SOne : (TZero - 1) * SOne = 1 - POne := by
  ext i j
  induction i using fin3_cases <;> induction j using fin3_cases <;>
    simp [TZero_def, SOne, POne_def, PMinusOne_def, Matrix.mul_apply, Fin.sum_univ_three] <;>
    norm_num

/-- Kato first- and second-order coefficients for $\lambda_{-1}(\epsilon)$:
$\lambda_{-1}^{(1)} = \mathrm{tr}(T^{(1)} P_{-1}) = 0$ and
$\lambda_{-1}^{(2)} = \mathrm{tr}(T^{(2)} P_{-1} - T^{(1)} S_{-1} T^{(1)} P_{-1}) = 1/2$. -/
theorem kato_eigZero_coeffs :
    Matrix.trace (TOne * PMinusOne) = 0 ∧
      Matrix.trace (TTwo * PMinusOne - TOne * SMinusOne * TOne * PMinusOne) = 1 / 2 := by
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  constructor
  · simp [Matrix.trace, Fin.sum_univ_three, TOne_def, PMinusOne_def]
  · simp [Matrix.trace, Fin.sum_univ_three, TTwo_def, TOne_def, SMinusOne, POne_def,
      PMinusOne_def]
    nlinarith [hsq]

/-- Real reduction matrix $P_1 T^{(1)} P_1 = \frac{1}{\sqrt{2}} \begin{bmatrix}
0 & 0 & 1 \\ 0 & 0 & -1 \\ -1 & 1 & 0 \end{bmatrix}$. -/
theorem POne_mul_TOne_mul_POne :
    POne * TOne * POne = (1 / Real.sqrt 2 : ℝ) • !![0, 0, 1; 0, 0, -1; -1, 1, 0] := by
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hpos : (1 / 2 : ℝ) * Real.sqrt 2 = 1 / Real.sqrt 2 := by field_simp; linarith [hsq]
  have hneg : (-1 / 2 : ℝ) * Real.sqrt 2 = -(1 / Real.sqrt 2) := by field_simp; linarith [hsq]
  ext i j
  induction i using fin3_cases <;> induction j using fin3_cases <;>
    simp [POne_def, TOne_def, Matrix.mul_apply, Fin.sum_univ_three,
      show (2⁻¹ : ℝ) * Real.sqrt 2 = (Real.sqrt 2)⁻¹ by simpa [one_div] using hpos,
      show (-1 / 2 : ℝ) * Real.sqrt 2 = -(Real.sqrt 2)⁻¹ by simpa [one_div] using hneg,
      show Real.sqrt 2 * (2⁻¹ : ℝ) = (Real.sqrt 2)⁻¹ by
        simpa [one_div, mul_comm] using hpos,
      show Real.sqrt 2 * (-1 / 2 : ℝ) = -(Real.sqrt 2)⁻¹ by
        simpa [one_div, mul_comm] using hneg]

/-- First-order Kato reduction matrix $\tilde{T}^{(1)} = P_1 T^{(1)} P_1$ on $\mathbb{C}^3$. -/
noncomputable def TTildeOneC : Matrix (Fin 3) (Fin 3) ℂ :=
  (POne * TOne * POne).map Complex.ofReal

/-- Second-order Kato reduction matrix $\tilde{T}^{(2)}$ on $\mathbb{C}^3$. -/
noncomputable def TTildeTwoC : Matrix (Fin 3) (Fin 3) ℂ :=
  (POne * TTwo * POne - POne * TOne * POne * TOne * SOne -
    POne * TOne * SOne * TOne * POne - SOne * TOne * POne * TOne * POne).map Complex.ofReal

/-- Normalized $+i$-eigenvector $\bs{v}_{1,+i} = \frac{1}{2}[-i, i, \sqrt{2}]^\top$ of
$\tilde{T}^{(1)}$. -/
noncomputable def vOnePlus : Fin 3 → ℂ :=
  ![-(Complex.I / 2), Complex.I / 2, ((Real.sqrt 2 : ℝ) : ℂ) / 2]

/-- Normalized $-i$-eigenvector $\bs{v}_{1,-i} = \frac{1}{2}[i, -i, \sqrt{2}]^\top$ of
$\tilde{T}^{(1)}$. -/
noncomputable def vOneMinus : Fin 3 → ℂ :=
  ![Complex.I / 2, -(Complex.I / 2), ((Real.sqrt 2 : ℝ) : ℂ) / 2]

/-- Splitting eigenprojection $P_{1,+} = \bs{v}_{1,+i} \bs{v}_{1,+i}^*$. -/
noncomputable def POnePlus : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of (fun i j ↦ vOnePlus i * star (vOnePlus j))

/-- Splitting eigenprojection $P_{1,-} = \bs{v}_{1,-i} \bs{v}_{1,-i}^*$. -/
noncomputable def POneMinus : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of (fun i j ↦ vOneMinus i * star (vOneMinus j))

theorem TTildeOneC_def : TTildeOneC = (POne * TOne * POne).map Complex.ofReal := by
  rfl

theorem TTildeTwoC_def :
    TTildeTwoC =
      (POne * TTwo * POne - POne * TOne * POne * TOne * SOne -
        POne * TOne * SOne * TOne * POne - SOne * TOne * POne * TOne * POne).map
          Complex.ofReal := by
  rfl

theorem vOnePlus_def :
    vOnePlus = ![-(Complex.I / 2), Complex.I / 2, ((Real.sqrt 2 : ℝ) : ℂ) / 2] := by
  rfl

theorem TTildeOneC_eq :
    TTildeOneC = ((1 / Real.sqrt 2 : ℝ) : ℂ) • !![0, 0, 1; 0, 0, -1; -1, 1, 0] := by
  rw [TTildeOneC, POne_mul_TOne_mul_POne]
  ext i j
  induction i using fin3_cases <;> induction j using fin3_cases <;> simp

theorem TTildeOneC_mulVec_vOnePlus :
    TTildeOneC *ᵥ vOnePlus = Complex.I • vOnePlus := by
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h1 : Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) = 2⁻¹ := by nlinarith [hsq]
  have h2 : Real.sqrt 2 / 2 * 2⁻¹ + Real.sqrt 2 / 2 * 2⁻¹ = Real.sqrt 2 / 2 := by ring
  rw [TTildeOneC_eq]
  ext i
  induction i using fin3_cases
  · exact Complex.ext
      (by simp [vOnePlus, Matrix.mulVec, dotProduct, Fin.sum_univ_three, h1])
      (by simp [vOnePlus, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
  · exact Complex.ext
      (by simp [vOnePlus, Matrix.mulVec, dotProduct, Fin.sum_univ_three, h1])
      (by simp [vOnePlus, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
  · exact Complex.ext
      (by simp [vOnePlus, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
      (by simp [vOnePlus, Matrix.mulVec, dotProduct, Fin.sum_univ_three, h2])

theorem TTildeOneC_mulVec_vOneMinus :
    TTildeOneC *ᵥ vOneMinus = (-Complex.I) • vOneMinus := by
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h1 : Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) = 2⁻¹ := by nlinarith [hsq]
  have h2 : -(Real.sqrt 2 / 2 * 2⁻¹) + -(Real.sqrt 2 / 2 * 2⁻¹) = -(Real.sqrt 2 / 2) := by ring
  rw [TTildeOneC_eq]
  ext i
  induction i using fin3_cases
  · exact Complex.ext
      (by simp [vOneMinus, Matrix.mulVec, dotProduct, Fin.sum_univ_three, h1])
      (by simp [vOneMinus, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
  · exact Complex.ext
      (by simp [vOneMinus, Matrix.mulVec, dotProduct, Fin.sum_univ_three, h1])
      (by simp [vOneMinus, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
  · exact Complex.ext
      (by simp [vOneMinus, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
      (by simp [vOneMinus, Matrix.mulVec, dotProduct, Fin.sum_univ_three, h2])

/-- Explicit $3 \times 3$ matrix entries of the splitting eigenprojection `POnePlus`. -/
theorem POnePlus_eq :
    POnePlus = !![(1 / 4 : ℂ), -(1 / 4 : ℂ), -((Complex.I * Real.sqrt 2) / 4);
      -(1 / 4 : ℂ), (1 / 4 : ℂ), (Complex.I * Real.sqrt 2) / 4;
      (Complex.I * Real.sqrt 2) / 4, -((Complex.I * Real.sqrt 2) / 4), (1 / 2 : ℂ)] := by
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hc0 : star (-(Complex.I / 2)) = Complex.I / 2 :=
    Complex.ext (by simp) (by simp; norm_num)
  have hc1 : star (Complex.I / 2) = -(Complex.I / 2) :=
    Complex.ext (by simp) (by simp; norm_num)
  have hc2 : star (((Real.sqrt 2 : ℝ) : ℂ) / 2) = ((Real.sqrt 2 : ℝ) : ℂ) / 2 :=
    Complex.ext (by simp) (by simp)
  have hsqC : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    exact_mod_cast hsq
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  ext i j
  induction i using fin3_cases <;> induction j using fin3_cases
  · change (-(Complex.I / 2)) * star (-(Complex.I / 2)) = 1 / 4
    rw [hc0]; linear_combination -(1 / 4 : ℂ) * hI2
  · change (-(Complex.I / 2)) * star (Complex.I / 2) = -(1 / 4)
    rw [hc1]; linear_combination (1 / 4 : ℂ) * hI2
  · change (-(Complex.I / 2)) * star (((Real.sqrt 2 : ℝ) : ℂ) / 2) =
        -((Complex.I * Real.sqrt 2) / 4)
    rw [hc2]; ring
  · change (Complex.I / 2) * star (-(Complex.I / 2)) = -(1 / 4)
    rw [hc0]; linear_combination (1 / 4 : ℂ) * hI2
  · change (Complex.I / 2) * star (Complex.I / 2) = 1 / 4
    rw [hc1]; linear_combination -(1 / 4 : ℂ) * hI2
  · change (Complex.I / 2) * star (((Real.sqrt 2 : ℝ) : ℂ) / 2) =
        (Complex.I * Real.sqrt 2) / 4
    rw [hc2]; ring
  · change (((Real.sqrt 2 : ℝ) : ℂ) / 2) * star (-(Complex.I / 2)) =
        (Complex.I * Real.sqrt 2) / 4
    rw [hc0]; ring
  · change (((Real.sqrt 2 : ℝ) : ℂ) / 2) * star (Complex.I / 2) =
        -((Complex.I * Real.sqrt 2) / 4)
    rw [hc1]; ring
  · change (((Real.sqrt 2 : ℝ) : ℂ) / 2) * star (((Real.sqrt 2 : ℝ) : ℂ) / 2) = 1 / 2
    rw [hc2]; linear_combination (1 / 4 : ℂ) * hsqC

private lemma POneMinus_eq :
    POneMinus = !![(1 / 4 : ℂ), -(1 / 4 : ℂ), (Complex.I * Real.sqrt 2) / 4;
      -(1 / 4 : ℂ), (1 / 4 : ℂ), -((Complex.I * Real.sqrt 2) / 4);
      -((Complex.I * Real.sqrt 2) / 4), (Complex.I * Real.sqrt 2) / 4, (1 / 2 : ℂ)] := by
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hc0 : star (-(Complex.I / 2)) = Complex.I / 2 :=
    Complex.ext (by simp) (by simp; norm_num)
  have hc1 : star (Complex.I / 2) = -(Complex.I / 2) :=
    Complex.ext (by simp) (by simp; norm_num)
  have hc2 : star (((Real.sqrt 2 : ℝ) : ℂ) / 2) = ((Real.sqrt 2 : ℝ) : ℂ) / 2 :=
    Complex.ext (by simp) (by simp)
  have hsqC : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    exact_mod_cast hsq
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  ext i j
  induction i using fin3_cases <;> induction j using fin3_cases
  · change (Complex.I / 2) * star (Complex.I / 2) = 1 / 4
    rw [hc1]; linear_combination -(1 / 4 : ℂ) * hI2
  · change (Complex.I / 2) * star (-(Complex.I / 2)) = -(1 / 4)
    rw [hc0]; linear_combination (1 / 4 : ℂ) * hI2
  · change (Complex.I / 2) * star (((Real.sqrt 2 : ℝ) : ℂ) / 2) =
        (Complex.I * Real.sqrt 2) / 4
    rw [hc2]; ring
  · change (-(Complex.I / 2)) * star (Complex.I / 2) = -(1 / 4)
    rw [hc1]; linear_combination (1 / 4 : ℂ) * hI2
  · change (-(Complex.I / 2)) * star (-(Complex.I / 2)) = 1 / 4
    rw [hc0]; linear_combination -(1 / 4 : ℂ) * hI2
  · change (-(Complex.I / 2)) * star (((Real.sqrt 2 : ℝ) : ℂ) / 2) =
        -((Complex.I * Real.sqrt 2) / 4)
    rw [hc2]; ring
  · change (((Real.sqrt 2 : ℝ) : ℂ) / 2) * star (Complex.I / 2) =
        -((Complex.I * Real.sqrt 2) / 4)
    rw [hc1]; ring
  · change (((Real.sqrt 2 : ℝ) : ℂ) / 2) * star (-(Complex.I / 2)) =
        (Complex.I * Real.sqrt 2) / 4
    rw [hc0]; ring
  · change (((Real.sqrt 2 : ℝ) : ℂ) / 2) * star (((Real.sqrt 2 : ℝ) : ℂ) / 2) = 1 / 2
    rw [hc2]; linear_combination (1 / 4 : ℂ) * hsqC

theorem POnePlus_add_POneMinus :
    POnePlus + POneMinus = POne.map Complex.ofReal := by
  have h14 : (4⁻¹ : ℝ) + 4⁻¹ = 2⁻¹ := by norm_num
  have h14n : -(4⁻¹ : ℝ) + -4⁻¹ = -1 / 2 := by norm_num
  have h12 : (2⁻¹ : ℝ) + 2⁻¹ = 1 := by norm_num
  rw [POnePlus_eq, POneMinus_eq, POne_def]
  ext i j
  induction i using fin3_cases <;> induction j using fin3_cases <;>
    exact Complex.ext (by simp [h14, h14n, h12]) (by simp)

private lemma TTildeTwo_real_eq :
    POne * TTwo * POne - POne * TOne * POne * TOne * SOne -
      POne * TOne * SOne * TOne * POne - SOne * TOne * POne * TOne * POne =
      !![-(1 / 2), 1, 0; 0, -(1 / 2), 0; 0, 0, -(3 / 2)] := by
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  ext i j
  induction i using fin3_cases <;> induction j using fin3_cases
  · simp [POne_def, PMinusOne_def, TOne_def, TTwo_def, SOne]; nlinarith [hsq]
  · simp [POne_def, PMinusOne_def, TOne_def, TTwo_def, SOne]; nlinarith [hsq]
  · simp [POne_def, PMinusOne_def, TOne_def, TTwo_def, SOne]
  · simp [POne_def, PMinusOne_def, TOne_def, TTwo_def, SOne]; nlinarith [hsq]
  · simp [POne_def, PMinusOne_def, TOne_def, TTwo_def, SOne]; nlinarith [hsq]
  · simp [POne_def, PMinusOne_def, TOne_def, TTwo_def, SOne]
  · simp [POne_def, PMinusOne_def, TOne_def, TTwo_def, SOne]
  · simp [POne_def, PMinusOne_def, TOne_def, TTwo_def, SOne]
  · simp [POne_def, PMinusOne_def, TOne_def, TTwo_def, SOne]; nlinarith [hsq]

private lemma TTildeTwoC_eq :
    TTildeTwoC =
      (!![-(1 / 2), 1, 0; 0, -(1 / 2), 0; 0, 0, -(3 / 2)] :
        Matrix (Fin 3) (Fin 3) ℝ).map Complex.ofReal := by
  rw [TTildeTwoC, TTildeTwo_real_eq]

/-- Exact second-order Kato eigenvalues
$\lambda_{1,\pm}^{(2)} = \mathrm{tr}(\tilde{T}^{(2)} P_{1,\pm}) = -5/4$. -/
theorem kato_eigOne_second_order :
    Matrix.trace (TTildeTwoC * POnePlus) = (-5 / 4 : ℂ) ∧
      Matrix.trace (TTildeTwoC * POneMinus) = (-5 / 4 : ℂ) := by
  rw [TTildeTwoC_eq, POnePlus_eq, POneMinus_eq]
  constructor
  · exact Complex.ext
      (by simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three]; norm_num)
      (by simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three])
  · exact Complex.ext
      (by simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three]; norm_num)
      (by simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three])

/-! ### 3. Exact Characteristic Polynomial and Cayley–Hamilton Identity -/

/-- Characteristic polynomial $\det(x I - T(\epsilon))$ for $\epsilon^2 \le 1$. -/
def TCharPoly (ε x : ℝ) : ℝ :=
  x ^ 3 - (1 - 2 * ε ^ 2) * x ^ 2 - (1 - ε ^ 2) ^ 2 * x + (1 - ε ^ 2) ^ 2

theorem TCharPoly_def (ε x : ℝ) :
    TCharPoly ε x =
      x ^ 3 - (1 - 2 * ε ^ 2) * x ^ 2 - (1 - ε ^ 2) ^ 2 * x + (1 - ε ^ 2) ^ 2 := by
  rfl

/-- Complexified evolution matrix $T(\epsilon)$ over $\mathbb{C}$. -/
noncomputable def TMatC (ε : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (TMat ε).map Complex.ofReal

theorem TMatC_apply (ε : ℝ) (i j : Fin 3) :
    TMatC ε i j = (TMat ε i j : ℂ) := by
  rfl

/-- Exact `3 × 3` Cayley–Hamilton identity for `TMat ε` whenever `ε ^ 2 ≤ 1`. -/
theorem TMat_cayley_hamilton {ε : ℝ} (hε1 : ε ^ 2 ≤ 1) :
    TMat ε ^ 3 - (1 - 2 * ε ^ 2) • TMat ε ^ 2 -
      (1 - ε ^ 2) ^ 2 • TMat ε + (1 - ε ^ 2) ^ 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ) = 0 := by
  have hw2 : Real.sqrt (2 * ε ^ 2 * (1 - ε ^ 2)) ^ 2 = 2 * ε ^ 2 * (1 - ε ^ 2) :=
    Real.sq_sqrt (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg ε)) (by linarith))
  set w : ℝ := Real.sqrt (2 * ε ^ 2 * (1 - ε ^ 2))
  have hm : TMat ε = !![0, -1 + ε ^ 2, w; -1 + ε ^ 2, 0, 0; 0, w, 1 - 2 * ε ^ 2] := by
    ext i j
    induction i using fin3_cases <;> induction j using fin3_cases <;>
      simp [TMat_00, TMat_01, TMat_02, TMat_10, TMat_11, TMat_12, TMat_20, TMat_21, TMat_22, w]
  ext i j
  rw [hm]
  simp only [pow_succ, pow_zero, one_mul, Matrix.sub_apply, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
  induction i using fin3_cases <;> induction j using fin3_cases <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three] <;>
    ring_nf <;>
    simp [hw2] <;>
    ring

/-- Complexified Cayley–Hamilton identity for `TMatC ε` whenever `ε ^ 2 ≤ 1`. -/
theorem TMatC_cayley_hamilton {ε : ℝ} (hε1 : ε ^ 2 ≤ 1) :
    TMatC ε ^ 3 - ((1 - 2 * ε ^ 2 : ℝ) : ℂ) • TMatC ε ^ 2 -
      (((1 - ε ^ 2) ^ 2 : ℝ) : ℂ) • TMatC ε +
      (((1 - ε ^ 2) ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) = 0 := by
  have hreal := TMat_cayley_hamilton hε1
  have hmap : ∀ M : Matrix (Fin 3) (Fin 3) ℝ, ∀ k : ℕ,
      (M ^ k).map Complex.ofReal = (M.map Complex.ofReal) ^ k := by
    intro M k
    induction k with
    | zero =>
      ext i j; by_cases h : i = j <;> simp [h]
    | succ k ih =>
      rw [pow_succ, pow_succ, ← ih]
      ext i j; simp [Matrix.mul_apply, Fin.sum_univ_three]
  have hzero : ((TMat ε ^ 3 - (1 - 2 * ε ^ 2) • TMat ε ^ 2 -
      (1 - ε ^ 2) ^ 2 • TMat ε +
      (1 - ε ^ 2) ^ 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ)).map Complex.ofReal) = 0 := by
    rw [hreal]; ext i j; simp
  ext i j
  have hij := congrFun (congrFun hzero i) j
  have hp2 := congrFun (congrFun (hmap (TMat ε) 2) i) j
  have hp3 := congrFun (congrFun (hmap (TMat ε) 3) i) j
  simp only [Matrix.map_apply] at hp2 hp3
  simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.zero_apply, Matrix.one_apply, Complex.ofReal_sub, Complex.ofReal_add,
    Complex.ofReal_mul] at hij
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.zero_apply, Matrix.one_apply, TMatC]
  rw [← hp2, ← hp3]
  simpa [apply_ite Complex.ofReal] using hij

end

end Papers.arxiv_2207_10633
