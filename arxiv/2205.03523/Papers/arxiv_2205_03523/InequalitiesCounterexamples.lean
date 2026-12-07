module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shih Yu Chang, "Random Parametrization Double Tensors Integrals and Their Applications",
arXiv:2205.03523 (v1), https://arxiv.org/abs/2205.03523. Original paper copyright (c) 2022 Shih Yu
Chang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2205_03523.Inequalities

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Section 6 Errata Counterexamples and Joint Non-Vacuity Witness

Formalizes concrete finite-dimensional counterexamples refuting the mathematical and typographical
errata in Section 6 of `arXiv:2205.03523v1` (Hermitian vs. positive-definite hypotheses in
Theorems 3 & 6 and Corollaries 4 & 5, left-hand exponent and $\theta/\omega$ typos in Theorem 3 and
Corollary 4, and the sign-reduction claim in Theorem 5; see `InequalitiesBoundary.lean` for the
boundary parameter-regime $L^2(\mathbb{R})$ characterizations and divergences), together with a
joint non-degenerate random positive-definite witness satisfying all repaired Section 6
deterministic and tail inequalities with strictly positive tail probability and strictly positive
right-hand upper bound.

## Main declarations

* `erratum_thm3_heinz_lhs_exponent_counterexample`: refutes the literal $(m, \omega)$ and
  $(\omega, m)$ left-hand side exponents printed in Eq. (64) and
  Eq. (72), taking $m = 2$, $\omega = 1$, $\mathcal{A} = 2 I$,
  $\mathcal{B} = \mathcal{X} = I$.
* `erratum_cor4_theta_exponent_counterexample`: refutes Eq. (73) with
  literal $\theta$ in place of $\omega$, showing that for $m = 2, \omega = 1, \theta = 4$ the
  literal function fails to lie in $L^2(\mathbb{R})$ and disagrees with the divided-sum symbol.
* `erratum_thm5_diff_not_posDef_counterexample`: refutes the reduction on line 1233 of
  `\label{thm:16thm}` claiming $\mathcal{A}^n - \mathcal{B}^m$ may be assumed positive definite up
  to a sign, via $2 \times 2$ diagonal positive-definite tensors $\mathrm{diag}(2, 1)$ and
  $\mathrm{diag}(1, 2)$.
* `erratum_thm3_hermitian_counterexample`, `erratum_cor4_hermitian_counterexample`,
  `erratum_thm6_hermitian_counterexample`, `erratum_cor5_hermitian_counterexample`: premise-faithful
  Hermitian counterexamples refuting Theorems 3 & 6 and Corollaries 4 & 5 when $\mathcal{A},
  \mathcal{B}$ are merely Hermitian rather than positive definite.
* `joint_nonvacuity_nondiagonal_random_posDef`: non-degenerate intended-domain witness with
  $N = 1$, $I = \mathrm{const}\ 2$, non-diagonal $2 \times 2$ Hermitian positive-definite tensors
  with off-diagonal entry $1/2$, $\mathcal{X} \neq 0$, and uniform probability measure on `Bool`
  jointly satisfying Theorems 3, 4, 5, 6 and Corollaries 4, 5 with strictly positive tail
  probability and strictly positive upper bound.

## Source correspondence

* Section 6 (`\label{thm:11lma}`, lines 1061–1115):
  `erratum_thm3_heinz_lhs_exponent_counterexample`, `erratum_thm3_hermitian_counterexample`.
* Section 6 (`\label{cor:11lma}`, lines 1122–1138):
  `erratum_thm3_heinz_lhs_exponent_counterexample`, `erratum_cor4_theta_exponent_counterexample`,
  `erratum_cor4_hermitian_counterexample`.
* Section 6 (`\label{thm:16thm}`, lines 1213–1304): `erratum_thm5_diff_not_posDef_counterexample`.
* Section 6 (`\label{thm:17lma}`, lines 1307–1359): `erratum_thm6_hermitian_counterexample`.
* Section 6 (`\label{cor:17lma}`, lines 1365–1380): `erratum_cor5_hermitian_counterexample`.
* Section 6 (`\label{thm:11lma}`, lines 1061–1380):
  `joint_nonvacuity_nondiagonal_random_posDef`.
-/

public section

open Matrix MeasureTheory Set Filter
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder BigOperators NNReal ENNReal

namespace Papers.arxiv_2205_03523

section ErrataCounterexamples

private lemma rpow_one_of_posDef {N : ℕ} {I : Fin N → ℕ} {A : SquareTensor N I}
    (hA : A.PosDef) : A ^ (1 : ℝ) = A := by
  rw [← spectralFunSum_rpow_eq hA 1]
  conv_rhs => rw [← spectralFunSum_id hA.isHermitian]
  refine spectralFunSum_congr hA.isHermitian fun x hx ↦ ?_
  have hpos : 0 < x := by
    rw [spectrum_eq_range_eigenVal hA.isHermitian] at hx
    rcases hx with ⟨i, rfl⟩
    exact eigenVal_pos_of_posDef hA i
  rw [Real.rpow_one]

private lemma rpow_half_sq_of_posDef {N : ℕ} {I : Fin N → ℕ} {A : SquareTensor N I}
    (hA : A.PosDef) :
    einsteinProd (A ^ (1 / 2 : ℝ)) (A ^ (1 / 2 : ℝ)) = A := by
  rw [← spectralFunSum_rpow_eq hA (1 / 2), einsteinProd_spectralFunSum]
  conv_rhs => rw [← spectralFunSum_id hA.isHermitian]
  refine spectralFunSum_congr hA.isHermitian fun x hx ↦ ?_
  rw [spectrum_eq_range_eigenVal hA.isHermitian] at hx
  rcases hx with ⟨i, rfl⟩
  have hpos := eigenVal_pos_of_posDef hA i
  rw [← Complex.ofReal_mul, ← Real.rpow_add hpos, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
    Real.rpow_one]

/-- Counterexample refuting the literal left-hand side exponents $(m, \omega)$ and $(\omega, m)$
printed in Eq. (64) and Eq. (72): for $m = 2$,
$\omega = 1$, $N = 1$, $I_0 = 1$, $\mathcal{A} = 2 I$, and $\mathcal{B} = \mathcal{X} = I$, the
kernel `thm3_heinz_kernel 2 1` vanishes identically (so `realFourierBoundInf = 0` and the right-hand
side of Eq. (64) is $0$), whereas
$\|\mathcal{A}^2 \mathcal{X} \mathcal{B}^1 - \mathcal{A}^1 \mathcal{X} \mathcal{B}^2\| = 2 > 0$. -/
theorem erratum_thm3_heinz_lhs_exponent_counterexample :
    let I : Fin 1 → ℕ := fun _ ↦ 1
    let A : SquareTensor 1 I := (2 : ℂ) • 1
    let B : SquareTensor 1 I := 1
    let X : SquareTensor 1 I := 1
    A.PosDef ∧ B.PosDef ∧
      realFourierBoundInf (thm3_heinz_kernel 2 1) = 0 ∧
      (dimProd 1 I : ℝ) ^ 2 * realFourierBoundInf (thm3_heinz_kernel 2 1) *
          ‖einsteinProd (A ^ 2) X - einsteinProd X (B ^ 2)‖ <
        ‖einsteinProd (einsteinProd (A ^ 2) X) (B ^ (1 : ℝ)) -
          einsteinProd (einsteinProd (A ^ (1 : ℝ)) X) (B ^ 2)‖ := by
  intro I A B X
  have hA : A.PosDef := Matrix.PosDef.one.smul (Complex.zero_lt_real.mpr zero_lt_two)
  have hB : B.PosDef := Matrix.PosDef.one
  have hkern : thm3_heinz_kernel 2 1 = 0 := by
    ext t
    simp [thm3_heinz_kernel_def]
  have hfb : realFourierBoundInf (thm3_heinz_kernel 2 1) = 0 := by
    rw [hkern, realFourierBoundInf_zero]
  have hA1 : A ^ (1 : ℝ) = A := rpow_one_of_posDef hA
  have hB1 : B ^ (1 : ℝ) = B := rpow_one_of_posDef hB
  have hlhs_val : einsteinProd (einsteinProd (A ^ 2) X) (B ^ (1 : ℝ)) -
      einsteinProd (einsteinProd (A ^ (1 : ℝ)) X) (B ^ 2) = (2 : ℂ) • (1 : SquareTensor 1 I) := by
    rw [hA1, hB1]
    simp only [A, B, X, einsteinProd_def, smul_pow, one_pow, mul_one]
    ext i j
    have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    subst hi; subst hj
    simp; norm_num
  refine ⟨hA, hB, hfb, ?_⟩
  rw [hfb, mul_zero, zero_mul, hlhs_val, norm_smul, Complex.norm_ofNat, norm_one, mul_one]
  norm_num

/-- Counterexample refuting Eq. (73) of `arXiv:2205.03523v1` with literal
$\theta$ in place of $\omega$: for $m = 2$, $\omega = 1$, $\theta = 4$, the literal profile
$g_{\mathrm{lit}}(t) = (\exp(-3t) + \exp(3t)) / (\exp(t) + \exp(-t))$ fails to lie in
$L^2(\mathbb{R}, \mathbb{C})$ (since $g_{\mathrm{lit}}(t) \ge \frac{1}{2}$ for all $t \ge 0$)
and disagrees with the divided-sum symbol at $\lambda_A = e$, $\lambda_B = 1$. -/
theorem erratum_cor4_theta_exponent_counterexample :
    let m : ℕ := 2
    let ω : ℝ := 1
    let θ : ℝ := 4
    let gLit : ℝ → ℝ := expSumRatio (((m : ℝ) - 2 * θ) / 2) ((2 * θ - (m : ℝ)) / 2) ((m : ℝ) / 2)
    ¬ MemLp (fun t ↦ (gLit t : ℂ)) 2 volume ∧
      gLit (Real.log (Real.exp 1 / 1)) ≠
        Real.exp 1 ^ ω * ((Real.exp 1 ^ ((m : ℝ) - 2 * ω) + 1 ^ ((m : ℝ) - 2 * ω)) /
          (Real.exp 1 ^ m + 1 ^ m)) * 1 ^ ω := by
  intro m ω θ gLit
  have hgLit_ge : ∀ t : ℝ, 0 ≤ t → (1 / 2 : ℝ) ≤ gLit t := fun t ht ↦ by
    dsimp only [gLit]
    rw [expSumRatio_def]
    have hnum : Real.exp (3 * t) ≤ Real.exp (-3 * t) + Real.exp (3 * t) :=
      le_add_of_nonneg_left (Real.exp_pos _).le
    have hden : Real.exp t + Real.exp (-t) ≤ 2 * Real.exp t := by
      have : Real.exp (-t) ≤ Real.exp t := Real.exp_le_exp.mpr (by linarith)
      linarith
    have hexp_ge : Real.exp t ≤ Real.exp (3 * t) := Real.exp_le_exp.mpr (by linarith)
    have hnum' : Real.exp t ≤ Real.exp (((m : ℝ) - 2 * θ) / 2 * t) +
        Real.exp ((2 * θ - (m : ℝ)) / 2 * t) := by
      have hm1 : ((m : ℝ) - 2 * θ) / 2 = -3 := by norm_num [m, θ]
      have hm2 : (2 * θ - (m : ℝ)) / 2 = 3 := by norm_num [m, θ]
      rw [hm1, hm2]; exact hexp_ge.trans hnum
    have hden' : Real.exp ((m : ℝ) / 2 * t) + Real.exp (-((m : ℝ) / 2) * t) ≤
        2 * Real.exp t := by
      have hm3 : (m : ℝ) / 2 = 1 := by norm_num [m]
      rw [hm3, one_mul, neg_one_mul]; exact hden
    calc (1 / 2 : ℝ) = Real.exp t / (2 * Real.exp t) := by
          field_simp [(Real.exp_pos t).ne']
      _ ≤ (Real.exp (((m : ℝ) - 2 * θ) / 2 * t) + Real.exp ((2 * θ - (m : ℝ)) / 2 * t)) /
            (Real.exp ((m : ℝ) / 2 * t) + Real.exp (-((m : ℝ) / 2) * t)) := by
          gcongr
  refine ⟨?_, ?_⟩
  · intro hmem
    have hsq : Integrable (fun t : ℝ ↦ ‖(gLit t : ℂ)‖ ^ 2) volume :=
      hmem.integrable_norm_pow two_ne_zero
    have hnot : ¬ IntegrableOn (fun _ : ℝ ↦ (1 / 4 : ℝ)) (Set.Ici (0 : ℝ)) volume := by
      intro hint
      have hfin := (integrableOn_const_iff (C := (1 / 4 : ℝ))).mp hint
      rcases hfin with h0 | hlt
      · norm_num at h0
      · simp at hlt
    apply hnot
    refine hsq.integrableOn.mono' aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    rw [Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4), Complex.norm_real, Real.norm_eq_abs,
      sq_abs]
    have h1 := hgLit_ge t ht
    nlinarith
  · rw [div_one, Real.log_exp]
    dsimp only [gLit]
    rw [expSumRatio_def]
    norm_num [m, ω, θ]
    have hden_pos : 0 < Real.exp (1 : ℝ) + Real.exp (-1) :=
      add_pos (Real.exp_pos _) (Real.exp_pos _)
    have hexp_sq : Real.exp (2 : ℝ) = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    intro heq
    have heq2 : (Real.exp (-3 : ℝ) + Real.exp 3) / (Real.exp 1 + Real.exp (-1)) =
        2 / (Real.exp 1 + Real.exp (-1)) := by
      rw [heq, hexp_sq, Real.exp_neg]
      field_simp [(Real.exp_pos 1).ne']
    rw [div_eq_div_iff hden_pos.ne' hden_pos.ne', mul_right_cancel_iff_of_pos hden_pos] at heq2
    have hexp3 : (4 : ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp (3 : ℝ)]
    linarith [Real.exp_pos (-3 : ℝ)]

/-- Counterexample refuting line 1233 of `\label{thm:16thm}` (`arXiv:2205.03523v1`), which claims
that up to sign it suffices to assume $\mathcal{A}^n - \mathcal{B}^m$ is positive definite: for
$2 \times 2$ diagonal positive-definite tensors $\mathcal{A} = \mathrm{diag}(2, 1)$ and
$\mathcal{B} = \mathrm{diag}(1, 2)$ with $m = n = 1$, neither $\mathcal{A} - \mathcal{B}$ nor
$-(\mathcal{A} - \mathcal{B})$ is positive semidefinite (hence neither is positive definite). -/
theorem erratum_thm5_diff_not_posDef_counterexample :
    let I : Fin 1 → ℕ := fun _ ↦ 2
    let A : SquareTensor 1 I := Matrix.diagonal fun i ↦ if (i 0).val = 0 then (2 : ℂ) else 1
    let B : SquareTensor 1 I := Matrix.diagonal fun i ↦ if (i 0).val = 0 then (1 : ℂ) else 2
    A.PosDef ∧ B.PosDef ∧ ¬ (A ^ 1 - B ^ 1).PosDef ∧ ¬ (-(A ^ 1 - B ^ 1)).PosDef := by
  intro I A B
  have hA : A.PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro i; by_cases hi : (i 0).val = 0 <;> simp [hi]
  have hB : B.PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro i; by_cases hi : (i 0).val = 0 <;> simp [hi]
  let i₀ : TensorIdx 1 I := fun _ ↦ ⟨0, by decide⟩
  let i₁ : TensorIdx 1 I := fun _ ↦ ⟨1, by decide⟩
  have hdiff : A ^ 1 - B ^ 1 =
      Matrix.diagonal fun i : TensorIdx 1 I ↦ if (i 0).val = 0 then (1 : ℂ) else -1 := by
    rw [pow_one, pow_one]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq, A, B]
      by_cases hi : (i 0).val = 0 <;> simp [hi] <;> norm_num
    · simp [A, B, hij]
  have hneg : -(A ^ 1 - B ^ 1) =
      Matrix.diagonal fun i : TensorIdx 1 I ↦ if (i 0).val = 0 then (-1 : ℂ) else 1 := by
    rw [hdiff]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.neg_apply, Matrix.diagonal_apply_eq]
      by_cases hi : (i 0).val = 0 <;> simp [hi]
    · simp [hij]
  refine ⟨hA, hB, ?_, ?_⟩
  · intro hpd
    rw [hdiff, Matrix.posDef_diagonal_iff] at hpd
    have h1 := hpd i₁
    simp [i₁] at h1
    norm_num at h1
  · intro hpd
    rw [hneg, Matrix.posDef_diagonal_iff] at hpd
    have h0 := hpd i₀
    simp [i₀] at h0
    norm_num at h0

end ErrataCounterexamples

section NonVacuity

private lemma posDef_twoByTwo_offDiag_half (d₀ d₁ : ℝ) (hd₀ : 1 ≤ d₀) (hd₁ : 1 ≤ d₁) :
    (Matrix.of fun i j : TensorIdx 1 (fun _ ↦ 2) ↦
      if (i 0).val = (j 0).val then (if (i 0).val = 0 then (d₀ : ℂ) else (d₁ : ℂ))
      else (1 / 2 : ℂ)).PosDef := by
  let I : Fin 1 → ℕ := fun _ ↦ 2
  let M : SquareTensor 1 I := Matrix.of fun i j ↦
    if (i 0).val = (j 0).val then (if (i 0).val = 0 then (d₀ : ℂ) else (d₁ : ℂ))
    else (1 / 2 : ℂ)
  let D : SquareTensor 1 I := Matrix.diagonal fun i ↦
    if (i 0).val = 0 then ((d₀ - 1 / 2 : ℝ) : ℂ) else ((d₁ - 1 / 2 : ℝ) : ℂ)
  let w : Matrix (Fin 1) (TensorIdx 1 I) ℂ := Matrix.of fun _ _ ↦ ((1 / Real.sqrt 2 : ℝ) : ℂ)
  have hidx : ∀ i : TensorIdx 1 I, (i 0).val = 0 ∨ (i 0).val = 1 := fun i ↦ by
    have := (i 0).isLt
    change (i 0).val < 2 at this
    omega
  have hM_eq : M = D + wᴴ * w := by
    ext i j
    simp only [M, D, w, Matrix.add_apply, Matrix.diagonal_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.of_apply, Fintype.sum_unique, Complex.star_def,
      Complex.conj_ofReal]
    have hsq : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
      rw [← Complex.ofReal_mul, one_div, ← mul_inv, Real.mul_self_sqrt zero_le_two]
      norm_num
    rw [hsq]
    by_cases hij : i = j
    · subst hij
      rcases hidx i with h0 | h1
      · simp [h0]
      · simp [h1]
    · have hval : (i 0).val ≠ (j 0).val := fun hv ↦ hij (by
        ext k
        have hk : k = 0 := Fin.eq_zero k
        subst hk
        exact congrArg Fin.val (Fin.ext hv))
      simp [hij, hval]
  have hD : D.PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro i
    rcases hidx i with h0 | h1
    · simp only [h0, ↓reduceIte, Complex.zero_lt_real]; linarith
    · simp only [h1, one_ne_zero, ↓reduceIte, Complex.zero_lt_real]; linarith
  rw [show Matrix.of (fun i j : TensorIdx 1 I ↦
    if (i 0).val = (j 0).val then (if (i 0).val = 0 then (d₀ : ℂ) else (d₁ : ℂ))
    else (1 / 2 : ℂ)) = M from rfl, hM_eq]
  exact hD.add_posSemidef (Matrix.posSemidef_conjTranspose_mul_self w)

/-- Joint non-vacuity witness on non-diagonal $2 \times 2$ random positive-definite tensors
($N = 1$, $I_0 = 2$) under the uniform probability measure on `Bool`: every hypothesis of
Theorems 3, 4, 5, 6 and Corollaries 4, 5 holds simultaneously with off-diagonal entry $1/2$,
$\mathcal{X} \neq 0$, strictly positive tail probability, and strictly positive upper bound. -/
theorem joint_nonvacuity_nondiagonal_random_posDef :
    let I : Fin 1 → ℕ := fun _ ↦ 2
    let A : Bool → SquareTensor 1 I := fun b ↦ Matrix.of fun i j ↦
      if (i 0).val = (j 0).val then
        (if (i 0).val = 0 then (if b then (4 : ℂ) else 2) else (if b then (3 : ℂ) else 2))
      else (1 / 2 : ℂ)
    let B : Bool → SquareTensor 1 I := fun _ ↦ Matrix.of fun i j ↦
      if (i 0).val = (j 0).val then (if (i 0).val = 0 then (3 : ℂ) else 2) else (1 / 2 : ℂ)
    let X : SquareTensor 1 I := Matrix.diagonal fun i ↦ if (i 0).val = 0 then (1 : ℂ) else 0
    let P : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.count
    IsProbabilityMeasure P ∧
      (∀ ω', (A ω').PosDef) ∧ (∀ ω', (B ω').PosDef) ∧ X ≠ 0 ∧
      (let i₀ : TensorIdx 1 I := fun _ ↦ ⟨0, by decide⟩
       let i₁ : TensorIdx 1 I := fun _ ↦ ⟨1, by decide⟩
       A true i₀ i₁ = 1 / 2 ∧ A false i₀ i₁ = 1 / 2 ∧ B true i₀ i₁ = 1 / 2) ∧
      (∀ m : ℕ, ∀ ω θ : ℝ, 0 < ω → ω < (m : ℝ) → 0 < θ →
        P.real {ω' | θ ≤ ‖einsteinProd (einsteinProd (A ω' ^ ((m : ℝ) - ω)) X) (B ω' ^ ω) -
            einsteinProd (einsteinProd (A ω' ^ ω) X) (B ω' ^ ((m : ℝ) - ω))‖} ≤
          ((dimProd 1 I : ℝ) ^ 2 / θ) * realFourierBoundInf (thm3_heinz_kernel m ω) *
            ∫ ω', ‖einsteinProd (A ω' ^ m) X - einsteinProd X (B ω' ^ m)‖ ∂P) ∧
      (∀ m : ℕ, ∀ ω θ : ℝ, 0 < ω → ω < (m : ℝ) → 0 < θ →
        P.real {ω' | θ ≤ ‖einsteinProd (einsteinProd (A ω' ^ ((m : ℝ) - ω)) X) (B ω' ^ ω) +
            einsteinProd (einsteinProd (A ω' ^ ω) X) (B ω' ^ ((m : ℝ) - ω))‖} ≤
          ((dimProd 1 I : ℝ) ^ 2 / θ) * realFourierBoundInf (cor4_heinz_sum_kernel m ω) *
            ∫ ω', ‖einsteinProd (A ω' ^ m) X + einsteinProd X (B ω' ^ m)‖ ∂P) ∧
      (∀ ν r₀ r₁ θ : ℝ, 0 < ν → ν ≤ 1 → 0 < r₀ → 0 < r₁ → r₀ + r₁ = 1 → 0 < θ →
        P.real {ω' | θ ≤ ‖tensorCommutator (einsteinProd (A ω') ((tensorAbs (A ω')) ^ (-ν)))
            (B ω')‖} ≤
          ((dimProd 1 I : ℝ) ^ 2 / θ) * realFourierBoundInf (thm4_commutator_kernel ν r₀ r₁) *
            ∫ ω', ‖einsteinProd (einsteinProd ((tensorAbs (A ω')) ^ (-r₀ * ν))
              (tensorCommutator (A ω') (B ω'))) ((tensorAbs (A ω')) ^ (-r₁ * ν))‖ ∂P) ∧
      (∀ m n : ℕ, 0 < m → 0 < n → ∀ ω θ : ℝ, 0 < ω → ω < 1 → 0 < θ →
        P.real {ω' | θ ≤ ‖(A ω' ^ n) ^ ω - (B ω' ^ m) ^ ω‖} ≤
          ((dimProd 1 I : ℝ) ^ 2 / (ω * θ)) * realFourierBoundInf (thm5_bks_kernel ω) *
            ∫ ω', ‖A ω' ^ n - B ω' ^ m‖ ^ ω ∂P) ∧
      (∀ m n : ℕ, 0 < m → 0 < n → ∀ α β θ : ℝ, 0 ≤ α → α < 1 → 0 ≤ β → β < 1 → 0 < θ →
        P.real {ω' | θ ≤ ‖einsteinProd (einsteinProd (A ω' ^ ((m : ℝ) * (1 + α) / 2)) X)
              (B ω' ^ ((n : ℝ) * (1 - α) / 2)) -
            einsteinProd (einsteinProd (A ω' ^ ((m : ℝ) * (1 - β) / 2)) X)
              (B ω' ^ ((n : ℝ) * (1 + β) / 2))‖} ≤
          ((dimProd 1 I : ℝ) ^ 2 / θ) * realFourierBoundInf (thm6_general_diff_kernel α β) *
            ∫ ω', ‖einsteinProd (A ω' ^ m) X - einsteinProd X (B ω' ^ n)‖ ∂P) ∧
      (∀ m n : ℕ, 0 < m → 0 < n → ∀ α β θ : ℝ, 0 ≤ α → α < 1 → 0 ≤ β → β < 1 → 0 < θ →
        P.real {ω' | θ ≤ ‖einsteinProd (einsteinProd (A ω' ^ ((m : ℝ) * (1 + α) / 2)) X)
              (B ω' ^ ((n : ℝ) * (1 - α) / 2)) +
            einsteinProd (einsteinProd (A ω' ^ ((m : ℝ) * (1 - β) / 2)) X)
              (B ω' ^ ((n : ℝ) * (1 + β) / 2))‖} ≤
          ((dimProd 1 I : ℝ) ^ 2 / θ) * realFourierBoundInf (cor5_general_sum_kernel α β) *
            ∫ ω', ‖einsteinProd (A ω' ^ m) X + einsteinProd X (B ω' ^ n)‖ ∂P) ∧
      (0 < P.real {ω' | (1 / 2 : ℝ) ≤ ‖einsteinProd (einsteinProd (A ω' ^ (3 / 2 : ℝ)) X)
          (B ω' ^ (1 / 2 : ℝ)) +
        einsteinProd (einsteinProd (A ω' ^ (1 / 2 : ℝ)) X) (B ω' ^ (3 / 2 : ℝ))‖} ∧
       0 < ((dimProd 1 I : ℝ) ^ 2 / (1 / 2 : ℝ)) *
           realFourierBoundInf (cor4_heinz_sum_kernel 2 (1 / 2)) *
         ∫ ω', ‖einsteinProd (A ω' ^ 2) X + einsteinProd X (B ω' ^ 2)‖ ∂P) := by
  intro I A B X P
  have hP : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    change ((1 / 2 : ℝ≥0∞) • Measure.count) Set.univ = 1
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.count_univ,
      show (ENat.card Bool : ℝ≥0∞) = 2 by simp [ENat.card_eq_coe_fintype_card]]
    norm_num [ENNReal.inv_mul_cancel]
  have hA : ∀ ω', (A ω').PosDef := fun ω' ↦ by
    cases ω'
    · simpa [A] using posDef_twoByTwo_offDiag_half 2 2 (by norm_num) (by norm_num)
    · simpa [A] using posDef_twoByTwo_offDiag_half 4 3 (by norm_num) (by norm_num)
  have hB : ∀ ω', (B ω').PosDef := fun _ ↦ by
    simpa [B] using posDef_twoByTwo_offDiag_half 3 2 (by norm_num) (by norm_num)
  let i₀ : TensorIdx 1 I := fun _ ↦ ⟨0, by decide⟩
  let i₁ : TensorIdx 1 I := fun _ ↦ ⟨1, by decide⟩
  have hX : X ≠ 0 := by
    intro h0
    have := congr_fun (congr_fun h0 i₀) i₀
    simp [X, i₀] at this
  have hidx_val : (i₀ 0).val = 0 ∧ (i₁ 0).val = 1 := ⟨rfl, rfl⟩
  have hoff : A true i₀ i₁ = 1 / 2 ∧ A false i₀ i₁ = 1 / 2 ∧ B true i₀ i₁ = 1 / 2 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [A, B, hidx_val.1, hidx_val.2]
  have hint : ∀ (f : Bool → ℝ), Integrable f P := fun _ ↦ Integrable.of_finite
  let S_true : SquareTensor 1 I :=
    einsteinProd (einsteinProd (A true ^ (3 / 2 : ℝ)) X) (B true ^ (1 / 2 : ℝ)) +
      einsteinProd (einsteinProd (A true ^ (1 / 2 : ℝ)) X) (B true ^ (3 / 2 : ℝ))
  have hS_conj : einsteinProd (A true ^ (1 / 2 : ℝ)) (einsteinProd S_true (B true ^ (1 / 2 : ℝ))) =
      einsteinProd (einsteinProd (A true ^ 2) X) (B true) +
        einsteinProd (einsteinProd (A true) X) (B true ^ 2) := by
    have hA3 : einsteinProd (A true ^ (1 / 2 : ℝ)) (A true ^ (3 / 2 : ℝ)) = A true ^ 2 := by
      rw [← spectralFunSum_rpow_eq (hA true) (1 / 2), ← spectralFunSum_rpow_eq (hA true) (3 / 2),
        einsteinProd_spectralFunSum, ← spectralFunSum_natPow (hA true).isHermitian 2]
      refine spectralFunSum_congr (hA true).isHermitian fun x hx ↦ ?_
      rw [spectrum_eq_range_eigenVal (hA true).isHermitian] at hx
      rcases hx with ⟨i, rfl⟩
      have hpos := eigenVal_pos_of_posDef (hA true) i
      rw [← Complex.ofReal_mul, ← Real.rpow_add hpos, show (1 / 2 : ℝ) + 3 / 2 = 2 by norm_num,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Complex.ofReal_pow]
    have hB3 : einsteinProd (B true ^ (3 / 2 : ℝ)) (B true ^ (1 / 2 : ℝ)) = B true ^ 2 := by
      rw [← spectralFunSum_rpow_eq (hB true) (3 / 2), ← spectralFunSum_rpow_eq (hB true) (1 / 2),
        einsteinProd_spectralFunSum, ← spectralFunSum_natPow (hB true).isHermitian 2]
      refine spectralFunSum_congr (hB true).isHermitian fun y hy ↦ ?_
      rw [spectrum_eq_range_eigenVal (hB true).isHermitian] at hy
      rcases hy with ⟨j, rfl⟩
      have hpos := eigenVal_pos_of_posDef (hB true) j
      rw [← Complex.ofReal_mul, ← Real.rpow_add hpos, show (3 / 2 : ℝ) + 1 / 2 = 2 by norm_num,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Complex.ofReal_pow]
    have hterm1 : einsteinProd (A true ^ (1 / 2 : ℝ))
          (einsteinProd (einsteinProd (einsteinProd (A true ^ (3 / 2 : ℝ)) X)
            (B true ^ (1 / 2 : ℝ))) (B true ^ (1 / 2 : ℝ))) =
        einsteinProd (einsteinProd (A true ^ 2) X) (B true) := by
      rw [einsteinProd_assoc (einsteinProd (A true ^ (3 / 2 : ℝ)) X) (B true ^ (1 / 2 : ℝ))
          (B true ^ (1 / 2 : ℝ)),
        rpow_half_sq_of_posDef (hB true),
        ← einsteinProd_assoc (A true ^ (1 / 2 : ℝ)) (einsteinProd (A true ^ (3 / 2 : ℝ)) X)
          (B true),
        ← einsteinProd_assoc (A true ^ (1 / 2 : ℝ)) (A true ^ (3 / 2 : ℝ)) X, hA3]
    have hterm2 : einsteinProd (A true ^ (1 / 2 : ℝ))
          (einsteinProd (einsteinProd (einsteinProd (A true ^ (1 / 2 : ℝ)) X)
            (B true ^ (3 / 2 : ℝ))) (B true ^ (1 / 2 : ℝ))) =
        einsteinProd (einsteinProd (A true) X) (B true ^ 2) := by
      rw [einsteinProd_assoc (einsteinProd (A true ^ (1 / 2 : ℝ)) X) (B true ^ (3 / 2 : ℝ))
          (B true ^ (1 / 2 : ℝ)),
        hB3, ← einsteinProd_assoc (A true ^ (1 / 2 : ℝ)) (einsteinProd (A true ^ (1 / 2 : ℝ)) X)
          (B true ^ 2),
        ← einsteinProd_assoc (A true ^ (1 / 2 : ℝ)) (A true ^ (1 / 2 : ℝ)) X,
        rpow_half_sq_of_posDef (hA true)]
    simp only [S_true, einsteinProd_add, add_einsteinProd]
    rw [hterm1, hterm2]
  have hidx : ∀ r : TensorIdx 1 I, r = i₀ ∨ r = i₁ := fun r ↦ by
    have hlt : (r 0).val < 2 := (r 0).isLt
    by_cases hr : (r 0).val = 0
    · left; ext k
      have hk : k = 0 := Fin.eq_zero k
      subst hk
      exact congrArg Fin.val (Fin.ext hr)
    · right; ext k
      have hk : k = 0 := Fin.eq_zero k
      subst hk
      exact congrArg Fin.val (Fin.ext (show (r 0).val = 1 by omega))
  have hne : i₀ ≠ i₁ := fun h ↦ by
    have := congr_arg (fun f ↦ (f 0).val) h
    simp [i₀, i₁] at this
  have huniv : (Finset.univ : Finset (TensorIdx 1 I)) = {i₀, i₁} := by
    ext r; simp [hidx r]
  have hS_conj_norm : (85 : ℝ) ≤ ‖einsteinProd (A true ^ (1 / 2 : ℝ))
      (einsteinProd S_true (B true ^ (1 / 2 : ℝ)))‖ := by
    rw [hS_conj]
    have hi0_fin : i₀ 0 = 0 := Fin.ext rfl
    have hi1_ne : i₁ 0 ≠ 0 := by intro h; have := congrArg Fin.val h; exact absurd this (by decide)
    have hA_00 : A true i₀ i₀ = 4 := by
      dsimp only [A]; rw [Matrix.of_apply]; simp [hi0_fin]
    have hB_00 : B true i₀ i₀ = 3 := by
      dsimp only [B]; rw [Matrix.of_apply]; simp [hi0_fin]
    have hA2_00 : (A true ^ 2) i₀ i₀ = (4 : ℂ) * 4 + (1 / 2) * (1 / 2) := by
      rw [sq, Matrix.mul_apply, huniv, Finset.sum_pair hne]
      dsimp only [A]; simp only [Matrix.of_apply, hi0_fin, hidx_val.2]
      norm_num
    have hB2_00 : (B true ^ 2) i₀ i₀ = (3 : ℂ) * 3 + (1 / 2) * (1 / 2) := by
      rw [sq, Matrix.mul_apply, huniv, Finset.sum_pair hne]
      dsimp only [B]; simp only [Matrix.of_apply, hi0_fin, hidx_val.2]
      norm_num
    have hX_00 : X i₀ i₀ = 1 := by simp [X, hi0_fin]
    have hX_10 : X i₁ i₀ = 0 := by simp [X, hne.symm]
    have hX_01 : X i₀ i₁ = 0 := by simp [X, hne]
    have hX_11 : X i₁ i₁ = 0 := by simp [X, hi1_ne]
    let T_true : SquareTensor 1 I :=
      einsteinProd (einsteinProd (A true ^ 2) X) (B true) +
        einsteinProd (einsteinProd (A true) X) (B true ^ 2)
    have hentry : (85 : ℝ) ≤ (T_true i₀ i₀).re := by
      simp only [T_true, Matrix.add_apply, einsteinProd_apply, huniv, Finset.sum_pair hne]
      rw [hA2_00, hB2_00, hA_00, hB_00, hX_00, hX_10, hX_01, hX_11]
      norm_num
    have hle_norm : ‖T_true i₀ i₀‖ ≤ ‖T_true‖ := by
      let ei : EuclideanSpace ℂ (TensorIdx 1 I) := PiLp.single 2 i₀ 1
      have hei : ‖ei‖ = 1 := by simp [ei, PiLp.norm_single]
      have hmul := Matrix.l2_opNorm_mulVec T_true ei
      rw [hei, mul_one] at hmul
      have hpt : ‖((EuclideanSpace.equiv (TensorIdx 1 I) ℂ).symm (T_true *ᵥ ei)).ofLp i₀‖ ≤
          ‖(EuclideanSpace.equiv (TensorIdx 1 I) ℂ).symm (T_true *ᵥ ei)‖ :=
        PiLp.norm_apply_le ((EuclideanSpace.equiv (TensorIdx 1 I) ℂ).symm (T_true *ᵥ ei)) i₀
      have hval : ((EuclideanSpace.equiv (TensorIdx 1 I) ℂ).symm (T_true *ᵥ ei)).ofLp i₀ =
          T_true i₀ i₀ := by
        simp [ei, Matrix.mulVec_single]
      rw [hval] at hpt
      exact hpt.trans hmul
    exact hentry.trans ((Complex.re_le_norm _).trans hle_norm)
  have hnorm_le_of_entry : ∀ M : SquareTensor 1 I, (∀ r c, ‖M r c‖ ≤ 4) → ‖M‖ ≤ 16 :=
    fun M hM ↦ by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
    have hsum : ∀ r : TensorIdx 1 I, ‖(M *ᵥ v.ofLp) r‖ ≤ 8 * ‖v‖ := fun r ↦ by
      rw [Matrix.mulVec, dotProduct, huniv, Finset.sum_pair hne]
      calc ‖M r i₀ * v.ofLp i₀ + M r i₁ * v.ofLp i₁‖
          ≤ ‖M r i₀ * v.ofLp i₀‖ + ‖M r i₁ * v.ofLp i₁‖ := norm_add_le _ _
        _ = ‖M r i₀‖ * ‖v.ofLp i₀‖ + ‖M r i₁‖ * ‖v.ofLp i₁‖ := by rw [norm_mul, norm_mul]
        _ ≤ 4 * ‖v‖ + 4 * ‖v‖ :=
            add_le_add
              (mul_le_mul (hM r i₀) (PiLp.norm_apply_le v i₀) (norm_nonneg _) (by norm_num))
              (mul_le_mul (hM r i₁) (PiLp.norm_apply_le v i₁) (norm_nonneg _) (by norm_num))
        _ = 8 * ‖v‖ := by ring
    have hsq : ‖Matrix.toEuclideanCLM (n := TensorIdx 1 I) (𝕜 := ℂ) M v‖ ^ 2 ≤ (16 * ‖v‖) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      calc ∑ r : TensorIdx 1 I, ‖(M *ᵥ v.ofLp) r‖ ^ 2
          = ‖(M *ᵥ v.ofLp) i₀‖ ^ 2 + ‖(M *ᵥ v.ofLp) i₁‖ ^ 2 := by
            rw [huniv, Finset.sum_pair hne]
        _ ≤ (8 * ‖v‖) ^ 2 + (8 * ‖v‖) ^ 2 :=
            add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hsum i₀) 2)
              (pow_le_pow_left₀ (norm_nonneg _) (hsum i₁) 2)
        _ ≤ (16 * ‖v‖) ^ 2 := by nlinarith [sq_nonneg ‖v‖]
    exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
  have hrpow_half_norm_sq : ∀ {M : SquareTensor 1 I} (hM : M.PosDef),
      ‖M ^ (1 / 2 : ℝ)‖ ^ 2 = ‖M‖ := fun {M} hM ↦ by
    have hherm : (M ^ (1 / 2 : ℝ)).IsHermitian := (posDef_rpow hM (1 / 2)).isHermitian
    have hmul : (M ^ (1 / 2 : ℝ))ᴴ * (M ^ (1 / 2 : ℝ)) = M := by
      rw [hherm.eq, ← einsteinProd_def, rpow_half_sq_of_posDef hM]
    rw [sq, ← CStarRing.norm_star_mul_self, star_eq_conjTranspose, hmul]
  have hA_norm_le : ‖A true‖ ≤ 16 := by
    have : ∀ r c, ‖A true r c‖ ≤ 4 := fun r c ↦ by
      dsimp only [A]
      rw [Matrix.of_apply]
      split_ifs <;> norm_num
    exact hnorm_le_of_entry (A true) this
  have hB_norm_le : ‖B true‖ ≤ 16 := by
    have : ∀ r c, ‖B true r c‖ ≤ 4 := fun r c ↦ by
      dsimp only [B]
      rw [Matrix.of_apply]
      split_ifs <;> norm_num
    exact hnorm_le_of_entry (B true) this
  have hA_half_norm : ‖A true ^ (1 / 2 : ℝ)‖ ≤ 4 := by
    have hsq : ‖A true ^ (1 / 2 : ℝ)‖ ^ 2 ≤ (4 : ℝ) ^ 2 := by
      rw [hrpow_half_norm_sq (hA true)]; exact hA_norm_le.trans (by norm_num)
    exact (abs_le_of_sq_le_sq' hsq (by norm_num)).2
  have hB_half_norm : ‖B true ^ (1 / 2 : ℝ)‖ ≤ 4 := by
    have hsq : ‖B true ^ (1 / 2 : ℝ)‖ ^ 2 ≤ (4 : ℝ) ^ 2 := by
      rw [hrpow_half_norm_sq (hB true)]; exact hB_norm_le.trans (by norm_num)
    exact (abs_le_of_sq_le_sq' hsq (by norm_num)).2
  have hS_pos : (1 / 2 : ℝ) ≤ ‖S_true‖ := by
    have hup : ‖einsteinProd (A true ^ (1 / 2 : ℝ)) (einsteinProd S_true (B true ^ (1 / 2 : ℝ)))‖ ≤
        4 * (‖S_true‖ * 4) :=
      (norm_einsteinProd_le _ _).trans
        (mul_le_mul hA_half_norm
          ((norm_einsteinProd_le _ _).trans
            (mul_le_mul_of_nonneg_left hB_half_norm (norm_nonneg _)))
          (norm_nonneg _) (by norm_num))
    linarith [hS_conj_norm, hup]
  refine ⟨hP, hA, hB, hX, hoff, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m ω θ hω0 hωm hθ
    exact thm3_heinz_tail_bound hA hB X hω0 hωm hθ (hint _)
  · intro m ω θ hω0 hωm hθ
    exact cor4_heinz_sum_tail_bound hA hB X hω0 hωm hθ (hint _)
  · intro ν r₀ r₁ θ hν0 hν1 hr₀ hr₁ hr hθ
    exact thm4_commutator_tail_bound hA hν0 hν1 hr₀ hr₁ hr hθ (hint _)
  · intro m n hm hn ω θ hω0 hω1 hθ
    exact thm5_bks_tail_bound hA hB hm hn hω0 hω1 hθ (hint _)
  · intro m n hm hn α β θ hα0 hα1 hβ0 hβ1 hθ
    exact thm6_general_diff_tail_bound hA hB X hm hn hα0 hα1 hβ0 hβ1 hθ (hint _)
  · intro m n hm hn α β θ hα0 hα1 hβ0 hβ1 hθ
    exact cor5_general_sum_tail_bound hA hB X hm hn hα0 hα1 hβ0 hβ1 hθ (hint _)
  · have hmem : true ∈ {ω' | (1 / 2 : ℝ) ≤ ‖einsteinProd (einsteinProd (A ω' ^ (3 / 2 : ℝ)) X)
        (B ω' ^ (1 / 2 : ℝ)) +
        einsteinProd (einsteinProd (A ω' ^ (1 / 2 : ℝ)) X) (B ω' ^ (3 / 2 : ℝ))‖} := by
      simpa [S_true] using hS_pos
    have hP_pos : (0 : ℝ) < P.real {ω' | (1 / 2 : ℝ) ≤ ‖einsteinProd
        (einsteinProd (A ω' ^ (3 / 2 : ℝ)) X) (B ω' ^ (1 / 2 : ℝ)) +
        einsteinProd (einsteinProd (A ω' ^ (1 / 2 : ℝ)) X) (B ω' ^ (3 / 2 : ℝ))‖} := by
      have hsingle : P.real ({true} : Set Bool) ≤ P.real {ω' | (1 / 2 : ℝ) ≤
          ‖einsteinProd (einsteinProd (A ω' ^ (3 / 2 : ℝ)) X) (B ω' ^ (1 / 2 : ℝ)) +
          einsteinProd (einsteinProd (A ω' ^ (1 / 2 : ℝ)) X) (B ω' ^ (3 / 2 : ℝ))‖} :=
        measureReal_mono (Set.singleton_subset_iff.mpr hmem)
      have hp_true : P.real ({true} : Set Bool) = 1 / 2 := by
        rw [Measure.real_def, show (P : Measure Bool) = (1 / 2 : ℝ≥0∞) • Measure.count from rfl,
          FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.count_singleton]
        norm_num [ENNReal.toReal_inv]
      linarith
    have htail := cor4_heinz_sum_tail_bound hA hB X (m := 2) (ω := 1 / 2) (θ := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (hint _)
    have h32 : (2 : ℝ) - 1 / 2 = 3 / 2 := by norm_num
    simp_rw [Nat.cast_ofNat, h32] at htail
    exact ⟨hP_pos, hP_pos.trans_le htail⟩

end NonVacuity

/-! ### Premise-Faithful Hermitian Counterexamples for Theorems 3 & 6 and Corollaries 4 & 5 -/

section HermitianCounterexamples

private def idx0 : TensorIdx 1 (fun _ ↦ 1) := fun _ ↦ 0

private lemma subsingleton_idx1x1 : Subsingleton (TensorIdx 1 (fun _ ↦ 1)) :=
  ⟨fun i j ↦ funext fun k ↦ Subsingleton.elim (i k) (j k)⟩

private lemma eq_smul_one_1x1 (M : SquareTensor 1 (fun _ ↦ 1)) :
    M = (M idx0 idx0) • (1 : SquareTensor 1 (fun _ ↦ 1)) := by
  ext i j
  have hi : i = idx0 := @Subsingleton.elim _ subsingleton_idx1x1 i idx0
  have hj : j = idx0 := @Subsingleton.elim _ subsingleton_idx1x1 j idx0
  subst hi; subst hj
  simp

private lemma norm_1x1 (M : SquareTensor 1 (fun _ ↦ 1)) : ‖M‖ = ‖M idx0 idx0‖ := by
  have : Nonempty (TensorIdx 1 (fun _ ↦ 1)) := ⟨idx0⟩
  conv_lhs => rw [eq_smul_one_1x1 M]
  rw [norm_smul, norm_one, mul_one]

private lemma dimProd_1x1 : dimProd 1 (fun _ ↦ 1) = 1 := by simp [dimProd_def]

private lemma isProbabilityMeasure_count_unit :
    IsProbabilityMeasure (Measure.count : Measure Unit) :=
  ⟨by rw [show (Set.univ : Set Unit) = {()} by ext; simp, Measure.count_singleton]⟩

private lemma count_unit_real_eq_one {s : Set Unit} (h : () ∈ s) :
    (Measure.count : Measure Unit).real s = 1 := by
  have hs : s = {()} := by ext u; simp [Subsingleton.elim u (), h]
  rw [hs, Measure.real_def, Measure.count_singleton, ENNReal.toReal_one]

private lemma integral_count_unit_const (c : ℝ) :
    ∫ _ : Unit, c ∂(Measure.count : Measure Unit) = c := by
  rw [integral_const, count_unit_real_eq_one (Set.mem_univ ()), one_smul]

private noncomputable def pairCosh (k t : ℝ) : ℝ :=
  Real.exp (k * t) + Real.exp (-k * t)

private lemma pairCosh_pos (k t : ℝ) : 0 < pairCosh k t :=
  add_pos (Real.exp_pos _) (Real.exp_pos _)

private lemma exp_five_abs_le_pairCosh {k : ℝ} (hk : 5 ≤ k) (t : ℝ) :
    Real.exp (5 * |t|) ≤ pairCosh k t := by
  have hexp : Real.exp (5 * |t|) ≤ Real.exp (k * |t|) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hk (abs_nonneg t))
  refine hexp.trans ?_
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht, pairCosh]
    linarith [Real.exp_pos (-k * t)]
  · rw [abs_of_nonpos ht, mul_neg, ← neg_mul, pairCosh]
    linarith [Real.exp_pos (k * t)]

private lemma hasDerivAt_exp_mul_left' (a t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (a * s)) (a * Real.exp (a * t)) t :=
  ((Real.hasDerivAt_exp (a * t)).scomp t ((hasDerivAt_id' t).const_mul a)).congr_deriv (by simp)

private lemma hasDerivAt_pairCosh (k t : ℝ) :
    HasDerivAt (pairCosh k) (k * Real.exp (k * t) - k * Real.exp (-k * t)) t :=
  ((hasDerivAt_exp_mul_left' k t).add (hasDerivAt_exp_mul_left' (-k) t)).congr_deriv (by ring)

private lemma abs_deriv_pairCosh_le {k : ℝ} (hk0 : 0 ≤ k) (hk8 : k ≤ 8) (t : ℝ) :
    |k * Real.exp (k * t) - k * Real.exp (-k * t)| ≤ 8 * pairCosh k t := by
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hk0, abs_of_pos (Real.exp_pos _),
    abs_of_pos (Real.exp_pos _), pairCosh]
  nlinarith [Real.exp_pos (k * t), Real.exp_pos (-k * t)]

private noncomputable def geomCosh8 (t : ℝ) : ℝ :=
  1 + pairCosh 1 t + pairCosh 2 t + pairCosh 3 t + pairCosh 4 t +
    pairCosh 5 t + pairCosh 6 t + pairCosh 7 t + pairCosh 8 t

private lemma four_mul_exp_five_le_geomCosh8 (t : ℝ) :
    4 * Real.exp (5 * |t|) ≤ geomCosh8 t := by
  have h1 := pairCosh_pos 1 t
  have h2 := pairCosh_pos 2 t
  have h3 := pairCosh_pos 3 t
  have h4 := pairCosh_pos 4 t
  have h5 := exp_five_abs_le_pairCosh (by norm_num : (5 : ℝ) ≤ 5) t
  have h6 := exp_five_abs_le_pairCosh (by norm_num : (5 : ℝ) ≤ 6) t
  have h7 := exp_five_abs_le_pairCosh (by norm_num : (5 : ℝ) ≤ 7) t
  have h8 := exp_five_abs_le_pairCosh (by norm_num : (5 : ℝ) ≤ 8) t
  unfold geomCosh8
  linarith

private lemma geomCosh8_pos (t : ℝ) : 0 < geomCosh8 t :=
  lt_of_lt_of_le (by positivity) (four_mul_exp_five_le_geomCosh8 t)

private lemma smoothExpDiffRatio_17_8_eq (t : ℝ) :
    smoothExpDiffRatio (1 / 2) (-1 / 2) (17 / 2) t = (geomCosh8 t)⁻¹ := by
  by_cases ht : t = 0
  · subst ht
    rw [smoothExpDiffRatio_zero]
    norm_num [geomCosh8, pairCosh]
  · rw [smoothExpDiffRatio_of_ne_zero _ _ _ ht, rawExpDiffRatio_def]
    have hden_ne : Real.exp (17 / 2 * t) - Real.exp (-(17 / 2) * t) ≠ 0 := fun h0 ↦
      ht (by linarith [Real.exp_injective (sub_eq_zero.mp h0)])
    have hgeom_ne : geomCosh8 t ≠ 0 := (geomCosh8_pos t).ne'
    rw [div_eq_iff hden_ne, inv_mul_eq_div, eq_div_iff hgeom_ne]
    set u : ℝ := Real.exp (t / 2)
    have hu : u ≠ 0 := (Real.exp_pos (t / 2)).ne'
    have hexp : ∀ n : ℕ, Real.exp ((n : ℝ) / 2 * t) = u ^ n ∧
        Real.exp (-((n : ℝ) / 2 * t)) = (u ^ n)⁻¹ := fun n ↦
      ⟨by rw [← Real.exp_nat_mul]; congr 1; ring,
        by rw [Real.exp_neg, ← Real.exp_nat_mul]; congr 2; ring⟩
    have hp : ∀ m : ℕ, pairCosh (m : ℝ) t = u ^ (2 * m) + (u ^ (2 * m))⁻¹ := fun m ↦ by
      have h2m := hexp (2 * m)
      have hm : ((2 * m : ℕ) : ℝ) / 2 * t = (m : ℝ) * t := by push_cast; ring
      rw [hm] at h2m
      rw [pairCosh, neg_mul, h2m.1, h2m.2]
    have hgeom_u : geomCosh8 t =
        1 + (u ^ 2 + (u ^ 2)⁻¹) + (u ^ 4 + (u ^ 4)⁻¹) + (u ^ 6 + (u ^ 6)⁻¹) +
          (u ^ 8 + (u ^ 8)⁻¹) + (u ^ 10 + (u ^ 10)⁻¹) + (u ^ 12 + (u ^ 12)⁻¹) +
          (u ^ 14 + (u ^ 14)⁻¹) + (u ^ 16 + (u ^ 16)⁻¹) := by
      unfold geomCosh8
      simpa using by
        rw [show (1 : ℝ) = ((1 : ℕ) : ℝ) by norm_num, hp 1,
          show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, hp 2,
          show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, hp 3,
          show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, hp 4,
          show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, hp 5,
          show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, hp 6,
          show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, hp 7,
          show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, hp 8]
    have h1 := hexp 1
    have h17 := hexp 17
    simp only [Nat.cast_one, Nat.cast_ofNat] at h1 h17
    rw [show (-1 : ℝ) / 2 * t = -(1 / 2 * t) by ring,
      show -((17 : ℝ) / 2) * t = -(17 / 2 * t) by ring,
      h1.1, h1.2, h17.1, h17.2, hgeom_u]
    field_simp [hu]
    ring

private lemma realFourierBoundInf_thm3_17_8_lt_one :
    realFourierBoundInf (thm3_heinz_kernel 17 8) < 1 := by
  set h : ℝ → ℝ := smoothExpDiffRatio (1 / 2) (-1 / 2) (17 / 2)
  have hk : thm3_heinz_kernel 17 8 = rawExpDiffRatio (1 / 2) (-1 / 2) (17 / 2) := by
    ext t
    rw [thm3_heinz_kernel_def]
    congr 1 <;> norm_num
  rw [hk, realFourierBoundInf_rawExpDiffRatio_eq_smoothExpDiffRatio]
  have hh_bound : ∀ t : ℝ, |h t| ≤ (1 / 4) * Real.exp (-(5 * |t|)) := fun t ↦ by
    change |smoothExpDiffRatio (1 / 2) (-1 / 2) (17 / 2) t| ≤ _
    rw [smoothExpDiffRatio_17_8_eq, abs_inv, abs_of_pos (geomCosh8_pos t)]
    calc (geomCosh8 t)⁻¹
        ≤ (4 * Real.exp (5 * |t|))⁻¹ := inv_anti₀ (by positivity) (four_mul_exp_five_le_geomCosh8 t)
      _ = (1 / 4) * Real.exp (-(5 * |t|)) := by rw [mul_inv, ← Real.exp_neg, one_div]
  have hdh_bound : ∀ t : ℝ, |deriv h t| ≤ 2 * Real.exp (-(5 * |t|)) := fun t ↦ by
    set D' : ℝ := 0 + (1 * Real.exp (1 * t) - 1 * Real.exp (-(1 : ℝ) * t)) +
      (2 * Real.exp (2 * t) - 2 * Real.exp (-(2 : ℝ) * t)) +
      (3 * Real.exp (3 * t) - 3 * Real.exp (-(3 : ℝ) * t)) +
      (4 * Real.exp (4 * t) - 4 * Real.exp (-(4 : ℝ) * t)) +
      (5 * Real.exp (5 * t) - 5 * Real.exp (-(5 : ℝ) * t)) +
      (6 * Real.exp (6 * t) - 6 * Real.exp (-(6 : ℝ) * t)) +
      (7 * Real.exp (7 * t) - 7 * Real.exp (-(7 : ℝ) * t)) +
      (8 * Real.exp (8 * t) - 8 * Real.exp (-(8 : ℝ) * t))
    have hd_geom : HasDerivAt geomCosh8 D' t :=
      (((((((((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_pairCosh 1 t)).add
        (hasDerivAt_pairCosh 2 t)).add (hasDerivAt_pairCosh 3 t)).add
        (hasDerivAt_pairCosh 4 t)).add (hasDerivAt_pairCosh 5 t)).add
        (hasDerivAt_pairCosh 6 t)).add (hasDerivAt_pairCosh 7 t)).add
        (hasDerivAt_pairCosh 8 t)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    have hD'_le : |D'| ≤ 8 * geomCosh8 t := by
      have b1 := abs_deriv_pairCosh_le (by norm_num) (by norm_num : (1 : ℝ) ≤ 8) t
      have b2 := abs_deriv_pairCosh_le (by norm_num) (by norm_num : (2 : ℝ) ≤ 8) t
      have b3 := abs_deriv_pairCosh_le (by norm_num) (by norm_num : (3 : ℝ) ≤ 8) t
      have b4 := abs_deriv_pairCosh_le (by norm_num) (by norm_num : (4 : ℝ) ≤ 8) t
      have b5 := abs_deriv_pairCosh_le (by norm_num) (by norm_num : (5 : ℝ) ≤ 8) t
      have b6 := abs_deriv_pairCosh_le (by norm_num) (by norm_num : (6 : ℝ) ≤ 8) t
      have b7 := abs_deriv_pairCosh_le (by norm_num) (by norm_num : (7 : ℝ) ≤ 8) t
      have b8 := abs_deriv_pairCosh_le (by norm_num) (by norm_num : (8 : ℝ) ≤ 8) t
      have htri : |D'| ≤
          |1 * Real.exp (1 * t) - 1 * Real.exp (-(1 : ℝ) * t)| +
          |2 * Real.exp (2 * t) - 2 * Real.exp (-(2 : ℝ) * t)| +
          |3 * Real.exp (3 * t) - 3 * Real.exp (-(3 : ℝ) * t)| +
          |4 * Real.exp (4 * t) - 4 * Real.exp (-(4 : ℝ) * t)| +
          |5 * Real.exp (5 * t) - 5 * Real.exp (-(5 : ℝ) * t)| +
          |6 * Real.exp (6 * t) - 6 * Real.exp (-(6 : ℝ) * t)| +
          |7 * Real.exp (7 * t) - 7 * Real.exp (-(7 : ℝ) * t)| +
          |8 * Real.exp (8 * t) - 8 * Real.exp (-(8 : ℝ) * t)| := by
        dsimp only [D']
        rw [zero_add]
        linarith [abs_add_le
          (1 * Real.exp (1 * t) - 1 * Real.exp (-(1 : ℝ) * t) +
            (2 * Real.exp (2 * t) - 2 * Real.exp (-(2 : ℝ) * t)) +
            (3 * Real.exp (3 * t) - 3 * Real.exp (-(3 : ℝ) * t)) +
            (4 * Real.exp (4 * t) - 4 * Real.exp (-(4 : ℝ) * t)) +
            (5 * Real.exp (5 * t) - 5 * Real.exp (-(5 : ℝ) * t)) +
            (6 * Real.exp (6 * t) - 6 * Real.exp (-(6 : ℝ) * t)) +
            (7 * Real.exp (7 * t) - 7 * Real.exp (-(7 : ℝ) * t)))
          (8 * Real.exp (8 * t) - 8 * Real.exp (-(8 : ℝ) * t)),
          abs_add_le
          (1 * Real.exp (1 * t) - 1 * Real.exp (-(1 : ℝ) * t) +
            (2 * Real.exp (2 * t) - 2 * Real.exp (-(2 : ℝ) * t)) +
            (3 * Real.exp (3 * t) - 3 * Real.exp (-(3 : ℝ) * t)) +
            (4 * Real.exp (4 * t) - 4 * Real.exp (-(4 : ℝ) * t)) +
            (5 * Real.exp (5 * t) - 5 * Real.exp (-(5 : ℝ) * t)) +
            (6 * Real.exp (6 * t) - 6 * Real.exp (-(6 : ℝ) * t)))
          (7 * Real.exp (7 * t) - 7 * Real.exp (-(7 : ℝ) * t)),
          abs_add_le
          (1 * Real.exp (1 * t) - 1 * Real.exp (-(1 : ℝ) * t) +
            (2 * Real.exp (2 * t) - 2 * Real.exp (-(2 : ℝ) * t)) +
            (3 * Real.exp (3 * t) - 3 * Real.exp (-(3 : ℝ) * t)) +
            (4 * Real.exp (4 * t) - 4 * Real.exp (-(4 : ℝ) * t)) +
            (5 * Real.exp (5 * t) - 5 * Real.exp (-(5 : ℝ) * t)))
          (6 * Real.exp (6 * t) - 6 * Real.exp (-(6 : ℝ) * t)),
          abs_add_le
          (1 * Real.exp (1 * t) - 1 * Real.exp (-(1 : ℝ) * t) +
            (2 * Real.exp (2 * t) - 2 * Real.exp (-(2 : ℝ) * t)) +
            (3 * Real.exp (3 * t) - 3 * Real.exp (-(3 : ℝ) * t)) +
            (4 * Real.exp (4 * t) - 4 * Real.exp (-(4 : ℝ) * t)))
          (5 * Real.exp (5 * t) - 5 * Real.exp (-(5 : ℝ) * t)),
          abs_add_le
          (1 * Real.exp (1 * t) - 1 * Real.exp (-(1 : ℝ) * t) +
            (2 * Real.exp (2 * t) - 2 * Real.exp (-(2 : ℝ) * t)) +
            (3 * Real.exp (3 * t) - 3 * Real.exp (-(3 : ℝ) * t)))
          (4 * Real.exp (4 * t) - 4 * Real.exp (-(4 : ℝ) * t)),
          abs_add_le
          (1 * Real.exp (1 * t) - 1 * Real.exp (-(1 : ℝ) * t) +
            (2 * Real.exp (2 * t) - 2 * Real.exp (-(2 : ℝ) * t)))
          (3 * Real.exp (3 * t) - 3 * Real.exp (-(3 : ℝ) * t)),
          abs_add_le
          (1 * Real.exp (1 * t) - 1 * Real.exp (-(1 : ℝ) * t))
          (2 * Real.exp (2 * t) - 2 * Real.exp (-(2 : ℝ) * t))]
      unfold geomCosh8
      linarith
    have hdh : HasDerivAt h (-D' / geomCosh8 t ^ 2) t :=
      (hd_geom.inv (geomCosh8_pos t).ne').congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ smoothExpDiffRatio_17_8_eq s)
    have hg_pos := geomCosh8_pos t
    rw [hdh.deriv, abs_div, abs_neg, abs_of_pos (sq_pos_of_pos hg_pos)]
    calc |D'| / geomCosh8 t ^ 2
        ≤ (8 * geomCosh8 t) / geomCosh8 t ^ 2 := by gcongr
      _ = 8 / geomCosh8 t := by field_simp [hg_pos.ne']
      _ ≤ 8 / (4 * Real.exp (5 * |t|)) := by
          gcongr; exact four_mul_exp_five_le_geomCosh8 t
      _ = 2 * Real.exp (-(5 * |t|)) := by
          rw [Real.exp_neg]
          field_simp
          ring
  have hmem_h : MemLp (fun t ↦ (h t : ℂ)) 2 volume :=
    memLp_smoothExpDiffRatio (by norm_num) (by norm_num) (by norm_num)
  have hmem_dh : MemLp (fun t ↦ ((deriv h t : ℝ) : ℂ)) 2 volume :=
    memLp_deriv_smoothExpDiffRatio (by norm_num) (by norm_num) (by norm_num)
  have hexp_int : Integrable (fun t : ℝ ↦ Real.exp (-(10 * |t|))) volume :=
    TauCeti.integrable_exp_neg_mul_abs (by norm_num : (0 : ℝ) < 10)
  have hexp_val : ∫ t : ℝ, Real.exp (-(10 * |t|)) = 1 / 5 := by
    rw [TauCeti.integral_exp_neg_mul_abs (by norm_num : (0 : ℝ) < 10)]
    norm_num
  have hl2_h : l2Norm (fun t ↦ (h t : ℂ)) < 1 / 8 := by
    have hsq : l2Norm (fun t ↦ (h t : ℂ)) ^ 2 ≤ 1 / 80 := by
      rw [l2Norm_sq_eq_integral_norm_sq hmem_h]
      calc ∫ t : ℝ, ‖(h t : ℂ)‖ ^ 2
          ≤ ∫ t : ℝ, (1 / 16 : ℝ) * Real.exp (-(10 * |t|)) := by
            refine integral_mono (hmem_h.integrable_norm_pow two_ne_zero)
              (hexp_int.const_mul _) fun t ↦ ?_
            rw [Complex.norm_real, Real.norm_eq_abs]
            refine (pow_le_pow_left₀ (abs_nonneg _) (hh_bound t) 2).trans_eq ?_
            rw [mul_pow, ← Real.exp_nat_mul]; norm_num; ring_nf
        _ = (1 / 16 : ℝ) * ∫ t : ℝ, Real.exp (-(10 * |t|)) := integral_const_mul _ _
        _ = 1 / 80 := by rw [hexp_val]; norm_num
    nlinarith [l2Norm_nonneg (fun t ↦ (h t : ℂ))]
  have hl2_dh : l2Norm (fun t ↦ ((deriv h t : ℝ) : ℂ)) < 1 := by
    have hsq : l2Norm (fun t ↦ ((deriv h t : ℝ) : ℂ)) ^ 2 ≤ 4 / 5 := by
      rw [l2Norm_sq_eq_integral_norm_sq hmem_dh]
      calc ∫ t : ℝ, ‖((deriv h t : ℝ) : ℂ)‖ ^ 2
          ≤ ∫ t : ℝ, (4 : ℝ) * Real.exp (-(10 * |t|)) := by
            refine integral_mono (hmem_dh.integrable_norm_pow two_ne_zero)
              (hexp_int.const_mul _) fun t ↦ ?_
            rw [Complex.norm_real, Real.norm_eq_abs]
            refine (pow_le_pow_left₀ (abs_nonneg _) (hdh_bound t) 2).trans_eq ?_
            rw [mul_pow, ← Real.exp_nat_mul]; norm_num; ring_nf
        _ = (4 : ℝ) * ∫ t : ℝ, Real.exp (-(10 * |t|)) := integral_const_mul _ _
        _ = 4 / 5 := by rw [hexp_val]; norm_num
    nlinarith [l2Norm_nonneg (fun t ↦ ((deriv h t : ℝ) : ℂ))]
  have hle8 : realFourierBoundInf h ≤ fourierBoundTerm
      (fun t ↦ (h t : ℂ)) (fun t ↦ ((deriv h t : ℝ) : ℂ)) 8 := by
    rw [realFourierBoundInf_def]
    exact fourierBoundInf_le_of_pos (by norm_num : (0 : ℝ) < 8)
  refine hle8.trans_lt ?_
  rw [fourierBoundTerm_def,
    show (2 : ℝ) * 8 = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
    show (2 : ℝ) / 8 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  linarith

/-- Premise-faithful Hermitian counterexample refuting Theorem 3 (`\label{thm:11lma}`, line 1063 of
`paraDTI_v2.tex`) when $\mathcal{A}, \mathcal{B}$ are merely Hermitian rather than positive
definite, using pure positive-integer powers $m = 17, \omega = 8$ ($m - \omega = 9 \in \mathbb{N}$,
$\omega = 8 \in \mathbb{N}$): on $1 \times 1$ Hermitian tensors $\mathcal{A} \equiv I$,
$\mathcal{B} \equiv -I$, $\mathcal{X} = I$ with $\theta = 2$, both the deterministic inequality (for
both repaired $(9, 8)$ and literal $(17, 8)$ exponents) and the Markov tail probability inequality
fail strictly (`realFourierBoundInf (thm3_heinz_kernel 17 8) < 1`). -/
theorem erratum_thm3_hermitian_counterexample :
    let I : Fin 1 → ℕ := fun _ ↦ 1
    let P : Measure Unit := Measure.count
    let A : Unit → SquareTensor 1 I := fun _ ↦ 1
    let B : Unit → SquareTensor 1 I := fun _ ↦ -1
    let X : SquareTensor 1 I := 1
    let m : ℕ := 17
    let ω : ℝ := 8
    let θ : ℝ := 2
    IsProbabilityMeasure P ∧
      (∀ ω', (A ω').IsHermitian) ∧ (∀ ω', (B ω').IsHermitian) ∧
      0 < ω ∧ ω < (m : ℝ) ∧ 0 < θ ∧
      realFourierBoundInf (thm3_heinz_kernel m ω) < 1 ∧
      (dimProd 1 I : ℝ) ^ 2 * realFourierBoundInf (thm3_heinz_kernel m ω) *
          ‖einsteinProd (A () ^ m) X - einsteinProd X (B () ^ m)‖ <
        ‖einsteinProd (einsteinProd (A () ^ 9) X) (B () ^ 8) -
          einsteinProd (einsteinProd (A () ^ 8) X) (B () ^ 9)‖ ∧
      (dimProd 1 I : ℝ) ^ 2 * realFourierBoundInf (thm3_heinz_kernel m ω) *
          ‖einsteinProd (A () ^ m) X - einsteinProd X (B () ^ m)‖ <
        ‖einsteinProd (einsteinProd (A () ^ 17) X) (B () ^ 8) -
          einsteinProd (einsteinProd (A () ^ 8) X) (B () ^ 17)‖ ∧
      ((dimProd 1 I : ℝ) ^ 2 / θ) * realFourierBoundInf (thm3_heinz_kernel m ω) *
          ∫ ω', ‖einsteinProd (A ω' ^ m) X - einsteinProd X (B ω' ^ m)‖ ∂P <
        P.real {ω' | θ ≤ ‖einsteinProd (einsteinProd (A ω' ^ 9) X) (B ω' ^ 8) -
          einsteinProd (einsteinProd (A ω' ^ 8) X) (B ω' ^ 9)‖} := by
  intro I P A B X m ω θ
  have hP : IsProbabilityMeasure P := isProbabilityMeasure_count_unit
  have hA : ∀ ω', (A ω').IsHermitian := fun _ ↦ Matrix.isHermitian_one
  have hB : ∀ ω', (B ω').IsHermitian := fun _ ↦ Matrix.isHermitian_one.neg
  have hfb : realFourierBoundInf (thm3_heinz_kernel m ω) < 1 :=
    realFourierBoundInf_thm3_17_8_lt_one
  have hnorm_rhs : ‖einsteinProd (A () ^ m) X - einsteinProd X (B () ^ m)‖ = 2 := by
    rw [norm_1x1]
    simp only [A, B, X, m, (by decide : Odd 17).neg_one_pow, one_pow, einsteinProd_def, mul_one,
      one_mul, sub_neg_eq_add, Matrix.add_apply, Matrix.one_apply_eq]
    norm_num
  have hnorm_lhs9 : ‖einsteinProd (einsteinProd (A () ^ 9) X) (B () ^ 8) -
      einsteinProd (einsteinProd (A () ^ 8) X) (B () ^ 9)‖ = 2 := by
    rw [norm_1x1]
    simp only [A, B, X, (by decide : Even 8).neg_one_pow, (by decide : Odd 9).neg_one_pow, one_pow,
      einsteinProd_def, mul_one, mul_neg, sub_neg_eq_add, Matrix.add_apply, Matrix.one_apply_eq]
    norm_num
  have hnorm_lhs17 : ‖einsteinProd (einsteinProd (A () ^ 17) X) (B () ^ 8) -
      einsteinProd (einsteinProd (A () ^ 8) X) (B () ^ 17)‖ = 2 := by
    rw [norm_1x1]
    simp only [A, B, X, (by decide : Even 8).neg_one_pow, (by decide : Odd 17).neg_one_pow, one_pow,
      einsteinProd_def, mul_one, mul_neg, sub_neg_eq_add, Matrix.add_apply, Matrix.one_apply_eq]
    norm_num
  have hprob : P.real {ω' | θ ≤ ‖einsteinProd (einsteinProd (A ω' ^ 9) X) (B ω' ^ 8) -
      einsteinProd (einsteinProd (A ω' ^ 8) X) (B ω' ^ 9)‖} = 1 :=
    count_unit_real_eq_one (by change (2 : ℝ) ≤ _; rw [hnorm_lhs9])
  have hint_val : ∫ ω', ‖einsteinProd (A ω' ^ m) X - einsteinProd X (B ω' ^ m)‖ ∂P = 2 := by
    have hconst : (fun ω' : Unit ↦ ‖einsteinProd (A ω' ^ m) X - einsteinProd X (B ω' ^ m)‖) =
        fun _ ↦ (2 : ℝ) := funext fun _ ↦ hnorm_rhs
    rw [hconst, integral_count_unit_const]
  refine ⟨hP, hA, hB, by norm_num [ω], by norm_num [ω, m], by norm_num [θ], hfb, ?_, ?_, ?_⟩
  · rw [show dimProd 1 I = 1 from dimProd_1x1, hnorm_rhs, hnorm_lhs9]; norm_num; linarith
  · rw [show dimProd 1 I = 1 from dimProd_1x1, hnorm_rhs, hnorm_lhs17]; norm_num; linarith
  · rw [show dimProd 1 I = 1 from dimProd_1x1, hint_val, hprob]; dsimp only [θ]; linarith

/-- Premise-faithful Hermitian counterexample refuting Corollary 4 (`\label{cor:11lma}`, line 1124
of `paraDTI_v2.tex`) when $\mathcal{A}, \mathcal{B}$ are merely Hermitian rather than positive
definite, on $1 \times 1$ Hermitian tensors $\mathcal{A} \equiv I$, $\mathcal{B} \equiv -I$,
$\mathcal{X} = I$: (1) at $m = 1, \omega = 1/2$, $\mathcal{B}$ admits no Hermitian square root;
(2) unitary normal square roots $\mathcal{S}_{\mathcal{A}} = I, \mathcal{S}_{\mathcal{B}} = i I$
exist, and for *every* pair of algebraic square roots $\mathcal{S}_{\mathcal{A}}^2 = \mathcal{A}$,
$\mathcal{S}_{\mathcal{B}}^2 = \mathcal{B}$, both the deterministic inequality and the tail
probability bound at $\theta = 2$ fail ($0 < 2$ and $0 < 1$); and (3) for literal printed integer
exponents $(m, \omega) = (3, 1)$, the deterministic inequality also fails ($0 < 2$). -/
theorem erratum_cor4_hermitian_counterexample :
    let I : Fin 1 → ℕ := fun _ ↦ 1
    let P : Measure Unit := Measure.count
    let A : Unit → SquareTensor 1 I := fun _ ↦ 1
    let B : Unit → SquareTensor 1 I := fun _ ↦ -1
    let X : SquareTensor 1 I := 1
    let m : ℕ := 1
    let ω : ℝ := 1 / 2
    let θ : ℝ := 2
    IsProbabilityMeasure P ∧
      (∀ ω', (A ω').IsHermitian) ∧ (∀ ω', (B ω').IsHermitian) ∧
      0 < ω ∧ ω < (m : ℝ) ∧ 0 < θ ∧
      (¬ ∃ S : SquareTensor 1 I, S.IsHermitian ∧ einsteinProd S S = B ()) ∧
      (∃ SA SB : SquareTensor 1 I,
        einsteinProd SA SA = A () ∧ einsteinProd SB SB = B () ∧
        einsteinProd SAᴴ SA = 1 ∧ einsteinProd SBᴴ SB = 1) ∧
      (∀ SA SB : SquareTensor 1 I,
        einsteinProd SA SA = A () → einsteinProd SB SB = B () →
        (dimProd 1 I : ℝ) ^ 2 * realFourierBoundInf (cor4_heinz_sum_kernel m ω) *
            ‖einsteinProd (A () ^ m) X + einsteinProd X (B () ^ m)‖ <
          ‖einsteinProd (einsteinProd SA X) SB + einsteinProd (einsteinProd SA X) SB‖) ∧
      (∀ SA SB : Unit → SquareTensor 1 I,
        (∀ ω', einsteinProd (SA ω') (SA ω') = A ω') →
        (∀ ω', einsteinProd (SB ω') (SB ω') = B ω') →
        ((dimProd 1 I : ℝ) ^ 2 / θ) * realFourierBoundInf (cor4_heinz_sum_kernel m ω) *
            ∫ ω', ‖einsteinProd (A ω' ^ m) X + einsteinProd X (B ω' ^ m)‖ ∂P <
          P.real {ω' | θ ≤ ‖einsteinProd (einsteinProd (SA ω') X) (SB ω') +
            einsteinProd (einsteinProd (SA ω') X) (SB ω')‖}) ∧
      ((dimProd 1 I : ℝ) ^ 2 * realFourierBoundInf (cor4_heinz_sum_kernel 3 1) *
          ‖einsteinProd (A () ^ 3) X + einsteinProd X (B () ^ 3)‖ <
        ‖einsteinProd (einsteinProd (A () ^ 3) X) (B () ^ 1) +
          einsteinProd (einsteinProd (A () ^ 1) X) (B () ^ 3)‖) := by
  intro I P A B X m ω θ
  have hP : IsProbabilityMeasure P := isProbabilityMeasure_count_unit
  have hA : ∀ ω', (A ω').IsHermitian := fun _ ↦ Matrix.isHermitian_one
  have hB : ∀ ω', (B ω').IsHermitian := fun _ ↦ Matrix.isHermitian_one.neg
  have hmul : ∀ M N : SquareTensor 1 I, einsteinProd M N idx0 idx0 = M idx0 idx0 * N idx0 idx0 :=
    fun M N ↦ by rw [einsteinProd_def, Matrix.mul_apply, Fintype.sum_unique]; rfl
  have hrhs0 : ∀ ω' : Unit, einsteinProd (A ω' ^ m) X + einsteinProd X (B ω' ^ m) = 0 := fun _ ↦ by
    simp [A, B, X, m, einsteinProd_def]
  have hnorm_sq : ∀ (SA SB : SquareTensor 1 I),
      einsteinProd SA SA = A () → einsteinProd SB SB = B () →
      ‖einsteinProd (einsteinProd SA X) SB + einsteinProd (einsteinProd SA X) SB‖ = 2 :=
    fun SA SB hSA hSB ↦ by
      have hSA_entry : SA idx0 idx0 * SA idx0 idx0 = 1 := by
        have h0 := congr_fun (congr_fun hSA idx0) idx0
        rw [hmul] at h0; simpa [A] using h0
      have hSB_entry : SB idx0 idx0 * SB idx0 idx0 = -1 := by
        have h0 := congr_fun (congr_fun hSB idx0) idx0
        rw [hmul] at h0; simpa [B] using h0
      have hSA_norm : ‖SA idx0 idx0‖ = 1 := by
        have hsq : ‖SA idx0 idx0‖ ^ 2 = 1 := by rw [sq, ← norm_mul, hSA_entry, norm_one]
        nlinarith [norm_nonneg (SA idx0 idx0)]
      have hSB_norm : ‖SB idx0 idx0‖ = 1 := by
        have hsq : ‖SB idx0 idx0‖ ^ 2 = 1 := by rw [sq, ← norm_mul, hSB_entry, norm_neg, norm_one]
        nlinarith [norm_nonneg (SB idx0 idx0)]
      rw [norm_1x1]
      have hentry : (einsteinProd (einsteinProd SA X) SB +
          einsteinProd (einsteinProd SA X) SB) idx0 idx0 =
          (2 : ℂ) * SA idx0 idx0 * SB idx0 idx0 := by
        rw [Matrix.add_apply, hmul, hmul, show X idx0 idx0 = 1 from rfl, mul_one]
        ring
      rw [hentry, norm_mul, norm_mul, Complex.norm_ofNat, hSA_norm, hSB_norm, mul_one, mul_one]
  refine ⟨hP, hA, hB, by norm_num [ω], by norm_num [ω, m], by norm_num [θ], ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨S, hSH, hS2⟩
    have hdiag : star (S idx0 idx0) = S idx0 idx0 := by
      have := congr_fun (congr_fun hSH.eq idx0) idx0
      simpa [Matrix.conjTranspose_apply] using this
    have hsq := congr_fun (congr_fun hS2 idx0) idx0
    rw [hmul] at hsq
    have hB0 : B () idx0 idx0 = -1 := by simp [B]
    rw [hB0] at hsq
    have him : (S idx0 idx0).im = 0 := Complex.conj_eq_iff_im.mp hdiag
    have hre : (S idx0 idx0 * S idx0 idx0).re = (-1 : ℂ).re := congr_arg Complex.re hsq
    simp only [Complex.mul_re, him, mul_zero, sub_zero] at hre
    nlinarith [show (-1 : ℂ).re = -1 by norm_num]
  · refine ⟨1, Complex.I • 1, ?_, ?_, ?_, ?_⟩
    · simp [A, einsteinProd_def]
    · simp [B, einsteinProd_def, smul_smul, Complex.I_mul_I]
    · simp [einsteinProd_def]
    · simp [einsteinProd_def, conjTranspose_smul, smul_smul, Complex.I_mul_I]
  · intro SA SB hSA hSB
    rw [hrhs0 (), norm_zero, mul_zero, hnorm_sq SA SB hSA hSB]
    norm_num
  · intro SA SB hSA hSB
    have hint0 : ∫ ω', ‖einsteinProd (A ω' ^ m) X + einsteinProd X (B ω' ^ m)‖ ∂P = 0 := by
      simp_rw [hrhs0, norm_zero, integral_zero]
    have hprob : P.real {ω' | θ ≤ ‖einsteinProd (einsteinProd (SA ω') X) (SB ω') +
        einsteinProd (einsteinProd (SA ω') X) (SB ω')‖} = 1 :=
      count_unit_real_eq_one
        (by change (2 : ℝ) ≤ _; rw [hnorm_sq (SA ()) (SB ()) (hSA ()) (hSB ())])
    rw [hint0, mul_zero, hprob]
    exact zero_lt_one
  · have hrhs3 : einsteinProd (A () ^ 3) X + einsteinProd X (B () ^ 3) = 0 := by
      simp [A, B, X, (by decide : Odd 3).neg_one_pow, einsteinProd_def]
    have hlhs3 : ‖einsteinProd (einsteinProd (A () ^ 3) X) (B () ^ 1) +
        einsteinProd (einsteinProd (A () ^ 1) X) (B () ^ 3)‖ = 2 := by
      rw [norm_1x1]
      simp only [A, B, X, (by decide : Odd 3).neg_one_pow, pow_one, one_pow, einsteinProd_def,
        mul_one, mul_neg, Matrix.add_apply, Matrix.neg_apply, Matrix.one_apply_eq]
      norm_num
    rw [hrhs3, norm_zero, mul_zero, hlhs3]
    norm_num

/-- Premise-faithful Hermitian counterexample refuting Theorem 6 (`\label{thm:17lma}`, line 1309 of
`paraDTI_v2.tex`) when $\mathcal{A}, \mathcal{B}$ are merely Hermitian rather than positive
definite, using positive-integer exponents $m = 4, n = 4, \alpha = 1/2, \beta = 0$
($m(1+\alpha)/2 = 3$, $n(1-\alpha)/2 = 1$, $m(1-\beta)/2 = 2$, $n(1+\beta)/2 = 2$) on $1 \times 1$
Hermitian tensors $\mathcal{A} \equiv I$, $\mathcal{B} \equiv -I$, $\mathcal{X} = I$:
$\mathcal{A}^4 \mathcal{X} - \mathcal{X} \mathcal{B}^4 = 0$ while
$\|\mathcal{A}^3 \mathcal{X} \mathcal{B}^1 - \mathcal{A}^2 \mathcal{X} \mathcal{B}^2\| = 2$,
refuting both the deterministic bound ($0 < 2$) and the tail bound at $\theta = 2$ ($0 < 1$). -/
theorem erratum_thm6_hermitian_counterexample :
    let I : Fin 1 → ℕ := fun _ ↦ 1
    let P : Measure Unit := Measure.count
    let A : Unit → SquareTensor 1 I := fun _ ↦ 1
    let B : Unit → SquareTensor 1 I := fun _ ↦ -1
    let X : SquareTensor 1 I := 1
    let m : ℕ := 4
    let n : ℕ := 4
    let α : ℝ := 1 / 2
    let β : ℝ := 0
    let θ : ℝ := 2
    IsProbabilityMeasure P ∧
      (∀ ω', (A ω').IsHermitian) ∧ (∀ ω', (B ω').IsHermitian) ∧
      0 < m ∧ 0 < n ∧ 0 ≤ α ∧ α < 1 ∧ 0 ≤ β ∧ β < 1 ∧ 0 < θ ∧
      ((m : ℝ) * (1 + α) / 2 = 3 ∧ (n : ℝ) * (1 - α) / 2 = 1 ∧
        (m : ℝ) * (1 - β) / 2 = 2 ∧ (n : ℝ) * (1 + β) / 2 = 2) ∧
      (dimProd 1 I : ℝ) ^ 2 * realFourierBoundInf (thm6_general_diff_kernel α β) *
          ‖einsteinProd (A () ^ m) X - einsteinProd X (B () ^ n)‖ <
        ‖einsteinProd (einsteinProd (A () ^ 3) X) (B () ^ 1) -
          einsteinProd (einsteinProd (A () ^ 2) X) (B () ^ 2)‖ ∧
      ((dimProd 1 I : ℝ) ^ 2 / θ) * realFourierBoundInf (thm6_general_diff_kernel α β) *
          ∫ ω', ‖einsteinProd (A ω' ^ m) X - einsteinProd X (B ω' ^ n)‖ ∂P <
        P.real {ω' | θ ≤ ‖einsteinProd (einsteinProd (A ω' ^ 3) X) (B ω' ^ 1) -
          einsteinProd (einsteinProd (A ω' ^ 2) X) (B ω' ^ 2)‖} := by
  intro I P A B X m n α β θ
  have hP : IsProbabilityMeasure P := isProbabilityMeasure_count_unit
  have hA : ∀ ω', (A ω').IsHermitian := fun _ ↦ Matrix.isHermitian_one
  have hB : ∀ ω', (B ω').IsHermitian := fun _ ↦ Matrix.isHermitian_one.neg
  have hrhs0 : ∀ ω' : Unit, einsteinProd (A ω' ^ m) X - einsteinProd X (B ω' ^ n) = 0 := fun _ ↦ by
    simp [A, B, X, m, n, (by decide : Even 4).neg_one_pow, einsteinProd_def]
  have hlhs : ∀ ω' : Unit, ‖einsteinProd (einsteinProd (A ω' ^ 3) X) (B ω' ^ 1) -
      einsteinProd (einsteinProd (A ω' ^ 2) X) (B ω' ^ 2)‖ = 2 := fun _ ↦ by
    rw [norm_1x1]
    simp only [A, B, X, (by decide : Even 2).neg_one_pow, pow_one, one_pow, einsteinProd_def,
      mul_one, mul_neg, Matrix.sub_apply, Matrix.neg_apply, Matrix.one_apply_eq]
    norm_num
  refine ⟨hP, hA, hB, by decide, by decide, by norm_num [α], by norm_num [α],
    by norm_num [β], by norm_num [β], by norm_num [θ], by norm_num [m, n, α, β], ?_, ?_⟩
  · rw [hrhs0 (), norm_zero, mul_zero, hlhs ()]; norm_num
  · have hint0 : ∫ ω', ‖einsteinProd (A ω' ^ m) X - einsteinProd X (B ω' ^ n)‖ ∂P = 0 := by
      simp_rw [hrhs0, norm_zero, integral_zero]
    have hprob : P.real {ω' | θ ≤ ‖einsteinProd (einsteinProd (A ω' ^ 3) X) (B ω' ^ 1) -
        einsteinProd (einsteinProd (A ω' ^ 2) X) (B ω' ^ 2)‖} = 1 :=
      count_unit_real_eq_one (by change (2 : ℝ) ≤ _; rw [hlhs ()])
    rw [hint0, mul_zero, hprob]; exact zero_lt_one

/-- Premise-faithful Hermitian counterexample refuting Corollary 5 (`\label{cor:17lma}`, line 1367
of `paraDTI_v2.tex`) when $\mathcal{A}, \mathcal{B}$ are merely Hermitian rather than positive
definite, using positive-integer exponents $m = 10, n = 5, \alpha = 1/5, \beta = 3/5$
($m(1+\alpha)/2 = 6$, $n(1-\alpha)/2 = 2$, $m(1-\beta)/2 = 2$, $n(1+\beta)/2 = 4$) on $1 \times 1$
Hermitian tensors $\mathcal{A} \equiv I$, $\mathcal{B} \equiv -I$, $\mathcal{X} = I$:
$\mathcal{A}^{10} \mathcal{X} + \mathcal{X} \mathcal{B}^5 = 0$ while
$\|\mathcal{A}^6 \mathcal{X} \mathcal{B}^2 + \mathcal{A}^2 \mathcal{X} \mathcal{B}^4\| = 2$,
refuting both the deterministic bound ($0 < 2$) and the tail bound at $\theta = 2$ ($0 < 1$). -/
theorem erratum_cor5_hermitian_counterexample :
    let I : Fin 1 → ℕ := fun _ ↦ 1
    let P : Measure Unit := Measure.count
    let A : Unit → SquareTensor 1 I := fun _ ↦ 1
    let B : Unit → SquareTensor 1 I := fun _ ↦ -1
    let X : SquareTensor 1 I := 1
    let m : ℕ := 10
    let n : ℕ := 5
    let α : ℝ := 1 / 5
    let β : ℝ := 3 / 5
    let θ : ℝ := 2
    IsProbabilityMeasure P ∧
      (∀ ω', (A ω').IsHermitian) ∧ (∀ ω', (B ω').IsHermitian) ∧
      0 < m ∧ 0 < n ∧ 0 ≤ α ∧ α < 1 ∧ 0 ≤ β ∧ β < 1 ∧ 0 < θ ∧
      ((m : ℝ) * (1 + α) / 2 = 6 ∧ (n : ℝ) * (1 - α) / 2 = 2 ∧
        (m : ℝ) * (1 - β) / 2 = 2 ∧ (n : ℝ) * (1 + β) / 2 = 4) ∧
      (dimProd 1 I : ℝ) ^ 2 * realFourierBoundInf (cor5_general_sum_kernel α β) *
          ‖einsteinProd (A () ^ m) X + einsteinProd X (B () ^ n)‖ <
        ‖einsteinProd (einsteinProd (A () ^ 6) X) (B () ^ 2) +
          einsteinProd (einsteinProd (A () ^ 2) X) (B () ^ 4)‖ ∧
      ((dimProd 1 I : ℝ) ^ 2 / θ) * realFourierBoundInf (cor5_general_sum_kernel α β) *
          ∫ ω', ‖einsteinProd (A ω' ^ m) X + einsteinProd X (B ω' ^ n)‖ ∂P <
        P.real {ω' | θ ≤ ‖einsteinProd (einsteinProd (A ω' ^ 6) X) (B ω' ^ 2) +
          einsteinProd (einsteinProd (A ω' ^ 2) X) (B ω' ^ 4)‖} := by
  intro I P A B X m n α β θ
  have hP : IsProbabilityMeasure P := isProbabilityMeasure_count_unit
  have hA : ∀ ω', (A ω').IsHermitian := fun _ ↦ Matrix.isHermitian_one
  have hB : ∀ ω', (B ω').IsHermitian := fun _ ↦ Matrix.isHermitian_one.neg
  have hrhs0 : ∀ ω' : Unit, einsteinProd (A ω' ^ m) X + einsteinProd X (B ω' ^ n) = 0 := fun _ ↦ by
    simp [A, B, X, m, n, (by decide : Odd 5).neg_one_pow, einsteinProd_def]
  have hlhs : ∀ ω' : Unit, ‖einsteinProd (einsteinProd (A ω' ^ 6) X) (B ω' ^ 2) +
      einsteinProd (einsteinProd (A ω' ^ 2) X) (B ω' ^ 4)‖ = 2 := fun _ ↦ by
    rw [norm_1x1]
    simp only [A, B, X, (by decide : Even 2).neg_one_pow, (by decide : Even 4).neg_one_pow,
      one_pow, einsteinProd_def, mul_one, Matrix.add_apply, Matrix.one_apply_eq]
    norm_num
  refine ⟨hP, hA, hB, by decide, by decide, by norm_num [α], by norm_num [α],
    by norm_num [β], by norm_num [β], by norm_num [θ], by norm_num [m, n, α, β], ?_, ?_⟩
  · rw [hrhs0 (), norm_zero, mul_zero, hlhs ()]; norm_num
  · have hint0 : ∫ ω', ‖einsteinProd (A ω' ^ m) X + einsteinProd X (B ω' ^ n)‖ ∂P = 0 := by
      simp_rw [hrhs0, norm_zero, integral_zero]
    have hprob : P.real {ω' | θ ≤ ‖einsteinProd (einsteinProd (A ω' ^ 6) X) (B ω' ^ 2) +
        einsteinProd (einsteinProd (A ω' ^ 2) X) (B ω' ^ 4)‖} = 1 :=
      count_unit_real_eq_one (by change (2 : ℝ) ≤ _; rw [hlhs ()])
    rw [hint0, mul_zero, hprob]; exact zero_lt_one

end HermitianCounterexamples

end Papers.arxiv_2205_03523
