module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luana L. Silva Ribeiro, Alagacone Sri
   Ranga, Yen Chi Lun, "Complementary Romanovski-Routh polynomials and their zeros",
   arXiv:2212.02260, https://arxiv.org/abs/2212.02260. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.UnitCircle
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Papers.arxiv_2212_02260.Defs
public import Papers.arxiv_2212_02260.OpucRealization

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Topology.Algebra.Polynomial

/-!
# Complementary Romanovski–Routh Polynomials: Theorem 3.4 Orthogonality

This module formalizes Theorem 3.4 and Eq. (3.7) of Ribeiro, Sri Ranga,
and Lun (`arXiv:2212.02260v3`, Section 3):

1. **CRR OPUC and Cayley pullback measures**: unimodular phase sequence `crrTau`, repaired
   Verblunsky coefficients `crrVerblunskyBeta` / `crrVerblunskyAlpha`, normalization constants
   `crrGamma`, unit-circle measure `crrOpucMeasure` (with zero atom at `z = 1`), Cayley maps
   `cayleyToCircle` / `circleToReal`, and real-line measure `crrLineMeasure`.
2. **Rational orthogonality and associated-polynomial integral**: auxiliary circle polynomials
   `crrRPoly`, full proof of Theorem 3.4 rational orthogonality `crr_rational_orthogonality`,
   divided-difference integral `crrAssocIntegral`, and repaired Eq. (3.7)
   `crrAssocIntegral_eq_assocCrrPoly_pred`.
3. **Source discrepancy counterexamples**: `printedCrrVerblunskyBeta`,
   `erratum1_verblunskyBeta_counterexample`, `erratum2_associated_eq_counterexample_zero`, and
   `erratum2_associated_eq_counterexample_one`.

## Main declarations

* `crrTau`, `norm_crrTau`, `crrVerblunskyBeta`, `crrVerblunskyBeta_def`, `crrVerblunskyAlpha`,
  `crrVerblunskyAlpha_def`, `crrGamma`, `crrOpucMeasure`, `crrOpucMeasure_spec`,
  `crrOpucMeasure_singleton_one_eq_zero`.
* `cayleyToCircle`, `circleToReal`, `crrLineMeasure`, `crrLineMeasure_def`,
  `isProbabilityMeasure_crrLineMeasure`, `map_cayleyToCircle_crrLineMeasure`.
* `crrRPoly`, `crrRPoly_monic`, `degree_crrRPoly`, `circlePolyInner_crrRPoly_one`,
  `eval_crrRPoly_cayleyToCircle`, `crr_rational_orthogonality`.
* `crrAssocDivDiff`, `crrAssocIntegral`, `crrAssocIntegral_def`, `crrAssocIntegral_zero`,
  `crrAssocIntegral_one`, `crrAssocIntegral_eq_assocCrrPoly_pred`.
* `printedCrrVerblunskyBeta`, `printedCrrVerblunskyBeta_def`,
  `erratum1_verblunskyBeta_counterexample`, `erratum2_associated_eq_counterexample_zero`,
  `erratum2_associated_eq_counterexample_one`.

## Source correspondence

* `OnZerosOfRomanovski_correcao_DEPOIS.tex` (`arXiv:2212.02260v3`):
  - Section 3, Theorem 3.4 (L590–612): `crrTau`, `crrVerblunskyBeta`, `crrGamma`,
    `crrOpucMeasure`, `crrLineMeasure`, `crr_rational_orthogonality`.
  - Section 3, Eq. (3.7) (`\label{associated}`, L608–610): `crrAssocDivDiff`,
    `crrAssocIntegral`, `crrAssocIntegral_eq_assocCrrPoly_pred`.

## Formalization Notes

* In `arXiv:2212.02260v3` (Section 3, Theorem 3.4, L594), the printed formula for
  $\beta_{n-1}^{(b; k)}$ omits the factor of `2` multiplying $M_n^{(\lambda; k)}$; see
  `erratum1_verblunskyBeta_counterexample` and repaired `crrVerblunskyBeta`.
* In `arXiv:2212.02260v3` (Section 3, Eq. (3.7), L608–610), the printed
  left-hand side writes $\mathcal{P}_n^{(k+1)}(b; x)$ rather than $\mathcal{P}_{n-1}^{(k+1)}(b; x)$
  for $n \ge 1$ (and $0$ at $n = 0$); see `erratum2_associated_eq_counterexample_zero`,
  `erratum2_associated_eq_counterexample_one`, and repaired
  `crrAssocIntegral_eq_assocCrrPoly_pred`.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_02260

open Filter Finset MeasureTheory Metric Polynomial
open scoped ComplexConjugate ENNReal Nat Topology

/-! ### 1. CRR Unit-Circle Measure and Cayley Real-Line Pullback -/

section CrrOpucAndLineMeasure

private lemma hlam_of_hk {k : ℕ} {lam : ℝ} (hk : (k = 0 ∧ 1 / 2 < lam) ∨ (1 ≤ k ∧ 0 < lam)) :
    0 < lam := by rcases hk with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith

private lemma integrable_of_continuous_circle {E : Type*} [NormedAddCommGroup E]
    {f : Circle → E} (hf : Continuous f) (ν : Measure Circle)
    [IsFiniteMeasure ν] : Integrable f ν :=
  have ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall fun z ↦ hC z trivial)

/-- Unimodular phase sequence $\tau_n^{(b; k)}$ in Theorem 3.4: $\tau_0^{(b; k)} = 1$ and
$\tau_{n+1}^{(b; k)} = \tau_n^{(b; k)} \frac{1 - i c_{k+n+1}^{(b)}}{1 + i c_{k+n+1}^{(b)}}$. -/
@[expose] def crrTau (k : ℕ) (lam eta : ℝ) : ℕ → ℂ
  | 0 => 1
  | n + 1 => crrTau k lam eta n * ((1 - Complex.I * (crrCoeffC lam eta (k + n + 1) : ℂ)) /
      (1 + Complex.I * (crrCoeffC lam eta (k + n + 1) : ℂ)))

@[simp, grind =] theorem crrTau_zero (k : ℕ) (lam eta : ℝ) : crrTau k lam eta 0 = 1 := rfl

@[simp, grind =] theorem crrTau_succ (k : ℕ) (lam eta : ℝ) (n : ℕ) :
    crrTau k lam eta (n + 1) = crrTau k lam eta n * ((1 - Complex.I *
      (crrCoeffC lam eta (k + n + 1) : ℂ)) /
        (1 + Complex.I * (crrCoeffC lam eta (k + n + 1) : ℂ))) := rfl

private lemma one_add_I_mul_real_ne_zero (c : ℝ) : (1 : ℂ) + Complex.I * (c : ℂ) ≠ 0 :=
  fun h ↦ by have := congrArg Complex.re h; simp at this

private lemma one_sub_I_mul_real_ne_zero (c : ℝ) : (1 : ℂ) - Complex.I * (c : ℂ) ≠ 0 :=
  fun h ↦ by have := congrArg Complex.re h; simp at this

/-- Every phase $\tau_n^{(b; k)}$ lies on the unit circle (`‖crrTau k lam eta n‖ = 1`). -/
theorem norm_crrTau (k : ℕ) (lam eta : ℝ) (n : ℕ) : ‖crrTau k lam eta n‖ = 1 := by
  induction n with | zero => simp | succ m ih =>
    have hc : starRingEnd ℂ ((1 : ℂ) + Complex.I * (crrCoeffC lam eta (k + m + 1) : ℂ)) =
        (1 : ℂ) - Complex.I * (crrCoeffC lam eta (k + m + 1) : ℂ) := by
      simp [sub_eq_add_neg, mul_comm]
    rw [crrTau_succ, norm_mul, ih, one_mul, norm_div, ← hc, Complex.norm_conj,
      div_self (norm_ne_zero_iff.mpr (one_add_I_mul_real_ne_zero _))]

theorem crrTau_ne_zero (k : ℕ) (lam eta : ℝ) (n : ℕ) :
    crrTau k lam eta n ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_crrTau]; exact one_ne_zero)

theorem star_crrTau_mul_crrTau (k : ℕ) (lam eta : ℝ) (n : ℕ) :
    starRingEnd ℂ (crrTau k lam eta n) * crrTau k lam eta n = 1 := by
  rw [Complex.conj_mul', norm_crrTau]; simp

private lemma normSq_ofReal_add_I_mul_ofReal (a b : ℝ) :
    Complex.normSq ((a : ℂ) + Complex.I * (b : ℂ)) = a ^ 2 + b ^ 2 := by
  simp [Complex.normSq_apply]; ring

/-- Repaired Verblunsky coefficient $\beta_n^{(b; k)}$ (indexed by `n ≥ 0`, corresponding to
$\beta_{n-1}^{(b; k)}$ in Theorem 3.4) with the missing factor of `2` restored in front of
$M_{n+1}^{(\lambda; k)}$. -/
@[expose] def crrVerblunskyBeta (k : ℕ) (lam eta : ℝ) (n : ℕ) : ℂ :=
  (crrTau k lam eta n)⁻¹ * ((1 - 2 * (crrMaxParam k lam (n + 1) : ℂ) -
      Complex.I * (crrCoeffC lam eta (k + n + 1) : ℂ)) /
    (1 - Complex.I * (crrCoeffC lam eta (k + n + 1) : ℂ)))

/-- Definitional unfolding of `crrVerblunskyBeta`. -/
theorem crrVerblunskyBeta_def (k : ℕ) (lam eta : ℝ) (n : ℕ) :
    crrVerblunskyBeta k lam eta n = (crrTau k lam eta n)⁻¹ * ((1 - 2 *
      (crrMaxParam k lam (n + 1) : ℂ) - Complex.I * (crrCoeffC lam eta (k + n + 1) : ℂ)) /
        (1 - Complex.I * (crrCoeffC lam eta (k + n + 1) : ℂ))) := rfl

/-- Constant-term Verblunsky parameter `verblunskyAlpha _ (n + 1) = -conj(β_n^{(b; k)})`. -/
@[expose] def crrVerblunskyAlpha (k : ℕ) (lam eta : ℝ) (n : ℕ) : ℂ :=
  -starRingEnd ℂ (crrVerblunskyBeta k lam eta n)

/-- Definitional unfolding of `crrVerblunskyAlpha`. -/
theorem crrVerblunskyAlpha_def (k : ℕ) (lam eta : ℝ) (n : ℕ) :
    crrVerblunskyAlpha k lam eta n = -starRingEnd ℂ (crrVerblunskyBeta k lam eta n) := rfl

theorem crrVerblunskyAlpha_eq (k : ℕ) (lam eta : ℝ) (n : ℕ) :
    crrVerblunskyAlpha k lam eta n = -crrTau k lam eta n * ((1 - 2 *
      (crrMaxParam k lam (n + 1) : ℂ) + Complex.I * (crrCoeffC lam eta (k + n + 1) : ℂ)) /
        (1 + Complex.I * (crrCoeffC lam eta (k + n + 1) : ℂ))) := by
  have hinv : starRingEnd ℂ (crrTau k lam eta n)⁻¹ = crrTau k lam eta n := by
    rw [map_inv₀]; exact inv_eq_of_mul_eq_one_right (star_crrTau_mul_crrTau k lam eta n)
  rw [crrVerblunskyAlpha, crrVerblunskyBeta_def, map_mul, hinv, map_div₀]
  simp only [map_sub, map_one, map_mul, map_ofNat, Complex.conj_I, Complex.conj_ofReal]; ring

theorem one_sub_norm_crrVerblunskyAlpha_sq (k : ℕ) (lam eta : ℝ) (n : ℕ) :
    1 - ‖crrVerblunskyAlpha k lam eta n‖ ^ 2 =
      4 * crrMaxParam k lam (n + 1) * (1 - crrMaxParam k lam (n + 1)) /
        (1 + crrCoeffC lam eta (k + n + 1) ^ 2) := by
  rw [crrVerblunskyAlpha_eq, norm_mul, norm_neg, norm_crrTau, one_mul, norm_div, div_pow,
    ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.one_re,
    Complex.ofReal_re, Complex.I_re, Complex.sub_im, Complex.add_im, Complex.mul_im,
    Complex.one_im, Complex.ofReal_im, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero,
    zero_add, Complex.re_ofNat, Complex.im_ofNat]
  field_simp [(by positivity : 1 + crrCoeffC lam eta (k + n + 1) ^ 2 ≠ 0)]; ring

theorem norm_crrVerblunskyAlpha_lt_one {k : ℕ} {lam : ℝ}
    (hk : (k = 0 ∧ 1 / 2 < lam) ∨ (1 ≤ k ∧ 0 < lam)) (eta : ℝ) (n : ℕ) :
    ‖crrVerblunskyAlpha k lam eta n‖ < 1 := by
  have hpos : 0 < 1 - ‖crrVerblunskyAlpha k lam eta n‖ ^ 2 := by
    rw [one_sub_norm_crrVerblunskyAlpha_sq]
    exact div_pos (mul_pos (mul_pos four_pos (crrMaxParam_pos hk (Nat.succ_pos _)))
      (sub_pos.mpr (crrMaxParam_lt_one k (hlam_of_hk hk) (Nat.succ_pos _)))) (by positivity)
  exact lt_of_pow_lt_pow_left₀ 2 zero_le_one (by linarith)

/-- Squared-norm normalization constants $\gamma_0^{(b; k)} = 1$,
$\gamma_n^{(b; k)} = (1 - M_n^{(\lambda; k)}) \gamma_{n-1}^{(b; k)}$. -/
@[expose] def crrGamma (k : ℕ) (lam : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => (1 - crrMaxParam k lam (n + 1)) * crrGamma k lam n

@[simp, grind =] theorem crrGamma_zero (k : ℕ) (lam : ℝ) : crrGamma k lam 0 = 1 := rfl

@[simp, grind =] theorem crrGamma_succ (k : ℕ) (lam : ℝ) (n : ℕ) :
    crrGamma k lam (n + 1) = (1 - crrMaxParam k lam (n + 1)) * crrGamma k lam n := rfl

theorem crrGamma_pos (k : ℕ) {lam : ℝ} (hlam : 0 < lam) (n : ℕ) : 0 < crrGamma k lam n := by
  induction n with | zero => simp | succ _ ih =>
    exact mul_pos (sub_pos.mpr (crrMaxParam_lt_one k hlam (Nat.succ_pos _))) ih

theorem crrGamma_eq_prod (k : ℕ) (lam : ℝ) (n : ℕ) :
    crrGamma k lam n = ∏ j ∈ Finset.Ico 1 (n + 1), (1 - crrMaxParam k lam j) := by
  induction n with | zero => simp | succ m ih =>
    rw [crrGamma_succ, ih, Finset.prod_Ico_succ_top (Nat.succ_pos m), mul_comm]

/-- The OPUC probability measure $\nu^{(b; k)}$ on `Circle` realizing the Verblunsky coefficients
`crrVerblunskyAlpha k lam eta`. -/
def crrOpucMeasure (k : ℕ) (lam eta : ℝ) : Measure Circle :=
  if hk : (k = 0 ∧ 1 / 2 < lam) ∨ (1 ≤ k ∧ 0 < lam) then
    Classical.choose (exists_opucMeasure_of_norm_lt_one (norm_crrVerblunskyAlpha_lt_one hk eta))
  else TauCeti.circleDensityMeasure (fun _ ↦ 1)

theorem crrOpucMeasure_spec {k : ℕ} {lam : ℝ}
    (hk : (k = 0 ∧ 1 / 2 < lam) ∨ (1 ≤ k ∧ 0 < lam)) (eta : ℝ) :
    IsProbabilityMeasure (crrOpucMeasure k lam eta) ∧
      (crrOpucMeasure k lam eta).support.Infinite ∧ ∀ n : ℕ,
      verblunskyAlpha (crrOpucMeasure k lam eta) (n + 1) = crrVerblunskyAlpha k lam eta n := by
  simp only [crrOpucMeasure, hk, ↓reduceDIte]
  exact Classical.choose_spec
    (exists_opucMeasure_of_norm_lt_one (norm_crrVerblunskyAlpha_lt_one hk eta))

theorem isProbabilityMeasure_crrOpucMeasure {k : ℕ} {lam : ℝ}
    (hk : (k = 0 ∧ 1 / 2 < lam) ∨ (1 ≤ k ∧ 0 < lam)) (eta : ℝ) :
    IsProbabilityMeasure (crrOpucMeasure k lam eta) := (crrOpucMeasure_spec hk eta).1

theorem infinite_support_crrOpucMeasure {k : ℕ} {lam : ℝ}
    (hk : (k = 0 ∧ 1 / 2 < lam) ∨ (1 ≤ k ∧ 0 < lam)) (eta : ℝ) :
    (crrOpucMeasure k lam eta).support.Infinite := (crrOpucMeasure_spec hk eta).2.1

theorem verblunskyAlpha_crrOpucMeasure {k : ℕ} {lam : ℝ}
    (hk : (k = 0 ∧ 1 / 2 < lam) ∨ (1 ≤ k ∧ 0 < lam)) (eta : ℝ) (n : ℕ) :
    verblunskyAlpha (crrOpucMeasure k lam eta) (n + 1) = crrVerblunskyAlpha k lam eta n :=
  (crrOpucMeasure_spec hk eta).2.2 n

theorem opucNormSq_crrOpucMeasure {k : ℕ} {lam : ℝ}
    (hk : (k = 0 ∧ 1 / 2 < lam) ∨ (1 ≤ k ∧ 0 < lam)) (eta : ℝ) (n : ℕ) :
    opucNormSq (crrOpucMeasure k lam eta) n = ∏ j ∈ Finset.Ico 1 (n + 1),
      (4 * crrMaxParam k lam j * (1 - crrMaxParam k lam j) /
        (1 + crrCoeffC lam eta (k + j) ^ 2)) := by
  have ⟨_, hsupp, hα⟩ := crrOpucMeasure_spec hk eta
  induction n with | zero => simp [opucNormSq_zero] | succ m ih =>
    rw [opucNormSq_succ hsupp m, hα m, one_sub_norm_crrVerblunskyAlpha_sq, ih,
      Finset.prod_Ico_succ_top (Nat.succ_pos m), Nat.add_assoc, mul_comm]

private lemma crr_tau_mul_conj_alpha {k : ℕ} {lam : ℝ}
    (hk : (k = 0 ∧ 1 / 2 < lam) ∨ (1 ≤ k ∧ 0 < lam)) (eta : ℝ) (m : ℕ) :
    crrTau k lam eta m * starRingEnd ℂ (verblunskyAlpha (crrOpucMeasure k lam eta) (m + 1)) =
      -(1 - 2 * (crrMaxParam k lam (m + 1) : ℂ) - Complex.I *
        (crrCoeffC lam eta (k + m + 1) : ℂ)) /
        (1 - Complex.I * (crrCoeffC lam eta (k + m + 1) : ℂ)) := by
  rw [verblunskyAlpha_crrOpucMeasure hk eta m, crrVerblunskyAlpha, map_neg,
    starRingEnd_self_apply, crrVerblunskyBeta_def, mul_neg, ← mul_assoc,
    mul_inv_cancel₀ (crrTau_ne_zero k lam eta m), one_mul, neg_div]

private lemma opucPhi_eval_one_eq_crrTau_mul {k : ℕ} {lam : ℝ}
    (hk : (k = 0 ∧ 1 / 2 < lam) ∨ (1 ≤ k ∧ 0 < lam)) (eta : ℝ) (n : ℕ) :
    (opucPhi (crrOpucMeasure k lam eta) n).eval 1 =
      crrTau k lam eta n * (opucPhiStar (crrOpucMeasure k lam eta) n).eval 1 := by
  let ν := crrOpucMeasure k lam eta; have ⟨_, hsupp, hαs⟩ := crrOpucMeasure_spec hk eta
  induction n with | zero => simp | succ m ih =>
    set cr : ℝ := crrCoeffC lam eta (k + m + 1); have hαc := crr_tau_mul_conj_alpha hk eta m
    rw [opucPhi_succ_eq hsupp m, opucPhiStar_succ_eq hsupp m, crrTau_succ]
    simp only [eval_add, eval_mul, eval_X, eval_C, one_mul, mul_one]
    rw [show (opucPhi ν m).eval 1 = crrTau k lam eta m * (opucPhiStar ν m).eval 1 from ih,
      ← mul_assoc (starRingEnd ℂ _), mul_comm (starRingEnd ℂ _) (crrTau k lam eta m), hαc,
      hαs m, crrVerblunskyAlpha_eq, show crrCoeffC lam eta (k + m + 1) = cr from rfl]
    field_simp [one_add_I_mul_real_ne_zero cr, one_sub_I_mul_real_ne_zero cr]; ring

/-- The CRR unit-circle measure $\nu^{(b; k)}$ has no point mass at $z = 1$:
$\nu^{(b; k)}(\{1\}) = 0$. -/
theorem crrOpucMeasure_singleton_one_eq_zero {k : ℕ} {lam : ℝ}
    (hk : (k = 0 ∧ 1 / 2 < lam) ∨ (1 ≤ k ∧ 0 < lam)) (eta : ℝ) :
    crrOpucMeasure k lam eta {1} = 0 := by
  let ν := crrOpucMeasure k lam eta; have ⟨_, hsupp, hαs⟩ := crrOpucMeasure_spec hk eta
  have hlam := hlam_of_hk hk
  have hratio n : ‖(opucPhi ν n).eval 1‖ ^ 2 / opucNormSq ν n =
      ∏ j ∈ Finset.Ico 1 (n + 1), crrMaxParam k lam j / (1 - crrMaxParam k lam j) := by
    induction n with | zero => simp [ν, opucNormSq_zero] | succ m ih =>
      set cr : ℝ := crrCoeffC lam eta (k + m + 1)
      have hcoeff : crrTau k lam eta m + verblunskyAlpha ν (m + 1) = crrTau k lam eta m *
          (2 * (crrMaxParam k lam (m + 1) : ℂ) / (1 + Complex.I * (cr : ℂ))) := by
        rw [hαs m, crrVerblunskyAlpha_eq, show crrCoeffC lam eta (k + m + 1) = cr from rfl]
        field_simp [one_add_I_mul_real_ne_zero cr]; ring
      have hphi_norm : ‖(opucPhi ν (m + 1)).eval 1‖ ^ 2 =
          (4 * crrMaxParam k lam (m + 1) ^ 2 / (1 + cr ^ 2)) * ‖(opucPhi ν m).eval 1‖ ^ 2 := by
        rw [show (opucPhi ν (m + 1)).eval 1 =
              (crrTau k lam eta m + verblunskyAlpha ν (m + 1)) * (opucPhiStar ν m).eval 1 by
            rw [opucPhi_succ_eq hsupp m]; simp [opucPhi_eval_one_eq_crrTau_mul hk eta m]; ring,
          hcoeff, norm_mul, norm_mul, norm_crrTau, one_mul, mul_pow,
          show ‖(opucPhiStar ν m).eval 1‖ ^ 2 = ‖(opucPhi ν m).eval 1‖ ^ 2 by
            rw [opucPhi_eval_one_eq_crrTau_mul hk eta m, norm_mul, norm_crrTau, one_mul],
          norm_div, div_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
          show (2 : ℂ) * (crrMaxParam k lam (m + 1) : ℂ) =
            ((2 * crrMaxParam k lam (m + 1) : ℝ) : ℂ) by push_cast; ring, Complex.normSq_ofReal,
          show (1 : ℂ) + Complex.I * (cr : ℂ) = ((1 : ℝ) : ℂ) + Complex.I * (cr : ℂ) by simp,
          normSq_ofReal_add_I_mul_ofReal]; ring
      rw [hphi_norm, opucNormSq_succ hsupp m, hαs m, one_sub_norm_crrVerblunskyAlpha_sq,
        show crrCoeffC lam eta (k + m + 1) = cr from rfl,
        Finset.prod_Ico_succ_top (Nat.succ_pos m), ← ih]
      dsimp only [ν]; field_simp [(by positivity : 1 + cr ^ 2 ≠ 0),
        (crrMaxParam_pos hk (Nat.succ_pos m)).ne', (opucNormSq_pos hsupp m).ne',
        (sub_pos.mpr (crrMaxParam_lt_one k hlam (Nat.succ_pos m))).ne']
  have hbessel N (hN : 1 ≤ N) :
      (∑ n ∈ Finset.range N, ‖(opucPhi ν n).eval 1‖ ^ 2 / opucNormSq ν n) * ν.real {1} ≤ 1 := by
    let c n := starRingEnd ℂ ((opucPhi ν n).eval 1) / (opucNormSq ν n : ℂ)
    let f : ℂ[X] := ∑ n ∈ Finset.range N, C (c n) * opucPhi ν n
    set S : ℝ := ∑ n ∈ Finset.range N, ‖(opucPhi ν n).eval 1‖ ^ 2 / opucNormSq ν n
    have hf_inner : circlePolyInner ν f f = (S : ℂ) := by
      simp only [f, S, circlePolyInner_sum_left, circlePolyInner_sum_right,
        circlePolyInner_C_mul_left, circlePolyInner_C_mul_right]; push_cast
      refine Finset.sum_congr rfl fun n hn ↦ ?_; rw [Finset.sum_eq_single_of_mem n hn]
      · rw [← coe_opucNormSq ν n]
        simp only [c, map_div₀, starRingEnd_self_apply, Complex.conj_ofReal]
        field_simp [Complex.ofReal_ne_zero.mpr (opucNormSq_pos hsupp n).ne']
        rw [Complex.mul_conj']
      · intro m _ hmn; rcases lt_or_gt_of_ne hmn with hlt | hgt
        · rw [← circlePolyInner_conj_symm ν, opucPhi_orthog_of_degree_lt hsupp n
              (by rw [degree_opucPhi]; exact WithBot.coe_lt_coe.mpr hlt), map_zero, mul_zero]
        · rw [opucPhi_orthog_of_degree_lt hsupp m
              (by rw [degree_opucPhi]; exact WithBot.coe_lt_coe.mpr hgt), mul_zero]
    have hf1 : f.eval 1 = (S : ℂ) := by
      simp only [f, S, eval_finsetSum, eval_mul, eval_C, c]; push_cast
      exact Finset.sum_congr rfl fun n _ ↦ by rw [div_mul_eq_mul_div, Complex.conj_mul']
    have hint_le : ∫ z : Circle, ({1} : Set Circle).indicator (fun _ ↦ S ^ 2) z ∂ν ≤
        ∫ z : Circle, Complex.normSq (f.eval (z : ℂ)) ∂ν :=
      integral_mono ((integrable_const (S ^ 2)).indicator (measurableSet_singleton 1))
        (integrable_of_continuous_circle (Complex.continuous_normSq.comp
          (f.continuous.comp continuous_subtype_val)) ν) fun z ↦ by
        by_cases hz : z = 1
        · subst hz; rw [Set.indicator_of_mem (Set.mem_singleton _), Circle.coe_one, hf1,
            Complex.normSq_ofReal]; ring_nf; rfl
        · rw [Set.indicator_of_notMem hz]; exact Complex.normSq_nonneg _
    have hrhs : ∫ z : Circle, Complex.normSq (f.eval (z : ℂ)) ∂ν = S := by
      have hre : (∫ z : Circle, f.eval (z : ℂ) * starRingEnd ℂ (f.eval (z : ℂ)) ∂ν).re = S := by
        simpa [circlePolyInner_def] using congrArg Complex.re hf_inner
      rw [← hre, ← Complex.reCLM_apply,
        ← Complex.reCLM.integral_comp_comm (integrable_mul_star_eval_circle ν f f)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
        simp [Complex.mul_conj', Complex.normSq_eq_norm_sq]; norm_cast)
    rw [integral_indicator (measurableSet_singleton 1), setIntegral_const, smul_eq_mul, mul_comm,
      hrhs] at hint_le; nlinarith [sq_nonneg (S - 1), measureReal_nonneg (μ := ν) (s := {1})]
  refine (measureReal_eq_zero_iff (measure_ne_top ν {1})).mp
    (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) measureReal_nonneg)
  rw [zero_add]; have hdiv := tendsto_sum_prod_crrMaxParam_div_one hk; simp_rw [← hratio] at hdiv
  obtain ⟨N, hN_gt, hN_ge⟩ := ((hdiv.eventually_gt_atTop (1 / ε)).and
    (eventually_ge_atTop 1)).exists
  have hS := lt_trans (one_div_pos.mpr hε) hN_gt
  exact ((le_div_iff₀' hS).mpr (hbessel N hN_ge)).trans
    ((div_le_iff₀ hS).mpr (by have := (div_lt_iff₀ hε).mp hN_gt; linarith))

private lemma real_sub_I_ne_zero (x : ℝ) : (x : ℂ) - Complex.I ≠ 0 :=
  fun h ↦ by have := congrArg Complex.im h; simp at this

private lemma real_add_I_ne_zero (x : ℝ) : (x : ℂ) + Complex.I ≠ 0 :=
  fun h ↦ by have := congrArg Complex.im h; simp at this

/-- Cayley transform mapping `x : ℝ` to `(x + i) / (x - i) : Circle`. -/
@[expose] def cayleyToCircle (x : ℝ) : Circle :=
  ⟨((x : ℂ) + Complex.I) / ((x : ℂ) - Complex.I), mem_sphere_zero_iff_norm.mpr (by
    rw [norm_div, ← show starRingEnd ℂ ((x : ℂ) + Complex.I) = (x : ℂ) - Complex.I by
        simp [sub_eq_add_neg], Complex.norm_conj,
      div_self (norm_ne_zero_iff.mpr (real_add_I_ne_zero x))])⟩

@[simp] theorem coe_cayleyToCircle (x : ℝ) :
    (cayleyToCircle x : ℂ) = ((x : ℂ) + Complex.I) / ((x : ℂ) - Complex.I) := rfl

theorem cayleyToCircle_ne_one (x : ℝ) : cayleyToCircle x ≠ 1 := by
  intro h; have hc := congrArg ((↑) : Circle → ℂ) h
  rw [coe_cayleyToCircle, Circle.coe_one, div_eq_one_iff_eq (real_sub_I_ne_zero x)] at hc
  have := congrArg Complex.im hc; simp at this; linarith

/-- Inverse Cayley map sending `z : Circle` (`z ≠ 1`) to `Re(i (z + 1) / (z - 1)) : ℝ`. -/
@[expose] def circleToReal (z : Circle) : ℝ := (Complex.I * ((z : ℂ) + 1) / ((z : ℂ) - 1)).re

@[simp] theorem circleToReal_cayleyToCircle (x : ℝ) : circleToReal (cayleyToCircle x) = x := by
  have heq : Complex.I * ((cayleyToCircle x : ℂ) + 1) / ((cayleyToCircle x : ℂ) - 1) = x := by
    rw [coe_cayleyToCircle]; field_simp [real_sub_I_ne_zero x, Complex.I_ne_zero]; ring
  rw [circleToReal, heq, Complex.ofReal_re]

theorem cayleyToCircle_circleToReal {z : Circle} (hz : z ≠ 1) :
    cayleyToCircle (circleToReal z) = z := by
  ext; have hz1 : (z : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (fun h ↦ hz (Circle.coe_injective h))
  have hz_mul : starRingEnd ℂ (z : ℂ) * (z : ℂ) = 1 := by rw [Complex.conj_mul', z.norm_coe]; simp
  set w := Complex.I * ((z : ℂ) + 1) / ((z : ℂ) - 1)
  have hw_conj : starRingEnd ℂ w = w := by
    have hz1' : starRingEnd ℂ (z : ℂ) - 1 ≠ 0 := by
      rw [← map_one (starRingEnd ℂ), ← map_sub]
      exact (map_ne_zero_iff (starRingEnd ℂ) (RingHom.injective _)).mpr hz1
    dsimp [w]; rw [map_div₀, map_mul, Complex.conj_I, map_add, map_sub, map_one]
    field_simp [hz1, hz1']; linear_combination -2 * hz_mul
  have hw_real : ((w.re : ℝ) : ℂ) = w :=
    Complex.ext rfl (by have := congrArg Complex.im hw_conj; simp at this ⊢; linarith)
  have hden : w - Complex.I ≠ 0 := by
    dsimp [w]; field_simp [hz1]; intro h; simp [Complex.I_ne_zero] at h
  rw [coe_cayleyToCircle, show ((circleToReal z : ℝ) : ℂ) = w from hw_real]
  dsimp [w]; field_simp [hz1, hden]; ring

theorem measurable_cayleyToCircle : Measurable cayleyToCircle :=
  (((Complex.continuous_ofReal.add continuous_const).div
    (Complex.continuous_ofReal.sub continuous_const) real_sub_I_ne_zero).measurable).subtype_mk

theorem measurable_circleToReal : Measurable circleToReal :=
  (Complex.continuous_re.measurable.comp ((measurable_const.mul (measurable_id.add
    measurable_const)).div (measurable_id.sub measurable_const))).comp
    (Continuous.measurable (f := ((↑) : Circle → ℂ)) continuous_subtype_val)

/-- Real-line probability measure $\varphi^{(b; k)}$ obtained as the Cayley pullback of
$\nu^{(b; k)}$ under $z = (x + i) / (x - i)$. -/
def crrLineMeasure (k : ℕ) (lam eta : ℝ) : Measure ℝ :=
  (crrOpucMeasure k lam eta).map circleToReal

/-- Definitional unfolding of `crrLineMeasure`. -/
theorem crrLineMeasure_def (k : ℕ) (lam eta : ℝ) :
    crrLineMeasure k lam eta = (crrOpucMeasure k lam eta).map circleToReal := (rfl)

theorem isProbabilityMeasure_crrLineMeasure {k : ℕ} {lam : ℝ}
    (hk : (k = 0 ∧ 1 / 2 < lam) ∨ (1 ≤ k ∧ 0 < lam)) (eta : ℝ) :
    IsProbabilityMeasure (crrLineMeasure k lam eta) :=
  (Measure.isProbabilityMeasure_map_iff measurable_circleToReal.aemeasurable).mpr
    (isProbabilityMeasure_crrOpucMeasure hk eta)

theorem map_cayleyToCircle_crrLineMeasure {k : ℕ} {lam : ℝ}
    (hk : (k = 0 ∧ 1 / 2 < lam) ∨ (1 ≤ k ∧ 0 < lam)) (eta : ℝ) :
    (crrLineMeasure k lam eta).map cayleyToCircle = crrOpucMeasure k lam eta := by
  rw [crrLineMeasure, Measure.map_map measurable_cayleyToCircle measurable_circleToReal]
  have hae : cayleyToCircle ∘ circleToReal =ᵐ[crrOpucMeasure k lam eta] id := by
    rw [Filter.EventuallyEq, MeasureTheory.ae_iff]
    refine MeasureTheory.measure_mono_null (fun z hz ↦ ?_)
      (crrOpucMeasure_singleton_one_eq_zero hk eta)
    by_contra hz1; exact hz (cayleyToCircle_circleToReal (Set.mem_singleton_iff.not.mp hz1))
  rw [Measure.map_congr hae, Measure.map_id]

/-- Any real-line measure $\varphi$ whose Cayley pushforward under $x \mapsto (x + i)/(x - i)$
equals `crrOpucMeasure k lam eta` coincides with `crrLineMeasure k lam eta`. -/
theorem eq_map_circleToReal_of_map_cayleyToCircle (k : ℕ) (lam eta : ℝ) {μ : Measure ℝ}
    (hμ : μ.map cayleyToCircle = crrOpucMeasure k lam eta) :
    μ = crrLineMeasure k lam eta := by
  rw [crrLineMeasure_def, ← hμ,
    Measure.map_map measurable_circleToReal measurable_cayleyToCircle]
  have hid : circleToReal ∘ cayleyToCircle = id := funext circleToReal_cayleyToCircle
  rw [hid, Measure.map_id]

end CrrOpucAndLineMeasure

/-! ### 2. Theorem 3.4: Rational Orthogonality, Eq. (3.7), and Verified Source Discrepancies -/

section Theorem34AndErrata

/-- Auxiliary monic circle polynomials $R_n^{(b; k)}(z)$ in the Ismail–Ranga Cayley bridge
relating $\Phi_n(\nu^{(b; k)})$ to the associated CRR polynomials $\mathcal{P}_n^{(k)}(b; x)$. -/
@[expose] def crrRPoly (k : ℕ) (lam eta : ℝ) : ℕ → ℂ[X]
  | 0 => 1
  | n + 1 => opucPhi (crrOpucMeasure k lam eta) (n + 1) +
      C (2 * (1 - (crrMaxParam k lam (n + 1) : ℂ)) /
        (1 + Complex.I * (crrCoeffC lam eta (k + n + 1) : ℂ))) * crrRPoly k lam eta n

@[simp] theorem crrRPoly_zero (k : ℕ) (lam eta : ℝ) : crrRPoly k lam eta 0 = 1 := rfl

@[simp] theorem crrRPoly_succ (k : ℕ) (lam eta : ℝ) (n : ℕ) :
    crrRPoly k lam eta (n + 1) = opucPhi (crrOpucMeasure k lam eta) (n + 1) +
      C (2 * (1 - (crrMaxParam k lam (n + 1) : ℂ)) /
        (1 + Complex.I * (crrCoeffC lam eta (k + n + 1) : ℂ))) * crrRPoly k lam eta n := rfl

theorem crrRPoly_monic_and_degree (k : ℕ) (lam eta : ℝ) (n : ℕ) :
    (crrRPoly k lam eta n).Monic ∧ (crrRPoly k lam eta n).degree = (n : WithBot ℕ) := by
  induction n with
  | zero => simp
  | succ m ih =>
    let ν := crrOpucMeasure k lam eta
    have hΦ := degree_opucPhi ν (m + 1)
    have hlt : (C (2 * (1 - (crrMaxParam k lam (m + 1) : ℂ)) /
          (1 + Complex.I * (crrCoeffC lam eta (k + m + 1) : ℂ))) * crrRPoly k lam eta m).degree <
        ((m + 1 : ℕ) : WithBot ℕ) :=
      (degree_mul_le _ _).trans_lt ((add_le_add degree_C_le ih.2.le).trans_lt
        (by rw [zero_add]; exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self m)))
    rw [crrRPoly_succ]
    exact ⟨(opucPhi_monic ν (m + 1)).add_of_left (hΦ ▸ hlt),
      by rw [degree_add_eq_left_of_degree_lt (hΦ ▸ hlt), hΦ]⟩

theorem crrRPoly_monic (k : ℕ) (lam eta : ℝ) (n : ℕ) : (crrRPoly k lam eta n).Monic :=
  (crrRPoly_monic_and_degree k lam eta n).1

theorem degree_crrRPoly (k : ℕ) (lam eta : ℝ) (n : ℕ) :
    (crrRPoly k lam eta n).degree = (n : WithBot ℕ) :=
  (crrRPoly_monic_and_degree k lam eta n).2

private lemma X_sub_one_mul_crrRPoly {k : ℕ} {lam : ℝ}
    (hk : (k = 0 ∧ 1 / 2 < lam) ∨ (1 ≤ k ∧ 0 < lam)) (eta : ℝ) (n : ℕ) :
    (X - 1) * crrRPoly k lam eta n = X * opucPhi (crrOpucMeasure k lam eta) n -
      C (crrTau k lam eta n) * opucPhiStar (crrOpucMeasure k lam eta) n := by
  have ⟨_, hsupp, hαs⟩ := crrOpucMeasure_spec hk eta
  induction n with | zero => simp [crrRPoly] | succ m ih =>
    set cr : ℝ := crrCoeffC lam eta (k + m + 1); have hτ_αc := crr_tau_mul_conj_alpha hk eta m
    apply Polynomial.funext; intro z; have hih := congrArg (Polynomial.eval z) ih
    simp only [crrRPoly, opucPhi_succ_eq hsupp m, opucPhiStar_succ_eq hsupp m, crrTau_succ,
      eval_add, eval_sub, eval_mul, eval_X, eval_one, eval_C] at hih ⊢
    rw [show crrTau k lam eta m * ((1 - Complex.I * (cr : ℂ)) / (1 + Complex.I * (cr : ℂ))) *
        ((opucPhiStar (crrOpucMeasure k lam eta) m).eval z +
          starRingEnd ℂ (verblunskyAlpha (crrOpucMeasure k lam eta) (m + 1)) * z *
            (opucPhi (crrOpucMeasure k lam eta) m).eval z) =
        ((1 - Complex.I * (cr : ℂ)) / (1 + Complex.I * (cr : ℂ))) *
          (crrTau k lam eta m * (opucPhiStar (crrOpucMeasure k lam eta) m).eval z +
          (crrTau k lam eta m * starRingEnd ℂ
            (verblunskyAlpha (crrOpucMeasure k lam eta) (m + 1))) * z *
            (opucPhi (crrOpucMeasure k lam eta) m).eval z) by ring,
      hτ_αc, hαs m, crrVerblunskyAlpha_eq, mul_add, mul_left_comm (z - 1) _ _,
      show crrCoeffC lam eta (k + m + 1) = cr from rfl]
    change (z - 1) * _ + _ * ((z - 1) * (crrRPoly k lam eta m).eval z) = _; rw [hih]
    field_simp [one_add_I_mul_real_ne_zero cr, one_sub_I_mul_real_ne_zero cr]; ring

private lemma circlePolyInner_crrRPoly_mul_X_sub_one {k : ℕ} {lam : ℝ}
    (hk : (k = 0 ∧ 1 / 2 < lam) ∨ (1 ≤ k ∧ 0 < lam)) (eta : ℝ) (n : ℕ)
    {Q : ℂ[X]} (hQ : Q.degree < (n : WithBot ℕ)) :
    circlePolyInner (crrOpucMeasure k lam eta) (crrRPoly k lam eta n) ((X - 1) * Q) = 0 := by
  let ν := crrOpucMeasure k lam eta; have ⟨_, hsupp, _⟩ := crrOpucMeasure_spec hk eta
  have hswap : circlePolyInner ν (crrRPoly k lam eta n) ((X - 1) * Q) =
      -circlePolyInner ν ((X - 1) * crrRPoly k lam eta n) (X * Q) := by
    simp only [circlePolyInner_def, ← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    have hz : starRingEnd ℂ (z : ℂ) * (z : ℂ) = 1 := by rw [Complex.conj_mul', z.norm_coe]; simp
    simp only [eval_mul, eval_sub, eval_X, eval_one, map_mul, map_sub, map_one]
    linear_combination ((crrRPoly k lam eta n).eval (z : ℂ) * starRingEnd ℂ (Q.eval (z : ℂ))) * hz
  rw [hswap, X_sub_one_mul_crrRPoly hk eta n, circlePolyInner_sub_left,
    circlePolyInner_C_mul_left, circlePolyInner_X_mul, opucPhi_orthog_of_degree_lt hsupp n hQ,
    zero_sub, neg_neg, mul_eq_zero]; right
  by_cases hQ0 : Q = 0
  · simp [hQ0]
  · have hQ_nat : Q.natDegree < n := by
      rw [degree_eq_natDegree hQ0] at hQ; exact WithBot.coe_lt_coe.mp hQ
    conv_lhs => rhs; rw [Q.as_sum_range_C_mul_X_pow, Finset.mul_sum]
    rw [circlePolyInner_sum_right]; exact Finset.sum_eq_zero fun m hm ↦ by
      rw [show X * (C (Q.coeff m) * X ^ m) = C (Q.coeff m) * X ^ (m + 1) by ring,
        circlePolyInner_C_mul_right, opucPhiStar_orthog_X_pow hsupp n (Nat.succ_pos m)
          ((Finset.mem_range.mp hm).trans_le hQ_nat), mul_zero]

theorem circlePolyInner_crrRPoly_one {k : ℕ} {lam : ℝ}
    (hk : (k = 0 ∧ 1 / 2 < lam) ∨ (1 ≤ k ∧ 0 < lam)) (eta : ℝ) (n : ℕ) :
    circlePolyInner (crrOpucMeasure k lam eta) (crrRPoly k lam eta n) 1 =
      (2 : ℂ) ^ n * (crrGamma k lam n : ℂ) /
        ∏ j ∈ Finset.Ico 1 (n + 1), (1 + Complex.I * (crrCoeffC lam eta (k + j) : ℂ)) := by
  let ν := crrOpucMeasure k lam eta; have ⟨_, hsupp, _⟩ := crrOpucMeasure_spec hk eta
  change circlePolyInner ν (crrRPoly k lam eta n) 1 = _
  induction n with
  | zero => rw [crrRPoly, ← opucPhi_zero ν, ← coe_opucNormSq ν 0, opucNormSq_zero]; simp
  | succ m ih =>
    have hprod_ne : (∏ x ∈ Finset.Ico 1 (m + 1),
        (1 + Complex.I * (crrCoeffC lam eta (k + x) : ℂ))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ one_add_I_mul_real_ne_zero _
    rw [crrRPoly, circlePolyInner_add_left, circlePolyInner_C_mul_left,
      show (1 : ℂ[X]) = X ^ 0 by simp, opucPhi_orthog_X_pow hsupp (m + 1) (Nat.succ_pos m),
      zero_add, ← show (1 : ℂ[X]) = X ^ 0 by simp, ih, crrGamma_succ,
      Finset.prod_Ico_succ_top (by omega : 1 ≤ m + 1),
      show crrCoeffC lam eta (k + (m + 1)) = crrCoeffC lam eta (k + m + 1) from
        congrArg _ (by omega)]
    push_cast; field_simp [one_add_I_mul_real_ne_zero _, hprod_ne]; ring

private lemma crrRPoly_succ_succ {k : ℕ} {lam : ℝ}
    (hk : (k = 0 ∧ 1 / 2 < lam) ∨ (1 ≤ k ∧ 0 < lam)) (eta : ℝ) (n : ℕ) :
    C (1 + Complex.I * (crrCoeffC lam eta (k + n + 2) : ℂ)) * crrRPoly k lam eta (n + 2) =
      (C (1 + Complex.I * (crrCoeffC lam eta (k + n + 2) : ℂ)) * X +
          C (1 - Complex.I * (crrCoeffC lam eta (k + n + 2) : ℂ))) * crrRPoly k lam eta (n + 1) -
        C (4 * (crrCoeffD lam (k + n + 1) : ℂ) /
          (1 + Complex.I * (crrCoeffC lam eta (k + n + 1) : ℂ))) * X * crrRPoly k lam eta n := by
  let ν := crrOpucMeasure k lam eta; have hlam := hlam_of_hk hk
  have ⟨_, hsupp, hαs⟩ := crrOpucMeasure_spec hk eta
  have hch : (1 - (crrMaxParam k lam (n + 1) : ℂ)) * (crrMaxParam k lam (n + 2) : ℂ) =
      (crrCoeffD lam (k + n + 1) : ℂ) := by
    have h := congrArg ((↑) : ℝ → ℂ) (crrMaxParam_chain k hlam (by omega : 1 ≤ n + 1))
    rw [show k + (n + 1) = k + n + 1 by omega, show n + 1 + 1 = n + 2 by omega] at h
    exact_mod_cast h
  apply Polynomial.funext; intro z
  have hτ1 := congrArg (Polynomial.eval z) (X_sub_one_mul_crrRPoly hk eta (n + 1))
  have hΦ2 := congrArg (Polynomial.eval z) (opucPhi_succ_eq hsupp (n + 1))
  set M1 : ℂ := (crrMaxParam k lam (n + 1) : ℂ); set M2 : ℂ := (crrMaxParam k lam (n + 2) : ℂ)
  set cr1 : ℝ := crrCoeffC lam eta (k + n + 1); set cr2 : ℝ := crrCoeffC lam eta (k + n + 2)
  have h1ic1 := one_add_I_mul_real_ne_zero cr1; have h1ic2 := one_add_I_mul_real_ne_zero cr2
  have hR1 : (1 + Complex.I * (cr1 : ℂ)) * (crrRPoly k lam eta (n + 1)).eval z =
      (1 + Complex.I * (cr1 : ℂ)) * (opucPhi ν (n + 1)).eval z +
        2 * (1 - M1) * (crrRPoly k lam eta n).eval z := by
    rw [crrRPoly]; simp only [eval_add, eval_mul, eval_C, M1, cr1, ν]
    rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ h1ic1]
  have hR2 : (1 + Complex.I * (cr2 : ℂ)) * (crrRPoly k lam eta (n + 2)).eval z =
      (1 + Complex.I * (cr2 : ℂ)) * (opucPhi ν (n + 2)).eval z +
        2 * (1 - M2) * (crrRPoly k lam eta (n + 1)).eval z := by
    rw [show n + 2 = (n + 1) + 1 by omega, crrRPoly]
    simp only [eval_add, eval_mul, eval_C, show k + (n + 1) + 1 = k + n + 2 by omega, M2, cr2, ν]
    rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ h1ic2]
  simp only [eval_add, eval_sub, eval_mul, eval_X, eval_one, eval_C] at hτ1 hΦ2 ⊢
  rw [hαs (n + 1), crrVerblunskyAlpha_eq, show k + (n + 1) + 1 = k + n + 2 by omega] at hΦ2
  have hΦ2m : (1 + Complex.I * (cr2 : ℂ)) * (opucPhi ν (n + 2)).eval z =
      (1 + Complex.I * (cr2 : ℂ)) * z * (opucPhi ν (n + 1)).eval z - crrTau k lam eta (n + 1) *
        (1 - 2 * M2 + Complex.I * (cr2 : ℂ)) * (opucPhiStar ν (n + 1)).eval z := by
    change (1 + Complex.I * (cr2 : ℂ)) * (opucPhi ν (n + 1 + 1)).eval z = _; rw [hΦ2]
    change (1 + Complex.I * (cr2 : ℂ)) * (z * (opucPhi ν (n + 1)).eval z +
      -crrTau k lam eta (n + 1) * ((1 - 2 * M2 + Complex.I * (cr2 : ℂ)) /
        (1 + Complex.I * (cr2 : ℂ))) * (opucPhiStar ν (n + 1)).eval z) = _
    field_simp [h1ic2]; ring
  apply mul_left_cancel₀ h1ic1
  rw [mul_sub, show (1 + Complex.I * (cr1 : ℂ)) * (4 * (crrCoeffD lam (k + n + 1) : ℂ) /
      (1 + Complex.I * (cr1 : ℂ)) * z * (crrRPoly k lam eta n).eval z) =
      4 * (crrCoeffD lam (k + n + 1) : ℂ) * z * (crrRPoly k lam eta n).eval z by
    field_simp [h1ic1]]
  linear_combination (1 + Complex.I * (cr1 : ℂ)) * (hR2 + hΦ2m -
    (1 - 2 * M2 + Complex.I * (cr2 : ℂ)) * hτ1) - 2 * M2 * z * hR1 -
    4 * z * (crrRPoly k lam eta n).eval z * hch

/-- Evaluation of `crrRPoly k lam eta n` under the Cayley map `x ↦ (x + i) / (x - i)` as a
scalar multiple of `(assocCrrPoly k lam eta n).eval x / (x - i)^n`. -/
theorem eval_crrRPoly_cayleyToCircle {k : ℕ} {lam : ℝ}
    (hk : (k = 0 ∧ 1 / 2 < lam) ∨ (1 ≤ k ∧ 0 < lam)) (eta : ℝ) (n : ℕ) (x : ℝ) :
    (crrRPoly k lam eta n).eval (cayleyToCircle x : ℂ) = ((2 : ℂ) ^ n /
        ((∏ j ∈ Finset.Ico 1 (n + 1), (1 + Complex.I * (crrCoeffC lam eta (k + j) : ℂ))) *
          ((x : ℂ) - Complex.I) ^ n)) * (((assocCrrPoly k lam eta n).eval x : ℝ) : ℂ) := by
  have ⟨_, hsupp, hαs⟩ := crrOpucMeasure_spec hk eta; have hxi := real_sub_I_ne_zero x
  induction n using Nat.strong_induction_on with | ind n ih =>
    rcases n with _ | _ | m
    · simp [crrRPoly]
    · rw [crrRPoly, crrRPoly, opucPhi_succ_eq hsupp 0, opucPhi_zero, opucPhiStar_zero, hαs 0,
        crrVerblunskyAlpha_eq, crrTau_zero, assocCrrPoly_one, Nat.Ico_succ_singleton]
      simp only [eval_add, eval_mul, eval_X, eval_one, eval_C, eval_sub, coe_cayleyToCircle,
        Finset.prod_singleton, Complex.ofReal_sub, Nat.add_zero]
      set cr : ℝ := crrCoeffC lam eta (k + 1)
      field_simp [one_add_I_mul_real_ne_zero cr, hxi]; rw [pow_one]
      linear_combination 2 * (cr : ℂ) * ((x : ℂ) - Complex.I) * Complex.I_sq
    · rw [show m + 1 + 1 = m + 2 by omega]
      have hrec := congrArg (Polynomial.eval (cayleyToCircle x : ℂ)) (crrRPoly_succ_succ hk eta m)
      simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X] at hrec
      set cr1 : ℝ := crrCoeffC lam eta (k + m + 1); set cr2 : ℝ := crrCoeffC lam eta (k + m + 2)
      have h1ic1 := one_add_I_mul_real_ne_zero cr1; have h1ic2 := one_add_I_mul_real_ne_zero cr2
      set P0 : ℂ :=
        ∏ j ∈ Finset.Ico 1 (m + 1), (1 + Complex.I * (crrCoeffC lam eta (k + j) : ℂ))
      have hP0_ne : P0 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ one_add_I_mul_real_ne_zero _
      have hprod1 : ∏ j ∈ Finset.Ico 1 (m + 1 + 1),
          (1 + Complex.I * (crrCoeffC lam eta (k + j) : ℂ)) =
          P0 * (1 + Complex.I * (cr1 : ℂ)) := by
        rw [Finset.prod_Ico_succ_top (by omega : 1 ≤ m + 1),
          show k + (m + 1) = k + m + 1 by omega]
      have hprod2 : ∏ j ∈ Finset.Ico 1 (m + 2 + 1),
          (1 + Complex.I * (crrCoeffC lam eta (k + j) : ℂ)) =
          P0 * (1 + Complex.I * (cr1 : ℂ)) * (1 + Complex.I * (cr2 : ℂ)) := by
        rw [Finset.prod_Ico_succ_top (by omega : 1 ≤ m + 2), hprod1,
          show k + (m + 2) = k + m + 2 by omega]
      have hassoc : (((assocCrrPoly k lam eta (m + 2)).eval x : ℝ) : ℂ) = ((x : ℂ) - cr2) *
          (((assocCrrPoly k lam eta (m + 1)).eval x : ℝ) : ℂ) - (crrCoeffD lam (k + m + 1) : ℂ) *
            ((x : ℂ) ^ 2 + 1) * (((assocCrrPoly k lam eta m).eval x : ℝ) : ℂ) := by
        rw [assocCrrPoly_succ_succ]
        simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_one, eval_X, eval_C]; push_cast
        rfl
      have hcay_lin : (1 + Complex.I * (cr2 : ℂ)) * (cayleyToCircle x : ℂ) +
          (1 - Complex.I * (cr2 : ℂ)) = 2 * ((x : ℂ) - cr2) / ((x : ℂ) - Complex.I) := by
        rw [coe_cayleyToCircle]; field_simp [hxi]; linear_combination 2 * (cr2 : ℂ) * Complex.I_sq
      have hcay_quad :
          (cayleyToCircle x : ℂ) = ((x : ℂ) ^ 2 + 1) / ((x : ℂ) - Complex.I) ^ 2 := by
        rw [coe_cayleyToCircle]; field_simp [hxi]; linear_combination -Complex.I_sq
      have hih1 := ih (m + 1) (by omega); have hih0 := ih m (by omega); rw [hprod1] at hih1
      change _ = 2 ^ m / (P0 * ((x : ℂ) - Complex.I) ^ m) * _ at hih0
      change (1 + Complex.I * (cr2 : ℂ)) * (crrRPoly k lam eta (m + 2)).eval _ =
        ((1 + Complex.I * (cr2 : ℂ)) * (cayleyToCircle x : ℂ) + (1 - Complex.I * (cr2 : ℂ))) *
          (crrRPoly k lam eta (m + 1)).eval _ - 4 * (crrCoeffD lam (k + m + 1) : ℂ) /
            (1 + Complex.I * (cr1 : ℂ)) * (cayleyToCircle x : ℂ) *
            (crrRPoly k lam eta m).eval _ at hrec
      rw [hih1, hih0] at hrec; rw [hprod2]; apply mul_left_cancel₀ h1ic2
      rw [hrec, hassoc, hcay_lin, hcay_quad, show (m + 2 : ℕ) = (m + 1) + 1 by omega,
        pow_succ' (2 : ℂ) (m + 1), pow_succ' ((x : ℂ) - Complex.I) (m + 1), pow_succ' (2 : ℂ) m,
        pow_succ' ((x : ℂ) - Complex.I) m]
      generalize P0 = P' at hP0_ne ⊢; generalize (cr1 : ℂ) = c1 at h1ic1 ⊢
      generalize (cr2 : ℂ) = c2 at h1ic2 ⊢
      rw [show ∀ A B C D : ℂ, (1 + Complex.I * c2) * (A / (B * (1 + Complex.I * c2) * C) * D) =
          A / (B * C) * D from fun A B C D ↦ by
        rw [← mul_assoc, mul_div_assoc', show B * (1 + Complex.I * c2) * C =
          (1 + Complex.I * c2) * (B * C) by ring, mul_div_mul_left _ _ h1ic2]]
      field_simp [hP0_ne, h1ic1, hxi]; ring

private lemma integrable_poly_div_one_add_sq_pow (P : ℝ[X]) (n : ℕ) (hdeg : P.natDegree ≤ 2 * n)
    (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable (fun x : ℝ ↦ P.eval x / (1 + x ^ 2) ^ n) μ := by
  refine Integrable.of_bound (P.continuous.div ((continuous_const.add (continuous_pow 2)).pow n)
      fun x ↦ (pow_pos (by positivity : 0 < 1 + x ^ 2) n).ne').aestronglyMeasurable
    ((∑ m ∈ Finset.range (P.natDegree + 1), |P.coeff m|) * (2 : ℝ) ^ n)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  have h1x : 0 < 1 + x ^ 2 := by positivity
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos h1x n), div_le_iff₀ (pow_pos h1x n),
    P.eval_eq_sum_range, mul_assoc, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
  rw [abs_mul, abs_pow]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc |x| ^ m ≤ (1 + |x|) ^ m := pow_le_pow_left₀ (abs_nonneg x) (by linarith) m
    _ ≤ (1 + |x|) ^ (2 * n) := pow_le_pow_right₀ (by linarith [abs_nonneg x])
        (by have := Finset.mem_range.mp hm; omega)
    _ = ((1 + |x|) ^ 2) ^ n := by rw [pow_mul]
    _ ≤ (2 * (1 + x ^ 2)) ^ n :=
        pow_le_pow_left₀ (sq_nonneg _) (by nlinarith [sq_nonneg (|x| - 1), sq_abs x]) n
    _ = (2 : ℝ) ^ n * (1 + x ^ 2) ^ n := mul_pow 2 (1 + x ^ 2) n

/-- Rational orthogonality of the $k$-th associated complementary Romanovski–Routh polynomials
$\mathcal{P}_n^{(k)}(b; x)$ on $\mathbb{R}$ with respect to $d\varphi^{(b; k)}(x)$
(Theorem 3.4):
$\int_{-\infty}^{\infty} x^j \frac{\mathcal{P}_n^{(k)}(b; x)}{(x^2 + 1)^n}\, d\varphi^{(b; k)}(x)
  = \gamma_n^{(b; k)} \delta_{n, j}$ for $0 \le j \le n$. -/
theorem crr_rational_orthogonality {k : ℕ} {lam : ℝ}
    (hk : (k = 0 ∧ 1 / 2 < lam) ∨ (1 ≤ k ∧ 0 < lam)) (eta : ℝ) {n j : ℕ} (hj : j ≤ n) :
    ∫ x : ℝ, x ^ j * ((assocCrrPoly k lam eta n).eval x / (x ^ 2 + 1) ^ n)
      ∂crrLineMeasure k lam eta = if j = n then crrGamma k lam n else 0 := by
  let ν := crrOpucMeasure k lam eta; have hlam := hlam_of_hk hk
  have := isProbabilityMeasure_crrOpucMeasure hk eta
  have := isProbabilityMeasure_crrLineMeasure hk eta
  have hint_r : Integrable (fun x : ℝ ↦ x ^ j * ((assocCrrPoly k lam eta n).eval x /
      (x ^ 2 + 1) ^ n)) (crrLineMeasure k lam eta) := by
    rw [show (fun x : ℝ ↦ x ^ j * ((assocCrrPoly k lam eta n).eval x / (x ^ 2 + 1) ^ n)) =
        fun x : ℝ ↦ (X ^ j * assocCrrPoly k lam eta n).eval x / (1 + x ^ 2) ^ n by
      ext x; simp [mul_div_assoc, add_comm]]
    exact integrable_poly_div_one_add_sq_pow _ n (natDegree_mul_le.trans
      (by rw [natDegree_X_pow, natDegree_assocCrrPoly k hlam eta n]; omega)) _
  rw [crrLineMeasure,
    integral_map measurable_circleToReal.aemeasurable hint_r.aestronglyMeasurable]
  apply Complex.ofReal_injective; rw [← Complex.ofRealCLM_apply]
  have hcomm := Complex.ofRealCLM.integral_comp_comm
    (hint_r.comp_aemeasurable measurable_circleToReal.aemeasurable)
  dsimp only [Function.comp_def] at hcomm; rw [← hcomm]
  set Pprod : ℂ := ∏ r ∈ Finset.Ico 1 (n + 1), (1 + Complex.I * (crrCoeffC lam eta (k + r) : ℂ))
  have hPprod_ne : Pprod ≠ 0 := Finset.prod_ne_zero_iff.mpr fun r _ ↦ one_add_I_mul_real_ne_zero _
  let Q : ℂ[X] := (X + 1) ^ j * (X - 1) ^ (n - j)
  have hdeg_lin a b :
      ((X + 1 : ℂ[X]) ^ a * (X - 1) ^ b).degree ≤ ((a + b : ℕ) : WithBot ℕ) := by
    have h1 := nsmul_le_nsmul_right (by compute_degree! : (X + 1 : ℂ[X]).degree ≤ 1) a
    have h2 := nsmul_le_nsmul_right (by compute_degree! : (X - 1 : ℂ[X]).degree ≤ 1) b
    refine (degree_mul_le _ _).trans ((add_le_add (degree_pow_le _ _) (degree_pow_le _ _)).trans
      ((add_le_add h1 h2).trans ?_)); simp [Nat.cast_add]
  have hQ_deg : Q.degree ≤ (n : WithBot ℕ) := by
    simpa [Q, Nat.add_sub_of_le hj] using hdeg_lin j (n - j)
  have hae : (fun z : Circle ↦ Complex.ofRealCLM ((circleToReal z) ^ j *
        ((assocCrrPoly k lam eta n).eval (circleToReal z) /
          ((circleToReal z) ^ 2 + 1) ^ n))) =ᵐ[ν]
      fun z : Circle ↦ (Pprod * Complex.I ^ j / (4 * Complex.I) ^ n) *
        ((crrRPoly k lam eta n).eval (z : ℂ) *
          starRingEnd ℂ ((circleStar n Q).eval (z : ℂ))) := by
    refine (show ∀ᵐ z : Circle ∂ν, z ≠ 1 from
      ae_iff.mpr (by simpa using crrOpucMeasure_singleton_one_eq_zero hk eta)).mono fun z hz ↦ ?_
    dsimp only; generalize hxe : circleToReal z = x
    have hzx : (z : ℂ) = ((x : ℂ) + Complex.I) / ((x : ℂ) - Complex.I) := by
      rw [← coe_cayleyToCircle, ← hxe, cayleyToCircle_circleToReal hz]
    have hxi := real_sub_I_ne_zero x; have hR := eval_crrRPoly_cayleyToCircle hk eta n x
    rw [← hxe, cayleyToCircle_circleToReal hz] at hR
    have hstar_z : starRingEnd ℂ (z : ℂ) = ((x : ℂ) - Complex.I) / ((x : ℂ) + Complex.I) := by
      apply mul_right_cancel₀ z.coe_ne_zero
      rw [Complex.conj_mul', z.norm_coe, Complex.ofReal_one, one_pow, hzx,
        div_mul_div_cancel₀ (real_add_I_ne_zero x), div_self hxi]
    simp only [Complex.ofRealCLM_apply]; push_cast
    rw [eval_circleStar_circle n hQ_deg z, map_mul, starRingEnd_self_apply,
      show (crrRPoly k lam eta n).eval (z : ℂ) = ((2 : ℂ) ^ n / (Pprod *
        ((x : ℂ) - Complex.I) ^ n)) * (((assocCrrPoly k lam eta n).eval x : ℝ) : ℂ) by
        simpa [hxe] using hR, map_pow, hstar_z]
    simp only [Q, eval_mul, eval_pow, eval_add, eval_sub, eval_X, eval_one,
      show (z : ℂ) + 1 = 2 * (x : ℂ) / ((x : ℂ) - Complex.I) by rw [hzx]; field_simp [hxi]; ring,
      show (z : ℂ) - 1 = 2 * Complex.I / ((x : ℂ) - Complex.I) by
        rw [hzx]; field_simp [hxi]; ring]
    rw [mul_pow, div_pow, div_pow, div_pow, mul_pow, mul_pow,
      show Complex.I ^ n = Complex.I ^ j * Complex.I ^ (n - j) by
        rw [← pow_add, Nat.add_sub_of_le hj],
      show (4 : ℂ) ^ n = (2 : ℂ) ^ n * ((2 : ℂ) ^ j * (2 : ℂ) ^ (n - j)) by
        rw [← pow_add, Nat.add_sub_of_le hj, ← mul_pow]; norm_num,
      show (x : ℂ) ^ 2 + 1 = ((x : ℂ) + Complex.I) * ((x : ℂ) - Complex.I) by
        linear_combination Complex.I_sq, mul_pow]
    field_simp [hxi, real_add_I_ne_zero x, hPprod_ne, Complex.I_ne_zero]
    rw [show ((x : ℂ) - Complex.I) ^ n = ((x : ℂ) - Complex.I) ^ j *
      ((x : ℂ) - Complex.I) ^ (n - j) by rw [← pow_add, Nat.add_sub_of_le hj]]; ring
  have hcs_X_add (m : ℕ) (p : ℂ[X]) (hp : p.degree ≤ (m : WithBot ℕ)) :
      circleStar (m + 1) ((X + 1) * p) = (X + 1) * circleStar m p := by
    rw [add_mul, one_mul, circleStar_add, circleStar_succ_X_mul, circleStar_succ_of_degree_le hp]
    ring
  have hcs_X_sub (m : ℕ) (p : ℂ[X]) (hp : p.degree ≤ (m : WithBot ℕ)) :
      circleStar (m + 1) ((X - 1) * p) = -(X - 1) * circleStar m p := by
    rw [sub_mul, one_mul, circleStar_sub, circleStar_succ_X_mul, circleStar_succ_of_degree_le hp]
    ring
  rw [integral_congr_ae hae, integral_const_mul, ← circlePolyInner_def]
  split_ifs with hjn
  · subst hjn
    have hcs_pow r : circleStar r ((X + 1 : ℂ[X]) ^ r) = (X + 1) ^ r := by
      induction r with | zero => simp | succ m ih =>
        rw [pow_succ', hcs_X_add m _ (by simpa using hdeg_lin m 0), ih]
    obtain ⟨K, hK⟩ : (X - 1 : ℂ[X]) ∣ ((X + 1 : ℂ[X]) ^ j - C ((2 : ℂ) ^ j)) :=
      dvd_iff_isRoot.mpr (by simp [IsRoot]; ring)
    have hK_deg : K.degree < (j : WithBot ℕ) := by
      rcases eq_or_ne K 0 with rfl | hK0
      · rcases j with _ | j' <;> simp
      · have hnd1 : ((X - C (1 : ℂ)) * K).natDegree ≤ j := by
          rw [map_one, ← hK]
          exact (natDegree_sub_le _ _).trans (max_le (natDegree_pow_le.trans (by simp)) (by simp))
        rw [natDegree_mul (X_sub_C_ne_zero 1) hK0, natDegree_X_sub_C] at hnd1
        rw [degree_eq_natDegree hK0]; exact WithBot.coe_lt_coe.mpr (by linarith)
    rw [show circleStar j Q = (X + 1) ^ j by simp [Q, hcs_pow j],
      show (X + 1 : ℂ[X]) ^ j = C ((2 : ℂ) ^ j) * 1 + (X - 1) * K by linear_combination hK,
      circlePolyInner_add_right, circlePolyInner_C_mul_right,
      circlePolyInner_crrRPoly_mul_X_sub_one hk eta j hK_deg, add_zero,
      circlePolyInner_crrRPoly_one hk eta j, map_pow, map_ofNat, mul_pow,
      show (4 : ℂ) ^ j = (2 : ℂ) ^ j * (2 : ℂ) ^ j by rw [← mul_pow]; norm_num]
    change Pprod * Complex.I ^ j / ((2 : ℂ) ^ j * (2 : ℂ) ^ j * Complex.I ^ j) *
      ((2 : ℂ) ^ j * ((2 : ℂ) ^ j * (crrGamma k lam j : ℂ) / Pprod)) = _
    field_simp [hPprod_ne, Complex.I_ne_zero]
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n - j ≠ 0)
    let Q₀ : ℂ[X] := (X + 1) ^ j * (X - 1) ^ m
    rw [show circleStar n Q = (X - 1) * (-circleStar (j + m) Q₀) by
        rw [show n = j + m + 1 by omega, show Q = (X - 1) * Q₀ by
          simp [Q, Q₀, hm, pow_succ]; ring, hcs_X_sub (j + m) Q₀ (hdeg_lin j m)]; ring,
      circlePolyInner_crrRPoly_mul_X_sub_one hk eta n (by
        rw [degree_neg, show n = j + m + 1 by omega]
        exact (degree_circleStar_le (j + m) Q₀).trans_lt
          (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self (j + m)))), mul_zero, Complex.ofReal_zero]

/-- Rational orthogonality of Theorem 3.4 stated directly for any measure `μ : Measure ℝ`
whose Cayley pushforward equals `crrOpucMeasure k lam eta`. -/
theorem crr_rational_orthogonality_of_map_cayleyToCircle {k : ℕ} {lam : ℝ}
    (hk : (k = 0 ∧ 1 / 2 < lam) ∨ (1 ≤ k ∧ 0 < lam)) (eta : ℝ) {μ : Measure ℝ}
    (hμ : μ.map cayleyToCircle = crrOpucMeasure k lam eta) {n j : ℕ} (hj : j ≤ n) :
    ∫ x : ℝ, x ^ j * ((assocCrrPoly k lam eta n).eval x / (x ^ 2 + 1) ^ n) ∂μ =
      if j = n then crrGamma k lam n else 0 := by
  rw [eq_map_circleToReal_of_map_cayleyToCircle k lam eta hμ]
  exact crr_rational_orthogonality hk eta hj

/-- Desingularized divided-difference polynomial
$\frac{(1 + x^2)^n \mathcal{P}_n^{(k)}(b; t) - (1 + t^2)^n \mathcal{P}_n^{(k)}(b; x)}{t - x}$
in $\mathbb{R}[t]$ appearing in Eq. (3.7). -/
noncomputable def crrAssocDivDiff (k : ℕ) (lam eta x : ℝ) (n : ℕ) : ℝ[X] :=
  (C ((1 + x ^ 2) ^ n) * assocCrrPoly k lam eta n -
    (1 + X ^ 2) ^ n * C ((assocCrrPoly k lam eta n).eval x)) / (X - C x)

private lemma X_sub_C_mul_crrAssocDivDiff (k : ℕ) (lam eta x : ℝ) (n : ℕ) :
    (X - C x) * crrAssocDivDiff k lam eta x n = C ((1 + x ^ 2) ^ n) * assocCrrPoly k lam eta n -
      (1 + X ^ 2) ^ n * C ((assocCrrPoly k lam eta n).eval x) :=
  EuclideanDomain.mul_div_cancel' (X_sub_C_ne_zero x) (dvd_iff_isRoot.mpr (by simp [IsRoot]))

/-- Away from $t = x$, `(crrAssocDivDiff k lam eta x n).eval t` agrees pointwise with the
raw divided difference
$\frac{(1 + x^2)^n \mathcal{P}_n^{(k)}(b; t) - (1 + t^2)^n \mathcal{P}_n^{(k)}(b; x)}{t - x}$.
-/
theorem crrAssocDivDiff_eval_of_ne (k : ℕ) (lam eta x : ℝ) (n : ℕ) {t : ℝ} (htx : t ≠ x) :
    (crrAssocDivDiff k lam eta x n).eval t =
      ((1 + x ^ 2) ^ n * (assocCrrPoly k lam eta n).eval t -
        (1 + t ^ 2) ^ n * (assocCrrPoly k lam eta n).eval x) / (t - x) := by
  have h := congrArg (Polynomial.eval t) (X_sub_C_mul_crrAssocDivDiff k lam eta x n)
  simp only [eval_sub, eval_mul, eval_pow, eval_add, eval_X, eval_C, eval_one] at h
  exact eq_div_of_mul_eq (sub_ne_zero.mpr htx) (by linarith)

private lemma natDegree_crrAssocDivDiff_le {k : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (eta x : ℝ) (n : ℕ) : (crrAssocDivDiff k lam eta x n).natDegree ≤ 2 * n := by
  by_cases hQ0 : crrAssocDivDiff k lam eta x n = 0
  · simp [hQ0]
  · have hdeg : ((X - C x) * crrAssocDivDiff k lam eta x n).natDegree ≤ 2 * n := by
      rw [X_sub_C_mul_crrAssocDivDiff]; refine (natDegree_sub_le _ _).trans (max_le
        ((natDegree_C_mul_le _ _).trans
          ((natDegree_assocCrrPoly k hlam eta n).le.trans (by omega)))
        ((natDegree_mul_C_le _ _).trans (natDegree_pow_le.trans (by
          have : (1 + X ^ 2 : ℝ[X]).natDegree ≤ 2 := (natDegree_add_le _ _).trans (by simp)
          nlinarith))))
    rw [natDegree_mul (X_sub_C_ne_zero x) hQ0, natDegree_X_sub_C] at hdeg; omega

/-- Integral on the right-hand side of Eq. (3.7):
$\int_{-\infty}^{\infty}
  \frac{(1 + x^2)^n \mathcal{P}_n^{(k)}(b; t) - (1 + t^2)^n \mathcal{P}_n^{(k)}(b; x)}
    {M_1^{(\lambda; k)} (t - x) (1 + t^2)^n}\, d\varphi^{(b; k)}(t)$. -/
noncomputable def crrAssocIntegral (k : ℕ) (lam eta x : ℝ) (n : ℕ) : ℝ :=
  (1 / crrMaxParam k lam 1) *
    ∫ t : ℝ, (crrAssocDivDiff k lam eta x n).eval t / (1 + t ^ 2) ^ n ∂crrLineMeasure k lam eta

/-- Definitional unfolding of `crrAssocIntegral`. -/
theorem crrAssocIntegral_def (k : ℕ) (lam eta x : ℝ) (n : ℕ) :
    crrAssocIntegral k lam eta x n = (1 / crrMaxParam k lam 1) *
      ∫ t : ℝ, (crrAssocDivDiff k lam eta x n).eval t /
        (1 + t ^ 2) ^ n ∂crrLineMeasure k lam eta := (rfl)

/-- At $n = 0$, the integral in Eq. (3.7) vanishes identically (whereas the printed
left-hand side $\mathcal{P}_0^{(k+1)}(b; x) = 1$). -/
theorem crrAssocIntegral_zero (k : ℕ) (lam eta x : ℝ) : crrAssocIntegral k lam eta x 0 = 0 := by
  have hQ0 : crrAssocDivDiff k lam eta x 0 = 0 := mul_left_cancel₀ (X_sub_C_ne_zero x)
    (by rw [X_sub_C_mul_crrAssocDivDiff, assocCrrPoly_zero]; simp)
  simp [crrAssocIntegral, hQ0]

private lemma integrable_poly_mul_assocCrrPoly_div {k : ℕ} {lam : ℝ}
    (hk : (k = 0 ∧ 1 / 2 < lam) ∨ (1 ≤ k ∧ 0 < lam)) (eta : ℝ) {S : ℝ[X]} {n : ℕ}
    (hS : S.natDegree ≤ n) : Integrable
      (fun t : ℝ ↦ S.eval t * (assocCrrPoly k lam eta n).eval t / (1 + t ^ 2) ^ n)
      (crrLineMeasure k lam eta) := by
  have hlam := hlam_of_hk hk; have := isProbabilityMeasure_crrLineMeasure hk eta
  simpa only [eval_mul] using integrable_poly_div_one_add_sq_pow (S * assocCrrPoly k lam eta n) n
    (natDegree_mul_le.trans (by rw [natDegree_assocCrrPoly k hlam eta n]; omega)) _

private lemma integral_poly_mul_assocCrrPoly_eq_zero {k : ℕ} {lam : ℝ}
    (hk : (k = 0 ∧ 1 / 2 < lam) ∨ (1 ≤ k ∧ 0 < lam)) (eta : ℝ) {S : ℝ[X]} {n : ℕ}
    (hS : ∀ m : ℕ, n ≤ m → S.coeff m = 0) :
    ∫ t : ℝ, S.eval t * (assocCrrPoly k lam eta n).eval t / (1 + t ^ 2) ^ n
      ∂crrLineMeasure k lam eta = 0 := by
  have := isProbabilityMeasure_crrLineMeasure hk eta
  have hSev t : S.eval t = ∑ j ∈ Finset.range n, S.coeff j * t ^ j := by
    rw [S.eval_eq_sum_range]; by_cases hlt : S.natDegree < n
    · exact Finset.sum_subset (Finset.range_mono (by omega)) fun j _ h ↦ by
        rw [coeff_eq_zero_of_natDegree_lt (by rw [Finset.mem_range] at h; omega), zero_mul]
    · exact (Finset.sum_subset (Finset.range_mono (by omega)) fun j _ h ↦ by
        rw [hS j (by rw [Finset.mem_range] at h; omega), zero_mul]).symm
  have hsum t : S.eval t * (assocCrrPoly k lam eta n).eval t / (1 + t ^ 2) ^ n =
      ∑ j ∈ Finset.range n, S.coeff j *
        (t ^ j * ((assocCrrPoly k lam eta n).eval t / (t ^ 2 + 1) ^ n)) := by
    rw [hSev, Finset.sum_mul, Finset.sum_div, add_comm (1 : ℝ)]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hsum]; rw [integral_finsetSum _ fun j hj ↦ by
    simpa [mul_div_assoc, add_comm] using (integrable_poly_mul_assocCrrPoly_div hk eta
      ((natDegree_X_pow_le (n := j)).trans (by rw [Finset.mem_range] at hj; omega))).const_mul _]
  exact Finset.sum_eq_zero fun j hj ↦ by
    have hj_lt : j < n := Finset.mem_range.mp hj
    rw [integral_const_mul, crr_rational_orthogonality hk eta hj_lt.le,
      ite_eq_right_iff.mpr fun h ↦ absurd h hj_lt.ne, mul_zero]

/-- Repaired Eq. (3.7) at $n = 1$: the integral equals
$\mathcal{P}_0^{(k+1)}(b; x) = 1$ (including when $\mathcal{P}_1^{(k+1)}(b; x) \ne 1$). -/
theorem crrAssocIntegral_one {k : ℕ} {lam : ℝ}
    (hk : (k = 0 ∧ 1 / 2 < lam) ∨ (1 ≤ k ∧ 0 < lam)) (eta x : ℝ) :
    crrAssocIntegral k lam eta x 1 = (assocCrrPoly (k + 1) lam eta 0).eval x := by
  have := isProbabilityMeasure_crrLineMeasure hk eta
  have hM1 : 0 < crrMaxParam k lam 1 := crrMaxParam_pos hk le_rfl
  set c := crrCoeffC lam eta (k + 1); set μ := crrLineMeasure k lam eta
  have hQ1 : crrAssocDivDiff k lam eta x 1 = C (1 + x * c) + C (c - x) * X := by
    apply mul_left_cancel₀ (X_sub_C_ne_zero x); rw [X_sub_C_mul_crrAssocDivDiff, assocCrrPoly_one]
    apply Polynomial.funext; intro t
    simp only [pow_one, c, eval_add, eval_sub, eval_mul, eval_pow, eval_one, eval_X, eval_C]; ring
  have hint0 := integrable_poly_div_one_add_sq_pow 1 1 (by simp) μ
  have hint1 := integrable_poly_div_one_add_sq_pow X 1 (by simp) μ
  simp only [eval_one, pow_one, eval_X] at hint0 hint1
  have ht_rel : ∫ t : ℝ, t / (1 + t ^ 2) ∂μ = c * ∫ t : ℝ, 1 / (1 + t ^ 2) ∂μ := by
    have ho10 : ∫ t : ℝ, (t - c) / (1 + t ^ 2) ∂μ = 0 := by
      simpa only [assocCrrPoly_one, eval_one, one_mul, eval_sub, eval_X, eval_C, pow_one, c] using
        integral_poly_mul_assocCrrPoly_eq_zero hk eta (S := 1) (n := 1) fun m hm ↦ by
          rw [coeff_one, ite_eq_right_iff.mpr (by omega)]
    rw [show (fun t : ℝ ↦ (t - c) / (1 + t ^ 2)) = fun t : ℝ ↦ t / (1 + t ^ 2) -
        c * (1 / (1 + t ^ 2)) by ext t; ring, integral_sub hint1 (hint0.const_mul c),
      integral_const_mul] at ho10; linarith
  have h1_rel : (1 + c ^ 2) * ∫ t : ℝ, 1 / (1 + t ^ 2) ∂μ = crrMaxParam k lam 1 := by
    have ho11 := crr_rational_orthogonality hk eta (n := 1) (j := 1) le_rfl
    simp only [pow_one, assocCrrPoly_one, eval_sub, eval_X, eval_C, ↓reduceIte, crrGamma_succ,
      crrGamma_zero, mul_one, add_comm _ (1 : ℝ)] at ho11
    have h1 : ∫ t : ℝ, 1 - (1 / (1 + t ^ 2) + c * (t / (1 + t ^ 2))) ∂μ =
        1 - (∫ t : ℝ, 1 / (1 + t ^ 2) ∂μ + c * ∫ t : ℝ, t / (1 + t ^ 2) ∂μ) := by
      have hs := integral_sub (integrable_const (1 : ℝ)) (hint0.add (hint1.const_mul c)) (μ := μ)
      have ha := integral_add hint0 (hint1.const_mul c) (μ := μ)
      simp only [Pi.add_apply, integral_const_mul, show ∫ _ : ℝ, (1 : ℝ) ∂μ = 1 by simp] at hs ha
      rw [hs, ha]
    rw [show (fun t : ℝ ↦ t * ((t - c) / (1 + t ^ 2))) = fun t : ℝ ↦ 1 -
          (1 / (1 + t ^ 2) + c * (t / (1 + t ^ 2))) by
        ext t; field_simp [(by positivity : 1 + t ^ 2 ≠ 0)]; ring, h1, ht_rel] at ho11; nlinarith
  rw [crrAssocIntegral, hQ1, assocCrrPoly_zero, eval_one,
    show (fun t : ℝ ↦ (C (1 + x * c) + C (c - x) * X : ℝ[X]).eval t / (1 + t ^ 2) ^ 1) =
      fun t : ℝ ↦ (1 + x * c) * (1 / (1 + t ^ 2)) + (c - x) * (t / (1 + t ^ 2)) by
      ext t; simp [pow_one]; ring,
    integral_add (hint0.const_mul _) (hint1.const_mul _), integral_const_mul, integral_const_mul,
    ht_rel, show (1 + x * c) * ∫ t : ℝ, 1 / (1 + t ^ 2) ∂μ +
      (c - x) * (c * ∫ t : ℝ, 1 / (1 + t ^ 2) ∂μ) = crrMaxParam k lam 1 by
      linear_combination h1_rel]; field_simp [hM1.ne']

/-- **Repaired Eq. (3.7)**:
For all $n \ge 0$, the integral on the right-hand side of Eq. (3.7) equals $0$ at $n = 0$
and $\mathcal{P}_{n-1}^{(k+1)}(b; x)$ for $n \ge 1$ (correcting the printed index $n$ on the
left-hand side). -/
theorem crrAssocIntegral_eq_assocCrrPoly_pred {k : ℕ} {lam : ℝ}
    (hk : (k = 0 ∧ 1 / 2 < lam) ∨ (1 ≤ k ∧ 0 < lam)) (eta x : ℝ) (n : ℕ) :
    crrAssocIntegral k lam eta x n =
      if n = 0 then 0 else (assocCrrPoly (k + 1) lam eta (n - 1)).eval x := by
  have hlam := hlam_of_hk hk; have := isProbabilityMeasure_crrLineMeasure hk eta
  have hstep m : crrAssocIntegral k lam eta x (m + 2) =
      (x - crrCoeffC lam eta (k + m + 2)) * crrAssocIntegral k lam eta x (m + 1) -
        crrCoeffD lam (k + m + 1) * (x ^ 2 + 1) * crrAssocIntegral k lam eta x m := by
    set c := crrCoeffC lam eta (k + m + 2); set d := crrCoeffD lam (k + m + 1)
    set μ := crrLineMeasure k lam eta
    have hQ_rec : crrAssocDivDiff k lam eta x (m + 2) =
        C (x - c) * (1 + X ^ 2) * crrAssocDivDiff k lam eta x (m + 1) -
          C (d * (x ^ 2 + 1)) * (1 + X ^ 2) ^ 2 * crrAssocDivDiff k lam eta x m +
          C ((1 + x ^ 2) ^ (m + 1)) * ((1 + X ^ 2) * assocCrrPoly k lam eta (m + 1) -
            (X + C x) * assocCrrPoly k lam eta (m + 2)) := by
      apply mul_left_cancel₀ (X_sub_C_ne_zero x); apply Polynomial.funext; intro t
      have hLHS := congrArg (Polynomial.eval t) (X_sub_C_mul_crrAssocDivDiff k lam eta x (m + 2))
      have hQm1 := congrArg (Polynomial.eval t) (X_sub_C_mul_crrAssocDivDiff k lam eta x (m + 1))
      have hQm := congrArg (Polynomial.eval t) (X_sub_C_mul_crrAssocDivDiff k lam eta x m)
      have hPt := congrArg (Polynomial.eval t) (assocCrrPoly_succ_succ k lam eta m)
      have hPx := congrArg (Polynomial.eval x) (assocCrrPoly_succ_succ k lam eta m)
      simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_one, eval_X, eval_C]
        at hLHS hQm1 hQm hPt hPx ⊢; dsimp only [c, d]
      linear_combination hLHS - (x - c) * (1 + t ^ 2) * hQm1 +
        d * (x ^ 2 + 1) * (1 + t ^ 2) ^ 2 * hQm + ((1 + x ^ 2) ^ (m + 2) +
          (1 + x ^ 2) ^ (m + 1) * (t + x) * (t - x)) * hPt - (1 + t ^ 2) ^ (m + 2) * hPx
    have hQm1_int := integrable_poly_div_one_add_sq_pow (crrAssocDivDiff k lam eta x (m + 1))
      (m + 1) (natDegree_crrAssocDivDiff_le hlam eta x (m + 1)) μ
    have hQm_int := integrable_poly_div_one_add_sq_pow (crrAssocDivDiff k lam eta x m)
      m (natDegree_crrAssocDivDiff_le hlam eta x m) μ
    have hPm1_int := integrable_poly_mul_assocCrrPoly_div hk eta (S := 1) (n := m + 1) (by simp)
    have htx_deg : (X + C x : ℝ[X]).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (max_le natDegree_X_le (by simp))
    have hPm2_int := integrable_poly_mul_assocCrrPoly_div hk eta (S := X + C x) (n := m + 2)
      (htx_deg.trans (by omega))
    let f1 t := (x - c) * ((crrAssocDivDiff k lam eta x (m + 1)).eval t / (1 + t ^ 2) ^ (m + 1))
    let f2 t := d * (x ^ 2 + 1) * ((crrAssocDivDiff k lam eta x m).eval t / (1 + t ^ 2) ^ m)
    let f3 t := (1 + x ^ 2) ^ (m + 1) *
      ((1 : ℝ[X]).eval t * (assocCrrPoly k lam eta (m + 1)).eval t / (1 + t ^ 2) ^ (m + 1) -
        (X + C x : ℝ[X]).eval t * (assocCrrPoly k lam eta (m + 2)).eval t / (1 + t ^ 2) ^ (m + 2))
    have hsplit : (fun t : ℝ ↦ (crrAssocDivDiff k lam eta x (m + 2)).eval t /
        (1 + t ^ 2) ^ (m + 2)) = (f1 - f2) + f3 := by
      ext t; rw [hQ_rec]; simp only [Pi.add_apply, Pi.sub_apply, f1, f2, f3, eval_add, eval_sub,
        eval_mul, eval_pow, eval_one, eval_X, eval_C, pow_succ (1 + t ^ 2) (m + 1),
        pow_succ (1 + t ^ 2) m]; field_simp [(by positivity : 1 + t ^ 2 ≠ 0)]
    have hf1 := hQm1_int.const_mul (x - c); have hf2 := hQm_int.const_mul (d * (x ^ 2 + 1))
    have h_int : ∫ t : ℝ, (f1 - f2 + f3) t ∂μ =
        (∫ t : ℝ, f1 t ∂μ - ∫ t : ℝ, f2 t ∂μ) + ∫ t : ℝ, f3 t ∂μ :=
      (integral_add (hf1.sub hf2) ((hPm1_int.sub hPm2_int).const_mul _)).trans
        (congrArg (· + _) (integral_sub hf1 hf2))
    rw [crrAssocIntegral, crrAssocIntegral, crrAssocIntegral, hsplit, h_int]
    dsimp only [f1, f2, f3]; rw [integral_const_mul, integral_const_mul, integral_const_mul,
      integral_sub hPm1_int hPm2_int,
      integral_poly_mul_assocCrrPoly_eq_zero hk eta (S := 1) (n := m + 1)
        (fun r hr ↦ by rw [coeff_one, ite_eq_right_iff.mpr (by omega)]),
      integral_poly_mul_assocCrrPoly_eq_zero hk eta (S := X + C x) (n := m + 2)
        (fun r hr ↦ coeff_eq_zero_of_natDegree_lt (htx_deg.trans_lt (by omega))),
      sub_zero, mul_zero, add_zero]; ring
  induction n using Nat.strong_induction_on with | ind n ih =>
    rcases n with _ | _ | _ | r
    · simp [crrAssocIntegral_zero]
    · simp [crrAssocIntegral_one hk eta x]
    · rw [hstep 0, ih 1 (by omega), ih 0 (by omega)]; simp [assocCrrPoly_zero, assocCrrPoly_one]
    · rw [show r + 1 + 1 + 1 = (r + 1) + 2 by omega, hstep (r + 1), ih (r + 2) (by omega),
        ih (r + 1) (by omega), ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
        ite_eq_right_iff.mpr (by omega), show r + 1 + 2 - 1 = r + 2 by omega,
        show r + 2 - 1 = r + 1 by omega, show r + 1 - 1 = r by omega,
        assocCrrPoly_succ_succ (k + 1) lam eta r]
      simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_one, eval_X, eval_C,
        show k + (r + 1) + 2 = k + 1 + r + 2 by omega,
        show k + (r + 1) + 1 = k + 1 + r + 1 by omega]

/-! ### 3. Source Discrepancy Counterexamples -/

/-- Erroneous Verblunsky coefficient formula printed in Theorem 3.4 of
`arXiv:2212.02260v3`, which omits the factor of `2` multiplying $M_n^{(\lambda; k)}$. -/
noncomputable def printedCrrVerblunskyBeta (k : ℕ) (lam eta : ℝ) (m : ℕ) : ℂ :=
  (1 / crrTau k lam eta m) * ((1 - (crrMaxParam k lam (m + 1) : ℂ) -
    Complex.I * (crrCoeffC lam eta (k + m + 1) : ℂ)) /
      (1 - Complex.I * (crrCoeffC lam eta (k + m + 1) : ℂ)))

/-- Definitional unfolding of `printedCrrVerblunskyBeta`. -/
theorem printedCrrVerblunskyBeta_def (k : ℕ) (lam eta : ℝ) (m : ℕ) :
    printedCrrVerblunskyBeta k lam eta m = (1 / crrTau k lam eta m) *
      ((1 - (crrMaxParam k lam (m + 1) : ℂ) -
        Complex.I * (crrCoeffC lam eta (k + m + 1) : ℂ)) /
          (1 - Complex.I * (crrCoeffC lam eta (k + m + 1) : ℂ))) := (rfl)

/-- **Source Erratum (missing factor of `2` in Theorem 3.4)**:
At $k = 0$, $\lambda = 1 > 1/2$, $\eta = 0$, the OPUC measure $\nu^{(1; 0)}$ is normalized
Lebesgue measure on the unit circle with $\beta_0^{(1; 0)} = 0$ and $\alpha_1(\nu^{(1; 0)}) = 0$,
whereas the printed formula in Theorem 3.4 yields $1/2 \ne 0$. -/
theorem erratum1_verblunskyBeta_counterexample :
    printedCrrVerblunskyBeta 0 1 0 0 = 1 / 2 ∧ crrVerblunskyBeta 0 1 0 0 = 0 ∧
      printedCrrVerblunskyBeta 0 1 0 0 ≠ crrVerblunskyBeta 0 1 0 0 ∧
      verblunskyAlpha (crrOpucMeasure 0 1 0) 1 = 0 ∧
      verblunskyAlpha (crrOpucMeasure 0 1 0) 1 ≠
        -starRingEnd ℂ (printedCrrVerblunskyBeta 0 1 0 0) := by
  have hk : (0 = 0 ∧ (1 / 2 : ℝ) < 1) ∨ (1 ≤ (0 : ℕ) ∧ (0 : ℝ) < 1) := Or.inl ⟨rfl, by norm_num⟩
  have hM1 : crrMaxParam 0 1 1 = 1 / 2 := by rw [crrMaxParam_def]; norm_num
  have hp : printedCrrVerblunskyBeta 0 1 0 0 = 1 / 2 := by
    simp [printedCrrVerblunskyBeta, crrTau_zero, hM1]; norm_num
  have ha : verblunskyAlpha (crrOpucMeasure 0 1 0) 1 = 0 := by
    rw [verblunskyAlpha_crrOpucMeasure hk 0 0, crrVerblunskyAlpha_eq, crrTau_zero, hM1]; norm_num
  have ht : crrVerblunskyBeta 0 1 0 0 = 0 := by simp [crrVerblunskyBeta_def, crrTau_zero, hM1]
  exact ⟨hp, ht, by rw [hp, ht]; norm_num, ha, by rw [hp, ha]; norm_num⟩

/-- **Source Erratum (index shift in Eq. (3.7), `n = 0` case)**:
Eq. (3.7) prints $\mathcal{P}_n^{(k+1)}(b; x)$ on the left-hand side.
At $n = 0$, the printed left-hand side is $\mathcal{P}_0^{(k+1)}(b; x) = 1$, while the integral
vanishes. -/
theorem erratum2_associated_eq_counterexample_zero (k : ℕ) (lam eta x : ℝ) :
    crrAssocIntegral k lam eta x 0 = 0 ∧ (assocCrrPoly (k + 1) lam eta 0).eval x = 1 ∧
      crrAssocIntegral k lam eta x 0 ≠ (assocCrrPoly (k + 1) lam eta 0).eval x := by
  rw [crrAssocIntegral_zero, assocCrrPoly_zero, eval_one]; exact ⟨rfl, rfl, zero_ne_one⟩

/-- **Source Erratum (index shift in Eq. (3.7), `n = 1` case)**:
At $n = 1$, $k = 0$, $\lambda = 1$, $\eta = 0$, $x = 2$, the integral in Eq. (3.7) equals
$\mathcal{P}_0^{(1)}(1; 2) = 1$, whereas the printed left-hand side is
$\mathcal{P}_1^{(1)}(1; 2) = 2 \ne 1$. -/
theorem erratum2_associated_eq_counterexample_one :
    crrAssocIntegral 0 1 0 2 1 = 1 ∧ (assocCrrPoly 1 1 0 0).eval 2 = 1 ∧
      (assocCrrPoly 1 1 0 1).eval 2 = 2 ∧
      crrAssocIntegral 0 1 0 2 1 ≠ (assocCrrPoly 1 1 0 1).eval 2 := by
  have hk : (0 = 0 ∧ (1 / 2 : ℝ) < 1) ∨ (1 ≤ (0 : ℕ) ∧ (0 : ℝ) < 1) := Or.inl ⟨rfl, by norm_num⟩
  have h1 : crrAssocIntegral 0 1 0 2 1 = 1 := by
    rw [crrAssocIntegral_one hk 0 2, assocCrrPoly_zero, eval_one]
  have hp1 : (assocCrrPoly 1 1 0 1).eval 2 = 2 := by
    rw [assocCrrPoly_one, show (1 + 1 : ℕ) = 1 + 1 from rfl, crrCoeffC_succ]; simp
  exact ⟨h1, by rw [assocCrrPoly_zero, eval_one], hp1, by rw [h1, hp1]; norm_num⟩

end Theorem34AndErrata

end Papers.arxiv_2212_02260

end
