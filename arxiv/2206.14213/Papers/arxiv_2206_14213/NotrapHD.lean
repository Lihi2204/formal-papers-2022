module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas PD Sawaya, Joonsuk Huh, "Improved
   resource-tunable near-term quantum algorithms for transition probabilities, with applications
   in physics and variational quantum linear algebra", arXiv:2206.14213,
   https://arxiv.org/abs/2206.14213, DOI: https://doi.org/10.1002/qute.202300042. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2206_14213.ExpSeries

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# High-Depth Exponentiation & Extrapolation Algorithm: NOTraP-HD (`arXiv:2206.14213`)

Formalizes Section 3.2 and Section 3.3 of
Nicolas PD Sawaya and Joonsuk Huh (`arXiv:2206.14213`), building on `ExpSeries` and
`PaperLib.NumericalAnalysis.RichardsonExtrapolation`:

- Exact NOTraP-HD observable `f(τ) = f⁻(τ) + f⁺(τ)` (Eq. `\eqref{eq:f_expan}`): `[0, 1]`
  bounds on `f±(τ)`, exact evenness, all-orders convergent power series, and explicit `O(τ⁸)`
  expansion `f(τ) = 2 τ² |⟨a|A|b⟩|² + τ⁴ K₄ + τ⁶ K₆ + O(τ⁸)`.
- Un-orthogonalized contamination identity (`main.tex:407`): without Lemmas 1--2, the quadratic
  term is contaminated by `-2 τ² Re(⟨b|A²|a⟩ ⟨a|b⟩)`.
- First-order Suzuki--Trotter and general 1st-order approximation expansions (`main.tex:414-423`):
  `f̃(τ) = 2 τ² |⟨a|A|b⟩|² + τ⁴ K̃₄ + O(τ⁶)`.
- Explicit `2 × 2` Richardson Vandermonde matrix `T` and inverse `V = T⁻¹` (`main.tex:438-463`),
  four-circuit estimator `Q'` (Eq. `\eqref{eq:Qestimator}`), `O(τ₁⁴)` extrapolation error
  convergence, exact equivalence at `τ₀ = τ₁ / √2` with `NumericalAnalysis.dyadicRichardson 2`,
  and arbitrary-`n_τ` `O(τ^(2 n_τ))` Richardson convergence via
  `evenSeries_richardsonCombine_isBigO`.
- Exact optimality proof that `V₀₀(τ₀, τ₁)` is uniquely minimized on `(0, τ₁)` at
  `τ₀ = τ₁ / √2` (`main.tex:501`).
- Exact measurement-variance propagation (Eq. `\eqref{eq:Qmeasuncert}`, `main.tex:487-499`) and
  `[0, 1]`-observable variance bound `Var ≤ 1/4 ≤ 1` (`main.tex:265`).

## Main definitions

- `notrapHDMinus`, `notrapHDPlus`, `notrapHDFunc`, `notrapHDApproxFunc`.
- `notrapHDCoeff`, `trotterEvenCoeff`.
- `richardsonT`, `richardsonV`, `notrapHDEstimator`.

## Main results

- `notrapHD_mem_Icc_of_unit`, `hasSum_notrapHDFunc`, `notrapHDFunc_asymptotics_eight`.
- `unorthogonalized_exp_asymptotics`.
- `notrapHDApproxFunc_trotter_asymptotics_six`, `notrapHDApproxFunc_general_asymptotics_six`.
- `richardsonT_mul_richardsonV`, `notrapHD_extrapError_eq`, `notrapHD_extrapError_isBigO`.
- `notrapHDEstimator_eq_dyadicRichardson_two`, `notrapHD_richardsonCombine_isBigO`,
  `trotter_richardsonCombine_isBigO`.
- `richardsonV_zero_zero_ge_min`, `richardsonV_zero_zero_eq_min_iff`.
- `variance_le_quarter_of_mem_Icc`, `sampleMean_variance_eq`, `notrapHD_variance_estimator`.
-/

public section

namespace Papers.arxiv_2206_14213

open Asymptotics Complex Filter Matrix MeasureTheory NormedSpace ProbabilityTheory
open scoped BigOperators Matrix.Norms.L2Operator Topology

/-! ### NOTraP-HD Definitions and Asymptotic Expansions (Section 3.2, `main.tex:389-425`) -/

section NotrapHDExpansions

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Negative-time overlap `f⁻(τ) = |⟨acute a | exp (-i τ dot A) | grave b⟩|²` (`main.tex:469`). -/
noncomputable def notrapHDMinus (a b : EuclideanSpace ℂ ι) (A : Matrix ι ι ℂ) (τ : ℝ) : ℝ :=
  transProb (acuteState a) (graveState b) (NormedSpace.exp ((-Complex.I * (τ : ℂ)) • dotOp A))

/-- Positive-time overlap `f⁺(τ) = |⟨acute a | exp (+i τ dot A) | grave b⟩|²` (`main.tex:470`). -/
noncomputable def notrapHDPlus (a b : EuclideanSpace ℂ ι) (A : Matrix ι ι ℂ) (τ : ℝ) : ℝ :=
  transProb (acuteState a) (graveState b) (NormedSpace.exp ((Complex.I * (τ : ℂ)) • dotOp A))

/-- Symmetrized NOTraP-HD observable `f(τ) = f⁻(τ) + f⁺(τ)` (Eq. `\eqref{eq:f_expan}`,
`main.tex:403,468`). -/
noncomputable def notrapHDFunc (a b : EuclideanSpace ℂ ι) (A : Matrix ι ι ℂ) (τ : ℝ) : ℝ :=
  notrapHDMinus a b A τ + notrapHDPlus a b A τ

/-- Symmetrized approximate NOTraP-HD observable `f̃(τ) = |⟨acute a | Ũ(τ) | grave b⟩|² +
|⟨acute a | Ũ(-τ) | grave b⟩|²` (`main.tex:419`). -/
noncomputable def notrapHDApproxFunc (a b : EuclideanSpace ℂ ι)
    (U : ℝ → Matrix (Bool × ι) (Bool × ι) ℂ) (τ : ℝ) : ℝ :=
  transProb (acuteState a) (graveState b) (U τ) + transProb (acuteState a) (graveState b) (U (-τ))

/-- Formula for `notrapHDMinus`. -/
theorem notrapHDMinus_eq_transProb (a b : EuclideanSpace ℂ ι) (A : Matrix ι ι ℂ) (τ : ℝ) :
    notrapHDMinus a b A τ =
      transProb (acuteState a) (graveState b)
        (NormedSpace.exp ((-Complex.I * (τ : ℂ)) • dotOp A)) := by
  rfl

/-- Formula for `notrapHDPlus`. -/
theorem notrapHDPlus_eq_transProb (a b : EuclideanSpace ℂ ι) (A : Matrix ι ι ℂ) (τ : ℝ) :
    notrapHDPlus a b A τ =
      transProb (acuteState a) (graveState b)
        (NormedSpace.exp ((Complex.I * (τ : ℂ)) • dotOp A)) := by
  rfl

/-- Formula for `notrapHDFunc` as the sum `f⁻(τ) + f⁺(τ)`. -/
theorem notrapHDFunc_eq_add (a b : EuclideanSpace ℂ ι) (A : Matrix ι ι ℂ) (τ : ℝ) :
    notrapHDFunc a b A τ = notrapHDMinus a b A τ + notrapHDPlus a b A τ := by
  rfl

/-- Formula for `notrapHDApproxFunc`. -/
theorem notrapHDApproxFunc_eq_add (a b : EuclideanSpace ℂ ι)
    (U : ℝ → Matrix (Bool × ι) (Bool × ι) ℂ) (τ : ℝ) :
    notrapHDApproxFunc a b U τ =
      transProb (acuteState a) (graveState b) (U τ) +
        transProb (acuteState a) (graveState b) (U (-τ)) := by
  rfl

/-- `f⁻(τ)` and `f⁺(τ)` lie in `[0, 1]` for unit states and Hermitian `A`. -/
theorem notrapHD_mem_Icc_of_unit {a b : EuclideanSpace ℂ ι} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (τ : ℝ) :
    notrapHDMinus a b A τ ∈ Set.Icc 0 1 ∧ notrapHDPlus a b A τ ∈ Set.Icc 0 1 := by
  have ha' : ‖acuteState a‖ = 1 := by rw [norm_acuteState, ha]
  have hb' : ‖graveState b‖ = 1 := by rw [norm_graveState, hb]
  exact ⟨⟨transProb_nonneg _ _ _,
      transProb_le_one_of_mem_unitaryGroup ha' hb'
        (exp_neg_I_smul_mem_unitaryGroup (dotOp_isHermitian hA) τ)⟩,
    ⟨transProb_nonneg _ _ _,
      transProb_le_one_of_mem_unitaryGroup ha' hb'
        (exp_pos_I_smul_mem_unitaryGroup (dotOp_isHermitian hA) τ)⟩⟩

/-- `notrapHDFunc` is an even function of `τ`. -/
theorem notrapHDFunc_neg (a b : EuclideanSpace ℂ ι) (A : Matrix ι ι ℂ) (τ : ℝ) :
    notrapHDFunc a b A (-τ) = notrapHDFunc a b A τ := by
  simp only [notrapHDFunc, notrapHDMinus, notrapHDPlus, Complex.ofReal_neg, mul_neg, neg_mul,
    neg_neg]
  ring

/-- `notrapHDApproxFunc` is an even function of `τ`. -/
theorem notrapHDApproxFunc_neg (a b : EuclideanSpace ℂ ι)
    (U : ℝ → Matrix (Bool × ι) (Bool × ι) ℂ) (τ : ℝ) :
    notrapHDApproxFunc a b U (-τ) = notrapHDApproxFunc a b U τ := by
  simp only [notrapHDApproxFunc, neg_neg]
  ring

/-- Exact even power-series coefficients of `notrapHDFunc a b A τ`. -/
noncomputable def notrapHDCoeff (a b : EuclideanSpace ℂ ι) (A : Matrix ι ι ℂ) (m : ℕ) : ℝ :=
  symmEvenCoeff a b (expProdCoeff [(-Complex.I) • dotOp A]) m

/-- Constant (`m = 0`) coefficient of `notrapHDFunc` vanishes identically. -/
theorem notrapHDCoeff_zero (a b : EuclideanSpace ℂ ι) (A : Matrix ι ι ℂ) :
    notrapHDCoeff a b A 0 = 0 :=
  symmEvenCoeff_zero a b (expProdCoeff_zero _)

/-- Leading quadratic coefficient of `notrapHDFunc`: `K₂ = 2 * |⟨a | A | b⟩|²`. -/
theorem notrapHDCoeff_one (a b : EuclideanSpace ℂ ι) (A : Matrix ι ι ℂ) :
    notrapHDCoeff a b A 1 = 2 * transProb a b A :=
  symmEvenCoeff_one a b (expProdCoeff_zero _) (by simp [expProdCoeff_one])

/-- Exact fourth-order (`τ⁴`) coefficient of `notrapHDFunc` (Eq. `\eqref{eq:f_expan}`,
`main.tex:403`): `K₄ = -(2 / 3) * Re(⟨a | A | b⟩ * conj ⟨a | A³ | b⟩)`. -/
theorem notrapHDCoeff_two (a b : EuclideanSpace ℂ ι) (A : Matrix ι ι ℂ) :
    notrapHDCoeff a b A 2 = -(2 / 3 : ℝ) * (transAmp a b A * star (transAmp a b (A ^ 3))).re := by
  unfold notrapHDCoeff
  have hD : ∀ n : ℕ, expProdCoeff [(-Complex.I) • dotOp A] n =
      ((n.factorial : ℂ)⁻¹ * (-Complex.I) ^ n) • (dotOp A) ^ n := by
    intro n
    rw [expProdCoeff_singleton, smul_pow, smul_smul]
  have hc0 : transAmp (acuteState a) (graveState b) (expProdCoeff [(-Complex.I) • dotOp A] 0) =
      0 := by
    rw [expProdCoeff_zero, transAmp_one, inner_acuteState_graveState]
  have hc1 : transAmp (acuteState a) (graveState b) (expProdCoeff [(-Complex.I) • dotOp A] 1) =
      -Complex.I * transAmp a b A := by
    rw [hD 1, transAmp_smul, pow_one, pow_one, transAmp_dotOp]
    simp
  have hc2 : transAmp (acuteState a) (graveState b) (expProdCoeff [(-Complex.I) • dotOp A] 2) =
      0 := by
    rw [hD 2, transAmp_smul, show (2 : ℕ) = 2 * 1 by rfl, transAmp_dotOp_pow_even, mul_zero]
  have hc3 : transAmp (acuteState a) (graveState b) (expProdCoeff [(-Complex.I) • dotOp A] 3) =
      (Complex.I / 6) * transAmp a b (A ^ 3) := by
    rw [hD 3, transAmp_smul, show (3 : ℕ) = 2 * 1 + 1 by rfl, transAmp_dotOp_pow_odd]
    congr 1
    have hI3 : (-Complex.I) ^ 3 = Complex.I := by
      rw [pow_succ, pow_two]
      simp
    rw [hI3]
    norm_num [Nat.factorial]
    ring
  have hc4 : transAmp (acuteState a) (graveState b) (expProdCoeff [(-Complex.I) • dotOp A] 4) =
      0 := by
    rw [hD 4, transAmp_smul, show (4 : ℕ) = 2 * 2 by rfl, transAmp_dotOp_pow_even, mul_zero]
  have hsymm := symmEvenCoeff_two a b hc0 hc2 hc4
  rw [hsymm, hc1, hc3]
  simp only [star_mul', Complex.star_def, map_div₀, map_neg, map_ofNat, Complex.conj_I,
    Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
    Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.conj_re, Complex.conj_im]
  ring

/-- Absolute summability of `notrapHDCoeff a b A`. -/
theorem summable_abs_notrapHDCoeff (a b : EuclideanSpace ℂ ι) (A : Matrix ι ι ℂ) :
    Summable fun m : ℕ ↦ |notrapHDCoeff a b A m| := by
  have hD : Summable fun n : ℕ ↦ ‖expProdCoeff [(-Complex.I) • dotOp A] n‖ := by
    simpa using summable_norm_expProdCoeff [(-Complex.I) • dotOp A] 1
  exact summable_abs_symmEvenCoeff a b hD

/-- All-orders exact convergent even power series for `notrapHDFunc` (`main.tex:401-406`). -/
theorem hasSum_notrapHDFunc (a b : EuclideanSpace ℂ ι) (A : Matrix ι ι ℂ) (τ : ℝ) :
    HasSum (fun m : ℕ ↦ notrapHDCoeff a b A m * τ ^ (2 * m)) (notrapHDFunc a b A τ) := by
  set B : Matrix (Bool × ι) (Bool × ι) ℂ := (-Complex.I) • dotOp A
  set U : ℝ → Matrix (Bool × ι) (Bool × ι) ℂ :=
    fun t ↦ NormedSpace.exp ((-Complex.I * (t : ℂ)) • dotOp A)
  have hUeq : ∀ t : ℝ, NormedSpace.exp ((t : ℂ) • B) = U t := fun t ↦ by
    simp only [U, B, smul_smul, mul_comm]
  have hpos : HasSum (fun n : ℕ ↦ (τ : ℂ) ^ n • expProdCoeff [B] n) (U τ) := by
    have h := hasSum_expProdCoeff [B] τ
    simp only [List.map_singleton, List.prod_singleton, hUeq] at h
    exact h
  have hneg : HasSum (fun n : ℕ ↦ ((-τ : ℝ) : ℂ) ^ n • expProdCoeff [B] n) (U (-τ)) := by
    have h := hasSum_expProdCoeff [B] (-τ)
    simp only [List.map_singleton, List.prod_singleton, hUeq] at h
    exact h
  have hnorm : Summable fun n : ℕ ↦ ‖expProdCoeff [B] n‖ * |τ| ^ n := by
    have h := summable_norm_expProdCoeff [B] τ
    refine h.congr fun n ↦ ?_
    rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_comm]
  have hsymm := hasSum_symmTransProb a b hpos hneg hnorm
  have hUval : transProb (acuteState a) (graveState b) (U τ) +
      transProb (acuteState a) (graveState b) (U (-τ)) = notrapHDFunc a b A τ := by
    simp only [notrapHDFunc, notrapHDMinus, notrapHDPlus, U, Complex.ofReal_neg, mul_neg, neg_mul,
      neg_neg]
  rwa [hUval] at hsymm

/-- All-orders truncation of `notrapHDFunc` at any even order `2M`:
`f(τ) - (2 τ² |⟨a|A|b⟩|² + ∑_{m=2}^M K_{2m} τ^(2m)) = O(τ^(2M+2))` as `τ → 0`. -/
theorem notrapHDFunc_asymptotics_order (a b : EuclideanSpace ℂ ι) (A : Matrix ι ι ℂ) (M : ℕ) :
    (fun τ : ℝ ↦ notrapHDFunc a b A τ -
      ∑ m ∈ Finset.Icc 1 M, notrapHDCoeff a b A m * τ ^ (2 * m)) =O[𝓝 (0 : ℝ)]
      (fun τ : ℝ ↦ τ ^ (2 * M + 2)) := by
  have hD : Summable fun n : ℕ ↦ ‖expProdCoeff [(-Complex.I) • dotOp A] n‖ := by
    simpa using summable_norm_expProdCoeff [(-Complex.I) • dotOp A] 1
  exact evenSeries_truncation_isBigO
    (symmEvenCoeff_zero a b (expProdCoeff_zero _))
    (summable_abs_symmEvenCoeff a b hD)
    (fun τ _ ↦ hasSum_notrapHDFunc a b A τ) M

/-- **Eq. `\eqref{eq:f_expan}` (`main.tex:401-406`)**:
`f(τ) = 2 τ² |⟨a | A | b⟩|² + τ⁴ K₄ + τ⁶ K₆ + O(τ⁸)` as `τ → 0`. -/
theorem notrapHDFunc_asymptotics_eight (a b : EuclideanSpace ℂ ι) (A : Matrix ι ι ℂ) :
    (fun τ : ℝ ↦ notrapHDFunc a b A τ -
      (2 * τ ^ 2 * transProb a b A + notrapHDCoeff a b A 2 * τ ^ 4 +
        notrapHDCoeff a b A 3 * τ ^ 6)) =O[𝓝 (0 : ℝ)] (fun τ : ℝ ↦ τ ^ 8) := by
  have h := notrapHDFunc_asymptotics_order a b A 3
  have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
  refine h.congr' (Eventually.of_forall fun τ ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  rw [hIcc]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton, notrapHDCoeff_one]
  ring

/-- **Un-orthogonalized contamination identity (`main.tex:407`)**: without the ancilla
orthogonalization of Lemmas 1--2, the quadratic term of
`|⟨a | e^(-i τ A) | b⟩|² + |⟨a | e^(+i τ A) | b⟩|²` is contaminated by
`-2 τ² Re(⟨b | A² | a⟩ ⟨a | b⟩)` (plus constant term `2 |⟨a | b⟩|²`). -/
theorem unorthogonalized_exp_asymptotics (a b : EuclideanSpace ℂ ι) {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) :
    (fun τ : ℝ ↦
      (transProb a b (NormedSpace.exp ((-Complex.I * (τ : ℂ)) • A)) +
        transProb a b (NormedSpace.exp ((Complex.I * (τ : ℂ)) • A))) -
      (2 * ‖inner ℂ a b‖ ^ 2 +
        2 * τ ^ 2 * (transProb a b A - (transAmp b a (A ^ 2) * inner ℂ a b).re))) =O[𝓝 (0 : ℝ)]
      (fun τ : ℝ ↦ τ ^ 4) := by
  set B : Matrix ι ι ℂ := (-Complex.I) • A
  have hBeq : ∀ t : ℝ, NormedSpace.exp ((t : ℂ) • B) =
      NormedSpace.exp ((-Complex.I * (t : ℂ)) • A) := fun t ↦ by
    simp only [B, smul_smul, mul_comm]
  have hhas : ∀ τ : ℝ, HasSum (fun n : ℕ ↦ (τ : ℂ) ^ n • expProdCoeff [B] n)
      (NormedSpace.exp ((-Complex.I * (τ : ℂ)) • A)) := fun τ ↦ by
    have h := hasSum_expProdCoeff [B] τ
    simp only [List.map_singleton, List.prod_singleton, hBeq] at h
    exact h
  set L := transAmpCLM a b
  set c : ℕ → ℂ := fun n ↦ transAmp a b (expProdCoeff [B] n)
  have hc0 : c 0 = inner ℂ a b := by simp [c, expProdCoeff_zero]
  have hc1 : c 1 = -Complex.I * transAmp a b A := by
    rw [show c 1 = transAmp a b (expProdCoeff [B] 1) from rfl, expProdCoeff_one,
      List.sum_singleton, transAmp_smul]
  have hc2 : c 2 = -(1 / 2 : ℂ) * transAmp a b (A ^ 2) := by
    rw [show c 2 = transAmp a b (expProdCoeff [B] 2) from rfl, expProdCoeff_singleton,
      transAmp_smul]
    simp only [B, smul_pow, transAmp_smul, Nat.factorial_two, Nat.cast_ofNat]
    have hI2 : (-Complex.I) ^ 2 = -1 := by simp
    rw [hI2]
    ring
  have hA2H : (A ^ 2).IsHermitian := by
    rw [Matrix.IsHermitian, pow_two, conjTranspose_mul, hA.eq]
  have hsum_c_norm : ∀ τ : ℝ, Summable fun n : ℕ ↦ ‖(τ : ℂ) ^ n * c n‖ := fun τ ↦ by
    have hBnorm := summable_norm_expProdCoeff [B] τ
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (hBnorm.mul_left (‖a‖ * ‖b‖))
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, norm_smul, norm_pow,
      Complex.norm_real, Real.norm_eq_abs]
    have h := norm_transAmp_le a b (expProdCoeff [B] n)
    calc |τ| ^ n * ‖c n‖ ≤ |τ| ^ n * (‖a‖ * ‖expProdCoeff [B] n‖ * ‖b‖) :=
          mul_le_mul_of_nonneg_left h (pow_nonneg (abs_nonneg τ) n)
      _ = ‖a‖ * ‖b‖ * (|τ| ^ n * ‖expProdCoeff [B] n‖) := by ring
  set K : ℕ → ℝ := fun m ↦ 2 * ∑ j ∈ Finset.range (2 * m + 1), (c j * star (c (2 * m - j))).re
  have hK0 : K 0 = 2 * ‖inner ℂ a b‖ ^ 2 := by
    simp [K, hc0, Complex.mul_re, Complex.sq_norm, Complex.normSq_apply]
  have hK1 : K 1 = 2 * (transProb a b A - (transAmp b a (A ^ 2) * inner ℂ a b).re) := by
    simp only [K, Nat.mul_one, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, hc0, hc1, hc2]
    have hstarA2 : star (transAmp a b (A ^ 2)) = transAmp b a (A ^ 2) :=
      star_transAmp_of_isHermitian a b hA2H
    have hre1 : (inner ℂ a b * star (-(1 / 2 : ℂ) * transAmp a b (A ^ 2))).re =
        -(1 / 2 : ℝ) * (transAmp b a (A ^ 2) * inner ℂ a b).re := by
      rw [star_mul, hstarA2]
      have hhalf : star (-(1 / 2 : ℂ)) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) := by simp
      rw [hhalf]
      have heq : inner ℂ a b * (transAmp b a (A ^ 2) * ((-(1 / 2 : ℝ) : ℝ) : ℂ)) =
          ((-(1 / 2 : ℝ) : ℝ) : ℂ) * (transAmp b a (A ^ 2) * inner ℂ a b) := by ring
      rw [heq, Complex.re_ofReal_mul]
    have hre2 : (-(1 / 2 : ℂ) * transAmp a b (A ^ 2) * star (inner ℂ a b)).re =
        -(1 / 2 : ℝ) * (transAmp b a (A ^ 2) * inner ℂ a b).re := by
      have hswap : ∀ u v : ℂ, (u * star v).re = (v * star u).re := fun u v ↦ by
        simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
        ring
      rw [hswap, hre1]
    have hre_mid : (-Complex.I * transAmp a b A * star (-Complex.I * transAmp a b A)).re =
        transProb a b A := by
      simp [transProb_eq_norm_sq, Complex.mul_re, Complex.sq_norm, Complex.normSq_apply]
    rw [hre1, hre2, hre_mid]
    ring
  have hhasK : ∀ τ : ℝ, HasSum (fun m : ℕ ↦ K m * τ ^ (2 * m))
      (transProb a b (NormedSpace.exp ((-Complex.I * (τ : ℂ)) • A)) +
        transProb a b (NormedSpace.exp ((Complex.I * (τ : ℂ)) • A))) := by
    intro τ
    have hpos : HasSum (fun n : ℕ ↦ (τ : ℂ) ^ n * c n)
        (transAmp a b (NormedSpace.exp ((-Complex.I * (τ : ℂ)) • A))) := by
      have h := (hhas τ).map L L.continuous
      rw [transAmpCLM_apply] at h
      exact h.congr_fun fun n ↦ by simp [L, c, map_smul, smul_eq_mul]
    have hneg : HasSum (fun n : ℕ ↦ ((-τ : ℝ) : ℂ) ^ n * c n)
        (transAmp a b (NormedSpace.exp ((Complex.I * (τ : ℂ)) • A))) := by
      have h := (hhas (-τ)).map L L.continuous
      rw [transAmpCLM_apply] at h
      have hsign : (-Complex.I * ((-τ : ℝ) : ℂ)) = Complex.I * (τ : ℂ) := by
        push_cast; ring
      rw [hsign] at h
      exact h.congr_fun fun n ↦ by simp [L, c, map_smul, smul_eq_mul]
    simpa [K, transProb_eq_norm_sq] using hasSum_symm_norm_sq_series hpos hneg (hsum_c_norm τ)
  have hKsum : Summable fun m : ℕ ↦ |K m| := by
    have hc1norm : Summable fun n : ℕ ↦ ‖c n‖ := by simpa using hsum_c_norm 1
    have hc1norm' : Summable fun n : ℕ ↦ ‖‖c n‖‖ := by simpa using hc1norm
    have hconv := (hasSum_sum_range_mul_of_summable_norm (f := fun n ↦ ‖c n‖)
      (g := fun n ↦ ‖c n‖) hc1norm' hc1norm').summable
    have heven : Function.Injective (fun m : ℕ ↦ 2 * m) := by
      intro x y h; dsimp only at h; omega
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun m ↦ ?_)
      ((hconv.comp_injective heven).mul_left 2)
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    calc |∑ j ∈ Finset.range (2 * m + 1), (c j * star (c (2 * m - j))).re|
        ≤ ∑ j ∈ Finset.range (2 * m + 1), |(c j * star (c (2 * m - j))).re| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range (2 * m + 1), ‖c j‖ * ‖c (2 * m - j)‖ :=
          Finset.sum_le_sum fun j _ ↦ by
            calc |(c j * star (c (2 * m - j))).re|
                ≤ ‖c j * star (c (2 * m - j))‖ := Complex.abs_re_le_norm _
              _ = ‖c j‖ * ‖c (2 * m - j)‖ := by rw [norm_mul, norm_star]
  set K' : ℕ → ℝ := fun m ↦ if m = 0 then 0 else K m
  have hK'sum : Summable fun m : ℕ ↦ |K' m| :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
      (fun m ↦ by by_cases hm : m = 0 <;> simp [K', hm]) hKsum
  have hhasK' : ∀ τ : ℝ, |τ| ≤ 1 → HasSum (fun m : ℕ ↦ K' m * τ ^ (2 * m))
      ((transProb a b (NormedSpace.exp ((-Complex.I * (τ : ℂ)) • A)) +
        transProb a b (NormedSpace.exp ((Complex.I * (τ : ℂ)) • A))) - K 0) := by
    intro τ _
    have h0 : HasSum (fun m : ℕ ↦ if m = 0 then K 0 * τ ^ (2 * 0) else 0) (K 0) := by
      simpa using hasSum_ite_eq 0 (K 0)
    have hsub := (hhasK τ).sub h0
    refine hsub.congr_fun fun m ↦ ?_
    cases m <;> simp [K']
  have hbig := evenSeries_truncation_isBigO (by simp [K']) hK'sum hhasK' 1
  have hK'1 : K' 1 = K 1 := by simp [K']
  refine hbig.congr' (Eventually.of_forall fun τ ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  dsimp only
  rw [Finset.Icc_self, Finset.sum_singleton, hK'1, hK0, hK1]
  ring

/-- Even power-series coefficients for the 1st-order Suzuki--Trotter product
`trotterFirstOrder Gs`. -/
noncomputable def trotterEvenCoeff (a b : EuclideanSpace ℂ ι)
    (Gs : List (Matrix ι ι ℂ)) (m : ℕ) : ℝ :=
  symmEvenCoeff a b (expProdCoeff (Gs.map fun G ↦ (-Complex.I) • dotOp G)) m

/-- Constant (`m = 0`) coefficient of `trotterEvenCoeff` vanishes identically. -/
theorem trotterEvenCoeff_zero (a b : EuclideanSpace ℂ ι) (Gs : List (Matrix ι ι ℂ)) :
    trotterEvenCoeff a b Gs 0 = 0 :=
  symmEvenCoeff_zero a b (expProdCoeff_zero _)

/-- Leading quadratic coefficient of 1st-order Suzuki--Trotter equals `2 |⟨a | Gs.sum | b⟩|²`
(`main.tex:419`). -/
theorem trotterEvenCoeff_one (a b : EuclideanSpace ℂ ι) (Gs : List (Matrix ι ι ℂ)) :
    trotterEvenCoeff a b Gs 1 = 2 * transProb a b Gs.sum :=
  symmEvenCoeff_one a b (expProdCoeff_zero _) (by rw [expProdCoeff_one, sum_map_neg_I_dotOp])

/-- Absolute summability of `trotterEvenCoeff a b Gs`. -/
theorem summable_abs_trotterEvenCoeff (a b : EuclideanSpace ℂ ι) (Gs : List (Matrix ι ι ℂ)) :
    Summable fun m : ℕ ↦ |trotterEvenCoeff a b Gs m| := by
  have hD : Summable fun n : ℕ ↦ ‖expProdCoeff (Gs.map fun G ↦ (-Complex.I) • dotOp G) n‖ := by
    simpa using summable_norm_expProdCoeff (Gs.map fun G ↦ (-Complex.I) • dotOp G) 1
  exact summable_abs_symmEvenCoeff a b hD

/-- All-orders exact convergent even power series for
`notrapHDApproxFunc a b (trotterFirstOrder Gs)` (`main.tex:419`). -/
theorem hasSum_notrapHDApproxFunc_trotter (a b : EuclideanSpace ℂ ι)
    (Gs : List (Matrix ι ι ℂ)) (τ : ℝ) :
    HasSum (fun m : ℕ ↦ trotterEvenCoeff a b Gs m * τ ^ (2 * m))
      (notrapHDApproxFunc a b (trotterFirstOrder Gs) τ) := by
  set Bs : List (Matrix (Bool × ι) (Bool × ι) ℂ) := Gs.map fun G ↦ (-Complex.I) • dotOp G
  have hpos : HasSum (fun n : ℕ ↦ (τ : ℂ) ^ n • expProdCoeff Bs n) (trotterFirstOrder Gs τ) := by
    rw [trotterFirstOrder_eq_prod_exp]
    exact hasSum_expProdCoeff Bs τ
  have hneg : HasSum (fun n : ℕ ↦ ((-τ : ℝ) : ℂ) ^ n • expProdCoeff Bs n)
      (trotterFirstOrder Gs (-τ)) := by
    rw [trotterFirstOrder_eq_prod_exp]
    exact hasSum_expProdCoeff Bs (-τ)
  have hnorm : Summable fun n : ℕ ↦ ‖expProdCoeff Bs n‖ * |τ| ^ n := by
    have h := summable_norm_expProdCoeff Bs τ
    refine h.congr fun n ↦ ?_
    rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_comm]
  exact hasSum_symmTransProb a b hpos hneg hnorm

/-- All-orders truncation of 1st-order Suzuki--Trotter `f̃(τ)` at any even order `2M`. -/
theorem notrapHDApproxFunc_trotter_asymptotics_order (a b : EuclideanSpace ℂ ι)
    (Gs : List (Matrix ι ι ℂ)) (M : ℕ) :
    (fun τ : ℝ ↦ notrapHDApproxFunc a b (trotterFirstOrder Gs) τ -
      ∑ m ∈ Finset.Icc 1 M, trotterEvenCoeff a b Gs m * τ ^ (2 * m)) =O[𝓝 (0 : ℝ)]
      (fun τ : ℝ ↦ τ ^ (2 * M + 2)) := by
  have hD : Summable fun n : ℕ ↦ ‖expProdCoeff (Gs.map fun G ↦ (-Complex.I) • dotOp G) n‖ := by
    simpa using summable_norm_expProdCoeff (Gs.map fun G ↦ (-Complex.I) • dotOp G) 1
  exact evenSeries_truncation_isBigO
    (symmEvenCoeff_zero a b (expProdCoeff_zero _))
    (summable_abs_symmEvenCoeff a b hD)
    (fun τ _ ↦ hasSum_notrapHDApproxFunc_trotter a b Gs τ) M

/-- **First-order Suzuki--Trotter extrapolation expansion (`main.tex:419`)**:
`f̃(τ) = 2 τ² |⟨a | A | b⟩|² + τ⁴ K̃₄ + O(τ⁶)` as `τ → 0` for `A = Gs.sum`. -/
theorem notrapHDApproxFunc_trotter_asymptotics_six (a b : EuclideanSpace ℂ ι)
    (Gs : List (Matrix ι ι ℂ)) :
    (fun τ : ℝ ↦ notrapHDApproxFunc a b (trotterFirstOrder Gs) τ -
      (2 * τ ^ 2 * transProb a b Gs.sum + trotterEvenCoeff a b Gs 2 * τ ^ 4)) =O[𝓝 (0 : ℝ)]
      (fun τ : ℝ ↦ τ ^ 6) := by
  have h := notrapHDApproxFunc_trotter_asymptotics_order a b Gs 2
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  refine h.congr' (Eventually.of_forall fun τ ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  rw [hIcc]
  simp only [Finset.sum_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, not_false_eq_true,
    Finset.sum_singleton, trotterEvenCoeff_one]
  ring

/-- **General 1st-order approximation theorem (`main.tex:414-421`)**: for *any* family of
operators `U(τ)` with Taylor expansion `U(τ) = 1 - i τ dot A + τ² B₂ + τ³ B₃ + τ⁴ B₄ + O(τ⁵)`
as `τ → 0` (regardless of `B₂`, even if `⟨acute a | B₂ | grave b⟩ ≠ 0`), the symmetrized function
satisfies `f̃(τ) = 2 τ² |⟨a | A | b⟩|² + τ⁴ K̃₄ + O(τ⁶)` with
`K̃₄ = 2 (|c₂|² + 2 Re(c₁ star c₃))`. -/
theorem notrapHDApproxFunc_general_asymptotics_six (a b : EuclideanSpace ℂ ι)
    (A : Matrix ι ι ℂ) (B₂ B₃ B₄ : Matrix (Bool × ι) (Bool × ι) ℂ)
    {U : ℝ → Matrix (Bool × ι) (Bool × ι) ℂ}
    (hU : (fun τ : ℝ ↦ U τ - (1 + (τ : ℂ) • ((-Complex.I) • dotOp A) +
      (τ : ℂ) ^ 2 • B₂ + (τ : ℂ) ^ 3 • B₃ + (τ : ℂ) ^ 4 • B₄)) =O[𝓝 (0 : ℝ)]
      (fun τ : ℝ ↦ τ ^ 5)) :
    let c₁ : ℂ := -Complex.I * transAmp a b A
    let c₂ : ℂ := transAmp (acuteState a) (graveState b) B₂
    let c₃ : ℂ := transAmp (acuteState a) (graveState b) B₃
    let K₄ : ℝ := 2 * (‖c₂‖ ^ 2 + 2 * (c₁ * star c₃).re)
    (fun τ : ℝ ↦ notrapHDApproxFunc a b U τ - (2 * τ ^ 2 * transProb a b A + K₄ * τ ^ 4))
      =O[𝓝 (0 : ℝ)] (fun τ : ℝ ↦ τ ^ 6) := by
  dsimp only
  set c₁ : ℂ := -Complex.I * transAmp a b A
  set c₂ : ℂ := transAmp (acuteState a) (graveState b) B₂
  set c₃ : ℂ := transAmp (acuteState a) (graveState b) B₃
  set c₄ : ℂ := transAmp (acuteState a) (graveState b) B₄
  set p : ℝ → ℂ := fun τ ↦ (τ : ℂ) * c₁ + (τ : ℂ) ^ 2 * c₂ + (τ : ℂ) ^ 3 * c₃ + (τ : ℂ) ^ 4 * c₄
  set r : ℝ → ℂ := fun τ ↦ transAmp (acuteState a) (graveState b) (U τ) - p τ
  have hr : r =O[𝓝 (0 : ℝ)] (fun τ : ℝ ↦ τ ^ 5) := by
    rw [Asymptotics.isBigO_iff] at hU ⊢
    rcases hU with ⟨C, hC⟩
    refine ⟨‖a‖ * ‖b‖ * C, ?_⟩
    filter_upwards [hC] with τ hτ
    have hEq : r τ = transAmp (acuteState a) (graveState b)
        (U τ - (1 + (τ : ℂ) • ((-Complex.I) • dotOp A) +
          (τ : ℂ) ^ 2 • B₂ + (τ : ℂ) ^ 3 • B₃ + (τ : ℂ) ^ 4 • B₄)) := by
      simp only [r, p, c₁, c₂, c₃, c₄, transAmp_sub, transAmp_add, transAmp_one, transAmp_smul,
        inner_acuteState_graveState, transAmp_dotOp]
      ring
    rw [hEq]
    have hle := norm_transAmp_le (acuteState a) (graveState b)
      (U τ - (1 + (τ : ℂ) • ((-Complex.I) • dotOp A) +
        (τ : ℂ) ^ 2 • B₂ + (τ : ℂ) ^ 3 • B₃ + (τ : ℂ) ^ 4 • B₄))
    rw [norm_acuteState, norm_graveState] at hle
    calc ‖transAmp (acuteState a) (graveState b) _‖
        ≤ ‖a‖ * ‖U τ - _‖ * ‖b‖ := hle
      _ ≤ ‖a‖ * (C * ‖τ ^ 5‖) * ‖b‖ := by gcongr
      _ = ‖a‖ * ‖b‖ * C * ‖τ ^ 5‖ := by ring
  have hp : p =O[𝓝 (0 : ℝ)] (fun τ : ℝ ↦ τ) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨‖c₁‖ + ‖c₂‖ + ‖c₃‖ + ‖c₄‖, ?_⟩
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) zero_lt_one] with τ hτ
    have habs : |τ| ≤ 1 := by simpa [Metric.mem_closedBall, Real.dist_eq] using hτ
    have h2 : |τ| ^ 2 ≤ |τ| := by nlinarith [abs_nonneg τ]
    have h3 : |τ| ^ 3 ≤ |τ| := by nlinarith [abs_nonneg τ]
    have h4 : |τ| ^ 4 ≤ |τ| := by nlinarith [abs_nonneg τ]
    have hle : ‖p τ‖ ≤ |τ| * ‖c₁‖ + |τ| ^ 2 * ‖c₂‖ + |τ| ^ 3 * ‖c₃‖ + |τ| ^ 4 * ‖c₄‖ := by
      simp only [p]
      calc ‖(τ : ℂ) * c₁ + (τ : ℂ) ^ 2 * c₂ + (τ : ℂ) ^ 3 * c₃ + (τ : ℂ) ^ 4 * c₄‖
          ≤ ‖(τ : ℂ) * c₁ + (τ : ℂ) ^ 2 * c₂ + (τ : ℂ) ^ 3 * c₃‖ + ‖(τ : ℂ) ^ 4 * c₄‖ :=
            norm_add_le _ _
        _ ≤ ‖(τ : ℂ) * c₁ + (τ : ℂ) ^ 2 * c₂‖ + ‖(τ : ℂ) ^ 3 * c₃‖ + ‖(τ : ℂ) ^ 4 * c₄‖ := by
            gcongr; exact norm_add_le _ _
        _ ≤ ‖(τ : ℂ) * c₁‖ + ‖(τ : ℂ) ^ 2 * c₂‖ + ‖(τ : ℂ) ^ 3 * c₃‖ + ‖(τ : ℂ) ^ 4 * c₄‖ := by
            gcongr; exact norm_add_le _ _
        _ = |τ| * ‖c₁‖ + |τ| ^ 2 * ‖c₂‖ + |τ| ^ 3 * ‖c₃‖ + |τ| ^ 4 * ‖c₄‖ := by
            simp [norm_pow, Complex.norm_real, Real.norm_eq_abs]
    rw [Real.norm_eq_abs]
    nlinarith [norm_nonneg c₁, norm_nonneg c₂, norm_nonneg c₃, norm_nonneg c₄]
  have hsingle : (fun τ : ℝ ↦ transProb (acuteState a) (graveState b) (U τ) - ‖p τ‖ ^ 2)
      =O[𝓝 (0 : ℝ)] (fun τ : ℝ ↦ τ ^ 6) := by
    have hpr : (fun τ : ℝ ↦ 2 * (p τ * star (r τ)).re) =O[𝓝 (0 : ℝ)] (fun τ : ℝ ↦ τ ^ 6) := by
      rw [Asymptotics.isBigO_iff'] at hp hr
      rw [Asymptotics.isBigO_iff]
      rcases hp with ⟨Cp, hCppos, hCp⟩
      rcases hr with ⟨Cr, hCrpos, hCr⟩
      refine ⟨2 * Cp * Cr, ?_⟩
      filter_upwards [hCp, hCr] with τ hτp hτr
      have h1 : ‖2 * (p τ * star (r τ)).re‖ ≤ 2 * (‖p τ‖ * ‖r τ‖) := by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        calc |(p τ * star (r τ)).re| ≤ ‖p τ * star (r τ)‖ := Complex.abs_re_le_norm _
          _ = ‖p τ‖ * ‖r τ‖ := by rw [norm_mul, norm_star]
      have hmul : ‖τ‖ * ‖τ ^ 5‖ = ‖τ ^ 6‖ := by
        simp only [Real.norm_eq_abs, abs_pow, ← pow_succ']
      calc ‖2 * (p τ * star (r τ)).re‖ ≤ 2 * (‖p τ‖ * ‖r τ‖) := h1
        _ ≤ 2 * ((Cp * ‖τ‖) * (Cr * ‖τ ^ 5‖)) := by
            refine mul_le_mul_of_nonneg_left
              (mul_le_mul hτp hτr (norm_nonneg _) (mul_nonneg hCppos.le (norm_nonneg _)))
              (by norm_num)
        _ = (2 * Cp * Cr) * ‖τ ^ 6‖ := by rw [← hmul]; ring
    have hrr : (fun τ : ℝ ↦ ‖r τ‖ ^ 2) =O[𝓝 (0 : ℝ)] (fun τ : ℝ ↦ τ ^ 6) := by
      rw [Asymptotics.isBigO_iff'] at hr
      rw [Asymptotics.isBigO_iff]
      rcases hr with ⟨Cr, _, hCr⟩
      refine ⟨Cr ^ 2, ?_⟩
      filter_upwards [hCr, Metric.closedBall_mem_nhds (0 : ℝ) zero_lt_one] with τ hτr hτ1
      have habs : |τ| ≤ 1 := by simpa [Metric.mem_closedBall, Real.dist_eq] using hτ1
      have h10 : |τ| ^ 10 ≤ |τ| ^ 6 := by
        have h : |τ| ^ 10 = |τ| ^ 4 * |τ| ^ 6 := by ring
        rw [h]
        exact mul_le_of_le_one_left (pow_nonneg (abs_nonneg τ) 6) (pow_le_one₀ (abs_nonneg τ) habs)
      rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, abs_pow]
      calc ‖r τ‖ ^ 2 ≤ (Cr * ‖τ ^ 5‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hτr 2
        _ = Cr ^ 2 * |τ| ^ 10 := by rw [mul_pow, Real.norm_eq_abs, abs_pow]; ring
        _ ≤ Cr ^ 2 * |τ| ^ 6 := mul_le_mul_of_nonneg_left h10 (sq_nonneg Cr)
    have hsum := hpr.add hrr
    refine hsum.congr' (Eventually.of_forall fun τ ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
    dsimp only [Pi.add_apply]
    have hdecomp : transAmp (acuteState a) (graveState b) (U τ) = p τ + r τ := by simp [r]
    rw [transProb_eq_norm_sq, hdecomp]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  have hsingle_neg : (fun τ : ℝ ↦ transProb (acuteState a) (graveState b) (U (-τ)) - ‖p (-τ)‖ ^ 2)
      =O[𝓝 (0 : ℝ)] (fun τ : ℝ ↦ τ ^ 6) := by
    have htend : Tendsto (fun τ : ℝ ↦ -τ) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa using continuous_neg.tendsto (0 : ℝ)
    have hcomp := hsingle.comp_tendsto htend
    refine hcomp.congr' (Eventually.of_forall fun _ ↦ rfl) (Eventually.of_forall fun τ ↦ ?_)
    simp only [Function.comp_apply]
    ring
  have hpoly : (fun τ : ℝ ↦ (‖p τ‖ ^ 2 + ‖p (-τ)‖ ^ 2) -
      (2 * τ ^ 2 * transProb a b A + 2 * (‖c₂‖ ^ 2 + 2 * (c₁ * star c₃).re) * τ ^ 4))
      =O[𝓝 (0 : ℝ)] (fun τ : ℝ ↦ τ ^ 6) := by
    have hexact : ∀ τ : ℝ, (‖p τ‖ ^ 2 + ‖p (-τ)‖ ^ 2) -
        (2 * τ ^ 2 * transProb a b A + 2 * (‖c₂‖ ^ 2 + 2 * (c₁ * star c₃).re) * τ ^ 4) =
        2 * (‖c₃‖ ^ 2 + 2 * (c₂ * star c₄).re) * τ ^ 6 + 2 * ‖c₄‖ ^ 2 * τ ^ 8 := by
      intro τ
      have hc1sq : ‖c₁‖ ^ 2 = transProb a b A := by
        simp [c₁, transProb_eq_norm_sq]
      rw [← hc1sq]
      simp only [p, Complex.sq_norm, Complex.normSq_apply, ← Complex.ofReal_pow,
        Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    rw [Asymptotics.isBigO_iff]
    refine ⟨|2 * (‖c₃‖ ^ 2 + 2 * (c₂ * star c₄).re)| + 2 * ‖c₄‖ ^ 2, ?_⟩
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) zero_lt_one] with τ hτ
    have habs : |τ| ≤ 1 := by simpa [Metric.mem_closedBall, Real.dist_eq] using hτ
    have h8 : |τ| ^ 8 ≤ |τ| ^ 6 := by
      have h : |τ| ^ 8 = |τ| ^ 2 * |τ| ^ 6 := by ring
      rw [h]
      exact mul_le_of_le_one_left (pow_nonneg (abs_nonneg τ) 6) (pow_le_one₀ (abs_nonneg τ) habs)
    rw [hexact τ, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
    calc |2 * (‖c₃‖ ^ 2 + 2 * (c₂ * star c₄).re) * τ ^ 6 + 2 * ‖c₄‖ ^ 2 * τ ^ 8|
        ≤ |2 * (‖c₃‖ ^ 2 + 2 * (c₂ * star c₄).re) * τ ^ 6| + |2 * ‖c₄‖ ^ 2 * τ ^ 8| :=
          abs_add_le _ _
      _ = |2 * (‖c₃‖ ^ 2 + 2 * (c₂ * star c₄).re)| * |τ| ^ 6 +
            (2 * ‖c₄‖ ^ 2) * |τ| ^ 8 := by
          rw [abs_mul (2 * (‖c₃‖ ^ 2 + 2 * (c₂ * star c₄).re)), abs_pow,
            abs_mul (2 * ‖c₄‖ ^ 2), abs_pow, abs_of_nonneg (by positivity : 0 ≤ 2 * ‖c₄‖ ^ 2)]
      _ ≤ (|2 * (‖c₃‖ ^ 2 + 2 * (c₂ * star c₄).re)| + 2 * ‖c₄‖ ^ 2) * |τ| ^ 6 := by
          nlinarith [norm_nonneg c₄]
  have htot := (hsingle.add hsingle_neg).add hpoly
  refine htot.congr' (Eventually.of_forall fun τ ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  simp only [notrapHDApproxFunc]
  ring

end NotrapHDExpansions

/-! ### Section 3.3: `2 × 2` Richardson System, `PaperLib` Bridge, and Optimal `τ₀ = τ₁ / √2` -/

section RichardsonExtrapolationHD

/-- The `2 × 2` Richardson Vandermonde-type matrix `T` (`main.tex:438-441`). -/
def richardsonT (τ₀ τ₁ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => τ₀ ^ 2
    | 0, 1 => τ₀ ^ 4
    | 1, 0 => τ₁ ^ 2
    | 1, 1 => τ₁ ^ 4

/-- Explicit inverse matrix `V = T⁻¹` (`main.tex:457-462`). -/
noncomputable def richardsonV (τ₀ τ₁ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / (τ₀ ^ 2 - τ₁ ^ 2)) • Matrix.of fun (i j : Fin 2) ↦ match i, j with
    | 0, 0 => -(τ₁ ^ 2 / τ₀ ^ 2)
    | 0, 1 => τ₀ ^ 2 / τ₁ ^ 2
    | 1, 0 => 1 / τ₀ ^ 2
    | 1, 1 => -(1 / τ₁ ^ 2)

/-- Closed-form entry `V₀₀ = τ₁² / (τ₀² (τ₁² - τ₀²))` (`main.tex:501`). -/
theorem richardsonV_zero_zero (τ₀ τ₁ : ℝ) :
    richardsonV τ₀ τ₁ 0 0 = τ₁ ^ 2 / (τ₀ ^ 2 * (τ₁ ^ 2 - τ₀ ^ 2)) := by
  simp only [richardsonV, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  by_cases h0 : τ₀ = 0
  · simp [h0]
  · by_cases h1 : τ₁ ^ 2 - τ₀ ^ 2 = 0
    · have h1' : τ₀ ^ 2 - τ₁ ^ 2 = 0 := by linarith
      simp [h1, h1']
    · have h1' : τ₀ ^ 2 - τ₁ ^ 2 ≠ 0 := by intro h; exact h1 (by linarith)
      field_simp [h0, h1, h1']
      ring

/-- Closed-form entry `V₀₁ = -τ₀² / (τ₁² (τ₁² - τ₀²))`. -/
theorem richardsonV_zero_one (τ₀ τ₁ : ℝ) :
    richardsonV τ₀ τ₁ 0 1 = -(τ₀ ^ 2 / (τ₁ ^ 2 * (τ₁ ^ 2 - τ₀ ^ 2))) := by
  simp only [richardsonV, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  by_cases h1 : τ₁ = 0
  · simp [h1]
  · by_cases hd : τ₁ ^ 2 - τ₀ ^ 2 = 0
    · have hd' : τ₀ ^ 2 - τ₁ ^ 2 = 0 := by linarith
      simp [hd, hd']
    · have hd' : τ₀ ^ 2 - τ₁ ^ 2 ≠ 0 := by intro h; exact hd (by linarith)
      field_simp [h1, hd, hd']
      ring

/-- Right inverse identity `T * V = 1` (`main.tex:451-463`) whenever `τ₀ ≠ 0`, `τ₁ ≠ 0`, and
`τ₀² ≠ τ₁²`. -/
theorem richardsonT_mul_richardsonV {τ₀ τ₁ : ℝ} (h0 : τ₀ ≠ 0) (h1 : τ₁ ≠ 0)
    (hne : τ₀ ^ 2 ≠ τ₁ ^ 2) :
    richardsonT τ₀ τ₁ * richardsonV τ₀ τ₁ = 1 := by
  have hd : τ₀ ^ 2 - τ₁ ^ 2 ≠ 0 := sub_ne_zero.mpr hne
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, richardsonT, richardsonV, Matrix.smul_apply,
      Matrix.of_apply, smul_eq_mul, Matrix.one_apply, Fin.mk.injEq,
      Nat.zero_ne_one, Nat.one_ne_zero, eq_self, ↓reduceIte] <;>
    field_simp [h0, h1, hd] <;> ring

/-- Left inverse identity `V * T = 1` (`main.tex:451-463`) whenever `τ₀ ≠ 0`, `τ₁ ≠ 0`, and
`τ₀² ≠ τ₁²`. -/
theorem richardsonV_mul_richardsonT {τ₀ τ₁ : ℝ} (h0 : τ₀ ≠ 0) (h1 : τ₁ ≠ 0)
    (hne : τ₀ ^ 2 ≠ τ₁ ^ 2) :
    richardsonV τ₀ τ₁ * richardsonT τ₀ τ₁ = 1 := by
  have hd : τ₀ ^ 2 - τ₁ ^ 2 ≠ 0 := sub_ne_zero.mpr hne
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, richardsonT, richardsonV, Matrix.smul_apply,
      Matrix.of_apply, smul_eq_mul, Matrix.one_apply, Fin.mk.injEq,
      Nat.zero_ne_one, Nat.one_ne_zero, eq_self, ↓reduceIte] <;>
    field_simp [h0, h1, hd] <;> ring

/-- Two-point Richardson estimator `Q' = 1/2 (V₀₀ f(τ₀) + V₀₁ f(τ₁))` (Eq. `\eqref{eq:Qestimator}`,
`main.tex:475`). -/
noncomputable def notrapHDEstimator (f : ℝ → ℝ) (τ₀ τ₁ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (richardsonV τ₀ τ₁ 0 0 * f τ₀ + richardsonV τ₀ τ₁ 0 1 * f τ₁)

/-- Four-circuit decomposition of `Q'` (Eq. `\eqref{eq:Qestimator}`, `main.tex:475`):
`Q' = 1/2 (V₀₀ f₀⁺ + V₀₀ f₀⁻ + V₀₁ f₁⁺ + V₀₁ f₁⁻)`. -/
theorem notrapHDEstimator_eq_four_circuits {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : EuclideanSpace ℂ ι) (A : Matrix ι ι ℂ) (τ₀ τ₁ : ℝ) :
    notrapHDEstimator (notrapHDFunc a b A) τ₀ τ₁ =
      (1 / 2 : ℝ) * (richardsonV τ₀ τ₁ 0 0 * notrapHDPlus a b A τ₀ +
        richardsonV τ₀ τ₁ 0 0 * notrapHDMinus a b A τ₀ +
        richardsonV τ₀ τ₁ 0 1 * notrapHDPlus a b A τ₁ +
        richardsonV τ₀ τ₁ 0 1 * notrapHDMinus a b A τ₁) := by
  simp only [notrapHDEstimator, notrapHDFunc]
  ring

/-- Exact cancellation of the `K₄ τ⁴` error term in `Q'` (Eq. (21), `main.tex:481`):
if `f(τ) = 2 Q τ² + K₄ τ⁴ + R(τ)`, then `Q - Q' = -1/2 (V₀₀ R(τ₀) + V₀₁ R(τ₁))`. -/
theorem notrapHD_extrapError_eq {f R : ℝ → ℝ} {Q K₄ τ₀ τ₁ : ℝ}
    (h0 : τ₀ ≠ 0) (h1 : τ₁ ≠ 0) (hne : τ₀ ^ 2 ≠ τ₁ ^ 2)
    (hf0 : f τ₀ = 2 * Q * τ₀ ^ 2 + K₄ * τ₀ ^ 4 + R τ₀)
    (hf1 : f τ₁ = 2 * Q * τ₁ ^ 2 + K₄ * τ₁ ^ 4 + R τ₁) :
    Q - notrapHDEstimator f τ₀ τ₁ =
      -(1 / 2 : ℝ) * (richardsonV τ₀ τ₁ 0 0 * R τ₀ + richardsonV τ₀ τ₁ 0 1 * R τ₁) := by
  have hVT := richardsonV_mul_richardsonT h0 h1 hne
  have h00 : richardsonV τ₀ τ₁ 0 0 * τ₀ ^ 2 + richardsonV τ₀ τ₁ 0 1 * τ₁ ^ 2 = 1 := by
    have h := congrFun (congrFun hVT 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two, richardsonT] using h
  have h01 : richardsonV τ₀ τ₁ 0 0 * τ₀ ^ 4 + richardsonV τ₀ τ₁ 0 1 * τ₁ ^ 4 = 0 := by
    have h := congrFun (congrFun hVT 0) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two, richardsonT] using h
  rw [notrapHDEstimator, hf0, hf1]
  linear_combination -Q * h00 - (K₄ / 2) * h01

/-- **Extrapolation error convergence (`main.tex:481-483`)**: for any fixed ratio `c ∈ (0, 1)`
(e.g. `c = 1 / √2`) and any `f(τ) = 2 Q τ² + K₄ τ⁴ + O(τ⁶)`, the 2-point Richardson estimator at
`τ₀ = c τ₁` has extrapolation error `Q - Q' = O(τ₁⁴)` as `τ₁ → 0`, hence `→ 0`. -/
theorem notrapHD_extrapError_isBigO {f : ℝ → ℝ} {Q K₄ c : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1)
    (hf : (fun τ : ℝ ↦ f τ - (2 * Q * τ ^ 2 + K₄ * τ ^ 4)) =O[𝓝 (0 : ℝ)] (fun τ : ℝ ↦ τ ^ 6)) :
    (fun τ₁ : ℝ ↦ Q - notrapHDEstimator f (c * τ₁) τ₁) =O[𝓝[≠] (0 : ℝ)]
      (fun τ₁ : ℝ ↦ τ₁ ^ 4) := by
  set R : ℝ → ℝ := fun τ ↦ f τ - (2 * Q * τ ^ 2 + K₄ * τ ^ 4)
  have hR_c : (fun τ₁ : ℝ ↦ R (c * τ₁)) =O[𝓝 (0 : ℝ)] (fun τ₁ : ℝ ↦ τ₁ ^ 6) := by
    have htend : Tendsto (fun τ₁ : ℝ ↦ c * τ₁) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa [mul_zero] using (continuous_const_mul c).tendsto (0 : ℝ)
    have hcomp := hf.comp_tendsto htend
    have hpow : (fun τ₁ : ℝ ↦ (c * τ₁) ^ 6) =O[𝓝 (0 : ℝ)] (fun τ₁ : ℝ ↦ τ₁ ^ 6) := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨|c ^ 6|, Eventually.of_forall fun τ₁ ↦ ?_⟩
      rw [mul_pow, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact hcomp.trans hpow
  rw [Asymptotics.isBigO_iff] at hf hR_c ⊢
  rcases hf with ⟨C₁, hC₁⟩
  rcases hR_c with ⟨C₀, hC₀⟩
  have h1c2 : 0 < 1 - c ^ 2 := by nlinarith
  have hV00_const : ∀ τ₁ : ℝ, τ₁ ≠ 0 →
      richardsonV (c * τ₁) τ₁ 0 0 = (1 / (c ^ 2 * (1 - c ^ 2))) * (τ₁ ^ 2)⁻¹ := by
    intro τ₁ hτ₁
    rw [richardsonV_zero_zero]
    field_simp [hc0.ne', h1c2.ne', hτ₁]
  have hV01_const : ∀ τ₁ : ℝ, τ₁ ≠ 0 →
      richardsonV (c * τ₁) τ₁ 0 1 = -(c ^ 2 / (1 - c ^ 2)) * (τ₁ ^ 2)⁻¹ := by
    intro τ₁ hτ₁
    rw [richardsonV_zero_one]
    field_simp [hc0.ne', h1c2.ne', hτ₁]
  refine ⟨(1 / 2 : ℝ) * ((1 / (c ^ 2 * (1 - c ^ 2))) * C₀ + (c ^ 2 / (1 - c ^ 2)) * C₁), ?_⟩
  have hC₁' := hC₁.filter_mono (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
  have hC₀' := hC₀.filter_mono (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
  filter_upwards [hC₁', hC₀', self_mem_nhdsWithin] with τ₁ hτ₁C₁ hτ₁C₀ hne0
  have hτ₁ne : τ₁ ≠ 0 := hne0
  have hcτ₁ne : c * τ₁ ≠ 0 := mul_ne_zero hc0.ne' hτ₁ne
  have hsqne : (c * τ₁) ^ 2 ≠ τ₁ ^ 2 := by
    intro heq
    have h1 : (1 - c ^ 2) * τ₁ ^ 2 = 0 := by nlinarith
    rcases mul_eq_zero.mp h1 with h | h
    · linarith
    · exact hτ₁ne (sq_eq_zero_iff.mp h)
  have herr := notrapHD_extrapError_eq (f := f) (R := R) (Q := Q) (K₄ := K₄) hcτ₁ne hτ₁ne hsqne
    (by simp [R]) (by simp [R])
  rw [herr, hV00_const τ₁ hτ₁ne, hV01_const τ₁ hτ₁ne]
  have htau2pos : 0 < τ₁ ^ 2 := sq_pos_of_ne_zero hτ₁ne
  have htau6 : ‖τ₁ ^ 6‖ = τ₁ ^ 2 * ‖τ₁ ^ 4‖ := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow,
      show |τ₁| ^ 6 = |τ₁| ^ 2 * |τ₁| ^ 4 by ring, sq_abs]
  have h0nonneg : 0 ≤ (1 / (c ^ 2 * (1 - c ^ 2))) := by positivity
  have h1nonneg : 0 ≤ (c ^ 2 / (1 - c ^ 2)) := by positivity
  calc ‖-(1 / 2 : ℝ) * ((1 / (c ^ 2 * (1 - c ^ 2))) * (τ₁ ^ 2)⁻¹ * R (c * τ₁) +
          -(c ^ 2 / (1 - c ^ 2)) * (τ₁ ^ 2)⁻¹ * R τ₁)‖
      = (1 / 2 : ℝ) * ‖(1 / (c ^ 2 * (1 - c ^ 2))) * (τ₁ ^ 2)⁻¹ * R (c * τ₁) +
          -(c ^ 2 / (1 - c ^ 2)) * (τ₁ ^ 2)⁻¹ * R τ₁‖ := by
        rw [norm_mul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by norm_num)]
    _ ≤ (1 / 2 : ℝ) * (‖(1 / (c ^ 2 * (1 - c ^ 2))) * (τ₁ ^ 2)⁻¹ * R (c * τ₁)‖ +
          ‖-(c ^ 2 / (1 - c ^ 2)) * (τ₁ ^ 2)⁻¹ * R τ₁‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
    _ ≤ (1 / 2 : ℝ) * ((1 / (c ^ 2 * (1 - c ^ 2))) * (τ₁ ^ 2)⁻¹ * (C₀ * ‖τ₁ ^ 6‖) +
          (c ^ 2 / (1 - c ^ 2)) * (τ₁ ^ 2)⁻¹ * (C₁ * ‖τ₁ ^ 6‖)) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by norm_num)
        · rw [norm_mul, norm_mul, Real.norm_of_nonneg h0nonneg,
            Real.norm_of_nonneg (inv_nonneg.mpr htau2pos.le)]
          exact mul_le_mul_of_nonneg_left hτ₁C₀ (by positivity)
        · rw [norm_mul, norm_mul, norm_neg, Real.norm_of_nonneg h1nonneg,
            Real.norm_of_nonneg (inv_nonneg.mpr htau2pos.le)]
          exact mul_le_mul_of_nonneg_left hτ₁C₁ (by positivity)
    _ = (1 / 2 : ℝ) * ((1 / (c ^ 2 * (1 - c ^ 2))) * C₀ + (c ^ 2 / (1 - c ^ 2)) * C₁) *
          ‖τ₁ ^ 4‖ := by
        rw [htau6]
        field_simp [htau2pos.ne']

/-- **Exact bridge to `PaperLib.NumericalAnalysis.RichardsonExtrapolation`**:
at the optimal node choice `τ₀ = τ₁ / √2` (`main.tex:501`), the 2-point NOTraP-HD estimator `Q'`
coincides identically with
`NumericalAnalysis.dyadicRichardson 2 (fun h ↦ f (√h) / (2 * h)) (τ₁²)`. -/
theorem notrapHDEstimator_eq_dyadicRichardson_two (f : ℝ → ℝ) {τ₁ : ℝ} (hτ₁ : 0 < τ₁) :
    notrapHDEstimator f (τ₁ / Real.sqrt 2) τ₁ =
      NumericalAnalysis.dyadicRichardson 2 (fun h ↦ f (Real.sqrt h) / (2 * h)) (τ₁ ^ 2) := by
  rw [notrapHDEstimator, richardsonV_zero_zero, richardsonV_zero_one,
    NumericalAnalysis.dyadicRichardson_two]
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_sq : Real.sqrt (τ₁ ^ 2) = τ₁ := Real.sqrt_sq hτ₁.le
  have hsqrt_half : Real.sqrt (τ₁ ^ 2 / 2) = τ₁ / Real.sqrt 2 := by
    rw [Real.sqrt_div (sq_nonneg τ₁), hsqrt_sq]
  rw [hsqrt_sq, hsqrt_half, div_pow, hsq2]
  field_simp [hτ₁.ne']
  ring

/-- **Arbitrary-`n_τ` Richardson extrapolation for exact NOTraP-HD** via
`PaperLib.NumericalAnalysis.RichardsonExtrapolation`: error is `O(τ^(2m))` as `τ → 0⁺`. -/
theorem notrapHD_richardsonCombine_isBigO {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : EuclideanSpace ℂ ι) (A : Matrix ι ι ℂ)
    {r : ℝ} {m : ℕ} (hm : 1 ≤ m) (hr0 : 0 < r) (hr1 : r ≠ 1) :
    (fun τ : ℝ ↦
      NumericalAnalysis.richardsonCombine r m
        (fun h ↦ notrapHDFunc a b A (Real.sqrt h) / (2 * h)) (τ ^ 2) -
      transProb a b A) =O[𝓝[>] (0 : ℝ)] (fun τ : ℝ ↦ τ ^ (2 * m)) :=
  evenSeries_richardsonCombine_isBigO hm hr0 hr1 (notrapHDCoeff_one a b A)
    (notrapHDFunc_asymptotics_order a b A m)

/-- **Arbitrary-`n_τ` Richardson extrapolation for 1st-order Suzuki--Trotter NOTraP-HD** via
`PaperLib.NumericalAnalysis.RichardsonExtrapolation`: error is `O(τ^(2m))` as `τ → 0⁺`. -/
theorem trotter_richardsonCombine_isBigO {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : EuclideanSpace ℂ ι) (Gs : List (Matrix ι ι ℂ))
    {r : ℝ} {m : ℕ} (hm : 1 ≤ m) (hr0 : 0 < r) (hr1 : r ≠ 1) :
    (fun τ : ℝ ↦
      NumericalAnalysis.richardsonCombine r m
        (fun h ↦ notrapHDApproxFunc a b (trotterFirstOrder Gs) (Real.sqrt h) / (2 * h)) (τ ^ 2) -
      transProb a b Gs.sum) =O[𝓝[>] (0 : ℝ)] (fun τ : ℝ ↦ τ ^ (2 * m)) :=
  evenSeries_richardsonCombine_isBigO hm hr0 hr1 (trotterEvenCoeff_one a b Gs)
    (notrapHDApproxFunc_trotter_asymptotics_order a b Gs m)

/-! ### Optimal Node Ratio `τ₀ = τ₁ / √2` (`main.tex:501`) -/

/-- For `0 < τ₀ < τ₁`, `V₀₀ > 0`, `V₀₁ < 0`, and `|V₀₁| < V₀₀` (`main.tex:501`). -/
theorem richardsonV_sign_and_dominance {τ₀ τ₁ : ℝ} (h0 : 0 < τ₀) (hlt : τ₀ < τ₁) :
    0 < richardsonV τ₀ τ₁ 0 0 ∧ richardsonV τ₀ τ₁ 0 1 < 0 ∧
      |richardsonV τ₀ τ₁ 0 1| < richardsonV τ₀ τ₁ 0 0 := by
  have h1 : 0 < τ₁ := lt_trans h0 hlt
  have hsq : τ₀ ^ 2 < τ₁ ^ 2 := by nlinarith
  have hd : 0 < τ₁ ^ 2 - τ₀ ^ 2 := sub_pos.mpr hsq
  rw [richardsonV_zero_zero, richardsonV_zero_one]
  have h00pos : 0 < τ₁ ^ 2 / (τ₀ ^ 2 * (τ₁ ^ 2 - τ₀ ^ 2)) := by positivity
  have h01neg : -(τ₀ ^ 2 / (τ₁ ^ 2 * (τ₁ ^ 2 - τ₀ ^ 2))) < 0 :=
    neg_lt_zero.mpr (by positivity)
  refine ⟨h00pos, h01neg, ?_⟩
  rw [abs_of_neg h01neg, neg_neg, div_lt_div_iff₀ (by positivity) (by positivity)]
  have h4 : τ₀ ^ 4 < τ₁ ^ 4 := by nlinarith [sq_nonneg τ₀, sq_nonneg τ₁]
  nlinarith

/-- **Minimum of `V₀₀` (`main.tex:501`)**: for all `0 < τ₀ < τ₁`, `4 / τ₁² ≤ V₀₀(τ₀, τ₁)`. -/
theorem richardsonV_zero_zero_ge_min {τ₀ τ₁ : ℝ} (h0 : 0 < τ₀) (hlt : τ₀ < τ₁) :
    4 / τ₁ ^ 2 ≤ richardsonV τ₀ τ₁ 0 0 := by
  have h1 : 0 < τ₁ := lt_trans h0 hlt
  have hd : 0 < τ₁ ^ 2 - τ₀ ^ 2 := by nlinarith
  rw [richardsonV_zero_zero, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (2 * τ₀ ^ 2 - τ₁ ^ 2)]

/-- **Unique minimizer `τ₀ = τ₁ / √2` (`main.tex:501`)**: for `0 < τ₀ < τ₁`,
`V₀₀(τ₀, τ₁) = 4 / τ₁²` if and only if `τ₀ = τ₁ / √2`. -/
theorem richardsonV_zero_zero_eq_min_iff {τ₀ τ₁ : ℝ} (h0 : 0 < τ₀) (hlt : τ₀ < τ₁) :
    richardsonV τ₀ τ₁ 0 0 = 4 / τ₁ ^ 2 ↔ τ₀ = τ₁ / Real.sqrt 2 := by
  have h1 : 0 < τ₁ := lt_trans h0 hlt
  have hd : 0 < τ₁ ^ 2 - τ₀ ^ 2 := by nlinarith
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rw [richardsonV_zero_zero, div_eq_div_iff (by positivity) (by positivity)]
  constructor
  · intro heq
    have hsq : (2 * τ₀ ^ 2 - τ₁ ^ 2) ^ 2 = 0 := by linarith
    have h2 : 2 * τ₀ ^ 2 = τ₁ ^ 2 := by nlinarith
    have h3 : (τ₀ * Real.sqrt 2) ^ 2 = τ₁ ^ 2 := by rw [mul_pow, hsq2]; linarith
    have h4 : τ₀ * Real.sqrt 2 = τ₁ := (sq_eq_sq₀ (by positivity) h1.le).mp h3
    exact eq_div_of_mul_eq hsq2pos.ne' h4
  · intro heq
    rw [heq, div_pow, hsq2]
    ring

end RichardsonExtrapolationHD

/-! ### Measurement Uncertainty Propagation (Eq. `\eqref{eq:Qmeasuncert}`, `main.tex:487-499`) -/

section VariancePropagation

/-- Variance bound `Var[X; μ] ≤ 1 / 4 ≤ 1` for any `[0, 1]`-valued random variable
(`main.tex:265`). -/
theorem variance_le_quarter_of_mem_Icc {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hbound : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc (0 : ℝ) 1) (hX : AEMeasurable X μ) :
    variance X μ ≤ 1 / 4 ∧ variance X μ ≤ 1 := by
  have h := ProbabilityTheory.variance_le_sq_of_bounded hbound hX
  have hval : ((1 - (0 : ℝ)) / 2) ^ 2 = 1 / 4 := by norm_num
  rw [hval] at h
  exact ⟨h, by linarith⟩

/-- **Sample-mean variance formula (`main.tex:497`)**: for `N ≥ 1` independent identically
distributed `L²` measurements `X_j` on the product space `Fin N → Ω`, the variance of the sample
mean `(1 / N) ∑_j X(ω_j)` equals `Var[X; μ] / N`. -/
theorem sampleMean_variance_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ) {N : ℕ} (hN : 0 < N) :
    variance (fun ω : Fin N → Ω ↦ ((N : ℝ)⁻¹) * ∑ j : Fin N, X (ω j))
      (Measure.pi fun _ : Fin N ↦ μ) = variance X μ / (N : ℝ) := by
  have hsum_fn : (fun ω : Fin N → Ω ↦ ∑ j : Fin N, X (ω j)) =
      ∑ j : Fin N, (fun ω : Fin N → Ω ↦ X (ω j)) := by
    ext ω; simp
  rw [ProbabilityTheory.variance_const_mul, hsum_fn,
    ProbabilityTheory.variance_sum_pi (fun _ : Fin N ↦ hX)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  field_simp [hNne]

/-- **Eq. `\eqref{eq:Qmeasuncert}` (`main.tex:487-493`)**: for four independent estimators of
`f₀⁺, f₀⁻, f₁⁺, f₁⁻` on a product probability space, the variance of the NOTraP-HD estimator
`Q' = 1/2 (V₀₀ f₀⁺ + V₀₀ f₀⁻ + V₀₁ f₁⁺ + V₀₁ f₁⁻)` equals
`1/4 (V₀₀² Var(f₀⁺) + V₀₀² Var(f₀⁻) + V₀₁² Var(f₁⁺) + V₀₁² Var(f₁⁻))`. -/
theorem notrapHD_variance_estimator {Ω : Fin 4 → Type*}
    [∀ k, MeasurableSpace (Ω k)] {μ : ∀ k : Fin 4, Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (μ k)]
    {X : ∀ k : Fin 4, Ω k → ℝ} (hX : ∀ k, MemLp (X k) 2 (μ k))
    (τ₀ τ₁ : ℝ) :
    let V := richardsonV τ₀ τ₁
    variance (fun ω : ∀ k : Fin 4, Ω k ↦
      (1 / 2 : ℝ) * (V 0 0 * X 0 (ω 0) + V 0 0 * X 1 (ω 1) +
        V 0 1 * X 2 (ω 2) + V 0 1 * X 3 (ω 3))) (Measure.pi μ) =
      (1 / 4 : ℝ) * (V 0 0 ^ 2 * variance (X 0) (μ 0) +
        V 0 0 ^ 2 * variance (X 1) (μ 1) +
        V 0 1 ^ 2 * variance (X 2) (μ 2) +
        V 0 1 ^ 2 * variance (X 3) (μ 3)) := by
  dsimp only
  set V := richardsonV τ₀ τ₁
  set w : Fin 4 → ℝ := ![V 0 0, V 0 0, V 0 1, V 0 1]
  have hlin : (fun ω : ∀ k : Fin 4, Ω k ↦
      (1 / 2 : ℝ) * (V 0 0 * X 0 (ω 0) + V 0 0 * X 1 (ω 1) +
        V 0 1 * X 2 (ω 2) + V 0 1 * X 3 (ω 3))) =
      fun ω ↦ (1 / 2 : ℝ) * (∑ k : Fin 4, (fun ω' : ∀ j : Fin 4, Ω j ↦ w k * X k (ω' k)) ω) := by
    ext ω
    simp [Fin.sum_univ_four, w]
  have hmem : ∀ k : Fin 4, MemLp (fun x : Ω k ↦ w k * X k x) 2 (μ k) :=
    fun k ↦ (hX k).const_mul (w k)
  rw [hlin, ProbabilityTheory.variance_const_mul]
  have hsum_eq : (fun ω : ∀ k : Fin 4, Ω k ↦
      ∑ k : Fin 4, (fun ω' : ∀ j : Fin 4, Ω j ↦ w k * X k (ω' k)) ω) =
      ∑ k : Fin 4, fun ω : ∀ j : Fin 4, Ω j ↦ w k * X k (ω k) := by
    ext ω; simp
  rw [hsum_eq, ProbabilityTheory.variance_sum_pi hmem]
  simp only [Fin.sum_univ_four, w, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, ProbabilityTheory.variance_const_mul]
  norm_num

end VariancePropagation

/-! ### Joint Non-Vacuity Witness for NOTraP-HD -/

section NotrapHDWitness

open Cslib.Quantum

/-- Joint non-vacuity witness for NOTraP-HD on non-orthogonal single-qubit unit states
`|a⟩ = |0⟩`, `|b⟩ = (3/5)|0⟩ + (4/5)|1⟩` with non-commuting Hermitian operators `X` and `Z`:
`⟨a | b⟩ ≠ 0`, `X * Z ≠ Z * X`, exact leading quadratic coefficient `2 |⟨a | X + Z | b⟩|² = 98/25`
for both exact exponentiation and 1st-order Suzuki--Trotter, and global minimum `V₀₀ = 4` at
`(τ₀, τ₁) = (1 / √2, 1)`. -/
theorem notrapHD_nonvacuity_witness :
    let a : EuclideanSpace ℂ Bool := ket false
    let b : EuclideanSpace ℂ Bool := (3 / 5 : ℂ) • ket false + (4 / 5 : ℂ) • ket true
    let Gs : List (Matrix Bool Bool ℂ) := [pauliX, pauliZ]
    ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ inner ℂ a b ≠ 0 ∧
      pauliX * pauliZ ≠ pauliZ * pauliX ∧
      (∀ G ∈ Gs, G.IsHermitian) ∧
      notrapHDCoeff a b Gs.sum 1 = 98 / 25 ∧
      trotterEvenCoeff a b Gs 1 = 98 / 25 ∧
      richardsonV (1 / Real.sqrt 2) 1 0 0 = 4 := by
  dsimp only
  set a : EuclideanSpace ℂ Bool := ket false
  set b : EuclideanSpace ℂ Bool := (3 / 5 : ℂ) • ket false + (4 / 5 : ℂ) • ket true
  have ha : ‖a‖ = 1 := norm_ket false
  have hinner_ab : inner ℂ a b = (3 / 5 : ℂ) := by
    have horth : inner ℂ (ket false) (ket true) = 0 := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, ket_apply]
    rw [inner_add_right, inner_smul_right, inner_smul_right, inner_self_eq_norm_sq_to_K, ha,
      horth]
    norm_num
  have hb_sq : ‖b‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_bool]
    have h0 : b.ofLp false = (3 / 5 : ℂ) := by simp [b, ket_apply]
    have h1 : b.ofLp true = (4 / 5 : ℂ) := by simp [b, ket_apply]
    rw [h0, h1]
    norm_num
  have hb : ‖b‖ = 1 := by
    nlinarith [norm_nonneg b]
  have hnc : pauliX * pauliZ ≠ pauliZ * pauliX := by
    intro h
    have h01 := congrFun (congrFun h false) true
    simp only [Matrix.mul_apply, Fintype.sum_bool, pauliX_apply, pauliZ_apply] at h01
    norm_num at h01
  have hHerm : ∀ G ∈ ([pauliX, pauliZ] : List (Matrix Bool Bool ℂ)), G.IsHermitian := by
    intro G hG
    rcases List.mem_cons.mp hG with rfl | hG
    · exact pauliX_isHermitian
    · rcases List.mem_singleton.mp hG with rfl
      exact pauliZ_isHermitian
  have hX : transAmp a b pauliX = (4 / 5 : ℂ) := by
    rw [transAmp_add_right, transAmp_smul_right, transAmp_smul_right, transAmp_ket, transAmp_ket]
    simp [pauliX_apply]
  have hZ : transAmp a b pauliZ = (3 / 5 : ℂ) := by
    rw [transAmp_add_right, transAmp_smul_right, transAmp_smul_right, transAmp_ket, transAmp_ket]
    simp [pauliZ_apply]
  have hprob : transProb a b ([pauliX, pauliZ] : List (Matrix Bool Bool ℂ)).sum = 49 / 25 := by
    rw [List.sum_cons, List.sum_singleton, transProb_eq_norm_sq, transAmp_add, hX, hZ]
    norm_num
  have hV : richardsonV (1 / Real.sqrt 2) 1 0 0 = 4 := by
    have hlt : 1 / Real.sqrt 2 < (1 : ℝ) := by
      rw [div_lt_one (Real.sqrt_pos.mpr (by norm_num))]
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hmin := (richardsonV_zero_zero_eq_min_iff (by positivity) hlt).mpr rfl
    simpa using hmin
  refine ⟨ha, hb, ?_, hnc, hHerm, ?_, ?_, hV⟩
  · rw [hinner_ab]; norm_num
  · rw [notrapHDCoeff_one, hprob]; norm_num
  · rw [trotterEvenCoeff_one, hprob]; norm_num

end NotrapHDWitness

end Papers.arxiv_2206_14213
