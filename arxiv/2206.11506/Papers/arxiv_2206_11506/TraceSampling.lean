module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiyou Chen, Hideyuki Miyahara, Louis-S.
   Bouchard, Vwani Roychowdhury, "Quantum Approximation of Normalized Schatten Norms and
   Applications to Learning", arXiv:2206.11506, https://arxiv.org/abs/2206.11506, DOI:
   https://doi.org/10.1103/PhysRevA.106.052409. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_11506.Defs

import TauCeti.Analysis.Matrix.Normal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Sampling Algorithms for Normalized Trace and Schatten 2-Norm

This module formalizes Section 3 and Appendix A of Chen, Miyahara, Bouchard, and Roychowdhury,
*Quantum Approximation of Normalized Schatten Norms and Applications to Learning*
(`arXiv:2206.11506`, `main.tex:321-437, 714-741`), under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2206_11506.lacunaryFreq`: the geometric frequency sequence `ω_j = 2^{j + 1}`
  (`main.tex:337`).
* `Papers.arxiv_2206_11506.samplingBits`: `n`-bit binary representation of an index `i`.
* `Papers.arxiv_2206_11506.samplingVecReal`, `Papers.arxiv_2206_11506.samplingVec`: the
  continuous-angle random sampling vector `x(θ) ∈ ℝ^N ⊆ ℂ^N` (Lemma 1, `main.tex:337-347`).
* `Papers.arxiv_2206_11506.IsUnitarilyDiagonalizable`: unitary similarity to a diagonal matrix
  (`main.tex:278`).
* `Papers.arxiv_2206_11506.traceEstimator`: sample mean estimator `\widehat{Tr(A)/N}`
  (eq. (2), `main.tex:407`).
* `Papers.arxiv_2206_11506.schattenTwoEstimator`: sample estimator `\widehat{‖A‖_{S_2}}`
  (`main.tex:423`).

## Main results

* `Papers.arxiv_2206_11506.signedSum_lacunaryFreq_ne_zero` and
  `Papers.arxiv_2206_11506.integral_exp_int_mul_I_uniformPiMeasure`: nonvanishing of signed
  dyadic sums and vanishing of oscillatory expectations (`main.tex:354-356`).
* `Papers.arxiv_2206_11506.expect_samplingVecReal_mul`: basis unbiasedness
  `𝔼[x_j(θ) x_k(θ)] = δ_{jk} / N` (`main.tex:383-398`).
* `Papers.arxiv_2206_11506.isUnitarilyDiagonalizable_mul_conjTranspose` and
  `Papers.arxiv_2206_11506.isUnitarilyDiagonalizable_unitary`: unitary diagonalizability of
  `A Aᴴ` and unitary matrices (`main.tex:276-278`).
* `Papers.arxiv_2206_11506.lemma1_expect_quadForm_eq_normalizedTrace`: Lemma 1 (`\label{lemma1}`,
  `main.tex:335-352`), `𝔼_{θ ∼ 𝒟} ⟨x(θ), A x(θ)⟩ = Tr(A) / N` (generalizing to arbitrary
  `A ∈ ℂ^{N × N}`).
* `Papers.arxiv_2206_11506.theorem1_trace_approximation_explicit` and
  `Papers.arxiv_2206_11506.theorem1_trace_approximation`: Theorem 1 (`main.tex:410-417`).
* `Papers.arxiv_2206_11506.appendix_sqrt_error_of_sq_error_lt` and
  `Papers.arxiv_2206_11506.appendix_prob_sqrt_error_of_sq_error`: Appendix A
  (`main.tex:714-741`).
* `Papers.arxiv_2206_11506.theorem2_schatten_two_approximation_explicit` and
  `Papers.arxiv_2206_11506.theorem2_schatten_two_approximation`: Theorem 2 (`main.tex:425-431`).
-/

public section

namespace Papers.arxiv_2206_11506

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators InnerProductSpace

/-! ### Lacunary Frequencies and Oscillatory Integrals (`main.tex:337, 354-356`) -/

/-- The geometric frequency sequence `ω_j = 2^{j + 1}` for `j : Fin n` (`main.tex:337`). -/
def lacunaryFreq {n : ℕ} (j : Fin n) : ℕ :=
  2 ^ (j.val + 1)

/-- Base frequency `ω_0 = 2`. -/
@[simp] theorem lacunaryFreq_zero {n : ℕ} : lacunaryFreq (0 : Fin (n + 1)) = 2 := by
  simp [lacunaryFreq]

/-- Geometric doubling recurrence `ω_{j + 1} = 2 * ω_j`. -/
@[simp] theorem lacunaryFreq_succ {n : ℕ} (j : Fin n) :
    lacunaryFreq j.succ = 2 * lacunaryFreq j := by
  simp [lacunaryFreq, pow_succ, mul_comm]

/-- Any signed sum `∑_{s ∈ S} ± 2^{s + 1}` over a nonempty finite subset `S ⊆ Fin n` is a
nonzero integer (`main.tex:354`). -/
theorem signedSum_lacunaryFreq_ne_zero {n : ℕ} {S : Finset (Fin n)} (hS : S.Nonempty)
    (σ : Fin n → ℤ) (hσ : ∀ j ∈ S, σ j = 1 ∨ σ j = -1) :
    ∑ j ∈ S, σ j * (lacunaryFreq j : ℤ) ≠ 0 := by
  let m : Fin n := S.max' hS
  have hm_mem : m ∈ S := Finset.max'_mem S hS
  have hsplit :
      ∑ j ∈ S, σ j * (lacunaryFreq j : ℤ) =
        σ m * (lacunaryFreq m : ℤ) + ∑ j ∈ S.erase m, σ j * (lacunaryFreq j : ℤ) :=
    (Finset.add_sum_erase S (fun j ↦ σ j * (lacunaryFreq j : ℤ)) hm_mem).symm
  have hdom : |∑ j ∈ S.erase m, σ j * (lacunaryFreq j : ℤ)| < |(lacunaryFreq m : ℤ)| := by
    have h1 : |∑ j ∈ S.erase m, σ j * (lacunaryFreq j : ℤ)| ≤
        ∑ j ∈ S.erase m, |σ j * (lacunaryFreq j : ℤ)| := Finset.abs_sum_le_sum_abs _ _
    have h2 : ∑ j ∈ S.erase m, |σ j * (lacunaryFreq j : ℤ)| =
        ∑ j ∈ S.erase m, (lacunaryFreq j : ℤ) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjS : j ∈ S := Finset.mem_of_mem_erase hj
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (lacunaryFreq j : ℤ))]
      rcases hσ j hjS with h | h <;> simp [h]
    have hsub : (S.erase m).image Fin.val ⊆ Finset.range m.val := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
      have hjne : j ≠ m := (Finset.mem_erase.mp hj).1
      have hjle : j ≤ m := Finset.le_max' S j (Finset.mem_of_mem_erase hj)
      exact Finset.mem_range.mpr (lt_of_le_of_ne hjle (Fin.val_ne_of_ne hjne))
    have h3 : ∑ j ∈ S.erase m, (lacunaryFreq j : ℤ) ≤
        ∑ k ∈ Finset.range m.val, ((2 ^ (k + 1) : ℕ) : ℤ) := by
      have hinj : Set.InjOn Fin.val (S.erase m : Set (Fin n)) := fun a _ b _ h ↦ Fin.ext h
      have hsum_img : ∑ j ∈ S.erase m, (lacunaryFreq j : ℤ) =
          ∑ k ∈ (S.erase m).image Fin.val, ((2 ^ (k + 1) : ℕ) : ℤ) :=
        (Finset.sum_image (f := fun k : ℕ ↦ ((2 ^ (k + 1) : ℕ) : ℤ)) hinj).symm
      rw [hsum_img]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.cast_nonneg _
    have hgeom : ∀ r : ℕ, ∑ k ∈ Finset.range r, ((2 ^ (k + 1) : ℕ) : ℤ) =
        ((2 ^ (r + 1) : ℕ) : ℤ) - 2 := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast [pow_succ]
        ring
    rw [hgeom m.val] at h3
    have habs_m : |(lacunaryFreq m : ℤ)| = ((2 ^ (m.val + 1) : ℕ) : ℤ) :=
      abs_of_nonneg (Nat.cast_nonneg _)
    rw [habs_m]
    linarith
  rw [hsplit]
  intro hzero
  have heq : -(σ m * (lacunaryFreq m : ℤ)) = ∑ j ∈ S.erase m, σ j * (lacunaryFreq j : ℤ) := by
    linarith
  have habs_eq : |(lacunaryFreq m : ℤ)| = |∑ j ∈ S.erase m, σ j * (lacunaryFreq j : ℤ)| := by
    rw [← heq, abs_neg, abs_mul]
    rcases hσ m hm_mem with h | h <;> simp [h]
  linarith

/-- For every nonzero integer `k`, the uniform expectation of `exp(i k θ)` over `[-π, π]`
vanishes (`main.tex:355`, eq. (id)). -/
theorem integral_exp_int_mul_I_uniformPiMeasure {k : ℤ} (hk : k ≠ 0) :
    ∫ θ, Complex.exp ((k : ℂ) * Complex.I * (θ : ℂ)) ∂uniformPiMeasure = 0 := by
  rw [integral_uniformPiMeasure_eq]
  have hc : ((k : ℂ) * Complex.I) ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hk) Complex.I_ne_zero
  have hint :
      ∫ θ in (-Real.pi)..Real.pi, Complex.exp (((k : ℂ) * Complex.I) * (θ : ℂ)) =
        (Complex.exp (((k : ℂ) * Complex.I) * (Real.pi : ℂ)) -
          Complex.exp (((k : ℂ) * Complex.I) * ((-Real.pi : ℝ) : ℂ))) /
          ((k : ℂ) * Complex.I) :=
    integral_exp_mul_complex hc
  rw [hint]
  have hdiff :
      ((k : ℂ) * Complex.I) * (Real.pi : ℂ) =
        ((k : ℂ) * Complex.I) * ((-Real.pi : ℝ) : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, sub_self, zero_div,
    smul_zero]

/-! ### Sampling Vector `x(θ)` and Lemma 1 (`main.tex:335-406`) -/

/-- Big-endian `n`-bit binary representation of `i : ℕ`: bit `j : Fin n` is bit `n - 1 - j` of
`i` (matching the explicit entry order in `main.tex:338-347` and `S(θ)|0⟩` in eq. (3)). -/
def samplingBits (n i : ℕ) (j : Fin n) : Bool :=
  Nat.testBit i (n - 1 - j.val)

/-- Every bit of `0` is `false`. -/
@[simp] theorem samplingBits_zero (n : ℕ) (j : Fin n) : samplingBits n 0 j = false := by
  simp [samplingBits]

/-- Distinct indices below `2 ^ n` have distinct `n`-bit binary representations. -/
theorem samplingBits_injective {n i j : ℕ} (hi : i < 2 ^ n) (hj : j < 2 ^ n)
    (h : samplingBits n i = samplingBits n j) : i = j := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < n
  · have hidx : n - 1 - (n - 1 - k) = k := by omega
    have hfun := congrFun h ⟨n - 1 - k, by omega⟩
    simpa [samplingBits, hidx] using hfun
  · have hge : n ≤ k := not_lt.mp hk
    have h1 : i < 2 ^ k := lt_of_lt_of_le hi (Nat.pow_le_pow_right (by decide) hge)
    have h2 : j < 2 ^ k := lt_of_lt_of_le hj (Nat.pow_le_pow_right (by decide) hge)
    rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]

/-- Single-coordinate trigonometric factor `cos(ω θ)` (for bit `false`) or `sin(ω θ)`
(for bit `true`). -/
noncomputable def trigBitFactor (b : Bool) (x : ℝ) : ℝ :=
  if b then Real.sin x else Real.cos x

/-- `trigBitFactor false x = Real.cos x`. -/
@[simp] theorem trigBitFactor_false (x : ℝ) : trigBitFactor false x = Real.cos x := by
  unfold trigBitFactor; rfl

/-- `trigBitFactor true x = Real.sin x`. -/
@[simp] theorem trigBitFactor_true (x : ℝ) : trigBitFactor true x = Real.sin x := by
  unfold trigBitFactor; rfl

/-- Real coordinates of the random sampling vector `x(θ) ∈ ℝ^N` from Lemma 1
(`main.tex:337-347`), with `n = ⌈log₂ N⌉`. -/
noncomputable def samplingVecReal (N : ℕ) (θ : ℝ) (i : Fin N) : ℝ :=
  Real.sqrt ((2 ^ Nat.clog 2 N : ℝ) / (N : ℝ)) *
    ∏ j : Fin (Nat.clog 2 N), trigBitFactor (samplingBits (Nat.clog 2 N) i.val j)
      ((lacunaryFreq j : ℝ) * θ)

/-- Product formula for `samplingVecReal` at power-of-two dimension `N = 2 ^ n`. -/
theorem samplingVecReal_pow_two (n : ℕ) (θ : ℝ) (i : Fin (2 ^ n)) :
    samplingVecReal (2 ^ n) θ i =
      ∏ j : Fin n, trigBitFactor (samplingBits n i.val j) ((lacunaryFreq j : ℝ) * θ) := by
  have hclog : Nat.clog 2 (2 ^ n) = n := Nat.clog_pow 2 n (by decide)
  have hcoef : (2 ^ Nat.clog 2 (2 ^ n) : ℝ) / ((2 ^ n : ℕ) : ℝ) = 1 := by
    rw [hclog]
    push_cast
    exact div_self (ne_of_gt (by positivity : (0 : ℝ) < (2 : ℝ) ^ n))
  unfold samplingVecReal
  rw [hcoef, Real.sqrt_one, one_mul, hclog]

/-- Zero-th entry of `samplingVecReal` at power-of-two dimension `N = 2 ^ n`. -/
theorem samplingVecReal_pow_two_zero (n : ℕ) (θ : ℝ) :
    samplingVecReal (2 ^ n) θ ⟨0, pow_pos (by decide) n⟩ =
      ∏ j : Fin n, Real.cos ((lacunaryFreq j : ℝ) * θ) := by
  rw [samplingVecReal_pow_two]
  simp

/-- Complex-embedded sampling vector `|x(θ)⟩ ∈ ℂ^N` (`main.tex:337`). -/
noncomputable def samplingVec (N : ℕ) (θ : ℝ) : EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 fun i ↦ (samplingVecReal N θ i : ℂ)

/-- Coordinate projection of `samplingVec`. -/
theorem samplingVec_apply (N : ℕ) (θ : ℝ) (i : Fin N) :
    (samplingVec N θ).ofLp i = (samplingVecReal N θ i : ℂ) := by
  unfold samplingVec; rfl

/-- Continuity of `θ ↦ samplingVecReal N θ i`. -/
theorem continuous_samplingVecReal (N : ℕ) (i : Fin N) :
    Continuous (fun θ ↦ samplingVecReal N θ i) := by
  unfold samplingVecReal
  refine continuous_const.mul (continuous_finsetProd _ fun j _ ↦ ?_)
  unfold trigBitFactor
  split_ifs
  · exact Real.continuous_sin.comp (continuous_const.mul continuous_id)
  · exact Real.continuous_cos.comp (continuous_const.mul continuous_id)

/-- Continuity of `θ ↦ samplingVec N θ`. -/
theorem continuous_samplingVec (N : ℕ) : Continuous (samplingVec N) := by
  unfold samplingVec
  refine (EuclideanSpace.equiv (Fin N) ℂ).symm.continuous.comp ?_
  refine continuous_pi fun i ↦ ?_
  exact Complex.continuous_ofReal.comp (continuous_samplingVecReal N i)

/-- The sum of squared trigonometric products over all `n`-bit strings equals `1`. -/
private theorem sum_prod_trigBitFactor_sq_eq_one (n : ℕ) (θ : ℝ) :
    ∑ b : Fin n → Bool,
      ∏ j : Fin n, trigBitFactor (b j) ((lacunaryFreq j : ℝ) * θ) ^ 2 = 1 := by
  have hprod := Fintype.prod_sum
    (fun (j : Fin n) (bit : Bool) ↦ trigBitFactor bit ((lacunaryFreq j : ℝ) * θ) ^ 2)
  rw [← hprod]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  simp [Real.sin_sq_add_cos_sq]

/-- Squared Euclidean norm bound `‖x(θ)‖² ≤ 2^{⌈log₂ N⌉} / N` for every `θ : ℝ`. -/
theorem samplingVec_norm_sq_le {N : ℕ} (hN : 0 < N) (θ : ℝ) :
    ‖samplingVec N θ‖ ^ 2 ≤ (2 ^ Nat.clog 2 N : ℝ) / (N : ℝ) := by
  let n := Nat.clog 2 N
  have hle_pow : N ≤ 2 ^ n := Nat.le_pow_clog (by decide) N
  rw [EuclideanSpace.norm_sq_eq]
  have hcoef_nn : (0 : ℝ) ≤ (2 ^ n : ℝ) / (N : ℝ) := by positivity
  have hterm (i : Fin N) :
      ‖(samplingVec N θ).ofLp i‖ ^ 2 =
        ((2 ^ n : ℝ) / (N : ℝ)) *
          ∏ j : Fin n, trigBitFactor (samplingBits n i.val j) ((lacunaryFreq j : ℝ) * θ) ^ 2 := by
    simp only [samplingVec, WithLp.ofLp_toLp, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      samplingVecReal, mul_pow, Finset.prod_pow]
    dsimp only [n]
    rw [Real.sq_sqrt hcoef_nn]
  simp_rw [hterm, ← Finset.mul_sum]
  have hinj : Function.Injective (fun i : Fin N ↦ samplingBits n i.val) := by
    intro i j hij
    exact Fin.ext (samplingBits_injective (lt_of_lt_of_le i.isLt hle_pow)
      (lt_of_lt_of_le j.isLt hle_pow) hij)
  have hsum_le :
      ∑ i : Fin N,
        ∏ j : Fin n, trigBitFactor (samplingBits n i.val j) ((lacunaryFreq j : ℝ) * θ) ^ 2 ≤ 1 := by
    rw [← sum_prod_trigBitFactor_sq_eq_one n θ]
    have himg :
        ∑ i : Fin N,
          ∏ j : Fin n, trigBitFactor (samplingBits n i.val j) ((lacunaryFreq j : ℝ) * θ) ^ 2 =
        ∑ b ∈ Finset.univ.image (fun i : Fin N ↦ samplingBits n i.val),
          ∏ j : Fin n, trigBitFactor (b j) ((lacunaryFreq j : ℝ) * θ) ^ 2 :=
      (Finset.sum_image
        (f := fun b : Fin n → Bool ↦
          ∏ j : Fin n, trigBitFactor (b j) ((lacunaryFreq j : ℝ) * θ) ^ 2)
        fun a _ b _ h ↦ hinj h).symm
    rw [himg]
    exact Finset.sum_le_univ_sum_of_nonneg fun b ↦ Finset.prod_nonneg fun j _ ↦ sq_nonneg _
  calc
    ((2 ^ n : ℝ) / (N : ℝ)) *
        ∑ i : Fin N,
          ∏ j : Fin n, trigBitFactor (samplingBits n i.val j) ((lacunaryFreq j : ℝ) * θ) ^ 2
      ≤ ((2 ^ n : ℝ) / (N : ℝ)) * 1 := mul_le_mul_of_nonneg_left hsum_le hcoef_nn
    _ = (2 ^ n : ℝ) / (N : ℝ) := mul_one _

/-- For `N = 2 ^ n`, the sampling vector `x(θ)` is an exact unit vector (`‖x(θ)‖ = 1`). -/
theorem samplingVec_norm_sq_eq_one_pow_two (n : ℕ) (θ : ℝ) :
    ‖samplingVec (2 ^ n) θ‖ ^ 2 = 1 := by
  have hclog : Nat.clog 2 (2 ^ n) = n := Nat.clog_pow 2 n (by decide)
  rw [EuclideanSpace.norm_sq_eq]
  have hcoef : (2 ^ n : ℝ) / ((2 ^ n : ℕ) : ℝ) = 1 := by
    push_cast
    exact div_self (ne_of_gt (by positivity : (0 : ℝ) < (2 : ℝ) ^ n))
  have hterm (i : Fin (2 ^ n)) :
      ‖(samplingVec (2 ^ n) θ).ofLp i‖ ^ 2 =
        ∏ j : Fin n, trigBitFactor (samplingBits n i.val j) ((lacunaryFreq j : ℝ) * θ) ^ 2 := by
    simp only [samplingVec, WithLp.ofLp_toLp, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      samplingVecReal, Finset.prod_pow]
    rw [hclog, hcoef, Real.sqrt_one, one_mul]
  simp_rw [hterm]
  have hinj : Function.Injective (fun i : Fin (2 ^ n) ↦ samplingBits n i.val) := by
    intro i j hij
    exact Fin.ext (samplingBits_injective i.isLt j.isLt hij)
  have hbij : Function.Bijective (fun i : Fin (2 ^ n) ↦ samplingBits n i.val) := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, ?_⟩
    simp [Fintype.card_pi]
  rw [Fintype.sum_bijective (fun i : Fin (2 ^ n) ↦ samplingBits n i.val) hbij
    (fun i ↦ ∏ j : Fin n, trigBitFactor (samplingBits n i.val j) ((lacunaryFreq j : ℝ) * θ) ^ 2)
    (fun b ↦ ∏ j : Fin n, trigBitFactor (b j) ((lacunaryFreq j : ℝ) * θ) ^ 2) (fun _ ↦ rfl)]
  exact sum_prod_trigBitFactor_sq_eq_one n θ

/-- Exact norm `‖x(θ)‖ = 1` when `N = 2 ^ n`. -/
theorem samplingVec_norm_eq_one_pow_two (n : ℕ) (θ : ℝ) :
    ‖samplingVec (2 ^ n) θ‖ = 1 := by
  have hsq := samplingVec_norm_sq_eq_one_pow_two n θ
  have hnn : 0 ≤ ‖samplingVec (2 ^ n) θ‖ := norm_nonneg _
  nlinarith

/-- Fourier coefficient table for expanding `trigBitFactor b₁ x * trigBitFactor b₂ x` into
`∑_{t : Fin 3} c(b₁, b₂, t) * exp(2 i * s(t) * x)` with `s = ![0, 1, -1]`. -/
private noncomputable def trigPairCoeff (b₁ b₂ : Bool) (t : Fin 3) : ℂ :=
  match b₁, b₂, t with
  | false, false, ⟨0, _⟩ => (1 / 2 : ℂ)
  | false, false, ⟨1, _⟩ => (1 / 4 : ℂ)
  | false, false, ⟨2, _⟩ => (1 / 4 : ℂ)
  | true, true, ⟨0, _⟩ => (1 / 2 : ℂ)
  | true, true, ⟨1, _⟩ => -(1 / 4 : ℂ)
  | true, true, ⟨2, _⟩ => -(1 / 4 : ℂ)
  | false, true, ⟨0, _⟩ => 0
  | false, true, ⟨1, _⟩ => (1 / (4 * Complex.I) : ℂ)
  | false, true, ⟨2, _⟩ => -(1 / (4 * Complex.I) : ℂ)
  | true, false, ⟨0, _⟩ => 0
  | true, false, ⟨1, _⟩ => (1 / (4 * Complex.I) : ℂ)
  | true, false, ⟨2, _⟩ => -(1 / (4 * Complex.I) : ℂ)

/-- Frequency sign index `0, 1, -1` for `Fin 3`. -/
private def trigSign : Fin 3 → ℤ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => -1

/-- Pointwise Fourier identity for the product of two single-coordinate trigonometric factors. -/
private theorem trigBitFactor_mul_eq_sum (b₁ b₂ : Bool) (x : ℝ) :
    ((trigBitFactor b₁ x * trigBitFactor b₂ x : ℝ) : ℂ) =
      ∑ t : Fin 3, trigPairCoeff b₁ b₂ t *
        Complex.exp ((2 * (trigSign t : ℂ) : ℂ) * Complex.I * (x : ℂ)) := by
  have hexp_pos :
      Complex.exp ((2 : ℂ) * Complex.I * (x : ℂ)) =
        Complex.exp ((x : ℂ) * Complex.I) * Complex.exp ((x : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  have hexp_neg :
      Complex.exp (-(2 * Complex.I * (x : ℂ))) =
        Complex.exp (-((x : ℂ) * Complex.I)) * Complex.exp (-((x : ℂ) * Complex.I)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  have hcancel :
      Complex.exp ((x : ℂ) * Complex.I) * Complex.exp (-((x : ℂ) * Complex.I)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hneg_arg : (-(x : ℂ)) * Complex.I = -((x : ℂ) * Complex.I) := by ring
  cases b₁ <;> cases b₂
  · rw [Fin.sum_univ_three]
    simp only [trigBitFactor, Bool.false_eq_true, ↓reduceIte, Complex.ofReal_mul,
      Complex.ofReal_cos, trigPairCoeff, trigSign, Int.cast_zero, Int.cast_one, Int.cast_neg,
      mul_zero, zero_mul, Complex.exp_zero, mul_one, mul_neg, neg_mul]
    rw [Complex.cos, hneg_arg, hexp_pos, hexp_neg]
    linear_combination (1 / 2 : ℂ) * hcancel
  · rw [Fin.sum_univ_three]
    simp only [trigBitFactor, Bool.false_eq_true, ↓reduceIte, Complex.ofReal_mul,
      Complex.ofReal_cos, Complex.ofReal_sin, trigPairCoeff, trigSign, Int.cast_zero, Int.cast_one,
      Int.cast_neg, mul_zero, zero_mul, Complex.exp_zero, mul_one, mul_neg, neg_mul, zero_add]
    rw [Complex.cos, Complex.sin, hneg_arg, hexp_pos, hexp_neg]
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    field_simp [hI]
    linear_combination (4 * Complex.exp (-(↑x * Complex.I)) ^ 2 -
      4 * Complex.exp (↑x * Complex.I) ^ 2) * Complex.I_sq
  · rw [Fin.sum_univ_three]
    simp only [trigBitFactor, Bool.false_eq_true, ↓reduceIte, Complex.ofReal_mul,
      Complex.ofReal_cos, Complex.ofReal_sin, trigPairCoeff, trigSign, Int.cast_zero, Int.cast_one,
      Int.cast_neg, mul_zero, zero_mul, Complex.exp_zero, mul_one, mul_neg, neg_mul, zero_add]
    rw [Complex.cos, Complex.sin, hneg_arg, hexp_pos, hexp_neg]
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    field_simp [hI]
    linear_combination (4 * Complex.exp (-(↑x * Complex.I)) ^ 2 -
      4 * Complex.exp (↑x * Complex.I) ^ 2) * Complex.I_sq
  · rw [Fin.sum_univ_three]
    simp only [trigBitFactor, ↓reduceIte, Complex.ofReal_mul, Complex.ofReal_sin,
      trigPairCoeff, trigSign, Int.cast_zero, Int.cast_one, Int.cast_neg, mul_zero, zero_mul,
      Complex.exp_zero, mul_one, mul_neg, neg_mul]
    rw [Complex.sin, hneg_arg, hexp_pos, hexp_neg]
    linear_combination ((Complex.exp (-(↑x * Complex.I)) - Complex.exp (↑x * Complex.I)) ^ 2 / 4) *
      Complex.I_sq + (1 / 2 : ℂ) * hcancel

/-- Key unbiasedness lemma (`main.tex:383-398`):
`𝔼_{θ ∼ 𝒟}[x_j(θ) x_k(θ)] = δ_{jk} / N`. -/
theorem expect_samplingVecReal_mul {N : ℕ} (hN : 0 < N) (j k : Fin N) :
    ∫ θ, samplingVecReal N θ j * samplingVecReal N θ k ∂uniformPiMeasure =
      if j = k then (1 : ℝ) / (N : ℝ) else 0 := by
  let n := Nat.clog 2 N
  have hle_pow : N ≤ 2 ^ n := Nat.le_pow_clog (by decide) N
  have hcoef_nn : (0 : ℝ) ≤ (2 ^ n : ℝ) / (N : ℝ) := by positivity
  suffices hC :
      ∫ θ, ((samplingVecReal N θ j * samplingVecReal N θ k : ℝ) : ℂ) ∂uniformPiMeasure =
        if j = k then (1 : ℂ) / (N : ℂ) else 0 by
    have hcomm :
        ∫ θ, ((samplingVecReal N θ j * samplingVecReal N θ k : ℝ) : ℂ) ∂uniformPiMeasure =
          ((∫ θ, samplingVecReal N θ j * samplingVecReal N θ k ∂uniformPiMeasure : ℝ) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm
        (integrable_uniformPiMeasure_of_continuous
          ((continuous_samplingVecReal N j).mul (continuous_samplingVecReal N k)))
    have hre := congrArg Complex.re (hcomm.symm.trans hC)
    simpa [apply_ite Complex.re] using hre
  have hprod_eq (θ : ℝ) :
      ((samplingVecReal N θ j * samplingVecReal N θ k : ℝ) : ℂ) =
        (((2 ^ n : ℝ) / (N : ℝ)) : ℂ) *
          ∑ τ : Fin n → Fin 3,
            (∏ r : Fin n, trigPairCoeff (samplingBits n j.val r) (samplingBits n k.val r) (τ r)) *
              Complex.exp
                ((((2 * ∑ r : Fin n, trigSign (τ r) * (lacunaryFreq r : ℤ)) : ℤ) : ℂ) *
                  Complex.I * (θ : ℂ)) := by
    have h1 : samplingVecReal N θ j * samplingVecReal N θ k =
        ((2 ^ n : ℝ) / (N : ℝ)) *
          ∏ r : Fin n,
            (trigBitFactor (samplingBits n j.val r) ((lacunaryFreq r : ℝ) * θ) *
              trigBitFactor (samplingBits n k.val r) ((lacunaryFreq r : ℝ) * θ)) := by
      unfold samplingVecReal
      dsimp only [n]
      have hsq : Real.sqrt ((2 ^ n : ℝ) / (N : ℝ)) * Real.sqrt ((2 ^ n : ℝ) / (N : ℝ)) =
          (2 ^ n : ℝ) / (N : ℝ) := Real.mul_self_sqrt hcoef_nn
      calc
        Real.sqrt ((2 ^ n : ℝ) / (N : ℝ)) *
            (∏ r : Fin n, trigBitFactor (samplingBits n j.val r) ((lacunaryFreq r : ℝ) * θ)) *
            (Real.sqrt ((2 ^ n : ℝ) / (N : ℝ)) *
              (∏ r : Fin n, trigBitFactor (samplingBits n k.val r) ((lacunaryFreq r : ℝ) * θ)))
          = (Real.sqrt ((2 ^ n : ℝ) / (N : ℝ)) * Real.sqrt ((2 ^ n : ℝ) / (N : ℝ))) *
              ((∏ r : Fin n, trigBitFactor (samplingBits n j.val r) ((lacunaryFreq r : ℝ) * θ)) *
                (∏ r : Fin n,
                  trigBitFactor (samplingBits n k.val r) ((lacunaryFreq r : ℝ) * θ))) := by ring
        _ = ((2 ^ n : ℝ) / (N : ℝ)) *
              ∏ r : Fin n,
                (trigBitFactor (samplingBits n j.val r) ((lacunaryFreq r : ℝ) * θ) *
                  trigBitFactor (samplingBits n k.val r) ((lacunaryFreq r : ℝ) * θ)) := by
            rw [hsq, Finset.prod_mul_distrib]
    rw [h1, Complex.ofReal_mul, Complex.ofReal_prod]
    congr 1
    · push_cast; rfl
    have hterm_eq (r : Fin n) :
        ((trigBitFactor (samplingBits n j.val r) ((lacunaryFreq r : ℝ) * θ) *
            trigBitFactor (samplingBits n k.val r) ((lacunaryFreq r : ℝ) * θ) : ℝ) : ℂ) =
          ∑ t : Fin 3, trigPairCoeff (samplingBits n j.val r) (samplingBits n k.val r) t *
            Complex.exp ((2 * (trigSign t : ℂ) : ℂ) * Complex.I *
              (((lacunaryFreq r : ℝ) * θ : ℝ) : ℂ)) :=
      trigBitFactor_mul_eq_sum _ _ _
    rw [Finset.prod_congr rfl fun r _ ↦ hterm_eq r, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [Finset.prod_mul_distrib, ← Complex.exp_sum]
    congr 2
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    ring
  simp_rw [hprod_eq]
  rw [integral_const_mul]
  have hint_term (τ : Fin n → Fin 3) :
      Integrable (fun θ : ℝ ↦
        (∏ r : Fin n, trigPairCoeff (samplingBits n j.val r) (samplingBits n k.val r) (τ r)) *
          Complex.exp
            ((((2 * ∑ r : Fin n, trigSign (τ r) * (lacunaryFreq r : ℤ)) : ℤ) : ℂ) *
              Complex.I * (θ : ℂ))) uniformPiMeasure :=
    integrable_uniformPiMeasure_of_continuous <|
      continuous_const.mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  rw [integral_finsetSum _ fun τ _ ↦ hint_term τ]
  have hsum_single :
      ∑ τ : Fin n → Fin 3,
        ∫ θ, (∏ r : Fin n, trigPairCoeff (samplingBits n j.val r) (samplingBits n k.val r) (τ r)) *
          Complex.exp
            ((((2 * ∑ r : Fin n, trigSign (τ r) * (lacunaryFreq r : ℤ)) : ℤ) : ℂ) *
              Complex.I * (θ : ℂ)) ∂uniformPiMeasure =
      ∏ r : Fin n, trigPairCoeff (samplingBits n j.val r) (samplingBits n k.val r) 0 := by
    rw [Finset.sum_eq_single (fun _ : Fin n ↦ (0 : Fin 3))]
    · simp [trigSign]
    · intro τ _ hτ_ne
      rw [integral_const_mul]
      have hne_exists : ∃ r : Fin n, τ r ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hτ_ne (funext hall)
      let S : Finset (Fin n) := Finset.univ.filter fun r ↦ τ r ≠ 0
      have hS_nonempty : S.Nonempty := by
        rcases hne_exists with ⟨r, hr⟩
        exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩⟩
      have hsum_S :
          ∑ r : Fin n, trigSign (τ r) * (lacunaryFreq r : ℤ) =
            ∑ r ∈ S, trigSign (τ r) * (lacunaryFreq r : ℤ) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ S) fun r _ hr ↦ ?_
        have hr0 : τ r = 0 := by
          by_contra h
          exact hr (Finset.mem_filter.mpr ⟨Finset.mem_univ r, h⟩)
        simp [hr0, trigSign]
      have hnonzero : (2 * ∑ r : Fin n, trigSign (τ r) * (lacunaryFreq r : ℤ)) ≠ 0 := by
        rw [hsum_S]
        refine mul_ne_zero (by decide) ?_
        refine signedSum_lacunaryFreq_ne_zero hS_nonempty (fun r ↦ trigSign (τ r)) ?_
        intro r hr
        have hr0 : τ r ≠ 0 := (Finset.mem_filter.mp hr).2
        match htr : τ r with
        | ⟨0, _⟩ => exact absurd htr hr0
        | ⟨1, _⟩ => exact Or.inl rfl
        | ⟨2, _⟩ => exact Or.inr rfl
      rw [integral_exp_int_mul_I_uniformPiMeasure hnonzero, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [hsum_single]
  by_cases hjk : j = k
  · subst hjk
    have hcoeff_diag : ∀ r : Fin n,
        trigPairCoeff (samplingBits n j.val r) (samplingBits n j.val r) 0 = (1 / 2 : ℂ) := by
      intro r
      cases samplingBits n j.val r <;> rfl
    simp_rw [hcoeff_diag]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ↓reduceIte]
    have h2 : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    push_cast
    rw [one_div, inv_pow, div_mul_eq_mul_div, mul_inv_cancel₀ h2]
  · simp only [hjk, ↓reduceIte]
    have hbit_ne : samplingBits n j.val ≠ samplingBits n k.val := fun h ↦
      hjk (Fin.ext (samplingBits_injective (lt_of_lt_of_le j.isLt hle_pow)
        (lt_of_lt_of_le k.isLt hle_pow) h))
    have hex : ∃ r : Fin n, samplingBits n j.val r ≠ samplingBits n k.val r := by
      by_contra hall
      push Not at hall
      exact hbit_ne (funext hall)
    rcases hex with ⟨r, hr⟩
    have hzero : trigPairCoeff (samplingBits n j.val r) (samplingBits n k.val r) 0 = 0 := by
      cases h1 : samplingBits n j.val r <;> cases h2 : samplingBits n k.val r
      · exact absurd (h1.trans h2.symm) hr
      · rfl
      · rfl
      · exact absurd (h1.trans h2.symm) hr
    rw [Finset.prod_eq_zero (Finset.mem_univ r) hzero, mul_zero]

/-- For every unit vector `w ∈ ℂ^N`, `𝔼_{θ ∼ 𝒟} |⟨x(θ), w⟩|² = 1 / N` (`main.tex:399-403`). -/
theorem expect_sq_norm_inner_samplingVec {N : ℕ} (hN : 0 < N)
    {w : EuclideanSpace ℂ (Fin N)} (hw : ‖w‖ = 1) :
    ∫ θ, ‖⟪samplingVec N θ, w⟫_ℂ‖ ^ 2 ∂uniformPiMeasure = (1 : ℝ) / (N : ℝ) := by
  have hnorm_sq (θ : ℝ) :
      ‖⟪samplingVec N θ, w⟫_ℂ‖ ^ 2 =
        (∑ j : Fin N, ∑ k : Fin N,
          ((samplingVecReal N θ j * samplingVecReal N θ k : ℝ) : ℂ) *
            (star (w.ofLp j) * w.ofLp k)).re := by
    have hinner : ⟪samplingVec N θ, w⟫_ℂ =
        ∑ k : Fin N, (samplingVecReal N θ k : ℂ) * w.ofLp k := by
      simp [samplingVec, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    have hstar : star ⟪samplingVec N θ, w⟫_ℂ =
        ∑ j : Fin N, (samplingVecReal N θ j : ℂ) * star (w.ofLp j) := by
      rw [hinner, star_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Complex.conj_ofReal]
    have hmul :
        ⟪samplingVec N θ, w⟫_ℂ * star ⟪samplingVec N θ, w⟫_ℂ =
          ∑ j : Fin N, ∑ k : Fin N,
            ((samplingVecReal N θ j * samplingVecReal N θ k : ℝ) : ℂ) *
              (star (w.ofLp j) * w.ofLp k) := by
      rw [hstar, hinner, Finset.sum_mul_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      push_cast
      ring
    have hre_eq := congrArg Complex.re hmul
    rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re] at hre_eq
    exact hre_eq
  simp_rw [hnorm_sq]
  have hint_prod (j k : Fin N) :
      Integrable (fun θ ↦ (((samplingVecReal N θ j * samplingVecReal N θ k : ℝ) : ℂ) *
        (star (w.ofLp j) * w.ofLp k)).re) uniformPiMeasure :=
    integrable_uniformPiMeasure_of_continuous <|
      Complex.continuous_re.comp
        ((Complex.continuous_ofReal.comp
          ((continuous_samplingVecReal N j).mul (continuous_samplingVecReal N k))).mul
            continuous_const)
  simp_rw [Complex.re_sum]
  rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hint_prod j k]
  have hinner_sum (j : Fin N) :
      ∫ θ, ∑ k : Fin N, (((samplingVecReal N θ j * samplingVecReal N θ k : ℝ) : ℂ) *
        (star (w.ofLp j) * w.ofLp k)).re ∂uniformPiMeasure =
      (1 / (N : ℝ)) * ‖w.ofLp j‖ ^ 2 := by
    rw [integral_finsetSum _ fun k _ ↦ hint_prod j k]
    have hterm (k : Fin N) :
        ∫ θ, (((samplingVecReal N θ j * samplingVecReal N θ k : ℝ) : ℂ) *
          (star (w.ofLp j) * w.ofLp k)).re ∂uniformPiMeasure =
        (if j = k then (1 : ℝ) / (N : ℝ) else 0) * (star (w.ofLp j) * w.ofLp k).re := by
      have hre (θ : ℝ) :
          (((samplingVecReal N θ j * samplingVecReal N θ k : ℝ) : ℂ) *
            (star (w.ofLp j) * w.ofLp k)).re =
          (samplingVecReal N θ j * samplingVecReal N θ k) * (star (w.ofLp j) * w.ofLp k).re := by
        simp [Complex.mul_re]
      simp_rw [hre]
      rw [integral_mul_const, expect_samplingVecReal_mul hN j k]
    simp_rw [hterm]
    rw [Finset.sum_eq_single j]
    · simp [Complex.conj_mul', ← Complex.ofReal_pow]
    · intro k _ hkj
      simp [Ne.symm hkj]
    · intro h; exact absurd (Finset.mem_univ j) h
  simp_rw [hinner_sum, ← Finset.mul_sum]
  have hwnorm : ∑ j : Fin N, ‖w.ofLp j‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, hw, one_pow]
  rw [hwnorm, mul_one]

/-- A square complex matrix `A` is unitarily similar to a diagonal matrix (`main.tex:278`). -/
def IsUnitarilyDiagonalizable {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  ∃ (W : Matrix.unitaryGroup (Fin N) ℂ) (d : Fin N → ℂ),
    A = (W : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal d * (W : Matrix (Fin N) (Fin N) ℂ)ᴴ

/-- Every normal complex square matrix is unitarily similar to a diagonal matrix. -/
private theorem isUnitarilyDiagonalizable_of_isStarNormal {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℂ) [IsStarNormal A] : IsUnitarilyDiagonalizable A := by
  rcases Matrix.exists_mem_unitaryGroup_star_mul_mul_eq_diagonal A with ⟨W, hW, d, hdiag⟩
  refine ⟨⟨W, hW⟩, d, ?_⟩
  have hmul_right : W * Wᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hW
  have hdiag' : Wᴴ * A * W = Matrix.diagonal d := by
    simpa [Matrix.star_eq_conjTranspose] using hdiag
  calc
    A = 1 * A * 1 := by simp
    _ = (W * Wᴴ) * A * (W * Wᴴ) := by rw [hmul_right]
    _ = W * (Wᴴ * A * W) * Wᴴ := by simp [Matrix.mul_assoc]
    _ = W * Matrix.diagonal d * Wᴴ := by rw [hdiag']

/-- For any rectangular matrix `A ∈ ℂ^{N × M}`, `A Aᴴ` is unitarily diagonalizable
(`main.tex:276, 278, 423`). -/
theorem isUnitarilyDiagonalizable_mul_conjTranspose {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℂ) :
    IsUnitarilyDiagonalizable (A * Aᴴ) := by
  have hsa : IsSelfAdjoint (A * Aᴴ) := by
    change star (A * Aᴴ) = A * Aᴴ
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
  have : IsStarNormal (A * Aᴴ) := hsa.isStarNormal
  exact isUnitarilyDiagonalizable_of_isStarNormal (A * Aᴴ)

/-- Every unitary matrix `U ∈ U(N)` is unitarily diagonalizable (`main.tex:278`). -/
theorem isUnitarilyDiagonalizable_unitary {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) :
    IsUnitarilyDiagonalizable (U : Matrix (Fin N) (Fin N) ℂ) := by
  have : IsStarNormal (U : Matrix (Fin N) (Fin N) ℂ) :=
    isStarNormal_of_mem_unitary U.2
  exact isUnitarilyDiagonalizable_of_isStarNormal (U : Matrix (Fin N) (Fin N) ℂ)

/-- **Lemma 1** (`main.tex:335-352`, generalized to arbitrary `A ∈ ℂ^{N × N}`):
`𝔼_{θ ∼ 𝒟} ⟨x(θ), A x(θ)⟩ = Tr(A) / N`. -/
theorem lemma1_expect_quadForm_eq_normalizedTrace {N : ℕ} (hN : 0 < N)
    (A : Matrix (Fin N) (Fin N) ℂ) :
    ∫ θ, ⟪samplingVec N θ, Matrix.toEuclideanLin A (samplingVec N θ)⟫_ℂ ∂uniformPiMeasure =
      A.trace / (N : ℂ) := by
  have hexpand (θ : ℝ) :
      ⟪samplingVec N θ, Matrix.toEuclideanLin A (samplingVec N θ)⟫_ℂ =
        ∑ j : Fin N, ∑ k : Fin N,
          ((samplingVecReal N θ j * samplingVecReal N θ k : ℝ) : ℂ) * A j k := by
    simp only [samplingVec, Matrix.toEuclideanLin, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, Matrix.toLpLin_apply, Matrix.mulVec]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Pi.star_apply, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
    ring
  simp_rw [hexpand]
  have hint_jk (j k : Fin N) :
      Integrable (fun θ ↦
        ((samplingVecReal N θ j * samplingVecReal N θ k : ℝ) : ℂ) * A j k) uniformPiMeasure :=
    integrable_uniformPiMeasure_of_continuous <|
      (Complex.continuous_ofReal.comp
        ((continuous_samplingVecReal N j).mul (continuous_samplingVecReal N k))).mul
        continuous_const
  rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hint_jk j k]
  have hrow (j : Fin N) :
      ∫ θ, ∑ k : Fin N, ((samplingVecReal N θ j * samplingVecReal N θ k : ℝ) : ℂ) * A j k
        ∂uniformPiMeasure = A j j / (N : ℂ) := by
    rw [integral_finsetSum _ fun k _ ↦ hint_jk j k]
    have hterm (k : Fin N) :
        ∫ θ, ((samplingVecReal N θ j * samplingVecReal N θ k : ℝ) : ℂ) * A j k
          ∂uniformPiMeasure =
        ((if j = k then (1 : ℝ) / (N : ℝ) else 0 : ℝ) : ℂ) * A j k := by
      have hcomm :
          ∫ θ, ((samplingVecReal N θ j * samplingVecReal N θ k : ℝ) : ℂ) ∂uniformPiMeasure =
            ((∫ θ, samplingVecReal N θ j * samplingVecReal N θ k ∂uniformPiMeasure : ℝ) : ℂ) :=
        Complex.ofRealCLM.integral_comp_comm
          (integrable_uniformPiMeasure_of_continuous
            ((continuous_samplingVecReal N j).mul (continuous_samplingVecReal N k)))
      rw [integral_mul_const, hcomm, expect_samplingVecReal_mul hN j k]
    simp_rw [hterm]
    rw [Finset.sum_eq_single j]
    · simp [div_eq_mul_inv, mul_comm]
    · intro k _ hkj
      simp [Ne.symm hkj]
    · intro h; exact absurd (Finset.mem_univ j) h
  simp_rw [hrow, ← Finset.sum_div]
  rfl

/-! ### Classical Normalized Trace Estimator & Theorem 1 (`main.tex:407-420`) -/

/-- Classical sample-mean estimator `\widehat{Tr(A)/N}` using `m` angles `θ_1, ..., θ_m`
(eq. (2), `main.tex:407`). -/
noncomputable def traceEstimator {N m : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (θ : Fin m → ℝ) : ℂ :=
  (∑ i : Fin m, ⟪samplingVec N (θ i), Matrix.toEuclideanLin A (samplingVec N (θ i))⟫_ℂ) /
    (m : ℂ)

/-- Real part of `traceEstimator` equals the sample mean of real quadratic forms. -/
theorem traceEstimator_re {N m : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (θ : Fin m → ℝ) :
    (traceEstimator A θ).re =
      (∑ i : Fin m,
        (⟪samplingVec N (θ i), Matrix.toEuclideanLin A (samplingVec N (θ i))⟫_ℂ).re) / (m : ℝ) := by
  unfold traceEstimator
  rw [← Complex.ofReal_natCast, Complex.div_ofReal_re, Complex.re_sum]

/-- `traceEstimator` vanishes on the zero matrix. -/
@[simp] theorem traceEstimator_zero {N m : ℕ} (θ : Fin m → ℝ) :
    traceEstimator (0 : Matrix (Fin N) (Fin N) ℂ) θ = 0 := by
  simp [traceEstimator]

/-- Pointwise quadratic form bound `‖⟨x(θ), A x(θ)⟩‖ ≤ (2^{⌈log₂ N⌉} / N) * ‖A‖_{op}`. -/
theorem norm_quadForm_samplingVec_le {N : ℕ} (hN : 0 < N)
    (A : Matrix (Fin N) (Fin N) ℂ) (θ : ℝ) :
    ‖⟪samplingVec N θ, Matrix.toEuclideanLin A (samplingVec N θ)⟫_ℂ‖ ≤
      ((2 ^ Nat.clog 2 N : ℝ) / (N : ℝ)) * Matrix.OrderedSVD.spectralOpNorm A := by
  calc
    ‖⟪samplingVec N θ, Matrix.toEuclideanLin A (samplingVec N θ)⟫_ℂ‖
      ≤ ‖samplingVec N θ‖ * ‖Matrix.toEuclideanLin A (samplingVec N θ)‖ :=
        norm_inner_le_norm _ _
    _ ≤ ‖samplingVec N θ‖ * (Matrix.OrderedSVD.spectralOpNorm A * ‖samplingVec N θ‖) :=
        mul_le_mul_of_nonneg_left
          (Matrix.OrderedSVD.norm_toEuclideanLin_le_spectralOpNorm_mul A _) (norm_nonneg _)
    _ = ‖samplingVec N θ‖ ^ 2 * Matrix.OrderedSVD.spectralOpNorm A := by ring
    _ ≤ ((2 ^ Nat.clog 2 N : ℝ) / (N : ℝ)) * Matrix.OrderedSVD.spectralOpNorm A :=
        mul_le_mul_of_nonneg_right (samplingVec_norm_sq_le hN θ)
          (Matrix.OrderedSVD.spectralOpNorm_nonneg A)

/-- Explicit Chernoff-Hoeffding bound for the normalized trace estimator (`main.tex:410-420`):
if `‖⟨x(θ), A x(θ)⟩‖ ≤ B` for all `θ` (`B > 0`), then `m > 4 B² log(4/δ) / ε²` samples suffice
for `ℙ(| \widehat{Tr(A)/N} - Tr(A)/N | < ε) > 1 - δ`. -/
theorem theorem1_trace_approximation_explicit {N m : ℕ} (hN : 0 < N) (hm : 0 < m)
    (A : Matrix (Fin N) (Fin N) ℂ) {B ε δ : ℝ} (hB : 0 < B)
    (hbound : ∀ θ, ‖⟪samplingVec N θ, Matrix.toEuclideanLin A (samplingVec N θ)⟫_ℂ‖ ≤ B)
    (hε : 0 < ε) (hδ : 0 < δ)
    (hm_ge : 4 * B ^ 2 * Real.log (4 / δ) / ε ^ 2 < (m : ℝ)) :
    1 - δ < (iidUniformPiMeasure m).real
      {θ | ‖traceEstimator A θ - A.trace / (N : ℂ)‖ < ε} := by
  let f : ℝ → ℂ := fun θ ↦ ⟪samplingVec N θ, Matrix.toEuclideanLin A (samplingVec N θ)⟫_ℂ
  have hf_cont : Continuous f :=
    (continuous_samplingVec N).inner
      ((Matrix.toEuclideanLin A).continuous_of_finiteDimensional.comp (continuous_samplingVec N))
  have hre : ∀ θ, (f θ).re ∈ Set.Icc (-B) B := fun θ ↦
    abs_le.mp ((Complex.abs_re_le_norm (f θ)).trans (hbound θ))
  have him : ∀ θ, (f θ).im ∈ Set.Icc (-B) B := fun θ ↦
    abs_le.mp ((Complex.abs_im_le_norm (f θ)).trans (hbound θ))
  have hhoeff := hoeffding_iidUniformPi_complex_norm_ge hm hf_cont.measurable
    (by linarith : -B < B) hre him hε.le
  rw [lemma1_expect_quadForm_eq_normalizedTrace hN A] at hhoeff
  have hexp_lt : 4 * Real.exp (-(m : ℝ) * ε ^ 2 / (B - -B) ^ 2) < δ := by
    have hdenom : (B - -B) ^ 2 = 4 * B ^ 2 := by ring
    rw [hdenom]
    have h4B : 0 < 4 * B ^ 2 := by positivity
    have hmul : 4 * B ^ 2 * Real.log (4 / δ) < (m : ℝ) * ε ^ 2 := by
      exact (div_lt_iff₀ (sq_pos_of_pos hε)).mp hm_ge
    have hlog : Real.log (4 / δ) < (m : ℝ) * ε ^ 2 / (4 * B ^ 2) := by
      rwa [lt_div_iff₀' h4B]
    have hneg : -(m : ℝ) * ε ^ 2 / (4 * B ^ 2) < -Real.log (4 / δ) := by
      have : -(m : ℝ) * ε ^ 2 / (4 * B ^ 2) = -((m : ℝ) * ε ^ 2 / (4 * B ^ 2)) := by ring
      linarith
    have hexp : Real.exp (-(m : ℝ) * ε ^ 2 / (4 * B ^ 2)) < Real.exp (-Real.log (4 / δ)) :=
      Real.exp_strictMono hneg
    rw [Real.exp_neg, Real.exp_log (div_pos (by norm_num) hδ), inv_div] at hexp
    linarith
  have hcompl_lt :
      (iidUniformPiMeasure m).real {θ | ε ≤ ‖traceEstimator A θ - A.trace / (N : ℂ)‖} < δ :=
    lt_of_le_of_lt (by simpa [traceEstimator, f] using hhoeff) hexp_lt
  have hmeas_good :
      MeasurableSet {θ : Fin m → ℝ | ‖traceEstimator A θ - A.trace / (N : ℂ)‖ < ε} := by
    have hcont_est :
        Continuous (fun θ : Fin m → ℝ ↦ ‖traceEstimator A θ - A.trace / (N : ℂ)‖) := by
      refine Continuous.norm ?_
      refine Continuous.sub ?_ continuous_const
      refine Continuous.div_const ?_ _
      exact continuous_finsetSum _ fun i _ ↦ hf_cont.comp (continuous_apply i)
    exact measurableSet_lt hcont_est.measurable measurable_const
  have hcompl_eq :
      {θ : Fin m → ℝ | ‖traceEstimator A θ - A.trace / (N : ℂ)‖ < ε}ᶜ =
        {θ : Fin m → ℝ | ε ≤ ‖traceEstimator A θ - A.trace / (N : ℂ)‖} := by
    ext θ; simp [not_lt]
  have hprob_add :
      (iidUniformPiMeasure m).real {θ | ‖traceEstimator A θ - A.trace / (N : ℂ)‖ < ε} +
        (iidUniformPiMeasure m).real {θ | ε ≤ ‖traceEstimator A θ - A.trace / (N : ℂ)‖} = 1 := by
    rw [← hcompl_eq, measureReal_compl hmeas_good, measureReal_univ_iidUniformPiMeasure]
    ring
  linarith

/-- **Theorem 1** (`main.tex:410-417`): for any matrix `A ∈ ℂ^{N × N}` (generalizing unitarily
diagonalizable matrices), there is a constant `C > 0` (depending only on `A` and uniformly bounded
when `‖A‖_{op} ≤ 1`) such that for all `ε, δ > 0` and `m > C * (log(2/δ) / (4 ε²))`,
`ℙ(| \widehat{Tr(A)/N} - Tr(A)/N | < ε) > 1 - δ`. -/
theorem theorem1_trace_approximation {N : ℕ} (hN : 0 < N)
    (A : Matrix (Fin N) (Fin N) ℂ) :
    ∃ C > (0 : ℝ), ∀ {ε δ : ℝ} {m : ℕ},
      0 < ε → 0 < δ →
      C * (Real.log (2 / δ) / (4 * ε ^ 2)) < (m : ℝ) →
      1 - δ < (iidUniformPiMeasure m).real
        {θ | ‖traceEstimator A θ - A.trace / (N : ℂ)‖ < ε} := by
  let B : ℝ := max (((2 ^ Nat.clog 2 N : ℝ) / (N : ℝ)) * Matrix.OrderedSVD.spectralOpNorm A) 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨32 * B ^ 2, by positivity, ?_⟩
  intro ε δ m hε hδ hm_ge
  rcases le_or_gt δ 1 with hδ1 | hδ1
  · have hlog2_pos : 0 < Real.log (2 / δ) := Real.log_pos (by rw [one_lt_div hδ]; linarith)
    have hlog4_le : Real.log (4 / δ) ≤ 2 * Real.log (2 / δ) := by
      have h4 : (4 : ℝ) / δ = 2 * (2 / δ) := by ring
      rw [h4, Real.log_mul (by norm_num) (ne_of_gt (div_pos (by norm_num) hδ))]
      have h2le : Real.log 2 ≤ Real.log (2 / δ) :=
        Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hδ]; linarith)
      linarith
    have hm_pos_real : (0 : ℝ) < m := lt_trans (by positivity) hm_ge
    have hm_pos : 0 < m := Nat.cast_pos.mp hm_pos_real
    have hm_exp : 4 * B ^ 2 * Real.log (4 / δ) / ε ^ 2 < (m : ℝ) := by
      have hle : 4 * B ^ 2 * Real.log (4 / δ) / ε ^ 2 ≤
          32 * B ^ 2 * (Real.log (2 / δ) / (4 * ε ^ 2)) := by
        have : 32 * B ^ 2 * (Real.log (2 / δ) / (4 * ε ^ 2)) =
            4 * B ^ 2 * (2 * Real.log (2 / δ)) / ε ^ 2 := by ring
        rw [this]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hlog4_le (by positivity)) (sq_nonneg ε)
      exact lt_of_le_of_lt hle hm_ge
    exact theorem1_trace_approximation_explicit hN hm_pos A hB_pos
      (fun θ ↦ (norm_quadForm_samplingVec_le hN A θ).trans (le_max_left _ _))
      hε hδ hm_exp
  · exact lt_of_lt_of_le (by linarith) measureReal_nonneg

/-! ### Appendix A and Theorem 2 (`main.tex:423-437, 714-741`) -/

/-- **Appendix A** (`main.tex:727-740`, non-strict form):
if `0 ≤ M`, `0 ≤ s`, `0 ≤ ε`, and `|M - s²| ≤ ε * max ε s`, then `|√M - s| ≤ ε`. -/
theorem appendix_sqrt_error_of_sq_error_le {M s ε : ℝ} (hs : 0 ≤ s) (hε : 0 ≤ ε)
    (h : |M - s ^ 2| ≤ ε * max ε s) : |Real.sqrt M - s| ≤ ε := by
  have h1 : M ≤ (s + ε) ^ 2 := by
    have hup := (abs_le.mp h).2
    rcases le_total ε s with hle | hle
    · rw [max_eq_right hle] at hup
      nlinarith
    · rw [max_eq_left hle] at hup
      nlinarith
  have hupper : Real.sqrt M ≤ s + ε := by
    calc
      Real.sqrt M ≤ Real.sqrt ((s + ε) ^ 2) := Real.sqrt_le_sqrt h1
      _ = s + ε := Real.sqrt_sq (by linarith)
  have hlower : s - ε ≤ Real.sqrt M := by
    rcases lt_or_ge ε s with hlt | hge
    · have hlo := (abs_le.mp h).1
      rw [max_eq_right hlt.le] at hlo
      have hsq : (s - ε) ^ 2 ≤ M := by nlinarith
      calc
        s - ε = Real.sqrt ((s - ε) ^ 2) := (Real.sqrt_sq (by linarith)).symm
        _ ≤ Real.sqrt M := Real.sqrt_le_sqrt hsq
    · linarith [Real.sqrt_nonneg M]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Appendix A** (`main.tex:716-740`, strict form):
if `0 ≤ M`, `0 ≤ s`, `0 < ε`, and `|M - s²| < ε * max ε s`, then `|√M - s| < ε`. -/
theorem appendix_sqrt_error_of_sq_error_lt {M s ε : ℝ} (hM : 0 ≤ M) (hs : 0 ≤ s) (hε : 0 < ε)
    (h : |M - s ^ 2| < ε * max ε s) : |Real.sqrt M - s| < ε := by
  have h1 : M < (s + ε) ^ 2 := by
    have hup := (abs_lt.mp h).2
    rcases le_total ε s with hle | hle
    · rw [max_eq_right hle] at hup
      nlinarith
    · rw [max_eq_left hle] at hup
      nlinarith
  have hupper : Real.sqrt M < s + ε := by
    have := Real.sqrt_lt_sqrt hM h1
    rwa [Real.sqrt_sq (by linarith)] at this
  have hlower : s - ε < Real.sqrt M := by
    rcases lt_or_ge ε s with hlt | hge
    · have hlo := (abs_lt.mp h).1
      rw [max_eq_right hlt.le] at hlo
      have hsq : (s - ε) ^ 2 < M := by nlinarith
      have := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
      rwa [Real.sqrt_sq (by linarith)] at this
    · rcases eq_or_lt_of_le hge with rfl | hgt
      · have hlo := (abs_lt.mp h).1
        rw [max_self] at hlo
        have hM_pos : 0 < M := by nlinarith
        have hsqrt_pos : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM_pos
        linarith
      · linarith [Real.sqrt_nonneg M]
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- **Appendix A probability implication** (`main.tex:716-721`):
`ℙ(|M - s²| < ε * max ε s) > 1 - δ → ℙ(|√M - s| < ε) > 1 - δ`. -/
theorem appendix_prob_sqrt_error_of_sq_error {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {M : Ω → ℝ} (hM : ∀ ω, 0 ≤ M ω)
    {s ε δ : ℝ} (hs : 0 ≤ s) (hε : 0 < ε)
    (hprob : 1 - δ < P.real {ω | |M ω - s ^ 2| < ε * max ε s}) :
    1 - δ < P.real {ω | |Real.sqrt (M ω) - s| < ε} := by
  refine lt_of_lt_of_le hprob (measureReal_mono ?_)
  intro ω hω
  exact appendix_sqrt_error_of_sq_error_lt (hM ω) hs hε hω

/-- Classical estimator `\widehat{‖A‖_{S_2}} = √(Re(\widehat{Tr(A Aᴴ)/N}))` (`main.tex:423`). -/
noncomputable def schattenTwoEstimator {N M m : ℕ} (A : Matrix (Fin N) (Fin M) ℂ)
    (θ : Fin m → ℝ) : ℝ :=
  Real.sqrt ((traceEstimator (A * Aᴴ) θ).re)

/-- Express `schattenTwoEstimator` directly as the square root of the sample average of real
quadratic forms. -/
theorem schattenTwoEstimator_eq_sqrt_avg {N M m : ℕ} (A : Matrix (Fin N) (Fin M) ℂ)
    (θ : Fin m → ℝ) :
    schattenTwoEstimator A θ =
      Real.sqrt ((∑ i : Fin m,
        (⟪samplingVec N (θ i),
          Matrix.toEuclideanLin (A * Aᴴ) (samplingVec N (θ i))⟫_ℂ).re) / (m : ℝ)) := by
  unfold schattenTwoEstimator
  rw [traceEstimator_re]

/-- Continuity of `θ ↦ schattenTwoEstimator A θ`. -/
@[fun_prop]
theorem continuous_schattenTwoEstimator {N M m : ℕ} (A : Matrix (Fin N) (Fin M) ℂ) :
    Continuous (schattenTwoEstimator A : (Fin m → ℝ) → ℝ) := by
  have heq : (schattenTwoEstimator A : (Fin m → ℝ) → ℝ) = fun θ ↦
      Real.sqrt ((∑ i : Fin m,
        (⟪samplingVec N (θ i),
          Matrix.toEuclideanLin (A * Aᴴ) (samplingVec N (θ i))⟫_ℂ).re) / (m : ℝ)) :=
    funext (schattenTwoEstimator_eq_sqrt_avg A)
  rw [heq]
  have hf : Continuous (fun t : ℝ ↦
      (⟪samplingVec N t, Matrix.toEuclideanLin (A * Aᴴ) (samplingVec N t)⟫_ℂ).re) :=
    Complex.continuous_re.comp ((continuous_samplingVec N).inner
      ((Matrix.toEuclideanLin (A * Aᴴ)).continuous_of_finiteDimensional.comp
        (continuous_samplingVec N)))
  exact Real.continuous_sqrt.comp
    ((continuous_finsetSum _ fun i _ ↦ hf.comp (continuous_apply i)).div_const _)

/-- Pointwise quadratic-form identity for `A * Aᴴ`:
`⟪x, (A * Aᴴ) x⟫_ℂ = (‖Aᴴ x‖² : ℂ)`. -/
theorem quadForm_mul_conjTranspose_eq_norm_sq {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℂ)
    (x : EuclideanSpace ℂ (Fin N)) :
    ⟪x, Matrix.toEuclideanLin (A * Aᴴ) x⟫_ℂ = (‖Matrix.toEuclideanLin Aᴴ x‖ ^ 2 : ℂ) := by
  have hcomp : Matrix.toEuclideanLin (A * Aᴴ) x =
      Matrix.toEuclideanLin A (Matrix.toEuclideanLin Aᴴ x) := by
    ext i
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  rw [hcomp, ← LinearMap.adjoint_inner_left, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
  simp

/-- Nonnegativity of `(traceEstimator (A * Aᴴ) θ).re`. -/
theorem re_traceEstimator_mul_conjTranspose_nonneg {N M m : ℕ}
    (A : Matrix (Fin N) (Fin M) ℂ) (θ : Fin m → ℝ) :
    0 ≤ (traceEstimator (A * Aᴴ) θ).re := by
  unfold traceEstimator
  rw [← Complex.ofReal_natCast, Complex.div_ofReal_re, Complex.re_sum]
  refine div_nonneg (Finset.sum_nonneg fun i _ ↦ ?_) (Nat.cast_nonneg m)
  rw [quadForm_mul_conjTranspose_eq_norm_sq, ← Complex.ofReal_pow, Complex.ofReal_re]
  exact sq_nonneg _

/-- Upper bound `Re(⟪x(θ), (A * Aᴴ) x(θ)⟫_ℂ) ≤ (2^{⌈log₂ N⌉} / N) * ‖A‖_{op}²`. -/
theorem re_quadForm_mul_conjTranspose_samplingVec_le {N M : ℕ} (hN : 0 < N)
    (A : Matrix (Fin N) (Fin M) ℂ) (θ : ℝ) :
    (⟪samplingVec N θ, Matrix.toEuclideanLin (A * Aᴴ) (samplingVec N θ)⟫_ℂ).re ≤
      ((2 ^ Nat.clog 2 N : ℝ) / (N : ℝ)) * Matrix.OrderedSVD.spectralOpNorm A ^ 2 := by
  rw [quadForm_mul_conjTranspose_eq_norm_sq, ← Complex.ofReal_pow, Complex.ofReal_re]
  have h1 : ‖Matrix.toEuclideanLin Aᴴ (samplingVec N θ)‖ ≤
      Matrix.OrderedSVD.spectralOpNorm A * ‖samplingVec N θ‖ := by
    simpa [Matrix.OrderedSVD.spectralOpNorm_conjTranspose] using
      Matrix.OrderedSVD.norm_toEuclideanLin_le_spectralOpNorm_mul Aᴴ (samplingVec N θ)
  have hsq : ‖Matrix.toEuclideanLin Aᴴ (samplingVec N θ)‖ ^ 2 ≤
      Matrix.OrderedSVD.spectralOpNorm A ^ 2 * ‖samplingVec N θ‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  calc
    ‖Matrix.toEuclideanLin Aᴴ (samplingVec N θ)‖ ^ 2
      ≤ Matrix.OrderedSVD.spectralOpNorm A ^ 2 * ‖samplingVec N θ‖ ^ 2 := hsq
    _ ≤ Matrix.OrderedSVD.spectralOpNorm A ^ 2 * ((2 ^ Nat.clog 2 N : ℝ) / (N : ℝ)) :=
        mul_le_mul_of_nonneg_left (samplingVec_norm_sq_le hN θ) (sq_nonneg _)
    _ = ((2 ^ Nat.clog 2 N : ℝ) / (N : ℝ)) * Matrix.OrderedSVD.spectralOpNorm A ^ 2 := by ring

/-- Explicit non-asymptotic Hoeffding bound for **Theorem 2** (`main.tex:425-437`):
if `Re(⟪x(θ), (A * Aᴴ) x(θ)⟫_ℂ) ≤ B` for all `θ` (`B > 0`), then for all `ε, δ > 0` and
`m > B² * (log(2/δ) / (2 ε² (max ε ‖A‖_{S_2})²))`,
`ℙ(| \widehat{‖A‖_{S_2}} - ‖A‖_{S_2} | < ε) > 1 - δ`.
(In particular, when `B = 1` as in Theorem 3, the constant is literally `1`.) -/
theorem theorem2_schatten_two_approximation_explicit {N M m : ℕ} (hN : 0 < N) (hm : 0 < m)
    (A : Matrix (Fin N) (Fin M) ℂ) {B ε δ : ℝ} (hB : 0 < B)
    (hbound : ∀ θ,
      (⟪samplingVec N θ, Matrix.toEuclideanLin (A * Aᴴ) (samplingVec N θ)⟫_ℂ).re ≤ B)
    (hε : 0 < ε) (hδ : 0 < δ)
    (hm_ge : B ^ 2 * (Real.log (2 / δ) /
      (2 * ε ^ 2 * (max ε (normalizedSchattenNorm 2 A)) ^ 2)) < (m : ℝ)) :
    1 - δ < (iidUniformPiMeasure m).real
      {θ | |schattenTwoEstimator A θ - normalizedSchattenNorm 2 A| < ε} := by
  let f : ℝ → ℝ := fun θ ↦
    (⟪samplingVec N θ, Matrix.toEuclideanLin (A * Aᴴ) (samplingVec N θ)⟫_ℂ).re
  have hf_cont : Continuous f :=
    Complex.continuous_re.comp ((continuous_samplingVec N).inner
      ((Matrix.toEuclideanLin (A * Aᴴ)).continuous_of_finiteDimensional.comp
        (continuous_samplingVec N)))
  have hf_mem : ∀ θ, f θ ∈ Set.Icc (0 : ℝ) B := fun θ ↦ by
    refine ⟨?_, hbound θ⟩
    simp only [f]
    rw [quadForm_mul_conjTranspose_eq_norm_sq, ← Complex.ofReal_pow, Complex.ofReal_re]
    exact sq_nonneg _
  have hf_int : ∫ θ, f θ ∂uniformPiMeasure = normalizedSchattenNorm 2 A ^ 2 := by
    have hint_c : Integrable (fun θ ↦
        ⟪samplingVec N θ, Matrix.toEuclideanLin (A * Aᴴ) (samplingVec N θ)⟫_ℂ)
        uniformPiMeasure :=
      integrable_uniformPiMeasure_of_continuous <|
        (continuous_samplingVec N).inner
          ((Matrix.toEuclideanLin (A * Aᴴ)).continuous_of_finiteDimensional.comp
            (continuous_samplingVec N))
    have hre : ∫ θ, f θ ∂uniformPiMeasure =
        (∫ θ, ⟪samplingVec N θ, Matrix.toEuclideanLin (A * Aᴴ) (samplingVec N θ)⟫_ℂ
          ∂uniformPiMeasure).re :=
      Complex.reCLM.integral_comp_comm hint_c
    rw [hre, lemma1_expect_quadForm_eq_normalizedTrace hN (A * Aᴴ),
      ← Complex.ofReal_natCast, Complex.div_ofReal_re,
      normalizedSchattenNorm_two_sq_eq_re_trace_mul_conjTranspose_div]
  let t : ℝ := ε * max ε (normalizedSchattenNorm 2 A)
  have ht_pos : 0 < t := mul_pos hε (lt_of_lt_of_le hε (le_max_left _ _))
  have hhoeff := hoeffding_iidUniformPi_real_abs_ge hm hf_cont.measurable hB hf_mem ht_pos.le
  rw [hf_int] at hhoeff
  have hexp_lt : 2 * Real.exp (-2 * (m : ℝ) * t ^ 2 / (B - 0) ^ 2) < δ := by
    rw [sub_zero]
    have ht2 : t ^ 2 = ε ^ 2 * (max ε (normalizedSchattenNorm 2 A)) ^ 2 := by
      dsimp [t]; ring
    have hB2 : 0 < B ^ 2 := sq_pos_of_pos hB
    have hlog : Real.log (2 / δ) < 2 * (m : ℝ) * t ^ 2 / B ^ 2 := by
      rw [lt_div_iff₀ hB2]
      have hm_div : (B ^ 2 * Real.log (2 / δ)) /
          (2 * ε ^ 2 * (max ε (normalizedSchattenNorm 2 A)) ^ 2) < (m : ℝ) := by
        rwa [mul_div_assoc]
      have hmul := (div_lt_iff₀ (by positivity : 0 < 2 * ε ^ 2 *
        (max ε (normalizedSchattenNorm 2 A)) ^ 2)).mp hm_div
      rw [ht2]
      linarith
    have hneg : -2 * (m : ℝ) * t ^ 2 / B ^ 2 < -Real.log (2 / δ) := by
      have : -2 * (m : ℝ) * t ^ 2 / B ^ 2 = -(2 * (m : ℝ) * t ^ 2 / B ^ 2) := by ring
      linarith
    have hexp : Real.exp (-2 * (m : ℝ) * t ^ 2 / B ^ 2) < Real.exp (-Real.log (2 / δ)) :=
      Real.exp_strictMono hneg
    rw [Real.exp_neg, Real.exp_log (div_pos (by norm_num) hδ), inv_div] at hexp
    linarith
  have havg_eq (θ : Fin m → ℝ) :
      (∑ i : Fin m, f (θ i)) / (m : ℝ) = (traceEstimator (A * Aᴴ) θ).re := by
    simp only [f, traceEstimator, ← Complex.ofReal_natCast, Complex.div_ofReal_re, Complex.re_sum]
  simp_rw [havg_eq] at hhoeff
  have hcompl_lt :
      (iidUniformPiMeasure m).real
        {θ | t ≤ |(traceEstimator (A * Aᴴ) θ).re - normalizedSchattenNorm 2 A ^ 2|} < δ :=
    lt_of_le_of_lt hhoeff hexp_lt
  have hmeas_good :
      MeasurableSet {θ : Fin m → ℝ |
        |(traceEstimator (A * Aᴴ) θ).re - normalizedSchattenNorm 2 A ^ 2| < t} := by
    have hcont_g : Continuous (fun θ : Fin m → ℝ ↦
        |(traceEstimator (A * Aᴴ) θ).re - normalizedSchattenNorm 2 A ^ 2|) := by
      refine Continuous.abs (Continuous.sub ?_ continuous_const)
      have hcont_est : Continuous (fun θ : Fin m → ℝ ↦ (traceEstimator (A * Aᴴ) θ).re) := by
        simp_rw [← havg_eq]
        exact (continuous_finsetSum _ fun i _ ↦ hf_cont.comp (continuous_apply i)).div_const _
      exact hcont_est
    exact measurableSet_lt hcont_g.measurable measurable_const
  have hcompl_eq :
      {θ : Fin m → ℝ |
        |(traceEstimator (A * Aᴴ) θ).re - normalizedSchattenNorm 2 A ^ 2| < t}ᶜ =
      {θ : Fin m → ℝ |
        t ≤ |(traceEstimator (A * Aᴴ) θ).re - normalizedSchattenNorm 2 A ^ 2|} := by
    ext θ; simp [not_lt]
  have hsq_prob :
      1 - δ < (iidUniformPiMeasure m).real
        {θ | |(traceEstimator (A * Aᴴ) θ).re - normalizedSchattenNorm 2 A ^ 2| < t} := by
    have hadd :
        (iidUniformPiMeasure m).real
          {θ | |(traceEstimator (A * Aᴴ) θ).re - normalizedSchattenNorm 2 A ^ 2| < t} +
        (iidUniformPiMeasure m).real
          {θ | t ≤ |(traceEstimator (A * Aᴴ) θ).re - normalizedSchattenNorm 2 A ^ 2|} = 1 := by
      rw [← hcompl_eq, measureReal_compl hmeas_good, measureReal_univ_iidUniformPiMeasure]
      ring
    linarith
  exact appendix_prob_sqrt_error_of_sq_error (iidUniformPiMeasure m)
    (re_traceEstimator_mul_conjTranspose_nonneg A) (normalizedSchattenNorm_nonneg 2 A) hε hsq_prob

/-- Algebraic identity `(max ε s)⁻¹ ^ 2 = min (ε⁻¹ ^ 2) (s⁻¹ ^ 2)` for `ε > 0, s > 0`,
matching the sample-complexity formula in Theorems 2 and 3 (`main.tex:427, 548`). -/
theorem inv_sq_max_eq_min_inv_sq {ε s : ℝ} (hε : 0 < ε) (hs : 0 < s) :
    ((max ε s) ^ 2)⁻¹ = min (ε ^ 2)⁻¹ (s ^ 2)⁻¹ := by
  rcases le_total ε s with hle | hle
  · rw [max_eq_right hle, min_eq_right]
    exact inv_anti₀ (sq_pos_of_pos hε) (pow_le_pow_left₀ hε.le hle 2)
  · rw [max_eq_left hle, min_eq_left]
    exact inv_anti₀ (sq_pos_of_pos hs) (pow_le_pow_left₀ hs.le hle 2)

/-- **Theorem 2** (`main.tex:425-431`): for any nonzero matrix `A ∈ ℂ^{N × M}` (`N > 0`), there
is a constant `C > 0` (depending only on `A`, and `C = 1` when `N = 2^n` and `‖A‖_{op} ≤ 1`)
such that for all `ε, δ > 0` and
`m > C * ((log(2/δ) / (2 ε²)) * min (ε⁻²) (‖A‖_{S_2}⁻²))`,
`ℙ(| \widehat{‖A‖_{S_2}} - ‖A‖_{S_2} | < ε) > 1 - δ`. -/
theorem theorem2_schatten_two_approximation {N M : ℕ} (hN : 0 < N)
    (A : Matrix (Fin N) (Fin M) ℂ) (hA : A ≠ 0) :
    ∃ C > (0 : ℝ), ∀ {ε δ : ℝ} {m : ℕ},
      0 < ε → 0 < δ →
      C * ((Real.log (2 / δ) / (2 * ε ^ 2)) *
        min ((ε ^ 2)⁻¹) ((normalizedSchattenNorm 2 A ^ 2)⁻¹)) < (m : ℝ) →
      1 - δ < (iidUniformPiMeasure m).real
        {θ | |schattenTwoEstimator A θ - normalizedSchattenNorm 2 A| < ε} := by
  let B : ℝ := max (((2 ^ Nat.clog 2 N : ℝ) / (N : ℝ)) * Matrix.OrderedSVD.spectralOpNorm A ^ 2) 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hs_pos : 0 < normalizedSchattenNorm 2 A := by
    have hnn := normalizedSchattenNorm_nonneg 2 A
    have hne : normalizedSchattenNorm 2 A ≠ 0 := by
      intro h0
      exact hA ((normalizedSchattenNorm_eq_zero_iff hN (by norm_num) A).mp h0)
    exact lt_of_le_of_ne hnn hne.symm
  refine ⟨B ^ 2, sq_pos_of_pos hB_pos, ?_⟩
  intro ε δ m hε hδ hm_ge
  rcases le_or_gt δ 1 with hδ1 | hδ1
  · have hrew :
        (Real.log (2 / δ) / (2 * ε ^ 2)) * min ((ε ^ 2)⁻¹) ((normalizedSchattenNorm 2 A ^ 2)⁻¹) =
          Real.log (2 / δ) / (2 * ε ^ 2 * (max ε (normalizedSchattenNorm 2 A)) ^ 2) := by
      rw [← inv_sq_max_eq_min_inv_sq hε hs_pos]
      ring
    rw [hrew] at hm_ge
    have hlog2_pos : 0 < Real.log (2 / δ) := Real.log_pos (by rw [one_lt_div hδ]; linarith)
    have hm_pos : 0 < m := Nat.cast_pos.mp (lt_trans (by positivity) hm_ge)
    exact theorem2_schatten_two_approximation_explicit hN hm_pos A hB_pos
      (fun θ ↦ (re_quadForm_mul_conjTranspose_samplingVec_le hN A θ).trans (le_max_left _ _))
      hε hδ hm_ge
  · exact lt_of_lt_of_le (by linarith) measureReal_nonneg

/-- Degenerate `A = 0` case of **Theorem 2**: the estimator is identically `0`, so the error is
`0 < ε` with probability `1 > 1 - δ` for every `m : ℕ`. -/
theorem theorem2_schatten_two_approximation_zero {N M m : ℕ} {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) :
    1 - δ < (iidUniformPiMeasure m).real
      {θ | |schattenTwoEstimator (0 : Matrix (Fin N) (Fin M) ℂ) θ -
        normalizedSchattenNorm 2 (0 : Matrix (Fin N) (Fin M) ℂ)| < ε} := by
  have hest : ∀ θ : Fin m → ℝ,
      schattenTwoEstimator (0 : Matrix (Fin N) (Fin M) ℂ) θ = 0 := fun θ ↦ by
    simp [schattenTwoEstimator, traceEstimator]
  have hnorm : normalizedSchattenNorm 2 (0 : Matrix (Fin N) (Fin M) ℂ) = 0 :=
    normalizedSchattenNorm_zero (by norm_num)
  have huniv :
      {θ : Fin m → ℝ | |schattenTwoEstimator (0 : Matrix (Fin N) (Fin M) ℂ) θ -
        normalizedSchattenNorm 2 (0 : Matrix (Fin N) (Fin M) ℂ)| < ε} = Set.univ := by
    ext θ
    simp [hest, hnorm, hε]
  rw [huniv, measureReal_univ_iidUniformPiMeasure]
  linarith

end Papers.arxiv_2206_11506
