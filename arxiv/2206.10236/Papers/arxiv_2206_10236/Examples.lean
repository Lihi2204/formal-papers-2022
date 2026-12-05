module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ludwig Baringhaus and Rudolf Grübel, "Mixture representations of noncentral distributions",
arXiv:2206.10236, https://arxiv.org/abs/2206.10236. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.Basic
public import PaperLib.Combinatorics.Enumerative.Stirling
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Papers.arxiv_2206_10236.AltNormal
public import TauCeti.Probability.Distributions.Geometric.Basic
public import TauCeti.Probability.Distributions.LogarithmicSeries.Basic
public import TauCeti.Probability.Distributions.NegativeBinomial.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub

/-!
# Specializations and Examples of Alternative Normal Representations

This module formalizes all four explicit specializations in Example 5 (`\label{ex:altnormal}`) and
the generalized Laguerre polynomial generating function from Section 3 (lines 494–512) of Ludwig
Baringhaus and Rudolf Grübel, *Mixture representations of noncentral distributions*
(`arXiv:2206.10236v1`, lines 356–425 and 494–512):

1. **Example 5(a) (Classical Poisson case)**: `u(t) = t`, `v(t) = 1`, `t₀ = ∞`. Recovers
   `altNormalCoeff` (`b_{2k} = 1 / (k! 2^k)`, `b_{2k+1} = 0`), `altNormalDensityReal`
   (`h_{2k} = g_{2k+1}`), and `altNormalWeight` (`w_θ(2k) = e^{-δ^2/2} (δ^2/2)^k / k!`).
2. **Example 5(b) (Generalized Laguerre / negative-binomial--geometric case)**: for `α > -1`,
   `u(θ) = θ / (1 - θ)`, `v(θ) = (1 - θ)^{-(1 + α)}` on `[0, 1)`. Proves admissibility, the
   convolution identity `∑_{l=2k}^n p_l^{*2k} q_{n-l} = Ring.choose (n + α) (n - 2k)` for
   `2k ≤ n`, identification of the tilted laws `tiltedMeasure q θ = negativeBinomialMeasure (1 + α)
   (1 - θ)` and `tiltedMeasure p θ = (geometricMeasure (1 - θ)).map (· + 1)`, and the generalized
   Laguerre polynomial generating function
   `(1 - θ)^{-(1 + α)} exp(x θ / (1 - θ)) = ∑_{n=0}^∞ L_n^{(α)}(-x) θ^n` for `|θ| < 1`.
3. **Example 5(c) (`α = -1` / Lah number case)**: `u(θ) = θ / (1 - θ)`, `v(θ) = 1` on `[0, 1)`.
   Proves the exponential series identity
   `exp(x θ / (1 - θ)) = 1 + ∑_{n=1}^∞ θ^n ∑_{k=1}^n (x^k / k!) C(n - 1, k - 1)` for `|θ| < 1`,
   exact formulas `b_0 = 1`, `b_1 = 0`, `b_n = ∑_{k=1}^{⌊n/2⌋} C(n - 1, 2k - 1) / (2^k k!)`
   (`\label{eq:bsum}`), `h_0 = g_1`, `h_n` (`\label{eq:hsum}`), and the unsigned Lah number
   rewritings `b_n = ∑_{k=1}^{⌊n/2⌋} L(n, 2k) (2k - 1)!! / n!` and `h_n` using `Nat.lahNumber`
   (noting that `Nat.lahNumber 0 0 = 1`, whereas the paper's remark at line 404 writes
   `L(0, 0) = 0`).
4. **Example 5(d) (Logarithmic series / harmonic number case)**: `u(θ) = -log(1 - θ)`, `v(θ) = 1`
   on `[0, 1)`. Proves admissibility, identification of `tiltedMeasure p θ` with
   `logarithmicSeriesMeasure θ`, the harmonic-number series
   `(1 / 2) (log (1 - x))^2 = ∑_{n=2}^∞ (H_{n-1} / n) x^n` for `|x| < 1`, and the PGF expansion of
   `L_{j,1} + L_{j,2}` on `0 ≤ t ≤ 1`.

## Main declarations

* Example 5(a): `exA_p`, `exA_q`, `altNormalCoeff_exA_even`, `altNormalCoeff_exA_odd`,
  `altNormalDensityReal_exA_even`, `altNormalWeight_exA_even`.
* Example 5(b) & Laguerre GF: `exB_p`, `exB_q`, `isAltNormalPair_exB`, `powerSeriesFun_exB_p`,
  `powerSeriesFun_exB_q`, `sum_seqConvPower_exB_eq_choose`,
  `tiltedMeasure_exB_q_eq_negativeBinomial`, `tiltedMeasure_exB_p_eq_map_succ_geometric`,
  `hasSum_genLaguerre_neg_mul_pow`.
* Example 5(c) & Lah numbers: `exC_q`, `isAltNormalPair_exC`,
  `hasSum_exp_mul_div_one_sub`, `altNormalCoeff_exC_zero`, `altNormalCoeff_exC_one`,
  `altNormalCoeff_exC_of_two_le`, `altNormalDensityReal_exC_zero`,
  `altNormalDensityReal_exC_of_two_le`, `altNormalCoeff_exC_eq_sum_lahNumber`,
  `altNormalDensityReal_exC_eq_sum_lahNumber`.
* Example 5(d) & logarithmic series: `exD_p`, `isAltNormalPair_exD`, `powerSeriesFun_exD_p`,
  `tiltedMeasure_exD_p_eq_logarithmicSeries`, `hasSum_half_sq_log_one_sub`,
  `hasSum_pgf_conv_logarithmicSeries`.

## Source correspondence

* `main.tex` (`arXiv:2206.10236v1`):
  - Section 2.3 (`\label{ex:altnormal}`(a), lines 357–358): `altNormalCoeff_exA_even`,
    `altNormalCoeff_exA_odd`, `altNormalDensityReal_exA_even`, `altNormalWeight_exA_even`.
  - Section 2.3 (`\label{ex:altnormal}`(b), lines 362–370) and Section 3 (lines 494–505):
    `isAltNormalPair_exB`, `sum_seqConvPower_exB_eq_choose`,
    `tiltedMeasure_exB_q_eq_negativeBinomial`, `tiltedMeasure_exB_p_eq_map_succ_geometric`,
    `hasSum_genLaguerre_neg_mul_pow`.
  - Section 2.3 (`\label{ex:altnormal}`(c), lines 372–406, `\label{eq:bsum}`, `\label{eq:hsum}`):
    `isAltNormalPair_exC`, `hasSum_exp_mul_div_one_sub`, `altNormalCoeff_exC_zero`,
    `altNormalCoeff_exC_one`, `altNormalCoeff_exC_of_two_le`, `altNormalDensityReal_exC_zero`,
    `altNormalDensityReal_exC_of_two_le`, `altNormalCoeff_exC_eq_sum_lahNumber`,
    `altNormalDensityReal_exC_eq_sum_lahNumber`.
  - Section 2.3 (`\label{ex:altnormal}`(d), lines 408–424): `isAltNormalPair_exD`,
    `tiltedMeasure_exD_p_eq_logarithmicSeries`, `hasSum_half_sq_log_one_sub`,
    `hasSum_pgf_conv_logarithmicSeries`.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_10236

open Filter Finset FormalMultilinearSeries MeasureTheory ProbabilityTheory Real Set
open TauCeti.Probability
open scoped ENNReal NNReal Nat Topology

/-! ### 1. Example 5(a): Classical Poisson specialization -/

/-- Sequence `p` for Example 5(a): `p 1 = 1` and `p n = 0` for `n ≠ 1` (`u(t) = t`). -/
def exA_p (n : ℕ) : ℝ := if n = 1 then 1 else 0

/-- Sequence `q` for Example 5(a): `q 0 = 1` and `q n = 0` for `n ≠ 0` (`v(t) = 1`). -/
def exA_q (n : ℕ) : ℝ := if n = 0 then 1 else 0

theorem isAltNormalPair_exA : IsAltNormalPair exA_p exA_q ⊤ :=
  isAltNormalPair_single_one_single_zero

theorem seqConvPower_exA (k n : ℕ) : seqConvPower exA_p k n = if n = k then 1 else 0 := by
  induction k generalizing n with
  | zero => cases n <;> simp
  | succ k ih =>
      rw [seqConvPower_succ]
      by_cases hnk : n = k + 1
      · subst hnk
        rw [ite_eq_left rfl, Finset.sum_eq_single k]
        · simp [ih, exA_p]
        · intro j _ hjk
          rw [ih j, ite_eq_right hjk, zero_mul]
        · intro hk; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_succ k))) hk
      · rw [ite_eq_right hnk]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [ih j]
        by_cases hjk : j = k
        · subst hjk
          have hsub : n - j ≠ 1 := by
            rw [Finset.mem_range] at hj
            omega
          simp [exA_p, hsub]
        · simp [hjk]

/-- In Example 5(a), `b_{2k} = (k! 2^k)⁻¹`. -/
theorem altNormalCoeff_exA_even (k : ℕ) :
    altNormalCoeff exA_p exA_q (2 * k) = ((Nat.factorial k : ℝ) * 2 ^ k)⁻¹ := by
  rw [altNormalCoeff_def, show 2 * k / 2 = k by omega, Finset.sum_eq_single k]
  · rw [Finset.Icc_self, Finset.sum_singleton, seqConvPower_exA, ite_eq_left rfl,
      Nat.sub_self, show exA_q 0 = 1 by simp [exA_q], mul_one, one_div]
  · intro j hj hjk
    have hsum0 : ∑ l ∈ Finset.Icc (2 * j) (2 * k), seqConvPower exA_p (2 * j) l *
        exA_q (2 * k - l) = 0 := by
      refine Finset.sum_eq_zero fun l hl ↦ ?_
      rw [seqConvPower_exA]
      by_cases hlj : l = 2 * j
      · subst hlj
        rw [Finset.mem_Icc] at hl
        have hsub : 2 * k - 2 * j ≠ 0 := by omega
        simp [exA_q, hsub]
      · simp [hlj]
    rw [hsum0, zero_div]
  · intro hk; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hk

/-- In Example 5(a), `b_{2k + 1} = 0`. -/
theorem altNormalCoeff_exA_odd (k : ℕ) : altNormalCoeff exA_p exA_q (2 * k + 1) = 0 := by
  rw [altNormalCoeff_def]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hsum0 : ∑ l ∈ Finset.Icc (2 * j) (2 * k + 1), seqConvPower exA_p (2 * j) l *
      exA_q (2 * k + 1 - l) = 0 := by
    refine Finset.sum_eq_zero fun l hl ↦ ?_
    rw [seqConvPower_exA]
    by_cases hlj : l = 2 * j
    · subst hlj
      rw [Finset.mem_Icc] at hl
      have hsub : 2 * k + 1 - 2 * j ≠ 0 := by omega
      simp [exA_q, hsub]
    · simp [hlj]
  rw [hsum0, zero_div]

/-- In Example 5(a), the component density `h_{2k}(x)` equals the odd central chi-squared density
`g_{2k + 1}(x)`. -/
theorem altNormalDensityReal_exA_even (k : ℕ) (x : ℝ) :
    altNormalDensityReal exA_p exA_q (2 * k) x = chiSquaredPDFReal (2 * k + 1) x := by
  rw [altNormalDensityReal_def, altNormalCoeff_exA_even, inv_inv, show 2 * k / 2 = k by omega,
    Finset.sum_eq_single k]
  · rw [Finset.Icc_self, Finset.sum_singleton, seqConvPower_exA, ite_eq_left rfl, Nat.sub_self,
      show exA_q 0 = 1 by simp [exA_q], mul_one]
    have hpos : (Nat.factorial k : ℝ) * 2 ^ k ≠ 0 := by positivity
    field_simp [hpos]
  · intro j _ hjk
    have hsum0 : ∑ l ∈ Finset.Icc (2 * j) (2 * k), seqConvPower exA_p (2 * j) l *
        exA_q (2 * k - l) = 0 := by
      refine Finset.sum_eq_zero fun l hl ↦ ?_
      rw [seqConvPower_exA]
      by_cases hlj : l = 2 * j
      · subst hlj
        rw [Finset.mem_Icc] at hl
        have hsub : 2 * k - 2 * j ≠ 0 := by omega
        simp [exA_q, hsub]
      · simp [hlj]
    rw [hsum0, zero_div, zero_mul]
  · intro hk; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hk

/-- In Example 5(a), for `δ ≠ 0`, `θ = |δ|` and the mixing weight `w_θ(2k)` equals the Poisson
mass `e^{-δ^2 / 2} (δ^2 / 2)^k / k!` (recovering `\label{eq:chidens}`). -/
theorem altNormalWeight_exA_even {δ : ℝ} (hδ : δ ≠ 0) (k : ℕ) :
    altNormalWeight exA_p exA_q (altNormalTheta exA_p exA_q ⊤ δ) (2 * k) =
      Real.exp (-(δ ^ 2 / 2)) * (δ ^ 2 / 2) ^ k / (Nat.factorial k : ℝ) := by
  have hu : ∀ t, powerSeriesFun exA_p t = t := fun t ↦ by
    rw [powerSeriesFun_def, tsum_eq_single 1] <;> simp +contextual [exA_p]
  have hv : ∀ t, powerSeriesFun exA_q t = 1 := fun t ↦ by
    rw [powerSeriesFun_def, tsum_eq_single 0] <;> simp +contextual [exA_q]
  obtain ⟨_, _, huθ⟩ := altNormalTheta_spec isAltNormalPair_exA hδ
  rw [hu] at huθ
  rw [altNormalWeight_def, hv, hu, huθ, altNormalCoeff_exA_even, inv_one, one_mul,
    pow_mul, sq_abs, div_pow, neg_div]
  ring

/-! ### 2. Example 5(b): Generalized Laguerre polynomials and negative-binomial / geometric laws -/

/-- Sequence `p` for Examples 5(b) and 5(c): `p 0 = 0` and `p n = 1` for `n ≥ 1`, so
`u(θ) = θ / (1 - θ)` on `[0, 1)`. -/
def exB_p (n : ℕ) : ℝ := if n = 0 then 0 else 1

/-- Sequence `q` for Example 5(b) (`α > -1`): `q_n = Ring.multichoose (1 + α) n`, so
`v(θ) = (1 - θ)^{-(1 + α)}` on `[0, 1)`. -/
def exB_q (α : ℝ) (n : ℕ) : ℝ := Ring.multichoose (1 + α) n

private lemma exB_q_nonneg {α : ℝ} (hα : -1 < α) (n : ℕ) : 0 ≤ exB_q α n := by
  rw [exB_q]
  have hpos : ∀ m : ℕ, 0 < (ascPochhammer ℝ m).eval (1 + α) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_natCast]
      exact mul_pos ih (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have h1 : (Nat.factorial n : ℝ) * Ring.multichoose (1 + α) n =
      (ascPochhammer ℝ n).eval (1 + α) := by
    have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (1 + α) n
    rwa [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at h
  have hf : (0 : ℝ) < Nat.factorial n := Nat.cast_pos.mpr n.factorial_pos
  have hpn := hpos n
  nlinarith

/-- Power series evaluation `u(t) = t / (1 - t)` for `exB_p` on `|t| < 1`. -/
theorem hasSum_exB_p_mul_pow {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ exB_p n * t ^ n) (t / (1 - t)) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, exB_p, ↓reduceIte, pow_zero, zero_mul, sub_zero]
  have hgeom := (hasSum_geometric_of_abs_lt_one ht).mul_left t
  rw [← div_eq_mul_inv] at hgeom
  refine hgeom.congr_fun fun n ↦ ?_
  simp [pow_succ']

theorem powerSeriesFun_exB_p {t : ℝ} (ht : |t| < 1) :
    powerSeriesFun exB_p t = t / (1 - t) := by
  rw [powerSeriesFun_def]
  exact (hasSum_exB_p_mul_pow ht).tsum_eq

/-- Power series evaluation `v(t) = (1 - t)^{-(1 + α)}` for `exB_q α` on `|t| < 1`. -/
theorem hasSum_exB_q_mul_pow (α : ℝ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ exB_q α n * t ^ n) ((1 - t) ^ (-(1 + α))) := by
  have h := TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := 1 + α) ht
  have hpos : 0 < 1 - t := by linarith [(abs_lt.mp ht).2]
  rwa [one_div, ← Real.rpow_neg hpos.le] at h

theorem powerSeriesFun_exB_q (α : ℝ) {t : ℝ} (ht : |t| < 1) :
    powerSeriesFun (exB_q α) t = (1 - t) ^ (-(1 + α)) := by
  rw [powerSeriesFun_def]
  exact (hasSum_exB_q_mul_pow α ht).tsum_eq

/-- Admissibility of Example 5(b) on `[0, 1)` for every `α > -1`. -/
theorem isAltNormalPair_exB {α : ℝ} (hα : -1 < α) : IsAltNormalPair exB_p (exB_q α) 1 where
  t₀_pos := zero_lt_one
  p_nonneg n := by unfold exB_p; split_ifs <;> norm_num
  q_nonneg := exB_q_nonneg hα
  p_zero := by simp [exB_p]
  exists_q_pos := ⟨0, by simp [exB_q]⟩
  summable_p t ht0 ht1 := by
    have ht : |t| < 1 := by
      rw [abs_of_nonneg ht0]
      exact (ENNReal.ofReal_lt_one).mp ht1
    exact (hasSum_exB_p_mul_pow ht).summable
  summable_q t ht0 ht1 := by
    have ht : |t| < 1 := by
      rw [abs_of_nonneg ht0]
      exact (ENNReal.ofReal_lt_one).mp ht1
    exact (hasSum_exB_q_mul_pow α ht).summable
  unbounded_p M := by
    let c := max M 0 + 1
    let t := c / (1 + c)
    have hc_pos : 0 < c := by positivity
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    refine ⟨t, ht0, ENNReal.ofReal_lt_one.mpr ht1, ?_⟩
    rw [powerSeriesFun_exB_p (by rwa [abs_of_nonneg ht0])]
    have hval : t / (1 - t) = c := by
      dsimp only [t]
      have h1 : 1 + c ≠ 0 := by positivity
      field_simp [h1]
      ring
    rw [hval]
    linarith [le_max_left M 0]

/-- Helper: hockey-stick identity `∑_{r < N} C(r, m) = C(N, m + 1)`. -/
private lemma sum_range_choose_eq (N m : ℕ) :
    ∑ r ∈ Finset.range N, r.choose m = N.choose (m + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, add_comm]

/-- Explicit formula for the `k`-fold convolution power of `exB_p`: for `1 ≤ k`,
`p_n^{*k} = C(n - 1, k - 1)` when `k ≤ n` and `0` when `n < k`. -/
theorem seqConvPower_exB_p (k n : ℕ) (hk : 1 ≤ k) :
    seqConvPower exB_p k n = if k ≤ n then ((n - 1).choose (k - 1) : ℝ) else 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction m generalizing n with
  | zero =>
      simp only [zero_add, seqConvPower_one, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one]
      cases n <;> simp [exB_p]
  | succ m ih =>
      by_cases hkn : m + 1 + 1 ≤ n
      · rw [seqConvPower_succ, ite_eq_left hkn]
        have hsum_eq : ∑ j ∈ Finset.range (n + 1), seqConvPower exB_p (m + 1) j * exB_p (n - j) =
            ∑ j ∈ Finset.Ico (m + 1) n, ((j - 1).choose m : ℝ) := by
          have hsub : Finset.Ico (m + 1) n ⊆ Finset.range (n + 1) := by
            intro j hj; rw [Finset.mem_Ico] at hj; exact Finset.mem_range.mpr (by omega)
          rw [← Finset.sum_subset hsub]
          · refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [Finset.mem_Ico] at hj
            rw [ih j, ite_eq_left hj.1, show exB_p (n - j) = 1 by simp [exB_p]; omega, mul_one,
              Nat.add_sub_cancel]
          · intro j hj hnot
            rw [Finset.mem_range] at hj
            rw [Finset.mem_Ico, not_and_or] at hnot
            rcases hnot with hlt | hge
            · rw [ih j, ite_eq_right hlt, zero_mul]
            · have hjn : j = n := by omega
              subst hjn
              simp [exB_p]
        rw [hsum_eq]
        have hbij : ∑ j ∈ Finset.Ico (m + 1) n, ((j - 1).choose m : ℝ) =
            ∑ r ∈ Finset.range (n - 1), (r.choose m : ℝ) := by
          have hsub2 : Finset.Ico m (n - 1) ⊆ Finset.range (n - 1) := fun r hr ↦ by
            rw [Finset.mem_Ico] at hr; exact Finset.mem_range.mpr hr.2
          have hshift : ∑ j ∈ Finset.Ico (m + 1) n, ((j - 1).choose m : ℝ) =
              ∑ r ∈ Finset.Ico m (n - 1), (r.choose m : ℝ) := by
            refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
            · intro j hj; rw [Finset.mem_Ico] at hj ⊢; omega
            · intro j₁ hj₁ j₂ hj₂ h12; rw [Finset.mem_Ico] at hj₁ hj₂; omega
            · intro r hr; rw [Finset.mem_Ico] at hr
              exact ⟨r + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro _ _; rfl
          rw [hshift]
          refine Finset.sum_subset hsub2 fun r hr hnot ↦ ?_
          rw [Finset.mem_range] at hr
          rw [Finset.mem_Ico, not_and_or] at hnot
          have hrm : r < m := by omega
          simp [Nat.choose_eq_zero_of_lt hrm]
        rw [hbij, ← Nat.cast_sum, sum_range_choose_eq, Nat.add_sub_cancel]
      · rw [ite_eq_right hkn]
        exact seqConvPower_eq_zero_of_lt (show exB_p 0 = 0 by simp [exB_p]) (not_le.mp hkn)

/-- Helper: extracting the `n`-th coefficient from an equality of power series on `(-1, 1)`. -/
private lemma coeff_eq_of_hasSum_pow_eq {a b : ℕ → ℝ}
    (ha : ∀ {t : ℝ}, |t| < 1 → HasSum (fun n ↦ a n * t ^ n) (∑' n, a n * t ^ n))
    (hb : ∀ {t : ℝ}, |t| < 1 → HasSum (fun n ↦ b n * t ^ n) (∑' n, b n * t ^ n))
    (heq : ∀ {t : ℝ}, |t| < 1 → (∑' n, a n * t ^ n) = ∑' n, b n * t ^ n) (n : ℕ) :
    a n = b n := by
  have hfps : ∀ (c : ℕ → ℝ), (∀ {t : ℝ}, |t| < 1 → Summable fun k ↦ c k * t ^ k) →
      HasFPowerSeriesOnBall (fun t : ℝ ↦ ∑' k, c k * t ^ k) (ofScalars ℝ c) 0 1 := by
    intro c hc
    have hrad : (1 : ℝ≥0∞) ≤ (ofScalars ℝ c).radius := by
      refine ENNReal.le_of_forall_pos_nnreal_lt fun r hr_pos hr1 ↦ ?_
      have hr_lt : (r : ℝ) < 1 := by exact_mod_cast hr1
      obtain ⟨r', hrr', hr'1⟩ := exists_between hr_lt
      have hr'_pos : 0 < r' := lt_trans (by exact_mod_cast hr_pos) hrr'
      have hs := hc (t := r') (by rw [abs_of_pos hr'_pos]; exact hr'1)
      have hbd : ∃ C : ℝ, ∀ k, ‖c k‖ * r' ^ k ≤ C := by
        have ht0 : Tendsto (fun k : ℕ ↦ ‖c k * r' ^ k‖) atTop (𝓝 0) := by
          simpa using hs.tendsto_atTop_zero.norm
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht0 1 zero_lt_one
        by_cases hN0 : N = 0
        · refine ⟨1, fun k ↦ ?_⟩
          have hk := hN k (by omega)
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_mul, norm_pow,
            Real.norm_of_nonneg hr'_pos.le] at hk
          exact hk.le
        · refine ⟨max 1 ((Finset.range N).sup'
              (Finset.nonempty_range_iff.mpr hN0) (fun k ↦ ‖c k * r' ^ k‖)), fun k ↦ ?_⟩
          have hnorm_eq : ‖c k‖ * r' ^ k = ‖c k * r' ^ k‖ := by
            rw [norm_mul, norm_pow, Real.norm_of_nonneg hr'_pos.le]
          rw [hnorm_eq]
          by_cases hk : k < N
          · exact le_trans (Finset.le_sup' (f := fun k ↦ ‖c k * r' ^ k‖) (Finset.mem_range.mpr hk))
              (le_max_right _ _)
          · have hlt := hN k (not_lt.mp hk)
            rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hlt
            exact le_trans hlt.le (le_max_left _ _)
      obtain ⟨C, hC⟩ := hbd
      have hC_nn : 0 ≤ C := le_trans (by positivity) (hC 0)
      refine le_radius_of_summable_norm _ ?_
      have hgeom : Summable fun k : ℕ ↦ C * ((r : ℝ) / r') ^ k :=
        (summable_geometric_of_lt_one (div_nonneg r.coe_nonneg hr'_pos.le)
          ((div_lt_one hr'_pos).mpr hrr')).mul_left C
      refine hgeom.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
      rw [ofScalars_norm, div_pow]
      have h1 := hC k
      have hpow_pos : 0 < r' ^ k := pow_pos hr'_pos k
      calc
        ‖c k‖ * (r : ℝ) ^ k = (‖c k‖ * r' ^ k) * ((r : ℝ) ^ k / r' ^ k) := by field_simp
        _ ≤ C * ((r : ℝ) ^ k / r' ^ k) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
    refine ⟨hrad, zero_lt_one, fun {y} hy ↦ ?_⟩
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_one,
      Real.norm_eq_abs] at hy
    simpa only [zero_add, ofScalars_apply_eq, smul_eq_mul] using (hc hy).hasSum
  have hA := hfps a (fun ht ↦ (ha ht).summable)
  have hB := hfps b (fun ht ↦ (hb ht).summable)
  have heq_ball : EqOn (fun t : ℝ ↦ ∑' k, a k * t ^ k) (fun t : ℝ ↦ ∑' k, b k * t ^ k)
      (Metric.eball 0 1) := fun t ht ↦ by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_one,
      Real.norm_eq_abs] at ht
    exact heq ht
  have hser := hA.hasFPowerSeriesAt.eq_formalMultilinearSeries
    ((hB.congr heq_ball.symm).hasFPowerSeriesAt)
  have hpt := DFunLike.congr_fun (congrArg (fun p : FormalMultilinearSeries ℝ ℝ ℝ ↦ p n) hser)
    (fun _ : Fin n ↦ (1 : ℝ))
  simpa [ofScalars_apply_eq] using hpt

/-- Convolution identity of Example 5(b) (`arXiv:2206.10236v1`, line 366): for `α > -1` and
`2 * k ≤ n`, `∑_{l = 2k}^n p_l^{*2k} q_{n-l} = Ring.choose (n + α) (n - 2k)`. -/
theorem sum_seqConvPower_exB_eq_choose {α : ℝ} (hα : -1 < α) {n k : ℕ} (hkn : 2 * k ≤ n) :
    ∑ l ∈ Finset.Icc (2 * k) n, seqConvPower exB_p (2 * k) l * exB_q α (n - l) =
      Ring.choose ((n : ℝ) + α) (n - 2 * k) := by
  let a : ℕ → ℝ := fun m ↦
    ∑ l ∈ Finset.Icc (2 * k) m, seqConvPower exB_p (2 * k) l * exB_q α (m - l)
  let b : ℕ → ℝ := fun m ↦ if 2 * k ≤ m then Ring.choose ((m : ℝ) + α) (m - 2 * k) else 0
  have ha_hasSum : ∀ {t : ℝ}, |t| < 1 →
      HasSum (fun m ↦ a m * t ^ m) (t ^ (2 * k) * (1 - t) ^ (-(1 + α + (2 * k : ℝ)))) := by
    intro t ht
    have h1_pos : 0 < 1 - t := by linarith [(abs_lt.mp ht).2]
    have hp_nn : ∀ l, 0 ≤ exB_p l := fun l ↦ by unfold exB_p; split_ifs <;> norm_num
    have hp_abs : Summable fun l ↦ ‖exB_p l * t ^ l‖ := by
      refine (hasSum_exB_p_mul_pow (t := |t|) (by simpa using ht)).summable.congr fun l ↦ ?_
      rw [norm_mul, norm_pow, Real.norm_of_nonneg (hp_nn l), Real.norm_eq_abs]
    have hpk : HasSum (fun l ↦ seqConvPower exB_p (2 * k) l * t ^ l) ((t / (1 - t)) ^ (2 * k)) := by
      have hpow_any : ∀ m : ℕ, HasSum (fun l ↦ seqConvPower exB_p m l * t ^ l)
          ((t / (1 - t)) ^ m) := by
        intro m
        induction m with
        | zero =>
            rw [pow_zero]
            convert hasSum_single (f := fun l ↦ seqConvPower exB_p 0 l * t ^ l) 0
              (fun l hl ↦ ?_) using 1
            · simp
            · cases l <;> [exact absurd rfl hl; simp]
        | succ m ihm =>
            have hnorm_m : Summable fun l ↦ ‖seqConvPower exB_p m l * t ^ l‖ := by
              have hc := hasSum_seqConvPower_mul_pow (p := exB_p) (t := |t|) (abs_nonneg t) hp_nn
                (hasSum_exB_p_mul_pow (t := |t|) (by simpa using ht)).summable m
              refine hc.summable.congr fun l ↦ ?_
              rw [norm_mul, norm_pow, Real.norm_of_nonneg (seqConvPower_nonneg hp_nn m l),
                Real.norm_eq_abs]
            have hcauchy := hasSum_sum_range_mul_of_summable_norm hnorm_m hp_abs
            rw [ihm.tsum_eq, (hasSum_exB_p_mul_pow ht).tsum_eq, ← pow_succ] at hcauchy
            refine hcauchy.congr_fun fun l ↦ ?_
            rw [seqConvPower_succ, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [show t ^ l = t ^ j * t ^ (l - j) by
              rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]]
            ring
      exact hpow_any (2 * k)
    have hnorm_pk : Summable fun l ↦ ‖seqConvPower exB_p (2 * k) l * t ^ l‖ := by
      have hc := hasSum_seqConvPower_mul_pow (p := exB_p) (t := |t|) (abs_nonneg t) hp_nn
        (hasSum_exB_p_mul_pow (t := |t|) (by simpa using ht)).summable (2 * k)
      refine hc.summable.congr fun l ↦ ?_
      rw [norm_mul, norm_pow, Real.norm_of_nonneg (seqConvPower_nonneg hp_nn (2 * k) l),
        Real.norm_eq_abs]
    have hnorm_q : Summable fun l ↦ ‖exB_q α l * t ^ l‖ := by
      refine (hasSum_exB_q_mul_pow α (t := |t|) (by simpa using ht)).summable.congr fun l ↦ ?_
      rw [norm_mul, norm_pow, Real.norm_of_nonneg (exB_q_nonneg hα l), Real.norm_eq_abs]
    have hcauchy := hasSum_sum_range_mul_of_summable_norm hnorm_pk hnorm_q
    rw [hpk.tsum_eq, (hasSum_exB_q_mul_pow α ht).tsum_eq] at hcauchy
    have hlim : (t / (1 - t)) ^ (2 * k) * (1 - t) ^ (-(1 + α)) =
        t ^ (2 * k) * (1 - t) ^ (-(1 + α + (2 * k : ℝ))) := by
      rw [div_pow, show -(1 + α + (2 * k : ℝ)) = -(1 + α) + -((2 * k : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_add h1_pos, Real.rpow_neg h1_pos.le ((2 * k : ℕ) : ℝ), Real.rpow_natCast]
      ring
    rw [hlim] at hcauchy
    refine hcauchy.congr_fun fun m ↦ ?_
    dsimp only [a]
    rw [Finset.sum_mul]
    have hsub : Finset.Icc (2 * k) m ⊆ Finset.range (m + 1) := fun l hl ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hl).2)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [show t ^ m = t ^ l * t ^ (m - l) by
        rw [← pow_add, Nat.add_sub_of_le (Finset.mem_Icc.mp hl).2]]
      ring
    · intro l hl hnot
      rw [Finset.mem_range] at hl
      rw [Finset.mem_Icc, not_and_or] at hnot
      have hlt : l < 2 * k := by omega
      rw [seqConvPower_eq_zero_of_lt (by simp [exB_p]) hlt, zero_mul, zero_mul]
  have hb_hasSum : ∀ {t : ℝ}, |t| < 1 →
      HasSum (fun m ↦ b m * t ^ m) (t ^ (2 * k) * (1 - t) ^ (-(1 + α + (2 * k : ℝ)))) := by
    intro t ht
    have h1_pos : 0 < 1 - t := by linarith [(abs_lt.mp ht).2]
    have hmc := (TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one
      (r := 1 + α + (2 * k : ℝ)) ht).mul_left (t ^ (2 * k))
    rw [one_div, ← Real.rpow_neg h1_pos.le] at hmc
    rw [← hasSum_nat_add_iff' (2 * k)]
    have h0 : ∑ i ∈ Finset.range (2 * k), b i * t ^ i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [Finset.mem_range] at hi; simp [b, not_le.mpr hi]
    rw [h0, sub_zero]
    refine hmc.congr_fun fun r ↦ ?_
    simp only [b, ite_eq_left (Nat.le_add_left (2 * k) r), Nat.add_sub_cancel_right]
    rw [Ring.multichoose_eq, show (1 + α + (2 * k : ℝ)) + (r : ℝ) - 1 = ((r + 2 * k : ℕ) : ℝ) + α
      by push_cast; ring, pow_add]
    ring
  have hab := coeff_eq_of_hasSum_pow_eq
    (fun ht ↦ by rw [(ha_hasSum ht).tsum_eq]; exact ha_hasSum ht)
    (fun ht ↦ by rw [(hb_hasSum ht).tsum_eq]; exact hb_hasSum ht)
    (fun ht ↦ by rw [(ha_hasSum ht).tsum_eq, (hb_hasSum ht).tsum_eq]) n
  simpa only [a, b, ite_eq_left hkn] using hab

/-- In Example 5(b), `tiltedMeasure (exB_q α) θ` equals `negativeBinomialMeasure (1 + α) (1 - θ)`
for `α > -1` and `θ ∈ (0, 1)`. -/
theorem tiltedMeasure_exB_q_eq_negativeBinomial {α θ : ℝ} (hα : -1 < α) (hθ0 : 0 < θ)
    (hθ1 : θ < 1) :
    tiltedMeasure (exB_q α) θ = negativeBinomialMeasure (1 + α) (1 - θ) := by
  have hr : 0 < 1 + α := by linarith
  have hp0 : 0 < 1 - θ := sub_pos.mpr hθ1
  have hp1 : 1 - θ ≤ 1 := by linarith
  have hθ_abs : |θ| < 1 := by rwa [abs_of_pos hθ0]
  have hprob_nb := isProbabilityMeasure_negativeBinomialMeasure hr.le hp0 hp1
  have hprob_t := isProbabilityMeasure_tiltedMeasure_q (isAltNormalPair_exB hα) hθ0
    (ENNReal.ofReal_lt_one.mpr hθ1)
  refine Measure.ext_of_singleton fun n ↦ ?_
  have h1 : tiltedMeasure (exB_q α) θ {n} = ENNReal.ofReal (tiltedPMF (exB_q α) θ n) := by
    rw [tiltedMeasure_def, Measure.sum_apply _ (measurableSet_singleton n), tsum_eq_single n]
    · simp
    · intro k hk; simp [hk]
  have h2 : negativeBinomialMeasure (1 + α) (1 - θ) {n} =
      ENNReal.ofReal (negativeBinomialWeightReal (1 + α) (1 - θ) n) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def,
      negativeBinomialMeasure_real_singleton hr.le hp0 hp1 n]
  rw [h1, h2, tiltedPMF_def, powerSeriesFun_exB_q α hθ_abs,
    negativeBinomialWeightReal_eq_coeff hr.le n, exB_q, sub_sub_cancel,
    Real.rpow_neg hp0.le, inv_inv]
  congr 1
  change ((1 - θ) ^ (1 + α)) * (Ring.multichoose (1 + α) n * θ ^ n) =
    Ring.multichoose (1 + α) n * ((1 - θ) ^ (1 + α)) * θ ^ n
  ring

/-- In Example 5(b), `tiltedMeasure exB_p θ` equals the shifted geometric distribution
`(geometricMeasure ⟨1 - θ, ...⟩).map (· + 1)` on `{1, 2, ...}` for `θ ∈ (0, 1)`. -/
theorem tiltedMeasure_exB_p_eq_map_succ_geometric {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    tiltedMeasure exB_p θ =
      (geometricMeasure ⟨1 - θ, ⟨(sub_pos.mpr hθ1).le, by linarith⟩⟩).map (· + 1) := by
  have hθ_abs : |θ| < 1 := by rwa [abs_of_pos hθ0]
  have hp_ne : (⟨1 - θ, ⟨(sub_pos.mpr hθ1).le, by linarith⟩⟩ : unitInterval) ≠ 0 := by
    intro h0
    have hcoe : (1 - θ : ℝ) = 0 := congrArg Subtype.val h0
    linarith
  refine Measure.ext_of_singleton fun n ↦ ?_
  rw [tiltedMeasure_def, Measure.sum_apply _ (measurableSet_singleton n), tsum_eq_single n,
    Measure.map_apply (by fun_prop) (measurableSet_singleton n)]
  · cases n with
    | zero =>
        have hpre : (fun k : ℕ ↦ k + 1) ⁻¹' {0} = ∅ := by ext k; simp
        simp [hpre, tiltedPMF_def, exB_p]
    | succ m =>
        have hpre : (fun k : ℕ ↦ k + 1) ⁻¹' {m + 1} = {m} := by ext k; simp
        rw [hpre, geometricMeasure_singleton hp_ne, tiltedPMF_def, powerSeriesFun_exB_p hθ_abs]
        simp only [Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_of_mem
          (Set.mem_singleton _), Pi.one_apply, _root_.smul_apply, smul_eq_mul, mul_one, exB_p,
          Nat.succ_ne_zero, ↓reduceIte, one_mul, sub_sub_cancel]
        have hpmf : (θ / (1 - θ))⁻¹ * θ ^ (m + 1) = θ ^ m * (1 - θ) := by
          rw [pow_succ']
          field_simp [hθ0.ne', (sub_pos.mpr hθ1).ne']
        rw [hpmf, ENNReal.ofReal_mul (pow_nonneg hθ0.le m), ENNReal.ofReal_pow hθ0.le]
  · intro k hk; simp [hk]

/-- Generalized Laguerre polynomial generating function (`arXiv:2206.10236v1`, Section 3, lines
498–504): for all `α, x : ℝ` and `|θ| < 1`,
`∑_{n=0}^∞ L_n^{(α)}(-x) θ^n = (1 - θ)^{-(1 + α)} exp(x θ / (1 - θ))`. -/
theorem hasSum_genLaguerre_neg_mul_pow (α x : ℝ) {θ : ℝ} (hθ : |θ| < 1) :
    HasSum (fun n : ℕ ↦ (Polynomial.genLaguerre ℝ α n).eval (-x) * θ ^ n)
      ((1 - θ) ^ (-(1 + α)) * Real.exp (x * θ / (1 - θ))) := by
  have h1_pos : 0 < 1 - θ := by linarith [(abs_lt.mp hθ).2]
  have hL_eval : ∀ n : ℕ, (Polynomial.genLaguerre ℝ α n).eval (-x) =
      ∑ k ∈ Finset.range (n + 1),
        Ring.choose (α + (n : ℝ)) (n - k) * (x ^ k / (Nat.factorial k : ℝ)) := fun n ↦ by
    rw [Polynomial.eval_eq_sum_range' (by
      rw [Polynomial.natDegree_genLaguerre]; exact Nat.lt_succ_self n)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    rw [Polynomial.coeff_genLaguerre_of_le ℝ α (Nat.le_of_lt_succ hk), neg_pow x k]
    have hsign : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
    calc
      (-1 : ℝ) ^ k * Ring.choose (α + (n : ℝ)) (n - k) / (Nat.factorial k : ℝ) *
          ((-1 : ℝ) ^ k * x ^ k) =
        ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) *
          (Ring.choose (α + (n : ℝ)) (n - k) * (x ^ k / (Nat.factorial k : ℝ))) := by ring
      _ = Ring.choose (α + (n : ℝ)) (n - k) * (x ^ k / (Nat.factorial k : ℝ)) := by
        rw [hsign, one_mul]
  let F : ℕ × ℕ → ℝ := fun km ↦
    (x ^ km.1 / (Nat.factorial km.1 : ℝ)) *
      (Ring.multichoose (1 + α + (km.1 : ℝ)) km.2 * θ ^ (km.1 + km.2))
  have hF_norm : Summable fun km : ℕ × ℕ ↦ ‖F km‖ := by
    have hmc_le : ∀ k m : ℕ, |Ring.multichoose (1 + α + (k : ℝ)) m| ≤
        Ring.multichoose (1 + |α| + (k : ℝ)) m := fun k m ↦ by
      have hpoch : ∀ r : ℕ, |(ascPochhammer ℝ r).eval (1 + α + (k : ℝ))| ≤
          (ascPochhammer ℝ r).eval (1 + |α| + (k : ℝ)) := fun r ↦ by
        induction r with
        | zero => simp
        | succ r ih =>
            rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_mul,
              Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_X,
              Polynomial.eval_natCast, Polynomial.eval_natCast, abs_mul]
            have hfac : |1 + α + (k : ℝ) + (r : ℝ)| ≤ 1 + |α| + (k : ℝ) + (r : ℝ) := by
              have hnn : 0 ≤ 1 + (k : ℝ) + (r : ℝ) := by positivity
              have hle : |α + (1 + (k : ℝ) + (r : ℝ))| ≤ |α| + |1 + (k : ℝ) + (r : ℝ)| :=
                abs_add_le _ _
              rw [abs_of_nonneg hnn] at hle
              have heq : 1 + α + (k : ℝ) + (r : ℝ) = α + (1 + (k : ℝ) + (r : ℝ)) := by ring
              rw [heq]; linarith
            exact mul_le_mul ih hfac (abs_nonneg _) ((abs_nonneg _).trans ih)
      have h1 := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (1 + α + (k : ℝ)) m
      have h2 := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (1 + |α| + (k : ℝ)) m
      rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at h1 h2
      have hf : (0 : ℝ) < Nat.factorial m := Nat.cast_pos.mpr m.factorial_pos
      have h1' : (Nat.factorial m : ℝ) * |Ring.multichoose (1 + α + (k : ℝ)) m| =
          |(ascPochhammer ℝ m).eval (1 + α + (k : ℝ))| := by
        rw [← abs_of_pos hf, ← abs_mul, h1]
      have hpm := hpoch m
      nlinarith
    have h1a_pos : 0 < 1 - |θ| := sub_pos.mpr hθ
    let G : ℕ × ℕ → ℝ := fun km ↦
      (|x| ^ km.1 / (Nat.factorial km.1 : ℝ)) *
        (Ring.multichoose (1 + |α| + (km.1 : ℝ)) km.2 * |θ| ^ (km.1 + km.2))
    have hG_sum : Summable G := by
      rw [summable_prod_of_nonneg]
      · refine ⟨fun k ↦ ?_, ?_⟩
        · have hs := (TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one
            (r := 1 + |α| + (k : ℝ)) (x := |θ|) (by simpa using hθ)).mul_left
            ((|x| ^ k / (Nat.factorial k : ℝ)) * |θ| ^ k)
          refine hs.summable.congr fun m ↦ ?_
          dsimp only [G]; rw [pow_add]; ring
        · have hexp := (NormedSpace.expSeries_div_hasSum_exp
            (|x| * |θ| / (1 - |θ|))).mul_left ((1 - |θ|) ^ (-(1 + |α|)))
          refine hexp.summable.congr fun k ↦ ?_
          have hrow := (TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one
            (r := 1 + |α| + (k : ℝ)) (x := |θ|) (by simpa using hθ)).mul_left
            ((|x| ^ k / (Nat.factorial k : ℝ)) * |θ| ^ k)
          have hrow_eq : (∑' m, G (k, m)) =
              ((|x| ^ k / (Nat.factorial k : ℝ)) * |θ| ^ k) *
                (1 / (1 - |θ|) ^ (1 + |α| + (k : ℝ))) := by
            rw [← hrow.tsum_eq]
            refine tsum_congr fun m ↦ ?_
            dsimp only [G]; rw [pow_add]; ring
          rw [hrow_eq, one_div, ← Real.rpow_neg h1a_pos.le,
            show -(1 + |α| + (k : ℝ)) = -(1 + |α|) + -(k : ℝ) by ring,
            Real.rpow_add h1a_pos, Real.rpow_neg h1a_pos.le (k : ℝ), Real.rpow_natCast,
            div_pow, mul_pow]
          ring
      · intro km
        have hmc_nn : 0 ≤ Ring.multichoose (1 + |α| + (km.1 : ℝ)) km.2 :=
          (abs_nonneg _).trans (hmc_le km.1 km.2)
        dsimp only [G]
        positivity
    refine hG_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun km ↦ ?_)
    dsimp only [F, G]
    rw [norm_mul, norm_div, norm_pow, Real.norm_eq_abs, Real.norm_of_nonneg (Nat.cast_nonneg _),
      norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hmc_le km.1 km.2) (pow_nonneg (abs_nonneg θ) _)) (by positivity)
  have hF_sum : Summable F := hF_norm.of_norm
  have hrow_sum : ∀ k : ℕ, HasSum (fun m ↦ F (k, m))
      ((1 - θ) ^ (-(1 + α)) * ((x * θ / (1 - θ)) ^ k / (Nat.factorial k : ℝ))) := fun k ↦ by
    have hmc := (TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one
      (r := 1 + α + (k : ℝ)) hθ).mul_left ((x ^ k / (Nat.factorial k : ℝ)) * θ ^ k)
    have hlim : (x ^ k / (Nat.factorial k : ℝ)) * θ ^ k * (1 / (1 - θ) ^ (1 + α + (k : ℝ))) =
        (1 - θ) ^ (-(1 + α)) * ((x * θ / (1 - θ)) ^ k / (Nat.factorial k : ℝ)) := by
      rw [one_div, ← Real.rpow_neg h1_pos.le,
        show -(1 + α + (k : ℝ)) = -(1 + α) + -(k : ℝ) by ring,
        Real.rpow_add h1_pos, Real.rpow_neg h1_pos.le (k : ℝ), Real.rpow_natCast, div_pow, mul_pow]
      ring
    rw [hlim] at hmc
    refine hmc.congr_fun fun m ↦ ?_
    dsimp only [F]; rw [pow_add]; ring
  have htotal : HasSum F ((1 - θ) ^ (-(1 + α)) * Real.exp (x * θ / (1 - θ))) := by
    have hexp := (NormedSpace.expSeries_div_hasSum_exp (x * θ / (1 - θ))).mul_left
      ((1 - θ) ^ (-(1 + α)))
    rw [← Real.exp_eq_exp_ℝ] at hexp
    have htsum : ∑' k, ∑' m, F (k, m) = (1 - θ) ^ (-(1 + α)) * Real.exp (x * θ / (1 - θ)) := by
      rw [← hexp.tsum_eq]
      exact tsum_congr fun k ↦ (hrow_sum k).tsum_eq
    rw [← htsum, ← hF_sum.tsum_prod' (fun k ↦ hF_sum.prod_factor k)]
    exact hF_sum.hasSum
  let e : (Σ n : ℕ, Fin (n + 1)) ≃ ℕ × ℕ :=
    { toFun := fun ⟨n, k⟩ ↦ (k.1, n - k.1)
      invFun := fun km ↦ ⟨km.1 + km.2, ⟨km.1, Nat.lt_succ_of_le (Nat.le_add_right km.1 km.2)⟩⟩
      left_inv := fun ⟨n, k⟩ ↦ by
        have hsum : k.1 + (n - k.1) = n := Nat.add_sub_of_le (Nat.le_of_lt_succ k.2)
        refine Sigma.ext hsum ?_
        exact (Fin.heq_ext_iff (congrArg (· + 1) hsum)).mpr rfl
      right_inv := fun ⟨k, m⟩ ↦ by simp }
  have hsigma : HasSum (fun p : Σ n : ℕ, Fin (n + 1) ↦ F (e p))
      ((1 - θ) ^ (-(1 + α)) * Real.exp (x * θ / (1 - θ))) := e.hasSum_iff.mpr htotal
  have hfiber : ∀ n : ℕ, HasSum (fun k : Fin (n + 1) ↦ F (e ⟨n, k⟩))
      ((Polynomial.genLaguerre ℝ α n).eval (-x) * θ ^ n) := fun n ↦ by
    have hhs := hasSum_fintype (fun k : Fin (n + 1) ↦ F (e ⟨n, k⟩))
    have hsum_eq : ∑ k : Fin (n + 1), F (e ⟨n, k⟩) =
        (Polynomial.genLaguerre ℝ α n).eval (-x) * θ ^ n := by
      change ∑ k : Fin (n + 1), F (k.1, n - k.1) = _
      rw [hL_eval n, Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun k ↦ F (k, n - k)) (n + 1)]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      dsimp only [F]
      have hkn : k ≤ n := Nat.le_of_lt_succ hk
      rw [Nat.add_sub_of_le hkn, Ring.multichoose_eq,
        show (1 + α + (k : ℝ)) + ((n - k : ℕ) : ℝ) - 1 = α + (n : ℝ) by
          rw [Nat.cast_sub hkn]; ring]
      ring
    rwa [hsum_eq] at hhs
  exact hsigma.sigma hfiber

/-! ### 3. Example 5(c): The `α = -1` specialization and Lah numbers -/

/-- Sequence `q` for Examples 5(c) and 5(d): `q 0 = 1`, `q n = 0` for `n ≠ 0` (`v ≡ 1`). -/
abbrev exC_q : ℕ → ℝ := exA_q

/-- Admissibility of Example 5(c) (`u(θ) = θ / (1 - θ)`, `v ≡ 1`, `t₀ = 1`). -/
theorem isAltNormalPair_exC : IsAltNormalPair exB_p exC_q 1 where
  t₀_pos := zero_lt_one
  p_nonneg n := by unfold exB_p; split_ifs <;> norm_num
  q_nonneg n := by unfold exC_q exA_q; split_ifs <;> norm_num
  p_zero := by simp [exB_p]
  exists_q_pos := ⟨0, by simp [exC_q, exA_q]⟩
  summable_p t ht0 ht1 := (isAltNormalPair_exB (α := 0) (by norm_num)).summable_p ht0 ht1
  summable_q t _ _ := (isAltNormalPair_exA).summable_q (by positivity) ENNReal.ofReal_lt_top
  unbounded_p := (isAltNormalPair_exB (α := 0) (by norm_num)).unbounded_p

/-- Exponential generating identity of Example 5(c) (`arXiv:2206.10236v1`, lines 375–376):
for all `x : ℝ` and `|θ| < 1`,
`exp(x θ / (1 - θ)) = 1 + ∑_{n=1}^∞ θ^n ∑_{k=1}^n (x^k / k!) C(n - 1, k - 1)`. -/
theorem hasSum_exp_mul_div_one_sub (x : ℝ) {θ : ℝ} (hθ : |θ| < 1) :
    HasSum (fun n : ℕ ↦
        if n = 0 then (1 : ℝ)
        else θ ^ n * ∑ k ∈ Finset.Icc 1 n, (x ^ k / (Nat.factorial k : ℝ)) *
          ((n - 1).choose (k - 1) : ℝ))
      (Real.exp (x * θ / (1 - θ))) := by
  have hlag := hasSum_genLaguerre_neg_mul_pow (-1) x hθ
  rw [show -(1 + (-1 : ℝ)) = 0 by ring, Real.rpow_zero, one_mul] at hlag
  refine hlag.congr_fun fun n ↦ ?_
  cases n with
  | zero => simp
  | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [Polynomial.eval_eq_sum_range' (by
        rw [Polynomial.natDegree_genLaguerre]; exact Nat.lt_succ_self _), mul_comm]
      congr 1
      have h0 : (Polynomial.genLaguerre ℝ (-1) (m + 1)).coeff 0 * (-x) ^ 0 = 0 := by
        rw [Polynomial.coeff_genLaguerre_zero,
          show (-1 : ℝ) + ((m + 1 : ℕ) : ℝ) = (m : ℝ) by push_cast; ring, Ring.choose_natCast,
          Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m), Nat.cast_zero, zero_mul]
      rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos (m + 1)), h0, zero_add]
      have hIco : Finset.Ico 1 (m + 2) = Finset.Icc 1 (m + 1) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
      rw [hIco]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      rw [Polynomial.coeff_genLaguerre_of_le ℝ (-1) hk.2, neg_pow x k,
        show (-1 : ℝ) + ((m + 1 : ℕ) : ℝ) = (m : ℝ) by push_cast; ring, Ring.choose_natCast]
      have hsymm : m.choose (m + 1 - k) = m.choose (k - 1) := by
        have h := Nat.choose_symm (show k - 1 ≤ m by omega)
        rw [show m - (k - 1) = m + 1 - k by omega] at h
        exact h
      rw [hsymm]
      have hsign : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
      symm
      calc
        (-1 : ℝ) ^ k * (m.choose (k - 1) : ℝ) / (Nat.factorial k : ℝ) * ((-1 : ℝ) ^ k * x ^ k) =
          ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) *
            (x ^ k / (Nat.factorial k : ℝ) * (m.choose (k - 1) : ℝ)) := by ring
        _ = x ^ k / (Nat.factorial k : ℝ) * (m.choose (k - 1) : ℝ) := by rw [hsign, one_mul]

/-- In Example 5(c), `b_0 = 1`. -/
theorem altNormalCoeff_exC_zero : altNormalCoeff exB_p exC_q 0 = 1 := by
  simp [altNormalCoeff_def, exC_q, exA_q]

/-- In Example 5(c), `b_1 = 0`. -/
theorem altNormalCoeff_exC_one : altNormalCoeff exB_p exC_q 1 = 0 := by
  rw [altNormalCoeff_def]
  simp only [Nat.reduceDiv, Nat.reduceAdd, Finset.range_one, Finset.sum_singleton, mul_zero,
    Nat.factorial_zero, Nat.cast_one, pow_zero, mul_one, div_one]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  cases l with
  | zero => simp [exC_q, exA_q]
  | succ j => simp

/-- In Example 5(c) (`\label{eq:bsum}`), for every `n ≥ 2`,
`b_n = ∑_{k=1}^{⌊n/2⌋} C(n - 1, 2k - 1) / (2^k k!)`. -/
theorem altNormalCoeff_exC_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    altNormalCoeff exB_p exC_q n =
      ∑ k ∈ Finset.Icc 1 (n / 2),
        (((n - 1).choose (2 * k - 1) : ℝ) / (2 ^ k * (Nat.factorial k : ℝ))) := by
  rw [altNormalCoeff_def]
  have h0 : (∑ l ∈ Finset.Icc (2 * 0) n, seqConvPower exB_p (2 * 0) l * exC_q (n - l)) /
      ((Nat.factorial 0 : ℝ) * 2 ^ 0) = 0 := by
    have hsum0 : ∑ l ∈ Finset.Icc 0 n, seqConvPower exB_p 0 l * exC_q (n - l) = 0 := by
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      cases l with
      | zero => simp [exC_q, exA_q, (show n ≠ 0 by omega)]
      | succ j => simp
    simp [hsum0]
  rw [Finset.sum_range_eq_add_Ico _ (by omega : 0 < n / 2 + 1), h0, zero_add]
  have hIco : Finset.Ico 1 (n / 2 + 1) = Finset.Icc 1 (n / 2) := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  rw [hIco]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  have hinner : ∑ l ∈ Finset.Icc (2 * k) n, seqConvPower exB_p (2 * k) l * exC_q (n - l) =
      ((n - 1).choose (2 * k - 1) : ℝ) := by
    rw [Finset.sum_eq_single n]
    · rw [Nat.sub_self, show exC_q 0 = 1 by simp [exC_q, exA_q], mul_one,
        seqConvPower_exB_p (2 * k) n (by omega), ite_eq_left (by omega)]
    · intro l hl hln
      rw [Finset.mem_Icc] at hl
      have hne : n - l ≠ 0 := by omega
      simp [exC_q, exA_q, hne]
    · intro hnot
      exact absurd (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) hnot
  rw [hinner]
  ring

/-- In Example 5(c), `h_0(x) = g_1(x)`. -/
theorem altNormalDensityReal_exC_zero (x : ℝ) :
    altNormalDensityReal exB_p exC_q 0 x = chiSquaredPDFReal 1 x := by
  simp [altNormalDensityReal_def, altNormalCoeff_exC_zero, exC_q, exA_q]

/-- In Example 5(c) (`\label{eq:hsum}`), for every `n ≥ 2` and `x : ℝ`,
`h_n(x) = b_n⁻¹ ∑_{k=1}^{⌊n/2⌋} C(n - 1, 2k - 1) / (2^k k!) * g_{2k+1}(x)`. -/
theorem altNormalDensityReal_exC_of_two_le {n : ℕ} (hn : 2 ≤ n) (x : ℝ) :
    altNormalDensityReal exB_p exC_q n x =
      (altNormalCoeff exB_p exC_q n)⁻¹ *
        ∑ k ∈ Finset.Icc 1 (n / 2),
          (((n - 1).choose (2 * k - 1) : ℝ) / (2 ^ k * (Nat.factorial k : ℝ))) *
            chiSquaredPDFReal (2 * k + 1) x := by
  rw [altNormalDensityReal_def]
  congr 1
  have h0 : ((∑ l ∈ Finset.Icc (2 * 0) n, seqConvPower exB_p (2 * 0) l * exC_q (n - l)) /
      ((Nat.factorial 0 : ℝ) * 2 ^ 0)) * chiSquaredPDFReal (2 * (0 : ℕ) + 1) x = 0 := by
    have hsum0 : ∑ l ∈ Finset.Icc 0 n, seqConvPower exB_p 0 l * exC_q (n - l) = 0 := by
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      cases l with
      | zero => simp [exC_q, exA_q, (show n ≠ 0 by omega)]
      | succ j => simp
    simp [hsum0]
  rw [Finset.sum_range_eq_add_Ico _ (by omega : 0 < n / 2 + 1), h0, zero_add]
  have hIco : Finset.Ico 1 (n / 2 + 1) = Finset.Icc 1 (n / 2) := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  rw [hIco]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  have hinner : ∑ l ∈ Finset.Icc (2 * k) n, seqConvPower exB_p (2 * k) l * exC_q (n - l) =
      ((n - 1).choose (2 * k - 1) : ℝ) := by
    rw [Finset.sum_eq_single n]
    · rw [Nat.sub_self, show exC_q 0 = 1 by simp [exC_q, exA_q], mul_one,
        seqConvPower_exB_p (2 * k) n (by omega), ite_eq_left (by omega)]
    · intro l hl hln
      rw [Finset.mem_Icc] at hl
      have hne : n - l ≠ 0 := by omega
      simp [exC_q, exA_q, hne]
    · intro hnot
      exact absurd (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) hnot
  rw [hinner]
  ring

private lemma factorial_two_mul_eq_pow_mul_doubleFactorial (k : ℕ) (hk : 1 ≤ k) :
    (2 * k).factorial = 2 ^ k * k.factorial * (2 * k - 1).doubleFactorial := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction m with
  | zero => decide
  | succ m ih =>
      have h1 : 2 * (m + 1 + 1) = 2 * (m + 1) + 2 := by omega
      have h2 : 2 * (m + 1) + 2 - 1 = (2 * (m + 1) - 1) + 2 := by omega
      rw [h1, h2, Nat.factorial_succ, Nat.factorial_succ, Nat.doubleFactorial_add_two,
        ih, pow_succ, Nat.factorial_succ (m + 1)]
      have hodd : 2 * (m + 1) - 1 + 2 = 2 * (m + 1) + 1 := by omega
      rw [hodd]
      ring

private lemma choose_div_pow_factorial_eq_lahNumber {n k : ℕ} (hk : 1 ≤ k) (hkn : 2 * k ≤ n) :
    (((n - 1).choose (2 * k - 1) : ℝ) / (2 ^ k * (Nat.factorial k : ℝ))) =
      (Nat.lahNumber n (2 * k) : ℝ) *
        ((Nat.doubleFactorial (2 * k - 1) : ℝ) / (Nat.factorial n : ℝ)) := by
  have hlah : (Nat.factorial (2 * k) : ℝ) * (Nat.lahNumber n (2 * k) : ℝ) =
      (Nat.factorial n : ℝ) * ((n - 1).choose (2 * k - 1) : ℝ) := by
    have hnat := Nat.factorial_succ_mul_lahNumber_succ (n - 1) (2 * k - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.sub_add_cancel (by omega : 1 ≤ 2 * k)] at hnat
    exact_mod_cast hnat
  have h2k_fac : (Nat.factorial (2 * k) : ℝ) =
      2 ^ k * (Nat.factorial k : ℝ) * (Nat.doubleFactorial (2 * k - 1) : ℝ) := by
    exact_mod_cast factorial_two_mul_eq_pow_mul_doubleFactorial k hk
  have hfn : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hfk : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
  field_simp [hfn, hfk, h2k]
  linear_combination -hlah + h2k_fac * (Nat.lahNumber n (2 * k) : ℝ)

/-- Unsigned Lah-number representation of `b_n` in Example 5(c) (`arXiv:2206.10236v1`, line 392):
for `n ≥ 2`, `b_n = ∑_{k=1}^{⌊n/2⌋} L(n, 2k) * (2k - 1)!! / n!`. -/
theorem altNormalCoeff_exC_eq_sum_lahNumber {n : ℕ} (hn : 2 ≤ n) :
    altNormalCoeff exB_p exC_q n =
      ∑ k ∈ Finset.Icc 1 (n / 2),
        (Nat.lahNumber n (2 * k) : ℝ) *
          ((Nat.doubleFactorial (2 * k - 1) : ℝ) / (Nat.factorial n : ℝ)) := by
  rw [altNormalCoeff_exC_of_two_le hn]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  exact choose_div_pow_factorial_eq_lahNumber hk.1 (by omega)

/-- Unsigned Lah-number representation of `h_n(x)` in Example 5(c) (`arXiv:2206.10236v1`, line
396): for `n ≥ 2`, `h_n(x) = b_n⁻¹ ∑_{k=1}^{⌊n/2⌋} L(n, 2k) * ((2k - 1)!! / n!) * g_{2k+1}(x)`. -/
theorem altNormalDensityReal_exC_eq_sum_lahNumber {n : ℕ} (hn : 2 ≤ n) (x : ℝ) :
    altNormalDensityReal exB_p exC_q n x =
      (altNormalCoeff exB_p exC_q n)⁻¹ *
        ∑ k ∈ Finset.Icc 1 (n / 2),
          (Nat.lahNumber n (2 * k) : ℝ) *
            ((Nat.doubleFactorial (2 * k - 1) : ℝ) / (Nat.factorial n : ℝ)) *
              chiSquaredPDFReal (2 * k + 1) x := by
  rw [altNormalDensityReal_exC_of_two_le hn x]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  rw [choose_div_pow_factorial_eq_lahNumber hk.1 (by omega)]

/-! ### 4. Example 5(d): Logarithmic series distribution and harmonic numbers -/

/-- Sequence `p` for Example 5(d): `p 0 = 0` and `p n = 1 / n` for `n ≥ 1`, so
`u(θ) = -log(1 - θ)` on `[0, 1)`. -/
def exD_p (n : ℕ) : ℝ := if n = 0 then 0 else (n : ℝ)⁻¹

/-- Power series evaluation `u(t) = -log(1 - t)` for `exD_p` on `|t| < 1`. -/
theorem hasSum_exD_p_mul_pow {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ exD_p n * t ^ n) (-Real.log (1 - t)) := by
  refine (Real.hasSum_pow_div_natCast ht).congr_fun fun n ↦ ?_
  cases n with
  | zero => simp [exD_p]
  | succ m => simp [exD_p, div_eq_mul_inv, mul_comm]

theorem powerSeriesFun_exD_p {t : ℝ} (ht : |t| < 1) :
    powerSeriesFun exD_p t = -Real.log (1 - t) := by
  rw [powerSeriesFun_def]
  exact (hasSum_exD_p_mul_pow ht).tsum_eq

/-- Admissibility of Example 5(d) (`u(θ) = -log(1 - θ)`, `v ≡ 1`, `t₀ = 1`). -/
theorem isAltNormalPair_exD : IsAltNormalPair exD_p exC_q 1 where
  t₀_pos := zero_lt_one
  p_nonneg n := by unfold exD_p; split_ifs <;> positivity
  q_nonneg n := by unfold exC_q exA_q; split_ifs <;> norm_num
  p_zero := by simp [exD_p]
  exists_q_pos := ⟨0, by simp [exC_q, exA_q]⟩
  summable_p t ht0 ht1 := by
    have ht : |t| < 1 := by rwa [abs_of_nonneg ht0, ← ENNReal.ofReal_lt_one]
    exact (hasSum_exD_p_mul_pow ht).summable
  summable_q t _ _ := (isAltNormalPair_exA).summable_q (by positivity) ENNReal.ofReal_lt_top
  unbounded_p M := by
    let c := max M 0 + 1
    let t := 1 - Real.exp (-c)
    have hc_pos : 0 < c := by positivity
    have hexp_lt : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have ht0 : 0 ≤ t := by dsimp only [t]; linarith
    have ht1 : t < 1 := by dsimp only [t]; linarith [Real.exp_pos (-c)]
    refine ⟨t, ht0, ENNReal.ofReal_lt_one.mpr ht1, ?_⟩
    rw [powerSeriesFun_exD_p (by rwa [abs_of_nonneg ht0])]
    dsimp only [t]
    rw [sub_sub_cancel, Real.log_exp, neg_neg]
    linarith [le_max_left M 0]

/-- In Example 5(d), `tiltedMeasure exD_p θ` coincides with `logarithmicSeriesMeasure θ` for
`0 < θ < 1`. -/
theorem tiltedMeasure_exD_p_eq_logarithmicSeries {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    tiltedMeasure exD_p θ = logarithmicSeriesMeasure θ := by
  have hθ_abs : |θ| < 1 := by rwa [abs_of_pos hθ0]
  have hprob_ls := isProbabilityMeasure_logarithmicSeriesMeasure hθ0 hθ1
  refine Measure.ext_of_singleton fun n ↦ ?_
  have h1 : tiltedMeasure exD_p θ {n} = ENNReal.ofReal (tiltedPMF exD_p θ n) := by
    rw [tiltedMeasure_def, Measure.sum_apply _ (measurableSet_singleton n), tsum_eq_single n]
    · simp
    · intro k hk; simp [hk]
  have h2 : logarithmicSeriesMeasure θ {n} =
      ENNReal.ofReal (logarithmicSeriesWeightReal θ n) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def,
      logarithmicSeriesMeasure_real_singleton hθ0 hθ1 n]
  rw [h1, h2, tiltedPMF_def, powerSeriesFun_exD_p hθ_abs, logarithmicSeriesWeightReal_eq_div]
  cases n with
  | zero => simp [exD_p]
  | succ m =>
      simp only [exD_p, Nat.succ_ne_zero, ↓reduceIte]
      congr 1
      ring

/-- Harmonic-number power series identity (`arXiv:2206.10236v1`, line 416): for every `|x| < 1`,
`(1 / 2) * (Real.log (1 - x)) ^ 2 = ∑_{n=2}^∞ (H_{n - 1} / n) x^n`. -/
theorem hasSum_half_sq_log_one_sub {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ if 2 ≤ n then ((harmonic (n - 1) : ℝ) / (n : ℝ)) * x ^ n else 0)
      ((1 / 2 : ℝ) * (Real.log (1 - x)) ^ 2) := by
  have hp_nn : ∀ n, 0 ≤ exD_p n := fun n ↦ by unfold exD_p; split_ifs <;> positivity
  have hnorm : Summable fun n : ℕ ↦ ‖exD_p n * x ^ n‖ := by
    refine (hasSum_exD_p_mul_pow (t := |x|) (by simpa using hx)).summable.congr fun n ↦ ?_
    rw [norm_mul, norm_pow, Real.norm_of_nonneg (hp_nn n), Real.norm_eq_abs]
  have hcauchy := (hasSum_sum_range_mul_of_summable_norm hnorm hnorm).div_const 2
  rw [(hasSum_exD_p_mul_pow hx).tsum_eq] at hcauchy
  have hlim :
      (-Real.log (1 - x) * -Real.log (1 - x)) / 2 = (1 / 2 : ℝ) * (Real.log (1 - x)) ^ 2 := by
    ring
  rw [hlim] at hcauchy
  refine hcauchy.congr_fun fun n ↦ ?_
  by_cases hn : 2 ≤ n
  · rw [ite_eq_left hn]
    have hsum_eq : ∑ k ∈ Finset.range (n + 1), (exD_p k * x ^ k) * (exD_p (n - k) * x ^ (n - k)) =
        (∑ k ∈ Finset.Icc 1 (n - 1), ((k : ℝ)⁻¹ * ((n - k : ℕ) : ℝ)⁻¹)) * x ^ n := by
      have hsub : Finset.Icc 1 (n - 1) ⊆ Finset.range (n + 1) := fun k hk ↦ by
        rw [Finset.mem_Icc] at hk; exact Finset.mem_range.mpr (by omega)
      rw [Finset.sum_mul, ← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_Icc] at hk
        have hk0 : k ≠ 0 := by omega
        have hnk0 : n - k ≠ 0 := by omega
        rw [show x ^ n = x ^ k * x ^ (n - k) by rw [← pow_add, Nat.add_sub_of_le (by omega)]]
        simp [exD_p, hk0, hnk0]
        ring
      · intro k hk hnot
        rw [Finset.mem_range] at hk
        rw [Finset.mem_Icc, not_and_or] at hnot
        rcases hnot with hlt | hgt
        · have hk0 : k = 0 := by omega
          simp [exD_p, hk0]
        · have hnk : n - k = 0 := by omega
          simp [exD_p, hnk]
    rw [hsum_eq]
    have hpf : ∑ k ∈ Finset.Icc 1 (n - 1), ((k : ℝ)⁻¹ * ((n - k : ℕ) : ℝ)⁻¹) =
        2 * (harmonic (n - 1) : ℝ) / (n : ℝ) := by
      have hn_pos : (0 : ℝ) < n := by positivity
      have hsplit : ∀ k ∈ Finset.Icc 1 (n - 1),
          (k : ℝ)⁻¹ * ((n - k : ℕ) : ℝ)⁻¹ =
            (n : ℝ)⁻¹ * ((k : ℝ)⁻¹ + ((n - k : ℕ) : ℝ)⁻¹) := fun k hk ↦ by
        rw [Finset.mem_Icc] at hk
        have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk.1
        have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by
          have : 0 < n - k := by omega
          exact_mod_cast this
        have hadd : (k : ℝ) + ((n - k : ℕ) : ℝ) = (n : ℝ) := by
          rw [← Nat.cast_add, Nat.add_sub_of_le (by omega)]
        field_simp [hn_pos.ne', hk_pos.ne', hnk_pos.ne']
        linarith
      rw [Finset.sum_congr rfl hsplit, ← Finset.mul_sum, Finset.sum_add_distrib]
      have hharm : ∑ k ∈ Finset.Icc 1 (n - 1), (k : ℝ)⁻¹ = (harmonic (n - 1) : ℝ) := by
        rw [harmonic_eq_sum_Icc]
        simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      have hrev : ∑ k ∈ Finset.Icc 1 (n - 1), ((n - k : ℕ) : ℝ)⁻¹ =
          ∑ k ∈ Finset.Icc 1 (n - 1), (k : ℝ)⁻¹ := by
        refine Finset.sum_bij (fun k _ ↦ n - k) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
        · intro k₁ hk₁ k₂ hk₂ h12; rw [Finset.mem_Icc] at hk₁ hk₂; omega
        · intro j hj; rw [Finset.mem_Icc] at hj
          exact ⟨n - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro _ _; rfl
      rw [hrev, hharm]
      ring
    rw [hpf]
    ring
  · rw [ite_eq_right hn]
    have hsum0 : ∑ k ∈ Finset.range (n + 1), (exD_p k * x ^ k) * (exD_p (n - k) * x ^ (n - k)) =
        0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      by_cases hk0 : k = 0
      · simp [exD_p, hk0]
      · have hnk0 : n - k = 0 := by omega
        simp [exD_p, hnk0]
    rw [hsum0, zero_div]

/-- Generating function of `L_{j,1} + L_{j,2}` in Example 5(d) (`arXiv:2206.10236v1`, lines
421–424): for `0 < θ < 1` and `0 ≤ t ≤ 1`,
`(log(1 - θ t) / log(1 - θ))^2 = ∑_{n=2}^∞ (2 H_{n-1} / (n (log(1 - θ))^2)) θ^n t^n`,
and this equals `pgf id (logarithmicSeriesMeasure θ ∗ logarithmicSeriesMeasure θ) t`. -/
theorem hasSum_pgf_conv_logarithmicSeries {θ t : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    HasSum (fun n : ℕ ↦
        if 2 ≤ n then
          2 * ((harmonic (n - 1) : ℝ) / (n : ℝ)) *
            ((Real.log (1 - θ)) ^ 2)⁻¹ * θ ^ n * t ^ n
        else 0)
      (pgf id (logarithmicSeriesMeasure θ ∗ logarithmicSeriesMeasure θ) t) := by
  let _ := isProbabilityMeasure_logarithmicSeriesMeasure hθ0 hθ1
  have hθt_lt : |θ * t| < 1 := by
    rw [abs_of_nonneg (mul_nonneg hθ0.le ht0)]
    exact (mul_le_of_le_one_right hθ0.le ht1).trans_lt hθ1
  have ht_abs : |t| ≤ 1 := abs_le.mpr ⟨by linarith, ht1⟩
  have hpgf : pgf id (logarithmicSeriesMeasure θ ∗ logarithmicSeriesMeasure θ) t =
      (Real.log (1 - θ * t) / Real.log (1 - θ)) ^ 2 := by
    rw [Measure.pgf_conv_of_abs_le_one _ _ ht_abs,
      pgf_logarithmicSeriesMeasure hθ0 hθ1 hθt_lt, sq]
  rw [hpgf]
  have hs := (hasSum_half_sq_log_one_sub hθt_lt).mul_left (2 * ((Real.log (1 - θ)) ^ 2)⁻¹)
  have hlim : 2 * ((Real.log (1 - θ)) ^ 2)⁻¹ * ((1 / 2 : ℝ) * (Real.log (1 - θ * t)) ^ 2) =
      (Real.log (1 - θ * t) / Real.log (1 - θ)) ^ 2 := by
    rw [div_pow]; ring
  rw [hlim] at hs
  refine hs.congr_fun fun n ↦ ?_
  by_cases hn : 2 ≤ n
  · rw [ite_eq_left hn, ite_eq_left hn, mul_pow]; ring
  · simp [hn]

end Papers.arxiv_2206_10236
