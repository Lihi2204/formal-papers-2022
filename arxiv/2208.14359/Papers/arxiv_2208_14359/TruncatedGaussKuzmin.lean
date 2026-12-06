module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Sibbertsen, Timm Lampert, Karsten
   Müller, Michael Taktikos, "Do algebraic numbers follow Khinchin's Law?", arXiv:2208.14359 (v1),
   https://arxiv.org/abs/2208.14359v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.GeneralisedGaussKuzmin.Equidistribution
public import PaperLib.Algebra.GeneralisedGaussKuzmin.KhinchinLaw
public import PaperLib.NumberTheory.DiophantineApproximation.BadlyApproximable
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import PaperLib.NumberTheory.DiophantineApproximation.Roth
import Papers.arxiv_2208_14359.LevyBound
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Transcendental.Liouville.Basic
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import TauCeti.InformationTheory.KullbackLeibler.Basic

/-!
# Truncated Gauss–Kuzmin Distribution and Base-2 Kullback–Leibler Divergence

This module formalizes Sections 3 and 4 of Sibbertsen, Lampert, Müller, and Taktikos,
*"Do algebraic numbers follow Khinchin's Law?"* (`arXiv:2208.14359v1`), in Lean with standard
Lean axioms:

1. **Standard Gauss–Kuzmin distribution**: builds on `GenContFract.gaussKuzminProb` and
   `GenContFract.gaussKuzminPMF` (`-log_2 (1 - 1 / (k + 1) ^ 2)` for `k ≥ 1`, `0` at `k = 0`),
   establishing unbounded support, Borel `Measure ℕ` packaging (`gaussKuzminMeasure`), and
   asymptotic digit and Lévy `0.7 ^ n` CDF convergence derived from `GenContFract`.
2. **Diophantine bounds and finite-part partial quotients**: Liouville's rational approximation
   lower bound for irrational real algebraic numbers of degree `d ≥ 2` (derived from
   Mathlib's `Liouville.exists_pos_real_of_irrational_root`), the resulting explicit upper bound on
   continued-fraction partial quotients over finite prefixes, Roth's sharper `q ^ ε`
   partial-quotient growth bound, and an explicit verification for `∛2` (`(2 : ℝ) ^ ((1 : ℝ) / 3)`).
3. **Truncated Gauss–Kuzmin distribution**: `truncGaussKuzminProb maxn k`, exact normalization on
   `{1, ..., maxn}`, `PMF ℕ` packaging, strict dominance over `GenContFract.gaussKuzminProb` on
   `{1, ..., maxn}`, and both pointwise and exact `L¹` / total-variation convergence to
   `GenContFract.gaussKuzminProb` as `maxn → ∞`.
4. **Base-2 Kullback--Leibler divergence and goodness-of-fit comparison**: `discreteKLD P Q`,
   equivalence with Mathlib's `InformationTheory.klDiv` on `PMF.toMeasure`, Gibbs' inequality, the
   exact KLD reduction identity
   `discreteKLD P GenContFract.gaussKuzminProb - discreteKLD P (truncGaussKuzminProb maxn) =`
   `-Real.logb 2 (1 - Real.logb 2 ((2 + maxn) / (1 + maxn)))` (showing strict improvement for every
   distribution supported on `{1, ..., maxn}`), and instantiation on the empirical partial-quotient
   distribution `empiricalDigitProb a N` of any irrational real number `a` (and specifically `∛2`).

## Main declarations

- `Papers.arxiv_2208_14359.gaussKuzminMeasure`: Borel probability measure packaging
  `GenContFract.gaussKuzminPMF`.
- `Papers.arxiv_2208_14359.exists_gt_gaussKuzminProb_pos`,
  `Papers.arxiv_2208_14359.infinite_support_gaussKuzminProb`,
  `Papers.arxiv_2208_14359.tendsto_gaussDigit_prob_gaussKuzminProb`,
  `Papers.arxiv_2208_14359.abs_volume_preimage_iterate_gaussMap_Iic_sub_logb_le`,
  `Papers.arxiv_2208_14359.exists_levy_bound_gaussMap_Iic`:
  unbounded-support and Gauss–Kuzmin–Lévy convergence for continued-fraction digits and tail
  remainders.
- `Papers.arxiv_2208_14359.liouville_algebraic_gt_div_pow`,
  `Papers.arxiv_2208_14359.partialQuotient_lt_of_liouville`,
  `Papers.arxiv_2208_14359.partialQuotient_le_of_roth`,
  `Papers.arxiv_2208_14359.natDegree_minpoly_cubeRootTwo`: Liouville and Roth bounds on partial
  quotients and concrete verification at `∛2`.
- `Papers.arxiv_2208_14359.truncGaussKuzminProb`,
  `Papers.arxiv_2208_14359.truncGaussKuzminPMF`,
  `Papers.arxiv_2208_14359.maxPartialQuotient`: truncated Gauss–Kuzmin distribution and prefix
  maximum partial quotient.
- `Papers.arxiv_2208_14359.discreteKLD`,
  `Papers.arxiv_2208_14359.klDiv_pmf_eq_ofReal_log_two_mul_discreteKLD`,
  `Papers.arxiv_2208_14359.discreteKLD_nonneg`,
  `Papers.arxiv_2208_14359.discreteKLD_eq_zero_iff`,
  `Papers.arxiv_2208_14359.discreteKLD_gaussKuzmin_sub_trunc`,
  `Papers.arxiv_2208_14359.discreteKLD_trunc_lt_gaussKuzmin`,
  `Papers.arxiv_2208_14359.empiricalDigitProb`: base-2 KLD, Gibbs' inequality, exact KLD
  reduction theorem, and empirical partial-quotient instantiation.

## Source correspondence

- Source file: `main.tex` (`arXiv:2208.14359v1`).
- Section 3 (lines 242–316): `GenContFract.gaussKuzminProb`, `GenContFract.gaussKuzminPMF`,
  `gaussKuzminMeasure`, `tendsto_gaussDigit_prob_gaussKuzminProb`,
  `exists_levy_bound_gaussMap_Iic`, `liouville_algebraic_gt_div_pow`,
  `partialQuotient_lt_of_liouville`, `partialQuotient_le_of_roth`, `isAlgebraic_cubeRootTwo`,
  `natDegree_minpoly_cubeRootTwo`, `truncGaussKuzminProb`, `truncGaussKuzminPMF`,
  `tendsto_truncGaussKuzminProb`, `tendsto_tsum_abs_truncGaussKuzminProb_sub`.
- Section 4 (lines 318–431): `discreteKLD`, `klDiv_pmf_eq_ofReal_log_two_mul_discreteKLD`,
  `discreteKLD_nonneg`, `discreteKLD_eq_zero_iff`, `discreteKLD_gaussKuzmin_sub_trunc`,
  `discreteKLD_trunc_lt_gaussKuzmin`, `empiricalDigitProb`,
  `discreteKLD_empiricalDigitProb_trunc_lt_gaussKuzmin`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2208_14359

/-! ### Section 3: Standard Gauss–Kuzmin distribution -/

section GaussKuzmin

/-- Positivity characterization for `GenContFract.gaussKuzminProb`:
`0 < GenContFract.gaussKuzminProb k ↔ 1 ≤ k`. -/
theorem gaussKuzminProb_pos_iff {k : ℕ} : 0 < GenContFract.gaussKuzminProb k ↔ 1 ≤ k := by
  refine ⟨fun h ↦ ?_, GenContFract.gaussKuzminProb_pos⟩
  by_contra hk
  have hk0 : k = 0 := by omega
  simp [hk0] at h

/-- Tail ratio `(2 + M) / (1 + M)` tends to `1` as `M → ∞`. -/
private lemma tendsto_add_two_div_add_one :
    Tendsto (fun M : ℕ ↦ (2 + (M : ℝ)) / (1 + (M : ℝ))) atTop (𝓝 1) := by
  have heq :
      (fun M : ℕ ↦ (2 + (M : ℝ)) / (1 + (M : ℝ))) =
        fun M : ℕ ↦ 1 + 1 / (1 + (M : ℝ)) := by
    ext M
    have hpos : (1 : ℝ) + (M : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  rw [heq]
  have hdiv : Tendsto (fun M : ℕ ↦ 1 / (1 + (M : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop)
  simpa using tendsto_const_nhds.add hdiv

/-- The standard Gauss–Kuzmin distribution has unbounded support: for every `M : ℕ`, there exists
`k > M` with `0 < GenContFract.gaussKuzminProb k`. -/
theorem exists_gt_gaussKuzminProb_pos (M : ℕ) :
    ∃ k > M, 0 < GenContFract.gaussKuzminProb k :=
  ⟨M + 1, Nat.lt_succ_self M, GenContFract.gaussKuzminProb_pos (by omega)⟩

/-- Support set of `GenContFract.gaussKuzminProb` is infinite. -/
theorem infinite_support_gaussKuzminProb :
    {k : ℕ | 0 < GenContFract.gaussKuzminProb k}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro M
  obtain ⟨k, hk, hpos⟩ := exists_gt_gaussKuzminProb_pos M
  exact ⟨k, hpos, hk⟩

/-- Lift a nonnegative real sequence with `HasSum f 1` to `ENNReal.ofReal` with `HasSum · 1`. -/
private lemma hasSum_ofReal_one_of_nonneg {f : ℕ → ℝ} (hf0 : ∀ k, 0 ≤ f k)
    (hf1 : HasSum f 1) : HasSum (fun k ↦ ENNReal.ofReal (f k)) 1 := by
  rw [ENNReal.hasSum_iff_tendsto_nat]
  have hsum : ∀ n : ℕ, ∑ k ∈ Finset.range n, ENNReal.ofReal (f k) =
      ENNReal.ofReal (∑ k ∈ Finset.range n, f k) := fun n ↦
    (ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ hf0 k)).symm
  simp_rw [hsum]
  have ht := ENNReal.tendsto_ofReal ((hasSum_iff_tendsto_nat_of_nonneg hf0 1).mp hf1)
  simpa only [ENNReal.ofReal_one] using ht

/-- The standard Gauss–Kuzmin distribution as a Borel probability measure on `ℕ`. -/
noncomputable def gaussKuzminMeasure : Measure ℕ :=
  GenContFract.gaussKuzminPMF.toMeasure

/-- `gaussKuzminMeasure` is a Borel probability measure on `ℕ`. -/
instance instIsProbabilityMeasureGaussKuzminMeasure :
    IsProbabilityMeasure gaussKuzminMeasure :=
  PMF.toMeasure.isProbabilityMeasure GenContFract.gaussKuzminPMF

/-- Singleton evaluation of `gaussKuzminMeasure`. -/
theorem gaussKuzminMeasure_singleton (k : ℕ) :
    gaussKuzminMeasure {k} = ENNReal.ofReal (GenContFract.gaussKuzminProb k) :=
  GenContFract.gaussKuzminPMF.toMeasure_apply_singleton k (measurableSet_singleton k)

/-- Real singleton evaluation of `gaussKuzminMeasure`. -/
theorem gaussKuzminMeasure_real_singleton (k : ℕ) :
    gaussKuzminMeasure.real {k} = GenContFract.gaussKuzminProb k := by
  rw [measureReal_def, gaussKuzminMeasure_singleton,
    ENNReal.toReal_ofReal (GenContFract.gaussKuzminProb_nonneg k)]

/-- Asymptotic Gauss–Kuzmin–Lévy convergence of the `(n + 1)`-th continued-fraction partial
quotient probability under restricted Lebesgue measure on `[0, 1]` to
`GenContFract.gaussKuzminProb k`. -/
theorem tendsto_gaussDigit_prob_gaussKuzminProb {k : ℕ} (hk : 1 ≤ k) :
    Tendsto
      (fun n ↦ (volume.restrict (Icc 0 1)).real
        {y : ℝ | y ∈ Icc 0 1 ∧
          GenContFract.gaussDigit ((GenContFract.gaussMap : ℝ → ℝ)^[n] y) = (k : ℤ)})
      atTop (𝓝 (GenContFract.gaussKuzminProb k)) := by
  rw [GenContFract.gaussKuzminProb_of_pos hk]
  exact GenContFract.tendsto_volume_gaussDigit_iterate hk

/-- Quantitative geometric rate bound for the `(n + 1)`-th continued-fraction partial quotient
probability under restricted Lebesgue measure on `[0, 1]`. -/
theorem abs_volume_gaussDigit_iterate_sub_gaussKuzminProb_le (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    |(volume.restrict (Icc 0 1)).real
          {y : ℝ | y ∈ Icc 0 1 ∧
            GenContFract.gaussDigit ((GenContFract.gaussMap : ℝ → ℝ)^[n] y) = (k : ℤ)} -
        GenContFract.gaussKuzminProb k| ≤
      (23 / 24 : ℝ) ^ n * (Real.log 2 * GenContFract.gaussKuzminProb k) := by
  rw [GenContFract.gaussKuzminProb_of_pos hk]
  have hmul :
      Real.log 2 * (Real.log (1 + 1 / ((k : ℝ) * ((k : ℝ) + 2))) / Real.log 2) =
        Real.log (1 + 1 / ((k : ℝ) * ((k : ℝ) + 2))) := by
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    field_simp
  rw [hmul]
  exact GenContFract.abs_volume_gaussDigit_iterate_sub_le n hk

/-- Quantitative Gauss–Kuzmin–Lévy CDF convergence for the Gauss map iterates in base-2
logarithm form `Real.logb 2 (1 + s)` with Lévy's explicit geometric contraction base `0.7`. -/
theorem abs_volume_preimage_iterate_gaussMap_Iic_sub_logb_le (n : ℕ) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    |(volume.restrict (Icc 0 1)).real ((GenContFract.gaussMap : ℝ → ℝ)^[n] ⁻¹' Iic s) -
        Real.logb 2 (1 + s)| ≤
      (0.7 : ℝ) ^ n * (2 * Real.log 2 * Real.log (1 + s)) :=
  levy_gaussMap_Iic_sub_logb_le n hs

/-- Uniform geometric Gauss–Kuzmin–Lévy CDF error bound with Lévy's explicit base `0.7`:
there exists `C > 0` such that
`|(volume.restrict [0, 1]).real (gaussMap^[n] ⁻¹' (-∞, s]) - log_2 (1 + s)| ≤ C * 0.7 ^ n`
for all `n : ℕ` and `s ∈ [0, 1]`. -/
theorem exists_levy_bound_gaussMap_Iic :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) {s : ℝ}, s ∈ Icc (0 : ℝ) 1 →
      |(volume.restrict (Icc 0 1)).real ((GenContFract.gaussMap : ℝ → ℝ)^[n] ⁻¹' Iic s) -
          Real.logb 2 (1 + s)| ≤
        C * (0.7 : ℝ) ^ n := by
  refine ⟨2 * (Real.log 2) ^ 2, mul_pos two_pos (sq_pos_of_pos (Real.log_pos one_lt_two)),
    fun n s hs ↦ ?_⟩
  have h1 := abs_volume_preimage_iterate_gaussMap_Iic_sub_logb_le n hs
  have hlog : Real.log (1 + s) ≤ Real.log 2 :=
    Real.log_le_log (by linarith [hs.1]) (by linarith [hs.2])
  have hpow : (0 : ℝ) ≤ (0.7 : ℝ) ^ n := by positivity
  calc
    |(volume.restrict (Icc 0 1)).real ((GenContFract.gaussMap : ℝ → ℝ)^[n] ⁻¹' Iic s) -
        Real.logb 2 (1 + s)|
        ≤ (0.7 : ℝ) ^ n * (2 * Real.log 2 * Real.log (1 + s)) := h1
    _ ≤ (0.7 : ℝ) ^ n * (2 * Real.log 2 * Real.log 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog (by positivity)) hpow
    _ = 2 * (Real.log 2) ^ 2 * (0.7 : ℝ) ^ n := by ring

/-- Pointwise Gauss–Kuzmin–Lévy CDF convergence to `Real.logb 2 (1 + s)` on `s ∈ [0, 1]`. -/
theorem tendsto_volume_preimage_iterate_gaussMap_Iic_logb {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    Tendsto
      (fun n ↦ (volume.restrict (Icc 0 1)).real
        ((GenContFract.gaussMap : ℝ → ℝ)^[n] ⁻¹' Iic s))
      atTop (𝓝 (Real.logb 2 (1 + s))) := by
  have hlim :
      Tendsto (fun n : ℕ ↦ (0.7 : ℝ) ^ n * (2 * Real.log 2 * Real.log (1 + s))) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul
        (tendsto_const_nhds (x := 2 * Real.log 2 * Real.log (1 + s)))
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq]
  have hbd := abs_volume_preimage_iterate_gaussMap_Iic_sub_logb_le n hs
  have hN' := hN n hn
  have hlog2_nn : 0 ≤ Real.log 2 := (Real.log_pos one_lt_two).le
  rw [Real.dist_0_eq_abs, abs_of_nonneg (mul_nonneg (by positivity)
    (mul_nonneg (mul_nonneg two_pos.le hlog2_nn) (Real.log_nonneg (by linarith [hs.1]))))] at hN'
  exact hbd.trans_lt hN'

end GaussKuzmin

/-! ### Section 3: Liouville's theorem, Roth's theorem, and finite-part boundedness -/

section DiophantineAndPartialQuotients

private lemma irrational_of_two_le_natDegree_minpoly {a : ℝ}
    (hdeg : 2 ≤ (minpoly ℚ a).natDegree) : Irrational a := by
  rintro ⟨r, rfl⟩
  have h1 : (minpoly ℚ (r : ℝ)).natDegree = 1 :=
    minpoly.natDegree_eq_one_iff.mpr ⟨r, eq_ratCast (algebraMap ℚ ℝ) r⟩
  omega

/-- **Liouville's theorem for irrational real algebraic numbers (`degree ≥ 2`)**: if `a : ℝ` is
algebraic over `ℚ` and `2 ≤ (minpoly ℚ a).natDegree`, then there exists a constant `C > 0` such
that `C / (q : ℝ) ^ (minpoly ℚ a).natDegree < |a - (p : ℝ) / (q : ℝ)|` for all `p : ℤ` and `q : ℕ`
with `1 ≤ q`. Proved directly via Mathlib's elementary
`Liouville.exists_pos_real_of_irrational_root`. -/
theorem liouville_algebraic_gt_div_pow {a : ℝ} (ha : IsAlgebraic ℚ a)
    (hdeg : 2 ≤ (minpoly ℚ a).natDegree) :
    ∃ C > (0 : ℝ), ∀ (p : ℤ) (q : ℕ), 1 ≤ q →
      C / (q : ℝ) ^ (minpoly ℚ a).natDegree < |a - (p : ℝ) / (q : ℝ)| := by
  have hirr : Irrational a := irrational_of_two_le_natDegree_minpoly hdeg
  let P : Polynomial ℚ := minpoly ℚ a
  have hP_ne : P ≠ 0 := minpoly.ne_zero ha.isIntegral
  have hP_root : Polynomial.aeval a P = 0 := minpoly.aeval ℚ a
  let D : ℕ := ∏ i ∈ P.support, (P.coeff i).den
  have hD_pos : 0 < D := Finset.prod_pos fun i _ ↦ (P.coeff i).den_pos
  have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  let f : Polynomial ℤ :=
    ∑ i ∈ P.support, Polynomial.monomial i ((P.coeff i).num * ((D / (P.coeff i).den : ℕ) : ℤ))
  have hf_coeff : ∀ i : ℕ, ((f.coeff i : ℤ) : ℚ) = (D : ℚ) * P.coeff i := by
    intro i
    simp only [f, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply]
    by_cases hi : i ∈ P.support
    · rw [Finset.sum_eq_single i (fun j _ hji ↦ ite_eq_right hji) (fun hi' ↦ absurd hi hi'),
        ite_eq_left rfl]
      have hdvd : (P.coeff i).den ∣ D := Finset.dvd_prod_of_mem _ hi
      have hden_ne : ((P.coeff i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (P.coeff i).den_pos.ne'
      rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div hdvd hden_ne, ← Rat.mul_den_eq_num]
      field_simp [hden_ne]
    · rw [Finset.sum_eq_zero fun j hj ↦ ite_eq_right (fun (hji : j = i) ↦ hi (hji ▸ hj))]
      have hP0 : P.coeff i = 0 := Polynomial.notMem_support_iff.mp hi
      simp [hP0]
  have hf_map : f.map (algebraMap ℤ ℚ) = Polynomial.C (D : ℚ) * P := by
    ext i
    simp [Polynomial.coeff_map, hf_coeff i]
  have hf0 : f ≠ 0 := by
    intro hf0
    have hmul : Polynomial.C (D : ℚ) * P = 0 := by rw [← hf_map, hf0, Polynomial.map_zero]
    rcases mul_eq_zero.mp hmul with hC0 | hP0
    · exact hD_ne (Polynomial.C_eq_zero.mp hC0)
    · exact hP_ne hP0
  have hf_deg : f.natDegree = P.natDegree := by
    rw [← Polynomial.natDegree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int f,
      hf_map, Polynomial.natDegree_C_mul hD_ne]
  have hf_root : Polynomial.eval a (Polynomial.map (algebraMap ℤ ℝ) f) = 0 := by
    have hcomp : algebraMap ℤ ℝ = (algebraMap ℚ ℝ).comp (algebraMap ℤ ℚ) := by ext; simp
    rw [hcomp, ← Polynomial.map_map, hf_map, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map]
    change (algebraMap ℚ ℝ (D : ℚ)) * Polynomial.aeval a P = 0
    rw [hP_root, mul_zero]
  obtain ⟨A, hA, hliouv⟩ := Liouville.exists_pos_real_of_irrational_root hirr hf0 hf_root
  refine ⟨1 / (2 * A), by positivity, fun p q hq ↦ ?_⟩
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have h1 := hliouv p (q - 1)
  have hq_eq : ((q - 1 : ℕ) : ℝ) + 1 = (q : ℝ) := by
    have : (q - 1) + 1 = q := Nat.sub_add_cancel hq
    exact_mod_cast this
  rw [hq_eq, hf_deg] at h1
  have hlow : (1 / A) / (q : ℝ) ^ P.natDegree ≤ |a - (p : ℝ) / (q : ℝ)| := by
    rw [div_le_iff₀ (pow_pos hq_pos _)]
    have h1' : 1 ≤ ((q : ℝ) ^ P.natDegree * |a - (p : ℝ) / (q : ℝ)|) * A := by linarith
    calc
      1 / A = 1 * A⁻¹ := by rw [one_div, one_mul]
      _ ≤ ((q : ℝ) ^ P.natDegree * |a - (p : ℝ) / (q : ℝ)|) * A * A⁻¹ :=
          mul_le_mul_of_nonneg_right h1' (inv_nonneg.mpr hA.le)
      _ = |a - (p : ℝ) / (q : ℝ)| * (q : ℝ) ^ P.natDegree := by
          field_simp [hA.ne']
  have hlt : (1 / (2 * A)) / (q : ℝ) ^ P.natDegree < (1 / A) / (q : ℝ) ^ P.natDegree := by
    refine div_lt_div_of_pos_right ?_ (pow_pos hq_pos _)
    rw [one_div_lt_one_div (by positivity) hA]
    linarith
  exact hlt.trans_le hlow

/-- **Liouville upper bound on continued-fraction partial quotients**: if `a : ℝ` is algebraic
over `ℚ` of degree `d = (minpoly ℚ a).natDegree ≥ 2` and `C > 0` satisfies the Liouville lower
bound `C / q ^ d < |a - p / q|` for all `p : ℤ`, `q ≥ 1`, then for every `k : ℕ`,
`(a.partialQuotient k : ℝ) < (1 / C) * ((a.convergent k).den : ℝ) ^ (d - 2)`. -/
theorem partialQuotient_lt_of_liouville {a : ℝ} (hdeg : 2 ≤ (minpoly ℚ a).natDegree)
    {C : ℝ} (hC : 0 < C)
    (hliouv : ∀ (p : ℤ) (q : ℕ), 1 ≤ q →
      C / (q : ℝ) ^ (minpoly ℚ a).natDegree < |a - (p : ℝ) / (q : ℝ)|)
    (k : ℕ) :
    (a.partialQuotient k : ℝ) <
      (1 / C) * ((a.convergent k).den : ℝ) ^ ((minpoly ℚ a).natDegree - 2) := by
  have hirr : Irrational a := irrational_of_two_le_natDegree_minpoly hdeg
  set d := (minpoly ℚ a).natDegree
  set q := (a.convergent k).den
  set p := (a.convergent k).num
  have hq_pos_nat : 1 ≤ q := (a.convergent k).pos
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq_pos_nat
  have ha_pos : (0 : ℝ) < a.partialQuotient k :=
    Nat.cast_pos.mpr (hirr.one_le_partialQuotient k)
  have hlow : C / (q : ℝ) ^ d < |a - (a.convergent k : ℝ)| := by
    simpa only [Rat.cast_def] using hliouv p q hq_pos_nat
  have hupp := hirr.abs_sub_convergent_le_one_div_partialQuotient_mul_sq k
  have hcmp : C / (q : ℝ) ^ d < 1 / ((a.partialQuotient k : ℝ) * (q : ℝ) ^ 2) :=
    hlow.trans_le hupp
  rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul] at hcmp
  have hd_split : d = (d - 2) + 2 := by omega
  have hq_pow : (q : ℝ) ^ d = (q : ℝ) ^ (d - 2) * (q : ℝ) ^ 2 := by
    conv_lhs => rw [hd_split, pow_add]
  rw [hq_pow] at hcmp
  have hcmp2 : C * (a.partialQuotient k : ℝ) < (q : ℝ) ^ (d - 2) := by
    have hmul : (C * (a.partialQuotient k : ℝ)) * (q : ℝ) ^ 2 <
        (q : ℝ) ^ (d - 2) * (q : ℝ) ^ 2 := by
      linarith [hcmp]
    exact lt_of_mul_lt_mul_right hmul (by positivity)
  calc (a.partialQuotient k : ℝ)
      < (q : ℝ) ^ (d - 2) / C := (lt_div_iff₀' hC).mpr hcmp2
    _ = (1 / C) * (q : ℝ) ^ (d - 2) := by ring

/-- **Finite-part boundedness of continued-fraction partial quotients via Liouville's theorem**:
for any algebraic real number `a` of degree `d ≥ 2`, any finite prefix `k ≤ N` of its partial
quotients is bounded in terms of the Liouville constant `C` and `(a.convergent N).den`. -/
theorem partialQuotient_lt_on_prefix_of_liouville {a : ℝ} (ha : IsAlgebraic ℚ a)
    (hdeg : 2 ≤ (minpoly ℚ a).natDegree) (N : ℕ) :
    ∃ C > (0 : ℝ), ∀ k ≤ N,
      (a.partialQuotient k : ℝ) <
        (1 / C) * ((a.convergent N).den : ℝ) ^ ((minpoly ℚ a).natDegree - 2) := by
  obtain ⟨C, hC, hliouv⟩ := liouville_algebraic_gt_div_pow ha hdeg
  refine ⟨C, hC, fun k hkN ↦ ?_⟩
  have h1 := partialQuotient_lt_of_liouville hdeg hC hliouv k
  have hden : (a.convergent k).den ≤ (a.convergent N).den :=
    Real.monotone_den_convergent a hkN
  have hpow : ((a.convergent k).den : ℝ) ^ ((minpoly ℚ a).natDegree - 2) ≤
      ((a.convergent N).den : ℝ) ^ ((minpoly ℚ a).natDegree - 2) :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hden) _
  exact h1.trans_le (mul_le_mul_of_nonneg_left hpow (one_div_nonneg.mpr hC.le))

/-- **Roth's theorem partial-quotient growth bound**: for any algebraic irrational `a : ℝ` and
every `ε > 0`, there exists `C > 0` such that `(a.partialQuotient k : ℝ) ≤ C * q_k ^ ε` for all
`k : ℕ`. -/
theorem partialQuotient_le_of_roth {a : ℝ} (ha : IsAlgebraic ℚ a) (ha_irr : Irrational a)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ k : ℕ,
      (a.partialQuotient k : ℝ) ≤ C * ((a.convergent k).den : ℝ) ^ ε := by
  obtain ⟨c, hc, hroth⟩ := ha.exists_pos_mul_rpow_neg_le_abs_sub_div ha_irr hε
  refine ⟨1 / c, one_div_pos.mpr hc, fun k ↦ ?_⟩
  set q := (a.convergent k).den
  set p := (a.convergent k).num
  have hq_pos_nat : 0 < q := (a.convergent k).pos
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq_pos_nat
  have ha_pos : (0 : ℝ) < a.partialQuotient k :=
    Nat.cast_pos.mpr (ha_irr.one_le_partialQuotient k)
  have hlow : c * (q : ℝ) ^ (-(2 + ε)) ≤ |a - (a.convergent k : ℝ)| := by
    simpa only [Rat.cast_def] using hroth p q hq_pos_nat
  have hupp := ha_irr.abs_sub_convergent_le_one_div_partialQuotient_mul_sq k
  have hcmp := hlow.trans hupp
  have hpow_eq : (q : ℝ) ^ (-(2 + ε)) = ((q : ℝ) ^ 2 * (q : ℝ) ^ ε)⁻¹ := by
    rw [Real.rpow_neg hq_pos.le, Real.rpow_add hq_pos, Real.rpow_two]
  have h1 : c / ((q : ℝ) ^ 2 * (q : ℝ) ^ ε) ≤
      1 / ((a.partialQuotient k : ℝ) * (q : ℝ) ^ 2) := by
    rw [div_eq_mul_inv, ← hpow_eq]
    exact hcmp
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul] at h1
  have h2 : (a.partialQuotient k : ℝ) * (q : ℝ) ^ 2 ≤ ((q : ℝ) ^ 2 * (q : ℝ) ^ ε) / c :=
    (le_div_iff₀' hc).mpr h1
  have h3 : ((q : ℝ) ^ 2 * (q : ℝ) ^ ε) / c = (1 / c * (q : ℝ) ^ ε) * (q : ℝ) ^ 2 := by ring
  rw [h3] at h2
  exact le_of_mul_le_mul_right h2 (by positivity)

/-- Concrete algebraic witness `∛2 = (2 : ℝ) ^ ((1 : ℝ) / 3)` is algebraic over `ℚ`. -/
theorem isAlgebraic_cubeRootTwo : IsAlgebraic ℚ ((2 : ℝ) ^ ((1 : ℝ) / 3)) := by
  refine ⟨Polynomial.X ^ 3 - Polynomial.C 2,
    Polynomial.X_pow_sub_C_ne_zero (by norm_num) 2, ?_⟩
  have hpow : ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, eq_ratCast,
    Rat.cast_ofNat]
  rw [hpow, sub_self]

/-- Concrete algebraic witness `∛2 = (2 : ℝ) ^ ((1 : ℝ) / 3)` has minimal polynomial
`X ^ 3 - C 2` of degree `3 > 2`, and hence satisfies all algebraic degree `> 2` hypotheses. -/
theorem natDegree_minpoly_cubeRootTwo :
    (minpoly ℚ ((2 : ℝ) ^ ((1 : ℝ) / 3))).natDegree = 3 := by
  let fZ : Polynomial ℤ := Polynomial.X ^ 3 - Polynomial.C 2
  have hfZ_monic : fZ.Monic := Polynomial.monic_X_pow_sub_C 2 (by norm_num)
  have hfZ_deg : fZ.natDegree = 3 := Polynomial.natDegree_X_pow_sub_C (R := ℤ) (n := 3) (a := 2)
  have hfZ_prim : fZ.IsPrimitive := hfZ_monic.isPrimitive
  let P : Ideal ℤ := Ideal.span {(2 : ℤ)}
  have hP_prime : P.IsPrime :=
    (Ideal.span_singleton_prime (by norm_num)).mpr Int.prime_two
  have hP_ne_top : P ≠ ⊤ := hP_prime.ne_top
  have hmem : ∀ {n : ℕ}, n < fZ.natDegree → fZ.coeff n ∈ P := by
    intro n hn
    rw [hfZ_deg] at hn
    interval_cases n <;> simp [fZ, P]
  have hnotMem : fZ.coeff 0 ∉ P ^ 2 := by
    rw [show fZ.coeff 0 = (-2 : ℤ) by simp [fZ], Ideal.span_singleton_pow,
      Ideal.mem_span_singleton]
    norm_num
  have hfZ_eis : fZ.IsEisensteinAt P :=
    hfZ_monic.isEisensteinAt_of_mem_of_notMem hP_ne_top hmem hnotMem
  have hfZ_irr : Irreducible fZ :=
    hfZ_eis.irreducible hP_prime hfZ_prim (by rw [hfZ_deg]; norm_num)
  have hfQ_eq : fZ.map (Int.castRingHom ℚ) = Polynomial.X ^ 3 - (2 : Polynomial ℚ) := by
    simp [fZ]
  have hfQ_irr : Irreducible (Polynomial.X ^ 3 - (2 : Polynomial ℚ)) := by
    rw [← hfQ_eq]
    exact (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hfZ_prim).mp hfZ_irr
  have hfQ_monic : (Polynomial.X ^ 3 - (2 : Polynomial ℚ)).Monic := by
    rw [← map_ofNat (Polynomial.C : ℚ →+* Polynomial ℚ) 2]
    exact Polynomial.monic_X_pow_sub_C (2 : ℚ) (by norm_num)
  have hfQ_root : Polynomial.aeval ((2 : ℝ) ^ ((1 : ℝ) / 3))
      (Polynomial.X ^ 3 - (2 : Polynomial ℚ)) = 0 := by
    have hpow : ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    simp only [map_sub, map_pow, Polynomial.aeval_X, map_ofNat]
    rw [hpow, sub_self]
  have hmin : minpoly ℚ ((2 : ℝ) ^ ((1 : ℝ) / 3)) = Polynomial.X ^ 3 - (2 : Polynomial ℚ) :=
    (minpoly.eq_of_irreducible_of_monic hfQ_irr hfQ_root hfQ_monic).symm
  rw [hmin, ← map_ofNat (Polynomial.C : ℚ →+* Polynomial ℚ) 2, Polynomial.natDegree_X_pow_sub_C]

private lemma irrational_cubeRootTwo : Irrational ((2 : ℝ) ^ ((1 : ℝ) / 3)) :=
  irrational_of_two_le_natDegree_minpoly (by rw [natDegree_minpoly_cubeRootTwo]; norm_num)

end DiophantineAndPartialQuotients

/-! ### Section 3: Truncated Gauss–Kuzmin distribution -/

section TruncatedGaussKuzmin

/-- Maximum of the first `N` continued-fraction partial quotients `a.partialQuotient j` for
`j < N`. -/
noncomputable def maxPartialQuotient (a : ℝ) (N : ℕ) : ℕ :=
  (Finset.range N).sup a.partialQuotient

/-- Definitional unfolding of `maxPartialQuotient`. -/
theorem maxPartialQuotient_def (a : ℝ) (N : ℕ) :
    maxPartialQuotient a N = (Finset.range N).sup a.partialQuotient := by
  rfl

/-- Every partial quotient with index `k < N` is bounded above by `maxPartialQuotient a N`. -/
theorem partialQuotient_le_maxPartialQuotient {a : ℝ} {k N : ℕ} (hk : k < N) :
    a.partialQuotient k ≤ maxPartialQuotient a N :=
  Finset.le_sup (Finset.mem_range.mpr hk)

/-- For irrational `a` and `1 ≤ N`, `1 ≤ maxPartialQuotient a N`. -/
theorem one_le_maxPartialQuotient {a : ℝ} (ha : Irrational a) {N : ℕ} (hN : 1 ≤ N) :
    1 ≤ maxPartialQuotient a N :=
  (ha.one_le_partialQuotient 0).trans (partialQuotient_le_maxPartialQuotient (by omega))

/-- Normalizing constant `1 - Real.logb 2 ((2 + maxn) / (1 + maxn))` of the truncated
Gauss–Kuzmin distribution at truncation threshold `maxn`. -/
noncomputable def truncGaussKuzminNorm (maxn : ℕ) : ℝ :=
  1 - Real.logb 2 ((2 + (maxn : ℝ)) / (1 + (maxn : ℝ)))

/-- Definitional unfolding of `truncGaussKuzminNorm`. -/
theorem truncGaussKuzminNorm_def (maxn : ℕ) :
    truncGaussKuzminNorm maxn = 1 - Real.logb 2 ((2 + (maxn : ℝ)) / (1 + (maxn : ℝ))) := by
  rfl

/-- At `maxn = 0`, `truncGaussKuzminNorm 0 = 0`. -/
@[simp, grind =]
theorem truncGaussKuzminNorm_zero : truncGaussKuzminNorm 0 = 0 := by
  simp [truncGaussKuzminNorm_def]

/-- Equivalence
`truncGaussKuzminNorm maxn = ∑ k ∈ Finset.Icc 1 maxn, GenContFract.gaussKuzminProb k`. -/
theorem truncGaussKuzminNorm_eq_sum (maxn : ℕ) :
    truncGaussKuzminNorm maxn = ∑ k ∈ Finset.Icc 1 maxn, GenContFract.gaussKuzminProb k := by
  rw [GenContFract.sum_Icc_gaussKuzminProb_eq_logb, truncGaussKuzminNorm_def]
  simp only [add_comm]

/-- For `1 ≤ maxn`, `0 < truncGaussKuzminNorm maxn < 1`. -/
theorem truncGaussKuzminNorm_pos_and_lt_one {maxn : ℕ} (hmax : 1 ≤ maxn) :
    0 < truncGaussKuzminNorm maxn ∧ truncGaussKuzminNorm maxn < 1 := by
  have h1 : (1 : ℝ) ≤ (maxn : ℝ) := by exact_mod_cast hmax
  have hden_pos : 0 < 1 + (maxn : ℝ) := by positivity
  have hgt1 : 1 < (2 + (maxn : ℝ)) / (1 + (maxn : ℝ)) := by
    rw [one_lt_div hden_pos]
    linarith
  have hlt2 : (2 + (maxn : ℝ)) / (1 + (maxn : ℝ)) < 2 := by
    rw [div_lt_iff₀ hden_pos]
    linarith
  have hlog_pos : 0 < Real.logb 2 ((2 + (maxn : ℝ)) / (1 + (maxn : ℝ))) :=
    Real.logb_pos one_lt_two hgt1
  have hlog_lt : Real.logb 2 ((2 + (maxn : ℝ)) / (1 + (maxn : ℝ))) < 1 := by
    calc Real.logb 2 ((2 + (maxn : ℝ)) / (1 + (maxn : ℝ)))
        < Real.logb 2 2 := Real.logb_lt_logb one_lt_two (by positivity) hlt2
      _ = 1 := Real.logb_self_eq_one one_lt_two
  rw [truncGaussKuzminNorm_def]
  exact ⟨by linarith, by linarith⟩

/-- For `1 ≤ maxn`, `0 < truncGaussKuzminNorm maxn`. -/
theorem truncGaussKuzminNorm_pos {maxn : ℕ} (hmax : 1 ≤ maxn) :
    0 < truncGaussKuzminNorm maxn :=
  (truncGaussKuzminNorm_pos_and_lt_one hmax).1

/-- For `1 ≤ maxn`, `truncGaussKuzminNorm maxn < 1`. -/
theorem truncGaussKuzminNorm_lt_one {maxn : ℕ} (hmax : 1 ≤ maxn) :
    truncGaussKuzminNorm maxn < 1 :=
  (truncGaussKuzminNorm_pos_and_lt_one hmax).2

/-- The truncated Gauss–Kuzmin distribution at threshold `maxn : ℕ`: equal to
`GenContFract.gaussKuzminProb k / (1 - Real.logb 2 ((2 + maxn) / (1 + maxn)))` for `1 ≤ k ≤ maxn`
(with `1 ≤ maxn`), and `0` otherwise. -/
noncomputable def truncGaussKuzminProb (maxn k : ℕ) : ℝ :=
  if 1 ≤ maxn ∧ 1 ≤ k ∧ k ≤ maxn then
    GenContFract.gaussKuzminProb k / (1 - Real.logb 2 ((2 + (maxn : ℝ)) / (1 + (maxn : ℝ))))
  else 0

/-- Definitional unfolding of `truncGaussKuzminProb`. -/
theorem truncGaussKuzminProb_def (maxn k : ℕ) :
    truncGaussKuzminProb maxn k =
      if 1 ≤ maxn ∧ 1 ≤ k ∧ k ≤ maxn then
        GenContFract.gaussKuzminProb k / (1 - Real.logb 2 ((2 + (maxn : ℝ)) / (1 + (maxn : ℝ))))
      else 0 := by
  rfl

/-- At `maxn = 0`, `truncGaussKuzminProb 0 k = 0`. -/
@[simp, grind =]
theorem truncGaussKuzminProb_zero_left (k : ℕ) : truncGaussKuzminProb 0 k = 0 := by
  simp [truncGaussKuzminProb_def]

/-- At `k = 0`, `truncGaussKuzminProb maxn 0 = 0`. -/
@[simp, grind =]
theorem truncGaussKuzminProb_zero_right (maxn : ℕ) : truncGaussKuzminProb maxn 0 = 0 := by
  simp [truncGaussKuzminProb_def]

/-- Outside `1 ≤ k ≤ maxn`, `truncGaussKuzminProb maxn k = 0`. -/
theorem truncGaussKuzminProb_eq_zero_of_not_mem {maxn k : ℕ}
    (hk : ¬(1 ≤ maxn ∧ 1 ≤ k ∧ k ≤ maxn)) :
    truncGaussKuzminProb maxn k = 0 := by
  rw [truncGaussKuzminProb_def, ite_eq_right hk]

/-- On `1 ≤ maxn` and `1 ≤ k ≤ maxn`, formula in terms of `truncGaussKuzminNorm maxn`. -/
theorem truncGaussKuzminProb_of_mem {maxn k : ℕ} (hmax : 1 ≤ maxn) (hk1 : 1 ≤ k)
    (hk2 : k ≤ maxn) :
    truncGaussKuzminProb maxn k = GenContFract.gaussKuzminProb k / truncGaussKuzminNorm maxn := by
  rw [truncGaussKuzminProb_def, ite_eq_left ⟨hmax, hk1, hk2⟩, truncGaussKuzminNorm_def]

/-- Nonnegativity of `truncGaussKuzminProb maxn k` for all `maxn, k : ℕ`. -/
theorem truncGaussKuzminProb_nonneg (maxn k : ℕ) : 0 ≤ truncGaussKuzminProb maxn k := by
  rw [truncGaussKuzminProb_def]
  split_ifs with h
  · exact div_nonneg (GenContFract.gaussKuzminProb_nonneg k) (truncGaussKuzminNorm_pos h.1).le
  · exact le_rfl

/-- Support characterization: `0 < truncGaussKuzminProb maxn k ↔ 1 ≤ maxn ∧ 1 ≤ k ∧ k ≤ maxn`. -/
theorem truncGaussKuzminProb_pos_iff {maxn k : ℕ} :
    0 < truncGaussKuzminProb maxn k ↔ 1 ≤ maxn ∧ 1 ≤ k ∧ k ≤ maxn := by
  refine ⟨fun h ↦ ?_, fun ⟨hmax, hk1, hk2⟩ ↦ ?_⟩
  · by_contra hnot
    rw [truncGaussKuzminProb_eq_zero_of_not_mem hnot] at h
    exact lt_irrefl 0 h
  · rw [truncGaussKuzminProb_of_mem hmax hk1 hk2]
    exact div_pos (GenContFract.gaussKuzminProb_pos hk1) (truncGaussKuzminNorm_pos hmax)

/-- Exact normalization over `Finset.Icc 1 maxn` for `1 ≤ maxn`. -/
theorem sum_Icc_truncGaussKuzminProb {maxn : ℕ} (hmax : 1 ≤ maxn) :
    ∑ k ∈ Finset.Icc 1 maxn, truncGaussKuzminProb maxn k = 1 := by
  have hcongr :
      ∑ k ∈ Finset.Icc 1 maxn, truncGaussKuzminProb maxn k =
        ∑ k ∈ Finset.Icc 1 maxn, GenContFract.gaussKuzminProb k / truncGaussKuzminNorm maxn := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    exact truncGaussKuzminProb_of_mem hmax hk.1 hk.2
  rw [hcongr, ← Finset.sum_div, ← truncGaussKuzminNorm_eq_sum,
    div_self (truncGaussKuzminNorm_pos hmax).ne']

/-- Full `ℕ`-sum normalization `HasSum (truncGaussKuzminProb maxn) 1` for `1 ≤ maxn`. -/
theorem hasSum_truncGaussKuzminProb {maxn : ℕ} (hmax : 1 ≤ maxn) :
    HasSum (truncGaussKuzminProb maxn) 1 := by
  rw [← sum_Icc_truncGaussKuzminProb hmax]
  refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  exact truncGaussKuzminProb_eq_zero_of_not_mem (fun h ↦ hk ⟨h.2.1, h.2.2⟩)

/-- `tsum` normalization of `truncGaussKuzminProb maxn` for `1 ≤ maxn`. -/
theorem tsum_truncGaussKuzminProb {maxn : ℕ} (hmax : 1 ≤ maxn) :
    ∑' k : ℕ, truncGaussKuzminProb maxn k = 1 :=
  (hasSum_truncGaussKuzminProb hmax).tsum_eq

/-- `Summable` for `truncGaussKuzminProb maxn`. -/
theorem summable_truncGaussKuzminProb (maxn : ℕ) : Summable (truncGaussKuzminProb maxn) := by
  rcases Nat.eq_zero_or_pos maxn with rfl | hmax
  · have hzero : truncGaussKuzminProb 0 = 0 := funext truncGaussKuzminProb_zero_left
    rw [hzero]
    exact summable_zero
  · exact (hasSum_truncGaussKuzminProb hmax).summable

/-- Packaging `truncGaussKuzminProb maxn` as a `PMF ℕ` for `1 ≤ maxn`. -/
noncomputable def truncGaussKuzminPMF (maxn : ℕ) (hmax : 1 ≤ maxn) : PMF ℕ :=
  ⟨fun k ↦ ENNReal.ofReal (truncGaussKuzminProb maxn k),
    hasSum_ofReal_one_of_nonneg (truncGaussKuzminProb_nonneg maxn)
      (hasSum_truncGaussKuzminProb hmax)⟩

/-- Definitional evaluation of `truncGaussKuzminPMF`. -/
@[simp, grind =]
theorem truncGaussKuzminPMF_apply (maxn : ℕ) (hmax : 1 ≤ maxn) (k : ℕ) :
    truncGaussKuzminPMF maxn hmax k = ENNReal.ofReal (truncGaussKuzminProb maxn k) := by
  rfl

/-- Real-valued evaluation of `truncGaussKuzminPMF`. -/
@[grind =]
theorem toReal_truncGaussKuzminPMF (maxn : ℕ) (hmax : 1 ≤ maxn) (k : ℕ) :
    (truncGaussKuzminPMF maxn hmax k).toReal = truncGaussKuzminProb maxn k :=
  ENNReal.toReal_ofReal (truncGaussKuzminProb_nonneg maxn k)

/-- Strict dominance on `{1, ..., maxn}`: redistributing tail mass strictly increases each
probability within the truncation interval
(`GenContFract.gaussKuzminProb k < truncGaussKuzminProb maxn k`). -/
theorem gaussKuzminProb_lt_truncGaussKuzminProb {maxn k : ℕ} (hmax : 1 ≤ maxn) (hk1 : 1 ≤ k)
    (hk2 : k ≤ maxn) :
    GenContFract.gaussKuzminProb k < truncGaussKuzminProb maxn k := by
  rw [truncGaussKuzminProb_of_mem hmax hk1 hk2]
  exact (lt_div_iff₀ (truncGaussKuzminNorm_pos hmax)).mpr
    (mul_lt_of_lt_one_right (GenContFract.gaussKuzminProb_pos hk1)
      (truncGaussKuzminNorm_lt_one hmax))

/-- As `maxn → ∞`, `truncGaussKuzminNorm maxn → 1`. -/
private lemma tendsto_truncGaussKuzminNorm :
    Tendsto truncGaussKuzminNorm atTop (𝓝 1) := by
  have hlog :
      Tendsto (fun M : ℕ ↦ Real.logb 2 ((2 + (M : ℝ)) / (1 + (M : ℝ)))) atTop (𝓝 0) := by
    have hcont : ContinuousAt (fun x : ℝ ↦ Real.log x / Real.log 2) 1 :=
      (Real.continuousAt_log one_ne_zero).div_const _
    have hlim := hcont.tendsto.comp tendsto_add_two_div_add_one
    simpa [Real.logb, Function.comp_def] using hlim
  change Tendsto (fun M : ℕ ↦ 1 - Real.logb 2 ((2 + (M : ℝ)) / (1 + (M : ℝ)))) atTop (𝓝 1)
  simpa using tendsto_const_nhds.sub hlog

/-- Pointwise convergence: as `maxn → ∞`,
`truncGaussKuzminProb maxn k → GenContFract.gaussKuzminProb k` for every `k : ℕ`. -/
theorem tendsto_truncGaussKuzminProb (k : ℕ) :
    Tendsto (fun maxn ↦ truncGaussKuzminProb maxn k) atTop
      (𝓝 (GenContFract.gaussKuzminProb k)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hev : ∀ᶠ maxn : ℕ in atTop,
        truncGaussKuzminProb maxn k =
          GenContFract.gaussKuzminProb k / truncGaussKuzminNorm maxn := by
      rw [eventually_atTop]
      refine ⟨max 1 k, fun maxn hm ↦ ?_⟩
      exact truncGaussKuzminProb_of_mem (le_trans (le_max_left 1 k) hm) hk
        (le_trans (le_max_right 1 k) hm)
    refine Tendsto.congr' (EventuallyEq.symm hev) ?_
    have hmul :
        Tendsto (fun maxn ↦ GenContFract.gaussKuzminProb k * (truncGaussKuzminNorm maxn)⁻¹) atTop
          (𝓝 (GenContFract.gaussKuzminProb k * (1 : ℝ)⁻¹)) :=
      (tendsto_truncGaussKuzminNorm.inv₀ one_ne_zero).const_mul (GenContFract.gaussKuzminProb k)
    simpa [div_eq_mul_inv] using hmul

/-- Exact `L¹` / total-variation distance between `truncGaussKuzminProb maxn` and
`GenContFract.gaussKuzminProb`: for `1 ≤ maxn`, it equals `2 * (1 - truncGaussKuzminNorm maxn)`. -/
theorem tsum_abs_truncGaussKuzminProb_sub {maxn : ℕ} (hmax : 1 ≤ maxn) :
    (∑' k : ℕ, |truncGaussKuzminProb maxn k - GenContFract.gaussKuzminProb k|) =
      2 * (1 - truncGaussKuzminNorm maxn) := by
  let f : ℕ → ℝ := fun k ↦ |truncGaussKuzminProb maxn k - GenContFract.gaussKuzminProb k|
  have hbound : ∀ k : ℕ, ‖f k‖ ≤
      truncGaussKuzminProb maxn k + GenContFract.gaussKuzminProb k := fun k ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
    calc |truncGaussKuzminProb maxn k - GenContFract.gaussKuzminProb k|
        ≤ |truncGaussKuzminProb maxn k| + |GenContFract.gaussKuzminProb k| := abs_sub _ _
      _ = truncGaussKuzminProb maxn k + GenContFract.gaussKuzminProb k := by
          rw [abs_of_nonneg (truncGaussKuzminProb_nonneg maxn k),
            abs_of_nonneg (GenContFract.gaussKuzminProb_nonneg k)]
  have hsum_f : Summable f :=
    Summable.of_norm_bounded
      ((summable_truncGaussKuzminProb maxn).add GenContFract.summable_gaussKuzminProb) hbound
  let S : Finset ℕ := Finset.Icc 1 maxn
  have hsplit := hsum_f.sum_add_tsum_compl (s := S)
  have hS_sum : ∑ k ∈ S, f k = 1 - truncGaussKuzminNorm maxn := by
    have hcongr : ∑ k ∈ S, f k =
        ∑ k ∈ S, (truncGaussKuzminProb maxn k - GenContFract.gaussKuzminProb k) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      exact abs_of_nonneg
        (sub_nonneg.mpr (gaussKuzminProb_lt_truncGaussKuzminProb hmax hk.1 hk.2).le)
    rw [hcongr, Finset.sum_sub_distrib, sum_Icc_truncGaussKuzminProb hmax,
      ← truncGaussKuzminNorm_eq_sum]
  have hcompl_eq : (fun x : ↥(Sᶜ : Set ℕ) ↦ f x) =
      fun x : ↥(Sᶜ : Set ℕ) ↦ GenContFract.gaussKuzminProb x := by
    ext x
    have hx : ¬(1 ≤ maxn ∧ 1 ≤ (x : ℕ) ∧ (x : ℕ) ≤ maxn) := by
      intro ⟨_, h1, h2⟩
      exact x.2 (Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨h1, h2⟩))
    simp only [f, truncGaussKuzminProb_eq_zero_of_not_mem hx, zero_sub, abs_neg,
      abs_of_nonneg (GenContFract.gaussKuzminProb_nonneg _)]
  have hgauss_split := GenContFract.summable_gaussKuzminProb.sum_add_tsum_compl (s := S)
  rw [GenContFract.tsum_gaussKuzminProb, ← truncGaussKuzminNorm_eq_sum] at hgauss_split
  have hcompl_sum : (∑' x : ↥(Sᶜ : Set ℕ), f x) = 1 - truncGaussKuzminNorm maxn := by
    rw [hcompl_eq]
    linarith [hgauss_split]
  rw [← hsplit, hS_sum, hcompl_sum]
  ring

/-- `L¹` / total-variation convergence of `truncGaussKuzminProb maxn` to
`GenContFract.gaussKuzminProb` as `maxn → ∞`. -/
theorem tendsto_tsum_abs_truncGaussKuzminProb_sub :
    Tendsto
      (fun maxn : ℕ ↦ ∑' k : ℕ, |truncGaussKuzminProb maxn k - GenContFract.gaussKuzminProb k|)
      atTop (𝓝 0) := by
  have hev : ∀ᶠ maxn : ℕ in atTop,
      (∑' k : ℕ, |truncGaussKuzminProb maxn k - GenContFract.gaussKuzminProb k|) =
        2 * (1 - truncGaussKuzminNorm maxn) := by
    rw [eventually_atTop]
    exact ⟨1, fun maxn hmax ↦ tsum_abs_truncGaussKuzminProb_sub hmax⟩
  refine Tendsto.congr' (EventuallyEq.symm hev) ?_
  have hlim :
      Tendsto (fun maxn : ℕ ↦ 2 * (1 - truncGaussKuzminNorm maxn)) atTop (𝓝 (2 * (1 - 1))) :=
    (tendsto_const_nhds.sub tendsto_truncGaussKuzminNorm).const_mul 2
  simpa using hlim

end TruncatedGaussKuzmin

/-! ### Section 4: Base-2 Kullback–Leibler divergence and goodness-of-fit comparison -/

section KullbackLeibler

/-- Discrete base-2 Kullback–Leibler divergence `∑' x : ℕ, P x * log_2 (P x / Q x)`, with the
standard `0 * log(0 / Q x) = 0` convention at `P x = 0`. -/
noncomputable def discreteKLD (P Q : ℕ → ℝ) : ℝ :=
  ∑' x : ℕ, if P x = 0 then 0 else P x * Real.logb 2 (P x / Q x)

/-- Definitional unfolding of `discreteKLD`. -/
theorem discreteKLD_def (P Q : ℕ → ℝ) :
    discreteKLD P Q = ∑' x : ℕ, if P x = 0 then 0 else P x * Real.logb 2 (P x / Q x) := by
  rfl

/-- Reflexivity: `discreteKLD P P = 0` for any `P : ℕ → ℝ`. -/
@[simp, grind =]
theorem discreteKLD_self (P : ℕ → ℝ) : discreteKLD P P = 0 := by
  rw [discreteKLD_def]
  have hzero : ∀ x : ℕ, (if P x = 0 then 0 else P x * Real.logb 2 (P x / P x)) = 0 := by
    intro x
    split_ifs with h
    · rfl
    · simp [div_self h]
  simp [hzero]

/-- Finite-support reduction: if `P x = 0` outside a finite set `S : Finset ℕ`, then
`discreteKLD P Q` equals the finite sum over `S`. -/
theorem discreteKLD_eq_sum (P Q : ℕ → ℝ) (S : Finset ℕ) (hS : ∀ x ∉ S, P x = 0) :
    discreteKLD P Q = ∑ x ∈ S, if P x = 0 then 0 else P x * Real.logb 2 (P x / Q x) := by
  rw [discreteKLD_def]
  refine tsum_eq_sum fun x hx ↦ ?_
  rw [ite_eq_left (hS x hx)]

/-- Bridge to Mathlib's `InformationTheory.klDiv` on `PMF.toMeasure` over `ℕ`: if
`P.toMeasure ≪ Q.toMeasure` and the base-2 log-ratio sequence is summable, then
`klDiv P.toMeasure Q.toMeasure = ENNReal.ofReal (Real.log 2 * discreteKLD P Q)`. -/
theorem klDiv_pmf_eq_ofReal_log_two_mul_discreteKLD (P Q : PMF ℕ)
    (h_ac : P.toMeasure ≪ Q.toMeasure)
    (h_sum : Summable (fun k : ℕ ↦
      if (P k).toReal = 0 then 0
      else (P k).toReal * Real.logb 2 ((P k).toReal / (Q k).toReal))) :
    InformationTheory.klDiv P.toMeasure Q.toMeasure =
      ENNReal.ofReal (Real.log 2 * discreteKLD (fun k ↦ (P k).toReal) (fun k ↦ (Q k).toReal)) := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hterm : ∀ k : ℕ,
      (P k).toReal * llr P.toMeasure Q.toMeasure k =
        Real.log 2 * (if (P k).toReal = 0 then 0 else
          (P k).toReal * Real.logb 2 ((P k).toReal / (Q k).toReal)) := by
    intro k
    by_cases hP : (P k).toReal = 0
    · simp [hP]
    · rw [ite_eq_right hP]
      have hPk_ne : P k ≠ 0 := by
        intro h0
        apply hP
        simp [h0]
      have hPm_ne : P.toMeasure {k} ≠ 0 := by
        rwa [P.toMeasure_apply_singleton k (measurableSet_singleton k)]
      have hQm_ne : Q.toMeasure {k} ≠ 0 := fun hQ0 ↦ hPm_ne (h_ac hQ0)
      have hQm_top : Q.toMeasure {k} ≠ ∞ :=
        measure_ne_top Q.toMeasure {k}
      rw [MeasureTheory.Measure.llr_eq_log_real_div_real_singleton P.toMeasure Q.toMeasure k
        hQm_ne hQm_top]
      have hPr : P.toMeasure.real {k} = (P k).toReal := by
        rw [measureReal_def, P.toMeasure_apply_singleton k (measurableSet_singleton k)]
      have hQr : Q.toMeasure.real {k} = (Q k).toReal := by
        rw [measureReal_def, Q.toMeasure_apply_singleton k (measurableSet_singleton k)]
      rw [hPr, hQr, Real.logb]
      field_simp
  have hsum_llr : Summable (fun k : ℕ ↦ (P k).toReal * llr P.toMeasure Q.toMeasure k) := by
    simp_rw [hterm]
    exact h_sum.mul_left (Real.log 2)
  have hsum_abs :
      Summable (fun k : ℕ ↦ (P.toMeasure {k}).toReal * ‖llr P.toMeasure Q.toMeasure k‖) := by
    have heq : (fun k : ℕ ↦ (P.toMeasure {k}).toReal * ‖llr P.toMeasure Q.toMeasure k‖) =
        fun k : ℕ ↦ |(P k).toReal * llr P.toMeasure Q.toMeasure k| := by
      ext k
      rw [P.toMeasure_apply_singleton k (measurableSet_singleton k), Real.norm_eq_abs, abs_mul,
        abs_of_nonneg ENNReal.toReal_nonneg]
    rw [heq]
    exact hsum_llr.abs
  have hint : Integrable (llr P.toMeasure Q.toMeasure) P.toMeasure := by
    conv_rhs => rw [← Measure.sum_smul_dirac P.toMeasure]
    rw [integrable_sum_dirac_iff (fun k ↦ measure_ne_top P.toMeasure {k})]
    exact hsum_abs
  rw [InformationTheory.klDiv_of_ac_of_integrable h_ac hint,
    PMF.integral_eq_tsum P (llr P.toMeasure Q.toMeasure) hint]
  have hprobP : P.toMeasure.real univ = 1 := by
    simp [measureReal_def]
  have hprobQ : Q.toMeasure.real univ = 1 := by
    simp [measureReal_def]
  rw [hprobP, hprobQ, add_sub_cancel_right]
  have htsum : (∑' k : ℕ, (P k).toReal • llr P.toMeasure Q.toMeasure k) =
      Real.log 2 * discreteKLD (fun k ↦ (P k).toReal) (fun k ↦ (Q k).toReal) := by
    simp_rw [smul_eq_mul, hterm, tsum_mul_left, discreteKLD_def]
  rw [htsum]

/-- **Gibbs' inequality for `discreteKLD`**: for any discrete probability distributions `P, Q`
with `Q k > 0` wherever `P k > 0` and summable log-ratio, `0 ≤ discreteKLD P Q`. -/
theorem discreteKLD_nonneg {P Q : ℕ → ℝ} (hP_nonneg : ∀ k, 0 ≤ P k)
    (hQ_nonneg : ∀ k, 0 ≤ Q k) (hP_sum : HasSum P 1) (hQ_sum : HasSum Q 1)
    (hPQ : ∀ k, 0 < P k → 0 < Q k)
    (h_sum : Summable (fun k : ℕ ↦ if P k = 0 then 0 else P k * Real.logb 2 (P k / Q k))) :
    0 ≤ discreteKLD P Q := by
  let f : ℕ → ℝ := fun k ↦ if P k = 0 then 0 else P k * Real.logb 2 (P k / Q k)
  let g : ℕ → ℝ := fun k ↦ Q k * InformationTheory.klFun (P k / Q k)
  have hfg : ∀ k : ℕ, Real.log 2 * f k + Q k - P k = g k := by
    intro k
    by_cases hPk : P k = 0
    · by_cases hQk : Q k = 0
      · simp [f, g, hPk, hQk]
      · simp [f, g, hPk, InformationTheory.klFun_zero]
    · have hPpos : 0 < P k := (hP_nonneg k).lt_of_ne' hPk
      have hQpos : 0 < Q k := hPQ k hPpos
      have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
      simp only [f, g, ite_eq_right hPk, InformationTheory.klFun_apply, Real.logb]
      field_simp [hQpos.ne']
  have hg_nonneg : ∀ k : ℕ, 0 ≤ g k := fun k ↦
    mul_nonneg (hQ_nonneg k)
      (InformationTheory.klFun_nonneg (div_nonneg (hP_nonneg k) (hQ_nonneg k)))
  have htsum_nonneg : 0 ≤ ∑' k : ℕ, g k := tsum_nonneg hg_nonneg
  have htsum_eq : (∑' k : ℕ, g k) = Real.log 2 * discreteKLD P Q := by
    have heq : g = fun k ↦ Real.log 2 * f k + Q k - P k := funext fun k ↦ (hfg k).symm
    rw [heq,
      Summable.tsum_sub ((h_sum.mul_left (Real.log 2)).add hQ_sum.summable) hP_sum.summable,
      Summable.tsum_add (h_sum.mul_left (Real.log 2)) hQ_sum.summable, tsum_mul_left,
      hQ_sum.tsum_eq, hP_sum.tsum_eq]
    simp [discreteKLD_def]
  rw [htsum_eq] at htsum_nonneg
  exact nonneg_of_mul_nonneg_right htsum_nonneg (Real.log_pos one_lt_two)

/-- **Converse Gibbs' inequality for `discreteKLD`**: under the hypotheses of `discreteKLD_nonneg`,
`discreteKLD P Q = 0 ↔ P = Q`. -/
theorem discreteKLD_eq_zero_iff {P Q : ℕ → ℝ} (hP_nonneg : ∀ k, 0 ≤ P k)
    (hQ_nonneg : ∀ k, 0 ≤ Q k) (hP_sum : HasSum P 1) (hQ_sum : HasSum Q 1)
    (hPQ : ∀ k, 0 < P k → 0 < Q k)
    (h_sum : Summable (fun k : ℕ ↦ if P k = 0 then 0 else P k * Real.logb 2 (P k / Q k))) :
    discreteKLD P Q = 0 ↔ P = Q := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ discreteKLD_self P⟩
  let f : ℕ → ℝ := fun k ↦ if P k = 0 then 0 else P k * Real.logb 2 (P k / Q k)
  let g : ℕ → ℝ := fun k ↦ Q k * InformationTheory.klFun (P k / Q k)
  have hfg : ∀ k : ℕ, Real.log 2 * f k + Q k - P k = g k := by
    intro k
    by_cases hPk : P k = 0
    · by_cases hQk : Q k = 0
      · simp [f, g, hPk, hQk]
      · simp [f, g, hPk, InformationTheory.klFun_zero]
    · have hPpos : 0 < P k := (hP_nonneg k).lt_of_ne' hPk
      have hQpos : 0 < Q k := hPQ k hPpos
      have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
      simp only [f, g, ite_eq_right hPk, InformationTheory.klFun_apply, Real.logb]
      field_simp [hQpos.ne']
  have hg_nonneg : ∀ k : ℕ, 0 ≤ g k := fun k ↦
    mul_nonneg (hQ_nonneg k)
      (InformationTheory.klFun_nonneg (div_nonneg (hP_nonneg k) (hQ_nonneg k)))
  have hg_sum : Summable g := by
    have heq : g = fun k ↦ Real.log 2 * f k + Q k - P k := funext fun k ↦ (hfg k).symm
    rw [heq]
    exact ((h_sum.mul_left (Real.log 2)).add hQ_sum.summable).sub hP_sum.summable
  have htsum_eq : (∑' k : ℕ, g k) = 0 := by
    have heq : g = fun k ↦ Real.log 2 * f k + Q k - P k := funext fun k ↦ (hfg k).symm
    rw [heq,
      Summable.tsum_sub ((h_sum.mul_left (Real.log 2)).add hQ_sum.summable) hP_sum.summable,
      Summable.tsum_add (h_sum.mul_left (Real.log 2)) hQ_sum.summable, tsum_mul_left,
      hQ_sum.tsum_eq, hP_sum.tsum_eq]
    simp [← discreteKLD_def, h0]
  have hall : ∀ k : ℕ, g k = 0 := fun k ↦
    le_antisymm (by rw [← htsum_eq]; exact hg_sum.le_tsum k (fun j _ ↦ hg_nonneg j))
      (hg_nonneg k)
  ext k
  rcases (hQ_nonneg k).eq_or_lt with hQk0 | hQk_pos
  · by_contra hPk_ne
    have hPk0 : P k ≠ 0 := by rw [← hQk0] at hPk_ne; exact hPk_ne
    have hPpos : 0 < P k := (hP_nonneg k).lt_of_ne' hPk0
    have hQpos : 0 < Q k := hPQ k hPpos
    linarith
  · have hkl : InformationTheory.klFun (P k / Q k) = 0 :=
      (mul_eq_zero.mp (hall k)).resolve_left hQk_pos.ne'
    have hratio : P k / Q k = 1 :=
      (InformationTheory.klFun_eq_zero_iff (div_nonneg (hP_nonneg k) (hQ_nonneg k))).mp hkl
    exact (div_eq_one_iff_eq hQk_pos.ne').mp hratio

/-- **Exact KLD reduction theorem**: for every discrete probability distribution `P : ℕ → ℝ`
supported on `Finset.Icc 1 maxn` (`1 ≤ maxn`), the base-2 Kullback–Leibler divergence of `P`
against `GenContFract.gaussKuzminProb` exceeds that against `truncGaussKuzminProb maxn` by the
positive constant `-Real.logb 2 (1 - Real.logb 2 ((2 + maxn) / (1 + maxn)))`. -/
theorem discreteKLD_gaussKuzmin_sub_trunc {maxn : ℕ} (hmax : 1 ≤ maxn) {P : ℕ → ℝ}
    (hP_sum : ∑ k ∈ Finset.Icc 1 maxn, P k = 1)
    (hP_supp : ∀ k, k = 0 ∨ maxn < k → P k = 0) :
    discreteKLD P GenContFract.gaussKuzminProb - discreteKLD P (truncGaussKuzminProb maxn) =
      -Real.logb 2 (1 - Real.logb 2 ((2 + (maxn : ℝ)) / (1 + (maxn : ℝ)))) := by
  let S : Finset ℕ := Finset.Icc 1 maxn
  have hS : ∀ k ∉ S, P k = 0 := fun k hk ↦ by
    rw [Finset.mem_Icc] at hk
    exact hP_supp k (by omega)
  rw [discreteKLD_eq_sum P GenContFract.gaussKuzminProb S hS,
    discreteKLD_eq_sum P (truncGaussKuzminProb maxn) S hS,
    ← Finset.sum_sub_distrib]
  set Z : ℝ := truncGaussKuzminNorm maxn
  have hZ_pos : 0 < Z := truncGaussKuzminNorm_pos hmax
  have hterm : ∀ k ∈ S,
      (if P k = 0 then 0 else P k * Real.logb 2 (P k / GenContFract.gaussKuzminProb k)) -
        (if P k = 0 then 0 else P k * Real.logb 2 (P k / truncGaussKuzminProb maxn k)) =
      -(P k * Real.logb 2 Z) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    by_cases hPk : P k = 0
    · simp [hPk]
    · rw [ite_eq_right hPk, ite_eq_right hPk, truncGaussKuzminProb_of_mem hmax hk.1 hk.2]
      have hGK_pos : 0 < GenContFract.gaussKuzminProb k := GenContFract.gaussKuzminProb_pos hk.1
      have hdiv_eq :
          P k / (GenContFract.gaussKuzminProb k / Z) =
            (P k / GenContFract.gaussKuzminProb k) * Z := by
        field_simp
      rw [hdiv_eq, Real.logb_mul (div_ne_zero hPk hGK_pos.ne') hZ_pos.ne']
      ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib, ← Finset.sum_mul, hP_sum, one_mul]
  dsimp only [Z]
  rw [truncGaussKuzminNorm_def]

/-- **Truncated Gauss–Kuzmin KLD nonnegativity and strict goodness-of-fit improvement**: for every
discrete probability distribution `P : ℕ → ℝ` supported on `Finset.Icc 1 maxn` (`1 ≤ maxn`),
`0 ≤ discreteKLD P (truncGaussKuzminProb maxn)` and
`discreteKLD P (truncGaussKuzminProb maxn) < discreteKLD P GenContFract.gaussKuzminProb`. -/
theorem discreteKLD_trunc_lt_gaussKuzmin {maxn : ℕ} (hmax : 1 ≤ maxn) {P : ℕ → ℝ}
    (hP_nonneg : ∀ k, 0 ≤ P k) (hP_sum : ∑ k ∈ Finset.Icc 1 maxn, P k = 1)
    (hP_supp : ∀ k, k = 0 ∨ maxn < k → P k = 0) :
    0 ≤ discreteKLD P (truncGaussKuzminProb maxn) ∧
      discreteKLD P (truncGaussKuzminProb maxn) < discreteKLD P GenContFract.gaussKuzminProb := by
  let S : Finset ℕ := Finset.Icc 1 maxn
  have hS : ∀ k ∉ S, P k = 0 := fun k hk ↦ by
    rw [Finset.mem_Icc] at hk
    exact hP_supp k (by omega)
  have hP_hasSum : HasSum P 1 := by
    rw [← hP_sum]
    exact hasSum_sum_of_ne_finset_zero hS
  have hPQ : ∀ k, 0 < P k → 0 < truncGaussKuzminProb maxn k := fun k hk ↦ by
    have hkS : k ∈ S := by
      by_contra hnot
      have : P k = 0 := hS k hnot
      linarith
    rw [Finset.mem_Icc] at hkS
    exact truncGaussKuzminProb_pos_iff.mpr ⟨hmax, hkS.1, hkS.2⟩
  have h_summable :
      Summable (fun k : ℕ ↦
        if P k = 0 then 0 else P k * Real.logb 2 (P k / truncGaussKuzminProb maxn k)) := by
    refine summable_of_ne_finset_zero (s := S) fun k hk ↦ ?_
    rw [ite_eq_left (hS k hk)]
  have hnonneg : 0 ≤ discreteKLD P (truncGaussKuzminProb maxn) :=
    discreteKLD_nonneg hP_nonneg (truncGaussKuzminProb_nonneg maxn) hP_hasSum
      (hasSum_truncGaussKuzminProb hmax) hPQ h_summable
  have hZ := truncGaussKuzminNorm_pos_and_lt_one hmax
  have hdiff_pos :
      0 < -Real.logb 2 (1 - Real.logb 2 ((2 + (maxn : ℝ)) / (1 + (maxn : ℝ)))) := by
    rw [← truncGaussKuzminNorm_def, neg_pos]
    exact Real.logb_neg one_lt_two hZ.1 hZ.2
  have hdiff := discreteKLD_gaussKuzmin_sub_trunc hmax hP_sum hP_supp
  exact ⟨hnonneg, by linarith⟩

/-- Empirical probability distribution of the first `N` continued-fraction partial quotients of a
real number `a : ℝ` (`0` when `N = 0`). -/
noncomputable def empiricalDigitProb (a : ℝ) (N k : ℕ) : ℝ :=
  if N = 0 then 0 else ((Finset.range N).filter (fun j ↦ a.partialQuotient j = k)).card / (N : ℝ)

/-- Definitional unfolding of `empiricalDigitProb`. -/
theorem empiricalDigitProb_def (a : ℝ) (N k : ℕ) :
    empiricalDigitProb a N k =
      if N = 0 then 0 else
        ((Finset.range N).filter (fun j ↦ a.partialQuotient j = k)).card / (N : ℝ) := by
  rfl

/-- At `N = 0`, `empiricalDigitProb a 0 k = 0`. -/
@[simp, grind =]
theorem empiricalDigitProb_zero (a : ℝ) (k : ℕ) : empiricalDigitProb a 0 k = 0 := by
  simp [empiricalDigitProb_def]

/-- Nonnegativity of `empiricalDigitProb a N k`. -/
theorem empiricalDigitProb_nonneg (a : ℝ) (N k : ℕ) : 0 ≤ empiricalDigitProb a N k := by
  rw [empiricalDigitProb_def]
  split_ifs <;> positivity

/-- For irrational `a`, `empiricalDigitProb a N` vanishes outside
`{1, ..., maxPartialQuotient a N}`. -/
theorem empiricalDigitProb_eq_zero_of_not_mem {a : ℝ} (ha : Irrational a) {N k : ℕ}
    (hk : k = 0 ∨ maxPartialQuotient a N < k) :
    empiricalDigitProb a N k = 0 := by
  rw [empiricalDigitProb_def]
  split_ifs with hN
  · rfl
  · have hemp : (Finset.range N).filter (fun j ↦ a.partialQuotient j = k) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro j hj hjk
      rw [Finset.mem_range] at hj
      have h1 := ha.one_le_partialQuotient j
      have h2 := partialQuotient_le_maxPartialQuotient (a := a) hj
      omega
    simp [hemp]

/-- For irrational `a` and `1 ≤ N`, `empiricalDigitProb a N` sums to `1` over
`Finset.Icc 1 (maxPartialQuotient a N)`. -/
theorem sum_Icc_empiricalDigitProb {a : ℝ} (ha : Irrational a) {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 (maxPartialQuotient a N), empiricalDigitProb a N k = 1 := by
  have hN0 : N ≠ 0 := by omega
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN0
  have hcongr :
      ∑ k ∈ Finset.Icc 1 (maxPartialQuotient a N), empiricalDigitProb a N k =
        (∑ k ∈ Finset.Icc 1 (maxPartialQuotient a N),
          (((Finset.range N).filter (fun j ↦ a.partialQuotient j = k)).card : ℝ)) / (N : ℝ) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [empiricalDigitProb_def, ite_eq_right hN0]
  rw [hcongr]
  have hcard :
      ∑ k ∈ Finset.Icc 1 (maxPartialQuotient a N),
        ((Finset.range N).filter (fun j ↦ a.partialQuotient j = k)).card = N := by
    have hmaps : ∀ j ∈ Finset.range N,
        a.partialQuotient j ∈ Finset.Icc 1 (maxPartialQuotient a N) := by
      intro j hj
      rw [Finset.mem_range] at hj
      exact Finset.mem_Icc.mpr
        ⟨ha.one_le_partialQuotient j, partialQuotient_le_maxPartialQuotient hj⟩
    have hfib := Finset.card_eq_sum_card_fiberwise hmaps
    simpa [Finset.card_range] using hfib.symm
  have hcast :
      (∑ k ∈ Finset.Icc 1 (maxPartialQuotient a N),
        (((Finset.range N).filter (fun j ↦ a.partialQuotient j = k)).card : ℝ)) = (N : ℝ) := by
    exact_mod_cast hcard
  rw [hcast, div_self hNR]

/-- **Goodness-of-fit improvement on empirical partial-quotient distributions**: for every
irrational `a : ℝ` and every `N ≥ 1`, let `maxn = maxPartialQuotient a N`. Then `1 ≤ maxn`,
`0 ≤ discreteKLD (empiricalDigitProb a N) (truncGaussKuzminProb maxn)`, and
`discreteKLD (empiricalDigitProb a N) (truncGaussKuzminProb maxn) <`
`discreteKLD (empiricalDigitProb a N) GenContFract.gaussKuzminProb`. -/
theorem discreteKLD_empiricalDigitProb_trunc_lt_gaussKuzmin {a : ℝ} (ha : Irrational a) {N : ℕ}
    (hN : 1 ≤ N) :
    0 ≤ discreteKLD (empiricalDigitProb a N) (truncGaussKuzminProb (maxPartialQuotient a N)) ∧
      discreteKLD (empiricalDigitProb a N) (truncGaussKuzminProb (maxPartialQuotient a N)) <
        discreteKLD (empiricalDigitProb a N) GenContFract.gaussKuzminProb :=
  discreteKLD_trunc_lt_gaussKuzmin (one_le_maxPartialQuotient ha hN)
    (empiricalDigitProb_nonneg a N) (sum_Icc_empiricalDigitProb ha hN)
    (fun _ hk ↦ empiricalDigitProb_eq_zero_of_not_mem ha hk)

/-- Concrete algebraic degree-3 witness `∛2`: `discreteKLD` of the first `N` partial quotients
of `(2 : ℝ) ^ ((1 : ℝ) / 3)` (`N ≥ 1`) with the truncated Gauss–Kuzmin distribution is strictly
smaller than with the standard Gauss–Kuzmin distribution. -/
theorem discreteKLD_cubeRootTwo_trunc_lt_gaussKuzmin {N : ℕ} (hN : 1 ≤ N) :
    let a : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 3)
    0 ≤ discreteKLD (empiricalDigitProb a N) (truncGaussKuzminProb (maxPartialQuotient a N)) ∧
      discreteKLD (empiricalDigitProb a N) (truncGaussKuzminProb (maxPartialQuotient a N)) <
        discreteKLD (empiricalDigitProb a N) GenContFract.gaussKuzminProb :=
  discreteKLD_empiricalDigitProb_trunc_lt_gaussKuzmin irrational_cubeRootTwo hN

end KullbackLeibler

end Papers.arxiv_2208_14359
