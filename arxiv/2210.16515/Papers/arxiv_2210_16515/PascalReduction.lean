module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fu-Bo Li, Kun Xu, Ze-Chun Hu, "A study on
   the Poisson, geometric and Pascal distributions motivated by Chv\'{a}tal's conjecture",
   arXiv:2210.16515, https://arxiv.org/abs/2210.16515. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_16515.Basic
import PaperLib.Probability.Concentration.MultiplicativeChernoff
import PaperLib.Probability.StochasticGeometry.RandomGeometricGraph
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Probability.Distributions.NegativeBinomial.Transforms

/-!
# Pascal Distribution Setup and Endpoint Reduction (`arXiv:2210.16515`, Section 4)

Formalization of the general `r ≥ 1` Pascal distribution setup, expectation `E[B^*(r, p)] = r / p`,
tail identity `P(B^*(r, p) ≤ ⌊r / p⌋₊) = P(B(⌊r / p⌋₊, p) ≥ r)`, the referee's binomial infimum
reduction, piecewise strict monotonicity on `(r / (n + 1), r / n]`, and the reduction of
`inf_{0 < p ≤ 1} f_r(p)` to `inf_{n ≥ r} a_r(n)` from Section 4 of Li, Xu, and Hu,
*A study on the Poisson, geometric and Pascal distributions motivated by Chv\'{a}tal's conjecture*
(`arXiv:2210.16515`).

## Main declarations

- `Papers.«arxiv-2210.16515».pascalRatioUnitInterval`: `r / (n + r)` in `unitInterval`.
- `Papers.«arxiv-2210.16515».shiftedPascalMeasure_real_singleton`: singleton mass formula.
- `Papers.«arxiv-2210.16515».integral_id_map_cast_shiftedPascalMeasure`: expectation `r / p`.
- `Papers.«arxiv-2210.16515».shiftedPascalMeasure_real_le_mean_eq`: `P(B^*(r, p) ≤ r / p) = f_r(p)`.
- `Papers.«arxiv-2210.16515».shiftedPascalMeasure_real_Iic_eq_binomial_real_Ici`: tail identity.
- `Papers.«arxiv-2210.16515».sInf_pascalProbLeMean_eq_sInf_binomial`: binomial infimum identity.
- `Papers.«arxiv-2210.16515».sInf_binomial_shift_eq_sInf_binomial`: binomial index shift identity.
- `Papers.«arxiv-2210.16515».strictMonoOn_pascalTerm_Ioc` and
  `Papers.«arxiv-2210.16515».strictMonoOn_pascalProbLeMean_Ioc`:
  monotonicity on `(r / (n + 1), r / n]`.
- `Papers.«arxiv-2210.16515».tendsto_pascalProbLeMean_nhdsWithin`: right-hand limit `a_r(n)`.
- `Papers.«arxiv-2210.16515».sInf_pascalProbLeMean_eq_sInf_pascalEndpointSeq`: reduction to `a_r`.

## Source correspondence

- `main.tex:207-217` (Pascal distribution `B^*(r, p)` and expectation `r / p`)
- `main.tex:220-236` (`\label{4.1}` and referee's binomial infimum proof)
- `main.tex:250-295` (`\label{4.4}`, `\label{4.5}`, `\label{4.6}`)
-/

public section

namespace Papers.arxiv_2210_16515

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal unitInterval Topology

/-- Rational probability `r / (n + r)` as an element of `unitInterval`. -/
noncomputable def pascalRatioUnitInterval (r n : ℕ) : I :=
  ⟨(r : ℝ) / ((n : ℝ) + (r : ℝ)),
    ⟨by positivity,
     div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)⟩⟩

@[simp]
lemma coe_pascalRatioUnitInterval (r n : ℕ) :
    ((pascalRatioUnitInterval r n : I) : ℝ) = (r : ℝ) / ((n : ℝ) + (r : ℝ)) := by rfl

private lemma shiftedPascalMeasure_isProbability (r : ℕ) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (shiftedPascalMeasure r p) := by
  rw [shiftedPascalMeasure_apply]
  have _ := TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure
    (Nat.cast_nonneg r) hp hp1
  exact ⟨by
    rw [Measure.map_apply (measurable_add_const r) MeasurableSet.univ, preimage_univ, measure_univ]⟩

private lemma shiftedPascalMeasure_real_singleton_of_lt {r j : ℕ} {p : ℝ} (hj : j < r) :
    (shiftedPascalMeasure r p).real {j} = 0 := by
  rw [shiftedPascalMeasure_apply, measureReal_def,
    Measure.map_apply (measurable_add_const r) (measurableSet_singleton j)]
  have hpre : (· + r) ⁻¹' ({j} : Set ℕ) = ∅ := by ext x; simp; omega
  simp [hpre]

/-- Singleton probability mass of the Pascal distribution `B^*(r, p)` on `{r, r + 1, ...}`
(`main.tex:209-215`). -/
theorem shiftedPascalMeasure_real_singleton {r j : ℕ} {p : ℝ}
    (hr : 1 ≤ r) (hp : 0 < p) (hp1 : p ≤ 1) (hj : r ≤ j) :
    (shiftedPascalMeasure r p).real {j} =
      ((j - 1).choose (r - 1) : ℝ) * (1 - p) ^ (j - r) * p ^ r := by
  rw [shiftedPascalMeasure_apply, measureReal_def,
    Measure.map_apply (measurable_add_const r) (measurableSet_singleton j)]
  have hpre : (· + r) ⁻¹' ({j} : Set ℕ) = {j - r} := by ext x; simp; omega
  have hrpow : Real.rpow p (r : ℝ) = p ^ r := Real.rpow_natCast p r
  rw [hpre, ← measureReal_def,
    TauCeti.Probability.negativeBinomialMeasure_real_singleton (Nat.cast_nonneg r) hp hp1 (j - r),
    TauCeti.Probability.negativeBinomialWeightReal_eq_coeff (Nat.cast_nonneg r) (j - r),
    Ring.multichoose_eq, hrpow]
  have hcast : (r : ℝ) + ((j - r : ℕ) : ℝ) - 1 = ((j - 1 : ℕ) : ℝ) := by
    have h1 : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    have h2 : ((j - r : ℕ) : ℝ) = (j : ℝ) - (r : ℝ) := Nat.cast_sub hj
    linarith
  rw [hcast, Ring.choose_natCast]
  have hsymm : (j - 1).choose (j - r) = (j - 1).choose (r - 1) := by
    rw [← Nat.choose_symm (by omega : j - r ≤ j - 1)]
    congr 1; omega
  rw [hsymm]; ring

/-- Expectation of the Pascal distribution `E[B^*(r, p)] = r / p` (`main.tex:217`). -/
theorem integral_id_map_cast_shiftedPascalMeasure {r : ℕ} {p : ℝ}
    (hp : 0 < p) (hp1 : p ≤ 1) :
    ∫ x, x ∂((shiftedPascalMeasure r p).map (Nat.cast : ℕ → ℝ)) = (r : ℝ) / p := by
  have hnat : Measurable (Nat.cast : ℕ → ℝ) := measurable_from_top
  let μ : Measure ℝ :=
    (TauCeti.Probability.negativeBinomialMeasure (r : ℝ) p).map (Nat.cast : ℕ → ℝ)
  have _ := TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure
    (Nat.cast_nonneg r) hp hp1
  have hμ_prob : IsProbabilityMeasure μ :=
    ⟨by rw [Measure.map_apply hnat MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hmap :
      (shiftedPascalMeasure r p).map (Nat.cast : ℕ → ℝ) = μ.map (fun x : ℝ ↦ x + (r : ℝ)) := by
    rw [shiftedPascalMeasure_apply, Measure.map_map hnat (measurable_add_const r),
      Measure.map_map (measurable_add_const (r : ℝ)) hnat]
    congr 1; funext k; simp
  have hint_id : Integrable (fun x : ℝ ↦ x) μ :=
    memLp_one_iff_integrable.mp
      (TauCeti.Probability.memLp_id_map_cast_negativeBinomialMeasure 1)
  rw [hmap, integral_map (measurable_add_const (r : ℝ)).aemeasurable (by fun_prop),
    integral_add hint_id (integrable_const _),
    TauCeti.Probability.integral_id_map_cast_negativeBinomialMeasure
      (Nat.cast_nonneg r) hp hp1,
    integral_const, probReal_univ, one_smul]
  field_simp [hp.ne']; ring

/-- Finite-sum representation `P(B^*(r, p) ≤ r / p) = f_r(p)` (`\label{4.4}`,
`main.tex:251-253`). -/
theorem shiftedPascalMeasure_real_le_mean_eq {r : ℕ} {p : ℝ}
    (hr : 1 ≤ r) (hp : 0 < p) (hp1 : p ≤ 1) :
    (shiftedPascalMeasure r p).real {j : ℕ | (j : ℝ) ≤ (r : ℝ) / p} = pascalProbLeMean r p := by
  have _ := shiftedPascalMeasure_isProbability r hp hp1
  let M := ⌊(r : ℝ) / p⌋₊
  have hset : {j : ℕ | (j : ℝ) ≤ (r : ℝ) / p} = (Finset.Iic M : Set ℕ) := by
    ext j; simp only [mem_ofPred_eq, Finset.coe_Iic, mem_Iic, M]
    exact (Nat.le_floor_iff (by positivity)).symm
  rw [hset, ← sum_measureReal_singleton, pascalProbLeMean_apply]
  by_cases hMr : M < r
  · rw [Finset.Icc_eq_empty_of_lt hMr, Finset.sum_empty]
    exact Finset.sum_eq_zero fun j hj ↦
      shiftedPascalMeasure_real_singleton_of_lt (lt_of_le_of_lt (Finset.mem_Iic.mp hj) hMr)
  · push Not at hMr
    have hsplit : Finset.Iic M = Finset.Iio r ∪ Finset.Icc r M := by
      ext j; simp only [Finset.mem_Iic, Finset.mem_union, Finset.mem_Iio, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.Iio r) (Finset.Icc r M) :=
      Finset.disjoint_left.mpr fun j h1 h2 ↦ by
        have := Finset.mem_Iio.mp h1; have := (Finset.mem_Icc.mp h2).1; omega
    have hzero : ∑ j ∈ Finset.Iio r, (shiftedPascalMeasure r p).real {j} = 0 :=
      Finset.sum_eq_zero fun j hj ↦ shiftedPascalMeasure_real_singleton_of_lt (Finset.mem_Iio.mp hj)
    rw [hsplit, Finset.sum_union hdisj, hzero, zero_add]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [shiftedPascalMeasure_real_singleton hr hp hp1 (Finset.mem_Icc.mp hk).1]; ring

private lemma binomial_sum_range_add_Icc {n r : ℕ} (hrn : r ≤ n) (x : ℝ) :
    ∑ j ∈ Finset.range r, (n.choose j : ℝ) * x ^ j * (1 - x) ^ (n - j) +
      ∑ j ∈ Finset.Icc r n, (n.choose j : ℝ) * x ^ j * (1 - x) ^ (n - j) = 1 := by
  have hsub : Finset.range r ⊆ Finset.range (n + 1) := Finset.range_mono (by omega)
  have hsdiff : Finset.range (n + 1) \ Finset.range r = Finset.Icc r n := by
    ext j; simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Icc]; omega
  rw [← hsdiff, add_comm, Finset.sum_sdiff hsub]
  have hbin := add_pow x (1 - x) n
  rw [add_sub_cancel, one_pow] at hbin
  exact (Finset.sum_congr rfl fun j _ ↦ by ring).trans hbin.symm

private lemma binomial_real_Ici_eq_sum {m r : ℕ} (hr : 1 ≤ r) (hrm : r ≤ m) (q : I) :
    (binomial m q).real (Set.Ici r) =
      ∑ j ∈ Finset.Icc r m, (m.choose j : ℝ) * (q : ℝ) ^ j * (1 - (q : ℝ)) ^ (m - j) := by
  have hcompl : (Set.Ici r : Set ℕ)ᶜ = Set.Iic (r - 1) := by
    ext k; simp only [mem_compl_iff, mem_Ici, mem_Iic]; omega
  have hc := measureReal_compl (μ := binomial m q) (s := Set.Ici r) measurableSet_Ici
  rw [probReal_univ, hcompl, binomial_real_Iic_eq_sum m (r - 1) q,
    show r - 1 + 1 = r by omega] at hc
  linarith [binomial_sum_range_add_Icc hrm (q : ℝ)]

/-- Pascal–binomial upper-tail identity `P(B^*(r, p) ≤ m) = P(B(m, p) ≥ r)` for `m ≥ r`
(`main.tex:228`). -/
theorem shiftedPascalMeasure_real_Iic_eq_binomial_real_Ici {r m : ℕ} {p : I}
    (hr : 1 ≤ r) (hp : p ≠ 0) (hm : r ≤ m) :
    (shiftedPascalMeasure r (p : ℝ)).real (Set.Iic m) = (binomial m p).real (Set.Ici r) := by
  have hp0 : 0 < (p : ℝ) := lt_of_le_of_ne p.2.1 (Subtype.coe_ne_coe.mpr hp).symm
  have hp1 : (p : ℝ) ≤ 1 := p.2.2
  have _ := shiftedPascalMeasure_isProbability r hp0 hp1
  induction m, hm using Nat.le_induction with
  | base =>
    have hset : (Set.Iic r : Set ℕ) = (Finset.Iic r : Set ℕ) := by ext j; simp
    have hsplit : Finset.Iic r = insert r (Finset.Iio r) := by
      ext j; simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Iio]; omega
    have hzero : ∑ j ∈ Finset.Iio r, (shiftedPascalMeasure r (p : ℝ)).real {j} = 0 :=
      Finset.sum_eq_zero fun j hj ↦ shiftedPascalMeasure_real_singleton_of_lt (Finset.mem_Iio.mp hj)
    rw [hset, ← sum_measureReal_singleton, hsplit, Finset.sum_insert Finset.notMem_Iio_self,
      hzero, add_zero, shiftedPascalMeasure_real_singleton hr hp0 hp1 le_rfl,
      binomial_real_Ici_eq_sum hr le_rfl p, Finset.Icc_self, Finset.sum_singleton]
    simp
  | succ m hm ih =>
    have hset : (Set.Iic (m + 1) : Set ℕ) = (Finset.Iic (m + 1) : Set ℕ) := by ext j; simp
    have hsetm : (Set.Iic m : Set ℕ) = (Finset.Iic m : Set ℕ) := by ext j; simp
    have hsplit : Finset.Iic (m + 1) = insert (m + 1) (Finset.Iic m) := by
      ext j; simp only [Finset.mem_Iic, Finset.mem_insert]; omega
    have hnotmem : m + 1 ∉ Finset.Iic m := by simp
    rw [hset, ← sum_measureReal_singleton, hsplit, Finset.sum_insert hnotmem,
      sum_measureReal_singleton, ← hsetm, ih,
      shiftedPascalMeasure_real_singleton hr hp0 hp1 (by omega),
      binomial_real_Ici_eq_sum hr hm p, binomial_real_Ici_eq_sum hr (by omega) p]
    cases r with
    | zero => omega
    | succ r' =>
      have hrec1 := binomial_sum_range_add_Icc hm (p : ℝ)
      have hrec2 := binomial_sum_range_add_Icc (by omega : r' + 1 ≤ m + 1) (p : ℝ)
      have hstep :
          ∑ k ∈ Finset.range r',
            ((m + 1).choose (k + 1) : ℝ) * (p : ℝ) ^ (k + 1) * (1 - (p : ℝ)) ^ (m + 1 - (k + 1)) =
          (p : ℝ) * ∑ k ∈ Finset.range r',
            (m.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (m - k) +
          (1 - (p : ℝ)) * ∑ k ∈ Finset.range r',
            (m.choose (k + 1) : ℝ) * (p : ℝ) ^ (k + 1) * (1 - (p : ℝ)) ^ (m - (k + 1)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ' (p : ℝ) k,
          show m + 1 - (k + 1) = m - k by omega,
          show m - k = (m - (k + 1)) + 1 by omega, pow_succ' (1 - (p : ℝ)) (m - (k + 1))]
        ring
      have hlast :
          ∑ k ∈ Finset.range (r' + 1),
            (m.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (m - k) =
          (∑ k ∈ Finset.range r',
            (m.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (m - k)) +
            (m.choose r' : ℝ) * (p : ℝ) ^ r' * (1 - (p : ℝ)) ^ (m - r') :=
        Finset.sum_range_succ _ r'
      have hlast' := hlast
      rw [Finset.sum_range_succ'] at hlast'
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero] at hlast'
      have hrec2' := hrec2
      rw [Finset.sum_range_succ'] at hrec2'
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero] at hrec2'
      have hS :
          ∑ k ∈ Finset.range r',
            (m.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (m - k) =
          (∑ k ∈ Finset.range r',
            (m.choose (k + 1) : ℝ) * (p : ℝ) ^ (k + 1) * (1 - (p : ℝ)) ^ (m - (k + 1))) +
            (1 - (p : ℝ)) ^ m -
            (m.choose r' : ℝ) * (p : ℝ) ^ r' * (1 - (p : ℝ)) ^ (m - r') := by
        linarith [hlast']
      have hB1 :
          ∑ j ∈ Finset.Icc (r' + 1) m,
            (m.choose j : ℝ) * (p : ℝ) ^ j * (1 - (p : ℝ)) ^ (m - j) =
          1 - ((∑ k ∈ Finset.range r',
            (m.choose (k + 1) : ℝ) * (p : ℝ) ^ (k + 1) * (1 - (p : ℝ)) ^ (m - (k + 1))) +
            (1 - (p : ℝ)) ^ m) := by linarith [hrec1, hlast, hlast']
      have hB2 :
          ∑ j ∈ Finset.Icc (r' + 1) (m + 1),
            ((m + 1).choose j : ℝ) * (p : ℝ) ^ j * (1 - (p : ℝ)) ^ (m + 1 - j) =
          1 - (∑ k ∈ Finset.range r',
            ((m + 1).choose (k + 1) : ℝ) * (p : ℝ) ^ (k + 1) * (1 - (p : ℝ)) ^ (m + 1 - (k + 1)) +
            (1 - (p : ℝ)) ^ (m + 1)) := by linarith [hrec2']
      rw [hB1, hB2, hstep, show m + 1 - 1 = m by omega, show r' + 1 - 1 = r' by omega,
        pow_succ' (p : ℝ) r', show m + 1 - (r' + 1) = m - r' by omega, hS,
        pow_succ' (1 - (p : ℝ)) m]
      ring

private lemma mem_Ioo_add_div {a b : ℝ} (hab : a < b) (m : ℕ) :
    a + (b - a) / ((m : ℝ) + 2) ∈ Set.Ioo a b := by
  have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hdiv_pos : 0 < (b - a) / ((m : ℝ) + 2) := div_pos (sub_pos.mpr hab) hm2
  have hdiv_le : (b - a) / ((m : ℝ) + 2) ≤ b - a :=
    div_le_self (sub_nonneg.mpr hab.le) (by linarith [Nat.cast_nonneg (α := ℝ) m])
  refine ⟨by linarith, ?_⟩
  have hlt : b - a < 2 * (b - a) := by linarith [sub_pos.mpr hab]
  have hdiv_lt : (b - a) / ((m : ℝ) + 2) < b - a := by
    rw [div_lt_iff₀ hm2]; nlinarith [Nat.cast_nonneg (α := ℝ) m]
  linarith

private lemma tendsto_add_div_nhdsWithin_Ioi {a b : ℝ} (hab : a < b) :
    Tendsto (fun m : ℕ ↦ a + (b - a) / ((m : ℝ) + 2)) atTop (nhdsWithin a (Set.Ioi a)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
    (Eventually.of_forall fun m ↦ (mem_Ioo_add_div hab m).1)
  have h1 : Tendsto (fun m : ℕ ↦ (m : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun m : ℕ ↦ (b - a) / ((m : ℝ) + 2)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop h1
  simpa using tendsto_const_nhds.add h2

/-- First equality in `eq. 4.1` (`main.tex:221, 226-236`): the infimum of `P(B^*(r, p) ≤ r / p)`
over `p ∈ (0, 1]` equals the infimum of `P(B(n + r - 1, r / (n + r)) ≥ r)` over `n ≥ 1`. -/
theorem sInf_pascalProbLeMean_eq_sInf_binomial {r : ℕ} (hr : 1 ≤ r) :
    sInf {y : ℝ | ∃ p ∈ Set.Ioc (0 : ℝ) 1,
      y = (shiftedPascalMeasure r p).real {j : ℕ | (j : ℝ) ≤ (r : ℝ) / p}} =
    sInf {y : ℝ | ∃ n ≥ 1,
      y = (binomial (n + r - 1) (pascalRatioUnitInterval r n)).real (Set.Ici r)} := by
  have hr0 : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  let S₁ : Set ℝ :=
    {y : ℝ | ∃ p ∈ Set.Ioc (0 : ℝ) 1,
      y = (shiftedPascalMeasure r p).real {j : ℕ | (j : ℝ) ≤ (r : ℝ) / p}}
  let S₂ : Set ℝ :=
    {y : ℝ | ∃ n ≥ 1,
      y = (binomial (n + r - 1) (pascalRatioUnitInterval r n)).real (Set.Ici r)}
  have hS₁_ne : S₁.Nonempty := ⟨_, ⟨1, ⟨zero_lt_one, le_rfl⟩, rfl⟩⟩
  have hS₂_ne : S₂.Nonempty := ⟨_, ⟨1, le_rfl, rfl⟩⟩
  have hS₁_bdd : BddBelow S₁ := ⟨0, by rintro _ ⟨p, _, rfl⟩; exact measureReal_nonneg⟩
  have hS₂_bdd : BddBelow S₂ := ⟨0, by rintro _ ⟨n, _, rfl⟩; exact measureReal_nonneg⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf hS₂_ne ?_
    rintro y ⟨n, hn, rfl⟩
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
    have hden_ge : ∀ k : ℕ, (r : ℝ) ≤ (n : ℝ) + (r : ℝ) - 1 / ((k : ℝ) + 2) := fun k ↦ by
      have hk : 1 / ((k : ℝ) + 2) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) k])
      linarith
    let q : ℕ → ℝ := fun k ↦ (r : ℝ) / ((n : ℝ) + (r : ℝ) - 1 / ((k : ℝ) + 2))
    let qI : ℕ → I := fun k ↦
      ⟨q k, ⟨div_nonneg (Nat.cast_nonneg r) (lt_of_lt_of_le hr0 (hden_ge k)).le,
         div_le_one_of_le₀ (hden_ge k) (lt_of_lt_of_le hr0 (hden_ge k)).le⟩⟩
    have hq_mem : ∀ k : ℕ, q k ∈ Set.Ioc (0 : ℝ) 1 := fun k ↦
      ⟨div_pos hr0 (lt_of_lt_of_le hr0 (hden_ge k)), (qI k).2.2⟩
    have hq_ne : ∀ k : ℕ, qI k ≠ 0 := fun k h0 ↦ (hq_mem k).1.ne' (congrArg Subtype.val h0)
    have hq_set : ∀ k : ℕ, {j : ℕ | (j : ℝ) ≤ (r : ℝ) / q k} = Set.Iic (n + r - 1) := by
      intro k
      have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 2) := div_pos zero_lt_one hk2
      have hk_lt : 1 / ((k : ℝ) + 2) < 1 := by
        rw [div_lt_one hk2]; linarith [Nat.cast_nonneg (α := ℝ) k]
      have hdiv : (r : ℝ) / q k = (n : ℝ) + (r : ℝ) - 1 / ((k : ℝ) + 2) := by
        simp only [q]; rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hr0.ne']
      ext j; simp only [mem_ofPred_eq, mem_Iic, hdiv]
      refine ⟨fun hj ↦ ?_, fun hj ↦ ?_⟩
      · have : j < n + r := (Nat.cast_lt (α := ℝ)).mp (by rw [Nat.cast_add]; linarith)
        omega
      · have hcast : ((n + r - 1 : ℕ) : ℝ) = (n : ℝ) + (r : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
        exact le_trans (Nat.cast_le.mpr hj) (by linarith)
    have hle_seq : ∀ k : ℕ, sInf S₁ ≤ (binomial (n + r - 1) (qI k)).real (Set.Ici r) := fun k ↦ by
      rw [← shiftedPascalMeasure_real_Iic_eq_binomial_real_Ici hr (hq_ne k) (by omega), ← hq_set k]
      exact csInf_le hS₁_bdd ⟨q k, hq_mem k, rfl⟩
    have htend_q : Tendsto q atTop (nhds ((pascalRatioUnitInterval r n : I) : ℝ)) := by
      rw [coe_pascalRatioUnitInterval]
      have h1 : Tendsto (fun k : ℕ ↦ (k : ℝ) + 2) atTop atTop :=
        tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop
      have h2 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop h1
      have h3 : Tendsto (fun k : ℕ ↦ (n : ℝ) + (r : ℝ) - 1 / ((k : ℝ) + 2)) atTop
          (nhds ((n : ℝ) + (r : ℝ))) := by simpa using tendsto_const_nhds.sub h2
      exact tendsto_const_nhds.div h3 (add_pos (Nat.cast_pos.mpr (by omega)) hr0).ne'
    have htend_bin :
        Tendsto (fun k : ℕ ↦ (binomial (n + r - 1) (qI k)).real (Set.Ici r))
          atTop (nhds ((binomial (n + r - 1) (pascalRatioUnitInterval r n)).real (Set.Ici r))) := by
      simp_rw [binomial_real_Ici_eq_sum hr (by omega : r ≤ n + r - 1)]
      induction (Finset.Icc r (n + r - 1)) using Finset.induction_on with
      | empty => exact tendsto_const_nhds.congr (fun _ ↦ (Finset.sum_empty).symm)
      | @insert a s ha ih =>
        have hfun :
            (fun k : ℕ ↦
              ∑ j ∈ insert a s,
                ((n + r - 1).choose j : ℝ) * ((qI k : I) : ℝ) ^ j *
                  (1 - ((qI k : I) : ℝ)) ^ (n + r - 1 - j)) =
            fun k ↦
              ((n + r - 1).choose a : ℝ) * q k ^ a * (1 - q k) ^ (n + r - 1 - a) +
                ∑ j ∈ s,
                  ((n + r - 1).choose j : ℝ) * ((qI k : I) : ℝ) ^ j *
                    (1 - ((qI k : I) : ℝ)) ^ (n + r - 1 - j) :=
          funext fun k ↦ Finset.sum_insert ha
        rw [hfun, Finset.sum_insert ha]
        exact ((tendsto_const_nhds.mul (htend_q.pow a)).mul
          ((tendsto_const_nhds.sub htend_q).pow _)).add ih
    exact ge_of_tendsto' htend_bin hle_seq
  · refine le_csInf hS₁_ne ?_
    rintro y ⟨p, hp, rfl⟩
    let m := ⌊(r : ℝ) / p⌋₊
    have hrm : r ≤ m := Nat.le_floor ((le_div_iff₀ hp.1).mpr (mul_le_of_le_one_right hr0.le hp.2))
    let n := m + 1 - r
    have hset : {j : ℕ | (j : ℝ) ≤ (r : ℝ) / p} = Set.Iic m := by
      ext j; simp only [mem_ofPred_eq, mem_Iic, m]
      exact (Nat.le_floor_iff (div_nonneg hr0.le hp.1.le)).symm
    let pI : I := ⟨p, hp.1.le, hp.2⟩
    have hpI_ne : pI ≠ 0 := fun h0 ↦ hp.1.ne' (congrArg Subtype.val h0)
    have hmon : pascalRatioUnitInterval r n ≤ pI := by
      change (r : ℝ) / ((n : ℝ) + (r : ℝ)) ≤ p
      have hnr_cast : (n : ℝ) + (r : ℝ) = (m : ℝ) + 1 := by
        exact_mod_cast (by omega : n + r = m + 1)
      have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      rw [hnr_cast, div_le_iff₀ hm1_pos]
      have hlt := (div_lt_iff₀ hp.1).mp (Nat.lt_floor_add_one ((r : ℝ) / p))
      linarith
    have hstep :
        (binomial (n + r - 1) (pascalRatioUnitInterval r n)).real (Set.Ici r) ≤
          (shiftedPascalMeasure r p).real {j : ℕ | (j : ℝ) ≤ (r : ℝ) / p} := by
      rw [hset, shiftedPascalMeasure_real_Iic_eq_binomial_real_Ici hr hpI_ne hrm,
        show n + r - 1 = m by omega]
      exact binomial_real_Ici_mono_prob m hmon r
    exact le_trans (csInf_le hS₂_bdd ⟨n, by omega, rfl⟩) hstep

/-- Strict monotonicity of each summand `g_k(p) = \binom{k - 1}{r - 1} p^r (1 - p)^{k - r}` on
`(r / (n + 1), r / n]` (`main.tex:264-272`). -/
theorem strictMonoOn_pascalTerm_Ioc {r n k : ℕ}
    (hr : 1 ≤ r) (hn : r ≤ n) (hkr : r ≤ k) (hkn : k ≤ n) :
    StrictMonoOn
      (fun p : ℝ ↦ ((k - 1).choose (r - 1) : ℝ) * p ^ r * (1 - p) ^ (k - r))
      (Set.Ioc ((r : ℝ) / ((n : ℝ) + 1)) ((r : ℝ) / (n : ℝ))) := by
  have hr0 : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  let C : ℝ := ((k - 1).choose (r - 1) : ℝ)
  have hC : 0 < C := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  refine strictMonoOn_of_deriv_pos (convex_Ioc _ _) (by fun_prop) ?_
  rw [interior_Ioc]
  intro p hp
  have hp0 : 0 < p := lt_trans (div_pos hr0 hn1) hp.1
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp1 : p < 1 := lt_of_lt_of_le hp.2 ((div_le_one hn0).mpr (Nat.cast_le.mpr hn))
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hd1 : HasDerivAt (fun x : ℝ ↦ C * x ^ r) (C * ((r : ℝ) * p ^ (r - 1))) p :=
    (hasDerivAt_pow r p).const_mul C
  have hd2 :
      HasDerivAt (fun x : ℝ ↦ (1 - x) ^ (k - r))
        (((k - r : ℕ) : ℝ) * (1 - p) ^ (k - r - 1) * (-1)) p := by
    have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) p := by
      simpa using (hasDerivAt_id p).const_sub (1 : ℝ)
    exact ((hasDerivAt_pow (k - r) (1 - p)).comp p hsub :
      HasDerivAt (fun x : ℝ ↦ (1 - x) ^ (k - r)) _ p)
  have hd :
      HasDerivAt (fun x : ℝ ↦ C * x ^ r * (1 - x) ^ (k - r))
        (C * ((r : ℝ) * p ^ (r - 1)) * (1 - p) ^ (k - r) +
          C * p ^ r * (((k - r : ℕ) : ℝ) * (1 - p) ^ (k - r - 1) * (-1))) p :=
    hd1.mul hd2
  rw [hd.deriv]
  rcases eq_or_lt_of_le hkr with rfl | hlt
  · simp only [Nat.sub_self, pow_zero, mul_one, Nat.cast_zero, zero_mul, mul_zero, add_zero]
    exact mul_pos hC (mul_pos hr0 (pow_pos hp0 (r - 1)))
  · have hpr : p ^ r = p * p ^ (r - 1) := by
      conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
    have h1pr : (1 - p) ^ (k - r) = (1 - p) * (1 - p) ^ (k - r - 1) := by
      conv_lhs => rw [show k - r = (k - r - 1) + 1 by omega, pow_succ']
    have hfactor :
        C * ((r : ℝ) * p ^ (r - 1)) * (1 - p) ^ (k - r) +
          C * p ^ r * (((k - r : ℕ) : ℝ) * (1 - p) ^ (k - r - 1) * (-1)) =
        C * p ^ (r - 1) * (1 - p) ^ (k - r - 1) * ((r : ℝ) - (k : ℝ) * p) := by
      rw [hpr, h1pr, Nat.cast_sub hkr]; ring
    rw [hfactor]
    have hnp : (n : ℝ) * p < (r : ℝ) := by linarith [(lt_div_iff₀ hn0).mp hp.2]
    have hkp : (k : ℝ) * p < (r : ℝ) := by
      have hkn_cast : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hkn
      nlinarith
    exact mul_pos (mul_pos (mul_pos hC (pow_pos hp0 (r - 1))) (pow_pos h1p (k - r - 1)))
      (sub_pos.mpr hkp)

private lemma floor_div_eq_of_mem_Ioc {r n : ℕ} {p : ℝ} (hr : 1 ≤ r) (hn : r ≤ n)
    (hp : p ∈ Set.Ioc ((r : ℝ) / ((n : ℝ) + 1)) ((r : ℝ) / (n : ℝ))) :
    ⌊(r : ℝ) / p⌋₊ = n := by
  have hr0 : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hp0 : 0 < p := lt_trans (div_pos hr0 hn1) hp.1
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [Nat.floor_eq_iff (by positivity)]
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ hp0]; linarith [(le_div_iff₀ hn0).mp hp.2]
  · rw [div_lt_iff₀ hp0]; linarith [(div_lt_iff₀ hn1).mp hp.1]

private lemma pascalProbLeMean_eq_sum_Icc_of_mem_Ioc {r n : ℕ} {p : ℝ} (hr : 1 ≤ r) (hn : r ≤ n)
    (hp : p ∈ Set.Ioc ((r : ℝ) / ((n : ℝ) + 1)) ((r : ℝ) / (n : ℝ))) :
    pascalProbLeMean r p =
      ∑ k ∈ Finset.Icc r n, ((k - 1).choose (r - 1) : ℝ) * p ^ r * (1 - p) ^ (k - r) := by
  rw [pascalProbLeMean_apply, floor_div_eq_of_mem_Ioc hr hn hp]

/-- Right-hand limit `\lim_{p ↓ r / (n + 1)} f_r(p) = a_r(n)` (`main.tex:279-283`). -/
theorem tendsto_pascalProbLeMean_nhdsWithin {r n : ℕ} (hr : 1 ≤ r) (hn : r ≤ n) :
    Filter.Tendsto (pascalProbLeMean r)
      (nhdsWithin ((r : ℝ) / ((n : ℝ) + 1)) (Set.Ioi ((r : ℝ) / ((n : ℝ) + 1))))
      (nhds (pascalEndpointSeq r n)) := by
  have hr0 : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlt : (r : ℝ) / ((n : ℝ) + 1) < (r : ℝ) / (n : ℝ) :=
    div_lt_div_of_pos_left hr0 hn0 (by linarith)
  have hev :
      pascalProbLeMean r =ᶠ[nhdsWithin ((r : ℝ) / ((n : ℝ) + 1))
        (Set.Ioi ((r : ℝ) / ((n : ℝ) + 1)))]
        fun p : ℝ ↦
          ∑ k ∈ Finset.Icc r n, ((k - 1).choose (r - 1) : ℝ) * p ^ r * (1 - p) ^ (k - r) := by
    have hmem :
        Set.Ioc ((r : ℝ) / ((n : ℝ) + 1)) ((r : ℝ) / (n : ℝ)) ∈
          nhdsWithin ((r : ℝ) / ((n : ℝ) + 1)) (Set.Ioi ((r : ℝ) / ((n : ℝ) + 1))) :=
      Filter.mem_of_superset (inter_mem_nhdsWithin (Set.Ioi _) (Iio_mem_nhds hlt))
        fun _ hp ↦ ⟨hp.1, hp.2.le⟩
    filter_upwards [hmem] with p hp
    exact pascalProbLeMean_eq_sum_Icc_of_mem_Ioc hr hn hp
  rw [tendsto_congr' hev]
  have hcont :
      Continuous fun p : ℝ ↦
        ∑ k ∈ Finset.Icc r n, ((k - 1).choose (r - 1) : ℝ) * p ^ r * (1 - p) ^ (k - r) := by
    fun_prop
  have hval :
      (∑ k ∈ Finset.Icc r n,
        ((k - 1).choose (r - 1) : ℝ) *
          ((r : ℝ) / ((n : ℝ) + 1)) ^ r * (1 - (r : ℝ) / ((n : ℝ) + 1)) ^ (k - r)) =
      pascalEndpointSeq r n := by
    rw [pascalEndpointSeq_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [← hval]
  exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

/-- Reduction of `\inf_{0 < p ≤ 1} f_r(p)` to `\inf_{n ≥ r} a_r(n)` (`\label{4.5}`, `\label{4.6}`,
`main.tex:256-295`). -/
theorem sInf_pascalProbLeMean_eq_sInf_pascalEndpointSeq {r : ℕ} (hr : 1 ≤ r) :
    sInf (pascalProbLeMean r '' Set.Ioc (0 : ℝ) 1) =
      sInf {y : ℝ | ∃ n ≥ r, y = pascalEndpointSeq r n} := by
  have hr0 : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  let A : Set ℝ := pascalProbLeMean r '' Set.Ioc (0 : ℝ) 1
  let B : Set ℝ := {y : ℝ | ∃ n ≥ r, y = pascalEndpointSeq r n}
  have hA_ne : A.Nonempty := ⟨pascalProbLeMean r 1, ⟨1, ⟨zero_lt_one, le_rfl⟩, rfl⟩⟩
  have hB_ne : B.Nonempty := ⟨pascalEndpointSeq r r, ⟨r, le_rfl, rfl⟩⟩
  have hA_bdd : BddBelow A := ⟨0, by
    rintro _ ⟨p, hp, rfl⟩; rw [pascalProbLeMean_apply]
    exact Finset.sum_nonneg fun k _ ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp.1.le _))
        (pow_nonneg (sub_nonneg.mpr hp.2) _)⟩
  have hB_bdd : BddBelow B := ⟨0, by
    rintro _ ⟨n, hn, rfl⟩; rw [pascalEndpointSeq_apply]
    have hden1 : (0 : ℝ) < (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hle : (r : ℝ) / ((n : ℝ) + 1) ≤ 1 :=
      (div_le_one hden1).mpr (by linarith [(Nat.cast_le (α := ℝ)).mpr hn])
    exact mul_nonneg (pow_nonneg (div_nonneg hr0.le hden1.le) r) (Finset.sum_nonneg fun k _ ↦
      mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (sub_nonneg.mpr hle) _))⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf hB_ne ?_
    rintro y ⟨n, hn, rfl⟩
    have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hlt : (r : ℝ) / ((n : ℝ) + 1) < (r : ℝ) / (n : ℝ) :=
      div_lt_div_of_pos_left hr0 hn0 (by linarith)
    have hle1 : (r : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn0).mpr (Nat.cast_le.mpr hn)
    let p : ℕ → ℝ := fun m ↦
      (r : ℝ) / ((n : ℝ) + 1) + ((r : ℝ) / (n : ℝ) - (r : ℝ) / ((n : ℝ) + 1)) / ((m : ℝ) + 2)
    have hp_mem : ∀ m : ℕ, p m ∈ Set.Ioc (0 : ℝ) 1 := fun m ↦
      ⟨lt_trans (div_pos hr0 hn1) (mem_Ioo_add_div hlt m).1,
       le_trans (mem_Ioo_add_div hlt m).2.le hle1⟩
    exact ge_of_tendsto'
      ((tendsto_pascalProbLeMean_nhdsWithin hr hn).comp (tendsto_add_div_nhdsWithin_Ioi hlt))
      fun m ↦ csInf_le hA_bdd ⟨p m, hp_mem m, rfl⟩
  · refine le_csInf hA_ne ?_
    rintro y ⟨p, hp, rfl⟩
    let n := ⌊(r : ℝ) / p⌋₊
    have hn : r ≤ n := Nat.le_floor ((le_div_iff₀ hp.1).mpr (mul_le_of_le_one_right hr0.le hp.2))
    have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hp_Ioc : p ∈ Set.Ioc ((r : ℝ) / ((n : ℝ) + 1)) ((r : ℝ) / (n : ℝ)) :=
      ⟨by have := (div_lt_iff₀ hp.1).mp (Nat.lt_floor_add_one ((r : ℝ) / p))
          rw [div_lt_iff₀ hn1]; linarith,
       by have := (le_div_iff₀ hp.1).mp (Nat.floor_le (div_nonneg hr0.le hp.1.le))
          rw [le_div_iff₀ hn0]; linarith⟩
    have hmono :
        MonotoneOn (pascalProbLeMean r)
          (Set.Ioc ((r : ℝ) / ((n : ℝ) + 1)) ((r : ℝ) / (n : ℝ))) := fun x hx z hz hxz ↦ by
      rw [pascalProbLeMean_eq_sum_Icc_of_mem_Ioc hr hn hx,
        pascalProbLeMean_eq_sum_Icc_of_mem_Ioc hr hn hz]
      exact Finset.sum_le_sum fun k hk ↦
        (strictMonoOn_pascalTerm_Ioc hr hn (Finset.mem_Icc.mp hk).1
          (Finset.mem_Icc.mp hk).2).monotoneOn hx hz hxz
    let q : ℕ → ℝ := fun m ↦
      (r : ℝ) / ((n : ℝ) + 1) + (p - (r : ℝ) / ((n : ℝ) + 1)) / ((m : ℝ) + 2)
    have hq_Ioc : ∀ m : ℕ, q m ∈ Set.Ioc ((r : ℝ) / ((n : ℝ) + 1)) ((r : ℝ) / (n : ℝ)) := fun m ↦
      ⟨(mem_Ioo_add_div hp_Ioc.1 m).1, le_trans (mem_Ioo_add_div hp_Ioc.1 m).2.le hp_Ioc.2⟩
    have hend_le : pascalEndpointSeq r n ≤ pascalProbLeMean r p :=
      le_of_tendsto'
        ((tendsto_pascalProbLeMean_nhdsWithin hr hn).comp (tendsto_add_div_nhdsWithin_Ioi hp_Ioc.1))
        fun m ↦ hmono (hq_Ioc m) hp_Ioc (mem_Ioo_add_div hp_Ioc.1 m).2.le
    exact le_trans (csInf_le hB_bdd ⟨n, hn, rfl⟩) hend_le

/-- Strict monotonicity of `f_r(p)` on each interval `(r / (n + 1), r / n]` (`main.tex:272-283`). -/
theorem strictMonoOn_pascalProbLeMean_Ioc {r n : ℕ} (hr : 1 ≤ r) (hn : r ≤ n) :
    StrictMonoOn (pascalProbLeMean r)
      (Set.Ioc ((r : ℝ) / ((n : ℝ) + 1)) ((r : ℝ) / (n : ℝ))) := by
  intro x hx z hz hxz
  rw [pascalProbLeMean_eq_sum_Icc_of_mem_Ioc hr hn hx,
    pascalProbLeMean_eq_sum_Icc_of_mem_Ioc hr hn hz]
  refine Finset.sum_lt_sum (fun k hk ↦ ?_) ⟨r, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩, ?_⟩
  · exact (strictMonoOn_pascalTerm_Ioc hr hn (Finset.mem_Icc.mp hk).1
      (Finset.mem_Icc.mp hk).2).monotoneOn hx hz hxz.le
  · exact strictMonoOn_pascalTerm_Ioc hr hn le_rfl hn hx hz hxz

/-- Second equality in `eq. 4.1` (`main.tex:222`): reindexing `m = n + r - 1` identifies
`\inf_{n ≥ 1} P(B(n + r - 1, r / (n + r)) ≥ r)` with `\inf_{m ≥ r} P(B(m, r / (m + 1)) ≥ r)`. -/
theorem sInf_binomial_shift_eq_sInf_binomial {r : ℕ} (hr : 1 ≤ r) :
    sInf {y : ℝ | ∃ n ≥ 1,
      y = (binomial (n + r - 1) (pascalRatioUnitInterval r n)).real (Set.Ici r)} =
    sInf {y : ℝ | ∃ m ≥ r,
      y = (binomial m (pascalRatioUnitInterval r (m + 1 - r))).real (Set.Ici r)} := by
  congr 1
  ext y
  simp only [mem_ofPred_eq]
  constructor
  · rintro ⟨n, hn, rfl⟩
    refine ⟨n + r - 1, by omega, ?_⟩
    have hidx : n + r - 1 + 1 - r = n := by omega
    rw [hidx]
  · rintro ⟨m, hm, rfl⟩
    refine ⟨m + 1 - r, by omega, ?_⟩
    have hidx : m + 1 - r + r - 1 = m := by omega
    rw [hidx]

/-- Base value `a_r(r) = (r / (r + 1)) ^ r` (`main.tex:224, 294`). -/
theorem pascalEndpointSeq_self (r : ℕ) :
    pascalEndpointSeq r r = ((r : ℝ) / ((r : ℝ) + 1)) ^ r := by
  rw [pascalEndpointSeq_apply, Finset.Icc_self, Finset.sum_singleton]; simp

/-- Equivalence between the referee's Pascal infimum conjecture (`\label{4.1}`, `\label{4.4}`)
and the endpoint-sequence formulation (`\label{4.6}`, `main.tex:292-295`). -/
theorem pascalInfConjecture_iff_sInf_pascalEndpointSeq :
    pascalInfConjecture ↔
      ∀ (r : ℕ), 1 ≤ r →
        sInf {y : ℝ | ∃ n ≥ r, y = pascalEndpointSeq r n} =
          ((r : ℝ) / ((r : ℝ) + 1)) ^ r := by
  rw [pascalInfConjecture_def]
  refine forall₂_congr fun r hr ↦ ?_
  have hset :
      {y : ℝ | ∃ p ∈ Set.Ioc (0 : ℝ) 1,
        y = (shiftedPascalMeasure r p).real {j : ℕ | (j : ℝ) ≤ (r : ℝ) / p}} =
      pascalProbLeMean r '' Set.Ioc (0 : ℝ) 1 := by
    ext y; simp only [mem_ofPred_eq, mem_image]
    exact ⟨fun ⟨p, hp, h⟩ ↦ ⟨p, hp, h ▸ (shiftedPascalMeasure_real_le_mean_eq hr hp.1 hp.2).symm⟩,
      fun ⟨p, hp, h⟩ ↦ ⟨p, hp, h ▸ (shiftedPascalMeasure_real_le_mean_eq hr hp.1 hp.2).symm⟩⟩
  rw [hset, sInf_pascalProbLeMean_eq_sInf_pascalEndpointSeq hr]

end Papers.arxiv_2210_16515
