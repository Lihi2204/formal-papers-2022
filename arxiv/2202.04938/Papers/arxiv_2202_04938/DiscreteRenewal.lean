module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Émilie Charlier, Célia Cisternino, Manon
   Stipulanti, "A full characterization of Bertrand numeration systems", arXiv:2202.04938,
   https://arxiv.org/abs/2202.04938. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import TauCeti.Probability.Renewal.Lattice.Blackwell
public import TauCeti.Probability.Renewal.Lattice.Renewal

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Discrete Renewal Theorem and Asymptotic Bertrand Ratios

This module formalizes the discrete renewal theorem for nonnegative sequences on $\mathbb{N}$
by embedding the step weights into an atomic probability measure on $[0, \infty)$ with greatest
lattice span $1$ and applying the lattice renewal theorem of `TauCeti.Probability.Renewal`. It
also provides an unconditional variant without the boundedness hypothesis on $u$ and applies it
to establish the asymptotic limit and dominant root property for Bertrand numeration systems.

## Main declarations

- `Papers.arxiv_2202_04938.renewal_limit_of_nonneg`: discrete renewal limit without a prior
  boundedness assumption on the sequence $u$.
- `Papers.arxiv_2202_04938.renewal_theorem`: the discrete renewal theorem for bounded sequences.
- `Papers.arxiv_2202_04938.tendsto_bertrand_quotient_pow_and_ratio`: convergence of
  $U(i) / \beta^i$ and the consecutive ratio $U(i + 1) / U(i) \to \beta$ for Bertrand systems.

## Source correspondence

In `paper.tex` (`arXiv:2202.04938`):

- Theorem 1: `Papers.arxiv_2202_04938.renewal_theorem` (alongside the
  boundedness-free variant `Papers.arxiv_2202_04938.renewal_limit_of_nonneg`).
- Equation (4) and Theorem 2 (items c and d):
  `Papers.arxiv_2202_04938.tendsto_bertrand_quotient_pow_and_ratio`.
-/

@[expose] public section

namespace Papers.arxiv_2202_04938

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

private noncomputable def renewalMeasureOfSeq (c : ℕ → ℝ) : Measure ℝ≥0 :=
  Measure.sum fun n : ℕ ↦ ENNReal.ofReal (c n) • Measure.dirac (n : ℝ≥0)

private lemma renewalMeasureOfSeq_apply_singleton_nat (c : ℕ → ℝ) (n : ℕ) :
    renewalMeasureOfSeq c {(n : ℝ≥0)} = ENNReal.ofReal (c n) := by
  rw [renewalMeasureOfSeq, Measure.sum_apply_of_countable]
  rw [tsum_eq_single n]
  · simp
  · intro k hk
    have hne : (n : ℝ≥0) ≠ (k : ℝ≥0) := by
      exact_mod_cast hk.symm
    simp [Measure.dirac_apply' _ (measurableSet_singleton _), hne]

private lemma isProbabilityMeasure_renewalMeasureOfSeq {c : ℕ → ℝ}
    (hc_nonneg : ∀ n, 0 ≤ c n) (hc_sum : HasSum c 1) :
    IsProbabilityMeasure (renewalMeasureOfSeq c) := by
  refine ⟨?_⟩
  rw [renewalMeasureOfSeq, Measure.sum_apply_of_countable]
  simp_rw [smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg hc_nonneg hc_sum.summable, hc_sum.tsum_eq,
    ENNReal.ofReal_one]

private lemma isLatticeSpan_one_renewalMeasureOfSeq (c : ℕ → ℝ) :
    (renewalMeasureOfSeq c).IsLatticeSpan 1 := by
  refine ⟨one_pos, mem_ae_iff.2 ?_⟩
  rw [renewalMeasureOfSeq, Measure.sum_apply_of_countable]
  refine tsum_eq_zero_iff.2 fun n ↦ ?_
  simp

private lemma exists_pos_of_setGcd_eq_one {c : ℕ → ℝ}
    (hgcd : Nat.setGcd {n : ℕ | 0 < c n} = 1) :
    ∃ n : ℕ, 0 < n ∧ 0 < c n := by
  obtain ⟨n, hn_mem, hn_ne⟩ := Nat.exists_ne_zero_of_setGcd_ne_zero (hgcd ▸ one_ne_zero)
  exact ⟨n, Nat.pos_of_ne_zero hn_ne, hn_mem⟩

private lemma setGcd_pos_eq_one {c : ℕ → ℝ}
    (hgcd : Nat.setGcd {n : ℕ | 0 < c n} = 1) :
    Nat.setGcd {n : ℕ | 0 < n ∧ 0 < c n} = 1 := by
  refine Nat.dvd_one.1 ?_
  rw [← hgcd, Nat.dvd_setGcd_iff]
  intro m hm
  by_cases hm0 : m = 0
  · simp [hm0]
  · exact Nat.setGcd_dvd_of_mem ⟨Nat.pos_of_ne_zero hm0, hm⟩

private lemma isGreatest_isLatticeSpan_one_renewalMeasureOfSeq {c : ℕ → ℝ}
    (hc_nonneg : ∀ n, 0 ≤ c n) (hc_sum : HasSum c 1)
    (hgcd : Nat.setGcd {n : ℕ | 0 < c n} = 1) :
    IsGreatest {b | (renewalMeasureOfSeq c).IsLatticeSpan b} 1 := by
  have := isProbabilityMeasure_renewalMeasureOfSeq hc_nonneg hc_sum
  refine Measure.isGreatest_setOf_isLatticeSpan_iff.2
    ⟨isLatticeSpan_one_renewalMeasureOfSeq c, ?_⟩
  have hset : {n : ℕ | 0 < n ∧ 0 < renewalMeasureOfSeq c {(n : ℝ≥0) * 1}} =
      {n : ℕ | 0 < n ∧ 0 < c n} := by
    ext n
    simp [mul_one, renewalMeasureOfSeq_apply_singleton_nat, ENNReal.ofReal_pos]
  rw [hset]
  exact setGcd_pos_eq_one hgcd

private lemma lintegral_renewalMeasureOfSeq {c : ℕ → ℝ} (hc_nonneg : ∀ n, 0 ≤ c n) :
    ∫⁻ t, (t : ℝ≥0∞) ∂(renewalMeasureOfSeq c) =
      ∑' n : ℕ, ENNReal.ofReal ((n : ℝ) * c n) := by
  rw [renewalMeasureOfSeq, lintegral_sum_measure]
  refine tsum_congr fun n ↦ ?_
  rw [lintegral_smul_measure, lintegral_dirac' _ measurable_coe_nnreal_ennreal]
  rw [smul_eq_mul, ENNReal.coe_natCast, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (hc_nonneg n), mul_comm]

private lemma inv_tsum_ofReal_toReal {c : ℕ → ℝ} (hc_nonneg : ∀ n, 0 ≤ c n)
    (hgcd : Nat.setGcd {n : ℕ | 0 < c n} = 1) :
    ((∑' n : ℕ, ENNReal.ofReal ((n : ℝ) * c n))⁻¹).toReal =
      @ite ℝ (Summable (fun n : ℕ ↦ (n : ℝ) * c n)) (Classical.propDecidable _)
        (∑' n : ℕ, (n : ℝ) * c n)⁻¹ 0 := by
  by_cases hsum : Summable (fun n : ℕ ↦ (n : ℝ) * c n)
  · rw [ite_eq_left hsum]
    have hnn : ∀ n : ℕ, 0 ≤ (n : ℝ) * c n :=
      fun n ↦ mul_nonneg (Nat.cast_nonneg n) (hc_nonneg n)
    obtain ⟨m, hm_pos, hm_c⟩ := exists_pos_of_setGcd_eq_one hgcd
    have hm_term : 0 < (m : ℝ) * c m := mul_pos (Nat.cast_pos.2 hm_pos) hm_c
    have hS_pos : 0 < ∑' n : ℕ, (n : ℝ) * c n :=
      lt_of_lt_of_le hm_term (hsum.le_tsum m fun k _ ↦ hnn k)
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum,
      ← ENNReal.ofReal_inv_of_pos hS_pos, ENNReal.toReal_ofReal (inv_nonneg.2 hS_pos.le)]
  · rw [ite_eq_right hsum]
    have htop : (∑' n : ℕ, ENNReal.ofReal ((n : ℝ) * c n)) = ⊤ := by
      by_contra hne
      have hreal := ENNReal.summable_toReal hne
      have heq : (fun n : ℕ ↦ (ENNReal.ofReal ((n : ℝ) * c n)).toReal) =
          fun n : ℕ ↦ (n : ℝ) * c n := funext fun n ↦
        ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg n) (hc_nonneg n))
      rw [heq] at hreal
      exact hsum hreal
    rw [htop, ENNReal.inv_top, ENNReal.toReal_zero]

private lemma tendsto_renewalMeasureOfSeq_real_singleton {c : ℕ → ℝ}
    (hc_nonneg : ∀ n, 0 ≤ c n) (hc_sum : HasSum c 1)
    (hgcd : Nat.setGcd {n : ℕ | 0 < c n} = 1) :
    Filter.Tendsto (fun n : ℕ ↦ (renewalMeasureOfSeq c).renewalMeasure.real {(n : ℝ≥0)})
      Filter.atTop
      (nhds (@ite ℝ (Summable (fun n : ℕ ↦ (n : ℝ) * c n)) (Classical.propDecidable _)
        (∑' n : ℕ, (n : ℝ) * c n)⁻¹ 0)) := by
  have := isProbabilityMeasure_renewalMeasureOfSeq hc_nonneg hc_sum
  have hspan := isLatticeSpan_one_renewalMeasureOfSeq c
  have hmax := isGreatest_isLatticeSpan_one_renewalMeasureOfSeq hc_nonneg hc_sum hgcd
  have hlim := hspan.tendsto_renewalMeasure_real_mul hmax
  simp only [mul_one, NNReal.coe_one, one_mul] at hlim
  rw [lintegral_renewalMeasureOfSeq hc_nonneg, inv_tsum_ofReal_toReal hc_nonneg hgcd] at hlim
  exact hlim

private lemma renewalMeasureOfSeq_singleton_rec {c : ℕ → ℝ}
    (hc_nonneg : ∀ n, 0 ≤ c n) (hc_sum : HasSum c 1)
    (hF0 : renewalMeasureOfSeq c {0} < 1) (n : ℕ) :
    (renewalMeasureOfSeq c).renewalMeasure.real {(n : ℝ≥0)} =
      (if n = 0 then 1 else 0) +
        ∑ k ∈ Finset.range (n + 1),
          c k * (renewalMeasureOfSeq c).renewalMeasure.real {((n - k : ℕ) : ℝ≥0)} := by
  let F := renewalMeasureOfSeq c
  have := isProbabilityMeasure_renewalMeasureOfSeq hc_nonneg hc_sum
  have hspan : F.IsLatticeSpan 1 := isLatticeSpan_one_renewalMeasureOfSeq c
  have := F.isLocallyFiniteMeasure_renewalMeasure hF0
  let ν := F.map (fun x : ℝ≥0 ↦ ⌊x / 1⌋₊)
  have hmass (m : ℕ) : F.renewalMeasure {(m : ℝ≥0)} = ν.renewalMeasure {m} := by
    simpa only [mul_one] using hspan.renewalMeasure_apply_mul m
  have hν (k : ℕ) : ν {k} = ENNReal.ofReal (c k) := by
    rw [hspan.map_floor_div_apply_singleton k, mul_one,
      renewalMeasureOfSeq_apply_singleton_nat c k]
  have heq : F.renewalMeasure {(n : ℝ≥0)} =
      Measure.dirac (0 : ℕ) {n} +
        ∑ k ∈ Finset.range (n + 1),
          ENNReal.ofReal (c k) * F.renewalMeasure {((n - k : ℕ) : ℝ≥0)} := by
    rw [hmass n, Measure.renewalMeasure_eq_dirac_add_conv, _root_.add_apply,
      Measure.conv_apply_singleton_nat]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hν k, ← hmass (n - k)]
  have hfin (m : ℕ) : F.renewalMeasure {(m : ℝ≥0)} ≠ ⊤ := measure_singleton_lt_top.ne
  have hsum_fin : (∑ k ∈ Finset.range (n + 1),
      ENNReal.ofReal (c k) * F.renewalMeasure {((n - k : ℕ) : ℝ≥0)}) ≠ ⊤ := by
    refine ENNReal.sum_lt_top.2 (fun k _ ↦ ?_) |>.ne
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hfin (n - k)).lt_top
  have hdirac_fin : Measure.dirac (0 : ℕ) {n} ≠ ⊤ := by
    by_cases hn : n = 0 <;> simp [hn]
  have hreal := congrArg ENNReal.toReal heq
  rw [← Measure.real_def, ENNReal.toReal_add hdirac_fin hsum_fin,
    ENNReal.toReal_sum (fun k _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin (n - k)))]
    at hreal
  rw [hreal]
  have hdirac_real : (Measure.dirac (0 : ℕ) {n}).toReal = if n = 0 then 1 else 0 := by
    by_cases hn : n = 0 <;> simp [hn]
  rw [hdirac_real]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hc_nonneg k), ← Measure.real_def]

private lemma zero_lt_one_sub_of_hasSum_of_setGcd {c : ℕ → ℝ}
    (hc_nonneg : ∀ n, 0 ≤ c n) (hc_sum : HasSum c 1)
    (hgcd : Nat.setGcd {n : ℕ | 0 < c n} = 1) :
    c 0 < 1 := by
  obtain ⟨m, hm_pos, hm_c⟩ := exists_pos_of_setGcd_eq_one hgcd
  have hle : c 0 + c m ≤ 1 := by
    have hsum_le := hc_sum.summable.sum_le_tsum ({0, m} : Finset ℕ)
      (fun k _ ↦ hc_nonneg k)
    rw [Finset.sum_pair hm_pos.ne, hc_sum.tsum_eq] at hsum_le
    exact hsum_le
  linarith

private lemma conv_eq_of_rec {c d f u : ℕ → ℝ}
    (hc0 : c 0 < 1)
    (hfrec : ∀ n : ℕ, f n = (if n = 0 then 1 else 0) +
      ∑ k ∈ Finset.range (n + 1), c k * f (n - k))
    (hrec : ∀ n : ℕ, u n = d n + ∑ k ∈ Finset.range (n + 1), c k * u (n - k))
    (n : ℕ) :
    u n = ∑ k ∈ Finset.range (n + 1), d k * f (n - k) := by
  let v : ℕ → ℝ := fun m ↦ ∑ k ∈ Finset.range (m + 1), d k * f (m - k)
  have hvrec (m : ℕ) : v m = d m + ∑ k ∈ Finset.range (m + 1), c k * v (m - k) := by
    have hswap : (∑ k ∈ Finset.range (m + 1),
          c k * ∑ j ∈ Finset.range (m - k + 1), d j * f (m - k - j)) =
        ∑ j ∈ Finset.range (m + 1),
          d j * ∑ k ∈ Finset.range (m - j + 1), c k * f (m - j - k) := by
      simp_rw [Finset.mul_sum]
      let T : Finset (ℕ × ℕ) :=
        (Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter fun p ↦ p.1 + p.2 ≤ m
      have h1 : (∑ k ∈ Finset.range (m + 1),
            ∑ j ∈ Finset.range (m - k + 1), c k * (d j * f (m - k - j))) =
          ∑ p ∈ T, c p.1 * (d p.2 * f (m - p.1 - p.2)) := by
        rw [Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk' : k ≤ m := Nat.le_of_lt_succ (Finset.mem_range.1 hk)
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun j _ ↦ rfl
        ext j
        simp only [Finset.mem_range, Finset.mem_filter]
        omega
      have h2 : (∑ j ∈ Finset.range (m + 1),
            ∑ k ∈ Finset.range (m - j + 1), d j * (c k * f (m - j - k))) =
          ∑ p ∈ T, c p.1 * (d p.2 * f (m - p.1 - p.2)) := by
        rw [Finset.sum_filter, Finset.sum_product_right]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj' : j ≤ m := Nat.le_of_lt_succ (Finset.mem_range.1 hj)
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun k _ ↦ by
          rw [Nat.sub_right_comm]; ring
        ext k
        simp only [Finset.mem_range, Finset.mem_filter]
        omega
      exact h1.trans h2.symm
    have hinner (j : ℕ) (hj : j ∈ Finset.range (m + 1)) :
        ∑ k ∈ Finset.range (m - j + 1), c k * f (m - j - k) =
          f (m - j) - if m - j = 0 then 1 else 0 := by
      linarith [hfrec (m - j)]
    calc
      v m = ∑ j ∈ Finset.range (m + 1), d j * f (m - j) := rfl
      _ = d m + ∑ j ∈ Finset.range (m + 1),
            d j * (f (m - j) - if m - j = 0 then 1 else 0) := by
          have hsub : (∑ j ∈ Finset.range (m + 1),
                d j * (if m - j = 0 then (1 : ℝ) else 0)) = d m := by
            rw [Finset.sum_eq_single m]
            · simp
            · intro j hj hne
              have hj' : j ≤ m := Nat.le_of_lt_succ (Finset.mem_range.1 hj)
              have hnz : m - j ≠ 0 := by omega
              simp [hnz]
            · intro hmem
              simp at hmem
          simp_rw [mul_sub, Finset.sum_sub_distrib, hsub]
          ring
      _ = d m + ∑ j ∈ Finset.range (m + 1),
            d j * ∑ k ∈ Finset.range (m - j + 1), c k * f (m - j - k) := by
          congr 1
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [hinner j hj]
      _ = d m + ∑ k ∈ Finset.range (m + 1), c k * v (m - k) := by
          rw [hswap]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hdiff : (1 - c 0) * u n = (1 - c 0) * v n := by
      have hu' := hrec n
      have hv' := hvrec n
      rw [Finset.sum_range_succ'] at hu' hv'
      simp only [Nat.sub_zero] at hu' hv'
      have hsum_eq : (∑ k ∈ Finset.range n, c (k + 1) * u (n - (k + 1))) =
          ∑ k ∈ Finset.range n, c (k + 1) * v (n - (k + 1)) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk' : k < n := Finset.mem_range.1 hk
        rw [ih (n - (k + 1)) (by omega)]
      linarith
    exact mul_left_cancel₀ (sub_ne_zero.2 hc0.ne') hdiff

private noncomputable def natLift (seq : ℕ → ℝ) (t : ℝ≥0) : ℝ :=
  if (⌊t⌋₊ : ℝ≥0) = t then seq ⌊t⌋₊ else 0

private lemma natLift_natCast (seq : ℕ → ℝ) (n : ℕ) : natLift seq (n : ℝ≥0) = seq n := by
  simp [natLift]

private lemma measurable_natLift (seq : ℕ → ℝ) : Measurable (natLift seq) := by
  have hmeas_eq : MeasurableSet {t : ℝ≥0 | (⌊t⌋₊ : ℝ≥0) = t} :=
    measurableSet_eq_fun ((measurable_of_countable _).comp (by fun_prop)) measurable_id
  exact Measurable.ite hmeas_eq ((measurable_of_countable seq).comp (by fun_prop))
    measurable_const

private lemma renewalConv_of_isLatticeSpan_one {μ : Measure ℝ≥0}
    (hμ : μ.IsLatticeSpan 1) (hfin : ∀ t, μ (Iic t) ≠ ∞)
    {ϕ : ℝ≥0 → ℝ} (hϕ : Measurable ϕ) (hϕb : ∀ t, ∃ C, ∀ s ≤ t, |ϕ s| ≤ C)
    (t : ℝ≥0) :
    TauCeti.Probability.renewalConv ϕ μ t =
      ∑ k ∈ Finset.range (⌊t⌋₊ + 1), μ.real {(k : ℝ≥0)} * ϕ (t - k) := by
  let ν := μ.map (fun x : ℝ≥0 ↦ ⌊x / 1⌋₊)
  let g : ℝ≥0 → ℝ := (Iic t).indicator fun s ↦ ϕ (t - s)
  have hint_on : IntegrableOn (fun s ↦ ϕ (t - s)) (Iic t) μ := by
    obtain ⟨C, hC⟩ := hϕb t
    exact TauCeti.Probability.integrableOn_Iic_sub hϕ hC (hfin t)
  have hint : Integrable g μ := (integrable_indicator_iff measurableSet_Iic).2 hint_on
  have hmap : ν.map (fun k : ℕ ↦ (k : ℝ≥0)) = μ := by
    simpa only [mul_one] using hμ.map_mul_map_floor_div
  have hint_map : Integrable (fun k : ℕ ↦ g (k : ℝ≥0)) ν := by
    rw [← hmap] at hint
    exact hint.comp_measurable (measurable_of_countable _)
  conv_lhs =>
    rw [TauCeti.Probability.renewalConv_eq_integral_indicator, ← hmap,
      integral_map (measurable_of_countable _).aemeasurable
        (hmap.symm ▸ hint.aestronglyMeasurable),
      integral_countable hint_map]
  have hsupp : ∀ k : ℕ, k ∉ Finset.range (⌊t⌋₊ + 1) →
      ν.real {k} • g (k : ℝ≥0) = 0 := by
    intro k hk
    have hgt : t < (k : ℝ≥0) := by
      have hk' : ⌊t⌋₊ < k := by
        simpa [Finset.mem_range] using hk
      exact (Nat.floor_lt (bot_le : (0 : ℝ≥0) ≤ t)).1 hk'
    have hnot : (k : ℝ≥0) ∉ Iic t := fun h ↦ hgt.not_ge h
    simp [g, hnot]
  rw [tsum_eq_sum hsupp]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hle : (k : ℝ≥0) ≤ t := Nat.le_of_lt_succ (Finset.mem_range.1 hk) |>
    fun h ↦ (Nat.le_floor_iff (bot_le : (0 : ℝ≥0) ≤ t)).1 h
  have hν_real : ν.real {k} = μ.real {(k : ℝ≥0)} := by
    simp only [Measure.real_def]
    congr 1
    simpa only [ν, mul_one] using hμ.map_floor_div_apply_singleton k
  simp only [smul_eq_mul, hν_real, g, indicator_of_mem (mem_Iic.2 hle)]

private lemma tendsto_conv_of_tendsto {d f : ℕ → ℝ} {L : ℝ}
    (hf_nonneg : ∀ n, 0 ≤ f n) (hf_lim : Filter.Tendsto f Filter.atTop (nhds L))
    (hd_nonneg : ∀ k, 0 ≤ d k) (hd_sum : Summable d) :
    Filter.Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1), d k * f (n - k))
      Filter.atTop (nhds ((∑' k : ℕ, d k) * L)) := by
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 hf_lim 1 one_pos
  let B : ℝ := 1 + |L| + ∑ k ∈ Finset.range N₀, f k
  have hB_pos : 0 < B := by
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range N₀, f k :=
      Finset.sum_nonneg fun k _ ↦ hf_nonneg k
    linarith [abs_nonneg L]
  have hf_le : ∀ n, f n ≤ B := by
    intro n
    by_cases hn : n < N₀
    · have hle : f n ≤ ∑ k ∈ Finset.range N₀, f k :=
        Finset.single_le_sum (fun k _ ↦ hf_nonneg k) (Finset.mem_range.2 hn)
      linarith [abs_nonneg L]
    · have hdist := hN₀ n (not_lt.1 hn)
      rw [Real.dist_eq] at hdist
      have hf' : f n ≤ |L| + 1 := by
        linarith [(abs_sub_le_iff.1 hdist.le).1, le_abs_self L]
      have hsum_nn : 0 ≤ ∑ k ∈ Finset.range N₀, f k :=
        Finset.sum_nonneg fun k _ ↦ hf_nonneg k
      linarith
  let D : ℝ := ∑' k : ℕ, d k
  have hD_nonneg : 0 ≤ D := tsum_nonneg hd_nonneg
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hBL_pos : 0 < B + |L| + 1 := by linarith [abs_nonneg L]
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 hd_sum.hasSum.tendsto_sum_nat
    ((ε / 2) / (B + |L| + 1)) (div_pos (half_pos hε) hBL_pos)
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.1 hf_lim
    ((ε / 2) / (D + 1)) (div_pos (half_pos hε) (by linarith))
  refine ⟨K + M, fun n hn ↦ ?_⟩
  have hKn : K ≤ n + 1 := by omega
  have hsplit : (∑ k ∈ Finset.range (n + 1), d k * f (n - k)) =
      (∑ k ∈ Finset.range K, d k * f (n - k)) +
        ∑ k ∈ Finset.Ico K (n + 1), d k * f (n - k) := by
    rw [← Finset.sum_range_add_sum_Ico _ hKn]
  have hdiff_eq : (∑ k ∈ Finset.range (n + 1), d k * f (n - k)) - D * L =
      (∑ k ∈ Finset.range K, d k * (f (n - k) - L)) +
        (∑ k ∈ Finset.Ico K (n + 1), d k * f (n - k)) -
        (D - ∑ k ∈ Finset.range K, d k) * L := by
    have hK_mul : (∑ k ∈ Finset.range K, d k) * L = ∑ k ∈ Finset.range K, d k * L :=
      Finset.sum_mul _ _ _
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [← hK_mul, hsplit]
    ring
  have htail_sum_le : ∑ k ∈ Finset.Ico K (n + 1), d k ≤ D - ∑ k ∈ Finset.range K, d k := by
    have hle : ∑ k ∈ Finset.range (n + 1), d k ≤ D :=
      hd_sum.sum_le_tsum (Finset.range (n + 1)) fun k _ ↦ hd_nonneg k
    rw [← Finset.sum_range_add_sum_Ico _ hKn] at hle
    linarith
  have hK_dist : D - ∑ k ∈ Finset.range K, d k < (ε / 2) / (B + |L| + 1) := by
    have h1 := hK K le_rfl
    rw [Real.dist_eq, abs_sub_comm] at h1
    exact (le_abs_self _).trans_lt h1
  have hD_tail_nn : 0 ≤ D - ∑ k ∈ Finset.range K, d k := by
    have hle : ∑ k ∈ Finset.range K, d k ≤ D :=
      hd_sum.sum_le_tsum (Finset.range K) fun k _ ↦ hd_nonneg k
    linarith
  have hpart1 : |∑ k ∈ Finset.range K, d k * (f (n - k) - L)| < ε / 2 := by
    have hbound : |∑ k ∈ Finset.range K, d k * (f (n - k) - L)| ≤
        ∑ k ∈ Finset.range K, d k * |f (n - k) - L| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [abs_mul, abs_of_nonneg (hd_nonneg k)]
    have hterm_le : ∑ k ∈ Finset.range K, d k * |f (n - k) - L| ≤
        (∑ k ∈ Finset.range K, d k) * ((ε / 2) / (D + 1)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk' : k < K := Finset.mem_range.1 hk
      have hnk : M ≤ n - k := by omega
      have hfm := hM (n - k) hnk
      rw [Real.dist_eq] at hfm
      exact mul_le_mul_of_nonneg_left hfm.le (hd_nonneg k)
    have hSK_le : ∑ k ∈ Finset.range K, d k ≤ D :=
      hd_sum.sum_le_tsum (Finset.range K) fun k _ ↦ hd_nonneg k
    have hstep : (∑ k ∈ Finset.range K, d k) * ((ε / 2) / (D + 1)) < ε / 2 := by
      calc (∑ k ∈ Finset.range K, d k) * ((ε / 2) / (D + 1))
          ≤ D * ((ε / 2) / (D + 1)) :=
            mul_le_mul_of_nonneg_right hSK_le (div_nonneg (half_pos hε).le (by linarith))
        _ < (D + 1) * ((ε / 2) / (D + 1)) :=
            mul_lt_mul_of_pos_right (lt_add_one D) (div_pos (half_pos hε) (by linarith))
        _ = ε / 2 := mul_div_cancel₀ _ (by linarith)
    exact hbound.trans_lt (hterm_le.trans_lt hstep)
  have hpart2 : |∑ k ∈ Finset.Ico K (n + 1), d k * f (n - k)| ≤
      (D - ∑ k ∈ Finset.range K, d k) * B := by
    have hnn : 0 ≤ ∑ k ∈ Finset.Ico K (n + 1), d k * f (n - k) :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (hd_nonneg k) (hf_nonneg (n - k))
    rw [abs_of_nonneg hnn]
    calc ∑ k ∈ Finset.Ico K (n + 1), d k * f (n - k)
        ≤ ∑ k ∈ Finset.Ico K (n + 1), d k * B :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hf_le (n - k)) (hd_nonneg k)
      _ = (∑ k ∈ Finset.Ico K (n + 1), d k) * B := (Finset.sum_mul _ _ _).symm
      _ ≤ (D - ∑ k ∈ Finset.range K, d k) * B :=
          mul_le_mul_of_nonneg_right htail_sum_le hB_pos.le
  have hpart3 : |(D - ∑ k ∈ Finset.range K, d k) * L| =
      (D - ∑ k ∈ Finset.range K, d k) * |L| := by
    rw [abs_mul, abs_of_nonneg hD_tail_nn]
  rw [Real.dist_eq, hdiff_eq]
  have htri : |∑ k ∈ Finset.range K, d k * (f (n - k) - L) +
        ∑ k ∈ Finset.Ico K (n + 1), d k * f (n - k) -
        (D - ∑ k ∈ Finset.range K, d k) * L| ≤
      |∑ k ∈ Finset.range K, d k * (f (n - k) - L)| +
        |∑ k ∈ Finset.Ico K (n + 1), d k * f (n - k)| +
        |(D - ∑ k ∈ Finset.range K, d k) * L| := by
    have hterm : ∑ k ∈ Finset.range K, d k * (f (n - k) - L) +
          ∑ k ∈ Finset.Ico K (n + 1), d k * f (n - k) -
          (D - ∑ k ∈ Finset.range K, d k) * L =
        (∑ k ∈ Finset.range K, d k * (f (n - k) - L) +
          ∑ k ∈ Finset.Ico K (n + 1), d k * f (n - k)) +
          -((D - ∑ k ∈ Finset.range K, d k) * L) := sub_eq_add_neg _ _
    rw [hterm]
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (abs_neg _).le)
  have htail_tot : (D - ∑ k ∈ Finset.range K, d k) * B +
      (D - ∑ k ∈ Finset.range K, d k) * |L| < ε / 2 := by
    calc (D - ∑ k ∈ Finset.range K, d k) * B +
          (D - ∑ k ∈ Finset.range K, d k) * |L|
        = (D - ∑ k ∈ Finset.range K, d k) * (B + |L|) := by ring
      _ ≤ (D - ∑ k ∈ Finset.range K, d k) * (B + |L| + 1) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hD_tail_nn
      _ < ((ε / 2) / (B + |L| + 1)) * (B + |L| + 1) :=
          mul_lt_mul_of_pos_right hK_dist hBL_pos
      _ = ε / 2 := div_mul_cancel₀ _ hBL_pos.ne'
  linarith

/-- Discrete renewal limit for nonnegative sequences `c` and `d` without assuming prior
boundedness of `u`: if `c n ≥ 0`, `∑ c n = 1`, `gcd {n | c n > 0} = 1`, `d n ≥ 0`, `d` is
summable, and `u n = d n + ∑ k ≤ n, c k * u (n - k)`, then `u n` converges to
`(∑' n, d n) * (∑' n, n * c n)⁻¹` (interpreted as `0` if `∑' n, n * c n` diverges). -/
theorem renewal_limit_of_nonneg {c d u : ℕ → ℝ}
    (hc_nonneg : ∀ n, 0 ≤ c n) (hd_nonneg : ∀ n, 0 ≤ d n)
    (hgcd : Nat.setGcd {n : ℕ | 0 < c n} = 1)
    (hrec : ∀ n : ℕ, u n = d n + ∑ k ∈ Finset.range (n + 1), c k * u (n - k))
    (hc_sum : HasSum c 1) (hd_sum : Summable d) :
    Filter.Tendsto u Filter.atTop
      (nhds ((∑' n : ℕ, d n) *
        @ite ℝ (Summable (fun n : ℕ ↦ (n : ℝ) * c n)) (Classical.propDecidable _)
          (∑' n : ℕ, (n : ℝ) * c n)⁻¹ 0)) := by
  have := isProbabilityMeasure_renewalMeasureOfSeq hc_nonneg hc_sum
  have hmax := isGreatest_isLatticeSpan_one_renewalMeasureOfSeq hc_nonneg hc_sum hgcd
  have hF0 : renewalMeasureOfSeq c {0} < 1 :=
    Measure.measure_singleton_zero_lt_one_of_isGreatest_isLatticeSpan hmax
  have hc0 : c 0 < 1 := zero_lt_one_sub_of_hasSum_of_setGcd hc_nonneg hc_sum hgcd
  let f : ℕ → ℝ := fun n ↦ (renewalMeasureOfSeq c).renewalMeasure.real {(n : ℝ≥0)}
  have hfrec : ∀ n : ℕ, f n = (if n = 0 then 1 else 0) +
      ∑ k ∈ Finset.range (n + 1), c k * f (n - k) :=
    renewalMeasureOfSeq_singleton_rec hc_nonneg hc_sum hF0
  have hu_eq : u = fun n ↦ ∑ k ∈ Finset.range (n + 1), d k * f (n - k) :=
    funext (conv_eq_of_rec hc0 hfrec hrec)
  rw [hu_eq]
  exact tendsto_conv_of_tendsto (fun _ ↦ measureReal_nonneg)
    (tendsto_renewalMeasureOfSeq_real_singleton hc_nonneg hc_sum hgcd) hd_nonneg hd_sum

/-- **Discrete Renewal Theorem** (`\label{Thm : Renewal}`): let `c, d, u : ℕ → ℝ` with `u`
bounded, `0 ≤ c n ≤ 1`, `0 ≤ d n`, `gcd {n | c n > 0} = 1`, `∑ c n = 1`, `∑ d n < ∞`, and
`u n = d n + ∑ k ≤ n, c k * u (n - k)`. Then `u n` tends to `(∑' n, d n) * (∑' n, n * c n)⁻¹`
(interpreted as `0` if `∑' n, n * c n` diverges). -/
theorem renewal_theorem {c d u : ℕ → ℝ}
    (hc_nonneg : ∀ n, 0 ≤ c n) (hc_le_one : ∀ n, c n ≤ 1)
    (hd_nonneg : ∀ n, 0 ≤ d n) (hu_bdd : ∃ M : ℝ, ∀ n, |u n| ≤ M)
    (hgcd : Nat.setGcd {n : ℕ | 0 < c n} = 1)
    (hrec : ∀ n : ℕ, u n = d n + ∑ k ∈ Finset.range (n + 1), c k * u (n - k))
    (hc_sum : HasSum c 1) (hd_sum : Summable d) :
    Filter.Tendsto u Filter.atTop
      (nhds ((∑' n : ℕ, d n) *
        @ite ℝ (Summable (fun n : ℕ ↦ (n : ℝ) * c n)) (Classical.propDecidable _)
          (∑' n : ℕ, (n : ℝ) * c n)⁻¹ 0)) := by
  let F := renewalMeasureOfSeq c
  have := isProbabilityMeasure_renewalMeasureOfSeq hc_nonneg hc_sum
  have hc0_ne : c 0 ≠ 1 := by
    obtain ⟨m, hm_pos, hm_c⟩ := exists_pos_of_setGcd_eq_one hgcd
    have hle := hc_sum.summable.sum_le_tsum ({0, m} : Finset ℕ) (fun k _ ↦ hc_nonneg k)
    rw [Finset.sum_pair hm_pos.ne, hc_sum.tsum_eq] at hle
    linarith
  have hc0_lt : c 0 < 1 := lt_of_le_of_ne (hc_le_one 0) hc0_ne
  have hF0 : F {0} < 1 := by
    have hF0_eq : F {0} = ENNReal.ofReal (c 0) := by
      simpa using renewalMeasureOfSeq_apply_singleton_nat c 0
    rw [hF0_eq, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 hc0_lt
  have := F.isLocallyFiniteMeasure_renewalMeasure hF0
  have hspan : F.IsLatticeSpan 1 := isLatticeSpan_one_renewalMeasureOfSeq c
  have hU_span : F.renewalMeasure.IsLatticeSpan 1 := hspan.renewalMeasure
  have hF_fin : ∀ t : ℝ≥0, F (Iic t) ≠ ∞ := fun t ↦ measure_ne_top F _
  have hU_fin : ∀ t : ℝ≥0, F.renewalMeasure (Iic t) ≠ ∞ := fun t ↦ measure_Iic_lt_top.ne
  obtain ⟨M, hM⟩ := hu_bdd
  have hgb : ∀ t : ℝ≥0, ∃ C, ∀ s ≤ t, |natLift u s| ≤ C := by
    refine fun _ ↦ ⟨max M 0, fun s _ ↦ ?_⟩
    dsimp [natLift]
    split_ifs
    · exact (hM _).trans (le_max_left _ _)
    · simp
  have hhb : ∀ t : ℝ≥0, ∃ C, ∀ s ≤ t, |natLift d s| ≤ C := by
    refine fun t ↦ ⟨∑ k ∈ Finset.range (⌊t⌋₊ + 1), d k, fun s hs ↦ ?_⟩
    dsimp [natLift]
    split_ifs
    · have hk : ⌊s⌋₊ ∈ Finset.range (⌊t⌋₊ + 1) := by
        rw [Finset.mem_range, Nat.lt_succ_iff]
        exact Nat.floor_mono hs
      rw [abs_of_nonneg (hd_nonneg _)]
      exact Finset.single_le_sum (fun k _ ↦ hd_nonneg k) hk
    · rw [abs_zero]
      exact Finset.sum_nonneg fun k _ ↦ hd_nonneg k
  have hgeq : natLift u = natLift d + TauCeti.Probability.renewalConv (natLift u) F := by
    ext t
    rw [Pi.add_apply, renewalConv_of_isLatticeSpan_one hspan hF_fin (measurable_natLift u) hgb t]
    by_cases ht : (⌊t⌋₊ : ℝ≥0) = t
    · set n := ⌊t⌋₊
      have ht' : t = (n : ℝ≥0) := ht.symm
      rw [ht', natLift_natCast, natLift_natCast]
      have hfl : ⌊(n : ℝ≥0)⌋₊ = n := Nat.floor_natCast n
      conv_lhs => rw [hrec n]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.1 hk)
      have hF_real : F.real {(k : ℝ≥0)} = c k := by
        rw [Measure.real_def, renewalMeasureOfSeq_apply_singleton_nat,
          ENNReal.toReal_ofReal (hc_nonneg k)]
      have hsub : (n : ℝ≥0) - (k : ℝ≥0) = ((n - k : ℕ) : ℝ≥0) := by
        ext; exact_mod_cast (Nat.cast_sub (R := ℤ) hk').symm
      rw [hF_real, hsub, natLift_natCast]
    · have hzero_u : natLift u t = 0 := by simp [natLift, ht]
      have hzero_d : natLift d t = 0 := by simp [natLift, ht]
      rw [hzero_u, hzero_d, zero_add]
      symm
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk_le : (k : ℝ≥0) ≤ t :=
        (Nat.le_floor_iff (bot_le : (0 : ℝ≥0) ≤ t)).1
          (Nat.le_of_lt_succ (Finset.mem_range.1 hk))
      have hnot : (⌊t - (k : ℝ≥0)⌋₊ : ℝ≥0) ≠ t - (k : ℝ≥0) := by
        intro heq
        apply ht
        have hadd : ((⌊t - (k : ℝ≥0)⌋₊ + k : ℕ) : ℝ≥0) = t := by
          push_cast
          rw [heq, tsub_add_cancel_of_le hk_le]
        rw [← hadd, Nat.floor_natCast]
      have hlift0 : natLift u (t - k) = 0 := by rw [natLift, ite_eq_right hnot]
      rw [hlift0, mul_zero]
  have hsol := TauCeti.Probability.eq_renewalConv_renewalMeasure
    (measurable_natLift d) hhb (measurable_natLift u) hgb hgeq
  let f : ℕ → ℝ := fun n ↦ F.renewalMeasure.real {(n : ℝ≥0)}
  have hu_eq : u = fun n ↦ ∑ k ∈ Finset.range (n + 1), d k * f (n - k) := by
    ext n
    have hval := congrFun hsol (n : ℝ≥0)
    rw [natLift_natCast,
      renewalConv_of_isLatticeSpan_one hU_span hU_fin (measurable_natLift d) hhb (n : ℝ≥0)]
      at hval
    have hfl : ⌊(n : ℝ≥0)⌋₊ = n := Nat.floor_natCast n
    rw [hfl] at hval
    rw [hval]
    have hterm (k : ℕ) (hk : k ∈ Finset.range (n + 1)) :
        F.renewalMeasure.real {(k : ℝ≥0)} * natLift d ((n : ℝ≥0) - k) =
          f k * d (n - k) := by
      have hk' : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.1 hk)
      have hsub : (n : ℝ≥0) - (k : ℝ≥0) = ((n - k : ℕ) : ℝ≥0) := by
        ext; exact_mod_cast (Nat.cast_sub (R := ℤ) hk').symm
      rw [hsub, natLift_natCast]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_range_reflect (fun k ↦ f k * d (n - k)) (n + 1)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.1 hk)
    have hsub : n - (n + 1 - 1 - k) = k := by omega
    have hsub2 : n + 1 - 1 - k = n - k := by omega
    rw [hsub, hsub2, mul_comm]
  rw [hu_eq]
  exact tendsto_conv_of_tendsto (fun _ ↦ measureReal_nonneg)
    (tendsto_renewalMeasureOfSeq_real_singleton hc_nonneg hc_sum hgcd) hd_nonneg hd_sum

/-- Asymptotic limit and dominant root for a Bertrand-type numeration system: if `β > 1`,
`a 0 ≥ 1`, `a` is bounded, `∑ k, a k / β ^ (k + 1) = 1`, and
`U i = (∑ j < i, a j * U (i - 1 - j)) + 1`, then `∑ i, (i + 1) * a i / β ^ (i + 1)` converges
to a positive limit `μ`, `U i / β ^ i → β / ((β - 1) * μ)`, and `U (i + 1) / U i → β`. -/
theorem tendsto_bertrand_quotient_pow_and_ratio {β : ℝ} {a U : ℕ → ℕ}
    (hβ : 1 < β) (ha0 : 1 ≤ a 0) (ha_bdd : ∃ B : ℕ, ∀ k, a k ≤ B)
    (ha_sum : HasSum (fun k : ℕ ↦ (a k : ℝ) / β ^ (k + 1)) 1)
    (hU : ∀ i : ℕ, U i = (∑ j ∈ Finset.range i, a j * U (i - 1 - j)) + 1) :
    Summable (fun i : ℕ ↦ ((i + 1 : ℕ) : ℝ) * (a i : ℝ) / β ^ (i + 1)) ∧
      0 < ∑' i : ℕ, ((i + 1 : ℕ) : ℝ) * (a i : ℝ) / β ^ (i + 1) ∧
      Filter.Tendsto (fun i : ℕ ↦ (U i : ℝ) / β ^ i) Filter.atTop
        (nhds (β / ((β - 1) * ∑' i : ℕ, ((i + 1 : ℕ) : ℝ) * (a i : ℝ) / β ^ (i + 1)))) ∧
      Filter.Tendsto (fun i : ℕ ↦ (U (i + 1) : ℝ) / (U i : ℝ)) Filter.atTop (nhds β) := by
  have hβ_pos : 0 < β := zero_lt_one.trans hβ
  have hβ_inv_nonneg : 0 ≤ β⁻¹ := inv_nonneg.2 hβ_pos.le
  have hβ_inv_lt : β⁻¹ < 1 := inv_lt_one_of_one_lt₀ hβ
  have hnorm_lt : ‖β⁻¹‖ < 1 := by
    rw [Real.norm_of_nonneg hβ_inv_nonneg]
    exact hβ_inv_lt
  obtain ⟨B, hB⟩ := ha_bdd
  have hgeom_mul : Summable (fun i : ℕ ↦ ((i + 1 : ℕ) : ℝ) * (β⁻¹) ^ (i + 1)) := by
    have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 hnorm_lt
    simpa [pow_one] using (summable_nat_add_iff 1).2 h1
  have hsum_moment :
      Summable (fun i : ℕ ↦ ((i + 1 : ℕ) : ℝ) * (a i : ℝ) / β ^ (i + 1)) := by
    refine (hgeom_mul.mul_left (B : ℝ)).of_nonneg_of_le (fun i ↦ by positivity) fun i ↦ ?_
    calc ((i + 1 : ℕ) : ℝ) * (a i : ℝ) / β ^ (i + 1)
        = (a i : ℝ) * (((i + 1 : ℕ) : ℝ) * (β⁻¹) ^ (i + 1)) := by
          rw [inv_pow, div_eq_mul_inv]; ring
      _ ≤ (B : ℝ) * (((i + 1 : ℕ) : ℝ) * (β⁻¹) ^ (i + 1)) := by
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hB i)) (by positivity)
  have hpos_moment :
      0 < ∑' i : ℕ, ((i + 1 : ℕ) : ℝ) * (a i : ℝ) / β ^ (i + 1) := by
    have h0 : 0 < ((0 + 1 : ℕ) : ℝ) * (a 0 : ℝ) / β ^ (0 + 1) := by
      have ha0_pos : (0 : ℝ) < a 0 := Nat.cast_pos.2 (Nat.lt_of_lt_of_le one_pos ha0)
      positivity
    exact lt_of_lt_of_le h0 (hsum_moment.le_tsum 0 fun k _ ↦ by positivity)
  let c : ℕ → ℝ := fun k ↦ if k = 0 then 0 else (a (k - 1) : ℝ) / β ^ k
  let d : ℕ → ℝ := fun i ↦ (β⁻¹) ^ i
  let u : ℕ → ℝ := fun i ↦ (U i : ℝ) / β ^ i
  have hc_nonneg : ∀ k, 0 ≤ c k := fun k ↦ by
    by_cases hk : k = 0
    · simp [c, hk]
    · simp only [c, hk, ↓reduceIte]
      positivity
  have hd_nonneg : ∀ i, 0 ≤ d i := fun i ↦ pow_nonneg hβ_inv_nonneg i
  have hc1_pos : 0 < c 1 := by
    have ha0_pos : (0 : ℝ) < a 0 := Nat.cast_pos.2 (Nat.lt_of_lt_of_le one_pos ha0)
    simp only [c, one_ne_zero, ↓reduceIte, Nat.sub_self, pow_one]
    positivity
  have hgcd : Nat.setGcd {k : ℕ | 0 < c k} = 1 :=
    Nat.dvd_one.1 (Nat.setGcd_dvd_of_mem hc1_pos)
  have hc_sum : HasSum c 1 := by
    rw [← hasSum_nat_add_iff' 1]
    simpa [c, Finset.sum_range_one] using ha_sum
  have hd_sum : Summable d := summable_geometric_of_lt_one hβ_inv_nonneg hβ_inv_lt
  have hrec : ∀ n : ℕ, u n = d n + ∑ k ∈ Finset.range (n + 1), c k * u (n - k) := by
    intro n
    dsimp [u, d]
    rw [Finset.sum_range_succ']
    simp only [c, ↓reduceIte, zero_mul, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel,
      Nat.sub_add_eq]
    have hU' := congrArg (Nat.cast : ℕ → ℝ) (hU n)
    push_cast at hU'
    have hβn_ne : β ^ n ≠ 0 := (pow_pos hβ_pos n).ne'
    calc (U n : ℝ) / β ^ n
        = ((∑ j ∈ Finset.range n, (a j : ℝ) * (U (n - 1 - j) : ℝ)) + 1) / β ^ n := by
          rw [hU']
      _ = (β⁻¹) ^ n + ∑ j ∈ Finset.range n,
            ((a j : ℝ) / β ^ (j + 1)) * ((U (n - j - 1) : ℝ) / β ^ (n - j - 1)) := by
          rw [add_comm, add_div, one_div, inv_pow, Finset.sum_div]
          congr 1
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hj' : j < n := Finset.mem_range.1 hj
          have hsub : n - 1 - j = n - j - 1 := Nat.sub_right_comm n 1 j
          have hexp : j + 1 + (n - j - 1) = n := by omega
          have hpow : β ^ n = β ^ (j + 1) * β ^ (n - j - 1) := by
            rw [← pow_add, hexp]
          rw [hpow, hsub]
          have h1 : β ^ (j + 1) ≠ 0 := (pow_pos hβ_pos _).ne'
          have h2 : β ^ (n - j - 1) ≠ 0 := (pow_pos hβ_pos _).ne'
          field_simp
  have hlim_raw := renewal_limit_of_nonneg hc_nonneg hd_nonneg hgcd hrec hc_sum hd_sum
  have hsum_c_moment : Summable (fun n : ℕ ↦ (n : ℝ) * c n) := by
    rw [← summable_nat_add_iff 1]
    simpa [c, mul_div_assoc] using hsum_moment
  have htsum_c_moment : (∑' n : ℕ, (n : ℝ) * c n) =
      ∑' i : ℕ, ((i + 1 : ℕ) : ℝ) * (a i : ℝ) / β ^ (i + 1) := by
    rw [hsum_c_moment.tsum_eq_zero_add]
    simp [c, mul_div_assoc]
  have htsum_d : (∑' i : ℕ, d i) = β / (β - 1) := by
    rw [tsum_geometric_of_lt_one hβ_inv_nonneg hβ_inv_lt]
    have hβ1 : β - 1 ≠ 0 := sub_ne_zero.2 hβ.ne'
    field_simp
  have hlim_val : (∑' n : ℕ, d n) *
      (@ite ℝ (Summable (fun n : ℕ ↦ (n : ℝ) * c n)) (Classical.propDecidable _)
        (∑' n : ℕ, (n : ℝ) * c n)⁻¹ 0) =
      β / ((β - 1) * ∑' i : ℕ, ((i + 1 : ℕ) : ℝ) * (a i : ℝ) / β ^ (i + 1)) := by
    rw [ite_eq_left hsum_c_moment, htsum_c_moment, htsum_d]
    have hβ1 : β - 1 ≠ 0 := sub_ne_zero.2 hβ.ne'
    field_simp
  have hlim : Filter.Tendsto u Filter.atTop
      (nhds (β / ((β - 1) * ∑' i : ℕ, ((i + 1 : ℕ) : ℝ) * (a i : ℝ) / β ^ (i + 1)))) :=
    hlim_val ▸ hlim_raw
  have hL_pos :
      0 < β / ((β - 1) * ∑' i : ℕ, ((i + 1 : ℕ) : ℝ) * (a i : ℝ) / β ^ (i + 1)) := by
    have hβ1 : 0 < β - 1 := sub_pos.2 hβ
    positivity
  have hratio : Filter.Tendsto (fun i : ℕ ↦ (U (i + 1) : ℝ) / (U i : ℝ)) Filter.atTop
      (nhds β) := by
    have hlim_shift := hlim.comp (tendsto_add_atTop_nat 1)
    have hdiv := (hlim_shift.div hlim hL_pos.ne').mul_const β
    rw [div_self hL_pos.ne', one_mul] at hdiv
    refine hdiv.congr fun i ↦ ?_
    have hUi_pos : (0 : ℝ) < U i := by
      have hUi : 1 ≤ U i := by
        rw [hU i]
        exact Nat.le_add_left 1 _
      exact Nat.cast_pos.2 (Nat.lt_of_lt_of_le one_pos hUi)
    have hβi_pos : 0 < β ^ i := pow_pos hβ_pos i
    dsimp [u, Function.comp_def]
    rw [pow_succ]
    field_simp
  exact ⟨hsum_moment, hpos_moment, hlim, hratio⟩

end Papers.arxiv_2202_04938
