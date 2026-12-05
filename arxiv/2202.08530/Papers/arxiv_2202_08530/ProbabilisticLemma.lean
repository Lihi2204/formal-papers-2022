module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noga Alon, Michael Krivelevich, Benny
   Sudakov, "Complete minors and average degree: A short proof", arXiv:2202.08530,
   https://arxiv.org/abs/2202.08530, DOI: https://doi.org/10.1002/jgt.22937. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Probability.Distributions.Uniform

/-!
# Probabilistic Dominating Transversal Lemma

Formalization of the probabilistic dominating-transversal selection lemma from Noga Alon, Michael
Krivelevich, and Benny Sudakov, *"Complete minors and average degree: A short proof"*,
arXiv:2202.08530 (`https://arxiv.org/abs/2202.08530`).

## Main declarations

- `Papers.arxiv_2202_08530.exists_dominating_transversal_subset`: for all sufficiently large `n`,
  every finite graph `H` on at most `n` vertices with minimum degree at least `n / 6` and any
  family of `t ≤ n / sqrt (log n)` vertex subsets `A j` each of size at most
  `n * exp (-sqrt (log n) / 3)` admits a vertex subset `B` of size at most `3.1 * sqrt (log n)`
  dominating all but at most `n * exp (-sqrt (log n) / 3)` vertices, meeting the complement of
  every `A j`, and inducing a subgraph `H.induce B` with at most `6` connected components.

## Source correspondence

- `main.tex`, Lemma 1:
  `Papers.arxiv_2202_08530.exists_dominating_transversal_subset` (formalizing the induced
  subgraph denoted $G[B]$ in the source text as `H.induce B`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2202_08530

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal

/-! ### Elementary Real and Exponential Estimates -/

private lemma six_le_exp_two : (6 : ℝ) ≤ Real.exp 2 := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  norm_num at h ⊢
  linarith

private lemma exp_ge_cube_div_six {y : ℝ} (hy : 0 ≤ y) : y ^ 3 / 6 ≤ Real.exp y := by
  have h := Real.sum_le_exp_of_nonneg hy 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  have h0 : 0 ≤ y ^ 0 / Nat.factorial 0 := by positivity
  have h1 : 0 ≤ y ^ 1 / Nat.factorial 1 := by positivity
  have h2 : 0 ≤ y ^ 2 / Nat.factorial 2 := by positivity
  have h3 : y ^ 3 / Nat.factorial 3 = y ^ 3 / 6 := by norm_num
  linarith

private lemma five_sixths_pow_le {x : ℝ} {s : ℕ} (hx : 3 * x ≤ s) :
    (5 / 6 : ℝ) ^ s ≤ Real.exp (-x / 2) := by
  have hbase : (5 / 6 : ℝ) ≤ Real.exp (-1 / 6) := by
    linarith [Real.add_one_le_exp (-1 / 6 : ℝ)]
  calc
    (5 / 6 : ℝ) ^ s ≤ Real.exp (-1 / 6) ^ s := pow_le_pow_left₀ (by norm_num) hbase s
    _ = Real.exp (-(s : ℝ) / 6) := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ Real.exp (-x / 2) := Real.exp_le_exp.mpr (by linarith)

private lemma exp_neg_div_six_le {x : ℝ} (hx : 60000 ≤ x) : Real.exp (-x / 6) ≤ 1 / 5 := by
  have hpos : (5 : ℝ) ≤ Real.exp (x / 6) := by linarith [Real.add_one_le_exp (x / 6)]
  rw [show (-x / 6 : ℝ) = -(x / 6) by ring, Real.exp_neg,
    inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  norm_num at hpos ⊢
  exact hpos

private lemma six_mul_exp_pow_le {n : ℕ} (hn_pos : 0 < (n : ℝ)) {x : ℝ} (hx : 60000 ≤ x)
    (hx_sq : x ^ 2 = Real.log n) {s : ℕ} (hs_lo : 3.1 * x - 1 < s) :
    (6 * Real.exp (-x / 3)) ^ s ≤ (n : ℝ)⁻¹ := by
  have hbase : (6 : ℝ) * Real.exp (-x / 3) ≤ Real.exp (2 - x / 3) := by
    have hmul : (6 : ℝ) * Real.exp (-x / 3) ≤ Real.exp 2 * Real.exp (-x / 3) :=
      mul_le_mul_of_nonneg_right six_le_exp_two (Real.exp_pos _).le
    rwa [← Real.exp_add, show (2 : ℝ) + -x / 3 = 2 - x / 3 by ring] at hmul
  have h2x : 2 - x / 3 ≤ 0 := by linarith
  have hexp_le : (s : ℝ) * (2 - x / 3) ≤ -x ^ 2 := by
    have hmul : (s : ℝ) * (2 - x / 3) ≤ (3.1 * x - 1) * (2 - x / 3) :=
      mul_le_mul_of_nonpos_right hs_lo.le h2x
    have hquad : 0 ≤ x * (x - 196) + 60 := by nlinarith
    have hid : -x ^ 2 - (3.1 * x - 1) * (2 - x / 3) = (x * (x - 196) + 60) / 30 := by ring
    linarith
  calc
    (6 * Real.exp (-x / 3)) ^ s ≤ Real.exp (2 - x / 3) ^ s :=
      pow_le_pow_left₀ (by positivity) hbase s
    _ = Real.exp ((s : ℝ) * (2 - x / 3)) := by rw [← Real.exp_nat_mul, mul_comm]
    _ ≤ Real.exp (-x ^ 2) := Real.exp_le_exp.mpr hexp_le
    _ = (n : ℝ)⁻¹ := by rw [Real.exp_neg, hx_sq, Real.exp_log hn_pos]

private lemma six_mul_sq_div_le {n : ℕ} (hn_pos : 0 < (n : ℝ)) {x : ℝ} (hx : 60000 ≤ x)
    (hn_exp : (n : ℝ) = Real.exp (x ^ 2)) {s : ℕ} (hs_hi : (s : ℝ) ≤ 3.1 * x) :
    6 * (s : ℝ) ^ 2 / (n : ℝ) ≤ 1 / 5 := by
  have hx6 : x ^ 6 / 6 ≤ (n : ℝ) := by
    rw [hn_exp, show x ^ 6 / 6 = (x ^ 2) ^ 3 / 6 by ring]
    exact exp_ge_cube_div_six (sq_nonneg x)
  have hx2 : (3600000000 : ℝ) ≤ x ^ 2 := by nlinarith
  have hx4 : (1730 : ℝ) ≤ x ^ 4 := by nlinarith
  have hs2 : (s : ℝ) ^ 2 ≤ (3.1 * x) ^ 2 := by
    have hs_nn : 0 ≤ (s : ℝ) := Nat.cast_nonneg s
    nlinarith
  have hmul4 : 288.3 * x ^ 2 ≤ (x ^ 4 / 6) * x ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg x)
  have hnum : 5 * (6 * (s : ℝ) ^ 2) ≤ (n : ℝ) := by
    calc
      5 * (6 * (s : ℝ) ^ 2) ≤ 5 * (6 * (3.1 * x) ^ 2) := by linarith
      _ = 288.3 * x ^ 2 := by ring
      _ ≤ (x ^ 4 / 6) * x ^ 2 := hmul4
      _ = x ^ 6 / 6 := by ring
      _ ≤ (n : ℝ) := hx6
  rw [div_le_iff₀ hn_pos]
  linarith

private lemma s_mul_exp_neg_div_le {s : ℕ} (hs : 180000 ≤ s) :
    (s : ℝ) * Real.exp (-(((s - 1 : ℕ) : ℝ) / 768)) ≤ 1 / 5 := by
  have hs_real : (180000 : ℝ) ≤ s := by exact_mod_cast hs
  have hm_eq : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  let y : ℝ := ((s - 1 : ℕ) : ℝ) / 768
  have hy234 : 234 ≤ y := by dsimp only [y]; rw [hm_eq]; linarith
  have hs_le_y : (s : ℝ) ≤ 1536 * y := by dsimp only [y]; rw [hm_eq]; linarith
  have hy2 : (54756 : ℝ) ≤ y ^ 2 := by nlinarith
  have hy_mul : 7680 * y ≤ (y ^ 2 / 6) * y :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hexp_ge : 5 * (s : ℝ) ≤ Real.exp y := by
    calc
      5 * (s : ℝ) ≤ 5 * (1536 * y) := by linarith
      _ = 7680 * y := by ring
      _ ≤ (y ^ 2 / 6) * y := hy_mul
      _ = y ^ 3 / 6 := by ring
      _ ≤ Real.exp y := exp_ge_cube_div_six (by linarith)
  rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos y)]
  linarith

/-! ### Uniform Product Measure Helpers on `Fin s → V` -/

private noncomputable def unifV (V : Type*) [Fintype V] [MeasurableSpace V] : Measure V :=
  Measure.uniformOfFinset Finset.univ

private lemma isProbabilityMeasure_unifV (V : Type*) [Fintype V] [Nonempty V]
    [MeasurableSpace V] [DiscreteMeasurableSpace V] : IsProbabilityMeasure (unifV V) := by
  refine ⟨?_⟩
  rw [unifV, Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, Finset.filter_true, Finset.card_univ]
  exact ENNReal.div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)

private lemma unifV_apply_eq (V : Type*) [Fintype V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (S : Set V) : (unifV V) S = (S.ncard : ℝ≥0∞) / (Fintype.card V : ℝ≥0∞) := by
  classical
  rw [unifV, Measure.uniformOfFinset_apply, Finset.card_univ]
  have hcoe : ((Finset.univ.filter fun v : V ↦ v ∈ S : Finset V) : Set V) = S := by
    ext v; simp
  have hcard : (Finset.univ.filter fun v : V ↦ v ∈ S).card = S.ncard := by
    conv_rhs => rw [← hcoe, Set.ncard_coe_finset]
  rw [← hcard]

private lemma unifV_real_apply (V : Type*) [Fintype V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (S : Set V) :
    (unifV V).real S = (S.ncard : ℝ) / (Fintype.card V : ℝ) := by
  rw [measureReal_def, unifV_apply_eq, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast]

private lemma unifV_real_singleton (V : Type*) [Fintype V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (u : V) :
    (unifV V).real ({u} : Set V) = (Fintype.card V : ℝ)⁻¹ := by
  rw [unifV_real_apply, Set.ncard_singleton, Nat.cast_one, one_div]

private lemma integral_unifV_indicator_adj {V : Type*} [Fintype V] [Nonempty V]
    [MeasurableSpace V] [DiscreteMeasurableSpace V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (u : V) :
    ∫ v, (if H.Adj u v then (1 : ℝ) else 0) ∂(unifV V) =
      (H.degree u : ℝ) / (Fintype.card V : ℝ) := by
  have : IsProbabilityMeasure (unifV V) := isProbabilityMeasure_unifV V
  rw [integral_fintype .of_finite]
  simp_rw [unifV_real_singleton, smul_eq_mul, ← Finset.mul_sum]
  have hsum : (∑ v : V, if H.Adj u v then (1 : ℝ) else 0) = (H.degree u : ℝ) := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hflt : H.neighborFinset u = Finset.univ.filter (fun v ↦ H.Adj u v) := by
      ext v; simp
    rw [hflt, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> simp
  rw [hsum, inv_mul_eq_div]

/-! ### Bad-Event Probability Bounds -/

private lemma badEvent1_measure_le {V : Type*} [Fintype V] [Nonempty V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (H : SimpleGraph V) [DecidableRel H.Adj] {n s : ℕ} {x : ℝ}
    (hcard_le : Fintype.card V ≤ n) (hmin : (n : ℝ) / 6 ≤ H.minDegree)
    (hx : 60000 ≤ x) (hs : 3 * x ≤ s) :
    let μ : Measure (Fin s → V) := Measure.pi fun _ ↦ unifV V
    μ.real {ω | (n : ℝ) * Real.exp (-x / 3) <
      (((H.setClosedNeighborSet (Set.range ω))ᶜ).ncard : ℝ)} ≤ 1 / 5 := by
  intro μ
  have : IsProbabilityMeasure (unifV V) := isProbabilityMeasure_unifV V
  have hcard_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_r : (Fintype.card V : ℝ) ≤ n := by exact_mod_cast hcard_le
  have hn_pos : (0 : ℝ) < n := by linarith
  have hv_prob : ∀ v : V, μ.real {ω : Fin s → V |
      v ∉ H.setClosedNeighborSet (Set.range ω)} ≤ Real.exp (-x / 2) := by
    intro v
    have hsub : {ω : Fin s → V | v ∉ H.setClosedNeighborSet (Set.range ω)} ⊆
        Set.pi Set.univ fun _ : Fin s ↦ (H.neighborFinset v : Set V)ᶜ := by
      intro ω hω k _ hk
      apply hω
      rw [SimpleGraph.mem_setClosedNeighborSet]
      exact Or.inr ⟨ω k, Set.mem_range_self k, ((H.mem_neighborFinset v (ω k)).mp hk).symm⟩
    have hpi : μ.real (Set.pi Set.univ fun _ : Fin s ↦ (H.neighborFinset v : Set V)ᶜ) =
        ((unifV V).real ((H.neighborFinset v : Set V)ᶜ)) ^ s := by
      rw [measureReal_def, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ENNReal.toReal_pow]
      rfl
    have hcompl : (unifV V).real ((H.neighborFinset v : Set V)ᶜ) ≤ 5 / 6 := by
      rw [measureReal_compl MeasurableSet.of_discrete, measureReal_def, measure_univ,
        ENNReal.toReal_one, unifV_real_apply, Set.ncard_coe_finset,
        SimpleGraph.card_neighborFinset_eq_degree]
      have hdeg : (n : ℝ) / 6 ≤ H.degree v :=
        hmin.trans (by exact_mod_cast H.minDegree_le_degree v)
      have hfrac : (1 / 6 : ℝ) ≤ (H.degree v : ℝ) / (Fintype.card V : ℝ) := by
        rw [le_div_iff₀ hcard_pos]
        linarith
      linarith
    calc
      μ.real {ω : Fin s → V | v ∉ H.setClosedNeighborSet (Set.range ω)}
        ≤ μ.real (Set.pi Set.univ fun _ : Fin s ↦ (H.neighborFinset v : Set V)ᶜ) :=
          measureReal_mono hsub
      _ = ((unifV V).real ((H.neighborFinset v : Set V)ᶜ)) ^ s := hpi
      _ ≤ (5 / 6 : ℝ) ^ s := pow_le_pow_left₀ measureReal_nonneg hcompl s
      _ ≤ Real.exp (-x / 2) := five_sixths_pow_le hs
  let f : (Fin s → V) → ℝ := fun ω ↦ (((H.setClosedNeighborSet (Set.range ω))ᶜ).ncard : ℝ)
  have hf_eq : ∀ ω, f ω = ∑ v : V,
      ({ω' : Fin s → V | v ∉ H.setClosedNeighborSet (Set.range ω')}).indicator
        (fun _ ↦ (1 : ℝ)) ω := by
    intro ω
    classical
    simp only [f, Set.indicator_apply, Set.mem_ofPred_eq]
    have hcoe : ((Finset.univ.filter fun v : V ↦
        v ∉ H.setClosedNeighborSet (Set.range ω) : Finset V) : Set V) =
        (H.setClosedNeighborSet (Set.range ω))ᶜ := by
      ext v; simp
    rw [← hcoe, Set.ncard_coe_finset, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> simp
  have hint : ∫ ω, f ω ∂μ ≤ (n : ℝ) * Real.exp (-x / 2) := by
    simp_rw [hf_eq]
    rw [MeasureTheory.integral_finsetSum Finset.univ (fun _ _ ↦ Integrable.of_finite)]
    have hterm : ∀ v : V,
        ∫ ω, ({ω' : Fin s → V | v ∉ H.setClosedNeighborSet (Set.range ω')}).indicator
          (fun _ ↦ (1 : ℝ)) ω ∂μ ≤ Real.exp (-x / 2) := fun v ↦ by
      rw [integral_indicator_const (1 : ℝ) MeasurableSet.of_discrete, smul_eq_mul, mul_one]
      exact hv_prob v
    calc
      ∑ v : V, ∫ ω, ({ω' : Fin s → V | v ∉ H.setClosedNeighborSet (Set.range ω')}).indicator
          (fun _ ↦ (1 : ℝ)) ω ∂μ
        ≤ ∑ _v : V, Real.exp (-x / 2) := Finset.sum_le_sum fun v _ ↦ hterm v
      _ = (Fintype.card V : ℝ) * Real.exp (-x / 2) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (n : ℝ) * Real.exp (-x / 2) :=
          mul_le_mul_of_nonneg_right hcard_r (Real.exp_pos _).le
  have hε : 0 < (n : ℝ) * Real.exp (-x / 3) := by positivity
  have hmarkov : ((n : ℝ) * Real.exp (-x / 3)) *
      μ.real {ω | (n : ℝ) * Real.exp (-x / 3) ≤ f ω} ≤ ∫ ω, f ω ∂μ :=
    mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)
      Integrable.of_finite _
  have hsub_lt : {ω | (n : ℝ) * Real.exp (-x / 3) < f ω} ⊆
      {ω | (n : ℝ) * Real.exp (-x / 3) ≤ f ω} := fun ω h ↦ by
    simp only [Set.mem_ofPred_eq] at h ⊢
    exact le_of_lt h
  calc
    μ.real {ω | (n : ℝ) * Real.exp (-x / 3) < f ω}
      ≤ μ.real {ω | (n : ℝ) * Real.exp (-x / 3) ≤ f ω} := measureReal_mono hsub_lt
    _ ≤ ((n : ℝ) * Real.exp (-x / 2)) / ((n : ℝ) * Real.exp (-x / 3)) :=
        (le_div_iff₀ hε).mpr (by linarith)
    _ = Real.exp (-x / 6) := by
        rw [mul_div_mul_left _ _ hn_pos.ne', ← Real.exp_sub]
        congr 1; ring
    _ ≤ 1 / 5 := exp_neg_div_six_le hx

private lemma badEvent2_measure_le {V : Type*} [Fintype V] [Nonempty V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] {n t s : ℕ} {x : ℝ} (hn_pos : 0 < (n : ℝ))
    (hmin : (n : ℝ) / 6 ≤ Fintype.card V) (ht : (t : ℝ) ≤ (n : ℝ) / x) (hx : 60000 ≤ x)
    (hx_sq : x ^ 2 = Real.log n) (hs_lo : 3.1 * x - 1 < s) (A : Fin t → Set V)
    (hA : ∀ j : Fin t, ((A j).ncard : ℝ) ≤ (n : ℝ) * Real.exp (-x / 3)) :
    let μ : Measure (Fin s → V) := Measure.pi fun _ ↦ unifV V
    μ.real (⋃ j : Fin t, {ω | Set.range ω ⊆ A j}) ≤ 1 / 5 := by
  intro μ
  have : IsProbabilityMeasure (unifV V) := isProbabilityMeasure_unifV V
  have hx_pos : 0 < x := by linarith
  have hj_bound : ∀ j : Fin t, μ.real {ω : Fin s → V | Set.range ω ⊆ A j} ≤ (n : ℝ)⁻¹ := by
    intro j
    have heq : {ω : Fin s → V | Set.range ω ⊆ A j} = Set.pi Set.univ fun _ : Fin s ↦ A j := by
      ext ω; simp [Set.range_subset_iff, Set.mem_pi]
    have hpi : μ.real (Set.pi Set.univ fun _ : Fin s ↦ A j) = ((unifV V).real (A j)) ^ s := by
      rw [measureReal_def, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ENNReal.toReal_pow]
      rfl
    have hunif : (unifV V).real (A j) ≤ 6 * Real.exp (-x / 3) := by
      rw [unifV_real_apply]
      calc
        ((A j).ncard : ℝ) / (Fintype.card V : ℝ)
          ≤ ((n : ℝ) * Real.exp (-x / 3)) / ((n : ℝ) / 6) :=
            div_le_div₀ (by positivity) (hA j) (by positivity) hmin
        _ = 6 * Real.exp (-x / 3) := by field_simp [hn_pos.ne']
    rw [heq, hpi]
    exact (pow_le_pow_left₀ measureReal_nonneg hunif s).trans
      (six_mul_exp_pow_le hn_pos hx hx_sq hs_lo)
  calc
    μ.real (⋃ j : Fin t, {ω | Set.range ω ⊆ A j})
      ≤ ∑ j : Fin t, μ.real {ω | Set.range ω ⊆ A j} := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _j : Fin t, (n : ℝ)⁻¹ := Finset.sum_le_sum fun j _ ↦ hj_bound j
    _ = (t : ℝ) * (n : ℝ)⁻¹ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    _ ≤ ((n : ℝ) / x) * (n : ℝ)⁻¹ := by gcongr
    _ = x⁻¹ := by field_simp [hn_pos.ne']
    _ ≤ 1 / 5 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)

private lemma badEvent3_measure_le {V : Type*} [Fintype V] [Nonempty V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] {n s : ℕ} {x : ℝ} (hn_pos : 0 < (n : ℝ))
    (hmin : (n : ℝ) / 6 ≤ Fintype.card V) (hx : 60000 ≤ x) (hn_exp : (n : ℝ) = Real.exp (x ^ 2))
    (hs_hi : (s : ℝ) ≤ 3.1 * x) :
    let μ : Measure (Fin s → V) := Measure.pi fun _ ↦ unifV V
    μ.real {ω : Fin s → V | ¬ Function.Injective ω} ≤ 1 / 5 := by
  intro μ
  have : IsProbabilityMeasure (unifV V) := isProbabilityMeasure_unifV V
  have hcard_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hpair : ∀ i j : Fin s, i ≠ j →
      μ.real {ω : Fin s → V | ω i = ω j} = (Fintype.card V : ℝ)⁻¹ := by
    intro i j hij
    have hunion : {ω : Fin s → V | ω i = ω j} =
        ⋃ v : V, {ω : Fin s → V | ω i = v ∧ ω j = v} := by
      ext ω; simp [eq_comm]
    have hdisj : Pairwise fun u v : V ↦
        Disjoint {ω : Fin s → V | ω i = u ∧ ω j = u} {ω : Fin s → V | ω i = v ∧ ω j = v} :=
      fun u v huv ↦ Set.disjoint_left.mpr fun ω ⟨h1, _⟩ ⟨h2, _⟩ ↦ huv (h1.symm.trans h2)
    have hterm : ∀ v : V,
        μ.real {ω : Fin s → V | ω i = v ∧ ω j = v} =
          (Fintype.card V : ℝ)⁻¹ * (Fintype.card V : ℝ)⁻¹ := by
      intro v
      have hpi_eq : {ω : Fin s → V | ω i = v ∧ ω j = v} =
          Set.pi Set.univ fun k : Fin s ↦ if k = i ∨ k = j then ({v} : Set V) else Set.univ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
        refine ⟨fun ⟨hi, hj⟩ k ↦ ?_, fun h ↦ ⟨?_, ?_⟩⟩
        · split_ifs with hk
          · rcases hk with rfl | rfl <;> simp [hi, hj]
          · trivial
        · simpa using h i
        · simpa using h j
      rw [hpi_eq, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
      have hfac : ∀ k : Fin s,
          (unifV V).real (if k = i ∨ k = j then ({v} : Set V) else Set.univ) =
            (if k = i then (Fintype.card V : ℝ)⁻¹ else 1) *
              (if k = j then (Fintype.card V : ℝ)⁻¹ else 1) := by
        intro k
        by_cases hki : k = i <;> by_cases hkj : k = j
        · exact absurd (hki.symm.trans hkj) hij
        · subst hki; simp [hkj, unifV_real_singleton]
        · subst hkj; simp [hki, unifV_real_singleton]
        · simp [hki, hkj, measureReal_def, measure_univ]
      simp_rw [← measureReal_def, hfac, Finset.prod_mul_distrib, Finset.prod_ite_eq',
        Finset.mem_univ]
      simp
    rw [hunion, measureReal_iUnion_fintype hdisj (fun _ ↦ MeasurableSet.of_discrete)]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hcard_pos.ne']
  let pairs : Finset (Fin s × Fin s) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
  have hsub : {ω : Fin s → V | ¬ Function.Injective ω} ⊆
      ⋃ p ∈ pairs, {ω : Fin s → V | ω p.1 = ω p.2} := by
    intro ω hω
    change ¬ Function.Injective ω at hω
    rw [Function.not_injective_iff] at hω
    obtain ⟨i, j, heq, hij⟩ := hω
    exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hij⟩) heq
  calc
    μ.real {ω : Fin s → V | ¬ Function.Injective ω}
      ≤ μ.real (⋃ p ∈ pairs, {ω : Fin s → V | ω p.1 = ω p.2}) :=
        measureReal_mono hsub (measure_ne_top μ _)
    _ ≤ ∑ p ∈ pairs, μ.real {ω : Fin s → V | ω p.1 = ω p.2} :=
        measureReal_biUnion_finset_le pairs _
    _ = ∑ _p ∈ pairs, (Fintype.card V : ℝ)⁻¹ :=
        Finset.sum_congr rfl fun p hp ↦ hpair p.1 p.2 (Finset.mem_filter.mp hp).2
    _ = (pairs.card : ℝ) * (Fintype.card V : ℝ)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((s : ℝ) ^ 2) * (6 / (n : ℝ)) := by
        have hpc : (pairs.card : ℝ) ≤ (s : ℝ) ^ 2 := by
          have hc : pairs.card ≤ (Finset.univ : Finset (Fin s × Fin s)).card :=
            Finset.card_filter_le _ _
          simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, ← sq] at hc
          exact_mod_cast hc
        have hinv : (Fintype.card V : ℝ)⁻¹ ≤ 6 / (n : ℝ) := by
          rw [le_div_iff₀ hn_pos, inv_mul_le_iff₀ hcard_pos]
          linarith
        exact mul_le_mul hpc hinv (by positivity) (by positivity)
    _ = 6 * (s : ℝ) ^ 2 / (n : ℝ) := by ring
    _ ≤ 1 / 5 := six_mul_sq_div_le hn_pos hx hn_exp hs_hi

private lemma badEvent4_coord_slice_le {V : Type*} [Fintype V] [Nonempty V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (H : SimpleGraph V) [DecidableRel H.Adj] {n m : ℕ}
    (hcard_le : Fintype.card V ≤ n) (hmin : (n : ℝ) / 6 ≤ H.minDegree) (hm : 48 ≤ m) (u : V) :
    let μ' : Measure (Fin m → V) := Measure.pi fun _ ↦ unifV V
    μ'.real {ω' : Fin m → V |
      (∑ k : Fin m, if H.Adj u (ω' k) then (1 : ℝ) else 0) < ((m + 1 : ℕ) : ℝ) / 7} ≤
      Real.exp (-((m : ℝ) / 768)) := by
  intro μ'
  have : IsProbabilityMeasure (unifV V) := isProbabilityMeasure_unifV V
  have hcard_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_r : (Fintype.card V : ℝ) ≤ n := by exact_mod_cast hcard_le
  let f : V → ℝ := fun v ↦ if H.Adj u v then 1 else 0
  let X : Fin m → (Fin m → V) → ℝ := fun k ω' ↦ f (ω' k)
  have hindep : iIndepFun X μ' :=
    iIndepFun_pi fun _ ↦ (Measurable.of_discrete : Measurable f).aemeasurable
  have hX : ∀ k ∈ (Finset.univ : Finset (Fin m)), AEMeasurable (X k) μ' :=
    fun _ _ ↦ Measurable.of_discrete.aemeasurable
  have h01 : ∀ k ∈ (Finset.univ : Finset (Fin m)), ∀ᵐ ω' ∂μ', X k ω' ∈ Set.Icc (0 : ℝ) 1 :=
    fun k _ ↦ Filter.Eventually.of_forall fun ω' ↦ by dsimp [X, f]; split_ifs <;> norm_num
  have hchernoff := hindep.measureReal_sum_le_one_sub_mul_le_exp (s := Finset.univ)
    (δ := (1 / 8 : ℝ)) hX h01 (by norm_num)
  set M : ℝ := ∑ k : Fin m, μ'[X k]
  have hM_eq : M = (m : ℝ) * ((H.degree u : ℝ) / (Fintype.card V : ℝ)) := by
    have hcoord : ∀ k : Fin m, μ'[X k] = (H.degree u : ℝ) / (Fintype.card V : ℝ) := fun k ↦ by
      have hmp := measurePreserving_eval (fun _ : Fin m ↦ unifV V) k
      change ∫ ω', f (Function.eval k ω') ∂μ' = _
      rw [← integral_map hmp.aemeasurable Measurable.of_discrete.aestronglyMeasurable, hmp.map_eq]
      exact integral_unifV_indicator_adj H u
    simp only [M, hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hM_ge : (m : ℝ) / 6 ≤ M := by
    rw [hM_eq]
    have hdeg : (1 / 6 : ℝ) ≤ (H.degree u : ℝ) / (Fintype.card V : ℝ) := by
      rw [le_div_iff₀ hcard_pos]
      have hd : (n : ℝ) / 6 ≤ H.degree u :=
        hmin.trans (by exact_mod_cast H.minDegree_le_degree u)
      linarith
    calc
      (m : ℝ) / 6 = (m : ℝ) * (1 / 6) := by ring
      _ ≤ (m : ℝ) * ((H.degree u : ℝ) / (Fintype.card V : ℝ)) :=
          mul_le_mul_of_nonneg_left hdeg (Nat.cast_nonneg m)
  have hthresh : ((m + 1 : ℕ) : ℝ) / 7 ≤ (1 - (1 / 8 : ℝ)) * M := by
    have hm_real : (48 : ℝ) ≤ m := by exact_mod_cast hm
    have h1 : ((m + 1 : ℕ) : ℝ) / 7 ≤ (1 - (1 / 8 : ℝ)) * ((m : ℝ) / 6) := by
      rw [Nat.cast_add, Nat.cast_one]
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_left hM_ge (by norm_num))
  have hsub : {ω' : Fin m → V |
      (∑ k : Fin m, if H.Adj u (ω' k) then (1 : ℝ) else 0) < ((m + 1 : ℕ) : ℝ) / 7} ⊆
      {ω' : Fin m → V | ∑ k : Fin m, X k ω' ≤ (1 - (1 / 8 : ℝ)) * M} :=
    fun _ h ↦ (le_of_lt h).trans hthresh
  have hexp : Real.exp (-M * (1 / 8 : ℝ) ^ 2 / 2) ≤ Real.exp (-((m : ℝ) / 768)) :=
    Real.exp_le_exp.mpr (by linarith)
  exact (measureReal_mono hsub).trans (hchernoff.trans hexp)

private lemma badEvent4_measure_le {V : Type*} [Fintype V] [Nonempty V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (H : SimpleGraph V) [DecidableRel H.Adj] {n s : ℕ}
    (hcard_le : Fintype.card V ≤ n) (hmin : (n : ℝ) / 6 ≤ H.minDegree) (hs : 180000 ≤ s) :
    let μ : Measure (Fin s → V) := Measure.pi fun _ ↦ unifV V
    μ.real {ω : Fin s → V | ∃ i : Fin s,
      (∑ j : Fin s, if j ≠ i ∧ H.Adj (ω i) (ω j) then (1 : ℝ) else 0) < (s : ℝ) / 7} ≤
      1 / 5 := by
  obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, (Nat.sub_add_cancel (by omega)).symm⟩
  intro μ
  have : IsProbabilityMeasure (unifV V) := isProbabilityMeasure_unifV V
  have hcard_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hm48 : 48 ≤ m := by omega
  let μ' : Measure (Fin m → V) := Measure.pi fun _ ↦ unifV V
  have hi_bound : ∀ i : Fin (m + 1),
      μ.real {ω : Fin (m + 1) → V |
        (∑ j : Fin (m + 1), if j ≠ i ∧ H.Adj (ω i) (ω j) then (1 : ℝ) else 0) <
          ((m + 1 : ℕ) : ℝ) / 7} ≤ Real.exp (-((m : ℝ) / 768)) := by
    intro i
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ V) i
    let A : V → Set (Fin m → V) := fun u ↦ {ω' : Fin m → V |
      (∑ k : Fin m, if H.Adj u (ω' k) then (1 : ℝ) else 0) < ((m + 1 : ℕ) : ℝ) / 7}
    let T : Set (V × (Fin m → V)) := ⋃ u : V, ({u} : Set V) ×ˢ A u
    have hpre : {ω : Fin (m + 1) → V |
        (∑ j : Fin (m + 1), if j ≠ i ∧ H.Adj (ω i) (ω j) then (1 : ℝ) else 0) <
          ((m + 1 : ℕ) : ℝ) / 7} = e ⁻¹' T := by
      ext ω
      have hsum : (∑ j : Fin (m + 1), if j ≠ i ∧ H.Adj (ω i) (ω j) then (1 : ℝ) else 0) =
          ∑ k : Fin m, if H.Adj (ω i) (ω (i.succAbove k)) then (1 : ℝ) else 0 := by
        rw [Fin.sum_univ_succAbove _ i]
        simp [Fin.succAbove_ne]
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, T, Set.mem_iUnion, Set.mem_prod,
        Set.mem_singleton_iff, A, e, MeasurableEquiv.piFinSuccAbove_apply,
        Fin.insertNthEquiv_symm_apply, Fin.removeNth_apply]
      rw [hsum]
      exact ⟨fun h ↦ ⟨ω i, rfl, h⟩, fun ⟨u, hu, h⟩ ↦ hu ▸ h⟩
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ unifV V) i
    have hdisj : Pairwise fun u v : V ↦ Disjoint (({u} : Set V) ×ˢ A u) (({v} : Set V) ×ˢ A v) :=
      fun u v huv ↦ Set.disjoint_left.mpr fun p ⟨h1, _⟩ ⟨h2, _⟩ ↦ huv (h1.symm.trans h2)
    have hprod : ∀ u : V,
        ((unifV V).prod μ').real (({u} : Set V) ×ˢ A u) =
          (Fintype.card V : ℝ)⁻¹ * μ'.real (A u) := fun u ↦ by
      rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def,
        ← measureReal_def, unifV_real_singleton]
    calc
      μ.real {ω : Fin (m + 1) → V |
          (∑ j : Fin (m + 1), if j ≠ i ∧ H.Adj (ω i) (ω j) then (1 : ℝ) else 0) <
            ((m + 1 : ℕ) : ℝ) / 7}
        = μ.real (e ⁻¹' T) := by rw [hpre]
      _ = ((unifV V).prod μ').real T := by
          rw [measureReal_def, ← Measure.map_apply hmp.measurable MeasurableSet.of_discrete,
            hmp.map_eq, measureReal_def]
      _ = ∑ u : V, ((unifV V).prod μ').real (({u} : Set V) ×ˢ A u) :=
          measureReal_iUnion_fintype hdisj (fun _ ↦ MeasurableSet.of_discrete)
      _ = ∑ u : V, (Fintype.card V : ℝ)⁻¹ * μ'.real (A u) :=
          Finset.sum_congr rfl fun u _ ↦ hprod u
      _ ≤ ∑ _u : V, (Fintype.card V : ℝ)⁻¹ * Real.exp (-((m : ℝ) / 768)) :=
          Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left
            (badEvent4_coord_slice_le H hcard_le hmin hm48 u) (by positivity)
      _ = Real.exp (-((m : ℝ) / 768)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
            mul_inv_cancel₀ hcard_pos.ne', one_mul]
  have hunion : {ω : Fin (m + 1) → V | ∃ i : Fin (m + 1),
      (∑ j : Fin (m + 1), if j ≠ i ∧ H.Adj (ω i) (ω j) then (1 : ℝ) else 0) <
        ((m + 1 : ℕ) : ℝ) / 7} =
      ⋃ i : Fin (m + 1), {ω : Fin (m + 1) → V |
        (∑ j : Fin (m + 1), if j ≠ i ∧ H.Adj (ω i) (ω j) then (1 : ℝ) else 0) <
          ((m + 1 : ℕ) : ℝ) / 7} := by
    ext ω; simp
  calc
    μ.real {ω : Fin (m + 1) → V | ∃ i : Fin (m + 1),
        (∑ j : Fin (m + 1), if j ≠ i ∧ H.Adj (ω i) (ω j) then (1 : ℝ) else 0) <
          ((m + 1 : ℕ) : ℝ) / 7}
      = μ.real (⋃ i : Fin (m + 1), {ω : Fin (m + 1) → V |
          (∑ j : Fin (m + 1), if j ≠ i ∧ H.Adj (ω i) (ω j) then (1 : ℝ) else 0) <
            ((m + 1 : ℕ) : ℝ) / 7}) := by rw [hunion]
    _ ≤ ∑ i : Fin (m + 1), μ.real {ω : Fin (m + 1) → V |
          (∑ j : Fin (m + 1), if j ≠ i ∧ H.Adj (ω i) (ω j) then (1 : ℝ) else 0) <
            ((m + 1 : ℕ) : ℝ) / 7} := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _i : Fin (m + 1), Real.exp (-((m : ℝ) / 768)) :=
        Finset.sum_le_sum fun i _ ↦ hi_bound i
    _ = ((m + 1 : ℕ) : ℝ) * Real.exp (-(((m + 1 - 1 : ℕ) : ℝ) / 768)) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 1 / 5 := s_mul_exp_neg_div_le hs

/-! ### Deterministic Component Bound for High-Minimum-Degree Induced Subgraphs -/

private lemma card_connectedComponent_le_six {V : Type*} (H : SimpleGraph V)
    [DecidableRel H.Adj] {s : ℕ} (ω : Fin s → V) (hinj : Function.Injective ω)
    (hdeg : ∀ i : Fin s,
      (s : ℝ) / 7 ≤ ∑ j : Fin s, if j ≠ i ∧ H.Adj (ω i) (ω j) then (1 : ℝ) else 0) :
    Nat.card (H.induce (Set.range ω)).ConnectedComponent ≤ 6 := by
  classical
  set B : Set V := Set.range ω
  let _ : Fintype B := (Set.finite_range ω).fintype
  set G : SimpleGraph B := H.induce B
  have hB_card : Fintype.card B ≤ s := by
    have hsurj : Function.Surjective (fun k : Fin s ↦ (⟨ω k, Set.mem_range_self k⟩ : B)) :=
      fun ⟨_, k, rfl⟩ ↦ ⟨k, rfl⟩
    exact (Fintype.card_le_of_surjective _ hsurj).trans_eq (Fintype.card_fin s)
  have hG_deg : ∀ v : B, s ≤ 7 * G.degree v := by
    rintro ⟨u, i, rfl⟩
    have hsum_nat : (∑ j : Fin s, if j ≠ i ∧ H.Adj (ω i) (ω j) then (1 : ℝ) else 0) =
        ((Finset.univ.filter fun j : Fin s ↦ j ≠ i ∧ H.Adj (ω i) (ω j)).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
    have hs_flt : s ≤ 7 * (Finset.univ.filter fun j : Fin s ↦ j ≠ i ∧ H.Adj (ω i) (ω j)).card := by
      have hreal : (s : ℝ) ≤
          7 * ((Finset.univ.filter fun j : Fin s ↦ j ≠ i ∧ H.Adj (ω i) (ω j)).card : ℝ) := by
        linarith [hdeg i, hsum_nat]
      exact_mod_cast hreal
    have hinj_on : Set.InjOn (fun j : Fin s ↦ (⟨ω j, Set.mem_range_self j⟩ : B))
        (Finset.univ.filter fun j : Fin s ↦ j ≠ i ∧ H.Adj (ω i) (ω j)) :=
      fun j₁ _ j₂ _ h ↦ hinj (congrArg Subtype.val h)
    have hmaps : ∀ j ∈ Finset.univ.filter (fun j : Fin s ↦ j ≠ i ∧ H.Adj (ω i) (ω j)),
        (⟨ω j, Set.mem_range_self j⟩ : B) ∈ G.neighborFinset ⟨ω i, i, rfl⟩ := fun j hj ↦ by
      rw [G.mem_neighborFinset, SimpleGraph.induce_adj]
      exact (Finset.mem_filter.mp hj).2.2
    have hle_deg : (Finset.univ.filter fun j : Fin s ↦ j ≠ i ∧ H.Adj (ω i) (ω j)).card ≤
        G.degree ⟨ω i, i, rfl⟩ := by
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.card_le_card_of_injOn _ hmaps hinj_on
    omega
  have hcomp_size : ∀ c : G.ConnectedComponent, s + 7 ≤ 7 * Fintype.card c.supp := by
    intro c
    obtain ⟨v, hv⟩ := c.nonempty_supp
    have hsub : insert v (G.neighborFinset v) ⊆ Finset.univ.filter (fun w : B ↦ w ∈ c.supp) := by
      intro w hw
      rw [Finset.mem_filter]
      rw [Finset.mem_insert, G.mem_neighborFinset] at hw
      refine ⟨Finset.mem_univ w, ?_⟩
      rcases hw with rfl | hadj
      · exact hv
      · exact c.mem_supp_of_adj_mem_supp hv hadj
    have hcard_ins : G.degree v + 1 ≤ Fintype.card c.supp := by
      have h1 : (insert v (G.neighborFinset v)).card = G.degree v + 1 := by
        rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v),
          G.card_neighborFinset_eq_degree]
      have h2 : (Finset.univ.filter (fun w : B ↦ w ∈ c.supp)).card = Fintype.card c.supp :=
        Fintype.card_subtype _ |>.symm
      linarith [Finset.card_le_card hsub]
    have hv_deg := hG_deg v
    omega
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite G.ConnectedComponent
  have hpart : (∑ c : G.ConnectedComponent, Fintype.card c.supp) = Fintype.card B := by
    have heqv := Equiv.sigmaFiberEquiv G.connectedComponentMk
    have hcard_eqv : Fintype.card (Σ c : G.ConnectedComponent,
        {v : B // G.connectedComponentMk v = c}) = Fintype.card B :=
      Fintype.card_congr heqv
    rwa [Fintype.card_sigma] at hcard_eqv
  have hmul : Nat.card G.ConnectedComponent * (s + 7) ≤ 7 * s := by
    rw [Nat.card_eq_fintype_card]
    calc
      Fintype.card G.ConnectedComponent * (s + 7)
        = ∑ _c : G.ConnectedComponent, (s + 7) := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ ≤ ∑ c : G.ConnectedComponent, 7 * Fintype.card c.supp :=
          Finset.sum_le_sum fun c _ ↦ hcomp_size c
      _ = 7 * ∑ c : G.ConnectedComponent, Fintype.card c.supp := by rw [← Finset.mul_sum]
      _ = 7 * Fintype.card B := by rw [hpart]
      _ ≤ 7 * s := Nat.mul_le_mul_left 7 hB_card
  by_contra! hgt
  have h7 : 7 * (s + 7) ≤ Nat.card G.ConnectedComponent * (s + 7) :=
    Nat.mul_le_mul_right (s + 7) hgt
  omega

/-! ### Main Probabilistic Dominating Transversal Theorem -/

private lemma exists_good_tuple {V : Type*} [Fintype V] [Nonempty V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (H : SimpleGraph V) [DecidableRel H.Adj] {n t s : ℕ} {x : ℝ}
    (hn_pos : 0 < (n : ℝ)) (hcard_le : Fintype.card V ≤ n) (hmin_deg : (n : ℝ) / 6 ≤ H.minDegree)
    (hmin_card : (n : ℝ) / 6 ≤ Fintype.card V) (ht : (t : ℝ) ≤ (n : ℝ) / x)
    (hx : 60000 ≤ x) (hx_sq : x ^ 2 = Real.log n) (hn_exp : (n : ℝ) = Real.exp (x ^ 2))
    (hs_lo : 3.1 * x - 1 < s) (hs_hi : (s : ℝ) ≤ 3.1 * x) (hs_3x : 3 * x ≤ s)
    (hs_180k : 180000 ≤ s) (A : Fin t → Set V)
    (hA : ∀ j : Fin t, ((A j).ncard : ℝ) ≤ (n : ℝ) * Real.exp (-x / 3)) :
    ∃ ω : Fin s → V,
      (((H.setClosedNeighborSet (Set.range ω))ᶜ).ncard : ℝ) ≤ (n : ℝ) * Real.exp (-x / 3) ∧
      (∀ j : Fin t, (Set.range ω \ A j).Nonempty) ∧
      Nat.card (H.induce (Set.range ω)).ConnectedComponent ≤ 6 := by
  let μ : Measure (Fin s → V) := Measure.pi fun _ ↦ unifV V
  have : IsProbabilityMeasure (unifV V) := isProbabilityMeasure_unifV V
  let E₁ : Set (Fin s → V) :=
    {ω | (n : ℝ) * Real.exp (-x / 3) < (((H.setClosedNeighborSet (Set.range ω))ᶜ).ncard : ℝ)}
  let E₂ : Set (Fin s → V) := ⋃ j : Fin t, {ω | Set.range ω ⊆ A j}
  let E₃ : Set (Fin s → V) := {ω | ¬ Function.Injective ω}
  let E₄ : Set (Fin s → V) := {ω | ∃ i : Fin s,
    (∑ j : Fin s, if j ≠ i ∧ H.Adj (ω i) (ω j) then (1 : ℝ) else 0) < (s : ℝ) / 7}
  have hE₁ : μ.real E₁ ≤ 1 / 5 := badEvent1_measure_le H hcard_le hmin_deg hx hs_3x
  have hE₂ : μ.real E₂ ≤ 1 / 5 := badEvent2_measure_le hn_pos hmin_card ht hx hx_sq hs_lo A hA
  have hE₃ : μ.real E₃ ≤ 1 / 5 := badEvent3_measure_le hn_pos hmin_card hx hn_exp hs_hi
  have hE₄ : μ.real E₄ ≤ 1 / 5 := badEvent4_measure_le H hcard_le hmin_deg hs_180k
  have hunion : μ.real (E₁ ∪ (E₂ ∪ (E₃ ∪ E₄))) < μ.real (Set.univ : Set (Fin s → V)) := by
    have huniv : μ.real (Set.univ : Set (Fin s → V)) = 1 := by simp [measureReal_def]
    rw [huniv]
    have h1 : μ.real (E₁ ∪ (E₂ ∪ (E₃ ∪ E₄))) ≤ μ.real E₁ + μ.real (E₂ ∪ (E₃ ∪ E₄)) :=
      measureReal_union_le _ _
    have h2 : μ.real (E₂ ∪ (E₃ ∪ E₄)) ≤ μ.real E₂ + μ.real (E₃ ∪ E₄) :=
      measureReal_union_le _ _
    have h3 : μ.real (E₃ ∪ E₄) ≤ μ.real E₃ + μ.real E₄ := measureReal_union_le _ _
    linarith
  have hne_univ : E₁ ∪ (E₂ ∪ (E₃ ∪ E₄)) ≠ Set.univ := fun h ↦ by
    rw [h] at hunion; exact lt_irrefl _ hunion
  obtain ⟨ω, hω⟩ : ∃ ω : Fin s → V, ω ∉ E₁ ∪ (E₂ ∪ (E₃ ∪ E₄)) := by
    by_contra! h
    exact hne_univ (Set.eq_univ_iff_forall.mpr h)
  simp only [Set.mem_union, not_or] at hω
  rcases hω with ⟨h1, h2, h3, h4⟩
  refine ⟨ω, ?_, ?_, ?_⟩
  · simp only [E₁, Set.mem_ofPred_eq, not_lt] at h1
    exact h1
  · intro j
    rw [Set.sdiff_nonempty]
    intro hsub
    exact h2 (Set.mem_iUnion.mpr ⟨j, hsub⟩)
  · simp only [E₃, Set.mem_ofPred_eq, not_not] at h3
    simp only [E₄, Set.mem_ofPred_eq, not_exists, not_lt] at h4
    exact card_connectedComponent_le_six H ω h3 h4

/-- **Probabilistic dominating transversal lemma**: for all sufficiently large `n`, every finite
graph `H` on at most `n` vertices with minimum degree at least `n / 6` and every family of
`t ≤ n / sqrt (log n)` vertex subsets `A j` each of cardinality at most
`n * exp (-sqrt (log n) / 3)` admits a vertex subset `B` of cardinality at most `3.1 * sqrt (log n)`
such that `B` dominates all but at most `n * exp (-sqrt (log n) / 3)` vertices of `V`, meets the
complement of every `A j`, and induces a subgraph `H.induce B` with at most `6` connected
components. -/
theorem exists_dominating_transversal_subset :
    ∃ N : ℕ, ∀ n ≥ N, ∀ {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj],
      Fintype.card V ≤ n →
      (n : ℝ) / 6 ≤ (H.minDegree : ℝ) →
      ∀ (t : ℕ), (t : ℝ) ≤ (n : ℝ) / Real.sqrt (Real.log n) →
      ∀ (A : Fin t → Set V),
      (∀ j : Fin t, ((A j).ncard : ℝ) ≤ (n : ℝ) * Real.exp (-Real.sqrt (Real.log n) / 3)) →
      ∃ B : Set V,
        (B.ncard : ℝ) ≤ 3.1 * Real.sqrt (Real.log n) ∧
        (((H.setClosedNeighborSet B)ᶜ).ncard : ℝ) ≤
          (n : ℝ) * Real.exp (-Real.sqrt (Real.log n) / 3) ∧
        (∀ j : Fin t, (B \ A j).Nonempty) ∧
        Nat.card (H.induce B).ConnectedComponent ≤ 6 := by
  refine ⟨Nat.ceil (Real.exp ((60000 : ℝ) ^ 2)) + 2, ?_⟩
  intro n hn V _ H _ hcard_le hmin_deg t ht A hA
  have hn2 : 2 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by positivity
  have hexp_le : Real.exp ((60000 : ℝ) ^ 2) ≤ n := by
    have hceil : Nat.ceil (Real.exp ((60000 : ℝ) ^ 2)) ≤ n := by omega
    exact (Nat.le_of_ceil_le hceil).trans (by exact_mod_cast le_rfl)
  set x : ℝ := Real.sqrt (Real.log n)
  have hx_sq_ge : (60000 : ℝ) ^ 2 ≤ Real.log n := by
    rw [← Real.log_exp ((60000 : ℝ) ^ 2)]
    exact Real.log_le_log (Real.exp_pos _) hexp_le
  have hx : 60000 ≤ x := Real.le_sqrt_of_sq_le hx_sq_ge
  have hx_sq : x ^ 2 = Real.log n := Real.sq_sqrt (by nlinarith)
  have hn_exp : (n : ℝ) = Real.exp (x ^ 2) := by rw [hx_sq, Real.exp_log hn_pos]
  have hmin_pos : 0 < H.minDegree := by
    have hr : (0 : ℝ) < H.minDegree := by linarith
    exact_mod_cast hr
  have hne : Nonempty V := by
    by_contra! hempty
    let _ : IsEmpty V := hempty
    have h0 := H.minDegree_of_subsingleton
    omega
  have ⟨v₀⟩ := hne
  have hmin_card : (n : ℝ) / 6 ≤ Fintype.card V := by
    have hlt : H.minDegree < Fintype.card V :=
      lt_of_le_of_lt (H.minDegree_le_degree v₀) (H.degree_lt_card_verts v₀)
    have hlt_r : (H.minDegree : ℝ) < Fintype.card V := by exact_mod_cast hlt
    linarith
  set s : ℕ := Nat.floor (3.1 * x)
  have hs_hi : (s : ℝ) ≤ 3.1 * x := Nat.floor_le (by positivity)
  have hs_lo : 3.1 * x - 1 < s := by
    have hlt : 3.1 * x < (s : ℝ) + 1 := Nat.lt_floor_add_one (3.1 * x)
    linarith
  have hs_3x : 3 * x ≤ s := by linarith
  have hs_180k : 180000 ≤ s := by
    have hr : (180000 : ℝ) ≤ s := by linarith
    exact_mod_cast hr
  obtain ⟨ω, hdom, htrans, hcomp⟩ :=
    @exists_good_tuple V _ hne ⊤ inferInstance H _ n t s x hn_pos hcard_le hmin_deg hmin_card ht
      hx hx_sq hn_exp hs_lo hs_hi hs_3x hs_180k A hA
  refine ⟨Set.range ω, ?_, hdom, htrans, hcomp⟩
  have hnc : (Set.range ω).ncard ≤ s := by
    rw [← Set.image_univ]
    exact (Set.ncard_image_le Set.finite_univ).trans_eq
      ((Set.ncard_univ (Fin s)).trans (Nat.card_eq_fintype_card.trans (Fintype.card_fin s)))
  have hnc_r : ((Set.range ω).ncard : ℝ) ≤ s := by exact_mod_cast hnc
  linarith

end Papers.arxiv_2202_08530
