module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mayank Singhal, Suman Banerjee,
   "Envy\mbox{-}free Trip Planning in Group Trip Planning Query Problem", arXiv:2207.07836,
   https://arxiv.org/abs/2207.07836. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_07836.Defs
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Product Maximization Bound (Lemma 1 / `Ref:Lemma_2` of `arXiv:2207.07836`)

This module formalizes Lemma 1 (, `main.tex:155-157`) and its application to
bounding the number of POI combinations `|Q| = ∏ i, |V_i|` in Section 3.1 (`main.tex:154-158`).

## Formalization note on Lemma 1 (`Ref:Lemma_2`)

The source statement (`main.tex:155-157`) states that `f(x_1, …, x_k) = ∏_{i ∈ [k]} x_i` on `ℝ^k`
attains its maximum subject to `∑_{i ∈ [k]} x_i ≤ n` at `x_1 = … = x_k = n / k`, omitting the
nonnegativity hypothesis `x_i ≥ 0` (which holds automatically in the intended application to POI
category sizes `n_i ∈ ℕ`). Without `x_i ≥ 0`, the product is unbounded above whenever `k ≥ 2`
(taking two coordinates equal to `-t` and the remaining `k - 2` coordinates equal to `1` yields sum
`-2t + (k - 2) ≤ n` and product `t^2 → ∞`).

We prove both:
* `lemma_product_unbounded_counterexample` and `lemma_product_not_maximized_on_real`: the literal
  unrestricted statement over `ℝ^k` fails for every `k ≥ 2` and every `n : ℝ` (while `k = 1` holds
  unconditionally, `lemma_product_le_of_eq_one`).
* `lemma_product_le_div_pow`, `lemma_product_attained`, and `lemma_product_eq_div_pow_iff`: the
  sharp repaired statement under `∀ i, 0 ≤ x i` (with unique attainment at `x_i = n / k` for
  `n > 0`), proved via Mathlib's AM-GM inequality `Real.geom_mean_le_arith_mean_weighted`.
* `card_poiCombinations_le_div_pow` and `card_poiCombinations_le_pow`: the resulting worst-case
  upper bounds `|Q| ≤ (n / k)^k ≤ n^k` for any GTP instance (`main.tex:158`).

## Main results

* `Papers.arxiv_2207_07836.lemma_product_unbounded_counterexample`
* `Papers.arxiv_2207_07836.lemma_product_not_maximized_on_real`
* `Papers.arxiv_2207_07836.lemma_product_le_of_eq_one`
* `Papers.arxiv_2207_07836.lemma_product_le_div_pow`
* `Papers.arxiv_2207_07836.lemma_product_attained`
* `Papers.arxiv_2207_07836.lemma_product_eq_div_pow_iff`
* `Papers.arxiv_2207_07836.GTPInstance.card_poiCombinations_le_div_pow`
* `Papers.arxiv_2207_07836.GTPInstance.card_poiCombinations_le_pow`
-/

public section

namespace Papers.arxiv_2207_07836

/-- Counterexample to the literal unrestricted statement of Lemma 1 (`Ref:Lemma_2`,
`main.tex:155-157`) over `ℝ^k` without `x_i ≥ 0`: for every `k ≥ 2`, every `n : ℝ`, and every
target bound `B : ℝ`, there exists `x : Fin k → ℝ` with `∑ i, x i ≤ n` and `B < ∏ i, x i`. -/
theorem lemma_product_unbounded_counterexample {k : ℕ} (hk : 2 ≤ k) (n B : ℝ) :
    ∃ x : Fin k → ℝ, ∑ i : Fin k, x i ≤ n ∧ B < ∏ i : Fin k, x i := by
  set t : ℝ := max ((k : ℝ) + |n| + 2) (|B| + 2)
  have ht₁ : (k : ℝ) + |n| + 2 ≤ t := le_max_left _ _
  have ht₂ : |B| + 2 ≤ t := le_max_right _ _
  have ht_ge_two : 2 ≤ t := by
    have : 0 ≤ |B| := abs_nonneg B
    linarith
  let x : Fin k → ℝ := fun i ↦ if i.1 < 2 then -t else 1
  have hfilter_eq : (Finset.univ.filter fun i : Fin k ↦ i.1 < 2) =
      ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin k)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff]
    omega
  have hne01 : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have hcard_lt : (Finset.univ.filter fun i : Fin k ↦ i.1 < 2).card = 2 := by
    rw [hfilter_eq, Finset.card_pair hne01]
  have hcard_ge : (Finset.univ.filter fun i : Fin k ↦ ¬ i.1 < 2).card = k - 2 := by
    have hadd := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin k))) (p := fun i : Fin k ↦ i.1 < 2)
    rw [Finset.card_univ, Fintype.card_fin, hcard_lt] at hadd
    omega
  refine ⟨x, ?_, ?_⟩
  · have hsum : ∑ i : Fin k, x i = -2 * t + ((k - 2 : ℕ) : ℝ) := by
      simp only [x, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, hcard_lt, hcard_ge]
      push_cast
      ring
    rw [hsum]
    have hsub : ((k - 2 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 2
    have hn_neg : -|n| ≤ n := neg_abs_le n
    linarith
  · have hprod : ∏ i : Fin k, x i = t ^ 2 := by
      simp only [x, Finset.prod_ite, Finset.prod_const, hcard_lt, hcard_ge, one_pow, mul_one,
        even_two, Even.neg_pow]
    rw [hprod]
    have hB : B ≤ |B| := le_abs_self B
    nlinarith

/-- Consequence of `lemma_product_unbounded_counterexample`: the literal unrestricted form of
Lemma 1 (`Ref:Lemma_2`, `main.tex:155-157`) over `ℝ^k` fails for every `k ≥ 2` and every `n : ℝ`. -/
theorem lemma_product_not_maximized_on_real {k : ℕ} (hk : 2 ≤ k) (n : ℝ) :
    ¬ ∀ x : Fin k → ℝ, ∑ i : Fin k, x i ≤ n → ∏ i : Fin k, x i ≤ (n / k) ^ k := by
  intro h
  obtain ⟨x, hsum, hprod⟩ := lemma_product_unbounded_counterexample hk n ((n / k) ^ k)
  exact not_lt_of_ge (h x hsum) hprod

/-- Boundary case `k = 1` of Lemma 1 (`Ref:Lemma_2`): in dimension `1`, the unrestricted bound
holds over all of `ℝ` without assuming `x_0 ≥ 0`. -/
theorem lemma_product_le_of_eq_one {n : ℝ} {x : Fin 1 → ℝ} (hsum : ∑ i : Fin 1, x i ≤ n) :
    ∏ i : Fin 1, x i ≤ (n / 1) ^ 1 := by
  simpa only [Fin.sum_univ_one, Fin.prod_univ_one, div_one, pow_one] using hsum

/-- Sharp repaired Lemma 1 (`Ref:Lemma_2`, `main.tex:155-157`): for `k > 0` and nonnegative real
coordinates `x : Fin k → ℝ` satisfying `∑ i, x i ≤ n`, we have `∏ i, x i ≤ (n / k)^k`. -/
theorem lemma_product_le_div_pow {k : ℕ} (hk : 0 < k) {n : ℝ} {x : Fin k → ℝ}
    (hx : ∀ i : Fin k, 0 ≤ x i) (hsum : ∑ i : Fin k, x i ≤ n) :
    ∏ i : Fin k, x i ≤ (n / k) ^ k := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hkne : (k : ℝ) ≠ 0 := hkpos.ne'
  have hw : ∀ i ∈ (Finset.univ : Finset (Fin k)), (0 : ℝ) ≤ (k : ℝ)⁻¹ := fun _ _ ↦ by positivity
  have hw_sum : ∑ _i : Fin k, (k : ℝ)⁻¹ = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ hkne]
  have hamgm : ∏ i : Fin k, x i ^ (k : ℝ)⁻¹ ≤ ∑ i : Fin k, (k : ℝ)⁻¹ * x i :=
    Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ ↦ (k : ℝ)⁻¹) x hw hw_sum
      fun i _ ↦ hx i
  have harith : ∑ i : Fin k, (k : ℝ)⁻¹ * x i ≤ n / k := by
    rw [← Finset.mul_sum, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right hsum hkpos.le
  have hgm_nonneg : 0 ≤ ∏ i : Fin k, x i ^ (k : ℝ)⁻¹ :=
    Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hx i) _
  have hpow : (∏ i : Fin k, x i ^ (k : ℝ)⁻¹) ^ k ≤ (n / k) ^ k :=
    pow_le_pow_left₀ hgm_nonneg (hamgm.trans harith) k
  have hlhs : (∏ i : Fin k, x i ^ (k : ℝ)⁻¹) ^ k = ∏ i : Fin k, x i := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hx i), inv_mul_cancel₀ hkne, Real.rpow_one]
  rwa [hlhs] at hpow

/-- Attainment of the maximum `(n / k)^k` in repaired Lemma 1 (`Ref:Lemma_2`, `main.tex:155-157`)
at the uniform point `x_i = n / k` (for `k > 0` and `n ≥ 0`). -/
theorem lemma_product_attained {k : ℕ} (hk : 0 < k) {n : ℝ} (hn : 0 ≤ n) :
    (∀ _i : Fin k, 0 ≤ n / k) ∧
    (∑ _i : Fin k, (n / k) = n) ∧
    (∏ _i : Fin k, (n / k) = (n / k) ^ k) := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  refine ⟨fun _ ↦ div_nonneg hn hkpos.le, ?_, ?_⟩
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ hkpos.ne']
  · simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Uniqueness of the maximizer in repaired Lemma 1 (`Ref:Lemma_2`) when `n > 0`: a nonnegative
tuple with `∑ i, x i ≤ n` achieves `∏ i, x i = (n / k)^k` iff every coordinate equals `n / k`. -/
theorem lemma_product_eq_div_pow_iff {k : ℕ} (hk : 0 < k) {n : ℝ} (hn : 0 < n) {x : Fin k → ℝ}
    (hx : ∀ i : Fin k, 0 ≤ x i) (hsum : ∑ i : Fin k, x i ≤ n) :
    ∏ i : Fin k, x i = (n / k) ^ k ↔ ∀ i : Fin k, x i = n / k := by
  constructor
  · intro hprod
    have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hkne : (k : ℝ) ≠ 0 := hkpos.ne'
    have hw_pos : ∀ i ∈ (Finset.univ : Finset (Fin k)), (0 : ℝ) < (k : ℝ)⁻¹ :=
      fun _ _ ↦ inv_pos.mpr hkpos
    have hw_sum : ∑ _i : Fin k, (k : ℝ)⁻¹ = 1 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_inv_cancel₀ hkne]
    have hgm_pow : (∏ i : Fin k, x i ^ (k : ℝ)⁻¹) ^ k = (n / k) ^ k := by
      rw [← Finset.prod_pow]
      have hlhs : ∏ i : Fin k, (x i ^ (k : ℝ)⁻¹) ^ k = ∏ i : Fin k, x i := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [← Real.rpow_natCast, ← Real.rpow_mul (hx i), inv_mul_cancel₀ hkne, Real.rpow_one]
      rw [hlhs, hprod]
    have hgm_nonneg : 0 ≤ ∏ i : Fin k, x i ^ (k : ℝ)⁻¹ :=
      Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hx i) _
    have hnk_nonneg : 0 ≤ n / k := div_nonneg hn.le hkpos.le
    have hgm_eq : ∏ i : Fin k, x i ^ (k : ℝ)⁻¹ = n / k :=
      (pow_left_inj₀ hgm_nonneg hnk_nonneg hk.ne').mp hgm_pow
    have hamgm : ∏ i : Fin k, x i ^ (k : ℝ)⁻¹ ≤ ∑ i : Fin k, (k : ℝ)⁻¹ * x i :=
      Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ ↦ (k : ℝ)⁻¹) x
        (fun i hi ↦ (hw_pos i hi).le) hw_sum (fun i _ ↦ hx i)
    have harith_le : ∑ i : Fin k, (k : ℝ)⁻¹ * x i ≤ n / k := by
      rw [← Finset.mul_sum, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right hsum hkpos.le
    have harith_eq : ∑ i : Fin k, (k : ℝ)⁻¹ * x i = n / k := le_antisymm harith_le (hgm_eq ▸ hamgm)
    have heq_amgm : ∏ i : Fin k, x i ^ (k : ℝ)⁻¹ = ∑ i : Fin k, (k : ℝ)⁻¹ * x i :=
      hgm_eq.trans harith_eq.symm
    have hall := (Real.geom_mean_eq_arith_mean_weighted_iff_of_pos' Finset.univ
      (fun _ ↦ (k : ℝ)⁻¹) x hw_pos hw_sum (fun i _ ↦ hx i)).mp heq_amgm
    intro i
    exact (hall i (Finset.mem_univ i)).trans harith_eq
  · intro hconst
    simp only [hconst, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

namespace GTPInstance

/-- Worst-case upper bound on the number of POI combinations `|Q| = ∏ i, n_i ≤ (n / k)^k`
(`main.tex:154-158`), derived from the repaired Lemma 1 (`lemma_product_le_div_pow`). -/
theorem card_poiCombinations_le_div_pow {V : Type*} [Fintype V] {k b : ℕ} (hk : 0 < k)
    (I : GTPInstance V k b) :
    (I.poiCombinations.card : ℝ) ≤ ((Fintype.card V : ℝ) / k) ^ k := by
  rw [I.card_poiCombinations, Nat.cast_prod]
  refine lemma_product_le_div_pow hk (fun i ↦ Nat.cast_nonneg _) ?_
  exact_mod_cast I.sum_card_categories_le

/-- Coarse worst-case natural-number bound `|Q| ≤ n^k` used in the complexity analysis of
Algorithm 1 (`main.tex:158, 236-249`). -/
theorem card_poiCombinations_le_pow {V : Type*} [Fintype V] {k b : ℕ} (I : GTPInstance V k b) :
    I.poiCombinations.card ≤ (Fintype.card V) ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [GTPInstance.card_poiCombinations]
  · have hreal : (I.poiCombinations.card : ℝ) ≤ ((Fintype.card V : ℝ) / k) ^ k :=
      I.card_poiCombinations_le_div_pow hk
    have hdiv_le : (Fintype.card V : ℝ) / k ≤ (Fintype.card V : ℝ) :=
      div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hk)
    have hpow_le : ((Fintype.card V : ℝ) / k) ^ k ≤ (Fintype.card V : ℝ) ^ k :=
      pow_le_pow_left₀ (by positivity) hdiv_le k
    exact_mod_cast hreal.trans hpow_le

end GTPInstance

end Papers.arxiv_2207_07836
