module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michelle Delcourt, Reaz Huq, Pawel Pralat,
   "Almost All 9-Regular Graphs Have a Modulo-5 Orientation", arXiv:2210.12103,
   https://arxiv.org/abs/2210.12103, DOI: https://doi.org/10.37236/12513. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_12103.PoissonConvergence

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.Monoid

/-!
# Small Subgraph Conditioning Method

This module proves the general small subgraph conditioning theorem of Wormald (1999) and Janson
(1995) via truncated Charlier polynomials and $L^2$ projection (Delcourt–Huq–Prałat,
`arXiv:2210.12103`, Subsection 1.1 `(a)`–`(d)`): under conditions `(a)`–`(d)` with
$\delta_i > -1$, $\mathbb{P}_m(Y_m > 0) \to 1$ as $m \to \infty$.

## Main declarations

* `Papers.arxiv_2210_12103.tendsto_measure_pos_of_smallSubgraphConditioning`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2210.12103`, Subsection 1.1
`(a)`–`(d)`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset Function MeasureTheory ProbabilityTheory Topology
open scoped BigOperators ENNReal Nat

namespace Papers.arxiv_2210_12103

private lemma hasSum_pow_div_factorial (x : ℝ) :
    HasSum (fun n : ℕ ↦ x ^ n / (n ! : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  exact (Real.summable_pow_div_factorial x).hasSum

private lemma prod_le_one_of_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    have hprod_nn : 0 ≤ ∏ j ∈ s, f j :=
      Finset.prod_nonneg fun j hj ↦ h0 j (Finset.mem_insert_of_mem hj)
    have hprod_le : ∏ j ∈ s, f j ≤ 1 :=
      ih (fun j hj ↦ h0 j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ h1 j (Finset.mem_insert_of_mem hj))
    calc f i * ∏ j ∈ s, f j
        ≤ 1 * ∏ j ∈ s, f j :=
          mul_le_mul_of_nonneg_right (h1 i (Finset.mem_insert_self i s)) hprod_nn
      _ = ∏ j ∈ s, f j := one_mul _
      _ ≤ 1 := hprod_le

private lemma tendsto_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {a : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma tendsto_finset_prod {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {a : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun n ↦ ∏ i ∈ s, f i n) atTop (𝓝 (∏ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ ω, ∑ i ∈ s, f i ω ∂μ) = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  have hint : ∀ t : Finset ι, (∀ i ∈ t, Integrable (f i) μ) →
      Integrable (fun ω ↦ ∑ i ∈ t, f i ω) μ := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; exact integrable_zero _ _ _
    | @insert i t hi ih =>
      intro hft
      simp only [Finset.sum_insert hi]
      exact (hft i (Finset.mem_insert_self i t)).add
        (ih fun j hj ↦ hft j (Finset.mem_insert_of_mem hj))
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [integral_add (hf i (Finset.mem_insert_self i s))
      (hint s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-! ### 5. Uniform Positivity of the Infinite Charlier Product Limit -/

private lemma log_one_add_ge_sub_sq {u : ℝ} (hu : -(1 / 2 : ℝ) ≤ u) :
    u - 2 * u ^ 2 ≤ Real.log (1 + u) := by
  have h1u : 0 < 1 + u := by linarith
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr h1u)
  rw [Real.log_inv] at hlog
  have hrat : u - 2 * u ^ 2 ≤ 1 - (1 + u)⁻¹ := by
    rw [le_sub_iff_add_le]
    have hmul : (u - 2 * u ^ 2 + (1 + u)⁻¹) * (1 + u) ≤ 1 * (1 + u) := by
      have hinv : (1 + u)⁻¹ * (1 + u) = 1 := inv_mul_cancel₀ h1u.ne'
      calc (u - 2 * u ^ 2 + (1 + u)⁻¹) * (1 + u)
          = (u - 2 * u ^ 2) * (1 + u) + (1 + u)⁻¹ * (1 + u) := by ring
        _ = (u - 2 * u ^ 2) * (1 + u) + 1 := by rw [hinv]
        _ = 1 + u - u ^ 2 * (2 * u + 1) := by ring
        _ ≤ 1 * (1 + u) := by nlinarith
    exact le_of_mul_le_mul_right hmul h1u
  linarith

private lemma abs_log_one_add_le_two_mul {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u)| ≤ 2 * |u| := by
  rcases abs_le.mp hu with ⟨hlo, hhi⟩
  have h1 := log_one_add_ge_sub_sq hlo
  have h2 := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + u)
  rw [abs_le]
  constructor
  · by_cases hu0 : 0 ≤ u
    · rw [abs_of_nonneg hu0]; nlinarith
    · push Not at hu0
      rw [abs_of_neg hu0]; nlinarith
  · by_cases hu0 : 0 ≤ u
    · rw [abs_of_nonneg hu0]; linarith
    · push Not at hu0
      rw [abs_of_neg hu0]; linarith

private lemma exists_eta_poisson_prod_pos
    (lam delta : ℕ → ℝ) (hlam_pos : ∀ i, 0 < lam i)
    (hdelta_gt : ∀ i, 0 < 1 + delta i)
    (σSq : ℝ) (hc : HasSum (fun i ↦ lam i * (delta i) ^ 2) σSq)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ K : ℕ, ∃ B_min : ℕ, ∀ B ≥ B_min,
      (∑ x : Fin K → Fin (B + 1),
        if (∏ r : Fin K, Real.exp (-lam r.val * delta r.val) *
            (1 + delta r.val) ^ (x r).val) ≤ η then
          ∏ r : Fin K, Real.exp (-lam r.val) * (lam r.val) ^ (x r).val / (((x r).val)! : ℝ)
        else 0) < ε / 4 := by
  have hσSq_nn : 0 ≤ σSq := hc.nonneg fun i ↦ mul_nonneg (hlam_pos i).le (sq_nonneg _)
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp
    (hc.tendsto_sum_nat.eventually
      (Metric.ball_mem_nhds σSq (by positivity : 0 < min (ε / 256) (1 / 16))))
  have htail_sq : ∀ (K : ℕ) (S : Finset (Fin K)),
      (∀ r ∈ S, R₀ ≤ r.val) →
      ∑ r ∈ S, lam r.val * (delta r.val) ^ 2 < min (ε / 256) (1 / 16) := by
    intro K S hS
    have hdisj : Disjoint (Finset.range R₀) (S.image Fin.val) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      rcases Finset.mem_image.mp hi2 with ⟨r, hr, rfl⟩
      have := hS r hr
      rw [Finset.mem_range] at hi1
      omega
    have hsum_le : (∑ i ∈ Finset.range R₀, lam i * (delta i) ^ 2) +
        (∑ i ∈ S.image Fin.val, lam i * (delta i) ^ 2) ≤ σSq := by
      rw [← Finset.sum_union hdisj]
      exact sum_le_hasSum _ (fun i _ ↦ mul_nonneg (hlam_pos i).le (sq_nonneg _)) hc
    have himg : (∑ i ∈ S.image Fin.val, lam i * (delta i) ^ 2) =
        ∑ r ∈ S, lam r.val * (delta r.val) ^ 2 :=
      Finset.sum_image fun a _ b _ h ↦ Fin.ext h
    have hR := hR₀ R₀ le_rfl
    rw [Real.dist_eq] at hR
    linarith [abs_lt.mp hR]
  have hB₀_lim : Tendsto (fun B : ℕ ↦ ∑ i ∈ Finset.range R₀, lam i / ((B + 1 : ℕ) : ℝ))
      atTop (𝓝 0) := by
    simpa using tendsto_finset_sum (Finset.range R₀) fun i _ ↦
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  obtain ⟨B₀, hB₀⟩ := eventually_atTop.mp
    (hB₀_lim.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / 12)))
  have hB₀_bound : ∑ i ∈ Finset.range R₀, lam i / ((B₀ + 1 : ℕ) : ℝ) < ε / 12 := hB₀ B₀ le_rfl
  let C_init : ℝ :=
    ∑ i ∈ Finset.range R₀, (lam i * |delta i| + (B₀ : ℝ) * |Real.log (1 + delta i)|)
  have hC_init_nn : 0 ≤ C_init := Finset.sum_nonneg fun i _ ↦
    add_nonneg (mul_nonneg (hlam_pos i).le (abs_nonneg _))
      (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))
  let η : ℝ := Real.exp (-C_init - 2 * σSq - 1) / 2
  refine ⟨η, by dsimp only [η]; positivity, fun K ↦ ?_⟩
  -- Pick `B_min K` large enough so truncated 1D centered means `E_{≤ B}[t - lam r]` are tiny
  have h1d_trunc_mean : ∀ r : Fin K, Tendsto (fun B : ℕ ↦
      ∑ t ∈ Finset.range (B + 1),
        Real.exp (-lam r.val) * ((lam r.val) ^ t / (t ! : ℝ)) * ((t : ℝ) - lam r.val))
      atTop (𝓝 0) := by
    intro r
    have hsum1 := (hasSum_poisson_descFactorial (lam r.val) 1).tendsto_sum_nat
    have hsum0 := ((hasSum_pow_div_factorial (lam r.val)).mul_left
      (Real.exp (-lam r.val))).tendsto_sum_nat
    have h0_val : Real.exp (-lam r.val) * Real.exp (lam r.val) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [h0_val] at hsum0
    have hdiff := (hsum1.sub (hsum0.mul_const (lam r.val))).comp (tendsto_add_atTop_nat 1)
    rw [pow_one, one_mul, sub_self] at hdiff
    refine hdiff.congr fun B ↦ ?_
    dsimp only [Function.comp_apply]
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp only [Nat.descFactorial_one]
    ring
  let scaleK : ℝ := (K : ℝ) + 1
  have hB_min_ex : ∀ r : Fin K, ∃ B_r : ℕ, ∀ B ≥ B_r,
      |∑ t ∈ Finset.range (B + 1),
        Real.exp (-lam r.val) * ((lam r.val) ^ t / (t ! : ℝ)) * ((t : ℝ) - lam r.val)| *
        |Real.log (1 + delta r.val)| ≤ Real.sqrt (ε / 256) / scaleK := by
    intro r
    by_cases hlog0 : |Real.log (1 + delta r.val)| = 0
    · exact ⟨0, fun B _ ↦ by rw [hlog0, mul_zero]; positivity⟩
    · have hlog_pos : 0 < |Real.log (1 + delta r.val)| :=
        lt_of_le_of_ne (abs_nonneg _) (Ne.symm hlog0)
      have ht := (h1d_trunc_mean r).abs.mul_const |Real.log (1 + delta r.val)|
      rw [abs_zero, zero_mul] at ht
      obtain ⟨B_r, hB_r⟩ := eventually_atTop.mp
        (ht.eventually (Iio_mem_nhds
          (show (0 : ℝ) < Real.sqrt (ε / 256) / scaleK by positivity)))
      exact ⟨B_r, fun B hB ↦ (hB_r B hB).le⟩
  choose B_r hB_r using hB_min_ex
  refine ⟨Finset.univ.sup B_r, fun B hB ↦ ?_⟩
  let p1 (r : Fin K) (t : ℕ) : ℝ := Real.exp (-lam r.val) * ((lam r.val) ^ t / (t ! : ℝ))
  let pAll (x : Fin K → Fin (B + 1)) : ℝ := ∏ r : Fin K, p1 r (x r).val
  have hp1_nn : ∀ r t, 0 ≤ p1 r t := fun r t ↦
    mul_nonneg (Real.exp_pos _).le
      (div_nonneg (pow_nonneg (hlam_pos r.val).le _) (Nat.cast_nonneg _))
  have hpAll_nn : ∀ x, 0 ≤ pAll x := fun x ↦ Finset.prod_nonneg fun r _ ↦ hp1_nn r _
  have hp1_sum_le : ∀ r : Fin K, (∑ t : Fin (B + 1), p1 r t.val) ≤ 1 := by
    intro r
    rw [Finset.sum_fin_eq_sum_range]
    have hrew : (∑ t ∈ Finset.range (B + 1), if h : t < B + 1 then p1 r t else 0) =
        ∑ t ∈ Finset.range (B + 1), p1 r t :=
      Finset.sum_congr rfl fun t ht ↦ by simp only [Finset.mem_range.mp ht, ↓reduceDIte]
    rw [hrew]
    have hhs : HasSum (p1 r) 1 := by
      have h := (hasSum_pow_div_factorial (lam r.val)).mul_left (Real.exp (-lam r.val))
      have h1 : Real.exp (-lam r.val) * Real.exp (lam r.val) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      rwa [h1] at h
    exact sum_le_hasSum _ (fun t _ ↦ hp1_nn r t) hhs
  let S_init : Finset (Fin K) := Finset.univ.filter fun r : Fin K ↦ r.val < R₀
  let S_big : Finset (Fin K) :=
    Finset.univ.filter fun r : Fin K ↦ R₀ ≤ r.val ∧ 1 / 2 < |delta r.val|
  let S_small : Finset (Fin K) :=
    Finset.univ.filter fun r : Fin K ↦ R₀ ≤ r.val ∧ |delta r.val| ≤ 1 / 2
  let Bad1 (x : Fin K → Fin (B + 1)) : Prop := ∃ r ∈ S_init, B₀ < (x r).val
  let Bad2 (x : Fin K → Fin (B + 1)) : Prop := ∃ r ∈ S_big, (x r).val ≠ 0
  let Z (x : Fin K → Fin (B + 1)) : ℝ :=
    ∑ r ∈ S_small, (-lam r.val * delta r.val + ((x r).val : ℝ) * Real.log (1 + delta r.val))
  let Bad3 (x : Fin K → Fin (B + 1)) : Prop := 1 < |Z x|
  have hcover : ∀ x : Fin K → Fin (B + 1),
      (∏ r : Fin K, Real.exp (-lam r.val * delta r.val) *
        (1 + delta r.val) ^ (x r).val) ≤ η →
      Bad1 x ∨ Bad2 x ∨ Bad3 x := by
    intro x hle
    by_contra hnone
    push Not at hnone
    rcases hnone with ⟨hn1, hn2, hn3⟩
    dsimp only [Bad1, Bad2, Bad3] at hn1 hn2 hn3
    push Not at hn1 hn2 hn3
    have hprod_exp : (∏ r : Fin K, Real.exp (-lam r.val * delta r.val) *
        (1 + delta r.val) ^ (x r).val) =
        Real.exp (∑ r : Fin K,
          (-lam r.val * delta r.val + ((x r).val : ℝ) * Real.log (1 + delta r.val))) := by
      have hterm : ∀ r : Fin K,
          Real.exp (-lam r.val * delta r.val) * (1 + delta r.val) ^ (x r).val =
          Real.exp (-lam r.val * delta r.val + ((x r).val : ℝ) * Real.log (1 + delta r.val)) := by
        intro r
        rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log (hdelta_gt r.val)]
      simp_rw [hterm, Real.exp_sum]
    have hpart_S : (Finset.univ : Finset (Fin K)) = S_init ∪ S_big ∪ S_small := by
      ext r
      simp only [S_init, S_big, S_small, Finset.mem_univ, Finset.mem_union,
        Finset.mem_filter, true_and]
      refine ⟨fun _ ↦ ?_, fun _ ↦ trivial⟩
      by_cases hlt : r.val < R₀
      · exact Or.inl (Or.inl hlt)
      · by_cases hbig : 1 / 2 < |delta r.val|
        · exact Or.inl (Or.inr ⟨by omega, hbig⟩)
        · exact Or.inr ⟨by omega, not_lt.mp hbig⟩
    have hdisj12 : Disjoint S_init S_big := by
      rw [Finset.disjoint_left]; intro r h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2.1
      omega
    have hdisj13 : Disjoint S_init S_small := by
      rw [Finset.disjoint_left]; intro r h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2.1
      omega
    have hdisj23 : Disjoint S_big S_small := by
      rw [Finset.disjoint_left]; intro r h1 h2
      have := (Finset.mem_filter.mp h1).2.2
      have := (Finset.mem_filter.mp h2).2.2
      linarith
    have hsum_split : (∑ r : Fin K,
        (-lam r.val * delta r.val + ((x r).val : ℝ) * Real.log (1 + delta r.val))) =
        (∑ r ∈ S_init,
          (-lam r.val * delta r.val + ((x r).val : ℝ) * Real.log (1 + delta r.val))) +
        (∑ r ∈ S_big,
          (-lam r.val * delta r.val + ((x r).val : ℝ) * Real.log (1 + delta r.val))) +
        Z x := by
      rw [hpart_S, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisj13, hdisj23⟩),
        Finset.sum_union hdisj12]
    have hinit_ge : -C_init ≤ ∑ r ∈ S_init,
        (-lam r.val * delta r.val + ((x r).val : ℝ) * Real.log (1 + delta r.val)) := by
      have himg_init : (∑ i ∈ S_init.image Fin.val,
          (lam i * |delta i| + (B₀ : ℝ) * |Real.log (1 + delta i)|)) =
          ∑ r ∈ S_init, (lam r.val * |delta r.val| + (B₀ : ℝ) * |Real.log (1 + delta r.val)|) :=
        Finset.sum_image fun a _ b _ h ↦ Fin.ext h
      have hle_abs : |∑ r ∈ S_init,
          (-lam r.val * delta r.val + ((x r).val : ℝ) * Real.log (1 + delta r.val))| ≤ C_init := by
        calc |∑ r ∈ S_init,
              (-lam r.val * delta r.val + ((x r).val : ℝ) * Real.log (1 + delta r.val))|
            ≤ ∑ r ∈ S_init,
                |-lam r.val * delta r.val + ((x r).val : ℝ) * Real.log (1 + delta r.val)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ r ∈ S_init,
                (lam r.val * |delta r.val| + (B₀ : ℝ) * |Real.log (1 + delta r.val)|) := by
              refine Finset.sum_le_sum fun r hr ↦ ?_
              have hxB : (x r).val ≤ B₀ := hn1 r hr
              calc |-lam r.val * delta r.val + ((x r).val : ℝ) * Real.log (1 + delta r.val)|
                  ≤ |-lam r.val * delta r.val| +
                      |((x r).val : ℝ) * Real.log (1 + delta r.val)| := abs_add_le _ _
                _ = lam r.val * |delta r.val| +
                      ((x r).val : ℝ) * |Real.log (1 + delta r.val)| := by
                    rw [abs_mul, abs_neg, abs_of_pos (hlam_pos r.val), abs_mul, Nat.abs_cast]
                _ ≤ lam r.val * |delta r.val| + (B₀ : ℝ) * |Real.log (1 + delta r.val)| := by
                    gcongr
          _ = ∑ i ∈ S_init.image Fin.val,
                (lam i * |delta i| + (B₀ : ℝ) * |Real.log (1 + delta i)|) :=
              himg_init.symm
          _ ≤ C_init := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ ↦
                add_nonneg (mul_nonneg (hlam_pos i).le (abs_nonneg _))
                  (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))
              intro i hi
              rcases Finset.mem_image.mp hi with ⟨r, hr, rfl⟩
              exact Finset.mem_range.mpr (Finset.mem_filter.mp hr).2
      linarith [(abs_le.mp hle_abs).1]
    have hbig_ge : -2 * σSq ≤ ∑ r ∈ S_big,
        (-lam r.val * delta r.val + ((x r).val : ℝ) * Real.log (1 + delta r.val)) := by
      have hterm : ∀ r ∈ S_big,
          -2 * (lam r.val * (delta r.val) ^ 2) ≤
          -lam r.val * delta r.val + ((x r).val : ℝ) * Real.log (1 + delta r.val) := by
        intro r hr
        have hx0 : (x r).val = 0 := hn2 r hr
        have hbig : 1 / 2 < |delta r.val| := (Finset.mem_filter.mp hr).2.2
        have hd_sq : |delta r.val| ≤ 2 * (delta r.val) ^ 2 := by
          have : |delta r.val| ^ 2 = (delta r.val) ^ 2 := sq_abs _
          nlinarith [abs_nonneg (delta r.val)]
        have hl_pos := hlam_pos r.val
        have h1 : lam r.val * delta r.val ≤ lam r.val * |delta r.val| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) hl_pos.le
        have h2 : lam r.val * |delta r.val| ≤ 2 * (lam r.val * (delta r.val) ^ 2) := by
          nlinarith
        simp only [hx0, Nat.cast_zero, zero_mul, add_zero]
        linarith
      have hsum_big : ∑ r ∈ S_big, lam r.val * (delta r.val) ^ 2 ≤ σSq := by
        have himg_big : (∑ i ∈ S_big.image Fin.val, lam i * (delta i) ^ 2) =
            ∑ r ∈ S_big, lam r.val * (delta r.val) ^ 2 :=
          Finset.sum_image fun a _ b _ h ↦ Fin.ext h
        rw [← himg_big]
        exact sum_le_hasSum _ (fun i _ ↦ mul_nonneg (hlam_pos i).le (sq_nonneg _)) hc
      calc -2 * σSq ≤ -2 * ∑ r ∈ S_big, lam r.val * (delta r.val) ^ 2 := by linarith
        _ = ∑ r ∈ S_big, -2 * (lam r.val * (delta r.val) ^ 2) := by rw [Finset.mul_sum]
        _ ≤ ∑ r ∈ S_big,
              (-lam r.val * delta r.val + ((x r).val : ℝ) * Real.log (1 + delta r.val)) :=
            Finset.sum_le_sum hterm
    have hsmall_ge : -1 ≤ Z x := by
      have := (abs_le.mp hn3).1
      linarith
    have hexp_ge : 2 * η ≤ Real.exp (∑ r : Fin K,
        (-lam r.val * delta r.val + ((x r).val : ℝ) * Real.log (1 + delta r.val))) := by
      have hη2 : 2 * η = Real.exp (-C_init - 2 * σSq - 1) := by dsimp only [η]; ring
      rw [hη2]
      exact Real.exp_le_exp.mpr (by linarith)
    rw [hprod_exp] at hle
    have hη_pos : 0 < η := by dsimp only [η]; positivity
    linarith
  -- Helper: marginal sum of `pAll` when coordinate `r₀` satisfies predicate `q`
  have hmarg : ∀ (r₀ : Fin K) (q : Fin (B + 1) → Prop) [DecidablePred q],
      (∑ x : Fin K → Fin (B + 1), if q (x r₀) then pAll x else 0) ≤
      ∑ t : Fin (B + 1), if q t then p1 r₀ t.val else 0 := by
    intro r₀ q _
    have hprod_eq : (∑ x : Fin K → Fin (B + 1), if q (x r₀) then pAll x else 0) =
        ∏ r : Fin K, ∑ t : Fin (B + 1),
          if r = r₀ then (if q t then p1 r₀ t.val else 0) else p1 r t.val := by
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hq : q (x r₀)
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hq h]
        dsimp only [pAll]
        refine Finset.prod_congr rfl fun r _ ↦ ?_
        by_cases hr : r = r₀
        · subst hr; simp [hq]
        · simp [hr]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hq]
        symm
        refine Finset.prod_eq_zero (Finset.mem_univ r₀) ?_
        simp [hq]
    rw [hprod_eq, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
    simp only [↓reduceIte]
    have hrest : (∏ r ∈ Finset.univ.erase r₀,
        ∑ t : Fin (B + 1),
          if r = r₀ then (if q t then p1 r₀ t.val else 0) else p1 r t.val) ≤ 1 := by
      refine prod_le_one_of_nonneg _ _
        (fun r _ ↦ Finset.sum_nonneg fun t _ ↦ by
          split_ifs <;> [exact hp1_nn _ _; exact le_rfl; exact hp1_nn _ _])
        fun r hr ↦ ?_
      have hne : r ≠ r₀ := (Finset.mem_erase.mp hr).1
      simp_rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
      exact hp1_sum_le r
    exact mul_le_of_le_one_right
      (Finset.sum_nonneg fun t _ ↦ by split_ifs <;> [exact hp1_nn _ _; exact le_rfl]) hrest
  -- Bound 1: `Bad1`
  have hbad1_bound : (∑ x : Fin K → Fin (B + 1), if Bad1 x then pAll x else 0) < ε / 12 := by
    have hle1 : (∑ x : Fin K → Fin (B + 1), if Bad1 x then pAll x else 0) ≤
        ∑ r ∈ S_init, ∑ x : Fin K → Fin (B + 1), if B₀ < (x r).val then pAll x else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      by_cases hb : Bad1 x
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hb h]
        rcases hb with ⟨r₀, hr₀, hgt⟩
        calc pAll x = if B₀ < (x r₀).val then pAll x else 0 :=
              (ite_eq_left_iff.mpr fun h ↦ absurd hgt h).symm
          _ ≤ ∑ r ∈ S_init, if B₀ < (x r).val then pAll x else 0 :=
              Finset.single_le_sum (f := fun r ↦ if B₀ < (x r).val then pAll x else 0)
                (fun r _ ↦ by split_ifs <;> [exact hpAll_nn x; exact le_rfl]) hr₀
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hb]
        exact Finset.sum_nonneg fun r _ ↦ by split_ifs <;> [exact hpAll_nn x; exact le_rfl]
    have h1d_gt : ∀ r : Fin K,
        (∑ t : Fin (B + 1), if B₀ < t.val then p1 r t.val else 0) ≤
        lam r.val / ((B₀ + 1 : ℕ) : ℝ) := by
      intro r
      have hterm : ∀ t : Fin (B + 1),
          (if B₀ < t.val then p1 r t.val else 0) ≤
          (1 / ((B₀ + 1 : ℕ) : ℝ)) * (p1 r t.val * (t.val.descFactorial 1 : ℝ)) := by
        intro t
        split_ifs with hgt
        · have hle : ((B₀ + 1 : ℕ) : ℝ) ≤ (t.val : ℝ) := by exact_mod_cast hgt
          have hpos : (0 : ℝ) < ((B₀ + 1 : ℕ) : ℝ) := by positivity
          rw [Nat.descFactorial_one, one_div, inv_mul_eq_div, le_div_iff₀ hpos]
          nlinarith [hp1_nn r t.val]
        · exact mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _))
            (mul_nonneg (hp1_nn r t.val) (Nat.cast_nonneg _))
      refine (Finset.sum_le_sum fun t _ ↦ hterm t).trans ?_
      rw [← Finset.mul_sum, Finset.sum_fin_eq_sum_range]
      have hrew : (∑ t ∈ Finset.range (B + 1),
          if h : t < B + 1 then p1 r t * (t.descFactorial 1 : ℝ) else 0) =
          ∑ t ∈ Finset.range (B + 1), p1 r t * (t.descFactorial 1 : ℝ) :=
        Finset.sum_congr rfl fun t ht ↦ by simp only [Finset.mem_range.mp ht, ↓reduceDIte]
      rw [hrew]
      have hsum_le :
          (∑ t ∈ Finset.range (B + 1), p1 r t * (t.descFactorial 1 : ℝ)) ≤ lam r.val := by
        dsimp only [p1]
        simpa only [pow_one] using sum_le_hasSum (Finset.range (B + 1))
          (fun t _ ↦ mul_nonneg
            (mul_nonneg (Real.exp_pos _).le (div_nonneg (pow_nonneg (hlam_pos r.val).le _)
              (Nat.cast_nonneg _)))
            (Nat.cast_nonneg _))
          (hasSum_poisson_descFactorial (lam r.val) 1)
      rw [one_div, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right hsum_le (Nat.cast_nonneg _)
    have himg_init2 : (∑ i ∈ S_init.image Fin.val, lam i / ((B₀ + 1 : ℕ) : ℝ)) =
        ∑ r ∈ S_init, lam r.val / ((B₀ + 1 : ℕ) : ℝ) :=
      Finset.sum_image fun a _ b _ h ↦ Fin.ext h
    calc (∑ x : Fin K → Fin (B + 1), if Bad1 x then pAll x else 0)
        ≤ ∑ r ∈ S_init, lam r.val / ((B₀ + 1 : ℕ) : ℝ) :=
          hle1.trans (Finset.sum_le_sum fun r _ ↦ (hmarg r _).trans (h1d_gt r))
      _ = ∑ i ∈ S_init.image Fin.val, lam i / ((B₀ + 1 : ℕ) : ℝ) :=
          himg_init2.symm
      _ ≤ ∑ i ∈ Finset.range R₀, lam i / ((B₀ + 1 : ℕ) : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun i hi ↦ by
              rcases Finset.mem_image.mp hi with ⟨r, hr, rfl⟩
              exact Finset.mem_range.mpr (Finset.mem_filter.mp hr).2)
            (fun i _ _ ↦ div_nonneg (hlam_pos i).le (Nat.cast_nonneg _))
      _ < ε / 12 := hB₀_bound
  -- Bound 2: `Bad2`
  have hbad2_bound : (∑ x : Fin K → Fin (B + 1), if Bad2 x then pAll x else 0) < ε / 12 := by
    have hle2 : (∑ x : Fin K → Fin (B + 1), if Bad2 x then pAll x else 0) ≤
        ∑ r ∈ S_big, ∑ x : Fin K → Fin (B + 1), if (x r).val ≠ 0 then pAll x else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      by_cases hb : Bad2 x
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hb h]
        rcases hb with ⟨r₀, hr₀, hne⟩
        calc pAll x = if (x r₀).val ≠ 0 then pAll x else 0 :=
              (ite_eq_left_iff.mpr fun h ↦ absurd hne h).symm
          _ ≤ ∑ r ∈ S_big, if (x r).val ≠ 0 then pAll x else 0 :=
              Finset.single_le_sum (f := fun r ↦ if (x r).val ≠ 0 then pAll x else 0)
                (fun r _ ↦ by split_ifs <;> [exact hpAll_nn x; exact le_rfl]) hr₀
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hb]
        exact Finset.sum_nonneg fun r _ ↦ by split_ifs <;> [exact hpAll_nn x; exact le_rfl]
    have h1d_ne : ∀ r : Fin K,
        (∑ t : Fin (B + 1), if t.val ≠ 0 then p1 r t.val else 0) ≤ lam r.val := by
      intro r
      have hterm : ∀ t : Fin (B + 1),
          (if t.val ≠ 0 then p1 r t.val else 0) ≤ p1 r t.val * (t.val.descFactorial 1 : ℝ) := by
        intro t
        split_ifs with hne
        · rw [Nat.descFactorial_one]
          have h1 : (1 : ℝ) ≤ (t.val : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne
          nlinarith [hp1_nn r t.val]
        · exact mul_nonneg (hp1_nn r t.val) (Nat.cast_nonneg _)
      refine (Finset.sum_le_sum fun t _ ↦ hterm t).trans ?_
      rw [Finset.sum_fin_eq_sum_range]
      have hrew : (∑ t ∈ Finset.range (B + 1),
          if h : t < B + 1 then p1 r t * (t.descFactorial 1 : ℝ) else 0) =
          ∑ t ∈ Finset.range (B + 1), p1 r t * (t.descFactorial 1 : ℝ) :=
        Finset.sum_congr rfl fun t ht ↦ by simp only [Finset.mem_range.mp ht, ↓reduceDIte]
      rw [hrew]
      dsimp only [p1]
      simpa only [pow_one] using sum_le_hasSum (Finset.range (B + 1))
        (fun t _ ↦ mul_nonneg
          (mul_nonneg (Real.exp_pos _).le (div_nonneg (pow_nonneg (hlam_pos r.val).le _)
            (Nat.cast_nonneg _)))
          (Nat.cast_nonneg _))
        (hasSum_poisson_descFactorial (lam r.val) 1)
    have htail_big := htail_sq K S_big fun r hr ↦ (Finset.mem_filter.mp hr).2.1
    calc (∑ x : Fin K → Fin (B + 1), if Bad2 x then pAll x else 0)
        ≤ ∑ r ∈ S_big, lam r.val :=
          hle2.trans (Finset.sum_le_sum fun r _ ↦ (hmarg r _).trans (h1d_ne r))
      _ ≤ ∑ r ∈ S_big, 4 * (lam r.val * (delta r.val) ^ 2) := by
          refine Finset.sum_le_sum fun r hr ↦ ?_
          have hbig : 1 / 2 < |delta r.val| := (Finset.mem_filter.mp hr).2.2
          have hsq : 1 ≤ 4 * (delta r.val) ^ 2 := by
            have : |delta r.val| ^ 2 = (delta r.val) ^ 2 := sq_abs _
            nlinarith [abs_nonneg (delta r.val)]
          nlinarith [hlam_pos r.val]
      _ = 4 * ∑ r ∈ S_big, lam r.val * (delta r.val) ^ 2 := by rw [← Finset.mul_sum]
      _ < 4 * min (ε / 256) (1 / 16) := by linarith
      _ ≤ 4 * (ε / 256) := by linarith [show min (ε / 256) (1 / 16) ≤ ε / 256 from min_le_left _ _]
      _ < ε / 12 := by linarith
  -- Bound 3: `Bad3` via Chebyshev on `Z x`
  have hbad3_bound : (∑ x : Fin K → Fin (B + 1), if Bad3 x then pAll x else 0) < ε / 12 := by
    let m_small : ℝ := ∑ r ∈ S_small, lam r.val * (Real.log (1 + delta r.val) - delta r.val)
    have hm_abs : |m_small| < 1 / 2 := by
      have htail_s := htail_sq K S_small fun r hr ↦ (Finset.mem_filter.mp hr).2.1
      calc |m_small| ≤ ∑ r ∈ S_small, |lam r.val * (Real.log (1 + delta r.val) - delta r.val)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ r ∈ S_small, 2 * (lam r.val * (delta r.val) ^ 2) := by
            refine Finset.sum_le_sum fun r hr ↦ ?_
            have hsm : |delta r.val| ≤ 1 / 2 := (Finset.mem_filter.mp hr).2.2
            rcases abs_le.mp hsm with ⟨hlo, hhi⟩
            have hlog1 := log_one_add_ge_sub_sq hlo
            have hlog2 := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + delta r.val)
            rw [abs_mul, abs_of_pos (hlam_pos r.val), ← mul_assoc, mul_comm 2 (lam r.val),
              mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ (hlam_pos r.val).le
            rw [abs_le]
            constructor <;> linarith
        _ = 2 * ∑ r ∈ S_small, lam r.val * (delta r.val) ^ 2 := by rw [← Finset.mul_sum]
        _ < 2 * min (ε / 256) (1 / 16) := by linarith
        _ ≤ 2 * (1 / 16) := by linarith [show min (ε / 256) (1 / 16) ≤ 1 / 16 from min_le_right _ _]
        _ < 1 / 2 := by norm_num
    have hcheb : (∑ x : Fin K → Fin (B + 1), if Bad3 x then pAll x else 0) ≤
        4 * ∑ x : Fin K → Fin (B + 1), pAll x * (Z x - m_small) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      split_ifs with hb
      · dsimp only [Bad3] at hb
        have hdiff : 1 / 2 ≤ |Z x - m_small| := by
          have := abs_sub_abs_le_abs_sub (Z x) m_small
          linarith [(abs_lt.mp hm_abs).2]
        have hsq : 1 ≤ 4 * (Z x - m_small) ^ 2 := by
          have : |Z x - m_small| ^ 2 = (Z x - m_small) ^ 2 := sq_abs _
          nlinarith [abs_nonneg (Z x - m_small)]
        nlinarith [hpAll_nn x]
      · exact mul_nonneg (by norm_num) (mul_nonneg (hpAll_nn x) (sq_nonneg _))
    let f_r (r : Fin K) (t : ℕ) : ℝ := ((t : ℝ) - lam r.val) * Real.log (1 + delta r.val)
    have hZ_sub : ∀ x : Fin K → Fin (B + 1), Z x - m_small = ∑ r ∈ S_small, f_r r (x r).val := by
      intro x
      dsimp only [Z, m_small, f_r]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      ring
    have hvar_exp : (∑ x : Fin K → Fin (B + 1), pAll x * (Z x - m_small) ^ 2) =
        (∑ r ∈ S_small, ∑ x : Fin K → Fin (B + 1), pAll x * (f_r r (x r).val) ^ 2) +
        ∑ r₁ ∈ S_small, ∑ r₂ ∈ S_small.erase r₁,
          ∑ x : Fin K → Fin (B + 1), pAll x * (f_r r₁ (x r₁).val * f_r r₂ (x r₂).val) := by
      simp_rw [hZ_sub]
      have hsq_sum : ∀ x : Fin K → Fin (B + 1),
          (∑ r ∈ S_small, f_r r (x r).val) ^ 2 =
          (∑ r ∈ S_small, (f_r r (x r).val) ^ 2) +
          ∑ r₁ ∈ S_small, ∑ r₂ ∈ S_small.erase r₁, f_r r₁ (x r₁).val * f_r r₂ (x r₂).val := by
        intro x
        rw [sq, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        have hsplit_r₁ : ∀ r₁ ∈ S_small,
            (∑ r₂ ∈ S_small, f_r r₁ (x r₁).val * f_r r₂ (x r₂).val) =
            (f_r r₁ (x r₁).val) ^ 2 +
              ∑ r₂ ∈ S_small.erase r₁, f_r r₁ (x r₁).val * f_r r₂ (x r₂).val := by
          intro r₁ hr₁
          rw [← Finset.add_sum_erase S_small _ hr₁, sq]
        rw [Finset.sum_congr rfl hsplit_r₁, Finset.sum_add_distrib]
      simp_rw [hsq_sum, mul_add, Finset.sum_add_distrib]
      congr 1
      · simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
      · simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
        rw [Finset.sum_comm]
    -- Bound diagonal terms
    have hdiag_le : (∑ r ∈ S_small, ∑ x : Fin K → Fin (B + 1), pAll x * (f_r r (x r).val) ^ 2) ≤
        4 * ∑ r ∈ S_small, lam r.val * (delta r.val) ^ 2 := by
      have h1d_var : ∀ r : Fin K,
          HasSum (fun t : ℕ ↦ p1 r t * ((t : ℝ) - lam r.val) ^ 2) (lam r.val) := by
        intro r
        have hs0 := ((hasSum_pow_div_factorial (lam r.val)).mul_left
          (Real.exp (-lam r.val))).mul_left ((lam r.val) ^ 2)
        have h0_v : Real.exp (-lam r.val) * Real.exp (lam r.val) = 1 := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        rw [h0_v, mul_one] at hs0
        have hs1 := (hasSum_poisson_descFactorial (lam r.val) 1).mul_left (1 - 2 * lam r.val)
        have hs2 := hasSum_poisson_descFactorial (lam r.val) 2
        convert (hs2.add hs1).add hs0 using 1
        · ext t
          dsimp only [p1]
          have hdf2 : (t.descFactorial 2 : ℝ) = (t : ℝ) * ((t : ℝ) - 1) := by
            by_cases ht2 : 2 ≤ t
            · rw [Nat.descFactorial_succ, Nat.descFactorial_one, Nat.cast_mul,
                Nat.cast_sub (by omega : 1 ≤ t)]
              ring
            · interval_cases t <;> simp
          rw [hdf2, Nat.descFactorial_one]
          ring
        · ring
      have hterm_r : ∀ r ∈ S_small,
          (∑ x : Fin K → Fin (B + 1), pAll x * (f_r r (x r).val) ^ 2) ≤
          4 * (lam r.val * (delta r.val) ^ 2) := by
        intro r hr
        have hsm : |delta r.val| ≤ 1 / 2 := (Finset.mem_filter.mp hr).2.2
        have hprod_r : (∑ x : Fin K → Fin (B + 1), pAll x * (f_r r (x r).val) ^ 2) =
            (∑ t : Fin (B + 1), p1 r t.val * (f_r r t.val) ^ 2) *
              ∏ s ∈ Finset.univ.erase r, ∑ t : Fin (B + 1), p1 s t.val := by
          have h1 : (∑ x : Fin K → Fin (B + 1), pAll x * (f_r r (x r).val) ^ 2) =
              ∏ s : Fin K, ∑ t : Fin (B + 1),
                if s = r then p1 r t.val * (f_r r t.val) ^ 2 else p1 s t.val := by
            rw [Fintype.prod_sum]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            dsimp only [pAll]
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r),
              ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
            simp only [↓reduceIte]
            have hsub : ∀ s ∈ Finset.univ.erase r,
                (if s = r then p1 r (x s).val * (f_r r (x s).val) ^ 2 else p1 s (x s).val) =
                p1 s (x s).val := fun s hs ↦
              ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hs).1
            rw [Finset.prod_congr rfl hsub]
            ring
          rw [h1, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
          simp only [↓reduceIte]
          congr 1
          refine Finset.prod_congr rfl fun s hs ↦ Finset.sum_congr rfl fun t _ ↦ ?_
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hs).1]
        rw [hprod_r]
        have hrest_le : (∏ s ∈ Finset.univ.erase r, ∑ t : Fin (B + 1), p1 s t.val) ≤ 1 :=
          prod_le_one_of_nonneg _ _
            (fun s _ ↦ Finset.sum_nonneg fun t _ ↦ hp1_nn s t.val)
            (fun s _ ↦ hp1_sum_le s)
        have h1d_le : (∑ t : Fin (B + 1), p1 r t.val * (f_r r t.val) ^ 2) ≤
            4 * (lam r.val * (delta r.val) ^ 2) := by
          have hlog_sq : (Real.log (1 + delta r.val)) ^ 2 ≤ 4 * (delta r.val) ^ 2 := by
            have habs := abs_log_one_add_le_two_mul hsm
            have h1 : |Real.log (1 + delta r.val)| ^ 2 = (Real.log (1 + delta r.val)) ^ 2 :=
              sq_abs _
            have h2 : |delta r.val| ^ 2 = (delta r.val) ^ 2 := sq_abs _
            nlinarith [abs_nonneg (Real.log (1 + delta r.val)), abs_nonneg (delta r.val)]
          have hsum_t : (∑ t : Fin (B + 1), p1 r t.val * ((t.val : ℝ) - lam r.val) ^ 2) ≤
              lam r.val := by
            rw [Finset.sum_fin_eq_sum_range]
            have hrew : (∑ t ∈ Finset.range (B + 1),
                if h : t < B + 1 then p1 r t * ((t : ℝ) - lam r.val) ^ 2 else 0) =
                ∑ t ∈ Finset.range (B + 1), p1 r t * ((t : ℝ) - lam r.val) ^ 2 :=
              Finset.sum_congr rfl fun t ht ↦ by simp only [Finset.mem_range.mp ht, ↓reduceDIte]
            rw [hrew]
            exact sum_le_hasSum _ (fun t _ ↦ mul_nonneg (hp1_nn r t) (sq_nonneg _)) (h1d_var r)
          calc (∑ t : Fin (B + 1), p1 r t.val * (f_r r t.val) ^ 2)
              = (Real.log (1 + delta r.val)) ^ 2 *
                  ∑ t : Fin (B + 1), p1 r t.val * ((t.val : ℝ) - lam r.val) ^ 2 := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun t _ ↦ ?_
                dsimp only [f_r]
                ring
            _ ≤ (4 * (delta r.val) ^ 2) * lam r.val :=
                mul_le_mul hlog_sq hsum_t
                  (Finset.sum_nonneg fun t _ ↦ mul_nonneg (hp1_nn r t.val) (sq_nonneg _))
                  (mul_nonneg (by norm_num) (sq_nonneg _))
            _ = 4 * (lam r.val * (delta r.val) ^ 2) := by ring
        exact mul_le_of_le_one_right
          (Finset.sum_nonneg fun t _ ↦ mul_nonneg (hp1_nn r t.val) (sq_nonneg _))
          hrest_le |>.trans h1d_le
      calc (∑ r ∈ S_small, ∑ x : Fin K → Fin (B + 1), pAll x * (f_r r (x r).val) ^ 2)
          ≤ ∑ r ∈ S_small, 4 * (lam r.val * (delta r.val) ^ 2) := Finset.sum_le_sum hterm_r
        _ = 4 * ∑ r ∈ S_small, lam r.val * (delta r.val) ^ 2 := by rw [← Finset.mul_sum]
    -- Bound off-diagonal terms using `B ≥ Finset.univ.sup B_r`
    have hoff_le : (∑ r₁ ∈ S_small, ∑ r₂ ∈ S_small.erase r₁,
        ∑ x : Fin K → Fin (B + 1), pAll x * (f_r r₁ (x r₁).val * f_r r₂ (x r₂).val)) ≤
        ε / 256 := by
      have hpair : ∀ (r₁ : Fin K) (r₂ : Fin K), r₁ ≠ r₂ →
          |∑ x : Fin K → Fin (B + 1), pAll x * (f_r r₁ (x r₁).val * f_r r₂ (x r₂).val)| ≤
          (Real.sqrt (ε / 256) / scaleK) ^ 2 := by
        intro r₁ r₂ hne
        have hprod_12 : (∑ x : Fin K → Fin (B + 1),
            pAll x * (f_r r₁ (x r₁).val * f_r r₂ (x r₂).val)) =
            (∑ t : Fin (B + 1), p1 r₁ t.val * f_r r₁ t.val) *
            (∑ t : Fin (B + 1), p1 r₂ t.val * f_r r₂ t.val) *
            ∏ s ∈ (Finset.univ.erase r₁).erase r₂, ∑ t : Fin (B + 1), p1 s t.val := by
          have h1 : (∑ x : Fin K → Fin (B + 1),
              pAll x * (f_r r₁ (x r₁).val * f_r r₂ (x r₂).val)) =
              ∏ s : Fin K, ∑ t : Fin (B + 1),
                if s = r₁ then p1 r₁ t.val * f_r r₁ t.val
                else if s = r₂ then p1 r₂ t.val * f_r r₂ t.val
                else p1 s t.val := by
            rw [Fintype.prod_sum]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            dsimp only [pAll]
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₁),
              ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₁),
              ← Finset.mul_prod_erase (Finset.univ.erase r₁) _
                (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ r₂⟩),
              ← Finset.mul_prod_erase (Finset.univ.erase r₁) _
                (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ r₂⟩)]
            simp only [↓reduceIte, ite_eq_right_iff.mpr fun h ↦ absurd h hne.symm]
            have hsub : ∀ s ∈ (Finset.univ.erase r₁).erase r₂,
                (if s = r₁ then p1 r₁ (x s).val * f_r r₁ (x s).val
                 else if s = r₂ then p1 r₂ (x s).val * f_r r₂ (x s).val
                 else p1 s (x s).val) = p1 s (x s).val := by
              intro s hs
              rw [ite_eq_right_iff.mpr fun h ↦
                    absurd h (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1,
                ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hs).1]
            rw [Finset.prod_congr rfl hsub]
            ring
          rw [h1, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₁),
            ← Finset.mul_prod_erase (Finset.univ.erase r₁) _
              (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ r₂⟩)]
          simp only [↓reduceIte, ite_eq_right_iff.mpr fun h ↦ absurd h hne.symm]
          have hsub2 : ∀ s ∈ (Finset.univ.erase r₁).erase r₂,
              (∑ t : Fin (B + 1),
                if s = r₁ then p1 r₁ t.val * f_r r₁ t.val
                else if s = r₂ then p1 r₂ t.val * f_r r₂ t.val
                else p1 s t.val) = ∑ t : Fin (B + 1), p1 s t.val := by
            intro s hs
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            rw [ite_eq_right_iff.mpr fun h ↦
                  absurd h (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1,
              ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hs).1]
          rw [Finset.prod_congr rfl hsub2]
          ring
        rw [hprod_12, abs_mul, abs_mul]
        have h1d_f : ∀ r : Fin K,
            |∑ t : Fin (B + 1), p1 r t.val * f_r r t.val| ≤ Real.sqrt (ε / 256) / scaleK := by
          intro r
          have hrew : (∑ t : Fin (B + 1), p1 r t.val * f_r r t.val) =
              (∑ t ∈ Finset.range (B + 1),
                Real.exp (-lam r.val) * ((lam r.val) ^ t / (t ! : ℝ)) * ((t : ℝ) - lam r.val)) *
              Real.log (1 + delta r.val) := by
            rw [Finset.sum_fin_eq_sum_range, Finset.sum_mul]
            refine Finset.sum_congr rfl fun t ht ↦ ?_
            simp only [Finset.mem_range.mp ht, ↓reduceDIte]
            dsimp only [p1, f_r]
            ring
          rw [hrew, abs_mul]
          exact hB_r r B ((Finset.le_sup (f := B_r) (Finset.mem_univ r)).trans hB)
        have hrest_abs : |∏ s ∈ (Finset.univ.erase r₁).erase r₂,
            ∑ t : Fin (B + 1), p1 s t.val| ≤ 1 := by
          rw [abs_of_nonneg (Finset.prod_nonneg fun s _ ↦
            Finset.sum_nonneg fun t _ ↦ hp1_nn s t.val)]
          exact prod_le_one_of_nonneg _ _
            (fun s _ ↦ Finset.sum_nonneg fun t _ ↦ hp1_nn s t.val)
            (fun s _ ↦ hp1_sum_le s)
        calc |∑ t : Fin (B + 1), p1 r₁ t.val * f_r r₁ t.val| *
              |∑ t : Fin (B + 1), p1 r₂ t.val * f_r r₂ t.val| *
              |∏ s ∈ (Finset.univ.erase r₁).erase r₂, ∑ t : Fin (B + 1), p1 s t.val|
            ≤ (Real.sqrt (ε / 256) / scaleK) * (Real.sqrt (ε / 256) / scaleK) * 1 := by
              gcongr
              · exact h1d_f r₁
              · exact h1d_f r₂
          _ = (Real.sqrt (ε / 256) / scaleK) ^ 2 := by ring
      have hK1 : (#S_small : ℝ) ≤ (K : ℝ) := by
        exact_mod_cast (Finset.card_le_univ S_small).trans_eq (Fintype.card_fin K)
      have hK2 : ∀ r₁ : Fin K, (#(S_small.erase r₁) : ℝ) ≤ (K : ℝ) := fun r₁ ↦ by
        exact_mod_cast ((Finset.card_erase_le).trans (Finset.card_le_univ S_small)).trans_eq
          (Fintype.card_fin K)
      have hKs_sq : ((K : ℝ) / scaleK) ^ 2 * (Real.sqrt (ε / 256)) ^ 2 ≤ ε / 256 := by
        have hKs : (K : ℝ) / scaleK ≤ 1 := by
          dsimp only [scaleK]
          rw [div_le_one (by positivity)]
          linarith
        have hKs_nn : 0 ≤ (K : ℝ) / scaleK := by dsimp only [scaleK]; positivity
        have hsq1 : ((K : ℝ) / scaleK) ^ 2 ≤ 1 := by nlinarith
        rw [Real.sq_sqrt (by positivity)]
        nlinarith
      calc (∑ r₁ ∈ S_small, ∑ r₂ ∈ S_small.erase r₁,
              ∑ x : Fin K → Fin (B + 1), pAll x * (f_r r₁ (x r₁).val * f_r r₂ (x r₂).val))
          ≤ ∑ r₁ ∈ S_small, ∑ r₂ ∈ S_small.erase r₁,
              |∑ x : Fin K → Fin (B + 1), pAll x * (f_r r₁ (x r₁).val * f_r r₂ (x r₂).val)| :=
            Finset.sum_le_sum fun r₁ _ ↦ Finset.sum_le_sum fun r₂ _ ↦ le_abs_self _
        _ ≤ ∑ r₁ ∈ S_small, ∑ r₂ ∈ S_small.erase r₁, (Real.sqrt (ε / 256) / scaleK) ^ 2 := by
            refine Finset.sum_le_sum fun r₁ _ ↦ Finset.sum_le_sum fun r₂ hr₂ ↦ ?_
            exact hpair r₁ r₂ (Finset.ne_of_mem_erase hr₂).symm
        _ ≤ ∑ _r₁ ∈ S_small, (K : ℝ) * (Real.sqrt (ε / 256) / scaleK) ^ 2 := by
            refine Finset.sum_le_sum fun r₁ _ ↦ ?_
            simp only [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (hK2 r₁) (by positivity)
        _ ≤ (K : ℝ) * ((K : ℝ) * (Real.sqrt (ε / 256) / scaleK) ^ 2) := by
            simp only [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right hK1 (by positivity)
        _ = ((K : ℝ) / scaleK) ^ 2 * (Real.sqrt (ε / 256)) ^ 2 := by ring
        _ ≤ ε / 256 := hKs_sq
    have htail_s := htail_sq K S_small fun r hr ↦ (Finset.mem_filter.mp hr).2.1
    have hvar_lt : (∑ x : Fin K → Fin (B + 1), pAll x * (Z x - m_small) ^ 2) < ε / 48 := by
      have h1 : 4 * ∑ r ∈ S_small, lam r.val * (delta r.val) ^ 2 < 4 * (ε / 256) := by
        linarith [show min (ε / 256) (1 / 16) ≤ ε / 256 from min_le_left _ _]
      linarith
    linarith
  -- Combine `Bad1 ∨ Bad2 ∨ Bad3`
  have htot_le : (∑ x : Fin K → Fin (B + 1),
      if (∏ r : Fin K, Real.exp (-lam r.val * delta r.val) *
          (1 + delta r.val) ^ (x r).val) ≤ η then pAll x else 0) ≤
      (∑ x : Fin K → Fin (B + 1), if Bad1 x then pAll x else 0) +
      (∑ x : Fin K → Fin (B + 1), if Bad2 x then pAll x else 0) +
      (∑ x : Fin K → Fin (B + 1), if Bad3 x then pAll x else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    by_cases hle : (∏ r : Fin K, Real.exp (-lam r.val * delta r.val) *
        (1 + delta r.val) ^ (x r).val) ≤ η
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h]
      rcases hcover x hle with h1 | h2 | h3
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h]
        exact le_add_of_le_of_nonneg
          (le_add_of_le_of_nonneg le_rfl (by split_ifs <;> [exact hpAll_nn x; exact le_rfl]))
          (by split_ifs <;> [exact hpAll_nn x; exact le_rfl])
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
        exact le_add_of_le_of_nonneg
          (le_add_of_nonneg_of_le (by split_ifs <;> [exact hpAll_nn x; exact le_rfl]) le_rfl)
          (by split_ifs <;> [exact hpAll_nn x; exact le_rfl])
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd h3 h]
        exact le_add_of_nonneg_of_le
          (add_nonneg (by split_ifs <;> [exact hpAll_nn x; exact le_rfl])
            (by split_ifs <;> [exact hpAll_nn x; exact le_rfl]))
          le_rfl
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hle]
      exact add_nonneg
        (add_nonneg (by split_ifs <;> [exact hpAll_nn x; exact le_rfl])
          (by split_ifs <;> [exact hpAll_nn x; exact le_rfl]))
        (by split_ifs <;> [exact hpAll_nn x; exact le_rfl])
  dsimp only [pAll, p1] at htot_le hbad1_bound hbad2_bound hbad3_bound
  simp only [mul_div_assoc] at htot_le hbad1_bound hbad2_bound hbad3_bound ⊢
  linarith

/-! ### 6. Main Theorem: Small Subgraph Conditioning -/


/-- **Small Subgraph Conditioning Method (Wormald 1999; Janson 1995)**:
Let $(\Omega_m, \mathbb{P}_m)$ be finite probability spaces, $Y_m : \Omega_m \to \mathbb{R}_{\ge 0}$
non-negative random variables with $\mathbb{E}[Y_m] > 0$, and $X_{m, i} : \Omega_m \to \mathbb{N}$
($i \in \mathbb{N}$) cycle-count random variables with parameters $\lambda_i > 0$,
$\delta_i > -1$, and $\mu_i = \lambda_i(1 + \delta_i)$ satisfying conditions `(a)`–`(d)`:
* `(a)` joint factorial moments of $(X_{m, 0}, \dots, X_{m, K-1})$ converge to
  $\prod_{r < K} \lambda_r^{j_r}$;
* `(b)` tilted joint factorial moments
  $\mathbb{E}[Y_m \prod_{r < K} [X_{m, r}]_{j_r}] / \mathbb{E}[Y_m]$
  converge to $\prod_{r < K} \mu_r^{j_r}$;
* `(c)` $\sum_{i=0}^{\infty} \lambda_i \delta_i^2 = \sigma^2 < \infty$;
* `(d)` $\mathbb{E}[Y_m^2] / \mathbb{E}[Y_m]^2 \to \exp(\sigma^2)$.

Then $\mathbb{P}_m(Y_m > 0) \to 1$ as $m \to \infty$. -/
theorem tendsto_measure_pos_of_smallSubgraphConditioning
    {Ω : ℕ → Type*} [∀ m, Finite (Ω m)] [∀ m, MeasurableSpace (Ω m)]
    [∀ m, DiscreteMeasurableSpace (Ω m)]
    (ℙ : ∀ m, Measure (Ω m)) [∀ m, IsProbabilityMeasure (ℙ m)]
    (Y : ∀ m, Ω m → ℝ) (hY_nn : ∀ m ω, 0 ≤ Y m ω)
    (hY_pos : ∀ m, 0 < ∫ ω, Y m ω ∂(ℙ m))
    (X : ∀ m, ℕ → Ω m → ℕ)
    (lam mu delta : ℕ → ℝ) (hlam_pos : ∀ i, 0 < lam i)
    (hdelta_gt : ∀ i, 0 < 1 + delta i)
    (hmu_eq : ∀ i, mu i = lam i * (1 + delta i))
    (ha : ∀ (K : ℕ) (j : Fin K → ℕ),
      Tendsto (fun m ↦ ∫ ω, (∏ r : Fin K, ((X m r.val ω).descFactorial (j r) : ℝ)) ∂(ℙ m))
        atTop (𝓝 (∏ r : Fin K, (lam r.val) ^ (j r))))
    (hb : ∀ (K : ℕ) (j : Fin K → ℕ),
      Tendsto (fun m ↦
        (∫ ω, Y m ω * (∏ r : Fin K, ((X m r.val ω).descFactorial (j r) : ℝ)) ∂(ℙ m)) /
          (∫ ω, Y m ω ∂(ℙ m)))
        atTop (𝓝 (∏ r : Fin K, (mu r.val) ^ (j r))))
    (σSq : ℝ) (hc : HasSum (fun i ↦ lam i * (delta i) ^ 2) σSq)
    (hd : Tendsto (fun m ↦
      (∫ ω, (Y m ω) ^ 2 ∂(ℙ m)) / (∫ ω, Y m ω ∂(ℙ m)) ^ 2)
      atTop (𝓝 (Real.exp σSq))) :
    Tendsto (fun m ↦ (ℙ m).real {ω | 0 < Y m ω}) atTop (𝓝 1) := by
  classical
  suffices hzero : Tendsto (fun m ↦ (ℙ m).real {ω | Y m ω = 0}) atTop (𝓝 0) by
    have hcomp : ∀ m, (ℙ m).real {ω | 0 < Y m ω} = 1 - (ℙ m).real {ω | Y m ω = 0} := by
      intro m
      have h1 : (ℙ m).real {ω | 0 < Y m ω} + (ℙ m).real {ω | Y m ω = 0} = 1 := by
        rw [← integral_indicator_one (MeasurableSet.of_discrete),
          ← integral_indicator_one (MeasurableSet.of_discrete),
          ← integral_add Integrable.of_finite Integrable.of_finite]
        have hsum1 : ∀ ω : Ω m, ({ω | 0 < Y m ω} : Set (Ω m)).indicator (1 : Ω m → ℝ) ω +
            ({ω | Y m ω = 0} : Set (Ω m)).indicator (1 : Ω m → ℝ) ω = 1 := by
          intro ω
          by_cases h0 : Y m ω = 0
          · have hnotpos : ¬(0 < Y m ω) := by linarith
            rw [Set.indicator_of_notMem hnotpos, Set.indicator_of_mem h0, zero_add]
            rfl
          · have hpos : 0 < Y m ω := lt_of_le_of_ne (hY_nn m ω) (Ne.symm h0)
            rw [Set.indicator_of_mem hpos, Set.indicator_of_notMem h0, add_zero]
            rfl
        rw [integral_congr_ae (Filter.Eventually.of_forall hsum1),
          integral_const, probReal_univ, one_smul]
      linarith
    simp_rw [hcomp]
    simpa using tendsto_const_nhds.sub hzero
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Step 1: pick uniform threshold `η > 0` for the infinite Charlier product under Poisson(λ)
  obtain ⟨η, hη_pos, hB_min_ex⟩ :=
    exists_eta_poisson_prod_pos lam delta hlam_pos hdelta_gt σSq hc hε
  let η' : ℝ := η / 2
  have hη'_pos : 0 < η' := by dsimp only [η']; positivity
  -- Step 2: pick `K` so `exp(σSq) - exp(∑_{r < K} λ_r δ_r^2) < η'^2 * (ε / 16)`
  have hexp_K : Tendsto (fun K ↦ Real.exp (∑ r ∈ Finset.range K, lam r * (delta r) ^ 2))
      atTop (𝓝 (Real.exp σSq)) :=
    (Real.continuous_exp.tendsto σSq).comp hc.tendsto_sum_nat
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    (hexp_K.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < η' ^ 2 * (ε / 16))))
  let SK : ℝ := Real.exp (∑ r ∈ Finset.range K, lam r * (delta r) ^ 2)
  have hSK_close : |SK - Real.exp σSq| < η' ^ 2 * (ε / 16) := by
    simpa [SK, Real.dist_eq] using hK K le_rfl
  -- Step 3: pick `B ≥ B_min K` so Markov tail `∑_{r < K} λ_r / (B + 1) < ε / 8`
  obtain ⟨B_min, hB_pois⟩ := hB_min_ex K
  have hB_lim : Tendsto (fun B : ℕ ↦ ∑ r ∈ Finset.range K, lam r / ((B + 1 : ℕ) : ℝ))
      atTop (𝓝 0) := by
    simpa using tendsto_finset_sum (Finset.range K) fun r _ ↦
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  obtain ⟨B₁, hB₁⟩ := eventually_atTop.mp
    (hB_lim.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / 8)))
  let B : ℕ := max B_min B₁
  have hB_markov : ∑ r ∈ Finset.range K, lam r / ((B + 1 : ℕ) : ℝ) < ε / 8 :=
    hB₁ B (le_max_right _ _)
  have hB_pois_bound := hB_pois B (le_max_left _ _)
  -- Step 4: pick `D` so `|SD - SK| < η'^2 * (ε / 16)` and `|wD x - wInf x| < η'` on `x ≤ B`
  have hD_lim : Tendsto (fun D : ℕ ↦
      ∏ r : Fin K, ∑ s ∈ Finset.range (D + 1),
        ((lam r.val * (delta r.val) ^ 2) ^ s / (s ! : ℝ)))
      atTop (𝓝 SK) := by
    have hprod_exp : (∏ r : Fin K, Real.exp (lam r.val * (delta r.val) ^ 2)) = SK := by
      rw [← Real.exp_sum, Finset.sum_fin_eq_sum_range]
      dsimp only [SK]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp only [Finset.mem_range.mp hi, ↓reduceDIte]
    rw [← hprod_exp]
    exact tendsto_finset_prod _ fun r _ ↦
      ((hasSum_pow_div_factorial (lam r.val * (delta r.val) ^ 2)).tendsto_sum_nat).comp
        (tendsto_add_atTop_nat 1)
  obtain ⟨D₁, hD₁⟩ := eventually_atTop.mp
    (hD_lim.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < η' ^ 2 * (ε / 16))))
  let wD (D : ℕ) (x : Fin K → Fin (B + 1)) : ℝ :=
    ∏ r : Fin K, ∑ s ∈ Finset.range (D + 1),
      ((delta r.val) ^ s / (s ! : ℝ)) * charlierPoly (lam r.val) s (x r).val
  let wInf (x : Fin K → Fin (B + 1)) : ℝ :=
    ∏ r : Fin K, Real.exp (-lam r.val * delta r.val) * (1 + delta r.val) ^ (x r).val
  have hw_unif : ∀ᶠ D : ℕ in atTop, ∀ x : Fin K → Fin (B + 1), |wD D x - wInf x| < η' := by
    rw [eventually_all]
    intro x
    have hconv_x : Tendsto (fun D : ℕ ↦ wD D x) atTop (𝓝 (wInf x)) := by
      refine tendsto_finset_prod _ fun r _ ↦ ?_
      have ht : ∀ u : ℕ, Tendsto (fun D : ℕ ↦
          ∑ t ∈ Finset.range (D + 1 - u),
            ((-lam r.val * delta r.val) ^ t / (t ! : ℝ)))
          atTop (𝓝 (Real.exp (-lam r.val * delta r.val))) := fun u ↦
        (hasSum_pow_div_factorial (-lam r.val * delta r.val)).tendsto_sum_nat.comp
          (tendsto_atTop.mpr fun N ↦ eventually_atTop.mpr ⟨N + u, fun D hD ↦ by omega⟩)
      have hlim_eq : Real.exp (-lam r.val * delta r.val) * (1 + delta r.val) ^ (x r).val =
          ∑ u ∈ Finset.range ((x r).val + 1),
            ((delta r.val) ^ u * (((x r).val).descFactorial u : ℝ) / (u ! : ℝ)) *
              Real.exp (-lam r.val * delta r.val) := by
        rw [← Finset.sum_mul, mul_comm]
        congr 1
        rw [add_comm 1 (delta r.val), add_pow (delta r.val) 1 (x r).val]
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        have hdf : (((x r).val).descFactorial u : ℝ) =
            (u ! : ℝ) * (((x r).val).choose u : ℝ) := by
          exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose (x r).val u
        have hfac_u : (u ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero u)
        rw [hdf, one_pow, mul_one]
        field_simp [hfac_u]
      rw [hlim_eq]
      have hsum_t := tendsto_finset_sum (Finset.range ((x r).val + 1)) fun u _ ↦
        (ht u).const_mul ((delta r.val) ^ u * (((x r).val).descFactorial u : ℝ) / (u ! : ℝ))
      refine hsum_t.congr' ?_
      filter_upwards [eventually_ge_atTop (x r).val] with D hD
      rw [sum_charlierPoly_mul_pow_div_factorial]
      exact Finset.sum_subset (Finset.range_mono (by omega : (x r).val + 1 ≤ D + 1))
        fun u _ hnot ↦ by
          have hlt : (x r).val < u := by rw [Finset.mem_range] at hnot; omega
          rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.choose_eq_zero_of_lt hlt]
          simp
    exact (hconv_x.eventually (Metric.ball_mem_nhds _ hη'_pos)).mono fun D hD ↦ by
      simpa [Real.dist_eq] using hD
  obtain ⟨D₂, hD₂⟩ := eventually_atTop.mp hw_unif
  let D : ℕ := max D₁ D₂
  let SD : ℝ := ∏ r : Fin K, ∑ s ∈ Finset.range (D + 1),
    ((lam r.val * (delta r.val) ^ 2) ^ s / (s ! : ℝ))
  have hSD_close : |SD - SK| < η' ^ 2 * (ε / 16) := by
    simpa [SD, Real.dist_eq] using hD₁ D (le_max_left _ _)
  have hwD_close : ∀ x : Fin K → Fin (B + 1), |wD D x - wInf x| < η' := hD₂ D (le_max_right _ _)
  -- Step 5: define `W m ω` and establish `𝔼[Ỹ_m W_m] → SD` and `𝔼[W_m^2] → SD`
  let W (m : ℕ) (ω : Ω m) : ℝ :=
    ∏ r : Fin K, ∑ s ∈ Finset.range (D + 1),
      ((delta r.val) ^ s / (s ! : ℝ)) * charlierPoly (lam r.val) s (X m r.val ω)
  obtain ⟨M, coeff, hW_exp, hcoeff_mu⟩ :=
    exists_descFactorial_poly_expansion K D (fun r ↦ lam r.val) (fun r ↦ delta r.val)
  have hYW_lim : Tendsto (fun m ↦
      (∫ ω, Y m ω * W m ω ∂(ℙ m)) / (∫ ω, Y m ω ∂(ℙ m))) atTop (𝓝 SD) := by
    have hsum_lim : Tendsto (fun m ↦
        ∑ j : Fin K → Fin (M + 1), coeff j *
          ((∫ ω, Y m ω * (∏ r : Fin K, ((X m r.val ω).descFactorial (j r).val : ℝ)) ∂(ℙ m)) /
            (∫ ω, Y m ω ∂(ℙ m))))
        atTop (𝓝 (∑ j : Fin K → Fin (M + 1),
          coeff j * ∏ r : Fin K, (mu r.val) ^ (j r).val)) :=
      tendsto_finset_sum _ fun j _ ↦ tendsto_const_nhds.mul (hb K (fun r ↦ (j r).val))
    have hmu_eq' : (∑ j : Fin K → Fin (M + 1),
        coeff j * ∏ r : Fin K, (mu r.val) ^ (j r).val) = SD := by
      simp_rw [hmu_eq]
      exact hcoeff_mu
    rw [hmu_eq'] at hsum_lim
    refine hsum_lim.congr fun m ↦ ?_
    have hY_ne : (∫ ω, Y m ω ∂(ℙ m)) ≠ 0 := (hY_pos m).ne'
    have hlin : ∫ ω, Y m ω * W m ω ∂(ℙ m) =
        ∑ j : Fin K → Fin (M + 1), coeff j *
          ∫ ω, Y m ω * (∏ r : Fin K, ((X m r.val ω).descFactorial (j r).val : ℝ)) ∂(ℙ m) := by
      have hfn : (fun ω ↦ Y m ω * W m ω) = fun ω ↦
          ∑ j : Fin K → Fin (M + 1), coeff j *
            (Y m ω * ∏ r : Fin K, ((X m r.val ω).descFactorial (j r).val : ℝ)) := by
        ext ω
        dsimp only [W]
        rw [hW_exp (fun r ↦ X m r.val ω), Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [hfn, integral_finset_sum _ fun _ _ ↦ Integrable.of_finite]
      simp_rw [integral_const_mul]
    rw [hlin, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  obtain ⟨M₂, coeff₂, hW2_exp, hcoeff₂_lam⟩ :=
    exists_sq_charlier_descFactorial_expansion K D
      (fun r ↦ lam r.val) (fun r ↦ delta r.val) (fun r ↦ hlam_pos r.val)
  have hW2_lim : Tendsto (fun m ↦ ∫ ω, (W m ω) ^ 2 ∂(ℙ m)) atTop (𝓝 SD) := by
    have hsum_lim : Tendsto (fun m ↦
        ∑ j : Fin K → Fin (M₂ + 1), coeff₂ j *
          ∫ ω, (∏ r : Fin K, ((X m r.val ω).descFactorial (j r).val : ℝ)) ∂(ℙ m))
        atTop (𝓝 (∑ j : Fin K → Fin (M₂ + 1),
          coeff₂ j * ∏ r : Fin K, (lam r.val) ^ (j r).val)) :=
      tendsto_finset_sum _ fun j _ ↦ tendsto_const_nhds.mul (ha K (fun r ↦ (j r).val))
    rw [hcoeff₂_lam] at hsum_lim
    refine hsum_lim.congr fun m ↦ ?_
    have hfn : (fun ω ↦ (W m ω) ^ 2) = fun ω ↦
        ∑ j : Fin K → Fin (M₂ + 1), coeff₂ j *
          ∏ r : Fin K, ((X m r.val ω).descFactorial (j r).val : ℝ) := by
      ext ω
      dsimp only [W]
      exact hW2_exp (fun r ↦ X m r.val ω)
    rw [hfn, integral_finset_sum _ fun _ _ ↦ Integrable.of_finite]
    simp_rw [integral_const_mul]
  -- Step 6: L² error `∫ (Ỹ_m - W_m)^2 → exp(σSq) - SD < η'^2 * (ε / 8)`
  have hL2_lim : Tendsto (fun m ↦
      ∫ ω, (Y m ω / (∫ ω', Y m ω' ∂(ℙ m)) - W m ω) ^ 2 ∂(ℙ m))
      atTop (𝓝 (Real.exp σSq - SD)) := by
    have hcomb := (hd.sub (hYW_lim.const_mul 2)).add hW2_lim
    have hlim_val : Real.exp σSq - 2 * SD + SD = Real.exp σSq - SD := by ring
    rw [hlim_val] at hcomb
    refine hcomb.congr fun m ↦ ?_
    have hY_ne : (∫ ω', Y m ω' ∂(ℙ m)) ≠ 0 := (hY_pos m).ne'
    let μY : ℝ := ∫ ω', Y m ω' ∂(ℙ m)
    have hμY : μY ≠ 0 := hY_ne
    have hfn : (fun ω ↦ (Y m ω / μY - W m ω) ^ 2) = fun ω ↦
        (1 / μY ^ 2) * (Y m ω) ^ 2 + ((-2 / μY) * (Y m ω * W m ω) + (W m ω) ^ 2) := by
      ext ω; field_simp [hμY]; ring
    have hi1 : Integrable (fun ω ↦ (1 / μY ^ 2) * (Y m ω) ^ 2) (ℙ m) := Integrable.of_finite
    have hi2 : Integrable (fun ω ↦ (-2 / μY) * (Y m ω * W m ω)) (ℙ m) := Integrable.of_finite
    have hi3 : Integrable (fun ω ↦ (W m ω) ^ 2) (ℙ m) := Integrable.of_finite
    have hi23 : Integrable (fun ω ↦ (-2 / μY) * (Y m ω * W m ω) + (W m ω) ^ 2) (ℙ m) :=
      Integrable.of_finite
    rw [hfn, integral_add hi1 hi23, integral_add hi2 hi3,
      integral_const_mul, integral_const_mul]
    dsimp only [μY]
    field_simp [hY_ne]
    ring
  -- Step 7: decompose `{Y_m = 0}` via `{W_m ≤ η'}` (Markov tail + Poisson cells) and `L²` Chebyshev
  let CellW := Finset.univ.filter fun x : Fin K → Fin (B + 1) ↦ wInf x ≤ η
  let pAll (x : Fin K → Fin (B + 1)) : ℝ :=
    ∏ r : Fin K, Real.exp (-lam r.val) * (lam r.val) ^ (x r).val / (((x r).val)! : ℝ)
  have hCellW_bound : ∑ x ∈ CellW, pAll x < ε / 4 := by
    have hsum_eq : (∑ x ∈ CellW, pAll x) =
        ∑ x : Fin K → Fin (B + 1), if wInf x ≤ η then pAll x else 0 := by
      dsimp only [CellW]
      rw [Finset.sum_filter]
    rw [hsum_eq]
    exact hB_pois_bound
  have hmarkov : ∀ {m : ℕ} {f : Ω m → ℝ} {S : Set (Ω m)} {c : ℝ},
      (∀ ω, 0 ≤ f ω) → (∀ ω ∈ S, c ≤ f ω) → c * (ℙ m).real S ≤ ∫ ω, f ω ∂(ℙ m) := by
    intro m f S c hf_nn hcS
    calc c * (ℙ m).real S
        = ∫ _ in S, c ∂(ℙ m) := by rw [setIntegral_const]; simp [mul_comm]
      _ ≤ ∫ ω in S, f ω ∂(ℙ m) :=
          setIntegral_mono_on
            Integrable.of_finite Integrable.of_finite MeasurableSet.of_discrete hcS
      _ ≤ ∫ ω, f ω ∂(ℙ m) :=
          setIntegral_le_integral Integrable.of_finite (Eventually.of_forall hf_nn)
  have hEX_lim : ∀ r : Fin K,
      Tendsto (fun m ↦ ∫ ω, (X m r.val ω : ℝ) ∂(ℙ m)) atTop (𝓝 (lam r.val)) := by
    intro r
    let j1 : Fin (r.val + 1) → ℕ := fun i ↦ if i.val = r.val then 1 else 0
    have hlim := ha (r.val + 1) j1
    have hprod_lam : (∏ i : Fin (r.val + 1), (lam i.val) ^ (j1 i)) = lam r.val := by
      rw [Finset.prod_eq_single ⟨r.val, Nat.lt_succ_self r.val⟩]
      · simp [j1]
      · intro i _ hne
        have hiv : i.val ≠ r.val := fun h ↦ hne (Fin.ext h)
        simp [j1, hiv]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    rw [hprod_lam] at hlim
    refine hlim.congr fun m ↦ ?_
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [Finset.prod_eq_single (⟨r.val, Nat.lt_succ_self r.val⟩ : Fin (r.val + 1))]
    · simp [j1]
    · intro i _ hne
      have hiv : i.val ≠ r.val := fun h ↦ hne (Fin.ext h)
      simp [j1, hiv]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  let tailBound (m : ℕ) : ℝ :=
    ∑ r : Fin K, (∫ ω, (X m r.val ω : ℝ) ∂(ℙ m)) / ((B + 1 : ℕ) : ℝ)
  have htailBound_lim : Tendsto tailBound atTop
      (𝓝 (∑ r : Fin K, lam r.val / ((B + 1 : ℕ) : ℝ))) :=
    tendsto_finset_sum _ fun r _ ↦ (hEX_lim r).div_const ((B + 1 : ℕ) : ℝ)
  let cellSum (m : ℕ) : ℝ :=
    ∑ x ∈ CellW, (ℙ m).real {ω | ∀ r : Fin K, X m r.val ω = (x r).val}
  have hcellSum_lim : Tendsto cellSum atTop (𝓝 (∑ x ∈ CellW, pAll x)) :=
    tendsto_finset_sum _ fun x _ ↦
      tendsto_prob_eq_of_descFactorial_moments ℙ X lam hlam_pos ha K (fun r ↦ (x r).val)
  let l2Bound (m : ℕ) : ℝ :=
    (∫ ω, (Y m ω / (∫ ω', Y m ω' ∂(ℙ m)) - W m ω) ^ 2 ∂(ℙ m)) / η' ^ 2
  have hl2Bound_lim : Tendsto l2Bound atTop (𝓝 ((Real.exp σSq - SD) / η' ^ 2)) :=
    hL2_lim.div_const (η' ^ 2)
  have hSD_err : (Real.exp σSq - SD) / η' ^ 2 < ε / 8 := by
    have hdiff : Real.exp σSq - SD < η' ^ 2 * (ε / 8) := by
      linarith [abs_lt.mp hSK_close, abs_lt.mp hSD_close]
    have hη2 : 0 < η' ^ 2 := by positivity
    rw [div_lt_iff₀ hη2]
    linarith
  have hB_markov_fin : (∑ r : Fin K, lam r.val / ((B + 1 : ℕ) : ℝ)) < ε / 8 := by
    have hsum_eq : (∑ r : Fin K, lam r.val / ((B + 1 : ℕ) : ℝ)) =
        ∑ r ∈ Finset.range K, lam r / ((B + 1 : ℕ) : ℝ) := by
      rw [Finset.sum_fin_eq_sum_range]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp only [Finset.mem_range.mp hi, ↓reduceDIte]
    linarith [hsum_eq, hB_markov]
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    (htailBound_lim.eventually (Iio_mem_nhds (by linarith :
      (∑ r : Fin K, lam r.val / ((B + 1 : ℕ) : ℝ)) < ε / 4)))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    (hcellSum_lim.eventually (Iio_mem_nhds (by linarith :
      (∑ x ∈ CellW, pAll x) < ε / 4)))
  obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp
    (hl2Bound_lim.eventually (Iio_mem_nhds (by linarith :
      (Real.exp σSq - SD) / η' ^ 2 < ε / 4)))
  refine ⟨max N₁ (max N₂ N₃), fun m hm ↦ ?_⟩
  have hcov : ({ω | Y m ω = 0} : Set (Ω m)) ⊆
      ((⋃ r : Fin K, {ω | B < X m r.val ω}) ∪
        (⋃ x ∈ CellW, {ω | ∀ r : Fin K, X m r.val ω = (x r).val})) ∪
      {ω | η' ^ 2 ≤ (Y m ω / (∫ ω', Y m ω' ∂(ℙ m)) - W m ω) ^ 2} := by
    intro ω hY0
    change Y m ω = 0 at hY0
    by_cases hW_le : W m ω ≤ η'
    · left
      by_cases hexB : ∃ r : Fin K, B < X m r.val ω
      · left
        rcases hexB with ⟨r, hr⟩
        exact Set.mem_iUnion.mpr ⟨r, hr⟩
      · right
        push Not at hexB
        let x : Fin K → Fin (B + 1) := fun r ↦ ⟨X m r.val ω, Nat.lt_succ_of_le (hexB r)⟩
        have hwD_eq : wD D x = W m ω := rfl
        have hx_mem : x ∈ CellW := by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          have hcl := abs_lt.mp (hwD_close x)
          dsimp only [η'] at hcl hW_le
          linarith
        exact Set.mem_iUnion₂.mpr ⟨x, hx_mem, fun r ↦ rfl⟩
    · right
      push Not at hW_le
      change η' ^ 2 ≤ (Y m ω / (∫ ω', Y m ω' ∂(ℙ m)) - W m ω) ^ 2
      simp only [hY0, zero_div, zero_sub, neg_sq]
      nlinarith
  have hprob_sub := measureReal_mono hcov (measure_ne_top (ℙ m) _)
  have hunion1 := measureReal_union_le (μ := ℙ m)
    ((⋃ r : Fin K, {ω | B < X m r.val ω}) ∪
      (⋃ x ∈ CellW, {ω | ∀ r : Fin K, X m r.val ω = (x r).val}))
    {ω | η' ^ 2 ≤ (Y m ω / (∫ ω', Y m ω' ∂(ℙ m)) - W m ω) ^ 2}
  have hunion2 := measureReal_union_le (μ := ℙ m)
    (⋃ r : Fin K, {ω | B < X m r.val ω})
    (⋃ x ∈ CellW, {ω | ∀ r : Fin K, X m r.val ω = (x r).val})
  have hunion_tail : (ℙ m).real (⋃ r : Fin K, {ω | B < X m r.val ω}) ≤
      ∑ r : Fin K, (ℙ m).real {ω | B < X m r.val ω} := by
    have hrew : (⋃ r : Fin K, {ω | B < X m r.val ω}) =
        ⋃ r ∈ (Finset.univ : Finset (Fin K)), {ω | B < X m r.val ω} := by simp
    rw [hrew]
    exact measureReal_biUnion_finset_le Finset.univ _
  have hunion_cell : (ℙ m).real (⋃ x ∈ CellW, {ω | ∀ r : Fin K, X m r.val ω = (x r).val}) ≤
      cellSum m :=
    measureReal_biUnion_finset_le CellW _
  have htail_le : (∑ r : Fin K, (ℙ m).real {ω | B < X m r.val ω}) ≤ tailBound m := by
    refine Finset.sum_le_sum fun r _ ↦ ?_
    have hB1_pos : (0 : ℝ) < ((B + 1 : ℕ) : ℝ) := by positivity
    rw [le_div_iff₀ hB1_pos, mul_comm]
    refine hmarkov (fun ω ↦ Nat.cast_nonneg _) fun ω hω ↦ ?_
    change B < X m r.val ω at hω
    exact_mod_cast Nat.succ_le_of_lt hω
  have hl2_le : (ℙ m).real {ω | η' ^ 2 ≤ (Y m ω / (∫ ω', Y m ω' ∂(ℙ m)) - W m ω) ^ 2} ≤
      l2Bound m := by
    have hη2_pos : (0 : ℝ) < η' ^ 2 := by positivity
    rw [le_div_iff₀ hη2_pos, mul_comm]
    exact hmarkov (fun ω ↦ sq_nonneg _) fun ω hω ↦ hω
  have hb1 := hN₁ m ((le_max_left N₁ (max N₂ N₃)).trans hm)
  have hb2 := hN₂ m ((le_max_left N₂ N₃).trans ((le_max_right N₁ (max N₂ N₃)).trans hm))
  have hb3 := hN₃ m ((le_max_right N₂ N₃).trans ((le_max_right N₁ (max N₂ N₃)).trans hm))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  linarith

end Papers.arxiv_2210_12103
