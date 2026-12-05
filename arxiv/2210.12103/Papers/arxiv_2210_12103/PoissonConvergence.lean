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

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Papers.arxiv_2210_12103.CharlierPolynomials

/-!
# Multivariate Poisson Convergence from Joint Falling-Factorial Moments

This module establishes the truncated Bonferroni / inclusion-exclusion convergence theorem showing
that convergence of joint falling-factorial moments of integer-valued random variables
$(X_{m, 0}, \dots, X_{m, K-1})$ to $\prod_{r < K} \lambda_r^{j_r}$ implies convergence of every
finite-dimensional cell probability to the product of independent $\mathrm{Poisson}(\lambda_r)$
probabilities (Delcourt–Huq–Prałat, `arXiv:2210.12103`, Subsection 1.1).

## Main declarations

* `Papers.arxiv_2210_12103.tendsto_prob_eq_of_descFactorial_moments`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2210.12103`, Subsection 1.1).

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

/-! ### 1. Charlier Polynomials and Elementary $L^2$ Small Subgraph Conditioning -/

/-! ### 4. Convergence in Distribution via Joint Falling Factorials -/

private lemma sum_neg_one_pow_mul_choose (N R : ℕ) :
    (∑ t ∈ Finset.range (R + 1), (-1 : ℝ) ^ t * ((N + 1).choose t : ℝ)) =
      (-1 : ℝ) ^ R * (N.choose R : ℝ) := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
    ring

private lemma abs_indicator_sub_trunc_descFactorial_le {n a M : ℕ} (haM : a ≤ M) :
    |(if n = a then (1 : ℝ) else 0) -
      ∑ u ∈ Finset.range (M + 1 - a),
        (-1 : ℝ) ^ u * ((n.descFactorial (a + u) : ℝ) / ((a ! : ℝ) * (u ! : ℝ)))| ≤
    (n.descFactorial (M + 1) : ℝ) / ((a ! : ℝ) * ((M + 1 - a)! : ℝ)) := by
  have hterm : ∀ u : ℕ,
      ((n.descFactorial (a + u) : ℝ) / ((a ! : ℝ) * (u ! : ℝ))) =
      (n.choose a : ℝ) * ((n - a).choose u : ℝ) := by
    intro u
    have h1 : n.descFactorial (a + u) = ((a + u)!) * n.choose (a + u) :=
      Nat.descFactorial_eq_factorial_mul_choose n (a + u)
    have h2 : n.choose (a + u) * (a + u).choose a = n.choose a * (n - a).choose u := by
      by_cases hle : a + u ≤ n
      · simpa [Nat.add_sub_cancel_left] using
          Nat.choose_mul (n := n) (k := a + u) (s := a) (Nat.le_add_right a u)
      · have hlt : n < a + u := by omega
        rw [Nat.choose_eq_zero_of_lt hlt, zero_mul]
        by_cases hna : n < a
        · rw [Nat.choose_eq_zero_of_lt hna, zero_mul]
        · rw [Nat.choose_eq_zero_of_lt (by omega : n - a < u), mul_zero]
    have h3 : (a + u).choose a * (a !) * (u !) = (a + u)! := by
      simpa [Nat.add_sub_cancel_left] using
        Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a u)
    have hnat : n.descFactorial (a + u) = (a !) * (u !) * (n.choose a * (n - a).choose u) := by
      calc n.descFactorial (a + u)
          = ((a + u)!) * n.choose (a + u) := h1
        _ = (a + u).choose a * (a !) * (u !) * n.choose (a + u) := by rw [h3]
        _ = (a !) * (u !) * (n.choose (a + u) * (a + u).choose a) := by ring
        _ = (a !) * (u !) * (n.choose a * (n - a).choose u) := by rw [h2]
    have hcast : (n.descFactorial (a + u) : ℝ) =
        ((a ! : ℝ) * (u ! : ℝ)) * ((n.choose a : ℝ) * ((n - a).choose u : ℝ)) := by
      exact_mod_cast hnat
    have ha_ne : (a ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
    have hu_ne : (u ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero u)
    rw [hcast]
    field_simp [ha_ne, hu_ne]
  have hterm' : ∀ u : ℕ,
      (-1 : ℝ) ^ u * ((n.descFactorial (a + u) : ℝ) / ((a ! : ℝ) * (u ! : ℝ))) =
      (n.choose a : ℝ) * ((-1 : ℝ) ^ u * ((n - a).choose u : ℝ)) := fun u ↦ by
    rw [hterm u]
    ring
  simp_rw [hterm', ← Finset.mul_sum]
  by_cases hna : n < a
  · have hch0 : n.choose a = 0 := Nat.choose_eq_zero_of_lt hna
    have hdf0 : n.descFactorial (M + 1) = 0 := Nat.descFactorial_of_lt (by omega)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hna.ne, hch0, hdf0]
    simp
  · by_cases heq : n = a
    · subst heq
      have hdf0 : n.descFactorial (M + 1) = 0 := Nat.descFactorial_of_lt (by omega)
      have hM1 : M + 1 - n = (M - n) + 1 := by omega
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hdf0, Nat.cast_zero, zero_div, Nat.sub_self,
        hM1, Finset.sum_range_succ']
      simp
    · have hgt : a < n := by omega
      obtain ⟨N, hN⟩ := Nat.exists_eq_add_of_lt hgt
      have hsub : n - a = N + 1 := by omega
      have hM1 : M + 1 - a = (M - a) + 1 := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h heq, hsub, hM1,
        sum_neg_one_pow_mul_choose N (M - a), zero_sub, abs_neg, abs_mul,
        abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        Nat.abs_cast, Nat.abs_cast]
      have hle_ch : N.choose (M - a) ≤ (N + 1).choose (M + 1 - a) := by
        rw [hM1, Nat.choose_succ_succ]
        exact Nat.le_add_right _ _
      have hrhs : (n.descFactorial (M + 1) : ℝ) / ((a ! : ℝ) * ((M + 1 - a)! : ℝ)) =
          (n.choose a : ℝ) * ((N + 1).choose (M + 1 - a) : ℝ) := by
        have h1 := hterm (M + 1 - a)
        have ha_add : a + (M + 1 - a) = M + 1 := by omega
        rw [ha_add, hsub] at h1
        exact h1
      rw [hM1] at hrhs
      rw [hrhs]
      have hle_ch' : (N.choose (M - a) : ℝ) ≤ ((N + 1).choose (M + 1 - a) : ℝ) := by
        exact_mod_cast hle_ch
      rw [hM1] at hle_ch'
      exact mul_le_mul_of_nonneg_left hle_ch' (Nat.cast_nonneg _)


private lemma prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

private lemma abs_prod_sub_prod_le {ι : Type*} [Fintype ι] [DecidableEq ι] (f g B : ι → ℝ)
    (hB : ∀ i, 0 ≤ B i) (hf : ∀ i, |f i| ≤ B i) (hg : ∀ i, |g i| ≤ B i) :
    |∏ i : ι, f i - ∏ i : ι, g i| ≤
      ∑ i : ι, |f i - g i| * ∏ j ∈ Finset.univ.erase i, B j := by
  suffices h : ∀ s : Finset ι,
      |∏ i ∈ s, f i - ∏ i ∈ s, g i| ≤
        ∑ i ∈ s, |f i - g i| * ∏ j ∈ s.erase i, B j from h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha,
      Finset.erase_insert ha]
    have hsplit : f a * ∏ i ∈ s, f i - g a * ∏ i ∈ s, g i =
        (f a - g a) * ∏ i ∈ s, f i + g a * (∏ i ∈ s, f i - ∏ i ∈ s, g i) := by ring
    rw [hsplit]
    have hprod_f : |∏ i ∈ s, f i| ≤ ∏ i ∈ s, B i := by
      rw [Finset.abs_prod]
      exact prod_le_prod_of_nonneg s (fun i ↦ |f i|) B (fun i _ ↦ abs_nonneg _) fun i _ ↦ hf i
    have hterm_s : ∀ i ∈ s,
        |g a| * (|f i - g i| * ∏ j ∈ s.erase i, B j) ≤
        |f i - g i| * ∏ j ∈ (insert a s).erase i, B j := by
      intro i hi
      have hne : a ≠ i := fun h ↦ ha (h ▸ hi)
      rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (by simp [ha])]
      calc |g a| * (|f i - g i| * ∏ j ∈ s.erase i, B j)
          = |f i - g i| * (|g a| * ∏ j ∈ s.erase i, B j) := by ring
        _ ≤ |f i - g i| * (B a * ∏ j ∈ s.erase i, B j) := by
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            exact mul_le_mul_of_nonneg_right (hg a) (Finset.prod_nonneg fun j _ ↦ hB j)
    calc |(f a - g a) * ∏ i ∈ s, f i + g a * (∏ i ∈ s, f i - ∏ i ∈ s, g i)|
        ≤ |(f a - g a) * ∏ i ∈ s, f i| + |g a * (∏ i ∈ s, f i - ∏ i ∈ s, g i)| := abs_add_le _ _
      _ = |f a - g a| * |∏ i ∈ s, f i| + |g a| * |∏ i ∈ s, f i - ∏ i ∈ s, g i| := by
          rw [abs_mul, abs_mul]
      _ ≤ |f a - g a| * ∏ i ∈ s, B i +
            |g a| * ∑ i ∈ s, |f i - g i| * ∏ j ∈ s.erase i, B j := by
          gcongr
      _ = |f a - g a| * ∏ i ∈ s, B i +
            ∑ i ∈ s, |g a| * (|f i - g i| * ∏ j ∈ s.erase i, B j) := by
          rw [Finset.mul_sum]
      _ ≤ |f a - g a| * ∏ i ∈ s, B i +
            ∑ i ∈ s, |f i - g i| * ∏ j ∈ (insert a s).erase i, B j :=
          add_le_add_right (Finset.sum_le_sum hterm_s) _

/-- **Poisson convergence in distribution from joint falling-factorial moments**:
if all joint falling factorial moments of `(X_{m, 0}, ..., X_{m, K-1})` converge to
`∏ r < K, lam_r^{j_r}`, then every finite-dimensional cell probability converges to the
product of independent `Poisson(lam_r)` probabilities. -/
theorem tendsto_prob_eq_of_descFactorial_moments
    {Ω : ℕ → Type*} [∀ m, Finite (Ω m)] [∀ m, MeasurableSpace (Ω m)]
    [∀ m, DiscreteMeasurableSpace (Ω m)]
    (ℙ : ∀ m, Measure (Ω m)) [∀ m, IsProbabilityMeasure (ℙ m)]
    (X : ∀ m, ℕ → Ω m → ℕ)
    (lam : ℕ → ℝ) (hlam_pos : ∀ i, 0 < lam i)
    (ha : ∀ (K : ℕ) (j : Fin K → ℕ),
      Tendsto (fun m ↦ ∫ ω, (∏ r : Fin K, ((X m r.val ω).descFactorial (j r) : ℝ)) ∂(ℙ m))
        atTop (𝓝 (∏ r : Fin K, (lam r.val) ^ (j r))))
    (K : ℕ) (x : Fin K → ℕ) :
    Tendsto (fun m ↦ (ℙ m).real {ω | ∀ r : Fin K, X m r.val ω = x r})
      atTop (𝓝 (∏ r : Fin K, Real.exp (-lam r.val) * (lam r.val) ^ (x r) / ((x r)! : ℝ))) := by
  classical
  rw [Metric.tendsto_atTop]
  intro ε hε
  let target : ℝ := ∏ r : Fin K, Real.exp (-lam r.val) * (lam r.val) ^ (x r) / ((x r)! : ℝ)
  let xMax : ℕ := Finset.univ.sup x
  let C_env : ℝ := ∏ r : Fin K, (1 + Real.exp (2 * lam r.val))
  have hC_env_pos : 0 < C_env := Finset.prod_pos fun r _ ↦ by positivity
  have hM_taylor : Tendsto (fun M : ℕ ↦
      ∏ r : Fin K, ∑ u ∈ Finset.range (M + 1 - x r),
        (-1 : ℝ) ^ u * ((lam r.val) ^ (x r + u) / (((x r)! : ℝ) * (u ! : ℝ))))
      atTop (𝓝 target) := by
    have h1d : ∀ r : Fin K, Tendsto (fun M : ℕ ↦
        ∑ u ∈ Finset.range (M + 1 - x r),
          (-1 : ℝ) ^ u * ((lam r.val) ^ (x r + u) / (((x r)! : ℝ) * (u ! : ℝ))))
        atTop (𝓝 (Real.exp (-lam r.val) * (lam r.val) ^ (x r) / ((x r)! : ℝ))) := by
      intro r
      have hshift : Tendsto (fun M : ℕ ↦
          ∑ u ∈ Finset.range (M + 1 - x r), (-lam r.val) ^ u / (u ! : ℝ))
          atTop (𝓝 (Real.exp (-lam r.val))) :=
        (hasSum_pow_div_factorial (-lam r.val)).tendsto_sum_nat.comp
          (tendsto_atTop.mpr fun N ↦ eventually_atTop.mpr ⟨N + x r, fun M hM ↦ by omega⟩)
      have hexp := hshift.const_mul ((lam r.val) ^ (x r) / ((x r)! : ℝ))
      have hval : ((lam r.val) ^ (x r) / ((x r)! : ℝ)) * Real.exp (-lam r.val) =
          Real.exp (-lam r.val) * (lam r.val) ^ (x r) / ((x r)! : ℝ) := by ring
      rw [hval] at hexp
      refine hexp.congr fun M ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hneg : (-lam r.val) ^ u = (-1 : ℝ) ^ u * (lam r.val) ^ u := by
        rw [← mul_pow]; congr 1; ring
      rw [pow_add, hneg]
      ring
    exact tendsto_finset_prod _ fun r _ ↦ h1d r
  have hM_err : Tendsto (fun M : ℕ ↦
      ∑ r : Fin K,
        ((lam r.val) ^ (M + 1) / (((x r)! : ℝ) * ((M + 1 - x r)! : ℝ))) * C_env)
      atTop (𝓝 0) := by
    have h1d : ∀ r : Fin K, Tendsto (fun M : ℕ ↦
        ((lam r.val) ^ (M + 1) / (((x r)! : ℝ) * ((M + 1 - x r)! : ℝ))) * C_env)
        atTop (𝓝 0) := by
      intro r
      have hpow_fac := (hasSum_pow_div_factorial (lam r.val)).summable.tendsto_cofinite_zero
      have h0 : Tendsto (fun N : ℕ ↦ (lam r.val) ^ N / (N ! : ℝ)) atTop (𝓝 0) :=
        hpow_fac.comp Nat.cofinite_eq_atTop.ge
      have hshift : Tendsto (fun M : ℕ ↦ (lam r.val) ^ (M + 1 - x r) / ((M + 1 - x r)! : ℝ))
          atTop (𝓝 0) :=
        h0.comp (tendsto_atTop.mpr fun N ↦ eventually_atTop.mpr ⟨N + x r, fun M hM ↦ by omega⟩)
      have hscaled : Tendsto (fun M : ℕ ↦
          ((lam r.val) ^ (M + 1) / (((x r)! : ℝ) * ((M + 1 - x r)! : ℝ))) * C_env)
          atTop (𝓝 0) := by
        have hmul := hshift.const_mul ((lam r.val) ^ (x r) / ((x r)! : ℝ) * C_env)
        rw [mul_zero] at hmul
        refine hmul.congr' ?_
        filter_upwards [eventually_ge_atTop (x r)] with M hM
        have hadd : x r + (M + 1 - x r) = M + 1 := by omega
        calc (lam r.val) ^ (x r) / ((x r)! : ℝ) * C_env *
              ((lam r.val) ^ (M + 1 - x r) / ((M + 1 - x r)! : ℝ))
            = ((lam r.val) ^ (x r) * (lam r.val) ^ (M + 1 - x r)) /
                (((x r)! : ℝ) * ((M + 1 - x r)! : ℝ)) * C_env := by ring
          _ = ((lam r.val) ^ (M + 1) / (((x r)! : ℝ) * ((M + 1 - x r)! : ℝ))) * C_env := by
                rw [← pow_add, hadd]
      exact hscaled
    simpa using tendsto_finset_sum _ fun r _ ↦ h1d r
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp
    (hM_taylor.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 3)))
  obtain ⟨M₂, hM₂⟩ := eventually_atTop.mp
    (hM_err.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / 3)))
  let M : ℕ := max xMax (max M₁ M₂)
  have hx_le_M : ∀ r : Fin K, x r ≤ M := fun r ↦
    (Finset.le_sup (f := x) (Finset.mem_univ r)).trans (le_max_left _ _)
  let approxVal : ℝ :=
    ∏ r : Fin K, ∑ u ∈ Finset.range (M + 1 - x r),
      (-1 : ℝ) ^ u * ((lam r.val) ^ (x r + u) / (((x r)! : ℝ) * (u ! : ℝ)))
  have happrox_close : |approxVal - target| < ε / 3 := by
    simpa [approxVal, Real.dist_eq] using hM₁ M ((le_max_left M₁ M₂).trans (le_max_right _ _))
  let errVal : ℝ :=
    ∑ r : Fin K,
      ((lam r.val) ^ (M + 1) / (((x r)! : ℝ) * ((M + 1 - x r)! : ℝ))) * C_env
  have herr_small : errVal < ε / 3 := hM₂ M ((le_max_right M₁ M₂).trans (le_max_right _ _))
  let g1 (r : Fin K) (n : ℕ) : ℝ :=
    ∑ u ∈ Finset.range (M + 1 - x r),
      (-1 : ℝ) ^ u * ((n.descFactorial (x r + u) : ℝ) / (((x r)! : ℝ) * (u ! : ℝ)))
  let b1 (r : Fin K) (n : ℕ) : ℝ :=
    1 + ∑ u ∈ Finset.range (M + 1 - x r),
      (n.descFactorial (x r + u) : ℝ) / (((x r)! : ℝ) * (u ! : ℝ))
  let G (m : ℕ) (ω : Ω m) : ℝ := ∏ r : Fin K, g1 r (X m r.val ω)
  let ErrSum (m : ℕ) (ω : Ω m) : ℝ :=
    ∑ r : Fin K,
      (((X m r.val ω).descFactorial (M + 1) : ℝ) / (((x r)! : ℝ) * ((M + 1 - x r)! : ℝ))) *
        ∏ s ∈ Finset.univ.erase r, b1 s (X m s.val ω)
  have hpoint_bound : ∀ m ω,
      |(if ∀ r : Fin K, X m r.val ω = x r then (1 : ℝ) else 0) - G m ω| ≤ ErrSum m ω := by
    intro m ω
    have hind : (if ∀ r : Fin K, X m r.val ω = x r then (1 : ℝ) else 0) =
        ∏ r : Fin K, (if X m r.val ω = x r then (1 : ℝ) else 0) := by
      by_cases hall : ∀ r : Fin K, X m r.val ω = x r
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hall h]
        symm
        exact Finset.prod_eq_one fun r _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd (hall r) h
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hall]
        push Not at hall
        rcases hall with ⟨r₀, hr₀⟩
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ r₀) (ite_eq_right_iff.mpr fun h ↦ absurd h hr₀)
    rw [hind]
    refine (abs_prod_sub_prod_le
      (fun r ↦ if X m r.val ω = x r then (1 : ℝ) else 0)
      (fun r ↦ g1 r (X m r.val ω))
      (fun r ↦ b1 r (X m r.val ω))
      (fun r ↦ by dsimp only [b1]; positivity)
      (fun r ↦ by
        dsimp only [b1]
        split_ifs
        · simp only [abs_one, le_add_iff_nonneg_right]; positivity
        · simp only [abs_zero]; positivity)
      (fun r ↦ by
        dsimp only [g1, b1]
        calc |∑ u ∈ Finset.range (M + 1 - x r),
              (-1 : ℝ) ^ u * (((X m r.val ω).descFactorial (x r + u) : ℝ) /
                (((x r)! : ℝ) * (u ! : ℝ)))|
            ≤ ∑ u ∈ Finset.range (M + 1 - x r),
                |(-1 : ℝ) ^ u * (((X m r.val ω).descFactorial (x r + u) : ℝ) /
                  (((x r)! : ℝ) * (u ! : ℝ)))| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ u ∈ Finset.range (M + 1 - x r),
                (((X m r.val ω).descFactorial (x r + u) : ℝ) /
                  (((x r)! : ℝ) * (u ! : ℝ))) := by
              refine Finset.sum_congr rfl fun u _ ↦ ?_
              rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
                abs_of_nonneg (by positivity)]
          _ ≤ 1 + ∑ u ∈ Finset.range (M + 1 - x r),
                (((X m r.val ω).descFactorial (x r + u) : ℝ) /
                  (((x r)! : ℝ) * (u ! : ℝ))) := by linarith)).trans ?_
    refine Finset.sum_le_sum fun r _ ↦ ?_
    exact mul_le_mul_of_nonneg_right
      (abs_indicator_sub_trunc_descFactorial_le (hx_le_M r))
      (Finset.prod_nonneg fun s _ ↦ by dsimp only [b1]; positivity)
  have hG_lim : Tendsto (fun m ↦ ∫ ω, G m ω ∂(ℙ m)) atTop (𝓝 approxVal) := by
    let idxG := ∀ r : Fin K, Fin (M + 1 - x r)
    let cG (u : idxG) : ℝ :=
      ∏ r : Fin K, (-1 : ℝ) ^ (u r).val / (((x r)! : ℝ) * ((u r).val ! : ℝ))
    have hG_exp : ∀ m ω, G m ω =
        ∑ u : idxG, cG u * ∏ r : Fin K, ((X m r.val ω).descFactorial (x r + (u r).val) : ℝ) := by
      intro m ω
      dsimp only [G, g1, cG]
      have h1d : ∀ r : Fin K,
          (∑ u ∈ Finset.range (M + 1 - x r),
            (-1 : ℝ) ^ u * (((X m r.val ω).descFactorial (x r + u) : ℝ) /
              (((x r)! : ℝ) * (u ! : ℝ)))) =
          ∑ u : Fin (M + 1 - x r),
            ((-1 : ℝ) ^ u.val / (((x r)! : ℝ) * (u.val ! : ℝ))) *
              ((X m r.val ω).descFactorial (x r + u.val) : ℝ) := by
        intro r
        rw [Finset.sum_fin_eq_sum_range]
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        simp only [Finset.mem_range.mp hu, ↓reduceDIte]
        ring
      simp_rw [h1d]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← Finset.prod_mul_distrib]
    have happrox_exp : approxVal =
        ∑ u : idxG, cG u * ∏ r : Fin K, (lam r.val) ^ (x r + (u r).val) := by
      dsimp only [approxVal, cG]
      have h1d : ∀ r : Fin K,
          (∑ u ∈ Finset.range (M + 1 - x r),
            (-1 : ℝ) ^ u * ((lam r.val) ^ (x r + u) / (((x r)! : ℝ) * (u ! : ℝ)))) =
          ∑ u : Fin (M + 1 - x r),
            ((-1 : ℝ) ^ u.val / (((x r)! : ℝ) * (u.val ! : ℝ))) *
              (lam r.val) ^ (x r + u.val) := by
        intro r
        rw [Finset.sum_fin_eq_sum_range]
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        simp only [Finset.mem_range.mp hu, ↓reduceDIte]
        ring
      simp_rw [h1d]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← Finset.prod_mul_distrib]
    rw [happrox_exp]
    have hlim_sum : Tendsto (fun m ↦
        ∑ u : idxG, cG u *
          ∫ ω, (∏ r : Fin K, ((X m r.val ω).descFactorial (x r + (u r).val) : ℝ)) ∂(ℙ m))
        atTop (𝓝 (∑ u : idxG, cG u * ∏ r : Fin K, (lam r.val) ^ (x r + (u r).val))) :=
      tendsto_finset_sum _ fun u _ ↦
        tendsto_const_nhds.mul (ha K fun r ↦ x r + (u r).val)
    refine hlim_sum.congr fun m ↦ ?_
    simp_rw [hG_exp m]
    rw [integral_finset_sum _ fun _ _ ↦ Integrable.of_finite]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [integral_const_mul]
  have hErr_lim : ∃ L_err : ℝ, L_err ≤ errVal ∧
      Tendsto (fun m ↦ ∫ ω, ErrSum m ω ∂(ℙ m)) atTop (𝓝 L_err) := by
    let idxE := ∀ r : Fin K, Fin (M + 2 - x r)
    let degE (r₀ : Fin K) (u : idxE) (r : Fin K) : ℕ :=
      if r = r₀ then M + 1 else if (u r).val = 0 then 0 else x r + ((u r).val - 1)
    let cE (r₀ : Fin K) (u : idxE) : ℝ :=
      (1 / (((x r₀)! : ℝ) * ((M + 1 - x r₀)! : ℝ))) *
        ∏ s ∈ Finset.univ.erase r₀,
          if (u s).val = 0 then 1 else 1 / (((x s)! : ℝ) * (((u s).val - 1)! : ℝ))
    have hterm_exp : ∀ (r₀ : Fin K) (m : ℕ) (ω : Ω m),
        (((X m r₀.val ω).descFactorial (M + 1) : ℝ) / (((x r₀)! : ℝ) * ((M + 1 - x r₀)! : ℝ))) *
          (∏ s ∈ Finset.univ.erase r₀, b1 s (X m s.val ω)) =
        ∑ u : idxE, (if (u r₀).val = 0 then cE r₀ u else 0) *
          ∏ r : Fin K, ((X m r.val ω).descFactorial (degE r₀ u r) : ℝ) := by
      intro r₀ m ω
      have hb_1d : ∀ s : Fin K,
          b1 s (X m s.val ω) =
          ∑ t : Fin (M + 2 - x s),
            (if t.val = 0 then 1 else 1 / (((x s)! : ℝ) * ((t.val - 1)! : ℝ))) *
              ((X m s.val ω).descFactorial
                (if t.val = 0 then 0 else x s + (t.val - 1)) : ℝ) := by
        intro s
        dsimp only [b1]
        have hM2 : M + 2 - x s = (M + 1 - x s) + 1 := by have := hx_le_M s; omega
        have hsum_range :
            (∑ i ∈ Finset.range (M + 2 - x s),
              if h : i < M + 2 - x s then
                (if (⟨i, h⟩ : Fin (M + 2 - x s)).val = 0 then 1
                 else 1 / (((x s)! : ℝ) * (((⟨i, h⟩ : Fin (M + 2 - x s)).val - 1)! : ℝ))) *
                  ((X m s.val ω).descFactorial
                    (if (⟨i, h⟩ : Fin (M + 2 - x s)).val = 0 then 0
                     else x s + ((⟨i, h⟩ : Fin (M + 2 - x s)).val - 1)) : ℝ)
              else 0) =
            ∑ i ∈ Finset.range (M + 2 - x s),
              (if i = 0 then 1 else 1 / (((x s)! : ℝ) * ((i - 1)! : ℝ))) *
                ((X m s.val ω).descFactorial (if i = 0 then 0 else x s + (i - 1)) : ℝ) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          simp only [Finset.mem_range.mp hi, ↓reduceDIte]
        rw [Finset.sum_fin_eq_sum_range, hsum_range, hM2, Finset.sum_range_succ']
        simp only [↓reduceIte, Nat.descFactorial_zero, Nat.cast_one, mul_one, add_comm]
        congr 1
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        ring
      let f1d (s : Fin K) (t : Fin (M + 2 - x s)) : ℝ :=
        if s = r₀ then
          if t.val = 0 then
            (((X m r₀.val ω).descFactorial (M + 1) : ℝ) /
              (((x r₀)! : ℝ) * ((M + 1 - x r₀)! : ℝ)))
          else 0
        else
          (if t.val = 0 then 1 else 1 / (((x s)! : ℝ) * ((t.val - 1)! : ℝ))) *
            ((X m s.val ω).descFactorial
              (if t.val = 0 then 0 else x s + (t.val - 1)) : ℝ)
      have hprod_f : (∏ s : Fin K, ∑ t : Fin (M + 2 - x s), f1d s t) =
          (((X m r₀.val ω).descFactorial (M + 1) : ℝ) /
            (((x r₀)! : ℝ) * ((M + 1 - x r₀)! : ℝ))) *
            ∏ s ∈ Finset.univ.erase r₀, b1 s (X m s.val ω) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
        congr 1
        · dsimp only [f1d]
          rw [Finset.sum_eq_single ⟨0, by have := hx_le_M r₀; omega⟩]
          · simp
          · intro t _ hne
            have htv : t.val ≠ 0 := fun h ↦ hne (Fin.ext h)
            simp [htv]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        · refine Finset.prod_congr rfl fun s hs ↦ ?_
          have hne : s ≠ r₀ := (Finset.mem_erase.mp hs).1
          rw [hb_1d s]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          dsimp only [f1d]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
      rw [← hprod_f, Fintype.prod_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      by_cases hu0 : (u r₀).val = 0
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hu0 h]
        dsimp only [f1d, cE, degE]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
        simp only [↓reduceIte, hu0]
        have hrest : (∏ s ∈ Finset.univ.erase r₀,
            (if (u s).val = 0 then 1 else 1 / (((x s)! : ℝ) * (((u s).val - 1)! : ℝ))) *
              ((X m s.val ω).descFactorial
                (if (u s).val = 0 then 0 else x s + ((u s).val - 1)) : ℝ)) =
            (∏ s ∈ Finset.univ.erase r₀,
              if (u s).val = 0 then 1 else 1 / (((x s)! : ℝ) * (((u s).val - 1)! : ℝ))) *
            ∏ s ∈ Finset.univ.erase r₀,
              ((X m s.val ω).descFactorial
                (if (u s).val = 0 then 0 else x s + ((u s).val - 1)) : ℝ) :=
          Finset.prod_mul_distrib
        have hprod_s :
            (∏ s ∈ Finset.univ.erase r₀,
              ((X m s.val ω).descFactorial
                (if s = r₀ then M + 1
                  else if (u s).val = 0 then 0 else x s + ((u s).val - 1)) : ℝ)) =
            ∏ s ∈ Finset.univ.erase r₀,
              ((X m s.val ω).descFactorial
                (if (u s).val = 0 then 0 else x s + ((u s).val - 1)) : ℝ) := by
          refine Finset.prod_congr rfl fun s hs ↦ ?_
          have hne : s ≠ r₀ := (Finset.mem_erase.mp hs).1
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
        have hsub_f : ∀ s ∈ Finset.univ.erase r₀,
            (if s = r₀ then (if (u s).val = 0 then
              (((X m r₀.val ω).descFactorial (M + 1) : ℝ) /
                (((x r₀)! : ℝ) * ((M + 1 - x r₀)! : ℝ))) else 0)
             else (if (u s).val = 0 then 1 else 1 / (((x s)! : ℝ) * (((u s).val - 1)! : ℝ))) *
               ((X m s.val ω).descFactorial
                 (if (u s).val = 0 then 0 else x s + ((u s).val - 1)) : ℝ)) =
            (if (u s).val = 0 then 1 else 1 / (((x s)! : ℝ) * (((u s).val - 1)! : ℝ))) *
              ((X m s.val ω).descFactorial
                (if (u s).val = 0 then 0 else x s + ((u s).val - 1)) : ℝ) := by
          intro s hs
          have hne : s ≠ r₀ := (Finset.mem_erase.mp hs).1
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
        rw [Finset.prod_congr rfl hsub_f, hprod_s, hrest]
        ring
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hu0, zero_mul]
        have hzero : (∏ s : Fin K, f1d s (u s)) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ r₀) ?_
          dsimp only [f1d]
          simp [hu0]
        exact hzero
    let L_err : ℝ :=
      ∑ r₀ : Fin K, ∑ u : idxE, (if (u r₀).val = 0 then cE r₀ u else 0) *
        ∏ r : Fin K, (lam r.val) ^ (degE r₀ u r)
    refine ⟨L_err, ?_, ?_⟩
    · dsimp only [L_err, errVal]
      refine Finset.sum_le_sum fun r₀ _ ↦ ?_
      have hlam_sum : (∑ u : idxE, (if (u r₀).val = 0 then cE r₀ u else 0) *
          ∏ r : Fin K, (lam r.val) ^ (degE r₀ u r)) =
          ((lam r₀.val) ^ (M + 1) / (((x r₀)! : ℝ) * ((M + 1 - x r₀)! : ℝ))) *
            ∏ s ∈ Finset.univ.erase r₀,
              (1 + ∑ t ∈ Finset.range (M + 1 - x s),
                (lam s.val) ^ (x s + t) / (((x s)! : ℝ) * (t ! : ℝ))) := by
        let fl (s : Fin K) (t : Fin (M + 2 - x s)) : ℝ :=
          if s = r₀ then
            if t.val = 0 then
              ((lam r₀.val) ^ (M + 1) / (((x r₀)! : ℝ) * ((M + 1 - x r₀)! : ℝ)))
            else 0
          else
            (if t.val = 0 then 1 else 1 / (((x s)! : ℝ) * ((t.val - 1)! : ℝ))) *
              (lam s.val) ^ (if t.val = 0 then 0 else x s + (t.val - 1))
        have hprod_l : (∏ s : Fin K, ∑ t : Fin (M + 2 - x s), fl s t) =
            ((lam r₀.val) ^ (M + 1) / (((x r₀)! : ℝ) * ((M + 1 - x r₀)! : ℝ))) *
              ∏ s ∈ Finset.univ.erase r₀,
                (1 + ∑ t ∈ Finset.range (M + 1 - x s),
                  (lam s.val) ^ (x s + t) / (((x s)! : ℝ) * (t ! : ℝ))) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
          congr 1
          · dsimp only [fl]
            rw [Finset.sum_eq_single ⟨0, by have := hx_le_M r₀; omega⟩]
            · simp
            · intro t _ hne
              have htv : t.val ≠ 0 := fun h ↦ hne (Fin.ext h)
              simp [htv]
            · intro hnot; exact absurd (Finset.mem_univ _) hnot
          · refine Finset.prod_congr rfl fun s hs ↦ ?_
            have hne : s ≠ r₀ := (Finset.mem_erase.mp hs).1
            have hM2 : M + 2 - x s = (M + 1 - x s) + 1 := by have := hx_le_M s; omega
            have hsum_range :
                (∑ i ∈ Finset.range (M + 2 - x s), if h : i < M + 2 - x s then fl s ⟨i, h⟩ else 0) =
                ∑ i ∈ Finset.range (M + 2 - x s),
                  (if i = 0 then 1 else 1 / (((x s)! : ℝ) * ((i - 1)! : ℝ))) *
                    (lam s.val) ^ (if i = 0 then 0 else x s + (i - 1)) := by
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              simp only [fl, Finset.mem_range.mp hi, ↓reduceDIte,
                ite_eq_right_iff.mpr fun h ↦ absurd h hne]
            rw [Finset.sum_fin_eq_sum_range, hsum_range, hM2, Finset.sum_range_succ']
            simp only [↓reduceIte, pow_zero, mul_one, add_comm]
            congr 1
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
            ring
        rw [← hprod_l, Fintype.prod_sum]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        by_cases hu0 : (u r₀).val = 0
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hu0 h]
          dsimp only [fl, cE, degE]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
          simp only [↓reduceIte, hu0]
          have hprod_s :
              (∏ s ∈ Finset.univ.erase r₀,
                (lam s.val) ^
                  (if s = r₀ then M + 1 else if (u s).val = 0 then 0 else x s + ((u s).val - 1))) =
              ∏ s ∈ Finset.univ.erase r₀,
                (lam s.val) ^ (if (u s).val = 0 then 0 else x s + ((u s).val - 1)) := by
            refine Finset.prod_congr rfl fun s hs ↦ ?_
            have hne : s ≠ r₀ := (Finset.mem_erase.mp hs).1
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
          have hsub_f : ∀ s ∈ Finset.univ.erase r₀,
              (if s = r₀ then (if (u s).val = 0 then
                ((lam r₀.val) ^ (M + 1) / (((x r₀)! : ℝ) * ((M + 1 - x r₀)! : ℝ))) else 0)
               else (if (u s).val = 0 then 1 else 1 / (((x s)! : ℝ) * (((u s).val - 1)! : ℝ))) *
                 (lam s.val) ^ (if (u s).val = 0 then 0 else x s + ((u s).val - 1))) =
              (if (u s).val = 0 then 1 else 1 / (((x s)! : ℝ) * (((u s).val - 1)! : ℝ))) *
                (lam s.val) ^ (if (u s).val = 0 then 0 else x s + ((u s).val - 1)) := by
            intro s hs
            have hne : s ≠ r₀ := (Finset.mem_erase.mp hs).1
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
          rw [Finset.prod_congr rfl hsub_f, hprod_s, Finset.prod_mul_distrib]
          ring
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hu0, zero_mul]
          have hzero : (∏ s : Fin K, fl s (u s)) = 0 := by
            refine Finset.prod_eq_zero (Finset.mem_univ r₀) ?_
            dsimp only [fl]
            simp [hu0]
          exact hzero.symm
      rw [hlam_sum]
      have hlam_r₀_nn : 0 ≤ (lam r₀.val) ^ (M + 1) / (((x r₀)! : ℝ) * ((M + 1 - x r₀)! : ℝ)) :=
        div_nonneg (pow_nonneg (hlam_pos r₀.val).le _) (by positivity)
      refine mul_le_mul_of_nonneg_left ?_ hlam_r₀_nn
      have hsub_prod : (∏ s ∈ Finset.univ.erase r₀,
          (1 + ∑ t ∈ Finset.range (M + 1 - x s),
            (lam s.val) ^ (x s + t) / (((x s)! : ℝ) * (t ! : ℝ)))) ≤
          ∏ s ∈ Finset.univ.erase r₀, (1 + Real.exp (2 * lam s.val)) := by
        refine prod_le_prod_of_nonneg (Finset.univ.erase r₀) _ _
          (fun s _ ↦ add_nonneg zero_le_one
            (Finset.sum_nonneg fun t _ ↦
              div_nonneg (pow_nonneg (hlam_pos s.val).le _) (by positivity)))
          fun s _ ↦ ?_
        have h1 : (∑ t ∈ Finset.range (M + 1 - x s),
            (lam s.val) ^ (x s + t) / (((x s)! : ℝ) * (t ! : ℝ))) ≤
            ((lam s.val) ^ (x s) / ((x s)! : ℝ)) * Real.exp (lam s.val) := by
          have hrew : (∑ t ∈ Finset.range (M + 1 - x s),
              (lam s.val) ^ (x s + t) / (((x s)! : ℝ) * (t ! : ℝ))) =
              ((lam s.val) ^ (x s) / ((x s)! : ℝ)) *
                ∑ t ∈ Finset.range (M + 1 - x s), (lam s.val) ^ t / (t ! : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            rw [pow_add]
            ring
          rw [hrew]
          refine mul_le_mul_of_nonneg_left ?_
            (div_nonneg (pow_nonneg (hlam_pos s.val).le _) (by positivity))
          exact sum_le_hasSum _
            (fun k _ ↦ div_nonneg (pow_nonneg (hlam_pos s.val).le _) (by positivity))
            (hasSum_pow_div_factorial (lam s.val))
        have h2 : (lam s.val) ^ (x s) / ((x s)! : ℝ) ≤ Real.exp (lam s.val) :=
          le_trans
            (by simpa using (Finset.single_le_sum
              (f := fun k : ℕ ↦ (lam s.val) ^ k / (k ! : ℝ))
              (fun k _ ↦ div_nonneg (pow_nonneg (hlam_pos s.val).le _) (by positivity))
              (Finset.mem_range.mpr (Nat.lt_succ_self (x s)))))
            (sum_le_hasSum (Finset.range (x s + 1))
              (fun k _ ↦ div_nonneg (pow_nonneg (hlam_pos s.val).le _) (by positivity))
              (hasSum_pow_div_factorial (lam s.val)))
        have h3 : ((lam s.val) ^ (x s) / ((x s)! : ℝ)) * Real.exp (lam s.val) ≤
            Real.exp (2 * lam s.val) := by
          calc ((lam s.val) ^ (x s) / ((x s)! : ℝ)) * Real.exp (lam s.val)
              ≤ Real.exp (lam s.val) * Real.exp (lam s.val) :=
                mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
            _ = Real.exp (2 * lam s.val) := by rw [← Real.exp_add, two_mul]
        linarith
      refine hsub_prod.trans ?_
      dsimp only [C_env]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
      exact le_mul_of_one_le_left (Finset.prod_nonneg fun s _ ↦ by positivity)
        (by have := Real.exp_pos (2 * lam r₀.val); linarith)
    · have hlim_sum : Tendsto (fun m ↦
          ∑ r₀ : Fin K, ∑ u : idxE, (if (u r₀).val = 0 then cE r₀ u else 0) *
            ∫ ω, (∏ r : Fin K, ((X m r.val ω).descFactorial (degE r₀ u r) : ℝ)) ∂(ℙ m))
          atTop (𝓝 L_err) :=
        tendsto_finset_sum _ fun r₀ _ ↦ tendsto_finset_sum _ fun u _ ↦
          tendsto_const_nhds.mul (ha K (degE r₀ u))
      refine hlim_sum.congr fun m ↦ ?_
      have herr_eq : (∫ ω, ErrSum m ω ∂(ℙ m)) =
          ∑ r₀ : Fin K, ∑ u : idxE, (if (u r₀).val = 0 then cE r₀ u else 0) *
            ∫ ω, (∏ r : Fin K, ((X m r.val ω).descFactorial (degE r₀ u r) : ℝ)) ∂(ℙ m) := by
        dsimp only [ErrSum]
        rw [integral_finset_sum _ fun _ _ ↦ Integrable.of_finite]
        refine Finset.sum_congr rfl fun r₀ _ ↦ ?_
        simp_rw [hterm_exp r₀ m]
        rw [integral_finset_sum _ fun _ _ ↦ Integrable.of_finite]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [integral_const_mul]
      exact herr_eq.symm
  rcases hErr_lim with ⟨L_err, hL_err_le, hErr_tendsto⟩
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    (hG_lim.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 6)))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    (hErr_tendsto.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 6)))
  refine ⟨max N₁ N₂, fun m hm ↦ ?_⟩
  have hprob_eq : (ℙ m).real {ω | ∀ r : Fin K, X m r.val ω = x r} =
      ∫ ω, (if ∀ r : Fin K, X m r.val ω = x r then (1 : ℝ) else 0) ∂(ℙ m) := by
    rw [← integral_indicator_one (MeasurableSet.of_discrete)]
    congr 1
    ext ω
    simp [Set.indicator]
  rw [Real.dist_eq, hprob_eq]
  have hdiff1 : |(∫ ω, (if ∀ r : Fin K, X m r.val ω = x r then (1 : ℝ) else 0) ∂(ℙ m)) -
      ∫ ω, G m ω ∂(ℙ m)| ≤ ∫ ω, ErrSum m ω ∂(ℙ m) := by
    rw [← integral_sub Integrable.of_finite Integrable.of_finite]
    exact (abs_integral_le_integral_abs).trans
      (integral_mono Integrable.of_finite Integrable.of_finite (hpoint_bound m))
  have h1 := hN₁ m ((le_max_left N₁ N₂).trans hm)
  have h2 := hN₂ m ((le_max_right N₁ N₂).trans hm)
  rw [Real.dist_eq] at h1 h2
  have herr_m : ∫ ω, ErrSum m ω ∂(ℙ m) < ε / 2 := by
    have hL_nn : 0 ≤ L_err :=
      le_of_tendsto_of_tendsto tendsto_const_nhds hErr_tendsto
        (Eventually.of_forall fun k ↦ integral_nonneg fun ω ↦
          Finset.sum_nonneg fun r _ ↦ mul_nonneg (by positivity)
            (Finset.prod_nonneg fun s _ ↦ by dsimp only [b1]; positivity))
    linarith [abs_lt.mp h2]
  have hG_close : |(∫ ω, G m ω ∂(ℙ m)) - target| < ε / 2 := by
    have := abs_add_le ((∫ ω, G m ω ∂(ℙ m)) - approxVal) (approxVal - target)
    have hsub : ((∫ ω, G m ω ∂(ℙ m)) - approxVal) + (approxVal - target) =
        (∫ ω, G m ω ∂(ℙ m)) - target := by ring
    rw [hsub] at this
    linarith [abs_lt.mp h1]
  have htot := abs_add_le
    ((∫ ω, (if ∀ r : Fin K, X m r.val ω = x r then (1 : ℝ) else 0) ∂(ℙ m)) - ∫ ω, G m ω ∂(ℙ m))
    ((∫ ω, G m ω ∂(ℙ m)) - target)
  have hsub2 : ((∫ ω, (if ∀ r : Fin K, X m r.val ω = x r then (1 : ℝ) else 0) ∂(ℙ m)) -
      ∫ ω, G m ω ∂(ℙ m)) + ((∫ ω, G m ω ∂(ℙ m)) - target) =
      (∫ ω, (if ∀ r : Fin K, X m r.val ω = x r then (1 : ℝ) else 0) ∂(ℙ m)) - target := by ring
  rw [hsub2] at htot
  linarith


end Papers.arxiv_2210_12103
