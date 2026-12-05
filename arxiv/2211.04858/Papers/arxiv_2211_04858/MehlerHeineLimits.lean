module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Walter Van Assche, Thomas Wolfs, "Multiple orthogonal polynomials associated with the exponential
integral", arXiv:2211.04858, https://arxiv.org/abs/2211.04858 (Stud. Appl. Math. 151 (2023),
no. 2, 411-449, DOI: 10.1111/sapm.12608). Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import Papers.arxiv_2211_04858.HypergeometricSeries
public import Papers.arxiv_2211_04858.TypeIIZeros

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.LocallyUniformLimit
import TauCeti.Analysis.Complex.Conformal.Hurwitz

/-!
# Mehler–Heine Asymptotics and Complex Zero Localization for `typeIIPoly`

Formalizes the first part of Section 3.4.1 ("Smallest zeros", lines 618–628) of Walter Van Assche
and Thomas Wolfs, *"Multiple orthogonal polynomials associated with the exponential integral"*
(`arXiv:2211.04858`) under standard Lean axioms:

1. **Combinatorial and locally uniform polynomial limit helpers**: proves uniform Weierstrass
   dominated convergence on `closedBall 0 R`, `tendstoLocallyUniformlyOn_poly_mehlerHeine`, and
   `analyticOnNhd_hgSeriesC_0F2_scaled`.
2. **Mehler–Heine asymptotics for `typeIIPoly` (Proposition, line 620)**: proves nonnegativity
   `hgSeries_0F2_pos_of_nonpos` on `(-∞, 0]` and locally uniform convergence on `ℂ` of the rescaled
   type II polynomials `n! / ((α + 1)_n (α + ν + 1)_{n₂}) * P_{n₁, n₂}(z / n²)` to
   `{}_0F_2(-; α + 1, α + ν + 1; -q₂ z)`.
3. **Complex zero localization via Hurwitz's theorem**: combines `hgSeries_0F2_pos_of_nonpos` on
   `(-∞, 0]` with `TauCeti.hurwitz` on `ℂ \ [0, ∞)` to prove `mem_Ioi_of_hgSeriesC_0F2_eq_zero`.

## Main declarations

* `ofReal_ascPochhammer_eval`, `ascPochhammer_eval_pos_of_pos`, `ascPochhammer_eval_ge_min`,
  `ascPochhammer_eval_eq_prod_range`, `hgSeries_0F2_ofReal`, `choose_mul_factorial_eq_prod_range`,
  `choose_le_pow_div_factorial`, `ascPochhammer_eval_div_pow_tendsto`,
  `tendstoLocallyUniformlyOn_poly_mehlerHeine`, `analyticOnNhd_hgSeriesC_0F2_scaled`.
* `hgSeries_0F2_pos_of_nonpos`, `tendstoLocallyUniformlyOn_typeIIPoly_mehlerHeine`.
* `mem_Ioi_of_hgSeriesC_0F2_eq_zero`.

## Source correspondence

* `MOP_ExpInt_Rev.tex` (`arXiv:2211.04858`):
  - Section 3.4.1, Proposition (lines 618–628): `tendstoLocallyUniformlyOn_typeIIPoly_mehlerHeine`,
    `mem_Ioi_of_hgSeriesC_0F2_eq_zero`.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_04858

open Complex Filter Finset Metric Polynomial Set
open scoped Nat Topology

/-! ### 1. Combinatorial, Uniform Series, and Analytic Helpers -/

section Helpers

/-- Evaluating the real ascending Pochhammer polynomial at `x` commutes with `ℝ → ℂ`. -/
theorem ofReal_ascPochhammer_eval (x : ℝ) (r : ℕ) :
    (((ascPochhammer ℝ r).eval x : ℝ) : ℂ) = (ascPochhammer ℂ r).eval (x : ℂ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, Complex.ofReal_mul, ih,
      Complex.ofReal_add, Complex.ofReal_natCast]

/-- For `0 < r`, `(ascPochhammer ℝ k).eval r` is strictly positive for all `k`. -/
theorem ascPochhammer_eval_pos_of_pos {r : ℝ} (hr : 0 < r) (k : ℕ) :
    0 < (ascPochhammer ℝ k).eval r := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_pos ih (by linarith [Nat.cast_nonneg (α := ℝ) k])

/-- Uniform positive lower bound `min r 1 ≤ (ascPochhammer ℝ k).eval r` when `0 < r`. -/
theorem ascPochhammer_eval_ge_min {r : ℝ} (hr : 0 < r) (k : ℕ) :
    min r 1 ≤ (ascPochhammer ℝ k).eval r := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval]
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · have hk1 : (1 : ℝ) ≤ r + (k : ℝ) := by
        have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
        linarith
      exact ih.trans (le_mul_of_one_le_right (ascPochhammer_eval_pos_of_pos hr k).le hk1)

/-- Product expansion of `(ascPochhammer K r).eval x` over `Finset.range r`. -/
theorem ascPochhammer_eval_eq_prod_range {K : Type*} [CommRing K] (x : K) (r : ℕ) :
    (ascPochhammer K r).eval x = ∏ i ∈ range r, (x + (i : K)) := by
  induction r with
  | zero => simp
  | succ r ih => rw [ascPochhammer_succ_eval, prod_range_succ, ih]

private lemma ne_zero_0F2_params {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∀ j : Fin 2, ∀ k : ℕ, (![a, b] j) + (k : ℝ) ≠ 0 := fun j k ↦ by
  fin_cases j <;> dsimp <;> linarith [Nat.cast_nonneg (α := ℝ) k]

private lemma ne_zero_0F2_paramsC {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∀ j : Fin 2, ∀ k : ℕ, (![(a : ℂ), (b : ℂ)] j) + (k : ℂ) ≠ 0 := fun j k h ↦
  ne_zero_0F2_params ha hb j k (by
    fin_cases j <;> simpa using congrArg Complex.re h)

/-- Casting a real `{}_0F_2` series to `ℂ` yields the complex `hgSeriesC`. -/
theorem hgSeries_0F2_ofReal (a b x : ℝ) :
    ((hgSeries ![] ![a, b] x : ℝ) : ℂ) = hgSeriesC ![] ![(a : ℂ), (b : ℂ)] (x : ℂ) := by
  rw [hgSeries_ofReal]
  congr 1
  · funext i; exact Fin.elim0 i
  · funext j; fin_cases j <;> rfl

/-- Product expression for `(n.choose r : ℝ) * (r ! : ℝ)`. -/
theorem choose_mul_factorial_eq_prod_range (n r : ℕ) :
    (n.choose r : ℝ) * (r ! : ℝ) = ∏ i ∈ range r, ((n : ℝ) - i) := by
  rcases le_or_gt r n with hr | hr
  · have hdesc : ∀ k ≤ n, (n.descFactorial k : ℝ) = ∏ i ∈ range k, ((n : ℝ) - i) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.descFactorial_succ, prod_range_succ, Nat.cast_mul, ih (Nat.le_of_succ_le hk),
          Nat.cast_sub (Nat.lt_of_succ_le hk).le]
        ring
    have h1 : (n.descFactorial r : ℝ) = (n.choose r : ℝ) * (r ! : ℝ) := by
      exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose n r).trans (mul_comm _ _)
    exact h1.symm.trans (hdesc r hr)
  · rw [Nat.choose_eq_zero_of_lt hr, Nat.cast_zero, zero_mul]
    exact (prod_eq_zero (mem_range.mpr hr) (sub_self _)).symm

/-- Upper bound `(n.choose j : ℝ) ≤ (N : ℝ) ^ j / (j ! : ℝ)` for `n ≤ N`. -/
theorem choose_le_pow_div_factorial {n N j : ℕ} (hnN : n ≤ N) :
    (n.choose j : ℝ) ≤ (N : ℝ) ^ j / (j ! : ℝ) := by
  have hjf : (0 : ℝ) < (j ! : ℝ) := by positivity
  rw [le_div_iff₀ hjf, choose_mul_factorial_eq_prod_range]
  rcases le_or_gt j n with hj | hj
  · calc ∏ i ∈ range j, ((n : ℝ) - i)
        ≤ ∏ _i ∈ range j, (N : ℝ) := by
          refine Finset.prod_le_prod₀ (fun i hi ↦ ?_) (fun i _ ↦ ?_)
          · have : (i : ℝ) ≤ (n : ℝ) := by exact_mod_cast (mem_range.mp hi).le.trans hj
            linarith
          · have : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnN
            linarith [Nat.cast_nonneg (α := ℝ) i]
      _ = (N : ℝ) ^ j := by simp
  · rw [prod_eq_zero (mem_range.mpr hj) (sub_self _)]
    positivity

/-- Limit `(ascPochhammer ℝ r).eval (f k) / (N k : ℝ) ^ r → q ^ r` when `f k / N k → q`. -/
theorem ascPochhammer_eval_div_pow_tendsto {f : ℕ → ℝ} {N : ℕ → ℕ} {q : ℝ}
    (hN : Tendsto N atTop atTop)
    (hf : Tendsto (fun k ↦ f k / (N k : ℝ)) atTop (𝓝 q)) (r : ℕ) :
    Tendsto (fun k ↦ (ascPochhammer ℝ r).eval (f k) / (N k : ℝ) ^ r) atTop (𝓝 (q ^ r)) := by
  have hN_real : Tendsto (fun k ↦ (N k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have hrew : ∀ᶠ k in atTop,
      (ascPochhammer ℝ r).eval (f k) / (N k : ℝ) ^ r =
        ∏ i ∈ range r, (f k / (N k : ℝ) + (i : ℝ) / (N k : ℝ)) := by
    filter_upwards [hN (eventually_ge_atTop 1)] with k hk
    have hk1 : 1 ≤ N k := hk
    have hNne : (N k : ℝ) ≠ 0 := by exact_mod_cast (by omega : N k ≠ 0)
    rw [ascPochhammer_eval_eq_prod_range, show (N k : ℝ) ^ r = ∏ _i ∈ range r, (N k : ℝ) by simp,
      ← prod_div_distrib]
    exact prod_congr rfl fun i _ ↦ by field_simp [hNne]
  refine Tendsto.congr' (Filter.Eventually.mono hrew fun _ h ↦ h.symm) ?_
  rw [show q ^ r = ∏ _i ∈ range r, q by simp]
  exact tendsto_finsetProd _ fun i _ ↦ by simpa using hf.add (tendsto_const_nhds.div_atTop hN_real)

private lemma generalizedCoeffC_0F2_neg_mul (a b q : ℝ) (z : ℂ) (r : ℕ) :
    Hypergeometric.generalizedCoeff ![] ![(a : ℂ), (b : ℂ)] (-((q : ℂ) * z)) r =
      ((Hypergeometric.generalizedCoeff ![] ![a, b] (-q) r : ℝ) : ℂ) * z ^ r := by
  rw [generalizedCoeff_eq_one_mul_pow ![] ![(a : ℂ), (b : ℂ)] (-((q : ℂ) * z)) r,
    generalizedCoeff_eq_one_mul_pow ![] ![a, b] (-q) r, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_neg]
  have h1 : Hypergeometric.generalizedCoeff ![] ![(a : ℂ), (b : ℂ)] 1 r =
      ((Hypergeometric.generalizedCoeff ![] ![a, b] 1 r : ℝ) : ℂ) := by
    rw [Hypergeometric.generalizedCoeff_def, Hypergeometric.generalizedCoeff_def]
    simp only [Fin.prod_univ_zero, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      one_pow, one_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul,
      Complex.ofReal_natCast, ofReal_ascPochhammer_eval]
  rw [h1]
  ring

private lemma tendstoUniformlyOn_coeff_mul_pow (c : ℕ → ℝ) (cLim : ℝ)
    (hc : Tendsto c atTop (𝓝 cLim)) (r : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    TendstoUniformlyOn (fun k (z : ℂ) ↦ ((c k : ℝ) : ℂ) * z ^ r)
      (fun z : ℂ ↦ ((cLim : ℝ) : ℂ) * z ^ r) atTop (closedBall (0 : ℂ) R) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hc' : Tendsto (fun k ↦ ((c k : ℝ) : ℂ)) atTop (𝓝 ((cLim : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp hc
  have hδ : ∀ᶠ k in atTop, ‖((c k : ℝ) : ℂ) - ((cLim : ℝ) : ℂ)‖ < ε / (R ^ r + 1) := by
    simpa [dist_eq_norm] using hc'.eventually (Metric.ball_mem_nhds _ (by positivity))
  filter_upwards [hδ] with k hk z hz
  have hzR : ‖z‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hz
  rw [dist_eq_norm, ← sub_mul, norm_mul, norm_pow, norm_sub_rev]
  by_cases h0 : R ^ r = 0
  · calc ‖((c k : ℝ) : ℂ) - ((cLim : ℝ) : ℂ)‖ * ‖z‖ ^ r
        ≤ ‖((c k : ℝ) : ℂ) - ((cLim : ℝ) : ℂ)‖ * R ^ r := by gcongr
      _ = 0 := by rw [h0, mul_zero]
      _ < ε := hε
  · calc ‖((c k : ℝ) : ℂ) - ((cLim : ℝ) : ℂ)‖ * ‖z‖ ^ r
        ≤ ‖((c k : ℝ) : ℂ) - ((cLim : ℝ) : ℂ)‖ * R ^ r := by gcongr
      _ < (ε / (R ^ r + 1)) * R ^ r :=
          mul_lt_mul_of_pos_right hk (lt_of_le_of_ne (pow_nonneg hR r) (Ne.symm h0))
      _ ≤ ε := by
          rw [mul_comm, ← mul_div_assoc, div_le_iff₀ (by positivity)]
          nlinarith [pow_nonneg hR r]

private lemma tendstoUniformlyOn_tsum_of_dominated {ι : Type*} {l : Filter ι}
    {F : ι → ℕ → ℂ → ℂ} {G : ℕ → ℂ → ℂ} {u : ℕ → ℝ} {S : Set ℂ}
    (hu : Summable u) (hF_bound : ∀ᶠ i in l, ∀ r, ∀ z ∈ S, ‖F i r z‖ ≤ u r)
    (hG_bound : ∀ r, ∀ z ∈ S, ‖G r z‖ ≤ u r)
    (hlim : ∀ r, TendstoUniformlyOn (fun i z ↦ F i r z) (G r) l S) :
    TendstoUniformlyOn (fun i z ↦ ∑' r : ℕ, F i r z) (fun z ↦ ∑' r : ℕ, G r z) l S := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have htail_lim : Tendsto (fun M : ℕ ↦ ∑' r : ℕ, u (r + M)) atTop (𝓝 0) := by
    have heq : (fun M : ℕ ↦ ∑' r : ℕ, u (r + M)) = fun M ↦ (∑' r, u r) - ∑ r ∈ range M, u r :=
      funext fun M ↦ by linarith [hu.sum_add_tsum_nat_add M]
    rw [heq]
    simpa only [sub_self] using (tendsto_const_nhds (x := ∑' r, u r)).sub hu.hasSum.tendsto_sum_nat
  obtain ⟨M, hM⟩ := (htail_lim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 4))).exists
  have hfin : ∀ᶠ i in l, ∀ r ∈ range M, ∀ z ∈ S, dist (G r z) (F i r z) < ε / (4 * (M + 1 : ℝ)) :=
    (eventually_all_finset (range M)).mpr fun r _ ↦
      Metric.tendstoUniformlyOn_iff.mp (hlim r) (ε / (4 * (M + 1 : ℝ))) (by positivity)
  filter_upwards [hF_bound, hfin] with i hFi hfi z hz
  have hsumF : Summable (fun r ↦ F i r z) := Summable.of_norm_bounded hu fun r ↦ hFi r z hz
  have hsumG : Summable (fun r ↦ G r z) := Summable.of_norm_bounded hu fun r ↦ hG_bound r z hz
  rw [← hsumG.sum_add_tsum_nat_add M, ← hsumF.sum_add_tsum_nat_add M, dist_eq_norm]
  have hsplit : (∑ r ∈ range M, G r z + ∑' r, G (r + M) z) -
      (∑ r ∈ range M, F i r z + ∑' r, F i (r + M) z) =
      (∑ r ∈ range M, (G r z - F i r z)) + ((∑' r, G (r + M) z) - ∑' r, F i (r + M) z) := by
    rw [sum_sub_distrib]; ring
  rw [hsplit]
  have h1 : ‖∑ r ∈ range M, (G r z - F i r z)‖ < ε / 4 := by
    have hle : ‖∑ r ∈ range M, (G r z - F i r z)‖ ≤ (M : ℝ) * (ε / (4 * ((M : ℝ) + 1))) :=
      (norm_sum_le _ _).trans (by
        calc ∑ r ∈ range M, ‖G r z - F i r z‖
            ≤ ∑ _r ∈ range M, (ε / (4 * ((M : ℝ) + 1))) :=
              sum_le_sum fun r hr ↦ dist_eq_norm (G r z) (F i r z) ▸ (hfi r hr z hz).le
          _ = (M : ℝ) * (ε / (4 * ((M : ℝ) + 1))) := by simp)
    have hM1 : (0 : ℝ) < (M : ℝ) + 1 := by positivity
    calc ‖∑ r ∈ range M, (G r z - F i r z)‖
        ≤ (M : ℝ) * (ε / (4 * ((M : ℝ) + 1))) := hle
      _ = ((M : ℝ) / ((M : ℝ) + 1)) * (ε / 4) := by field_simp [hM1.ne']
      _ < 1 * (ε / 4) :=
          mul_lt_mul_of_pos_right ((div_lt_one hM1).mpr (by linarith)) (by positivity)
      _ = ε / 4 := one_mul _
  have huM : Summable (fun r ↦ u (r + M)) := hu.comp_injective (add_left_injective M)
  have h2 : ‖∑' r, G (r + M) z‖ < ε / 4 :=
    (norm_tsum_le_tsum_norm (hsumG.comp_injective (add_left_injective M)).norm).trans_lt
      ((Summable.tsum_le_tsum (fun r ↦ hG_bound (r + M) z hz)
        (hsumG.comp_injective (add_left_injective M)).norm huM).trans_lt hM)
  have h3 : ‖∑' r, F i (r + M) z‖ < ε / 4 :=
    (norm_tsum_le_tsum_norm (hsumF.comp_injective (add_left_injective M)).norm).trans_lt
      ((Summable.tsum_le_tsum (fun r ↦ hFi (r + M) z hz)
        (hsumF.comp_injective (add_left_injective M)).norm huM).trans_lt hM)
  calc ‖∑ r ∈ range M, (G r z - F i r z) + (∑' r, G (r + M) z - ∑' r, F i (r + M) z)‖
      ≤ ‖∑ r ∈ range M, (G r z - F i r z)‖ + ‖∑' r, G (r + M) z - ∑' r, F i (r + M) z‖ :=
        norm_add_le _ _
    _ ≤ ‖∑ r ∈ range M, (G r z - F i r z)‖ + (‖∑' r, G (r + M) z‖ + ‖∑' r, F i (r + M) z‖) := by
        gcongr; exact norm_sub_le _ _
    _ < ε / 4 + (ε / 4 + ε / 4) := by gcongr
    _ < ε := by linarith

private lemma tendstoLocallyUniformlyOn_univ_of_closedBall {ι : Type*} {l : Filter ι}
    {F : ι → ℂ → ℂ} {g : ℂ → ℂ}
    (h : ∀ R : ℝ, 0 ≤ R → TendstoUniformlyOn F g l (closedBall (0 : ℂ) R)) :
    TendstoLocallyUniformlyOn F g l Set.univ := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
  intro K _ hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  exact (h (max R 0) (le_max_right R 0)).mono
    (hR.trans (closedBall_subset_closedBall (le_max_left R 0)))

/-- General locally uniform Mehler–Heine convergence criterion on `ℂ` for rescaled polynomials
`scale k * P_k(z / (N k)^2)` converging to `z ↦ {}_0F_2(-; a, b; -q z)`. -/
theorem tendstoLocallyUniformlyOn_poly_mehlerHeine {a b q : ℝ} (P : ℕ → ℝ[X]) (N : ℕ → ℕ)
    (scale : ℕ → ℝ) (coeffFn : ℕ → ℕ → ℝ) (hN : Tendsto N atTop atTop)
    (hdeg : ∀ᶠ k in atTop, (P k).natDegree ≤ N k)
    (hcoeff_eq : ∀ᶠ k in atTop, ∀ r ≤ N k,
      scale k * (P k).coeff r / (N k : ℝ) ^ (2 * r) = coeffFn k r)
    (hcoeff_lim : ∀ r : ℕ, Tendsto (fun k ↦ coeffFn k r) atTop
      (𝓝 (Hypergeometric.generalizedCoeff ![] ![a, b] (-q) r)))
    (hdom : ∀ R : ℝ, 0 ≤ R → ∃ u : ℕ → ℝ, Summable u ∧
      (∀ᶠ k in atTop, ∀ r ≤ N k, |coeffFn k r| * R ^ r ≤ u r) ∧
      (∀ r, ∀ z ∈ closedBall (0 : ℂ) R,
        ‖Hypergeometric.generalizedCoeff ![] ![(a : ℂ), (b : ℂ)] (-((q : ℂ) * z)) r‖ ≤ u r)) :
    TendstoLocallyUniformlyOn
      (fun k (z : ℂ) ↦
        (scale k : ℂ) * ((P k).map Complex.ofRealHom).eval (z / ((N k : ℂ) ^ 2)))
      (fun z ↦ hgSeriesC ![] ![(a : ℂ), (b : ℂ)] (-((q : ℂ) * z)))
      atTop Set.univ := by
  refine tendstoLocallyUniformlyOn_univ_of_closedBall fun R hR ↦ ?_
  obtain ⟨u, hu, hcoeff_dom, hG_bound⟩ := hdom R hR
  have hu_nn : ∀ r, 0 ≤ u r := fun r ↦
    (norm_nonneg _).trans (hG_bound r 0 (mem_closedBall_self hR))
  let Fterm : ℕ → ℕ → ℂ → ℂ := fun k r z ↦
    if r ≤ N k then ((coeffFn k r : ℝ) : ℂ) * z ^ r else 0
  let Gterm : ℕ → ℂ → ℂ := fun r z ↦
    Hypergeometric.generalizedCoeff ![] ![(a : ℂ), (b : ℂ)] (-((q : ℂ) * z)) r
  have hF_bound : ∀ᶠ k in atTop, ∀ r, ∀ z ∈ closedBall (0 : ℂ) R, ‖Fterm k r z‖ ≤ u r := by
    filter_upwards [hcoeff_dom] with k hk r z hz
    have hzR : ‖z‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hz
    dsimp only [Fterm]; split_ifs with hrN
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hzR r)
        (abs_nonneg _)).trans (hk r hrN)
    · rw [norm_zero]; exact hu_nn r
  have hlim : ∀ r : ℕ, TendstoUniformlyOn (fun k z ↦ Fterm k r z) (Gterm r) atTop
      (closedBall (0 : ℂ) R) := by
    intro r
    have hG_eq : Gterm r = fun z ↦
        ((Hypergeometric.generalizedCoeff ![] ![a, b] (-q) r : ℝ) : ℂ) * z ^ r :=
      funext fun z ↦ generalizedCoeffC_0F2_neg_mul a b q z r
    rw [hG_eq]
    refine (tendstoUniformlyOn_coeff_mul_pow (fun k ↦ coeffFn k r) _ (hcoeff_lim r) r hR).congr ?_
    filter_upwards [hN (eventually_ge_atTop r)] with k hk z _
    have hk' : r ≤ N k := hk
    dsimp only [Fterm]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hk' h]
  refine (tendstoUniformlyOn_tsum_of_dominated hu hF_bound hG_bound hlim).congr ?_
  filter_upwards [hN (eventually_ge_atTop 1), hdeg, hcoeff_eq] with k hkN hdk hck z _
  have hkN1 : 1 ≤ N k := hkN
  have hN_ne : (N k : ℂ) ≠ 0 := by exact_mod_cast (by omega : N k ≠ 0)
  dsimp only
  have hL : (∑' r : ℕ, Fterm k r z) = ∑ r ∈ range (N k + 1), Fterm k r z :=
    tsum_eq_sum fun r hr ↦ by
      have : ¬ r ≤ N k := fun hle ↦ hr (mem_range.mpr (Nat.lt_succ_of_le hle))
      simp [Fterm, this]
  rw [hL, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_map_le.trans hdk)), mul_sum]
  refine sum_congr rfl fun r hr ↦ ?_
  have hrN : r ≤ N k := Nat.lt_succ_iff.mp (mem_range.mp hr)
  dsimp only [Fterm]
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hrN h, coeff_map, Complex.ofRealHom_eq_coe]
  have hc := congrArg (Complex.ofRealHom : ℝ →+* ℂ) (hck r hrN)
  simp only [map_mul, map_div₀, map_pow, Complex.ofRealHom_eq_coe, Complex.ofReal_natCast] at hc
  rw [← hc, div_pow, ← pow_mul, mul_comm 2 r]
  field_simp [hN_ne]

/-- Entire analyticity of `w ↦ {}_0F_2(-; a, b; -c w)` when `0 < a` and `0 < b`. -/
theorem analyticOnNhd_hgSeriesC_0F2_scaled {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) :
    AnalyticOnNhd ℂ (fun w : ℂ ↦ hgSeriesC ![] ![(a : ℂ), (b : ℂ)] (-((c : ℂ) * w)))
      Set.univ :=
  (analyticOnNhd_hgSeriesC (by decide : 0 ≤ 2) (ne_zero_0F2_paramsC ha hb)).comp
    ((analyticOnNhd_const.mul analyticOnNhd_id).neg) (fun _ _ ↦ mem_univ _)

end Helpers

/-! ### 2. Sign on Nonpositive Reals and Mehler–Heine Limit for `typeIIPoly` -/

section TypeIIMehlerHeine

/-- For `a > 0`, `b > 0`, `c ≥ 0`, and `x ≤ 0`, `{}_0F_2(-; a, b; -c x) ≥ 1`. -/
theorem hgSeries_0F2_pos_of_nonpos {a b c x : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c)
    (hx : x ≤ 0) : 1 ≤ hgSeries ![] ![a, b] (-(c * x)) := by
  have hnonneg : 0 ≤ -(c * x) := neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hc hx)
  have hsum : Summable (Hypergeometric.generalizedCoeff ![] ![a, b] (-(c * x))) :=
    summable_generalizedCoeff_of_le (by decide : 0 ≤ 2) (ne_zero_0F2_params ha hb) _
  rw [hgSeries_def, hsum.tsum_eq_zero_add, Hypergeometric.generalizedCoeff_zero]
  refine le_add_of_nonneg_right (tsum_nonneg fun k ↦ ?_)
  rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_zero, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact div_nonneg (mul_nonneg zero_le_one (pow_nonneg hnonneg _))
    (mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (ascPochhammer_eval_pos_of_pos ha _).le
        (ascPochhammer_eval_pos_of_pos hb _).le))

/-- **Section 3.4.1 Proposition (first part, line 620)**: locally uniform Mehler–Heine convergence
on `ℂ` of the normalized type II polynomials `typeIIPoly α ν n₁ n₂` at `z / (n₁ + n₂)²` to
`{}_0F_2(-; α + 1, α + ν + 1; -q₂ z)`. -/
theorem tendstoLocallyUniformlyOn_typeIIPoly_mehlerHeine {α ν : ℝ} (hα : -1 < α)
    (hαν : -1 < α + ν) (nSeq : ℕ → ℕ × ℕ)
    (hN : Tendsto (fun k ↦ (nSeq k).1 + (nSeq k).2) atTop atTop)
    {q₂ : ℝ} (hq₂ : Tendsto
      (fun k ↦ ((nSeq k).2 : ℝ) / (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ)) atTop (𝓝 q₂)) :
    TendstoLocallyUniformlyOn
      (fun k (z : ℂ) ↦
        ((((nSeq k).1 + (nSeq k).2)! : ℝ) /
          ((ascPochhammer ℝ ((nSeq k).1 + (nSeq k).2)).eval (α + 1) *
            (ascPochhammer ℝ (nSeq k).2).eval (α + ν + 1)) : ℂ) *
        ((typeIIPoly α ν (nSeq k).1 (nSeq k).2).map Complex.ofRealHom).eval
          (z / ((((nSeq k).1 + (nSeq k).2 : ℕ) : ℂ) ^ 2)))
      (fun z ↦
        hgSeriesC ![] ![((α + 1 : ℝ) : ℂ), ((α + ν + 1 : ℝ) : ℂ)] (-((q₂ : ℂ) * z)))
      atTop Set.univ := by
  let N : ℕ → ℕ := fun k ↦ (nSeq k).1 + (nSeq k).2
  let P : ℕ → ℝ[X] := fun k ↦ typeIIPoly α ν (nSeq k).1 (nSeq k).2
  let scale : ℕ → ℝ := fun k ↦
    ((N k)! : ℝ) /
      ((ascPochhammer ℝ (N k)).eval (α + 1) * (ascPochhammer ℝ (nSeq k).2).eval (α + ν + 1))
  let coeffFn : ℕ → ℕ → ℝ := fun k r ↦
    Hypergeometric.generalizedCoeff ![-(N k : ℝ), (nSeq k).2 + α + ν + 1]
      ![α + 1, α + ν + 1] 1 r / (N k : ℝ) ^ (2 * r)
  have ha1 : 0 < α + 1 := by linarith
  have hb1 : 0 < α + ν + 1 := by linarith
  have hN_real : Tendsto (fun k ↦ (N k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have hq₂_nn : 0 ≤ q₂ := ge_of_tendsto hq₂ (Eventually.of_forall fun _ ↦ by positivity)
  have hq₂_le : q₂ ≤ 1 := le_of_tendsto hq₂ (by
    filter_upwards [hN (eventually_ge_atTop 1)] with k hk
    rw [div_le_one (by exact_mod_cast hk)]
    exact_mod_cast Nat.le_add_left (nSeq k).2 (nSeq k).1)
  simp_rw [← Complex.ofReal_mul, ← Complex.ofReal_div]
  refine tendstoLocallyUniformlyOn_poly_mehlerHeine P N scale coeffFn hN
    (Eventually.of_forall fun k ↦ (natDegree_typeIIPoly hαν _ _).le)
    (Eventually.of_forall fun k r _ ↦ by
      rw [coeff_typeIIPoly_normalized hα hαν (nSeq k).1 (nSeq k).2 r]) ?_ ?_
  · intro r
    have hneg : Tendsto (fun k ↦ -(N k : ℝ) / (N k : ℝ)) atTop (𝓝 (-1 : ℝ)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hN (eventually_ge_atTop 1)] with k hk
      have hk1 : 1 ≤ N k := hk
      have hne : (N k : ℝ) ≠ 0 := by exact_mod_cast (by omega : N k ≠ 0)
      field_simp [hne]
    have hpos : Tendsto (fun k ↦ ((nSeq k).2 + α + ν + 1) / (N k : ℝ)) atTop (𝓝 q₂) := by
      have hrew : (fun k ↦ ((nSeq k).2 + α + ν + 1) / (N k : ℝ)) =
          fun k ↦ ((nSeq k).2 : ℝ) / (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ) +
            (α + ν + 1) / (N k : ℝ) := funext fun k ↦ by
        dsimp only [N]; ring
      rw [hrew]
      simpa using hq₂.add ((tendsto_const_nhds (x := α + ν + 1)).div_atTop hN_real)
    have hlim_eq : Hypergeometric.generalizedCoeff ![] ![α + 1, α + ν + 1] (-q₂) r =
        (-1 : ℝ) ^ r * q₂ ^ r / ((r ! : ℝ) *
          ((ascPochhammer ℝ r).eval (α + 1) * (ascPochhammer ℝ r).eval (α + ν + 1))) := by
      rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_zero, Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul,
        show (-q₂) ^ r = (-1 : ℝ) ^ r * q₂ ^ r by rw [neg_eq_neg_one_mul, mul_pow]]
    rw [hlim_eq]
    refine (((ascPochhammer_eval_div_pow_tendsto hN hneg r).mul
      (ascPochhammer_eval_div_pow_tendsto hN hpos r)).div_const ((r ! : ℝ) *
      ((ascPochhammer ℝ r).eval (α + 1) * (ascPochhammer ℝ r).eval (α + ν + 1)))).congr' ?_
    filter_upwards [hN (eventually_ge_atTop 1)] with k _
    dsimp only [coeffFn]
    rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_two, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one,
      show 2 * r = r + r by omega, pow_add]
    ring
  · intro R hR
    let C₀ : ℝ := 2 + |α + ν + 1|
    have hC₀_pos : 0 < C₀ := by positivity
    let u : ℕ → ℝ := fun r ↦ Hypergeometric.generalizedCoeff ![] ![α + 1, α + ν + 1] (C₀ * R) r
    refine ⟨u, summable_generalizedCoeff_of_le (by decide : 0 ≤ 2)
      (ne_zero_0F2_params ha1 hb1) (C₀ * R), ?_, ?_⟩
    · filter_upwards [hN (eventually_ge_atTop 1)] with k hk r hrN
      have hNpos : (0 : ℝ) < (N k : ℝ) := by exact_mod_cast hk
      have hN1 : (1 : ℝ) ≤ (N k : ℝ) := by exact_mod_cast hk
      have hneg_le : |(ascPochhammer ℝ r).eval (-(N k : ℝ)) / (N k : ℝ) ^ r| ≤ 1 := by
        rw [ascPochhammer_eval_eq_prod_range, abs_div, abs_pow, abs_of_pos hNpos,
          show (N k : ℝ) ^ r = ∏ _i ∈ range r, (N k : ℝ) by simp, Finset.abs_prod,
          ← prod_div_distrib]
        refine Finset.prod_le_one₀ (fun _ _ ↦ by positivity) fun i hi ↦ ?_
        have hiN : (i : ℝ) ≤ (N k : ℝ) := by exact_mod_cast (mem_range.mp hi).le.trans hrN
        rw [div_le_one hNpos, abs_le]
        constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i]
      have hpos_le :
          |(ascPochhammer ℝ r).eval ((nSeq k).2 + α + ν + 1) / (N k : ℝ) ^ r| ≤ C₀ ^ r := by
        rw [ascPochhammer_eval_eq_prod_range, abs_div, abs_pow, abs_of_pos hNpos,
          show (N k : ℝ) ^ r = ∏ _i ∈ range r, (N k : ℝ) by simp, Finset.abs_prod,
          ← prod_div_distrib, show C₀ ^ r = ∏ _i ∈ range r, C₀ by simp]
        refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i hi ↦ ?_
        have hiN : (i : ℝ) ≤ (N k : ℝ) := by exact_mod_cast (mem_range.mp hi).le.trans hrN
        have hn2N : ((nSeq k).2 : ℝ) ≤ (N k : ℝ) := by
          exact_mod_cast Nat.le_add_left (nSeq k).2 (nSeq k).1
        rw [div_le_iff₀ hNpos, abs_le]
        have h1 : C₀ * (N k : ℝ) = (N k : ℝ) + (N k : ℝ) + |α + ν + 1| * (N k : ℝ) := by
          dsimp only [C₀]; ring
        constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) i, neg_abs_le (α + ν + 1),
          le_abs_self (α + ν + 1), abs_nonneg (α + ν + 1)]
      have hden : 0 < (r ! : ℝ) *
          ((ascPochhammer ℝ r).eval (α + 1) * (ascPochhammer ℝ r).eval (α + ν + 1)) :=
        mul_pos (by positivity)
          (mul_pos (ascPochhammer_eval_pos_of_pos ha1 r) (ascPochhammer_eval_pos_of_pos hb1 r))
      have hrew : coeffFn k r =
          ((ascPochhammer ℝ r).eval (-(N k : ℝ)) / (N k : ℝ) ^ r) *
            ((ascPochhammer ℝ r).eval ((nSeq k).2 + α + ν + 1) / (N k : ℝ) ^ r) /
            ((r ! : ℝ) * ((ascPochhammer ℝ r).eval (α + 1) *
              (ascPochhammer ℝ r).eval (α + ν + 1))) := by
        dsimp only [coeffFn]
        rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_two, Fin.prod_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one,
          show 2 * r = r + r by omega, pow_add]
        ring
      rw [hrew, abs_div, abs_mul, abs_of_pos hden]
      calc (|(ascPochhammer ℝ r).eval (-(N k : ℝ)) / (N k : ℝ) ^ r| *
              |(ascPochhammer ℝ r).eval ((nSeq k).2 + α + ν + 1) / (N k : ℝ) ^ r| /
              ((r ! : ℝ) * ((ascPochhammer ℝ r).eval (α + 1) *
                (ascPochhammer ℝ r).eval (α + ν + 1)))) * R ^ r
          ≤ (1 * C₀ ^ r /
              ((r ! : ℝ) * ((ascPochhammer ℝ r).eval (α + 1) *
                (ascPochhammer ℝ r).eval (α + ν + 1)))) * R ^ r := by gcongr
        _ = u r := by
            dsimp only [u]; rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_zero,
              Fin.prod_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
              one_mul, mul_pow]; ring
    · intro r z hz
      have hzR : ‖z‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hz
      dsimp only [u]
      rw [Hypergeometric.generalizedCoeff_def, Hypergeometric.generalizedCoeff_def]
      simp only [Fin.prod_univ_zero, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        one_mul, ← ofReal_ascPochhammer_eval]
      simp only [norm_div, norm_pow, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hq₂_nn, Complex.norm_natCast,
        abs_of_pos (ascPochhammer_eval_pos_of_pos ha1 r),
        abs_of_pos (ascPochhammer_eval_pos_of_pos hb1 r)]
      have hqC : q₂ * ‖z‖ ≤ C₀ * R := mul_le_mul
        (hq₂_le.trans (by dsimp only [C₀]; linarith [abs_nonneg (α + ν + 1)]))
        hzR (norm_nonneg z) hC₀_pos.le
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hqC r)
        (mul_nonneg (Nat.cast_nonneg _)
          (mul_nonneg (ascPochhammer_eval_pos_of_pos ha1 r).le
            (ascPochhammer_eval_pos_of_pos hb1 r).le))

end TypeIIMehlerHeine

/-! ### 3. Complex Zero Localization via Hurwitz's Theorem -/

section ZeroLocalization

private lemma mem_Ioi_of_hgSeriesC_0F2_eq_zero_half {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {z : ℂ} (hz : hgSeriesC ![] ![(a : ℂ), (b : ℂ)] (-(((1 / 2 : ℝ) : ℂ) * z)) = 0) :
    z.im = 0 ∧ 0 < z.re := by
  let α : ℝ := a - 1
  let ν : ℝ := b - a
  have hα : -1 < α := by dsimp only [α]; linarith
  have hαν : -1 < α + ν := by dsimp only [α, ν]; linarith
  let nSeq : ℕ → ℕ × ℕ := fun k ↦ (k + 1, k + 1)
  have hN_eq : ∀ k, (nSeq k).1 + (nSeq k).2 = 2 * k + 2 := fun k ↦ by dsimp [nSeq]; omega
  have hN : Tendsto (fun k ↦ (nSeq k).1 + (nSeq k).2) atTop atTop := by
    simp_rw [hN_eq]
    exact tendsto_atTop_atTop.mpr fun m ↦ ⟨m, fun k hk ↦ by omega⟩
  have hq₂ : Tendsto (fun k ↦ ((nSeq k).2 : ℝ) / (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ))
      atTop (𝓝 (1 / 2 : ℝ)) := by
    have hconst : (fun k : ℕ ↦ ((nSeq k).2 : ℝ) / (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ)) =
        fun _ ↦ (1 / 2 : ℝ) := funext fun k ↦ by
      dsimp only [nSeq]; push_cast
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hk1]; ring
    rw [hconst]; exact tendsto_const_nhds
  have hconv := tendstoLocallyUniformlyOn_typeIIPoly_mehlerHeine hα hαν nSeq hN hq₂
  have ha_eq : α + 1 = a := by dsimp only [α]; ring
  have hb_eq : α + ν + 1 = b := by dsimp only [α, ν]; ring
  simp_rw [ha_eq, hb_eq] at hconv
  let Ω : Set ℂ := {w : ℂ | w.re < 0 ∨ w.im ≠ 0}
  have hΩ_open : IsOpen Ω :=
    (isOpen_lt Complex.continuous_re continuous_const).union
      (isOpen_ne_fun Complex.continuous_im continuous_const)
  have hΩ_conn : IsPreconnected Ω := by
    have hpre : IsPreconnected (({w : ℂ | w.re < 0} ∪ {w : ℂ | 0 < w.im}) ∪ {w : ℂ | w.im < 0}) :=
      ((convex_halfSpace_re_lt 0).isPreconnected.union' ⟨-1 + Complex.I, by simp⟩
        (convex_halfSpace_im_gt 0).isPreconnected).union'
        ⟨-1 - Complex.I, Or.inl (by simp), by simp⟩
        (convex_halfSpace_im_lt 0).isPreconnected
    have heq : Ω = ({w : ℂ | w.re < 0} ∪ {w : ℂ | 0 < w.im}) ∪ {w : ℂ | w.im < 0} := by
      ext w; simp only [Ω, Set.mem_ofPred_eq, Set.mem_union]
      constructor
      · rintro (h | h)
        · exact Or.inl (Or.inl h)
        · rcases lt_trichotomy w.im 0 with hlt | heq0 | hgt
          · exact Or.inr hlt
          · exact absurd heq0 h
          · exact Or.inl (Or.inr hgt)
      · rintro ((h | h) | h)
        · exact Or.inl h
        · exact Or.inr h.ne'
        · exact Or.inr h.ne
    exact heq ▸ hpre
  let F : ℕ → ℂ → ℂ := fun k w ↦
    ((((nSeq k).1 + (nSeq k).2)! : ℝ) /
      ((ascPochhammer ℝ ((nSeq k).1 + (nSeq k).2)).eval a *
        (ascPochhammer ℝ (nSeq k).2).eval b) : ℂ) *
    ((typeIIPoly α ν (nSeq k).1 (nSeq k).2).map Complex.ofRealHom).eval
      (w / ((((nSeq k).1 + (nSeq k).2 : ℕ) : ℂ) ^ 2))
  let g : ℂ → ℂ := fun w ↦ hgSeriesC ![] ![(a : ℂ), (b : ℂ)] (-(((1 / 2 : ℝ) : ℂ) * w))
  have hF_diff : ∀ᶠ k in atTop, DifferentiableOn ℂ (F k) Ω :=
    Eventually.of_forall fun k ↦
      (analyticOnNhd_const.mul
        ((AnalyticOnNhd.eval_polynomial
          ((typeIIPoly α ν (nSeq k).1 (nSeq k).2).map Complex.ofRealHom)).comp
          (analyticOnNhd_id.div_const) fun _ _ ↦ mem_univ _)).differentiableOn.mono
        (subset_univ _)
  have hF_ne : ∃ᶠ k in atTop, ∀ w ∈ Ω, F k w ≠ 0 := by
    refine Frequently.of_forall fun k w hw hFw ↦ ?_
    have hNpos : (0 : ℝ) < (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ) := by rw [hN_eq]; positivity
    have hc_ne : ((((nSeq k).1 + (nSeq k).2)! : ℝ) /
        ((ascPochhammer ℝ ((nSeq k).1 + (nSeq k).2)).eval a *
          (ascPochhammer ℝ (nSeq k).2).eval b) : ℂ) ≠ 0 := by
      exact_mod_cast (div_pos (by positivity)
        (mul_pos (ascPochhammer_eval_pos_of_pos ha _) (ascPochhammer_eval_pos_of_pos hb _))).ne'
    have hmem : w / ((((nSeq k).1 + (nSeq k).2 : ℕ) : ℂ) ^ 2) ∈
        ((typeIIPoly α ν (nSeq k).1 (nSeq k).2).map Complex.ofRealHom).roots :=
      (mem_roots (map_ne_zero (typeIIPoly_ne_zero hαν _ _))).mpr
        ((mul_eq_zero.mp hFw).resolve_left hc_ne)
    rw [(splits_typeIIPoly hα hαν (nSeq k).1 (nSeq k).2).roots_map Complex.ofRealHom,
      Multiset.mem_map] at hmem
    obtain ⟨r, hr_mem, hr_eq⟩ := hmem
    have hr_pos : 0 < r := pos_of_mem_roots_typeIIPoly hα hαν _ _ hr_mem
    have hN2pos : (0 : ℝ) < ((((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ) ^ 2) := sq_pos_of_pos hNpos
    have hw_eq : w = (((((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ) ^ 2 * r : ℝ) : ℂ) := by
      have hdiv : w / (((((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) = (r : ℂ) := by
        simpa [Complex.ofReal_pow, Complex.ofReal_natCast] using hr_eq.symm
      rw [div_eq_iff (by exact_mod_cast hN2pos.ne')] at hdiv
      rw [Complex.ofReal_mul, hdiv, mul_comm]
    rcases hw with hre | him
    · rw [hw_eq, Complex.ofReal_re] at hre; linarith [mul_pos hN2pos hr_pos]
    · rw [hw_eq, Complex.ofReal_im] at him; exact him rfl
  have hhur := TauCeti.hurwitz hΩ_open hΩ_conn hF_diff (hconv.mono (subset_univ _)) hF_ne
  have hg_neg1 : g (-1) ≠ 0 := by
    have hreal : (1 : ℝ) ≤ hgSeries ![] ![a, b] (-((1 / 2 : ℝ) * (-1))) :=
      hgSeries_0F2_pos_of_nonpos ha hb (by norm_num) (by norm_num)
    have hcast : g (-1) = ((hgSeries ![] ![a, b] (-((1 / 2 : ℝ) * (-1))) : ℝ) : ℂ) := by
      dsimp only [g]; rw [hgSeries_0F2_ofReal]; push_cast; rfl
    rw [hcast]; exact_mod_cast (lt_of_lt_of_le one_pos hreal).ne'
  have hg_ne_Ω : ∀ w ∈ Ω, g w ≠ 0 :=
    hhur.resolve_right fun h0 ↦ hg_neg1 (h0 (-1) (Or.inl (by simp)))
  have hz_not_mem : z ∉ Ω := fun hzΩ ↦ hg_ne_Ω z hzΩ hz
  simp only [Ω, Set.mem_ofPred_eq, not_or, not_lt, not_ne_iff] at hz_not_mem
  have hz0 : z ≠ 0 := by
    rintro rfl; rw [mul_zero, neg_zero, hgSeriesC_zero] at hz; exact one_ne_zero hz
  exact ⟨hz_not_mem.2,
    lt_of_le_of_ne hz_not_mem.1 fun hre0 ↦ hz0 (Complex.ext hre0.symm hz_not_mem.2)⟩

/-- Every complex zero of `z ↦ {}_0F_2(-; a, b; -c z)` with `a, b, c > 0` lies in `(0, ∞)`. -/
theorem mem_Ioi_of_hgSeriesC_0F2_eq_zero {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {z : ℂ} (hz : hgSeriesC ![] ![(a : ℂ), (b : ℂ)] (-((c : ℂ) * z)) = 0) :
    z.im = 0 ∧ 0 < z.re := by
  have hscaled : hgSeriesC ![] ![(a : ℂ), (b : ℂ)]
      (-(((1 / 2 : ℝ) : ℂ) * (((2 * c : ℝ) : ℂ) * z))) = 0 := by
    convert hz using 2; push_cast; ring
  have hw := mem_Ioi_of_hgSeriesC_0F2_eq_zero_half ha hb hscaled
  have h2c : (0 : ℝ) < 2 * c := by positivity
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    Complex.mul_re, sub_zero] at hw
  exact ⟨(mul_eq_zero.mp hw.1).resolve_left h2c.ne', pos_of_mul_pos_right hw.2 h2c.le⟩

end ZeroLocalization

end Papers.arxiv_2211_04858

end
