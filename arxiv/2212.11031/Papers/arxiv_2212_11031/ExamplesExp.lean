module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dennis Nieman, Botond Szabo, Harry van
   Zanten, "Uncertainty quantification for sparse spectral variational approximations in
   Gaussian process regression", arXiv:2212.11031, https://arxiv.org/abs/2212.11031. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_11031.Contraction
public import Papers.arxiv_2212_11031.Coverage
public import Papers.arxiv_2212_11031.Defs
public import Papers.arxiv_2212_11031.LowerBound

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Algebra.Order.Field

/-!
# Exponentially Decaying Eigenvalues

Formalizes Section 5.2 (Corollaries `c:expcontr` and `c:expuq`, eqs. `e:expdecay`, `e:rescaling`)
and Appendices B.3–B.4 (`sec:proof:expcontr`, `sec:proof:expuq`, eqs. `e:fdexp`, `eq:exp:B_n1`,
`eq:exp:B_n2`, `e:fdvarexp`, `e:expintbound`, `eq:exp:W_n`) of Nieman, Szabo, and van Zanten
(`arXiv:2212.11031`):

- **Incomplete Gamma tail integral and stretched-exponential tail sums**: exact evaluation
  `integral_Ioi_pow_mul_exp_neg` via an explicit telescoping antiderivative, and two-sided
  asymptotic bounds `exp_rpow_tail_asymp` for $\sum_{j \ge N} \exp(-\tau (j + 1)^{1/d})$.
- **Rescaled exponential spectrum rates**: for $\tau_n = n^{-1/(d+2\alpha)} \log n$
  (`expRescaling`) and $\lambda_{n,j} \asymp \exp(-\tau_n (j + 1)^{1/d})$, sharp bounds on
  `biasTerm` (`exp_biasTerm_le`), `spreadTerm` (`exp_spreadTerm_le_of_ge`,
  `exp_spreadTerm_ge_of_ge`, `exp_spreadTerm_ge_of_lt`), and `varTerm` (`exp_varTerm_le`).
- **Exponential posterior contraction (`c:expcontr`)**: minimax-optimal posterior contraction
  when $m_n \ge n^{d/(d+2\alpha)}$ (`corollary_expcontr_upper`), and suboptimal lower bound when
  $\beta = \alpha$ and $m_n \asymp n^r$ with $r < d/(d+2\alpha)$ (`corollary_expcontr_lower`).
- **Exponential uncertainty quantification (`c:expuq`)**: frequentist coverage across all three
  regimes — inflated credible balls for $\beta \ge \alpha$ and $r \ge d/(d+2\alpha)$
  (`corollary_expuq_part1`), uninflated coverage for any bounded $f_0 \in L^2(\mathcal{X}, \mu)$
  when $r < d/(d+2\alpha)$ (`corollary_expuq_part2`), zero coverage under oversmoothing
  $\beta < \alpha$ with $m_n \ge n^{d/(d+2\alpha)}$ (`corollary_expuq_part3`), and radius bound
  (`corollary_expuq_radius`).

## Main declarations

- `Papers.arxiv_2212_11031.expRescaling`, `expRescaling_def`
- `Papers.arxiv_2212_11031.integral_Ioi_pow_mul_exp_neg`, `exp_rpow_tail_asymp`
- `Papers.arxiv_2212_11031.exp_biasTerm_le`, `exp_spreadTerm_le_of_ge`,
  `exp_spreadTerm_ge_of_ge`, `exp_spreadTerm_ge_of_lt`, `exp_varTerm_le`
- `Papers.arxiv_2212_11031.corollary_expcontr_upper`, `corollary_expcontr_lower`
- `Papers.arxiv_2212_11031.corollary_expuq_part1`, `corollary_expuq_part2`,
  `corollary_expuq_part3`, `corollary_expuq_radius`

## Source correspondence

- Section 5.2 (Corollaries `c:expcontr`, `c:expuq`; eqs. `e:expdecay`, `e:rescaling`) and
  Appendices B.3–B.4 (`sec:proof:expcontr`, `sec:proof:expuq`; eqs. `e:fdexp`, `eq:exp:B_n1`,
  `eq:exp:B_n2`, `e:fdvarexp`, `e:expintbound`, `eq:exp:W_n`) in `variationalUQ.tex`
  (`arXiv:2212.11031`).
-/

public section

namespace Papers.arxiv_2212_11031

open MeasureTheory ProbabilityTheory InnerProductSpace Filter
open scoped InnerProductSpace BigOperators ENNReal NNReal Topology

section IncompleteGammaAndExpTail

private noncomputable def expGammaPoly (k : ℕ) (τ u : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (k + 1),
    ((Nat.factorial k / Nat.factorial (k - i) : ℕ) : ℝ) * u ^ (k - i) / τ ^ (i + 1)

private lemma expGammaPoly_coeff (k i : ℕ) :
    ((Nat.factorial k / Nat.factorial (k - i) : ℕ) : ℝ) =
      (Nat.factorial k : ℝ) / (Nat.factorial (k - i) : ℝ) :=
  Nat.cast_div (Nat.factorial_dvd_factorial (Nat.sub_le k i))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

private lemma hasDerivAt_neg_expGammaPoly_mul_exp (k : ℕ) {τ : ℝ} (hτ : 0 < τ) (u : ℝ) :
    HasDerivAt (fun t ↦ -expGammaPoly k τ t * Real.exp (-τ * t))
      (u ^ k * Real.exp (-τ * u)) u := by
  let S : ℝ := ∑ i ∈ Finset.range (k + 1),
    ((Nat.factorial k / Nat.factorial (k - i) : ℕ) : ℝ) *
      ((k - i : ℕ) * u ^ (k - i - 1)) / τ ^ (i + 1)
  have hP : HasDerivAt (fun t ↦ expGammaPoly k τ t) S u :=
    HasDerivAt.fun_sum fun i _ ↦ ((hasDerivAt_pow (k - i) u).const_mul _).div_const _
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-τ * t)) (Real.exp (-τ * u) * -τ) u := by
    simpa [mul_comm] using ((hasDerivAt_id u).const_mul (-τ)).exp
  have htele : S - τ * expGammaPoly k τ u = -(u ^ k) := by
    dsimp only [S]
    rw [Finset.sum_range_succ, Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero, zero_div, add_zero,
      expGammaPoly, Finset.mul_sum, Finset.sum_range_succ']
    have h0 : τ * (((Nat.factorial k / Nat.factorial (k - 0) : ℕ) : ℝ) * u ^ (k - 0) /
        τ ^ (0 + 1)) = u ^ k := by
      rw [Nat.sub_zero, Nat.div_self (Nat.factorial_pos k), Nat.cast_one, one_mul, pow_one]
      field_simp [hτ.ne']
    have hmatch :
        ∑ i ∈ Finset.range k,
          ((Nat.factorial k / Nat.factorial (k - i) : ℕ) : ℝ) *
            ((k - i : ℕ) * u ^ (k - i - 1)) / τ ^ (i + 1) =
        ∑ i ∈ Finset.range k,
          τ * (((Nat.factorial k / Nat.factorial (k - (i + 1)) : ℕ) : ℝ) *
            u ^ (k - (i + 1)) / τ ^ (i + 1 + 1)) :=
      Finset.sum_congr rfl fun i hi ↦ by
        have hik : i < k := Finset.mem_range.mp hi
        rw [expGammaPoly_coeff k i, expGammaPoly_coeff k (i + 1)]
        have hsucc : k - i = (k - (i + 1)) + 1 := by omega
        have hfac : (Nat.factorial (k - i) : ℝ) =
            ((k - i : ℕ) : ℝ) * (Nat.factorial (k - (i + 1)) : ℝ) := by
          rw [hsucc, Nat.factorial_succ, Nat.cast_mul, ← hsucc]
        have hki_ne : ((k - i : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hfac_ne : (Nat.factorial (k - (i + 1)) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        rw [hfac, show k - i - 1 = k - (i + 1) by omega, pow_succ]
        field_simp [hτ.ne', hki_ne, hfac_ne]; ring
    rw [h0, hmatch]; ring
  have hprod := hP.fun_neg.fun_mul hexp
  have hderiv_eq :
      (-S) * Real.exp (-τ * u) + (-expGammaPoly k τ u) * (Real.exp (-τ * u) * -τ) =
        u ^ k * Real.exp (-τ * u) := by
    linear_combination -Real.exp (-τ * u) * htele
  rwa [hderiv_eq] at hprod

private lemma tendsto_neg_expGammaPoly_mul_exp (k : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun u : ℝ ↦ -expGammaPoly k τ u * Real.exp (-τ * u)) atTop (𝓝 0) := by
  have hterm : ∀ i : ℕ, Tendsto (fun u : ℝ ↦
      (((Nat.factorial k / Nat.factorial (k - i) : ℕ) : ℝ) *
        u ^ (k - i) / τ ^ (i + 1)) * Real.exp (-τ * u)) atTop (𝓝 0) := fun i ↦ by
    have hpow : Tendsto (fun u : ℝ ↦ u ^ (k - i) * Real.exp (-τ * u)) atTop (𝓝 0) := by
      have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (k - i)).comp
        (Tendsto.const_mul_atTop hτ tendsto_id)
      simpa only [mul_zero] using (h1.const_mul (τ ^ (k - i))⁻¹).congr fun u ↦ by
        dsimp only [Function.comp_apply, id_eq]
        rw [mul_pow, ← mul_assoc, inv_mul_cancel_left₀ (pow_ne_zero _ hτ.ne'), neg_mul]
    simpa only [mul_zero] using (hpow.const_mul
      (((Nat.factorial k / Nat.factorial (k - i) : ℕ) : ℝ) / τ ^ (i + 1))).congr fun _ ↦ by ring
  have hsum : ∀ s : Finset ℕ, Tendsto (fun u : ℝ ↦ ∑ i ∈ s,
      (((Nat.factorial k / Nat.factorial (k - i) : ℕ) : ℝ) *
        u ^ (k - i) / τ ^ (i + 1)) * Real.exp (-τ * u)) atTop (𝓝 0) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s has ih => simpa [Finset.sum_insert has] using (hterm a).add ih
  simpa only [neg_zero] using (hsum (Finset.range (k + 1))).neg.congr fun _ ↦ by
    simp only [expGammaPoly, Finset.sum_mul, neg_mul]

/-- **Exact incomplete Gamma tail integral** (`e:expintbound`, Appendix B.3): for every `k : ℕ`,
`τ > 0`, and `b ≥ 0`,
$\int_b^\infty u^k e^{-\tau u}\,du =
\left(\sum_{i=0}^k \frac{k!}{(k-i)!} \frac{b^{k-i}}{\tau^{i+1}}\right) e^{-\tau b}$. -/
theorem integral_Ioi_pow_mul_exp_neg (k : ℕ) {τ b : ℝ} (hτ : 0 < τ) (hb : 0 ≤ b) :
    ∫ u in Set.Ioi b, u ^ k * Real.exp (-τ * u) =
      (∑ i ∈ Finset.range (k + 1),
        ((Nat.factorial k / Nat.factorial (k - i) : ℕ) : ℝ) * b ^ (k - i) / τ ^ (i + 1)) *
        Real.exp (-τ * b) := by
  simpa only [zero_sub, neg_mul, neg_neg, expGammaPoly] using
    integral_Ioi_of_hasDerivAt_of_nonneg'
      (fun u _ ↦ hasDerivAt_neg_expGammaPoly_mul_exp k hτ u)
      (fun u hu ↦ mul_nonneg (pow_nonneg (hb.trans (le_of_lt hu)) k) (Real.exp_pos _).le)
      (tendsto_neg_expGammaPoly_mul_exp k hτ)

private lemma expGammaPoly_ge (k : ℕ) {τ : ℝ} (hτ : 0 < τ) {b : ℝ} (hb : 0 ≤ b) :
    (Nat.factorial k : ℝ) * τ ^ (-(k + 1 : ℝ)) ≤ expGammaPoly k τ b := by
  refine le_trans ?_ (Finset.single_le_sum (s := Finset.range (k + 1))
    (f := fun i ↦ ((Nat.factorial k / Nat.factorial (k - i) : ℕ) : ℝ) * b ^ (k - i) / τ ^ (i + 1))
    (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self k)))
  rw [Nat.sub_self, Nat.factorial_zero, Nat.div_one, pow_zero, mul_one, Real.rpow_neg hτ.le,
    show (k + 1 : ℝ) = ((k + 1 : ℕ) : ℝ) by norm_cast, Real.rpow_natCast, div_eq_mul_inv]

private lemma expGammaPoly_le (k : ℕ) {τ : ℝ} (hτ : 0 < τ) {b : ℝ} (hb : 0 ≤ b) :
    expGammaPoly k τ b ≤
      ((k + 1 : ℝ) * (Nat.factorial k : ℝ)) * max (b ^ k / τ) (τ ^ (-(k + 1 : ℝ))) := by
  refine (Finset.sum_le_sum (g := fun _ ↦
      (Nat.factorial k : ℝ) * max (b ^ k / τ) (τ ^ (-(k + 1 : ℝ)))) fun i hi ↦ ?_).trans_eq <| by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]; ring
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hcoeff : ((Nat.factorial k / Nat.factorial (k - i) : ℕ) : ℝ) ≤ (Nat.factorial k : ℝ) := by
    exact_mod_cast Nat.div_le_self (Nat.factorial k) (Nat.factorial (k - i))
  have hpow : b ^ (k - i) / τ ^ (i + 1) ≤ max (b ^ k / τ) (τ ^ (-(k + 1 : ℝ))) := by
    rw [show b ^ (k - i) / τ ^ (i + 1) = (b * τ) ^ (k - i) / τ ^ (k + 1) by
      rw [mul_pow, show k + 1 = (i + 1) + (k - i) by omega, pow_add]; field_simp [hτ.ne']; ring]
    rcases le_total (b * τ) 1 with hle1 | hge1
    · refine le_trans ?_ (le_max_right _ _)
      rw [Real.rpow_neg hτ.le, show (k + 1 : ℝ) = ((k + 1 : ℕ) : ℝ) by norm_cast,
        Real.rpow_natCast, ← one_div]
      exact div_le_div_of_nonneg_right (pow_le_one₀ (by positivity) hle1) (by positivity)
    · refine (div_le_div_of_nonneg_right (pow_le_pow_right₀ hge1 (Nat.sub_le k i))
        (by positivity)).trans <| (by rw [mul_pow, pow_succ]; field_simp [hτ.ne'] :
          (b * τ) ^ k / τ ^ (k + 1) = b ^ k / τ) ▸ le_max_left _ _
  rw [mul_div_assoc]; exact mul_le_mul hcoeff hpow (by positivity) (Nat.cast_nonneg _)

private lemma integrableOn_and_integral_Ioi_exp_neg_rpow {d : ℕ} (hd : 0 < d) {τ a : ℝ}
    (hτ : 0 < τ) (ha : 0 ≤ a) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-τ * x ^ (1 / (d : ℝ)))) (Set.Ioi a) ∧
      ∫ x in Set.Ioi a, Real.exp (-τ * x ^ (1 / (d : ℝ))) =
        (d : ℝ) * expGammaPoly (d - 1) τ (a ^ (1 / (d : ℝ))) *
          Real.exp (-τ * a ^ (1 / (d : ℝ))) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let G : ℝ → ℝ := fun t ↦
    -(d : ℝ) * expGammaPoly (d - 1) τ (t ^ (1 / (d : ℝ))) * Real.exp (-τ * t ^ (1 / (d : ℝ)))
  have hG_cont : Continuous G := by
    have hrpow : Continuous (fun t : ℝ ↦ t ^ (1 / (d : ℝ))) :=
      Real.continuous_rpow_const (by positivity)
    have hpoly : Continuous (fun u : ℝ ↦ expGammaPoly (d - 1) τ u) := by
      unfold expGammaPoly; fun_prop
    exact (continuous_const.mul (hpoly.comp hrpow)).mul
      (Real.continuous_exp.comp (continuous_const.mul hrpow))
  have hderiv : ∀ x ∈ Set.Ioi a, HasDerivAt G (Real.exp (-τ * x ^ (1 / (d : ℝ)))) x :=
    fun x hx ↦ by
      have hx0 : 0 < x := lt_of_le_of_lt ha hx
      have hcomp := ((hasDerivAt_neg_expGammaPoly_mul_exp (d - 1) hτ
        (x ^ (1 / (d : ℝ)))).comp x (Real.hasDerivAt_rpow_const (Or.inl hx0.ne'))).const_mul (d : ℝ)
      rw [show (fun y : ℝ ↦ (d : ℝ) * ((fun t ↦ -expGammaPoly (d - 1) τ t *
          Real.exp (-τ * t)) ∘ fun t : ℝ ↦ t ^ (1 / (d : ℝ))) y) = G from
        funext fun t ↦ by simp only [Function.comp_apply, G]; ring] at hcomp
      have hpow_eq : (x ^ (1 / (d : ℝ))) ^ (d - 1) * x ^ (1 / (d : ℝ) - 1) = 1 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le, ← Real.rpow_add hx0,
          show 1 / (d : ℝ) * ((d - 1 : ℕ) : ℝ) + (1 / (d : ℝ) - 1) = 0 by
            rw [Nat.cast_sub hd, Nat.cast_one]; field_simp [hd_pos.ne']; ring, Real.rpow_zero]
      have hd_eq : (d : ℝ) * ((x ^ (1 / (d : ℝ))) ^ (d - 1) * Real.exp (-τ * x ^ (1 / (d : ℝ))) *
          (1 / (d : ℝ) * x ^ (1 / (d : ℝ) - 1))) = Real.exp (-τ * x ^ (1 / (d : ℝ))) := by
        calc _ = ((d : ℝ) * (1 / (d : ℝ))) *
              ((x ^ (1 / (d : ℝ))) ^ (d - 1) * x ^ (1 / (d : ℝ) - 1)) *
              Real.exp (-τ * x ^ (1 / (d : ℝ))) := by ring
          _ = _ := by rw [hpow_eq, mul_one_div_cancel hd_pos.ne', one_mul, one_mul]
      rwa [hd_eq] at hcomp
  have hlim : Tendsto G atTop (𝓝 0) := by
    simpa only [mul_zero] using (((tendsto_neg_expGammaPoly_mul_exp (d - 1) hτ).comp
      (tendsto_rpow_atTop (one_div_pos.mpr hd_pos))).const_mul (d : ℝ)).congr
        fun t ↦ by simp only [Function.comp_apply, G]; ring
  have hnn : ∀ x ∈ Set.Ioi a, 0 ≤ Real.exp (-τ * x ^ (1 / (d : ℝ))) := fun _ _ ↦ (Real.exp_pos _).le
  refine ⟨integrableOn_Ioi_deriv_of_nonneg (hG_cont.continuousAt (x := a)).continuousWithinAt
    hderiv hnn hlim, ?_⟩
  simpa only [G, zero_sub, neg_mul, neg_neg] using
    integral_Ioi_of_hasDerivAt_of_nonneg (hG_cont.continuousAt (x := a)).continuousWithinAt
      hderiv hnn hlim

private lemma iUnion_Ioc_add_nat_eq_Ioi (a : ℝ) :
    (⋃ k : ℕ, Set.Ioc (a + (k : ℝ)) (a + (k : ℝ) + 1)) = Set.Ioi a := by
  ext x; simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_Ioi]
  refine ⟨fun ⟨k, hk1, _⟩ ↦ by linarith [Nat.cast_nonneg (α := ℝ) k], fun hx ↦ ?_⟩
  let m := Nat.ceil (x - a)
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (sub_pos.mpr hx)).ne'
  refine ⟨m - 1, ?_, ?_⟩
  · by_contra hge; push Not at hge
    have : m ≤ m - 1 := Nat.ceil_le.mpr (by linarith); omega
  · have hcast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by rw [Nat.cast_sub hm1, Nat.cast_one]; ring
    linarith [Nat.le_ceil (x - a)]

private lemma exp_rpow_tail_integral_bounds {d : ℕ} (hd : 0 < d) {τ : ℝ} (hτ : 0 < τ) (N : ℕ) :
    Summable (fun k : ℕ ↦ Real.exp (-τ * (((N + k : ℕ) + 1 : ℝ) ^ (1 / (d : ℝ))))) ∧
      ∫ x in Set.Ioi ((N : ℝ) + 1), Real.exp (-τ * x ^ (1 / (d : ℝ))) ≤
        (∑' j : ℕ, if N ≤ j then Real.exp (-τ * ((j + 1 : ℝ) ^ (1 / (d : ℝ)))) else 0) ∧
      (∑' j : ℕ, if N ≤ j then Real.exp (-τ * ((j + 1 : ℝ) ^ (1 / (d : ℝ)))) else 0) ≤
        ∫ x in Set.Ioi (N : ℝ), Real.exp (-τ * x ^ (1 / (d : ℝ))) := by
  let f : ℝ → ℝ := fun x ↦ Real.exp (-τ * x ^ (1 / (d : ℝ)))
  have hf_anti : ∀ x y : ℝ, 0 ≤ x → x ≤ y → f y ≤ f x := fun x y hx hxy ↦
    Real.exp_le_exp.mpr (by nlinarith [Real.rpow_le_rpow hx hxy (by positivity :
      (0 : ℝ) ≤ 1 / (d : ℝ))])
  have hdisj : ∀ a : ℝ,
      Pairwise (Function.onFun Disjoint fun k : ℕ ↦ Set.Ioc (a + (k : ℝ)) (a + (k : ℝ) + 1)) :=
    fun a i j hij ↦ by
      rw [Function.onFun, Set.disjoint_left]; intro x hxi hxj
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        linarith [hxi.2, hxj.1]
      · have : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        linarith [hxj.2, hxi.1]
  have hint_N := (integrableOn_and_integral_Ioi_exp_neg_rpow hd hτ (Nat.cast_nonneg N)).1
  have hint_N1 := (integrableOn_and_integral_Ioi_exp_neg_rpow hd hτ
    (by positivity : (0 : ℝ) ≤ (N : ℝ) + 1)).1
  have hsum_N := hasSum_integral_iUnion (μ := volume) (f := f)
    (s := fun k : ℕ ↦ Set.Ioc ((N : ℝ) + (k : ℝ)) ((N : ℝ) + (k : ℝ) + 1))
    (fun _ ↦ measurableSet_Ioc) (hdisj (N : ℝ)) (by rwa [iUnion_Ioc_add_nat_eq_Ioi])
  have hsum_N1 := hasSum_integral_iUnion (μ := volume) (f := f)
    (s := fun k : ℕ ↦ Set.Ioc ((N : ℝ) + 1 + (k : ℝ)) ((N : ℝ) + 1 + (k : ℝ) + 1))
    (fun _ ↦ measurableSet_Ioc) (hdisj ((N : ℝ) + 1)) (by rwa [iUnion_Ioc_add_nat_eq_Ioi])
  rw [iUnion_Ioc_add_nat_eq_Ioi] at hsum_N hsum_N1
  have hvol : ∀ a : ℝ, (volume (Set.Ioc a (a + 1))).toReal = 1 := fun a ↦ by
    rw [Real.volume_Ioc, show a + 1 - a = 1 by ring, ENNReal.toReal_ofReal zero_le_one]
  have hle_k : ∀ k : ℕ, f (((N + k : ℕ) : ℝ) + 1) ≤
      ∫ x in Set.Ioc ((N : ℝ) + (k : ℝ)) ((N : ℝ) + (k : ℝ) + 1), f x := fun k ↦ by
    simpa only [setIntegral_const, smul_eq_mul, Measure.real_def, hvol, one_mul] using
      setIntegral_mono_on (s := Set.Ioc ((N : ℝ) + (k : ℝ)) ((N : ℝ) + (k : ℝ) + 1))
        (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (hint_N.mono_set fun x hx ↦ show (N : ℝ) < x by linarith [hx.1, Nat.cast_nonneg (α := ℝ) k])
        measurableSet_Ioc fun x hx ↦ hf_anti x (((N + k : ℕ) : ℝ) + 1)
          (by linarith [hx.1, Nat.cast_nonneg (α := ℝ) N, Nat.cast_nonneg (α := ℝ) k])
          (by push_cast; exact hx.2)
  have hge_k : ∀ k : ℕ,
      ∫ x in Set.Ioc ((N : ℝ) + 1 + (k : ℝ)) ((N : ℝ) + 1 + (k : ℝ) + 1), f x ≤
        f (((N + k : ℕ) : ℝ) + 1) := fun k ↦ by
    simpa only [setIntegral_const, smul_eq_mul, Measure.real_def, hvol, one_mul] using
      setIntegral_mono_on (s := Set.Ioc ((N : ℝ) + 1 + (k : ℝ)) ((N : ℝ) + 1 + (k : ℝ) + 1))
        (hint_N1.mono_set fun x hx ↦
          show (N : ℝ) + 1 < x by linarith [hx.1, Nat.cast_nonneg (α := ℝ) k])
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun x hx ↦
          hf_anti (((N + k : ℕ) : ℝ) + 1) x (by positivity) (by push_cast; linarith [hx.1])
  have hsumm : Summable fun k : ℕ ↦ f (((N + k : ℕ) : ℝ) + 1) :=
    Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) hle_k hsum_N.summable
  have htsum_eq :
      (∑' j : ℕ, if N ≤ j then f ((j : ℝ) + 1) else 0) =
        ∑' k : ℕ, f (((N + k : ℕ) : ℝ) + 1) := by
    have hsumm_ite : Summable fun j : ℕ ↦ if N ≤ j then f ((j : ℝ) + 1) else 0 :=
      (summable_nat_add_iff N).mp <| hsumm.congr fun k ↦ by
        rw [ite_eq_left (by omega : N ≤ k + N), Nat.add_comm]
    rw [← hsumm_ite.sum_add_tsum_nat_add N,
      Finset.sum_eq_zero fun j hj ↦ ite_eq_right (not_le.mpr (Finset.mem_range.mp hj)), zero_add]
    exact tsum_congr fun k ↦ by rw [ite_eq_left (by omega : N ≤ k + N), Nat.add_comm]
  exact ⟨hsumm,
    by rw [htsum_eq, ← hsum_N1.tsum_eq]; exact hsum_N1.summable.tsum_le_tsum hge_k hsumm,
    by rw [htsum_eq, ← hsum_N.tsum_eq]; exact hsumm.tsum_le_tsum hle_k hsum_N.summable⟩

private lemma summable_exp_neg_rpow {d : ℕ} (hd : 0 < d) {τ : ℝ} (hτ : 0 < τ) :
    Summable fun j : ℕ ↦ Real.exp (-τ * ((j + 1 : ℝ) ^ (1 / (d : ℝ)))) := by
  simpa using (exp_rpow_tail_integral_bounds hd hτ 0).1

/-- **Two-sided stretched-exponential tail sum bound** (eqs. `e:fdvarexp`, `e:expintbound`):
for `0 < d`, `0 < τ`, and any `N : ℕ`,
$$d (d-1)! \, \tau^{-d} e^{-\tau (N+1)^{1/d}} \le
\sum_{j \ge N} e^{-\tau (j+1)^{1/d}} \le
d^2 (d-1)! \max\bigl(N^{(d-1)/d} \tau^{-1}, \tau^{-d}\bigr) e^{-\tau N^{1/d}}.$$ -/
theorem exp_rpow_tail_asymp {d : ℕ} (hd : 0 < d) {τ : ℝ} (hτ : 0 < τ) (N : ℕ) :
    (d : ℝ) * (Nat.factorial (d - 1) : ℝ) * τ ^ (-(d : ℝ)) *
        Real.exp (-τ * ((N : ℝ) + 1) ^ (1 / (d : ℝ))) ≤
      (∑' j : ℕ, if N ≤ j then Real.exp (-τ * ((j + 1 : ℝ) ^ (1 / (d : ℝ)))) else 0) ∧
    (∑' j : ℕ, if N ≤ j then Real.exp (-τ * ((j + 1 : ℝ) ^ (1 / (d : ℝ)))) else 0) ≤
      ((d : ℝ) ^ 2 * (Nat.factorial (d - 1) : ℝ)) *
        max (((N : ℝ) ^ (1 / (d : ℝ))) ^ (d - 1) / τ) (τ ^ (-(d : ℝ))) *
        Real.exp (-τ * (N : ℝ) ^ (1 / (d : ℝ))) := by
  obtain ⟨_, hlo_int, hhi_int⟩ := exp_rpow_tail_integral_bounds hd hτ N
  have hd_cast : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by rw [Nat.cast_sub hd, Nat.cast_one]; ring
  constructor
  · rw [(integrableOn_and_integral_Ioi_exp_neg_rpow hd hτ
      (by positivity : (0 : ℝ) ≤ (N : ℝ) + 1)).2] at hlo_int
    have hpoly := hd_cast ▸ expGammaPoly_ge (d - 1) hτ
      (b := ((N : ℝ) + 1) ^ (1 / (d : ℝ))) (Real.rpow_nonneg (by positivity) _)
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpoly (Nat.cast_nonneg d))
      (Real.exp_pos (-τ * ((N : ℝ) + 1) ^ (1 / (d : ℝ)))).le
    rw [← mul_assoc] at h1; exact h1.trans hlo_int
  · rw [(integrableOn_and_integral_Ioi_exp_neg_rpow hd hτ (Nat.cast_nonneg N)).2] at hhi_int
    have hpoly := hd_cast ▸ expGammaPoly_le (d - 1) hτ
      (b := (N : ℝ) ^ (1 / (d : ℝ))) (Real.rpow_nonneg (Nat.cast_nonneg N) _)
    exact hhi_int.trans <| (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpoly (Nat.cast_nonneg d)) (Real.exp_pos _).le).trans_eq (by ring)

end IncompleteGammaAndExpTail

section ExpRescalingAndRates

/-- Rescaling sequence $\tau_n = n^{-1/(d + 2\alpha)} \log n$ for exponentially decaying
eigenvalues (eq. `e:rescaling`). -/
noncomputable def expRescaling (d : ℕ) (α : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + 2 * α)) * Real.log (n : ℝ)

lemma expRescaling_def (d : ℕ) (α : ℝ) (n : ℕ) :
    expRescaling d α n = (n : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + 2 * α)) * Real.log (n : ℝ) := by rfl

private lemma expRescaling_pos {d : ℕ} {α : ℝ} {n : ℕ} (hn : 2 ≤ n) :
    0 < expRescaling d α n := by
  rw [expRescaling_def]
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  exact mul_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.log_pos hn1)

private lemma tendsto_expRescaling_zero {d : ℕ} (hd : 0 < d) {α : ℝ} (hα : 0 < α) :
    Tendsto (expRescaling d α) atTop (𝓝 0) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  refine (((isLittleO_log_rpow_atTop
    (by positivity : (0 : ℝ) < 1 / ((d : ℝ) + 2 * α))).tendsto_div_nhds_zero).comp
    tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  dsimp only [Function.comp_apply]
  rw [expRescaling_def, neg_div, Real.rpow_neg hn_pos.le, div_eq_inv_mul]

private lemma tendsto_expRescaling_rpow_neg_atTop {d : ℕ} (hd : 0 < d) {α : ℝ} (hα : 0 < α) :
    Tendsto (fun n : ℕ ↦ (expRescaling d α n) ^ (-(d : ℝ))) atTop atTop := by
  have hgt : Tendsto (expRescaling d α) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_expRescaling_zero hd hα)
      ((eventually_ge_atTop 2).mono fun _ hn ↦ expRescaling_pos hn)
  refine ((tendsto_pow_atTop hd.ne').comp (tendsto_inv_nhdsGT_zero.comp hgt)).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  simp only [Function.comp_apply, Real.rpow_neg (expRescaling_pos hn).le, Real.rpow_natCast,
    inv_pow]

private lemma exp_lam_bdd_and_spread_pos {d : ℕ} {α σ : ℝ} (hσ : 0 < σ)
    {m : ℕ → ℕ} {lam : ℕ → ℕ → ℝ} (hlam_nn : ∀ n j, 0 ≤ lam n j)
    (hlam_sum : ∀ n, Summable (lam n))
    (hlam_exp : ∃ c₁ > 0, ∃ c₂ > 0, ∀ n ≥ 2, ∀ j : ℕ,
      c₁ * Real.exp (-expRescaling d α n * ((j + 1 : ℝ) ^ (1 / (d : ℝ)))) ≤ lam n j ∧
        lam n j ≤ c₂ * Real.exp (-expRescaling d α n * ((j + 1 : ℝ) ^ (1 / (d : ℝ))))) :
    (∃ L, ∀ n, lam n 0 ≤ L) ∧ ∀ᶠ n : ℕ in atTop, 0 < spreadTerm (lam n) σ n (m n) := by
  obtain ⟨c₁, hc₁, c₂, hc₂, hexp⟩ := hlam_exp
  refine ⟨⟨max (max (lam 0 0) (lam 1 0)) c₂, fun n ↦ ?_⟩,
    (eventually_ge_atTop 2).mono fun n hn ↦ spreadTerm_pos (hlam_nn n) (hlam_sum n)
      (lt_of_lt_of_le (mul_pos hc₁ (Real.exp_pos _)) (hexp n hn 0).1) hσ (by omega) (m n)⟩
  match n with
  | 0 => exact (le_max_left _ _).trans (le_max_left _ _)
  | 1 => exact (le_max_right _ _).trans (le_max_left _ _)
  | n + 2 =>
    have hτ : 0 < expRescaling d α (n + 2) := expRescaling_pos (by omega)
    have hexp_le : Real.exp (-expRescaling d α (n + 2) * (((0 : ℕ) + 1 : ℝ) ^ (1 / (d : ℝ)))) ≤
        1 := by
      rw [Nat.cast_zero, zero_add, Real.one_rpow, mul_one, Real.exp_le_one_iff]; linarith
    exact ((hexp (n + 2) (by omega) 0).2.trans (mul_le_of_le_one_right hc₂.le hexp_le)).trans
      (le_max_right _ _)

private lemma exp_tendsto_sq_mul_log_div_of_rpow {r : ℝ} (hr_lt : r < 1 / 2) {m : ℕ → ℕ}
    (hm_ub : ∃ c₂ > 0, ∀ᶠ n : ℕ in atTop, (m n : ℝ) ≤ c₂ * (n : ℝ) ^ r) :
    Tendsto (fun n : ℕ ↦ (m n : ℝ) ^ 2 * Real.log n / n) atTop (𝓝 0) := by
  obtain ⟨c₂, _, hm_ev⟩ := hm_ub
  refine squeeze_zero'
    ((eventually_ge_atTop 1).mono fun n hn ↦ div_nonneg
      (mul_nonneg (sq_nonneg _) (Real.log_nonneg (by exact_mod_cast hn))) (Nat.cast_nonneg n)) ?_
    (by simpa only [Function.comp_def, mul_zero] using
      (((isLittleO_log_rpow_atTop (by linarith : (0 : ℝ) < 1 - 2 * r)).tendsto_div_nhds_zero).comp
        tendsto_natCast_atTop_atTop).const_mul (c₂ ^ 2))
  filter_upwards [hm_ev, eventually_ge_atTop 1] with n hmn hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsq : (m n : ℝ) ^ 2 ≤ c₂ ^ 2 * (n : ℝ) ^ (2 * r) := by
    have hle := pow_le_pow_left₀ (Nat.cast_nonneg (m n)) hmn 2
    rwa [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ r), ← Real.rpow_mul hn_pos.le,
      Nat.cast_ofNat, mul_comm r 2] at hle
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsq
    (Real.log_nonneg (by exact_mod_cast hn))) hn_pos.le).trans_eq ?_
  rw [show (n : ℝ) ^ (1 - 2 * r) = (n : ℝ) / (n : ℝ) ^ (2 * r) by
    rw [Real.rpow_sub hn_pos, Real.rpow_one]]
  field_simp [hn_pos.ne', (Real.rpow_pos_of_pos hn_pos (2 * r)).ne']

private lemma rpow_inv_nat_add_one_le {d : ℕ} (hd : 0 < d) {u : ℝ} (hu : 0 ≤ u) :
    (u + 1) ^ (1 / (d : ℝ)) ≤ u ^ (1 / (d : ℝ)) + 1 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hpow : ∀ (a : ℝ), 0 ≤ a → ∀ k : ℕ, a ^ (k + 1) + 1 ≤ (a + 1) ^ (k + 1) := fun a ha k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ (a + 1), pow_succ a]; nlinarith [pow_nonneg ha (k + 1)]
  have h1 : u + 1 ≤ (u ^ (1 / (d : ℝ)) + 1) ^ d := by
    have hbase := hpow (u ^ (1 / (d : ℝ))) (Real.rpow_nonneg hu _) (d - 1)
    rwa [Nat.sub_add_cancel hd, ← Real.rpow_natCast, ← Real.rpow_mul hu,
      one_div_mul_cancel hd_pos.ne', Real.rpow_one] at hbase
  have h2 := Real.rpow_le_rpow (by linarith) h1 (by positivity : (0 : ℝ) ≤ 1 / (d : ℝ))
  rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
    mul_one_div_cancel hd_pos.ne', Real.rpow_one] at h2

private lemma exp_mul_rpow_neg_le_max {τ β a b t : ℝ} (hβ : 0 < β) (ha : 0 < a)
    (hat : a ≤ t) (htb : t ≤ b) :
    Real.exp (2 * τ * t) * t ^ (-2 * β) ≤
      max (Real.exp (2 * τ * a) * a ^ (-2 * β)) (Real.exp (2 * τ * b) * b ^ (-2 * β)) := by
  have ht : 0 < t := lt_of_lt_of_le ha hat
  have hb : 0 < b := lt_of_lt_of_le ht htb
  let g : ℝ → ℝ := fun x ↦ 2 * τ * x - 2 * β * Real.log x
  have hlog_eq : ∀ x : ℝ, 0 < x → Real.exp (2 * τ * x) * x ^ (-2 * β) = Real.exp (g x) :=
    fun x hx ↦ by rw [Real.rpow_def_of_pos hx, ← Real.exp_add]; congr 1; dsimp only [g]; ring
  rw [hlog_eq t ht, hlog_eq a ha, hlog_eq b hb]
  suffices h : g t ≤ max (g a) (g b) by
    rcases le_total (g a) (g b) with hab | hba
    · rw [max_eq_right hab] at h; exact (Real.exp_le_exp.mpr h).trans (le_max_right _ _)
    · rw [max_eq_left hba] at h; exact (Real.exp_le_exp.mpr h).trans (le_max_left _ _)
  rcases eq_or_lt_of_le (hat.trans htb) with hab_eq | hab_lt
  · rw [le_antisymm (hab_eq ▸ htb) hat]; exact le_max_left _ _
  · set η : ℝ := (b - t) / (b - a); set θ : ℝ := (t - a) / (b - a)
    have hba : 0 < b - a := sub_pos.mpr hab_lt
    have hη : 0 ≤ η := div_nonneg (sub_nonneg.mpr htb) hba.le
    have hθ : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hat) hba.le
    have hsum : η + θ = 1 := by dsimp only [η, θ]; field_simp [hba.ne']; ring
    have hcomb : η * a + θ * b = t := by dsimp only [η, θ]; field_simp [hba.ne']; ring
    have hconc := strictConcaveOn_log_Ioi.concaveOn.2 ha hb hη hθ hsum
    simp only [smul_eq_mul, hcomb] at hconc
    have hmax : η * g a + θ * g b ≤ max (g a) (g b) :=
      (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hη)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hθ)).trans_eq <| by
        rw [← add_mul, hsum, one_mul]
    have hg_eq : η * g a + θ * g b = 2 * τ * t - 2 * β * (η * Real.log a + θ * Real.log b) := by
      dsimp only [g]; rw [← hcomb]; ring
    dsimp only [g] at hmax ⊢; nlinarith

private lemma exp_elbow_spec {d : ℕ} (hd : 0 < d) {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 2 ≤ n) :
    let X := (n : ℝ) ^ ((d : ℝ) / ((d : ℝ) + 2 * α))
    expRescaling d α n * X ^ (1 / (d : ℝ)) = Real.log (n : ℝ) ∧
      1 ≤ Nat.floor X ∧
      (∀ j < Nat.floor X,
        (n : ℝ)⁻¹ ≤ Real.exp (-expRescaling d α n * ((j + 1 : ℝ) ^ (1 / (d : ℝ))))) ∧
      (∀ j ≥ Nat.floor X,
        Real.exp (-expRescaling d α n * ((j + 1 : ℝ) ^ (1 / (d : ℝ)))) ≤ (n : ℝ)⁻¹) := by
  intro X
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hden : 0 < (d : ℝ) + 2 * α := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hτ_pos : 0 < expRescaling d α n := expRescaling_pos hn
  have hprod : expRescaling d α n * X ^ (1 / (d : ℝ)) = Real.log (n : ℝ) := by
    have hX_rpow : X ^ (1 / (d : ℝ)) = (n : ℝ) ^ (1 / ((d : ℝ) + 2 * α)) := by
      dsimp only [X]; rw [← Real.rpow_mul hn_pos.le]; congr 1; field_simp [hd_pos.ne']
    rw [hX_rpow, expRescaling_def, mul_right_comm, ← Real.rpow_add hn_pos,
      show -(1 : ℝ) / ((d : ℝ) + 2 * α) + 1 / ((d : ℝ) + 2 * α) = 0 by ring,
      Real.rpow_zero, one_mul]
  have hX_ge1 : (1 : ℝ) ≤ X :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by positivity)
  have hexp_log : Real.exp (-Real.log (n : ℝ)) = (n : ℝ)⁻¹ := by
    rw [Real.exp_neg, Real.exp_log hn_pos]
  refine ⟨hprod, Nat.le_floor (by simpa using hX_ge1), fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · have hpow := Real.rpow_le_rpow (by positivity)
      ((by exact_mod_cast Nat.succ_le_of_lt hj : (j + 1 : ℝ) ≤ (Nat.floor X : ℝ)).trans
        (Nat.floor_le (by linarith))) (by positivity : (0 : ℝ) ≤ 1 / (d : ℝ))
    rw [← hexp_log, ← hprod]; exact Real.exp_le_exp.mpr (by nlinarith)
  · have hpow := Real.rpow_le_rpow (by linarith)
      ((Nat.lt_floor_add_one X).le.trans
        (by exact_mod_cast Nat.succ_le_succ hj : (Nat.floor X : ℝ) + 1 ≤ (j + 1 : ℝ)))
      (by positivity : (0 : ℝ) ≤ 1 / (d : ℝ))
    rw [← hexp_log, ← hprod]; exact Real.exp_le_exp.mpr (by nlinarith)

private lemma exp_inv_mul_elbow {d : ℕ} (hd : 0 < d) {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ)⁻¹ * (n : ℝ) ^ ((d : ℝ) / ((d : ℝ) + 2 * α)) =
      (n : ℝ) ^ (-2 * α / ((d : ℝ) + 2 * α)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hden : 0 < (d : ℝ) + 2 * α := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [mul_comm, ← div_eq_mul_inv, show (n : ℝ) ^ ((d : ℝ) / ((d : ℝ) + 2 * α)) / (n : ℝ) =
    (n : ℝ) ^ ((d : ℝ) / ((d : ℝ) + 2 * α)) / (n : ℝ) ^ (1 : ℝ) by rw [Real.rpow_one],
    ← Real.rpow_sub hn_pos]
  congr 1; field_simp [hden.ne']; ring

private lemma exp_min_floor_elbow_ge {c_m X : ℝ} {m : ℕ} (hX2 : 2 ≤ X) (hmn : c_m * X ≤ (m : ℝ)) :
    min c_m (1 / 2) * X ≤ ((min m (Nat.floor X) : ℕ) : ℝ) := by
  have hJ_half : (1 / 2 : ℝ) * X ≤ (Nat.floor X : ℝ) := by linarith [Nat.lt_floor_add_one X]
  rw [Nat.cast_min]
  exact le_min ((mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)).trans hmn)
    ((mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)).trans hJ_half)

private lemma exp_one_sub_nuWeight_sq_le_one {lam : ℕ → ℝ} (hlam_nn : ∀ j, 0 ≤ lam j) (σ : ℝ)
    (n j : ℕ) : (1 - nuWeight lam σ n j) ^ 2 ≤ 1 := by
  nlinarith [nuWeight_nonneg hlam_nn σ n j, nuWeight_le_one hlam_nn σ n j]

private lemma exp_nuWeight_le_mul_div_sq {lam : ℕ → ℝ} (hlam_nn : ∀ j, 0 ≤ lam j) {σ : ℝ}
    (hσ : 0 < σ) (n j : ℕ) : nuWeight lam σ n j ≤ (n : ℝ) * lam j / σ ^ 2 :=
  nuWeight_def lam σ n j ▸ div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg n) (hlam_nn j))
    (sq_pos_of_pos hσ) (by linarith [mul_nonneg (Nat.cast_nonneg n) (hlam_nn j)])

private lemma exp_tailEigenvalues_nonneg {lam : ℕ → ℝ} (hlam_nn : ∀ j, 0 ≤ lam j) (m : ℕ) :
    0 ≤ ∑' j : ℕ, tailEigenvalues lam m j :=
  tsum_nonneg fun j ↦ by rw [tailEigenvalues_apply]; split_ifs <;> [exact hlam_nn j; exact le_rfl]

private lemma exp_sobolevNormSq_nonneg {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (d : ℕ) (β : ℝ) (f : Lp ℝ 2 μ) :
    0 ≤ sobolevNormSq b d β f :=
  sobolevNormSq_def b d β f ▸ tsum_nonneg fun _ ↦ by positivity

private lemma exp_tail_at_elbow_le {d : ℕ} (hd : 0 < d) {α c : ℝ} (hα : 0 < α) (hc : 1 ≤ c) :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop,
      let J := Nat.floor ((n : ℝ) ^ ((d : ℝ) / ((d : ℝ) + 2 * α)))
      (∑' j : ℕ, if J ≤ j then
          Real.exp (-(c * expRescaling d α n) * ((j + 1 : ℝ) ^ (1 / (d : ℝ)))) else 0) ≤
        C * (n : ℝ) ^ ((d : ℝ) / ((d : ℝ) + 2 * α) - c) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hden : 0 < (d : ℝ) + 2 * α := by positivity
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one hc
  refine ⟨((d : ℝ) ^ 2 * (Nat.factorial (d - 1) : ℝ)) * Real.exp c, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 3,
    (tendsto_expRescaling_zero hd hα).eventually (gt_mem_nhds zero_lt_one)] with n hn3 hτ_lt1
  intro J
  have hn2 : 2 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hτ_pos : 0 < expRescaling d α n := expRescaling_pos hn2
  have hlog_ge1 : 1 ≤ Real.log (n : ℝ) := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  set X := (n : ℝ) ^ ((d : ℝ) / ((d : ℝ) + 2 * α))
  have hτ_ge : (n : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + 2 * α)) ≤ c * expRescaling d α n := by
    rw [expRescaling_def]
    simpa only [one_mul, mul_one] using mul_le_mul hc
      (mul_le_mul_of_nonneg_left hlog_ge1
        (Real.rpow_nonneg hn_pos.le (-(1 : ℝ) / ((d : ℝ) + 2 * α))))
      (by positivity) hc_pos.le
  have hterm1 : ((J : ℝ) ^ (1 / (d : ℝ))) ^ (d - 1) / (c * expRescaling d α n) ≤ X := by
    have hpow_le : ((J : ℝ) ^ (1 / (d : ℝ))) ^ (d - 1) ≤
        (n : ℝ) ^ (((d - 1 : ℕ) : ℝ) / ((d : ℝ) + 2 * α)) :=
      (pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg J) _)
        (Real.rpow_le_rpow (Nat.cast_nonneg J) (Nat.floor_le (by positivity)) (by positivity))
        (d - 1)).trans_eq <| by
          rw [← Real.rpow_mul hn_pos.le, ← Real.rpow_natCast,
            ← Real.rpow_mul hn_pos.le]; congr 1; field_simp [hd_pos.ne']
    refine (div_le_div₀ (by positivity) hpow_le (Real.rpow_pos_of_pos hn_pos _) hτ_ge).trans_eq ?_
    rw [← Real.rpow_sub hn_pos]; congr 1
    rw [Nat.cast_sub hd, Nat.cast_one]; field_simp [hden.ne']; ring
  have hterm2 : (c * expRescaling d α n) ^ (-(d : ℝ)) ≤ X :=
    (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hn_pos _) hτ_ge (by linarith)).trans_eq <|
      by dsimp only [X]; rw [← Real.rpow_mul hn_pos.le]; congr 1; ring
  have hexp_le : Real.exp (-(c * expRescaling d α n) * (J : ℝ) ^ (1 / (d : ℝ))) ≤
      Real.exp c * (n : ℝ) ^ (-c) := by
    have hX_le : X ^ (1 / (d : ℝ)) ≤ (J : ℝ) ^ (1 / (d : ℝ)) + 1 :=
      (Real.rpow_le_rpow (by positivity) (Nat.lt_floor_add_one X).le (by positivity)).trans
        (rpow_inv_nat_add_one_le hd (Nat.cast_nonneg J))
    have hmul_le := mul_le_mul_of_nonneg_left hX_le (mul_pos hc_pos hτ_pos).le
    have hprod := (exp_elbow_spec hd hα hn2).1
    have hineq : -(c * expRescaling d α n) * (J : ℝ) ^ (1 / (d : ℝ)) ≤
        c + (-c) * Real.log (n : ℝ) := by
      have : c * Real.log (n : ℝ) ≤
          c * expRescaling d α n * (J : ℝ) ^ (1 / (d : ℝ)) + c * expRescaling d α n := by
        rw [← hprod]; linarith
      nlinarith
    exact (Real.exp_le_exp.mpr hineq).trans_eq <| by
      rw [Real.exp_add, mul_comm (-c), ← Real.rpow_def_of_pos hn_pos]
  exact ((exp_rpow_tail_asymp hd (mul_pos hc_pos hτ_pos) J).2.trans <|
    mul_le_mul (mul_le_mul_of_nonneg_left (max_le hterm1 hterm2) (by positivity))
      hexp_le (Real.exp_pos _).le (by positivity)).trans_eq <| by
    dsimp only [X]
    rw [show (n : ℝ) ^ ((d : ℝ) / ((d : ℝ) + 2 * α) - c) =
      (n : ℝ) ^ ((d : ℝ) / ((d : ℝ) + 2 * α)) * (n : ℝ) ^ (-c) by
        rw [← Real.rpow_add hn_pos, sub_eq_add_neg]]
    ring

private lemma exp_summable_ite_ge {g : ℕ → ℝ} (hg : Summable g) (m : ℕ) :
    Summable fun j : ℕ ↦ if m ≤ j then g j else 0 :=
  (hg.indicator {j : ℕ | m ≤ j}).congr fun j ↦ by simp [Set.indicator]

private lemma exp_tsum_ite_ge_eq_sum_Ico_add_tsum {g : ℕ → ℝ} (hg : Summable g) {k m : ℕ}
    (hkm : k ≤ m) :
    (∑' j : ℕ, if k ≤ j then g j else 0) =
      (∑ j ∈ Finset.Ico k m, g j) + ∑' j : ℕ, if m ≤ j then g j else 0 := by
  have h1 : Summable fun j : ℕ ↦ if j ∈ Finset.Ico k m then g j else 0 :=
    summable_of_ne_finset_zero (s := Finset.Ico k m) fun j hj ↦ by simp [hj]
  have hpt : (fun j : ℕ ↦ if k ≤ j then g j else 0) =
      fun j : ℕ ↦ (if j ∈ Finset.Ico k m then g j else 0) + (if m ≤ j then g j else 0) := by
    ext j; simp only [Finset.mem_Ico]
    by_cases hjm : m ≤ j
    · simp [hkm.trans hjm, hjm]
    · by_cases hjk : k ≤ j <;> simp [hjk, hjm, not_le.mp hjm]
  rw [hpt, Summable.tsum_add h1 (exp_summable_ite_ge hg m),
    tsum_eq_sum (s := Finset.Ico k m) fun j hj ↦ by simp [hj]]
  exact congrArg (· + _) (Finset.sum_congr rfl fun j hj ↦ by simp [hj])

private lemma exp_summable_inner_sq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (f : Lp ℝ 2 μ) :
    Summable fun j : ℕ ↦ ⟪f, b j⟫_ℝ ^ 2 :=
  ((b.repr f).2.summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).congr fun j ↦ by
    rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.rpow_two, b.repr_apply_apply,
      real_inner_comm, Real.norm_eq_abs, sq_abs]

private lemma exp_biasTerm_le_norm_sq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {lam : ℕ → ℝ} (hlam_nn : ∀ j, 0 ≤ lam j) (σ : ℝ)
    (n m : ℕ) (f₀_L2 : Lp ℝ 2 μ) :
    biasTerm b lam σ n m f₀_L2 ≤ ‖f₀_L2‖ ^ 2 := by
  rw [← norm_sq_sub_shrinkOp_eq_biasTerm b lam σ n m f₀_L2]
  exact norm_sq_sub_shrinkOp_le b hlam_nn σ n m f₀_L2

/-- **Squared bias upper bound for exponentially decaying eigenvalues** (eqs. `eq:exp:B_n1`,
`eq:exp:B_n2`, Appendix B.3): whenever $m_n \gtrsim n^{d/(d+2\alpha)}$, there exists $C > 0$
independent of $f_0$ such that for all sufficiently large $n$ and every $f_0 \in \mathcal{S}^\beta$,
$B_n \le C \max(n^{-2}, n^{-2\beta/(d+2\alpha)}) \|f_0\|_\beta^2$. -/
theorem exp_biasTerm_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {d : ℕ} (hd : 0 < d) {α β σ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hσ : 0 < σ) {m : ℕ → ℕ} {lam : ℕ → ℕ → ℝ}
    (hlam_nn : ∀ n j, 0 ≤ lam n j)
    (hlam_exp : ∃ c₁ > 0, ∃ c₂ > 0, ∀ n ≥ 2, ∀ j : ℕ,
      c₁ * Real.exp (-expRescaling d α n * ((j + 1 : ℝ) ^ (1 / (d : ℝ)))) ≤ lam n j ∧
        lam n j ≤ c₂ * Real.exp (-expRescaling d α n * ((j + 1 : ℝ) ^ (1 / (d : ℝ)))))
    (hm_lb : ∃ c_m > 0, ∀ᶠ n : ℕ in atTop,
      c_m * (n : ℝ) ^ ((d : ℝ) / ((d : ℝ) + 2 * α)) ≤ (m n : ℝ)) :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop, ∀ (f₀_L2 : Lp ℝ 2 μ), InSobolevSpace b d β f₀_L2 →
      biasTerm b (lam n) σ n (m n) f₀_L2 ≤
        C * max ((n : ℝ) ^ (-2 : ℝ)) ((n : ℝ) ^ (-2 * β / ((d : ℝ) + 2 * α))) *
          sobolevNormSq b d β f₀_L2 := by
  obtain ⟨c₁, hc₁, _, _, hexp⟩ := hlam_exp
  obtain ⟨c_m, hc_m, hm_ev⟩ := hm_lb
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hden : 0 < (d : ℝ) + 2 * α := by positivity
  let c' : ℝ := min c_m (1 / 2)
  have hc'_pos : 0 < c' := lt_min hc_m (by norm_num)
  let C : ℝ := (σ ^ 2 / c₁) ^ 2 * Real.exp 1 + c' ^ (-2 * β / (d : ℝ))
  have hX_top : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((d : ℝ) / ((d : ℝ) + 2 * α))) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  refine ⟨C, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 2, hm_ev, hX_top.eventually_ge_atTop 2,
    (tendsto_expRescaling_zero hd hα).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
    with n hn2 hmn hX2 hτ_half f₀_L2 hf₀_sob
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  set X : ℝ := (n : ℝ) ^ ((d : ℝ) / ((d : ℝ) + 2 * α))
  set J : ℕ := Nat.floor X
  set k : ℕ := min (m n) J
  have hkm : k ≤ m n := min_le_left _ _
  have hsob_sum := (inSobolevSpace_def b d β f₀_L2).mp hf₀_sob
  have hsob_nn : ∀ j : ℕ, 0 ≤ ((j + 1 : ℝ) ^ (2 * β / (d : ℝ))) * ⟪f₀_L2, b j⟫_ℝ ^ 2 :=
    fun _ ↦ by positivity
  set M_rate : ℝ := max ((n : ℝ) ^ (-2 : ℝ)) ((n : ℝ) ^ (-2 * β / ((d : ℝ) + 2 * α)))
  have hhead :
      ∑ j ∈ Finset.range k, (1 - nuWeight (lam n) σ n j) ^ 2 * ⟪f₀_L2, b j⟫_ℝ ^ 2 ≤
        ((σ ^ 2 / c₁) ^ 2 * Real.exp 1) * M_rate * sobolevNormSq b d β f₀_L2 := by
    refine (Finset.sum_le_sum fun j hj ↦ ?_).trans <| by
      rw [← Finset.mul_sum, show (σ ^ 2 / c₁) ^ 2 * Real.exp 1 * M_rate =
        ((σ ^ 2 / c₁) ^ 2 * Real.exp 1) * M_rate by ring, sobolevNormSq_def]
      exact mul_le_mul_of_nonneg_left
        (hsob_sum.sum_le_tsum (Finset.range k) fun j _ ↦ hsob_nn j) (by positivity)
    have hjJ : j < J := (Finset.mem_range.mp hj).trans_le (min_le_right _ _)
    set t : ℝ := (j + 1 : ℝ) ^ (1 / (d : ℝ))
    have ht_pos : 0 < t := Real.rpow_pos_of_pos (by positivity) _
    have hlam_pos : 0 < (n : ℝ) * lam n j :=
      mul_pos hn_pos (lt_of_lt_of_le (mul_pos hc₁ (Real.exp_pos _)) (hexp n hn2 j).1)
    have h1sub : 1 - nuWeight (lam n) σ n j ≤
        (σ ^ 2 / c₁) * (n : ℝ)⁻¹ * Real.exp (expRescaling d α n * t) := by
      rw [one_sub_nuWeight (hlam_nn n) hσ]
      refine ((div_le_div_of_nonneg_left (sq_nonneg σ) hlam_pos
          (by linarith [sq_nonneg σ])).trans <|
        div_le_div_of_nonneg_left (sq_nonneg σ) (mul_pos hn_pos (mul_pos hc₁ (Real.exp_pos _)))
          (mul_le_mul_of_nonneg_left (hexp n hn2 j).1 hn_pos.le)).trans_eq ?_
      rw [neg_mul, Real.exp_neg]; dsimp only [t]
      field_simp [hc₁.ne', hn_pos.ne', (Real.exp_pos _).ne']
    have hsq : (1 - nuWeight (lam n) σ n j) ^ 2 ≤
        (σ ^ 2 / c₁) ^ 2 * (n : ℝ) ^ (-2 : ℝ) * Real.exp (2 * expRescaling d α n * t) := by
      refine (pow_le_pow_left₀ (by linarith [nuWeight_le_one (hlam_nn n) σ n j])
        h1sub 2).trans_eq ?_
      rw [mul_pow, mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat, Real.rpow_neg hn_pos.le,
        Real.rpow_two, inv_pow, mul_assoc (2 : ℝ)]
    set b_end : ℝ := X ^ (1 / (d : ℝ))
    have ht_ge1 : 1 ≤ t :=
      Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) j]) (by positivity)
    have hconv := exp_mul_rpow_neg_le_max (τ := expRescaling d α n) hβ zero_lt_one ht_ge1
      (Real.rpow_le_rpow (by positivity)
        ((by exact_mod_cast Nat.succ_le_of_lt hjJ : (j + 1 : ℝ) ≤ (J : ℝ)).trans
          (Nat.floor_le (by linarith))) (by positivity))
    have hmax_bd : (n : ℝ) ^ (-2 : ℝ) * (Real.exp (2 * expRescaling d α n * t) * t ^ (-2 * β)) ≤
        Real.exp 1 * M_rate := by
      refine (mul_le_mul_of_nonneg_left hconv (Real.rpow_nonneg hn_pos.le _)).trans ?_
      rw [mul_max_of_nonneg _ _ (Real.rpow_nonneg hn_pos.le _)]
      refine max_le ?_ ?_
      · rw [mul_one, Real.one_rpow, mul_one]
        exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith :
          2 * expRescaling d α n ≤ 1)) (Real.rpow_nonneg hn_pos.le _)).trans
          (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.exp_pos 1).le)
      · rw [show Real.exp (2 * expRescaling d α n * b_end) = (n : ℝ) ^ (2 : ℝ) by
            rw [mul_assoc, (exp_elbow_spec hd hα hn2).1, Real.rpow_def_of_pos hn_pos, mul_comm],
          show b_end ^ (-2 * β) = (n : ℝ) ^ (-2 * β / ((d : ℝ) + 2 * α)) by
            dsimp only [b_end, X]
            rw [← Real.rpow_mul hn_pos.le, ← Real.rpow_mul hn_pos.le]
            congr 1; field_simp [hd_pos.ne'],
          ← mul_assoc, ← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero, one_mul]
        exact (le_max_right _ _).trans
          (le_mul_of_one_le_left (by positivity) (Real.one_le_exp zero_le_one))
    have h1 : (1 - nuWeight (lam n) σ n j) ^ 2 * t ^ (-2 * β) ≤
        (σ ^ 2 / c₁) ^ 2 * Real.exp 1 * M_rate :=
      ((mul_le_mul_of_nonneg_right hsq (Real.rpow_nonneg ht_pos.le (-2 * β))).trans_eq
        (by ring)).trans <| (mul_le_mul_of_nonneg_left hmax_bd
          (sq_nonneg (σ ^ 2 / c₁))).trans_eq (by ring)
    have hcoeff := mul_le_mul_of_nonneg_right h1
      (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (j + 1 : ℝ)) (2 * β / (d : ℝ)))
    rw [mul_assoc, mul_comm (t ^ (-2 * β)), show ((j + 1 : ℝ) ^ (2 * β / (d : ℝ))) * t ^ (-2 * β) =
      1 by dsimp only [t]; rw [← Real.rpow_mul (by positivity), ← Real.rpow_add (by positivity),
        show 2 * β / (d : ℝ) + 1 / (d : ℝ) * (-2 * β) = 0 by ring, Real.rpow_zero],
      mul_one] at hcoeff
    exact (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)).trans_eq (by ring)
  have htail :
      (∑ j ∈ Finset.Ico k (m n), (1 - nuWeight (lam n) σ n j) ^ 2 * ⟪f₀_L2, b j⟫_ℝ ^ 2) +
          (∑' j : ℕ, if m n ≤ j then ⟪f₀_L2, b j⟫_ℝ ^ 2 else 0) ≤
        c' ^ (-2 * β / (d : ℝ)) * M_rate * sobolevNormSq b d β f₀_L2 := by
    have hcomb :
        (∑ j ∈ Finset.Ico k (m n), (1 - nuWeight (lam n) σ n j) ^ 2 * ⟪f₀_L2, b j⟫_ℝ ^ 2) +
            (∑' j : ℕ, if m n ≤ j then ⟪f₀_L2, b j⟫_ℝ ^ 2 else 0) ≤
          (∑ j ∈ Finset.Ico k (m n), ⟪f₀_L2, b j⟫_ℝ ^ 2) +
            (∑' j : ℕ, if m n ≤ j then ⟪f₀_L2, b j⟫_ℝ ^ 2 else 0) :=
      add_le_add (Finset.sum_le_sum fun j _ ↦
        mul_le_of_le_one_left (sq_nonneg _) (exp_one_sub_nuWeight_sq_le_one (hlam_nn n) σ n j))
        le_rfl
    rw [← exp_tsum_ite_ge_eq_sum_Ico_add_tsum (exp_summable_inner_sq b f₀_L2) hkm] at hcomb
    have hk_ge : c' * X ≤ (k : ℝ) + 1 := by linarith [exp_min_floor_elbow_ge hX2 hmn]
    have htsum_bd :
        (∑' j : ℕ, if k ≤ j then ⟪f₀_L2, b j⟫_ℝ ^ 2 else 0) ≤
          (c' ^ (-2 * β / (d : ℝ)) * (n : ℝ) ^ (-2 * β / ((d : ℝ) + 2 * α))) *
            sobolevNormSq b d β f₀_L2 := by
      rw [sobolevNormSq_def, ← tsum_mul_left]
      refine (exp_summable_ite_ge (exp_summable_inner_sq b f₀_L2) k).tsum_le_tsum (fun j ↦ ?_)
        (hsob_sum.mul_left _)
      split_ifs with hjk
      · have hj_ge : c' * X ≤ (j + 1 : ℝ) :=
          hk_ge.trans (by exact_mod_cast Nat.succ_le_succ hjk)
        have hpow := Real.rpow_le_rpow_of_nonpos (z := -2 * β / (d : ℝ)) (by positivity) hj_ge
          (div_nonpos_of_nonpos_of_nonneg (by linarith) hd_pos.le)
        rw [Real.mul_rpow hc'_pos.le (by linarith), show X ^ (-2 * β / (d : ℝ)) =
          (n : ℝ) ^ (-2 * β / ((d : ℝ) + 2 * α)) by
            dsimp only [X]; rw [← Real.rpow_mul hn_pos.le]; congr 1; field_simp [hd_pos.ne']]
          at hpow
        have h1 := mul_le_mul_of_nonneg_right hpow
          (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (j + 1 : ℝ)) (2 * β / (d : ℝ)))
        rw [← Real.rpow_add (by positivity), show -2 * β / (d : ℝ) + 2 * β / (d : ℝ) = 0 by ring,
          Real.rpow_zero] at h1
        have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ⟪f₀_L2, b j⟫_ℝ)
        rw [one_mul] at h2; exact h2.trans_eq (by ring)
      · exact mul_nonneg (by positivity) (hsob_nn j)
    refine hcomb.trans (htsum_bd.trans ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
      (exp_sobolevNormSq_nonneg b d β f₀_L2)
  rw [biasTerm_def, ← Finset.sum_range_add_sum_Ico _ hkm, add_assoc]
  dsimp only [C]; linarith

/-- **Posterior spread upper bound** (eqs. `e:fdvarexp`, `e:expintbound`, Appendix B.3): when
$m_n \ge n^{d/(d+2\alpha)}$ eventually, $V_n \lesssim n^{-2\alpha/(d+2\alpha)}$. -/
theorem exp_spreadTerm_le_of_ge {d : ℕ} (hd : 0 < d) {α σ : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    {m : ℕ → ℕ} {lam : ℕ → ℕ → ℝ} (hlam_nn : ∀ n j, 0 ≤ lam n j)
    (hlam_sum : ∀ n, Summable (lam n))
    (hlam_exp : ∃ c₁ > 0, ∃ c₂ > 0, ∀ n ≥ 2, ∀ j : ℕ,
      c₁ * Real.exp (-expRescaling d α n * ((j + 1 : ℝ) ^ (1 / (d : ℝ)))) ≤ lam n j ∧
        lam n j ≤ c₂ * Real.exp (-expRescaling d α n * ((j + 1 : ℝ) ^ (1 / (d : ℝ)))))
    (hm_ge : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ ((d : ℝ) / ((d : ℝ) + 2 * α)) ≤ (m n : ℝ)) :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop,
      spreadTerm (lam n) σ n (m n) ≤ C * (n : ℝ) ^ (-2 * α / ((d : ℝ) + 2 * α)) := by
  obtain ⟨_, _, c₂, hc₂, hexp⟩ := hlam_exp
  obtain ⟨C_tail, hC_tail_pos, htail_ev⟩ := exp_tail_at_elbow_le hd hα le_rfl
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hden : 0 < (d : ℝ) + 2 * α := by positivity
  let C : ℝ := 1 + max (σ⁻¹ ^ 2) 1 * (c₂ * C_tail)
  refine ⟨C, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 2, hm_ge, htail_ev] with n hn2 hmn htail_n
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  set X : ℝ := (n : ℝ) ^ ((d : ℝ) / ((d : ℝ) + 2 * α))
  set J : ℕ := Nat.floor X
  have hJm : J ≤ m n := Nat.floor_le_of_le hmn
  have hexp_eq : (d : ℝ) / ((d : ℝ) + 2 * α) - 1 = -2 * α / ((d : ℝ) + 2 * α) := by
    field_simp [hden.ne']; ring
  have hhead : (n : ℝ)⁻¹ * ∑ j ∈ Finset.range J, nuWeight (lam n) σ n j ≤
      (n : ℝ) ^ (-2 * α / ((d : ℝ) + 2 * α)) := by
    have hsum_le : ∑ j ∈ Finset.range J, nuWeight (lam n) σ n j ≤ (J : ℝ) := by
      simpa using Finset.sum_le_sum (s := Finset.range J) fun j _ ↦
        nuWeight_le_one (hlam_nn n) σ n j
    exact (mul_le_mul_of_nonneg_left (hsum_le.trans (Nat.floor_le (by positivity)))
      (by positivity)).trans_eq (exp_inv_mul_elbow hd hα (by omega))
  have hmid : (n : ℝ)⁻¹ * ∑ j ∈ Finset.Ico J (m n), nuWeight (lam n) σ n j ≤
      max (σ⁻¹ ^ 2) 1 * ∑ j ∈ Finset.Ico J (m n), lam n j := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦
      ((mul_le_mul_of_nonneg_left (exp_nuWeight_le_mul_div_sq (hlam_nn n) hσ n j)
        (by positivity)).trans_eq (by field_simp [hn_pos.ne', hσ.ne'])).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (hlam_nn n j))
  have htail_lam :
      (∑ j ∈ Finset.Ico J (m n), lam n j) + ∑' j : ℕ, tailEigenvalues (lam n) (m n) j ≤
        c₂ * (C_tail * (n : ℝ) ^ (-2 * α / ((d : ℝ) + 2 * α))) := by
    simp_rw [tailEigenvalues_apply]
    rw [← exp_tsum_ite_ge_eq_sum_Ico_add_tsum (hlam_sum n) hJm]
    have hsumm_rhs := exp_summable_ite_ge
      (summable_exp_neg_rpow hd (expRescaling_pos (d := d) (α := α) hn2)) J
    have hle : (∑' j : ℕ, if J ≤ j then lam n j else 0) ≤
        c₂ * ∑' j : ℕ, if J ≤ j then
          Real.exp (-expRescaling d α n * ((j + 1 : ℝ) ^ (1 / (d : ℝ)))) else 0 := by
      rw [← tsum_mul_left]
      exact (exp_summable_ite_ge (hlam_sum n) J).tsum_le_tsum
        (fun j ↦ by split_ifs <;> [exact (hexp n hn2 j).2; rw [mul_zero]]) (hsumm_rhs.mul_left c₂)
    exact hle.trans (mul_le_mul_of_nonneg_left
      (by simpa only [one_mul, hexp_eq] using htail_n) hc₂.le)
  rw [spreadTerm_def, ← Finset.sum_range_add_sum_Ico _ hJm, mul_add]
  have htail_le := le_mul_of_one_le_left
    (exp_tailEigenvalues_nonneg (hlam_nn n) (m n)) (le_max_right (σ⁻¹ ^ 2) 1)
  have hcomb := mul_le_mul_of_nonneg_left htail_lam (by positivity : (0 : ℝ) ≤ max (σ⁻¹ ^ 2) 1)
  rw [mul_add] at hcomb; dsimp only [C]; linarith

/-- **Posterior spread lower bound** (Appendix B.4, line 1056): when
$m_n \gtrsim n^{d/(d+2\alpha)}$, $V_n \gtrsim n^{-2\alpha/(d+2\alpha)}$. -/
theorem exp_spreadTerm_ge_of_ge {d : ℕ} (hd : 0 < d) {α σ : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    {m : ℕ → ℕ} {lam : ℕ → ℕ → ℝ} (hlam_nn : ∀ n j, 0 ≤ lam n j)
    (hlam_exp : ∃ c₁ > 0, ∃ c₂ > 0, ∀ n ≥ 2, ∀ j : ℕ,
      c₁ * Real.exp (-expRescaling d α n * ((j + 1 : ℝ) ^ (1 / (d : ℝ)))) ≤ lam n j ∧
        lam n j ≤ c₂ * Real.exp (-expRescaling d α n * ((j + 1 : ℝ) ^ (1 / (d : ℝ)))))
    (hm_lb : ∃ c_m > 0, ∀ᶠ n : ℕ in atTop,
      c_m * (n : ℝ) ^ ((d : ℝ) / ((d : ℝ) + 2 * α)) ≤ (m n : ℝ)) :
    ∃ c > 0, ∀ᶠ n : ℕ in atTop,
      c * (n : ℝ) ^ (-2 * α / ((d : ℝ) + 2 * α)) ≤ spreadTerm (lam n) σ n (m n) := by
  obtain ⟨c₁, hc₁, _, _, hexp⟩ := hlam_exp
  obtain ⟨c_m, hc_m, hm_ev⟩ := hm_lb
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let c' : ℝ := min c_m (1 / 2)
  have hc'_pos : 0 < c' := lt_min hc_m (by norm_num)
  have hX_top : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((d : ℝ) / ((d : ℝ) + 2 * α))) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  refine ⟨(c₁ / (σ ^ 2 + c₁)) * c', by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 2, hm_ev, hX_top.eventually_ge_atTop 2] with n hn2 hmn hX2
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  set X : ℝ := (n : ℝ) ^ ((d : ℝ) / ((d : ℝ) + 2 * α))
  set k : ℕ := min (m n) (Nat.floor X)
  have hnu_ge : ∀ j ∈ Finset.range k, c₁ / (σ ^ 2 + c₁) ≤ nuWeight (lam n) σ n j := fun j hj ↦ by
    have hge_c1 : c₁ ≤ (n : ℝ) * lam n j :=
      (by field_simp [hn_pos.ne'] : c₁ = (n : ℝ) * (c₁ * (n : ℝ)⁻¹)) ▸
        mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
          ((exp_elbow_spec hd hα hn2).2.2.1 j
            ((Finset.mem_range.mp hj).trans_le (min_le_right _ _))) hc₁.le).trans
          (hexp n hn2 j).1) hn_pos.le
    rw [nuWeight_def, div_le_div_iff₀ (by positivity) (by nlinarith [sq_pos_of_pos hσ])]
    nlinarith [sq_pos_of_pos hσ]
  have hsum_ge : (k : ℝ) * (c₁ / (σ ^ 2 + c₁)) ≤
      ∑ j ∈ Finset.range (m n), nuWeight (lam n) σ n j :=
    (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] :
        (k : ℝ) * (c₁ / (σ ^ 2 + c₁)) = ∑ _j ∈ Finset.range k, c₁ / (σ ^ 2 + c₁)) ▸
      (Finset.sum_le_sum hnu_ge).trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (min_le_left _ _)) fun j _ _ ↦ nuWeight_nonneg (hlam_nn n) σ n j)
  have hX_eq : (c₁ / (σ ^ 2 + c₁)) * c' * (n : ℝ) ^ (-2 * α / ((d : ℝ) + 2 * α)) =
      (n : ℝ)⁻¹ * ((c' * X) * (c₁ / (σ ^ 2 + c₁))) := by
    rw [← exp_inv_mul_elbow hd hα (by omega)]; dsimp only [X]; ring
  rw [spreadTerm_def, hX_eq]
  exact ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (exp_min_floor_elbow_ge hX2 hmn) (by positivity))
    (by positivity)).trans (mul_le_mul_of_nonneg_left hsum_ge (by positivity))).trans
    (le_add_of_nonneg_right (exp_tailEigenvalues_nonneg (hlam_nn n) (m n)))

/-- **Posterior spread divergence when $r < d/(d+2\alpha)$** (Appendix B.4, line 1051): when
$m_n \lesssim n^r$ with $0 < r < d/(d+2\alpha)$, $V_n \gtrsim \tau_n^{-d} \to \infty$. -/
theorem exp_spreadTerm_ge_of_lt {d : ℕ} (hd : 0 < d) {α r : ℝ} (hα : 0 < α) (hr0 : 0 < r)
    (hr_lt : r < (d : ℝ) / ((d : ℝ) + 2 * α)) (σ : ℝ) {m : ℕ → ℕ} {lam : ℕ → ℕ → ℝ}
    (hlam_nn : ∀ n j, 0 ≤ lam n j) (hlam_sum : ∀ n, Summable (lam n))
    (hlam_exp : ∃ c₁ > 0, ∃ c₂ > 0, ∀ n ≥ 2, ∀ j : ℕ,
      c₁ * Real.exp (-expRescaling d α n * ((j + 1 : ℝ) ^ (1 / (d : ℝ)))) ≤ lam n j ∧
        lam n j ≤ c₂ * Real.exp (-expRescaling d α n * ((j + 1 : ℝ) ^ (1 / (d : ℝ)))))
    (hm_ub : ∃ c_m > 0, ∀ᶠ n : ℕ in atTop, (m n : ℝ) ≤ c_m * (n : ℝ) ^ r) :
    (∃ c > 0, ∀ᶠ n : ℕ in atTop,
        c * (expRescaling d α n) ^ (-(d : ℝ)) ≤ spreadTerm (lam n) σ n (m n)) ∧
      Tendsto (fun n : ℕ ↦ spreadTerm (lam n) σ n (m n)) atTop atTop := by
  obtain ⟨c₁, hc₁, _, _, hexp⟩ := hlam_exp
  obtain ⟨c_m, hc_m, hm_ev⟩ := hm_ub
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hden : 0 < (d : ℝ) + 2 * α := by positivity
  have hdiff_pos : 0 < 1 / ((d : ℝ) + 2 * α) - r / (d : ℝ) := by
    have := (lt_div_iff₀ hden).mp hr_lt
    rw [sub_pos, div_lt_div_iff₀ hd_pos hden]; linarith
  have hτm_zero :
      Tendsto (fun n : ℕ ↦ expRescaling d α n * ((m n : ℝ) + 1) ^ (1 / (d : ℝ))) atTop (𝓝 0) := by
    refine squeeze_zero' ((eventually_ge_atTop 2).mono fun n hn ↦
      mul_nonneg (expRescaling_pos hn).le (Real.rpow_nonneg (by positivity) _)) ?_
      (by simpa only [Function.comp_def, mul_zero] using
        (((isLittleO_log_rpow_atTop hdiff_pos).tendsto_div_nhds_zero).comp
          tendsto_natCast_atTop_atTop).const_mul ((c_m + 1) ^ (1 / (d : ℝ))))
    filter_upwards [eventually_ge_atTop 2, hm_ev] with n hn2 hmn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_r_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ r :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) hr0.le
    have hrpow_le : ((m n : ℝ) + 1) ^ (1 / (d : ℝ)) ≤
        (c_m + 1) ^ (1 / (d : ℝ)) * (n : ℝ) ^ (r / (d : ℝ)) :=
      (Real.rpow_le_rpow (by positivity) (by linarith : (m n : ℝ) + 1 ≤ (c_m + 1) * (n : ℝ) ^ r)
        (by positivity)).trans_eq <| by
          rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hn_pos.le _),
            ← Real.rpow_mul hn_pos.le, mul_one_div]
    refine (mul_le_mul_of_nonneg_left hrpow_le (expRescaling_pos hn2).le).trans_eq ?_
    rw [expRescaling_def, show Real.log (n : ℝ) / (n : ℝ) ^ (1 / ((d : ℝ) + 2 * α) - r / (d : ℝ)) =
      (n : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + 2 * α)) * (n : ℝ) ^ (r / (d : ℝ)) * Real.log (n : ℝ) by
        rw [← Real.rpow_add hn_pos, div_eq_mul_inv, ← Real.rpow_neg hn_pos.le, mul_comm]
        congr 2; ring]
    ring
  let c : ℝ := c₁ * ((d : ℝ) * (Nat.factorial (d - 1) : ℝ)) * Real.exp (-1)
  have hc_pos : 0 < c := by positivity
  have hlb : ∀ᶠ n : ℕ in atTop,
      c * (expRescaling d α n) ^ (-(d : ℝ)) ≤ spreadTerm (lam n) σ n (m n) := by
    filter_upwards [eventually_ge_atTop 2, hτm_zero.eventually (gt_mem_nhds zero_lt_one)]
      with n hn2 hlt1
    have hτ_pos : 0 < expRescaling d α n := expRescaling_pos hn2
    have hhead_nn : 0 ≤ (n : ℝ)⁻¹ * ∑ j ∈ Finset.range (m n), nuWeight (lam n) σ n j :=
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
        (Finset.sum_nonneg fun j _ ↦ nuWeight_nonneg (hlam_nn n) σ n j)
    have htail_ge :
        c₁ * ∑' j : ℕ, (if m n ≤ j then
            Real.exp (-expRescaling d α n * ((j + 1 : ℝ) ^ (1 / (d : ℝ)))) else 0) ≤
          ∑' j : ℕ, tailEigenvalues (lam n) (m n) j := by
      rw [← tsum_mul_left]
      exact ((exp_summable_ite_ge (summable_exp_neg_rpow hd hτ_pos) (m n)).mul_left c₁).tsum_le_tsum
        (fun j ↦ by
          rw [tailEigenvalues_apply]; split_ifs <;> [exact (hexp n hn2 j).1; rw [mul_zero]])
        (summable_abs_tailEigenvalues (hlam_nn n) (hlam_sum n) (m n)).of_abs
    rw [spreadTerm_def]
    exact ((by dsimp only [c]; ring : c * (expRescaling d α n) ^ (-(d : ℝ)) =
        c₁ * ((d : ℝ) * (Nat.factorial (d - 1) : ℝ) * (expRescaling d α n) ^ (-(d : ℝ)) *
          Real.exp (-1))) ▸
      mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by linarith)) (by positivity)).trans
        (exp_rpow_tail_asymp hd hτ_pos (m n)).1) hc₁.le).trans
      (htail_ge.trans (le_add_of_nonneg_left hhead_nn))
  exact ⟨⟨c, hc_pos, hlb⟩, tendsto_atTop_mono' atTop hlb
    (Tendsto.const_mul_atTop hc_pos (tendsto_expRescaling_rpow_neg_atTop hd hα))⟩

/-- **Posterior mean variance upper bound** (eq. `eq:exp:W_n`, Appendix B.3): for any inducing
dimension sequence `m : ℕ → ℕ`, $W_n \lesssim n^{-2\alpha/(d+2\alpha)}$. -/
theorem exp_varTerm_le {d : ℕ} (hd : 0 < d) {α σ : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    {m : ℕ → ℕ} {lam : ℕ → ℕ → ℝ} (hlam_nn : ∀ n j, 0 ≤ lam n j)
    (hlam_exp : ∃ c₁ > 0, ∃ c₂ > 0, ∀ n ≥ 2, ∀ j : ℕ,
      c₁ * Real.exp (-expRescaling d α n * ((j + 1 : ℝ) ^ (1 / (d : ℝ)))) ≤ lam n j ∧
        lam n j ≤ c₂ * Real.exp (-expRescaling d α n * ((j + 1 : ℝ) ^ (1 / (d : ℝ))))) :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop,
      varTerm (lam n) σ n (m n) ≤ C * (n : ℝ) ^ (-2 * α / ((d : ℝ) + 2 * α)) := by
  obtain ⟨_, _, c₂, hc₂, hexp⟩ := hlam_exp
  obtain ⟨C_tail, hC_tail_pos, htail_ev⟩ :=
    exp_tail_at_elbow_le hd hα (by norm_num : (1 : ℝ) ≤ 2)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hden : 0 < (d : ℝ) + 2 * α := by positivity
  let C : ℝ := 1 + (c₂ ^ 2 / σ ^ 4) * C_tail
  refine ⟨C, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 2, htail_ev] with n hn2 htail_n
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  set X : ℝ := (n : ℝ) ^ ((d : ℝ) / ((d : ℝ) + 2 * α))
  set J : ℕ := Nat.floor X
  set k : ℕ := min (m n) J
  have hkm : k ≤ m n := min_le_left _ _
  have hhead : (n : ℝ)⁻¹ * ∑ j ∈ Finset.range k, (nuWeight (lam n) σ n j) ^ 2 ≤
      (n : ℝ) ^ (-2 * α / ((d : ℝ) + 2 * α)) := by
    have hsum_le : ∑ j ∈ Finset.range k, (nuWeight (lam n) σ n j) ^ 2 ≤ (k : ℝ) := by
      simpa using Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) (s := Finset.range k) fun j _ ↦ by
        have h0 := nuWeight_nonneg (hlam_nn n) σ n j
        have h1 := nuWeight_le_one (hlam_nn n) σ n j; nlinarith
    have hk_le_X : (k : ℝ) ≤ X :=
      (by exact_mod_cast min_le_right (m n) J : (k : ℝ) ≤ (J : ℝ)).trans
        (Nat.floor_le (by positivity))
    exact (mul_le_mul_of_nonneg_left (hsum_le.trans hk_le_X) (by positivity)).trans_eq
      (exp_inv_mul_elbow hd hα (by omega))
  have htail : (n : ℝ)⁻¹ * ∑ j ∈ Finset.Ico k (m n), (nuWeight (lam n) σ n j) ^ 2 ≤
      (c₂ ^ 2 / σ ^ 4) * C_tail * (n : ℝ) ^ (-2 * α / ((d : ℝ) + 2 * α)) := by
    have hsumm_2 := exp_summable_ite_ge
      (summable_exp_neg_rpow hd (mul_pos two_pos (expRescaling_pos (d := d) (α := α) hn2))) J
    have hsum_le :
        (n : ℝ)⁻¹ * ∑ j ∈ Finset.Ico k (m n), (nuWeight (lam n) σ n j) ^ 2 ≤
          ((c₂ ^ 2 / σ ^ 4) * (n : ℝ)) * ∑ j ∈ Finset.Ico k (m n),
            (if J ≤ j then
              Real.exp (-(2 * expRescaling d α n) * ((j + 1 : ℝ) ^ (1 / (d : ℝ)))) else 0) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hjJ : J ≤ j := by
        have h1 := (Finset.mem_Ico.mp hj).1; have h2 := (Finset.mem_Ico.mp hj).2
        dsimp only [k] at h1; omega
      rw [ite_eq_left hjJ]
      have h1 : nuWeight (lam n) σ n j ≤ ((n : ℝ) * c₂ / σ ^ 2) *
          Real.exp (-expRescaling d α n * ((j + 1 : ℝ) ^ (1 / (d : ℝ)))) :=
        (exp_nuWeight_le_mul_div_sq (hlam_nn n) hσ n j).trans <|
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hexp n hn2 j).2 hn_pos.le)
            (sq_nonneg σ)).trans_eq (by ring)
      have hsq : (nuWeight (lam n) σ n j) ^ 2 ≤ ((n : ℝ) * c₂ / σ ^ 2) ^ 2 *
          Real.exp (-(2 * expRescaling d α n) * ((j + 1 : ℝ) ^ (1 / (d : ℝ)))) :=
        (pow_le_pow_left₀ (nuWeight_nonneg (hlam_nn n) σ n j) h1 2).trans_eq <| by
          rw [mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat]; congr 2; ring
      exact (mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq
        (by field_simp [hn_pos.ne', hσ.ne'])
    have hfin_le := (hsumm_2.sum_le_tsum (Finset.Ico k (m n)) fun j _ ↦ by
      split_ifs <;> [exact (Real.exp_pos _).le; exact le_rfl]).trans htail_n
    refine hsum_le.trans <| (mul_le_mul_of_nonneg_left hfin_le (by positivity)).trans_eq ?_
    have hexp_eq : 1 + ((d : ℝ) / ((d : ℝ) + 2 * α) - 2) = -2 * α / ((d : ℝ) + 2 * α) := by
      field_simp [hden.ne']; ring
    rw [show (c₂ ^ 2 / σ ^ 4) * (n : ℝ) * (C_tail * (n : ℝ) ^ ((d : ℝ) / ((d : ℝ) + 2 * α) - 2)) =
      (c₂ ^ 2 / σ ^ 4) * C_tail *
        ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ ((d : ℝ) / ((d : ℝ) + 2 * α) - 2)) by
          rw [Real.rpow_one]; ring, ← Real.rpow_add hn_pos, hexp_eq]
  rw [varTerm_def, ← Finset.sum_range_add_sum_Ico _ hkm, mul_add]
  dsimp only [C]; linarith

end ExpRescalingAndRates

section CorollaryExpContr

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  [MeasurableSpace (Lp ℝ 2 μ)] [BorelSpace (Lp ℝ 2 μ)]

/-- **Exponential posterior contraction (`c:expcontr`, upper contraction rate)**: for rescaled
exponentially decaying eigenvalues $\lambda_{n,j} \asymp \exp(-\tau_n j^{1/d})$ with
$\tau_n = n^{-1/(d+2\alpha)} \log n$, inducing dimension $m_n \ge n^{d/(d+2\alpha)}$ satisfying
$m_n^2 n^{-1} \log n \to 0$, and any bounded $f_0 \in \mathcal{S}^\beta$, the variational posterior
contracts around $f_0$ at rate $\epsilon_n = n^{-(\beta \wedge \alpha)/(d + 2\alpha)}$. -/
theorem corollary_expcontr_upper (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {φ : ℕ → X → ℝ} {Cφ : ℝ}
    (hCφ : 0 < Cφ) (hφ_meas : ∀ j, Measurable (φ j))
    (hφ_ae : ∀ j, (b j : X → ℝ) =ᵐ[μ] φ j) (hφ_bdd : ∀ j x, |φ j x| ≤ Cφ)
    {d : ℕ} (hd : 0 < d) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {f₀ : X → ℝ} {M₀ : ℝ} (hf₀_meas : Measurable f₀) (hf₀_bdd : ∀ x, |f₀ x| ≤ M₀)
    (f₀_L2 : Lp ℝ 2 μ) (hf₀_ae : (f₀_L2 : X → ℝ) =ᵐ[μ] f₀)
    (hf₀_sob : InSobolevSpace b d β f₀_L2)
    {m : ℕ → ℕ} {lam : ℕ → ℕ → ℝ} (hlam_anti : ∀ n, Antitone (lam n))
    (hlam_nn : ∀ n j, 0 ≤ lam n j) (hlam_sum : ∀ n, Summable (lam n))
    (hlam_exp : ∃ c₁ > 0, ∃ c₂ > 0, ∀ n ≥ 2, ∀ j : ℕ,
      c₁ * Real.exp (-expRescaling d α n * ((j + 1 : ℝ) ^ (1 / (d : ℝ)))) ≤ lam n j ∧
        lam n j ≤ c₂ * Real.exp (-expRescaling d α n * ((j + 1 : ℝ) ^ (1 / (d : ℝ)))))
    {σ : ℝ} (hσ : 0 < σ)
    (hm_ge : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ ((d : ℝ) / ((d : ℝ) + 2 * α)) ≤ (m n : ℝ))
    (hm_tendsto : Tendsto (fun n : ℕ ↦ (m n : ℝ) ^ 2 * Real.log n / n) atTop (𝓝 0))
    {M : ℕ → ℝ} (hM : Tendsto M atTop atTop) :
    Tendsto
      (fun n : ℕ ↦ ∫ ω, (varPostMeasure b (lam n) σ φ (m n) ω.1 ω.2).real
        {f | M n * (n : ℝ) ^ (-(min β α) / ((d : ℝ) + 2 * α)) ≤ ‖f - f₀_L2‖}
        ∂(obsMeasure μ σ f₀ n))
      atTop (𝓝 0) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hden : 0 < (d : ℝ) + 2 * α := by positivity
  have hlam_bdd := (exp_lam_bdd_and_spread_pos (m := m) hσ hlam_nn hlam_sum hlam_exp).1
  obtain ⟨C_B, hC_B, hB_ev⟩ := exp_biasTerm_le b hd hα hβ hσ hlam_nn hlam_exp
    ⟨1, zero_lt_one, hm_ge.mono fun _ h ↦ by simpa only [one_mul] using h⟩
  obtain ⟨C_V, hC_V, hV_ev⟩ := exp_spreadTerm_le_of_ge hd hα hσ hlam_nn hlam_sum hlam_exp hm_ge
  obtain ⟨C_W, hC_W, hW_ev⟩ := exp_varTerm_le hd hα hσ (m := m) hlam_nn hlam_exp
  have hsob_nn := exp_sobolevNormSq_nonneg b d β f₀_L2
  refine theorem_contraction_of_le_general b hCφ hφ_meas hφ_ae hφ_bdd hf₀_meas hf₀_bdd f₀_L2
    hf₀_ae hlam_anti hlam_nn hlam_sum hlam_bdd hσ hm_tendsto
    (ε := fun n ↦ (n : ℝ) ^ (-(min β α) / ((d : ℝ) + 2 * α)))
    ((eventually_ge_atTop 1).mono fun n hn ↦
      Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _) ?_ hM
  refine ⟨C_B * sobolevNormSq b d β f₀_L2 + C_V + C_W, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1, hB_ev, hV_ev, hW_ev] with n hn1 hBn hVn hWn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hε_sq : ((n : ℝ) ^ (-(min β α) / ((d : ℝ) + 2 * α))) ^ 2 =
      (n : ℝ) ^ (-2 * min β α / ((d : ℝ) + 2 * α)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, Nat.cast_ofNat]; congr 1; ring
  have hmax : max ((n : ℝ) ^ (-2 : ℝ)) ((n : ℝ) ^ (-2 * β / ((d : ℝ) + 2 * α))) ≤
      (n : ℝ) ^ (-2 * min β α / ((d : ℝ) + 2 * α)) :=
    max_le (Real.rpow_le_rpow_of_exponent_le hn_ge1
        (by rw [le_div_iff₀ hden]; nlinarith [min_le_right β α]))
      (Real.rpow_le_rpow_of_exponent_le hn_ge1
        (div_le_div_of_nonneg_right (by linarith [min_le_left β α]) hden.le))
  have hα_le : (n : ℝ) ^ (-2 * α / ((d : ℝ) + 2 * α)) ≤
      (n : ℝ) ^ (-2 * min β α / ((d : ℝ) + 2 * α)) :=
    Real.rpow_le_rpow_of_exponent_le hn_ge1
      (div_le_div_of_nonneg_right (by linarith [min_le_right β α]) hden.le)
  have hB_le : biasTerm b (lam n) σ n (m n) f₀_L2 ≤
      C_B * sobolevNormSq b d β f₀_L2 * (n : ℝ) ^ (-2 * min β α / ((d : ℝ) + 2 * α)) :=
    ((hBn f₀_L2 hf₀_sob).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hmax hC_B.le) hsob_nn)).trans_eq (by ring)
  rw [contractionRateSq_def, hε_sq]
  linarith [hVn.trans (mul_le_mul_of_nonneg_left hα_le hC_V.le),
    hWn.trans (mul_le_mul_of_nonneg_left hα_le hC_W.le)]

/-- **Exponential posterior contraction (`c:expcontr`, suboptimal lower bound)**: when
$\beta = \alpha > 0$ and $m_n \asymp n^r$ with $0 < r < d/(d+2\alpha)$, there exist a bounded
measurable $f_0 \in \mathcal{S}^\alpha$ and a strictly suboptimal exponent
$0 < p_{\mathrm{rate}} < \alpha / (d + 2\alpha)$ such that for the rescaled exponential spectrum
$(\lambda_{n,j})$, the posterior mean MSE stays $\gtrsim n^{-2 p_{\mathrm{rate}}}$ and along a
strictly increasing subsequence $n_k$ the variational posterior mass inside every ball of radius
$M n_k^{-p_{\mathrm{rate}}}$ around $f_0$ vanishes. -/
theorem corollary_expcontr_lower (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {φ : ℕ → X → ℝ} {Cφ : ℝ}
    (hφ_meas : ∀ j, Measurable (φ j)) (hφ_ae : ∀ j, (b j : X → ℝ) =ᵐ[μ] φ j)
    (hφ_bdd : ∀ j x, |φ j x| ≤ Cφ) (σ : ℝ)
    {d : ℕ} (hd : 0 < d) {α r : ℝ} (hα : 0 < α) (hr0 : 0 < r)
    (hr_lt : r < (d : ℝ) / ((d : ℝ) + 2 * α)) {m : ℕ → ℕ}
    (hm_asymp : ∃ c₁ > 0, ∃ c₂ > 0, ∀ᶠ n : ℕ in atTop,
      c₁ * (n : ℝ) ^ r ≤ (m n : ℝ) ∧ (m n : ℝ) ≤ c₂ * (n : ℝ) ^ r)
    {lam : ℕ → ℕ → ℝ}
    (hlam_exp : ∃ c₁ > 0, ∃ c₂ > 0, ∀ n ≥ 2, ∀ j : ℕ,
      c₁ * Real.exp (-expRescaling d α n * ((j + 1 : ℝ) ^ (1 / (d : ℝ)))) ≤ lam n j ∧
        lam n j ≤ c₂ * Real.exp (-expRescaling d α n * ((j + 1 : ℝ) ^ (1 / (d : ℝ))))) :
    ∃ (f₀_fun : X → ℝ) (f₀_L2 : Lp ℝ 2 μ) (p_rate : ℝ),
      Measurable f₀_fun ∧ (∃ M₀, ∀ x, |f₀_fun x| ≤ M₀) ∧ (f₀_L2 : X → ℝ) =ᵐ[μ] f₀_fun ∧
      InSobolevSpace b d α f₀_L2 ∧
      0 < p_rate ∧ p_rate < α / ((d : ℝ) + 2 * α) ∧
      (∃ c > 0, ∀ᶠ n : ℕ in atTop,
        c * (n : ℝ) ^ (-2 * p_rate) ≤
          ∫ ω, ‖varPostMean b (lam n) σ φ (m n) ω.1 ω.2 - f₀_L2‖ ^ 2
            ∂(obsMeasure μ σ f₀_fun n)) ∧
      (∃ φ_sub : ℕ → ℕ, StrictMono φ_sub ∧ ∀ M > 0,
        Tendsto
          (fun k ↦ ∫ ω,
            (varPostMeasure b (lam (φ_sub k)) σ φ (m (φ_sub k)) ω.1 ω.2).real
              {f | ‖f - f₀_L2‖ ≤ M * ((φ_sub k : ℝ) ^ (-p_rate))}
            ∂(obsMeasure μ σ f₀_fun (φ_sub k)))
          atTop (𝓝 0)) := by
  obtain ⟨c₁, hc₁, c₂, _, hexp⟩ := hlam_exp
  let lam' : ℕ → ℕ → ℝ := fun n j ↦ if 2 ≤ n then lam n j else 0
  have hlam'_nn : ∀ n j, 0 ≤ lam' n j := fun n j ↦ by
    dsimp only [lam']; split_ifs with hn
    · exact le_trans (mul_pos hc₁ (Real.exp_pos _)).le (hexp n hn j).1
    · exact le_rfl
  have hlam'_sum : ∀ n, Summable (lam' n) := fun n ↦ by
    dsimp only [lam']; split_ifs with hn
    · exact Summable.of_nonneg_of_le
        (fun j ↦ le_trans (mul_pos hc₁ (Real.exp_pos _)).le (hexp n hn j).1)
        (fun j ↦ (hexp n hn j).2) ((summable_exp_neg_rpow hd (expRescaling_pos hn)).mul_left c₂)
    · exact summable_zero
  obtain ⟨f₀_fun, f₀_L2, p, hf₀_meas, hf₀_bdd, hf₀_ae, hf₀_sob, hp0, hp_lt, ⟨c, hc, hmse⟩, hsub⟩ :=
    theorem_badcontr b hφ_meas hφ_ae hφ_bdd σ hd hα hr0 hr_lt hm_asymp
  refine ⟨f₀_fun, f₀_L2, p / 2, hf₀_meas, hf₀_bdd, hf₀_ae, hf₀_sob, by linarith, ?_, ?_, ?_⟩
  · have hden : 0 < (d : ℝ) + 2 * α := by positivity
    rw [div_lt_div_iff₀ two_pos hden]; linarith [(lt_div_iff₀ hden).mp hp_lt]
  · refine ⟨c, hc, ?_⟩
    filter_upwards [hmse lam' hlam'_nn, eventually_ge_atTop 2] with n hmse_n hn2
    have hlam_eq : lam' n = lam n := funext fun j ↦ by simp [lam', hn2]
    rw [show -2 * (p / 2) = -p by ring, ← hlam_eq]; exact hmse_n.2
  · obtain ⟨φ_sub, hφ_mono, hφ_lim⟩ := hsub lam' hlam'_nn hlam'_sum
    refine ⟨fun k ↦ φ_sub (k + 2), hφ_mono.comp (strictMono_nat_of_lt_succ fun k ↦ by omega),
      fun M hM ↦ ?_⟩
    refine ((hφ_lim (M ^ 2) (sq_pos_of_pos hM)).2.comp (tendsto_add_atTop_nat 2)).congr fun k ↦ ?_
    have hge2 : 2 ≤ φ_sub (k + 2) := (by omega : 2 ≤ k + 2).trans (hφ_mono.id_le (k + 2))
    have hn_pos : (0 : ℝ) < (φ_sub (k + 2) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlam_eq : lam' (φ_sub (k + 2)) = lam (φ_sub (k + 2)) :=
      funext fun j ↦ by simp [lam', hge2]
    have hset : {f : Lp ℝ 2 μ | ‖f - f₀_L2‖ ^ 2 ≤ M ^ 2 * (φ_sub (k + 2) : ℝ) ^ (-p)} =
        {f : Lp ℝ 2 μ | ‖f - f₀_L2‖ ≤ M * (φ_sub (k + 2) : ℝ) ^ (-(p / 2))} := by
      ext f; simp only [Set.mem_ofPred_eq]
      have hrhs_nn : 0 ≤ M * (φ_sub (k + 2) : ℝ) ^ (-(p / 2)) :=
        mul_nonneg hM.le (Real.rpow_nonneg hn_pos.le _)
      rw [← show (M * (φ_sub (k + 2) : ℝ) ^ (-(p / 2))) ^ 2 =
          M ^ 2 * (φ_sub (k + 2) : ℝ) ^ (-p) by
        rw [mul_pow, ← Real.rpow_natCast ((φ_sub (k + 2) : ℝ) ^ (-(p / 2))) 2,
          ← Real.rpow_mul hn_pos.le, Nat.cast_ofNat]; congr 2; ring]
      exact ⟨fun h ↦ by nlinarith [norm_nonneg (f - f₀_L2)],
        fun h ↦ pow_le_pow_left₀ (norm_nonneg _) h 2⟩
    simp only [Function.comp_apply, hlam_eq, hset]

end CorollaryExpContr

section CorollaryExpUQ

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  [MeasurableSpace (Lp ℝ 2 μ)] [BorelSpace (Lp ℝ 2 μ)]

/-- **Exponential UQ (`c:expuq`, Part 1)**: when $0 < \alpha \le \beta$ and $m_n \asymp n^r$
with $d/(d+2\alpha) \le r < 1/2$, for any bounded $f_0 \in \mathcal{S}^\beta$ and any sequence
$M_n \to \infty$, the $M_n$-inflated variational credible ball achieves asymptotic frequentist
coverage $1$. -/
theorem corollary_expuq_part1 (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {φ : ℕ → X → ℝ} {Cφ : ℝ}
    (hCφ : 0 < Cφ) (hφ_meas : ∀ j, Measurable (φ j))
    (hφ_ae : ∀ j, (b j : X → ℝ) =ᵐ[μ] φ j) (hφ_bdd : ∀ j x, |φ j x| ≤ Cφ)
    {d : ℕ} (hd : 0 < d) {α β r : ℝ} (hα : 0 < α) (hαβ : α ≤ β)
    (hr_ge : (d : ℝ) / ((d : ℝ) + 2 * α) ≤ r) (hr_lt : r < 1 / 2)
    {f₀ : X → ℝ} {M₀ : ℝ} (hf₀_meas : Measurable f₀) (hf₀_bdd : ∀ x, |f₀ x| ≤ M₀)
    (f₀_L2 : Lp ℝ 2 μ) (hf₀_ae : (f₀_L2 : X → ℝ) =ᵐ[μ] f₀)
    (hf₀_sob : InSobolevSpace b d β f₀_L2)
    {m : ℕ → ℕ}
    (hm_asymp : ∃ c₁ > 0, ∃ c₂ > 0, ∀ᶠ n : ℕ in atTop,
      c₁ * (n : ℝ) ^ r ≤ (m n : ℝ) ∧ (m n : ℝ) ≤ c₂ * (n : ℝ) ^ r)
    {lam : ℕ → ℕ → ℝ} (hlam_anti : ∀ n, Antitone (lam n))
    (hlam_nn : ∀ n j, 0 ≤ lam n j) (hlam_sum : ∀ n, Summable (lam n))
    (hlam_exp : ∃ c₁ > 0, ∃ c₂ > 0, ∀ n ≥ 2, ∀ j : ℕ,
      c₁ * Real.exp (-expRescaling d α n * ((j + 1 : ℝ) ^ (1 / (d : ℝ)))) ≤ lam n j ∧
        lam n j ≤ c₂ * Real.exp (-expRescaling d α n * ((j + 1 : ℝ) ^ (1 / (d : ℝ)))))
    {σ : ℝ} (hσ : 0 < σ) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {M : ℕ → ℝ} (hM : Tendsto M atTop atTop) :
    Tendsto
      (fun n : ℕ ↦ (obsMeasure μ σ f₀ n).real
        {ω | ‖varPostMean b (lam n) σ φ (m n) ω.1 ω.2 - f₀_L2‖ ≤
          M n * credibleRadius b (lam n) σ φ (m n) ω.1 ω.2 γ})
      atTop (𝓝 1) := by
  obtain ⟨cm₁, hcm₁, cm₂, hcm₂, hm_ev⟩ := hm_asymp
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hden : 0 < (d : ℝ) + 2 * α := by positivity
  have hm_tendsto := exp_tendsto_sq_mul_log_div_of_rpow hr_lt
    ⟨cm₂, hcm₂, hm_ev.mono fun _ h ↦ h.2⟩
  obtain ⟨hlam_bdd, hV_pos⟩ := exp_lam_bdd_and_spread_pos (m := m) hσ hlam_nn hlam_sum hlam_exp
  have hm_lb : ∃ c_m > 0, ∀ᶠ n : ℕ in atTop,
      c_m * (n : ℝ) ^ ((d : ℝ) / ((d : ℝ) + 2 * α)) ≤ (m n : ℝ) :=
    ⟨cm₁, hcm₁, by
      filter_upwards [eventually_ge_atTop 1, hm_ev] with n hn1 hmn
      exact (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) hr_ge) hcm₁.le).trans hmn.1⟩
  obtain ⟨C_B, hC_B, hB_ev⟩ := exp_biasTerm_le b hd hα (lt_of_lt_of_le hα hαβ) hσ hlam_nn
    hlam_exp hm_lb
  obtain ⟨c_V, hc_V, hV_ev⟩ := exp_spreadTerm_ge_of_ge hd hα hσ hlam_nn hlam_exp hm_lb
  obtain ⟨C_W, hC_W, hW_ev⟩ := exp_varTerm_le hd hα hσ (m := m) hlam_nn hlam_exp
  have hsob_nn := exp_sobolevNormSq_nonneg b d β f₀_L2
  have hR_bdd : ∃ C₀, ∀ᶠ n : ℕ in atTop, coverageRatio b (lam n) σ n (m n) f₀_L2 ≤ C₀ := by
    refine ⟨(C_B * sobolevNormSq b d β f₀_L2 + C_W) / c_V, ?_⟩
    filter_upwards [eventually_ge_atTop 1, hB_ev, hV_ev, hW_ev] with n hn1 hBn hVn hWn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hmax : max ((n : ℝ) ^ (-2 : ℝ)) ((n : ℝ) ^ (-2 * β / ((d : ℝ) + 2 * α))) ≤
        (n : ℝ) ^ (-2 * α / ((d : ℝ) + 2 * α)) :=
      max_le (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by rw [le_div_iff₀ hden]; nlinarith))
        (Real.rpow_le_rpow_of_exponent_le hn_ge1 (div_le_div_of_nonneg_right (by linarith) hden.le))
    have hB_le : biasTerm b (lam n) σ n (m n) f₀_L2 ≤
        C_B * sobolevNormSq b d β f₀_L2 * (n : ℝ) ^ (-2 * α / ((d : ℝ) + 2 * α)) :=
      ((hBn f₀_L2 hf₀_sob).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hmax hC_B.le) hsob_nn)).trans_eq (by ring)
    have hr_pos : 0 < (n : ℝ) ^ (-2 * α / ((d : ℝ) + 2 * α)) := Real.rpow_pos_of_pos hn_pos _
    rw [coverageRatio_def]
    refine (div_le_div₀ (by positivity) (add_le_add hB_le hWn)
      (mul_pos hc_V hr_pos) hVn).trans_eq ?_
    field_simp [hc_V.ne', hr_pos.ne']
  exact theorem_coverage_part2_general b hCφ hφ_meas hφ_ae hφ_bdd hf₀_meas hf₀_bdd f₀_L2 hf₀_ae
    hlam_anti hlam_nn hlam_sum hlam_bdd hσ hγ0 hγ1 hm_tendsto hV_pos hR_bdd hM

/-- **Exponential UQ (`c:expuq`, Part 2)**: when $m_n \asymp n^r$ with
$0 < r < \min(d/(d+2\alpha), 1/2)$, for **any** bounded measurable $f_0 \in L^2(\mathcal{X}, \mu)$
(without any Sobolev smoothness assumption), the uninflated variational credible ball achieves
asymptotic frequentist coverage $1$. -/
theorem corollary_expuq_part2 (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {φ : ℕ → X → ℝ} {Cφ : ℝ}
    (hCφ : 0 < Cφ) (hφ_meas : ∀ j, Measurable (φ j))
    (hφ_ae : ∀ j, (b j : X → ℝ) =ᵐ[μ] φ j) (hφ_bdd : ∀ j x, |φ j x| ≤ Cφ)
    {d : ℕ} (hd : 0 < d) {α r : ℝ} (hα : 0 < α) (hr0 : 0 < r)
    (hr_lt_exp : r < (d : ℝ) / ((d : ℝ) + 2 * α)) (hr_lt_half : r < 1 / 2)
    {f₀ : X → ℝ} {M₀ : ℝ} (hf₀_meas : Measurable f₀) (hf₀_bdd : ∀ x, |f₀ x| ≤ M₀)
    (f₀_L2 : Lp ℝ 2 μ) (hf₀_ae : (f₀_L2 : X → ℝ) =ᵐ[μ] f₀)
    {m : ℕ → ℕ}
    (hm_asymp : ∃ c₁ > 0, ∃ c₂ > 0, ∀ᶠ n : ℕ in atTop,
      c₁ * (n : ℝ) ^ r ≤ (m n : ℝ) ∧ (m n : ℝ) ≤ c₂ * (n : ℝ) ^ r)
    {lam : ℕ → ℕ → ℝ} (hlam_anti : ∀ n, Antitone (lam n))
    (hlam_nn : ∀ n j, 0 ≤ lam n j) (hlam_sum : ∀ n, Summable (lam n))
    (hlam_exp : ∃ c₁ > 0, ∃ c₂ > 0, ∀ n ≥ 2, ∀ j : ℕ,
      c₁ * Real.exp (-expRescaling d α n * ((j + 1 : ℝ) ^ (1 / (d : ℝ)))) ≤ lam n j ∧
        lam n j ≤ c₂ * Real.exp (-expRescaling d α n * ((j + 1 : ℝ) ^ (1 / (d : ℝ)))))
    {σ : ℝ} (hσ : 0 < σ) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    Tendsto
      (fun n : ℕ ↦ (obsMeasure μ σ f₀ n).real
        {ω | ‖varPostMean b (lam n) σ φ (m n) ω.1 ω.2 - f₀_L2‖ ≤
          credibleRadius b (lam n) σ φ (m n) ω.1 ω.2 γ})
      atTop (𝓝 1) := by
  obtain ⟨_, _, cm₂, hcm₂, hm_ev⟩ := hm_asymp
  have hm_ub : ∃ c_m > 0, ∀ᶠ n : ℕ in atTop, (m n : ℝ) ≤ c_m * (n : ℝ) ^ r :=
    ⟨cm₂, hcm₂, hm_ev.mono fun _ h ↦ h.2⟩
  have hm_tendsto := exp_tendsto_sq_mul_log_div_of_rpow hr_lt_half hm_ub
  obtain ⟨hlam_bdd, hV_pos⟩ := exp_lam_bdd_and_spread_pos (m := m) hσ hlam_nn hlam_sum hlam_exp
  have hV_top := (exp_spreadTerm_ge_of_lt hd hα hr0 hr_lt_exp σ hlam_nn hlam_sum hlam_exp hm_ub).2
  obtain ⟨C_W, hC_W, hW_ev⟩ := exp_varTerm_le hd hα hσ (m := m) hlam_nn hlam_exp
  have hR_zero : Tendsto (fun n : ℕ ↦ coverageRatio b (lam n) σ n (m n) f₀_L2) atTop (𝓝 0) := by
    refine squeeze_zero' (hV_pos.mono fun n hVn ↦ by
        rw [coverageRatio_def]
        exact div_nonneg (add_nonneg (biasTerm_nonneg b (lam n) σ n (m n) f₀_L2)
          (varTerm_nonneg (lam n) σ n (m n))) hVn.le) ?_
      (by simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using
        (tendsto_inv_atTop_zero.comp hV_top).const_mul (‖f₀_L2‖ ^ 2 + C_W))
    filter_upwards [eventually_ge_atTop 1, hV_pos, hW_ev] with n hn1 hVn hWn
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    have hden : 0 < (d : ℝ) + 2 * α := by positivity
    have hW_le : varTerm (lam n) σ n (m n) ≤ C_W :=
      hWn.trans (mul_le_of_le_one_right hC_W.le
        (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn1)
          (div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le)))
    rw [coverageRatio_def]
    exact div_le_div_of_nonneg_right
      (add_le_add (exp_biasTerm_le_norm_sq b (hlam_nn n) σ n (m n) f₀_L2) hW_le) hVn.le
  exact theorem_coverage_part1_general b hCφ hφ_meas hφ_ae hφ_bdd hf₀_meas hf₀_bdd f₀_L2 hf₀_ae
    hlam_anti hlam_nn hlam_sum hlam_bdd hσ hγ0 hγ1 hm_tendsto hV_pos hR_zero

/-- **Exponential UQ (`c:expuq`, Part 3)**: when $0 < \beta < \alpha$, $m_n \asymp n^r$ with
$r < 1/2$, and $m_n \ge n^{d/(d+2\alpha)}$ eventually, there exists a bounded measurable
$f_0 \in \mathcal{S}^\beta$ such that for every constant inflation factor $M > 0$, the
frequentist coverage of the $M$-inflated variational credible ball tends to $0$. -/
theorem corollary_expuq_part3 (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {φ : ℕ → X → ℝ} {Cφ : ℝ}
    (hCφ : 0 < Cφ) (hφ_meas : ∀ j, Measurable (φ j))
    (hφ_ae : ∀ j, (b j : X → ℝ) =ᵐ[μ] φ j) (hφ_bdd : ∀ j x, |φ j x| ≤ Cφ)
    {d : ℕ} (hd : 0 < d) {α β r : ℝ} (hβ : 0 < β) (hβα : β < α) (hr_lt : r < 1 / 2)
    {m : ℕ → ℕ}
    (hm_asymp : ∃ c₁ > 0, ∃ c₂ > 0, ∀ᶠ n : ℕ in atTop,
      c₁ * (n : ℝ) ^ r ≤ (m n : ℝ) ∧ (m n : ℝ) ≤ c₂ * (n : ℝ) ^ r)
    (hm_ge : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ ((d : ℝ) / ((d : ℝ) + 2 * α)) ≤ (m n : ℝ))
    {lam : ℕ → ℕ → ℝ} (hlam_anti : ∀ n, Antitone (lam n))
    (hlam_nn : ∀ n j, 0 ≤ lam n j) (hlam_sum : ∀ n, Summable (lam n))
    (hlam_exp : ∃ c₁ > 0, ∃ c₂ > 0, ∀ n ≥ 2, ∀ j : ℕ,
      c₁ * Real.exp (-expRescaling d α n * ((j + 1 : ℝ) ^ (1 / (d : ℝ)))) ≤ lam n j ∧
        lam n j ≤ c₂ * Real.exp (-expRescaling d α n * ((j + 1 : ℝ) ^ (1 / (d : ℝ)))))
    {σ : ℝ} (hσ : 0 < σ) {γ : ℝ} (hγ0 : 0 < γ) :
    ∃ (f₀_fun : X → ℝ) (f₀_L2 : Lp ℝ 2 μ),
      Measurable f₀_fun ∧ (∃ M₀, ∀ x, |f₀_fun x| ≤ M₀) ∧ (f₀_L2 : X → ℝ) =ᵐ[μ] f₀_fun ∧
      InSobolevSpace b d β f₀_L2 ∧
      ∀ M > 0, Tendsto
        (fun n : ℕ ↦ (obsMeasure μ σ f₀_fun n).real
          {ω | ‖varPostMean b (lam n) σ φ (m n) ω.1 ω.2 - f₀_L2‖ ≤
            M * credibleRadius b (lam n) σ φ (m n) ω.1 ω.2 γ})
        atTop (𝓝 0) := by
  have hα : 0 < α := hβ.trans hβα
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hden : 0 < (d : ℝ) + 2 * α := by positivity
  obtain ⟨_, _, cm₂, hcm₂, hm_ev⟩ := hm_asymp
  have hm_tendsto := exp_tendsto_sq_mul_log_div_of_rpow hr_lt ⟨cm₂, hcm₂, hm_ev.mono fun _ h ↦ h.2⟩
  obtain ⟨hlam_bdd, hV_pos⟩ := exp_lam_bdd_and_spread_pos (m := m) hσ hlam_nn hlam_sum hlam_exp
  obtain ⟨C_V, hC_V, hV_ev⟩ := exp_spreadTerm_le_of_ge hd hα hσ hlam_nn hlam_sum hlam_exp hm_ge
  obtain ⟨_, _, c₂, hc₂, hexp⟩ := hlam_exp
  let q : ℝ := (β / (d : ℝ) + α / (d : ℝ)) / 2
  have hβαd : β / (d : ℝ) < α / (d : ℝ) := div_lt_div_of_pos_right hβα hd_pos
  have hβd_lt_q : β / (d : ℝ) < q := by dsimp only [q]; linarith
  have hq_lt_αd : q < α / (d : ℝ) := by dsimp only [q]; linarith
  have hq_pos : 0 < q := (div_pos hβ hd_pos).trans hβd_lt_q
  let f₀_fun : X → ℝ := lacunaryFun φ q; let f₀_L2 : Lp ℝ 2 μ := lacunaryLp b q
  obtain ⟨M₀, hM₀⟩ := abs_lacunaryFun_le hq_pos hφ_bdd
  have hR_top : Tendsto (fun n : ℕ ↦ coverageRatio b (lam n) σ n (m n) f₀_L2) atTop atTop := by
    let c_B : ℝ := (σ ^ 2 / (σ ^ 2 + c₂)) ^ 2 * (2 : ℝ) ^ (-2 * q)
    have hc_B_pos : 0 < c_B := by positivity
    have hexp_pos : 0 < 2 * (α - q * (d : ℝ)) / ((d : ℝ) + 2 * α) := by
      have : q * (d : ℝ) < α := (lt_div_iff₀ hd_pos).mp hq_lt_αd; positivity
    refine tendsto_atTop_mono (fun n ↦
      bias_div_spread_le_coverageRatio b (hlam_nn n) σ n (m n) f₀_L2) <|
      tendsto_atTop_mono' atTop ?_ (Tendsto.const_mul_atTop (div_pos hc_B_pos hC_V)
        ((tendsto_rpow_atTop hexp_pos).comp tendsto_natCast_atTop_atTop))
    filter_upwards [eventually_ge_atTop 2, hm_ge, hV_pos, hV_ev] with n hn2 hmn hVn_pos hVn_le
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    set X : ℝ := (n : ℝ) ^ ((d : ℝ) / ((d : ℝ) + 2 * α))
    set J : ℕ := Nat.floor X
    have hJm : J ≤ m n := Nat.floor_le_of_le hmn
    have h1sub_ge : ∀ j ∈ Finset.Ico J (m n),
        (σ ^ 2 / (σ ^ 2 + c₂)) ^ 2 ≤ (1 - nuWeight (lam n) σ n j) ^ 2 := fun j hj ↦ by
      have hnlam_le : (n : ℝ) * lam n j ≤ c₂ :=
        (mul_le_mul_of_nonneg_left ((hexp n hn2 j).2.trans (mul_le_mul_of_nonneg_left
          ((exp_elbow_spec hd hα hn2).2.2.2 j (Finset.mem_Ico.mp hj).1) hc₂.le)) hn_pos.le).trans_eq
          (by field_simp [hn_pos.ne'])
      rw [one_sub_nuWeight (hlam_nn n) hσ]
      exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left (sq_nonneg σ)
        (add_pos_of_pos_of_nonneg (sq_pos_of_pos hσ) (mul_nonneg hn_pos.le (hlam_nn n j)))
        (by linarith)) 2
    have hcoeff_le1 : (σ ^ 2 / (σ ^ 2 + c₂)) ^ 2 ≤ 1 :=
      pow_le_one₀ (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
    have hB_ge : c_B * (n : ℝ) ^ (-2 * q * (d : ℝ) / ((d : ℝ) + 2 * α)) ≤
        biasTerm b (lam n) σ n (m n) f₀_L2 := by
      have hJ_pos : (0 : ℝ) < (J : ℝ) :=
        Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (exp_elbow_spec hd hα hn2).2.1)
      have hpow_ge : (2 : ℝ) ^ (-2 * q) * (n : ℝ) ^ (-2 * q * (d : ℝ) / ((d : ℝ) + 2 * α)) ≤
          (2 * (J : ℝ)) ^ (-2 * q) := by
        have h2X : (2 * X) ^ (-2 * q) =
            (2 : ℝ) ^ (-2 * q) * (n : ℝ) ^ (-2 * q * (d : ℝ) / ((d : ℝ) + 2 * α)) := by
          dsimp only [X]; rw [Real.mul_rpow zero_le_two (by positivity),
            ← Real.rpow_mul hn_pos.le]; congr 2; ring
        rw [← h2X]
        exact Real.rpow_le_rpow_of_nonpos (by positivity)
          (by linarith [Nat.floor_le (by positivity : (0 : ℝ) ≤ X)]) (by linarith)
      have htail_nn : 0 ≤ ∑' j : ℕ, if m n ≤ j then ⟪f₀_L2, b j⟫_ℝ ^ 2 else 0 :=
        tsum_nonneg fun _ ↦ by split_ifs <;> positivity
      have hsum_nn :
          0 ≤ ∑ j ∈ Finset.range J, (1 - nuWeight (lam n) σ n j) ^ 2 * ⟪f₀_L2, b j⟫_ℝ ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      have hmid1 := mul_le_mul_of_nonneg_left
        (hpow_ge.trans (tail_sq_lacunaryLp_ge b hq_pos (exp_elbow_spec hd hα hn2).2.1))
        (sq_nonneg (σ ^ 2 / (σ ^ 2 + c₂)))
      rw [exp_tsum_ite_ge_eq_sum_Ico_add_tsum (exp_summable_inner_sq b f₀_L2) hJm, mul_add] at hmid1
      have hmid2 :
          (σ ^ 2 / (σ ^ 2 + c₂)) ^ 2 * (∑ j ∈ Finset.Ico J (m n), ⟪f₀_L2, b j⟫_ℝ ^ 2) +
              (σ ^ 2 / (σ ^ 2 + c₂)) ^ 2 * (∑' j : ℕ, if m n ≤ j then ⟪f₀_L2, b j⟫_ℝ ^ 2 else 0) ≤
            (∑ j ∈ Finset.Ico J (m n), (1 - nuWeight (lam n) σ n j) ^ 2 * ⟪f₀_L2, b j⟫_ℝ ^ 2) +
              (∑' j : ℕ, if m n ≤ j then ⟪f₀_L2, b j⟫_ℝ ^ 2 else 0) :=
        add_le_add (by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j hj ↦
          mul_le_mul_of_nonneg_right (h1sub_ge j hj) (sq_nonneg _))
          (mul_le_of_le_one_left htail_nn hcoeff_le1)
      have hmid := hmid1.trans hmid2
      rw [biasTerm_def, ← Finset.sum_range_add_sum_Ico _ hJm]; dsimp only [c_B]; linarith
    refine le_trans ?_
      (div_le_div₀ (biasTerm_nonneg b (lam n) σ n (m n) f₀_L2) hB_ge hVn_pos hVn_le)
    dsimp only [Function.comp_apply]
    rw [show c_B * (n : ℝ) ^ (-2 * q * (d : ℝ) / ((d : ℝ) + 2 * α)) /
        (C_V * (n : ℝ) ^ (-2 * α / ((d : ℝ) + 2 * α))) =
      c_B / C_V * ((n : ℝ) ^ (-2 * q * (d : ℝ) / ((d : ℝ) + 2 * α)) /
        (n : ℝ) ^ (-2 * α / ((d : ℝ) + 2 * α))) by ring, ← Real.rpow_sub hn_pos,
      show -2 * q * (d : ℝ) / ((d : ℝ) + 2 * α) - -2 * α / ((d : ℝ) + 2 * α) =
        2 * (α - q * (d : ℝ)) / ((d : ℝ) + 2 * α) by ring]
  exact ⟨f₀_fun, f₀_L2, measurable_lacunaryFun hq_pos hφ_meas hφ_bdd, ⟨M₀, hM₀⟩,
    lacunaryLp_ae_eq_lacunaryFun b hq_pos hφ_ae hφ_bdd, inSobolevSpace_lacunaryLp b hq_pos hβd_lt_q,
    fun M hM ↦ theorem_coverage_part3_general b hCφ hφ_meas hφ_ae hφ_bdd
      (measurable_lacunaryFun hq_pos hφ_meas hφ_bdd) hM₀ f₀_L2
      (lacunaryLp_ae_eq_lacunaryFun b hq_pos hφ_ae hφ_bdd)
      hlam_anti hlam_nn hlam_sum hlam_bdd hσ hγ0 hm_tendsto hV_pos hR_top hM⟩

/-- **Exponential UQ (`c:expuq`, credible radius upper bound, Appendix B.4, line 1064)**:
when $m_n \ge n^{d/(d+2\alpha)}$ eventually and $m_n^2 n^{-1} \log n \to 0$, there exists $C > 0$
independent of $f_0$ such that for every measurable $f_0 : \mathcal{X} \to \mathbb{R}$,
$\mathrm{P}_0(\rho_n \le C n^{-\alpha/(d + 2\alpha)}) \to 1$. -/
theorem corollary_expuq_radius (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {φ : ℕ → X → ℝ} {Cφ : ℝ}
    (hCφ : 0 < Cφ) (hφ_meas : ∀ j, Measurable (φ j))
    (hφ_ae : ∀ j, (b j : X → ℝ) =ᵐ[μ] φ j) (hφ_bdd : ∀ j x, |φ j x| ≤ Cφ)
    {d : ℕ} (hd : 0 < d) {α : ℝ} (hα : 0 < α)
    {m : ℕ → ℕ} {lam : ℕ → ℕ → ℝ} (hlam_nn : ∀ n j, 0 ≤ lam n j)
    (hlam_sum : ∀ n, Summable (lam n))
    (hlam_exp : ∃ c₁ > 0, ∃ c₂ > 0, ∀ n ≥ 2, ∀ j : ℕ,
      c₁ * Real.exp (-expRescaling d α n * ((j + 1 : ℝ) ^ (1 / (d : ℝ)))) ≤ lam n j ∧
        lam n j ≤ c₂ * Real.exp (-expRescaling d α n * ((j + 1 : ℝ) ^ (1 / (d : ℝ)))))
    {σ : ℝ} (hσ : 0 < σ) {γ : ℝ} (hγ0 : 0 < γ)
    (hm_ge : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ ((d : ℝ) / ((d : ℝ) + 2 * α)) ≤ (m n : ℝ))
    (hm_tendsto : Tendsto (fun n : ℕ ↦ (m n : ℝ) ^ 2 * Real.log n / n) atTop (𝓝 0)) :
    ∃ C > 0, ∀ (f₀ : X → ℝ), Measurable f₀ →
      Tendsto
        (fun n : ℕ ↦ (obsMeasure μ σ f₀ n).real
          {ω | credibleRadius b (lam n) σ φ (m n) ω.1 ω.2 γ ≤
            C * (n : ℝ) ^ (-α / ((d : ℝ) + 2 * α))})
        atTop (𝓝 1) := by
  obtain ⟨C_V, hC_V, hV_ev⟩ := exp_spreadTerm_le_of_ge hd hα hσ hlam_nn hlam_sum hlam_exp hm_ge
  let c_up : ℝ := credibleRadiusUpperConst σ γ
  have hc_up : 0 < c_up := credibleRadiusUpperConst_pos σ hγ0
  let C : ℝ := Real.sqrt (c_up * C_V)
  refine ⟨C, Real.sqrt_pos.mpr (mul_pos hc_up hC_V), fun f₀ hf₀ ↦
    tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (theorem_radius_upper_event_tendsto b hCφ hφ_meas hφ_ae hφ_bdd hlam_nn hlam_sum
        hσ hγ0 hm_tendsto hf₀) tendsto_const_nhds ?_ ?_⟩
  · filter_upwards [eventually_ge_atTop 1, hV_ev] with n hn1 hVn
    have : IsProbabilityMeasure (obsMeasure μ σ f₀ n) := isProbabilityMeasure_obsMeasure μ σ hf₀ n
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    refine measureReal_mono fun ω hω ↦ ?_
    change credibleRadius b (lam n) σ φ (m n) ω.1 ω.2 γ ≤ C * (n : ℝ) ^ (-α / ((d : ℝ) + 2 * α))
    have hsq : credibleRadius b (lam n) σ φ (m n) ω.1 ω.2 γ ^ 2 ≤
        (C * (n : ℝ) ^ (-α / ((d : ℝ) + 2 * α))) ^ 2 := by
      rw [show (C * (n : ℝ) ^ (-α / ((d : ℝ) + 2 * α))) ^ 2 =
          c_up * (C_V * (n : ℝ) ^ (-2 * α / ((d : ℝ) + 2 * α))) by
        rw [mul_pow, Real.sq_sqrt (mul_pos hc_up hC_V).le, ← mul_assoc,
          ← Real.rpow_natCast ((n : ℝ) ^ (-α / ((d : ℝ) + 2 * α))) 2,
          ← Real.rpow_mul hn_pos.le, Nat.cast_ofNat]; congr 2; ring]
      exact hω.trans (mul_le_mul_of_nonneg_left hVn hc_up.le)
    have hcr_nn := credibleRadius_nonneg b (lam n) σ φ (m n) ω.1 ω.2 γ
    have hrhs_nn : 0 ≤ C * (n : ℝ) ^ (-α / ((d : ℝ) + 2 * α)) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hn_pos.le _)
    by_contra hlt; push Not at hlt; nlinarith
  · filter_upwards with n
    have : IsProbabilityMeasure (obsMeasure μ σ f₀ n) := isProbabilityMeasure_obsMeasure μ σ hf₀ n
    simp

end CorollaryExpUQ

end Papers.arxiv_2212_11031
