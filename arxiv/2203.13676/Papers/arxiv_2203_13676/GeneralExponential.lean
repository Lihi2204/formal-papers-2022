module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yusuke Imai, "Differential and Integral
   Calculus of Sequence", arXiv:2203.13676 (v4), https://arxiv.org/abs/2203.13676. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_13676.Defs
public import Papers.arxiv_2203_13676.Exponential
public import PaperLib.Analysis.Asymptotics.GevreyBorel.BorelSummation
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import PaperLib.Combinatorics.Enumerative.FubiniPolynomial
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General Sequence Exponential Functions (`GeneralExponential`)

Right and left sequence versions $\{a_n[e^{\alpha x}]\}_R = \{(1+\alpha)^n\}$ and
$\{a_n[e^{\alpha x}]\}_L = \{(1-\alpha)^{-n}\}$ of $e^{\alpha x}$, differential equations,
uniqueness, exponent laws, inverse relation, finite left-Maclaurin expansions, and right
Maclaurin series via ordinary convergence and Borel summation, formalizing Section 5.3 of Yusuke
Imai, *Differential and Integral Calculus of Sequence* (`arXiv:2203.13676v4`).

## Main declarations

* `Papers.arxiv_2203_13676.seqGenExpR`, `rightDiff_seqGenExpR`, `seqGenExpR_unique`,
  `seqGenExpR_mul_law`, `seqGenExpR_eq_sum_seqXDivFactL`, `seqGenExpR_hasSum_seqXDivFactL`.
* `Papers.arxiv_2203_13676.abs_div_one_add_lt_one_iff`, `div_one_add_lt_one_iff`,
  `seqGenExpR_rightMaclaurin_hasSum`, `seqGenExpR_rightMaclaurin_not_summable_neg_two_thirds`.
* `Papers.arxiv_2203_13676.genExpBorelTransform`, `hasBorelSum_choose_add_mul_pow`,
  `seqGenExpR_rightMaclaurin_hasBorelSum`, `seqGenExpR_rightMaclaurin_neg_two_thirds_hasBorelSum`,
  `seqGenExpR_rightMaclaurin_not_hasBorelSum_neg_two`.
* `Papers.arxiv_2203_13676.seqGenExpL`, `leftDiff_seqGenExpL`, `seqGenExpL_unique`,
  `seqGenExpL_mul_law`, `seqGenExpR_inv_eq_seqGenExpL`, `seqGenExpR_mul_seqGenExpL`.
* `Papers.arxiv_2203_13676.seqGenExpL_eq_sum_seqXDivFactL`, `seqGenExpL_hasSum_seqXDivFactL`,
  `prop_genExpL_leftMaclaurin_l1288_counterexample`.
* `Papers.arxiv_2203_13676.seqGenExpL_rightMaclaurin_hasSum`,
  `seqGenExpL_rightMaclaurin_hasBorelSum`, `seqGenExpL_rightMaclaurin_not_hasBorelSum_two`.

## Source correspondence

* Section 5.3.1 (`main.tex:1164-1239`): Def. `\ref{def_ex_gene1}`, Eq. `main.tex:1169`, exponent
  law (`main.tex:1186-1191`), left Maclaurin (`main.tex:1195-1210`), and right Maclaurin / Borel
  summation (`main.tex:1213-1238`).
* Section 5.3.2 (`main.tex:1247-1317`): Def. `\ref{def_ex_gene2}`, Eq. `main.tex:1250`, exponent
  law & inverse (`main.tex:1262-1277`), left Maclaurin (`main.tex:1283-1298`), and right
  Maclaurin / Borel summation (`main.tex:1301-1316`).

## Formalization Notes

* `main.tex:1231-1234` states $|\alpha| < 1$ for ordinary convergence of the right Maclaurin
  series of $\{a_n[e^{\alpha x}]\}_R$. Since $|\alpha / (1 + \alpha)| < 1 \iff \alpha > -1/2$, the
  series diverges for $-1 < \alpha \le -1/2$
  (`seqGenExpR_rightMaclaurin_not_summable_neg_two_thirds` at $\alpha = -2/3$).
* `main.tex:1235` claims Borel summability for all $\alpha \neq -1$. Since
  $\alpha / (1 + \alpha) < 1 \iff \alpha > -1$, Borel summation requires $\alpha > -1$ and fails
  at $\alpha = -2 \neq -1$ (`seqGenExpR_rightMaclaurin_not_hasBorelSum_neg_two`). Likewise, the
  right Maclaurin series for $\{a_n[e^{\alpha x}]\}_L$ (`main.tex:1301-1316`) converges ordinarily
  for $|\alpha| < 1$ and is Borel summable only for $\alpha < 1$, failing at $\alpha = 2 \neq 1$
  (`seqGenExpL_rightMaclaurin_not_hasBorelSum_two`).
* `main.tex:1288` prints $\left(\frac{\alpha+1}{\alpha}\right)^4$ instead of
  $\left(\frac{\alpha}{1-\alpha}\right)^4$; at $\alpha = 1/2$, $m = 4$ this sums to $96 \neq 16$
  (`prop_genExpL_leftMaclaurin_l1288_counterexample`).
* `main.tex:1294,1302,1312` print $\{a_n[e^{\alpha x}]\}_R$ in prose before displaying equations
  for $\{a_n[e^{\alpha x}]\}_L$.
-/

namespace Papers.arxiv_2203_13676

public section

open scoped Topology

private lemma hasSum_of_support_subset {R : Type*} [AddCommMonoid R] [TopologicalSpace R]
    {f : ℕ → R} {s₀ : Finset ℕ} (hzero : ∀ k, k ∉ s₀ → f k = 0) :
    HasSum f (∑ k ∈ s₀, f k) := by
  rw [HasSum]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop s₀] with s hs
  exact Finset.sum_subset hs fun k _ hk ↦ hzero k hk

private lemma choose_mul_choose_sum (d k : ℕ) :
    ∑ j ∈ Finset.range (d + 1), (d.choose j : ℝ) * (k.choose j : ℝ) =
      ((k + d).choose k : ℝ) := by
  have hv := Nat.add_choose_eq d k k
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.add_comm d k] at hv
  have hsym : ∑ m ∈ Finset.range (k + 1), d.choose m * k.choose (k - m) =
      ∑ m ∈ Finset.range (k + 1), d.choose m * k.choose m :=
    Finset.sum_congr rfl fun m hm ↦ by rw [Nat.choose_symm (Finset.mem_range_succ_iff.mp hm)]
  rw [hsym] at hv
  have h1 : ∑ j ∈ Finset.range (k + 1), d.choose j * k.choose j =
      ∑ j ∈ Finset.range (max d k + 1), d.choose j * k.choose j :=
    Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_right d k)))
      fun j _ hj ↦ by
        rw [Finset.mem_range, not_lt] at hj
        rw [Nat.choose_eq_zero_of_lt hj, mul_zero]
  have h2 : ∑ j ∈ Finset.range (d + 1), d.choose j * k.choose j =
      ∑ j ∈ Finset.range (max d k + 1), d.choose j * k.choose j :=
    Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_left d k)))
      fun j _ hj ↦ by
        rw [Finset.mem_range, not_lt] at hj
        rw [Nat.choose_eq_zero_of_lt hj, zero_mul]
  exact_mod_cast (by rw [h2, ← h1, ← hv] :
    ∑ j ∈ Finset.range (d + 1), d.choose j * k.choose j = (k + d).choose k)

private lemma hasSum_choose_add_mul_pow_div_factorial (d : ℕ) (t : ℝ) :
    HasSum (fun k : ℕ ↦ ((k + d).choose k : ℝ) * (t ^ k / (k.factorial : ℝ)))
      (Real.exp t *
        ∑ j ∈ Finset.range (d + 1), (d.choose j : ℝ) * t ^ j / (j.factorial : ℝ)) := by
  have hexp : HasSum (fun i : ℕ ↦ t ^ i / (i.factorial : ℝ)) (Real.exp t) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact (Real.summable_pow_div_factorial t).hasSum
  let u : ℕ → ℕ → ℝ := fun j k ↦
    (d.choose j : ℝ) * (k.choose j : ℝ) * (t ^ k / (k.factorial : ℝ))
  have hterm : ∀ j ∈ Finset.range (d + 1),
      HasSum (u j) ((d.choose j : ℝ) * t ^ j / (j.factorial : ℝ) * Real.exp t) := by
    intro j _
    have hmul := hexp.mul_left ((d.choose j : ℝ) * (t ^ j / (j.factorial : ℝ)))
    have hzero : ∑ s ∈ Finset.range j, u j s = 0 := Finset.sum_eq_zero fun s hs ↦ by
      simp [u, Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hs)]
    have hshift : HasSum (fun m : ℕ ↦ u j (m + j))
        ((d.choose j : ℝ) * t ^ j / (j.factorial : ℝ) * Real.exp t -
          ∑ s ∈ Finset.range j, u j s) := by
      rw [hzero, sub_zero]
      refine hmul.congr_fun (fun m ↦ ?_) |>.trans_eq (congrArg nhds (by ring))
      have hch := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left j m)
      have hchR : ((m + j).choose j : ℝ) * (j.factorial : ℝ) * (m.factorial : ℝ) =
          ((m + j).factorial : ℝ) := by
        simpa [Nat.add_sub_cancel] using congrArg (Nat.cast (R := ℝ)) hch
      have hjfac : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
      have hmfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
      have hmjfac : ((m + j).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (m + j).factorial_ne_zero
      have hpow : t ^ (m + j) = t ^ j * t ^ m := by rw [add_comm m j, pow_add]
      dsimp only [u]
      rw [hpow]
      field_simp [hjfac, hmfac, hmjfac]
      rw [← hchR]
      ring
    exact (hasSum_nat_add_iff' j).mp hshift
  refine (hasSum_sum hterm).congr_fun (fun k ↦ ?_) |>.trans_eq (congrArg nhds ?_)
  · dsimp only [u]
    rw [← Finset.sum_mul, choose_mul_choose_sum]
  · rw [← Finset.sum_mul]
    ring

private lemma tendsto_exp_neg_mul_pow_atTop {c : ℝ} (hc : 0 < c) (j : ℕ) :
    Filter.Tendsto (fun R : ℝ ↦ Real.exp (-c * R) * R ^ j) Filter.atTop (𝓝 0) := by
  have hlim : Filter.Tendsto (fun R : ℝ ↦ (c * R) ^ j * Real.exp (-(c * R)))
      Filter.atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero j).comp (Filter.tendsto_id.const_mul_atTop hc)
  have hmul := hlim.const_mul (c⁻¹ ^ j)
  rw [mul_zero] at hmul
  refine hmul.congr fun R ↦ ?_
  have hc0 : c ≠ 0 := hc.ne'
  rw [mul_pow, neg_mul, inv_pow]
  field_simp [hc0]

private lemma hasDerivAt_neg_exp_neg_mul (c ξ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ -Real.exp (-c * t)) (c * Real.exp (-c * ξ)) ξ := by
  have hlin : HasDerivAt (fun t : ℝ ↦ -c * t) (-c) ξ := by
    simpa using (hasDerivAt_id ξ).const_mul (-c)
  have h1 : HasDerivAt (fun t : ℝ ↦ -Real.exp (-c * t)) (-(Real.exp (-c * ξ) * -c)) ξ :=
    ((Real.hasDerivAt_exp (-c * ξ)).comp ξ hlin).neg
  convert h1 using 1
  ring

private lemma tendsto_integral_exp_neg_mul_pow {c : ℝ} (hc : 0 < c) (j : ℕ) :
    Filter.Tendsto (fun R : ℝ ↦ ∫ ξ in (0 : ℝ)..R, Real.exp (-c * ξ) * ξ ^ j)
      Filter.atTop (𝓝 ((j.factorial : ℝ) / c ^ (j + 1))) := by
  have hc0 : c ≠ 0 := hc.ne'
  induction j with
  | zero =>
    have hFTC : ∀ R : ℝ,
        (∫ ξ in (0 : ℝ)..R, Real.exp (-c * ξ) * ξ ^ 0) = -Real.exp (-c * R) / c + 1 / c := by
      intro R
      have hderiv : ∀ ξ ∈ Set.uIcc (0 : ℝ) R,
          HasDerivAt (fun t : ℝ ↦ -Real.exp (-c * t) / c) (Real.exp (-c * ξ) * ξ ^ 0) ξ := by
        intro ξ _
        convert (hasDerivAt_neg_exp_neg_mul c ξ).div_const c using 1
        rw [pow_zero, mul_one]
        field_simp [hc0]
      have hint : IntervalIntegrable (fun ξ : ℝ ↦ Real.exp (-c * ξ) * ξ ^ 0)
          MeasureTheory.volume 0 R :=
        (by fun_prop : Continuous fun ξ : ℝ ↦ Real.exp (-c * ξ) * ξ ^ 0).intervalIntegrable 0 R
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
      simp; ring
    have h0 : Filter.Tendsto (fun R : ℝ ↦ -Real.exp (-c * R) / c) Filter.atTop (𝓝 0) := by
      simpa using (tendsto_exp_neg_mul_pow_atTop hc 0).neg.div_const c
    rw [Nat.factorial_zero, Nat.cast_one, pow_one]
    exact (by simpa using h0.add_const (1 / c) :
      Filter.Tendsto (fun R ↦ -Real.exp (-c * R) / c + 1 / c) Filter.atTop (𝓝 (1 / c))).congr
      fun R ↦ by simpa using (hFTC R).symm
  | succ j ih =>
    have hFTC : ∀ R : ℝ,
        (∫ ξ in (0 : ℝ)..R, Real.exp (-c * ξ) * ξ ^ (j + 1)) =
          ((j + 1 : ℝ) / c) * (∫ ξ in (0 : ℝ)..R, Real.exp (-c * ξ) * ξ ^ j) -
            Real.exp (-c * R) * R ^ (j + 1) / c := by
      intro R
      have hderiv : ∀ ξ ∈ Set.uIcc (0 : ℝ) R,
          HasDerivAt (fun t : ℝ ↦ -Real.exp (-c * t) * t ^ (j + 1) / c)
            (Real.exp (-c * ξ) * ξ ^ (j + 1) -
              ((j + 1 : ℝ) / c) * (Real.exp (-c * ξ) * ξ ^ j)) ξ := by
        intro ξ _
        convert (((hasDerivAt_neg_exp_neg_mul c ξ).mul
          (hasDerivAt_pow (j + 1) ξ)).div_const c) using 1
        push_cast; field_simp [hc0]; ring
      have hint1 : IntervalIntegrable (fun ξ : ℝ ↦ Real.exp (-c * ξ) * ξ ^ (j + 1))
          MeasureTheory.volume 0 R :=
        (by fun_prop : Continuous fun ξ : ℝ ↦
          Real.exp (-c * ξ) * ξ ^ (j + 1)).intervalIntegrable 0 R
      have hint2 : IntervalIntegrable
          (fun ξ : ℝ ↦ ((j + 1 : ℝ) / c) * (Real.exp (-c * ξ) * ξ ^ j))
          MeasureTheory.volume 0 R :=
        (by fun_prop : Continuous fun ξ : ℝ ↦
          ((j + 1 : ℝ) / c) * (Real.exp (-c * ξ) * ξ ^ j)).intervalIntegrable 0 R
      have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint1.sub hint2)
      rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul] at hsub
      simp only [ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, zero_pow,
        mul_zero, zero_div, sub_zero] at hsub
      rw [eq_add_of_sub_eq' hsub]; ring
    have hlim : Filter.Tendsto
        (fun R : ℝ ↦ ((j + 1 : ℝ) / c) * (∫ ξ in (0 : ℝ)..R, Real.exp (-c * ξ) * ξ ^ j) -
          Real.exp (-c * R) * R ^ (j + 1) / c)
        Filter.atTop (𝓝 (((j + 1 : ℝ) / c) * ((j.factorial : ℝ) / c ^ (j + 1)) - 0)) := by
      simpa [zero_div] using (ih.const_mul ((j + 1 : ℝ) / c)).sub
        ((tendsto_exp_neg_mul_pow_atTop hc (j + 1)).div_const c)
    have hval : ((j + 1 : ℝ) / c) * ((j.factorial : ℝ) / c ^ (j + 1)) - 0 =
        ((j + 1).factorial : ℝ) / c ^ (j + 2) := by
      rw [sub_zero, Nat.factorial_succ, Nat.cast_mul, pow_succ]; push_cast; field_simp [hc0]; ring
    rw [hval] at hlim
    exact hlim.congr fun R ↦ (hFTC R).symm

private lemma intervalIntegral_sum_range (f : ℕ → ℝ → ℝ) (hf : ∀ j, Continuous (f j))
    (n : ℕ) (a b : ℝ) :
    Continuous (fun ξ ↦ ∑ j ∈ Finset.range n, f j ξ) ∧
      (∫ ξ in a..b, ∑ j ∈ Finset.range n, f j ξ) =
        ∑ j ∈ Finset.range n, ∫ ξ in a..b, f j ξ := by
  induction n with
  | zero => simp [continuous_const]
  | succ n ih =>
    simp_rw [Finset.sum_range_succ]
    refine ⟨ih.1.add (hf n), ?_⟩
    rw [intervalIntegral.integral_add
      (ih.1.intervalIntegrable a b) ((hf n).intervalIntegrable a b), ih.2]

private lemma tendsto_sum_range {f : ℕ → ℝ → ℝ} {l : ℕ → ℝ} (n : ℕ)
    (hf : ∀ j < n, Filter.Tendsto (f j) Filter.atTop (𝓝 (l j))) :
    Filter.Tendsto (fun R : ℝ ↦ ∑ j ∈ Finset.range n, f j R) Filter.atTop
      (𝓝 (∑ j ∈ Finset.range n, l j)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp_rw [Finset.sum_range_succ]
    exact (ih fun j hj ↦ hf j (Nat.lt_succ_of_lt hj)).add (hf n (Nat.lt_succ_self n))

private lemma not_hasBorelSum_two_pow (B : ℝ → ℝ) (S : ℝ) :
    ¬ Asymptotics.HasBorelSum (fun k : ℕ ↦ (2 : ℝ) ^ k) B S := by
  rintro ⟨⟨ρ, hρ, hs⟩, hB, -, hlim⟩
  have hev : B =ᶠ[𝓝 (0 : ℝ)] fun ξ : ℝ ↦ Real.exp (2 * ξ) := by
    refine Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds (0 : ℝ) hρ) fun ξ hξ ↦ ?_
    have hξ' : |ξ| < ρ := by simpa [Real.dist_eq] using hξ
    have hBξ : HasSum (fun k : ℕ ↦ (2 * ξ) ^ k / (k.factorial : ℝ)) (B ξ) := by
      refine (hs ξ hξ').congr_fun fun k ↦ ?_
      rw [smul_eq_mul, div_mul_eq_mul_div, ← mul_pow, mul_comm ξ 2]
    have hexp : HasSum (fun k : ℕ ↦ (2 * ξ) ^ k / (k.factorial : ℝ)) (Real.exp (2 * ξ)) := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
      exact (Real.summable_pow_div_factorial (2 * ξ)).hasSum
    exact hBξ.unique hexp
  have hexp_an : AnalyticOnNhd ℝ (fun ξ : ℝ ↦ Real.exp (2 * ξ)) (Set.Ici 0) :=
    fun _ _ ↦ by fun_prop
  have heq : Set.EqOn B (fun ξ : ℝ ↦ Real.exp (2 * ξ)) (Set.Ici 0) :=
    hB.eqOn_of_preconnected_of_eventuallyEq hexp_an isPreconnected_Ici Set.self_mem_Ici hev
  have hint_eq : ∀ᶠ R : ℝ in Filter.atTop,
      (∫ ξ in (0 : ℝ)..R, Real.exp (-ξ) • B ξ) = Real.exp R - 1 := by
    refine (Filter.eventually_ge_atTop (0 : ℝ)).mono fun R hR ↦ ?_
    have hcongr : ∫ ξ in (0 : ℝ)..R, Real.exp (-ξ) • B ξ =
        ∫ ξ in (0 : ℝ)..R, Real.exp ξ := by
      refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
      rw [Set.uIcc_of_le hR] at hξ
      rw [smul_eq_mul, heq hξ.1, ← Real.exp_add]
      congr 1
      ring
    have hderiv : ∀ ξ ∈ Set.uIcc (0 : ℝ) R, HasDerivAt Real.exp (Real.exp ξ) ξ :=
      fun ξ _ ↦ Real.hasDerivAt_exp ξ
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Real.continuous_exp.intervalIntegrable 0 R), Real.exp_zero]
  have hlim_exp : Filter.Tendsto (fun R : ℝ ↦ Real.exp R - 1) Filter.atTop (𝓝 S) :=
    hlim.congr' hint_eq
  have hlt1 : ∀ᶠ R : ℝ in Filter.atTop, Real.exp R - 1 < S + 1 :=
    hlim_exp (gt_mem_nhds (by linarith))
  have hlt2 : ∀ᶠ R : ℝ in Filter.atTop, S + 2 < Real.exp R :=
    Real.tendsto_exp_atTop.eventually_gt_atTop (S + 2)
  obtain ⟨R, h1, h2⟩ := (hlt1.and hlt2).exists
  linarith

/-! ### Section 5.3.1: Right Sequence Version of `e^{α x}` -/

/-- Right sequence version $\{a_n[e^{\alpha x}]\}_R = \{(1 + \alpha)^n\}$ of the general
exponential function $e^{\alpha x}$. -/
def seqGenExpR {R : Type*} [Ring R] (α : R) (n : ℕ) : R :=
  (1 + α) ^ n

/-- Definitional unfolding of `seqGenExpR`. -/
lemma seqGenExpR_def {R : Type*} [Ring R] (α : R) :
    seqGenExpR α = fun n : ℕ ↦ (1 + α) ^ n := by
  rfl

/-- Evaluation of `seqGenExpR` at index `n`. -/
@[simp]
lemma seqGenExpR_apply {R : Type*} [Ring R] (α : R) (n : ℕ) :
    seqGenExpR α n = (1 + α) ^ n := by
  rfl

/-- Specialization at $\alpha = 1$: $\{a_n[e^{1 \cdot x}]\}_R = \{a_n[e^x]\}_R$. -/
theorem seqGenExpR_one_eq_seqExpR {R : Type*} [Ring R] :
    seqGenExpR (1 : R) = seqExpR (R := R) := by
  ext n
  rw [seqGenExpR_apply, seqExpR_apply, one_add_one_eq_two]

/-- Specialization at $\alpha = -1$: $\{a_n[e^{-x}]\}_R = \{a_n[e^{-x}]\}^{\mathrm{nat}}$. -/
theorem seqGenExpR_neg_one_eq_seqExpNegNat {R : Type*} [Ring R] :
    seqGenExpR (-1 : R) = seqExpNegNat (R := R) := by
  ext n
  rw [seqGenExpR_apply, seqExpNegNat_apply, add_neg_cancel]
  cases n <;> simp

/-- Defining right-differential equation
$\mathcal{D}_R \{a_n[e^{\alpha x}]\}_R = \alpha \{a_n[e^{\alpha x}]\}_R$. -/
theorem rightDiff_seqGenExpR {R : Type*} [Ring R] (α : R) :
    rightDiff (seqGenExpR α) = α • seqGenExpR α := by
  ext n
  rw [rightDiff_apply, Pi.smul_apply, smul_eq_mul, seqGenExpR_apply, seqGenExpR_apply, pow_succ']
  conv_lhs => rhs; rw [← one_mul ((1 + α) ^ n)]
  rw [← sub_mul, add_sub_cancel_left]

/-- Uniqueness up to the initial term $a_0$ of solutions to
$\mathcal{D}_R \{a_n\} = \alpha \{a_n\}$. -/
theorem seqGenExpR_unique {R : Type*} [Ring R] {α : R} {a : ℕ → R}
    (ha : rightDiff a = α • a) (n : ℕ) :
    a n = seqGenExpR α n * a 0 := by
  induction n with
  | zero => simp [seqGenExpR_apply]
  | succ n ih =>
    have hstep := congrFun ha n
    rw [rightDiff_apply, Pi.smul_apply, smul_eq_mul, sub_eq_iff_eq_add] at hstep
    rw [hstep]
    conv_lhs => rhs; rw [← one_mul (a n)]
    rw [← add_mul, add_comm α 1, ih, seqGenExpR_apply, seqGenExpR_apply, pow_succ', mul_assoc]

/-- Normalized uniqueness: if $\mathcal{D}_R \{a_n\} = \alpha \{a_n\}$ and $a_0 = 1$, then
$a = \{a_n[e^{\alpha x}]\}_R$. -/
theorem seqGenExpR_eq_of_rightDiff {R : Type*} [Ring R] {α : R} {a : ℕ → R}
    (ha : rightDiff a = α • a) (ha0 : a 0 = 1) : a = seqGenExpR α := by
  ext n
  rw [seqGenExpR_unique ha n, ha0, mul_one]

/-- Law of exponents for the right general exponential sequence in a commutative ring:
$\{a_n[e^{(\alpha + \beta + \alpha\beta) x}]\}_R =
\{a_n[e^{\alpha x}]\}_R \{a_n[e^{\beta x}]\}_R$. -/
theorem seqGenExpR_mul_law {R : Type*} [CommRing R] (α β : R) :
    seqGenExpR (α + β + α * β) = seqGenExpR α * seqGenExpR β := by
  ext n
  rw [Pi.mul_apply, seqGenExpR_apply, seqGenExpR_apply, seqGenExpR_apply, ← mul_pow]
  congr 1
  ring

/-- Left sequence Maclaurin finite-sum identity for $\{a_n[e^{\alpha x}]\}_R$:
$\{a_n[e^{\alpha x}]\}_R(m) = \sum_{k=0}^m \alpha^k \{a_n[x^k/k!]\}_L(m)$. -/
theorem seqGenExpR_eq_sum_seqXDivFactL {R : Type*} [Ring R] (α : R) (m : ℕ) :
    seqGenExpR α m = ∑ k ∈ Finset.range (m + 1), α ^ k * seqXDivFactL (R := R) k m := by
  have hpow := (Commute.one_right α).add_pow m
  rw [add_comm α 1, ← seqGenExpR_apply α m] at hpow
  rw [hpow]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [one_pow, mul_one, seqXDivFactL_apply]

/-- Left sequence Maclaurin series for $\{a_n[e^{\alpha x}]\}_R$:
$\{a_n[e^{\alpha x}]\}_R = \sum_{k=0}^\infty \alpha^k \{a_n[x^k/k!]\}_L$. -/
theorem seqGenExpR_hasSum_seqXDivFactL {R : Type*} [Ring R] [TopologicalSpace R]
    (α : R) (m : ℕ) :
    HasSum (fun k : ℕ ↦ α ^ k * seqXDivFactL (R := R) k m) (seqGenExpR α m) := by
  rw [seqGenExpR_eq_sum_seqXDivFactL α m]
  refine hasSum_of_support_subset fun k hk ↦ ?_
  rw [Finset.mem_range, not_lt] at hk
  rw [seqXDivFactL_apply, Nat.choose_eq_zero_of_lt hk, Nat.cast_zero, mul_zero]

/-- Sharp ordinary-convergence criterion for the right Maclaurin series of
$\{a_n[e^{\alpha x}]\}_R$: $\left|\frac{\alpha}{1 + \alpha}\right| < 1 \iff \alpha > -\frac{1}{2}$
for $\alpha \neq -1$. -/
lemma abs_div_one_add_lt_one_iff {α : ℝ} (h : α ≠ -1) :
    |α / (1 + α)| < 1 ↔ -(1 / 2 : ℝ) < α := by
  have h1α : 1 + α ≠ 0 := by intro h0; apply h; linarith
  rw [abs_div, div_lt_one (abs_pos.mpr h1α)]
  rcases lt_or_gt_of_ne h1α with hneg | hpos
  · rw [abs_of_neg hneg, abs_of_neg (by linarith : α < 0)]
    constructor <;> intro hk <;> linarith
  · rw [abs_of_pos hpos, abs_lt]
    constructor
    · intro hk; linarith
    · intro hk; constructor <;> linarith

/-- Sharp Borel-summability criterion for the right Maclaurin series of
$\{a_n[e^{\alpha x}]\}_R$: $\frac{\alpha}{1 + \alpha} < 1 \iff \alpha > -1$
for $\alpha \neq -1$. -/
lemma div_one_add_lt_one_iff {α : ℝ} (h : α ≠ -1) :
    α / (1 + α) < 1 ↔ -1 < α := by
  have h1α : 1 + α ≠ 0 := by intro h0; apply h; linarith
  have heq : 1 - α / (1 + α) = (1 + α)⁻¹ := by field_simp [h1α]; ring
  constructor
  · intro hlt
    have hpos : 0 < 1 + α := inv_pos.mp (by linarith [heq])
    linarith
  · intro hgt
    have hinv : 0 < (1 + α)⁻¹ := inv_pos.mpr (by linarith)
    linarith [heq]

private lemma hasSum_seqXDivFactR_mul_pow {z : ℝ} (hz : |z| < 1) (m : ℕ) :
    HasSum (fun k : ℕ ↦ z ^ k * seqXDivFactR (R := ℝ) k m) ((1 - z)⁻¹ ^ m) := by
  rcases m with _ | d
  · rw [pow_zero]
    have hzero : ∀ k, k ∉ ({0} : Finset ℕ) → z ^ k * seqXDivFactR (R := ℝ) k 0 = 0 := by
      intro k hk
      rw [Finset.mem_singleton] at hk
      rw [seqXDivFactR_apply_pos (Nat.pos_of_ne_zero hk), Nat.zero_add,
        Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
    simpa using hasSum_of_support_subset hzero
  · refine (Real.hasSum_choose_add_mul_pow d hz).congr_fun fun k ↦ ?_
    rcases k with _ | k
    · simp
    · rw [seqXDivFactR_apply_pos (Nat.succ_pos k) (d + 1)]
      have hidx : d + 1 + (k + 1) - 1 = k + 1 + d := by omega
      rw [hidx, mul_comm]

/-- Ordinary right sequence Maclaurin series for $\{a_n[e^{\alpha x}]\}_R$ on the sharp
convergence domain $\alpha > -\frac{1}{2}$:
$\{a_n[e^{\alpha x}]\}_R = \sum_{k=0}^\infty \left(\frac{\alpha}{1+\alpha}\right)^k
\{a_n[x^k/k!]\}_R$. -/
theorem seqGenExpR_rightMaclaurin_hasSum {α : ℝ} (hα : -(1 / 2 : ℝ) < α) (m : ℕ) :
    HasSum (fun k : ℕ ↦ (α / (1 + α)) ^ k * seqXDivFactR (R := ℝ) k m)
      (seqGenExpR α m) := by
  have h1α : 1 + α ≠ 0 := by linarith
  have hz : |α / (1 + α)| < 1 := (abs_div_one_add_lt_one_iff (by linarith)).mpr hα
  have hsum := hasSum_seqXDivFactR_mul_pow hz m
  have hrhs : (1 - α / (1 + α))⁻¹ ^ m = seqGenExpR α m := by
    rw [seqGenExpR_apply, show 1 - α / (1 + α) = (1 + α)⁻¹ by field_simp [h1α]; ring, inv_inv]
  rwa [hrhs] at hsum

/-- Divergence witness for $|\alpha| < 1$: at $\alpha = -2/3$, we have $|-2/3| < 1$, yet the
right Maclaurin series of $\{a_n[e^{-(2/3)x}]\}_R$ at $m = 1$ ($1 - 2 + 4 - 8 + \cdots$) is not
summable. -/
theorem seqGenExpR_rightMaclaurin_not_summable_neg_two_thirds :
    |-(2 / 3 : ℝ)| < 1 ∧
    ¬ Summable (fun k : ℕ ↦
      ((-(2 / 3 : ℝ)) / (1 + (-(2 / 3 : ℝ)))) ^ k * seqXDivFactR (R := ℝ) k 1) := by
  refine ⟨by norm_num, fun hs ↦ ?_⟩
  have hlim : Filter.Tendsto (fun k : ℕ ↦ (-2 : ℝ) ^ k) Filter.atTop (𝓝 0) := by
    refine hs.tendsto_atTop_zero.congr fun k ↦ ?_
    rcases k with _ | k
    · simp
    · rw [seqXDivFactR_apply_pos (Nat.succ_pos k) 1]
      norm_num
  have hnorm : Filter.Tendsto (fun k : ℕ ↦ ‖(-2 : ℝ) ^ k‖) Filter.atTop (𝓝 0) := by
    simpa using hlim.norm
  obtain ⟨k, hk⟩ := (hnorm.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
  have hge : (1 : ℝ) ≤ ‖(-2 : ℝ) ^ k‖ := by
    rw [Real.norm_eq_abs, abs_pow, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact one_le_pow₀ (by norm_num)
  linarith

/-- Explicit Borel transform of $\sum_{k=0}^\infty z^k \{a_n[x^k/k!]\}_R(m)$:
equals $1$ for $m = 0$, and $e^{z\xi} \sum_{j=0}^{m-1} \binom{m-1}{j} \frac{(z\xi)^j}{j!}$ for
$m \ge 1$. -/
noncomputable def genExpBorelTransform (z : ℝ) (m : ℕ) (ξ : ℝ) : ℝ :=
  if m = 0 then 1
  else Real.exp (z * ξ) *
    ∑ j ∈ Finset.range m, ((m - 1).choose j : ℝ) * (z * ξ) ^ j / (j.factorial : ℝ)

/-- Definitional unfolding of `genExpBorelTransform`. -/
lemma genExpBorelTransform_def (z : ℝ) (m : ℕ) :
    genExpBorelTransform z m = fun ξ ↦
      if m = 0 then 1
      else Real.exp (z * ξ) *
        ∑ j ∈ Finset.range m, ((m - 1).choose j : ℝ) * (z * ξ) ^ j / (j.factorial : ℝ) := by
  rfl

/-- Evaluation of `genExpBorelTransform` at `ξ`. -/
@[simp]
lemma genExpBorelTransform_apply (z : ℝ) (m : ℕ) (ξ : ℝ) :
    genExpBorelTransform z m ξ =
      if m = 0 then 1
      else Real.exp (z * ξ) *
        ∑ j ∈ Finset.range m, ((m - 1).choose j : ℝ) * (z * ξ) ^ j / (j.factorial : ℝ) := by
  rfl

/-- Evaluation of `genExpBorelTransform` at `m = 0`. -/
lemma genExpBorelTransform_zero (z ξ : ℝ) : genExpBorelTransform z 0 ξ = 1 := by
  simp

/-- Evaluation of `genExpBorelTransform` at `m = d + 1`. -/
lemma genExpBorelTransform_succ (z : ℝ) (d : ℕ) (ξ : ℝ) :
    genExpBorelTransform z (d + 1) ξ =
      Real.exp (z * ξ) *
        ∑ j ∈ Finset.range (d + 1), (d.choose j : ℝ) * (z * ξ) ^ j / (j.factorial : ℝ) := by
  simp

/-- Borel summability of the negative-binomial power series
$\sum_{k=0}^\infty \binom{k + d}{k} z^k = (1 - z)^{-(d+1)}$ for every real $z < 1$. -/
theorem hasBorelSum_choose_add_mul_pow (d : ℕ) {z : ℝ} (hz : z < 1) :
    Asymptotics.HasBorelSum (fun k : ℕ ↦ ((k + d).choose k : ℝ) * z ^ k)
      (genExpBorelTransform z (d + 1)) ((1 - z)⁻¹ ^ (d + 1)) := by
  rw [Asymptotics.hasBorelSum_iff]
  refine ⟨⟨1, zero_lt_one, fun ξ _ ↦ ?_⟩, ?_, ?_, ?_⟩
  · rw [genExpBorelTransform_succ]
    refine (hasSum_choose_add_mul_pow_div_factorial d (z * ξ)).congr_fun fun k ↦ ?_
    rw [smul_eq_mul, mul_pow]
    ring
  · have heq : genExpBorelTransform z (d + 1) = fun ξ : ℝ ↦
        Real.exp (z * ξ) *
          ∑ j ∈ Finset.range (d + 1), (d.choose j : ℝ) * (z * ξ) ^ j / (j.factorial : ℝ) :=
      funext (genExpBorelTransform_succ z d)
    rw [heq]
    intro ξ _
    fun_prop
  · intro R _
    have hcont : Continuous fun ξ : ℝ ↦ Real.exp (-ξ) • genExpBorelTransform z (d + 1) ξ := by
      simp_rw [smul_eq_mul, genExpBorelTransform_succ]
      fun_prop
    exact hcont.intervalIntegrable 0 R
  · let c : ℝ := 1 - z
    have hc : 0 < c := sub_pos.mpr hz
    have hc0 : c ≠ 0 := hc.ne'
    let f : ℕ → ℝ → ℝ := fun j ξ ↦
      ((d.choose j : ℝ) * z ^ j / (j.factorial : ℝ)) * (Real.exp (-c * ξ) * ξ ^ j)
    have hf_cont : ∀ j, Continuous (f j) := fun j ↦ by dsimp only [f]; fun_prop
    have hint_eq : ∀ R : ℝ,
        (∫ ξ in (0 : ℝ)..R, Real.exp (-ξ) • genExpBorelTransform z (d + 1) ξ) =
          ∑ j ∈ Finset.range (d + 1), ∫ ξ in (0 : ℝ)..R, f j ξ := by
      intro R
      rw [← (intervalIntegral_sum_range f hf_cont (d + 1) 0 R).2]
      refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
      rw [smul_eq_mul, genExpBorelTransform_succ, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [f, c]
      rw [mul_pow, ← mul_assoc (Real.exp (-ξ)), ← Real.exp_add,
        show -ξ + z * ξ = -(1 - z) * ξ by ring]
      ring
    have hterm_lim : ∀ j < d + 1,
        Filter.Tendsto (fun R : ℝ ↦ ∫ ξ in (0 : ℝ)..R, f j ξ) Filter.atTop
          (𝓝 ((d.choose j : ℝ) * z ^ j / c ^ (j + 1))) := by
      intro j _
      have hjfac : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
      have hconst := (tendsto_integral_exp_neg_mul_pow hc j).const_mul
        ((d.choose j : ℝ) * z ^ j / (j.factorial : ℝ))
      have hval : ((d.choose j : ℝ) * z ^ j / (j.factorial : ℝ)) *
          ((j.factorial : ℝ) / c ^ (j + 1)) = (d.choose j : ℝ) * z ^ j / c ^ (j + 1) := by
        field_simp [hjfac, hc0]
      rw [hval] at hconst
      exact hconst.congr fun R ↦ by dsimp only [f]; rw [← intervalIntegral.integral_const_mul]
    have hsum_lim := tendsto_sum_range (d + 1) hterm_lim
    have hbinom : ∑ j ∈ Finset.range (d + 1), (d.choose j : ℝ) * z ^ j / c ^ (j + 1) =
        (1 - z)⁻¹ ^ (d + 1) := by
      have hpow := add_pow z c d
      rw [show z + c = 1 by dsimp only [c]; ring, one_pow] at hpow
      have hmul : ∑ j ∈ Finset.range (d + 1), (d.choose j : ℝ) * z ^ j / c ^ (j + 1) =
          c⁻¹ ^ (d + 1) * ∑ j ∈ Finset.range (d + 1), z ^ j * c ^ (d - j) * (d.choose j : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hcpow : c ^ (d + 1) = c ^ (j + 1) * c ^ (d - j) := by
          rw [← pow_add]; congr 1; omega
        rw [inv_pow, hcpow]
        field_simp [hc0]
      rw [hmul, ← hpow, mul_one]
    rw [hbinom] at hsum_lim
    exact hsum_lim.congr fun R ↦ (hint_eq R).symm

private lemma hasBorelSum_seqXDivFactR_mul_pow {z : ℝ} (hz : z < 1) (m : ℕ) :
    Asymptotics.HasBorelSum (fun k : ℕ ↦ z ^ k * seqXDivFactR (R := ℝ) k m)
      (genExpBorelTransform z m) ((1 - z)⁻¹ ^ m) := by
  rcases m with _ | d
  · rw [pow_zero, Asymptotics.hasBorelSum_iff]
    refine ⟨⟨1, zero_lt_one, fun ξ _ ↦ ?_⟩, ?_, ?_, ?_⟩
    · rw [genExpBorelTransform_zero]
      have hzero : ∀ k, k ∉ ({0} : Finset ℕ) →
          (ξ ^ k / (k.factorial : ℝ)) • (z ^ k * seqXDivFactR (R := ℝ) k 0) = 0 := by
        intro k hk
        rw [Finset.mem_singleton] at hk
        rw [seqXDivFactR_apply_pos (Nat.pos_of_ne_zero hk), Nat.zero_add,
          Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero, smul_zero]
      simpa using hasSum_of_support_subset hzero
    · rw [show genExpBorelTransform z 0 = fun _ ↦ (1 : ℝ) from
        funext (genExpBorelTransform_zero z)]
      exact analyticOnNhd_const
    · intro R _
      simp_rw [smul_eq_mul, genExpBorelTransform_zero, mul_one]
      exact (Real.continuous_exp.comp continuous_neg).intervalIntegrable 0 R
    · simpa [genExpBorelTransform_zero] using tendsto_integral_exp_neg_mul_pow zero_lt_one 0
  · have h := hasBorelSum_choose_add_mul_pow d hz
    have hfun : (fun k : ℕ ↦ ((k + d).choose k : ℝ) * z ^ k) =
        fun k : ℕ ↦ z ^ k * seqXDivFactR (R := ℝ) k (d + 1) := by
      ext k
      rcases k with _ | k
      · simp
      · rw [seqXDivFactR_apply_pos (Nat.succ_pos k) (d + 1)]
        have hidx : d + 1 + (k + 1) - 1 = k + 1 + d := by omega
        rw [hidx, mul_comm]
    rwa [hfun] at h

/-- Borel summability of the right sequence Maclaurin series for $\{a_n[e^{\alpha x}]\}_R$ on
its sharp domain $\alpha > -1$. -/
theorem seqGenExpR_rightMaclaurin_hasBorelSum {α : ℝ} (hα : -1 < α) (m : ℕ) :
    Asymptotics.HasBorelSum
      (fun k : ℕ ↦ (α / (1 + α)) ^ k * seqXDivFactR (R := ℝ) k m)
      (genExpBorelTransform (α / (1 + α)) m) (seqGenExpR α m) := by
  have h1α : 1 + α ≠ 0 := by linarith
  have hz : α / (1 + α) < 1 := (div_one_add_lt_one_iff (by linarith)).mpr hα
  have h := hasBorelSum_seqXDivFactR_mul_pow hz m
  have hrhs : (1 - α / (1 + α))⁻¹ ^ m = seqGenExpR α m := by
    rw [seqGenExpR_apply, show 1 - α / (1 + α) = (1 + α)⁻¹ by field_simp [h1α]; ring, inv_inv]
  rwa [hrhs] at h

/-- Explicit Borel-summation example at $\alpha = -2/3$ and $m = 1$:
$1 - 2 + 4 - 8 + 16 - 32 + \cdots = \frac{1}{3} = a_1[e^{-(2/3)x}]_R$. -/
theorem seqGenExpR_rightMaclaurin_neg_two_thirds_hasBorelSum :
    Asymptotics.HasBorelSum (fun k : ℕ ↦ (-2 : ℝ) ^ k)
      (fun ξ : ℝ ↦ Real.exp (-2 * ξ)) (1 / 3 : ℝ) ∧
    seqGenExpR (-(2 / 3 : ℝ)) 1 = 1 / 3 := by
  have h := seqGenExpR_rightMaclaurin_hasBorelSum (α := -(2 / 3 : ℝ)) (by norm_num) 1
  have hser : (fun k : ℕ ↦ ((-(2 / 3 : ℝ)) / (1 + (-(2 / 3 : ℝ)))) ^ k *
        seqXDivFactR (R := ℝ) k 1) = fun k : ℕ ↦ (-2 : ℝ) ^ k := by
    ext k
    rcases k with _ | k
    · simp
    · rw [seqXDivFactR_apply_pos (Nat.succ_pos k) 1]; norm_num
  have hB : genExpBorelTransform (-(2 / 3 : ℝ) / (1 + (-(2 / 3 : ℝ)))) 1 =
      fun ξ : ℝ ↦ Real.exp (-2 * ξ) := by
    ext ξ
    rw [genExpBorelTransform_succ]
    simp [show -(2 / 3 : ℝ) / (1 + -(2 / 3 : ℝ)) = -2 by norm_num]
  have hS : seqGenExpR (-(2 / 3 : ℝ)) 1 = 1 / 3 := by rw [seqGenExpR_apply]; norm_num
  rw [hser, hB, hS] at h
  exact ⟨h, hS⟩

/-- Counterexample at $\alpha = -2 \neq -1$, $m = 1$, showing that the right Maclaurin series of
$\{a_n[e^{\alpha x}]\}_R$ is not Borel summable for all $\alpha \neq -1$: $\sum_{k=0}^\infty 2^k$
has no Borel sum for any Borel transform $B$ and sum $S$. -/
theorem seqGenExpR_rightMaclaurin_not_hasBorelSum_neg_two (B : ℝ → ℝ) (S : ℝ) :
    ¬ Asymptotics.HasBorelSum
      (fun k : ℕ ↦ ((-2 : ℝ) / (1 + (-2))) ^ k * seqXDivFactR (R := ℝ) k 1) B S := by
  have hfun : (fun k : ℕ ↦ ((-2 : ℝ) / (1 + (-2))) ^ k * seqXDivFactR (R := ℝ) k 1) =
      fun k : ℕ ↦ (2 : ℝ) ^ k := by
    ext k
    rcases k with _ | k
    · simp
    · rw [seqXDivFactR_apply_pos (Nat.succ_pos k) 1]; norm_num
  rw [hfun]
  exact not_hasBorelSum_two_pow B S

/-! ### Section 5.3.2: Left Sequence Version of `e^{α x}` -/

/-- Left sequence version $\{a_n[e^{\alpha x}]\}_L = \{(1 - \alpha)^{-n}\}$ of the general
exponential function $e^{\alpha x}$. -/
def seqGenExpL {R : Type*} [DivisionRing R] (α : R) (n : ℕ) : R :=
  (1 - α)⁻¹ ^ n

/-- Definitional unfolding of `seqGenExpL`. -/
lemma seqGenExpL_def {R : Type*} [DivisionRing R] (α : R) :
    seqGenExpL α = fun n : ℕ ↦ (1 - α)⁻¹ ^ n := by
  rfl

/-- Evaluation of `seqGenExpL` at index `n`. -/
@[simp]
lemma seqGenExpL_apply {R : Type*} [DivisionRing R] (α : R) (n : ℕ) :
    seqGenExpL α n = (1 - α)⁻¹ ^ n := by
  rfl

/-- Specialization at $\alpha = -1$: $\{a_n[e^{-x}]\}_L = \{2^{-n}\}$. -/
theorem seqGenExpL_neg_one_eq_seqExpNegL {R : Type*} [DivisionRing R] :
    seqGenExpL (-1 : R) = seqExpNegL (R := R) := by
  ext n
  rw [seqGenExpL_apply, seqExpNegL_apply, sub_neg_eq_add, one_add_one_eq_two]

/-- Defining left-differential equation
$\mathcal{D}_L \{a_n[e^{\alpha x}]\}_L = \alpha \{a_n[e^{\alpha x}]\}_L$ with boundary value
$a_{-1} = 1 - \alpha$, assuming $1 - \alpha \neq 0$. -/
theorem leftDiff_seqGenExpL {R : Type*} [DivisionRing R] {α : R} (hα : 1 - α ≠ 0) :
    leftDiff (1 - α) (seqGenExpL α) = α • seqGenExpL α := by
  ext n
  cases n with
  | zero =>
    rw [Pi.smul_apply, smul_eq_mul, leftDiff_zero, seqGenExpL_apply, pow_zero, mul_one,
      sub_sub_cancel]
  | succ n =>
    rw [Pi.smul_apply, smul_eq_mul, leftDiff_succ, seqGenExpL_apply, seqGenExpL_apply, pow_succ']
    calc
      (1 - α)⁻¹ * (1 - α)⁻¹ ^ n - (1 - α)⁻¹ ^ n
        = 1 * ((1 - α)⁻¹ * (1 - α)⁻¹ ^ n) - ((1 - α) * (1 - α)⁻¹) * (1 - α)⁻¹ ^ n := by
          rw [one_mul, mul_inv_cancel₀ hα, one_mul]
      _ = 1 * ((1 - α)⁻¹ * (1 - α)⁻¹ ^ n) - (1 - α) * ((1 - α)⁻¹ * (1 - α)⁻¹ ^ n) := by
          rw [mul_assoc]
      _ = (1 - (1 - α)) * ((1 - α)⁻¹ * (1 - α)⁻¹ ^ n) := (sub_mul 1 (1 - α) _).symm
      _ = α * ((1 - α)⁻¹ * (1 - α)⁻¹ ^ n) := by rw [sub_sub_cancel]

/-- Uniqueness up to the initial term $a_0$ of solutions to
$\mathcal{D}_L \{a_n\} = \alpha \{a_n\}$ when $\alpha \neq 1$. -/
theorem seqGenExpL_unique {R : Type*} [DivisionRing R] {α aNeg1 : R} (hα : α ≠ 1)
    {a : ℕ → R} (ha : leftDiff aNeg1 a = α • a) (n : ℕ) :
    a n = seqGenExpL α n * a 0 := by
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  induction n with
  | zero => simp [seqGenExpL_apply]
  | succ n ih =>
    have hstep := congrFun ha (n + 1)
    rw [leftDiff_succ, Pi.smul_apply, smul_eq_mul] at hstep
    have hrec : (1 - α) * a (n + 1) = a n := by
      rw [sub_mul, one_mul, ← hstep, sub_sub_cancel]
    have han1 : a (n + 1) = (1 - α)⁻¹ * a n := by
      rw [← hrec, ← mul_assoc, inv_mul_cancel₀ h1α, one_mul]
    rw [han1, ih, seqGenExpL_apply, seqGenExpL_apply, pow_succ', mul_assoc]

/-- Boundary condition $a_{-1} = 1 - \alpha$ forces $a = \{a_n[e^{\alpha x}]\}_L$ when
$\alpha \neq 1$. -/
theorem seqGenExpL_eq_of_leftDiff {R : Type*} [DivisionRing R] {α : R} (hα : α ≠ 1)
    {a : ℕ → R} (ha : leftDiff (1 - α) a = α • a) : a = seqGenExpL α := by
  ext n
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  have h0 := congrFun ha 0
  rw [leftDiff_zero, Pi.smul_apply, smul_eq_mul] at h0
  have ha0 : (1 - α) * a 0 = (1 - α) * 1 := by
    rw [sub_mul, one_mul, ← h0, sub_sub_cancel, mul_one]
  rw [seqGenExpL_unique hα ha n, mul_left_cancel₀ h1α ha0, mul_one]

/-- Law of exponents for the left general exponential sequence in a field
($\alpha, \beta \neq 1$): $\{a_n[e^{(\alpha + \beta - \alpha\beta) x}]\}_L =
\{a_n[e^{\alpha x}]\}_L \{a_n[e^{\beta x}]\}_L$. -/
theorem seqGenExpL_mul_law {R : Type*} [Field R] {α β : R} (hα : α ≠ 1) (hβ : β ≠ 1) :
    seqGenExpL (α + β - α * β) = seqGenExpL α * seqGenExpL β := by
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  have h1β : 1 - β ≠ 0 := sub_ne_zero.mpr hβ.symm
  have hinv : (1 - (α + β - α * β))⁻¹ = (1 - α)⁻¹ * (1 - β)⁻¹ := by
    rw [show 1 - (α + β - α * β) = (1 - α) * (1 - β) by ring]
    refine inv_eq_of_mul_eq_one_right ?_
    calc
      ((1 - α) * (1 - β)) * ((1 - α)⁻¹ * (1 - β)⁻¹)
        = ((1 - α) * (1 - α)⁻¹) * ((1 - β) * (1 - β)⁻¹) := by ring
      _ = 1 * 1 := by rw [mul_inv_cancel₀ h1α, mul_inv_cancel₀ h1β]
      _ = 1 := one_mul 1
  ext n
  rw [Pi.mul_apply, seqGenExpL_apply, seqGenExpL_apply, seqGenExpL_apply, hinv, mul_pow]

/-- Inverse relation $\{a_n[e^{\alpha x}]\}_R^{-1} = \{a_n[e^{-\alpha x}]\}_L$. -/
theorem seqGenExpR_inv_eq_seqGenExpL {R : Type*} [DivisionRing R] (α : R) :
    (seqGenExpR α)⁻¹ = seqGenExpL (-α) := by
  ext n
  rw [Pi.inv_apply, seqGenExpR_apply, seqGenExpL_apply, sub_neg_eq_add, inv_pow]

/-- Pointwise cancellation $\{a_n[e^{\alpha x}]\}_R \cdot \{a_n[e^{-\alpha x}]\}_L = 1$ when
$\alpha \neq -1$. -/
theorem seqGenExpR_mul_seqGenExpL {R : Type*} [DivisionRing R] {α : R} (hα : α ≠ -1) :
    seqGenExpR α * seqGenExpL (-α) = 1 := by
  have h1α : 1 + α ≠ 0 := fun h0 ↦ hα (eq_neg_of_add_eq_zero_right h0)
  rw [← seqGenExpR_inv_eq_seqGenExpL]
  exact seq_mul_inv_self fun n ↦ by rw [seqGenExpR_apply]; exact pow_ne_zero n h1α

/-- Left sequence Maclaurin finite-sum identity for $\{a_n[e^{\alpha x}]\}_L$ ($\alpha \neq 1$):
$\{a_n[e^{\alpha x}]\}_L(m) = \sum_{k=0}^m \left(\frac{\alpha}{1-\alpha}\right)^k
\{a_n[x^k/k!]\}_L(m)$. -/
theorem seqGenExpL_eq_sum_seqXDivFactL {R : Type*} [DivisionRing R] {α : R} (hα : α ≠ 1)
    (m : ℕ) :
    seqGenExpL α m =
      ∑ k ∈ Finset.range (m + 1), (α / (1 - α)) ^ k * seqXDivFactL (R := R) k m := by
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  have hsum_base : α / (1 - α) + 1 = (1 - α)⁻¹ := by
    rw [div_eq_mul_inv]
    conv_lhs => rhs; rw [← mul_inv_cancel₀ h1α]
    rw [← add_mul, add_sub_cancel, one_mul]
  have hpow := (Commute.one_right (α / (1 - α))).add_pow m
  rw [hsum_base, ← seqGenExpL_apply α m] at hpow
  rw [hpow]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [one_pow, mul_one, seqXDivFactL_apply]

/-- Left sequence Maclaurin series for $\{a_n[e^{\alpha x}]\}_L$ ($\alpha \neq 1$):
$\{a_n[e^{\alpha x}]\}_L = \sum_{k=0}^\infty \left(\frac{\alpha}{1-\alpha}\right)^k
\{a_n[x^k/k!]\}_L$. -/
theorem seqGenExpL_hasSum_seqXDivFactL {R : Type*} [DivisionRing R] [TopologicalSpace R]
    {α : R} (hα : α ≠ 1) (m : ℕ) :
    HasSum (fun k : ℕ ↦ (α / (1 - α)) ^ k * seqXDivFactL (R := R) k m) (seqGenExpL α m) := by
  rw [seqGenExpL_eq_sum_seqXDivFactL hα m]
  refine hasSum_of_support_subset fun k hk ↦ ?_
  rw [Finset.mem_range, not_lt] at hk
  rw [seqXDivFactL_apply, Nat.choose_eq_zero_of_lt hk, Nat.cast_zero, mul_zero]

/-- Counterexample to the printed fourth-degree term for the left Maclaurin series of
$\{a_n[e^{\alpha x}]\}_L$: at $\alpha = 1/2$ and $m = 4$, substituting
$\left(\frac{\alpha+1}{\alpha}\right)^4$ in place of $\left(\frac{\alpha}{1-\alpha}\right)^4$
gives sum $96 \neq 16 = \{a_n[e^{(1/2)x}]\}_L(4)$. -/
theorem prop_genExpL_leftMaclaurin_l1288_counterexample :
    let α : ℝ := 1 / 2
    let printedTerm : ℕ → ℝ := fun k ↦ match k with
      | 0 => seqOne (R := ℝ) 4
      | 1 => (α / (1 - α)) * seqX (R := ℝ) 4
      | 2 => (α / (1 - α)) ^ 2 * leftIntegral (0 : ℝ) (seqX (R := ℝ)) 4
      | 3 => (α / (1 - α)) ^ 3 * (leftIntegral (0 : ℝ))^[2] (seqX (R := ℝ)) 4
      | 4 => ((α + 1) / α) ^ 4 * (leftIntegral (0 : ℝ))^[3] (seqX (R := ℝ)) 4
      | k + 5 => (α / (1 - α)) ^ (k + 5) * (leftIntegral (0 : ℝ))^[k + 4] (seqX (R := ℝ)) 4
    HasSum printedTerm (96 : ℝ) ∧
    seqGenExpL α 4 = 16 ∧
    ¬ HasSum printedTerm (seqGenExpL α 4) := by
  intro α printedTerm
  have hge5 : ∀ k, 5 ≤ k → printedTerm k = 0 := by
    intro k hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 5 := ⟨k - 5, by omega⟩
    have hL : (leftIntegral (0 : ℝ))^[j + 4] (seqX (R := ℝ)) =
        seqXDivFactL (R := ℝ) (j + 5) := by
      rw [seqXDivFactL_add_two]
    change (α / (1 - α)) ^ (j + 5) *
        ((leftIntegral (0 : ℝ))^[j + 4] (seqX (R := ℝ)) 4) = 0
    rw [hL, seqXDivFactL_apply, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
  have hsum : HasSum printedTerm (96 : ℝ) := by
    have hval : ∑ k ∈ Finset.range 5, printedTerm k = 96 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_one]
      have h0 : printedTerm 0 = 1 := by simp [printedTerm, seqOne_apply]
      have h1 : printedTerm 1 = 4 := by simp only [printedTerm, seqX_apply, α]; norm_num
      have h2 : printedTerm 2 = 6 := by
        simp only [printedTerm, leftIntegral_apply, seqX_apply, add_zero, α]
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_one]
        norm_num
      have h3 : printedTerm 3 = 4 := by
        have hL : (leftIntegral (0 : ℝ))^[2] (seqX (R := ℝ)) = seqXDivFactL (R := ℝ) 3 := by
          rw [seqXDivFactL_add_two]
        dsimp only [printedTerm]
        rw [hL, seqXDivFactL_apply]
        norm_num [α]
      have h4 : printedTerm 4 = 81 := by
        have hL : (leftIntegral (0 : ℝ))^[3] (seqX (R := ℝ)) = seqXDivFactL (R := ℝ) 4 := by
          rw [seqXDivFactL_add_two]
        dsimp only [printedTerm]
        rw [hL, seqXDivFactL_apply]
        norm_num [α]
      rw [h0, h1, h2, h3, h4]
      norm_num
    rw [← hval]
    exact hasSum_of_support_subset fun k hk ↦ hge5 k (not_lt.mp (Finset.mem_range.not.mp hk))
  have hlhs : seqGenExpL α 4 = 16 := by rw [seqGenExpL_apply]; norm_num [α]
  refine ⟨hsum, hlhs, fun hbad ↦ ?_⟩
  rw [hlhs] at hbad
  exact (by norm_num : (96 : ℝ) ≠ 16) (hsum.unique hbad)

/-- Ordinary right sequence Maclaurin series for $\{a_n[e^{\alpha x}]\}_L$ on $|\alpha| < 1$:
$\{a_n[e^{\alpha x}]\}_L = \sum_{k=0}^\infty \alpha^k \{a_n[x^k/k!]\}_R$. -/
theorem seqGenExpL_rightMaclaurin_hasSum {α : ℝ} (hα : |α| < 1) (m : ℕ) :
    HasSum (fun k : ℕ ↦ α ^ k * seqXDivFactR (R := ℝ) k m) (seqGenExpL α m) := by
  simpa [seqGenExpL_apply] using hasSum_seqXDivFactR_mul_pow hα m

/-- Borel summability of the right sequence Maclaurin series for $\{a_n[e^{\alpha x}]\}_L$ on
its sharp domain $\alpha < 1$. -/
theorem seqGenExpL_rightMaclaurin_hasBorelSum {α : ℝ} (hα : α < 1) (m : ℕ) :
    Asymptotics.HasBorelSum (fun k : ℕ ↦ α ^ k * seqXDivFactR (R := ℝ) k m)
      (genExpBorelTransform α m) (seqGenExpL α m) := by
  simpa [seqGenExpL_apply] using hasBorelSum_seqXDivFactR_mul_pow hα m

/-- Failure witness for the right Maclaurin series of $\{a_n[e^{\alpha x}]\}_L$ at
$\alpha = 2 \neq 1$, $m = 1$: $\sum_{k=0}^\infty 2^k$ has no Borel sum for any Borel transform
$B$ and sum $S$. -/
theorem seqGenExpL_rightMaclaurin_not_hasBorelSum_two (B : ℝ → ℝ) (S : ℝ) :
    ¬ Asymptotics.HasBorelSum (fun k : ℕ ↦ (2 : ℝ) ^ k * seqXDivFactR (R := ℝ) k 1) B S := by
  have hfun : (fun k : ℕ ↦ (2 : ℝ) ^ k * seqXDivFactR (R := ℝ) k 1) =
      fun k : ℕ ↦ (2 : ℝ) ^ k := by
    ext k
    rcases k with _ | k
    · simp
    · rw [seqXDivFactR_apply_pos (Nat.succ_pos k) 1]
      simp
  rw [hfun]
  exact not_hasBorelSum_two_pow B S

end

end Papers.arxiv_2203_13676
