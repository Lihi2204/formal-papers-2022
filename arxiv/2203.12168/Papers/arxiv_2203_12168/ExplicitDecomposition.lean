module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiumin Ren, Wei Zhang, "Averages of
   exponential twists of the von Mangoldt function", arXiv:2203.12168,
   https://arxiv.org/abs/2203.12168, DOI: https://doi.org/10.1017/S0004972722000430. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaLogDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2203_12168.Defs

import PaperLib.NumberTheory.LFunctions.PsiExplicitFormula
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2203_12168.OscillatoryIntegral

/-!
# Explicit-Formula Decomposition of Vinogradov's Exponential Twist Sum

This module formalizes the partial-summation and truncated explicit-formula decomposition of
Vinogradov's exponential twist sum
$$S(k, x, \theta) = \sum_{x < n \le 2x} \Lambda(n)\,e(k \alpha n^\theta)$$
from Section 2 of Ren and Zhang (`arXiv:2203.12168`), proved under standard Lean axioms:

- **Ordinate cutoff** (`zeroCutoff`): the stationary-phase ordinate threshold
  $4\bigl(1 + \theta \pi k |\alpha| (2x)^\theta\bigr)$ separating the low-ordinate second-derivative
  regime from the high-ordinate first-derivative regime.
- **Abel / Riemann--Stieltjes summation** (`vinogradovTwistSum_eq_psi_mul_sub_integral`): exact
  representation of $S(k, x, \theta)$ in terms of Chebyshev's summatory function `Chebyshev.psi` at
  the dyadic endpoints $x, 2x$ and the smooth derivative integral over $[x, 2x]$.
- **Truncated explicit-formula decomposition** (`exists_vinogradovTwistSum_explicit_decomp`,
  `exists_vinogradovTwistSum_explicit_decomp_self`): combining partial summation with the truncated
  explicit formula for $\psi(u)$ (`RiemannZeta.exists_psi_truncated_explicit_formula_log_mul`) at
  arbitrary height $1 \le T \le x$ and specialized at $T = x$.
- **Low/high-ordinate zero-sum bound and combined upper bound**
  (`exists_norm_zeroSum_integral_le_low_add_high`,
  `exists_norm_vinogradovTwistSum_le_main_add_zeroSums`): splitting the critical-strip zero sum at
  `zeroCutoff α k x θ` via the piecewise zero-mode bounds from `OscillatoryIntegral` and combining
  with the main-term oscillatory integral bound.

## Main declarations

- `Papers.arxiv_2203_12168.zeroCutoff`, `Papers.arxiv_2203_12168.zeroCutoff_def`,
  `Papers.arxiv_2203_12168.zeroCutoff_apply`, `Papers.arxiv_2203_12168.four_le_zeroCutoff`:
  stationary-phase ordinate cutoff $4(1 + \theta \pi k |\alpha| (2x)^\theta)$ and its lower bound.
- `Papers.arxiv_2203_12168.vinogradovTwistSum_eq_psi_mul_sub_integral`: exact Abel summation
  identity expressing $S(k, x, \theta)$ via `Chebyshev.psi`.
- `Papers.arxiv_2203_12168.exists_vinogradovTwistSum_explicit_decomp`: truncated explicit-formula
  decomposition of $S(k, x, \theta)$ for $1 \le T \le x$ with error
  $O\bigl((1 + k |\alpha| x^\theta) x (\log x)^2 / T\bigr)$.
- `Papers.arxiv_2203_12168.exists_vinogradovTwistSum_explicit_decomp_self`: specialization at
  $T = x$ with error $O\bigl((1 + k |\alpha| x^\theta) (\log x)^2\bigr)$.
- `Papers.arxiv_2203_12168.exists_norm_zeroSum_integral_le_low_add_high`: piecewise bound on the
  critical-strip zero sum split into low-ordinate and high-ordinate regimes.
- `Papers.arxiv_2203_12168.exists_norm_vinogradovTwistSum_le_main_add_zeroSums`: combined upper
  bound on $\|S(k, x, \theta)\|$ in terms of the main oscillatory term, explicit-formula remainder,
  and low/high-ordinate zero sums at $T = x$.

## Source correspondence

- `main.tex` (line 165, Stieltjes integral representation):
  `vinogradovTwistSum_eq_psi_mul_sub_integral`.
- `main.tex` (lines 158--169, Eq. (2.1)):
  `exists_vinogradovTwistSum_explicit_decomp`.
- `main.tex` (lines 170--174, choice $T = T_0 = x$):
  `exists_vinogradovTwistSum_explicit_decomp_self`.
- `main.tex` (lines 202--212, ordinate cutoff and zero-sum split):
  `zeroCutoff`, `zeroCutoff_def`, `zeroCutoff_apply`,
  `exists_norm_zeroSum_integral_le_low_add_high`.
- `main.tex` (lines 164--212, combined Section 2 reduction):
  `exists_norm_vinogradovTwistSum_le_main_add_zeroSums`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2203_12168

open CircleMethod Finset MeasureTheory
open scoped ArithmeticFunction

/-! ### Stationary-phase ordinate cutoff -/

/-- Stationary-phase ordinate cutoff
$$U(\alpha, k, x, \theta) := 4\bigl(1 + \theta \pi k |\alpha| (2x)^\theta\bigr)$$
separating the low-ordinate second-derivative regime from the high-ordinate first-derivative regime
for the zero-mode oscillatory integrals over $[x, 2x]$. -/
noncomputable def zeroCutoff (α : ℝ) (k : ℕ) (x θ : ℝ) : ℝ :=
  4 * (1 + θ * Real.pi * (k : ℝ) * |α| * (2 * x) ^ θ)

/-- Unapplied definitional equality for `zeroCutoff`. -/
theorem zeroCutoff_def :
    zeroCutoff = fun (α : ℝ) (k : ℕ) (x θ : ℝ) ↦
      4 * (1 + θ * Real.pi * (k : ℝ) * |α| * (2 * x) ^ θ) := by
  rfl

/-- Evaluation formula for `zeroCutoff`. -/
@[simp]
theorem zeroCutoff_apply (α : ℝ) (k : ℕ) (x θ : ℝ) :
    zeroCutoff α k x θ = 4 * (1 + θ * Real.pi * (k : ℝ) * |α| * (2 * x) ^ θ) := by
  rfl

/-- For nonnegative $x$ and $\theta$, the ordinate cutoff satisfies `4 ≤ zeroCutoff α k x θ`. -/
theorem four_le_zeroCutoff (α : ℝ) (k : ℕ) {x θ : ℝ} (hx : 0 ≤ x) (hθ : 0 ≤ θ) :
    4 ≤ zeroCutoff α k x θ := by
  rw [zeroCutoff_apply]
  have h2x : 0 ≤ (2 * x) ^ θ := Real.rpow_nonneg (by positivity) θ
  have hterm : 0 ≤ θ * Real.pi * (k : ℝ) * |α| * (2 * x) ^ θ := by positivity
  linarith

/-! ### Private calculus and step-function helpers for Abel summation -/

private noncomputable def twistWeight (α : ℝ) (k : ℕ) (θ u : ℝ) : ℂ :=
  stdExp ((k : ℝ) * α * u ^ θ)

private noncomputable def twistWeightDeriv (α : ℝ) (k : ℕ) (θ u : ℝ) : ℂ :=
  ((2 * Real.pi * (k : ℝ) * α * θ * u ^ (θ - 1) : ℝ) : ℂ) *
    Complex.I * stdExp ((k : ℝ) * α * u ^ θ)

private lemma hasDerivAt_twistWeight (α : ℝ) (k : ℕ) (θ : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (twistWeight α k θ) (twistWeightDeriv α k θ u) u := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (k : ℝ) * α * t ^ θ)
      ((k : ℝ) * α * (θ * u ^ (θ - 1))) u :=
    (Real.hasDerivAt_rpow_const (Or.inl hu.ne')).const_mul ((k : ℝ) * α)
  have h2 : HasDerivAt stdExp
      (2 * Real.pi * Complex.I * stdExp ((k : ℝ) * α * u ^ θ))
      ((k : ℝ) * α * u ^ θ) :=
    CircleMethod.hasDerivAt_stdExp _
  have hderiv_eq : ((k : ℝ) * α * (θ * u ^ (θ - 1))) •
      (2 * Real.pi * Complex.I * stdExp ((k : ℝ) * α * u ^ θ)) =
      twistWeightDeriv α k θ u := by
    rw [Complex.real_smul]
    dsimp only [twistWeightDeriv]
    push_cast
    ring
  exact hderiv_eq ▸ (h2.scomp u h1)

private lemma continuousOn_twistWeight_Ici (α : ℝ) (k : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    ContinuousOn (twistWeight α k θ) (Set.Ici 0) := by
  have hrpow : ContinuousOn (fun u : ℝ ↦ u ^ θ) (Set.Ici 0) :=
    ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hθ.le
  exact CircleMethod.continuous_stdExp.comp_continuousOn (continuousOn_const.mul hrpow)

private lemma continuousOn_twistWeight (α : ℝ) (k : ℕ) {θ : ℝ} (hθ : 0 < θ)
    {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (twistWeight α k θ) (Set.Icc a b) :=
  (continuousOn_twistWeight_Ici α k hθ).mono fun _ hu ↦ le_trans ha.le hu.1

private lemma continuousOn_twistWeightDeriv (α : ℝ) (k : ℕ) {θ : ℝ} (hθ : 0 < θ)
    {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (twistWeightDeriv α k θ) (Set.Icc a b) := by
  have hrpow : ContinuousOn (fun u : ℝ ↦ u ^ (θ - 1)) (Set.Icc a b) :=
    ContinuousOn.rpow_const continuousOn_id fun _ hu ↦ Or.inl (lt_of_lt_of_le ha hu.1).ne'
  have hreal : ContinuousOn
      (fun u : ℝ ↦ ((2 * Real.pi * (k : ℝ) * α * θ * u ^ (θ - 1) : ℝ) : ℂ)) (Set.Icc a b) :=
    Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hrpow)
  exact (hreal.mul continuousOn_const).mul (continuousOn_twistWeight α k hθ ha)

private lemma integral_twistWeightDeriv (α : ℝ) (k : ℕ) {θ : ℝ} (hθ : 0 < θ) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    ∫ u in a..b, twistWeightDeriv α k θ u =
      twistWeight α k θ b - twistWeight α k θ a := by
  have huIcc : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro u hu
    rw [huIcc] at hu
    exact hasDerivAt_twistWeight α k θ (lt_of_lt_of_le ha hu.1)
  · apply ContinuousOn.intervalIntegrable
    rw [huIcc]
    exact continuousOn_twistWeightDeriv α k hθ ha

private lemma ofReal_psi_eq_sum_ite {u X : ℝ} (hu0 : 0 ≤ u) (huX : u ≤ X) :
    (Chebyshev.psi u : ℂ) =
      ∑ n ∈ Finset.Ioc 0 ⌊X⌋₊, if (n : ℝ) ≤ u then (Λ n : ℂ) else 0 := by
  rw [Chebyshev.psi, Complex.ofReal_sum, ← Finset.sum_filter]
  congr 1
  have hfl : ⌊u⌋₊ ≤ ⌊X⌋₊ := Nat.floor_mono huX
  ext n
  simp only [Finset.mem_filter, Finset.mem_Ioc, ← Nat.le_floor_iff hu0]
  omega

private noncomputable def stepIntegrand (α : ℝ) (k : ℕ) (θ : ℝ) (n : ℕ) (u : ℝ) : ℂ :=
  if (n : ℝ) ≤ u then (Λ n : ℂ) * twistWeightDeriv α k θ u else 0

private lemma stepIntegrand_le_x (α : ℝ) (k : ℕ) {θ : ℝ} (hθ : 0 < θ) {x : ℝ} (hx : 0 < x)
    {n : ℕ} (hn : n ∈ Finset.Ioc 0 ⌊x⌋₊) :
    IntervalIntegrable (stepIntegrand α k θ n) volume x (2 * x) ∧
      ∫ u in x..(2 * x), stepIntegrand α k θ n u =
        (Λ n : ℂ) * (twistWeight α k θ (2 * x) - twistWeight α k θ x) := by
  have hnx : (n : ℝ) ≤ x :=
    (Nat.cast_le.mpr (Finset.mem_Ioc.mp hn).2).trans (Nat.floor_le hx.le)
  have hx2 : x ≤ 2 * x := by linarith
  have huIcc : Set.uIcc x (2 * x) = Set.Icc x (2 * x) := Set.uIcc_of_le hx2
  have hcongr_uIoc : ∀ u ∈ Set.uIoc x (2 * x),
      stepIntegrand α k θ n u = (Λ n : ℂ) * twistWeightDeriv α k θ u := by
    intro u hu
    rw [Set.uIoc_of_le hx2] at hu
    dsimp only [stepIntegrand]
    split_ifs with h
    · rfl
    · linarith [hu.1]
  have hbase : IntervalIntegrable
      (fun u ↦ (Λ n : ℂ) * twistWeightDeriv α k θ u) volume x (2 * x) := by
    apply ContinuousOn.intervalIntegrable
    rw [huIcc]
    exact continuousOn_const.mul (continuousOn_twistWeightDeriv α k hθ hx)
  refine ⟨hbase.congr fun u hu ↦ (hcongr_uIoc u hu).symm, ?_⟩
  have heq : ∫ u in x..(2 * x), stepIntegrand α k θ n u =
      ∫ u in x..(2 * x), (Λ n : ℂ) * twistWeightDeriv α k θ u := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [huIcc] at hu
    dsimp only [stepIntegrand]
    split_ifs with h
    · rfl
    · linarith [hu.1]
  rw [heq, intervalIntegral.integral_const_mul, integral_twistWeightDeriv α k hθ hx hx2]

private lemma stepIntegrand_gt_x (α : ℝ) (k : ℕ) {θ : ℝ} (hθ : 0 < θ) {x : ℝ} (hx : 0 < x)
    {n : ℕ} (hn : n ∈ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊) :
    IntervalIntegrable (stepIntegrand α k θ n) volume x (2 * x) ∧
      ∫ u in x..(2 * x), stepIntegrand α k θ n u =
        (Λ n : ℂ) * (twistWeight α k θ (2 * x) - twistWeight α k θ (n : ℝ)) := by
  obtain ⟨hxn, hn2x⟩ := (mem_Ioc_floor_two_mul_iff hx.le).mp hn
  have hn_pos : 0 < (n : ℝ) := lt_trans hx hxn
  have hae_zero : stepIntegrand α k θ n =ᶠ[ae (volume.restrict (Set.uIoc x (n : ℝ)))] 0 := by
    have hne : ∀ᵐ u : ℝ ∂volume, u ≠ (n : ℝ) := by
      rw [Filter.Eventually, MeasureTheory.mem_ae_iff]
      convert @Real.volume_singleton (n : ℝ)
      ext u
      simp
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc,
      MeasureTheory.ae_restrict_of_ae hne] with u hu hune
    rw [Set.uIoc_of_le hxn.le] at hu
    have hlt : u < (n : ℝ) := lt_of_le_of_ne hu.2 hune
    dsimp only [stepIntegrand, Pi.zero_apply]
    split_ifs with h
    · linarith
    · rfl
  have hInt1 : IntervalIntegrable (stepIntegrand α k θ n) volume x (n : ℝ) :=
    (intervalIntegrable_const (c := (0 : ℂ))).congr_ae hae_zero.symm
  have hVal1 : ∫ u in x..(n : ℝ), stepIntegrand α k θ n u = 0 := by
    have hcongr := intervalIntegral.integral_congr_ae (ae_imp_of_ae_restrict hae_zero)
    simpa using hcongr
  have huIcc2 : Set.uIcc (n : ℝ) (2 * x) = Set.Icc (n : ℝ) (2 * x) := Set.uIcc_of_le hn2x
  have hbase2 : IntervalIntegrable
      (fun u ↦ (Λ n : ℂ) * twistWeightDeriv α k θ u) volume (n : ℝ) (2 * x) := by
    apply ContinuousOn.intervalIntegrable
    rw [huIcc2]
    exact continuousOn_const.mul (continuousOn_twistWeightDeriv α k hθ hn_pos)
  have hInt2 : IntervalIntegrable (stepIntegrand α k θ n) volume (n : ℝ) (2 * x) := by
    refine hbase2.congr fun u hu ↦ ?_
    rw [Set.uIoc_of_le hn2x] at hu
    dsimp only [stepIntegrand]
    split_ifs with h
    · rfl
    · linarith [hu.1]
  have hVal2 : ∫ u in (n : ℝ)..(2 * x), stepIntegrand α k θ n u =
      (Λ n : ℂ) * (twistWeight α k θ (2 * x) - twistWeight α k θ (n : ℝ)) := by
    have heq : ∫ u in (n : ℝ)..(2 * x), stepIntegrand α k θ n u =
        ∫ u in (n : ℝ)..(2 * x), (Λ n : ℂ) * twistWeightDeriv α k θ u := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [huIcc2] at hu
      dsimp only [stepIntegrand]
      split_ifs with h
      · rfl
      · linarith [hu.1]
    rw [heq, intervalIntegral.integral_const_mul, integral_twistWeightDeriv α k hθ hn_pos hn2x]
  refine ⟨hInt1.trans hInt2, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hInt1 hInt2, hVal1, zero_add, hVal2]

private lemma intervalIntegrable_psi_mul_twistWeightDeriv
    (α : ℝ) (k : ℕ) {θ : ℝ} (hθ : 0 < θ) {x : ℝ} (hx : 0 < x) :
    IntervalIntegrable
      (fun u ↦ (Chebyshev.psi u : ℂ) * twistWeightDeriv α k θ u) volume x (2 * x) := by
  have hx2 : x ≤ 2 * x := by linarith
  have hle_fl : ⌊x⌋₊ ≤ ⌊2 * x⌋₊ := Nat.floor_mono hx2
  have hunion : Finset.Ioc 0 ⌊x⌋₊ ∪ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊ = Finset.Ioc 0 ⌊2 * x⌋₊ :=
    Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) hle_fl
  have hsum : IntervalIntegrable
      (fun u ↦ ∑ n ∈ Finset.Ioc 0 ⌊2 * x⌋₊, stepIntegrand α k θ n u) volume x (2 * x) := by
    rw [show (fun u ↦ ∑ n ∈ Finset.Ioc 0 ⌊2 * x⌋₊, stepIntegrand α k θ n u) =
        ∑ n ∈ Finset.Ioc 0 ⌊2 * x⌋₊, stepIntegrand α k θ n by ext u; simp]
    refine IntervalIntegrable.sum (Finset.Ioc 0 ⌊2 * x⌋₊) fun n hn ↦ ?_
    rw [← hunion, Finset.mem_union] at hn
    rcases hn with hn1 | hn2
    · exact (stepIntegrand_le_x α k hθ hx hn1).1
    · exact (stepIntegrand_gt_x α k hθ hx hn2).1
  refine hsum.congr fun u hu ↦ ?_
  rw [Set.uIoc_of_le hx2] at hu
  rw [ofReal_psi_eq_sum_ite (le_trans hx.le hu.1.le) hu.2, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  dsimp only [stepIntegrand]
  split_ifs <;> simp

/-! ### Abel / Riemann--Stieltjes summation identity -/

/-- Exact Abel summation identity expressing `vinogradovTwistSum α k x θ` in terms of Chebyshev's
summatory function `Chebyshev.psi` at the endpoints $x, 2x$ and the derivative integral over
$[x, 2x]$. Proved under standard Lean axioms. -/
theorem vinogradovTwistSum_eq_psi_mul_sub_integral
    (α : ℝ) (k : ℕ) {x θ : ℝ} (hx : 0 < x) (hθ : 0 < θ) :
    vinogradovTwistSum α k x θ =
      (Chebyshev.psi (2 * x) : ℂ) * stdExp ((k : ℝ) * α * (2 * x) ^ θ) -
      (Chebyshev.psi x : ℂ) * stdExp ((k : ℝ) * α * x ^ θ) -
      ∫ u in x..(2 * x), (Chebyshev.psi u : ℂ) *
        (((2 * Real.pi * (k : ℝ) * α * θ * u ^ (θ - 1) : ℝ) : ℂ) *
          Complex.I * stdExp ((k : ℝ) * α * u ^ θ)) := by
  have hx2 : x ≤ 2 * x := by linarith
  have hle_fl : ⌊x⌋₊ ≤ ⌊2 * x⌋₊ := Nat.floor_mono hx2
  have hunion : Finset.Ioc 0 ⌊x⌋₊ ∪ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊ = Finset.Ioc 0 ⌊2 * x⌋₊ :=
    Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) hle_fl
  have hdisj : Disjoint (Finset.Ioc 0 ⌊x⌋₊) (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊) :=
    Finset.Ioc_disjoint_Ioc_of_le le_rfl
  have hint_eq :
      (∫ u in x..(2 * x), (Chebyshev.psi u : ℂ) * twistWeightDeriv α k θ u) =
        ∑ n ∈ Finset.Ioc 0 ⌊2 * x⌋₊, ∫ u in x..(2 * x), stepIntegrand α k θ n u := by
    have hcongr :
        (∫ u in x..(2 * x), (Chebyshev.psi u : ℂ) * twistWeightDeriv α k θ u) =
          ∫ u in x..(2 * x), ∑ n ∈ Finset.Ioc 0 ⌊2 * x⌋₊, stepIntegrand α k θ n u := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [Set.uIcc_of_le hx2] at hu
      dsimp only
      rw [ofReal_psi_eq_sum_ite (le_trans hx.le hu.1) hu.2, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      dsimp only [stepIntegrand]
      split_ifs <;> simp
    rw [hcongr]
    refine intervalIntegral.integral_finsetSum fun n hn ↦ ?_
    rw [← hunion, Finset.mem_union] at hn
    rcases hn with hn1 | hn2
    · exact (stepIntegrand_le_x α k hθ hx hn1).1
    · exact (stepIntegrand_gt_x α k hθ hx hn2).1
  rw [show (∫ u in x..(2 * x), (Chebyshev.psi u : ℂ) *
        (((2 * Real.pi * (k : ℝ) * α * θ * u ^ (θ - 1) : ℝ) : ℂ) *
          Complex.I * stdExp ((k : ℝ) * α * u ^ θ))) =
      ∫ u in x..(2 * x), (Chebyshev.psi u : ℂ) * twistWeightDeriv α k θ u from rfl, hint_eq,
    ← hunion, Finset.sum_union hdisj]
  have hsum1 :
      (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, ∫ u in x..(2 * x), stepIntegrand α k θ n u) =
        (Chebyshev.psi x : ℂ) * twistWeight α k θ (2 * x) -
          (Chebyshev.psi x : ℂ) * twistWeight α k θ x := by
    calc (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, ∫ u in x..(2 * x), stepIntegrand α k θ n u)
        = ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,
            (Λ n : ℂ) * (twistWeight α k θ (2 * x) - twistWeight α k θ x) :=
          Finset.sum_congr rfl fun n hn ↦ (stepIntegrand_le_x α k hθ hx hn).2
      _ = (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, (Λ n : ℂ)) *
            (twistWeight α k θ (2 * x) - twistWeight α k θ x) := by
          rw [Finset.sum_mul]
      _ = (Chebyshev.psi x : ℂ) * twistWeight α k θ (2 * x) -
            (Chebyshev.psi x : ℂ) * twistWeight α k θ x := by
          rw [Chebyshev.psi, Complex.ofReal_sum, mul_sub]
  have hsum2 :
      (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊, ∫ u in x..(2 * x), stepIntegrand α k θ n u) =
        ((Chebyshev.psi (2 * x) : ℂ) - (Chebyshev.psi x : ℂ)) * twistWeight α k θ (2 * x) -
          vinogradovTwistSum α k x θ := by
    have hpsi_diff :
        (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊, (Λ n : ℂ)) =
          (Chebyshev.psi (2 * x) : ℂ) - (Chebyshev.psi x : ℂ) := by
      simp only [Chebyshev.psi, ← hunion, Finset.sum_union hdisj, Complex.ofReal_add,
        Complex.ofReal_sum, add_sub_cancel_left]
    calc (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊, ∫ u in x..(2 * x), stepIntegrand α k θ n u)
        = ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
            ((Λ n : ℂ) * twistWeight α k θ (2 * x) -
              (Λ n : ℂ) * twistWeight α k θ (n : ℝ)) := by
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          rw [(stepIntegrand_gt_x α k hθ hx hn).2, mul_sub]
      _ = (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊, (Λ n : ℂ)) * twistWeight α k θ (2 * x) -
            vinogradovTwistSum α k x θ := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul, vinogradovTwistSum_def]
          rfl
      _ = ((Chebyshev.psi (2 * x) : ℂ) - (Chebyshev.psi x : ℂ)) * twistWeight α k θ (2 * x) -
            vinogradovTwistSum α k x θ := by
          rw [hpsi_diff]
  rw [hsum1, hsum2]
  dsimp only [twistWeight]
  ring

/-! ### Private explicit-formula smooth-model helpers -/

private noncomputable def psiMainModel (T u : ℝ) : ℂ :=
  (u : ℂ) - ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T,
    (RiemannZeta.zetaZeroOrder ρ : ℂ) * (u : ℂ) ^ ρ / ρ

private noncomputable def psiMainModelDeriv (T u : ℝ) : ℂ :=
  1 - ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T,
    (RiemannZeta.zetaZeroOrder ρ : ℂ) * (u : ℂ) ^ (ρ - 1)

private lemma hasDerivAt_ofReal_cpow_div {ρ : ℂ} (hρ : ρ ≠ 0) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ ρ / ρ) ((u : ℂ) ^ (ρ - 1)) u := by
  have hr : ρ - 1 ≠ -1 := fun h ↦ hρ (by linear_combination h)
  simpa only [sub_add_cancel] using hasDerivAt_ofReal_cpow_const' hu.ne' hr

private lemma hasDerivAt_psiMainModel (T : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (psiMainModel T) (psiMainModelDeriv T u) u := by
  have hsum : HasDerivAt
      (fun t : ℝ ↦ ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T,
        (RiemannZeta.zetaZeroOrder ρ : ℂ) * (t : ℂ) ^ ρ / ρ)
      (∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T,
        (RiemannZeta.zetaZeroOrder ρ : ℂ) * (u : ℂ) ^ (ρ - 1)) u := by
    rw [show (fun t : ℝ ↦ ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T,
          (RiemannZeta.zetaZeroOrder ρ : ℂ) * (t : ℂ) ^ ρ / ρ) =
        ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T,
          fun t : ℝ ↦ (RiemannZeta.zetaZeroOrder ρ : ℂ) * ((t : ℂ) ^ ρ / ρ) by
      ext t; simp [mul_div_assoc]]
    refine HasDerivAt.sum fun ρ hρ ↦ ?_
    have hre := RiemannZeta.re_mem_Ioo_of_mem_zetaZerosInBox le_rfl hρ
    have hne : ρ ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hre; exact lt_irrefl 0 hre.1
    exact (hasDerivAt_ofReal_cpow_div hne hu).const_mul (RiemannZeta.zetaZeroOrder ρ : ℂ)
  exact Complex.ofRealCLM.hasDerivAt.sub hsum

private lemma continuousOn_ofReal_cpow (s : ℂ) {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (fun u : ℝ ↦ (u : ℂ) ^ s) (Set.Icc a b) :=
  ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun _ hu ↦
    Complex.ofReal_mem_slitPlane.mpr (lt_of_lt_of_le ha hu.1)

private lemma continuousOn_psiMainModel (T : ℝ) {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (psiMainModel T) (Set.Icc a b) := by
  refine Complex.continuous_ofReal.continuousOn.sub ?_
  refine continuousOn_finsetSum _ fun ρ _ ↦ ?_
  exact (continuousOn_const.mul (continuousOn_ofReal_cpow ρ ha)).div_const ρ

private lemma continuousOn_psiMainModelDeriv (T : ℝ) {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (psiMainModelDeriv T) (Set.Icc a b) := by
  refine continuousOn_const.sub ?_
  refine continuousOn_finsetSum _ fun ρ _ ↦ ?_
  exact continuousOn_const.mul (continuousOn_ofReal_cpow (ρ - 1) ha)

private lemma psiMainModel_ibp (α : ℝ) (k : ℕ) {θ : ℝ} (hθ : 0 < θ) (T : ℝ)
    {x : ℝ} (hx : 0 < x) :
    psiMainModel T (2 * x) * twistWeight α k θ (2 * x) -
      psiMainModel T x * twistWeight α k θ x -
      (∫ u in x..(2 * x), psiMainModel T u * twistWeightDeriv α k θ u) =
      (∫ u in x..(2 * x), stdExp ((k : ℝ) * α * u ^ θ)) -
        ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T,
          (RiemannZeta.zetaZeroOrder ρ : ℂ) *
            ∫ u in x..(2 * x), (u : ℂ) ^ (ρ - 1) * stdExp ((k : ℝ) * α * u ^ θ) := by
  have hx2 : x ≤ 2 * x := by linarith
  have huIcc : Set.uIcc x (2 * x) = Set.Icc x (2 * x) := Set.uIcc_of_le hx2
  have hInt1 : IntervalIntegrable
      (fun u ↦ psiMainModelDeriv T u * twistWeight α k θ u) volume x (2 * x) := by
    apply ContinuousOn.intervalIntegrable
    rw [huIcc]
    exact (continuousOn_psiMainModelDeriv T hx).mul (continuousOn_twistWeight α k hθ hx)
  have hInt2 : IntervalIntegrable
      (fun u ↦ psiMainModel T u * twistWeightDeriv α k θ u) volume x (2 * x) := by
    apply ContinuousOn.intervalIntegrable
    rw [huIcc]
    exact (continuousOn_psiMainModel T hx).mul (continuousOn_twistWeightDeriv α k hθ hx)
  have hftc :
      (∫ u in x..(2 * x),
        psiMainModelDeriv T u * twistWeight α k θ u +
          psiMainModel T u * twistWeightDeriv α k θ u) =
        psiMainModel T (2 * x) * twistWeight α k θ (2 * x) -
          psiMainModel T x * twistWeight α k θ x := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u ↦ psiMainModel T u * twistWeight α k θ u)
    · intro u hu
      rw [huIcc] at hu
      have hu_pos : 0 < u := lt_of_lt_of_le hx hu.1
      exact (hasDerivAt_psiMainModel T hu_pos).mul (hasDerivAt_twistWeight α k θ hu_pos)
    · exact hInt1.add hInt2
  rw [intervalIntegral.integral_add hInt1 hInt2] at hftc
  have hibp :
      psiMainModel T (2 * x) * twistWeight α k θ (2 * x) -
        psiMainModel T x * twistWeight α k θ x -
        (∫ u in x..(2 * x), psiMainModel T u * twistWeightDeriv α k θ u) =
        ∫ u in x..(2 * x), psiMainModelDeriv T u * twistWeight α k θ u := by
    linear_combination hftc.symm
  rw [hibp]
  have hInt_main : IntervalIntegrable (twistWeight α k θ) volume x (2 * x) := by
    apply ContinuousOn.intervalIntegrable
    rw [huIcc]
    exact continuousOn_twistWeight α k hθ hx
  have hInt_term : ∀ ρ ∈ RiemannZeta.zetaZerosInBox 0 T,
      IntervalIntegrable
        (fun u : ℝ ↦ (RiemannZeta.zetaZeroOrder ρ : ℂ) *
          ((u : ℂ) ^ (ρ - 1) * twistWeight α k θ u)) volume x (2 * x) := by
    intro ρ _
    apply ContinuousOn.intervalIntegrable
    rw [huIcc]
    exact continuousOn_const.mul
      ((continuousOn_ofReal_cpow (ρ - 1) hx).mul (continuousOn_twistWeight α k hθ hx))
  have hInt_sum : IntervalIntegrable
      (fun u : ℝ ↦ ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T,
        (RiemannZeta.zetaZeroOrder ρ : ℂ) * ((u : ℂ) ^ (ρ - 1) * twistWeight α k θ u))
      volume x (2 * x) := by
    rw [show (fun u : ℝ ↦ ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T,
          (RiemannZeta.zetaZeroOrder ρ : ℂ) * ((u : ℂ) ^ (ρ - 1) * twistWeight α k θ u)) =
        ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T,
          fun u : ℝ ↦ (RiemannZeta.zetaZeroOrder ρ : ℂ) *
            ((u : ℂ) ^ (ρ - 1) * twistWeight α k θ u) by ext u; simp]
    exact IntervalIntegrable.sum _ hInt_term
  have hexpand :
      (fun u : ℝ ↦ psiMainModelDeriv T u * twistWeight α k θ u) =
        fun u : ℝ ↦ twistWeight α k θ u -
          ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T,
            (RiemannZeta.zetaZeroOrder ρ : ℂ) * ((u : ℂ) ^ (ρ - 1) * twistWeight α k θ u) := by
    ext u
    simp only [psiMainModelDeriv, sub_mul, one_mul, Finset.sum_mul, mul_assoc]
  rw [hexpand, intervalIntegral.integral_sub hInt_main hInt_sum,
    intervalIntegral.integral_finsetSum hInt_term]
  congr 1
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  rw [intervalIntegral.integral_const_mul]
  rfl

/-! ### Truncated explicit-formula decomposition of `vinogradovTwistSum` -/

/-- Truncated explicit-formula decomposition of `vinogradovTwistSum α k x θ` for $x \ge 2$,
$0 < \theta < 1$, and $1 \le T \le x$: the twist sum equals the main oscillatory integral minus the
critical-strip zero sum up to height $T$, up to an error bounded by
$C (1 + k |\alpha| x^\theta) x (\log x)^2 / T$. Proved under standard Lean axioms. -/
theorem exists_vinogradovTwistSum_explicit_decomp :
    ∃ C : ℝ, 0 < C ∧ ∀ (α : ℝ) (k : ℕ) (x θ T : ℝ),
      2 ≤ x → 0 < θ → θ < 1 → 1 ≤ T → T ≤ x →
      ‖vinogradovTwistSum α k x θ -
        ((∫ u in x..(2 * x), stdExp ((k : ℝ) * α * u ^ θ)) -
          ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T,
            (RiemannZeta.zetaZeroOrder ρ : ℂ) *
              ∫ u in x..(2 * x), (u : ℂ) ^ (ρ - 1) * stdExp ((k : ℝ) * α * u ^ θ))‖ ≤
        C * (1 + (k : ℝ) * |α| * x ^ θ) * (x * (Real.log x) ^ 2 / T) := by
  obtain ⟨C₀, hC₀, hEF⟩ := RiemannZeta.exists_psi_truncated_explicit_formula_log_mul
  refine ⟨144 * C₀, by positivity, fun α k x θ T hx hθ0 hθ1 hT1 hTx ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have hx2 : x ≤ 2 * x := by linarith
  have hT_pos : 0 < T := by linarith
  set R : ℝ → ℂ := fun u ↦ (Chebyshev.psi u : ℂ) - psiMainModel T u
  set E : ℝ := x * (Real.log x) ^ 2 / T
  have hE_nn : 0 ≤ E := by positivity
  have hR_bound : ∀ u ∈ Set.Icc x (2 * x), ‖R u‖ ≤ 18 * C₀ * E := by
    intro u hu
    have hu2 : 2 ≤ u := le_trans hx hu.1
    have hTu : T ≤ u := le_trans hTx hu.1
    have hraw : ‖R u‖ ≤ C₀ * (u / T * (Real.log (u * T)) ^ 2) := by
      have heq : R u = (Chebyshev.psi u : ℂ) - (u : ℂ) +
          ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T,
            (RiemannZeta.zetaZeroOrder ρ : ℂ) * (u : ℂ) ^ ρ / ρ := by
        dsimp only [R, psiMainModel]
        ring
      rw [heq]
      exact hEF u T hu2 hT1 hTu
    have huT_pos : 0 < u * T := mul_pos (by linarith) hT_pos
    have huT_ge1 : 1 ≤ u * T := by nlinarith
    have huT_le_cube : u * T ≤ x ^ 3 := by
      calc u * T ≤ (2 * x) * x := mul_le_mul hu.2 hTx hT_pos.le (by linarith)
        _ ≤ x * x * x := by nlinarith
        _ = x ^ 3 := by ring
    have hlog_nn : 0 ≤ Real.log (u * T) := Real.log_nonneg huT_ge1
    have hlog_le : Real.log (u * T) ≤ 3 * Real.log x := by
      calc Real.log (u * T) ≤ Real.log (x ^ 3) := Real.log_le_log huT_pos huT_le_cube
        _ = 3 * Real.log x := by rw [Real.log_pow]; norm_num
    have hlog_sq : (Real.log (u * T)) ^ 2 ≤ 9 * (Real.log x) ^ 2 := by
      have hsq : (Real.log (u * T)) ^ 2 ≤ (3 * Real.log x) ^ 2 :=
        pow_le_pow_left₀ hlog_nn hlog_le 2
      linarith
    have hu_div : u / T ≤ 2 * x / T := div_le_div_of_nonneg_right hu.2 hT_pos.le
    have hprod : u / T * (Real.log (u * T)) ^ 2 ≤ 18 * E := by
      calc u / T * (Real.log (u * T)) ^ 2
          ≤ (2 * x / T) * (9 * (Real.log x) ^ 2) :=
            mul_le_mul hu_div hlog_sq (sq_nonneg _) (by positivity)
        _ = 18 * E := by dsimp only [E]; ring
    exact hraw.trans (by nlinarith)
  have hInt_psi : IntervalIntegrable
      (fun u ↦ (Chebyshev.psi u : ℂ) * twistWeightDeriv α k θ u) volume x (2 * x) :=
    intervalIntegrable_psi_mul_twistWeightDeriv α k hθ0 hx_pos
  have hInt_M : IntervalIntegrable
      (fun u ↦ psiMainModel T u * twistWeightDeriv α k θ u) volume x (2 * x) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hx2]
    exact (continuousOn_psiMainModel T hx_pos).mul (continuousOn_twistWeightDeriv α k hθ0 hx_pos)
  have hdiff_eq :
      vinogradovTwistSum α k x θ -
        ((∫ u in x..(2 * x), stdExp ((k : ℝ) * α * u ^ θ)) -
          ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T,
            (RiemannZeta.zetaZeroOrder ρ : ℂ) *
              ∫ u in x..(2 * x), (u : ℂ) ^ (ρ - 1) * stdExp ((k : ℝ) * α * u ^ θ)) =
        R (2 * x) * twistWeight α k θ (2 * x) -
          R x * twistWeight α k θ x -
          ∫ u in x..(2 * x), R u * twistWeightDeriv α k θ u := by
    rw [vinogradovTwistSum_eq_psi_mul_sub_integral α k hx_pos hθ0,
      ← psiMainModel_ibp α k hθ0 T hx_pos]
    have hInt_sub :
        (∫ u in x..(2 * x), R u * twistWeightDeriv α k θ u) =
          (∫ u in x..(2 * x), (Chebyshev.psi u : ℂ) * twistWeightDeriv α k θ u) -
            ∫ u in x..(2 * x), psiMainModel T u * twistWeightDeriv α k θ u := by
      have hfun : (fun u ↦ R u * twistWeightDeriv α k θ u) =
          fun u ↦ (Chebyshev.psi u : ℂ) * twistWeightDeriv α k θ u -
            psiMainModel T u * twistWeightDeriv α k θ u := by
        ext u; dsimp only [R]; ring
      rw [hfun, intervalIntegral.integral_sub hInt_psi hInt_M]
    rw [hInt_sub]
    dsimp only [R, twistWeight, twistWeightDeriv]
    ring
  rw [hdiff_eq]
  have hterm1 : ‖R (2 * x) * twistWeight α k θ (2 * x)‖ ≤ 18 * C₀ * E := by
    rw [norm_mul, twistWeight, norm_stdExp, mul_one]
    exact hR_bound (2 * x) ⟨hx2, le_rfl⟩
  have hterm2 : ‖R x * twistWeight α k θ x‖ ≤ 18 * C₀ * E := by
    rw [norm_mul, twistWeight, norm_stdExp, mul_one]
    exact hR_bound x ⟨le_rfl, hx2⟩
  have hterm3 :
      ‖∫ u in x..(2 * x), R u * twistWeightDeriv α k θ u‖ ≤
        144 * C₀ * ((k : ℝ) * |α| * x ^ θ) * E := by
    have hderiv_bd : ∀ u ∈ Set.uIoc x (2 * x),
        ‖R u * twistWeightDeriv α k θ u‖ ≤
          (18 * C₀ * E) * (8 * (k : ℝ) * |α| * x ^ (θ - 1)) := by
      intro u hu
      rw [Set.uIoc_of_le hx2] at hu
      have hu_pos : 0 < u := lt_trans hx_pos hu.1
      have hRu : ‖R u‖ ≤ 18 * C₀ * E := hR_bound u ⟨hu.1.le, hu.2⟩
      have hφ' : ‖twistWeightDeriv α k θ u‖ ≤ 8 * (k : ℝ) * |α| * x ^ (θ - 1) := by
        dsimp only [twistWeightDeriv]
        rw [norm_mul, norm_mul, Complex.norm_I, mul_one, norm_stdExp, mul_one,
          Complex.norm_real, Real.norm_eq_abs]
        have hu_pow_pos : 0 < u ^ (θ - 1) := Real.rpow_pos_of_pos hu_pos _
        have habs :
            |2 * Real.pi * (k : ℝ) * α * θ * u ^ (θ - 1)| =
              2 * Real.pi * (k : ℝ) * |α| * θ * u ^ (θ - 1) := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity),
            abs_of_nonneg (Nat.cast_nonneg k), abs_of_pos hθ0, abs_of_pos hu_pow_pos]
        rw [habs]
        have hrpow_le : u ^ (θ - 1) ≤ x ^ (θ - 1) :=
          Real.rpow_le_rpow_of_nonpos hx_pos hu.1.le (by linarith)
        have hpiθ : 2 * Real.pi * θ ≤ 8 := by nlinarith [Real.pi_lt_four]
        have hcoef : 2 * Real.pi * (k : ℝ) * |α| * θ ≤ 8 * (k : ℝ) * |α| := by
          calc 2 * Real.pi * (k : ℝ) * |α| * θ
              = (2 * Real.pi * θ) * ((k : ℝ) * |α|) := by ring
            _ ≤ 8 * ((k : ℝ) * |α|) := mul_le_mul_of_nonneg_right hpiθ (by positivity)
            _ = 8 * (k : ℝ) * |α| := by ring
        exact mul_le_mul hcoef hrpow_le hu_pow_pos.le (by positivity)
      rw [norm_mul]
      exact mul_le_mul hRu hφ' (norm_nonneg _) (by positivity)
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hderiv_bd
    have habs_len : |2 * x - x| = x := by
      rw [show 2 * x - x = x by ring, abs_of_pos hx_pos]
    rw [habs_len] at hint_le
    have hx_pow_mul : x ^ (θ - 1) * x = x ^ θ := by
      calc x ^ (θ - 1) * x = x ^ (θ - 1) * x ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = x ^ (θ - 1 + 1) := (Real.rpow_add hx_pos (θ - 1) 1).symm
        _ = x ^ θ := by ring_nf
    calc ‖∫ u in x..(2 * x), R u * twistWeightDeriv α k θ u‖
        ≤ (18 * C₀ * E) * (8 * (k : ℝ) * |α| * x ^ (θ - 1)) * x := hint_le
      _ = 144 * C₀ * (x ^ (θ - 1) * x) * (k : ℝ) * |α| * E := by ring
      _ = 144 * C₀ * ((k : ℝ) * |α| * x ^ θ) * E := by rw [hx_pow_mul]; ring
  have htri :
      ‖R (2 * x) * twistWeight α k θ (2 * x) - R x * twistWeight α k θ x -
        ∫ u in x..(2 * x), R u * twistWeightDeriv α k θ u‖ ≤
        ‖R (2 * x) * twistWeight α k θ (2 * x)‖ + ‖R x * twistWeight α k θ x‖ +
          ‖∫ u in x..(2 * x), R u * twistWeightDeriv α k θ u‖ := by
    linarith [norm_sub_le (R (2 * x) * twistWeight α k θ (2 * x) - R x * twistWeight α k θ x)
      (∫ u in x..(2 * x), R u * twistWeightDeriv α k θ u),
      norm_sub_le (R (2 * x) * twistWeight α k θ (2 * x)) (R x * twistWeight α k θ x)]
  have hkαx : 0 ≤ (k : ℝ) * |α| * x ^ θ := by positivity
  calc ‖R (2 * x) * twistWeight α k θ (2 * x) - R x * twistWeight α k θ x -
        ∫ u in x..(2 * x), R u * twistWeightDeriv α k θ u‖
      ≤ 18 * C₀ * E + 18 * C₀ * E + 144 * C₀ * ((k : ℝ) * |α| * x ^ θ) * E :=
        htri.trans (add_le_add (add_le_add hterm1 hterm2) hterm3)
    _ ≤ 144 * C₀ * (1 + (k : ℝ) * |α| * x ^ θ) * E := by nlinarith

/-- Specialization of `exists_vinogradovTwistSum_explicit_decomp` at truncation height $T = x$: for
$x \ge 2$ and $0 < \theta < 1$, the explicit-formula error is bounded by
$C (1 + k |\alpha| x^\theta) (\log x)^2$. Proved under standard Lean axioms. -/
theorem exists_vinogradovTwistSum_explicit_decomp_self :
    ∃ C : ℝ, 0 < C ∧ ∀ (α : ℝ) (k : ℕ) (x θ : ℝ),
      2 ≤ x → 0 < θ → θ < 1 →
      ‖vinogradovTwistSum α k x θ -
        ((∫ u in x..(2 * x), stdExp ((k : ℝ) * α * u ^ θ)) -
          ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 x,
            (RiemannZeta.zetaZeroOrder ρ : ℂ) *
              ∫ u in x..(2 * x), (u : ℂ) ^ (ρ - 1) * stdExp ((k : ℝ) * α * u ^ θ))‖ ≤
        C * (1 + (k : ℝ) * |α| * x ^ θ) * (Real.log x) ^ 2 := by
  obtain ⟨C, hC, hdecomp⟩ := exists_vinogradovTwistSum_explicit_decomp
  refine ⟨C, hC, fun α k x θ hx hθ0 hθ1 ↦ ?_⟩
  have h := hdecomp α k x θ x hx hθ0 hθ1 (by linarith) le_rfl
  have hx_ne : x ≠ 0 := by linarith
  rwa [mul_div_cancel_left₀ ((Real.log x) ^ 2) hx_ne] at h

/-! ### Piecewise low/high-ordinate zero-sum bound and combined upper bound -/

/-- Piecewise bound on the critical-strip zero sum up to height $T$, splitting zeros at the
stationary-phase ordinate cutoff `zeroCutoff α k x θ` into the low-ordinate second-derivative
regime and the high-ordinate first-derivative regime. Proved under standard Lean axioms. -/
theorem exists_norm_zeroSum_integral_le_low_add_high {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (α : ℝ) (k : ℕ) (x T : ℝ),
      2 ≤ x → 1 ≤ T →
      ‖∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T,
          (RiemannZeta.zetaZeroOrder ρ : ℂ) *
            ∫ u in x..(2 * x), (u : ℂ) ^ (ρ - 1) * stdExp ((k : ℝ) * α * u ^ θ)‖ ≤
        C * ((Real.sqrt (1 + θ * (k : ℝ) * |α| * x ^ θ))⁻¹ *
          (∑ ρ ∈ (RiemannZeta.zetaZerosInBox 0 T).filter
              (fun ρ ↦ |ρ.im| ≤ zeroCutoff α k x θ),
            (RiemannZeta.zetaZeroOrder ρ : ℝ) * x ^ ρ.re) +
          ∑ ρ ∈ (RiemannZeta.zetaZerosInBox 0 T).filter
              (fun ρ ↦ zeroCutoff α k x θ ≤ |ρ.im|),
            (RiemannZeta.zetaZeroOrder ρ : ℝ) * (x ^ ρ.re / (1 + |ρ.im|))) := by
  obtain ⟨C₁, hC₁, hlow⟩ := exists_norm_zeroMode_integral_le_low hθ0 hθ1
  obtain ⟨C₂, _, hhigh⟩ := exists_norm_zeroMode_integral_le_high hθ0 hθ1
  refine ⟨max C₁ C₂, lt_max_of_lt_left hC₁, fun α k x T hx _ ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  set C : ℝ := max C₁ C₂
  have hC₁_le : C₁ ≤ C := le_max_left C₁ C₂
  have hC₂_le : C₂ ≤ C := le_max_right C₁ C₂
  set Z : Finset ℂ := RiemannZeta.zetaZerosInBox 0 T
  set U : ℝ := zeroCutoff α k x θ
  set Sinv : ℝ := (Real.sqrt (1 + θ * (k : ℝ) * |α| * x ^ θ))⁻¹
  have hSinv_nn : 0 ≤ Sinv := inv_nonneg.mpr (Real.sqrt_nonneg _)
  set I_zero : ℂ → ℂ := fun ρ ↦
    ∫ u in x..(2 * x), (u : ℂ) ^ (ρ - 1) * stdExp ((k : ℝ) * α * u ^ θ)
  have htri :
      ‖∑ ρ ∈ Z, (RiemannZeta.zetaZeroOrder ρ : ℂ) * I_zero ρ‖ ≤
        ∑ ρ ∈ Z, (RiemannZeta.zetaZeroOrder ρ : ℝ) * ‖I_zero ρ‖ := by
    refine (norm_sum_le Z _).trans (Finset.sum_le_sum fun ρ _ ↦ ?_)
    rw [norm_mul, Complex.norm_natCast]
  have hsplit :
      (∑ ρ ∈ Z, (RiemannZeta.zetaZeroOrder ρ : ℝ) * ‖I_zero ρ‖) =
        (∑ ρ ∈ Z.filter (fun ρ ↦ |ρ.im| ≤ U),
            (RiemannZeta.zetaZeroOrder ρ : ℝ) * ‖I_zero ρ‖) +
          ∑ ρ ∈ Z.filter (fun ρ ↦ ¬ |ρ.im| ≤ U),
            (RiemannZeta.zetaZeroOrder ρ : ℝ) * ‖I_zero ρ‖ :=
    (Finset.sum_filter_add_sum_filter_not Z (fun ρ ↦ |ρ.im| ≤ U) _).symm
  have hlow_sum :
      (∑ ρ ∈ Z.filter (fun ρ ↦ |ρ.im| ≤ U),
          (RiemannZeta.zetaZeroOrder ρ : ℝ) * ‖I_zero ρ‖) ≤
        C * (Sinv * ∑ ρ ∈ Z.filter (fun ρ ↦ |ρ.im| ≤ U),
          (RiemannZeta.zetaZeroOrder ρ : ℝ) * x ^ ρ.re) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun ρ hρ ↦ ?_
    obtain ⟨hρZ, him⟩ := Finset.mem_filter.mp hρ
    obtain ⟨hre0, hre1⟩ := RiemannZeta.re_mem_Ioo_of_mem_zetaZerosInBox le_rfl hρZ
    have hbd := hlow α k x ρ hx hre0 hre1 him
    have hxβ_nn : 0 ≤ x ^ ρ.re := Real.rpow_nonneg hx_pos.le _
    have hbd' : ‖I_zero ρ‖ ≤ C * (Sinv * x ^ ρ.re) := by
      calc ‖I_zero ρ‖ ≤ C₁ * x ^ ρ.re / Real.sqrt (1 + θ * (k : ℝ) * |α| * x ^ θ) := hbd
        _ = C₁ * (Sinv * x ^ ρ.re) := by dsimp only [Sinv]; ring
        _ ≤ C * (Sinv * x ^ ρ.re) :=
          mul_le_mul_of_nonneg_right hC₁_le (mul_nonneg hSinv_nn hxβ_nn)
    calc (RiemannZeta.zetaZeroOrder ρ : ℝ) * ‖I_zero ρ‖
        ≤ (RiemannZeta.zetaZeroOrder ρ : ℝ) * (C * (Sinv * x ^ ρ.re)) :=
          mul_le_mul_of_nonneg_left hbd' (Nat.cast_nonneg _)
      _ = C * (Sinv * ((RiemannZeta.zetaZeroOrder ρ : ℝ) * x ^ ρ.re)) := by ring
  have hhigh_sum :
      (∑ ρ ∈ Z.filter (fun ρ ↦ ¬ |ρ.im| ≤ U),
          (RiemannZeta.zetaZeroOrder ρ : ℝ) * ‖I_zero ρ‖) ≤
        C * ∑ ρ ∈ Z.filter (fun ρ ↦ U ≤ |ρ.im|),
          (RiemannZeta.zetaZeroOrder ρ : ℝ) * (x ^ ρ.re / (1 + |ρ.im|)) := by
    have hsub : Z.filter (fun ρ ↦ ¬ |ρ.im| ≤ U) ⊆ Z.filter (fun ρ ↦ U ≤ |ρ.im|) := by
      intro ρ hρ
      obtain ⟨hρZ, hnot⟩ := Finset.mem_filter.mp hρ
      exact Finset.mem_filter.mpr ⟨hρZ, (not_le.mp hnot).le⟩
    calc (∑ ρ ∈ Z.filter (fun ρ ↦ ¬ |ρ.im| ≤ U),
            (RiemannZeta.zetaZeroOrder ρ : ℝ) * ‖I_zero ρ‖)
        ≤ ∑ ρ ∈ Z.filter (fun ρ ↦ ¬ |ρ.im| ≤ U),
            C * ((RiemannZeta.zetaZeroOrder ρ : ℝ) * (x ^ ρ.re / (1 + |ρ.im|))) := by
          refine Finset.sum_le_sum fun ρ hρ ↦ ?_
          obtain ⟨hρZ, hnot⟩ := Finset.mem_filter.mp hρ
          obtain ⟨hre0, hre1⟩ := RiemannZeta.re_mem_Ioo_of_mem_zetaZerosInBox le_rfl hρZ
          have him : U ≤ |ρ.im| := (not_le.mp hnot).le
          have hbd := hhigh α k x ρ hx hre0 hre1 him
          have hquot_nn : 0 ≤ x ^ ρ.re / (1 + |ρ.im|) :=
            div_nonneg (Real.rpow_nonneg hx_pos.le _) (by positivity)
          have hbd' : ‖I_zero ρ‖ ≤ C * (x ^ ρ.re / (1 + |ρ.im|)) := by
            calc ‖I_zero ρ‖ ≤ C₂ * x ^ ρ.re / (1 + |ρ.im|) := hbd
              _ = C₂ * (x ^ ρ.re / (1 + |ρ.im|)) := by ring
              _ ≤ C * (x ^ ρ.re / (1 + |ρ.im|)) :=
                mul_le_mul_of_nonneg_right hC₂_le hquot_nn
          calc (RiemannZeta.zetaZeroOrder ρ : ℝ) * ‖I_zero ρ‖
              ≤ (RiemannZeta.zetaZeroOrder ρ : ℝ) * (C * (x ^ ρ.re / (1 + |ρ.im|))) :=
                mul_le_mul_of_nonneg_left hbd' (Nat.cast_nonneg _)
            _ = C * ((RiemannZeta.zetaZeroOrder ρ : ℝ) * (x ^ ρ.re / (1 + |ρ.im|))) := by ring
      _ ≤ ∑ ρ ∈ Z.filter (fun ρ ↦ U ≤ |ρ.im|),
            C * ((RiemannZeta.zetaZeroOrder ρ : ℝ) * (x ^ ρ.re / (1 + |ρ.im|))) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun ρ _ _ ↦ ?_
          have hC_nn : 0 ≤ C := (lt_max_of_lt_left hC₁).le
          have hxβ_nn : 0 ≤ x ^ ρ.re := Real.rpow_nonneg hx_pos.le _
          positivity
      _ = C * ∑ ρ ∈ Z.filter (fun ρ ↦ U ≤ |ρ.im|),
            (RiemannZeta.zetaZeroOrder ρ : ℝ) * (x ^ ρ.re / (1 + |ρ.im|)) := by
          rw [← Finset.mul_sum]
  calc ‖∑ ρ ∈ Z, (RiemannZeta.zetaZeroOrder ρ : ℂ) * I_zero ρ‖
      ≤ ∑ ρ ∈ Z, (RiemannZeta.zetaZeroOrder ρ : ℝ) * ‖I_zero ρ‖ := htri
    _ = (∑ ρ ∈ Z.filter (fun ρ ↦ |ρ.im| ≤ U),
            (RiemannZeta.zetaZeroOrder ρ : ℝ) * ‖I_zero ρ‖) +
          ∑ ρ ∈ Z.filter (fun ρ ↦ ¬ |ρ.im| ≤ U),
            (RiemannZeta.zetaZeroOrder ρ : ℝ) * ‖I_zero ρ‖ := hsplit
    _ ≤ C * (Sinv * ∑ ρ ∈ Z.filter (fun ρ ↦ |ρ.im| ≤ U),
            (RiemannZeta.zetaZeroOrder ρ : ℝ) * x ^ ρ.re) +
          C * ∑ ρ ∈ Z.filter (fun ρ ↦ U ≤ |ρ.im|),
            (RiemannZeta.zetaZeroOrder ρ : ℝ) * (x ^ ρ.re / (1 + |ρ.im|)) :=
        add_le_add hlow_sum hhigh_sum
    _ = C * (Sinv * (∑ ρ ∈ Z.filter (fun ρ ↦ |ρ.im| ≤ U),
            (RiemannZeta.zetaZeroOrder ρ : ℝ) * x ^ ρ.re) +
          ∑ ρ ∈ Z.filter (fun ρ ↦ U ≤ |ρ.im|),
            (RiemannZeta.zetaZeroOrder ρ : ℝ) * (x ^ ρ.re / (1 + |ρ.im|))) := by
        ring

/-- Combined upper bound on `‖vinogradovTwistSum α k x θ‖` for $\alpha \neq 0$, $0 < \theta < 1$,
$x \ge 2$, and $k \ge 1$, assembling the main oscillatory integral estimate, the explicit-formula
error at height $T = x$, and the low/high-ordinate zero-sum estimates. Proved under standard Lean
axioms. -/
theorem exists_norm_vinogradovTwistSum_le_main_add_zeroSums
    {α θ : ℝ} (hα : α ≠ 0) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : ℝ) (k : ℕ),
      2 ≤ x → 1 ≤ k →
      ‖vinogradovTwistSum α k x θ‖ ≤
        C * ((k : ℝ)⁻¹ * x ^ (1 - θ) +
          (1 + (k : ℝ) * |α| * x ^ θ) * (Real.log x) ^ 2 +
          (Real.sqrt (1 + θ * (k : ℝ) * |α| * x ^ θ))⁻¹ *
            (∑ ρ ∈ (RiemannZeta.zetaZerosInBox 0 x).filter
                (fun ρ ↦ |ρ.im| ≤ zeroCutoff α k x θ),
              (RiemannZeta.zetaZeroOrder ρ : ℝ) * x ^ ρ.re) +
          ∑ ρ ∈ (RiemannZeta.zetaZerosInBox 0 x).filter
              (fun ρ ↦ zeroCutoff α k x θ ≤ |ρ.im|),
            (RiemannZeta.zetaZeroOrder ρ : ℝ) * (x ^ ρ.re / (1 + |ρ.im|))) := by
  obtain ⟨C_err, _, herr⟩ := exists_vinogradovTwistSum_explicit_decomp_self
  obtain ⟨C_zero, _, hzero⟩ := exists_norm_zeroSum_integral_le_low_add_high hθ0 hθ1
  set C_main : ℝ := 2 / (θ * |α|)
  have hC_main : 0 < C_main := div_pos two_pos (mul_pos hθ0 (abs_pos.mpr hα))
  set C : ℝ := max C_main (max C_err C_zero)
  have hC_pos : 0 < C := lt_max_of_lt_left hC_main
  have h1 : C_main ≤ C := le_max_left _ _
  have h2 : C_err ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have h3 : C_zero ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, hC_pos, fun x k hx hk ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  set I_main : ℂ := ∫ u in x..(2 * x), stdExp ((k : ℝ) * α * u ^ θ)
  set S_zero : ℂ :=
    ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 x,
      (RiemannZeta.zetaZeroOrder ρ : ℂ) *
        ∫ u in x..(2 * x), (u : ℂ) ^ (ρ - 1) * stdExp ((k : ℝ) * α * u ^ θ)
  set T₁ : ℝ := (k : ℝ)⁻¹ * x ^ (1 - θ)
  set T₂ : ℝ := (1 + (k : ℝ) * |α| * x ^ θ) * (Real.log x) ^ 2
  set T₃ : ℝ := (Real.sqrt (1 + θ * (k : ℝ) * |α| * x ^ θ))⁻¹ *
    ∑ ρ ∈ (RiemannZeta.zetaZerosInBox 0 x).filter (fun ρ ↦ |ρ.im| ≤ zeroCutoff α k x θ),
      (RiemannZeta.zetaZeroOrder ρ : ℝ) * x ^ ρ.re
  set T₄ : ℝ :=
    ∑ ρ ∈ (RiemannZeta.zetaZerosInBox 0 x).filter (fun ρ ↦ zeroCutoff α k x θ ≤ |ρ.im|),
      (RiemannZeta.zetaZeroOrder ρ : ℝ) * (x ^ ρ.re / (1 + |ρ.im|))
  have hT₁_nn : 0 ≤ T₁ := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg k))
    (Real.rpow_nonneg hx_pos.le _)
  have hT₂_nn : 0 ≤ T₂ := by positivity
  have hT₃_nn : 0 ≤ T₃ := mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
    (Finset.sum_nonneg fun ρ _ ↦ mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hx_pos.le _))
  have hT₄_nn : 0 ≤ T₄ := Finset.sum_nonneg fun ρ _ ↦
    mul_nonneg (Nat.cast_nonneg _) (div_nonneg (Real.rpow_nonneg hx_pos.le _) (by positivity))
  have hmain_bd : ‖I_main‖ ≤ C * T₁ := by
    have hm := norm_integral_stdExp_rpow_le hα hθ0 hθ1 hx hk
    calc ‖I_main‖ ≤ C_main * (k : ℝ)⁻¹ * x ^ (1 - θ) := hm
      _ = C_main * T₁ := by dsimp only [T₁]; ring
      _ ≤ C * T₁ := mul_le_mul_of_nonneg_right h1 hT₁_nn
  have herr_bd : ‖vinogradovTwistSum α k x θ - (I_main - S_zero)‖ ≤ C * T₂ := by
    have he := herr α k x θ hx hθ0 hθ1
    calc ‖vinogradovTwistSum α k x θ - (I_main - S_zero)‖
        ≤ C_err * (1 + (k : ℝ) * |α| * x ^ θ) * (Real.log x) ^ 2 := he
      _ = C_err * T₂ := by dsimp only [T₂]; ring
      _ ≤ C * T₂ := mul_le_mul_of_nonneg_right h2 hT₂_nn
  have hzero_bd : ‖S_zero‖ ≤ C * (T₃ + T₄) := by
    have hz := hzero α k x x hx (by linarith)
    exact hz.trans (mul_le_mul_of_nonneg_right h3 (add_nonneg hT₃_nn hT₄_nn))
  have htri : ‖vinogradovTwistSum α k x θ‖ ≤
      ‖I_main‖ + ‖vinogradovTwistSum α k x θ - (I_main - S_zero)‖ + ‖S_zero‖ := by
    have hdecomp_id : vinogradovTwistSum α k x θ =
        I_main + (vinogradovTwistSum α k x θ - (I_main - S_zero)) - S_zero := by ring
    conv_lhs => rw [hdecomp_id]
    linarith [norm_sub_le (I_main + (vinogradovTwistSum α k x θ - (I_main - S_zero))) S_zero,
      norm_add_le I_main (vinogradovTwistSum α k x θ - (I_main - S_zero))]
  calc ‖vinogradovTwistSum α k x θ‖
      ≤ ‖I_main‖ + ‖vinogradovTwistSum α k x θ - (I_main - S_zero)‖ + ‖S_zero‖ := htri
    _ ≤ C * T₁ + C * T₂ + C * (T₃ + T₄) :=
        add_le_add (add_le_add hmain_bd herr_bd) hzero_bd
    _ = C * (T₁ + T₂ + T₃ + T₄) := by ring

end Papers.arxiv_2203_12168
