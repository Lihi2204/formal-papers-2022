module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Zhang, "On an exponential sum related
   to the M\"{o}bius function", arXiv:2204.04613 (v2), https://arxiv.org/abs/2204.04613.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.GaussSum

import PaperLib.NumberTheory.DirichletCharacter.GaussSum
import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Foundations for the Möbius Exponential Sum (`arXiv:2204.04613v2`)

This module sets up the core objects, elementary analytic identities, character-orthogonality
decompositions, finite Abel summation bounds, exponent comparisons, and divisor/totient bounds
underlying Wei Zhang's paper *On an exponential sum related to the Möbius function*
(`arXiv:2204.04613v2`, `main.tex`):

- The Möbius exponential sum $S(x, \alpha) = \sum_{1 \le n \le x} \mu(n)\,e(\alpha n)$, its
  supremum $\max_{\alpha \in [0, 1]} |S(x, \alpha)|$, the character-twisted Möbius sum
  $\sum_{1 \le n \le x} \mu(n)\,\chi(n)$, Zhang's exponent $g(a) = (8a - 7a^2)/(4 - 2a)$, the
  Baker–Harman benchmark exponent, and the threshold $a_* = (7 - \sqrt{33}) / 2$.
- Basic evaluation, periodicity, continuity, trivial bounds, attainment of the maximum on
  $[0, 1]$, Parseval's identity $\int_0^1 |S(x, \alpha)|^2\,d\alpha = \sum_{n \le x} \mu(n)^2$,
  and the lower bound $1 \le \max_{\alpha \in [0, 1]} |S(x, \alpha)|$ for $x \ge 1$.
- Exact Gauss-sum / Dirichlet-character decomposition of $S(x, r/q + \beta)$ for reduced
  rationals $r/q$ (`moebiusExpSum_rat_add_eq`, `moebiusExpSum_rat_eq`), the Gauss-sum norm bound
  $|g(\chi^{-1})| \le \sqrt{q}$, and finite Abel partial summation bounds for exponential twists.
- Remark 1 exponent inequalities showing $g(1/2) = 3/4$ and strict improvement over Baker–Harman
  for $1/2 < a < 4/7$, together with the optimization inequalities for Ingham's zero-density
  exponent and the density hypothesis, and $n^\varepsilon$ upper bounds for $\tau(n)$ and
  $\varphi(n)^{-1}$.

## Main declarations

- `Papers.«arxiv-2204.04613».moebiusExpSum`, `Papers.«arxiv-2204.04613».maxMoebiusExpSum`,
  `Papers.«arxiv-2204.04613».moebiusCharSum`, `Papers.«arxiv-2204.04613».zhangExponent`,
  `Papers.«arxiv-2204.04613».bakerHarmanExponent`,
  `Papers.«arxiv-2204.04613».zhangMaxThreshold`: core definitions with `_def` and evaluation
  lemmas (`moebiusExpSum_zero`, `moebiusExpSum_one`, `moebiusExpSum_add_int`,
  `moebiusExpSum_periodic`, `continuous_moebiusExpSum`, `norm_moebiusExpSum_le`,
  `norm_moebiusCharSum_le`).
- `Papers.«arxiv-2204.04613».exists_mem_Icc_norm_moebiusExpSum_eq_max`,
  `Papers.«arxiv-2204.04613».norm_moebiusExpSum_le_maxMoebiusExpSum`,
  `Papers.«arxiv-2204.04613».maxMoebiusExpSum_nonneg`,
  `Papers.«arxiv-2204.04613».maxMoebiusExpSum_le_of_forall`,
  `Papers.«arxiv-2204.04613».maxMoebiusExpSum_one`,
  `Papers.«arxiv-2204.04613».integral_norm_moebiusExpSum_sq`,
  `Papers.«arxiv-2204.04613».one_le_maxMoebiusExpSum`: supremum attainment, Parseval identity,
  and lower bound.
- `Papers.«arxiv-2204.04613».instNeZeroDivOfMemDivisors`,
  `Papers.«arxiv-2204.04613».norm_gaussSum_inv_stdAddChar_le_sqrt`,
  `Papers.«arxiv-2204.04613».moebiusExpSum_rat_add_eq`,
  `Papers.«arxiv-2204.04613».moebiusExpSum_rat_eq`,
  `Papers.«arxiv-2204.04613».norm_sum_Icc_mul_stdExp_le`,
  `Papers.«arxiv-2204.04613».norm_moebiusExpSum_add_le_sup'`:
  character-orthogonality decomposition and finite Abel summation bounds.
- `Papers.«arxiv-2204.04613».zhangExponent_half`,
  `Papers.«arxiv-2204.04613».zhangExponent_le_quarter_add`,
  `Papers.«arxiv-2204.04613».zhangExponent_lt_quarter_add`,
  `Papers.«arxiv-2204.04613».zhangExponent_le_four_fifths`,
  `Papers.«arxiv-2204.04613».zhangExponent_lt_four_fifths`,
  `Papers.«arxiv-2204.04613».zhangExponent_lt_bakerHarmanExponent`,
  `Papers.«arxiv-2204.04613».four_sevenths_lt_zhangMaxThreshold`,
  `Papers.«arxiv-2204.04613».zhangMaxThreshold_lt_two_thirds`,
  `Papers.«arxiv-2204.04613».half_add_le_zhangExponent`,
  `Papers.«arxiv-2204.04613».ingham_exponent_le_zhangExponent`,
  `Papers.«arxiv-2204.04613».density_exponent_le_half_add`,
  `Papers.«arxiv-2204.04613».div_exponent_ingham_nonpos`,
  `Papers.«arxiv-2204.04613».div_exponent_density_nonpos`,
  `Papers.«arxiv-2204.04613».exists_card_divisors_le_rpow`,
  `Papers.«arxiv-2204.04613».exists_totient_inv_le_rpow`:
  Remark 1 inequalities, zero-density exponent optimization, and divisor/totient bounds.

## Source correspondence

- `main.tex` (`arXiv:2204.04613v2`):
  - Abstract and Section 1: `moebiusExpSum`, `maxMoebiusExpSum`,
    `bakerHarmanExponent`, `zhangExponent`.
  - Section 1, Remark 1: `zhangExponent_half`, `zhangExponent_le_quarter_add`,
    `zhangExponent_lt_quarter_add`, `zhangExponent_le_four_fifths`,
    `zhangExponent_lt_four_fifths`, `zhangExponent_lt_bakerHarmanExponent`.
  - Section 2: `moebiusCharSum`, `moebiusExpSum_rat_add_eq`,
    `moebiusExpSum_rat_eq`, `norm_moebiusExpSum_add_le_sup'`, `zhangMaxThreshold`,
    `ingham_exponent_le_zhangExponent` (recording the sharp upper threshold
    $a \le (7 - \sqrt{33}) / 2$ under which the Ingham zero-density exponent achieves its maximum
    at $\sigma = a$), `density_exponent_le_half_add`,
    `div_exponent_ingham_nonpos`, `div_exponent_density_nonpos`.
-/

public section

namespace Papers.arxiv_2204_04613

/-! ### Core definitions and basic properties -/

/-- The classical Möbius exponential sum $S(x, \alpha) = \sum_{1 \le n \le x} \mu(n)\,e(\alpha n)$
over positive integers $n \le \lfloor x \rfloor_+$. -/
noncomputable def moebiusExpSum (x α : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
    (ArithmeticFunction.moebius n : ℂ) * CircleMethod.stdExp (α * (n : ℝ))

/-- Definitional equality for `moebiusExpSum`. -/
theorem moebiusExpSum_def (x α : ℝ) :
    moebiusExpSum x α =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        (ArithmeticFunction.moebius n : ℂ) * CircleMethod.stdExp (α * (n : ℝ)) := by rfl

/-- The uniform supremum $\max_{\alpha \in [0, 1]} |S(x, \alpha)|$ of the Möbius exponential
sum. -/
noncomputable def maxMoebiusExpSum (x : ℝ) : ℝ :=
  sSup ((fun α : ℝ ↦ ‖moebiusExpSum x α‖) '' Set.Icc 0 1)

/-- Definitional equality for `maxMoebiusExpSum`. -/
theorem maxMoebiusExpSum_def (x : ℝ) :
    maxMoebiusExpSum x = sSup ((fun α : ℝ ↦ ‖moebiusExpSum x α‖) '' Set.Icc 0 1) := by rfl

/-- The Dirichlet-character-twisted Möbius sum
$\sum_{1 \le n \le \lfloor x \rfloor_+} \mu(n)\,\chi(n)$. -/
noncomputable def moebiusCharSum {q : ℕ} (x : ℝ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.moebius n : ℂ) * χ n

/-- Definitional equality for `moebiusCharSum`. -/
theorem moebiusCharSum_def {q : ℕ} (x : ℝ) (χ : DirichletCharacter ℂ q) :
    moebiusCharSum x χ =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.moebius n : ℂ) * χ n := by rfl

/-- Zhang's conditional exponent $g(a) = (8a - 7a^2) / (4 - 2a)$. -/
noncomputable def zhangExponent (a : ℝ) : ℝ := (8 * a - 7 * a ^ 2) / (4 - 2 * a)

/-- Definitional equality for `zhangExponent`. -/
theorem zhangExponent_def (a : ℝ) : zhangExponent a = (8 * a - 7 * a ^ 2) / (4 - 2 * a) := by rfl

/-- The Baker–Harman conditional exponent, equal to $a + 1/4$ for $a < 11/20$, $4/5$ for
$11/20 \le a < 3/5$, and $(a + 1)/2$ for $a \ge 3/5$. -/
noncomputable def bakerHarmanExponent (a : ℝ) : ℝ :=
  if a < 11 / 20 then a + 1 / 4 else if a < 3 / 5 then 4 / 5 else (a + 1) / 2

/-- Definitional equality for `bakerHarmanExponent`. -/
theorem bakerHarmanExponent_def (a : ℝ) :
    bakerHarmanExponent a =
      if a < 11 / 20 then a + 1 / 4 else if a < 3 / 5 then 4 / 5 else (a + 1) / 2 := by rfl

/-- The sharp upper threshold $a_* = (7 - \sqrt{33}) / 2$ below which the Ingham zero-density
exponent is maximized at $\sigma = a$. -/
noncomputable def zhangMaxThreshold : ℝ := (7 - Real.sqrt 33) / 2

/-- Definitional equality for `zhangMaxThreshold`. -/
theorem zhangMaxThreshold_def : zhangMaxThreshold = (7 - Real.sqrt 33) / 2 := by rfl

private lemma norm_moebius_le_one (n : ℕ) : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_intCast]
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)

/-- At $x = 0$, the Möbius exponential sum is empty and vanishes identically. -/
@[simp, grind =]
theorem moebiusExpSum_zero (α : ℝ) : moebiusExpSum 0 α = 0 := by simp [moebiusExpSum_def]

/-- At $x = 1$, the Möbius exponential sum reduces to $e(\alpha)$. -/
@[simp, grind =]
theorem moebiusExpSum_one (α : ℝ) : moebiusExpSum 1 α = CircleMethod.stdExp α := by
  simp [moebiusExpSum_def]

/-- Integer-translation invariance $S(x, \alpha + k) = S(x, \alpha)$ of `moebiusExpSum`. -/
@[simp, grind =]
theorem moebiusExpSum_add_int (x α : ℝ) (k : ℤ) :
    moebiusExpSum x (α + k) = moebiusExpSum x α := by
  simp only [moebiusExpSum_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [show (α + (k : ℝ)) * (n : ℝ) = α * (n : ℝ) + ((k * (n : ℤ) : ℤ) : ℝ) by push_cast; ring,
    CircleMethod.stdExp_add_intCast]

/-- For every $x \in \mathbb{R}$, the Möbius exponential sum $S(x, \cdot)$ is $1$-periodic. -/
theorem moebiusExpSum_periodic (x : ℝ) : Function.Periodic (moebiusExpSum x) 1 := fun α ↦ by
  simpa using moebiusExpSum_add_int x α 1

/-- For every $x \in \mathbb{R}$, the Möbius exponential sum $\alpha \mapsto S(x, \alpha)$ is
continuous. -/
@[fun_prop]
theorem continuous_moebiusExpSum (x : ℝ) : Continuous (moebiusExpSum x) := by
  rw [show moebiusExpSum x = fun α : ℝ ↦ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
    (ArithmeticFunction.moebius n : ℂ) * CircleMethod.stdExp (α * (n : ℝ)) from
    funext (moebiusExpSum_def x)]
  fun_prop

/-- Trivial upper bound $|S(x, \alpha)| \le x$ for every $x \ge 0$ and $\alpha \in \mathbb{R}$. -/
theorem norm_moebiusExpSum_le {x : ℝ} (hx : 0 ≤ x) (α : ℝ) : ‖moebiusExpSum x α‖ ≤ x := by
  rw [moebiusExpSum_def]
  calc
    ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        (ArithmeticFunction.moebius n : ℂ) * CircleMethod.stdExp (α * (n : ℝ))‖
      ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          ‖(ArithmeticFunction.moebius n : ℂ) * CircleMethod.stdExp (α * (n : ℝ))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _n ∈ Finset.Icc 1 ⌊x⌋₊, (1 : ℝ) := Finset.sum_le_sum fun n _ ↦ by
        rw [norm_mul, CircleMethod.norm_stdExp, mul_one]; exact norm_moebius_le_one n
    _ = (⌊x⌋₊ : ℝ) := by simp
    _ ≤ x := Nat.floor_le hx

/-- At $x = 0$, the character-twisted Möbius sum vanishes. -/
@[simp, grind =]
theorem moebiusCharSum_zero {q : ℕ} (χ : DirichletCharacter ℂ q) : moebiusCharSum 0 χ = 0 := by
  simp [moebiusCharSum_def]

/-- At $x = 1$, the character-twisted Möbius sum equals $1$. -/
@[simp, grind =]
theorem moebiusCharSum_one {q : ℕ} (χ : DirichletCharacter ℂ q) : moebiusCharSum 1 χ = 1 := by
  simp [moebiusCharSum_def]

/-- Trivial upper bound $|\sum_{1 \le n \le x} \mu(n)\,\chi(n)| \le x$ for every $x \ge 0$ and
Dirichlet character $\chi$ modulo $q$. -/
theorem norm_moebiusCharSum_le {q : ℕ} {x : ℝ} (hx : 0 ≤ x) (χ : DirichletCharacter ℂ q) :
    ‖moebiusCharSum x χ‖ ≤ x := by
  rw [moebiusCharSum_def]
  calc
    ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.moebius n : ℂ) * χ n‖
      ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ‖(ArithmeticFunction.moebius n : ℂ) * χ n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Finset.Icc 1 ⌊x⌋₊, (1 : ℝ) := Finset.sum_le_sum fun n _ ↦ by
        rw [norm_mul]
        simpa using mul_le_mul (norm_moebius_le_one n) (χ.norm_le_one _)
          (norm_nonneg _) zero_le_one
    _ = (⌊x⌋₊ : ℝ) := by simp
    _ ≤ x := Nat.floor_le hx

/-! ### Supremum properties of `maxMoebiusExpSum` and Parseval's identity -/

/-- Attainment of the supremum: for every $x \in \mathbb{R}$, there exists $\alpha \in [0, 1]$
such that $|S(x, \alpha)| = \max_{\beta \in [0, 1]} |S(x, \beta)|$. -/
theorem exists_mem_Icc_norm_moebiusExpSum_eq_max (x : ℝ) :
    ∃ α ∈ Set.Icc (0 : ℝ) 1, ‖moebiusExpSum x α‖ = maxMoebiusExpSum x := by
  obtain ⟨α, hα, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one)
    (continuous_moebiusExpSum x).norm.continuousOn
  refine ⟨α, hα, ?_⟩
  have hgreat : IsGreatest ((fun β : ℝ ↦ ‖moebiusExpSum x β‖) '' Set.Icc 0 1)
      ‖moebiusExpSum x α‖ := ⟨⟨α, hα, rfl⟩, by rintro _ ⟨β, hβ, rfl⟩; exact hmax hβ⟩
  rw [maxMoebiusExpSum_def, hgreat.csSup_eq]

/-- For all $x, \alpha \in \mathbb{R}$, $|S(x, \alpha)| \le \max_{\beta \in [0, 1]} |S(x, \beta)|$
by $1$-periodicity of `moebiusExpSum`. -/
theorem norm_moebiusExpSum_le_maxMoebiusExpSum (x α : ℝ) :
    ‖moebiusExpSum x α‖ ≤ maxMoebiusExpSum x := by
  have hbdd : BddAbove ((fun β : ℝ ↦ ‖moebiusExpSum x β‖) '' Set.Icc 0 1) :=
    (isCompact_Icc.image (continuous_moebiusExpSum x).norm).bddAbove
  have hshift : moebiusExpSum x α = moebiusExpSum x (Int.fract α) := by
    conv_lhs => rw [show α = Int.fract α + (⌊α⌋ : ℤ) by rw [Int.fract]; ring]
    exact moebiusExpSum_add_int x (Int.fract α) ⌊α⌋
  rw [hshift, maxMoebiusExpSum_def]
  exact le_csSup hbdd ⟨Int.fract α, ⟨Int.fract_nonneg α, (Int.fract_lt_one α).le⟩, rfl⟩

/-- Nonnegativity of `maxMoebiusExpSum`. -/
theorem maxMoebiusExpSum_nonneg (x : ℝ) : 0 ≤ maxMoebiusExpSum x :=
  (norm_nonneg _).trans (norm_moebiusExpSum_le_maxMoebiusExpSum x 0)

/-- Upper-bound introduction for `maxMoebiusExpSum`: if $|S(x, \alpha)| \le M$ for
every $\alpha \in [0, 1]$, then $\max_{\alpha \in [0, 1]} |S(x, \alpha)| \le M$. -/
theorem maxMoebiusExpSum_le_of_forall {x M : ℝ}
    (h : ∀ α ∈ Set.Icc (0 : ℝ) 1, ‖moebiusExpSum x α‖ ≤ M) :
    maxMoebiusExpSum x ≤ M := by
  obtain ⟨α, hα, hα_eq⟩ := exists_mem_Icc_norm_moebiusExpSum_eq_max x
  exact hα_eq ▸ h α hα

/-- At $x = 1$, $\max_{\alpha \in [0, 1]} |S(1, \alpha)| = 1$. -/
@[simp, grind =]
theorem maxMoebiusExpSum_one : maxMoebiusExpSum 1 = 1 :=
  le_antisymm (maxMoebiusExpSum_le_of_forall fun α _ ↦ by
      rw [moebiusExpSum_one, CircleMethod.norm_stdExp])
    (by simpa [moebiusExpSum_one] using norm_moebiusExpSum_le_maxMoebiusExpSum 1 0)

private lemma integral_stdExp_int_mul (k : ℤ) :
    ∫ α in (0 : ℝ)..1, CircleMethod.stdExp (α * (k : ℝ)) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk; simp
  · simp only [hk, ↓reduceIte]
    set c : ℂ := 2 * Real.pi * Complex.I * (k : ℂ)
    have hc_ne : c ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
        (Int.cast_ne_zero.mpr hk)
    have hd : ∀ α ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ c⁻¹ * CircleMethod.stdExp (t * (k : ℝ)))
          (CircleMethod.stdExp (α * (k : ℝ))) α := fun α _ ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ t * (k : ℝ)) (1 * (k : ℝ)) α :=
        (hasDerivAt_id α).mul_const (k : ℝ)
      have hcomp := ((CircleMethod.hasDerivAt_stdExp (α * (k : ℝ))).scomp α hlin).const_mul c⁻¹
      have hval : c⁻¹ * ((1 * (k : ℝ)) •
            (2 * Real.pi * Complex.I * CircleMethod.stdExp (α * (k : ℝ)))) =
          CircleMethod.stdExp (α * (k : ℝ)) := by
        rw [one_mul, Complex.real_smul, Complex.ofReal_intCast,
          show (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * CircleMethod.stdExp (α * (k : ℝ))) =
            c * CircleMethod.stdExp (α * (k : ℝ)) by dsimp [c]; ring,
          inv_mul_cancel_left₀ hc_ne]
      simpa only [Function.comp_def, hval] using hcomp
    have hcont : Continuous fun α : ℝ ↦ CircleMethod.stdExp (α * (k : ℝ)) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable 0 1),
      one_mul, zero_mul, CircleMethod.stdExp_intCast, CircleMethod.stdExp_zero, sub_self]

/-- **Parseval's identity** for the Möbius exponential sum:
$\int_0^1 |S(x, \alpha)|^2\,d\alpha = \sum_{1 \le n \le \lfloor x \rfloor_+} \mu(n)^2$. -/
theorem integral_norm_moebiusExpSum_sq (x : ℝ) :
    ∫ α in (0 : ℝ)..1, ‖moebiusExpSum x α‖ ^ 2 =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((ArithmeticFunction.moebius n : ℝ) ^ 2) := by
  set I : Finset ℕ := Finset.Icc 1 ⌊x⌋₊
  set F : ℝ → ℂ := fun α ↦ ∑ n ∈ I, ∑ m ∈ I,
    (ArithmeticFunction.moebius n : ℂ) * (ArithmeticFunction.moebius m : ℂ) *
      CircleMethod.stdExp (α * (((n : ℤ) - (m : ℤ) : ℤ) : ℝ))
  have hsq : (fun α : ℝ ↦ ‖moebiusExpSum x α‖ ^ 2) = fun α ↦ Complex.reCLM (F α) :=
    funext fun α ↦ by
    have hexp : ((‖moebiusExpSum x α‖ ^ 2 : ℝ) : ℂ) = F α := by
      rw [Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def, moebiusExpSum_def,
        star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [star_mul, CircleMethod.star_stdExp, Complex.star_def, map_intCast,
        show ((ArithmeticFunction.moebius n : ℂ) * CircleMethod.stdExp (α * (n : ℝ))) *
            (CircleMethod.stdExp (-(α * (m : ℝ))) * (ArithmeticFunction.moebius m : ℂ)) =
          (ArithmeticFunction.moebius n : ℂ) * (ArithmeticFunction.moebius m : ℂ) *
            (CircleMethod.stdExp (α * (n : ℝ)) * CircleMethod.stdExp (-(α * (m : ℝ)))) by ring,
        ← CircleMethod.stdExp_add]
      congr 2; push_cast; ring
    have hre := congrArg Complex.re hexp
    rwa [Complex.ofReal_re] at hre
  have hF_cont : Continuous F := by dsimp [F]; fun_prop
  rw [hsq, Complex.reCLM.intervalIntegral_comp_comm
    (hF_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 1)]
  have hint : ∫ α in (0 : ℝ)..1, F α =
      ∑ n ∈ I, (((ArithmeticFunction.moebius n : ℝ) ^ 2 : ℝ) : ℂ) := by
    dsimp only [F]
    rw [intervalIntegral.integral_finsetSum fun n _ ↦
      (by fun_prop : Continuous fun α : ℝ ↦ ∑ m ∈ I, _).intervalIntegrable 0 1]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [intervalIntegral.integral_finsetSum fun m _ ↦
      (by fun_prop : Continuous fun α : ℝ ↦ _).intervalIntegrable 0 1]
    trans ∑ m ∈ I, (ArithmeticFunction.moebius n : ℂ) * (ArithmeticFunction.moebius m : ℂ) *
        (if (n : ℤ) - (m : ℤ) = 0 then (1 : ℂ) else 0)
    · exact Finset.sum_congr rfl fun m _ ↦ by
        rw [intervalIntegral.integral_const_mul, integral_stdExp_int_mul]
    · rw [Finset.sum_eq_single n]
      · simp [sq]
      · intro m _ hmn; simp [show (n : ℤ) - (m : ℤ) ≠ 0 by omega]
      · intro hnot; exact absurd hn hnot
  rw [hint]
  change (∑ n ∈ I, (((ArithmeticFunction.moebius n : ℝ) ^ 2 : ℝ) : ℂ)).re = _
  rw [Complex.re_sum]
  exact Finset.sum_congr rfl fun n _ ↦ Complex.ofReal_re _

/-- Unconditional lower bound $1 \le \max_{\alpha \in [0, 1]} |S(x, \alpha)|$ for every $x \ge 1$,
deduced from Parseval's identity. -/
theorem one_le_maxMoebiusExpSum {x : ℝ} (hx : 1 ≤ x) : 1 ≤ maxMoebiusExpSum x := by
  have h1_mem : 1 ∈ Finset.Icc 1 ⌊x⌋₊ := Finset.mem_Icc.mpr ⟨le_rfl, Nat.floor_pos.mpr hx⟩
  have hsum_ge : (1 : ℝ) ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((ArithmeticFunction.moebius n : ℝ) ^ 2) := by
    simpa using Finset.single_le_sum (f := fun n ↦ (ArithmeticFunction.moebius n : ℝ) ^ 2)
      (fun _ _ ↦ sq_nonneg _) h1_mem
  have hint_le : ∫ α in (0 : ℝ)..1, ‖moebiusExpSum x α‖ ^ 2 ≤ (maxMoebiusExpSum x) ^ 2 := by
    have hcont : Continuous fun α : ℝ ↦ ‖moebiusExpSum x α‖ ^ 2 :=
      (continuous_moebiusExpSum x).norm.pow 2
    calc
      ∫ α in (0 : ℝ)..1, ‖moebiusExpSum x α‖ ^ 2
        ≤ ∫ _α in (0 : ℝ)..1, (maxMoebiusExpSum x) ^ 2 :=
          intervalIntegral.integral_mono_on zero_le_one (hcont.intervalIntegrable 0 1)
            intervalIntegrable_const fun α _ ↦
              pow_le_pow_left₀ (norm_nonneg _) (norm_moebiusExpSum_le_maxMoebiusExpSum x α) 2
      _ = (maxMoebiusExpSum x) ^ 2 := by simp
  have hsq : (1 : ℝ) ^ 2 ≤ (maxMoebiusExpSum x) ^ 2 := by
    rw [one_pow]
    rw [← integral_norm_moebiusExpSum_sq x] at hsum_ge
    exact hsum_ge.trans hint_le
  nlinarith [maxMoebiusExpSum_nonneg x]

/-! ### Gauss-sum decomposition and finite Abel partial summation -/

/-- For any divisor $d \in q.\mathrm{divisors}$, the quotient $q / d$ is nonzero. -/
scoped instance instNeZeroDivOfMemDivisors {q : ℕ} (d : {x // x ∈ q.divisors}) :
    NeZero (q / d.1) :=
  ⟨by
    have h := Nat.mem_divisors.mp d.2
    exact (Nat.div_ne_zero_iff_of_dvd h.1).mpr ⟨h.2, ne_zero_of_dvd_ne_zero h.2 h.1⟩⟩

/-- Unconditional Gauss-sum norm bound $|g(\chi^{-1}, e_q)| \le \sqrt{q}$ for every Dirichlet
character $\chi$ modulo $q \ge 1$. -/
theorem norm_gaussSum_inv_stdAddChar_le_sqrt {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    ‖gaussSum χ⁻¹ ZMod.stdAddChar‖ ≤ Real.sqrt q := by
  rw [DirichletCharacter.norm_gaussSum_stdAddChar_eq_ite]
  split_ifs
  · exact Real.sqrt_le_sqrt
      (by exact_mod_cast Nat.le_of_dvd (NeZero.pos q) χ⁻¹.conductor_dvd_level)
  · exact Real.sqrt_nonneg _

private lemma sum_gaussSum_inv_mul_char_eq {M : ℕ} [NeZero M] {u : ZMod M} (hu : IsUnit u) :
    ∑ χ : DirichletCharacter ℂ M, gaussSum χ⁻¹ ZMod.stdAddChar * χ u =
      (M.totient : ℂ) * ZMod.stdAddChar u := by
  have h1 : ∀ χ : DirichletCharacter ℂ M,
      gaussSum χ⁻¹ ZMod.stdAddChar * χ u =
        ∑ a : ZMod M, ZMod.stdAddChar a * (χ⁻¹ a * χ u) := fun χ ↦ by
    rw [gaussSum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  have hinner : ∀ a : ZMod M,
      ∑ χ : DirichletCharacter ℂ M, ZMod.stdAddChar a * (χ⁻¹ a * χ u) =
        ZMod.stdAddChar a * if u = a then (M.totient : ℂ) else 0 := fun a ↦ by
    rw [← Finset.mul_sum]
    congr 1
    have hreidx : ∑ χ : DirichletCharacter ℂ M, χ⁻¹ a * χ u =
        ∑ χ : DirichletCharacter ℂ M, χ u⁻¹ * χ a :=
      Fintype.sum_bijective (fun χ : DirichletCharacter ℂ M ↦ χ⁻¹)
        (Equiv.inv (DirichletCharacter ℂ M)).bijective _ _ fun χ ↦ by
        have hχu_ne : χ⁻¹ u ≠ 0 := fun h0 ↦ by
          have hnorm := χ⁻¹.unit_norm_eq_one hu.unit
          rw [hu.unit_spec, h0, norm_zero] at hnorm
          norm_num at hnorm
        have hχinv : χ u = χ⁻¹ u⁻¹ := mul_right_cancel₀ hχu_ne <| by
          rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply hu, ← map_mul,
            ZMod.inv_mul_of_unit _ hu, map_one]
        rw [hχinv, mul_comm]
    rw [hreidx, DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu a]
  simp_rw [hinner]
  rw [Finset.sum_eq_single u]
  · simp [mul_comm]
  · intro a _ hau; simp [Ne.symm hau]
  · intro hu_mem; exact absurd (Finset.mem_univ u) hu_mem

private lemma isUnit_intCast_zmod_of_coprime {M : ℕ} {r : ℤ} (hr : Nat.Coprime r.natAbs M) :
    IsUnit (r : ZMod M) := by
  rcases Int.natAbs_eq r with hpos | hneg
  · have hcast : (r : ZMod M) = (r.natAbs : ZMod M) := by
      simpa only [Int.cast_natCast] using congrArg (Int.cast (R := ZMod M)) hpos
    rw [hcast]
    exact (ZMod.isUnit_iff_coprime r.natAbs M).mpr hr
  · have hcast : (r : ZMod M) = -((r.natAbs : ℕ) : ZMod M) := by
      simpa only [Int.cast_neg, Int.cast_natCast] using congrArg (Int.cast (R := ZMod M)) hneg
    rw [hcast]
    exact ((ZMod.isUnit_iff_coprime r.natAbs M).mpr hr).neg

private lemma mem_Icc_floor_div_iff {x : ℝ} {d m : ℕ} (hd : 0 < d) :
    m ∈ Finset.Icc 1 ⌊x / (d : ℝ)⌋₊ ↔ d * m ∈ Finset.Icc 1 ⌊x⌋₊ := by
  simp only [Finset.mem_Icc]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  constructor
  · rintro ⟨hm1, hmx⟩
    refine ⟨Nat.mul_pos hd hm1, ?_⟩
    by_cases hx : 0 ≤ x
    · have hmd : (m : ℝ) ≤ x / (d : ℝ) := (Nat.le_floor_iff (div_nonneg hx hd_pos.le)).mp hmx
      exact (Nat.le_floor_iff hx).mpr
        (by rw [Nat.cast_mul, mul_comm]; exact (le_div_iff₀ hd_pos).mp hmd)
    · rw [Nat.floor_of_nonpos (div_neg_of_neg_of_pos (not_le.mp hx) hd_pos).le] at hmx
      omega
  · rintro ⟨hdm1, hdmx⟩
    have hm1 : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · simp at hdm1
      · exact hm_pos
    refine ⟨hm1, ?_⟩
    by_cases hx : 0 ≤ x
    · have hdm_le : ((d * m : ℕ) : ℝ) ≤ x := (Nat.le_floor_iff hx).mp hdmx
      rw [Nat.cast_mul] at hdm_le
      exact (Nat.le_floor_iff (div_nonneg hx hd_pos.le)).mpr
        ((le_div_iff₀ hd_pos).mpr (mul_comm (m : ℝ) (d : ℝ) ▸ hdm_le))
    · rw [Nat.floor_of_nonpos (not_le.mp hx).le] at hdmx
      omega

private lemma moebius_eq_zero_of_not_coprime_div_gcd {n q : ℕ} (hq : q ≠ 0)
    (h : ¬ (n / Nat.gcd n q).Coprime q) : ArithmeticFunction.moebius n = 0 := by
  set d := Nat.gcd n q; set m := n / d
  have hdq : d ∣ q := Nat.gcd_dvd_right n q
  have hdn : d ∣ n := Nat.gcd_dvd_left n q
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hq hdq
  have hdm : d * m = n := Nat.mul_div_cancel' hdn
  have hdq' : d * (q / d) = q := Nat.mul_div_cancel' hdq
  have hm_cop_qd : m.Coprime (q / d) :=
    Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd0)
      (by rw [← Nat.gcd_mul_left, hdm, hdq', mul_one])
  have hm_not_cop_d : ¬ m.Coprime d := fun hmd ↦ h (hdq' ▸ hmd.mul_right hm_cop_qd)
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hm_not_cop_d
  exact ArithmeticFunction.moebius_eq_zero_of_not_squarefree fun hsq ↦
    hp.not_isUnit (hsq p (hdm ▸ mul_dvd_mul (hpg.trans (Nat.gcd_dvd_right m d))
      (hpg.trans (Nat.gcd_dvd_left m d))))

/-- **Exact character-orthogonality and Gauss-sum decomposition** of the Möbius exponential sum
around a reduced rational $r/q$:
$$S(x, r/q + \beta) = \sum_{d \mid q} \frac{\mu(d)}{\varphi(q/d)}
  \sum_{\chi \pmod{q/d}} g(\chi^{-1})\,\chi(r)
  \sum_{1 \le m \le x/d} \mu(m)\,\chi_q(m)\,e(\beta d m),$$
where $\chi_q$ is the lift of $\chi$ to modulus $q$. -/
theorem moebiusExpSum_rat_add_eq (x : ℝ) {q : ℕ} [NeZero q] (r : ℤ)
    (hr : Nat.Coprime r.natAbs q) (β : ℝ) :
    moebiusExpSum x ((r : ℝ) / q + β) =
      ∑ d ∈ q.divisors.attach,
        (ArithmeticFunction.moebius d.1 : ℂ) * ((Nat.totient (q / d.1) : ℝ) : ℂ)⁻¹ *
          ∑ χ : DirichletCharacter ℂ (q / d.1),
            gaussSum χ⁻¹ ZMod.stdAddChar * χ (r : ZMod (q / d.1)) *
              ∑ m ∈ Finset.Icc 1 ⌊x / d.1⌋₊,
                (ArithmeticFunction.moebius m : ℂ) *
                  (χ.changeLevel (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors d.2))) m *
                  CircleMethod.stdExp (β * (d.1 : ℝ) * (m : ℝ)) := by
  have hq0 : q ≠ 0 := NeZero.ne q
  have hrhs_term : ∀ d : {y // y ∈ q.divisors},
      (ArithmeticFunction.moebius d.1 : ℂ) * ((Nat.totient (q / d.1) : ℝ) : ℂ)⁻¹ *
          ∑ χ : DirichletCharacter ℂ (q / d.1),
            gaussSum χ⁻¹ ZMod.stdAddChar * χ (r : ZMod (q / d.1)) *
              ∑ m ∈ Finset.Icc 1 ⌊x / d.1⌋₊,
                (ArithmeticFunction.moebius m : ℂ) *
                  (χ.changeLevel (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors d.2))) m *
                  CircleMethod.stdExp (β * (d.1 : ℝ) * (m : ℝ)) =
        ∑ m ∈ (Finset.Icc 1 ⌊x / d.1⌋₊).filter (fun m ↦ m.Coprime q),
          (ArithmeticFunction.moebius (d.1 * m) : ℂ) *
            CircleMethod.stdExp (((r : ℝ) / q + β) * ((d.1 * m : ℕ) : ℝ)) := by
    intro d
    set hdq : d.1 ∣ q := Nat.dvd_of_mem_divisors d.2
    set hqd : q / d.1 ∣ q := Nat.div_dvd_of_dvd hdq
    have hpull :
        (ArithmeticFunction.moebius d.1 : ℂ) * ((Nat.totient (q / d.1) : ℝ) : ℂ)⁻¹ *
            ∑ χ : DirichletCharacter ℂ (q / d.1),
              gaussSum χ⁻¹ ZMod.stdAddChar * χ (r : ZMod (q / d.1)) *
                ∑ m ∈ Finset.Icc 1 ⌊x / d.1⌋₊,
                  (ArithmeticFunction.moebius m : ℂ) * (χ.changeLevel hqd) m *
                    CircleMethod.stdExp (β * (d.1 : ℝ) * (m : ℝ)) =
          ∑ m ∈ Finset.Icc 1 ⌊x / d.1⌋₊,
            (ArithmeticFunction.moebius d.1 : ℂ) * (ArithmeticFunction.moebius m : ℂ) *
              CircleMethod.stdExp (β * (d.1 : ℝ) * (m : ℝ)) *
              (((Nat.totient (q / d.1) : ℝ) : ℂ)⁻¹ *
                ∑ χ : DirichletCharacter ℂ (q / d.1),
                  gaussSum χ⁻¹ ZMod.stdAddChar * χ (r : ZMod (q / d.1)) *
                    (χ.changeLevel hqd) m) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun χ _ ↦ by ring
    rw [hpull, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hmq : m.Coprime q
    · rw [ite_eq_left hmq]
      have hmqd : m.Coprime (q / d.1) := hmq.coprime_dvd_right hqd
      have hdm_cop : d.1.Coprime m := (hmq.coprime_dvd_right hdq).symm
      have hu : IsUnit ((r : ZMod (q / d.1)) * (m : ZMod (q / d.1))) :=
        (isUnit_intCast_zmod_of_coprime (hr.coprime_dvd_right hqd)).mul
          ((ZMod.isUnit_iff_coprime m (q / d.1)).mpr hmqd)
      have hchar_eq : ∀ χ : DirichletCharacter ℂ (q / d.1),
          gaussSum χ⁻¹ ZMod.stdAddChar * χ (r : ZMod (q / d.1)) * (χ.changeLevel hqd) m =
            gaussSum χ⁻¹ ZMod.stdAddChar *
              χ ((r : ZMod (q / d.1)) * (m : ZMod (q / d.1))) := fun χ ↦ by
        have hlift : (χ.changeLevel hqd) (m : ZMod q) = χ (m : ZMod (q / d.1)) := by
          simpa only [Int.cast_natCast] using
            χ.changeLevel_eq_cast_of_dvd' hqd (Nat.isCoprime_iff_coprime.mpr hmq)
        rw [hlift, mul_assoc, ← map_mul]
      simp_rw [hchar_eq]
      rw [sum_gaussSum_inv_mul_char_eq hu]
      have htot_ne : (((q / d.1).totient : ℝ) : ℂ) ≠ 0 := by
        rw [Complex.ofReal_natCast]
        exact Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos (q / d.1))).ne'
      have htot_cancel : (((q / d.1).totient : ℝ) : ℂ)⁻¹ * ((q / d.1).totient : ℂ) = 1 := by
        rw [← Complex.ofReal_natCast]; exact inv_mul_cancel₀ htot_ne
      have hadd_eq : ZMod.stdAddChar ((r : ZMod (q / d.1)) * (m : ZMod (q / d.1))) =
          CircleMethod.stdExp (((r * (m : ℤ) : ℤ) : ℝ) / ((q / d.1 : ℕ) : ℝ)) := by
        rw [CircleMethod.stdExp_div_eq_stdAddChar]; push_cast; rfl
      calc
        _ = (ArithmeticFunction.moebius d.1 : ℂ) * (ArithmeticFunction.moebius m : ℂ) *
              CircleMethod.stdExp (β * (d.1 : ℝ) * (m : ℝ)) *
              ((((q / d.1).totient : ℝ) : ℂ)⁻¹ * ((q / d.1).totient : ℂ)) *
              ZMod.stdAddChar ((r : ZMod (q / d.1)) * (m : ZMod (q / d.1))) := by ring
        _ = (ArithmeticFunction.moebius (d.1 * m) : ℂ) *
              CircleMethod.stdExp (((r : ℝ) / q + β) * ((d.1 * m : ℕ) : ℝ)) := by
          rw [htot_cancel, mul_one, hadd_eq,
            ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hdm_cop,
            mul_assoc ((ArithmeticFunction.moebius d.1 : ℂ) * _), ← CircleMethod.stdExp_add]
          have harg : β * (d.1 : ℝ) * (m : ℝ) + ((r * (m : ℤ) : ℤ) : ℝ) / ((q / d.1 : ℕ) : ℝ) =
              ((r : ℝ) / q + β) * ((d.1 * m : ℕ) : ℝ) := by
            have hq_eq : (q : ℝ) = (d.1 : ℝ) * ((q / d.1 : ℕ) : ℝ) := by
              exact_mod_cast (Nat.mul_div_cancel' hdq).symm
            have hd_ne : (d.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors d.2).ne'
            have hqd_ne : ((q / d.1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (q / d.1))
            rw [hq_eq]; push_cast; field_simp [hd_ne, hqd_ne]; ring
          rw [harg, Int.cast_mul]
    · rw [ite_eq_right hmq]
      have hnonunit : ¬ IsUnit (m : ZMod q) := by rwa [ZMod.isUnit_iff_coprime]
      have hzero : ∀ χ : DirichletCharacter ℂ (q / d.1),
          gaussSum χ⁻¹ ZMod.stdAddChar * χ (r : ZMod (q / d.1)) * (χ.changeLevel hqd) m = 0 :=
        fun χ ↦ by rw [(χ.changeLevel hqd).map_nonunit hnonunit, mul_zero]
      simp [hzero]
  simp_rw [hrhs_term]
  rw [Finset.sum_attach (s := q.divisors) (f := fun d ↦
    ∑ m ∈ (Finset.Icc 1 ⌊x / d⌋₊).filter (fun m ↦ m.Coprime q),
      (ArithmeticFunction.moebius (d * m) : ℂ) *
        CircleMethod.stdExp (((r : ℝ) / q + β) * ((d * m : ℕ) : ℝ))),
    Finset.sum_sigma', moebiusExpSum_def]
  have hfilter :
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          (ArithmeticFunction.moebius n : ℂ) *
            CircleMethod.stdExp (((r : ℝ) / q + β) * (n : ℝ)) =
        ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ (n / Nat.gcd n q).Coprime q),
          (ArithmeticFunction.moebius n : ℂ) *
            CircleMethod.stdExp (((r : ℝ) / q + β) * (n : ℝ)) := by
    symm
    refine Finset.sum_filter_of_ne fun n _ hne ↦ ?_
    by_contra hnc
    exact hne (by rw [moebius_eq_zero_of_not_coprime_div_gcd hq0 hnc, Int.cast_zero, zero_mul])
  rw [hfilter]
  refine Finset.sum_nbij' (fun n ↦ ⟨Nat.gcd n q, n / Nat.gcd n q⟩) (fun p ↦ p.1 * p.2)
    ?_ ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨hn_mem, hcop⟩ := Finset.mem_filter.mp hn
    have hd_mem : Nat.gcd n q ∈ q.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right n q, hq0⟩
    refine Finset.mem_sigma.mpr ⟨hd_mem, Finset.mem_filter.mpr ⟨?_, hcop⟩⟩
    exact (mem_Icc_floor_div_iff (Nat.pos_of_mem_divisors hd_mem)).mpr
      (by rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_left n q)])
  · intro p hp
    obtain ⟨hd_mem, hm_filt⟩ := Finset.mem_sigma.mp hp
    obtain ⟨hm_mem, hcop⟩ := Finset.mem_filter.mp hm_filt
    have hdq : p.1 ∣ q := Nat.dvd_of_mem_divisors hd_mem
    have hd_pos : 0 < p.1 := Nat.pos_of_mem_divisors hd_mem
    have hgcd : Nat.gcd (p.1 * p.2) q = p.1 := by
      conv_lhs => rw [← Nat.mul_div_cancel' hdq]
      rw [Nat.gcd_mul_left, (hcop.coprime_dvd_right (Nat.div_dvd_of_dvd hdq)).gcd_eq_one, mul_one]
    refine Finset.mem_filter.mpr ⟨(mem_Icc_floor_div_iff hd_pos).mp hm_mem, ?_⟩
    rwa [hgcd, Nat.mul_div_cancel_left p.2 hd_pos]
  · intro n _; exact Nat.mul_div_cancel' (Nat.gcd_dvd_left n q)
  · intro p hp
    obtain ⟨hd_mem, hm_filt⟩ := Finset.mem_sigma.mp hp
    obtain ⟨_, hcop⟩ := Finset.mem_filter.mp hm_filt
    have hdq : p.1 ∣ q := Nat.dvd_of_mem_divisors hd_mem
    have hd_pos : 0 < p.1 := Nat.pos_of_mem_divisors hd_mem
    have hgcd : Nat.gcd (p.1 * p.2) q = p.1 := by
      conv_lhs => rw [← Nat.mul_div_cancel' hdq]
      rw [Nat.gcd_mul_left, (hcop.coprime_dvd_right (Nat.div_dvd_of_dvd hdq)).gcd_eq_one, mul_one]
    exact Sigma.ext hgcd (heq_of_eq (by rw [hgcd, Nat.mul_div_cancel_left p.2 hd_pos]))
  · intro n _; rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left n q)]

/-- Specialization of `moebiusExpSum_rat_add_eq` to $\beta = 0$, expressing $S(x, r/q)$ in terms
of the character-twisted Möbius sums `moebiusCharSum`. -/
theorem moebiusExpSum_rat_eq (x : ℝ) {q : ℕ} [NeZero q] (r : ℤ)
    (hr : Nat.Coprime r.natAbs q) :
    moebiusExpSum x ((r : ℝ) / q) =
      ∑ d ∈ q.divisors.attach,
        (ArithmeticFunction.moebius d.1 : ℂ) * ((Nat.totient (q / d.1) : ℝ) : ℂ)⁻¹ *
          ∑ χ : DirichletCharacter ℂ (q / d.1),
            gaussSum χ⁻¹ ZMod.stdAddChar * χ (r : ZMod (q / d.1)) *
              moebiusCharSum (x / d.1)
                (χ.changeLevel (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors d.2))) := by
  have h := moebiusExpSum_rat_add_eq x r hr 0
  simp only [add_zero, zero_mul, CircleMethod.stdExp_zero, mul_one] at h
  simpa only [moebiusCharSum_def] using h

private lemma sum_Icc_mul_eq_abel {K : ℕ} (hK : 1 ≤ K) (f g : ℕ → ℂ) :
    ∑ n ∈ Finset.Icc 1 K, f n * g n =
      (∑ n ∈ Finset.Icc 1 K, f n) * g K +
        ∑ n ∈ Finset.Ico 1 K, (∑ k ∈ Finset.Icc 1 n, f k) * (g n - g (n + 1)) := by
  induction K, hK using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hIco : Finset.Ico 1 (k + 1) = insert k (Finset.Ico 1 k) := by
      ext n; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), Finset.sum_insert (by simp), ih,
      hIco, Finset.sum_insert (by simp)]
    ring

/-- **Finite Abel partial summation bound** for an arbitrary complex sequence twisted by
$e(\beta n)$: if all partial sums $\sum_{n=1}^N f(n)$ for $1 \le N \le K$ have norm at most
$M \ge 0$, then
$\left|\sum_{n=1}^K f(n)\,e(\beta n)\right| \le (1 + 2\pi K |\beta|)\,M$. -/
theorem norm_sum_Icc_mul_stdExp_le {K : ℕ} {f : ℕ → ℂ} {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ N ∈ Finset.Icc 1 K, ‖∑ n ∈ Finset.Icc 1 N, f n‖ ≤ M) (β : ℝ) :
    ‖∑ n ∈ Finset.Icc 1 K, f n * CircleMethod.stdExp (β * (n : ℝ))‖ ≤
      (1 + 2 * Real.pi * (K : ℝ) * |β|) * M := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simpa using hM0
  · rw [sum_Icc_mul_eq_abel hK f (fun n ↦ CircleMethod.stdExp (β * (n : ℝ)))]
    have hmain : ‖(∑ n ∈ Finset.Icc 1 K, f n) * CircleMethod.stdExp (β * (K : ℝ))‖ ≤ M := by
      rw [norm_mul, CircleMethod.norm_stdExp, mul_one]
      exact hM K (Finset.mem_Icc.mpr ⟨hK, le_rfl⟩)
    have hrem : ‖∑ n ∈ Finset.Ico 1 K, (∑ k ∈ Finset.Icc 1 n, f k) *
          (CircleMethod.stdExp (β * (n : ℝ)) - CircleMethod.stdExp (β * ((n + 1 : ℕ) : ℝ)))‖ ≤
        ((K - 1 : ℕ) : ℝ) * (M * (2 * Real.pi * |β|)) := by
      calc
        _ ≤ ∑ n ∈ Finset.Ico 1 K, ‖(∑ k ∈ Finset.Icc 1 n, f k) *
              (CircleMethod.stdExp (β * (n : ℝ)) -
                CircleMethod.stdExp (β * ((n + 1 : ℕ) : ℝ)))‖ := norm_sum_le _ _
        _ ≤ ∑ _n ∈ Finset.Ico 1 K, M * (2 * Real.pi * |β|) := by
            refine Finset.sum_le_sum fun n hn ↦ ?_
            rcases Finset.mem_Ico.mp hn with ⟨hn1, hnK⟩
            rw [norm_mul]
            refine mul_le_mul (hM n (Finset.mem_Icc.mpr ⟨hn1, hnK.le⟩)) ?_ (norm_nonneg _) hM0
            have hlip := CircleMethod.norm_stdExp_sub_stdExp_le (β * (n : ℝ))
              (β * ((n + 1 : ℕ) : ℝ))
            rw [show β * (n : ℝ) - β * ((n + 1 : ℕ) : ℝ) = -β by push_cast; ring, abs_neg] at hlip
            exact hlip
        _ = ((K - 1 : ℕ) : ℝ) * (M * (2 * Real.pi * |β|)) := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have hK_le : ((K - 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.sub_le K 1
    calc
      _ ≤ ‖(∑ n ∈ Finset.Icc 1 K, f n) * CircleMethod.stdExp (β * (K : ℝ))‖ +
            ‖∑ n ∈ Finset.Ico 1 K, (∑ k ∈ Finset.Icc 1 n, f k) *
              (CircleMethod.stdExp (β * (n : ℝ)) -
                CircleMethod.stdExp (β * ((n + 1 : ℕ) : ℝ)))‖ := norm_add_le _ _
      _ ≤ M + ((K - 1 : ℕ) : ℝ) * (M * (2 * Real.pi * |β|)) := add_le_add hmain hrem
      _ ≤ M + (K : ℝ) * (M * (2 * Real.pi * |β|)) := by gcongr
      _ = (1 + 2 * Real.pi * (K : ℝ) * |β|) * M := by ring

/-- **Finite Abel partial summation bound for `moebiusExpSum`**: if $x \ge 1$ and
$|S(N, \alpha)| \le M$ for every integer $1 \le N \le \lfloor x \rfloor_+$, then
$|S(x, \alpha + \beta)| \le (1 + 2\pi x |\beta|)\,M$. -/
theorem norm_moebiusExpSum_add_le_sup' {x α M : ℝ} (hx : 1 ≤ x)
    (hM : ∀ N ∈ Finset.Icc 1 ⌊x⌋₊, ‖moebiusExpSum (N : ℝ) α‖ ≤ M) (β : ℝ) :
    ‖moebiusExpSum x (α + β)‖ ≤ (1 + 2 * Real.pi * x * |β|) * M := by
  have hM0 : 0 ≤ M :=
    (norm_nonneg _).trans (hM 1 (Finset.mem_Icc.mpr ⟨le_rfl, Nat.floor_pos.mpr hx⟩))
  have hsum_eq : moebiusExpSum x (α + β) =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        ((ArithmeticFunction.moebius n : ℂ) * CircleMethod.stdExp (α * (n : ℝ))) *
          CircleMethod.stdExp (β * (n : ℝ)) := by
    rw [moebiusExpSum_def]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [add_mul, CircleMethod.stdExp_add, mul_assoc]
  rw [hsum_eq]
  have hM' : ∀ N ∈ Finset.Icc 1 ⌊x⌋₊,
      ‖∑ n ∈ Finset.Icc 1 N,
        (ArithmeticFunction.moebius n : ℂ) * CircleMethod.stdExp (α * (n : ℝ))‖ ≤ M := by
    intro N hN
    simpa [moebiusExpSum_def] using hM N hN
  calc
    _ ≤ (1 + 2 * Real.pi * (⌊x⌋₊ : ℝ) * |β|) * M := norm_sum_Icc_mul_stdExp_le hM0 hM' β
    _ ≤ (1 + 2 * Real.pi * x * |β|) * M := by
        have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
        gcongr

/-! ### Remark 1 exponent inequalities and zero-density optimization -/

/-- Evaluation $g(1/2) = 3/4$ of Zhang's exponent at the GRH point $a = 1/2$. -/
theorem zhangExponent_half : zhangExponent (1 / 2) = 3 / 4 := by
  rw [zhangExponent_def]; norm_num

/-- For $1/2 \le a \le 4/7$, Zhang's exponent satisfies $g(a) \le 1/4 + a$. -/
theorem zhangExponent_le_quarter_add {a : ℝ} (ha1 : 1 / 2 ≤ a) (ha2 : a ≤ 4 / 7) :
    zhangExponent a ≤ 1 / 4 + a := by
  rw [zhangExponent_def, div_le_iff₀ (by linarith)]; nlinarith

/-- For $1/2 < a \le 4/7$, Zhang's exponent satisfies the strict bound $g(a) < 1/4 + a$. -/
theorem zhangExponent_lt_quarter_add {a : ℝ} (ha1 : 1 / 2 < a) (ha2 : a ≤ 4 / 7) :
    zhangExponent a < 1 / 4 + a := by
  rw [zhangExponent_def, div_lt_iff₀ (by linarith)]; nlinarith

/-- For $1/2 \le a \le 4/7$, Zhang's exponent satisfies $g(a) \le 4/5$. -/
theorem zhangExponent_le_four_fifths {a : ℝ} (ha1 : 1 / 2 ≤ a) (ha2 : a ≤ 4 / 7) :
    zhangExponent a ≤ 4 / 5 := by
  rw [zhangExponent_def, div_le_iff₀ (by linarith)]
  have h1 : 0 ≤ 4 - 7 * a := by linarith
  have h2 : 0 ≤ (4 - 7 * a) + 2 * a := add_nonneg h1 (by linarith : 0 ≤ 2 * a)
  nlinarith [mul_nonneg h1 h2]

/-- For $1/2 \le a < 4/7$, Zhang's exponent satisfies the strict bound $g(a) < 4/5$. -/
theorem zhangExponent_lt_four_fifths {a : ℝ} (ha1 : 1 / 2 ≤ a) (ha2 : a < 4 / 7) :
    zhangExponent a < 4 / 5 := by
  rw [zhangExponent_def, div_lt_iff₀ (by linarith)]
  have h1 : 0 < 4 - 7 * a := by linarith
  have h2 : 0 < (4 - 7 * a) + 2 * a := add_pos h1 (by linarith : 0 < 2 * a)
  nlinarith [mul_pos h1 h2]

/-- Strict improvement over the Baker–Harman exponent for all $1/2 < a < 4/7$. -/
theorem zhangExponent_lt_bakerHarmanExponent {a : ℝ} (ha1 : 1 / 2 < a) (ha2 : a < 4 / 7) :
    zhangExponent a < bakerHarmanExponent a := by
  rw [bakerHarmanExponent_def]
  split_ifs with h1 h2
  · linarith [zhangExponent_lt_quarter_add ha1 ha2.le]
  · exact zhangExponent_lt_four_fifths ha1.le ha2
  · linarith

/-- The threshold $a_* = (7 - \sqrt{33}) / 2$ strictly exceeds $4/7$. -/
theorem four_sevenths_lt_zhangMaxThreshold : (4 / 7 : ℝ) < zhangMaxThreshold := by
  rw [zhangMaxThreshold_def]
  have hsqrt : Real.sqrt 33 < 41 / 7 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

/-- The threshold $a_* = (7 - \sqrt{33}) / 2$ is strictly below $2/3$. -/
theorem zhangMaxThreshold_lt_two_thirds : zhangMaxThreshold < 2 / 3 := by
  rw [zhangMaxThreshold_def]
  have hsqrt : (17 / 3 : ℝ) < Real.sqrt 33 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

/-- For $1/2 \le a \le 2/3$, Zhang's exponent dominates $(1 + a) / 2$. -/
theorem half_add_le_zhangExponent {a : ℝ} (ha1 : 1 / 2 ≤ a) (ha2 : a ≤ 2 / 3) :
    (1 + a) / 2 ≤ zhangExponent a := by
  rw [zhangExponent_def, le_div_iff₀ (by linarith)]; nlinarith

/-- Optimization of Ingham's zero-density exponent: for $1/2 \le a \le (7 - \sqrt{33})/2$,
$1 - a \le c \le a$, and $1/2 \le \sigma \le a$,
$\sigma + c\left(\frac{3(1 - \sigma)}{2 - \sigma} - \frac{1}{2}\right) \le g(a)$. -/
theorem ingham_exponent_le_zhangExponent {a c σ : ℝ} (ha1 : 1 / 2 ≤ a)
    (ha2 : a ≤ zhangMaxThreshold) (hc1 : 1 - a ≤ c) (hc2 : c ≤ a)
    (hσ1 : 1 / 2 ≤ σ) (hσ2 : σ ≤ a) :
    σ + c * (3 * (1 - σ) / (2 - σ) - 1 / 2) ≤ zhangExponent a := by
  have ha_lt : a < 2 / 3 := ha2.trans_lt zhangMaxThreshold_lt_two_thirds
  have h2a : 0 < 2 - a := by linarith
  have h2σ : 0 < 2 - σ := by linarith
  have hquad : 0 ≤ a ^ 2 - 7 * a + 4 := by
    have h7 : Real.sqrt 33 ≤ 7 - 2 * a := by rw [zhangMaxThreshold_def] at ha2; linarith
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg 33) h7 2
    rw [Real.sq_sqrt (by norm_num)] at hsq
    nlinarith
  have hcoeff_nn : 0 ≤ 3 * (1 - σ) / (2 - σ) - 1 / 2 := by
    rw [sub_nonneg, le_div_iff₀ h2σ]; linarith
  have hstep1 : σ + c * (3 * (1 - σ) / (2 - σ) - 1 / 2) ≤
      σ + a * (3 * (1 - σ) / (2 - σ) - 1 / 2) := by
    have hca : 0 ≤ a - c := by
      have h1 : 0 ≤ 2 * a - 1 := by linarith [ha1]
      have h2 : 0 ≤ c - (1 - a) := by linarith [hc1]
      have h3 : 0 ≤ a - c := by linarith [hc2]
      linarith
    have hσ_range : 0 ≤ 2 * σ - 1 := by linarith [hσ1]
    have hca' : c * (3 * (1 - σ) / (2 - σ) - 1 / 2) ≤ a * (3 * (1 - σ) / (2 - σ) - 1 / 2) :=
      mul_le_mul_of_nonneg_right (by linarith [hca, hσ_range]) hcoeff_nn
    linarith
  have hstep2 : σ + a * (3 * (1 - σ) / (2 - σ) - 1 / 2) ≤ zhangExponent a := by
    rw [zhangExponent_def]
    have hdiff : (8 * a - 7 * a ^ 2) / (4 - 2 * a) -
        (σ + a * (3 * (1 - σ) / (2 - σ) - 1 / 2)) =
        (a - σ) * ((2 - a) * (2 - σ) - 3 * a) / ((2 - a) * (2 - σ)) := by
      rw [show (4 - 2 * a : ℝ) = 2 * (2 - a) by ring]
      field_simp
      ring
    have hnum_nn : 0 ≤ (a - σ) * ((2 - a) * (2 - σ) - 3 * a) := by
      have hσa : 0 ≤ a - σ := sub_nonneg.mpr hσ2
      have hfac : a ^ 2 - 7 * a + 4 ≤ (2 - a) * (2 - σ) - 3 * a := by
        have hmul : (2 - a) * (2 - a) ≤ (2 - a) * (2 - σ) :=
          mul_le_mul_of_nonneg_left (by linarith [hσ2]) h2a.le
        linarith
      exact mul_nonneg hσa (hquad.trans hfac)
    have hdiff_nn : 0 ≤ (8 * a - 7 * a ^ 2) / (4 - 2 * a) -
        (σ + a * (3 * (1 - σ) / (2 - σ) - 1 / 2)) := by
      rw [hdiff]; exact div_nonneg hnum_nn (mul_pos h2a h2σ).le
    linarith
  exact hstep1.trans hstep2

/-- Optimization of the density-hypothesis exponent: for $1/2 \le a \le 1$, $1 - a \le c \le a$,
and $1/2 \le \sigma \le a$, $\sigma + c(3/2 - 2\sigma) \le (1 + a) / 2$. -/
theorem density_exponent_le_half_add {a c σ : ℝ} (ha1 : 1 / 2 ≤ a) (ha2 : a ≤ 1)
    (hc1 : 1 - a ≤ c) (hc2 : c ≤ a) (hσ1 : 1 / 2 ≤ σ) (hσ2 : σ ≤ a) :
    σ + c * (3 / 2 - 2 * σ) ≤ (1 + a) / 2 := by
  by_cases hσ : σ ≤ 3 / 4 <;> nlinarith

/-- Nonpositivity of the divisor-parameter exponent in the Ingham zero-density bound:
$1/2 - \sigma - 3(1 - \sigma)/(2 - \sigma) \le 0$ for all $1/2 \le \sigma \le 1$. -/
theorem div_exponent_ingham_nonpos {σ : ℝ} (hσ1 : 1 / 2 ≤ σ) (hσ2 : σ ≤ 1) :
    1 / 2 - σ - 3 * (1 - σ) / (2 - σ) ≤ 0 := by
  have h1 : 1 / 2 - σ ≤ 0 := by linarith
  have h2 : 0 ≤ 3 * (1 - σ) / (2 - σ) := div_nonneg (by linarith) (by linarith)
  exact sub_nonpos.mpr (h1.trans h2)

/-- Nonpositivity of the divisor-parameter exponent in the density-hypothesis bound:
$1/2 - \sigma - (2 - 2\sigma) \le 0$ for all $1/2 \le \sigma \le 1$. -/
theorem div_exponent_density_nonpos {σ : ℝ} (hσ1 : 1 / 2 ≤ σ) (hσ2 : σ ≤ 1) :
    1 / 2 - σ - (2 - 2 * σ) ≤ 0 := by
  have h1 : 1 / 2 - σ ≤ 0 := by linarith
  have h2 : 0 ≤ 2 - 2 * σ := by linarith
  exact sub_nonpos.mpr (h1.trans h2)

/-! ### Sub-polynomial divisor and reciprocal-totient bounds -/

/-- Sub-polynomial bound on the divisor function: for every $\varepsilon > 0$, there exists
$C > 0$ such that $\tau(n) \le C n^\varepsilon$ for all $n \ge 1$. -/
theorem exists_card_divisors_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε :=
  ⟨Nat.divisorRpowBoundConst ε, Nat.divisorRpowBoundConst_pos hε,
    fun n _ ↦ Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow hε n⟩

/-- Sub-polynomial upper bound on the reciprocal Euler totient: for every $\varepsilon > 0$,
there exists $C > 0$ such that $\varphi(n)^{-1} \le C n^{\varepsilon - 1}$ for all $n \ge 1$. -/
theorem exists_totient_inv_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ((Nat.totient n : ℝ))⁻¹ ≤ C * (n : ℝ) ^ (ε - 1) := by
  refine ⟨Nat.divisorRpowBoundConst ε, Nat.divisorRpowBoundConst_pos hε, fun n hn ↦ ?_⟩
  have hn0 : n ≠ 0 := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hratio : (n : ℝ) / (n.totient : ℝ) ≤ (n.divisors.card : ℝ) := by
    rw [Nat.div_totient_eq_prod_primeFactors hn0]
    calc
      ∏ p ∈ n.primeFactors, (p : ℝ) / ((p : ℝ) - 1)
        ≤ ∏ _p ∈ n.primeFactors, (2 : ℝ) := by
          refine Finset.prod_le_prod₀ (fun p hp ↦ ?_) (fun p hp ↦ ?_)
          · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
            exact div_nonneg (by linarith) (by linarith)
          · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
            rw [div_le_iff₀ (by linarith)]; linarith
      _ = ((2 ^ n.primeFactors.card : ℕ) : ℝ) := by
          rw [Finset.prod_const, Nat.cast_pow, Nat.cast_ofNat]
      _ ≤ (n.divisors.card : ℝ) := by
          exact_mod_cast Nat.two_pow_card_primeFactors_le_card_divisors hn0
  calc
    ((n.totient : ℝ))⁻¹ = ((n : ℝ) / (n.totient : ℝ)) / (n : ℝ) := by
        rw [div_div_cancel_left₀ hn_pos.ne']
    _ ≤ (Nat.divisorRpowBoundConst ε * (n : ℝ) ^ ε) / (n : ℝ) :=
        div_le_div_of_nonneg_right
          (hratio.trans (Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow hε n)) hn_pos.le
    _ = Nat.divisorRpowBoundConst ε * ((n : ℝ) ^ ε / (n : ℝ) ^ (1 : ℝ)) := by
        rw [Real.rpow_one, mul_div_assoc]
    _ = Nat.divisorRpowBoundConst ε * (n : ℝ) ^ (ε - 1) := by rw [← Real.rpow_sub hn_pos]

end Papers.arxiv_2204_04613
